import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part20
import Submission.RasmussenObstruction.Part21

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem r3_pair_to_isolated_graft (base L₁' L₂' : CheckerboardLink)
    (cycOrder oT oM cTri : Bool)
    (aT aM aB mT mM mB bT bM bB sT sM sB : ℕ)
    (hRelabelVal : ∀ (L : CheckerboardLink) (π : ℕ → ℕ),
      IsValidCheckerboardLink L →
      Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) →
      IsValidCheckerboardLink { L with crossings := relabelCrossingArcs π L.crossings })
    (hSwapVal : ∀ (L : CheckerboardLink) (r : ℕ),
      IsValidCheckerboardLink L →
      r + 1 < L.crossings.length →
      IsValidCheckerboardLink
        { L with
          crossings := swapListAdj L.crossings r
          cornerColor := swapPortBlock4 L.cornerColor r false
          portSurfComp := swapPortBlock4 L.portSurfComp r 0 })
    (hR1Val : ∀ (L : CheckerboardLink) (v : R1Variant),
      IsValidCheckerboardLink L →
      1 ≤ L.crossings.length →
      IsValidCheckerboardLink (applyR1Add L v))
    (hVal₁ : IsValidCheckerboardLink L₁')
    (hVal₂ : IsValidCheckerboardLink L₂')
    (hCcLen : base.cornerColor.length = 4 * base.crossings.length)
    (hScLen : base.portSurfComp.length = 4 * base.crossings.length)
    (hNodupA : List.Nodup [aT, aM, aB])
    (hNodupB : List.Nodup [bT, bM, bB])
    (hNodupM : List.Nodup [mT, mM, mB])
    (hFreshM : ∀ m ∈ [mT, mM, mB],
      m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [aT, aM, aB, bT, bM, bB])
    (hPair : mkOrientedR3Pair base cycOrder oT oM false aT aM aB mT mM mB bT bM bB cTri sT sM sB = (L₁', L₂')) :
    ∃ G : GraftContext,
      ValidGraftContext G ∧
      IsValidCheckerboardLink (embedGraft G (buildModelSide cycOrder oT oM false false cTri)) ∧
      IsValidCheckerboardLink (embedGraft G (buildModelSide cycOrder oT oM false true cTri)) ∧
      CheckerboardZeroMovie L₁' (embedGraft G (buildModelSide cycOrder oT oM false false cTri)) ∧
      CheckerboardZeroMovie L₂' (embedGraft G (buildModelSide cycOrder oT oM false true cTri)) :=
by
  
  
  
  let crArc : Crossing → ℕ → ℕ := fun c j =>
    match j with
    | 0 => c.1
    | 1 => c.2.1
    | 2 => c.2.2.1
    | _ => c.2.2.2.1
  let crRefIn : Crossing → ℕ → Bool := fun c j =>
    match j with
    | 0 => true
    | 1 => !c.2.2.2.2
    | 2 => false
    | _ => c.2.2.2.2
  let replaceCr : ℕ → ℕ → Crossing → Crossing := fun aOld aNew c =>
    let upd := fun j cur => if (cur == aOld) && crRefIn c j then aNew else cur
    (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2)

  have h_arcs_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c rest ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil]
        change 4 + (diagramAllArcsFlat rest).length = 4 * (rest.length + 1)
        omega

  have h_arcs_append : ∀ D₁ D₂ : PlanarDiagram,
      diagramAllArcsFlat (D₁ ++ D₂) = diagramAllArcsFlat D₁ ++ diagramAllArcsFlat D₂ := by
    intro D₁ D₂
    simp [diagramAllArcsFlat, List.flatMap_append]

  have h_arcs_relabel : ∀ (π : ℕ → ℕ) (D : PlanarDiagram),
      diagramAllArcsFlat (relabelCrossingArcs π D) = (diagramAllArcsFlat D).map π := by
    intro π D
    induction D with
    | nil => rfl
    | cons c rest ih =>
        simp only [relabelCrossingArcs, List.map_cons, diagramAllArcsFlat, List.flatMap_cons,
          List.map_append]
        change [π c.1, π c.2.1, π c.2.2.1, π c.2.2.2.1] ++
          diagramAllArcsFlat (relabelCrossingArcs π rest) =
          [π c.1, π c.2.1, π c.2.2.1, π c.2.2.2.1] ++ (diagramAllArcsFlat rest).map π
        rw [ih]

  have h_getD_append_left : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
      i < xs.length → (xs ++ ys).getD i d = xs.getD i d := by
    intro α xs ys i d hi
    have h1 : i < (xs ++ ys).length := by simp; omega
    rw [List.getD_eq_getElem _ d h1, List.getD_eq_getElem _ d hi, List.getElem_append_left hi]

  have h_getD_append_right : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
      xs.length ≤ i → (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
    intro α xs ys i d hi
    by_cases hlt : i < (xs ++ ys).length
    · have h2 : i - xs.length < ys.length := by simp at hlt; omega
      rw [List.getD_eq_getElem _ d hlt, List.getD_eq_getElem _ d h2,
        List.getElem_append_right hi]
    · have h2 : ys.length ≤ i - xs.length := by simp at hlt; omega
      simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem?_eq_none h2]

  have h_arcs_getD : ∀ (D : PlanarDiagram) (p : ℕ) (hp : p < 4 * D.length),
      (diagramAllArcsFlat D).getD p 0 = crArc (D[p / 4]'(by omega)) (p % 4) := by
    intro D
    induction D with
    | nil => intro p hp; simp at hp
    | cons c rest ih =>
        intro p hp
        simp only [diagramAllArcsFlat, List.flatMap_cons]
        change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat rest).getD p 0 = _
        by_cases hp4 : p < 4
        · rw [h_getD_append_left _ _ p 0 (by simp; omega)]
          rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
        · rw [h_getD_append_right _ _ p 0 (by simp; omega)]
          simp only [List.length_cons, List.length_nil] at hp ⊢
          have hp' : p - 4 < 4 * rest.length := by omega
          rw [ih (p - 4) hp']
          have hdiv : p / 4 = (p - 4) / 4 + 1 := by omega
          have hmod : p % 4 = (p - 4) % 4 := by omega
          simp [hdiv, hmod]

  have h_refPortIn_eq : ∀ (D : PlanarDiagram) (p : ℕ) (hp : p < 4 * D.length),
      refPortIn D p = crRefIn (D[p / 4]'(by omega)) (p % 4) := by
    intro D p hp
    have hr : p / 4 < D.length := by omega
    unfold refPortIn crossingIsPos
    simp only [hr, ↓reduceDIte]
    rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with h0 | h1 | h2 | h3
    · simp [crRefIn, h0]
    · simp [crRefIn, h1]
    · simp [crRefIn, h2]
    · simp [crRefIn, h3]

  have h_port_append_right : ∀ (pre T : PlanarDiagram) (δ : ℕ),
      δ < 4 * T.length →
      (diagramAllArcsFlat (pre ++ T)).getD (4 * pre.length + δ) 0 =
        (diagramAllArcsFlat T).getD δ 0 ∧
      refPortIn (pre ++ T) (4 * pre.length + δ) = refPortIn T δ := by
    intro pre T δ hδ
    have hlen_pre := h_arcs_len pre
    constructor
    · rw [h_arcs_append, h_getD_append_right _ _ (4 * pre.length + δ) 0 (by omega)]
      have hsub : 4 * pre.length + δ - (diagramAllArcsFlat pre).length = δ := by omega
      rw [hsub]
    · rw [h_refPortIn_eq (pre ++ T) (4 * pre.length + δ) (by simp; omega),
          h_refPortIn_eq T δ hδ]
      have hdiv : (4 * pre.length + δ) / 4 = pre.length + δ / 4 := by omega
      have hmod : (4 * pre.length + δ) % 4 = δ % 4 := by omega
      simp only [hmod]
      have hget : (pre ++ T)[(4 * pre.length + δ) / 4]'(by simp; omega) =
          T[δ / 4]'(by omega) := by
        simp only [hdiv]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hget]

  have h_replaceArc_eq_map : ∀ (D : PlanarDiagram) (aOld aNew : ℕ),
      replaceArcAtEntry D aOld aNew = D.map (replaceCr aOld aNew) := by
    intro D aOld aNew
    apply List.ext_getElem
    · simp [replaceArcAtEntry]
    · intro r hr1 hr2
      simp only [replaceArcAtEntry, List.getElem_map, List.getElem_range]
      have hr : r < D.length := by simpa using hr2
      rw [List.getD_eq_getElem D _ hr]
      have h0 := h_refPortIn_eq D (4 * r + 0) (by omega)
      have h1 := h_refPortIn_eq D (4 * r + 1) (by omega)
      have h2 := h_refPortIn_eq D (4 * r + 2) (by omega)
      have h3 := h_refPortIn_eq D (4 * r + 3) (by omega)
      have hd0 : (4 * r + 0) / 4 = r ∧ (4 * r + 0) % 4 = 0 := by omega
      have hd1 : (4 * r + 1) / 4 = r ∧ (4 * r + 1) % 4 = 1 := by omega
      have hd2 : (4 * r + 2) / 4 = r ∧ (4 * r + 2) % 4 = 2 := by omega
      have hd3 : (4 * r + 3) / 4 = r ∧ (4 * r + 3) % 4 = 3 := by omega
      simp only [hd0.1, hd0.2] at h0
      simp only [hd1.1, hd1.2] at h1
      simp only [hd2.1, hd2.2] at h2
      simp only [hd3.1, hd3.2] at h3
      dsimp only [replaceCr]
      rw [show 4 * r = 4 * r + 0 from rfl, h0,
          show 4 * r + 0 + 1 = 4 * r + 1 by omega, h1,
          show 4 * r + 0 + 2 = 4 * r + 2 by omega, h2,
          show 4 * r + 0 + 3 = 4 * r + 3 by omega, h3]

  have h_replaceCr_noop : ∀ (aOld aNew : ℕ) (D : PlanarDiagram),
      (∀ r (hr : r < D.length) (j : ℕ), j < 4 →
        ¬ (crArc (D[r]'hr) j = aOld ∧ crRefIn (D[r]'hr) j = true)) →
      D.map (replaceCr aOld aNew) = D := by
    intro aOld aNew D hNo
    apply List.ext_getElem (by simp)
    intro r hr1 hr2
    simp only [List.getElem_map]
    have h0 := hNo r hr2 0 (by omega)
    have h1 := hNo r hr2 1 (by omega)
    have h2 := hNo r hr2 2 (by omega)
    have h3 := hNo r hr2 3 (by omega)
    rcases hc : D[r]'hr2 with ⟨x0, x1, x2, x3, sgn⟩
    simp only [hc, crArc] at h0 h1 h2 h3
    dsimp only [replaceCr]
    have u0 : ((x0 == aOld) && crRefIn (x0, x1, x2, x3, sgn) 0) = false := by
      rw [Bool.and_eq_false_iff]; by_cases hx : x0 = aOld
      · right; cases hb : crRefIn (x0, x1, x2, x3, sgn) 0 with
        | false => rfl | true => exact False.elim (h0 ⟨hx, hb⟩)
      · left; exact beq_false_of_ne hx
    have u1 : ((x1 == aOld) && crRefIn (x0, x1, x2, x3, sgn) 1) = false := by
      rw [Bool.and_eq_false_iff]; by_cases hx : x1 = aOld
      · right; cases hb : crRefIn (x0, x1, x2, x3, sgn) 1 with
        | false => rfl | true => exact False.elim (h1 ⟨hx, hb⟩)
      · left; exact beq_false_of_ne hx
    have u2 : ((x2 == aOld) && crRefIn (x0, x1, x2, x3, sgn) 2) = false := by
      rw [Bool.and_eq_false_iff]; by_cases hx : x2 = aOld
      · right; cases hb : crRefIn (x0, x1, x2, x3, sgn) 2 with
        | false => rfl | true => exact False.elim (h2 ⟨hx, hb⟩)
      · left; exact beq_false_of_ne hx
    have u3 : ((x3 == aOld) && crRefIn (x0, x1, x2, x3, sgn) 3) = false := by
      rw [Bool.and_eq_false_iff]; by_cases hx : x3 = aOld
      · right; cases hb : crRefIn (x0, x1, x2, x3, sgn) 3 with
        | false => rfl | true => exact False.elim (h3 ⟨hx, hb⟩)
      · left; exact beq_false_of_ne hx
    simp [u0, u1, u2, u3]

  
  
  
  have h_perm_insert : ∀ (x : ℕ) (xs : List ℕ), List.Perm (insertSortedNat x xs) (x :: xs) := by
    intro x xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y ys)

  have h_perm_sort : ∀ xs : List ℕ, List.Perm (sortNatList xs) xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih => exact (h_perm_insert x (sortNatList xs)).trans (ih.cons x)

  let dupRange : ℕ → List ℕ := fun m => (List.range m).flatMap (fun k => [k + 1, k + 1])

  have h_dupRange_count : ∀ (m a : ℕ), (dupRange m).count a = if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m
    induction m with
    | zero =>
        intro a
        have h : ¬ (1 ≤ a ∧ a ≤ 0) := by omega
        rw [if_neg h]; rfl
    | succ m ih =>
        intro a
        have h_eq : dupRange (m + 1) = dupRange m ++ [m + 1, m + 1] := by
          simp [dupRange, List.range_succ, List.flatMap_append]
        rw [h_eq, List.count_append, ih]
        by_cases ha : a = m + 1
        · subst ha
          have h1 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
          have h2 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
          rw [if_neg h1, if_pos h2]
          simp
        · have hiff : (1 ≤ a ∧ a ≤ m + 1) ↔ (1 ≤ a ∧ a ≤ m) := by omega
          have hcnt : ([m + 1, m + 1] : List ℕ).count a = 0 := by
            rw [List.count_eq_zero]; simp [ha]
          rw [hcnt, add_zero]
          simp only [hiff]

  have h_valid_wf_pol : ∀ (L : CheckerboardLink),
      IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
      IsWellFormedDiagram L.crossings ∧
      (∀ p < 4 * L.crossings.length,
        refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p) := by
    intro L hVal hn
    rcases hVal.1 with ⟨h0, _⟩ | hwf
    · omega
    · exact hwf

  have h_valid_count : ∀ (L : CheckerboardLink),
      IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
      ∀ a : ℕ, (diagramAllArcsFlat L.crossings).count a =
        if 1 ≤ a ∧ a ≤ 2 * L.crossings.length then 2 else 0 := by
    intro L hVal hn a
    have hwf := (h_valid_wf_pol L hVal hn).1
    unfold IsWellFormedDiagram isWellFormedDiagramBool at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    have hperm : List.Perm (diagramAllArcsFlat L.crossings) (dupRange (2 * L.crossings.length)) := by
      have hp := (h_perm_sort (diagramAllArcsFlat L.crossings)).symm
      rw [hwf.2] at hp
      exact hp
    rw [hperm.count_eq, h_dupRange_count]

  have h_valid_mem_icc : ∀ (L : CheckerboardLink),
      IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
      ∀ a : ℕ, a ∈ diagramAllArcsFlat L.crossings ↔ a ∈ Set.Icc 1 (2 * L.crossings.length) := by
    intro L hVal hn a
    rw [← List.count_pos_iff, h_valid_count L hVal hn a]
    simp only [Set.mem_Icc]
    split_ifs with h <;> omega

  have h_valid_partner : ∀ (L : CheckerboardLink) (p : ℕ),
      IsValidCheckerboardLink L → p < 4 * L.crossings.length →
      let D := L.crossings
      let q := sigmaArcFlat D p
      q < 4 * D.length ∧
      q ≠ p ∧
      (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 ∧
      refPortIn D q = !refPortIn D p ∧
      (∀ r < 4 * D.length,
        (diagramAllArcsFlat D).getD r 0 = (diagramAllArcsFlat D).getD p 0 → r = p ∨ r = q) := by
    intro L p hVal hp
    have hn : 1 ≤ L.crossings.length := by omega
    obtain ⟨_, hPol⟩ := h_valid_wf_pol L hVal hn
    let D := L.crossings
    let xs := diagramAllArcsFlat D
    have hxs_len : xs.length = 4 * D.length := h_arcs_len D
    let a := xs.getD p 0
    have hp_xs : p < xs.length := by rw [hxs_len]; exact hp
    have ha_mem : a ∈ xs := by
      dsimp [a]; rw [List.getD_eq_getElem xs 0 hp_xs]; exact List.getElem_mem hp_xs
    have ha_cnt : xs.count a = 2 := by
      have hicc := (h_valid_mem_icc L hVal hn a).mp ha_mem
      rw [Set.mem_Icc] at hicc
      have hc := h_valid_count L hVal hn a
      simpa [xs, D, hicc] using hc
    have h_map_xs : (List.range (4 * D.length)).map (fun r => xs.getD r 0) = xs := by
      apply List.ext_getElem (by simp [hxs_len])
      intro r hr1 hr2
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem xs 0 hr2
    let pts := (List.range (4 * D.length)).filter (fun r => xs.getD r 0 == a)
    have hpts_len : pts.length = 2 := by
      have h1 : xs.count a = (xs.filter (fun x => x == a)).length := List.count_eq_length_filter
      rw [← h_map_xs, List.filter_map, List.length_map] at h1
      have h1' : pts.length = (List.map (fun r => xs.getD r 0) (List.range (4 * D.length))).count a := h1.symm
      rw [h_map_xs, ha_cnt] at h1'
      exact h1'
    have hpts_mem : ∀ r, r ∈ pts ↔ r < 4 * D.length ∧ xs.getD r 0 = a := by
      intro r; simp [pts, List.mem_filter, List.mem_range]
    have hpol_p := hPol p hp
    have hq_ne_p : sigmaArcFlat D p ≠ p := by
      intro heq; rw [heq] at hpol_p
      cases refPortIn D p <;> simp at hpol_p
    have hq_spec : sigmaArcFlat D p < 4 * D.length ∧ xs.getD (sigmaArcFlat D p) 0 = a := by
      unfold sigmaArcFlat at hq_ne_p ⊢
      dsimp only
      change (match (List.range (4 * D.length)).find? (fun q => (q != p) && (xs.getD q 0 == a)) with
        | some q => q | none => p) < 4 * D.length ∧ _
      cases hfind : (List.range (4 * D.length)).find? (fun q => (q != p) && (xs.getD q 0 == a)) with
      | none =>
          exfalso; apply hq_ne_p
          change (match (List.range (4 * D.length)).find? (fun q => (q != p) && (xs.getD q 0 == a)) with
            | some q => q | none => p) = p
          rw [hfind]
      | some w =>
          have hw_mem := List.mem_of_find?_eq_some hfind
          have hw_ok := List.find?_some hfind
          rw [List.mem_range] at hw_mem
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hw_ok
          exact ⟨hw_mem, hw_ok.2⟩
    rcases hpts_eq : pts with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · simp [hpts_eq] at hpts_len
    · simp [hpts_eq] at hpts_len
    · have hp_uv : p = u ∨ p = v := by
        have hm := (hpts_mem p).mpr ⟨hp, rfl⟩
        simpa [hpts_eq] using hm
      have hq_uv : sigmaArcFlat D p = u ∨ sigmaArcFlat D p = v := by
        have hm := (hpts_mem (sigmaArcFlat D p)).mpr hq_spec
        simpa [hpts_eq] using hm
      refine ⟨hq_spec.1, hq_ne_p, hq_spec.2, hpol_p, ?_⟩
      intro r hr hra
      have hr_uv : r = u ∨ r = v := by
        have hm := (hpts_mem r).mpr ⟨hr, hra⟩
        simpa [hpts_eq] using hm
      dsimp only [D] at hq_ne_p hq_uv
      rcases hp_uv with rfl | rfl <;> rcases hq_uv with hqu | hqv <;>
        rcases hr_uv with rfl | rfl <;> omega
    · simp [hpts_eq] at hpts_len

  have h_entry_of_in : ∀ (L : CheckerboardLink) (p a : ℕ),
      IsValidCheckerboardLink L → p < 4 * L.crossings.length →
      (diagramAllArcsFlat L.crossings).getD p 0 = a →
      refPortIn L.crossings p = true →
      entryPortOfArc L.crossings a = p := by
    intro L p a hVal hp ha hIn
    obtain ⟨_, _, _, hPolQ, hTwo⟩ := h_valid_partner L p hVal hp
    rw [hIn] at hPolQ
    unfold entryPortOfArc
    cases hfind : (List.range (4 * L.crossings.length)).find?
        (fun r => ((diagramAllArcsFlat L.crossings).getD r 0 == a) && refPortIn L.crossings r) with
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind p (List.mem_range.mpr hp)
        exact hnone (by rw [ha, hIn]; simp)
    | some r =>
        have hr_lt := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hr_ok := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hr_ok
        rcases hTwo r hr_lt (hr_ok.1.trans ha.symm) with rfl | rfl
        · rfl
        · simp [hPolQ] at hr_ok

  have h_entry_of_out : ∀ (L : CheckerboardLink) (p a : ℕ),
      IsValidCheckerboardLink L → p < 4 * L.crossings.length →
      (diagramAllArcsFlat L.crossings).getD p 0 = a →
      refPortIn L.crossings p = false →
      let q := sigmaArcFlat L.crossings p
      q < 4 * L.crossings.length ∧
      (diagramAllArcsFlat L.crossings).getD q 0 = a ∧
      refPortIn L.crossings q = true ∧
      entryPortOfArc L.crossings a = q ∧
      L.cornerColor.getD q false = L.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false ∧
      L.portSurfComp.getD q 0 = L.portSurfComp.getD p 0 := by
    intro L p a hVal hp ha hOut
    obtain ⟨hq_lt, _, hq_a, hPolQ, _⟩ := h_valid_partner L p hVal hp
    rw [ha] at hq_a
    rw [hOut] at hPolQ
    simp only [Bool.not_false] at hPolQ
    have hent := h_entry_of_in L (sigmaArcFlat L.crossings p) a hVal hq_lt hq_a hPolQ
    rcases hVal with ⟨_, _, _, _, _, _, hCB2, hScPair, _, _, _, _⟩
    have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
    have hcb := hCB2 (p / 4) (by omega) (p % 4) (by omega)
    rw [hp_eq] at hcb
    exact ⟨hq_lt, hq_a, hPolQ, hent, hcb, hScPair p hp⟩

  
  
  
  have h_swapListAdj_mid : ∀ {α : Type} (xs ys : List α) (u v : α),
      swapListAdj (xs ++ u :: v :: ys) xs.length = xs ++ v :: u :: ys := by
    intro α xs ys u v
    unfold swapListAdj
    have hlt : xs.length + 1 < (xs ++ u :: v :: ys).length := by simp
    simp only [hlt, ↓reduceDIte]
    have hx : (xs ++ u :: v :: ys)[xs.length]'(by omega) = u := by
      rw [List.getElem_append_right (le_refl _)]; simp
    have hy : (xs ++ u :: v :: ys)[xs.length + 1]'hlt = v := by
      rw [List.getElem_append_right (by omega)]
      have hsub : xs.length + 1 - xs.length = 1 := by omega
      simp [hsub]
    rw [hx, hy, List.set_append_right xs.length v (le_refl _),
        List.set_append_right (xs.length + 1) u (by omega)]
    have h1 : xs.length + 1 - xs.length = 1 := by omega
    simp [h1]

  have h_swapPortBlock4_mid : ∀ {α : Type} (xs b₀ b₁ ys : List α) (r : ℕ) (defVal : α),
      xs.length = 4 * r → b₀.length = 4 → b₁.length = 4 →
      swapPortBlock4 (xs ++ b₀ ++ b₁ ++ ys) r defVal = xs ++ b₁ ++ b₀ ++ ys := by
    intro α xs b₀ b₁ ys r defVal hxs hb₀ hb₁
    let L := xs ++ b₀ ++ b₁ ++ ys
    apply List.ext_getElem
    · simp [swapPortBlock4, hb₀, hb₁]
    · intro p hp1 hp2
      simp only [swapPortBlock4, List.getElem_map, List.getElem_range]
      have hpL : p < L.length := by
        simp only [swapPortBlock4, List.length_map, List.length_range] at hp1
        exact hp1
      by_cases h_lt : p < 4 * r
      · have hr1 : (p / 4 == r) = false := beq_false_of_ne (by omega)
        have hr2 : (p / 4 == r + 1) = false := beq_false_of_ne (by omega)
        simp only [hr1, hr2, Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_eq_getElem L defVal hpL]
        simp only [L, List.append_assoc]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      · by_cases h_b0 : p < 4 * r + 4
        · have hr1 : (p / 4 == r) = true := beq_iff_eq.mpr (by omega)
          simp only [hr1, ↓reduceIte]
          have hidx : 4 * (r + 1) + p % 4 < L.length := by
            simp only [L, List.length_append, hxs, hb₀, hb₁]; omega
          rw [List.getD_eq_getElem L defVal hidx]
          simp only [L, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_append_left (by omega)]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          congr 1; omega
        · by_cases h_b1 : p < 4 * r + 8
          · have hr1 : (p / 4 == r) = false := beq_false_of_ne (by omega)
            have hr2 : (p / 4 == r + 1) = true := beq_iff_eq.mpr (by omega)
            simp only [hr1, hr2, Bool.false_eq_true, ↓reduceIte]
            have hidx : 4 * r + p % 4 < L.length := by
              simp only [L, List.length_append, hxs, hb₀, hb₁]; omega
            rw [List.getD_eq_getElem L defVal hidx]
            simp only [L, List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_append_left (by omega)]
            congr 1; omega
          · have hr1 : (p / 4 == r) = false := beq_false_of_ne (by omega)
            have hr2 : (p / 4 == r + 1) = false := beq_false_of_ne (by omega)
            simp only [hr1, hr2, Bool.false_eq_true, ↓reduceIte]
            rw [List.getD_eq_getElem L defVal hpL]
            simp only [L, List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_append_right (by omega)]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_append_right (by omega)]
            congr 1; omega

  have h_bubbleCurl3 : ∀ (L : CheckerboardLink) (preCr : PlanarDiagram) (c₀ c₁ c₂ : Crossing)
      (preCc tailCc : List Bool) (preSc tailSc : List ℕ) (t : ℕ),
      IsValidCheckerboardLink L →
      L.crossings = preCr ++ [c₀, c₁, c₂] →
      L.cornerColor = preCc ++ tailCc →
      L.portSurfComp = preSc ++ tailSc →
      preCc.length = 4 * preCr.length →
      tailCc.length = 12 →
      preSc.length = 4 * preCr.length →
      tailSc.length = 12 →
      t ∈ Set.Icc 1 (2 * (preCr.length + 3)) →
      let n := preCr.length + 3
      let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
      let pEnt := entryPortOfArc (relabelCrossingArcs π L.crossings) (2 * n)
      let cR := L.cornerColor.getD pEnt false
      let α := L.portSurfComp.getD pEnt 0
      let L' : CheckerboardLink :=
        { L with
          crossings := (relabelCrossingArcs π preCr).map (replaceCr (2 * n) (2 * n + 2)) ++
            [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)] ++
            (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2))
          cornerColor := preCc ++ [!cR, cR, !cR, cR] ++ tailCc
          portSurfComp := preSc ++ [α, α, α, α] ++ tailSc }
      IsValidCheckerboardLink L' ∧ CheckerboardZeroMovie L L' := by
    intro L preCr c₀ c₁ c₂ preCc tailCc preSc tailSc t
      hVal hCr hCc hSc hPreCc hTailCc hPreSc hTailSc ht
    let k := preCr.length
    let n := k + 3
    have hn_len : L.crossings.length = n := by rw [hCr]; simp [k, n]
    let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
    have hBij : Set.BijOn π (Set.Icc 1 (2 * L.crossings.length))
        (Set.Icc 1 (2 * L.crossings.length)) := by
      rw [hn_len]
      exact Equiv.bijOn_swap ht ⟨by omega, le_refl _⟩
    let L₁ : CheckerboardLink := { L with crossings := relabelCrossingArcs π L.crossings }
    have hVal₁ : IsValidCheckerboardLink L₁ := hRelabelVal L π hVal hBij
    have hMov₁ : CheckerboardZeroMovie L L₁ :=
      Relation.ReflTransGen.single ⟨hVal, hVal₁, ElementaryMovieStep.arcRelabel L π hBij⟩
    have hn₁ : L₁.crossings.length = n := by simp [L₁, relabelCrossingArcs, hn_len]
    let L₂ : CheckerboardLink := applyR1Add L₁ R1Variant.posRight
    have hVal₂ : IsValidCheckerboardLink L₂ := hR1Val L₁ R1Variant.posRight hVal₁ (by omega)
    have hMov₂ : CheckerboardZeroMovie L L₂ :=
      Relation.ReflTransGen.tail hMov₁
        ⟨hVal₁, hVal₂, ElementaryMovieStep.r1Add L₁ R1Variant.posRight (by omega)⟩
    let pEnt := entryPortOfArc (relabelCrossingArcs π L.crossings) (2 * n)
    let cR := L.cornerColor.getD pEnt false
    let α := L.portSurfComp.getD pEnt 0
    let newCr : Crossing := (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)
    let cbSuf : List Bool := [!cR, cR, !cR, cR]
    let scSuf : List ℕ := [α, α, α, α]
    let preCr' := (relabelCrossingArcs π preCr).map (replaceCr (2 * n) (2 * n + 2))
    let c₀' := replaceCr (2 * n) (2 * n + 2) (π c₀.1, π c₀.2.1, π c₀.2.2.1, π c₀.2.2.2.1, c₀.2.2.2.2)
    let c₁' := replaceCr (2 * n) (2 * n + 2) (π c₁.1, π c₁.2.1, π c₁.2.2.1, π c₁.2.2.2.1, c₁.2.2.2.2)
    let c₂' := replaceCr (2 * n) (2 * n + 2) (π c₂.1, π c₂.2.1, π c₂.2.2.1, π c₂.2.2.2.1, c₂.2.2.2.2)
    have hPreCr'_len : preCr'.length = k := by simp [preCr', relabelCrossingArcs, k]
    let tcc₀ := tailCc.take 4
    let tcc₁ := (tailCc.drop 4).take 4
    let tcc₂ := tailCc.drop 8
    have htcc_len : tcc₀.length = 4 ∧ tcc₁.length = 4 ∧ tcc₂.length = 4 := by
      simp [tcc₀, tcc₁, tcc₂, hTailCc]
    have htcc_eq : tailCc = tcc₀ ++ tcc₁ ++ tcc₂ := by
      have h1 := (List.take_append_drop 4 tailCc).symm
      have h2 := (List.take_append_drop 4 (tailCc.drop 4)).symm
      rw [List.drop_drop] at h2
      rw [h1, h2, List.append_assoc]
    let tsc₀ := tailSc.take 4
    let tsc₁ := (tailSc.drop 4).take 4
    let tsc₂ := tailSc.drop 8
    have htsc_len : tsc₀.length = 4 ∧ tsc₁.length = 4 ∧ tsc₂.length = 4 := by
      simp [tsc₀, tsc₁, tsc₂, hTailSc]
    have htsc_eq : tailSc = tsc₀ ++ tsc₁ ++ tsc₂ := by
      have h1 := (List.take_append_drop 4 tailSc).symm
      have h2 := (List.take_append_drop 4 (tailSc.drop 4)).symm
      rw [List.drop_drop] at h2
      rw [h1, h2, List.append_assoc]
    have hL₂_eq : L₂ =
        { L with
          crossings := preCr' ++ [c₀', c₁', c₂', newCr]
          cornerColor := preCc ++ tcc₀ ++ tcc₁ ++ tcc₂ ++ cbSuf
          portSurfComp := preSc ++ tsc₀ ++ tsc₁ ++ tsc₂ ++ scSuf } := by
      dsimp only [L₂, applyR1Add, L₁]
      rw [hn₁, h_replaceArc_eq_map]
      have hcr_map : (relabelCrossingArcs π L.crossings).map (replaceCr (2 * n) (2 * n + 2)) ++ [newCr] =
          preCr' ++ [c₀', c₁', c₂', newCr] := by
        rw [hCr]
        simp [relabelCrossingArcs, preCr', c₀', c₁', c₂', List.append_assoc]
      have hcc_eq : L.cornerColor ++ cbSuf = preCc ++ tcc₀ ++ tcc₁ ++ tcc₂ ++ cbSuf := by
        rw [hCc, htcc_eq]; simp [List.append_assoc]
      have hsc_eq : L.portSurfComp ++ scSuf = preSc ++ tsc₀ ++ tsc₁ ++ tsc₂ ++ scSuf := by
        rw [hSc, htsc_eq]; simp [List.append_assoc]
      congr 1
    have hr₃ : (k + 2) + 1 < L₂.crossings.length := by rw [hL₂_eq]; simp [hPreCr'_len]
    let L₃ : CheckerboardLink :=
      { L₂ with
        crossings := swapListAdj L₂.crossings (k + 2)
        cornerColor := swapPortBlock4 L₂.cornerColor (k + 2) false
        portSurfComp := swapPortBlock4 L₂.portSurfComp (k + 2) 0 }
    have hVal₃ : IsValidCheckerboardLink L₃ := hSwapVal L₂ (k + 2) hVal₂ hr₃
    have hMov₃ : CheckerboardZeroMovie L L₃ :=
      Relation.ReflTransGen.tail hMov₂ ⟨hVal₂, hVal₃, ElementaryMovieStep.swapCrossings L₂ (k + 2) hr₃⟩
    have hL₃_eq : L₃ =
        { L with
          crossings := preCr' ++ [c₀', c₁', newCr, c₂']
          cornerColor := preCc ++ tcc₀ ++ tcc₁ ++ cbSuf ++ tcc₂
          portSurfComp := preSc ++ tsc₀ ++ tsc₁ ++ scSuf ++ tsc₂ } := by
      dsimp only [L₃]; rw [hL₂_eq]
      have hc3 : swapListAdj (preCr' ++ [c₀', c₁', c₂', newCr]) (k + 2) =
          preCr' ++ [c₀', c₁', newCr, c₂'] := by
        have h := h_swapListAdj_mid (preCr' ++ [c₀', c₁']) [] c₂' newCr
        have hl : (preCr' ++ [c₀', c₁']).length = k + 2 := by simp [hPreCr'_len]
        rw [hl] at h; simpa [List.append_assoc] using h
      have hcc3 : swapPortBlock4 (preCc ++ tcc₀ ++ tcc₁ ++ tcc₂ ++ cbSuf) (k + 2) false =
          preCc ++ tcc₀ ++ tcc₁ ++ cbSuf ++ tcc₂ := by
        have h := h_swapPortBlock4_mid (preCc ++ tcc₀ ++ tcc₁) tcc₂ cbSuf [] (k + 2) false
          (by simp [hPreCc, htcc_len.1, htcc_len.2.1, k]; omega) htcc_len.2.2 rfl
        simpa [List.append_assoc] using h
      have hsc3 : swapPortBlock4 (preSc ++ tsc₀ ++ tsc₁ ++ tsc₂ ++ scSuf) (k + 2) 0 =
          preSc ++ tsc₀ ++ tsc₁ ++ scSuf ++ tsc₂ := by
        have h := h_swapPortBlock4_mid (preSc ++ tsc₀ ++ tsc₁) tsc₂ scSuf [] (k + 2) 0
          (by simp [hPreSc, htsc_len.1, htsc_len.2.1, k]; omega) htsc_len.2.2 rfl
        simpa [List.append_assoc] using h
      simp only [hc3, hcc3, hsc3]
    have hr₄ : (k + 1) + 1 < L₃.crossings.length := by rw [hL₃_eq]; simp [hPreCr'_len]
    let L₄ : CheckerboardLink :=
      { L₃ with
        crossings := swapListAdj L₃.crossings (k + 1)
        cornerColor := swapPortBlock4 L₃.cornerColor (k + 1) false
        portSurfComp := swapPortBlock4 L₃.portSurfComp (k + 1) 0 }
    have hVal₄ : IsValidCheckerboardLink L₄ := hSwapVal L₃ (k + 1) hVal₃ hr₄
    have hMov₄ : CheckerboardZeroMovie L L₄ :=
      Relation.ReflTransGen.tail hMov₃ ⟨hVal₃, hVal₄, ElementaryMovieStep.swapCrossings L₃ (k + 1) hr₄⟩
    have hL₄_eq : L₄ =
        { L with
          crossings := preCr' ++ [c₀', newCr, c₁', c₂']
          cornerColor := preCc ++ tcc₀ ++ cbSuf ++ tcc₁ ++ tcc₂
          portSurfComp := preSc ++ tsc₀ ++ scSuf ++ tsc₁ ++ tsc₂ } := by
      dsimp only [L₄]; rw [hL₃_eq]
      have hc4 : swapListAdj (preCr' ++ [c₀', c₁', newCr, c₂']) (k + 1) =
          preCr' ++ [c₀', newCr, c₁', c₂'] := by
        have h := h_swapListAdj_mid (preCr' ++ [c₀']) [c₂'] c₁' newCr
        have hl : (preCr' ++ [c₀']).length = k + 1 := by simp [hPreCr'_len]
        rw [hl] at h; simpa [List.append_assoc] using h
      have hcc4 : swapPortBlock4 (preCc ++ tcc₀ ++ tcc₁ ++ cbSuf ++ tcc₂) (k + 1) false =
          preCc ++ tcc₀ ++ cbSuf ++ tcc₁ ++ tcc₂ := by
        have h := h_swapPortBlock4_mid (preCc ++ tcc₀) tcc₁ cbSuf tcc₂ (k + 1) false
          (by simp [hPreCc, htcc_len.1, k]; omega) htcc_len.2.1 rfl
        simpa [List.append_assoc] using h
      have hsc4 : swapPortBlock4 (preSc ++ tsc₀ ++ tsc₁ ++ scSuf ++ tsc₂) (k + 1) 0 =
          preSc ++ tsc₀ ++ scSuf ++ tsc₁ ++ tsc₂ := by
        have h := h_swapPortBlock4_mid (preSc ++ tsc₀) tsc₁ scSuf tsc₂ (k + 1) 0
          (by simp [hPreSc, htsc_len.1, k]; omega) htsc_len.2.1 rfl
        simpa [List.append_assoc] using h
      simp only [hc4, hcc4, hsc4]
    have hr₅ : k + 1 < L₄.crossings.length := by rw [hL₄_eq]; simp [hPreCr'_len]
    let L₅ : CheckerboardLink :=
      { L₄ with
        crossings := swapListAdj L₄.crossings k
        cornerColor := swapPortBlock4 L₄.cornerColor k false
        portSurfComp := swapPortBlock4 L₄.portSurfComp k 0 }
    have hVal₅ : IsValidCheckerboardLink L₅ := hSwapVal L₄ k hVal₄ hr₅
    have hMov₅ : CheckerboardZeroMovie L L₅ :=
      Relation.ReflTransGen.tail hMov₄ ⟨hVal₄, hVal₅, ElementaryMovieStep.swapCrossings L₄ k hr₅⟩
    have hL₅_eq : L₅ =
        { L with
          crossings := preCr' ++ [newCr] ++ (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2))
          cornerColor := preCc ++ cbSuf ++ tailCc
          portSurfComp := preSc ++ scSuf ++ tailSc } := by
      dsimp only [L₅]; rw [hL₄_eq]
      have hc5 : swapListAdj (preCr' ++ [c₀', newCr, c₁', c₂']) k =
          preCr' ++ [newCr] ++ (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2)) := by
        have h := h_swapListAdj_mid preCr' [c₁', c₂'] c₀' newCr
        rw [hPreCr'_len] at h
        simpa [relabelCrossingArcs, c₀', c₁', c₂', List.append_assoc] using h
      have hcc5 : swapPortBlock4 (preCc ++ tcc₀ ++ cbSuf ++ tcc₁ ++ tcc₂) k false =
          preCc ++ cbSuf ++ tailCc := by
        have h := h_swapPortBlock4_mid preCc tcc₀ cbSuf (tcc₁ ++ tcc₂) k false
          hPreCc htcc_len.1 rfl
        rw [htcc_eq]; simpa [List.append_assoc] using h
      have hsc5 : swapPortBlock4 (preSc ++ tsc₀ ++ scSuf ++ tsc₁ ++ tsc₂) k 0 =
          preSc ++ scSuf ++ tailSc := by
        have h := h_swapPortBlock4_mid preSc tsc₀ scSuf (tsc₁ ++ tsc₂) k 0
          hPreSc htsc_len.1 rfl
        rw [htsc_eq]; simpa [List.append_assoc] using h
      simp only [hc5, hcc5, hsc5]
    rw [hL₅_eq] at hVal₅ hMov₅
    exact ⟨hVal₅, hMov₅⟩

  
  
  
  let emptyBase : CheckerboardLink := ⟨[], 0, [], [], 0, [], []⟩
  let rawSideG : Bool → Bool → Bool → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → CheckerboardLink :=
    fun cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2 =>
      mkOrientedR3Side emptyBase cyc oT' oM' false sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 cTri' sT sM sB
  let rawSide : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → CheckerboardLink :=
    fun sideRhs => rawSideG cycOrder oT oM sideRhs cTri
  let mkSide : CheckerboardLink → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → CheckerboardLink :=
    fun B sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 =>
      mkOrientedR3Side B cycOrder oT oM false sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 cTri sT sM sB

  have h_mkSide_decomp : ∀ (B : CheckerboardLink) (sideRhs : Bool)
      (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
      mkSide B sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 =
        { B with
          crossings := B.crossings ++ (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings
          cornerColor := B.cornerColor ++ (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor
          portSurfComp := B.portSurfComp ++ (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp } := by
    intro B sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
    simp [mkSide, rawSide, rawSideG, mkOrientedR3Side, emptyBase, List.append_assoc]

  have h_raw_lens : ∀ (sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
      (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings.length = 3 ∧
      (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.length = 12 ∧
      (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.length = 12 := by
    intro sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
    exact ⟨rfl, rfl, rfl⟩

  have h_raw_relabel : ∀ (π : ℕ → ℕ) (sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
      relabelCrossingArcs π (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings =
        (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings := by
    suffices hG : ∀ (cyc oT' oM' sideRhs : Bool) (π : ℕ → ℕ) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
        relabelCrossingArcs π (rawSideG cyc oT' oM' sideRhs cTri a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings =
          (rawSideG cyc oT' oM' sideRhs cTri (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings by
      intro π sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
      exact hG cycOrder oT oM sideRhs π a0 a1 a2 m0 m1 m2 b0 b1 b2
    intro cyc oT' oM' sideRhs π a0 a1 a2 m0 m1 m2 b0 b1 b2
    cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl

  have h_raw_mem_9 : ∀ (sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 u : ℕ),
      u ∈ [a0, a1, a2, b0, b1, b2, m0, m1, m2] →
      u ∈ diagramAllArcsFlat (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings := by
    suffices hG : ∀ (cyc oT' oM' sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 u : ℕ),
        u ∈ [a0, a1, a2, b0, b1, b2, m0, m1, m2] →
        u ∈ diagramAllArcsFlat (rawSideG cyc oT' oM' sideRhs cTri a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings by
      intro sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 u hu
      exact hG cycOrder oT oM sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 u hu
    intro cyc oT' oM' sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 u hu
    cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;>
      { simp only [rawSideG, mkOrientedR3Side, emptyBase, mkSingleCrossing, diagramAllArcsFlat,
          List.nil_append, List.flatMap_cons, List.flatMap_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        tauto }

  let cRT := (cTri == oT)
  let cRM := (cTri != oM)
  let cRB := ((cTri != cycOrder) == false)

  have h_tail_a0 : ∀ (sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew : ℕ),
      a0 ∉ [a1, a2, m0, m1, m2] →
      ((rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).map (replaceCr a0 aNew) =
        (rawSide sideRhs aNew a1 a2 m0 m1 m2 b0 b1 b2).crossings ∧
      ∃ δ < 12,
        (diagramAllArcsFlat (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = a0 ∧
        refPortIn (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true ∧
        (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD δ false = cRT ∧
        (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sT := by
    suffices hG : ∀ (cyc oT' oM' sideRhs cTri' : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew : ℕ),
        a0 ∉ [a1, a2, m0, m1, m2] →
        ((rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).map (replaceCr a0 aNew) =
          (rawSideG cyc oT' oM' sideRhs cTri' aNew a1 a2 m0 m1 m2 b0 b1 b2).crossings ∧
        ∃ δ < 12,
          (diagramAllArcsFlat (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = a0 ∧
          refPortIn (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true ∧
          (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD δ false = (cTri' == oT') ∧
          (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sT by
      intro sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
      exact hG cycOrder oT oM sideRhs cTri a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
    intro cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    rcases hnot with ⟨hne1, hne2, hne3, hne4, hne5⟩
    constructor
    · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;>
        simp [rawSideG, mkOrientedR3Side, emptyBase, mkSingleCrossing, replaceCr, crRefIn,
          Ne.symm hne1, Ne.symm hne2, Ne.symm hne3, Ne.symm hne4, Ne.symm hne5]
    · refine ⟨if ((cyc == oT') != sideRhs) then (if (cyc == (oT' == oM')) then 3 else 1)
              else 4 + (if oT' then 3 else 1), ?_, ?_, ?_, ?_, ?_⟩
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> decide
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> cases cTri' <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl

  have h_tail_a1 : ∀ (sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew : ℕ),
      a1 ∉ [a0, a2, m0, m1, m2] →
      ((rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).map (replaceCr a1 aNew) =
        (rawSide sideRhs a0 aNew a2 m0 m1 m2 b0 b1 b2).crossings ∧
      ∃ δ < 12,
        (diagramAllArcsFlat (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = a1 ∧
        refPortIn (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true ∧
        (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD δ false = cRM ∧
        (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sM := by
    suffices hG : ∀ (cyc oT' oM' sideRhs cTri' : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew : ℕ),
        a1 ∉ [a0, a2, m0, m1, m2] →
        ((rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).map (replaceCr a1 aNew) =
          (rawSideG cyc oT' oM' sideRhs cTri' a0 aNew a2 m0 m1 m2 b0 b1 b2).crossings ∧
        ∃ δ < 12,
          (diagramAllArcsFlat (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = a1 ∧
          refPortIn (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true ∧
          (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD δ false = (cTri' != oM') ∧
          (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sM by
      intro sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
      exact hG cycOrder oT oM sideRhs cTri a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
    intro cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    rcases hnot with ⟨hne1, hne2, hne3, hne4, hne5⟩
    constructor
    · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;>
        simp [rawSideG, mkOrientedR3Side, emptyBase, mkSingleCrossing, replaceCr, crRefIn,
          Ne.symm hne1, Ne.symm hne2, Ne.symm hne3, Ne.symm hne4, Ne.symm hne5]
    · refine ⟨if ((cyc == oM') != sideRhs) then 0 else 8 + (if oM' then 3 else 1),
              ?_, ?_, ?_, ?_, ?_⟩
      · cases cyc <;> cases oM' <;> cases sideRhs <;> decide
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> cases cTri' <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl

  have h_tail_a2 : ∀ (sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew : ℕ),
      a2 ∉ [a0, a1, m0, m1, m2] →
      ((rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).map (replaceCr a2 aNew) =
        (rawSide sideRhs a0 a1 aNew m0 m1 m2 b0 b1 b2).crossings ∧
      ∃ δ < 12,
        (diagramAllArcsFlat (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = a2 ∧
        refPortIn (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true ∧
        (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD δ false = cRB ∧
        (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sB := by
    suffices hG : ∀ (cyc oT' oM' sideRhs cTri' : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew : ℕ),
        a2 ∉ [a0, a1, m0, m1, m2] →
        ((rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).map (replaceCr a2 aNew) =
          (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 aNew m0 m1 m2 b0 b1 b2).crossings ∧
        ∃ δ < 12,
          (diagramAllArcsFlat (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = a2 ∧
          refPortIn (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true ∧
          (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD δ false = ((cTri' != cyc) == false) ∧
          (rawSideG cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sB by
      intro sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
      exact hG cycOrder oT oM sideRhs cTri a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
    intro cyc oT' oM' sideRhs cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2 aNew hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    rcases hnot with ⟨hne1, hne2, hne3, hne4, hne5⟩
    constructor
    · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;>
        simp [rawSideG, mkOrientedR3Side, emptyBase, mkSingleCrossing, replaceCr, crRefIn,
          Ne.symm hne1, Ne.symm hne2, Ne.symm hne3, Ne.symm hne4, Ne.symm hne5]
    · refine ⟨if sideRhs then 8 else 4, ?_, ?_, ?_, ?_, ?_⟩
      · cases sideRhs <;> decide
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> cases cTri' <;> rfl
      · cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;> rfl

  have h_tail_in_mem : ∀ (sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ) (δ : ℕ),
      δ < 12 →
      refPortIn (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true →
      (diagramAllArcsFlat (rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 ∈
        [a0, a1, a2, m0, m1, m2] := by
    suffices hG : ∀ (cyc oT' oM' sideRhs : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 δ : ℕ),
        δ < 12 →
        refPortIn (rawSideG cyc oT' oM' sideRhs cTri a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = true →
        (diagramAllArcsFlat (rawSideG cyc oT' oM' sideRhs cTri a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 ∈
          [a0, a1, a2, m0, m1, m2] from
      hG cycOrder oT oM
    intro cyc oT' oM' sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2 δ hδ hIn
    rcases (show δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5 ∨
        δ = 6 ∨ δ = 7 ∨ δ = 8 ∨ δ = 9 ∨ δ = 10 ∨ δ = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases cyc <;> cases oT' <;> cases oM' <;> cases sideRhs <;>
      simp [rawSideG, mkOrientedR3Side, emptyBase, mkSingleCrossing,
        refPortIn, crossingIsPos, diagramAllArcsFlat] at hIn ⊢

  have h_tail_b0 : ∀ (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
      ∃ δ < 12,
        (diagramAllArcsFlat (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = b0 ∧
        refPortIn (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = false ∧
        (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD
          (4 * (δ / 4) + (δ % 4 + 3) % 4) false = cRT ∧
        (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sT := by
    suffices hG : ∀ (cyc oT' oM' cTri' : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
        ∃ δ < 12,
          (diagramAllArcsFlat (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = b0 ∧
          refPortIn (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = false ∧
          (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD
            (4 * (δ / 4) + (δ % 4 + 3) % 4) false = (cTri' == oT') ∧
          (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sT by
      intro a0 a1 a2 m0 m1 m2 b0 b1 b2
      exact hG cycOrder oT oM cTri a0 a1 a2 m0 m1 m2 b0 b1 b2
    intro cyc oT' oM' cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2
    refine ⟨if (cyc == oT') then 4 + (if oT' then 1 else 3)
            else (if (cyc == (oT' == oM')) then 1 else 3), ?_, ?_, ?_, ?_, ?_⟩
    · cases cyc <;> cases oT' <;> cases oM' <;> decide
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> cases cTri' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl

  have h_tail_b1 : ∀ (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
      ∃ δ < 12,
        (diagramAllArcsFlat (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = b1 ∧
        refPortIn (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = false ∧
        (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD
          (4 * (δ / 4) + (δ % 4 + 3) % 4) false = cRM ∧
        (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sM := by
    suffices hG : ∀ (cyc oT' oM' cTri' : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
        ∃ δ < 12,
          (diagramAllArcsFlat (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = b1 ∧
          refPortIn (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = false ∧
          (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD
            (4 * (δ / 4) + (δ % 4 + 3) % 4) false = (cTri' != oM') ∧
          (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sM by
      intro a0 a1 a2 m0 m1 m2 b0 b1 b2
      exact hG cycOrder oT oM cTri a0 a1 a2 m0 m1 m2 b0 b1 b2
    intro cyc oT' oM' cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2
    refine ⟨if (cyc == oM') then 8 + (if oM' then 1 else 3) else 2,
            ?_, ?_, ?_, ?_, ?_⟩
    · cases cyc <;> cases oM' <;> decide
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> cases cTri' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl

  have h_tail_b2 : ∀ (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
      ∃ δ < 12,
        (diagramAllArcsFlat (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = b2 ∧
        refPortIn (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = false ∧
        (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD
          (4 * (δ / 4) + (δ % 4 + 3) % 4) false = cRB ∧
        (rawSide false a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sB := by
    suffices hG : ∀ (cyc oT' oM' cTri' : Bool) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ),
        ∃ δ < 12,
          (diagramAllArcsFlat (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings).getD δ 0 = b2 ∧
          refPortIn (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings δ = false ∧
          (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).cornerColor.getD
            (4 * (δ / 4) + (δ % 4 + 3) % 4) false = ((cTri' != cyc) == false) ∧
          (rawSideG cyc oT' oM' false cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2).portSurfComp.getD δ 0 = sB by
      intro a0 a1 a2 m0 m1 m2 b0 b1 b2
      exact hG cycOrder oT oM cTri a0 a1 a2 m0 m1 m2 b0 b1 b2
    intro cyc oT' oM' cTri' a0 a1 a2 m0 m1 m2 b0 b1 b2
    refine ⟨10, by decide, ?_, ?_, ?_, ?_⟩
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> cases cTri' <;> rfl
    · cases cyc <;> cases oT' <;> cases oM' <;> rfl

  
  
  
  have h_a_step : ∀ (B_cur : CheckerboardLink) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ)
      (t : ℕ) (cR_X : Bool) (s_X : ℕ) (a0'' a1'' a2'' : ℕ),
      B_cur.cornerColor.length = 4 * B_cur.crossings.length →
      B_cur.portSurfComp.length = 4 * B_cur.crossings.length →
      t ∈ [a0, a1, a2, b0, b1, b2, m0, m1, m2] →
      IsValidCheckerboardLink (mkSide B_cur false a0 a1 a2 m0 m1 m2 b0 b1 b2) →
      IsValidCheckerboardLink (mkSide B_cur true a0 a1 a2 m0 m1 m2 b0 b1 b2) →
      (let n := B_cur.crossings.length + 3
       let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
       ∀ sideRhs : Bool,
         ((rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings).map
           (replaceCr (2 * n) (2 * n + 2)) =
           (rawSide sideRhs a0'' a1'' a2'' (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings ∧
         ∃ δ < 12,
           (diagramAllArcsFlat (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings).getD δ 0 = 2 * n ∧
           refPortIn (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings δ = true ∧
           (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).cornerColor.getD δ false = cR_X ∧
           (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).portSurfComp.getD δ 0 = s_X) →
      let n := B_cur.crossings.length + 3
      let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
      let B_next : CheckerboardLink :=
        { B_cur with
          crossings := relabelCrossingArcs π B_cur.crossings ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)]
          cornerColor := B_cur.cornerColor ++ [!cR_X, cR_X, !cR_X, cR_X]
          portSurfComp := B_cur.portSurfComp ++ [s_X, s_X, s_X, s_X] }
      let A_next := mkSide B_next false a0'' a1'' a2'' (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)
      let D_next := mkSide B_next true a0'' a1'' a2'' (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)
      IsValidCheckerboardLink A_next ∧
      IsValidCheckerboardLink D_next ∧
      CheckerboardZeroMovie (mkSide B_cur false a0 a1 a2 m0 m1 m2 b0 b1 b2) A_next ∧
      CheckerboardZeroMovie (mkSide B_cur true a0 a1 a2 m0 m1 m2 b0 b1 b2) D_next ∧
      (∀ u ∈ [a0, a1, a2, b0, b1, b2, m0, m1, m2], π u ∈ Set.Icc 1 (2 * n)) := by
    intro B_cur a0 a1 a2 m0 m1 m2 b0 b1 b2 t cR_X s_X a0'' a1'' a2''
      hBCc hBSc ht_mem hValA hValD hTailSpec
    let k := B_cur.crossings.length
    let n := k + 3
    let A := mkSide B_cur false a0 a1 a2 m0 m1 m2 b0 b1 b2
    have hA_len : A.crossings.length = n := by
      dsimp only [A]; rw [h_mkSide_decomp]; simp [(h_raw_lens false a0 a1 a2 m0 m1 m2 b0 b1 b2).1, k, n]
    have h_mem_icc : ∀ u ∈ [a0, a1, a2, b0, b1, b2, m0, m1, m2], u ∈ Set.Icc 1 (2 * n) := by
      intro u hu
      have hm_tail := h_raw_mem_9 false a0 a1 a2 m0 m1 m2 b0 b1 b2 u hu
      have hm_A : u ∈ diagramAllArcsFlat A.crossings := by
        dsimp only [A]; rw [h_mkSide_decomp]; dsimp only
        rw [h_arcs_append]; exact List.mem_append_right _ hm_tail
      rw [← hA_len]
      exact (h_valid_mem_icc A hValA (by omega) u).mp hm_A
    have ht_icc : t ∈ Set.Icc 1 (2 * n) := h_mem_icc t ht_mem
    let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
    have hBij : Set.BijOn π (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) :=
      Equiv.bijOn_swap ht_icc ⟨by omega, le_refl _⟩
    have h_pi_icc : ∀ u ∈ [a0, a1, a2, b0, b1, b2, m0, m1, m2], π u ∈ Set.Icc 1 (2 * n) :=
      fun u hu => hBij.mapsTo (h_mem_icc u hu)
    
    let pre₁ := relabelCrossingArcs π B_cur.crossings
    have hpre₁_len : pre₁.length = k := by simp [pre₁, relabelCrossingArcs, k]
    obtain ⟨_, δL, hδL_lt, hδL_arc, hδL_in, _, _⟩ := hTailSpec false
    have hValA₁ : IsValidCheckerboardLink { A with crossings := relabelCrossingArcs π A.crossings } := by
      apply hRelabelVal A π hValA
      rw [hA_len]; exact hBij
    let T₁L := (rawSide false (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings
    have hA₁_cr : relabelCrossingArcs π A.crossings = pre₁ ++ T₁L := by
      dsimp only [A]; rw [h_mkSide_decomp]; dsimp only
      simp only [relabelCrossingArcs, List.map_append]
      congr 1
      exact h_raw_relabel π false a0 a1 a2 m0 m1 m2 b0 b1 b2
    have hT₁L_len : T₁L.length = 3 := (h_raw_lens false _ _ _ _ _ _ _ _ _).1
    have hpL_port := h_port_append_right pre₁ T₁L δL (by omega)
    rw [hpre₁_len] at hpL_port
    have hpEnt_A₁ : entryPortOfArc (relabelCrossingArcs π A.crossings) (2 * n) = 4 * k + δL := by
      have hent := h_entry_of_in { A with crossings := relabelCrossingArcs π A.crossings }
        (4 * k + δL) (2 * n) hValA₁
        (by dsimp only; rw [hA₁_cr]; simp [hpre₁_len, hT₁L_len]; omega)
        (by dsimp only; rw [hA₁_cr, hpL_port.1]; exact hδL_arc)
        (by dsimp only; rw [hA₁_cr, hpL_port.2]; exact hδL_in)
      exact hent
    have h_pre_noop : pre₁.map (replaceCr (2 * n) (2 * n + 2)) = pre₁ := by
      apply h_replaceCr_noop
      intro r hr j hj ⟨harc, hin⟩
      have hq_lt : 4 * r + j < 4 * k := by omega
      have hq_tot : 4 * r + j < 4 * (relabelCrossingArcs π A.crossings).length := by
        rw [hA₁_cr]; simp [hpre₁_len, hT₁L_len]; omega
      have hdiv : (4 * r + j) / 4 = r ∧ (4 * r + j) % 4 = j := by omega
      have hget : (relabelCrossingArcs π A.crossings)[(4 * r + j) / 4]'(by omega) = pre₁[r]'hr := by
        simp only [hdiv.1, hA₁_cr]; exact List.getElem_append_left hr
      have hq_arc : (diagramAllArcsFlat (relabelCrossingArcs π A.crossings)).getD (4 * r + j) 0 = 2 * n := by
        rw [h_arcs_getD _ _ hq_tot, hget, hdiv.2]; exact harc
      have hq_in : refPortIn (relabelCrossingArcs π A.crossings) (4 * r + j) = true := by
        rw [h_refPortIn_eq _ _ hq_tot, hget, hdiv.2]; exact hin
      have hent_q := h_entry_of_in { A with crossings := relabelCrossingArcs π A.crossings }
        (4 * r + j) (2 * n) hValA₁ hq_tot hq_arc hq_in
      dsimp only at hent_q
      rw [hpEnt_A₁] at hent_q
      omega
    
    have h_side : ∀ sideRhs : Bool,
        IsValidCheckerboardLink (mkSide B_cur sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2) →
        let B_next : CheckerboardLink :=
          { B_cur with
            crossings := pre₁ ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)]
            cornerColor := B_cur.cornerColor ++ [!cR_X, cR_X, !cR_X, cR_X]
            portSurfComp := B_cur.portSurfComp ++ [s_X, s_X, s_X, s_X] }
        let S_next := mkSide B_next sideRhs a0'' a1'' a2'' (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)
        IsValidCheckerboardLink S_next ∧
        CheckerboardZeroMovie (mkSide B_cur sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2) S_next := by
      intro sideRhs hValS
      let S := mkSide B_cur sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
      let raw0 := rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
      rcases hcr3 : raw0.crossings with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
      · have hS_cr : S.crossings = B_cur.crossings ++ [c₀, c₁, c₂] := by
          dsimp only [S]; rw [h_mkSide_decomp]; dsimp only; rw [← hcr3]
        have hS_cc : S.cornerColor = B_cur.cornerColor ++ raw0.cornerColor := by
          dsimp only [S]; rw [h_mkSide_decomp]
        have hS_sc : S.portSurfComp = B_cur.portSurfComp ++ raw0.portSurfComp := by
          dsimp only [S]; rw [h_mkSide_decomp]
        have ⟨hValBub, hMovBub⟩ := h_bubbleCurl3 S B_cur.crossings c₀ c₁ c₂
          B_cur.cornerColor raw0.cornerColor B_cur.portSurfComp raw0.portSurfComp t
          hValS hS_cr hS_cc hS_sc hBCc (h_raw_lens sideRhs _ _ _ _ _ _ _ _ _).2.1
          hBSc (h_raw_lens sideRhs _ _ _ _ _ _ _ _ _).2.2 ht_icc
        
        obtain ⟨hTailMap, δS, hδS_lt, hδS_arc, hδS_in, hδS_cc, hδS_sc⟩ := hTailSpec sideRhs
        have hS_len : S.crossings.length = n := by rw [hS_cr]; simp [k, n]
        have hValS₁ : IsValidCheckerboardLink { S with crossings := relabelCrossingArcs π S.crossings } := by
          apply hRelabelVal S π hValS; rw [hS_len]; exact hBij
        let T₁S := (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings
        have hS₁_cr : relabelCrossingArcs π S.crossings = pre₁ ++ T₁S := by
          rw [hS_cr, ← hcr3]; simp only [relabelCrossingArcs, List.map_append]
          congr 1; exact h_raw_relabel π sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
        have hT₁S_len : T₁S.length = 3 := (h_raw_lens sideRhs _ _ _ _ _ _ _ _ _).1
        have hpS_port := h_port_append_right pre₁ T₁S δS (by omega)
        rw [hpre₁_len] at hpS_port
        have hpEnt_S : entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n) = 4 * k + δS := by
          exact h_entry_of_in { S with crossings := relabelCrossingArcs π S.crossings }
            (4 * k + δS) (2 * n) hValS₁
            (by dsimp only; rw [hS₁_cr]; simp [hpre₁_len, hT₁S_len]; omega)
            (by dsimp only; rw [hS₁_cr, hpS_port.1]; exact hδS_arc)
            (by dsimp only; rw [hS₁_cr, hpS_port.2]; exact hδS_in)
        have hcR_eq : S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false = cR_X := by
          rw [hpEnt_S, hS_cc, h_getD_append_right _ _ (4 * k + δS) false (by omega)]
          have hsub : 4 * k + δS - B_cur.cornerColor.length = δS := by omega
          rw [hsub]
          have hcc_same : raw0.cornerColor =
              (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).cornerColor := rfl
          rw [hcc_same]; exact hδS_cc
        have hα_eq : S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0 = s_X := by
          rw [hpEnt_S, hS_sc, h_getD_append_right _ _ (4 * k + δS) 0 (by omega)]
          have hsub : 4 * k + δS - B_cur.portSurfComp.length = δS := by omega
          rw [hsub]
          have hsc_same : raw0.portSurfComp =
              (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).portSurfComp := rfl
          rw [hsc_same]; exact hδS_sc
        have htail_rep : (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2)) =
            (rawSide sideRhs a0'' a1'' a2'' (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings := by
          rw [← hcr3, h_raw_relabel]; exact hTailMap
        have hS'_eq :
            (let n := B_cur.crossings.length + 3
             let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
             let pEnt := entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)
             let cR := S.cornerColor.getD pEnt false
             let α := S.portSurfComp.getD pEnt 0
             { S with
               crossings := (relabelCrossingArcs π B_cur.crossings).map (replaceCr (2 * n) (2 * n + 2)) ++
                 [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)] ++
                 (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2))
               cornerColor := B_cur.cornerColor ++ [!cR, cR, !cR, cR] ++ raw0.cornerColor
               portSurfComp := B_cur.portSurfComp ++ [α, α, α, α] ++ raw0.portSurfComp }) =
            mkSide
              { B_cur with
                crossings := pre₁ ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)]
                cornerColor := B_cur.cornerColor ++ [!cR_X, cR_X, !cR_X, cR_X]
                portSurfComp := B_cur.portSurfComp ++ [s_X, s_X, s_X, s_X] }
              sideRhs a0'' a1'' a2'' (π m0) (π m1) (π m2) (π b0) (π b1) (π b2) := by
          dsimp only
          change { S with
            crossings := pre₁.map (replaceCr (2 * n) (2 * n + 2)) ++
              [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)] ++
              (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2))
            cornerColor := B_cur.cornerColor ++
              [!(S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false),
               S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false,
               !(S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false),
               S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false] ++
              raw0.cornerColor
            portSurfComp := B_cur.portSurfComp ++
              [S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0,
               S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0,
               S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0,
               S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0] ++
              raw0.portSurfComp } = _
          rw [h_pre_noop, htail_rep, hcR_eq, hα_eq, h_mkSide_decomp]
          dsimp only [S, mkSide, mkOrientedR3Side, mkSingleCrossing, raw0, rawSide, rawSideG, emptyBase]
        rw [hS'_eq] at hValBub hMovBub
        exact ⟨hValBub, hMovBub⟩
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
    obtain ⟨hVA', hMA'⟩ := h_side false hValA
    obtain ⟨hVD', hMD'⟩ := h_side true hValD
    exact ⟨hVA', hVD', hMA', hMD', h_pi_icc⟩

  
  have hL₁'_eq : L₁' = mkSide base false aT aM aB mT mM mB bT bM bB := by
    unfold mkOrientedR3Pair at hPair; exact (Prod.mk.inj hPair).1.symm
  have hL₂'_eq : L₂' = mkSide base true aT aM aB mT mM mB bT bM bB := by
    unfold mkOrientedR3Pair at hPair; exact (Prod.mk.inj hPair).2.symm
  have hValA₀ : IsValidCheckerboardLink (mkSide base false aT aM aB mT mM mB bT bM bB) := by
    rw [← hL₁'_eq]; exact hVal₁
  have hValD₀ : IsValidCheckerboardLink (mkSide base true aT aM aB mT mM mB bT bM bB) := by
    rw [← hL₂'_eq]; exact hVal₂

  have hNodupAM₀ : List.Nodup [aT, aM, aB, mT, mM, mB] := by
    rw [show [aT, aM, aB, mT, mM, mB] = [aT, aM, aB] ++ [mT, mM, mB] from rfl]
    refine List.Nodup.append hNodupA hNodupM ?_
    intro x hx hy
    have hm := (hFreshM x hy).2
    simp only [List.mem_cons] at hx hm
    tauto
  have hNodupBM₀ : List.Nodup [bT, bM, bB, mT, mM, mB] := by
    rw [show [bT, bM, bB, mT, mM, mB] = [bT, bM, bB] ++ [mT, mM, mB] from rfl]
    refine List.Nodup.append hNodupB hNodupM ?_
    intro x hx hy
    have hm := (hFreshM x hy).2
    simp only [List.mem_cons] at hx hm
    tauto

  
  let n₀ := base.crossings.length
  let ccHalf : List Bool := [!cRT, cRT, !cRT, cRT, !cRM, cRM, !cRM, cRM, !cRB, cRB, !cRB, cRB]
  let scHalf : List ℕ := [sT, sT, sT, sT, sM, sM, sM, sM, sB, sB, sB, sB]
  obtain ⟨baseCr₃, la₀_3, la₁_3, la₂_3, oa₀_3, oa₁_3, oa₂_3,
    a₃T, a₃M, a₃B, m₃T, m₃M, m₃B, b₃T, b₃M, b₃B,
    hbaseCr₃_len, hNodup9_3, hValA₃, hValD₃, hMov₁_3, hMov₂_3⟩ :
    ∃ (baseCr₃ : PlanarDiagram) (la₀_3 la₁_3 la₂_3 oa₀_3 oa₁_3 oa₂_3
        a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B : ℕ),
      let B₃ : CheckerboardLink :=
        { base with
          crossings := baseCr₃ ++ [(la₀_3, la₀_3, a₃T, oa₀_3, true),
            (la₁_3, la₁_3, a₃M, oa₁_3, true), (la₂_3, la₂_3, a₃B, oa₂_3, true)]
          cornerColor := base.cornerColor ++ ccHalf
          portSurfComp := base.portSurfComp ++ scHalf }
      baseCr₃.length = n₀ ∧
      List.Nodup [a₃T, a₃M, a₃B, b₃T, b₃M, b₃B, m₃T, m₃M, m₃B] ∧
      IsValidCheckerboardLink (mkSide B₃ false a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) ∧
      IsValidCheckerboardLink (mkSide B₃ true a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) ∧
      CheckerboardZeroMovie L₁' (mkSide B₃ false a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) ∧
      CheckerboardZeroMovie L₂' (mkSide B₃ true a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) := by
    let n₁ := n₀ + 3
    let π₁ : ℕ → ℕ := ⇑(Equiv.swap aT (2 * n₁))
    have hNodupAM₁_pre : List.Nodup [π₁ aT, π₁ aM, π₁ aB, π₁ mT, π₁ mM, π₁ mB] :=
      hNodupAM₀.map (Equiv.injective _)
    have haT_pi₁ : π₁ aT = 2 * n₁ := Equiv.swap_apply_left aT (2 * n₁)
    have hnot_a1 : 2 * n₁ ∉ [π₁ aM, π₁ aB, π₁ mT, π₁ mM, π₁ mB] := by
      have hcons := (List.nodup_cons.mp hNodupAM₁_pre).1
      rwa [haT_pi₁] at hcons
    let a₁T := 2 * n₁ + 2; let a₁M := π₁ aM; let a₁B := π₁ aB
    let m₁T := π₁ mT; let m₁M := π₁ mM; let m₁B := π₁ mB
    let b₁T := π₁ bT; let b₁M := π₁ bM; let b₁B := π₁ bB
    let B₁ : CheckerboardLink :=
      { base with
        crossings := relabelCrossingArcs π₁ base.crossings ++ [(2 * n₁ + 1, 2 * n₁ + 1, a₁T, 2 * n₁, true)]
        cornerColor := base.cornerColor ++ [!cRT, cRT, !cRT, cRT]
        portSurfComp := base.portSurfComp ++ [sT, sT, sT, sT] }
    obtain ⟨hValA₁, hValD₁, hMovA₀₁, hMovD₀₁, hIcc₁⟩ :=
      h_a_step base aT aM aB mT mM mB bT bM bB aT cRT sT a₁T a₁M a₁B
        hCcLen hScLen (by simp) hValA₀ hValD₀
        (fun sideRhs => by
          obtain ⟨hmap, δ, hδ, h1, h2, h3, h4⟩ :=
            h_tail_a0 sideRhs (π₁ aT) (π₁ aM) (π₁ aB) (π₁ mT) (π₁ mM) (π₁ mB)
              (π₁ bT) (π₁ bM) (π₁ bB) a₁T (by rw [haT_pi₁]; exact hnot_a1)
          have hrep : replaceCr (π₁ aT) a₁T = replaceCr (2 * n₁) a₁T := by rw [haT_pi₁]
          rw [hrep] at hmap
          exact ⟨hmap, δ, hδ, h1.trans haT_pi₁, h2, h3, h4⟩)
    have ha₁T_fresh : ∀ u ∈ [aM, aB, bT, bM, bB, mT, mM, mB], a₁T ≠ π₁ u := by
      intro u hu
      have hle := (hIcc₁ u (by simp at hu ⊢; tauto)).2
      dsimp [a₁T, n₁, n₀, π₁] at hle ⊢; omega
    have hNodupAM₁ : List.Nodup [a₁T, a₁M, a₁B, m₁T, m₁M, m₁B] := by
      rw [List.nodup_cons]
      refine ⟨?_, (List.nodup_cons.mp hNodupAM₁_pre).2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h)
      · exact ha₁T_fresh aM (by simp) h
      · exact ha₁T_fresh aB (by simp) h
      · exact ha₁T_fresh mT (by simp) h
      · exact ha₁T_fresh mM (by simp) h
      · exact ha₁T_fresh mB (by simp) h
    have hNodupBM₁ : List.Nodup [b₁T, b₁M, b₁B, m₁T, m₁M, m₁B] :=
      hNodupBM₀.map (Equiv.injective _)
    have ha₁T_not_b₁ : a₁T ∉ [b₁T, b₁M, b₁B] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact ha₁T_fresh bT (by simp) h
      · exact ha₁T_fresh bM (by simp) h
      · exact ha₁T_fresh bB (by simp) h
    have hB₁_len : B₁.crossings.length = n₀ + 1 := by simp [B₁, relabelCrossingArcs, n₀]
    have hB₁_cc : B₁.cornerColor.length = 4 * B₁.crossings.length := by
      rw [hB₁_len]; simp [B₁, hCcLen, n₀]; omega
    have hB₁_sc : B₁.portSurfComp.length = 4 * B₁.crossings.length := by
      rw [hB₁_len]; simp [B₁, hScLen, n₀]; omega
    let n₂ := B₁.crossings.length + 3
    let π₂ : ℕ → ℕ := ⇑(Equiv.swap a₁M (2 * n₂))
    have hNodupAM₂_pre : List.Nodup [π₂ a₁T, π₂ a₁M, π₂ a₁B, π₂ m₁T, π₂ m₁M, π₂ m₁B] :=
      hNodupAM₁.map (Equiv.injective _)
    have haM_pi₂ : π₂ a₁M = 2 * n₂ := Equiv.swap_apply_left a₁M (2 * n₂)
    have hnot_a2 : 2 * n₂ ∉ [π₂ a₁T, π₂ a₁B, π₂ m₁T, π₂ m₁M, π₂ m₁B] := by
      rw [List.nodup_cons, List.nodup_cons] at hNodupAM₂_pre
      rcases hNodupAM₂_pre with ⟨h_t, h_m, _⟩
      rw [haM_pi₂] at h_t h_m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h_t h_m ⊢
      rintro (h | h | h | h | h)
      · exact h_t (Or.inl h.symm)
      · exact h_m (Or.inl h)
      · exact h_m (Or.inr (Or.inl h))
      · exact h_m (Or.inr (Or.inr (Or.inl h)))
      · exact h_m (Or.inr (Or.inr (Or.inr h)))
    let a₂T := π₂ a₁T; let a₂M := 2 * n₂ + 2; let a₂B := π₂ a₁B
    let m₂T := π₂ m₁T; let m₂M := π₂ m₁M; let m₂B := π₂ m₁B
    let b₂T := π₂ b₁T; let b₂M := π₂ b₁M; let b₂B := π₂ b₁B
    let B₂ : CheckerboardLink :=
      { B₁ with
        crossings := relabelCrossingArcs π₂ B₁.crossings ++ [(2 * n₂ + 1, 2 * n₂ + 1, a₂M, 2 * n₂, true)]
        cornerColor := B₁.cornerColor ++ [!cRM, cRM, !cRM, cRM]
        portSurfComp := B₁.portSurfComp ++ [sM, sM, sM, sM] }
    obtain ⟨hValA₂, hValD₂, hMovA₁₂, hMovD₁₂, hIcc₂⟩ :=
      h_a_step B₁ a₁T a₁M a₁B m₁T m₁M m₁B b₁T b₁M b₁B a₁M cRM sM a₂T a₂M a₂B
        hB₁_cc hB₁_sc (by simp) hValA₁ hValD₁
        (fun sideRhs => by
          obtain ⟨hmap, δ, hδ, h1, h2, h3, h4⟩ :=
            h_tail_a1 sideRhs (π₂ a₁T) (π₂ a₁M) (π₂ a₁B) (π₂ m₁T) (π₂ m₁M) (π₂ m₁B)
              (π₂ b₁T) (π₂ b₁M) (π₂ b₁B) a₂M (by rw [haM_pi₂]; exact hnot_a2)
          have hrep : replaceCr (π₂ a₁M) a₂M = replaceCr (2 * n₂) a₂M := by rw [haM_pi₂]
          rw [hrep] at hmap
          exact ⟨hmap, δ, hδ, h1.trans haM_pi₂, h2, h3, h4⟩)
    have ha₂M_fresh : ∀ u ∈ [a₁T, a₁B, b₁T, b₁M, b₁B, m₁T, m₁M, m₁B], a₂M ≠ π₂ u := by
      intro u hu
      have hle := (hIcc₂ u (by simp at hu ⊢; tauto)).2
      dsimp [a₂M, n₂, π₂] at hle ⊢; omega
    have hNodupAM₂ : List.Nodup [a₂T, a₂M, a₂B, m₂T, m₂M, m₂B] := by
      rw [List.nodup_cons, List.nodup_cons] at hNodupAM₂_pre ⊢
      rcases hNodupAM₂_pre with ⟨h_t, _, h_rest⟩
      refine ⟨?_, ?_, h_rest⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_t ⊢
        rintro (h | h | h | h | h)
        · exact ha₂M_fresh a₁T (by simp) h.symm
        · exact h_t (Or.inr (Or.inl h))
        · exact h_t (Or.inr (Or.inr (Or.inl h)))
        · exact h_t (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact h_t (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h)
        · exact ha₂M_fresh a₁B (by simp) h
        · exact ha₂M_fresh m₁T (by simp) h
        · exact ha₂M_fresh m₁M (by simp) h
        · exact ha₂M_fresh m₁B (by simp) h
    have hNodupBM₂ : List.Nodup [b₂T, b₂M, b₂B, m₂T, m₂M, m₂B] :=
      hNodupBM₁.map (Equiv.injective _)
    have ha₂T_not_b₂ : a₂T ∉ [b₂T, b₂M, b₂B] := by
      intro hm; apply ha₁T_not_b₁
      simp only [List.mem_cons, List.not_mem_nil, or_false, a₂T, b₂T, b₂M, b₂B, π₂] at hm ⊢
      rcases hm with h | h | h
      · exact Or.inl ((Equiv.injective _) h)
      · exact Or.inr (Or.inl ((Equiv.injective _) h))
      · exact Or.inr (Or.inr ((Equiv.injective _) h))
    have ha₂M_not_b₂ : a₂M ∉ [b₂T, b₂M, b₂B] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact ha₂M_fresh b₁T (by simp) h
      · exact ha₂M_fresh b₁M (by simp) h
      · exact ha₂M_fresh b₁B (by simp) h
    have hB₂_len : B₂.crossings.length = n₀ + 2 := by simp [B₂, relabelCrossingArcs, hB₁_len]
    have hB₂_cc : B₂.cornerColor.length = 4 * B₂.crossings.length := by
      rw [hB₂_len]; simp [B₂, B₁, hCcLen, n₀]; omega
    have hB₂_sc : B₂.portSurfComp.length = 4 * B₂.crossings.length := by
      rw [hB₂_len]; simp [B₂, B₁, hScLen, n₀]; omega
    let n₃ := B₂.crossings.length + 3
    let π₃ : ℕ → ℕ := ⇑(Equiv.swap a₂B (2 * n₃))
    have hNodupAM₃_pre : List.Nodup [π₃ a₂T, π₃ a₂M, π₃ a₂B, π₃ m₂T, π₃ m₂M, π₃ m₂B] :=
      hNodupAM₂.map (Equiv.injective _)
    have haB_pi₃ : π₃ a₂B = 2 * n₃ := Equiv.swap_apply_left a₂B (2 * n₃)
    have hnot_a3 : 2 * n₃ ∉ [π₃ a₂T, π₃ a₂M, π₃ m₂T, π₃ m₂M, π₃ m₂B] := by
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hNodupAM₃_pre
      rcases hNodupAM₃_pre with ⟨h_t, h_m, h_b, _⟩
      rw [haB_pi₃] at h_t h_m h_b
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h_t h_m h_b ⊢
      rintro (h | h | h | h | h)
      · exact h_t (Or.inr (Or.inl h.symm))
      · exact h_m (Or.inl h.symm)
      · exact h_b (Or.inl h)
      · exact h_b (Or.inr (Or.inl h))
      · exact h_b (Or.inr (Or.inr h))
    let a₃T := π₃ a₂T; let a₃M := π₃ a₂M; let a₃B := 2 * n₃ + 2
    let m₃T := π₃ m₂T; let m₃M := π₃ m₂M; let m₃B := π₃ m₂B
    let b₃T := π₃ b₂T; let b₃M := π₃ b₂M; let b₃B := π₃ b₂B
    let B₃ : CheckerboardLink :=
      { B₂ with
        crossings := relabelCrossingArcs π₃ B₂.crossings ++ [(2 * n₃ + 1, 2 * n₃ + 1, a₃B, 2 * n₃, true)]
        cornerColor := B₂.cornerColor ++ [!cRB, cRB, !cRB, cRB]
        portSurfComp := B₂.portSurfComp ++ [sB, sB, sB, sB] }
    obtain ⟨hValA₃, hValD₃, hMovA₂₃, hMovD₂₃, hIcc₃⟩ :=
      h_a_step B₂ a₂T a₂M a₂B m₂T m₂M m₂B b₂T b₂M b₂B a₂B cRB sB a₃T a₃M a₃B
        hB₂_cc hB₂_sc (by simp) hValA₂ hValD₂
        (fun sideRhs => by
          obtain ⟨hmap, δ, hδ, h1, h2, h3, h4⟩ :=
            h_tail_a2 sideRhs (π₃ a₂T) (π₃ a₂M) (π₃ a₂B) (π₃ m₂T) (π₃ m₂M) (π₃ m₂B)
              (π₃ b₂T) (π₃ b₂M) (π₃ b₂B) a₃B (by rw [haB_pi₃]; exact hnot_a3)
          have hrep : replaceCr (π₃ a₂B) a₃B = replaceCr (2 * n₃) a₃B := by rw [haB_pi₃]
          rw [hrep] at hmap
          exact ⟨hmap, δ, hδ, h1.trans haB_pi₃, h2, h3, h4⟩)
    have ha₃B_fresh : ∀ u ∈ [a₂T, a₂M, b₂T, b₂M, b₂B, m₂T, m₂M, m₂B], a₃B ≠ π₃ u := by
      intro u hu
      have hle := (hIcc₃ u (by simp at hu ⊢; tauto)).2
      dsimp [a₃B, n₃, π₃] at hle ⊢; omega
    have hNodup9_3 : List.Nodup [a₃T, a₃M, a₃B, b₃T, b₃M, b₃B, m₃T, m₃M, m₃B] := by
      have hNodupBM₃ : List.Nodup [b₃T, b₃M, b₃B, m₃T, m₃M, m₃B] :=
        hNodupBM₂.map (Equiv.injective _)
      have ha₃T_not_b₃ : a₃T ∉ [b₃T, b₃M, b₃B] := by
        intro hm; apply ha₂T_not_b₂
        simp only [List.mem_cons, List.not_mem_nil, or_false, a₃T, b₃T, b₃M, b₃B, π₃] at hm ⊢
        rcases hm with h | h | h
        · exact Or.inl ((Equiv.injective _) h)
        · exact Or.inr (Or.inl ((Equiv.injective _) h))
        · exact Or.inr (Or.inr ((Equiv.injective _) h))
      have ha₃M_not_b₃ : a₃M ∉ [b₃T, b₃M, b₃B] := by
        intro hm; apply ha₂M_not_b₂
        simp only [List.mem_cons, List.not_mem_nil, or_false, a₃M, b₃T, b₃M, b₃B, π₃] at hm ⊢
        rcases hm with h | h | h
        · exact Or.inl ((Equiv.injective _) h)
        · exact Or.inr (Or.inl ((Equiv.injective _) h))
        · exact Or.inr (Or.inr ((Equiv.injective _) h))
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hNodupAM₃_pre
      rcases hNodupAM₃_pre with ⟨h_t, h_m, _, _⟩
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, hNodupBM₃⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_t ha₃T_not_b₃ ⊢
        rintro (h | h | h | h | h | h | h | h)
        · exact h_t (Or.inl h)
        · exact ha₃B_fresh a₂T (by simp) h.symm
        · exact ha₃T_not_b₃ (Or.inl h)
        · exact ha₃T_not_b₃ (Or.inr (Or.inl h))
        · exact ha₃T_not_b₃ (Or.inr (Or.inr h))
        · exact h_t (Or.inr (Or.inr (Or.inl h)))
        · exact h_t (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact h_t (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h_m ha₃M_not_b₃ ⊢
        rintro (h | h | h | h | h | h | h)
        · exact ha₃B_fresh a₂M (by simp) h.symm
        · exact ha₃M_not_b₃ (Or.inl h)
        · exact ha₃M_not_b₃ (Or.inr (Or.inl h))
        · exact ha₃M_not_b₃ (Or.inr (Or.inr h))
        · exact h_m (Or.inr (Or.inl h))
        · exact h_m (Or.inr (Or.inr (Or.inl h)))
        · exact h_m (Or.inr (Or.inr (Or.inr h)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h | h | h)
        · exact ha₃B_fresh b₂T (by simp) h
        · exact ha₃B_fresh b₂M (by simp) h
        · exact ha₃B_fresh b₂B (by simp) h
        · exact ha₃B_fresh m₂T (by simp) h
        · exact ha₃B_fresh m₂M (by simp) h
        · exact ha₃B_fresh m₂B (by simp) h
    let baseCr₃ := relabelCrossingArcs π₃ (relabelCrossingArcs π₂ (relabelCrossingArcs π₁ base.crossings))
    let la₀_3 := π₃ (π₂ (2 * n₁ + 1)); let oa₀_3 := π₃ (π₂ (2 * n₁))
    let la₁_3 := π₃ (2 * n₂ + 1);       let oa₁_3 := π₃ (2 * n₂)
    let la₂_3 := 2 * n₃ + 1;             let oa₂_3 := 2 * n₃
    have hB₃_eq : B₃ =
        { base with
          crossings := baseCr₃ ++ [(la₀_3, la₀_3, a₃T, oa₀_3, true),
            (la₁_3, la₁_3, a₃M, oa₁_3, true), (la₂_3, la₂_3, a₃B, oa₂_3, true)]
          cornerColor := base.cornerColor ++ ccHalf
          portSurfComp := base.portSurfComp ++ scHalf } := by
      simp [B₃, B₂, B₁, baseCr₃, relabelCrossingArcs, la₀_3, oa₀_3, la₁_3, oa₁_3, la₂_3, oa₂_3,
        a₃T, a₃M, a₃B, a₂T, ccHalf, scHalf, List.append_assoc]
    change IsValidCheckerboardLink (mkSide B₃ false a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) at hValA₃
    change IsValidCheckerboardLink (mkSide B₃ true a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) at hValD₃
    change CheckerboardZeroMovie _ (mkSide B₃ false a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) at hMovA₂₃
    change CheckerboardZeroMovie _ (mkSide B₃ true a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B) at hMovD₂₃
    rw [hB₃_eq] at hValA₃ hValD₃ hMovA₂₃ hMovD₂₃
    refine ⟨baseCr₃, la₀_3, la₁_3, la₂_3, oa₀_3, oa₁_3, oa₂_3,
      a₃T, a₃M, a₃B, m₃T, m₃M, m₃B, b₃T, b₃M, b₃B,
      by simp [baseCr₃, relabelCrossingArcs, n₀], hNodup9_3, hValA₃, hValD₃, ?_, ?_⟩
    · rw [hL₁'_eq]
      exact Relation.ReflTransGen.trans hMovA₀₁ (Relation.ReflTransGen.trans hMovA₁₂ hMovA₂₃)
    · rw [hL₂'_eq]
      exact Relation.ReflTransGen.trans hMovD₀₁ (Relation.ReflTransGen.trans hMovD₁₂ hMovD₂₃)
  let B₃ : CheckerboardLink :=
    { base with
      crossings := baseCr₃ ++ [(la₀_3, la₀_3, a₃T, oa₀_3, true),
        (la₁_3, la₁_3, a₃M, oa₁_3, true), (la₂_3, la₂_3, a₃B, oa₂_3, true)]
      cornerColor := base.cornerColor ++ ccHalf
      portSurfComp := base.portSurfComp ++ scHalf }
  have hB₃_cr : B₃.crossings = baseCr₃ ++
      [(la₀_3, la₀_3, a₃T, oa₀_3, true),
       (la₁_3, la₁_3, a₃M, oa₁_3, true),
       (la₂_3, la₂_3, a₃B, oa₂_3, true)] := rfl
  have hB₃_cc : B₃.cornerColor = base.cornerColor ++ ccHalf := rfl
  have hB₃_sc : B₃.portSurfComp = base.portSurfComp ++ scHalf := rfl

  
  
  
  have h_curl_count_ge_two : ∀ (pre : PlanarDiagram) (l u v : ℕ),
      (l, l, u, v, true) ∈ pre → 2 ≤ (diagramAllArcsFlat pre).count l := by
    intro pre l u v hmem
    induction pre with
    | nil => simp at hmem
    | cons c rest ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons]
        change 2 ≤ ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat rest).count l
        rw [List.count_append]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · dsimp only
          have hc2 : 2 ≤ ([l, l, u, v] : List ℕ).count l := by
            simp [List.count_cons]
          omega
        · have hr := ih hrest
          omega

  have h_b_step : ∀ (B_cur : CheckerboardLink) (a0 a1 a2 m0 m1 m2 b0 b1 b2 : ℕ)
      (t : ℕ) (cR_Y : Bool) (s_Y : ℕ),
      B_cur.cornerColor.length = 4 * B_cur.crossings.length →
      B_cur.portSurfComp.length = 4 * B_cur.crossings.length →
      List.Nodup [a0, a1, a2, b0, b1, b2, m0, m1, m2] →
      t ∈ [b0, b1, b2] →
      IsValidCheckerboardLink (mkSide B_cur false a0 a1 a2 m0 m1 m2 b0 b1 b2) →
      IsValidCheckerboardLink (mkSide B_cur true a0 a1 a2 m0 m1 m2 b0 b1 b2) →
      (let n := B_cur.crossings.length + 3
       let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
       ∃ δ < 12,
         (diagramAllArcsFlat (rawSide false (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings).getD δ 0 = 2 * n ∧
         refPortIn (rawSide false (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings δ = false ∧
         (rawSide false (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).cornerColor.getD
           (4 * (δ / 4) + (δ % 4 + 3) % 4) false = cR_Y ∧
         (rawSide false (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).portSurfComp.getD δ 0 = s_Y) →
      let n := B_cur.crossings.length + 3
      let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
      let B_next : CheckerboardLink :=
        { B_cur with
          crossings := (relabelCrossingArcs π B_cur.crossings).map (replaceCr (2 * n) (2 * n + 2)) ++
            [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)]
          cornerColor := B_cur.cornerColor ++ [!cR_Y, cR_Y, !cR_Y, cR_Y]
          portSurfComp := B_cur.portSurfComp ++ [s_Y, s_Y, s_Y, s_Y] }
      let A_next := mkSide B_next false (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)
      let D_next := mkSide B_next true (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)
      List.Nodup [π a0, π a1, π a2, π b0, π b1, π b2, π m0, π m1, π m2] ∧
      IsValidCheckerboardLink A_next ∧
      IsValidCheckerboardLink D_next ∧
      CheckerboardZeroMovie (mkSide B_cur false a0 a1 a2 m0 m1 m2 b0 b1 b2) A_next ∧
      CheckerboardZeroMovie (mkSide B_cur true a0 a1 a2 m0 m1 m2 b0 b1 b2) D_next ∧
      (∀ l u v : ℕ, (l, l, u, v, true) ∈ relabelCrossingArcs π B_cur.crossings →
        replaceCr (2 * n) (2 * n + 2) (l, l, u, v, true) =
          (l, l, u, if v == 2 * n then 2 * n + 2 else v, true)) := by
    intro B_cur a0 a1 a2 m0 m1 m2 b0 b1 b2 t cR_Y s_Y
      hBCc hBSc hNodup9 ht_b hValA hValD hOutSpec
    let k := B_cur.crossings.length
    let n := k + 3
    let A := mkSide B_cur false a0 a1 a2 m0 m1 m2 b0 b1 b2
    let D := mkSide B_cur true a0 a1 a2 m0 m1 m2 b0 b1 b2
    have hA_len : A.crossings.length = n := by
      dsimp only [A]; rw [h_mkSide_decomp]; simp [(h_raw_lens false a0 a1 a2 m0 m1 m2 b0 b1 b2).1, k, n]
    have hD_len : D.crossings.length = n := by
      dsimp only [D]; rw [h_mkSide_decomp]; simp [(h_raw_lens true a0 a1 a2 m0 m1 m2 b0 b1 b2).1, k, n]
    have ht_icc : t ∈ Set.Icc 1 (2 * n) := by
      have hm_tail := h_raw_mem_9 false a0 a1 a2 m0 m1 m2 b0 b1 b2 t
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_b
            rcases ht_b with rfl | rfl | rfl <;> simp)
      have hm_A : t ∈ diagramAllArcsFlat A.crossings := by
        dsimp only [A]; rw [h_mkSide_decomp]; dsimp only; rw [h_arcs_append]; exact List.mem_append_right _ hm_tail
      rw [← hA_len]; exact (h_valid_mem_icc A hValA (by omega) t).mp hm_A
    let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
    have hBij : Set.BijOn π (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) :=
      Equiv.bijOn_swap ht_icc ⟨by omega, le_refl _⟩
    have hNodup9' : List.Nodup [π a0, π a1, π a2, π b0, π b1, π b2, π m0, π m1, π m2] :=
      hNodup9.map (Equiv.injective _)
    have h2n_not_in6 : 2 * n ∉ [π a0, π a1, π a2, π m0, π m1, π m2] := by
      have h2n_b : 2 * n = π b0 ∨ 2 * n = π b1 ∨ 2 * n = π b2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_b
        rcases ht_b with rfl | rfl | rfl
        · exact Or.inl (Equiv.swap_apply_left _ _).symm
        · exact Or.inr (Or.inl (Equiv.swap_apply_left _ _).symm)
        · exact Or.inr (Or.inr (Equiv.swap_apply_left _ _).symm)
      have hnd := hNodup9'
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
      rcases hnd with ⟨h0, h1, h2, h3, h4, h5, _⟩
      rcases h2n_b with hb | hb | hb <;> rw [hb]
      · exact ⟨Ne.symm h0.2.2.1, Ne.symm h1.2.1, Ne.symm h2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
      · exact ⟨Ne.symm h0.2.2.2.1, Ne.symm h1.2.2.1, Ne.symm h2.2.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩
      · exact ⟨Ne.symm h0.2.2.2.2.1, Ne.symm h1.2.2.2.1, Ne.symm h2.2.2.1, h5.1, h5.2.1, h5.2.2⟩
    
    have h_tail_no_in : ∀ (sideRhs : Bool) (δ : ℕ), δ < 12 →
        ¬ ((diagramAllArcsFlat (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings).getD δ 0 = 2 * n ∧
           refPortIn (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings δ = true) := by
      intro sideRhs δ hδ ⟨harc, hin⟩
      have hmem := h_tail_in_mem sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2) δ hδ hin
      rw [harc] at hmem
      exact h2n_not_in6 hmem
    have h_tail_noop : ∀ sideRhs : Bool,
        ((rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings).map
          (replaceCr (2 * n) (2 * n + 2)) =
          (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings := by
      intro sideRhs
      let T := (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings
      have hT_len : T.length = 3 := (h_raw_lens sideRhs _ _ _ _ _ _ _ _ _).1
      apply h_replaceCr_noop
      intro r hr j hj ⟨harc, hin⟩
      change r < T.length at hr
      have hδ : 4 * r + j < 12 := by omega
      have hdiv : (4 * r + j) / 4 = r ∧ (4 * r + j) % 4 = j := by omega
      have ha_eq : (diagramAllArcsFlat T).getD (4 * r + j) 0 = 2 * n := by
        rw [h_arcs_getD T (4 * r + j) (by omega)]
        simpa [hdiv.1, hdiv.2] using harc
      have hi_eq : refPortIn T (4 * r + j) = true := by
        rw [h_refPortIn_eq T (4 * r + j) (by omega)]
        simpa [hdiv.1, hdiv.2] using hin
      exact h_tail_no_in sideRhs (4 * r + j) hδ ⟨ha_eq, hi_eq⟩
    
    let pre₁ := relabelCrossingArcs π B_cur.crossings
    have hpre₁_len : pre₁.length = k := by simp [pre₁, relabelCrossingArcs, k]
    let T₁L := (rawSide false (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings
    let T₁R := (rawSide true (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings
    have hT₁L_len : T₁L.length = 3 := (h_raw_lens false _ _ _ _ _ _ _ _ _).1
    have hT₁R_len : T₁R.length = 3 := (h_raw_lens true _ _ _ _ _ _ _ _ _).1
    have hA₁_cr : relabelCrossingArcs π A.crossings = pre₁ ++ T₁L := by
      dsimp only [A]; rw [h_mkSide_decomp]; dsimp only; simp only [relabelCrossingArcs, List.map_append]
      congr 1; exact h_raw_relabel π false a0 a1 a2 m0 m1 m2 b0 b1 b2
    have hD₁_cr : relabelCrossingArcs π D.crossings = pre₁ ++ T₁R := by
      dsimp only [D]; rw [h_mkSide_decomp]; dsimp only; simp only [relabelCrossingArcs, List.map_append]
      congr 1; exact h_raw_relabel π true a0 a1 a2 m0 m1 m2 b0 b1 b2
    have hValA₁ : IsValidCheckerboardLink { A with crossings := relabelCrossingArcs π A.crossings } := by
      apply hRelabelVal A π hValA; rw [hA_len]; exact hBij
    have hValD₁ : IsValidCheckerboardLink { D with crossings := relabelCrossingArcs π D.crossings } := by
      apply hRelabelVal D π hValD; rw [hD_len]; exact hBij
    obtain ⟨δ_out, hδ_lt, hδ_arc, hδ_out, hδ_cc, hδ_sc⟩ := hOutSpec
    have hp_out_port := h_port_append_right pre₁ T₁L δ_out (by omega)
    rw [hpre₁_len] at hp_out_port
    have hp_out_lt : 4 * k + δ_out < 4 * ({ A with crossings := relabelCrossingArcs π A.crossings } : CheckerboardLink).crossings.length := by
      dsimp only; rw [hA₁_cr]; simp [hpre₁_len, hT₁L_len]; omega
    obtain ⟨hp_in_lt, hp_in_arc, hp_in_in, hpEnt_A, hcb_A, hsc_A⟩ :=
      h_entry_of_out { A with crossings := relabelCrossingArcs π A.crossings }
        (4 * k + δ_out) (2 * n) hValA₁ hp_out_lt
        (by dsimp only; rw [hA₁_cr, hp_out_port.1]; exact hδ_arc)
        (by dsimp only; rw [hA₁_cr, hp_out_port.2]; exact hδ_out)
    dsimp only at hp_in_lt hp_in_arc hp_in_in hpEnt_A hcb_A hsc_A
    let p_in := sigmaArcFlat (relabelCrossingArcs π A.crossings) (4 * k + δ_out)
    have hlen_rel_A : (relabelCrossingArcs π A.crossings).length = k + 3 := by
      rw [hA₁_cr]; simp [hpre₁_len, hT₁L_len]
    have hp_in_lt_4k : p_in < 4 * k := by
      by_contra hge
      have h4n : p_in < 4 * k + 12 := by
        dsimp only [p_in]; omega
      have hδ_in : p_in - 4 * k < 12 := by omega
      have hp_eq : 4 * k + (p_in - 4 * k) = p_in := by omega
      have hport := h_port_append_right pre₁ T₁L (p_in - 4 * k) (by omega)
      rw [hpre₁_len, hp_eq, ← hA₁_cr] at hport
      exact h_tail_no_in false (p_in - 4 * k) hδ_in
        ⟨hport.1.symm.trans hp_in_arc, hport.2.symm.trans hp_in_in⟩
    
    have hpEnt_D : entryPortOfArc (relabelCrossingArcs π D.crossings) (2 * n) = p_in := by
      have hp_D_tot : p_in < 4 * (relabelCrossingArcs π D.crossings).length := by
        rw [hD₁_cr]; simp [hpre₁_len, hT₁R_len]; omega
      have hp_A_tot : p_in < 4 * (relabelCrossingArcs π A.crossings).length := hp_in_lt
      have hr_pre : p_in / 4 < pre₁.length := by omega
      have hgetA : (relabelCrossingArcs π A.crossings)[p_in / 4]'(by omega) = pre₁[p_in / 4]'hr_pre := by
        simp only [hA₁_cr]; exact List.getElem_append_left hr_pre
      have hgetD : (relabelCrossingArcs π D.crossings)[p_in / 4]'(by omega) = pre₁[p_in / 4]'hr_pre := by
        simp only [hD₁_cr]; exact List.getElem_append_left hr_pre
      have harc_D : (diagramAllArcsFlat (relabelCrossingArcs π D.crossings)).getD p_in 0 = 2 * n := by
        rw [h_arcs_getD _ _ hp_D_tot, hgetD, ← hgetA, ← h_arcs_getD _ _ hp_A_tot]
        exact hp_in_arc
      have hin_D : refPortIn (relabelCrossingArcs π D.crossings) p_in = true := by
        rw [h_refPortIn_eq _ _ hp_D_tot, hgetD, ← hgetA, ← h_refPortIn_eq _ _ hp_A_tot]
        exact hp_in_in
      exact h_entry_of_in { D with crossings := relabelCrossingArcs π D.crossings }
        p_in (2 * n) hValD₁ hp_D_tot harc_D hin_D
    
    have hB_cc_p_in : B_cur.cornerColor.getD p_in false = cR_Y := by
      have h1 : A.cornerColor.getD p_in false = B_cur.cornerColor.getD p_in false := by
        dsimp only [A]; rw [h_mkSide_decomp]; dsimp only
        exact h_getD_append_left _ _ p_in false (by omega)
      rw [← h1, hcb_A]; dsimp only [A]; rw [h_mkSide_decomp]; dsimp only
      have h_off : 4 * ((4 * k + δ_out) / 4) + ((4 * k + δ_out) % 4 + 3) % 4 =
          4 * k + (4 * (δ_out / 4) + (δ_out % 4 + 3) % 4) := by
        have hd : (4 * k + δ_out) / 4 = k + δ_out / 4 := by omega
        have hm : (4 * k + δ_out) % 4 = δ_out % 4 := by omega
        rw [hd, hm]; omega
      rw [h_off, h_getD_append_right _ _ _ false (by omega)]
      have hsub : 4 * k + (4 * (δ_out / 4) + (δ_out % 4 + 3) % 4) - B_cur.cornerColor.length =
          4 * (δ_out / 4) + (δ_out % 4 + 3) % 4 := by omega
      rw [hsub]; exact hδ_cc
    have hB_sc_p_in : B_cur.portSurfComp.getD p_in 0 = s_Y := by
      have h1 : A.portSurfComp.getD p_in 0 = B_cur.portSurfComp.getD p_in 0 := by
        dsimp only [A]; rw [h_mkSide_decomp]; dsimp only
        exact h_getD_append_left _ _ p_in 0 (by omega)
      rw [← h1, hsc_A]; dsimp only [A]; rw [h_mkSide_decomp]; dsimp only
      rw [h_getD_append_right _ _ (4 * k + δ_out) 0 (by omega)]
      have hsub : 4 * k + δ_out - B_cur.portSurfComp.length = δ_out := by omega
      rw [hsub]; exact hδ_sc
    
    have h_curl_rep : ∀ l u v : ℕ, (l, l, u, v, true) ∈ pre₁ →
        replaceCr (2 * n) (2 * n + 2) (l, l, u, v, true) =
          (l, l, u, if v == 2 * n then 2 * n + 2 else v, true) := by
      intro l u v hmem
      have hl_ne : l ≠ 2 * n := by
        intro heq; subst heq
        have hc_pre := h_curl_count_ge_two pre₁ (2 * n) u v hmem
        have hm_tail : 2 * n ∈ diagramAllArcsFlat T₁L := by
          have hd : δ_out < (diagramAllArcsFlat T₁L).length := by rw [h_arcs_len, hT₁L_len]; omega
          rw [← hδ_arc, List.getD_eq_getElem _ 0 hd]
          exact List.getElem_mem hd
        have hc_tail : 1 ≤ (diagramAllArcsFlat T₁L).count (2 * n) :=
          Nat.succ_le_of_lt (List.count_pos_iff.mpr hm_tail)
        have hc_tot := h_valid_count { A with crossings := relabelCrossingArcs π A.crossings }
          hValA₁ (by dsimp only; omega) (2 * n)
        dsimp only at hc_tot
        have hlen_A₁ : (relabelCrossingArcs π A.crossings).length = n := by
          rw [hA₁_cr]; simp [hpre₁_len, hT₁L_len, n]
        rw [hlen_A₁, if_pos (by omega)] at hc_tot
        rw [hA₁_cr, h_arcs_append, List.count_append] at hc_tot
        omega
      have el : (l == 2 * n) = false := beq_false_of_ne hl_ne
      dsimp only [replaceCr, crRefIn]
      simp [el]
    
    have h_side : ∀ sideRhs : Bool,
        IsValidCheckerboardLink (mkSide B_cur sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2) →
        entryPortOfArc (relabelCrossingArcs π (mkSide B_cur sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).crossings) (2 * n) = p_in →
        let B_next : CheckerboardLink :=
          { B_cur with
            crossings := pre₁.map (replaceCr (2 * n) (2 * n + 2)) ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)]
            cornerColor := B_cur.cornerColor ++ [!cR_Y, cR_Y, !cR_Y, cR_Y]
            portSurfComp := B_cur.portSurfComp ++ [s_Y, s_Y, s_Y, s_Y] }
        let S_next := mkSide B_next sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)
        IsValidCheckerboardLink S_next ∧
        CheckerboardZeroMovie (mkSide B_cur sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2) S_next := by
      intro sideRhs hValS hpEnt_S
      let S := mkSide B_cur sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
      let raw0 := rawSide sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2
      rcases hcr3 : raw0.crossings with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
      · have hS_cr : S.crossings = B_cur.crossings ++ [c₀, c₁, c₂] := by
          dsimp only [S]; rw [h_mkSide_decomp]; dsimp only; rw [← hcr3]
        have hS_cc : S.cornerColor = B_cur.cornerColor ++ raw0.cornerColor := by
          dsimp only [S]; rw [h_mkSide_decomp]
        have hS_sc : S.portSurfComp = B_cur.portSurfComp ++ raw0.portSurfComp := by
          dsimp only [S]; rw [h_mkSide_decomp]
        have ⟨hValBub, hMovBub⟩ := h_bubbleCurl3 S B_cur.crossings c₀ c₁ c₂
          B_cur.cornerColor raw0.cornerColor B_cur.portSurfComp raw0.portSurfComp t
          hValS hS_cr hS_cc hS_sc hBCc (h_raw_lens sideRhs _ _ _ _ _ _ _ _ _).2.1
          hBSc (h_raw_lens sideRhs _ _ _ _ _ _ _ _ _).2.2 ht_icc
        have hcR_eq : S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false = cR_Y := by
          rw [hpEnt_S, hS_cc, h_getD_append_left _ _ p_in false (by omega)]
          exact hB_cc_p_in
        have hα_eq : S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0 = s_Y := by
          rw [hpEnt_S, hS_sc, h_getD_append_left _ _ p_in 0 (by omega)]
          exact hB_sc_p_in
        have htail_rep : (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2)) =
            (rawSide sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2)).crossings := by
          rw [← hcr3, h_raw_relabel]; exact h_tail_noop sideRhs
        have hS'_eq :
            (let n := B_cur.crossings.length + 3
             let π : ℕ → ℕ := ⇑(Equiv.swap t (2 * n))
             let pEnt := entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)
             let cR := S.cornerColor.getD pEnt false
             let α := S.portSurfComp.getD pEnt 0
             { S with
               crossings := (relabelCrossingArcs π B_cur.crossings).map (replaceCr (2 * n) (2 * n + 2)) ++
                 [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)] ++
                 (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2))
               cornerColor := B_cur.cornerColor ++ [!cR, cR, !cR, cR] ++ raw0.cornerColor
               portSurfComp := B_cur.portSurfComp ++ [α, α, α, α] ++ raw0.portSurfComp }) =
            mkSide
              { B_cur with
                crossings := pre₁.map (replaceCr (2 * n) (2 * n + 2)) ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)]
                cornerColor := B_cur.cornerColor ++ [!cR_Y, cR_Y, !cR_Y, cR_Y]
                portSurfComp := B_cur.portSurfComp ++ [s_Y, s_Y, s_Y, s_Y] }
              sideRhs (π a0) (π a1) (π a2) (π m0) (π m1) (π m2) (π b0) (π b1) (π b2) := by
          dsimp only
          change { S with
            crossings := pre₁.map (replaceCr (2 * n) (2 * n + 2)) ++
              [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)] ++
              (relabelCrossingArcs π [c₀, c₁, c₂]).map (replaceCr (2 * n) (2 * n + 2))
            cornerColor := B_cur.cornerColor ++
              [!(S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false),
               S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false,
               !(S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false),
               S.cornerColor.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) false] ++
              raw0.cornerColor
            portSurfComp := B_cur.portSurfComp ++
              [S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0,
               S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0,
               S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0,
               S.portSurfComp.getD (entryPortOfArc (relabelCrossingArcs π S.crossings) (2 * n)) 0] ++
              raw0.portSurfComp } = _
          rw [htail_rep, hcR_eq, hα_eq, h_mkSide_decomp]
          dsimp only [S, mkSide, mkOrientedR3Side, mkSingleCrossing, raw0, rawSide, rawSideG, emptyBase]
        rw [hS'_eq] at hValBub hMovBub
        exact ⟨hValBub, hMovBub⟩
      · have hl := (h_raw_lens sideRhs a0 a1 a2 m0 m1 m2 b0 b1 b2).1; simp [raw0, hcr3] at hl
    obtain ⟨hVA', hMA'⟩ := h_side false hValA hpEnt_A
    obtain ⟨hVD', hMD'⟩ := h_side true hValD hpEnt_D
    exact ⟨hNodup9', hVA', hVD', hMA', hMD', h_curl_rep⟩

  
  obtain ⟨baseCr₆, la₀, la₁, la₂, oa₀, oa₁, oa₂, lb₀, lb₁, lb₂, ob₀, ob₁, ob₂,
    a₆T, a₆M, a₆B, m₆T, m₆M, m₆B, b₆T, b₆M, b₆B,
    hbaseCr₆_len, hS₉_nodup, hValA₆, hValD₆, hMov₁_6, hMov₂_6⟩ :
    ∃ (baseCr₆ : PlanarDiagram)
      (la₀ la₁ la₂ oa₀ oa₁ oa₂ lb₀ lb₁ lb₂ ob₀ ob₁ ob₂
       a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B : ℕ),
      let curlACr₆ : PlanarDiagram :=
        [(la₀, la₀, a₆T, oa₀, true), (la₁, la₁, a₆M, oa₁, true), (la₂, la₂, a₆B, oa₂, true)]
      let curlBCr₆ : PlanarDiagram :=
        [(lb₀, lb₀, ob₀, b₆T, true), (lb₁, lb₁, ob₁, b₆M, true), (lb₂, lb₂, ob₂, b₆B, true)]
      let B₆ : CheckerboardLink :=
        { base with
          crossings := baseCr₆ ++ curlACr₆ ++ curlBCr₆
          cornerColor := base.cornerColor ++ ccHalf ++ ccHalf
          portSurfComp := base.portSurfComp ++ scHalf ++ scHalf }
      baseCr₆.length = n₀ ∧
      List.Nodup [a₆T, a₆M, a₆B, b₆T, b₆M, b₆B, m₆T, m₆M, m₆B] ∧
      IsValidCheckerboardLink (mkSide B₆ false a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) ∧
      IsValidCheckerboardLink (mkSide B₆ true a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) ∧
      CheckerboardZeroMovie L₁' (mkSide B₆ false a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) ∧
      CheckerboardZeroMovie L₂' (mkSide B₆ true a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) := by
    have hB₃_len : B₃.crossings.length = n₀ + 3 := by rw [hB₃_cr]; simp [hbaseCr₃_len]
    have hB₃_cc_len : B₃.cornerColor.length = 4 * B₃.crossings.length := by
      rw [hB₃_cc, hB₃_len]; simp [ccHalf, hCcLen, n₀]; omega
    have hB₃_sc_len : B₃.portSurfComp.length = 4 * B₃.crossings.length := by
      rw [hB₃_sc, hB₃_len]; simp [scHalf, hScLen, n₀]; omega
    let n₄ := B₃.crossings.length + 3
    let π₄ : ℕ → ℕ := ⇑(Equiv.swap b₃T (2 * n₄))
    obtain ⟨hNodup9_4, hValA₄, hValD₄, hMovA₃₄, hMovD₃₄, hCurl₄⟩ :=
      h_b_step B₃ a₃T a₃M a₃B m₃T m₃M m₃B b₃T b₃M b₃B b₃T cRT sT
        hB₃_cc_len hB₃_sc_len hNodup9_3 (by simp) hValA₃ hValD₃
        (by
          dsimp only
          obtain ⟨δ, hδ, h1, h2, h3, h4⟩ :=
            h_tail_b0 (π₄ a₃T) (π₄ a₃M) (π₄ a₃B) (π₄ m₃T) (π₄ m₃M) (π₄ m₃B)
              (π₄ b₃T) (π₄ b₃M) (π₄ b₃B)
          exact ⟨δ, hδ, h1.trans (Equiv.swap_apply_left _ _), h2, h3, h4⟩)
    let a₄T := π₄ a₃T; let a₄M := π₄ a₃M; let a₄B := π₄ a₃B
    let m₄T := π₄ m₃T; let m₄M := π₄ m₃M; let m₄B := π₄ m₃B
    let b₄T := π₄ b₃T; let b₄M := π₄ b₃M; let b₄B := π₄ b₃B
    let baseCr₄ := (relabelCrossingArcs π₄ baseCr₃).map (replaceCr (2 * n₄) (2 * n₄ + 2))
    let la₀_4 := π₄ la₀_3; let oa₀_4 := if π₄ oa₀_3 == 2 * n₄ then 2 * n₄ + 2 else π₄ oa₀_3
    let la₁_4 := π₄ la₁_3; let oa₁_4 := if π₄ oa₁_3 == 2 * n₄ then 2 * n₄ + 2 else π₄ oa₁_3
    let la₂_4 := π₄ la₂_3; let oa₂_4 := if π₄ oa₂_3 == 2 * n₄ then 2 * n₄ + 2 else π₄ oa₂_3
    let lb₀_4 := 2 * n₄ + 1; let ob₀_4 := 2 * n₄ + 2
    let B₄ : CheckerboardLink :=
      { B₃ with
        crossings := (relabelCrossingArcs π₄ B₃.crossings).map (replaceCr (2 * n₄) (2 * n₄ + 2)) ++
          [(2 * n₄ + 1, 2 * n₄ + 1, 2 * n₄ + 2, 2 * n₄, true)]
        cornerColor := B₃.cornerColor ++ [!cRT, cRT, !cRT, cRT]
        portSurfComp := B₃.portSurfComp ++ [sT, sT, sT, sT] }
    have hB₄_cr : B₄.crossings = baseCr₄ ++
        [(la₀_4, la₀_4, a₄T, oa₀_4, true),
         (la₁_4, la₁_4, a₄M, oa₁_4, true),
         (la₂_4, la₂_4, a₄B, oa₂_4, true),
         (lb₀_4, lb₀_4, ob₀_4, b₄T, true)] := by
      dsimp only [B₄]
      have hrel_B₃ : relabelCrossingArcs π₄ B₃.crossings =
          relabelCrossingArcs π₄ baseCr₃ ++
          [(la₀_4, la₀_4, a₄T, π₄ oa₀_3, true),
           (la₁_4, la₁_4, a₄M, π₄ oa₁_3, true),
           (la₂_4, la₂_4, a₄B, π₄ oa₂_3, true)] := by
        rw [hB₃_cr]; simp [relabelCrossingArcs, la₀_4, la₁_4, la₂_4, a₄T, a₄M, a₄B]
      have hc0 : replaceCr (2 * n₄) (2 * n₄ + 2) (la₀_4, la₀_4, a₄T, π₄ oa₀_3, true) =
          (la₀_4, la₀_4, a₄T, oa₀_4, true) := hCurl₄ la₀_4 a₄T (π₄ oa₀_3) (by rw [hrel_B₃]; simp)
      have hc1 : replaceCr (2 * n₄) (2 * n₄ + 2) (la₁_4, la₁_4, a₄M, π₄ oa₁_3, true) =
          (la₁_4, la₁_4, a₄M, oa₁_4, true) := hCurl₄ la₁_4 a₄M (π₄ oa₁_3) (by rw [hrel_B₃]; simp)
      have hc2 : replaceCr (2 * n₄) (2 * n₄ + 2) (la₂_4, la₂_4, a₄B, π₄ oa₂_3, true) =
          (la₂_4, la₂_4, a₄B, oa₂_4, true) := hCurl₄ la₂_4 a₄B (π₄ oa₂_3) (by rw [hrel_B₃]; simp)
      have hb4T : 2 * n₄ = b₄T := (Equiv.swap_apply_left b₃T (2 * n₄)).symm
      rw [hrel_B₃, List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [hc0, hc1, hc2]
      change baseCr₄ ++ [(la₀_4, la₀_4, a₄T, oa₀_4, true), (la₁_4, la₁_4, a₄M, oa₁_4, true),
        (la₂_4, la₂_4, a₄B, oa₂_4, true)] ++ [(lb₀_4, lb₀_4, ob₀_4, 2 * n₄, true)] = _
      rw [hb4T]
      simp [List.append_assoc]
    have hbaseCr₄_len : baseCr₄.length = n₀ := by simp [baseCr₄, relabelCrossingArcs, hbaseCr₃_len]
    have hB₄_len : B₄.crossings.length = n₀ + 4 := by rw [hB₄_cr]; simp [hbaseCr₄_len]
    have hB₄_cc_len : B₄.cornerColor.length = 4 * B₄.crossings.length := by
      dsimp [B₄]; rw [hB₃_cc, hB₄_len]; simp [ccHalf, hCcLen, n₀]; omega
    have hB₄_sc_len : B₄.portSurfComp.length = 4 * B₄.crossings.length := by
      dsimp [B₄]; rw [hB₃_sc, hB₄_len]; simp [scHalf, hScLen, n₀]; omega
    let n₅ := B₄.crossings.length + 3
    let π₅ : ℕ → ℕ := ⇑(Equiv.swap b₄M (2 * n₅))
    obtain ⟨hNodup9_5, hValA₅, hValD₅, hMovA₄₅, hMovD₄₅, hCurl₅⟩ :=
      h_b_step B₄ a₄T a₄M a₄B m₄T m₄M m₄B b₄T b₄M b₄B b₄M cRM sM
        hB₄_cc_len hB₄_sc_len hNodup9_4 (by simp) hValA₄ hValD₄
        (by
          dsimp only
          obtain ⟨δ, hδ, h1, h2, h3, h4⟩ :=
            h_tail_b1 (π₅ a₄T) (π₅ a₄M) (π₅ a₄B) (π₅ m₄T) (π₅ m₄M) (π₅ m₄B)
              (π₅ b₄T) (π₅ b₄M) (π₅ b₄B)
          exact ⟨δ, hδ, h1.trans (Equiv.swap_apply_left _ _), h2, h3, h4⟩)
    let a₅T := π₅ a₄T; let a₅M := π₅ a₄M; let a₅B := π₅ a₄B
    let m₅T := π₅ m₄T; let m₅M := π₅ m₄M; let m₅B := π₅ m₄B
    let b₅T := π₅ b₄T; let b₅M := π₅ b₄M; let b₅B := π₅ b₄B
    let baseCr₅ := (relabelCrossingArcs π₅ baseCr₄).map (replaceCr (2 * n₅) (2 * n₅ + 2))
    let la₀_5 := π₅ la₀_4; let oa₀_5 := if π₅ oa₀_4 == 2 * n₅ then 2 * n₅ + 2 else π₅ oa₀_4
    let la₁_5 := π₅ la₁_4; let oa₁_5 := if π₅ oa₁_4 == 2 * n₅ then 2 * n₅ + 2 else π₅ oa₁_4
    let la₂_5 := π₅ la₂_4; let oa₂_5 := if π₅ oa₂_4 == 2 * n₅ then 2 * n₅ + 2 else π₅ oa₂_4
    let lb₀_5 := π₅ lb₀_4; let ob₀_5 := π₅ ob₀_4
    let lb₁_5 := 2 * n₅ + 1; let ob₁_5 := 2 * n₅ + 2
    let B₅ : CheckerboardLink :=
      { B₄ with
        crossings := (relabelCrossingArcs π₅ B₄.crossings).map (replaceCr (2 * n₅) (2 * n₅ + 2)) ++
          [(2 * n₅ + 1, 2 * n₅ + 1, 2 * n₅ + 2, 2 * n₅, true)]
        cornerColor := B₄.cornerColor ++ [!cRM, cRM, !cRM, cRM]
        portSurfComp := B₄.portSurfComp ++ [sM, sM, sM, sM] }
    have hB₅_cr : B₅.crossings = baseCr₅ ++
        [(la₀_5, la₀_5, a₅T, oa₀_5, true),
         (la₁_5, la₁_5, a₅M, oa₁_5, true),
         (la₂_5, la₂_5, a₅B, oa₂_5, true),
         (lb₀_5, lb₀_5, ob₀_5, b₅T, true),
         (lb₁_5, lb₁_5, ob₁_5, b₅M, true)] := by
      dsimp only [B₅]
      have hrel_B₄ : relabelCrossingArcs π₅ B₄.crossings =
          relabelCrossingArcs π₅ baseCr₄ ++
          [(la₀_5, la₀_5, a₅T, π₅ oa₀_4, true),
           (la₁_5, la₁_5, a₅M, π₅ oa₁_4, true),
           (la₂_5, la₂_5, a₅B, π₅ oa₂_4, true),
           (lb₀_5, lb₀_5, ob₀_5, b₅T, true)] := by
        rw [hB₄_cr]; simp [relabelCrossingArcs, la₀_5, la₁_5, la₂_5, lb₀_5, ob₀_5, a₅T, a₅M, a₅B, b₅T]
      have hc0 : replaceCr (2 * n₅) (2 * n₅ + 2) (la₀_5, la₀_5, a₅T, π₅ oa₀_4, true) =
          (la₀_5, la₀_5, a₅T, oa₀_5, true) := hCurl₅ la₀_5 a₅T (π₅ oa₀_4) (by rw [hrel_B₄]; simp)
      have hc1 : replaceCr (2 * n₅) (2 * n₅ + 2) (la₁_5, la₁_5, a₅M, π₅ oa₁_4, true) =
          (la₁_5, la₁_5, a₅M, oa₁_5, true) := hCurl₅ la₁_5 a₅M (π₅ oa₁_4) (by rw [hrel_B₄]; simp)
      have hc2 : replaceCr (2 * n₅) (2 * n₅ + 2) (la₂_5, la₂_5, a₅B, π₅ oa₂_4, true) =
          (la₂_5, la₂_5, a₅B, oa₂_5, true) := hCurl₅ la₂_5 a₅B (π₅ oa₂_4) (by rw [hrel_B₄]; simp)
      have hcb0_raw := hCurl₅ lb₀_5 ob₀_5 b₅T (by rw [hrel_B₄]; simp)
      have hb5M_eq : π₅ b₄M = 2 * n₅ := Equiv.swap_apply_left b₄M (2 * n₅)
      have hb5T_ne : (b₅T == 2 * n₅) = false := by
        apply beq_false_of_ne
        have hnd := hNodup9_5
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨_, _, _, hbT_not, _⟩
        simp only [List.mem_cons] at hbT_not
        rw [← hb5M_eq]
        exact fun heq => hbT_not (Or.inl heq)
      have hcb0 : replaceCr (2 * n₅) (2 * n₅ + 2) (lb₀_5, lb₀_5, ob₀_5, b₅T, true) =
          (lb₀_5, lb₀_5, ob₀_5, b₅T, true) := by
        change replaceCr (2 * n₅) (2 * n₅ + 2) _ = _ at hcb0_raw
        rw [hb5T_ne] at hcb0_raw
        simpa using hcb0_raw
      rw [hrel_B₄, List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [hc0, hc1, hc2, hcb0]
      change baseCr₅ ++ [(la₀_5, la₀_5, a₅T, oa₀_5, true), (la₁_5, la₁_5, a₅M, oa₁_5, true),
        (la₂_5, la₂_5, a₅B, oa₂_5, true), (lb₀_5, lb₀_5, ob₀_5, b₅T, true)] ++
        [(lb₁_5, lb₁_5, ob₁_5, 2 * n₅, true)] = _
      rw [← hb5M_eq]
      simp [b₅M, List.append_assoc]
    have hbaseCr₅_len : baseCr₅.length = n₀ := by simp [baseCr₅, relabelCrossingArcs, hbaseCr₄_len]
    have hB₅_len : B₅.crossings.length = n₀ + 5 := by rw [hB₅_cr]; simp [hbaseCr₅_len]
    have hB₅_cc_len : B₅.cornerColor.length = 4 * B₅.crossings.length := by
      dsimp [B₅, B₄]; rw [hB₃_cc, hB₅_len]; simp [ccHalf, hCcLen, n₀]; omega
    have hB₅_sc_len : B₅.portSurfComp.length = 4 * B₅.crossings.length := by
      dsimp [B₅, B₄]; rw [hB₃_sc, hB₅_len]; simp [scHalf, hScLen, n₀]; omega
    let n₆ := B₅.crossings.length + 3
    let π₆ : ℕ → ℕ := ⇑(Equiv.swap b₅B (2 * n₆))
    obtain ⟨hNodup9_6, hValA₆, hValD₆, hMovA₅₆, hMovD₅₆, hCurl₆⟩ :=
      h_b_step B₅ a₅T a₅M a₅B m₅T m₅M m₅B b₅T b₅M b₅B b₅B cRB sB
        hB₅_cc_len hB₅_sc_len hNodup9_5 (by simp) hValA₅ hValD₅
        (by
          dsimp only
          obtain ⟨δ, hδ, h1, h2, h3, h4⟩ :=
            h_tail_b2 (π₆ a₅T) (π₆ a₅M) (π₆ a₅B) (π₆ m₅T) (π₆ m₅M) (π₆ m₅B)
              (π₆ b₅T) (π₆ b₅M) (π₆ b₅B)
          exact ⟨δ, hδ, h1.trans (Equiv.swap_apply_left _ _), h2, h3, h4⟩)
    let a₆T := π₆ a₅T; let a₆M := π₆ a₅M; let a₆B := π₆ a₅B
    let m₆T := π₆ m₅T; let m₆M := π₆ m₅M; let m₆B := π₆ m₅B
    let b₆T := π₆ b₅T; let b₆M := π₆ b₅M; let b₆B := π₆ b₅B
    let baseCr₆ := (relabelCrossingArcs π₆ baseCr₅).map (replaceCr (2 * n₆) (2 * n₆ + 2))
    let la₀ := π₆ la₀_5; let oa₀ := if π₆ oa₀_5 == 2 * n₆ then 2 * n₆ + 2 else π₆ oa₀_5
    let la₁ := π₆ la₁_5; let oa₁ := if π₆ oa₁_5 == 2 * n₆ then 2 * n₆ + 2 else π₆ oa₁_5
    let la₂ := π₆ la₂_5; let oa₂ := if π₆ oa₂_5 == 2 * n₆ then 2 * n₆ + 2 else π₆ oa₂_5
    let lb₀ := π₆ lb₀_5; let ob₀ := π₆ ob₀_5
    let lb₁ := π₆ lb₁_5; let ob₁ := π₆ ob₁_5
    let lb₂ := 2 * n₆ + 1; let ob₂ := 2 * n₆ + 2
    let B₆_raw : CheckerboardLink :=
      { B₅ with
        crossings := (relabelCrossingArcs π₆ B₅.crossings).map (replaceCr (2 * n₆) (2 * n₆ + 2)) ++
          [(2 * n₆ + 1, 2 * n₆ + 1, 2 * n₆ + 2, 2 * n₆, true)]
        cornerColor := B₅.cornerColor ++ [!cRB, cRB, !cRB, cRB]
        portSurfComp := B₅.portSurfComp ++ [sB, sB, sB, sB] }
    let curlACr₆ : PlanarDiagram :=
      [(la₀, la₀, a₆T, oa₀, true), (la₁, la₁, a₆M, oa₁, true), (la₂, la₂, a₆B, oa₂, true)]
    let curlBCr₆ : PlanarDiagram :=
      [(lb₀, lb₀, ob₀, b₆T, true), (lb₁, lb₁, ob₁, b₆M, true), (lb₂, lb₂, ob₂, b₆B, true)]
    have hB₆_cr : B₆_raw.crossings = baseCr₆ ++ curlACr₆ ++ curlBCr₆ := by
      dsimp only [B₆_raw]
      have hrel_B₅ : relabelCrossingArcs π₆ B₅.crossings =
          relabelCrossingArcs π₆ baseCr₅ ++
          [(la₀, la₀, a₆T, π₆ oa₀_5, true),
           (la₁, la₁, a₆M, π₆ oa₁_5, true),
           (la₂, la₂, a₆B, π₆ oa₂_5, true),
           (lb₀, lb₀, ob₀, b₆T, true),
           (lb₁, lb₁, ob₁, b₆M, true)] := by
        rw [hB₅_cr]
        simp [relabelCrossingArcs, la₀, la₁, la₂, lb₀, ob₀, lb₁, ob₁, a₆T, a₆M, a₆B, b₆T, b₆M]
      have hc0 : replaceCr (2 * n₆) (2 * n₆ + 2) (la₀, la₀, a₆T, π₆ oa₀_5, true) =
          (la₀, la₀, a₆T, oa₀, true) := hCurl₆ la₀ a₆T (π₆ oa₀_5) (by rw [hrel_B₅]; simp)
      have hc1 : replaceCr (2 * n₆) (2 * n₆ + 2) (la₁, la₁, a₆M, π₆ oa₁_5, true) =
          (la₁, la₁, a₆M, oa₁, true) := hCurl₆ la₁ a₆M (π₆ oa₁_5) (by rw [hrel_B₅]; simp)
      have hc2 : replaceCr (2 * n₆) (2 * n₆ + 2) (la₂, la₂, a₆B, π₆ oa₂_5, true) =
          (la₂, la₂, a₆B, oa₂, true) := hCurl₆ la₂ a₆B (π₆ oa₂_5) (by rw [hrel_B₅]; simp)
      have hcb0_raw := hCurl₆ lb₀ ob₀ b₆T (by rw [hrel_B₅]; simp)
      have hcb1_raw := hCurl₆ lb₁ ob₁ b₆M (by rw [hrel_B₅]; simp)
      have hb6B_eq : π₆ b₅B = 2 * n₆ := Equiv.swap_apply_left b₅B (2 * n₆)
      have hnd := hNodup9_6
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons,
          List.nodup_cons, List.nodup_cons] at hnd
      have hb6_pair : b₆T ≠ 2 * n₆ ∧ b₆M ≠ 2 * n₆ := by
        rcases hnd with ⟨_, _, _, hbT_not, hbM_not, _⟩
        simp only [List.mem_cons] at hbT_not hbM_not
        rw [← hb6B_eq]
        exact ⟨fun h => hbT_not (Or.inr (Or.inl h)), fun h => hbM_not (Or.inl h)⟩
      have hb6T_ne : (b₆T == 2 * n₆) = false := beq_false_of_ne hb6_pair.1
      have hb6M_ne : (b₆M == 2 * n₆) = false := beq_false_of_ne hb6_pair.2
      have hcb0 : replaceCr (2 * n₆) (2 * n₆ + 2) (lb₀, lb₀, ob₀, b₆T, true) =
          (lb₀, lb₀, ob₀, b₆T, true) := by
        change replaceCr (2 * n₆) (2 * n₆ + 2) _ = _ at hcb0_raw
        rw [hb6T_ne] at hcb0_raw; simpa using hcb0_raw
      have hcb1 : replaceCr (2 * n₆) (2 * n₆ + 2) (lb₁, lb₁, ob₁, b₆M, true) =
          (lb₁, lb₁, ob₁, b₆M, true) := by
        change replaceCr (2 * n₆) (2 * n₆ + 2) _ = _ at hcb1_raw
        rw [hb6M_ne] at hcb1_raw; simpa using hcb1_raw
      rw [hrel_B₅, List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [hc0, hc1, hc2, hcb0, hcb1]
      change baseCr₆ ++ [(la₀, la₀, a₆T, oa₀, true), (la₁, la₁, a₆M, oa₁, true),
        (la₂, la₂, a₆B, oa₂, true), (lb₀, lb₀, ob₀, b₆T, true), (lb₁, lb₁, ob₁, b₆M, true)] ++
        [(lb₂, lb₂, ob₂, 2 * n₆, true)] = _
      rw [← hb6B_eq]
      simp [b₆B, curlACr₆, curlBCr₆, List.append_assoc]
    have hB₆_eq : B₆_raw =
        { base with
          crossings := baseCr₆ ++ curlACr₆ ++ curlBCr₆
          cornerColor := base.cornerColor ++ ccHalf ++ ccHalf
          portSurfComp := base.portSurfComp ++ scHalf ++ scHalf } := by
      have hcc : B₆_raw.cornerColor = base.cornerColor ++ ccHalf ++ ccHalf := by
        dsimp only [B₆_raw, B₅, B₄, B₃]; simp [ccHalf, List.append_assoc]
      have hsc : B₆_raw.portSurfComp = base.portSurfComp ++ scHalf ++ scHalf := by
        dsimp only [B₆_raw, B₅, B₄, B₃]; simp [scHalf, List.append_assoc]
      dsimp only [B₆_raw, B₅, B₄, B₃] at hB₆_cr hcc hsc ⊢
      rw [hB₆_cr, hcc, hsc]
    change IsValidCheckerboardLink (mkSide B₆_raw false a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) at hValA₆
    change IsValidCheckerboardLink (mkSide B₆_raw true a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) at hValD₆
    change CheckerboardZeroMovie _ (mkSide B₆_raw false a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) at hMovA₅₆
    change CheckerboardZeroMovie _ (mkSide B₆_raw true a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B) at hMovD₅₆
    rw [hB₆_eq] at hValA₆ hValD₆ hMovA₅₆ hMovD₅₆
    refine ⟨baseCr₆, la₀, la₁, la₂, oa₀, oa₁, oa₂, lb₀, lb₁, lb₂, ob₀, ob₁, ob₂,
      a₆T, a₆M, a₆B, m₆T, m₆M, m₆B, b₆T, b₆M, b₆B,
      by simp [baseCr₆, relabelCrossingArcs, hbaseCr₅_len],
      hNodup9_6, hValA₆, hValD₆,
      Relation.ReflTransGen.trans hMov₁_3
        (Relation.ReflTransGen.trans hMovA₃₄ (Relation.ReflTransGen.trans hMovA₄₅ hMovA₅₆)),
      Relation.ReflTransGen.trans hMov₂_3
        (Relation.ReflTransGen.trans hMovD₃₄ (Relation.ReflTransGen.trans hMovD₄₅ hMovD₅₆))⟩

  let curlACr₆ : PlanarDiagram :=
    [(la₀, la₀, a₆T, oa₀, true), (la₁, la₁, a₆M, oa₁, true), (la₂, la₂, a₆B, oa₂, true)]
  let curlBCr₆ : PlanarDiagram :=
    [(lb₀, lb₀, ob₀, b₆T, true), (lb₁, lb₁, ob₁, b₆M, true), (lb₂, lb₂, ob₂, b₆B, true)]
  let B₆ : CheckerboardLink :=
    { base with
      crossings := baseCr₆ ++ curlACr₆ ++ curlBCr₆
      cornerColor := base.cornerColor ++ ccHalf ++ ccHalf
      portSurfComp := base.portSurfComp ++ scHalf ++ scHalf }
  have hB₆_cr : B₆.crossings = baseCr₆ ++ curlACr₆ ++ curlBCr₆ := rfl
  have hB₆_cc : B₆.cornerColor = base.cornerColor ++ ccHalf ++ ccHalf := rfl
  have hB₆_sc : B₆.portSurfComp = base.portSurfComp ++ scHalf ++ scHalf := rfl
  let A₆ := mkSide B₆ false a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B
  let D₆ := mkSide B₆ true a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B

  
  
  
  let N := 2 * (n₀ + 9)
  let K := 2 * n₀ + 9
  let S₉ : List ℕ := [a₆T, a₆M, a₆B, b₆T, b₆M, b₆B, m₆T, m₆M, m₆B]
  have hA₆_len : A₆.crossings.length = n₀ + 9 := by
    dsimp only [A₆]; rw [h_mkSide_decomp, hB₆_cr]
    simp [hbaseCr₆_len, curlACr₆, curlBCr₆, (h_raw_lens false _ _ _ _ _ _ _ _ _).1]
  have hD₆_len : D₆.crossings.length = n₀ + 9 := by
    dsimp only [D₆]; rw [h_mkSide_decomp, hB₆_cr]
    simp [hbaseCr₆_len, curlACr₆, curlBCr₆, (h_raw_lens true _ _ _ _ _ _ _ _ _).1]

  let stubsMulti : List ℕ :=
    [la₀, la₀, oa₀, la₁, la₁, oa₁, la₂, la₂, oa₂, lb₀, lb₀, ob₀, lb₁, lb₁, ob₁, lb₂, lb₂, ob₂]
  have h_count_A₆_decomp : ∀ u : ℕ,
      (diagramAllArcsFlat A₆.crossings).count u =
        (diagramAllArcsFlat baseCr₆).count u + stubsMulti.count u + 2 * (S₉.count u) := by
    intro u
    dsimp only [A₆]; rw [h_mkSide_decomp]; dsimp only
    rw [hB₆_cr, h_arcs_append, h_arcs_append, h_arcs_append,
        List.count_append, List.count_append, List.count_append]
    have h_tail_cnt :
        (diagramAllArcsFlat (rawSide false a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B).crossings).count u =
          ([a₆T, a₆M, a₆B, b₆T, b₆M, b₆B, m₆T, m₆M, m₆B, m₆T, m₆M, m₆B] : List ℕ).count u := by
      suffices hG : ∀ (cyc oT' oM' : Bool) (x0 x1 x2 y0 y1 y2 z0 z1 z2 w : ℕ),
          (diagramAllArcsFlat (rawSideG cyc oT' oM' false cTri x0 x1 x2 y0 y1 y2 z0 z1 z2).crossings).count w =
            ([x0, x1, x2, z0, z1, z2, y0, y1, y2, y0, y1, y2] : List ℕ).count w from
        hG cycOrder oT oM a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B u
      intro cyc oT' oM' x0 x1 x2 y0 y1 y2 z0 z1 z2 w
      cases cyc <;> cases oT' <;> cases oM' <;>
        { simp [rawSideG, mkOrientedR3Side, emptyBase, mkSingleCrossing, diagramAllArcsFlat,
            List.count_cons]
          omega }
    rw [h_tail_cnt]
    simp only [curlACr₆, curlBCr₆, diagramAllArcsFlat, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, stubsMulti, S₉, List.count_cons, List.count_nil]
    omega

  have hS₉_sub_N : ∀ u ∈ S₉, u ∈ Set.Icc 1 N := by
    intro u hu
    have hcpos : 0 < S₉.count u := List.count_pos_iff.mpr hu
    have htot_pos : 0 < (diagramAllArcsFlat A₆.crossings).count u := by
      rw [h_count_A₆_decomp u]; omega
    have hmem : u ∈ diagramAllArcsFlat A₆.crossings := List.count_pos_iff.mp htot_pos
    have hicc := (h_valid_mem_icc A₆ hValA₆ (by omega) u).mp hmem
    rwa [hA₆_len] at hicc

  have h_baseCr₆_out : ∀ w ∈ diagramAllArcsFlat baseCr₆, w ∈ Set.Icc 1 N ∧ w ∉ S₉ := by
    intro w hw
    have hw_pos : 0 < (diagramAllArcsFlat baseCr₆).count w := List.count_pos_iff.mpr hw
    have htot_pos : 0 < (diagramAllArcsFlat A₆.crossings).count w := by
      rw [h_count_A₆_decomp w]; omega
    have hicc := (h_valid_mem_icc A₆ hValA₆ (by omega) w).mp (List.count_pos_iff.mp htot_pos)
    rw [hA₆_len] at hicc
    refine ⟨hicc, ?_⟩
    intro hwS
    have hS_pos : 0 < S₉.count w := List.count_pos_iff.mpr hwS
    have hcnt2 := h_valid_count A₆ hValA₆ (by omega) w
    rw [hA₆_len, if_pos ⟨hicc.1, hicc.2⟩, h_count_A₆_decomp w] at hcnt2
    omega

  have h_stubs_out : ∀ w ∈ [la₀, la₁, la₂, oa₀, oa₁, oa₂, lb₀, lb₁, lb₂, ob₀, ob₁, ob₂],
      w ∈ Set.Icc 1 N ∧ w ∉ S₉ := by
    intro w hw
    have hw_multi : w ∈ stubsMulti := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [stubsMulti]
    have hw_pos : 0 < stubsMulti.count w := List.count_pos_iff.mpr hw_multi
    have htot_pos : 0 < (diagramAllArcsFlat A₆.crossings).count w := by
      rw [h_count_A₆_decomp w]; omega
    have hicc := (h_valid_mem_icc A₆ hValA₆ (by omega) w).mp (List.count_pos_iff.mp htot_pos)
    rw [hA₆_len] at hicc
    refine ⟨hicc, ?_⟩
    intro hwS
    have hS_pos : 0 < S₉.count w := List.count_pos_iff.mpr hwS
    have hcnt2 := h_valid_count A₆ hValA₆ (by omega) w
    rw [hA₆_len, if_pos ⟨hicc.1, hicc.2⟩, h_count_A₆_decomp w] at hcnt2
    omega

  
  let U : List ℕ := (List.range N).map (· + 1)
  have hU_nodup : U.Nodup := List.nodup_range.map (by intro x y h; dsimp at h; omega)
  have hU_mem : ∀ x : ℕ, x ∈ U ↔ x ∈ Set.Icc 1 N := by
    intro x
    simp only [U, List.mem_map, List.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  let R : List ℕ := U.filter (fun x => decide (x ∉ S₉))
  let allOrdered : List ℕ := R ++ S₉
  have hPermOrd : List.Perm allOrdered U := by
    rw [List.perm_iff_count]
    intro x
    dsimp only [allOrdered]
    by_cases hxS : x ∈ S₉
    · have hxNotR : x ∉ R := by simp [R, List.mem_filter, hxS]
      rw [List.count_append, List.count_eq_zero.mpr hxNotR, zero_add]
      have hxU : x ∈ U := (hU_mem x).mpr (hS₉_sub_N x hxS)
      have hS₉_nd : S₉.Nodup := hS₉_nodup
      simp [hS₉_nd.count, hU_nodup.count, hxS, hxU]
    · dsimp only [R]
      rw [List.count_append, List.count_filter, List.count_eq_zero.mpr hxS, add_zero]
      exact decide_eq_true hxS
  have hOrd_nodup : allOrdered.Nodup := hPermOrd.nodup_iff.mpr hU_nodup
  have hOrd_len : allOrdered.length = N := hPermOrd.length_eq.trans (by simp [U])
  have hOrd_mem : ∀ x : ℕ, x ∈ allOrdered ↔ x ∈ Set.Icc 1 N :=
    fun x => hPermOrd.mem_iff.trans (hU_mem x)
  have hR_len : R.length = K := by
    have hl : allOrdered.length = R.length + 9 := by simp [allOrdered, S₉]
    dsimp [N, K] at hOrd_len ⊢; omega

  let π_can : ℕ → ℕ := fun u => if 1 ≤ u ∧ u ≤ N then allOrdered.idxOf u + 1 else u
  have hBij_can : Set.BijOn π_can (Set.Icc 1 N) (Set.Icc 1 N) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      have hu' : 1 ≤ u ∧ u ≤ N := hu
      dsimp [π_can]; rw [if_pos hu']
      have hlt : allOrdered.idxOf u < N := by
        rw [← hOrd_len]; exact List.idxOf_lt_length_iff.mpr ((hOrd_mem u).mpr hu)
      exact ⟨by omega, by omega⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : 1 ≤ u₁ ∧ u₁ ≤ N := hu₁
      have h2 : 1 ≤ u₂ ∧ u₂ ≤ N := hu₂
      dsimp [π_can] at heq; rw [if_pos h1, if_pos h2] at heq
      have hidx : allOrdered.idxOf u₁ = allOrdered.idxOf u₂ := by omega
      have hlt₁ : allOrdered.idxOf u₁ < allOrdered.length :=
        List.idxOf_lt_length_iff.mpr ((hOrd_mem u₁).mpr hu₁)
      have hlt₂ : allOrdered.idxOf u₂ < allOrdered.length :=
        List.idxOf_lt_length_iff.mpr ((hOrd_mem u₂).mpr hu₂)
      have hg₁ := List.getElem_idxOf hlt₁
      have hg₂ := List.getElem_idxOf hlt₂
      rw [← hg₁, ← hg₂]; simp [hidx]
    · intro y hy
      have hy' : 1 ≤ y ∧ y ≤ N := hy
      have hi : y - 1 < allOrdered.length := by rw [hOrd_len]; omega
      let u := allOrdered[y - 1]'hi
      have hu_mem : u ∈ allOrdered := List.getElem_mem hi
      have hu_icc : u ∈ Set.Icc 1 N := (hOrd_mem u).mp hu_mem
      refine ⟨u, hu_icc, ?_⟩
      have hlt_u : allOrdered.idxOf u < allOrdered.length :=
        List.idxOf_lt_length_iff.mpr hu_mem
      have hget_eq : allOrdered[allOrdered.idxOf u]'hlt_u = allOrdered[y - 1]'hi :=
        List.getElem_idxOf hlt_u
      have hidx_eq : allOrdered.idxOf u = y - 1 :=
        (hOrd_nodup.getElem_inj_iff).mp hget_eq
      dsimp [π_can]; rw [if_pos ⟨hu_icc.1, hu_icc.2⟩, hidx_eq]; omega

  have h_pi_can_R : ∀ w : ℕ, w ∈ Set.Icc 1 N → w ∉ S₉ → 1 ≤ π_can w ∧ π_can w ≤ K := by
    intro w hwIcc hwNotS
    have hwR : w ∈ R := by
      simp [R, List.mem_filter, (hU_mem w).mpr hwIcc, hwNotS]
    dsimp [π_can]; rw [if_pos ⟨hwIcc.1, hwIcc.2⟩, List.idxOf_append_of_mem hwR]
    have hlt : R.idxOf w < K := by
      rw [← hR_len]; exact List.idxOf_lt_length_iff.mpr hwR
    omega

  have h_pi_can_S₉ : ∀ u ∈ S₉, π_can u = K + S₉.idxOf u + 1 := by
    intro u huS
    have huIcc := hS₉_sub_N u huS
    have huNotR : u ∉ R := by
      simp [R, List.mem_filter, huS]
    dsimp [π_can]
    rw [if_pos ⟨huIcc.1, huIcc.2⟩, List.idxOf_append_of_notMem huNotR, hR_len]

  
  have h_idx_S₉ :
      S₉.idxOf a₆T = 0 ∧ S₉.idxOf a₆M = 1 ∧ S₉.idxOf a₆B = 2 ∧
      S₉.idxOf b₆T = 3 ∧ S₉.idxOf b₆M = 4 ∧ S₉.idxOf b₆B = 5 ∧
      S₉.idxOf m₆T = 6 ∧ S₉.idxOf m₆M = 7 ∧ S₉.idxOf m₆B = 8 := by
    dsimp only [S₉] at hS₉_nodup ⊢
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS₉_nodup
    rcases hS₉_nodup with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
    refine ⟨List.idxOf_cons_self, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.idxOf_cons_ne _ h0.1, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ h0.2.1, List.idxOf_cons_ne _ h1.1, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ h0.2.2.1, List.idxOf_cons_ne _ h1.2.1,
          List.idxOf_cons_ne _ h2.1, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ h0.2.2.2.1, List.idxOf_cons_ne _ h1.2.2.1,
          List.idxOf_cons_ne _ h2.2.1, List.idxOf_cons_ne _ h3.1, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ h0.2.2.2.2.1, List.idxOf_cons_ne _ h1.2.2.2.1,
          List.idxOf_cons_ne _ h2.2.2.1, List.idxOf_cons_ne _ h3.2.1,
          List.idxOf_cons_ne _ h4.1, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ h0.2.2.2.2.2.1, List.idxOf_cons_ne _ h1.2.2.2.2.1,
          List.idxOf_cons_ne _ h2.2.2.2.1, List.idxOf_cons_ne _ h3.2.2.1,
          List.idxOf_cons_ne _ h4.2.1, List.idxOf_cons_ne _ h5.1, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ h0.2.2.2.2.2.2.1, List.idxOf_cons_ne _ h1.2.2.2.2.2.1,
          List.idxOf_cons_ne _ h2.2.2.2.2.1, List.idxOf_cons_ne _ h3.2.2.2.1,
          List.idxOf_cons_ne _ h4.2.2.1, List.idxOf_cons_ne _ h5.2.1,
          List.idxOf_cons_ne _ h6.1, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ h0.2.2.2.2.2.2.2, List.idxOf_cons_ne _ h1.2.2.2.2.2.2,
          List.idxOf_cons_ne _ h2.2.2.2.2.2, List.idxOf_cons_ne _ h3.2.2.2.2,
          List.idxOf_cons_ne _ h4.2.2.2, List.idxOf_cons_ne _ h5.2.2,
          List.idxOf_cons_ne _ h6.2, List.idxOf_cons_ne _ h7, List.idxOf_cons_self]

  let sh := 2 * n₀
  have hp_aT : π_can a₆T = 10 + sh := by rw [h_pi_can_S₉ a₆T (by simp [S₉]), h_idx_S₉.1]; dsimp [K, sh]; omega
  have hp_aM : π_can a₆M = 11 + sh := by rw [h_pi_can_S₉ a₆M (by simp [S₉]), h_idx_S₉.2.1]; dsimp [K, sh]; omega
  have hp_aB : π_can a₆B = 12 + sh := by rw [h_pi_can_S₉ a₆B (by simp [S₉]), h_idx_S₉.2.2.1]; dsimp [K, sh]; omega
  have hp_bT : π_can b₆T = 13 + sh := by rw [h_pi_can_S₉ b₆T (by simp [S₉]), h_idx_S₉.2.2.2.1]; dsimp [K, sh]; omega
  have hp_bM : π_can b₆M = 14 + sh := by rw [h_pi_can_S₉ b₆M (by simp [S₉]), h_idx_S₉.2.2.2.2.1]; dsimp [K, sh]; omega
  have hp_bB : π_can b₆B = 15 + sh := by rw [h_pi_can_S₉ b₆B (by simp [S₉]), h_idx_S₉.2.2.2.2.2.1]; dsimp [K, sh]; omega
  have hp_mT : π_can m₆T = 16 + sh := by rw [h_pi_can_S₉ m₆T (by simp [S₉]), h_idx_S₉.2.2.2.2.2.2.1]; dsimp [K, sh]; omega
  have hp_mM : π_can m₆M = 17 + sh := by rw [h_pi_can_S₉ m₆M (by simp [S₉]), h_idx_S₉.2.2.2.2.2.2.2.1]; dsimp [K, sh]; omega
  have hp_mB : π_can m₆B = 18 + sh := by rw [h_pi_can_S₉ m₆B (by simp [S₉]), h_idx_S₉.2.2.2.2.2.2.2.2]; dsimp [K, sh]; omega

  
  let G : GraftContext :=
    { baseCr := relabelCrossingArcs π_can baseCr₆
      baseCc := base.cornerColor
      baseSc := base.portSurfComp
      la0 := π_can la₀, la1 := π_can la₁, la2 := π_can la₂
      oa0 := π_can oa₀, oa1 := π_can oa₁, oa2 := π_can oa₂
      lb0 := π_can lb₀, lb1 := π_can lb₁, lb2 := π_can lb₂
      ob0 := π_can ob₀, ob1 := π_can ob₁, ob2 := π_can ob₂
      numFree := base.numFree
      freeRightColor := base.freeRightColor
      numSecondComps := base.numSecondComps
      freeSurfComp := base.freeSurfComp
      sT := sT, sM := sM, sB := sB }

  have hG_len : G.baseCr.length = n₀ := by simp [G, relabelCrossingArcs, hbaseCr₆_len]
  have hVG : ValidGraftContext G := by
    unfold ValidGraftContext
    dsimp only
    rw [hG_len]
    refine ⟨hCcLen, hScLen, ?_, ?_⟩
    · intro a ha
      dsimp only [G] at ha
      rw [h_arcs_relabel, List.mem_map] at ha
      rcases ha with ⟨w, hw, rfl⟩
      obtain ⟨hwIcc, hwNotS⟩ := h_baseCr₆_out w hw
      exact h_pi_can_R w hwIcc hwNotS
    · intro a ha
      have hmap : [G.la0, G.la1, G.la2, G.oa0, G.oa1, G.oa2,
          G.lb0, G.lb1, G.lb2, G.ob0, G.ob1, G.ob2] =
          [la₀, la₁, la₂, oa₀, oa₁, oa₂, lb₀, lb₁, lb₂, ob₀, ob₁, ob₂].map π_can := rfl
      rw [hmap, List.mem_map] at ha
      rcases ha with ⟨w, hw, rfl⟩
      obtain ⟨hwIcc, hwNotS⟩ := h_stubs_out w hw
      exact h_pi_can_R w hwIcc hwNotS

  
  have h_cb_ext : ∀ X Y : CheckerboardLink,
      X.crossings = Y.crossings →
      X.numFree = Y.numFree →
      X.cornerColor = Y.cornerColor →
      X.freeRightColor = Y.freeRightColor →
      X.numSecondComps = Y.numSecondComps →
      X.portSurfComp = Y.portSurfComp →
      X.freeSurfComp = Y.freeSurfComp →
      X = Y := by
    rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩
    dsimp only
    rintro rfl rfl rfl rfl rfl rfl rfl
    rfl

  have h_embed_eq : ∀ sideRhs : Bool,
      let S₆ := mkSide B₆ sideRhs a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B
      { S₆ with crossings := relabelCrossingArcs π_can S₆.crossings } =
        embedGraft G (buildModelSide cycOrder oT oM false sideRhs cTri) := by
    intro sideRhs
    let S₆ := mkSide B₆ sideRhs a₆T a₆M a₆B m₆T m₆M m₆B b₆T b₆M b₆B
    apply h_cb_ext
    · dsimp only [S₆]
      rw [h_mkSide_decomp]; dsimp only
      have h_rel_app : ∀ (D₁ D₂ : PlanarDiagram),
          relabelCrossingArcs π_can (D₁ ++ D₂) =
            relabelCrossingArcs π_can D₁ ++ relabelCrossingArcs π_can D₂ :=
        fun D₁ D₂ => List.map_append
      rw [hB₆_cr, h_rel_app, h_rel_app, h_rel_app, h_raw_relabel,
          hp_aT, hp_aM, hp_aB, hp_bT, hp_bM, hp_bB, hp_mT, hp_mM, hp_mB]
      dsimp only [embedGraft, buildModelSide, mkOrientedR3Side]
      rw [hG_len]
      have h_tail_shift :
          (rawSide sideRhs (10 + sh) (11 + sh) (12 + sh) (16 + sh) (17 + sh) (18 + sh)
            (13 + sh) (14 + sh) (15 + sh)).crossings =
          (((rawSide sideRhs 10 11 12 16 17 18 13 14 15).crossings).map
            (fun c => (c.1 + sh, c.2.1 + sh, c.2.2.1 + sh, c.2.2.2.1 + sh, c.2.2.2.2))) :=
        (h_raw_relabel (· + sh) sideRhs 10 11 12 16 17 18 13 14 15).symm
      rw [h_tail_shift]
      simp [G, relabelCrossingArcs, curlACr₆, curlBCr₆,
        hp_aT, hp_aM, hp_aB, hp_bT, hp_bM, hp_bB, sh,
        rawSide, rawSideG, mkOrientedR3Side, mkSingleCrossing, emptyBase, List.append_assoc]
    · rfl
    · dsimp only [S₆]; rw [h_mkSide_decomp]; dsimp only; rw [hB₆_cc]
      dsimp only [embedGraft, buildModelSide, mkOrientedR3Side, mkSingleCrossing,
        rawSide, rawSideG, emptyBase, G, ccHalf, cRT, cRM, cRB]
      simp [List.append_assoc]
    · rfl
    · rfl
    · dsimp only [S₆]; rw [h_mkSide_decomp]; dsimp only; rw [hB₆_sc]
      dsimp only [embedGraft, buildModelSide, mkOrientedR3Side, mkSingleCrossing,
        rawSide, rawSideG, emptyBase, G, scHalf]
      simp [List.append_assoc, graftSurfMap]
    · rfl

  
  have hBij_A₆ : Set.BijOn π_can (Set.Icc 1 (2 * A₆.crossings.length))
      (Set.Icc 1 (2 * A₆.crossings.length)) := by rw [hA₆_len]; exact hBij_can
  have hBij_D₆ : Set.BijOn π_can (Set.Icc 1 (2 * D₆.crossings.length))
      (Set.Icc 1 (2 * D₆.crossings.length)) := by rw [hD₆_len]; exact hBij_can

  have hValGL : IsValidCheckerboardLink (embedGraft G (buildModelSide cycOrder oT oM false false cTri)) := by
    rw [← h_embed_eq false]
    exact hRelabelVal A₆ π_can hValA₆ hBij_A₆
  have hValGR : IsValidCheckerboardLink (embedGraft G (buildModelSide cycOrder oT oM false true cTri)) := by
    rw [← h_embed_eq true]
    exact hRelabelVal D₆ π_can hValD₆ hBij_D₆

  have hStepGL : CheckerboardZeroStep A₆ (embedGraft G (buildModelSide cycOrder oT oM false false cTri)) := by
    refine ⟨hValA₆, hValGL, ?_⟩
    rw [← h_embed_eq false]
    exact ElementaryMovieStep.arcRelabel A₆ π_can hBij_A₆
  have hStepGR : CheckerboardZeroStep D₆ (embedGraft G (buildModelSide cycOrder oT oM false true cTri)) := by
    refine ⟨hValD₆, hValGR, ?_⟩
    rw [← h_embed_eq true]
    exact ElementaryMovieStep.arcRelabel D₆ π_can hBij_D₆

  exact ⟨G, hVG, hValGL, hValGR,
    Relation.ReflTransGen.tail hMov₁_6 hStepGL,
    Relation.ReflTransGen.tail hMov₂_6 hStepGR⟩


theorem lift_model_script_through_graft (hRelabelVal : ∀ (L : CheckerboardLink) (π : ℕ → ℕ),
      IsValidCheckerboardLink L →
      Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) →
      IsValidCheckerboardLink { L with crossings := relabelCrossingArcs π L.crossings })
    (hSwapVal : ∀ (L : CheckerboardLink) (r : ℕ),
      IsValidCheckerboardLink L →
      r + 1 < L.crossings.length →
      IsValidCheckerboardLink
        { L with
          crossings := swapListAdj L.crossings r
          cornerColor := swapPortBlock4 L.cornerColor r false
          portSurfComp := swapPortBlock4 L.portSurfComp r 0 })
    (hR2Val : ∀ (L : CheckerboardLink) (v : R2Variant),
      IsValidCheckerboardLink L →
      1 ≤ L.crossings.length →
      r2ColorsCompatible L v →
      IsValidCheckerboardLink (applyR2Add L v))
    (hR3Val : ∀ (base L L' : CheckerboardLink)
      (a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ : ℕ) (c₀ : Bool) (s₁ s₂ s₃ : ℕ),
      IsValidCheckerboardLink L →
      base.cornerColor.length = 4 * base.crossings.length →
      base.portSurfComp.length = 4 * base.crossings.length →
      List.Nodup [m₁, m₂, m₃] →
      (∀ m ∈ [m₁, m₂, m₃],
        m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [a₁, a₂, a₃, b₁, b₂, b₃]) →
      (mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L, L') ∨
       mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L', L)) →
      IsValidCheckerboardLink L')
    (G : GraftContext) (M : CheckerboardLink) (acts : List ModelAction)
    (hVG : ValidGraftContext G)
    (hVM : ValidModelState M)
    (hValGM : IsValidCheckerboardLink (embedGraft G M))
    (hChk : checkModelScript M acts = true) :
    IsValidCheckerboardLink (embedGraft G (execModelScript M acts)) ∧
    CheckerboardZeroMovie (embedGraft G M) (embedGraft G (execModelScript M acts)) :=
by
  rcases hVG with ⟨hBaseCcLen, hBaseScLen, hBaseArcs, hStubArcs⟩
  let n₀ := G.baseCr.length
  let sh := 2 * n₀
  let K := 2 * n₀ + 9
  have hBaseCcLen' : G.baseCc.length = 4 * n₀ := hBaseCcLen
  have hBaseScLen' : G.baseSc.length = 4 * n₀ := hBaseScLen
  have hBaseCrBound : ∀ c ∈ G.baseCr,
      c.1 ≤ K ∧ c.2.1 ≤ K ∧ c.2.2.1 ≤ K ∧ c.2.2.2.1 ≤ K := by
    intro c hc
    have h1 : c.1 ∈ diagramAllArcsFlat G.baseCr := by
      unfold diagramAllArcsFlat; rw [List.mem_flatMap]; exact ⟨c, hc, by simp⟩
    have h2 : c.2.1 ∈ diagramAllArcsFlat G.baseCr := by
      unfold diagramAllArcsFlat; rw [List.mem_flatMap]; exact ⟨c, hc, by simp⟩
    have h3 : c.2.2.1 ∈ diagramAllArcsFlat G.baseCr := by
      unfold diagramAllArcsFlat; rw [List.mem_flatMap]; exact ⟨c, hc, by simp⟩
    have h4 : c.2.2.2.1 ∈ diagramAllArcsFlat G.baseCr := by
      unfold diagramAllArcsFlat; rw [List.mem_flatMap]; exact ⟨c, hc, by simp⟩
    exact ⟨(hBaseArcs _ h1).2, (hBaseArcs _ h2).2, (hBaseArcs _ h3).2, (hBaseArcs _ h4).2⟩
  have hla0 : G.la0 ≤ K := (hStubArcs G.la0 (by simp)).2
  have hla1 : G.la1 ≤ K := (hStubArcs G.la1 (by simp)).2
  have hla2 : G.la2 ≤ K := (hStubArcs G.la2 (by simp)).2
  have hoa0 : G.oa0 ≤ K := (hStubArcs G.oa0 (by simp)).2
  have hoa1 : G.oa1 ≤ K := (hStubArcs G.oa1 (by simp)).2
  have hoa2 : G.oa2 ≤ K := (hStubArcs G.oa2 (by simp)).2
  have hlb0 : G.lb0 ≤ K := (hStubArcs G.lb0 (by simp)).2
  have hlb1 : G.lb1 ≤ K := (hStubArcs G.lb1 (by simp)).2
  have hlb2 : G.lb2 ≤ K := (hStubArcs G.lb2 (by simp)).2
  have hob0 : G.ob0 ≤ K := (hStubArcs G.ob0 (by simp)).2
  have hob1 : G.ob1 ≤ K := (hStubArcs G.ob1 (by simp)).2
  have hob2 : G.ob2 ≤ K := (hStubArcs G.ob2 (by simp)).2

  
  have h_cb_ext : ∀ {A B : CheckerboardLink},
      A.crossings = B.crossings →
      A.numFree = B.numFree →
      A.cornerColor = B.cornerColor →
      A.freeRightColor = B.freeRightColor →
      A.numSecondComps = B.numSecondComps →
      A.portSurfComp = B.portSurfComp →
      A.freeSurfComp = B.freeSurfComp →
      A = B := by
    intro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h1 h2 h3 h4 h5 h6 h7
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h6 h7
    rfl

  have h_map_id_of_eq : ∀ {α : Type} (l : List α) (f : α → α),
      (∀ x ∈ l, f x = x) → l.map f = l := by
    intro α l f
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro h
        simp only [List.map_cons, h x (List.mem_cons.mpr (Or.inl rfl)),
          ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))]

  have h_getD_eq_getElem : ∀ {α : Type} (L : List α) (i : ℕ) (d : α) (hi : i < L.length),
      L.getD i d = L[i]'hi := by
    intro α L i d hi
    simp [List.getD, List.getElem?_eq_getElem hi]

  have h_getD_append_left : ∀ {α : Type} (A B : List α) (i : ℕ) (d : α),
      i < A.length → (A ++ B).getD i d = A.getD i d := by
    intro α A B i d hi
    simp [List.getD, List.getElem?_append_left hi]

  have h_getD_append_right : ∀ {α : Type} (A B : List α) (k : ℕ) (d : α),
      (A ++ B).getD (A.length + k) d = B.getD k d := by
    intro α A B k d
    have hle : A.length ≤ A.length + k := Nat.le_add_right A.length k
    have hsub : A.length + k - A.length = k := Nat.add_sub_cancel_left A.length k
    simp [List.getD, List.getElem?_append_right hle, hsub]

  have h_getD_map_lt : ∀ {α β : Type} (B : List α) (f : α → β) (i : ℕ) (d₁ : β) (d₂ : α),
      i < B.length → (B.map f).getD i d₁ = f (B.getD i d₂) := by
    intro α β B f i d₁ d₂ hi
    have hi' : i < (B.map f).length := by simpa using hi
    rw [h_getD_eq_getElem (B.map f) i d₁ hi', h_getD_eq_getElem B i d₂ hi, List.getElem_map]

  have h_r3Nodup : ∀ (l : List ℕ), r3ModelNodupNat l = true → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
        intro h
        simp only [r3ModelNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
        have hnotmem : x ∉ xs := by
          intro hm
          have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
          rw [h.1] at hc
          cases hc
        exact List.nodup_cons.mpr ⟨hnotmem, ih h.2⟩

  have h_nodup_inj : ∀ {l : List ℕ}, l.Nodup →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j := by
    intro l hnd
    induction l with
    | nil => intro i _ hi; exact False.elim (Nat.not_lt_zero i hi)
    | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        intro i j hi hj heq
        cases i with
        | zero =>
            cases j with
            | zero => rfl
            | succ j' =>
                have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
                have hmem : xs[j']'hj' ∈ xs := List.getElem_mem hj'
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                exact False.elim (hnd.1 (heq ▸ hmem))
        | succ i' =>
            cases j with
            | zero =>
                have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
                have hmem : xs[i']'hi' ∈ xs := List.getElem_mem hi'
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                exact False.elim (hnd.1 (heq.symm ▸ hmem))
            | succ j' =>
                have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
                have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
                simp only [List.getElem_cons_succ] at heq
                exact congrArg Nat.succ (ih hnd.2 hi' hj' heq)

  have h_mem_range_prime : ∀ (s k y : ℕ), s ≤ y → y < s + k → y ∈ List.range' s k := by
    intro s k
    induction k generalizing s with
    | zero => intro y h1 h2; omega
    | succ k' ih =>
        intro y h1 h2
        change y ∈ s :: List.range' (s + 1) k'
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (ih (s + 1) y hlt (by omega)))

  have h_mem_set : ∀ {α : Type} (L : List α) (i : ℕ) (v x : α),
      x ∈ L.set i v → x = v ∨ x ∈ L := by
    intro α L
    induction L with
    | nil => intro i v x hx; simp at hx
    | cons hd tl ih =>
        intro i v x hx
        cases i with
        | zero =>
            simp only [List.set_cons_zero, List.mem_cons] at hx
            rcases hx with rfl | htl
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mpr (Or.inr htl))
        | succ i' =>
            simp only [List.set_cons_succ, List.mem_cons] at hx
            rcases hx with rfl | hset
            · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
            · rcases ih i' v x hset with rfl | htl
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons.mpr (Or.inr htl))

  have h_set_append_right : ∀ {α : Type} (A B : List α) (k : ℕ) (v : α),
      (A ++ B).set (A.length + k) v = A ++ B.set k v := by
    intro α A B k v
    induction A with
    | nil => simp
    | cons hd tl ih =>
        have hlen : (hd :: tl).length + k = (tl.length + k) + 1 := by simp; omega
        rw [List.cons_append, hlen, List.set_cons_succ, ih, List.cons_append]

  have h_getElem_append_right : ∀ {α : Type} (A B : List α) (k : ℕ)
      (hk : k < B.length) (hAB : A.length + k < (A ++ B).length),
      (A ++ B)[A.length + k]'hAB = B[k]'hk := by
    intro α A B k hk
    induction A with
    | nil => intro hAB; simp
    | cons hd tl ih =>
        intro hAB
        have hAB' : tl.length + k < (tl ++ B).length := by simp at hAB ⊢; omega
        have heq : (hd :: (tl ++ B))[(tl.length + 1) + k]'(by simpa using hAB) =
            (tl ++ B)[tl.length + k]'hAB' := by
          have hidx : (tl.length + 1) + k = (tl.length + k) + 1 := by omega
          simp [hidx]
        simpa using heq.trans (ih hAB')

  have h_map_set : ∀ {α β : Type} (L : List α) (f : α → β) (i : ℕ) (v : α),
      (L.set i v).map f = (L.map f).set i (f v) := by
    intro α β L f
    induction L with
    | nil => intro i v; simp
    | cons hd tl ih =>
        intro i v
        cases i with
        | zero => simp
        | succ i' => simp [ih]

  
  let shCross : Crossing → Crossing := fun c =>
    (c.1 + sh, c.2.1 + sh, c.2.2.1 + sh, c.2.2.2.1 + sh, c.2.2.2.2)
  let mk6Curls : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → PlanarDiagram := fun x₀ x₁ x₂ y₀ y₁ y₂ =>
    [(1, 1, x₀, 7, true), (2, 2, x₁, 8, true), (3, 3, x₂, 9, true),
     (4, 4, 7, y₀, true), (5, 5, 8, y₁, true), (6, 6, 9, y₂, true)]
  let mkGraft6 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → PlanarDiagram := fun x₀ x₁ x₂ y₀ y₁ y₂ =>
    [(G.la0, G.la0, x₀ + sh, G.oa0, true),
     (G.la1, G.la1, x₁ + sh, G.oa1, true),
     (G.la2, G.la2, x₂ + sh, G.oa2, true),
     (G.lb0, G.lb0, G.ob0, y₀ + sh, true),
     (G.lb1, G.lb1, G.ob1, y₁ + sh, true),
     (G.lb2, G.lb2, G.ob2, y₂ + sh, true)]
  let graftCr : PlanarDiagram → PlanarDiagram := fun D =>
    let c0 := D.getD 0 (0, 0, 0, 0, true)
    let c1 := D.getD 1 (0, 0, 0, 0, true)
    let c2 := D.getD 2 (0, 0, 0, 0, true)
    let c3 := D.getD 3 (0, 0, 0, 0, true)
    let c4 := D.getD 4 (0, 0, 0, 0, true)
    let c5 := D.getD 5 (0, 0, 0, 0, true)
    let curlACr : PlanarDiagram :=
      [(G.la0, G.la0, c0.2.2.1 + sh, G.oa0, true),
       (G.la1, G.la1, c1.2.2.1 + sh, G.oa1, true),
       (G.la2, G.la2, c2.2.2.1 + sh, G.oa2, true)]
    let curlBCr : PlanarDiagram :=
      [(G.lb0, G.lb0, G.ob0, c3.2.2.2.1 + sh, true),
       (G.lb1, G.lb1, G.ob1, c4.2.2.2.1 + sh, true),
       (G.lb2, G.lb2, G.ob2, c5.2.2.2.1 + sh, true)]
    G.baseCr ++ curlACr ++ curlBCr ++ (D.drop 6).map shCross
  let ModelCrSplit : PlanarDiagram → Prop := fun D =>
    ∃ (x₀ x₁ x₂ y₀ y₁ y₂ : ℕ) (T : PlanarDiagram),
      10 ≤ x₀ ∧ 10 ≤ x₁ ∧ 10 ≤ x₂ ∧
      10 ≤ y₀ ∧ 10 ≤ y₁ ∧ 10 ≤ y₂ ∧
      (∀ c ∈ T, 10 ≤ c.1 ∧ 10 ≤ c.2.1 ∧ 10 ≤ c.2.2.1 ∧ 10 ≤ c.2.2.2.1) ∧
      D = mk6Curls x₀ x₁ x₂ y₀ y₁ y₂ ++ T

  have h_embedGraft_cr : ∀ L : CheckerboardLink, (embedGraft G L).crossings = graftCr L.crossings :=
    fun _ => rfl

  have h_graftCr_eval : ∀ (x₀ x₁ x₂ y₀ y₁ y₂ : ℕ) (T : PlanarDiagram),
      graftCr (mk6Curls x₀ x₁ x₂ y₀ y₁ y₂ ++ T) =
        G.baseCr ++ mkGraft6 x₀ x₁ x₂ y₀ y₁ y₂ ++ T.map shCross := by
    intro x₀ x₁ x₂ y₀ y₁ y₂ T
    dsimp only [graftCr, mk6Curls, mkGraft6, List.getD]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]

  have h_split_of_validModel : ∀ {L : CheckerboardLink}, ValidModelState L → ModelCrSplit L.crossings := by
    intro L hV
    rcases hV with ⟨_, _, ⟨x₀, x₁, x₂, y₀, y₁, y₂, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hTake⟩, hDrop⟩
    refine ⟨x₀, x₁, x₂, y₀, y₁, y₂, L.crossings.drop 6, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hDrop, ?_⟩
    conv_lhs => rw [← List.take_append_drop 6 L.crossings, hTake]

  have h_validModel_of_split : ∀ {L : CheckerboardLink},
      IsValidCheckerboardLink L → 9 ≤ L.crossings.length → ModelCrSplit L.crossings →
      ValidModelState L := by
    intro L hVal hn9 ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hEq⟩
    refine ⟨hVal, hn9, ⟨x₀, x₁, x₂, y₀, y₁, y₂, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, ?_⟩, ?_⟩
    · rw [hEq]; rfl
    · rw [hEq]; exact hT

  have h_graftCr_len : ∀ {D : PlanarDiagram}, ModelCrSplit D → (graftCr D).length = n₀ + D.length := by
    intro D ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, _, _, _, _, _, _, _, hEq⟩
    rw [hEq, h_graftCr_eval]
    simp [mk6Curls, mkGraft6, n₀]

  
  have h_step_relabel : ∀ (L : CheckerboardLink) (img : List ℕ),
      ValidModelState L →
      IsValidCheckerboardLink (embedGraft G L) →
      checkModelStep L (ModelAction.relabel img) = true →
      ValidModelState (stepModel L (ModelAction.relabel img)) ∧
      CheckerboardZeroStep (embedGraft G L)
        (embedGraft G (stepModel L (ModelAction.relabel img))) := by
    intro L img hVL hValGL hStep
    let n := L.crossings.length
    let π_M := modelRelabelFn n img
    let L' := stepModel L (ModelAction.relabel img)
    have hStep' := hStep
    simp only [checkModelStep, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq,
      List.all_eq_true, List.contains_iff_mem] at hStep'
    rcases hStep' with ⟨hn9, ⟨⟨⟨hImgLen, hImgNdBool⟩, hImgBounds⟩, hImgSurj⟩⟩
    have hImgNd : img.Nodup := h_r3Nodup img hImgNdBool
    have hn : L.crossings.length = n := rfl
    have hπM_lt10 : ∀ u < 10, π_M u = u := by
      intro u hu
      dsimp only [π_M, modelRelabelFn]
      rw [if_pos (Or.inl hu)]
    have hπM_gt2n : ∀ u, 2 * n < u → π_M u = u := by
      intro u hu
      dsimp only [π_M, modelRelabelFn]
      rw [if_pos (Or.inr hu)]
    have hπM_mid_eq : ∀ (u : ℕ) (_ : 10 ≤ u) (hu2 : u ≤ 2 * n),
        π_M u = img[u - 10]'(by dsimp [n] at hu2; omega) := by
      intro u hu1 hu2
      dsimp only [π_M, modelRelabelFn]
      rw [if_neg (by omega)]
      exact h_getD_eq_getElem img (u - 10) u (by dsimp [n] at hu2; omega)
    have hπM_mid_bounds : ∀ u, 10 ≤ u → u ≤ 2 * n → 10 ≤ π_M u ∧ π_M u ≤ 2 * n := by
      intro u hu1 hu2
      rw [hπM_mid_eq u hu1 hu2]
      exact hImgBounds _ (List.getElem_mem _)
    have hπM_ge10 : ∀ u, 10 ≤ u → 10 ≤ π_M u := by
      intro u hu
      by_cases hle : u ≤ 2 * n
      · exact (hπM_mid_bounds u hu hle).1
      · rw [hπM_gt2n u (by omega)]; omega
    have hBijM : Set.BijOn π_M (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u ⟨hu1, hu2⟩
        by_cases h10 : u < 10
        · rw [hπM_lt10 u h10]; exact ⟨hu1, hu2⟩
        · have hb := hπM_mid_bounds u (by omega) hu2
          exact ⟨by omega, hb.2⟩
      · intro u₁ ⟨h1a, h1b⟩ u₂ ⟨h2a, h2b⟩ heq
        by_cases hu1_lt : u₁ < 10
        · by_cases hu2_lt : u₂ < 10
          · rw [hπM_lt10 u₁ hu1_lt, hπM_lt10 u₂ hu2_lt] at heq; exact heq
          · have hb2 := (hπM_mid_bounds u₂ (by omega) h2b).1
            rw [hπM_lt10 u₁ hu1_lt] at heq; omega
        · by_cases hu2_lt : u₂ < 10
          · have hb1 := (hπM_mid_bounds u₁ (by omega) h1b).1
            rw [hπM_lt10 u₂ hu2_lt] at heq; omega
          · rw [hπM_mid_eq u₁ (by omega) h1b, hπM_mid_eq u₂ (by omega) h2b] at heq
            have hinj := h_nodup_inj hImgNd (by omega) (by omega) heq
            omega
      · intro y ⟨hy1, hy2⟩
        by_cases hy_lt : y < 10
        · exact ⟨y, ⟨hy1, hy2⟩, hπM_lt10 y hy_lt⟩
        · have hy_dom : y ∈ List.range' 10 (2 * n - 9) :=
            h_mem_range_prime 10 (2 * n - 9) y (by omega) (by omega)
          have hy_mem : y ∈ img := hImgSurj y hy_dom
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy_mem
          refine ⟨10 + i, ⟨by omega, by omega⟩, ?_⟩
          rw [hπM_mid_eq (10 + i) (by omega) (by omega)]
          congr 1; omega
    obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hLCr⟩ :=
      h_split_of_validModel hVL
    have hValL' : IsValidCheckerboardLink L' := hRelabelVal L π_M hVL.1 hBijM
    have hL'Cr : L'.crossings =
        mk6Curls (π_M x₀) (π_M x₁) (π_M x₂) (π_M y₀) (π_M y₁) (π_M y₂) ++
        relabelCrossingArcs π_M T := by
      change relabelCrossingArcs π_M L.crossings = _
      rw [hLCr]
      unfold relabelCrossingArcs
      rw [List.map_append]
      dsimp only [mk6Curls]
      simp [hπM_lt10 1 (by omega), hπM_lt10 2 (by omega), hπM_lt10 3 (by omega),
        hπM_lt10 4 (by omega), hπM_lt10 5 (by omega), hπM_lt10 6 (by omega),
        hπM_lt10 7 (by omega), hπM_lt10 8 (by omega), hπM_lt10 9 (by omega)]
    have hSplitL' : ModelCrSplit L'.crossings := by
      refine ⟨π_M x₀, π_M x₁, π_M x₂, π_M y₀, π_M y₁, π_M y₂, relabelCrossingArcs π_M T,
        hπM_ge10 x₀ hx₀, hπM_ge10 x₁ hx₁, hπM_ge10 x₂ hx₂,
        hπM_ge10 y₀ hy₀, hπM_ge10 y₁ hy₁, hπM_ge10 y₂ hy₂, ?_, hL'Cr⟩
      intro c' hc'
      unfold relabelCrossingArcs at hc'
      rw [List.mem_map] at hc'
      rcases hc' with ⟨c, hc, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hT c hc
      exact ⟨hπM_ge10 c.1 h1, hπM_ge10 c.2.1 h2, hπM_ge10 c.2.2.1 h3, hπM_ge10 c.2.2.2.1 h4⟩
    have hL'Len : L'.crossings.length = n := by
      change (relabelCrossingArcs π_M L.crossings).length = n
      simp [relabelCrossingArcs, n]
    have hVL' : ValidModelState L' := h_validModel_of_split hValL' (by omega) hSplitL'
    
    let π_real : ℕ → ℕ := fun v => if v ≤ K then v else π_M (v - sh) + sh
    have hπR_leK : ∀ a ≤ K, π_real a = a := fun a ha => if_pos ha
    have hπR_shift : ∀ u, 10 ≤ u → π_real (u + sh) = π_M u + sh := by
      intro u hu
      dsimp only [π_real]
      rw [if_neg (by dsimp [K, sh]; omega), Nat.add_sub_cancel]
    have hGL_len : (embedGraft G L).crossings.length = n₀ + n :=
      h_graftCr_len ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hLCr⟩
    have hBijReal : Set.BijOn π_real
        (Set.Icc 1 (2 * (embedGraft G L).crossings.length))
        (Set.Icc 1 (2 * (embedGraft G L).crossings.length)) := by
      rw [hGL_len]
      refine ⟨?_, ?_, ?_⟩
      · intro v ⟨hv1, hv2⟩
        by_cases hvK : v ≤ K
        · rw [hπR_leK v hvK]; exact ⟨hv1, hv2⟩
        · dsimp only [π_real]
          rw [if_neg hvK]
          have hb := hπM_mid_bounds (v - sh) (by dsimp [K, sh] at hvK ⊢; omega)
            (by dsimp [sh] at hv2 ⊢; omega)
          exact ⟨by omega, by dsimp [sh] at hb ⊢; omega⟩
      · intro v₁ ⟨h1a, h1b⟩ v₂ ⟨h2a, h2b⟩ heq
        have hK_sh : K = sh + 9 := rfl
        by_cases hv1K : v₁ ≤ K
        · by_cases hv2K : v₂ ≤ K
          · rw [hπR_leK v₁ hv1K, hπR_leK v₂ hv2K] at heq; exact heq
          · have hb2 := (hπM_mid_bounds (v₂ - sh) (by omega)
              (by dsimp [sh] at h2b ⊢; omega)).1
            dsimp only [π_real] at heq
            rw [if_pos hv1K, if_neg hv2K] at heq
            omega
        · by_cases hv2K : v₂ ≤ K
          · have hb1 := (hπM_mid_bounds (v₁ - sh) (by omega)
              (by dsimp [sh] at h1b ⊢; omega)).1
            dsimp only [π_real] at heq
            rw [if_neg hv1K, if_pos hv2K] at heq
            omega
          · dsimp only [π_real] at heq
            rw [if_neg hv1K, if_neg hv2K] at heq
            have heqM : π_M (v₁ - sh) = π_M (v₂ - sh) := by omega
            have hinj := hBijM.injOn
              ⟨by omega, by dsimp [sh] at h1b ⊢; omega⟩
              ⟨by omega, by dsimp [sh] at h2b ⊢; omega⟩ heqM
            omega
      · intro w ⟨hw1, hw2⟩
        by_cases hwK : w ≤ K
        · exact ⟨w, ⟨hw1, hw2⟩, hπR_leK w hwK⟩
        · have hw_sub : w - sh ∈ Set.Icc 1 (2 * n) :=
            ⟨by dsimp [K, sh] at hwK ⊢; omega, by dsimp [sh] at hw2 ⊢; omega⟩
          obtain ⟨u, ⟨hu1, hu2⟩, hu_eq⟩ := hBijM.surjOn hw_sub
          have hu10 : 10 ≤ u := by
            by_contra hlt
            rw [hπM_lt10 u (by omega)] at hu_eq
            dsimp [K, sh] at hwK; omega
          refine ⟨u + sh, ⟨by omega, by dsimp [sh]; omega⟩, ?_⟩
          rw [hπR_shift u hu10, hu_eq]
          dsimp [K, sh] at hwK ⊢; omega
    have hCommCr : relabelCrossingArcs π_real (embedGraft G L).crossings =
        (embedGraft G L').crossings := by
      rw [h_embedGraft_cr L, h_embedGraft_cr L', hLCr, hL'Cr, h_graftCr_eval, h_graftCr_eval]
      unfold relabelCrossingArcs
      simp only [List.map_append]
      congr 1
      · congr 1
        · apply h_map_id_of_eq
          intro c hc
          obtain ⟨hc1, hc2, hc3, hc4⟩ := hBaseCrBound c hc
          rcases c with ⟨a1, a2, a3, a4, b⟩
          simp [hπR_leK a1 hc1, hπR_leK a2 hc2, hπR_leK a3 hc3, hπR_leK a4 hc4]
        · dsimp only [mkGraft6]
          simp [hπR_leK G.la0 hla0, hπR_leK G.la1 hla1, hπR_leK G.la2 hla2,
            hπR_leK G.oa0 hoa0, hπR_leK G.oa1 hoa1, hπR_leK G.oa2 hoa2,
            hπR_leK G.lb0 hlb0, hπR_leK G.lb1 hlb1, hπR_leK G.lb2 hlb2,
            hπR_leK G.ob0 hob0, hπR_leK G.ob1 hob1, hπR_leK G.ob2 hob2,
            hπR_shift x₀ hx₀, hπR_shift x₁ hx₁, hπR_shift x₂ hx₂,
            hπR_shift y₀ hy₀, hπR_shift y₁ hy₁, hπR_shift y₂ hy₂]
      · rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro c hc
        obtain ⟨h1, h2, h3, h4⟩ := hT c hc
        dsimp only [Function.comp, shCross]
        rw [hπR_shift c.1 h1, hπR_shift c.2.1 h2, hπR_shift c.2.2.1 h3, hπR_shift c.2.2.2.1 h4]
    have hCommLink :
        { (embedGraft G L) with
          crossings := relabelCrossingArcs π_real (embedGraft G L).crossings } =
        embedGraft G L' :=
      h_cb_ext hCommCr rfl rfl rfl rfl rfl rfl
    have hValGL' : IsValidCheckerboardLink (embedGraft G L') := by
      rw [← hCommLink]
      exact hRelabelVal (embedGraft G L) π_real hValGL hBijReal
    have hElem : ElementaryMovieStep (embedGraft G L) (embedGraft G L') 0 := by
      rw [← hCommLink]
      exact ElementaryMovieStep.arcRelabel (embedGraft G L) π_real hBijReal
    exact ⟨hVL', hValGL, hValGL', hElem⟩

  
  have h_swapListAdj_append_right : ∀ {α : Type} (A B : List α) (m : ℕ),
      m + 1 < B.length →
      swapListAdj (A ++ B) (A.length + m) = A ++ swapListAdj B m := by
    intro α A B m hm
    have hmAB : (A.length + m) + 1 < (A ++ B).length := by simp; omega
    unfold swapListAdj
    rw [dif_pos hmAB, dif_pos hm]
    dsimp only
    have hget0 : (A ++ B)[A.length + m]'(by omega) = B[m]'(by omega) :=
      h_getElem_append_right A B m (by omega) (by omega)
    have hget1 : (A ++ B)[(A.length + m) + 1]'hmAB = B[m + 1]'hm := by
      have hidx : (A.length + m) + 1 = A.length + (m + 1) := by omega
      simpa [hidx] using h_getElem_append_right A B (m + 1) hm (by simpa [hidx] using hmAB)
    rw [hget0, hget1, h_set_append_right]
    have hidx2 : (A.length + m) + 1 = A.length + (m + 1) := by omega
    rw [hidx2, h_set_append_right]

  have h_swapListAdj_map : ∀ {α β : Type} (B : List α) (f : α → β) (m : ℕ),
      (swapListAdj B m).map f = swapListAdj (B.map f) m := by
    intro α β B f m
    unfold swapListAdj
    by_cases hm : m + 1 < B.length
    · have hm' : m + 1 < (B.map f).length := by simpa using hm
      rw [dif_pos hm, dif_pos hm', h_map_set, h_map_set]
      simp
    · have hm' : ¬ m + 1 < (B.map f).length := by simpa using hm
      rw [dif_neg hm, dif_neg hm']

  have h_swapPortBlock4_append : ∀ {α : Type} (A B : List α) (r : ℕ) (d : α),
      A.length = 4 * n₀ →
      swapPortBlock4 (A ++ B) (n₀ + r) d = A ++ swapPortBlock4 B r d := by
    intro α A B r d hAlen
    apply List.ext_getElem
    · simp [swapPortBlock4]
    · intro p hp1 hp2
      have hpAB : p < A.length + B.length := by simpa [swapPortBlock4] using hp1
      conv_lhs => simp only [swapPortBlock4, List.getElem_map, List.getElem_range]
      by_cases hp : p < 4 * n₀
      · have hpA : p < A.length := by omega
        have hr1 : (p / 4 == n₀ + r) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hr2 : (p / 4 == n₀ + r + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hr1, hr2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h_getD_append_left A B p d hpA, h_getD_eq_getElem A p d hpA,
          List.getElem_append_left hpA]
      · let q := p - 4 * n₀
        have hp_eq : p = A.length + q := by omega
        have hqB : q < B.length := by omega
        have hqSwap : q < (swapPortBlock4 B r d).length := by simpa [swapPortBlock4] using hqB
        have h_rhs : (A ++ swapPortBlock4 B r d)[p]'hp2 =
            (swapPortBlock4 B r d)[q]'hqSwap := by
          simpa [← hp_eq] using h_getElem_append_right A (swapPortBlock4 B r d) q hqSwap
            (by simpa [← hp_eq] using hp2)
        rw [h_rhs]
        simp only [swapPortBlock4, List.getElem_map, List.getElem_range]
        have hdiv : p / 4 = n₀ + q / 4 := by omega
        have hmod : p % 4 = q % 4 := by omega
        have hb1 : (p / 4 == n₀ + r) = (q / 4 == r) := by
          rw [hdiv]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        have hb2 : (p / 4 == n₀ + r + 1) = (q / 4 == r + 1) := by
          rw [hdiv]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        have hi1 : 4 * (n₀ + r + 1) + p % 4 = A.length + (4 * (r + 1) + q % 4) := by omega
        have hi2 : 4 * (n₀ + r) + p % 4 = A.length + (4 * r + q % 4) := by omega
        rw [hb1, hb2, hi1, hi2, h_getD_append_right, h_getD_append_right]
        conv_lhs => rw [hp_eq]
        rw [h_getD_append_right]

  have h_swapPortBlock4_map : ∀ {α β : Type} (B : List α) (f : α → β) (r : ℕ)
      (d₁ : β) (d₂ : α),
      4 * (r + 2) ≤ B.length →
      swapPortBlock4 (B.map f) r d₁ = (swapPortBlock4 B r d₂).map f := by
    intro α β B f r d₁ d₂ hBlen
    apply List.ext_getElem
    · simp [swapPortBlock4]
    · intro q hq1 hq2
      have hqB : q < B.length := by simpa [swapPortBlock4] using hq1
      simp only [swapPortBlock4, List.getElem_map, List.getElem_range]
      split_ifs with h1 h2
      · exact h_getD_map_lt B f (4 * (r + 1) + q % 4) d₁ d₂ (by omega)
      · exact h_getD_map_lt B f (4 * r + q % 4) d₁ d₂ (by omega)
      · exact h_getD_map_lt B f q d₁ d₂ hqB

  have h_step_swap : ∀ (L : CheckerboardLink) (r : ℕ),
      ValidModelState L →
      IsValidCheckerboardLink (embedGraft G L) →
      checkModelStep L (ModelAction.swap r) = true →
      ValidModelState (stepModel L (ModelAction.swap r)) ∧
      CheckerboardZeroStep (embedGraft G L)
        (embedGraft G (stepModel L (ModelAction.swap r))) := by
    intro L r hVL hValGL hStep
    let n := L.crossings.length
    let L' := stepModel L (ModelAction.swap r)
    have hStep' := hStep
    simp only [checkModelStep, Bool.and_eq_true, Nat.ble_eq] at hStep'
    rcases hStep' with ⟨hn9, hr6, hr2⟩
    have hr : r + 1 < L.crossings.length := by omega
    obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hLCr⟩ :=
      h_split_of_validModel hVL
    have hTLen : T.length = n - 6 := by
      have := congrArg List.length hLCr
      simp [mk6Curls, n] at this; omega
    have hm_lt : (r - 6) + 1 < T.length := by omega
    have hValL' : IsValidCheckerboardLink L' := hSwapVal L r hVL.1 hr
    have hL'Cr : L'.crossings = mk6Curls x₀ x₁ x₂ y₀ y₁ y₂ ++ swapListAdj T (r - 6) := by
      change swapListAdj L.crossings r = _
      have hr_eq : r = (mk6Curls x₀ x₁ x₂ y₀ y₁ y₂).length + (r - 6) := by
        simp [mk6Curls]; omega
      conv_lhs => rw [hLCr, hr_eq]
      exact h_swapListAdj_append_right _ T (r - 6) hm_lt
    have hSplitL' : ModelCrSplit L'.crossings := by
      refine ⟨x₀, x₁, x₂, y₀, y₁, y₂, swapListAdj T (r - 6),
        hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, ?_, hL'Cr⟩
      intro c hc
      unfold swapListAdj at hc
      rw [dif_pos hm_lt] at hc
      rcases h_mem_set _ _ _ c hc with rfl | hc1
      · exact hT _ (List.getElem_mem _)
      · rcases h_mem_set _ _ _ c hc1 with rfl | hc2
        · exact hT _ (List.getElem_mem hm_lt)
        · exact hT c hc2
    have hL'Len : L'.crossings.length = n := by
      change (swapListAdj L.crossings r).length = n
      unfold swapListAdj; split_ifs <;> simp [n]
    have hVL' : ValidModelState L' := h_validModel_of_split hValL' (by omega) hSplitL'
    have hGL_len : (embedGraft G L).crossings.length = n₀ + n :=
      h_graftCr_len ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hLCr⟩
    have hrG : (n₀ + r) + 1 < (embedGraft G L).crossings.length := by omega
    have hCommCr : swapListAdj (embedGraft G L).crossings (n₀ + r) =
        (embedGraft G L').crossings := by
      rw [h_embedGraft_cr L, h_embedGraft_cr L', hLCr, hL'Cr, h_graftCr_eval, h_graftCr_eval]
      let P := G.baseCr ++ mkGraft6 x₀ x₁ x₂ y₀ y₁ y₂
      have hPlen : n₀ + r = P.length + (r - 6) := by
        simp [P, mkGraft6, n₀]; omega
      change swapListAdj (P ++ T.map shCross) (n₀ + r) =
        P ++ (swapListAdj T (r - 6)).map shCross
      rw [hPlen, h_swapListAdj_append_right P (T.map shCross) (r - 6) (by simpa using hm_lt),
        h_swapListAdj_map]
    have hCommCc : swapPortBlock4 (embedGraft G L).cornerColor (n₀ + r) false =
        (embedGraft G L').cornerColor :=
      h_swapPortBlock4_append G.baseCc L.cornerColor r false hBaseCcLen'
    have hPscLen : L.portSurfComp.length = 4 * n := hVL.1.2.2.2.1
    have hCommSc : swapPortBlock4 (embedGraft G L).portSurfComp (n₀ + r) 0 =
        (embedGraft G L').portSurfComp := by
      change swapPortBlock4 (G.baseSc ++ L.portSurfComp.map (graftSurfMap G)) (n₀ + r) 0 =
        G.baseSc ++ (swapPortBlock4 L.portSurfComp r 0).map (graftSurfMap G)
      rw [h_swapPortBlock4_append G.baseSc _ r 0 hBaseScLen',
        h_swapPortBlock4_map L.portSurfComp (graftSurfMap G) r 0 0 (by omega)]
    have hCommLink :
        { (embedGraft G L) with
          crossings := swapListAdj (embedGraft G L).crossings (n₀ + r)
          cornerColor := swapPortBlock4 (embedGraft G L).cornerColor (n₀ + r) false
          portSurfComp := swapPortBlock4 (embedGraft G L).portSurfComp (n₀ + r) 0 } =
        embedGraft G L' := by
      rw [hCommCr, hCommCc, hCommSc]; rfl
    have hValGL' : IsValidCheckerboardLink (embedGraft G L') := by
      rw [← hCommLink]
      exact hSwapVal (embedGraft G L) (n₀ + r) hValGL hrG
    have hElem : ElementaryMovieStep (embedGraft G L) (embedGraft G L') 0 := by
      rw [← hCommLink]
      exact ElementaryMovieStep.swapCrossings (embedGraft G L) (n₀ + r) hrG
    exact ⟨hVL', hValGL, hValGL', hElem⟩

  
  have h_mem_insertSorted : ∀ (x a : ℕ) (l : List ℕ),
      a ∈ insertSortedNat x l → a = x ∨ a ∈ l := by
    intro x a l
    induction l with
    | nil =>
        intro ha
        simp only [insertSortedNat, List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl ha
    | cons y ys ih =>
        intro ha
        simp only [insertSortedNat] at ha
        split_ifs at ha
        · simp only [List.mem_cons] at ha
          rcases ha with rfl | rfl | hys
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · exact Or.inr (List.mem_cons.mpr (Or.inr hys))
        · simp only [List.mem_cons] at ha
          rcases ha with rfl | hins
          · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · rcases ih hins with rfl | hys
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mpr (Or.inr hys))

  have h_mem_sortNatList : ∀ (l : List ℕ) (a : ℕ), a ∈ sortNatList l → a ∈ l := by
    intro l
    induction l with
    | nil => intro a ha; simp [sortNatList] at ha
    | cons x xs ih =>
        intro a ha
        simp only [sortNatList] at ha
        rcases h_mem_insertSorted x a (sortNatList xs) ha with rfl | hxs
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr (ih a hxs))

  have h_arcs_len : ∀ (D : PlanarDiagram), (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c rest ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil]
        change 4 + (diagramAllArcsFlat rest).length = 4 * (rest.length + 1)
        omega

  have h_arcs_getD : ∀ (D : PlanarDiagram) (p : ℕ) (hp : p < 4 * D.length),
      (diagramAllArcsFlat D).getD p 0 =
        let c := D[p / 4]'(by omega)
        match p % 4 with
        | 0 => c.1
        | 1 => c.2.1
        | 2 => c.2.2.1
        | _ => c.2.2.2.1 := by
    intro D
    induction D with
    | nil => intro p hp; simp at hp
    | cons c rest ih =>
        intro p hp
        change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat rest).getD p 0 = _
        by_cases hp4 : p < 4
        · rw [h_getD_append_left [c.1, c.2.1, c.2.2.1, c.2.2.2.1] _ p 0 (by simp; omega)]
          rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
        · let q := p - 4
          have hp_eq : p = [c.1, c.2.1, c.2.2.1, c.2.2.2.1].length + q := by simp; omega
          have hq : q < 4 * rest.length := by simp at hp; omega
          conv_lhs => rw [hp_eq]
          rw [h_getD_append_right, ih q hq]
          have hdiv : p / 4 = q / 4 + 1 := by omega
          have hmod : p % 4 = q % 4 := by omega
          simp only [hdiv, hmod, List.getElem_cons_succ]

  have h_find_some_spec : ∀ (l : List ℕ) (P : ℕ → Bool) (w : ℕ),
      l.find? P = some w → w ∈ l ∧ P w = true := by
    intro l P w
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
        simp only [List.find?_cons]
        cases hPx : P x
        · intro h
          obtain ⟨hm, hp⟩ := ih h
          exact ⟨List.mem_cons.mpr (Or.inr hm), hp⟩
        · intro h
          injection h with hxw
          subst hxw
          exact ⟨List.mem_cons.mpr (Or.inl rfl), hPx⟩

  have h_find_isSome_of_mem : ∀ (l : List ℕ) (P : ℕ → Bool) (w : ℕ),
      w ∈ l → P w = true → ∃ z, l.find? P = some z := by
    intro l P w
    induction l with
    | nil => intro hm; cases hm
    | cons x xs ih =>
        intro hm hPw
        simp only [List.find?_cons]
        cases hPx : P x
        · rcases List.mem_cons.mp hm with rfl | hxs
          · rw [hPw] at hPx; cases hPx
          · exact ih hxs hPw
        · exact ⟨x, rfl⟩

  have h_range_add : ∀ a b : ℕ,
      List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
    intro a b
    induction b with
    | zero => simp
    | succ b' ih =>
        have h1 : a + (b' + 1) = (a + b') + 1 := by omega
        rw [h1, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]
        simp

  have h_find_append_of_false : ∀ (A B : List ℕ) (P : ℕ → Bool),
      (∀ x ∈ A, P x = false) → (A ++ B).find? P = B.find? P := by
    intro A B P
    induction A with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hA
        have hx : P x = false := hA x (List.mem_cons.mpr (Or.inl rfl))
        simp only [List.cons_append, List.find?_cons, hx]
        exact ih (fun y hy => hA y (List.mem_cons.mpr (Or.inr hy)))

  have h_find_map_congr : ∀ (l : List ℕ) (f : ℕ → ℕ) (P Q : ℕ → Bool),
      (∀ x ∈ l, P (f x) = Q x) →
      (l.map f).find? P = Option.map f (l.find? Q) := by
    intro l f P Q
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro hPQ
        have hx : P (f x) = Q x := hPQ x (List.mem_cons.mpr (Or.inl rfl))
        simp only [List.map_cons, List.find?_cons, hx]
        cases Q x
        · exact ih (fun y hy => hPQ y (List.mem_cons.mpr (Or.inr hy)))
        · rfl

  let crossEntryAt : ℕ → Crossing → ℕ → Bool := fun a c j =>
    match j with
    | 0 => c.1 == a
    | 1 => (c.2.1 == a) && !c.2.2.2.2
    | 2 => false
    | _ => (c.2.2.2.1 == a) && c.2.2.2.2

  have h_entry_pred_eq : ∀ (D : PlanarDiagram) (a p : ℕ) (hp : p < 4 * D.length),
      (((diagramAllArcsFlat D).getD p 0 == a) && refPortIn D p) =
        crossEntryAt a (D[p / 4]'(by omega)) (p % 4) := by
    intro D a p hp
    have hr : p / 4 < D.length := by omega
    rw [h_arcs_getD D p hp]
    unfold refPortIn
    simp only [dif_pos hr, crossingIsPos]
    rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with
      hj | hj | hj | hj <;> simp [crossEntryAt, hj]

  have h_entryPort_model : ∀ {L : CheckerboardLink} {a : ℕ},
      IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
      1 ≤ a → a ≤ 2 * L.crossings.length →
      ∃ pEnt,
        (List.range (4 * L.crossings.length)).find?
          (fun p => ((diagramAllArcsFlat L.crossings).getD p 0 == a) && refPortIn L.crossings p) =
          some pEnt ∧
        entryPortOfArc L.crossings a = pEnt ∧
        pEnt < 4 * L.crossings.length := by
    intro L a hVal hn1 ha1 ha2
    let D := L.crossings
    have hWFPol : IsWellFormedDiagram D ∧
        ∀ p < 4 * D.length, refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
      rcases hVal.1 with ⟨hn0, _⟩ | hok
      · omega
      · exact hok
    rcases hWFPol with ⟨hWF, hPol⟩
    simp only [IsWellFormedDiagram, isWellFormedDiagramBool, Bool.and_eq_true, beq_iff_eq] at hWF
    have ha_in_sorted : a ∈ sortNatList (diagramAllArcsFlat D) := by
      rw [hWF.2, List.mem_flatMap]
      refine ⟨a - 1, List.mem_range.mpr (by dsimp [D]; omega), ?_⟩
      simp; omega
    have ha_mem : a ∈ diagramAllArcsFlat D := h_mem_sortNatList _ a ha_in_sorted
    obtain ⟨p₀, hp₀_len, hp₀_eq⟩ := List.mem_iff_getElem.mp ha_mem
    have hp₀ : p₀ < 4 * D.length := by rw [← h_arcs_len D]; exact hp₀_len
    have hp₀_getD : (diagramAllArcsFlat D).getD p₀ 0 = a := by
      rw [h_getD_eq_getElem _ p₀ 0 hp₀_len]; exact hp₀_eq
    have hw_ex : ∃ w < 4 * D.length,
        (diagramAllArcsFlat D).getD w 0 = a ∧ refPortIn D w = true := by
      cases h_in : refPortIn D p₀
      · let w := sigmaArcFlat D p₀
        have hw_in : refPortIn D w = true := by
          have hp := hPol p₀ hp₀
          rw [h_in] at hp
          simpa [w] using hp
        have hw_ne : w ≠ p₀ := by
          intro heq; rw [heq, h_in] at hw_in; cases hw_in
        dsimp only [w, sigmaArcFlat] at hw_in hw_ne ⊢
        cases hfind : (List.range (4 * D.length)).find?
            (fun q => (q != p₀) && ((diagramAllArcsFlat D).getD q 0 ==
              (diagramAllArcsFlat D).getD p₀ 0)) with
        | none =>
            rw [hfind] at hw_ne
            exact False.elim (hw_ne rfl)
        | some q =>
            rw [hfind] at hw_in
            obtain ⟨hq_mem, hq_pred⟩ := h_find_some_spec _ _ q hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hq_pred
            exact ⟨q, List.mem_range.mp hq_mem, hq_pred.2.trans hp₀_getD, hw_in⟩
      · exact ⟨p₀, hp₀, hp₀_getD, h_in⟩
    rcases hw_ex with ⟨w, hw_lt, hw_lbl, hw_in⟩
    obtain ⟨pEnt, hpEnt⟩ := h_find_isSome_of_mem
      (List.range (4 * D.length))
      (fun p => ((diagramAllArcsFlat D).getD p 0 == a) && refPortIn D p)
      w (List.mem_range.mpr hw_lt) (by rw [hw_lbl, hw_in]; simp)
    have hpEnt_lt : pEnt < 4 * D.length :=
      List.mem_range.mp (h_find_some_spec _ _ pEnt hpEnt).1
    refine ⟨pEnt, hpEnt, ?_, hpEnt_lt⟩
    unfold entryPortOfArc
    change ((List.range (4 * D.length)).find? _).getD 0 = pEnt
    rw [hpEnt]; rfl

  have h_entryPort_graft_shift : ∀ {L : CheckerboardLink} {a : ℕ},
      ValidModelState L → 10 ≤ a → a ≤ 2 * L.crossings.length →
      entryPortOfArc (embedGraft G L).crossings (a + sh) =
        4 * n₀ + entryPortOfArc L.crossings a := by
    intro L a hVL ha10 ha2n
    obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hLCr⟩ :=
      h_split_of_validModel hVL
    let n := L.crossings.length
    have hn9 : 9 ≤ n := hVL.2.1
    obtain ⟨pEnt, hpEnt_find, hpEnt_eq, _⟩ :=
      h_entryPort_model hVL.1 (by omega) (by omega) ha2n
    let D_M := L.crossings
    let D_G := (embedGraft G L).crossings
    let restG := mkGraft6 x₀ x₁ x₂ y₀ y₁ y₂ ++ T.map shCross
    have hDG_eq : D_G = G.baseCr ++ restG := by
      change (embedGraft G L).crossings = _
      rw [h_embedGraft_cr L, hLCr, h_graftCr_eval, List.append_assoc]
    have hDG_len : D_G.length = n₀ + n :=
      h_graftCr_len ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hLCr⟩
    let P_G : ℕ → Bool := fun q =>
      ((diagramAllArcsFlat D_G).getD q 0 == a + sh) && refPortIn D_G q
    let P_M : ℕ → Bool := fun p =>
      ((diagramAllArcsFlat D_M).getD p 0 == a) && refPortIn D_M p
    have hPG_base : ∀ q ∈ List.range (4 * n₀), P_G q = false := by
      intro q hq_mem
      have hq : q < 4 * n₀ := List.mem_range.mp hq_mem
      have hqG : q < 4 * D_G.length := by rw [hDG_len]; omega
      dsimp only [P_G]
      rw [h_entry_pred_eq D_G (a + sh) q hqG]
      have hr0 : q / 4 < G.baseCr.length := by dsimp [n₀] at hq; omega
      have hget0 : D_G[q / 4]'(by omega) = G.baseCr[q / 4]'hr0 := by
        simp only [hDG_eq, List.getElem_append_left hr0]
      rw [hget0]
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hBaseCrBound _ (List.getElem_mem hr0)
      have hgtK : K < a + sh := by dsimp [K, sh]; omega
      rcases (show q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 by omega) with
        hj | hj | hj | hj
      · simp [crossEntryAt, hj]; omega
      · simp only [crossEntryAt, hj, Bool.and_eq_false_imp, beq_iff_eq]; intro h; omega
      · simp [crossEntryAt, hj]
      · simp only [crossEntryAt, hj, Bool.and_eq_false_imp, beq_iff_eq]; intro h; omega
    have hPG_shift : ∀ p ∈ List.range (4 * n), P_G (4 * n₀ + p) = P_M p := by
      intro p hp_mem
      have hp : p < 4 * n := List.mem_range.mp hp_mem
      have hpM : p < 4 * D_M.length := hp
      have hpG : 4 * n₀ + p < 4 * D_G.length := by rw [hDG_len]; omega
      dsimp only [P_G, P_M]
      rw [h_entry_pred_eq D_G (a + sh) (4 * n₀ + p) hpG, h_entry_pred_eq D_M a p hpM]
      have hdiv : (4 * n₀ + p) / 4 = G.baseCr.length + p / 4 := by dsimp [n₀]; omega
      have hmod : (4 * n₀ + p) % 4 = p % 4 := by omega
      have hr : p / 4 < n := by omega
      have hrestLen : restG.length = n := by
        have := congrArg List.length hLCr
        simp [restG, mkGraft6, mk6Curls, n] at this ⊢; omega
      have hgetG : D_G[(4 * n₀ + p) / 4]'(by omega) = restG[p / 4]'(by omega) := by
        have h1 : D_G = G.baseCr ++ restG := hDG_eq
        simpa [h1, hdiv] using h_getElem_append_right G.baseCr restG (p / 4) (by omega)
          (by simpa [h1, hdiv] using (show (4 * n₀ + p) / 4 < D_G.length by omega))
      rw [hgetG, hmod]
      have hgtK : K < a + sh := by dsimp [K, sh]; omega
      by_cases hr6 : p / 4 < 6
      · have hgetR6 : restG[p / 4]'(by omega) =
            (mkGraft6 x₀ x₁ x₂ y₀ y₁ y₂)[p / 4]'(by simp [mkGraft6]; omega) := by
          dsimp only [restG]
          exact List.getElem_append_left (by simp [mkGraft6]; omega)
        have hgetM6 : D_M[p / 4]'(by omega) =
            (mk6Curls x₀ x₁ x₂ y₀ y₁ y₂)[p / 4]'(by simp [mk6Curls]; omega) := by
          have h1 : D_M = mk6Curls x₀ x₁ x₂ y₀ y₁ y₂ ++ T := hLCr
          simpa [h1] using List.getElem_append_left
            (by simp [mk6Curls]; omega : p / 4 < (mk6Curls x₀ x₁ x₂ y₀ y₁ y₂).length)
        rw [hgetR6, hgetM6]
        have hne_la0 : (G.la0 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_la1 : (G.la1 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_la2 : (G.la2 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_oa0 : (G.oa0 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_oa1 : (G.oa1 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_oa2 : (G.oa2 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_lb0 : (G.lb0 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_lb1 : (G.lb1 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne_lb2 : (G.lb2 == a + sh) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne1 : (1 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne2 : (2 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne3 : (3 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne4 : (4 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne5 : (5 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne6 : (6 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne7 : (7 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne8 : (8 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne9 : (9 == a) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hsh_eq : ∀ u : ℕ, (u + sh == a + sh) = (u == a) := by
          intro u; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rcases (show p / 4 = 0 ∨ p / 4 = 1 ∨ p / 4 = 2 ∨ p / 4 = 3 ∨ p / 4 = 4 ∨ p / 4 = 5 by omega)
            with hrv | hrv | hrv | hrv | hrv | hrv <;>
          rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega)
            with hjv | hjv | hjv | hjv <;>
          simp [mkGraft6, mk6Curls, crossEntryAt, hrv, hjv,
            hne_la0, hne_la1, hne_la2, hne_oa0, hne_oa1, hne_oa2,
            hne_lb0, hne_lb1, hne_lb2,
            hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hsh_eq]
      · let k := p / 4 - 6
        have hk : k < T.length := by
          have := congrArg List.length hLCr
          simp [mk6Curls, n] at this; omega
        have hr_eq6 : p / 4 = 6 + k := by omega
        have hgetRT : restG[p / 4]'(by omega) = shCross (T[k]'hk) := by
          have hlen6 : (mkGraft6 x₀ x₁ x₂ y₀ y₁ y₂).length = 6 := rfl
          have h1 : restG[p / 4]'(by omega) = (T.map shCross)[k]'(by simpa using hk) := by
            simpa [restG, hr_eq6, ← hlen6] using
              h_getElem_append_right (mkGraft6 x₀ x₁ x₂ y₀ y₁ y₂) (T.map shCross) k
                (by simpa using hk) (by simpa [restG, hr_eq6, ← hlen6] using (show p / 4 < restG.length by omega))
          rw [h1, List.getElem_map]
        have hgetMT : D_M[p / 4]'(by omega) = T[k]'hk := by
          have hlen6 : (mk6Curls x₀ x₁ x₂ y₀ y₁ y₂).length = 6 := rfl
          have h1 : D_M = mk6Curls x₀ x₁ x₂ y₀ y₁ y₂ ++ T := hLCr
          simpa [h1, hr_eq6, ← hlen6] using
            h_getElem_append_right (mk6Curls x₀ x₁ x₂ y₀ y₁ y₂) T k hk
              (by simpa [h1, hr_eq6, ← hlen6] using (show p / 4 < D_M.length by omega))
        rw [hgetRT, hgetMT]
        have hsh_eq : ∀ u : ℕ, (u + sh == a + sh) = (u == a) := by
          intro u; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with
          hj | hj | hj | hj <;> simp [crossEntryAt, shCross, hj, hsh_eq]
    have h4len : 4 * D_G.length = 4 * n₀ + 4 * n := by rw [hDG_len]; omega
    unfold entryPortOfArc
    change ((List.range (4 * D_G.length)).find? P_G).getD 0 = _
    rw [h4len, h_range_add (4 * n₀) (4 * n),
      h_find_append_of_false _ _ P_G hPG_base,
      h_find_map_congr (List.range (4 * n)) (fun k => 4 * n₀ + k) P_G P_M hPG_shift,
      hpEnt_find]
    rfl

  
  let replaceCrossing : ℕ → ℕ → Crossing → Crossing := fun aOld aNew c =>
    let isPos := c.2.2.2.2
    (if c.1 == aOld then aNew else c.1,
     if (c.2.1 == aOld) && !isPos then aNew else c.2.1,
     c.2.2.1,
     if (c.2.2.2.1 == aOld) && isPos then aNew else c.2.2.2.1,
     isPos)

  have h_replaceArcAtEntry_map : ∀ (D : PlanarDiagram) (aOld aNew : ℕ),
      replaceArcAtEntry D aOld aNew = D.map (replaceCrossing aOld aNew) := by
    intro D aOld aNew
    apply List.ext_getElem
    · simp [replaceArcAtEntry]
    · intro r hr1 hr2
      have hr : r < D.length := by simpa [replaceArcAtEntry] using hr1
      simp only [replaceArcAtEntry, List.getElem_map, List.getElem_range]
      rw [h_getD_eq_getElem D r (0, 0, 0, 0, true) hr]
      have hp0 : refPortIn D (4 * r) = true := by
        unfold refPortIn
        have hd : (4 * r) / 4 = r := by omega
        have hm : (4 * r) % 4 = 0 := by omega
        simp [hd, hm]
      have hp1 : refPortIn D (4 * r + 1) = !(D[r]'hr).2.2.2.2 := by
        unfold refPortIn
        have hd : (4 * r + 1) / 4 = r := by omega
        have hm : (4 * r + 1) % 4 = 1 := by omega
        simp [hd, hm, dif_pos hr, crossingIsPos]
      have hp2 : refPortIn D (4 * r + 2) = false := by
        unfold refPortIn
        have hd : (4 * r + 2) / 4 = r := by omega
        have hm : (4 * r + 2) % 4 = 2 := by omega
        simp [hd, hm]
      have hp3 : refPortIn D (4 * r + 3) = (D[r]'hr).2.2.2.2 := by
        unfold refPortIn
        have hd : (4 * r + 3) / 4 = r := by omega
        have hm : (4 * r + 3) % 4 = 3 := by omega
        simp [hd, hm, dif_pos hr, crossingIsPos]
      simp [replaceCrossing, hp0, hp1, hp2, hp3]

  have h_replace_graft_comm : ∀ {D : PlanarDiagram} {aOld aNew : ℕ},
      ModelCrSplit D → 10 ≤ aOld → 10 ≤ aNew →
      ModelCrSplit (replaceArcAtEntry D aOld aNew) ∧
      replaceArcAtEntry (graftCr D) (aOld + sh) (aNew + sh) =
        graftCr (replaceArcAtEntry D aOld aNew) := by
    intro D aOld aNew ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hDCr⟩ haOld haNew
    let y₀' := if y₀ == aOld then aNew else y₀
    let y₁' := if y₁ == aOld then aNew else y₁
    let y₂' := if y₂ == aOld then aNew else y₂
    have hy₀' : 10 ≤ y₀' := by dsimp [y₀']; split_ifs <;> omega
    have hy₁' : 10 ≤ y₁' := by dsimp [y₁']; split_ifs <;> omega
    have hy₂' : 10 ≤ y₂' := by dsimp [y₂']; split_ifs <;> omega
    have hne1 : 1 ≠ aOld := by omega
    have hne2 : 2 ≠ aOld := by omega
    have hne3 : 3 ≠ aOld := by omega
    have hne4 : 4 ≠ aOld := by omega
    have hne5 : 5 ≠ aOld := by omega
    have hne6 : 6 ≠ aOld := by omega
    have hne7 : 7 ≠ aOld := by omega
    have hne8 : 8 ≠ aOld := by omega
    have hne9 : 9 ≠ aOld := by omega
    have hRepD : replaceArcAtEntry D aOld aNew =
        mk6Curls x₀ x₁ x₂ y₀' y₁' y₂' ++ T.map (replaceCrossing aOld aNew) := by
      rw [h_replaceArcAtEntry_map, hDCr, List.map_append]
      congr 1
      dsimp only [mk6Curls, replaceCrossing, y₀', y₁', y₂']
      simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9]
    have hSplitRep : ModelCrSplit (replaceArcAtEntry D aOld aNew) := by
      refine ⟨x₀, x₁, x₂, y₀', y₁', y₂', T.map (replaceCrossing aOld aNew),
        hx₀, hx₁, hx₂, hy₀', hy₁', hy₂', ?_, hRepD⟩
      intro c' hc'
      rw [List.mem_map] at hc'
      rcases hc' with ⟨c, hc, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hT c hc
      dsimp only [replaceCrossing]
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, h3, by split_ifs <;> omega⟩
    refine ⟨hSplitRep, ?_⟩
    rw [hRepD, hDCr, h_graftCr_eval, h_graftCr_eval, h_replaceArcAtEntry_map]
    simp only [List.map_append]
    have hgtK : K < aOld + sh := by dsimp [K, sh]; omega
    have hsh_eq : ∀ u : ℕ, (u + sh == aOld + sh) = (u == aOld) := by
      intro u; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
    congr 1
    · congr 1
      · apply h_map_id_of_eq
        intro c hc
        obtain ⟨hc1, hc2, hc3, hc4⟩ := hBaseCrBound c hc
        rcases c with ⟨u1, u2, u3, u4, b⟩
        dsimp only at hc1 hc2 hc3 hc4
        have hu1 : u1 ≠ aOld + sh := by omega
        have hu2 : u2 ≠ aOld + sh := by omega
        have hu4 : u4 ≠ aOld + sh := by omega
        simp [replaceCrossing, hu1, hu2, hu4]
      · have hla0' : G.la0 ≠ aOld + sh := by omega
        have hla1' : G.la1 ≠ aOld + sh := by omega
        have hla2' : G.la2 ≠ aOld + sh := by omega
        have hoa0' : G.oa0 ≠ aOld + sh := by omega
        have hoa1' : G.oa1 ≠ aOld + sh := by omega
        have hoa2' : G.oa2 ≠ aOld + sh := by omega
        have hlb0' : G.lb0 ≠ aOld + sh := by omega
        have hlb1' : G.lb1 ≠ aOld + sh := by omega
        have hlb2' : G.lb2 ≠ aOld + sh := by omega
        have hy0_if : (if y₀ = aOld then aNew + sh else y₀ + sh) = y₀' + sh := by
          by_cases h : y₀ = aOld <;> simp [y₀', h]
        have hy1_if : (if y₁ = aOld then aNew + sh else y₁ + sh) = y₁' + sh := by
          by_cases h : y₁ = aOld <;> simp [y₁', h]
        have hy2_if : (if y₂ = aOld then aNew + sh else y₂ + sh) = y₂' + sh := by
          by_cases h : y₂ = aOld <;> simp [y₂', h]
        dsimp only [mkGraft6, replaceCrossing]
        simp [hla0', hla1', hla2', hoa0', hoa1', hoa2', hlb0', hlb1', hlb2',
          hsh_eq, hy0_if, hy1_if, hy2_if]
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro c _
      rcases c with ⟨u1, u2, u3, u4, b⟩
      dsimp only [Function.comp, shCross, replaceCrossing]
      simp only [hsh_eq]
      congr 1
      · split_ifs <;> rfl
      · congr 1
        · split_ifs <;> rfl
        · congr 1
          · split_ifs <;> rfl

  have h_step_r2Add : ∀ (L : CheckerboardLink) (v : R2Variant),
      ValidModelState L →
      IsValidCheckerboardLink (embedGraft G L) →
      checkModelStep L (ModelAction.r2Add v) = true →
      ValidModelState (stepModel L (ModelAction.r2Add v)) ∧
      CheckerboardZeroStep (embedGraft G L)
        (embedGraft G (stepModel L (ModelAction.r2Add v))) := by
    intro L v hVL hValGL hStep
    let n := L.crossings.length
    let L' := applyR2Add L v
    have hStep' := hStep
    simp only [checkModelStep, Bool.and_eq_true, Nat.ble_eq] at hStep'
    rcases hStep' with ⟨hn9, hColBool⟩
    have hColL : r2ColorsCompatible L v := by
      unfold r2ColorsCompatibleBool at hColBool
      unfold r2ColorsCompatible
      cases v <;> simpa [beq_iff_eq] using hColBool
    have hValL' : IsValidCheckerboardLink L' := hR2Val L v hVL.1 (by omega) hColL
    have hSplit0 : ModelCrSplit L.crossings := h_split_of_validModel hVL
    obtain ⟨hSplit1, hComm1⟩ :=
      h_replace_graft_comm hSplit0 (aOld := 2 * n - 1) (aNew := 2 * n + 2) (by omega) (by omega)
    obtain ⟨hSplit2, hComm2⟩ :=
      h_replace_graft_comm hSplit1 (aOld := 2 * n) (aNew := 2 * n + 4) (by omega) (by omega)
    rcases hSplit2 with ⟨x₀', x₁', x₂', y₀', y₁', y₂', T',
      hx₀', hx₁', hx₂', hy₀', hy₁', hy₂', hT', hBaseCrM⟩
    have hSplitL' : ModelCrSplit L'.crossings := by
      dsimp only [L', applyR2Add]
      refine ⟨x₀', x₁', x₂', y₀', y₁', y₂',
        T' ++ (let m := match v with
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
               (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 1, true)]; m),
        hx₀', hx₁', hx₂', hy₀', hy₁', hy₂', ?_, ?_⟩
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hcT | hcSuf
        · exact hT' c hcT
        · cases v <;>
            (simp at hcSuf;
             rcases hcSuf with rfl | rfl <;>
               (dsimp only; dsimp [n]; refine ⟨by omega, by omega, by omega, by omega⟩))
      · change replaceArcAtEntry (replaceArcAtEntry L.crossings (2 * n - 1) (2 * n + 2))
            (2 * n) (2 * n + 4) ++ _ = _
        rw [hBaseCrM, List.append_assoc]
        cases v <;> rfl
    have hL'Len : 9 ≤ L'.crossings.length := by
      dsimp only [L', applyR2Add]
      rw [h_replaceArcAtEntry_map, h_replaceArcAtEntry_map]
      cases v <;> (simp; omega)
    have hVL' : ValidModelState L' := h_validModel_of_split hValL' hL'Len hSplitL'
    
    have hGL_len : (embedGraft G L).crossings.length = n₀ + n := h_graftCr_len hSplit0
    have h2nG_sub1 : 2 * (embedGraft G L).crossings.length - 1 = (2 * n - 1) + sh := by
      rw [hGL_len]; dsimp [sh]; omega
    have h2nG_0 : 2 * (embedGraft G L).crossings.length = 2 * n + sh := by
      rw [hGL_len]; dsimp [sh]; omega
    have h2nG_1 : 2 * (embedGraft G L).crossings.length + 1 = (2 * n + 1) + sh := by
      rw [hGL_len]; dsimp [sh]; omega
    have h2nG_2 : 2 * (embedGraft G L).crossings.length + 2 = (2 * n + 2) + sh := by
      rw [hGL_len]; dsimp [sh]; omega
    have h2nG_3 : 2 * (embedGraft G L).crossings.length + 3 = (2 * n + 3) + sh := by
      rw [hGL_len]; dsimp [sh]; omega
    have h2nG_4 : 2 * (embedGraft G L).crossings.length + 4 = (2 * n + 4) + sh := by
      rw [hGL_len]; dsimp [sh]; omega
    have hpEnt1_G : entryPortOfArc (embedGraft G L).crossings
        (2 * (embedGraft G L).crossings.length - 1) =
        4 * n₀ + entryPortOfArc L.crossings (2 * n - 1) := by
      rw [h2nG_sub1]
      exact h_entryPort_graft_shift hVL (by omega) (by omega)
    have hpEnt2_G : entryPortOfArc (embedGraft G L).crossings
        (2 * (embedGraft G L).crossings.length) =
        4 * n₀ + entryPortOfArc L.crossings (2 * n) := by
      rw [h2nG_0]
      exact h_entryPort_graft_shift hVL (by omega) (by omega)
    have hcR1_G : (embedGraft G L).cornerColor.getD
        (entryPortOfArc (embedGraft G L).crossings
          (2 * (embedGraft G L).crossings.length - 1)) false =
        L.cornerColor.getD (entryPortOfArc L.crossings (2 * n - 1)) false := by
      rw [hpEnt1_G]
      change (G.baseCc ++ L.cornerColor).getD (4 * n₀ + _) false = _
      rw [← hBaseCcLen', h_getD_append_right]
    have hcR2_G : (embedGraft G L).cornerColor.getD
        (entryPortOfArc (embedGraft G L).crossings
          (2 * (embedGraft G L).crossings.length)) false =
        L.cornerColor.getD (entryPortOfArc L.crossings (2 * n)) false := by
      rw [hpEnt2_G]
      change (G.baseCc ++ L.cornerColor).getD (4 * n₀ + _) false = _
      rw [← hBaseCcLen', h_getD_append_right]
    have hColG : r2ColorsCompatible (embedGraft G L) v := by
      dsimp only [r2ColorsCompatible] at hColL ⊢
      rw [hcR1_G, hcR2_G]
      exact hColL
    have hpEnt1_lt : entryPortOfArc L.crossings (2 * n - 1) < L.portSurfComp.length := by
      rw [hVL.1.2.2.2.1]
      obtain ⟨_, _, hpEq, hpLt⟩ :=
        h_entryPort_model (L := L) (a := 2 * n - 1) hVL.1 (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
      rw [hpEq]; exact hpLt
    have hpEnt2_lt : entryPortOfArc L.crossings (2 * n) < L.portSurfComp.length := by
      rw [hVL.1.2.2.2.1]
      obtain ⟨_, _, hpEq, hpLt⟩ :=
        h_entryPort_model (L := L) (a := 2 * n) hVL.1 (by omega) (by dsimp [n]; omega) (by dsimp [n]; omega)
      rw [hpEq]; exact hpLt
    have hα1_G : (embedGraft G L).portSurfComp.getD
        (entryPortOfArc (embedGraft G L).crossings
          (2 * (embedGraft G L).crossings.length - 1)) 0 =
        graftSurfMap G (L.portSurfComp.getD (entryPortOfArc L.crossings (2 * n - 1)) 0) := by
      rw [hpEnt1_G]
      change (G.baseSc ++ L.portSurfComp.map (graftSurfMap G)).getD (4 * n₀ + _) 0 = _
      rw [← hBaseScLen', h_getD_append_right]
      exact h_getD_map_lt L.portSurfComp (graftSurfMap G) _ 0 0 hpEnt1_lt
    have hα2_G : (embedGraft G L).portSurfComp.getD
        (entryPortOfArc (embedGraft G L).crossings
          (2 * (embedGraft G L).crossings.length)) 0 =
        graftSurfMap G (L.portSurfComp.getD (entryPortOfArc L.crossings (2 * n)) 0) := by
      rw [hpEnt2_G]
      change (G.baseSc ++ L.portSurfComp.map (graftSurfMap G)).getD (4 * n₀ + _) 0 = _
      rw [← hBaseScLen', h_getD_append_right]
      exact h_getD_map_lt L.portSurfComp (graftSurfMap G) _ 0 0 hpEnt2_lt
    have hBaseCrG : replaceArcAtEntry
        (replaceArcAtEntry (embedGraft G L).crossings
          (2 * (embedGraft G L).crossings.length - 1)
          (2 * (embedGraft G L).crossings.length + 2))
        (2 * (embedGraft G L).crossings.length)
        (2 * (embedGraft G L).crossings.length + 4) =
        G.baseCr ++ mkGraft6 x₀' x₁' x₂' y₀' y₁' y₂' ++ T'.map shCross := by
      rw [h2nG_sub1, h2nG_2, h2nG_4, h2nG_0, h_embedGraft_cr L, hComm1, hComm2,
        hBaseCrM, h_graftCr_eval]
    have hCommR2 : applyR2Add (embedGraft G L) v = embedGraft G L' := by
      have hCrEq : (applyR2Add (embedGraft G L) v).crossings = (embedGraft G L').crossings := by
        rw [h_embedGraft_cr L']
        cases v <;>
          (dsimp only [L', applyR2Add];
           rw [hBaseCrG, h2nG_1, h2nG_2, h2nG_3, h2nG_4, h2nG_sub1, h2nG_0];
           dsimp only [n] at hBaseCrM ⊢;
           change _ = graftCr (replaceArcAtEntry (replaceArcAtEntry L.crossings (2 * L.crossings.length - 1) (2 * L.crossings.length + 2))
             (2 * L.crossings.length) (2 * L.crossings.length + 4) ++ [_, _]);
           rw [hBaseCrM];
           conv_rhs => rw [List.append_assoc, h_graftCr_eval, List.map_append];
           simp only [List.append_assoc];
           rfl)
      have hCcEq : (applyR2Add (embedGraft G L) v).cornerColor = (embedGraft G L').cornerColor := by
        cases v <;>
          (dsimp only [L', applyR2Add];
           rw [hcR2_G];
           simp [embedGraft, List.append_assoc, n])
      have hScEq : (applyR2Add (embedGraft G L) v).portSurfComp = (embedGraft G L').portSurfComp := by
        cases v <;>
          (dsimp only [L', applyR2Add];
           rw [hα1_G, hα2_G];
           simp [embedGraft, List.map_append, List.append_assoc, n])
      have hNf : (applyR2Add (embedGraft G L) v).numFree = (embedGraft G L').numFree := by
        cases v <;> rfl
      have hFrc : (applyR2Add (embedGraft G L) v).freeRightColor = (embedGraft G L').freeRightColor := by
        cases v <;> rfl
      have hNsc : (applyR2Add (embedGraft G L) v).numSecondComps = (embedGraft G L').numSecondComps := by
        cases v <;> rfl
      have hFsc : (applyR2Add (embedGraft G L) v).freeSurfComp = (embedGraft G L').freeSurfComp := by
        cases v <;> rfl
      exact h_cb_ext hCrEq hNf hCcEq hFrc hNsc hScEq hFsc
    have hValGL' : IsValidCheckerboardLink (embedGraft G L') := by
      rw [← hCommR2]
      exact hR2Val (embedGraft G L) v hValGL (by omega) hColG
    have hElem : ElementaryMovieStep (embedGraft G L) (embedGraft G L') 0 := by
      rw [← hCommR2]
      exact ElementaryMovieStep.r2Add (embedGraft G L) v (by omega) hColG
    exact ⟨hVL', hValGL, hValGL', hElem⟩

  
  have h_step_r3Slide : ∀ (L : CheckerboardLink) (lToR : Bool),
      ValidModelState L →
      IsValidCheckerboardLink (embedGraft G L) →
      checkModelStep L (ModelAction.r3Slide lToR) = true →
      ValidModelState (stepModel L (ModelAction.r3Slide lToR)) ∧
      CheckerboardZeroStep (embedGraft G L)
        (embedGraft G (stepModel L (ModelAction.r3Slide lToR))) := by
    intro L lToR hVL hValGL hStep
    let n := L.crossings.length
    let L' := stepModel L (ModelAction.r3Slide lToR)
    have hStep' := hStep
    dsimp only [checkModelStep] at hStep'
    rcases hpExt : extractModelR3Params L lToR with
      ⟨a₁, a₂, a₃, m₁, m₂, m₃, b₁, b₂, b₃, c₀, s₁, s₂, s₃⟩
    rw [hpExt] at hStep'
    dsimp only at hStep'
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq,
      List.all_eq_true] at hStep'
    rcases hStep' with ⟨hn9, ⟨⟨⟨⟨⟨hmNdBool, hAll10⟩, hFreshBool⟩, hExpCr⟩, hExpCc⟩, hExpSc⟩⟩
    let baseM : CheckerboardLink :=
      { L with
        crossings := L.crossings.take (n - 3)
        cornerColor := L.cornerColor.take (4 * (n - 3))
        portSurfComp := L.portSurfComp.take (4 * (n - 3)) }
    let pair := mkR3Pair baseM a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
    let expected := if lToR then pair.1 else pair.2
    have hL'_eq : L' = (if lToR then pair.2 else pair.1) := by
      dsimp only [L', stepModel]
      rw [hpExt]
    have hExpEq : expected = L :=
      h_cb_ext hExpCr
        (by dsimp [expected, pair, mkR3Pair, baseM]; cases lToR <;> rfl)
        hExpCc
        (by dsimp [expected, pair, mkR3Pair, baseM]; cases lToR <;> rfl)
        (by dsimp [expected, pair, mkR3Pair, baseM]; cases lToR <;> rfl)
        hExpSc
        (by dsimp [expected, pair, mkR3Pair, baseM]; cases lToR <;> rfl)
    have hPairM : pair = (L, L') ∨ pair = (L', L) := by
      rw [hL'_eq, ← hExpEq]
      dsimp only [expected]
      cases hl : lToR
      · right; cases pair; rfl
      · left; cases pair; rfl
    have hmNd : List.Nodup [m₁, m₂, m₃] := h_r3Nodup [m₁, m₂, m₃] hmNdBool
    have hmFresh : ∀ m ∈ [m₁, m₂, m₃],
        m ∉ diagramAllArcsFlat baseM.crossings ∧ m ∉ [a₁, a₂, a₃, b₁, b₂, b₃] := by
      intro m hm
      obtain ⟨hc1, hc2⟩ := hFreshBool m hm
      refine ⟨?_, ?_⟩
      · intro hmem
        have hc : (diagramAllArcsFlat baseM.crossings).contains m = true :=
          List.contains_iff_mem.mpr hmem
        rw [hc1] at hc; cases hc
      · intro hmem
        have hc : [a₁, a₂, a₃, b₁, b₂, b₃].contains m = true :=
          List.contains_iff_mem.mpr hmem
        rw [hc2] at hc; cases hc
    have hBaseMCrLen : baseM.crossings.length = n - 3 := by
      dsimp [baseM]; simp [n]
    have hBaseMCcLen : baseM.cornerColor.length = 4 * baseM.crossings.length := by
      rw [hBaseMCrLen]; dsimp [baseM]; rw [List.length_take, hVL.1.2.1]; omega
    have hBaseMScLen : baseM.portSurfComp.length = 4 * baseM.crossings.length := by
      rw [hBaseMCrLen]; dsimp [baseM]; rw [List.length_take, hVL.1.2.2.2.1]; omega
    have hValL' : IsValidCheckerboardLink L' :=
      hR3Val baseM L L' a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
        hVL.1 hBaseMCcLen hBaseMScLen hmNd hmFresh hPairM
    obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, T, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT, hLCr⟩ :=
      h_split_of_validModel hVL
    let T_base := T.take (n - 9)
    have hBaseMCrEq : baseM.crossings = mk6Curls x₀ x₁ x₂ y₀ y₁ y₂ ++ T_base := by
      change L.crossings.take (n - 3) = _
      have hn3 : n - 3 = (n - 9) + 6 := by omega
      rw [hLCr, hn3]
      rfl
    have ha₁ : 10 ≤ a₁ := hAll10 a₁ (by simp)
    have ha₂ : 10 ≤ a₂ := hAll10 a₂ (by simp)
    have ha₃ : 10 ≤ a₃ := hAll10 a₃ (by simp)
    have hm₁ : 10 ≤ m₁ := hAll10 m₁ (by simp)
    have hm₂ : 10 ≤ m₂ := hAll10 m₂ (by simp)
    have hm₃ : 10 ≤ m₃ := hAll10 m₃ (by simp)
    have hb₁ : 10 ≤ b₁ := hAll10 b₁ (by simp)
    have hb₂ : 10 ≤ b₂ := hAll10 b₂ (by simp)
    have hb₃ : 10 ≤ b₃ := hAll10 b₃ (by simp)
    have hT_base_10 : ∀ c ∈ T_base, 10 ≤ c.1 ∧ 10 ≤ c.2.1 ∧ 10 ≤ c.2.2.1 ∧ 10 ≤ c.2.2.2.1 :=
      fun c hc => hT c (List.mem_of_mem_take hc)
    have hSplitL' : ModelCrSplit L'.crossings := by
      rw [hL'_eq]
      cases lToR
      · refine ⟨x₀, x₁, x₂, y₀, y₁, y₂,
          T_base ++ [(a₁, m₁, m₂, a₂, true), (m₂, m₃, b₃, a₃, true), (m₁, b₁, b₂, m₃, true)],
          hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, ?_, ?_⟩
        · intro c hc
          rw [List.mem_append] at hc
          rcases hc with hcB | hcR
          · exact hT_base_10 c hcB
          · simp at hcR
            rcases hcR with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩
        · simp [pair, mkR3Pair, hBaseMCrEq, List.append_assoc]
      · refine ⟨x₀, x₁, x₂, y₀, y₁, y₂,
          T_base ++ [(a₂, m₁, m₂, a₃, true), (a₁, b₁, m₃, m₁, true), (m₃, b₂, b₃, m₂, true)],
          hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, ?_, ?_⟩
        · intro c hc
          rw [List.mem_append] at hc
          rcases hc with hcB | hcR
          · exact hT_base_10 c hcB
          · simp at hcR
            rcases hcR with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩
        · simp [pair, mkR3Pair, hBaseMCrEq, List.append_assoc]
    have hL'Len : 9 ≤ L'.crossings.length := by
      rw [hL'_eq]
      cases lToR <;> (dsimp [pair, mkR3Pair]; rw [List.length_append, hBaseMCrLen]; simp; omega)
    have hVL' : ValidModelState L' := h_validModel_of_split hValL' hL'Len hSplitL'
    
    let baseG := embedGraft G baseM
    have hBaseGCrEq : baseG.crossings =
        G.baseCr ++ mkGraft6 x₀ x₁ x₂ y₀ y₁ y₂ ++ T_base.map shCross := by
      change (embedGraft G baseM).crossings = _
      rw [h_embedGraft_cr baseM, hBaseMCrEq, h_graftCr_eval]
    have hPairG_eq : mkR3Pair baseG
        (a₁ + sh) (a₂ + sh) (a₃ + sh) (m₁ + sh) (m₂ + sh) (m₃ + sh) (b₁ + sh) (b₂ + sh) (b₃ + sh)
        c₀ (graftSurfMap G s₁) (graftSurfMap G s₂) (graftSurfMap G s₃) =
        (embedGraft G pair.1, embedGraft G pair.2) := by
      apply Prod.ext
      · refine h_cb_ext ?_ rfl ?_ rfl rfl ?_ rfl
        · rw [h_embedGraft_cr pair.1]
          dsimp only [mkR3Pair, pair]
          rw [hBaseGCrEq, hBaseMCrEq]
          conv_rhs => rw [List.append_assoc, h_graftCr_eval, List.map_append]
          simp only [List.append_assoc]
          rfl
        · dsimp only [mkR3Pair, pair, baseG, embedGraft]
          simp [List.append_assoc]
        · dsimp only [mkR3Pair, pair, baseG, embedGraft]
          simp [List.map_append, List.append_assoc]
      · refine h_cb_ext ?_ rfl ?_ rfl rfl ?_ rfl
        · rw [h_embedGraft_cr pair.2]
          dsimp only [mkR3Pair, pair]
          rw [hBaseGCrEq, hBaseMCrEq]
          conv_rhs => rw [List.append_assoc, h_graftCr_eval, List.map_append]
          simp only [List.append_assoc]
          rfl
        · dsimp only [mkR3Pair, pair, baseG, embedGraft]
          simp [List.append_assoc]
        · dsimp only [mkR3Pair, pair, baseG, embedGraft]
          simp [List.map_append, List.append_assoc]
    have hPairG :
        mkR3Pair baseG
          (a₁ + sh) (a₂ + sh) (a₃ + sh) (m₁ + sh) (m₂ + sh) (m₃ + sh)
          (b₁ + sh) (b₂ + sh) (b₃ + sh) c₀
          (graftSurfMap G s₁) (graftSurfMap G s₂) (graftSurfMap G s₃) =
          (embedGraft G L, embedGraft G L') ∨
        mkR3Pair baseG
          (a₁ + sh) (a₂ + sh) (a₃ + sh) (m₁ + sh) (m₂ + sh) (m₃ + sh)
          (b₁ + sh) (b₂ + sh) (b₃ + sh) c₀
          (graftSurfMap G s₁) (graftSurfMap G s₂) (graftSurfMap G s₃) =
          (embedGraft G L', embedGraft G L) := by
      rw [hPairG_eq]
      rcases hPairM with h1 | h2
      · left; rw [h1]
      · right; rw [h2]
    have hmGNd : List.Nodup [m₁ + sh, m₂ + sh, m₃ + sh] := by
      simp [List.nodup_cons] at hmNd ⊢
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    have hmGFresh : ∀ m' ∈ [m₁ + sh, m₂ + sh, m₃ + sh],
        m' ∉ diagramAllArcsFlat baseG.crossings ∧
        m' ∉ [a₁ + sh, a₂ + sh, a₃ + sh, b₁ + sh, b₂ + sh, b₃ + sh] := by
      have hSingle : ∀ m ∈ [m₁, m₂, m₃], 10 ≤ m →
          m + sh ∉ diagramAllArcsFlat baseG.crossings ∧
          m + sh ∉ [a₁ + sh, a₂ + sh, a₃ + sh, b₁ + sh, b₂ + sh, b₃ + sh] := by
        intro m hm hm10
        obtain ⟨hmNotBase, hmNotExt⟩ := hmFresh m hm
        have hgtK : K < m + sh := by dsimp [K, sh]; omega
        refine ⟨?_, ?_⟩
        · rw [hBaseGCrEq]
          unfold diagramAllArcsFlat at hmNotBase ⊢
          rw [hBaseMCrEq] at hmNotBase
          simp only [List.flatMap_append, List.mem_append] at hmNotBase ⊢
          rintro ((hInBase | hIn6) | hInT)
          · have hb := (hBaseArcs (m + sh) hInBase).2
            omega
          · dsimp only [mkGraft6] at hIn6
            simp only [List.flatMap_cons, List.flatMap_nil, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at hIn6
            have hNot6 : m ∉ [x₀, x₁, x₂, y₀, y₁, y₂] := by
              intro hm6
              apply hmNotBase
              left
              dsimp only [mk6Curls]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
              rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hNot6
            omega
          · rw [List.mem_flatMap] at hInT
            rcases hInT with ⟨c', hc', hport⟩
            rw [List.mem_map] at hc'
            rcases hc' with ⟨c, hc, rfl⟩
            dsimp only [shCross] at hport
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hport
            have hm_c : m ∈ [c.1, c.2.1, c.2.2.1, c.2.2.2.1] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
            exact hmNotBase (Or.inr (List.mem_flatMap.mpr ⟨c, hc, hm_c⟩))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmNotExt ⊢
          omega
      intro m' hm'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl | rfl
      · exact hSingle m₁ (by simp) hm₁
      · exact hSingle m₂ (by simp) hm₂
      · exact hSingle m₃ (by simp) hm₃
    have hBaseGCrLen : baseG.crossings.length = n₀ + (n - 3) := by
      have hSplitBaseM : ModelCrSplit baseM.crossings :=
        ⟨x₀, x₁, x₂, y₀, y₁, y₂, T_base, hx₀, hx₁, hx₂, hy₀, hy₁, hy₂, hT_base_10, hBaseMCrEq⟩
      change (graftCr baseM.crossings).length = n₀ + (n - 3)
      simpa [hBaseMCrLen] using h_graftCr_len hSplitBaseM
    have hBaseGCcLen : baseG.cornerColor.length = 4 * baseG.crossings.length := by
      change (G.baseCc ++ baseM.cornerColor).length = _
      rw [List.length_append, hBaseCcLen', hBaseMCcLen, hBaseMCrLen, hBaseGCrLen]
      omega
    have hBaseGScLen : baseG.portSurfComp.length = 4 * baseG.crossings.length := by
      change (G.baseSc ++ baseM.portSurfComp.map (graftSurfMap G)).length = _
      rw [List.length_append, List.length_map, hBaseScLen', hBaseMScLen, hBaseMCrLen, hBaseGCrLen]
      omega
    have hValGL' : IsValidCheckerboardLink (embedGraft G L') :=
      hR3Val baseG (embedGraft G L) (embedGraft G L')
        (a₁ + sh) (a₂ + sh) (a₃ + sh) (m₁ + sh) (m₂ + sh) (m₃ + sh)
        (b₁ + sh) (b₂ + sh) (b₃ + sh) c₀
        (graftSurfMap G s₁) (graftSurfMap G s₂) (graftSurfMap G s₃)
        hValGL hBaseGCcLen hBaseGScLen hmGNd hmGFresh hPairG
    have hElem : ElementaryMovieStep (embedGraft G L) (embedGraft G L') 0 :=
      ElementaryMovieStep.r3Slide baseG (embedGraft G L) (embedGraft G L')
        (a₁ + sh) (a₂ + sh) (a₃ + sh) (m₁ + sh) (m₂ + sh) (m₃ + sh)
        (b₁ + sh) (b₂ + sh) (b₃ + sh) c₀
        (graftSurfMap G s₁) (graftSurfMap G s₂) (graftSurfMap G s₃)
        ⟨hmGNd, hmGFresh⟩ hPairG
    exact ⟨hVL', hValGL, hValGL', hElem⟩

  
  induction acts generalizing M with
  | nil =>
      exact ⟨hValGM, Relation.ReflTransGen.refl⟩
  | cons act rest ih =>
      simp only [checkModelScript, Bool.and_eq_true] at hChk
      rcases hChk with ⟨hStep, hRest⟩
      have hOne : ValidModelState (stepModel M act) ∧
          CheckerboardZeroStep (embedGraft G M) (embedGraft G (stepModel M act)) := by
        cases act with
        | relabel img => exact h_step_relabel M img hVM hValGM hStep
        | swap r => exact h_step_swap M r hVM hValGM hStep
        | r2Add v => exact h_step_r2Add M v hVM hValGM hStep
        | r3Slide lToR => exact h_step_r3Slide M lToR hVM hValGM hStep
      rcases hOne with ⟨hVM', hZStep⟩
      obtain ⟨hValEnd, hMovRest⟩ := ih (stepModel M act) hVM' hZStep.2.1 hRest
      exact ⟨hValEnd, Relation.ReflTransGen.trans (Relation.ReflTransGen.single hZStep) hMovRest⟩


theorem oriented_r3_template_movies (L₁ L₂ : CheckerboardLink)
    (hVal₁ : IsValidCheckerboardLink L₁)
    (hVal₂ : IsValidCheckerboardLink L₂)
    (hR3 : R3TemplateStep L₁ L₂) :
    CheckerboardZeroMovie L₁ L₂ :=
by
  have ⟨hZeroStepSymm, hNonR3Mov⟩ := perm_and_r1_r2_template_movies
  have ⟨hRelabelVal, hSwapVal, hR1Val, hR2Val, hR3Val⟩ := forward_step_preserves_valid

  have zero_movie_symm : ∀ {A B : CheckerboardLink},
      CheckerboardZeroMovie A B → CheckerboardZeroMovie B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (hZeroStepSymm _ _ hbc)) ih

  have perm_equiv_zero_movie : ∀ {A B : CheckerboardLink},
      IsValidCheckerboardLink A → IsValidCheckerboardLink B →
      DiagramPermEquiv A B → CheckerboardZeroMovie A B := by
    intro A B hA hB hPerm
    exact hNonR3Mov A B hA hB
      (Or.inl ⟨B, B, hB, hB,
        Relation.ReflTransGen.single ⟨hA, hB, Or.inl hPerm⟩,
        Relation.ReflTransGen.refl,
        Or.inl rfl⟩)

  have mkOrientedR3Side_neg : ∀ (base : CheckerboardLink) (cyc oT oM oB sideRhs : Bool)
      (aT aM aB mT mM mB bT bM bB : ℕ) (cTri : Bool) (sT sM sB : ℕ),
      mkOrientedR3Side base cyc (!oT) (!oM) (!oB) sideRhs aT aM aB mT mM mB bT bM bB (!cTri) sT sM sB =
        mkOrientedR3Side base cyc oT oM oB (!sideRhs) aT aM aB mT mM mB bT bM bB cTri sT sM sB := by
    intro base cyc oT oM oB sideRhs aT aM aB mT mM mB bT bM bB cTri sT sM sB
    cases cyc <;> cases oT <;> cases oM <;> cases oB <;> cases sideRhs <;> cases cTri <;> rfl

  
  let lhsModelScript : Bool → Bool → Bool → List ModelAction
    | false, true, true =>
        [ModelAction.relabel [17,18,10,11,12,13,14,15,16], ModelAction.r2Add R2Variant.coNegPos,
         ModelAction.swap 8, ModelAction.swap 7, ModelAction.swap 9, ModelAction.swap 8,
         ModelAction.r3Slide false,
         ModelAction.swap 6, ModelAction.swap 8, ModelAction.swap 7, ModelAction.swap 8, ModelAction.swap 9,
         ModelAction.relabel [12,20,22,13,19,21,17,10,11,14,18,15,16]]
    | false, true, false =>
        [ModelAction.relabel [10,17,18,11,12,13,14,15,16], ModelAction.r2Add R2Variant.coNegPos,
         ModelAction.swap 7, ModelAction.swap 6, ModelAction.swap 8, ModelAction.swap 7,
         ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 9,
         ModelAction.r3Slide true,
         ModelAction.swap 7, ModelAction.swap 6, ModelAction.swap 8, ModelAction.swap 7,
         ModelAction.swap 8, ModelAction.swap 9,
         ModelAction.relabel [10,13,20,22,18,19,21,11,12,15,14,16,17]]
    | false, false, true =>
        [ModelAction.relabel [17,10,11,12,13,18,14,15,16], ModelAction.r2Add R2Variant.antiRight,
         ModelAction.swap 6, ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 7,
         ModelAction.swap 8, ModelAction.swap 9,
         ModelAction.r3Slide true,
         ModelAction.swap 7, ModelAction.swap 6, ModelAction.swap 7,
         ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 9,
         ModelAction.relabel [11,18,20,12,19,17,21,10,15,14,22,16,13]]
    | false, false, false =>
        [ModelAction.relabel [10,17,18,11,12,13,14,15,16], ModelAction.r2Add R2Variant.coNegPos,
         ModelAction.relabel [21,10,11,12,13,14,15,16,17,18,19,22,20], ModelAction.r2Add R2Variant.coNegPos,
         ModelAction.relabel [10,11,12,13,14,15,16,17,26,18,19,20,21,25,22,23,24], ModelAction.r2Add R2Variant.coNegPos,
         ModelAction.swap 10, ModelAction.swap 12, ModelAction.swap 11, ModelAction.swap 13,
         ModelAction.swap 12, ModelAction.swap 13,
         ModelAction.r3Slide false,
         ModelAction.swap 10, ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 7, ModelAction.swap 6,
         ModelAction.swap 10, ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 7,
         ModelAction.swap 10, ModelAction.swap 9, ModelAction.swap 8,
         ModelAction.swap 11, ModelAction.swap 10, ModelAction.swap 9,
         ModelAction.swap 11, ModelAction.swap 10,
         ModelAction.swap 12, ModelAction.swap 11, ModelAction.swap 12, ModelAction.swap 13,
         ModelAction.relabel [22,18,19,28,30,24,11,12,29,23,10,15,27,17,25,13,14,20,26,16,21]]
    | true, true, true =>
        [ModelAction.r3Slide false,
         ModelAction.swap 7, ModelAction.swap 6, ModelAction.swap 7,
         ModelAction.relabel [10,11,12,13,14,15,17,18,16]]
    | true, true, false =>
        [ModelAction.relabel [10,18,11,17,12,13,14,15,16], ModelAction.r2Add R2Variant.antiLeft,
         ModelAction.relabel [10,22,11,12,13,14,15,16,17,18,19,21,20], ModelAction.r2Add R2Variant.coNegPos,
         ModelAction.swap 7, ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 10,
         ModelAction.swap 9, ModelAction.swap 11, ModelAction.swap 10,
         ModelAction.r3Slide true,
         ModelAction.swap 7, ModelAction.swap 6, ModelAction.swap 10, ModelAction.swap 9,
         ModelAction.swap 8, ModelAction.swap 7, ModelAction.swap 9, ModelAction.swap 8,
         ModelAction.swap 10, ModelAction.swap 9, ModelAction.swap 11,
         ModelAction.relabel [16,20,26,18,24,25,22,10,13,12,23,14,11,17,19,15,21]]
    | true, false, true =>
        [ModelAction.relabel [17,10,11,12,18,13,14,15,16], ModelAction.r2Add R2Variant.antiRight,
         ModelAction.relabel [10,11,12,22,13,14,15,16,17,21,18,19,20], ModelAction.r2Add R2Variant.antiRight,
         ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 11, ModelAction.swap 10,
         ModelAction.swap 9, ModelAction.swap 11,
         ModelAction.r3Slide true,
         ModelAction.swap 7, ModelAction.swap 6, ModelAction.swap 8, ModelAction.swap 7,
         ModelAction.swap 11, ModelAction.swap 10, ModelAction.swap 9, ModelAction.swap 8,
         ModelAction.swap 10, ModelAction.swap 9, ModelAction.swap 11,
         ModelAction.relabel [17,22,18,24,19,25,10,21,23,14,11,13,20,16,26,15,12]]
    | true, false, false =>
        [ModelAction.relabel [10,11,12,17,13,18,14,15,16], ModelAction.r2Add R2Variant.coPosNeg,
         ModelAction.relabel [10,11,12,21,13,14,15,16,17,18,19,22,20], ModelAction.r2Add R2Variant.coPosNeg,
         ModelAction.swap 6, ModelAction.swap 7, ModelAction.swap 9, ModelAction.swap 8,
         ModelAction.swap 11, ModelAction.swap 10, ModelAction.swap 9,
         ModelAction.r3Slide false,
         ModelAction.swap 11, ModelAction.swap 10, ModelAction.swap 9, ModelAction.swap 8,
         ModelAction.swap 7, ModelAction.swap 6, ModelAction.swap 8, ModelAction.swap 7,
         ModelAction.swap 9, ModelAction.swap 8, ModelAction.swap 11, ModelAction.swap 10,
         ModelAction.relabel [16,21,17,18,23,22,24,25,13,10,12,26,19,14,11,20,15]]

  let rhsModelScript : Bool → Bool → Bool → List ModelAction
    | false, true, true =>
        [ModelAction.relabel [10,11,12,17,18,13,14,15,16], ModelAction.r2Add R2Variant.coPosNeg]
    | false, true, false =>
        [ModelAction.relabel [10,11,12,13,17,18,14,15,16], ModelAction.r2Add R2Variant.coPosNeg]
    | false, false, true =>
        [ModelAction.relabel [10,11,18,17,12,13,14,15,16], ModelAction.r2Add R2Variant.antiLeft]
    | false, false, false =>
        [ModelAction.relabel [10,11,12,13,17,18,14,15,16], ModelAction.r2Add R2Variant.coPosNeg,
         ModelAction.relabel [10,11,12,21,13,14,15,16,17,18,19,22,20], ModelAction.r2Add R2Variant.coPosNeg,
         ModelAction.relabel [10,11,12,13,14,15,16,17,26,18,19,20,21,25,22,23,24], ModelAction.r2Add R2Variant.coPosNeg]
    | true, true, true =>
        []
    | true, true, false =>
        [ModelAction.relabel [17,10,11,12,18,13,14,15,16], ModelAction.r2Add R2Variant.antiRight,
         ModelAction.relabel [10,11,12,22,13,14,15,16,17,18,19,21,20], ModelAction.r2Add R2Variant.coPosNeg]
    | true, false, true =>
        [ModelAction.relabel [10,18,11,17,12,13,14,15,16], ModelAction.r2Add R2Variant.antiLeft,
         ModelAction.relabel [10,22,11,12,13,14,15,16,17,21,18,19,20], ModelAction.r2Add R2Variant.antiLeft]
    | true, false, false =>
        [ModelAction.relabel [17,10,18,11,12,13,14,15,16], ModelAction.r2Add R2Variant.coNegPos,
         ModelAction.relabel [21,10,11,12,13,14,15,16,17,18,19,22,20], ModelAction.r2Add R2Variant.coNegPos]

  let cbEqBool : CheckerboardLink → CheckerboardLink → Bool := fun A B =>
    (A.crossings == B.crossings) &&
    (A.numFree == B.numFree) &&
    (A.cornerColor == B.cornerColor) &&
    (A.freeRightColor == B.freeRightColor) &&
    (A.numSecondComps == B.numSecondComps) &&
    (A.portSurfComp == B.portSurfComp) &&
    (A.freeSurfComp == B.freeSurfComp)

  have h_cbEqBool : ∀ A B : CheckerboardLink, cbEqBool A B = true → A = B := by
    intro ⟨c1, nf1, cc1, frc1, nsc1, psc1, fsc1⟩ ⟨c2, nf2, cc2, frc2, nsc2, psc2, fsc2⟩ h
    dsimp only [cbEqBool] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hc, hnf⟩, hcc⟩, hfrc⟩, hnsc⟩, hpsc⟩, hfsc⟩
    subst hc hnf hcc hfrc hnsc hpsc hfsc
    rfl

  let validModelBool : CheckerboardLink → Bool := fun M =>
    let n := M.crossings.length
    let c0 := M.crossings.getD 0 (0, 0, 0, 0, true)
    let c1 := M.crossings.getD 1 (0, 0, 0, 0, true)
    let c2 := M.crossings.getD 2 (0, 0, 0, 0, true)
    let c3 := M.crossings.getD 3 (0, 0, 0, 0, true)
    let c4 := M.crossings.getD 4 (0, 0, 0, 0, true)
    let c5 := M.crossings.getD 5 (0, 0, 0, 0, true)
    let x₀ := c0.2.2.1
    let x₁ := c1.2.2.1
    let x₂ := c2.2.2.1
    let y₀ := c3.2.2.2.1
    let y₁ := c4.2.2.2.1
    let y₂ := c5.2.2.2.1
    isWellFormedDiagramBool M.crossings &&
    (M.cornerColor.length == 4 * n) &&
    (M.freeRightColor.length == M.numFree) &&
    (M.portSurfComp.length == 4 * n) &&
    (M.freeSurfComp.length == M.numFree) &&
    (List.range (4 * n)).all (fun p =>
      let q := sigmaArcFlat M.crossings p
      let r := p / 4
      let j := p % 4
      (refPortIn M.crossings q == !refPortIn M.crossings p) &&
      (M.cornerColor.getD q false == M.cornerColor.getD (4 * r + (j + 3) % 4) false) &&
      (M.portSurfComp.getD q 0 == M.portSurfComp.getD p 0)) &&
    (List.range n).all (fun r =>
      (List.range 4).all (fun j =>
        (M.cornerColor.getD (4 * r + (j + 1) % 4) false ==
          !M.cornerColor.getD (4 * r + j) false) &&
        (M.portSurfComp.getD (4 * r + (j + 2) % 4) 0 ==
          M.portSurfComp.getD (4 * r + j) 0))) &&
    M.portSurfComp.all (fun α => Nat.ble α M.numSecondComps) &&
    M.freeSurfComp.all (fun α => Nat.ble α M.numSecondComps) &&
    (List.range (M.numSecondComps + 1)).all (fun α =>
      (M.portSurfComp ++ M.freeSurfComp).contains α) &&
    Nat.ble 9 n &&
    Nat.ble 10 x₀ && Nat.ble 10 x₁ && Nat.ble 10 x₂ &&
    Nat.ble 10 y₀ && Nat.ble 10 y₁ && Nat.ble 10 y₂ &&
    (M.crossings.take 6 ==
      [(1, 1, x₀, 7, true), (2, 2, x₁, 8, true), (3, 3, x₂, 9, true),
       (4, 4, 7, y₀, true), (5, 5, 8, y₁, true), (6, 6, 9, y₂, true)]) &&
    (M.crossings.drop 6).all (fun c =>
      Nat.ble 10 c.1 && Nat.ble 10 c.2.1 &&
      Nat.ble 10 c.2.2.1 && Nat.ble 10 c.2.2.2.1)

  have h_validModelBool : ∀ M : CheckerboardLink, validModelBool M = true → ValidModelState M := by
    intro M h
    dsimp only [validModelBool] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq,
      List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hWF, hCcLen⟩, hFrcLen⟩, hPscLen⟩, hFscLen⟩,
      hPort⟩, hCr⟩, hPscLe⟩, hFscLe⟩, hScSurj⟩,
      hn9⟩, hx0⟩, hx1⟩, hx2⟩, hy0⟩, hy1⟩, hy2⟩, hTake6⟩, hDrop6⟩
    refine ⟨?_, hn9, ⟨_, _, _, _, _, _, hx0, hx1, hx2, hy0, hy1, hy2, hTake6⟩, ?_⟩
    · refine ⟨Or.inr ⟨hWF, fun p hp => (hPort p hp).1.1⟩,
        hCcLen, hFrcLen, hPscLen, hFscLen,
        fun r hr j hj => (hCr r hr j hj).1,
        ?_,
        fun p hp => (hPort p hp).2,
        fun r hr j hj => (hCr r hr j hj).2,
        hPscLe, hFscLe, ?_⟩
      · intro r hr j hj
        have hp : 4 * r + j < 4 * M.crossings.length := by omega
        have hq := (hPort (4 * r + j) hp).1.2
        have hdiv : (4 * r + j) / 4 = r := by omega
        have hmod : (4 * r + j) % 4 = j := by omega
        rw [hdiv, hmod] at hq
        exact hq
      · intro α hα
        exact hScSurj α (Nat.lt_succ_of_le hα)
    · intro c hc
      rcases hDrop6 c hc with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩

  let allModelChecks : Bool → Bool → Bool → Bool → Bool := fun cycOrder oT oM cTri =>
    let M_L := buildModelSide cycOrder oT oM false false cTri
    let M_R := buildModelSide cycOrder oT oM false true cTri
    let lhs := lhsModelScript cycOrder oT oM
    let rhs := rhsModelScript cycOrder oT oM
    validModelBool M_L &&
    validModelBool M_R &&
    checkModelScript M_L lhs &&
    checkModelScript M_R rhs &&
    cbEqBool (execModelScript M_L lhs) (execModelScript M_R rhs)

  have h_allModelChecks : ∀ cycOrder oT oM cTri : Bool,
      allModelChecks cycOrder oT oM cTri = true := by
    intro cycOrder oT oM cTri
    cases cycOrder <;> cases oT <;> cases oM <;> cases cTri <;> rfl

  have h_model_meet : ∀ (cycOrder oT oM cTri : Bool),
      ValidModelState (buildModelSide cycOrder oT oM false false cTri) ∧
      ValidModelState (buildModelSide cycOrder oT oM false true cTri) ∧
      checkModelScript (buildModelSide cycOrder oT oM false false cTri) (lhsModelScript cycOrder oT oM) = true ∧
      checkModelScript (buildModelSide cycOrder oT oM false true cTri) (rhsModelScript cycOrder oT oM) = true ∧
      execModelScript (buildModelSide cycOrder oT oM false false cTri) (lhsModelScript cycOrder oT oM) =
        execModelScript (buildModelSide cycOrder oT oM false true cTri) (rhsModelScript cycOrder oT oM) := by
    intro cycOrder oT oM cTri
    have hc := h_allModelChecks cycOrder oT oM cTri
    dsimp only [allModelChecks] at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨hVL, hVR⟩, hCL⟩, hCR⟩, hEq⟩
    exact ⟨h_validModelBool _ hVL, h_validModelBool _ hVR, hCL, hCR, h_cbEqBool _ _ hEq⟩

  have core_oB_false : ∀ (base A B : CheckerboardLink) (cycOrder oT oM cTri : Bool)
      (aT aM aB mT mM mB bT bM bB sT sM sB : ℕ),
      IsValidCheckerboardLink A →
      IsValidCheckerboardLink B →
      base.cornerColor.length = 4 * base.crossings.length →
      base.portSurfComp.length = 4 * base.crossings.length →
      List.Nodup [aT, aM, aB] →
      List.Nodup [bT, bM, bB] →
      List.Nodup [mT, mM, mB] →
      (∀ m ∈ [mT, mM, mB],
        m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [aT, aM, aB, bT, bM, bB]) →
      mkOrientedR3Pair base cycOrder oT oM false aT aM aB mT mM mB bT bM bB cTri sT sM sB = (A, B) →
      CheckerboardZeroMovie A B := by
    intro base A B cycOrder oT oM cTri aT aM aB mT mM mB bT bM bB sT sM sB
      hValA hValB hCcLen hScLen hNodupA hNodupB hNodupM hFreshM hPair
    obtain ⟨G, hVG, hValGL, hValGR, hMovA, hMovB⟩ :=
      r3_pair_to_isolated_graft base A B cycOrder oT oM cTri
        aT aM aB mT mM mB bT bM bB sT sM sB
        hRelabelVal hSwapVal hR1Val hValA hValB
        hCcLen hScLen hNodupA hNodupB hNodupM hFreshM hPair
    obtain ⟨hVML, hVMR, hChkL, hChkR, hMeet⟩ := h_model_meet cycOrder oT oM cTri
    have hLiftL := (lift_model_script_through_graft hRelabelVal hSwapVal hR2Val hR3Val
      G (buildModelSide cycOrder oT oM false false cTri) (lhsModelScript cycOrder oT oM)
      hVG hVML hValGL hChkL).2
    have hLiftR := (lift_model_script_through_graft hRelabelVal hSwapVal hR2Val hR3Val
      G (buildModelSide cycOrder oT oM false true cTri) (rhsModelScript cycOrder oT oM)
      hVG hVMR hValGR hChkR).2
    rw [← hMeet] at hLiftR
    exact Relation.ReflTransGen.trans hMovA
      (Relation.ReflTransGen.trans hLiftL
        (Relation.ReflTransGen.trans (zero_movie_symm hLiftR) (zero_movie_symm hMovB)))

  have core_any_oB : ∀ (base A B : CheckerboardLink) (cycOrder oT oM oB cTri : Bool)
      (aT aM aB mT mM mB bT bM bB sT sM sB : ℕ),
      IsValidCheckerboardLink A →
      IsValidCheckerboardLink B →
      base.cornerColor.length = 4 * base.crossings.length →
      base.portSurfComp.length = 4 * base.crossings.length →
      List.Nodup [aT, aM, aB] →
      List.Nodup [bT, bM, bB] →
      List.Nodup [mT, mM, mB] →
      (∀ m ∈ [mT, mM, mB],
        m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [aT, aM, aB, bT, bM, bB]) →
      mkOrientedR3Pair base cycOrder oT oM oB aT aM aB mT mM mB bT bM bB cTri sT sM sB = (A, B) →
      CheckerboardZeroMovie A B := by
    intro base A B cycOrder oT oM oB cTri aT aM aB mT mM mB bT bM bB sT sM sB
      hValA hValB hCcLen hScLen hNodupA hNodupB hNodupM hFreshM hPair
    cases oB with
    | false =>
        exact core_oB_false base A B cycOrder oT oM cTri
          aT aM aB mT mM mB bT bM bB sT sM sB
          hValA hValB hCcLen hScLen hNodupA hNodupB hNodupM hFreshM hPair
    | true =>
        have hPairDual : mkOrientedR3Pair base cycOrder (!oT) (!oM) false
            aT aM aB mT mM mB bT bM bB (!cTri) sT sM sB = (B, A) := by
          unfold mkOrientedR3Pair at hPair ⊢
          have hL := mkOrientedR3Side_neg base cycOrder oT oM true false
            aT aM aB mT mM mB bT bM bB cTri sT sM sB
          have hR := mkOrientedR3Side_neg base cycOrder oT oM true true
            aT aM aB mT mM mB bT bM bB cTri sT sM sB
          simp only [Bool.not_true, Bool.not_false] at hL hR
          rw [hL, hR]
          injection hPair with h1 h2
          rw [h1, h2]
        exact zero_movie_symm (core_oB_false base B A cycOrder (!oT) (!oM) (!cTri)
          aT aM aB mT mM mB bT bM bB sT sM sB
          hValB hValA hCcLen hScLen hNodupA hNodupB hNodupM hFreshM hPairDual)

  rcases hR3 with ⟨L₁', L₂', base, cycOrder, oT, oM, oB, cTri,
    aT, aM, aB, mT, mM, mB, bT, bM, bB, sT, sM, sB,
    hVal₁', hVal₂', hPerm₁, hPerm₂, hCcLen, hScLen,
    hNodupA, hNodupB, hNodupM, hFreshM, hPair⟩

  have hMid : CheckerboardZeroMovie L₁' L₂' := by
    rcases hPair with hFwd | hRev
    · exact core_any_oB base L₁' L₂' cycOrder oT oM oB cTri
        aT aM aB mT mM mB bT bM bB sT sM sB
        hVal₁' hVal₂' hCcLen hScLen hNodupA hNodupB hNodupM hFreshM hFwd
    · exact zero_movie_symm (core_any_oB base L₂' L₁' cycOrder oT oM oB cTri
        aT aM aB mT mM mB bT bM bB sT sM sB
        hVal₂' hVal₁' hCcLen hScLen hNodupA hNodupB hNodupM hFreshM hRev)

  exact Relation.ReflTransGen.trans
    (perm_equiv_zero_movie hVal₁ hVal₁' hPerm₁)
    (Relation.ReflTransGen.trans hMid (perm_equiv_zero_movie hVal₂' hVal₂ hPerm₂))


theorem polygonal_isotopy_to_zero_chi_movie (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hReg₂ : IsRegularPolygonalLink polys₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hIso : PLLinkIsotopic polys₁ polys₂) :
    CheckerboardMovie
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) 0 :=
by
  have hExtVal := ray_parity_checkerboard_extraction.1
  have ⟨hZeroStepSymm, hNonR3Mov⟩ := perm_and_r1_r2_template_movies

  have zero_movie_symm : ∀ {M₁ M₂ : CheckerboardLink},
      CheckerboardZeroMovie M₁ M₂ → CheckerboardZeroMovie M₂ M₁ := by
    intro M₁ M₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (hZeroStepSymm _ _ hbc)) ih

  have zero_movie_to_movie : ∀ {M₁ M₂ : CheckerboardLink},
      IsValidCheckerboardLink M₁ → CheckerboardZeroMovie M₁ M₂ → CheckerboardMovie M₁ M₂ 0 := by
    intro M₁ M₂ hVal₁ hMov
    induction hMov using Relation.ReflTransGen.head_induction_on with
    | refl => exact CheckerboardMovie.refl M₂ hVal₁
    | head hStep _ ih =>
        rcases hStep with ⟨hVa, hVb, hElem⟩
        simpa using CheckerboardMovie.step _ _ M₂ 0 0 hVa hVb hElem (ih hVb)

  have atomic_reg_and_len : ∀ {A B : List (List R3)},
      AtomicRegularStep A B →
      IsRegularPolygonalLink A ∧ IsRegularPolygonalLink B ∧ A.length = B.length := by
    intro A B h
    cases h with
    | cyclicShift hRA hRB hlen _ _ _ => exact ⟨hRA, hRB, hlen⟩
    | preservingTri _ _ _ _ _ _ hCom _ _ _ =>
        rcases hCom with ⟨hRA, hRB, _, _, ⟨hlen, _⟩, _⟩
        exact ⟨hRA, hRB, hlen⟩
    | r1Tri _ _ _ _ _ _ hCom _ _ =>
        rcases hCom with ⟨hRA, hRB, _, _, ⟨hlen, _⟩, _⟩
        exact ⟨hRA, hRB, hlen⟩
    | r2Tri _ _ _ _ _ _ hCom _ _ _ =>
        rcases hCom with ⟨hRA, hRB, _, _, ⟨hlen, _⟩, _⟩
        exact ⟨hRA, hRB, hlen⟩
    | r3Tri _ _ _ _ _ _ hCom _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        rcases hCom with ⟨hRA, hRB, _, _, ⟨hlen, _⟩, _⟩
        exact ⟨hRA, hRB, hlen⟩

  have fwd_step_zero_movie : ∀ {A B : List (List R3)},
      AtomicRegularStep A B →
      IsValidSurfLabeling A scs q →
      CheckerboardZeroMovie
        (extractCheckerboardLink A scs q)
        (extractCheckerboardLink B scs q) := by
    intro A B hStep hSurfA
    obtain ⟨hRA, hRB, hlen⟩ := atomic_reg_and_len hStep
    have hSurfB : IsValidSurfLabeling B scs q := ⟨hSurfA.1.trans hlen, hSurfA.2⟩
    have hValA : IsValidCheckerboardLink (extractCheckerboardLink A scs q) :=
      (hExtVal A scs q hRA hSurfA).1
    have hValB : IsValidCheckerboardLink (extractCheckerboardLink B scs q) :=
      (hExtVal B scs q hRB hSurfB).1
    rcases atomic_step_to_diagram_template A B scs q hStep hSurfA hValA hValB with hNonR3 | hR3
    · exact hNonR3Mov _ _ hValA hValB hNonR3
    · exact oriented_r3_template_movies _ _ hValA hValB hR3

  have hChain := pl_isotopy_to_atomic_regular_steps polys₁ polys₂ hReg₁ hReg₂ hIso

  have chain_zero_mov : ∀ {A : List (List R3)},
      Relation.ReflTransGen SymAtomicRegularStep A polys₂ →
      IsValidSurfLabeling A scs q →
      CheckerboardZeroMovie
        (extractCheckerboardLink A scs q)
        (extractCheckerboardLink polys₂ scs q) := by
    intro A hCh
    induction hCh using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro _
        exact Relation.ReflTransGen.refl
    | head hAB _ ih =>
        intro hSurfA
        rcases hAB with hFwd | hBwd
        · obtain ⟨_, _, hlen⟩ := atomic_reg_and_len hFwd
          have hSurfB : IsValidSurfLabeling _ scs q := ⟨hSurfA.1.trans hlen, hSurfA.2⟩
          exact Relation.ReflTransGen.trans
            (fwd_step_zero_movie hFwd hSurfA)
            (ih hSurfB)
        · obtain ⟨_, _, hlen⟩ := atomic_reg_and_len hBwd
          have hSurfB : IsValidSurfLabeling _ scs q := ⟨hSurfA.1.trans hlen.symm, hSurfA.2⟩
          exact Relation.ReflTransGen.trans
            (zero_movie_symm (fwd_step_zero_movie hBwd hSurfB))
            (ih hSurfB)

  exact zero_movie_to_movie
    (hExtVal polys₁ scs q hReg₁ hSurf).1
    (chain_zero_mov hChain hSurf)


theorem pl_simple_and_tail_tri_embedded : (∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V) ∧
    (∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V) ∧
    (∀ (polys : List (List R3)) (i : Fin polys.length) (M : List R3) (A B C N : R3),
      IsEmbeddedPolygonalLink polys →
      1 ≤ M.length →
      polys[i.val]'i.isLt = M ++ [A, C] →
      inner ℝ N (C - A) = 0 →
      inner ℝ N (B - A) ≠ 0 →
      plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set i.val (M ++ [A, B, C]))) :=
by
  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    exact (List.getD_eq_getElem P 0 hk).symm

  let edgeSeg : List R3 → ℕ → Set R3 :=
    fun P k => segment ℝ (P.getD k 0) (P.getD ((k + 1) % P.length) 0)

  have seg_eq_edgeSeg : ∀ (V : List R3) (i : Fin V.length),
      segment ℝ (V[i.val]'i.isLt)
        (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
      edgeSeg V i.val := by
    intro V i
    simp only [edgeSeg, getElem_eq_getD_zero]

  have plCurve_edge_eval : ∀ (V : List R3) (k : Fin V.length) (α : ℝ),
      α ∈ Set.Ico (0 : ℝ) 1 →
      ((k.val : ℝ) + α) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((k.val : ℝ) + α) =
        (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
    intro V k α hα
    have hn_pos_nat : 0 < V.length := Nat.zero_lt_of_lt k.isLt
    have hn_ne : V.length ≠ 0 := Nat.ne_of_gt hn_pos_nat
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hk_le : (k.val : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have ht_mem : ((k.val : ℝ) + α) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    refine ⟨ht_mem, ?_⟩
    have hdiv_mem : ((k.val : ℝ) + α) / (V.length : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg ht_mem.1 hn_pos.le, (div_lt_one hn_pos).mpr ht_mem.2⟩
    have hfl_div : Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr hdiv_mem
    have hfl_α : Int.floor α = 0 := Int.floor_eq_zero_iff.mpr hα
    unfold plCurve
    simp only [hn_ne, ↓reduceDIte, getElem_eq_getD_zero]
    have hs_eq : ((k.val : ℝ) + α) - (V.length : ℝ) *
        (Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) : ℝ) = (k.val : ℝ) + α := by
      rw [hfl_div]
      ring
    have hk_toNat : (Int.floor (((k.val : ℝ) + α) - (V.length : ℝ) *
        (Int.floor (((k.val : ℝ) + α) / (V.length : ℝ)) : ℝ))).toNat = k.val := by
      rw [hs_eq, Int.floor_natCast_add, hfl_α, add_zero, Int.toNat_natCast]
    rw [hk_toNat, hs_eq, Nat.mod_eq_of_lt k.isLt]
    have hsub : (k.val : ℝ) + α - (k.val : ℝ) = α := by ring
    rw [hsub]

  have ico_nat_decomp : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
      ∃ (k : Fin n) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 ∧ s = (k.val : ℝ) + α := by
    intro n _ s hs
    have hfl_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hfl_lt : Int.floor s < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs.2)
    let kv : ℕ := (Int.floor s).toNat
    have hkv_z : (kv : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nonneg
    have hkv_lt : kv < n := by omega
    have hkv_r : (kv : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hkv_z
    refine ⟨⟨kv, hkv_lt⟩, s - (kv : ℝ), ⟨?_, ?_⟩, by ring⟩
    · have := Int.floor_le s
      linarith
    · have := Int.lt_floor_add_one s
      linarith

  have ico_nat_unique : ∀ {n : ℕ} (k₁ k₂ : Fin n) {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
      (k₁.val : ℝ) + α₁ = (k₂.val : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
    intro n k₁ k₂ α₁ α₂ hα₁ hα₂ heq
    have hfl := congrArg Int.floor heq
    rw [Int.floor_natCast_add, Int.floor_natCast_add,
      Int.floor_eq_zero_iff.mpr hα₁, Int.floor_eq_zero_iff.mpr hα₂,
      add_zero, add_zero] at hfl
    have hk_eq : k₁.val = k₂.val := Int.ofNat.inj hfl
    exact ⟨Fin.ext hk_eq, by rw [hk_eq] at heq; linarith⟩

  let edgeParam : ∀ (n : ℕ), Fin n → ℝ → ℝ :=
    fun n k α => if α < 1 then (k.val : ℝ) + α else (((k.val + 1) % n : ℕ) : ℝ)

  have edgeParam_spec : ∀ (V : List R3) (k : Fin V.length) {α : ℝ},
      α ∈ Set.Icc (0 : ℝ) 1 →
      edgeParam V.length k α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V (edgeParam V.length k α) =
        (1 - α) • V.getD k.val 0 + α • V.getD ((k.val + 1) % V.length) 0 := by
    intro V k α hα
    dsimp only [edgeParam]
    split_ifs with hlt
    · exact plCurve_edge_eval V k α ⟨hα.1, hlt⟩
    · have hα1 : α = 1 := by linarith [hα.2]
      subst hα1
      let k' : Fin V.length := ⟨(k.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
      obtain ⟨hmem, hev⟩ := plCurve_edge_eval V k' 0 h0
      dsimp only [k'] at hmem hev
      rw [add_zero] at hmem hev
      refine ⟨hmem, ?_⟩
      rw [hev]
      simp

  have hConj1 : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V := by
    intro V h3
    ext x
    simp only [plPolyImage, plEdgeUnion, Set.mem_image, Set.mem_iUnion, seg_eq_edgeSeg,
      edgeSeg, segment_eq_image ℝ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨k, α, hα, rfl⟩ := ico_nat_decomp (by omega) s hs
      refine ⟨k, α, ⟨hα.1, hα.2.le⟩, ?_⟩
      exact (plCurve_edge_eval V k α hα).2.symm
    · rintro ⟨k, α, hα, rfl⟩
      obtain ⟨hmem, hev⟩ := edgeParam_spec V k hα
      exact ⟨edgeParam V.length k α, hmem, hev⟩

  have mod_succ_ne_self : ∀ {n : ℕ}, 3 ≤ n → ∀ i : Fin n, (i.val + 1) % n ≠ i.val := by
    intro n h3 i
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : i.val + 1 = n := by have := i.isLt; omega
      rw [heq, Nat.mod_self]; omega

  have mod_add_two_ne_self : ∀ {n : ℕ}, 3 ≤ n → ∀ i : Fin n, (i.val + 2) % n ≠ i.val := by
    intro n h3 i
    by_cases hlt2 : i.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt2]; omega
    · by_cases hlt1 : i.val + 1 < n
      · have heq : i.val + 2 = n := by omega
        rw [heq, Nat.mod_self]; omega
      · have heq1 : i.val + 1 = n := by have := i.isLt; omega
        have heq2 : i.val + 2 = 1 + n := by omega
        rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

  have mod_succ_succ : ∀ (n : ℕ) (k : ℕ), ((k + 1) % n + 1) % n = (k + 2) % n := by
    intro n k
    rw [Nat.mod_add_mod]

  have mod_succ_inj : ∀ {n : ℕ}, 3 ≤ n → ∀ i j : Fin n,
      (i.val + 1) % n = (j.val + 1) % n → i = j := by
    intro n h3 i j hmod
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi1 : i.val + 1 < n <;> by_cases hj1 : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod
      exact Fin.ext (by omega)
    · have hj_eq : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hmod
      omega
    · have hi_eq : i.val + 1 = n := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod
      omega
    · exact Fin.ext (by omega)

  have simple_seg_eq_cases : ∀ {V : List R3}, IsSimplePoly V →
      ∀ (i j : Fin V.length) {α β : ℝ},
        α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
        (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 =
          (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 →
        (i = j ∧ α = β) ∨
        ((i.val + 1) % V.length = j.val ∧ α = 1 ∧ β = 0) ∨
        (i.val = (j.val + 1) % V.length ∧ α = 0 ∧ β = 1) := by
    intro V hSimp i j α β hα hβ heq
    obtain ⟨hmem_i, hev_i⟩ := edgeParam_spec V i hα
    obtain ⟨hmem_j, hev_j⟩ := edgeParam_spec V j hβ
    have hp_eq : edgeParam V.length i α = edgeParam V.length j β :=
      hSimp.2 _ hmem_i _ hmem_j (by rw [hev_i, hev_j, heq])
    dsimp only [edgeParam] at hp_eq
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    by_cases hα_lt : α < 1 <;> by_cases hβ_lt : β < 1
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      exact Or.inl (ico_nat_unique i j ⟨hα.1, hα_lt⟩ ⟨hβ.1, hβ_lt⟩ hp_eq)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      have hβ1 : β = 1 := by linarith [hβ.2]
      let j' : Fin V.length := ⟨(j.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      have hp_eq' : (i.val : ℝ) + α = (j'.val : ℝ) + 0 := by
        dsimp only [j']; linarith
      obtain ⟨hij', hα0⟩ := ico_nat_unique i j' ⟨hα.1, hα_lt⟩ h0 hp_eq'
      exact Or.inr (Or.inr ⟨congrArg Fin.val hij', hα0, hβ1⟩)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      have hα1 : α = 1 := by linarith [hα.2]
      let i' : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hp_eq' : (i'.val : ℝ) + 0 = (j.val : ℝ) + β := by
        dsimp only [i']; linarith
      obtain ⟨hi'j, hβ0⟩ := ico_nat_unique i' j h0 ⟨hβ.1, hβ_lt⟩ hp_eq'
      exact Or.inr (Or.inl ⟨congrArg Fin.val hi'j, hα1, hβ0.symm⟩)
    · simp only [hα_lt, hβ_lt, ↓reduceIte] at hp_eq
      have hα1 : α = 1 := by linarith [hα.2]
      have hβ1 : β = 1 := by linarith [hβ.2]
      have hmod : (i.val + 1) % V.length = (j.val + 1) % V.length := by exact_mod_cast hp_eq
      exact Or.inl ⟨mod_succ_inj hSimp.1 i j hmod, hα1.trans hβ1.symm⟩

  have hConj2 : ∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V := by
    intro V
    constructor
    · intro hSimp
      refine ⟨hSimp.1, ?_, ?_, ?_⟩
      · intro i heq
        simp only [getElem_eq_getD_zero] at heq
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
        have hpt : (1 - (0 : ℝ)) • V.getD i.val 0 + (0 : ℝ) • V.getD ((i.val + 1) % V.length) 0 =
            (1 - (1 / 2 : ℝ)) • V.getD i.val 0 + (1 / 2 : ℝ) • V.getD ((i.val + 1) % V.length) 0 := by
          rw [← heq]
          simp only [sub_smul, one_smul]
          abel
        rcases simple_seg_eq_cases hSimp i i h0 hhalf hpt with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;>
          linarith
      · intro i x hx
        simp only [getElem_eq_getD_zero] at hx ⊢
        let j : Fin V.length := ⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        have hj_next : (j.val + 1) % V.length = (i.val + 2) % V.length := by
          dsimp only [j]
          exact mod_succ_succ V.length i.val
        rw [← hj_next] at hx
        rcases hx with ⟨hx1, hx2⟩
        rw [segment_eq_image ℝ] at hx1 hx2
        rcases hx1 with ⟨α, hα, rfl⟩
        rcases hx2 with ⟨β, hβ, heq⟩
        rcases simple_seg_eq_cases hSimp i j hα hβ heq.symm with
          ⟨hij, _⟩ | ⟨_, hα1, _⟩ | ⟨hji, _, _⟩
        · exfalso
          have hval : i.val = (i.val + 1) % V.length := congrArg Fin.val hij
          exact mod_succ_ne_self hSimp.1 i hval.symm
        · subst hα1
          simp
        · exfalso
          rw [hj_next] at hji
          exact mod_add_two_ne_self hSimp.1 i hji.symm
      · intro i j hij hij1 hji1
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [getElem_eq_getD_zero, segment_eq_image ℝ] at hx1 hx2
        rcases hx1 with ⟨α, hα, rfl⟩
        rcases hx2 with ⟨β, hβ, heq⟩
        rcases simple_seg_eq_cases hSimp i j hα hβ heq.symm with
          ⟨heq_ij, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
        · exact hij (congrArg Fin.val heq_ij)
        · exact hij1 h1
        · exact hji1 h2.symm
    · rintro ⟨h3, hNe, hAdj, hNonAdj⟩
      refine ⟨h3, ?_⟩
      intro s hs t ht hp
      obtain ⟨i, α, hα, rfl⟩ := ico_nat_decomp (by omega) s hs
      obtain ⟨j, β, hβ, rfl⟩ := ico_nat_decomp (by omega) t ht
      rw [(plCurve_edge_eval V i α hα).2, (plCurve_edge_eval V j β hβ).2] at hp
      by_cases hij : i = j
      · subst hij
        set u := V.getD i.val 0
        set v := V.getD ((i.val + 1) % V.length) 0
        have huv_ne : u ≠ v := by
          have h := hNe i
          simp only [getElem_eq_getD_zero] at h
          exact h
        have hv_sub_u : v - u ≠ 0 := sub_ne_zero.mpr huv_ne.symm
        have hsmul : (α - β) • (v - u) = 0 := by
          calc (α - β) • (v - u)
              = ((1 - α) • u + α • v) - ((1 - β) • u + β • v) := by
                  simp only [sub_smul, smul_sub, one_smul]
                  abel
            _ = 0 := sub_eq_zero.mpr hp
        rcases smul_eq_zero.mp hsmul with hαβ | hvu
        · have : α = β := sub_eq_zero.mp hαβ
          rw [this]
        · exact False.elim (hv_sub_u hvu)
      · by_cases hij1 : (i.val + 1) % V.length = j.val
        · exfalso
          have hx_i : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
              segment ℝ (V.getD i.val 0) (V.getD ((i.val + 1) % V.length) 0) := by
            rw [segment_eq_image ℝ]
            exact ⟨α, ⟨hα.1, hα.2.le⟩, rfl⟩
          have hx_j : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
              segment ℝ (V.getD ((i.val + 1) % V.length) 0) (V.getD ((i.val + 2) % V.length) 0) := by
            rw [hp, ← mod_succ_succ V.length i.val, hij1, segment_eq_image ℝ]
            exact ⟨β, ⟨hβ.1, hβ.2.le⟩, rfl⟩
          have hadj_i := hAdj i
          simp only [getElem_eq_getD_zero] at hadj_i
          have hx_eq : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 =
              V.getD ((i.val + 1) % V.length) 0 :=
            hadj_i ⟨hx_i, hx_j⟩
          set u := V.getD i.val 0
          set v := V.getD ((i.val + 1) % V.length) 0
          have huv_ne : u ≠ v := by
            have h := hNe i
            simp only [getElem_eq_getD_zero] at h
            exact h
          have hsmul : (1 - α) • (u - v) = 0 := by
            calc (1 - α) • (u - v)
                = ((1 - α) • u + α • v) - v := by
                    simp only [sub_smul, smul_sub, one_smul]
                    abel
              _ = 0 := sub_eq_zero.mpr hx_eq
          rcases smul_eq_zero.mp hsmul with h1α | huv0
          · linarith [hα.2]
          · exact huv_ne (sub_eq_zero.mp huv0)
        · by_cases hji1 : (j.val + 1) % V.length = i.val
          · exfalso
            have hx_j : (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 ∈
                segment ℝ (V.getD j.val 0) (V.getD ((j.val + 1) % V.length) 0) := by
              rw [segment_eq_image ℝ]
              exact ⟨β, ⟨hβ.1, hβ.2.le⟩, rfl⟩
            have hx_i : (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 ∈
                segment ℝ (V.getD ((j.val + 1) % V.length) 0) (V.getD ((j.val + 2) % V.length) 0) := by
              rw [← hp, ← mod_succ_succ V.length j.val, hji1, segment_eq_image ℝ]
              exact ⟨α, ⟨hα.1, hα.2.le⟩, rfl⟩
            have hadj_j := hAdj j
            simp only [getElem_eq_getD_zero] at hadj_j
            have hx_eq : (1 - β) • V.getD j.val 0 + β • V.getD ((j.val + 1) % V.length) 0 =
                V.getD ((j.val + 1) % V.length) 0 :=
              hadj_j ⟨hx_j, hx_i⟩
            set u := V.getD j.val 0
            set v := V.getD ((j.val + 1) % V.length) 0
            have huv_ne : u ≠ v := by
              have h := hNe j
              simp only [getElem_eq_getD_zero] at h
              exact h
            have hsmul : (1 - β) • (u - v) = 0 := by
              calc (1 - β) • (u - v)
                  = ((1 - β) • u + β • v) - v := by
                      simp only [sub_smul, smul_sub, one_smul]
                      abel
                _ = 0 := sub_eq_zero.mpr hx_eq
            rcases smul_eq_zero.mp hsmul with h1β | huv0
            · linarith [hβ.2]
            · exact huv_ne (sub_eq_zero.mp huv0)
          · exfalso
            have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            have hdisj := hNonAdj i j hval_ne hij1 hji1
            simp only [getElem_eq_getD_zero] at hdisj
            have hx_i : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
                segment ℝ (V.getD i.val 0) (V.getD ((i.val + 1) % V.length) 0) := by
              rw [segment_eq_image ℝ]
              exact ⟨α, ⟨hα.1, hα.2.le⟩, rfl⟩
            have hx_j : (1 - α) • V.getD i.val 0 + α • V.getD ((i.val + 1) % V.length) 0 ∈
                segment ℝ (V.getD j.val 0) (V.getD ((j.val + 1) % V.length) 0) := by
              rw [hp, segment_eq_image ℝ]
              exact ⟨β, ⟨hβ.1, hβ.2.le⟩, rfl⟩
            exact Set.disjoint_left.mp hdisj hx_i hx_j

  refine ⟨hConj1, hConj2, ?_⟩
  intro polys i M A B C N hEmb hM hPi hNCA hNBA hClr_self hClr_other
  let m : ℕ := M.length
  let P₁ : List R3 := M ++ [A, C]
  let P₂ : List R3 := M ++ [A, B, C]
  have hP₁_len : P₁.length = m + 2 := by simp [P₁, m]
  have hP₂_len : P₂.length = m + 3 := by simp [P₂, m]
  have hP₁_eq_assoc : P₁ = (M ++ [A]) ++ [C] := by simp [P₁]
  have hP₂_eq_assoc : P₂ = (M ++ [A]) ++ [B, C] := by simp [P₂]

  have getD_P₂_eq_P₁ : ∀ k ≤ m, P₂.getD k 0 = P₁.getD k 0 := by
    intro k hk
    have hk1 : k < P₁.length := by omega
    have hk2 : k < P₂.length := by omega
    have hk_ma : k < (M ++ [A]).length := by dsimp [m] at hk; simp; omega
    rw [List.getD_eq_getElem P₂ 0 hk2, List.getD_eq_getElem P₁ 0 hk1]
    have h1 : P₁[k]'hk1 = (M ++ [A])[k]'hk_ma := by
      have : P₁[k]'hk1 = ((M ++ [A]) ++ [C])[k]'(hP₁_eq_assoc ▸ hk1) := by
        congr 1
      rw [this, List.getElem_append_left]
    have h2 : P₂[k]'hk2 = (M ++ [A])[k]'hk_ma := by
      have : P₂[k]'hk2 = ((M ++ [A]) ++ [B, C])[k]'(hP₂_eq_assoc ▸ hk2) := by
        congr 1
      rw [this, List.getElem_append_left]
    rw [h1, h2]

  have hP₁_m : P₁.getD m 0 = A := by
    have hm1 : m < P₁.length := by omega
    rw [List.getD_eq_getElem P₁ 0 hm1]
    dsimp only [P₁]
    rw [List.getElem_append_right (le_refl m)]
    simp [m]

  have hP₂_m : P₂.getD m 0 = A := (getD_P₂_eq_P₁ m le_rfl).trans hP₁_m

  have hP₁_m1 : P₁.getD (m + 1) 0 = C := by
    have hm1 : m + 1 < P₁.length := by omega
    rw [List.getD_eq_getElem P₁ 0 hm1]
    dsimp only [P₁]
    rw [List.getElem_append_right (by dsimp [m]; omega)]
    have hsub : m + 1 - M.length = 1 := by dsimp [m]; omega
    simp [hsub]

  have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
    have hm1 : m + 1 < P₂.length := by omega
    rw [List.getD_eq_getElem P₂ 0 hm1]
    dsimp only [P₂]
    rw [List.getElem_append_right (by dsimp [m]; omega)]
    have hsub : m + 1 - M.length = 1 := by dsimp [m]; omega
    simp [hsub]

  have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
    have hm2 : m + 2 < P₂.length := by omega
    rw [List.getD_eq_getElem P₂ 0 hm2]
    dsimp only [P₂]
    rw [List.getElem_append_right (by dsimp [m]; omega)]
    have hsub : m + 2 - M.length = 2 := by dsimp [m]; omega
    simp [hsub]

  have hP₁_mem : P₁ ∈ polys := by
    have hmem := List.getElem_mem i.isLt
    rwa [hPi] at hmem

  have hSimp₁ : IsSimplePoly P₁ := hEmb.2.1 P₁ hP₁_mem
  have hSeg₁ : SegmentSimple P₁ := (hConj2 P₁).mp hSimp₁
  have hImg₁ : plPolyImage P₁ = plEdgeUnion P₁ := hConj1 P₁ (by omega)

  have hEdge₁_m : edgeSeg P₁ m = segment ℝ A C := by
    dsimp only [edgeSeg]
    rw [hP₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hP₁_m, hP₁_m1]

  have hEdge₁_m1 : edgeSeg P₁ (m + 1) = segment ℝ C (P₁.getD 0 0) := by
    dsimp only [edgeSeg]
    have hmod : (m + 1 + 1) % P₁.length = 0 := by
      rw [hP₁_len]
      have : m + 1 + 1 = m + 2 := by omega
      rw [this, Nat.mod_self]
    rw [hmod, hP₁_m1]

  have hAC_ne : A ≠ C := by
    have hne := hSeg₁.2.1 ⟨m, by omega⟩
    simp only [getElem_eq_getD_zero] at hne
    rw [hP₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), hP₁_m, hP₁_m1] at hne
    exact hne

  have hAB_ne : A ≠ B := by
    intro h
    have h0 : B - A = 0 := sub_eq_zero.mpr h.symm
    rw [h0, inner_zero_right] at hNBA
    exact hNBA rfl

  have hBC_ne : B ≠ C := by
    intro h
    rw [h] at hNBA
    exact hNBA hNCA

  have vec_sub_A : ∀ (θ : ℝ) (U : R3), ((1 - θ) • A + θ • U) - A = θ • (U - A) := by
    intro θ U
    simp only [sub_smul, smul_sub, one_smul]
    abel

  have vec_BC_sub_A : ∀ (β : ℝ), ((1 - β) • B + β • C) - A = (1 - β) • (B - A) + β • (C - A) := by
    intro β
    simp only [sub_smul, smul_sub, one_smul]
    abel

  have inter_AC_AB : segment ℝ A C ∩ segment ℝ A B ⊆ {A} := by
    rintro x ⟨hxAC, hxAB⟩
    rw [segment_eq_image ℝ] at hxAC hxAB
    rcases hxAC with ⟨α, _, rfl⟩
    rcases hxAB with ⟨β, _, heq⟩
    have hsub : ((1 - β) • A + β • B) - A = ((1 - α) • A + α • C) - A :=
      congrArg (fun z => z - A) heq
    rw [vec_sub_A, vec_sub_A] at hsub
    have hinn := congrArg (inner ℝ N) hsub
    rw [real_inner_smul_right, real_inner_smul_right, hNCA, mul_zero] at hinn
    rcases mul_eq_zero.mp hinn with hβ0 | h_false
    · rw [← heq, hβ0]
      simp
    · exact False.elim (hNBA h_false)

  have inter_AC_BC : segment ℝ A C ∩ segment ℝ B C ⊆ {C} := by
    rintro x ⟨hxAC, hxBC⟩
    rw [segment_eq_image ℝ] at hxAC hxBC
    rcases hxAC with ⟨α, _, rfl⟩
    rcases hxBC with ⟨β, _, heq⟩
    have hsub : ((1 - β) • B + β • C) - A = ((1 - α) • A + α • C) - A :=
      congrArg (fun z => z - A) heq
    rw [vec_BC_sub_A, vec_sub_A] at hsub
    have hinn := congrArg (inner ℝ N) hsub
    simp only [inner_add_right, real_inner_smul_right, hNCA, mul_zero, add_zero] at hinn
    rcases mul_eq_zero.mp hinn with h1β | h_false
    · have hβ1 : β = 1 := by linarith
      rw [← heq, hβ1]
      simp
    · exact False.elim (hNBA h_false)

  have inter_AB_BC : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
    rintro x ⟨hxAB, hxBC⟩
    rw [segment_eq_image ℝ] at hxAB hxBC
    rcases hxAB with ⟨α, _, rfl⟩
    rcases hxBC with ⟨β, _, heq⟩
    have hsub : ((1 - β) • B + β • C) - A = ((1 - α) • A + α • B) - A :=
      congrArg (fun z => z - A) heq
    rw [vec_BC_sub_A, vec_sub_A] at hsub
    have hinn := congrArg (inner ℝ N) hsub
    simp only [inner_add_right, real_inner_smul_right, hNCA, mul_zero, add_zero] at hinn
    have hdiff_zero : ((1 - β) - α) * inner ℝ N (B - A) = 0 := by
      calc ((1 - β) - α) * inner ℝ N (B - A)
          = (1 - β) * inner ℝ N (B - A) - α * inner ℝ N (B - A) := sub_mul _ _ _
        _ = 0 := sub_eq_zero.mpr hinn
    have hα_eq : α = 1 - β := by
      rcases mul_eq_zero.mp hdiff_zero with h0 | h_false
      · linarith
      · exact False.elim (hNBA h_false)
    rw [hα_eq] at hsub
    have hβ_smul : β • (C - A) = 0 := by
      calc β • (C - A)
          = ((1 - β) • (B - A) + β • (C - A)) - (1 - β) • (B - A) := by abel
        _ = 0 := sub_eq_zero.mpr hsub
    have hCA_ne : C - A ≠ 0 := sub_ne_zero.mpr hAC_ne.symm
    rcases smul_eq_zero.mp hβ_smul with hβ0 | h_false
    · rw [← heq, hβ0]
      simp
    · exact False.elim (hCA_ne h_false)

  have hEdge₂_m : edgeSeg P₂ m = segment ℝ A B := by
    dsimp only [edgeSeg]
    rw [hP₂_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hP₂_m, hP₂_m1]

  have hEdge₂_m1 : edgeSeg P₂ (m + 1) = segment ℝ B C := by
    dsimp only [edgeSeg]
    rw [hP₂_len, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hP₂_m1, hP₂_m2]

  have hEdge₂_m2 : edgeSeg P₂ (m + 2) = edgeSeg P₁ (m + 1) := by
    dsimp only [edgeSeg]
    have hmod : (m + 2 + 1) % P₂.length = 0 := by
      rw [hP₂_len]
      have : m + 2 + 1 = m + 3 := by omega
      rw [this, Nat.mod_self]
    rw [hmod, hP₂_m2, getD_P₂_eq_P₁ 0 (by omega), ← hEdge₁_m1]

  have hEdge₂_lt : ∀ k < m, edgeSeg P₂ k = edgeSeg P₁ k := by
    intro k hk
    dsimp only [edgeSeg]
    rw [hP₂_len, hP₁_len,
      Nat.mod_eq_of_lt (by omega : k + 1 < m + 3),
      Nat.mod_eq_of_lt (by omega : k + 1 < m + 2),
      getD_P₂_eq_P₁ k (by omega), getD_P₂_eq_P₁ (k + 1) (by omega)]

  let φ : ℕ → ℕ := fun k => if k < m then k else m + 1

  have hφ_lt : ∀ k, (k < m ∨ k = m + 2) → φ k < m + 2 := by
    intro k hk
    dsimp only [φ]
    split_ifs <;> omega

  have hφ_ne_m : ∀ k, (k < m ∨ k = m + 2) → φ k ≠ m := by
    intro k hk
    dsimp only [φ]
    split_ifs <;> omega

  have hφ_edge : ∀ k, (k < m ∨ k = m + 2) → edgeSeg P₂ k = edgeSeg P₁ (φ k) := by
    intro k hk
    dsimp only [φ]
    rcases hk with hlt | rfl
    · simp only [hlt, ↓reduceIte]
      exact hEdge₂_lt k hlt
    · have hnlt : ¬ (m + 2 < m) := by omega
      simp only [hnlt, ↓reduceIte]
      exact hEdge₂_m2

  have hOld_sub_P₁ : ∀ k, (k < m ∨ k = m + 2) → edgeSeg P₂ k ⊆ plPolyImage P₁ := by
    intro k hk x hx
    rw [hImg₁, plEdgeUnion]
    rw [hφ_edge k hk] at hx
    let u₁ : Fin P₁.length := ⟨φ k, by have := hφ_lt k hk; omega⟩
    refine Set.mem_iUnion.mpr ⟨u₁, ?_⟩
    rw [seg_eq_edgeSeg]
    exact hx

  have hAB_sub : segment ℝ A B ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
    segment_subset_convexHull (by simp) (by simp)

  have hBC_sub : segment ℝ B C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
    segment_subset_convexHull (by simp) (by simp)

  have h_clr : plPolyImage P₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
    simpa [P₁, hPi] using hClr_self

  have old_inter_AB : ∀ k, (k < m ∨ k = m + 2) →
      ∀ x, x ∈ edgeSeg P₂ k → x ∈ segment ℝ A B → x = A := by
    intro k hk x hx_k hx_AB
    have hx_AC : x ∈ segment ℝ A C := by
      rw [← h_clr]
      exact ⟨hOld_sub_P₁ k hk hx_k, hAB_sub hx_AB⟩
    exact inter_AC_AB ⟨hx_AC, hx_AB⟩

  have old_inter_BC : ∀ k, (k < m ∨ k = m + 2) →
      ∀ x, x ∈ edgeSeg P₂ k → x ∈ segment ℝ B C → x = C := by
    intro k hk x hx_k hx_BC
    have hx_AC : x ∈ segment ℝ A C := by
      rw [← h_clr]
      exact ⟨hOld_sub_P₁ k hk hx_k, hBC_sub hx_BC⟩
    exact inter_AC_BC ⟨hx_AC, hx_BC⟩

  have adj_m_sub_1_AB : edgeSeg P₂ (m - 1) ∩ segment ℝ A B ⊆ {A} := by
    rintro x ⟨hx1, hx2⟩
    exact old_inter_AB (m - 1) (Or.inl (by omega)) x hx1 hx2

  have adj_BC_m_add_2 : segment ℝ B C ∩ edgeSeg P₂ (m + 2) ⊆ {C} := by
    rintro x ⟨hx1, hx2⟩
    exact old_inter_BC (m + 2) (Or.inr rfl) x hx2 hx1

  have disj_old_AB : ∀ k, (k < m - 1 ∨ k = m + 2) → Disjoint (edgeSeg P₂ k) (segment ℝ A B) := by
    intro k hk
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hxA : x = A := old_inter_AB k (by omega) x hx1 hx2
    subst x
    have hA_m : A ∈ edgeSeg P₁ m := by
      rw [hEdge₁_m]
      exact left_mem_segment ℝ A C
    rcases hk with hlt | rfl
    · rw [hEdge₂_lt k (by omega)] at hx1
      let u₁ : Fin P₁.length := ⟨k, by omega⟩
      let v₁ : Fin P₁.length := ⟨m, by omega⟩
      have hne1 : u₁.val ≠ v₁.val := by dsimp [u₁, v₁]; omega
      have hne2 : (u₁.val + 1) % P₁.length ≠ v₁.val := by
        dsimp [u₁, v₁]
        rw [hP₁_len, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)]
        omega
      have hne3 : (v₁.val + 1) % P₁.length ≠ u₁.val := by
        dsimp [u₁, v₁]
        rw [hP₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]
        omega
      have hdisj := hSeg₁.2.2.2 u₁ v₁ hne1 hne2 hne3
      rw [seg_eq_edgeSeg, seg_eq_edgeSeg] at hdisj
      exact Set.disjoint_left.mp hdisj hx1 hA_m
    · rw [hEdge₂_m2] at hx1
      have hadj := hSeg₁.2.2.1 ⟨m, by omega⟩
      simp only [getElem_eq_getD_zero] at hadj
      have hmod1 : (m + 1) % P₁.length = m + 1 := by
        rw [hP₁_len]; exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (m + 2) % P₁.length = 0 := by
        rw [hP₁_len]; exact Nat.mod_self _
      rw [hmod1, hmod2, hP₁_m, hP₁_m1] at hadj
      rw [hEdge₁_m] at hA_m
      rw [hEdge₁_m1] at hx1
      have hAC : A = C := hadj ⟨hA_m, hx1⟩
      exact hAC_ne hAC

  have disj_old_BC : ∀ k < m, Disjoint (edgeSeg P₂ k) (segment ℝ B C) := by
    intro k hk
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hxC : x = C := old_inter_BC k (Or.inl hk) x hx1 hx2
    subst x
    rw [hEdge₂_lt k hk] at hx1
    have hC_m : C ∈ edgeSeg P₁ m := by
      rw [hEdge₁_m]
      exact right_mem_segment ℝ A C
    by_cases hlt : k < m - 1
    · let u₁ : Fin P₁.length := ⟨k, by omega⟩
      let v₁ : Fin P₁.length := ⟨m, by omega⟩
      have hne1 : u₁.val ≠ v₁.val := by dsimp [u₁, v₁]; omega
      have hne2 : (u₁.val + 1) % P₁.length ≠ v₁.val := by
        dsimp [u₁, v₁]
        rw [hP₁_len, Nat.mod_eq_of_lt (by omega : k + 1 < m + 2)]
        omega
      have hne3 : (v₁.val + 1) % P₁.length ≠ u₁.val := by
        dsimp [u₁, v₁]
        rw [hP₁_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]
        omega
      have hdisj := hSeg₁.2.2.2 u₁ v₁ hne1 hne2 hne3
      rw [seg_eq_edgeSeg, seg_eq_edgeSeg] at hdisj
      exact Set.disjoint_left.mp hdisj hx1 hC_m
    · have hk_eq : k = m - 1 := by omega
      subst hk_eq
      have hadj := hSeg₁.2.2.1 ⟨m - 1, by omega⟩
      simp only [getElem_eq_getD_zero] at hadj
      have hsub1 : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
      have hsub2 : m - 1 + 2 = m + 1 := by dsimp [m] at hM ⊢; omega
      have hmod1 : (m - 1 + 1) % P₁.length = m := by
        rw [hsub1, hP₁_len]; exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (m - 1 + 2) % P₁.length = m + 1 := by
        rw [hsub2, hP₁_len]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2, hP₁_m, hP₁_m1] at hadj
      dsimp only [edgeSeg] at hx1
      rw [hmod1, hP₁_m] at hx1
      rw [hEdge₁_m] at hC_m
      have hCA : C = A := hadj ⟨hx1, hC_m⟩
      exact hAC_ne hCA.symm

  have old_not_adj : ∀ a b, a < m + 3 → b < m + 3 →
      (a < m ∨ a = m + 2) → (b < m ∨ b = m + 2) →
      (a + 1) % (m + 3) ≠ b →
      (φ a + 1) % (m + 2) ≠ φ b := by
    intro a b _ _ ha hb hnab
    rcases ha with ha_lt | rfl
    · by_cases ha_m1 : a < m - 1
      · have hφa : φ a = a := by simp only [φ, ha_lt, ↓reduceIte]
        rw [hφa, Nat.mod_eq_of_lt (by omega : a + 1 < m + 2)]
        rw [Nat.mod_eq_of_lt (by omega : a + 1 < m + 3)] at hnab
        dsimp only [φ]
        split_ifs <;> omega
      · have ha_eq : a = m - 1 := by omega
        subst ha_eq
        have hφa : φ (m - 1) = m - 1 := by simp only [φ, ha_lt, ↓reduceIte]
        have hsub1 : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
        rw [hφa, hsub1, Nat.mod_eq_of_lt (by omega : m < m + 2)]
        exact (hφ_ne_m b hb).symm
    · have hnlt : ¬ (m + 2 < m) := by omega
      have hφa : φ (m + 2) = m + 1 := by simp only [φ, hnlt, ↓reduceIte]
      have h1 : m + 1 + 1 = m + 2 := by omega
      have h2 : m + 2 + 1 = m + 3 := by omega
      rw [hφa, h1, Nat.mod_self]
      rw [h2, Nat.mod_self] at hnab
      dsimp only [φ]
      split_ifs <;> omega

  have hSeg₂ : SegmentSimple P₂ := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rintro ⟨ku, hku⟩
      simp only [getElem_eq_getD_zero]
      rw [hP₂_len] at hku ⊢
      by_cases hlt : ku < m
      · rw [Nat.mod_eq_of_lt (by omega : ku + 1 < m + 3),
          getD_P₂_eq_P₁ ku (by omega), getD_P₂_eq_P₁ (ku + 1) (by omega)]
        have hne := hSeg₁.2.1 ⟨ku, by omega⟩
        simp only [getElem_eq_getD_zero] at hne
        rwa [hP₁_len, Nat.mod_eq_of_lt (by omega : ku + 1 < m + 2)] at hne
      · by_cases hm_eq : ku = m
        · subst hm_eq
          rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hP₂_m, hP₂_m1]
          exact hAB_ne
        · by_cases hm1_eq : ku = m + 1
          · subst hm1_eq
            rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hP₂_m1, hP₂_m2]
            exact hBC_ne
          · have hm2_eq : ku = m + 2 := by omega
            subst hm2_eq
            have hmod : (m + 2 + 1) % (m + 3) = 0 := by
              have : m + 2 + 1 = m + 3 := by omega
              rw [this, Nat.mod_self]
            rw [hmod, hP₂_m2, ← hP₁_m1, getD_P₂_eq_P₁ 0 (by omega)]
            have hne := hSeg₁.2.1 ⟨m + 1, by omega⟩
            simp only [getElem_eq_getD_zero] at hne
            have hmod1 : (m + 1 + 1) % P₁.length = 0 := by
              rw [hP₁_len]
              have : m + 1 + 1 = m + 2 := by omega
              rw [this, Nat.mod_self]
            rwa [hmod1] at hne
    · rintro ⟨ku, hku⟩
      simp only [getElem_eq_getD_zero]
      rw [hP₂_len] at hku ⊢
      by_cases hlt : ku < m - 1
      · rw [Nat.mod_eq_of_lt (by omega : ku + 1 < m + 3),
          Nat.mod_eq_of_lt (by omega : ku + 2 < m + 3),
          getD_P₂_eq_P₁ ku (by omega), getD_P₂_eq_P₁ (ku + 1) (by omega),
          getD_P₂_eq_P₁ (ku + 2) (by omega)]
        have hadj := hSeg₁.2.2.1 ⟨ku, by omega⟩
        simp only [getElem_eq_getD_zero] at hadj
        rwa [hP₁_len, Nat.mod_eq_of_lt (by omega : ku + 1 < m + 2),
          Nat.mod_eq_of_lt (by omega : ku + 2 < m + 2)] at hadj
      · by_cases hm_sub : ku = m - 1
        · subst hm_sub
          have hsub1 : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
          have hsub2 : m - 1 + 2 = m + 1 := by dsimp [m] at hM ⊢; omega
          have hmod1 : (m - 1 + 1) % (m + 3) = m := by
            rw [hsub1]; exact Nat.mod_eq_of_lt (by omega)
          have hmod2 : (m - 1 + 2) % (m + 3) = m + 1 := by
            rw [hsub2]; exact Nat.mod_eq_of_lt (by omega)
          have hseg1 : segment ℝ (P₂.getD (m - 1) 0) (P₂.getD ((m - 1 + 1) % (m + 3)) 0) =
              edgeSeg P₂ (m - 1) := by
            dsimp only [edgeSeg]
            rw [hP₂_len]
          rw [hseg1, hmod1, hmod2, hP₂_m, hP₂_m1]
          exact adj_m_sub_1_AB
        · by_cases hm_eq : ku = m
          · subst hm_eq
            rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3),
              Nat.mod_eq_of_lt (by omega : m + 2 < m + 3),
              hP₂_m, hP₂_m1, hP₂_m2]
            exact inter_AB_BC
          · by_cases hm1_eq : ku = m + 1
            · subst hm1_eq
              have hmod1 : (m + 1 + 1) % (m + 3) = m + 2 :=
                Nat.mod_eq_of_lt (by omega)
              have hmod2 : (m + 1 + 2) % (m + 3) = 0 := by
                have : m + 1 + 2 = m + 3 := by omega
                rw [this, Nat.mod_self]
              rw [hmod1, hmod2, hP₂_m1, hP₂_m2]
              have hseg2 : segment ℝ C (P₂.getD 0 0) = edgeSeg P₂ (m + 2) := by
                dsimp only [edgeSeg]
                have hm2_mod : (m + 2 + 1) % P₂.length = 0 := by
                  rw [hP₂_len]
                  have : m + 2 + 1 = m + 3 := by omega
                  rw [this, Nat.mod_self]
                rw [hm2_mod, hP₂_m2]
              rw [hseg2]
              exact adj_BC_m_add_2
            · have hm2_eq : ku = m + 2 := by omega
              subst hm2_eq
              have hmod1 : (m + 2 + 1) % (m + 3) = 0 := by
                have : m + 2 + 1 = m + 3 := by omega
                rw [this, Nat.mod_self]
              have hmod2 : (m + 2 + 2) % (m + 3) = 1 := by
                have : m + 2 + 2 = 1 + (m + 3) := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod1, hmod2, hP₂_m2, ← hP₁_m1,
                getD_P₂_eq_P₁ 0 (by omega), getD_P₂_eq_P₁ 1 (by dsimp [m]; omega)]
              have hadj := hSeg₁.2.2.1 ⟨m + 1, by omega⟩
              simp only [getElem_eq_getD_zero] at hadj
              have hp1_mod1 : (m + 1 + 1) % P₁.length = 0 := by
                rw [hP₁_len]
                have : m + 1 + 1 = m + 2 := by omega
                rw [this, Nat.mod_self]
              have hp1_mod2 : (m + 1 + 2) % P₁.length = 1 := by
                rw [hP₁_len]
                have : m + 1 + 2 = 1 + (m + 2) := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [m]; omega)]
              rwa [hp1_mod1, hp1_mod2] at hadj
    · rintro ⟨ku, hku⟩ ⟨kv, hkv⟩ hne hnuv hnvu
      rw [seg_eq_edgeSeg, seg_eq_edgeSeg]
      dsimp only at hne hnuv hnvu ⊢
      rw [hP₂_len] at hku hkv hnuv hnvu
      have hu_cases : (ku < m ∨ ku = m + 2) ∨ ku = m ∨ ku = m + 1 := by omega
      have hv_cases : (kv < m ∨ kv = m + 2) ∨ kv = m ∨ kv = m + 1 := by omega
      rcases hu_cases with hu_old | rfl | rfl <;> rcases hv_cases with hv_old | rfl | rfl
      · rw [hφ_edge ku hu_old, hφ_edge kv hv_old]
        let u₁ : Fin P₁.length := ⟨φ ku, by have := hφ_lt ku hu_old; omega⟩
        let v₁ : Fin P₁.length := ⟨φ kv, by have := hφ_lt kv hv_old; omega⟩
        have hφ_ne : u₁.val ≠ v₁.val := by
          dsimp [u₁, v₁, φ]
          rcases hu_old with h1 | rfl <;> rcases hv_old with h2 | rfl <;> split_ifs <;> omega
        have hφ_uv : (u₁.val + 1) % P₁.length ≠ v₁.val := by
          dsimp [u₁, v₁]
          rw [hP₁_len]
          exact old_not_adj ku kv hku hkv hu_old hv_old hnuv
        have hφ_vu : (v₁.val + 1) % P₁.length ≠ u₁.val := by
          dsimp [u₁, v₁]
          rw [hP₁_len]
          exact old_not_adj kv ku hkv hku hv_old hu_old hnvu
        have hdisj := hSeg₁.2.2.2 u₁ v₁ hφ_ne hφ_uv hφ_vu
        rwa [seg_eq_edgeSeg, seg_eq_edgeSeg] at hdisj
      · rw [hEdge₂_m]
        have hku_not_m1 : ku ≠ m - 1 := by
          intro heq
          subst heq
          have hsub : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at hnuv
          exact hnuv rfl
        exact disj_old_AB ku (by omega)
      · rw [hEdge₂_m1]
        have hku_lt_m : ku < m := by
          rcases hu_old with hlt | rfl
          · exact hlt
          · exfalso
            rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3)] at hnvu
            omega
        exact disj_old_BC ku hku_lt_m
      · rw [hEdge₂_m]
        have hkv_not_m1 : kv ≠ m - 1 := by
          intro heq
          subst heq
          have hsub : m - 1 + 1 = m := by dsimp [m] at hM ⊢; omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at hnvu
          exact hnvu rfl
        exact (disj_old_AB kv (by omega)).symm
      · exact False.elim (hne rfl)
      · exfalso
        rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)] at hnuv
        exact hnuv rfl
      · rw [hEdge₂_m1]
        have hkv_lt_m : kv < m := by
          rcases hv_old with hlt | rfl
          · exact hlt
          · exfalso
            rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3)] at hnuv
            omega
        exact (disj_old_BC kv hkv_lt_m).symm
      · exfalso
        rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)] at hnvu
        exact hnvu rfl
      · exact False.elim (hne rfl)

  have hSimp₂ : IsSimplePoly P₂ := (hConj2 P₂).mpr hSeg₂
  have hImg₂ : plPolyImage P₂ = plEdgeUnion P₂ := hConj1 P₂ (by omega)

  have hSub₂ : plPolyImage P₂ ⊆ plPolyImage P₁ ∪ convexHull ℝ ({A, B, C} : Set R3) := by
    rw [hImg₂, plEdgeUnion]
    apply Set.iUnion_subset
    rintro ⟨ku, hku⟩
    rw [seg_eq_edgeSeg]
    dsimp only
    rw [hP₂_len] at hku
    have hu_cases : (ku < m ∨ ku = m + 2) ∨ ku = m ∨ ku = m + 1 := by omega
    rcases hu_cases with hu_old | rfl | rfl
    · exact fun x hx => Or.inl (hOld_sub_P₁ ku hu_old hx)
    · rw [hEdge₂_m]
      exact fun x hx => Or.inr (hAB_sub hx)
    · rw [hEdge₂_m1]
      exact fun x hx => Or.inr (hBC_sub hx)

  have hDisj_P₂_other : ∀ j : Fin polys.length, j ≠ i →
      Disjoint (plPolyImage P₂) (plPolyImage (polys[j.val]'j.isLt)) := by
    intro j hj
    have hd1 : Disjoint (plPolyImage P₁) (plPolyImage (polys[j.val]'j.isLt)) := by
      have h := hEmb.2.2 i j hj.symm
      simpa [P₁, hPi] using h
    have hd2 : Disjoint (convexHull ℝ ({A, B, C} : Set R3)) (plPolyImage (polys[j.val]'j.isLt)) :=
      (hClr_other j hj).symm
    exact Disjoint.mono_left hSub₂ (Disjoint.union_left hd1 hd2)

  change IsEmbeddedPolygonalLink (polys.set i.val P₂)
  refine ⟨by rw [List.length_set]; exact hEmb.1, ?_, ?_⟩
  · intro P hP
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨c, hc, rfl⟩
    have hc_len : c < polys.length := by rwa [List.length_set] at hc
    by_cases hci : c = i.val
    · subst hci
      rw [List.getElem_set_self]
      exact hSimp₂
    · rw [List.getElem_set_of_ne (Ne.symm hci)]
      exact hEmb.2.1 _ (List.getElem_mem hc_len)
  · rintro ⟨av, hav⟩ ⟨bv, hbv⟩ hab
    dsimp only
    have ha_lt : av < polys.length := by simpa [List.length_set] using hav
    have hb_lt : bv < polys.length := by simpa [List.length_set] using hbv
    let a' : Fin polys.length := ⟨av, ha_lt⟩
    let b' : Fin polys.length := ⟨bv, hb_lt⟩
    have hab' : a' ≠ b' := by
      intro heq
      have hval : av = bv := congrArg (fun z : Fin polys.length => z.val) heq
      exact hab (Fin.ext hval)
    by_cases hai : av = i.val <;> by_cases hbi : bv = i.val
    · exfalso
      exact hab (Fin.ext (hai.trans hbi.symm))
    · subst hai
      have hb'_ne : b' ≠ i := fun h => hbi (congrArg (fun z : Fin polys.length => z.val) h)
      rw [List.getElem_set_self, List.getElem_set_of_ne (Ne.symm hbi)]
      exact hDisj_P₂_other b' hb'_ne
    · subst hbi
      have ha'_ne : a' ≠ i := fun h => hai (congrArg (fun z : Fin polys.length => z.val) h)
      rw [List.getElem_set_of_ne (Ne.symm hai), List.getElem_set_self]
      exact (hDisj_P₂_other a' ha'_ne).symm
    · rw [List.getElem_set_of_ne (Ne.symm hai), List.getElem_set_of_ne (Ne.symm hbi)]
      exact hEmb.2.2 a' b' hab'


theorem embedded_perturbation_ball_stability : ∀ polys : List (List R3),
      (∀ P ∈ polys, SegmentSimple P) →
      (∀ a b : Fin polys.length, a ≠ b →
        Disjoint (plEdgeUnion (polys[a.val]'a.isLt)) (plEdgeUnion (polys[b.val]'b.isLt))) →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        ∀ polys' : List (List R3),
          InPertBall polys δ_pert polys' →
          (∀ Q ∈ polys', SegmentSimple Q) ∧
          (∀ a b : Fin polys'.length, a ≠ b →
            Disjoint (plEdgeUnion (polys'[a.val]'a.isLt)) (plEdgeUnion (polys'[b.val]'b.isLt))) :=
by
  intro polys hSeg hInter

  have getElem_eq_of_idx : ∀ (V : List R3) {a b : ℕ} (hab : a = b) (ha : a < V.length) (hb : b < V.length),
      V[a]'ha = V[b]'hb := by
    intro V a b hab ha hb
    subst hab
    rfl

  have pertBall_mono : ∀ {L L' : List (List R3)} {r₁ r₂ : ℝ},
      r₁ ≤ r₂ → InPertBall L r₁ L' → InPertBall L r₂ L' := by
    rintro L L' r₁ r₂ hr ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun c hc k hk => lt_of_lt_of_le (h3 c hc k hk) hr⟩

  have pertBall_comp_len : ∀ {L L' : List (List R3)} {r : ℝ},
      InPertBall L r L' → ∀ (c : ℕ) (hc : c < L.length) (hc' : c < L'.length),
        (L'[c]'hc').length = (L[c]'hc).length := by
    intro L L' r ⟨_, hclen, _⟩ c hc hc'
    have h := hclen c hc
    rwa [List.getD_eq_getElem L' [] hc', List.getD_eq_getElem L [] hc] at h

  have pertBall_vert : ∀ {L L' : List (List R3)} {r : ℝ},
      InPertBall L r L' → ∀ (c : ℕ) (hc : c < L.length) (hc' : c < L'.length)
        (k : ℕ) (hk : k < (L[c]'hc).length) (hk' : k < (L'[c]'hc').length),
        ‖(L'[c]'hc')[k]'hk' - (L[c]'hc)[k]'hk‖ < r := by
    intro L L' r ⟨_, _, hdist⟩ c hc hc' k hk hk'
    have hkD : k < (L.getD c []).length := by
      rwa [List.getD_eq_getElem L [] hc]
    have h := hdist c hc k hkD
    rwa [List.getD_eq_getElem L' [] hc', List.getD_eq_getElem L [] hc,
      List.getD_eq_getElem (L'[c]'hc') 0 hk', List.getD_eq_getElem (L[c]'hc) 0 hk] at h

  have finset_pert_threshold : ∀ {ι : Type} [Fintype ι]
      (Pred : ι → List (List R3) → Prop),
      (∀ x : ι, ∃ r : ℝ, 0 < r ∧ ∀ polys' : List (List R3), InPertBall polys r polys' → Pred x polys') →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ polys' : List (List R3), InPertBall polys ρ polys' → ∀ x : ι, Pred x polys' := by
    intro ι _ Pred h
    classical
    let r_of : ι → ℝ := fun x => Classical.choose (h x)
    have hr_pos : ∀ x : ι, 0 < r_of x := fun x => (Classical.choose_spec (h x)).1
    have hr_ok : ∀ x : ι, ∀ polys' : List (List R3), InPertBall polys (r_of x) polys' → Pred x polys' :=
      fun x => (Classical.choose_spec (h x)).2
    let S : Finset ℝ := insert (1 : ℝ) (Finset.univ.image r_of)
    have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
    let ρ : ℝ := S.min' hS_ne
    refine ⟨ρ, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy_img
      · exact zero_lt_one
      · rcases Finset.mem_image.mp hy_img with ⟨x, _, rfl⟩
        exact hr_pos x
    · intro polys' hB x
      have hmem : r_of x ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
      have hle : ρ ≤ r_of x := Finset.min'_le S (r_of x) hmem
      exact hr_ok x polys' (pertBall_mono hle hB)

  have edge_ne_stability : ∀ (U V : R3), U ≠ V →
      ∃ r : ℝ, 0 < r ∧ ∀ U' V' : R3, ‖U' - U‖ < r → ‖V' - V‖ < r → U' ≠ V' := by
    intro U V hUV
    have hd_pos : 0 < ‖V - U‖ := norm_sub_pos_iff.mpr hUV.symm
    refine ⟨‖V - U‖ / 3, by linarith, ?_⟩
    intro U' V' hU hV heq
    subst heq
    have hsplit : V - U = (V - U') + (U' - U) := by abel
    have htri : ‖V - U‖ ≤ ‖V - U'‖ + ‖U' - U‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    rw [norm_sub_rev V U'] at htri
    linarith

  have adj_corner_stability : ∀ (U V W : R3),
      U ≠ V → W ≠ V → segment ℝ U V ∩ segment ℝ V W ⊆ {V} →
      ∃ r : ℝ, 0 < r ∧ ∀ U' V' W' : R3,
        ‖U' - U‖ < r → ‖V' - V‖ < r → ‖W' - W‖ < r →
        segment ℝ U' V' ∩ segment ℝ V' W' ⊆ {V'} := by
    intro U V W hUV hWV hSub
    let u : R3 := U - V
    let w : R3 := W - V
    have hu_pos : 0 < ‖u‖ := norm_sub_pos_iff.mpr hUV
    have hw_pos : 0 < ‖w‖ := norm_sub_pos_iff.mpr hWV
    let η : ℝ := ‖‖w‖ • u - ‖u‖ • w‖
    have hη_pos : 0 < η := by
      by_contra h_not_pos
      have hη_zero : η = 0 := le_antisymm (le_of_not_gt h_not_pos) (norm_nonneg _)
      have h_sub_zero : ‖w‖ • u - ‖u‖ • w = 0 := norm_eq_zero.mp hη_zero
      have h_col : ‖w‖ • u = ‖u‖ • w := sub_eq_zero.mp h_sub_zero
      rcases le_total ‖u‖ ‖w‖ with h_le | h_ge
      · let θ : ℝ := ‖u‖ / ‖w‖
        have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hu_pos) (le_of_lt hw_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hw_pos).mpr h_le
        have hU_mem_VW : U ∈ segment ℝ V W := by
          refine ⟨1 - θ, θ, sub_nonneg.mpr hθ1, hθ0, sub_add_cancel 1 θ, ?_⟩
          have h1 : (1 - θ) • V + θ • W = V + θ • w := by
            dsimp [w]
            simp only [sub_smul, one_smul, smul_sub]
            abel
          have h2 : θ • w = u := by
            dsimp [θ]
            rw [div_eq_mul_inv, mul_comm, mul_smul, ← h_col, smul_smul,
              inv_mul_cancel₀ (ne_of_gt hw_pos), one_smul]
          rw [h1, h2]
          dsimp [u]
          abel
        have hU_eq_V : U = V := Set.mem_singleton_iff.mp (hSub ⟨left_mem_segment ℝ U V, hU_mem_VW⟩)
        exact hUV hU_eq_V
      · let θ : ℝ := ‖w‖ / ‖u‖
        have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hw_pos) (le_of_lt hu_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hu_pos).mpr h_ge
        have hW_mem_UV : W ∈ segment ℝ U V := by
          refine ⟨θ, 1 - θ, hθ0, sub_nonneg.mpr hθ1, add_sub_cancel θ 1, ?_⟩
          have h1 : θ • U + (1 - θ) • V = V + θ • u := by
            dsimp [u]
            simp only [sub_smul, one_smul, smul_sub]
            abel
          have h2 : θ • u = w := by
            dsimp [θ]
            rw [div_eq_mul_inv, mul_comm, mul_smul, h_col, smul_smul,
              inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul]
          rw [h1, h2]
          dsimp [w]
          abel
        have hW_eq_V : W = V := Set.mem_singleton_iff.mp (hSub ⟨hW_mem_UV, right_mem_segment ℝ V W⟩)
        exact hWV hW_eq_V
    let D : ℝ := 8 * (‖u‖ + ‖w‖ + 2)
    have hD_pos : 0 < D := by dsimp [D]; positivity
    let r : ℝ := min 1 (η / D)
    have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hη_pos hD_pos)
    have hr_le_one : r ≤ 1 := min_le_left _ _
    have hDr_le : D * r ≤ η := by
      calc D * r ≤ D * (η / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hD_pos)
        _ = η := mul_div_cancel₀ η (ne_of_gt hD_pos)
    refine ⟨r, hr_pos, ?_⟩
    intro U' V' W' hU' hV' hW'
    let u' : R3 := U' - V'
    let w' : R3 := W' - V'
    have hu_diff : ‖u' - u‖ ≤ 2 * r := by
      have h_eq : u' - u = (U' - U) - (V' - V) := by dsimp [u', u]; abel
      have h_tri : ‖u' - u‖ ≤ ‖U' - U‖ + ‖V' - V‖ := by rw [h_eq]; exact norm_sub_le _ _
      linarith
    have hw_diff : ‖w' - w‖ ≤ 2 * r := by
      have h_eq : w' - w = (W' - W) - (V' - V) := by dsimp [w', w]; abel
      have h_tri : ‖w' - w‖ ≤ ‖W' - W‖ + ‖V' - V‖ := by rw [h_eq]; exact norm_sub_le _ _
      linarith
    have hu'_le : ‖u'‖ ≤ ‖u‖ + 2 := by
      have h_tri : ‖u'‖ ≤ ‖u‖ + ‖u' - u‖ := calc
        ‖u'‖ = ‖u + (u' - u)‖ := congrArg norm (by abel)
        _ ≤ ‖u‖ + ‖u' - u‖ := norm_add_le u (u' - u)
      linarith
    have hw'_le : ‖w'‖ ≤ ‖w‖ + 2 := by
      have h_tri : ‖w'‖ ≤ ‖w‖ + ‖w' - w‖ := calc
        ‖w'‖ = ‖w + (w' - w)‖ := congrArg norm (by abel)
        _ ≤ ‖w‖ + ‖w' - w‖ := norm_add_le w (w' - w)
      linarith
    have h_abs_u : |‖u'‖ - ‖u‖| ≤ 2 * r := le_trans (abs_norm_sub_norm_le u' u) hu_diff
    have h_abs_w : |‖w'‖ - ‖w‖| ≤ 2 * r := le_trans (abs_norm_sub_norm_le w' w) hw_diff
    let c : R3 := ‖w‖ • u - ‖u‖ • w
    let c' : R3 := ‖w'‖ • u' - ‖u'‖ • w'
    have hc_diff_eq : c' - c =
        ((‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)) - ((‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w)) := by
      dsimp [c', c]
      simp only [sub_smul, smul_sub]
      abel
    have hc_diff_norm : ‖c' - c‖ ≤ η / 2 := by
      have h1 : ‖c' - c‖ ≤
          ‖(‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)‖ + ‖(‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w)‖ := by
        rw [hc_diff_eq]
        exact norm_sub_le _ _
      have h2 : ‖(‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)‖ ≤
          |‖w'‖ - ‖w‖| * ‖u'‖ + ‖w‖ * ‖u' - u‖ := by
        calc ‖(‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)‖
            ≤ ‖(‖w'‖ - ‖w‖) • u'‖ + ‖‖w‖ • (u' - u)‖ := norm_add_le _ _
          _ = |‖w'‖ - ‖w‖| * ‖u'‖ + ‖w‖ * ‖u' - u‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw_pos]
      have h3 : ‖(‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w)‖ ≤
          |‖u'‖ - ‖u‖| * ‖w'‖ + ‖u‖ * ‖w' - w‖ := by
        calc ‖(‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w)‖
            ≤ ‖(‖u'‖ - ‖u‖) • w'‖ + ‖‖u‖ • (w' - w)‖ := norm_add_le _ _
          _ = |‖u'‖ - ‖u‖| * ‖w'‖ + ‖u‖ * ‖w' - w‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu_pos]
      have hb1 : |‖w'‖ - ‖w‖| * ‖u'‖ ≤ (2 * r) * (‖u‖ + 2) :=
        mul_le_mul h_abs_w hu'_le (norm_nonneg _) (by positivity)
      have hb2 : ‖w‖ * ‖u' - u‖ ≤ ‖w‖ * (2 * r) :=
        mul_le_mul_of_nonneg_left hu_diff (le_of_lt hw_pos)
      have hb3 : |‖u'‖ - ‖u‖| * ‖w'‖ ≤ (2 * r) * (‖w‖ + 2) :=
        mul_le_mul h_abs_u hw'_le (norm_nonneg _) (by positivity)
      have hb4 : ‖u‖ * ‖w' - w‖ ≤ ‖u‖ * (2 * r) :=
        mul_le_mul_of_nonneg_left hw_diff (le_of_lt hu_pos)
      have h_alg : (2 * r) * (‖u‖ + 2) + ‖w‖ * (2 * r) + ((2 * r) * (‖w‖ + 2) + ‖u‖ * (2 * r)) =
          (D * r) / 2 := by
        dsimp [D]
        ring
      linarith
    have hc'_pos : 0 < ‖c'‖ := by
      have htri : η ≤ ‖c'‖ + ‖c' - c‖ := calc
        η = ‖c' - (c' - c)‖ := congrArg norm (by dsimp [c]; abel)
        _ ≤ ‖c'‖ + ‖c' - c‖ := norm_sub_le c' (c' - c)
      linarith
    have hc'_ne : c' ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hc'_pos)
    intro x hx
    rw [Set.mem_singleton_iff]
    by_contra hx_ne
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hx₁ with ⟨s, b₁, hs0, _, hsb₁, hx₁_eq⟩
    rcases hx₂ with ⟨a₂, t, _, ht0, ha₂t, hx₂_eq⟩
    have hs_eq : s • u' = x - V' := by
      rw [← hx₁_eq]
      calc s • (U' - V')
          = (s • U' + b₁ • V') - (s + b₁) • V' := by
              simp only [smul_sub, add_smul]
              abel
        _ = (s • U' + b₁ • V') - V' := by rw [hsb₁, one_smul]
    have ht_eq : t • w' = x - V' := by
      rw [← hx₂_eq]
      calc t • (W' - V')
          = (a₂ • V' + t • W') - (a₂ + t) • V' := by
              simp only [smul_sub, add_smul]
              abel
        _ = (a₂ • V' + t • W') - V' := by rw [ha₂t, one_smul]
    have hs_ne : s ≠ 0 := by
      intro hs_zero
      rw [hs_zero, zero_smul] at hs_eq
      exact hx_ne (sub_eq_zero.mp hs_eq.symm)
    have h_su_tw : s • u' = t • w' := hs_eq.trans ht_eq.symm
    have h_norm_st : s * ‖u'‖ = t * ‖w'‖ := by
      have h := congrArg norm h_su_tw
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, abs_of_nonneg ht0] using h
    have h_sc' : s • c' = 0 := by
      dsimp [c']
      calc s • (‖w'‖ • u' - ‖u'‖ • w')
          = ‖w'‖ • (s • u') - (s * ‖u'‖) • w' := by
              rw [smul_sub, smul_comm s ‖w'‖, smul_smul s ‖u'‖ w']
        _ = ‖w'‖ • (t • w') - (t * ‖w'‖) • w' := by
              rw [h_su_tw, h_norm_st]
        _ = (‖w'‖ * t - t * ‖w'‖) • w' := by
              rw [smul_smul, ← sub_smul]
        _ = 0 := by
              rw [mul_comm ‖w'‖ t, sub_self, zero_smul]
    rcases smul_eq_zero.mp h_sc' with hs_zero | hc'_zero
    · exact hs_ne hs_zero
    · exact hc'_ne hc'_zero

  have isCompact_seg : ∀ (A B : R3), IsCompact (segment ℝ A B) := by
    intro A B
    have h_eq : segment ℝ A B = (fun t : ℝ => (1 - t) • A + t • B) '' Set.Icc (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [h_eq]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have disjoint_segment_stability : ∀ (U₁ V₁ U₂ V₂ : R3),
      Disjoint (segment ℝ U₁ V₁) (segment ℝ U₂ V₂) →
      ∃ r : ℝ, 0 < r ∧ ∀ U₁' V₁' U₂' V₂' : R3,
        ‖U₁' - U₁‖ < r → ‖V₁' - V₁‖ < r → ‖U₂' - U₂‖ < r → ‖V₂' - V₂‖ < r →
        Disjoint (segment ℝ U₁' V₁') (segment ℝ U₂' V₂') := by
    intro U₁ V₁ U₂ V₂ hDisj
    let S₁ : Set R3 := segment ℝ U₁ V₁
    let S₂ : Set R3 := segment ℝ U₂ V₂
    have hK₁ : IsCompact S₁ := isCompact_seg U₁ V₁
    have hK₂ : IsCompact S₂ := isCompact_seg U₂ V₂
    have hne₁ : S₁.Nonempty := ⟨U₁, left_mem_segment ℝ U₁ V₁⟩
    have hne₂ : S₂.Nonempty := ⟨U₂, left_mem_segment ℝ U₂ V₂⟩
    have hK_prod : IsCompact (S₁ ×ˢ S₂) := hK₁.prod hK₂
    have hne_prod : (S₁ ×ˢ S₂).Nonempty := hne₁.prod hne₂
    let f : R3 × R3 → ℝ := fun p => ‖p.1 - p.2‖
    have hf_cont : ContinuousOn f (S₁ ×ˢ S₂) :=
      (continuous_fst.sub continuous_snd).norm.continuousOn
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_prod.exists_isMinOn hne_prod hf_cont
    rw [isMinOn_iff] at hp₀_min
    let d : ℝ := ‖p₀.1 - p₀.2‖
    have hp₀_ne : p₀.1 ≠ p₀.2 := by
      intro heq
      have h_in₂ : p₀.1 ∈ S₂ := heq ▸ hp₀_mem.2
      exact Set.disjoint_left.mp hDisj hp₀_mem.1 h_in₂
    have hd_pos : 0 < d := norm_sub_pos_iff.mpr hp₀_ne
    refine ⟨d / 3, by linarith, ?_⟩
    intro U₁' V₁' U₂' V₂' hU₁ hV₁ hU₂ hV₂
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁, hz₁_eq⟩
    rcases hz₂ with ⟨a₂, b₂, ha₂, hb₂, hab₂, hz₂_eq⟩
    let x : R3 := a₁ • U₁ + b₁ • V₁
    let y : R3 := a₂ • U₂ + b₂ • V₂
    have hx_mem : x ∈ S₁ := ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    have hy_mem : y ∈ S₂ := ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩
    let m₁ : ℝ := max ‖U₁' - U₁‖ ‖V₁' - V₁‖
    have hm₁_lt : m₁ < d / 3 := max_lt hU₁ hV₁
    have hzx_lt : ‖z - x‖ < d / 3 := by
      have h_eq : z - x = a₁ • (U₁' - U₁) + b₁ • (V₁' - V₁) := by
        rw [← hz₁_eq]
        dsimp [x]
        simp only [smul_sub]
        abel
      have h1 : ‖z - x‖ ≤ a₁ * ‖U₁' - U₁‖ + b₁ * ‖V₁' - V₁‖ := by
        rw [h_eq]
        calc ‖a₁ • (U₁' - U₁) + b₁ • (V₁' - V₁)‖
            ≤ ‖a₁ • (U₁' - U₁)‖ + ‖b₁ • (V₁' - V₁)‖ := norm_add_le _ _
          _ = a₁ * ‖U₁' - U₁‖ + b₁ * ‖V₁' - V₁‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ha₁, abs_of_nonneg hb₁]
      have h2 : a₁ * ‖U₁' - U₁‖ ≤ a₁ * m₁ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ha₁
      have h3 : b₁ * ‖V₁' - V₁‖ ≤ b₁ * m₁ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hb₁
      have h4 : a₁ * m₁ + b₁ * m₁ = m₁ := by
        rw [← add_mul, hab₁, one_mul]
      linarith
    let m₂ : ℝ := max ‖U₂' - U₂‖ ‖V₂' - V₂‖
    have hm₂_lt : m₂ < d / 3 := max_lt hU₂ hV₂
    have hzy_lt : ‖z - y‖ < d / 3 := by
      have h_eq : z - y = a₂ • (U₂' - U₂) + b₂ • (V₂' - V₂) := by
        rw [← hz₂_eq]
        dsimp [y]
        simp only [smul_sub]
        abel
      have h1 : ‖z - y‖ ≤ a₂ * ‖U₂' - U₂‖ + b₂ * ‖V₂' - V₂‖ := by
        rw [h_eq]
        calc ‖a₂ • (U₂' - U₂) + b₂ • (V₂' - V₂)‖
            ≤ ‖a₂ • (U₂' - U₂)‖ + ‖b₂ • (V₂' - V₂)‖ := norm_add_le _ _
          _ = a₂ * ‖U₂' - U₂‖ + b₂ * ‖V₂' - V₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ha₂, abs_of_nonneg hb₂]
      have h2 : a₂ * ‖U₂' - U₂‖ ≤ a₂ * m₂ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ha₂
      have h3 : b₂ * ‖V₂' - V₂‖ ≤ b₂ * m₂ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hb₂
      have h4 : a₂ * m₂ + b₂ * m₂ = m₂ := by
        rw [← add_mul, hab₂, one_mul]
      linarith
    have hd_le : d ≤ ‖x - y‖ := hp₀_min (x, y) ⟨hx_mem, hy_mem⟩
    have hxy_tri : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      have h_eq : x - y = (x - z) + (z - y) := by abel
      have h1 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by rw [h_eq]; exact norm_add_le _ _
      rwa [norm_sub_rev x z] at h1
    linarith

  let lenOf : Fin polys.length → ℕ := fun c => (polys[c.val]'c.isLt).length
  have hSeg_c : ∀ c : Fin polys.length, SegmentSimple (polys[c.val]'c.isLt) :=
    fun c => hSeg _ (List.getElem_mem c.isLt)

  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := finset_pert_threshold
    (ι := Σ c : Fin polys.length, Fin (lenOf c))
    (fun idx polys' =>
      ∀ (hc' : idx.1.val < polys'.length)
        (hi' : idx.2.val < (polys'[idx.1.val]'hc').length),
        let Q := polys'[idx.1.val]'hc'
        Q[idx.2.val]'hi' ≠
          Q[(idx.2.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi')))
    (by
      rintro ⟨c, i⟩
      let P := polys[c.val]'c.isLt
      have hP := hSeg_c c
      have hUV := hP.2.1 i
      obtain ⟨r, hr_pos, hr_ok⟩ := edge_ne_stability
        (P[i.val]'i.isLt)
        (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        hUV
      refine ⟨r, hr_pos, ?_⟩
      intro polys' hB hc' hi'
      let Q := polys'[c.val]'hc'
      have hQlen : Q.length = P.length := pertBall_comp_len hB c.val c.isLt hc'
      have hi1_P : (i.val + 1) % P.length < P.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hi1_Q : (i.val + 1) % Q.length < Q.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
      have hU := pertBall_vert hB c.val c.isLt hc' i.val i.isLt hi'
      have hV_idx : (i.val + 1) % Q.length = (i.val + 1) % P.length := by rw [hQlen]
      have hV : ‖Q[(i.val + 1) % Q.length]'hi1_Q - P[(i.val + 1) % P.length]'hi1_P‖ < r := by
        rw [getElem_eq_of_idx Q hV_idx hi1_Q (hV_idx ▸ hi1_Q)]
        exact pertBall_vert hB c.val c.isLt hc' ((i.val + 1) % P.length) hi1_P (hV_idx ▸ hi1_Q)
      exact hr_ok _ _ hU hV)

  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := finset_pert_threshold
    (ι := Σ c : Fin polys.length, Fin (lenOf c))
    (fun idx polys' =>
      ∀ (hc' : idx.1.val < polys'.length)
        (hi' : idx.2.val < (polys'[idx.1.val]'hc').length),
        let Q := polys'[idx.1.val]'hc'
        segment ℝ (Q[idx.2.val]'hi')
            (Q[(idx.2.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi'))) ∩
          segment ℝ (Q[(idx.2.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi')))
            (Q[(idx.2.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi'))) ⊆
          {Q[(idx.2.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi'))})
    (by
      rintro ⟨c, i⟩
      let P := polys[c.val]'c.isLt
      have hP := hSeg_c c
      have hn3 : 3 ≤ P.length := hP.1
      have hi1_P : (i.val + 1) % P.length < P.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hi2_P : (i.val + 2) % P.length < P.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hUV : P[i.val]'i.isLt ≠ P[(i.val + 1) % P.length]'hi1_P := hP.2.1 i
      have h_mod2 : ((i.val + 1) % P.length + 1) % P.length = (i.val + 2) % P.length := by
        have h1 : 1 % P.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [← h1, ← Nat.add_mod, h1]
      have hWV : P[(i.val + 2) % P.length]'hi2_P ≠ P[(i.val + 1) % P.length]'hi1_P := by
        have h_next := (hP.2.1 ⟨(i.val + 1) % P.length, hi1_P⟩).symm
        dsimp only at h_next
        rw [← getElem_eq_of_idx P h_mod2 (Nat.mod_lt _ (Nat.zero_lt_of_lt hi1_P)) hi2_P]
        exact h_next
      have hSub := hP.2.2.1 i
      obtain ⟨r, hr_pos, hr_ok⟩ := adj_corner_stability
        (P[i.val]'i.isLt)
        (P[(i.val + 1) % P.length]'hi1_P)
        (P[(i.val + 2) % P.length]'hi2_P)
        hUV hWV hSub
      refine ⟨r, hr_pos, ?_⟩
      intro polys' hB hc' hi'
      let Q := polys'[c.val]'hc'
      have hQlen : Q.length = P.length := pertBall_comp_len hB c.val c.isLt hc'
      have hi1_Q : (i.val + 1) % Q.length < Q.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
      have hi2_Q : (i.val + 2) % Q.length < Q.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
      have hU := pertBall_vert hB c.val c.isLt hc' i.val i.isLt hi'
      have hV_idx : (i.val + 1) % Q.length = (i.val + 1) % P.length := by rw [hQlen]
      have hW_idx : (i.val + 2) % Q.length = (i.val + 2) % P.length := by rw [hQlen]
      have hV : ‖Q[(i.val + 1) % Q.length]'hi1_Q - P[(i.val + 1) % P.length]'hi1_P‖ < r := by
        rw [getElem_eq_of_idx Q hV_idx hi1_Q (hV_idx ▸ hi1_Q)]
        exact pertBall_vert hB c.val c.isLt hc' ((i.val + 1) % P.length) hi1_P (hV_idx ▸ hi1_Q)
      have hW : ‖Q[(i.val + 2) % Q.length]'hi2_Q - P[(i.val + 2) % P.length]'hi2_P‖ < r := by
        rw [getElem_eq_of_idx Q hW_idx hi2_Q (hW_idx ▸ hi2_Q)]
        exact pertBall_vert hB c.val c.isLt hc' ((i.val + 2) % P.length) hi2_P (hW_idx ▸ hi2_Q)
      exact hr_ok _ _ _ hU hV hW)

  obtain ⟨ρ₃, hρ₃_pos, hρ₃⟩ := finset_pert_threshold
    (ι := Σ c : Fin polys.length, Fin (lenOf c) × Fin (lenOf c))
    (fun idx polys' =>
      (idx.2.1.val ≠ idx.2.2.val ∧
        (idx.2.1.val + 1) % lenOf idx.1 ≠ idx.2.2.val ∧
        (idx.2.2.val + 1) % lenOf idx.1 ≠ idx.2.1.val) →
      ∀ (hc' : idx.1.val < polys'.length)
        (hi' : idx.2.1.val < (polys'[idx.1.val]'hc').length)
        (hj' : idx.2.2.val < (polys'[idx.1.val]'hc').length),
        let Q := polys'[idx.1.val]'hc'
        Disjoint
          (segment ℝ (Q[idx.2.1.val]'hi')
            (Q[(idx.2.1.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi'))))
          (segment ℝ (Q[idx.2.2.val]'hj')
            (Q[(idx.2.2.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj')))))
    (by
      rintro ⟨c, ⟨i, j⟩⟩
      dsimp only
      by_cases h_na : i.val ≠ j.val ∧ (i.val + 1) % lenOf c ≠ j.val ∧ (j.val + 1) % lenOf c ≠ i.val
      · let P := polys[c.val]'c.isLt
        have hP := hSeg_c c
        have hi1_P : (i.val + 1) % P.length < P.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        have hj1_P : (j.val + 1) % P.length < P.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
        have hDisj := hP.2.2.2 i j h_na.1 h_na.2.1 h_na.2.2
        obtain ⟨r, hr_pos, hr_ok⟩ := disjoint_segment_stability
          (P[i.val]'i.isLt) (P[(i.val + 1) % P.length]'hi1_P)
          (P[j.val]'j.isLt) (P[(j.val + 1) % P.length]'hj1_P)
          hDisj
        refine ⟨r, hr_pos, ?_⟩
        intro polys' hB _ hc' hi' hj'
        let Q := polys'[c.val]'hc'
        have hQlen : Q.length = P.length := pertBall_comp_len hB c.val c.isLt hc'
        have hi1_Q : (i.val + 1) % Q.length < Q.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
        have hj1_Q : (j.val + 1) % Q.length < Q.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj')
        have hU₁ := pertBall_vert hB c.val c.isLt hc' i.val i.isLt hi'
        have hU₂ := pertBall_vert hB c.val c.isLt hc' j.val j.isLt hj'
        have hV₁_idx : (i.val + 1) % Q.length = (i.val + 1) % P.length := by rw [hQlen]
        have hV₂_idx : (j.val + 1) % Q.length = (j.val + 1) % P.length := by rw [hQlen]
        have hV₁ : ‖Q[(i.val + 1) % Q.length]'hi1_Q - P[(i.val + 1) % P.length]'hi1_P‖ < r := by
          rw [getElem_eq_of_idx Q hV₁_idx hi1_Q (hV₁_idx ▸ hi1_Q)]
          exact pertBall_vert hB c.val c.isLt hc' ((i.val + 1) % P.length) hi1_P (hV₁_idx ▸ hi1_Q)
        have hV₂ : ‖Q[(j.val + 1) % Q.length]'hj1_Q - P[(j.val + 1) % P.length]'hj1_P‖ < r := by
          rw [getElem_eq_of_idx Q hV₂_idx hj1_Q (hV₂_idx ▸ hj1_Q)]
          exact pertBall_vert hB c.val c.isLt hc' ((j.val + 1) % P.length) hj1_P (hV₂_idx ▸ hj1_Q)
        exact hr_ok _ _ _ _ hU₁ hV₁ hU₂ hV₂
      · exact ⟨1, zero_lt_one, fun _ _ h => False.elim (h_na h)⟩)

  obtain ⟨ρ₄, hρ₄_pos, hρ₄⟩ := finset_pert_threshold
    (ι := (Σ a : Fin polys.length, Fin (lenOf a)) × (Σ b : Fin polys.length, Fin (lenOf b)))
    (fun idx polys' =>
      idx.1.1 ≠ idx.2.1 →
      ∀ (ha' : idx.1.1.val < polys'.length)
        (hb' : idx.2.1.val < polys'.length)
        (hi' : idx.1.2.val < (polys'[idx.1.1.val]'ha').length)
        (hj' : idx.2.2.val < (polys'[idx.2.1.val]'hb').length),
        let Qa := polys'[idx.1.1.val]'ha'
        let Qb := polys'[idx.2.1.val]'hb'
        Disjoint
          (segment ℝ (Qa[idx.1.2.val]'hi')
            (Qa[(idx.1.2.val + 1) % Qa.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi'))))
          (segment ℝ (Qb[idx.2.2.val]'hj')
            (Qb[(idx.2.2.val + 1) % Qb.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj')))))
    (by
      rintro ⟨⟨a, i⟩, ⟨b, j⟩⟩
      dsimp only
      by_cases hab : a = b
      · exact ⟨1, zero_lt_one, fun _ _ hne => False.elim (hne hab)⟩
      · let Pa := polys[a.val]'a.isLt
        let Pb := polys[b.val]'b.isLt
        have hi1_Pa : (i.val + 1) % Pa.length < Pa.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        have hj1_Pb : (j.val + 1) % Pb.length < Pb.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
        have hDisjUnion := hInter a b hab
        unfold plEdgeUnion at hDisjUnion
        have hDisj := (Set.disjoint_iUnion_right.mp (Set.disjoint_iUnion_left.mp hDisjUnion i)) j
        obtain ⟨r, hr_pos, hr_ok⟩ := disjoint_segment_stability
          (Pa[i.val]'i.isLt) (Pa[(i.val + 1) % Pa.length]'hi1_Pa)
          (Pb[j.val]'j.isLt) (Pb[(j.val + 1) % Pb.length]'hj1_Pb)
          hDisj
        refine ⟨r, hr_pos, ?_⟩
        intro polys' hB _ ha' hb' hi' hj'
        let Qa := polys'[a.val]'ha'
        let Qb := polys'[b.val]'hb'
        have hQalen : Qa.length = Pa.length := pertBall_comp_len hB a.val a.isLt ha'
        have hQblen : Qb.length = Pb.length := pertBall_comp_len hB b.val b.isLt hb'
        have hi1_Qa : (i.val + 1) % Qa.length < Qa.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
        have hj1_Qb : (j.val + 1) % Qb.length < Qb.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj')
        have hU₁ := pertBall_vert hB a.val a.isLt ha' i.val i.isLt hi'
        have hU₂ := pertBall_vert hB b.val b.isLt hb' j.val j.isLt hj'
        have hV₁_idx : (i.val + 1) % Qa.length = (i.val + 1) % Pa.length := by rw [hQalen]
        have hV₂_idx : (j.val + 1) % Qb.length = (j.val + 1) % Pb.length := by rw [hQblen]
        have hV₁ : ‖Qa[(i.val + 1) % Qa.length]'hi1_Qa - Pa[(i.val + 1) % Pa.length]'hi1_Pa‖ < r := by
          rw [getElem_eq_of_idx Qa hV₁_idx hi1_Qa (hV₁_idx ▸ hi1_Qa)]
          exact pertBall_vert hB a.val a.isLt ha' ((i.val + 1) % Pa.length) hi1_Pa (hV₁_idx ▸ hi1_Qa)
        have hV₂ : ‖Qb[(j.val + 1) % Qb.length]'hj1_Qb - Pb[(j.val + 1) % Pb.length]'hj1_Pb‖ < r := by
          rw [getElem_eq_of_idx Qb hV₂_idx hj1_Qb (hV₂_idx ▸ hj1_Qb)]
          exact pertBall_vert hB b.val b.isLt hb' ((j.val + 1) % Pb.length) hj1_Pb (hV₂_idx ▸ hj1_Qb)
        exact hr_ok _ _ _ _ hU₁ hV₁ hU₂ hV₂)

  let δ_pert : ℝ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
  have hδ_pos : 0 < δ_pert :=
    lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hρ₃_pos hρ₄_pos)
  refine ⟨δ_pert, hδ_pos, ?_⟩
  intro polys' hB
  have hB₁ : InPertBall polys ρ₁ polys' :=
    pertBall_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hB
  have hB₂ : InPertBall polys ρ₂ polys' :=
    pertBall_mono (le_trans (min_le_left _ _) (min_le_right _ _)) hB
  have hB₃ : InPertBall polys ρ₃ polys' :=
    pertBall_mono (le_trans (min_le_right _ _) (min_le_left _ _)) hB
  have hB₄ : InPertBall polys ρ₄ polys' :=
    pertBall_mono (le_trans (min_le_right _ _) (min_le_right _ _)) hB
  refine ⟨?_, ?_⟩
  · intro Q hQ_mem
    obtain ⟨c_nat, hc', rfl⟩ := List.mem_iff_getElem.mp hQ_mem
    let c : Fin polys.length := ⟨c_nat, Nat.lt_of_lt_of_eq hc' hB.1⟩
    have hQlen : (polys'[c.val]'hc').length = lenOf c :=
      pertBall_comp_len hB c.val c.isLt hc'
    have hPc := hSeg_c c
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQlen]
      exact hPc.1
    · intro i
      exact hρ₁ polys' hB₁ ⟨c, ⟨i.val, hQlen ▸ i.isLt⟩⟩ hc' i.isLt
    · intro i
      exact hρ₂ polys' hB₂ ⟨c, ⟨i.val, hQlen ▸ i.isLt⟩⟩ hc' i.isLt
    · intro i j hij hij1 hji1
      have hij1' : (i.val + 1) % lenOf c ≠ j.val := by rwa [← hQlen]
      have hji1' : (j.val + 1) % lenOf c ≠ i.val := by rwa [← hQlen]
      exact hρ₃ polys' hB₃ ⟨c, (⟨i.val, hQlen ▸ i.isLt⟩, ⟨j.val, hQlen ▸ j.isLt⟩)⟩
        ⟨hij, hij1', hji1'⟩ hc' i.isLt j.isLt
  · intro a b hab
    let a₀ : Fin polys.length := ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hB.1⟩
    let b₀ : Fin polys.length := ⟨b.val, Nat.lt_of_lt_of_eq b.isLt hB.1⟩
    have ha₀b₀ : a₀ ≠ b₀ := fun h =>
      hab (Fin.ext (congrArg (fun x : Fin polys.length => x.val) h))
    have hQalen : (polys'[a.val]'a.isLt).length = lenOf a₀ :=
      pertBall_comp_len hB a.val a₀.isLt a.isLt
    have hQblen : (polys'[b.val]'b.isLt).length = lenOf b₀ :=
      pertBall_comp_len hB b.val b₀.isLt b.isLt
    unfold plEdgeUnion
    refine Set.disjoint_iUnion_left.mpr (fun i => Set.disjoint_iUnion_right.mpr (fun j => ?_))
    exact hρ₄ polys' hB₄ (⟨a₀, ⟨i.val, hQalen ▸ i.isLt⟩⟩, ⟨b₀, ⟨j.val, hQblen ▸ j.isLt⟩⟩)
      ha₀b₀ a.isLt b.isLt i.isLt j.isLt

