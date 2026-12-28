import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part19

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem canonical_crossing_perm_extraction (polys : List (List R3)) (scs : List ℕ) (q : ℕ)
    (can : List RawPolyCrossing)
    (hCat : RegularCrossingCatalog polys)
    (hVal : IsValidCheckerboardLink (extractCheckerboardLink polys scs q))
    (hNodup : can.Nodup)
    (hMem : ∀ cr, cr ∈ can ↔ cr ∈ rawPolyCrossings polys) :
    let L' := extractFromCanCrossings polys scs q can
    IsValidCheckerboardLink L' ∧
    DiagramPermEquiv (extractCheckerboardLink polys scs q) L' ∧
    DiagramPermEquiv L' (extractCheckerboardLink polys scs q) ∧
    (L'.crossings, L'.portSurfComp) =
      r3BuildCrossingsAndSurf scs (can.map RawPolyCrossing.isPos)
        ((List.range polys.length).map (fun c => (compCrossingEvents can c).map Prod.snd)) :=
by
  
  have cb_ext : ∀ {a b : CheckerboardLink},
      a.crossings = b.crossings →
      a.numFree = b.numFree →
      a.cornerColor = b.cornerColor →
      a.freeRightColor = b.freeRightColor →
      a.numSecondComps = b.numSecondComps →
      a.portSurfComp = b.portSurfComp →
      a.freeSurfComp = b.freeSurfComp →
      a = b := by
    rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl

  have getD_eq_getElem_of_lt : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length),
      xs.getD i d = xs[i]'hi := by
    intro α xs i d hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

  have getD_map_range : ∀ {α : Type} (m : ℕ) (f : ℕ → α) (p : ℕ) (d : α),
      p < m → ((List.range m).map f).getD p d = f p := by
    intro α m f p d hp
    rw [getD_eq_getElem_of_lt _ p d (by simp [hp])]
    simp

  have perm_flatMap : ∀ {α β : Type} {l₁ l₂ : List α} (f : α → List β),
      l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
    intro α β l₁ l₂ f h
    induction h with
    | nil => exact List.Perm.nil
    | cons x _ ih =>
        simp only [List.flatMap_cons]
        exact ih.append_left (f x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right (l.flatMap f)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  have flatMap_congr_mem : ∀ {α β : Type} (xs : List α) (f g : α → List β),
      (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro α β xs f g h
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.flatMap_cons, h hd (by simp),
          ih (fun x hx => h x (by simp [hx]))]

  have find_congr_mem : ∀ {α : Type} (xs : List α) (p₁ p₂ : α → Bool),
      (∀ x ∈ xs, p₁ x = p₂ x) → xs.find? p₁ = xs.find? p₂ := by
    intro α xs p₁ p₂ h
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.find?_cons, h hd (by simp)]
        cases p₂ hd
        · exact ih (fun x hx => h x (by simp [hx]))
        · rfl

  
  have hInsertPerm : ∀ (x : ℕ) (zs : List ℕ), (insertSortedNat x zs).Perm (x :: zs) := by
    intro x zs
    induction zs with
    | nil => exact List.Perm.refl [x]
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _

  have hSortPerm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.nil
    | cons x tl ih =>
        unfold sortNatList
        exact (hInsertPerm x (sortNatList tl)).trans (ih.cons x)

  have hBleIff : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => Eq.to_iff Nat.ble_eq

  have hInsertComm : ∀ (x y : ℕ) (zs : List ℕ),
      insertSortedNat x (insertSortedNat y zs) = insertSortedNat y (insertSortedNat x zs) := by
    intro x y zs
    induction zs with
    | nil =>
        simp only [insertSortedNat]
        by_cases hxy : Nat.ble x y = true <;> by_cases hyx : Nat.ble y x = true
        · have h1 : x ≤ y := (hBleIff x y).mp hxy
          have h2 : y ≤ x := (hBleIff y x).mp hyx
          have heq : x = y := by omega
          subst heq
          simp [hxy]
        · simp [hxy, hyx]
        · simp [hxy, hyx]
        · exfalso
          have h1 : ¬ x ≤ y := fun h => hxy ((hBleIff x y).mpr h)
          have h2 : ¬ y ≤ x := fun h => hyx ((hBleIff y x).mpr h)
          omega
    | cons z tl ih =>
        simp only [insertSortedNat]
        by_cases hyz : Nat.ble y z = true <;> by_cases hxz : Nat.ble x z = true
        · simp only [hyz, hxz, ↓reduceIte, insertSortedNat]
          by_cases hxy : Nat.ble x y = true <;> by_cases hyx : Nat.ble y x = true
          · have h1 : x ≤ y := (hBleIff x y).mp hxy
            have h2 : y ≤ x := (hBleIff y x).mp hyx
            have heq : x = y := by omega
            subst heq
            simp [hxy]
          · simp [hxy, hyx]
          · simp [hxy, hyx]
          · exfalso
            have h1 : ¬ x ≤ y := fun h => hxy ((hBleIff x y).mpr h)
            have h2 : ¬ y ≤ x := fun h => hyx ((hBleIff y x).mpr h)
            omega
        · have hy_le_z : y ≤ z := (hBleIff y z).mp hyz
          have hx_gt_z : ¬ x ≤ z := fun h => hxz ((hBleIff x z).mpr h)
          have hxy_f : Nat.ble x y = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            have := (hBleIff x y).mp h
            omega
          have hxz_f : Nat.ble x z = false := Bool.eq_false_iff.mpr hxz
          simp only [hyz, hxz_f, Bool.false_eq_true, ↓reduceIte, insertSortedNat, hxy_f]
        · have hx_le_z : x ≤ z := (hBleIff x z).mp hxz
          have hy_gt_z : ¬ y ≤ z := fun h => hyz ((hBleIff y z).mpr h)
          have hyx_f : Nat.ble y x = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            have := (hBleIff y x).mp h
            omega
          have hyz_f : Nat.ble y z = false := Bool.eq_false_iff.mpr hyz
          simp only [hyz_f, hxz, Bool.false_eq_true, ↓reduceIte, insertSortedNat, hyx_f]
        · have hyz_f : Nat.ble y z = false := Bool.eq_false_iff.mpr hyz
          have hxz_f : Nat.ble x z = false := Bool.eq_false_iff.mpr hxz
          simp only [hyz_f, hxz_f, Bool.false_eq_true, ↓reduceIte, insertSortedNat, ih]

  have hSortEqOfPerm : ∀ {xs ys : List ℕ}, xs.Perm ys → sortNatList xs = sortNatList ys := by
    intro xs ys h
    induction h with
    | nil => rfl
    | cons x _ ih => simp only [sortNatList, ih]
    | swap x y l =>
        simp only [sortNatList]
        exact hInsertComm y x (sortNatList l)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  have hArcsFlat_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    unfold diagramAllArcsFlat
    induction D with
    | nil => simp
    | cons hd tl ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        simp only [List.length_cons, List.length_nil]
        omega

  have hArcsFlat_get : ∀ (D : PlanarDiagram) (r j : ℕ) (hr : r < D.length) (hj : j < 4),
      (diagramAllArcsFlat D)[4 * r + j]'(by rw [hArcsFlat_len]; omega) =
        ([(D[r]'hr).1, (D[r]'hr).2.1, (D[r]'hr).2.2.1, (D[r]'hr).2.2.2.1])[j]'(by simp; exact hj) := by
    intro D
    induction D with
    | nil =>
        intro r j hr _
        simp at hr
    | cons hd tl ih =>
        intro r j hr hj
        simp only [diagramAllArcsFlat, List.flatMap_cons]
        rcases r with _ | r'
        · have hlt : 4 * 0 + j < [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1].length := by
            simp; omega
          rw [List.getElem_append_left hlt]
          simp
        · have hle : [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1].length ≤ 4 * (r' + 1) + j := by
            simp; omega
          rw [List.getElem_append_right hle]
          have hsub : 4 * (r' + 1) + j - [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1].length = 4 * r' + j := by
            simp; omega
          have hr' : r' < tl.length := by simp at hr; omega
          have h_tl : (tl.flatMap (fun c => [c.1, c.2.1, c.2.2.1, c.2.2.2.1]))[4 * (r' + 1) + j - [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1].length]'(by
              change _ < (diagramAllArcsFlat tl).length
              rw [hArcsFlat_len]; simp; omega) =
            (diagramAllArcsFlat tl)[4 * r' + j]'(by rw [hArcsFlat_len]; omega) := by
            change (diagramAllArcsFlat tl)[4 * (r' + 1) + j - [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1].length]'(by
              rw [hArcsFlat_len]; simp; omega) = _
            congr 1
          rw [h_tl, List.getElem_cons_succ]
          exact ih r' j hr' hj

  have hDoubleRangeCount : ∀ (m a : ℕ),
      ((List.range m).flatMap (fun k => [k + 1, k + 1])).count a =
        if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m a
    induction m with
    | zero => simp; omega
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases ha : a = m + 1
        · subst ha
          have hnot : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
          have hyes : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
          rw [if_neg hnot, if_pos hyes]
          simp
        · have h_iff : (1 ≤ a ∧ a ≤ m + 1) ↔ (1 ≤ a ∧ a ≤ m) := by omega
          have hc0 : ([m + 1, m + 1] : List ℕ).count a = 0 :=
            List.count_eq_zero.mpr (by simp [ha])
          rw [hc0, add_zero]
          simp only [h_iff]

  have hFilterIdxCount : ∀ (xs : List ℕ) (a : ℕ),
      ((List.range xs.length).filter (fun i => xs.getD i 0 == a)).length = xs.count a := by
    intro xs a
    induction xs with
    | nil => simp
    | cons hd tl ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have hcomp : ((fun i => (hd :: tl).getD i 0 == a) ∘ (· + 1)) =
            (fun i => tl.getD i 0 == a) := by
          funext i
          rfl
        have h0 : (hd :: tl).getD 0 0 = hd := rfl
        rw [hcomp, h0, List.count_cons]
        cases (hd == a)
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, add_zero, ih]
        · simp only [↓reduceIte, List.length_cons, List.length_map, ih]

  have hNodupLen2Other : ∀ {u : List ℕ} {p : ℕ},
      u.Nodup → u.length = 2 → p ∈ u →
      ∃ q : ℕ, q ≠ p ∧ ∀ x : ℕ, x ∈ u ↔ x = p ∨ x = q := by
    rintro (_ | ⟨x, _ | ⟨y, _ | _⟩⟩) p hnd hlen hp
    · simp at hlen
    · simp at hlen
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true] at hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨y, Ne.symm hnd, fun z => by simp⟩
      · exact ⟨x, hnd, fun z => by simp [or_comm]⟩
    · simp at hlen

  have find_unique_range : ∀ (M q₀ : ℕ) (pred : ℕ → Bool),
      q₀ < M →
      (∀ q < M, pred q = true ↔ q = q₀) →
      (List.range M).find? pred = some q₀ := by
    intro M q₀ pred hq₀ huniq
    cases h : (List.range M).find? pred with
    | none =>
        have hfalse := List.find?_eq_none.mp h q₀ (List.mem_range.mpr hq₀)
        exact False.elim (hfalse ((huniq q₀ hq₀).mpr rfl))
    | some r =>
        have hr_mem : r ∈ List.range M := List.mem_of_find?_eq_some h
        have hr_pred : pred r = true := List.find?_some h
        rw [(huniq r (List.mem_range.mp hr_mem)).mp hr_pred]

  have hSigmaChar : ∀ (D : PlanarDiagram),
      IsWellFormedDiagram D →
      ∀ p < 4 * D.length,
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
        (∀ q < 4 * D.length, q ≠ p →
          (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 →
          sigmaArcFlat D p = q) := by
    intro D hWF p hp
    let arcs := diagramAllArcsFlat D
    have hArcsLen : arcs.length = 4 * D.length := hArcsFlat_len D
    have hp_arcs : p < arcs.length := by omega
    let a := arcs.getD p 0
    have ha_mem : a ∈ arcs := by
      dsimp only [a]
      rw [getD_eq_getElem_of_lt arcs p 0 hp_arcs]
      exact List.getElem_mem hp_arcs
    have hSortEq : sortNatList arcs = (List.range (2 * D.length)).flatMap (fun k => [k + 1, k + 1]) := by
      unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF
      rw [Bool.and_eq_true, beq_iff_eq] at hWF
      exact hWF.2
    have hCntEq : arcs.count a = ((List.range (2 * D.length)).flatMap (fun k => [k + 1, k + 1])).count a := by
      rw [← hSortEq]
      exact (hSortPerm arcs).symm.count_eq a
    have hCntPos : 0 < arcs.count a := List.count_pos_iff.mpr ha_mem
    have hCnt2 : arcs.count a = 2 := by
      rw [hDoubleRangeCount] at hCntEq
      split_ifs at hCntEq
      · exact hCntEq
      · omega
    let u := (List.range (4 * D.length)).filter (fun q => arcs.getD q 0 == a)
    have hu_nd : u.Nodup := List.nodup_range.filter _
    have hu_len : u.length = 2 := by
      dsimp only [u]
      rw [← hArcsLen, hFilterIdxCount, hCnt2]
    have hp_u : p ∈ u := List.mem_filter.mpr ⟨List.mem_range.mpr hp, by simp [a]⟩
    obtain ⟨q₀, hq₀_ne, hq₀_iff⟩ := hNodupLen2Other hu_nd hu_len hp_u
    have hq₀_u : q₀ ∈ u := (hq₀_iff q₀).mpr (Or.inr rfl)
    have hq₀_lt : q₀ < 4 * D.length := List.mem_range.mp (List.mem_of_mem_filter hq₀_u)
    have hq₀_lbl : arcs.getD q₀ 0 = a := beq_iff_eq.mp (List.mem_filter.mp hq₀_u).2
    have hUniqPred : ∀ q < 4 * D.length,
        ((q != p) && (arcs.getD q 0 == a)) = true ↔ q = q₀ := by
      intro q hq
      rw [Bool.and_eq_true, bne_iff_ne]
      constructor
      · rintro ⟨hne, hbeq⟩
        have hq_u : q ∈ u := List.mem_filter.mpr ⟨List.mem_range.mpr hq, hbeq⟩
        rcases (hq₀_iff q).mp hq_u with rfl | rfl
        · exact False.elim (hne rfl)
        · rfl
      · rintro rfl
        exact ⟨hq₀_ne, beq_iff_eq.mpr hq₀_lbl⟩
    have hSigEq : sigmaArcFlat D p = q₀ := by
      unfold sigmaArcFlat
      change (match (List.range (4 * D.length)).find?
          (fun q => (q != p) && (arcs.getD q 0 == a)) with
        | some q => q | none => p) = q₀
      rw [find_unique_range (4 * D.length) q₀ _ hq₀_lt hUniqPred]
    rw [hSigEq]
    refine ⟨hq₀_lt, hq₀_ne, hq₀_lbl, ?_⟩
    intro q hq hne hlbl
    have hlbl' : arcs.getD q 0 = a := hlbl
    have hpred : ((q != p) && (arcs.getD q 0 == a)) = true := by
      rw [Bool.and_eq_true]
      exact ⟨bne_iff_ne.mpr hne, beq_iff_eq.mpr hlbl'⟩
    exact ((hUniqPred q hq).mp hpred).symm

  have hPermValid : ∀ (L : CheckerboardLink)
      (π_cr : Equiv.Perm (Fin L.crossings.length)),
      IsValidCheckerboardLink L →
      IsValidCheckerboardLink (permuteCrossingsLink L π_cr) := by
    intro L π_cr hL
    let nL := L.crossings.length
    let P := permuteCrossingsLink L π_cr
    have hPLen : P.crossings.length = nL := by simp [P, permuteCrossingsLink, nL]
    rcases hL with ⟨hBase, hCC, hFRC, hPSC, hFSC, hCB1, hCB2, hSurfArc, hSurfOpp,
      hPSCBnd, hFSCBnd, hSurfSurj⟩
    let γ : ℕ → ℕ := fun p =>
      if h : p / 4 < nL then 4 * (π_cr ⟨p / 4, h⟩).val + p % 4 else p
    let γ_inv : ℕ → ℕ := fun p =>
      if h : p / 4 < nL then 4 * (π_cr.symm ⟨p / 4, h⟩).val + p % 4 else p
    have hγ_right : ∀ p : ℕ, γ (γ_inv p) = p := by
      intro p
      by_cases hp : p / 4 < nL
      · have hginv : γ_inv p = 4 * (π_cr.symm ⟨p / 4, hp⟩).val + p % 4 := dif_pos hp
        rw [hginv]
        let s := (π_cr.symm ⟨p / 4, hp⟩).val
        have hs : s < nL := (π_cr.symm ⟨p / 4, hp⟩).isLt
        have hdiv : (4 * s + p % 4) / 4 = s := by omega
        have hmod : (4 * s + p % 4) % 4 = p % 4 := by omega
        have hlt : (4 * s + p % 4) / 4 < nL := by omega
        dsimp only [γ]
        rw [dif_pos hlt]
        have hfin : (⟨(4 * s + p % 4) / 4, hlt⟩ : Fin nL) = π_cr.symm ⟨p / 4, hp⟩ := Fin.ext hdiv
        rw [hfin, π_cr.apply_symm_apply, hmod]
        change 4 * (p / 4) + p % 4 = p
        omega
      · rw [show γ_inv p = p from dif_neg hp]
        exact dif_neg hp
    have hγ_left : ∀ p : ℕ, γ_inv (γ p) = p := by
      intro p
      by_cases hp : p / 4 < nL
      · have hg : γ p = 4 * (π_cr ⟨p / 4, hp⟩).val + p % 4 := dif_pos hp
        rw [hg]
        let s := (π_cr ⟨p / 4, hp⟩).val
        have hs : s < nL := (π_cr ⟨p / 4, hp⟩).isLt
        have hdiv : (4 * s + p % 4) / 4 = s := by omega
        have hmod : (4 * s + p % 4) % 4 = p % 4 := by omega
        have hlt : (4 * s + p % 4) / 4 < nL := by omega
        dsimp only [γ_inv]
        rw [dif_pos hlt]
        have hfin : (⟨(4 * s + p % 4) / 4, hlt⟩ : Fin nL) = π_cr ⟨p / 4, hp⟩ := Fin.ext hdiv
        rw [hfin, π_cr.symm_apply_apply, hmod]
        change 4 * (p / 4) + p % 4 = p
        omega
      · rw [show γ p = p from dif_neg hp]
        exact dif_neg hp
    have hγ_lt : ∀ p < 4 * nL, γ p < 4 * nL := by
      intro p hp
      have hr : p / 4 < nL := by omega
      have h1 : (π_cr ⟨p / 4, hr⟩).val < nL := (π_cr ⟨p / 4, hr⟩).isLt
      dsimp only [γ]
      rw [dif_pos hr]
      omega
    have hγinv_lt : ∀ p < 4 * nL, γ_inv p < 4 * nL := by
      intro p hp
      have hr : p / 4 < nL := by omega
      have h1 : (π_cr.symm ⟨p / 4, hr⟩).val < nL := (π_cr.symm ⟨p / 4, hr⟩).isLt
      dsimp only [γ_inv]
      rw [dif_pos hr]
      omega
    have hCC_getD : ∀ p < 4 * nL, P.cornerColor.getD p false = L.cornerColor.getD (γ p) false := by
      intro p hp
      have hr : p / 4 < nL := by omega
      dsimp only [P, permuteCrossingsLink, γ]
      rw [getD_map_range (4 * nL) _ p false hp, dif_pos hr, dif_pos hr]
    have hPSC_getD : ∀ p < 4 * nL, P.portSurfComp.getD p 0 = L.portSurfComp.getD (γ p) 0 := by
      intro p hp
      have hr : p / 4 < nL := by omega
      dsimp only [P, permuteCrossingsLink, γ]
      rw [getD_map_range (4 * nL) _ p 0 hp, dif_pos hr, dif_pos hr]
    have hArcsGetD : ∀ p < 4 * nL,
        (diagramAllArcsFlat P.crossings).getD p 0 =
          (diagramAllArcsFlat L.crossings).getD (γ p) 0 := by
      intro p hp
      let r := p / 4
      let j := p % 4
      have hr : r < nL := by omega
      have hr_P : r < P.crossings.length := by omega
      have hj : j < 4 := by omega
      have hp_re : 4 * r + j = p := by omega
      let s := (π_cr ⟨r, hr⟩).val
      have hs : s < L.crossings.length := (π_cr ⟨r, hr⟩).isLt
      have hγ_eq : γ p = 4 * s + j := dif_pos hr
      have hp_lenP : p < (diagramAllArcsFlat P.crossings).length := by
        rw [hArcsFlat_len, hPLen]; exact hp
      have hp_lenL : 4 * s + j < (diagramAllArcsFlat L.crossings).length := by
        rw [hArcsFlat_len]; omega
      rw [hγ_eq,
          getD_eq_getElem_of_lt _ p 0 hp_lenP,
          getD_eq_getElem_of_lt _ (4 * s + j) 0 hp_lenL]
      have h_lhs_idx : (diagramAllArcsFlat P.crossings)[p]'hp_lenP =
          (diagramAllArcsFlat P.crossings)[4 * r + j]'(by rw [hArcsFlat_len]; omega) := by
        congr 1; exact hp_re.symm
      rw [h_lhs_idx, hArcsFlat_get P.crossings r j hr_P hj, hArcsFlat_get L.crossings s j hs hj]
      have hCrEqP : P.crossings[r]'hr_P = L.crossings[s]'hs := by
        simp [P, permuteCrossingsLink, s]
      rw [hCrEqP]
    have hRefPort : ∀ p < 4 * nL, refPortIn P.crossings p = refPortIn L.crossings (γ p) := by
      intro p hp
      have hr : p / 4 < nL := by omega
      have hr_P : p / 4 < P.crossings.length := by omega
      let s := (π_cr ⟨p / 4, hr⟩).val
      have hs : s < L.crossings.length := (π_cr ⟨p / 4, hr⟩).isLt
      have hγ_eq : γ p = 4 * s + p % 4 := dif_pos hr
      have hdiv : (4 * s + p % 4) / 4 = s := by omega
      have hmod : (4 * s + p % 4) % 4 = p % 4 := by omega
      unfold refPortIn
      rw [hγ_eq]
      dsimp only
      rw [dif_pos hr_P]
      have hs_div : (4 * s + p % 4) / 4 < L.crossings.length := by omega
      rw [dif_pos hs_div, hmod]
      have hCrEqP : P.crossings[p / 4]'hr_P = L.crossings[(4 * s + p % 4) / 4]'hs_div := by
        simp only [P, permuteCrossingsLink, List.getElem_ofFn]
        congr 1
        exact hdiv.symm
      rw [hCrEqP]
    have hCrPerm : P.crossings.Perm L.crossings := by
      have hP_map : P.crossings =
          ((List.finRange nL).map π_cr).map (fun r : Fin nL => L.crossings[r.val]'r.isLt) := by
        apply List.ext_getElem (by simp [P, permuteCrossingsLink, nL])
        intro i _ _
        simp [P, permuteCrossingsLink]
      have hL_map : L.crossings =
          (List.finRange nL).map (fun r : Fin nL => L.crossings[r.val]'r.isLt) := by
        apply List.ext_getElem (by simp [nL])
        intro i _ _
        simp
      rw [hP_map]
      conv_rhs => rw [hL_map]
      exact (Equiv.Perm.map_finRange_perm π_cr).map _
    have hWF_imp : IsWellFormedDiagram L.crossings → IsWellFormedDiagram P.crossings := by
      intro hWF
      unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF ⊢
      rw [hPLen]
      have hArcPerm : (diagramAllArcsFlat P.crossings).Perm (diagramAllArcsFlat L.crossings) :=
        perm_flatMap _ hCrPerm
      rw [hSortEqOfPerm hArcPerm]
      exact hWF
    have hSigmaConj : IsWellFormedDiagram L.crossings →
        ∀ p < 4 * nL, sigmaArcFlat P.crossings p = γ_inv (sigmaArcFlat L.crossings (γ p)) := by
      intro hWFL p hp
      have hWFP : IsWellFormedDiagram P.crossings := hWF_imp hWFL
      have hγp : γ p < 4 * nL := hγ_lt p hp
      obtain ⟨hqL_lt, hqL_ne, hqL_lbl, _⟩ := hSigmaChar L.crossings hWFL (γ p) hγp
      let qP := γ_inv (sigmaArcFlat L.crossings (γ p))
      have hqP_lt : qP < 4 * P.crossings.length := by
        rw [hPLen]
        exact hγinv_lt _ hqL_lt
      have hγ_qP : γ qP = sigmaArcFlat L.crossings (γ p) := hγ_right _
      have hqP_ne : qP ≠ p := by
        intro heq
        apply hqL_ne
        rw [← hγ_qP, heq]
      have hqP_lbl : (diagramAllArcsFlat P.crossings).getD qP 0 =
          (diagramAllArcsFlat P.crossings).getD p 0 := by
        have hqP_lt' : qP < 4 * nL := by rw [← hPLen]; exact hqP_lt
        rw [hArcsGetD qP hqP_lt', hγ_qP, hqL_lbl, ← hArcsGetD p hp]
      have hpP : p < 4 * P.crossings.length := by rw [hPLen]; exact hp
      exact (hSigmaChar P.crossings hWFP p hpP).2.2.2 qP hqP_lt hqP_ne hqP_lbl

    have hSigmaConjAll : ∀ p < 4 * nL,
        sigmaArcFlat P.crossings p = γ_inv (sigmaArcFlat L.crossings (γ p)) ∧
        sigmaArcFlat L.crossings (γ p) < 4 * nL := by
      intro p hp
      rcases hBase with ⟨hn0, _⟩ | ⟨hWFL, _⟩
      · change nL = 0 at hn0
        omega
      · exact ⟨hSigmaConj hWFL p hp, (hSigmaChar L.crossings hWFL (γ p) (hγ_lt p hp)).1⟩

    refine ⟨?_, by simp [P, permuteCrossingsLink, hPLen, nL], hFRC,
      by simp [P, permuteCrossingsLink, hPLen, nL], hFSC,
      ?_, ?_, ?_, ?_, ?_, hFSCBnd, ?_⟩
    · rcases hBase with ⟨hn0, hnf⟩ | ⟨hWFL, hOriL⟩
      · exact Or.inl ⟨by rw [hPLen]; exact hn0, hnf⟩
      · refine Or.inr ⟨hWF_imp hWFL, ?_⟩
        intro p hpP
        have hp : p < 4 * nL := by rw [← hPLen]; exact hpP
        obtain ⟨hsig, hsig_lt⟩ := hSigmaConjAll p hp
        have hinv_lt : γ_inv (sigmaArcFlat L.crossings (γ p)) < 4 * nL := hγinv_lt _ hsig_lt
        rw [hsig, hRefPort _ hinv_lt, hγ_right, hOriL (γ p) (hγ_lt p hp), hRefPort p hp]
    · intro r hrP j hj
      have hr : r < nL := by rw [← hPLen]; exact hrP
      let s := (π_cr ⟨r, hr⟩).val
      have hs : s < nL := (π_cr ⟨r, hr⟩).isLt
      have hj1 : (j + 1) % 4 < 4 := by omega
      have hγ1 : γ (4 * r + (j + 1) % 4) = 4 * s + (j + 1) % 4 := by
        have hlt : (4 * r + (j + 1) % 4) / 4 < nL := by omega
        have hdiv : (4 * r + (j + 1) % 4) / 4 = r := by omega
        have hmod : (4 * r + (j + 1) % 4) % 4 = (j + 1) % 4 := by omega
        dsimp only [γ]
        rw [dif_pos hlt, hmod]
        have hfin : (⟨(4 * r + (j + 1) % 4) / 4, hlt⟩ : Fin nL) = ⟨r, hr⟩ := Fin.ext hdiv
        rw [hfin]
      have hγ0 : γ (4 * r + j) = 4 * s + j := by
        have hlt : (4 * r + j) / 4 < nL := by omega
        have hdiv : (4 * r + j) / 4 = r := by omega
        have hmod : (4 * r + j) % 4 = j := by omega
        dsimp only [γ]
        rw [dif_pos hlt, hmod]
        have hfin : (⟨(4 * r + j) / 4, hlt⟩ : Fin nL) = ⟨r, hr⟩ := Fin.ext hdiv
        rw [hfin]
      rw [hCC_getD _ (by omega), hCC_getD _ (by omega), hγ1, hγ0]
      exact hCB1 s hs j hj
    · intro r hrP j hj
      have hr : r < nL := by rw [← hPLen]; exact hrP
      let s := (π_cr ⟨r, hr⟩).val
      have hs : s < nL := (π_cr ⟨r, hr⟩).isLt
      have hp : 4 * r + j < 4 * nL := by omega
      obtain ⟨hsig, hsig_lt⟩ := hSigmaConjAll (4 * r + j) hp
      have hinv_lt : γ_inv (sigmaArcFlat L.crossings (γ (4 * r + j))) < 4 * nL :=
        hγinv_lt _ hsig_lt
      have hγ0 : γ (4 * r + j) = 4 * s + j := by
        have hlt : (4 * r + j) / 4 < nL := by omega
        have hdiv : (4 * r + j) / 4 = r := by omega
        have hmod : (4 * r + j) % 4 = j := by omega
        dsimp only [γ]
        rw [dif_pos hlt, hmod]
        have hfin : (⟨(4 * r + j) / 4, hlt⟩ : Fin nL) = ⟨r, hr⟩ := Fin.ext hdiv
        rw [hfin]
      have hj3 : (j + 3) % 4 < 4 := by omega
      have hγ3 : γ (4 * r + (j + 3) % 4) = 4 * s + (j + 3) % 4 := by
        have hlt : (4 * r + (j + 3) % 4) / 4 < nL := by omega
        have hdiv : (4 * r + (j + 3) % 4) / 4 = r := by omega
        have hmod : (4 * r + (j + 3) % 4) % 4 = (j + 3) % 4 := by omega
        dsimp only [γ]
        rw [dif_pos hlt, hmod]
        have hfin : (⟨(4 * r + (j + 3) % 4) / 4, hlt⟩ : Fin nL) = ⟨r, hr⟩ := Fin.ext hdiv
        rw [hfin]
      rw [hsig, hCC_getD _ hinv_lt, hγ_right, hγ0, hCB2 s hs j hj,
          hCC_getD _ (by omega), hγ3]
    · intro p hpP
      have hp : p < 4 * nL := by rw [← hPLen]; exact hpP
      obtain ⟨hsig, hsig_lt⟩ := hSigmaConjAll p hp
      have hinv_lt : γ_inv (sigmaArcFlat L.crossings (γ p)) < 4 * nL := hγinv_lt _ hsig_lt
      rw [hsig, hPSC_getD _ hinv_lt, hγ_right, hSurfArc (γ p) (hγ_lt p hp), hPSC_getD p hp]
    · intro r hrP j hj
      have hr : r < nL := by rw [← hPLen]; exact hrP
      let s := (π_cr ⟨r, hr⟩).val
      have hs : s < nL := (π_cr ⟨r, hr⟩).isLt
      have hj2 : (j + 2) % 4 < 4 := by omega
      have hγ2 : γ (4 * r + (j + 2) % 4) = 4 * s + (j + 2) % 4 := by
        have hlt : (4 * r + (j + 2) % 4) / 4 < nL := by omega
        have hdiv : (4 * r + (j + 2) % 4) / 4 = r := by omega
        have hmod : (4 * r + (j + 2) % 4) % 4 = (j + 2) % 4 := by omega
        dsimp only [γ]
        rw [dif_pos hlt, hmod]
        have hfin : (⟨(4 * r + (j + 2) % 4) / 4, hlt⟩ : Fin nL) = ⟨r, hr⟩ := Fin.ext hdiv
        rw [hfin]
      have hγ0 : γ (4 * r + j) = 4 * s + j := by
        have hlt : (4 * r + j) / 4 < nL := by omega
        have hdiv : (4 * r + j) / 4 = r := by omega
        have hmod : (4 * r + j) % 4 = j := by omega
        dsimp only [γ]
        rw [dif_pos hlt, hmod]
        have hfin : (⟨(4 * r + j) / 4, hlt⟩ : Fin nL) = ⟨r, hr⟩ := Fin.ext hdiv
        rw [hfin]
      rw [hPSC_getD _ (by omega), hPSC_getD _ (by omega), hγ2, hγ0]
      exact hSurfOpp s hs j hj
    · intro α hα
      dsimp only [P, permuteCrossingsLink] at hα
      rw [List.mem_map] at hα
      rcases hα with ⟨p, hp_mem, rfl⟩
      have hp : p < 4 * nL := List.mem_range.mp hp_mem
      have hr : p / 4 < nL := by omega
      rw [dif_pos hr]
      have hq : 4 * (π_cr ⟨p / 4, hr⟩).val + p % 4 < L.portSurfComp.length := by
        have := (π_cr ⟨p / 4, hr⟩).isLt
        omega
      rw [getD_eq_getElem_of_lt L.portSurfComp _ 0 hq]
      exact hPSCBnd _ (List.getElem_mem hq)
    · intro α hα
      have hmem := hSurfSurj α hα
      rw [List.mem_append] at hmem ⊢
      rcases hmem with hInPort | hInFree
      · left
        obtain ⟨q, hq_lt, rfl⟩ := List.mem_iff_getElem.mp hInPort
        have hq4 : q < 4 * nL := by omega
        let p := γ_inv q
        have hp4 : p < 4 * nL := hγinv_lt q hq4
        have hp_len : p < P.portSurfComp.length := by
          simp [P, permuteCrossingsLink, nL, hp4]
        have hval : P.portSurfComp[p]'hp_len = L.portSurfComp[q]'hq_lt := by
          rw [← getD_eq_getElem_of_lt P.portSurfComp p 0 hp_len,
              hPSC_getD p hp4, hγ_right q,
              getD_eq_getElem_of_lt L.portSurfComp q 0 hq_lt]
        rw [← hval]
        exact List.getElem_mem hp_len
      · exact Or.inr hInFree

  have fwd_perm_equiv : ∀ (L : CheckerboardLink)
      (π_cr : Equiv.Perm (Fin L.crossings.length)),
      IsValidCheckerboardLink L →
      DiagramPermEquiv L (permuteCrossingsLink L π_cr) := by
    intro L π_cr hL
    rcases hL with ⟨_, hCC, hFRC, hPSC, hFSC, _⟩
    let nL := L.crossings.length
    let P := permuteCrossingsLink L π_cr
    refine ⟨by simp [P, permuteCrossingsLink, nL], rfl, rfl,
      hCC, by simp [P, permuteCrossingsLink, nL],
      hPSC, by simp [P, permuteCrossingsLink, nL],
      hFRC, hFRC, hFSC, hFSC,
      π_cr, id, Equiv.refl (Fin L.numFree),
      Set.bijOn_id _, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · intro r j hj
      have hp : 4 * r.val + j < 4 * nL := by omega
      have hdiv : (4 * r.val + j) / 4 = r.val := by omega
      have hmod : (4 * r.val + j) % 4 = j := by omega
      dsimp only [P, permuteCrossingsLink]
      rw [getD_map_range (4 * nL) _ (4 * r.val + j) false hp]
      have hr' : (4 * r.val + j) / 4 < nL := by omega
      rw [dif_pos hr']
      have hfin : (⟨(4 * r.val + j) / 4, hr'⟩ : Fin nL) = r := Fin.ext hdiv
      rw [hfin, hmod]
    · intro r j hj
      have hp : 4 * r.val + j < 4 * nL := by omega
      have hdiv : (4 * r.val + j) / 4 = r.val := by omega
      have hmod : (4 * r.val + j) % 4 = j := by omega
      dsimp only [P, permuteCrossingsLink]
      rw [getD_map_range (4 * nL) _ (4 * r.val + j) 0 hp]
      have hr' : (4 * r.val + j) / 4 < nL := by omega
      rw [dif_pos hr']
      have hfin : (⟨(4 * r.val + j) / 4, hr'⟩ : Fin nL) = r := Fin.ext hdiv
      rw [hfin, hmod]
    · apply List.ext_getElem
      · simp [P, permuteCrossingsLink, hFRC]
      · intro u hu₁ hu₂
        simp only [List.getElem_ofFn, Equiv.refl_apply]
        exact (getD_eq_getElem_of_lt L.freeRightColor u false hu₁).symm
    · apply List.ext_getElem
      · simp [P, permuteCrossingsLink, hFSC]
      · intro u hu₁ hu₂
        simp only [List.getElem_ofFn, Equiv.refl_apply]
        exact (getD_eq_getElem_of_lt L.freeSurfComp u 0 hu₁).symm

  have permute_valid_and_symm : ∀ (L : CheckerboardLink)
      (π_cr : Equiv.Perm (Fin L.crossings.length)),
      IsValidCheckerboardLink L →
      IsValidCheckerboardLink (permuteCrossingsLink L π_cr) ∧
      DiagramPermEquiv L (permuteCrossingsLink L π_cr) ∧
      DiagramPermEquiv (permuteCrossingsLink L π_cr) L := by
    intro L π_cr hL
    let nL := L.crossings.length
    let P := permuteCrossingsLink L π_cr
    have hValP : IsValidCheckerboardLink P := hPermValid L π_cr hL
    have hFwd : DiagramPermEquiv L P := fwd_perm_equiv L π_cr hL
    have hPLen : P.crossings.length = nL := by simp [P, permuteCrossingsLink, nL]
    let eP : Fin P.crossings.length ≃ Fin nL := finCongr hPLen
    let π_inv : Equiv.Perm (Fin P.crossings.length) := eP.trans (π_cr.symm.trans eP.symm)
    have hInv : permuteCrossingsLink P π_inv = L := by
      rcases hL with ⟨_, hCC, _, hPSC, _⟩
      apply cb_ext
      · apply List.ext_getElem
        · simp [permuteCrossingsLink, hPLen, nL]
        · intro m hm₁ hm₂
          simp only [permuteCrossingsLink, List.getElem_ofFn, P]
          have h_idx : (π_inv ⟨m, by omega⟩).val = (π_cr.symm ⟨m, hm₂⟩).val := by
            simp [π_inv, eP]
          have h_ap : π_cr ⟨(π_inv ⟨m, by omega⟩).val, by omega⟩ = ⟨m, hm₂⟩ := by
            have hfin : (⟨(π_inv ⟨m, by omega⟩).val, by omega⟩ : Fin nL) = π_cr.symm ⟨m, hm₂⟩ :=
              Fin.ext h_idx
            rw [hfin]
            exact π_cr.apply_symm_apply ⟨m, hm₂⟩
          congr 1
          exact congrArg Fin.val h_ap
      · rfl
      · apply List.ext_getElem
        · simp [permuteCrossingsLink, hPLen, hCC, nL]
        · intro p hp₁ hp₂
          have hp4 : p < 4 * nL := by omega
          have hr_nL : p / 4 < nL := by omega
          have hr_P : p / 4 < P.crossings.length := by omega
          dsimp only [permuteCrossingsLink] at hp₁ ⊢
          rw [List.getElem_map, List.getElem_range, dif_pos hr_P]
          let r0 : Fin nL := ⟨p / 4, hr_nL⟩
          have h_inv_val : (π_inv ⟨p / 4, hr_P⟩).val = (π_cr.symm r0).val := by
            simp [π_inv, eP, r0]
          rw [h_inv_val]
          let s := (π_cr.symm r0).val
          have hs : s < nL := (π_cr.symm r0).isLt
          have hq : 4 * s + p % 4 < 4 * nL := by omega
          dsimp only [P, permuteCrossingsLink]
          rw [getD_map_range (4 * nL) _ (4 * s + p % 4) false hq]
          have hq_div : (4 * s + p % 4) / 4 < nL := by omega
          rw [dif_pos hq_div]
          have hfin : (⟨(4 * s + p % 4) / 4, hq_div⟩ : Fin nL) = π_cr.symm r0 := by
            apply Fin.ext
            change (4 * s + p % 4) / 4 = s
            omega
          have hmod : (4 * s + p % 4) % 4 = p % 4 := by omega
          rw [hfin, π_cr.apply_symm_apply r0, hmod]
          have hp_re : 4 * r0.val + p % 4 = p := by
            change 4 * (p / 4) + p % 4 = p
            omega
          rw [hp_re, getD_eq_getElem_of_lt L.cornerColor p false hp₂]
      · rfl
      · rfl
      · apply List.ext_getElem
        · simp [permuteCrossingsLink, hPLen, hPSC, nL]
        · intro p hp₁ hp₂
          have hp4 : p < 4 * nL := by omega
          have hr_nL : p / 4 < nL := by omega
          have hr_P : p / 4 < P.crossings.length := by omega
          dsimp only [permuteCrossingsLink] at hp₁ ⊢
          rw [List.getElem_map, List.getElem_range, dif_pos hr_P]
          let r0 : Fin nL := ⟨p / 4, hr_nL⟩
          have h_inv_val : (π_inv ⟨p / 4, hr_P⟩).val = (π_cr.symm r0).val := by
            simp [π_inv, eP, r0]
          rw [h_inv_val]
          let s := (π_cr.symm r0).val
          have hs : s < nL := (π_cr.symm r0).isLt
          have hq : 4 * s + p % 4 < 4 * nL := by omega
          dsimp only [P, permuteCrossingsLink]
          rw [getD_map_range (4 * nL) _ (4 * s + p % 4) 0 hq]
          have hq_div : (4 * s + p % 4) / 4 < nL := by omega
          rw [dif_pos hq_div]
          have hfin : (⟨(4 * s + p % 4) / 4, hq_div⟩ : Fin nL) = π_cr.symm r0 := by
            apply Fin.ext
            change (4 * s + p % 4) / 4 = s
            omega
          have hmod : (4 * s + p % 4) % 4 = p % 4 := by omega
          rw [hfin, π_cr.apply_symm_apply r0, hmod]
          have hp_re : 4 * r0.val + p % 4 = p := by
            change 4 * (p / 4) + p % 4 = p
            omega
          rw [hp_re, getD_eq_getElem_of_lt L.portSurfComp p 0 hp₂]
      · rfl
    have hBwd : DiagramPermEquiv P L := by
      have h := fwd_perm_equiv P π_inv hValP
      rwa [hInv] at h
    exact ⟨hValP, hFwd, hBwd⟩

  
  let crs := rawPolyCrossings polys
  let n := crs.length
  rcases hCat with ⟨hCrsNd, _, _, _, hPairwiseCrs⟩
  have hPermCan : can.Perm crs := (List.perm_ext_iff_of_nodup hNodup hCrsNd).mpr hMem
  have hLen : can.length = n := hPermCan.length_eq

  have hExIdx : ∀ r : Fin n, ∃ i : Fin n, crs[i.val]'i.isLt = can[r.val]'(by omega) := by
    intro r
    have h_in_can : can[r.val]'(by omega) ∈ can := List.getElem_mem (by omega)
    have h_in_crs : can[r.val]'(by omega) ∈ crs := (hMem _).mp h_in_can
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp h_in_crs
    exact ⟨⟨idx, hidx⟩, heq⟩

  let fIdx : Fin n → Fin n := fun r => Classical.choose (hExIdx r)
  have hfIdx_eq : ∀ r : Fin n, crs[(fIdx r).val]'(fIdx r).isLt = can[r.val]'(by omega) :=
    fun r => Classical.choose_spec (hExIdx r)

  have hfIdx_inj : Function.Injective fIdx := by
    intro r₁ r₂ hfeq
    have hc1 := hfIdx_eq r₁
    have hc2 := hfIdx_eq r₂
    have heq_crs : crs[(fIdx r₁).val]'(fIdx r₁).isLt = crs[(fIdx r₂).val]'(fIdx r₂).isLt := by
      simp only [hfeq]
    have heq_can : can[r₁.val]'(by omega) = can[r₂.val]'(by omega) :=
      hc1.symm.trans (heq_crs.trans hc2)
    have hval : r₁.val = r₂.val := (hNodup.getElem_inj_iff).mp heq_can
    exact Fin.ext hval

  let σ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective fIdx (Finite.injective_iff_bijective.mp hfIdx_inj)
  have hCrEq : ∀ r : Fin n, crs[(σ₀ r).val]'(σ₀ r).isLt = can[r.val]'(by omega) := by
    intro r
    have h_ap : σ₀ r = fIdx r := Equiv.ofBijective_apply _ _ r
    simpa only [h_ap] using hfIdx_eq r

  
  have hEvBnd : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
      ev ∈ compCrossingEvents crs c → ev.2.1 < n ∧ ev.2.2.1 < 4 ∧ ev.2.2.2 < 4 := by
    intro c ev hev
    unfold compCrossingEvents at hev
    rw [List.mem_mergeSort, List.mem_flatMap] at hev
    rcases hev with ⟨r, hr_mem, hev_r⟩
    have hr : r < crs.length := List.mem_range.mp hr_mem
    rw [List.getElem?_eq_getElem hr, List.mem_append] at hev_r
    rcases hev_r with hU | hO
    · split_ifs at hU
      · simp only [List.mem_singleton] at hU
        subst hU
        dsimp only
        exact ⟨hr, by omega, by omega⟩
      · simp at hU
    · split_ifs at hO with hcO hPos
      · simp only [List.mem_singleton] at hO
        subst hO
        dsimp only
        exact ⟨hr, by omega, by omega⟩
      · simp only [List.mem_singleton] at hO
        subst hO
        dsimp only
        exact ⟨hr, by omega, by omega⟩
      · simp at hO

  
  have hPolyLe_iff : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true ↔
        a.1 < b.1 ∨
        (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨
        (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 ≤ b.2.2.1) := by
    intro a b
    unfold polyEventLe
    by_cases h1 : a.1 ≠ b.1
    · rw [if_pos (by simp [h1]), decide_eq_true_eq]
      constructor
      · intro hle
        exact Or.inl (lt_of_le_of_ne hle h1)
      · rintro (hlt | ⟨heq, _⟩ | ⟨heq, _⟩)
        · exact le_of_lt hlt
        · exact False.elim (h1 heq)
        · exact False.elim (h1 heq)
    · have h1' : a.1 = b.1 := not_ne_iff.mp h1
      rw [if_neg (by simp [h1'])]
      by_cases h2 : a.2.1 ≠ b.2.1
      · have h2b : (a.2.1 != b.2.1) = true := bne_iff_ne.mpr h2
        simp only [h2b, ↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hle
          exact Or.inr (Or.inl ⟨h1', Nat.lt_of_le_of_ne hle h2⟩)
        · rintro (hlt | ⟨_, hlt⟩ | ⟨_, heq, _⟩)
          · linarith
          · omega
          · omega
      · have h2' : a.2.1 = b.2.1 := not_ne_iff.mp h2
        have h2b : (a.2.1 != b.2.1) = false := by simp [h2']
        simp only [h2b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hle
          exact Or.inr (Or.inr ⟨h1', h2', hle⟩)
        · rintro (hlt | ⟨_, hlt⟩ | ⟨_, _, hle⟩)
          · linarith
          · omega
          · exact hle

  have hPolyLe_trans : ∀ a b d : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true → polyEventLe b d = true → polyEventLe a d = true := by
    intro a b d hab hbd
    rw [hPolyLe_iff] at hab hbd ⊢
    rcases hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases hbd with g1 | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
    · exact Or.inl (lt_trans h1 g1)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨h1.trans g1, by omega⟩)
    · exact Or.inr (Or.inl ⟨h1.trans g1, by omega⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨h1.trans g1, by omega⟩)
    · exact Or.inr (Or.inr ⟨h1.trans g1, h2.trans g2, by omega⟩)

  have hPolyLe_total : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      (polyEventLe a b || polyEventLe b a) = true := by
    intro a b
    rw [Bool.or_eq_true, hPolyLe_iff, hPolyLe_iff]
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
      · rcases le_total a.2.2.1 b.2.2.1 with h3 | h3
        · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm, h3⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inl h1)

  have hPolyLe_fst : ∀ a b : ℝ × ℕ × ℕ × ℕ, polyEventLe a b = true → a.1 ≤ b.1 := by
    intro a b h
    rw [hPolyLe_iff] at h
    rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

  
  let reindexEv : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun ev =>
    (ev.1, if h : ev.2.1 < n then (σ₀.symm ⟨ev.2.1, h⟩).val else ev.2.1, ev.2.2.1, ev.2.2.2)

  have hRangeFin : ∀ m : ℕ, List.range m = (List.finRange m).map Fin.val := by
    intro m
    apply List.ext_getElem (by simp)
    intro i _ _
    simp

  have hEvEq : ∀ c < polys.length,
      compCrossingEvents can c = (compCrossingEvents crs c).map reindexEv := by
    intro c hc
    let emit : List RawPolyCrossing → ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun xs r =>
      match xs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else [])
    have hEmitEq : ∀ r : Fin n, (emit crs (σ₀ r).val).map reindexEv = emit can r.val := by
      intro r
      have hr_crs : (σ₀ r).val < crs.length := (σ₀ r).isLt
      have hr_can : r.val < can.length := by omega
      dsimp only [emit]
      rw [List.getElem?_eq_getElem hr_crs, List.getElem?_eq_getElem hr_can, hCrEq r]
      have h_symm : reindexEv (((can[r.val]'hr_can).kU : ℝ) + (can[r.val]'hr_can).sU,
          (σ₀ r).val, 0, 2) =
          (((can[r.val]'hr_can).kU : ℝ) + (can[r.val]'hr_can).sU, r.val, 0, 2) := by
        dsimp only [reindexEv]
        rw [dif_pos hr_crs]
        have hfin : (⟨(σ₀ r).val, hr_crs⟩ : Fin n) = σ₀ r := Fin.eta (σ₀ r) hr_crs
        rw [hfin, σ₀.symm_apply_apply r]
      have h_symmO : ∀ j₁ j₂ : ℕ,
          reindexEv (((can[r.val]'hr_can).kO : ℝ) + (can[r.val]'hr_can).sO,
            (σ₀ r).val, j₁, j₂) =
            (((can[r.val]'hr_can).kO : ℝ) + (can[r.val]'hr_can).sO, r.val, j₁, j₂) := by
        intro j₁ j₂
        dsimp only [reindexEv]
        rw [dif_pos hr_crs]
        have hfin : (⟨(σ₀ r).val, hr_crs⟩ : Fin n) = σ₀ r := Fin.eta (σ₀ r) hr_crs
        rw [hfin, σ₀.symm_apply_apply r]
      rw [List.map_append]
      congr 1
      · split_ifs <;> simp [h_symm]
      · split_ifs <;> simp [h_symmO]

    have hRawCan : (List.range can.length).flatMap (emit can) =
        (List.finRange n).flatMap (fun r : Fin n => (emit crs (σ₀ r).val).map reindexEv) := by
      rw [hLen, hRangeFin n, List.flatMap_map]
      exact flatMap_congr_mem (List.finRange n) _ _ (fun r _ => (hEmitEq r).symm)

    have hRawCrsMap : ((List.range crs.length).flatMap (emit crs)).map reindexEv =
        (List.finRange n).flatMap (fun j : Fin n => (emit crs j.val).map reindexEv) := by
      change ((List.range n).flatMap (emit crs)).map reindexEv = _
      rw [hRangeFin n, List.flatMap_map, List.map_flatMap]

    have hRawPerm : ((List.range can.length).flatMap (emit can)).Perm
        (((List.range crs.length).flatMap (emit crs)).map reindexEv) := by
      rw [hRawCan, hRawCrsMap]
      have hp := perm_flatMap (fun j : Fin n => (emit crs j.val).map reindexEv)
        (Equiv.Perm.map_finRange_perm σ₀)
      simpa only [List.flatMap_map] using hp

    have hEvPerm : (compCrossingEvents can c).Perm ((compCrossingEvents crs c).map reindexEv) := by
      have hm1 : (compCrossingEvents can c).Perm ((List.range can.length).flatMap (emit can)) :=
        List.mergeSort_perm _ polyEventLe
      have hm2 : ((compCrossingEvents crs c).map reindexEv).Perm
          (((List.range crs.length).flatMap (emit crs)).map reindexEv) :=
        (List.mergeSort_perm _ polyEventLe).map reindexEv
      exact hm1.trans (hRawPerm.trans hm2.symm)

    have hPwMap : List.Pairwise (fun a b => a.1 < b.1)
        ((compCrossingEvents crs c).map reindexEv) := by
      rw [List.pairwise_map]
      exact hPairwiseCrs c hc

    have hNdMapFst : (((compCrossingEvents crs c).map reindexEv).map Prod.fst).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hPwMap.imp (fun h => ne_of_lt h)

    have hNdCanFst : ((compCrossingEvents can c).map Prod.fst).Nodup :=
      (hEvPerm.map Prod.fst).nodup_iff.mpr hNdMapFst

    have hPwCanNe : List.Pairwise (fun a b => a.1 ≠ b.1) (compCrossingEvents can c) := by
      rw [← List.pairwise_map]
      exact hNdCanFst

    have hPwCanLe : List.Pairwise (fun a b => a.1 ≤ b.1) (compCrossingEvents can c) := by
      have hpw := List.pairwise_mergeSort hPolyLe_trans hPolyLe_total
        ((List.range can.length).flatMap (emit can))
      exact hpw.imp (fun h => hPolyLe_fst _ _ h)

    have hPwCan : List.Pairwise (fun a b => a.1 < b.1) (compCrossingEvents can c) :=
      (hPwCanLe.and hPwCanNe).imp (fun h => lt_of_le_of_ne h.1 h.2)

    exact List.Perm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 => False.elim (lt_asymm h1 h2))
      hPwCan hPwMap hEvPerm

  
  let β : ℕ → ℕ := fun p =>
    if h : p / 4 < n then 4 * (σ₀ ⟨p / 4, h⟩).val + p % 4 else p
  let β_inv : ℕ → ℕ := fun p =>
    if h : p / 4 < n then 4 * (σ₀.symm ⟨p / 4, h⟩).val + p % 4 else p

  have hβ_right : ∀ p : ℕ, β (β_inv p) = p := by
    intro p
    by_cases hp : p / 4 < n
    · have hbinv : β_inv p = 4 * (σ₀.symm ⟨p / 4, hp⟩).val + p % 4 := dif_pos hp
      rw [hbinv]
      let s := (σ₀.symm ⟨p / 4, hp⟩).val
      have hs : s < n := (σ₀.symm ⟨p / 4, hp⟩).isLt
      have hdiv : (4 * s + p % 4) / 4 = s := by omega
      have hmod : (4 * s + p % 4) % 4 = p % 4 := by omega
      have hlt : (4 * s + p % 4) / 4 < n := by omega
      dsimp only [β]
      rw [dif_pos hlt]
      have hfin : (⟨(4 * s + p % 4) / 4, hlt⟩ : Fin n) = σ₀.symm ⟨p / 4, hp⟩ :=
        Fin.ext hdiv
      rw [hfin, σ₀.apply_symm_apply, hmod]
      change 4 * (p / 4) + p % 4 = p
      omega
    · have hbinv : β_inv p = p := dif_neg hp
      rw [hbinv]
      exact dif_neg hp

  have hβ_left : ∀ p : ℕ, β_inv (β p) = p := by
    intro p
    by_cases hp : p / 4 < n
    · have hb : β p = 4 * (σ₀ ⟨p / 4, hp⟩).val + p % 4 := dif_pos hp
      rw [hb]
      let s := (σ₀ ⟨p / 4, hp⟩).val
      have hs : s < n := (σ₀ ⟨p / 4, hp⟩).isLt
      have hdiv : (4 * s + p % 4) / 4 = s := by omega
      have hmod : (4 * s + p % 4) % 4 = p % 4 := by omega
      have hlt : (4 * s + p % 4) / 4 < n := by omega
      dsimp only [β_inv]
      rw [dif_pos hlt]
      have hfin : (⟨(4 * s + p % 4) / 4, hlt⟩ : Fin n) = σ₀ ⟨p / 4, hp⟩ :=
        Fin.ext hdiv
      rw [hfin, σ₀.symm_apply_apply, hmod]
      change 4 * (p / 4) + p % 4 = p
      omega
    · have hb : β p = p := dif_neg hp
      rw [hb]
      exact dif_neg hp

  have hβ_beq : ∀ a p : ℕ, (β_inv a == p) = (a == β p) := by
    intro a p
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      rw [← h, hβ_right]
    · intro h
      rw [h, hβ_left]

  let dirArcsOf : List RawPolyCrossing → List (ℕ × ℕ × ℕ) := fun xs =>
    (List.range polys.length).flatMap (fun c =>
      let evs := compCrossingEvents xs c
      if evs.isEmpty then []
      else
        (List.range evs.length).map (fun idx =>
          let evOut := evs.getD idx (0, 0, 0, 0)
          let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)))

  let mapArc : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) := fun e => (β_inv e.1, β_inv e.2.1, e.2.2)

  have hDirArcsEq : dirArcsOf can = (dirArcsOf crs).map mapArc := by
    dsimp only [dirArcsOf]
    rw [List.map_flatMap]
    apply flatMap_congr_mem (List.range polys.length)
    intro c hc_mem
    have hc : c < polys.length := List.mem_range.mp hc_mem
    let evs := compCrossingEvents crs c
    rw [hEvEq c hc]
    change (if (evs.map reindexEv).isEmpty then []
      else (List.range (evs.map reindexEv).length).map (fun idx =>
        let evOut := (evs.map reindexEv).getD idx (0, 0, 0, 0)
        let evIn := (evs.map reindexEv).getD ((idx + 1) % (evs.map reindexEv).length) (0, 0, 0, 0)
        (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))) =
      (if evs.isEmpty then []
       else (List.range evs.length).map (fun idx =>
        let evOut := evs.getD idx (0, 0, 0, 0)
        let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
        (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))).map mapArc
    have hEmp : (evs.map reindexEv).isEmpty = evs.isEmpty := List.isEmpty_map
    rw [hEmp]
    cases hIsEmp : evs.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.map_map]
      have hPosLen : 0 < evs.length := by
        cases h_e : evs with
        | nil => simp [h_e] at hIsEmp
        | cons _ _ => simp
      apply List.map_congr_left
      intro idx hidx_mem
      have hidx : idx < evs.length := List.mem_range.mp hidx_mem
      have hidx' : (idx + 1) % evs.length < evs.length := Nat.mod_lt _ hPosLen
      dsimp only [Function.comp, mapArc]
      rw [getD_eq_getElem_of_lt (evs.map reindexEv) idx _ (by simp [hidx]),
          getD_eq_getElem_of_lt (evs.map reindexEv) ((idx + 1) % evs.length) _ (by simp [hidx']),
          getD_eq_getElem_of_lt evs idx _ hidx,
          getD_eq_getElem_of_lt evs ((idx + 1) % evs.length) _ hidx',
          List.getElem_map, List.getElem_map]
      let evOut := evs[idx]'hidx
      let evIn := evs[(idx + 1) % evs.length]'hidx'
      obtain ⟨hOut1, _, hOut3⟩ := hEvBnd c evOut (List.getElem_mem hidx)
      obtain ⟨hIn1, hIn2, _⟩ := hEvBnd c evIn (List.getElem_mem hidx')
      have hPortOut : β_inv (4 * evOut.2.1 + evOut.2.2.2) =
          4 * (reindexEv evOut).2.1 + (reindexEv evOut).2.2.2 := by
        have hlt : (4 * evOut.2.1 + evOut.2.2.2) / 4 < n := by omega
        have hdiv : (4 * evOut.2.1 + evOut.2.2.2) / 4 = evOut.2.1 := by omega
        have hmod : (4 * evOut.2.1 + evOut.2.2.2) % 4 = evOut.2.2.2 := by omega
        dsimp only [β_inv, reindexEv]
        rw [dif_pos hlt, dif_pos hOut1, hmod]
        have hfin : (⟨(4 * evOut.2.1 + evOut.2.2.2) / 4, hlt⟩ : Fin n) = ⟨evOut.2.1, hOut1⟩ :=
          Fin.ext hdiv
        rw [hfin]
      have hPortIn : β_inv (4 * evIn.2.1 + evIn.2.2.1) =
          4 * (reindexEv evIn).2.1 + (reindexEv evIn).2.2.1 := by
        have hlt : (4 * evIn.2.1 + evIn.2.2.1) / 4 < n := by omega
        have hdiv : (4 * evIn.2.1 + evIn.2.2.1) / 4 = evIn.2.1 := by omega
        have hmod : (4 * evIn.2.1 + evIn.2.2.1) % 4 = evIn.2.2.1 := by omega
        dsimp only [β_inv, reindexEv]
        rw [dif_pos hlt, dif_pos hIn1, hmod]
        have hfin : (⟨(4 * evIn.2.1 + evIn.2.2.1) / 4, hlt⟩ : Fin n) = ⟨evIn.2.1, hIn1⟩ :=
          Fin.ext hdiv
        rw [hfin]
      rw [hPortOut, hPortIn]
    · simp

  let portArcOf : List RawPolyCrossing → ℕ → ℕ := fun xs p =>
    let A := dirArcsOf xs
    match (List.range A.length).find? (fun k =>
      let e := A.getD k (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)) with
    | some k => k + 1
    | none => 0

  let portSurfOf : List RawPolyCrossing → ℕ → ℕ := fun xs p =>
    let A := dirArcsOf xs
    match A.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
    | some e => e.2.2
    | none => 0

  have hPortArcEq : ∀ p : ℕ, portArcOf can p = portArcOf crs (β p) := by
    intro p
    dsimp only [portArcOf]
    have hLenA : (dirArcsOf can).length = (dirArcsOf crs).length := by
      simp [hDirArcsEq]
    have hFind : (List.range (dirArcsOf can).length).find? (fun k =>
          let e := (dirArcsOf can).getD k (0, 0, 0)
          (e.1 == p) || (e.2.1 == p)) =
        (List.range (dirArcsOf crs).length).find? (fun k =>
          let e := (dirArcsOf crs).getD k (0, 0, 0)
          (e.1 == β p) || (e.2.1 == β p)) := by
      rw [hLenA]
      apply find_congr_mem
      intro k hk_mem
      have hk : k < (dirArcsOf crs).length := List.mem_range.mp hk_mem
      rw [hDirArcsEq,
          getD_eq_getElem_of_lt _ k _ (by simp [hk]),
          getD_eq_getElem_of_lt _ k _ hk,
          List.getElem_map]
      dsimp only [mapArc]
      rw [hβ_beq, hβ_beq]
    rw [hFind]

  have hFindMapArc : ∀ (xs : List (ℕ × ℕ × ℕ)) (p : ℕ),
      (xs.map mapArc).find? (fun e' => (e'.1 == p) || (e'.2.1 == p)) =
        (xs.find? (fun e => (e.1 == β p) || (e.2.1 == β p))).map mapArc := by
    intro xs p
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.find?_cons, mapArc, hβ_beq]
        cases ((hd.1 == β p) || (hd.2.1 == β p))
        · exact ih
        · rfl

  have hPortSurfEq : ∀ p : ℕ, portSurfOf can p = portSurfOf crs (β p) := by
    intro p
    dsimp only [portSurfOf]
    rw [hDirArcsEq, hFindMapArc]
    cases (dirArcsOf crs).find? (fun e => (e.1 == β p) || (e.2.1 == β p)) with
    | none => rfl
    | some e => rfl

  
  have hCCB_len : ∀ cr : RawPolyCrossing, (CrossingCornerBlock polys cr).length = 4 := by
    intro cr
    simp [CrossingCornerBlock]

  have hFlatCC_len : ∀ xs : List RawPolyCrossing,
      (xs.flatMap (CrossingCornerBlock polys)).length = 4 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons hd tl ih =>
        rw [List.flatMap_cons, List.length_append, hCCB_len, ih, List.length_cons]
        omega

  have hFlatCC_get : ∀ (xs : List RawPolyCrossing) (r j : ℕ) (hr : r < xs.length) (hj : j < 4),
      (xs.flatMap (CrossingCornerBlock polys))[4 * r + j]'(by rw [hFlatCC_len]; omega) =
        (CrossingCornerBlock polys (xs[r]'hr))[j]'(by rw [hCCB_len]; exact hj) := by
    intro xs
    induction xs with
    | nil =>
        intro r j hr _
        simp at hr
    | cons hd tl ih =>
        intro r j hr hj
        simp only [List.flatMap_cons]
        rcases r with _ | r'
        · have hlt : 4 * 0 + j < (CrossingCornerBlock polys hd).length := by
            rw [hCCB_len]; omega
          rw [List.getElem_append_left hlt]
          simp
        · have hle : (CrossingCornerBlock polys hd).length ≤ 4 * (r' + 1) + j := by
            rw [hCCB_len]; omega
          rw [List.getElem_append_right hle]
          have hsub : 4 * (r' + 1) + j - (CrossingCornerBlock polys hd).length = 4 * r' + j := by
            rw [hCCB_len]; omega
          have hr' : r' < tl.length := by simp at hr; omega
          simpa only [hsub, List.getElem_cons_succ] using ih r' j hr' hj

  
  let M := extractCheckerboardLink polys scs q
  let L' := extractFromCanCrossings polys scs q can
  have hM_def : M = extractFromCanCrossings polys scs q crs := rfl
  have hM_len : M.crossings.length = n := by
    simp [hM_def, extractFromCanCrossings, n]
  let eM : Fin M.crossings.length ≃ Fin n := finCongr hM_len
  let σ : Equiv.Perm (Fin M.crossings.length) := eM.trans (σ₀.trans eM.symm)

  have hFreeCompsEq :
      (List.range polys.length).filter (fun c => (compCrossingEvents can c).isEmpty) =
      (List.range polys.length).filter (fun c => (compCrossingEvents crs c).isEmpty) := by
    apply List.filter_congr
    intro c hc_mem
    rw [hEvEq c (List.mem_range.mp hc_mem)]
    exact List.isEmpty_map

  have hL'_eq_perm : L' = permuteCrossingsLink M σ := by
    apply cb_ext
    · 
      apply List.ext_getElem
      · simp [L', extractFromCanCrossings, permuteCrossingsLink, hLen, hM_len]
      · intro r hr₁ hr₂
        have hr : r < n := by simp [L', extractFromCanCrossings, hLen] at hr₁; exact hr₁
        have hr_can : r < can.length := by omega
        let r0 : Fin n := ⟨r, hr⟩
        let s := (σ₀ r0).val
        have hs : s < crs.length := (σ₀ r0).isLt
        have hs_M : s < M.crossings.length := by omega
        have hσ_val : (σ ⟨r, by omega⟩).val = s := by
          simp [σ, eM, r0, s]
        have h_rhs : (permuteCrossingsLink M σ).crossings[r]'hr₂ = M.crossings[s]'hs_M := by
          simp only [permuteCrossingsLink, List.getElem_ofFn]
          congr 1
        rw [h_rhs]
        have h_lhs_cr : L'.crossings[r]'hr₁ =
            (portArcOf can (4 * r), portArcOf can (4 * r + 1),
             portArcOf can (4 * r + 2), portArcOf can (4 * r + 3), (can[r]'hr_can).isPos) := by
          dsimp only [L', extractFromCanCrossings] at hr₁ ⊢
          rw [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hr_can]
          rfl
        have h_rhs_cr : M.crossings[s]'hs_M =
            (portArcOf crs (4 * s), portArcOf crs (4 * s + 1),
             portArcOf crs (4 * s + 2), portArcOf crs (4 * s + 3), (crs[s]'hs).isPos) := by
          have hs_M' : s < (extractFromCanCrossings polys scs q crs).crossings.length := hs_M
          change (extractFromCanCrossings polys scs q crs).crossings[s]'hs_M' = _
          dsimp only [extractFromCanCrossings] at hs_M' ⊢
          rw [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hs]
          rfl
        rw [h_lhs_cr, h_rhs_cr]
        have hβ4 : ∀ j < 4, β (4 * r + j) = 4 * s + j := by
          intro j hj
          have hlt : (4 * r + j) / 4 < n := by omega
          have hdiv : (4 * r + j) / 4 = r := by omega
          have hmod : (4 * r + j) % 4 = j := by omega
          dsimp only [β]
          rw [dif_pos hlt, hmod]
          have hfin : (⟨(4 * r + j) / 4, hlt⟩ : Fin n) = r0 := Fin.ext hdiv
          rw [hfin]
        have hb0 : β (4 * r) = 4 * s := by simpa using hβ4 0 (by omega)
        have hb1 : β (4 * r + 1) = 4 * s + 1 := hβ4 1 (by omega)
        have hb2 : β (4 * r + 2) = 4 * s + 2 := hβ4 2 (by omega)
        have hb3 : β (4 * r + 3) = 4 * s + 3 := hβ4 3 (by omega)
        rw [hPortArcEq, hPortArcEq, hPortArcEq, hPortArcEq, hb0, hb1, hb2, hb3, ← hCrEq r0]
    · 
      dsimp only [L', permuteCrossingsLink]
      rw [hM_def]
      dsimp only [extractFromCanCrossings]
      exact congrArg List.length hFreeCompsEq
    · 
      apply List.ext_getElem
      · simp [L', extractFromCanCrossings, permuteCrossingsLink, hFlatCC_len, hLen, hM_len]
      · intro p hp₁ hp₂
        have hp4 : p < 4 * n := by
          simp [permuteCrossingsLink, hM_len] at hp₂
          exact hp₂
        let r := p / 4
        let j := p % 4
        have hr : r < n := by omega
        have hj : j < 4 := by omega
        have hr_can : r < can.length := by omega
        have hr_M : r < M.crossings.length := by omega
        have hp_re : 4 * r + j = p := by omega
        let r0 : Fin n := ⟨r, hr⟩
        let s := (σ₀ r0).val
        have hs : s < crs.length := (σ₀ r0).isLt
        have hσ_val : (σ ⟨r, hr_M⟩).val = s := by simp [σ, eM, r0, s]
        have h_lhs : L'.cornerColor[p]'hp₁ =
            (CrossingCornerBlock polys (can[r]'hr_can))[j]'(by rw [hCCB_len]; exact hj) := by
          have hp_cc : p < (can.flatMap (CrossingCornerBlock polys)).length := hp₁
          have h_idx : L'.cornerColor[p]'hp₁ =
              (can.flatMap (CrossingCornerBlock polys))[4 * r + j]'(by rw [hFlatCC_len]; omega) := by
            change (can.flatMap (CrossingCornerBlock polys))[p]'hp_cc = _
            congr 1
            exact hp_re.symm
          rw [h_idx]
          exact hFlatCC_get can r j hr_can hj
        have h_rhs : (permuteCrossingsLink M σ).cornerColor[p]'hp₂ =
            (CrossingCornerBlock polys (crs[s]'hs))[j]'(by rw [hCCB_len]; exact hj) := by
          dsimp only [permuteCrossingsLink] at hp₂ ⊢
          rw [List.getElem_map, List.getElem_range, dif_pos hr_M, hσ_val]
          have hM_cc : M.cornerColor = crs.flatMap (CrossingCornerBlock polys) := rfl
          rw [hM_cc, getD_eq_getElem_of_lt _ (4 * s + j) false (by rw [hFlatCC_len]; omega)]
          exact hFlatCC_get crs s j hs hj
        rw [h_lhs, h_rhs, hCrEq r0]
    · 
      dsimp only [L', permuteCrossingsLink]
      rw [hM_def]
      dsimp only [extractFromCanCrossings]
      exact congrArg (List.map (fun c => FreeEdge0RightGerm polys c)) hFreeCompsEq
    · 
      rfl
    · 
      apply List.ext_getElem
      · simp [L', extractFromCanCrossings, permuteCrossingsLink, hLen, hM_len]
      · intro p hp₁ hp₂
        have hp4 : p < 4 * n := by
          simp [permuteCrossingsLink, hM_len] at hp₂
          exact hp₂
        have hr : p / 4 < n := by omega
        have hr_M : p / 4 < M.crossings.length := by omega
        let r0 : Fin n := ⟨p / 4, hr⟩
        let s := (σ₀ r0).val
        have hs : s < n := (σ₀ r0).isLt
        have hσ_val : (σ ⟨p / 4, hr_M⟩).val = s := by simp [σ, eM, r0, s]
        have hβ_p : β p = 4 * s + p % 4 := dif_pos hr
        have hq : 4 * s + p % 4 < 4 * n := by omega
        have h_lhs : L'.portSurfComp[p]'hp₁ = portSurfOf can p := by
          simp [L', extractFromCanCrossings, portSurfOf, dirArcsOf]
          rfl
        have h_rhs : (permuteCrossingsLink M σ).portSurfComp[p]'hp₂ = portSurfOf crs (β p) := by
          dsimp only [permuteCrossingsLink] at hp₂ ⊢
          rw [List.getElem_map, List.getElem_range, dif_pos hr_M, hσ_val, hβ_p]
          have hM_sc : M.portSurfComp = (List.range (4 * n)).map (portSurfOf crs) := rfl
          rw [hM_sc, getD_map_range (4 * n) (portSurfOf crs) (4 * s + p % 4) 0 hq, ← hβ_p]
        rw [h_lhs, h_rhs, hPortSurfEq p]
    · 
      dsimp only [L', permuteCrossingsLink]
      rw [hM_def]
      dsimp only [extractFromCanCrossings]
      exact congrArg (List.map (fun c => scs.getD c 0)) hFreeCompsEq

  
  have hBuildEq : (L'.crossings, L'.portSurfComp) =
      r3BuildCrossingsAndSurf scs (can.map RawPolyCrossing.isPos)
        ((List.range polys.length).map (fun c => (compCrossingEvents can c).map Prod.snd)) := by
    let allPos := can.map RawPolyCrossing.isPos
    let evTriples := (List.range polys.length).map (fun c => (compCrossingEvents can c).map Prod.snd)
    let buildArcs : List (ℕ × ℕ × ℕ) := (List.range evTriples.length).flatMap (fun c =>
      let evs := evTriples.getD c []
      if evs.isEmpty then []
      else
        (List.range evs.length).map (fun idx =>
          let evOut := evs.getD idx (0, 0, 0)
          let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0)
          (4 * evOut.1 + evOut.2.2, 4 * evIn.1 + evIn.2.1, scs.getD c 0)))
    have hBuildArcs : buildArcs = dirArcsOf can := by
      have hEvTriLen : evTriples.length = polys.length := by simp [evTriples]
      dsimp only [buildArcs, dirArcsOf]
      rw [hEvTriLen]
      apply flatMap_congr_mem (List.range polys.length)
      intro c hc_mem
      have hc : c < polys.length := List.mem_range.mp hc_mem
      have hGetC : evTriples.getD c [] = (compCrossingEvents can c).map Prod.snd :=
        getD_map_range polys.length _ c [] hc
      rw [hGetC]
      let evs4 := compCrossingEvents can c
      have hEmp : (evs4.map Prod.snd).isEmpty = evs4.isEmpty := List.isEmpty_map
      rw [hEmp]
      cases hIsEmp : evs4.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
        have hPosLen : 0 < evs4.length := by
          cases h_e4 : evs4 with
          | nil => simp [h_e4] at hIsEmp
          | cons _ _ => simp
        apply List.map_congr_left
        intro idx hidx_mem
        have hidx : idx < evs4.length := List.mem_range.mp hidx_mem
        have hidx' : (idx + 1) % evs4.length < evs4.length := Nat.mod_lt _ hPosLen
        rw [getD_eq_getElem_of_lt (evs4.map Prod.snd) idx _ (by simp [hidx]),
            getD_eq_getElem_of_lt (evs4.map Prod.snd) ((idx + 1) % evs4.length) _ (by simp [hidx']),
            getD_eq_getElem_of_lt evs4 idx _ hidx,
            getD_eq_getElem_of_lt evs4 ((idx + 1) % evs4.length) _ hidx',
            List.getElem_map, List.getElem_map]
      · rfl
    have hAllPosLen : allPos.length = can.length := by simp [allPos]
    dsimp only [L', extractFromCanCrossings, r3BuildCrossingsAndSurf]
    change ((List.range can.length).map (fun r =>
        let isPos := match can[r]? with | some cr => cr.isPos | none => true
        (portArcOf can (4 * r), portArcOf can (4 * r + 1),
          portArcOf can (4 * r + 2), portArcOf can (4 * r + 3), isPos)),
       (List.range (4 * can.length)).map (portSurfOf can)) =
      (let portArc := fun (p : ℕ) =>
        match (List.range buildArcs.length).find? (fun k =>
          let e := buildArcs.getD k (0, 0, 0)
          (e.1 == p) || (e.2.1 == p)) with
        | some k => k + 1
        | none => 0
       let portSurf := fun (p : ℕ) =>
        match buildArcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
        | some e => e.2.2
        | none => 0
       ((List.range allPos.length).map (fun r =>
          (portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3),
            allPos.getD r true)),
        (List.range (4 * allPos.length)).map portSurf))
    rw [hBuildArcs, hAllPosLen]
    apply Prod.ext
    · apply List.map_congr_left
      intro r hr_mem
      have hr : r < can.length := List.mem_range.mp hr_mem
      rw [List.getElem?_eq_getElem hr,
          getD_eq_getElem_of_lt allPos r true (by simp [allPos, hr]),
          List.getElem_map]
    · rfl

  
  obtain ⟨hValP, hPermFwd, hPermBwd⟩ := permute_valid_and_symm M σ hVal
  rw [← hL'_eq_perm] at hValP hPermFwd hPermBwd
  exact ⟨hValP, hPermFwd, hPermBwd, hBuildEq⟩


theorem r3_can_crossings_and_comp_items_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (T : R3LocalTriadData)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hTriad : R3LocalTriadSpec polys₁ polys₂ i L₁ A B C T) :
    ∃ (ext₁ ext₂ : List RawPolyCrossing) (itemsList : List (List R3CompItem)),
      let can₁ := ext₁ ++ [T.crTM₁, T.crTB₁, T.crMB₁]
      let can₂ := ext₂ ++ [T.crTM₂, T.crTB₂, T.crMB₂]
      let extComps := ext₁.map (fun cr => (cr.cU, cr.cO))
      let extPos := ext₁.map RawPolyCrossing.isPos
      can₁.Nodup ∧
      (∀ cr, cr ∈ can₁ ↔ cr ∈ rawPolyCrossings polys₁) ∧
      can₂.Nodup ∧
      (∀ cr, cr ∈ can₂ ↔ cr ∈ rawPolyCrossings polys₂) ∧
      ext₂.length = ext₁.length ∧
      can₁.map RawPolyCrossing.isPos = extPos ++ [T.crTM₁.isPos, T.crTB₁.isPos, T.crMB₁.isPos] ∧
      can₂.map RawPolyCrossing.isPos = extPos ++ [T.crTM₁.isPos, T.crTB₁.isPos, T.crMB₁.isPos] ∧
      ext₂.flatMap (CrossingCornerBlock polys₂) = ext₁.flatMap (CrossingCornerBlock polys₁) ∧
      itemsList.length = polys₁.length ∧
      R3ItemTableSpec extComps extPos T.ckT.1 T.ckM.1 T.ckB.1 itemsList ∧
      ((List.range polys₁.length).map (fun c => (compCrossingEvents can₁ c).map Prod.snd) =
        itemsList.map (fun items => items.map
          (r3ItemPortTriple extPos T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
            (r3F_T1 T) (r3F_M1 T) (r3F_B1 T)))) ∧
      ((List.range polys₂.length).map (fun c => (compCrossingEvents can₂ c).map Prod.snd) =
        itemsList.map (fun items => items.map
          (r3ItemPortTriple extPos T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
            (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T))))) :=
by
  have _ := hCom
  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  have hDec : ∀ P : Prop, @decide P (Classical.propDecidable P) = true ↔ P :=
    fun P => @decide_eq_true_iff P (Classical.propDecidable P)
  have hDecF : ∀ P : Prop, @decide P (Classical.propDecidable P) = false ↔ ¬ P :=
    fun P => @decide_eq_false_iff_not P (Classical.propDecidable P)

  rcases hSync with ⟨hPolysLen, _, hCat₁, hCat₂, _, _, _, _, _, _, _, hExtFwd, hExtBwd⟩
  rcases hTriad with ⟨hCkNd,
    hTM₁_mem, hTB₁_mem, hMB₁_mem,
    hTM₁_pt, hTB₁_pt, hMB₁_pt, hPt₁_nd, hExh₁,
    hTM₁_O, hTM₁_U, hTB₁_O, hTB₁_U, hMB₁_O, hMB₁_U,
    hTM₂_mem, hTB₂_mem, hMB₂_mem,
    hTM₂_pt, hTB₂_pt, hMB₂_pt, hPt₂_nd, hExh₂,
    hPosTM, hPosTB, hPosMB,
    hShTM_O, hShTM_U, hShTB_O, hShTB_U, hShMB_O, hShMB_U,
    hSlabT, hSlabM, hSlabB⟩

  let shiftCr : RawPolyCrossing → RawPolyCrossing := fun cr =>
    { cr with
      kU := shiftTriEdge i.val m cr.cU cr.kU
      kO := shiftTriEdge i.val m cr.cO cr.kO }
  let ext₁ : List RawPolyCrossing :=
    (rawPolyCrossings polys₁).filter (fun cr => @decide (cr.pt ∉ T2D) (Classical.propDecidable _))
  let ext₂ : List RawPolyCrossing := ext₁.map shiftCr
  let can₁ : List RawPolyCrossing := ext₁ ++ [T.crTM₁, T.crTB₁, T.crMB₁]
  let can₂ : List RawPolyCrossing := ext₂ ++ [T.crTM₂, T.crTB₂, T.crMB₂]
  let extComps : List (ℕ × ℕ) := ext₁.map (fun cr => (cr.cU, cr.cO))
  let extPos : List Bool := ext₁.map RawPolyCrossing.isPos

  let rawExtOf : ℕ → List R3CompItem := fun c =>
    (List.range extComps.length).flatMap (fun r =>
      let pair := extComps.getD r (0, 0)
      (if pair.1 == c then [R3CompItem.ext r false] else []) ++
      (if pair.2 == c then [R3CompItem.ext r true] else []))
  let rawLocOf : ℕ → List R3CompItem := fun c =>
    (if T.ckT.1 == c then [R3CompItem.loc .T false, R3CompItem.loc .T true] else []) ++
    (if T.ckM.1 == c then [R3CompItem.loc .M false, R3CompItem.loc .M true] else []) ++
    (if T.ckB.1 == c then [R3CompItem.loc .B false, R3CompItem.loc .B true] else [])
  let rawItems : ℕ → List R3CompItem := fun c => rawExtOf c ++ rawLocOf c

  let sideKey : List RawPolyCrossing → RawPolyCrossing → RawPolyCrossing → RawPolyCrossing →
      R3CompItem → ℝ := fun ext crTM crTB crMB it =>
    match it with
    | .ext r false =>
        match ext[r]? with
        | some cr => (cr.kU : ℝ) + cr.sU
        | none => 0
    | .ext r true =>
        match ext[r]? with
        | some cr => (cr.kO : ℝ) + cr.sO
        | none => 0
    | .loc .T isSec =>
        let p := (crTM.kO : ℝ) + crTM.sO
        let q := (crTB.kO : ℝ) + crTB.sO
        if isSec then max p q else min p q
    | .loc .M isSec =>
        let p := (crTM.kU : ℝ) + crTM.sU
        let q := (crMB.kO : ℝ) + crMB.sO
        if isSec then max p q else min p q
    | .loc .B isSec =>
        let p := (crTB.kU : ℝ) + crTB.sU
        let q := (crMB.kU : ℝ) + crMB.sU
        if isSec then max p q else min p q

  let key₁ : R3CompItem → ℝ := sideKey ext₁ T.crTM₁ T.crTB₁ T.crMB₁
  let key₂ : R3CompItem → ℝ := sideKey ext₂ T.crTM₂ T.crTB₂ T.crMB₂
  let sortedItems : ℕ → List R3CompItem := fun c =>
    (rawItems c).mergeSort (fun a b => @decide (key₁ a ≤ key₁ b) (Classical.propDecidable _))
  let itemsList : List (List R3CompItem) := (List.range polys₁.length).map sortedItems

  
  have hMemExt₁ : ∀ cr, cr ∈ ext₁ ↔ cr ∈ rawPolyCrossings polys₁ ∧ cr.pt ∉ T2D := by
    intro cr
    dsimp only [ext₁]
    rw [List.mem_filter, hDec]

  have hTriad₁_nd : ([T.crTM₁, T.crTB₁, T.crMB₁] : List RawPolyCrossing).Nodup :=
    List.Nodup.of_map RawPolyCrossing.pt hPt₁_nd

  have hCan₁_nd : can₁.Nodup := by
    dsimp only [can₁]
    refine List.nodup_append.mpr ⟨hCat₁.1.filter _, hTriad₁_nd, ?_⟩
    intro a ha b hb hab
    subst hab
    have ha_out : a.pt ∉ T2D := ((hMemExt₁ a).mp ha).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ha_out hTM₁_pt
    · exact ha_out hTB₁_pt
    · exact ha_out hMB₁_pt

  have hCan₁_mem : ∀ cr, cr ∈ can₁ ↔ cr ∈ rawPolyCrossings polys₁ := by
    intro cr
    dsimp only [can₁]
    rw [List.mem_append]
    constructor
    · rintro (hext | hloc)
      · exact ((hMemExt₁ cr).mp hext).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl | rfl
        · exact hTM₁_mem
        · exact hTB₁_mem
        · exact hMB₁_mem
    · intro hcr
      by_cases hpt : cr.pt ∈ T2D
      · exact Or.inr (hExh₁ cr hcr hpt)
      · exact Or.inl ((hMemExt₁ cr).mpr ⟨hcr, hpt⟩)

  have hCrs₁_pt_nd : ((rawPolyCrossings polys₁).map RawPolyCrossing.pt).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro a b ha hb hab hEq
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map] at hEq
    have hFinEq := hCat₁.2.2.2.1 ⟨a, ha⟩ ⟨b, hb⟩ hEq
    have hValEq : a = b := congrArg Fin.val hFinEq
    omega

  have hExt₁_pt_nd : (ext₁.map RawPolyCrossing.pt).Nodup :=
    hCrs₁_pt_nd.sublist (List.filter_sublist.map RawPolyCrossing.pt)

  have hExt₂_pt_eq : ext₂.map RawPolyCrossing.pt = ext₁.map RawPolyCrossing.pt := by
    dsimp only [ext₂]
    rw [List.map_map]
    rfl

  have hExt₂_nd : ext₂.Nodup := by
    apply List.Nodup.of_map RawPolyCrossing.pt
    rw [hExt₂_pt_eq]
    exact hExt₁_pt_nd

  have hTriad₂_nd : ([T.crTM₂, T.crTB₂, T.crMB₂] : List RawPolyCrossing).Nodup :=
    List.Nodup.of_map RawPolyCrossing.pt hPt₂_nd

  have hCan₂_nd : can₂.Nodup := by
    dsimp only [can₂]
    refine List.nodup_append.mpr ⟨hExt₂_nd, hTriad₂_nd, ?_⟩
    intro a ha b hb hab
    dsimp only [ext₂] at ha
    rw [List.mem_map] at ha
    rcases ha with ⟨cr₁, hcr₁, rfl⟩
    have ha_out : (shiftCr cr₁).pt ∉ T2D := ((hMemExt₁ cr₁).mp hcr₁).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rw [hab] at ha_out
    · exact ha_out hTM₂_pt
    · exact ha_out hTB₂_pt
    · exact ha_out hMB₂_pt

  have hCan₂_mem : ∀ cr, cr ∈ can₂ ↔ cr ∈ rawPolyCrossings polys₂ := by
    intro cr
    dsimp only [can₂]
    rw [List.mem_append]
    constructor
    · rintro (hext | hloc)
      · dsimp only [ext₂] at hext
        rw [List.mem_map] at hext
        rcases hext with ⟨cr₁, hcr₁, rfl⟩
        obtain ⟨hcr₁_crs, hcr₁_out⟩ := (hMemExt₁ cr₁).mp hcr₁
        exact (hExtFwd cr₁ hcr₁_crs hcr₁_out).2.2.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl | rfl
        · exact hTM₂_mem
        · exact hTB₂_mem
        · exact hMB₂_mem
    · intro hcr
      by_cases hpt : cr.pt ∈ T2D
      · exact Or.inr (hExh₂ cr hcr hpt)
      · obtain ⟨cr₁, hcr₁_crs, hcr₁_out, rfl⟩ := hExtBwd cr hcr hpt
        left
        dsimp only [ext₂]
        exact List.mem_map_of_mem ((hMemExt₁ cr₁).mpr ⟨hcr₁_crs, hcr₁_out⟩)

  have hExtLen : ext₂.length = ext₁.length := by
    simp [ext₂]

  have hExtPos₂ : ext₂.map RawPolyCrossing.isPos = extPos := by
    dsimp only [ext₂, extPos]
    rw [List.map_map]
    rfl

  have hCan₁_pos :
      can₁.map RawPolyCrossing.isPos = extPos ++ [T.crTM₁.isPos, T.crTB₁.isPos, T.crMB₁.isPos] := by
    simp [can₁, extPos]

  have hCan₂_pos :
      can₂.map RawPolyCrossing.isPos = extPos ++ [T.crTM₁.isPos, T.crTB₁.isPos, T.crMB₁.isPos] := by
    dsimp only [can₂]
    rw [List.map_append, hExtPos₂]
    simp [hPosTM, hPosTB, hPosMB]

  have hExtCC :
      ext₂.flatMap (CrossingCornerBlock polys₂) = ext₁.flatMap (CrossingCornerBlock polys₁) := by
    dsimp only [ext₂]
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro cr₁ hcr₁
    obtain ⟨hcr₁_crs, hcr₁_out⟩ := (hMemExt₁ cr₁).mp hcr₁
    exact (hExtFwd cr₁ hcr₁_crs hcr₁_out).2.2.2

  
  have hCramer2D : ∀ (a1 a2 b1 b2 : ℝ × ℝ),
      let dx1 := a2.1 - a1.1
      let dy1 := a2.2 - a1.2
      let dx2 := b2.1 - b1.1
      let dy2 := b2.2 - b1.2
      let det := dx1 * dy2 - dy1 * dx2
      det ≠ 0 →
      let rx := b1.1 - a1.1
      let ry := b1.2 - a1.2
      let s := (rx * dy2 - ry * dx2) / det
      let t := (rx * dy1 - ry * dx1) / det
      (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - s) • a1 + s • a2 ∧
      (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - t) • b1 + t • b2 := by
    rintro ⟨a1x, a1y⟩ ⟨a2x, a2y⟩ ⟨b1x, b1y⟩ ⟨b2x, b2y⟩
    dsimp only
    set dx1 := a2x - a1x
    set dy1 := a2y - a1y
    set dx2 := b2x - b1x
    set dy2 := b2y - b1y
    set det := dx1 * dy2 - dy1 * dx2
    intro hdet
    set rx := b1x - a1x
    set ry := b1y - a1y
    set s := (rx * dy2 - ry * dx2) / det
    set t := (rx * dy1 - ry * dx1) / det
    have hs : s * det = rx * dy2 - ry * dx2 := div_mul_cancel₀ _ hdet
    have ht : t * det = rx * dy1 - ry * dx1 := div_mul_cancel₀ _ hdet
    constructor
    · apply Prod.ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> ring
    · apply Prod.ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      · apply mul_right_cancel₀ hdet
        calc (a1x + s * dx1) * det
            = a1x * det + (s * det) * dx1 := by ring
          _ = a1x * det + (rx * dy2 - ry * dx2) * dx1 := by rw [hs]
          _ = b1x * det + (rx * dy1 - ry * dx1) * dx2 := by ring
          _ = b1x * det + (t * det) * dx2 := by rw [ht]
          _ = ((1 - t) * b1x + t * b2x) * det := by ring
      · apply mul_right_cancel₀ hdet
        calc (a1y + s * dy1) * det
            = a1y * det + (s * det) * dy1 := by ring
          _ = a1y * det + (rx * dy2 - ry * dx2) * dy1 := by rw [hs]
          _ = b1y * det + (rx * dy1 - ry * dx1) * dy2 := by ring
          _ = b1y * det + (t * det) * dy2 := by rw [ht]
          _ = ((1 - t) * b1y + t * b2y) * det := by ring

  have opt_pt_on_edges : ∀ (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys₁ cU kU cO kO = some cr →
      let PU := polys₁.getD cU []
      let PO := polys₁.getD cO []
      let aU := projXY (PU.getD kU 0)
      let bU := projXY (PU.getD ((kU + 1) % PU.length) 0)
      let aO := projXY (PO.getD kO 0)
      let bO := projXY (PO.getD ((kO + 1) % PO.length) 0)
      cr.pt = (1 - cr.sU) • aU + cr.sU • bU ∧
      cr.pt = (1 - cr.sO) • aO + cr.sO • bO := by
    intro cU kU cO kO cr hOpt
    unfold edgePairCrossingOpt at hOpt
    dsimp only at hOpt ⊢
    split_ifs at hOpt with hdet_dec hcond_dec
    have hdet_ne :
        ((projXY ((polys₁.getD cU []).getD ((kU + 1) % (polys₁.getD cU []).length) 0)).1 -
          (projXY ((polys₁.getD cU []).getD kU 0)).1) *
        ((projXY ((polys₁.getD cO []).getD ((kO + 1) % (polys₁.getD cO []).length) 0)).2 -
          (projXY ((polys₁.getD cO []).getD kO 0)).2) -
        ((projXY ((polys₁.getD cU []).getD ((kU + 1) % (polys₁.getD cU []).length) 0)).2 -
          (projXY ((polys₁.getD cU []).getD kU 0)).2) *
        ((projXY ((polys₁.getD cO []).getD ((kO + 1) % (polys₁.getD cO []).length) 0)).1 -
          (projXY ((polys₁.getD cO []).getD kO 0)).1) ≠ 0 :=
      fun h0 => hdet_dec ((hDec _).mpr h0)
    rw [Option.some.injEq] at hOpt
    subst hOpt
    exact hCramer2D
      (projXY ((polys₁.getD cU []).getD kU 0))
      (projXY ((polys₁.getD cU []).getD ((kU + 1) % (polys₁.getD cU []).length) 0))
      (projXY ((polys₁.getD cO []).getD kO 0))
      (projXY ((polys₁.getD cO []).getD ((kO + 1) % (polys₁.getD cO []).length) 0))
      hdet_ne

  let slotLo₂ : ℕ → ℕ → ℝ := fun c k => (shiftTriEdge i.val m c k : ℝ)
  let slotHi₂ : ℕ → ℕ → ℝ := fun c k =>
    if c = i.val ∧ k = m then (m : ℝ) + 2 else (shiftTriEdge i.val m c k : ℝ) + 1

  have hSlotMono : ∀ (c k₁ k₂ : ℕ), k₁ < k₂ → slotHi₂ c k₁ ≤ slotLo₂ c k₂ := by
    intro c k₁ k₂ hlt
    have hltR : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    dsimp only [slotHi₂, slotLo₂, shiftTriEdge]
    by_cases hc : c = i.val
    · by_cases hk1 : k₁ = m
      · have hm2 : m < k₂ := by omega
        rw [if_pos ⟨hc, hk1⟩, if_pos ⟨hc, hm2⟩]
        have hk1R : (k₁ : ℝ) = (m : ℝ) := by exact_mod_cast hk1
        push_cast
        linarith
      · by_cases hm1 : m < k₁
        · have hm2 : m < k₂ := by omega
          rw [if_neg (fun h => hk1 h.2), if_pos ⟨hc, hm1⟩, if_pos ⟨hc, hm2⟩]
          push_cast
          linarith
        · rw [if_neg (fun h => hk1 h.2), if_neg (fun h => hm1 h.2)]
          by_cases hm2 : m < k₂
          · rw [if_pos ⟨hc, hm2⟩]
            push_cast
            linarith
          · rw [if_neg (fun h => hm2 h.2)]
            linarith
    · rw [if_neg (fun h => hc h.1), if_neg (fun h => hc h.1), if_neg (fun h => hc h.1)]
      linarith

  have hExtNotLoc : ∀ (c r : ℕ) (b : Bool), R3CompItem.ext r b ∉ rawLocOf c := by
    intro c r b hmem
    dsimp only [rawLocOf] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3 <;> split_ifs at * <;> simp at *

  have hLocNotExt : ∀ (c : ℕ) (X : R3StrandId) (b : Bool), R3CompItem.loc X b ∉ rawExtOf c := by
    intro c X b hmem
    dsimp only [rawExtOf] at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨r, _, hr⟩
    rw [List.mem_append] at hr
    rcases hr with hr1 | hr2 <;> split_ifs at * <;> simp at *

  have hExtItemSpec : ∀ (c r : ℕ) (b : Bool),
      R3CompItem.ext r b ∈ rawItems c →
      ∃ (k : ℕ) (s : ℝ),
        (c, k) ≠ (i.val, m) ∧
        0 < s ∧ s < 1 ∧
        (let P := polys₁.getD c []
         (1 - s) • projXY (P.getD k 0) + s • projXY (P.getD ((k + 1) % P.length) 0) ∉ T2D) ∧
        key₁ (.ext r b) = (k : ℝ) + s ∧
        key₂ (.ext r b) = (shiftTriEdge i.val m c k : ℝ) + s ∧
        (k : ℝ) < key₁ (.ext r b) ∧ key₁ (.ext r b) < (k : ℝ) + 1 ∧
        slotLo₂ c k < key₂ (.ext r b) ∧ key₂ (.ext r b) < slotHi₂ c k := by
    intro c r b hmem
    dsimp only [rawItems] at hmem
    rw [List.mem_append] at hmem
    have hmemExt : R3CompItem.ext r b ∈ rawExtOf c :=
      hmem.resolve_right (hExtNotLoc c r b)
    dsimp only [rawExtOf] at hmemExt
    rw [List.mem_flatMap] at hmemExt
    rcases hmemExt with ⟨r', hr'_rng, hr'_in⟩
    rw [List.mem_range] at hr'_rng
    have hr'_lt : r' < ext₁.length := by simpa [extComps] using hr'_rng
    let cr := ext₁[r']'hr'_lt
    have hPairGet : extComps.getD r' (0, 0) = (cr.cU, cr.cO) := by
      rw [List.getD_eq_getElem _ (0, 0) hr'_rng]
      simp [extComps, cr]
    rw [hPairGet, List.mem_append] at hr'_in
    have hcr_mem₁ : cr ∈ ext₁ := List.getElem_mem hr'_lt
    obtain ⟨hcr_crs, hcr_out⟩ := (hMemExt₁ cr).mp hcr_mem₁
    have hcr_cat := hCat₁.2.1 cr hcr_crs
    obtain ⟨hcU_ne, hcO_ne, _, _⟩ := hExtFwd cr hcr_crs hcr_out
    obtain ⟨hPtU, hPtO⟩ := opt_pt_on_edges cr.cU cr.kU cr.cO cr.kO cr hcr_cat.2.2.2.2.2.2.2.2.2
    have hGet₁ : ext₁[r']? = some cr := List.getElem?_eq_getElem hr'_lt
    have hr'₂ : r' < ext₂.length := by simpa [ext₂] using hr'_lt
    have hGet₂ : ext₂[r']? = some (shiftCr cr) := by
      rw [List.getElem?_eq_getElem hr'₂]
      simp [ext₂, cr]
    rcases hr'_in with hL | hR
    · split_ifs at hL with hEqU
      · simp only [List.mem_singleton, R3CompItem.ext.injEq] at hL
        rcases hL with ⟨hr_eq, hb_eq⟩
        rw [hr_eq, hb_eq]
        have hcU : cr.cU = c := beq_iff_eq.mp hEqU
        subst hcU
        have hk1 : key₁ (.ext r' false) = (cr.kU : ℝ) + cr.sU := by
          simp [key₁, sideKey, hGet₁]
        have hk2 : key₂ (.ext r' false) = (shiftTriEdge i.val m cr.cU cr.kU : ℝ) + cr.sU := by
          simp [key₂, sideKey, hGet₂, shiftCr]
        have hNotIM : ¬ (cr.cU = i.val ∧ cr.kU = m) := fun h => hcU_ne (Prod.ext h.1 h.2)
        have hHi : slotHi₂ cr.cU cr.kU = slotLo₂ cr.cU cr.kU + 1 := by
          simp [slotHi₂, slotLo₂, hNotIM]
        refine ⟨cr.kU, cr.sU, hcU_ne, hcr_cat.2.2.2.2.1, hcr_cat.2.2.2.2.2.1,
          by dsimp only; rwa [← hPtU], hk1, hk2, ?_, ?_, ?_, ?_⟩
        · rw [hk1]; linarith [hcr_cat.2.2.2.2.1]
        · rw [hk1]; linarith [hcr_cat.2.2.2.2.2.1]
        · rw [hk2]; dsimp [slotLo₂]; linarith [hcr_cat.2.2.2.2.1]
        · rw [hk2, hHi]; dsimp [slotLo₂]; linarith [hcr_cat.2.2.2.2.2.1]
      · simp at hL
    · split_ifs at hR with hEqO
      · simp only [List.mem_singleton, R3CompItem.ext.injEq] at hR
        rcases hR with ⟨hr_eq, hb_eq⟩
        rw [hr_eq, hb_eq]
        have hcO : cr.cO = c := beq_iff_eq.mp hEqO
        subst hcO
        have hk1 : key₁ (.ext r' true) = (cr.kO : ℝ) + cr.sO := by
          simp [key₁, sideKey, hGet₁]
        have hk2 : key₂ (.ext r' true) = (shiftTriEdge i.val m cr.cO cr.kO : ℝ) + cr.sO := by
          simp [key₂, sideKey, hGet₂, shiftCr]
        have hNotIM : ¬ (cr.cO = i.val ∧ cr.kO = m) := fun h => hcO_ne (Prod.ext h.1 h.2)
        have hHi : slotHi₂ cr.cO cr.kO = slotLo₂ cr.cO cr.kO + 1 := by
          simp [slotHi₂, slotLo₂, hNotIM]
        refine ⟨cr.kO, cr.sO, hcO_ne, hcr_cat.2.2.2.2.2.2.1, hcr_cat.2.2.2.2.2.2.2.1,
          by dsimp only; rwa [← hPtO], hk1, hk2, ?_, ?_, ?_, ?_⟩
        · rw [hk1]; linarith [hcr_cat.2.2.2.2.2.2.1]
        · rw [hk1]; linarith [hcr_cat.2.2.2.2.2.2.2.1]
        · rw [hk2]; dsimp [slotLo₂]; linarith [hcr_cat.2.2.2.2.2.2.1]
        · rw [hk2, hHi]; dsimp [slotLo₂]; linarith [hcr_cat.2.2.2.2.2.2.2.1]
      · simp at hR

  let locSlot : R3StrandId → ℕ × ℕ := fun X =>
    match X with
    | .T => T.ckT
    | .M => T.ckM
    | .B => T.ckB

  let locP₁ : R3StrandId → ℝ := fun X =>
    match X with
    | .T => (T.crTM₁.kO : ℝ) + T.crTM₁.sO
    | .M => (T.crTM₁.kU : ℝ) + T.crTM₁.sU
    | .B => (T.crTB₁.kU : ℝ) + T.crTB₁.sU

  let locQ₁ : R3StrandId → ℝ := fun X =>
    match X with
    | .T => (T.crTB₁.kO : ℝ) + T.crTB₁.sO
    | .M => (T.crMB₁.kO : ℝ) + T.crMB₁.sO
    | .B => (T.crMB₁.kU : ℝ) + T.crMB₁.sU

  let locP₂ : R3StrandId → ℝ := fun X =>
    match X with
    | .T => (T.crTM₂.kO : ℝ) + T.crTM₂.sO
    | .M => (T.crTM₂.kU : ℝ) + T.crTM₂.sU
    | .B => (T.crTB₂.kU : ℝ) + T.crTB₂.sU

  let locQ₂ : R3StrandId → ℝ := fun X =>
    match X with
    | .T => (T.crTB₂.kO : ℝ) + T.crTB₂.sO
    | .M => (T.crMB₂.kO : ℝ) + T.crMB₂.sO
    | .B => (T.crMB₂.kU : ℝ) + T.crMB₂.sU

  have hLocSlab : ∀ X : R3StrandId,
      HasR3StrandSlab polys₁ polys₂ i m T2D (locSlot X)
        (locP₁ X) (locQ₁ X) (locP₂ X) (locQ₂ X) := by
    intro X
    cases X
    · exact hSlabT
    · exact hSlabM
    · exact hSlabB

  have hLocKey₁ : ∀ (X : R3StrandId) (b : Bool),
      key₁ (.loc X b) = if b then max (locP₁ X) (locQ₁ X) else min (locP₁ X) (locQ₁ X) := by
    intro X b; cases X <;> rfl

  have hLocKey₂ : ∀ (X : R3StrandId) (b : Bool),
      key₂ (.loc X b) = if b then max (locP₂ X) (locQ₂ X) else min (locP₂ X) (locQ₂ X) := by
    intro X b; cases X <;> rfl

  have hLocMemComp : ∀ (c : ℕ) (X : R3StrandId) (b : Bool),
      R3CompItem.loc X b ∈ rawItems c → (locSlot X).1 = c := by
    intro c X b hmem
    dsimp only [rawItems] at hmem
    rw [List.mem_append] at hmem
    have hloc := hmem.resolve_left (hLocNotExt c X b)
    dsimp only [rawLocOf] at hloc
    simp only [List.mem_append] at hloc
    rcases hloc with (hT | hM) | hB
    · split_ifs at hT with hcT
      · simp only [List.mem_cons, List.not_mem_nil, or_false, R3CompItem.loc.injEq] at hT
        rcases hT with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact beq_iff_eq.mp hcT
      · simp at hT
    · split_ifs at hM with hcM
      · simp only [List.mem_cons, List.not_mem_nil, or_false, R3CompItem.loc.injEq] at hM
        rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact beq_iff_eq.mp hcM
      · simp at hM
    · split_ifs at hB with hcB
      · simp only [List.mem_cons, List.not_mem_nil, or_false, R3CompItem.loc.injEq] at hB
        rcases hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact beq_iff_eq.mp hcB
      · simp at hB

  have hLocSlotInj : ∀ X Y : R3StrandId, X ≠ Y → locSlot X ≠ locSlot Y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hCkNd
    rcases hCkNd with ⟨⟨hTM, hTB⟩, hMB, _⟩
    intro X Y hne
    cases X <;> cases Y <;> dsimp [locSlot]
    · exact False.elim (hne rfl)
    · exact hTM
    · exact hTB
    · exact Ne.symm hTM
    · exact False.elim (hne rfl)
    · exact hMB
    · exact Ne.symm hTB
    · exact Ne.symm hMB
    · exact False.elim (hne rfl)

  have hLocBounds : ∀ X : R3StrandId,
      let ck := locSlot X
      min (locP₁ X) (locQ₁ X) < max (locP₁ X) (locQ₁ X) ∧
      min (locP₂ X) (locQ₂ X) < max (locP₂ X) (locQ₂ X) ∧
      (ck.2 : ℝ) < min (locP₁ X) (locQ₁ X) ∧
      max (locP₁ X) (locQ₁ X) < (ck.2 : ℝ) + 1 ∧
      slotLo₂ ck.1 ck.2 < min (locP₂ X) (locQ₂ X) ∧
      max (locP₂ X) (locQ₂ X) < slotHi₂ ck.1 ck.2 := by
    intro X
    obtain ⟨_, _, hpq₁, hpq₂, _, hBranch⟩ := hLocSlab X
    have hMinMax₁ : min (locP₁ X) (locQ₁ X) < max (locP₁ X) (locQ₁ X) := by
      rcases lt_or_gt_of_ne hpq₁ with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
    have hMinMax₂ : min (locP₂ X) (locQ₂ X) < max (locP₂ X) (locQ₂ X) := by
      rcases lt_or_gt_of_ne hpq₂ with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
    refine ⟨hMinMax₁, hMinMax₂, ?_⟩
    rcases hBranch with ⟨hck_eq, hp₁, hq₁, hp₂, hq₂⟩ | ⟨hBg, s_lo, s_hi, h0, h1, h2, hp₁, hq₁, hp₂, hq₂, _⟩
    · have hck1 : (locSlot X).1 = i.val := congrArg Prod.fst hck_eq
      have hck2 : (locSlot X).2 = m := congrArg Prod.snd hck_eq
      have hLo : slotLo₂ (locSlot X).1 (locSlot X).2 = (m : ℝ) := by
        simp [slotLo₂, shiftTriEdge, hck1, hck2]
      have hHi : slotHi₂ (locSlot X).1 (locSlot X).2 = (m : ℝ) + 2 := by
        simp [slotHi₂, hck1, hck2]
      rw [hLo, hHi, hck2]
      exact ⟨lt_min hp₁.1 hq₁.1, max_lt hp₁.2 hq₁.2, lt_min hp₂.1 hq₂.1, max_lt hp₂.2 hq₂.2⟩
    · have hNotIM : ¬ ((locSlot X).1 = i.val ∧ (locSlot X).2 = m) :=
        fun h => hBg.2.2.2.1 (Prod.ext h.1 h.2)
      have hHi : slotHi₂ (locSlot X).1 (locSlot X).2 = slotLo₂ (locSlot X).1 (locSlot X).2 + 1 := by
        simp [slotHi₂, slotLo₂, hNotIM]
      rw [hHi]
      refine ⟨lt_of_lt_of_le (by linarith) (le_min hp₁.1 hq₁.1),
        lt_of_le_of_lt (max_le hp₁.2 hq₁.2) (by linarith),
        lt_of_lt_of_le (by dsimp [slotLo₂]; linarith) (le_min hp₂.1 hq₂.1),
        lt_of_le_of_lt (max_le hp₂.2 hq₂.2) (by dsimp [slotLo₂]; linarith)⟩

  have hExtVsLoc : ∀ (c k : ℕ) (s : ℝ) (X : R3StrandId),
      (c, k) ≠ (i.val, m) →
      0 < s → s < 1 →
      (let P := polys₁.getD c []
       (1 - s) • projXY (P.getD k 0) + s • projXY (P.getD ((k + 1) % P.length) 0) ∉ T2D) →
      (locSlot X).1 = c →
      ((k : ℝ) + s < min (locP₁ X) (locQ₁ X) ∧
        (shiftTriEdge i.val m c k : ℝ) + s < min (locP₂ X) (locQ₂ X)) ∨
      (max (locP₁ X) (locQ₁ X) < (k : ℝ) + s ∧
        max (locP₂ X) (locQ₂ X) < (shiftTriEdge i.val m c k : ℝ) + s) := by
    intro c k s X hck_ne hs0 hs1 hPtOut hX_comp
    obtain ⟨_, _, hkX_lo₁, hkX_hi₁, hkX_lo₂, hkX_hi₂⟩ := hLocBounds X
    have hNotIM : ¬ (c = i.val ∧ k = m) := fun h => hck_ne (Prod.ext h.1 h.2)
    have hExtHi : slotHi₂ c k = (shiftTriEdge i.val m c k : ℝ) + 1 := by
      simp [slotHi₂, hNotIM]
    rcases lt_trichotomy k (locSlot X).2 with hlt | heq | hgt
    · left
      have h1 : (k : ℝ) + 1 ≤ ((locSlot X).2 : ℝ) := by exact_mod_cast hlt
      have h2 := hSlotMono c k (locSlot X).2 hlt
      rw [hX_comp] at hkX_lo₂
      exact ⟨by linarith, by linarith⟩
    · subst heq
      obtain ⟨_, _, _, _, _, hBranch⟩ := hLocSlab X
      rcases hBranch with ⟨hEqIM, _⟩ | ⟨_, s_lo, s_hi, h0, _, _, hp₁, hq₁, hp₂, hq₂, hIff⟩
      · exfalso
        apply hck_ne
        rw [← hX_comp]
        exact Prod.ext (congrArg Prod.fst hEqIM) (congrArg Prod.snd hEqIM)
      · have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs0, le_of_lt hs1⟩
        have hPtOut' :
            (let P := polys₁.getD (locSlot X).1 []
             (1 - s) • projXY (P.getD (locSlot X).2 0) +
               s • projXY (P.getD (((locSlot X).2 + 1) % P.length) 0)) ∉ T2D := by
          simpa [hX_comp] using hPtOut
        have hs_not_in : s ∉ Set.Icc s_lo s_hi :=
          fun h_in => hPtOut' ((hIff s hs_mem).mpr h_in)
        have hShiftEq : shiftTriEdge i.val m c (locSlot X).2 =
            shiftTriEdge i.val m (locSlot X).1 (locSlot X).2 := by rw [hX_comp]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs_not_in
        rcases hs_not_in with hs_lt | hs_gt
        · left
          refine ⟨lt_of_lt_of_le (by linarith) (le_min hp₁.1 hq₁.1), ?_⟩
          rw [hShiftEq]
          exact lt_of_lt_of_le (by linarith) (le_min hp₂.1 hq₂.1)
        · right
          refine ⟨lt_of_le_of_lt (max_le hp₁.2 hq₁.2) (by linarith), ?_⟩
          rw [hShiftEq]
          exact lt_of_le_of_lt (max_le hp₂.2 hq₂.2) (by linarith)
    · right
      have h1 : ((locSlot X).2 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      have h2 := hSlotMono c (locSlot X).2 k hgt
      rw [hX_comp] at hkX_hi₂
      dsimp only [slotLo₂] at h2
      exact ⟨by linarith, by linarith⟩

  have hKeyOrdEquiv : ∀ c < polys₁.length,
      ∀ a ∈ rawItems c, ∀ b ∈ rawItems c,
        (key₁ a < key₁ b ↔ key₂ a < key₂ b) := by
    intro c _ a ha b hb
    cases a with
    | ext r₁ b₁ =>
        obtain ⟨k₁, s₁, hne₁, hs₁0, hs₁1, hOut₁, hk₁_1, hk₁_2, hLo₁_1, hHi₁_1, hLo₁_2, hHi₁_2⟩ :=
          hExtItemSpec c r₁ b₁ ha
        cases b with
        | ext r₂ b₂ =>
            obtain ⟨k₂, s₂, _, _, _, _, hk₂_1, hk₂_2, hLo₂_1, hHi₂_1, hLo₂_2, hHi₂_2⟩ :=
              hExtItemSpec c r₂ b₂ hb
            rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
            · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
              have h2 := hSlotMono c k₁ k₂ hlt
              exact iff_of_true (by linarith) (by linarith)
            · rw [hk₁_1, hk₂_1, hk₁_2, hk₂_2]
              constructor <;> intro h <;> linarith
            · have h1 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
              have h2 := hSlotMono c k₂ k₁ hgt
              exact iff_of_false (by linarith) (by linarith)
        | loc Y bY =>
            have hY_c := hLocMemComp c Y bY hb
            have hDich := hExtVsLoc c k₁ s₁ Y hne₁ hs₁0 hs₁1 hOut₁ hY_c
            rw [hk₁_1, hk₁_2, hLocKey₁, hLocKey₂]
            rcases hDich with ⟨hL₁, hL₂⟩ | ⟨hR₁, hR₂⟩
            · cases bY <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact iff_of_true hL₁ hL₂
              · exact iff_of_true
                  (lt_of_lt_of_le hL₁ (min_le_max))
                  (lt_of_lt_of_le hL₂ (min_le_max))
            · cases bY <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact iff_of_false
                  (not_lt_of_gt (lt_of_le_of_lt (min_le_max) hR₁))
                  (not_lt_of_gt (lt_of_le_of_lt (min_le_max) hR₂))
              · exact iff_of_false (not_lt_of_gt hR₁) (not_lt_of_gt hR₂)
    | loc X bX =>
        have hX_c := hLocMemComp c X bX ha
        cases b with
        | ext r₂ b₂ =>
            obtain ⟨k₂, s₂, hne₂, hs₂0, hs₂1, hOut₂, hk₂_1, hk₂_2, _, _, _, _⟩ :=
              hExtItemSpec c r₂ b₂ hb
            have hDich := hExtVsLoc c k₂ s₂ X hne₂ hs₂0 hs₂1 hOut₂ hX_c
            rw [hk₂_1, hk₂_2, hLocKey₁, hLocKey₂]
            rcases hDich with ⟨hL₁, hL₂⟩ | ⟨hR₁, hR₂⟩
            · cases bX <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact iff_of_false (not_lt_of_gt hL₁) (not_lt_of_gt hL₂)
              · exact iff_of_false
                  (not_lt_of_gt (lt_trans hL₁ (hLocBounds X).1))
                  (not_lt_of_gt (lt_trans hL₂ (hLocBounds X).2.1))
            · cases bX <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact iff_of_true
                  (lt_trans (hLocBounds X).1 hR₁)
                  (lt_trans (hLocBounds X).2.1 hR₂)
              · exact iff_of_true hR₁ hR₂
        | loc Y bY =>
            rw [hLocKey₁, hLocKey₁, hLocKey₂, hLocKey₂]
            by_cases hXY : X = Y
            · subst hXY
              obtain ⟨hMM₁, hMM₂, _⟩ := hLocBounds X
              cases bX <;> cases bY <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
              · exact iff_of_true hMM₁ hMM₂
              · exact iff_of_false (not_lt_of_gt hMM₁) (not_lt_of_gt hMM₂)
              · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
            · have hY_c := hLocMemComp c Y bY hb
              have hSlotNe := hLocSlotInj X Y hXY
              have hkNe : (locSlot X).2 ≠ (locSlot Y).2 := by
                intro hkEq
                apply hSlotNe
                exact Prod.ext (hX_c.trans hY_c.symm) hkEq
              obtain ⟨_, _, hX_lo₁, hX_hi₁, hX_lo₂, hX_hi₂⟩ := hLocBounds X
              obtain ⟨_, _, hY_lo₁, hY_hi₁, hY_lo₂, hY_hi₂⟩ := hLocBounds Y
              rw [hX_c] at hX_lo₂ hX_hi₂
              rw [hY_c] at hY_lo₂ hY_hi₂
              have hLeMax₁ : (if bX then max (locP₁ X) (locQ₁ X) else min (locP₁ X) (locQ₁ X)) ≤
                  max (locP₁ X) (locQ₁ X) := by cases bX <;> simp [min_le_max]
              have hMinLe₁ : min (locP₁ X) (locQ₁ X) ≤
                  (if bX then max (locP₁ X) (locQ₁ X) else min (locP₁ X) (locQ₁ X)) := by
                cases bX <;> simp [min_le_max]
              have hLeMax₂ : (if bX then max (locP₂ X) (locQ₂ X) else min (locP₂ X) (locQ₂ X)) ≤
                  max (locP₂ X) (locQ₂ X) := by cases bX <;> simp [min_le_max]
              have hMinLe₂ : min (locP₂ X) (locQ₂ X) ≤
                  (if bX then max (locP₂ X) (locQ₂ X) else min (locP₂ X) (locQ₂ X)) := by
                cases bX <;> simp [min_le_max]
              have hYLeMax₁ : (if bY then max (locP₁ Y) (locQ₁ Y) else min (locP₁ Y) (locQ₁ Y)) ≤
                  max (locP₁ Y) (locQ₁ Y) := by cases bY <;> simp [min_le_max]
              have hYMinLe₁ : min (locP₁ Y) (locQ₁ Y) ≤
                  (if bY then max (locP₁ Y) (locQ₁ Y) else min (locP₁ Y) (locQ₁ Y)) := by
                cases bY <;> simp [min_le_max]
              have hYLeMax₂ : (if bY then max (locP₂ Y) (locQ₂ Y) else min (locP₂ Y) (locQ₂ Y)) ≤
                  max (locP₂ Y) (locQ₂ Y) := by cases bY <;> simp [min_le_max]
              have hYMinLe₂ : min (locP₂ Y) (locQ₂ Y) ≤
                  (if bY then max (locP₂ Y) (locQ₂ Y) else min (locP₂ Y) (locQ₂ Y)) := by
                cases bY <;> simp [min_le_max]
              rcases lt_or_gt_of_ne hkNe with hlt | hgt
              · have h1 : ((locSlot X).2 : ℝ) + 1 ≤ ((locSlot Y).2 : ℝ) := by exact_mod_cast hlt
                have h2 := hSlotMono c (locSlot X).2 (locSlot Y).2 hlt
                exact iff_of_true (by linarith) (by linarith)
              · have h1 : ((locSlot Y).2 : ℝ) + 1 ≤ ((locSlot X).2 : ℝ) := by exact_mod_cast hgt
                have h2 := hSlotMono c (locSlot Y).2 (locSlot X).2 hgt
                exact iff_of_false (by linarith) (by linarith)

  have hGap : ∀ X : R3StrandId,
      let cX := (locSlot X).1
      key₁ (.loc X false) < key₁ (.loc X true) ∧
      ∀ it ∈ rawItems cX, ¬ (key₁ (.loc X false) < key₁ it ∧ key₁ it < key₁ (.loc X true)) := by
    intro X
    dsimp only
    obtain ⟨hMM₁, _, hX_lo₁, hX_hi₁, _, _⟩ := hLocBounds X
    refine ⟨by simpa [hLocKey₁] using hMM₁, ?_⟩
    intro it hit ⟨hGt, hLt⟩
    rw [hLocKey₁] at hGt hLt
    simp only [Bool.false_eq_true, ↓reduceIte] at hGt hLt
    cases it with
    | ext r b =>
        obtain ⟨k, s, hne, hs0, hs1, hOut, hk₁, _, _, _, _, _⟩ :=
          hExtItemSpec (locSlot X).1 r b hit
        rw [hk₁] at hGt hLt
        rcases hExtVsLoc (locSlot X).1 k s X hne hs0 hs1 hOut rfl with ⟨hL, _⟩ | ⟨hR, _⟩ <;> linarith
    | loc Y bY =>
        rw [hLocKey₁] at hGt hLt
        by_cases hYX : Y = X
        · subst hYX
          cases bY <;> simp only [Bool.false_eq_true, ↓reduceIte] at hGt hLt <;> linarith
        · have hY_c := hLocMemComp (locSlot X).1 Y bY hit
          have hSlotNe := hLocSlotInj Y X hYX
          have hkNe : (locSlot Y).2 ≠ (locSlot X).2 := by
            intro hkEq
            apply hSlotNe
            exact Prod.ext hY_c hkEq
          obtain ⟨_, _, hY_lo₁, hY_hi₁, _, _⟩ := hLocBounds Y
          have hYLeMax : (if bY then max (locP₁ Y) (locQ₁ Y) else min (locP₁ Y) (locQ₁ Y)) ≤
              max (locP₁ Y) (locQ₁ Y) := by cases bY <;> simp [min_le_max]
          have hYMinLe : min (locP₁ Y) (locQ₁ Y) ≤
              (if bY then max (locP₁ Y) (locQ₁ Y) else min (locP₁ Y) (locQ₁ Y)) := by
            cases bY <;> simp [min_le_max]
          rcases lt_or_gt_of_ne hkNe with hlt | hgt
          · have h1 : ((locSlot Y).2 : ℝ) + 1 ≤ ((locSlot X).2 : ℝ) := by exact_mod_cast hlt
            linarith
          · have h1 : ((locSlot X).2 : ℝ) + 1 ≤ ((locSlot Y).2 : ℝ) := by exact_mod_cast hgt
            linarith

  
  let rawEvsOf : List RawPolyCrossing → ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun crs c =>
    (List.range crs.length).flatMap (fun r =>
      match crs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else []))

  let crEventKeys : ℕ → RawPolyCrossing → List ℝ := fun c cr =>
    (if cr.cU == c then [(cr.kU : ℝ) + cr.sU] else []) ++
    (if cr.cO == c then [(cr.kO : ℝ) + cr.sO] else [])

  have hRawEvsFst : ∀ (L : List RawPolyCrossing) (c : ℕ),
      (rawEvsOf L c).map Prod.fst = L.flatMap (crEventKeys c) := by
    intro L c
    induction L using List.reverseRecOn with
    | nil => simp [rawEvsOf]
    | append_singleton xs x ih =>
        dsimp only [rawEvsOf]
        rw [List.length_append, List.length_singleton, List.range_succ,
          List.flatMap_append, List.map_append, List.flatMap_append]
        have hPre : ((List.range xs.length).flatMap (fun r =>
            match (xs ++ [x])[r]? with
            | none => []
            | some cr =>
                (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
                (if cr.cO == c then
                  [((cr.kO : ℝ) + cr.sO, r,
                    if cr.isPos then 3 else 1,
                    if cr.isPos then 1 else 3)]
                 else []))) = rawEvsOf xs c := by
          apply List.flatMap_congr
          intro r hr
          rw [List.mem_range] at hr
          rw [List.getElem?_append_left hr]
        rw [hPre, ih]
        congr 1
        simp only [List.flatMap_singleton, List.getElem?_append_right (le_refl xs.length),
          Nat.sub_self, List.getElem?_cons_zero, List.map_append]
        dsimp only [crEventKeys]
        congr 1 <;> split_ifs <;> rfl

  have hPolyEvLe_le : ∀ a b : ℝ × ℕ × ℕ × ℕ, polyEventLe a b = true → a.1 ≤ b.1 := by
    intro a b h
    by_cases h1 : a.1 = b.1
    · linarith
    · unfold polyEventLe at h
      rw [if_pos ((hDec _).mpr h1)] at h
      exact (hDec _).mp h

  have hPolyEvLe_total : ∀ a b : ℝ × ℕ × ℕ × ℕ, (polyEventLe a b || polyEventLe b a) = true := by
    intro a b
    unfold polyEventLe
    by_cases h1 : a.1 = b.1
    · have hne1 : @decide (a.1 ≠ b.1) (Classical.propDecidable _) = false :=
        (hDecF _).mpr (not_not.mpr h1)
      have hne2 : @decide (b.1 ≠ a.1) (Classical.propDecidable _) = false :=
        (hDecF _).mpr (not_not.mpr h1.symm)
      rw [hne1, hne2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : a.2.1 = b.2.1
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total a.2.2.1 b.2.2.1
      · have hb1 : (a.2.1 != b.2.1) = true := bne_iff_ne.mpr h2
        have hb2 : (b.2.1 != a.2.1) = true := bne_iff_ne.mpr (Ne.symm h2)
        simp only [hb1, hb2, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total a.2.1 b.2.1
    · have hb1 : @decide (a.1 ≠ b.1) (Classical.propDecidable _) = true := (hDec _).mpr h1
      have hb2 : @decide (b.1 ≠ a.1) (Classical.propDecidable _) = true := (hDec _).mpr (Ne.symm h1)
      rw [hb1, hb2]
      simp only [↓reduceIte, Bool.or_eq_true, hDec]
      exact le_total a.1 b.1

  have hPolyEvLe_trans : ∀ a b d : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true → polyEventLe b d = true → polyEventLe a d = true := by
    intro a b d hab hbd
    have h1 := hPolyEvLe_le a b hab
    have h2 := hPolyEvLe_le b d hbd
    by_cases had : a.1 = d.1
    · have hab_eq : a.1 = b.1 := by linarith
      have hbd_eq : b.1 = d.1 := by linarith
      unfold polyEventLe at hab hbd ⊢
      rw [if_neg (by intro hc; exact ((hDec _).mp hc) hab_eq)] at hab
      rw [if_neg (by intro hc; exact ((hDec _).mp hc) hbd_eq)] at hbd
      rw [if_neg (by intro hc; exact ((hDec _).mp hc) had)]
      by_cases h21_ab : a.2.1 = b.2.1 <;> by_cases h21_bd : b.2.1 = d.2.1
      · have h21_ad : a.2.1 = d.2.1 := h21_ab.trans h21_bd
        simp only [h21_ab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab
        simp only [h21_bd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbd
        simp [h21_ad, le_trans hab hbd]
      · have h21_ad : a.2.1 ≠ d.2.1 := by omega
        simp only [h21_ab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab
        rw [if_pos (bne_iff_ne.mpr h21_bd), decide_eq_true_eq] at hbd
        rw [if_pos (bne_iff_ne.mpr h21_ad), decide_eq_true_eq]
        omega
      · rw [if_pos (bne_iff_ne.mpr h21_ab), decide_eq_true_eq] at hab
        simp only [h21_bd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbd
        have h21_ad : a.2.1 ≠ d.2.1 := by omega
        rw [if_pos (bne_iff_ne.mpr h21_ad), decide_eq_true_eq]
        omega
      · rw [if_pos (bne_iff_ne.mpr h21_ab), decide_eq_true_eq] at hab
        rw [if_pos (bne_iff_ne.mpr h21_bd), decide_eq_true_eq] at hbd
        have h21_ad : a.2.1 ≠ d.2.1 := by omega
        rw [if_pos (bne_iff_ne.mpr h21_ad), decide_eq_true_eq]
        omega
    · unfold polyEventLe
      rw [if_pos ((hDec _).mpr had), hDec]
      linarith

  have hPerm6 : ∀ (A₁ A₂ A₃ A₄ A₅ A₆ : List (ℝ × ℕ × ℕ × ℕ)),
      ((A₁ ++ A₂) ++ (A₃ ++ A₄) ++ (A₅ ++ A₆)).Perm
        ((A₂ ++ A₄) ++ (A₁ ++ A₆) ++ (A₃ ++ A₅)) := by
    intro A₁ A₂ A₃ A₄ A₅ A₆
    have p1 : (A₁ ++ A₂).Perm (A₂ ++ A₁) := List.perm_append_comm
    have p2 : ((A₁ ++ A₂) ++ (A₃ ++ A₄)).Perm (A₂ ++ (A₁ ++ (A₃ ++ A₄))) := by
      simpa [List.append_assoc] using p1.append (List.Perm.refl (A₃ ++ A₄))
    have p3 : (A₁ ++ (A₃ ++ A₄)).Perm ((A₃ ++ A₄) ++ A₁) := List.perm_append_comm
    have p4 : (A₃ ++ A₄).Perm (A₄ ++ A₃) := List.perm_append_comm
    have p5 : ((A₁ ++ A₂) ++ (A₃ ++ A₄)).Perm ((A₂ ++ A₄) ++ (A₃ ++ A₁)) := by
      have q1 := p2.trans ((List.Perm.refl A₂).append p3)
      have q2 := q1.trans ((List.Perm.refl A₂).append (p4.append (List.Perm.refl A₁)))
      simpa [List.append_assoc] using q2
    have p6 : (A₅ ++ A₆).Perm (A₆ ++ A₅) := List.perm_append_comm
    have p7 : ((A₁ ++ A₂) ++ (A₃ ++ A₄) ++ (A₅ ++ A₆)).Perm
        ((A₂ ++ A₄) ++ ((A₃ ++ A₁) ++ (A₆ ++ A₅))) := by
      simpa [List.append_assoc] using p5.append p6
    have p8 : ((A₃ ++ A₁) ++ (A₆ ++ A₅)).Perm ((A₁ ++ A₆) ++ (A₃ ++ A₅)) := by
      have r1 : (A₃ ++ (A₁ ++ A₆)).Perm ((A₁ ++ A₆) ++ A₃) := List.perm_append_comm
      simpa [List.append_assoc] using r1.append (List.Perm.refl A₅)
    simpa [List.append_assoc] using p7.trans ((List.Perm.refl (A₂ ++ A₄)).append p8)

  have hPairSwap : ∀ (cond : Bool) (p q_val : ℝ) (e₁ e₂ : ℕ × ℕ × ℕ) (f : Bool),
      p ≠ q_val →
      f = @decide (p < q_val) (Classical.propDecidable _) →
      ((if cond then [(p, e₁)] else []) ++ (if cond then [(q_val, e₂)] else [])).Perm
        (if cond then
          [(min p q_val, if f then e₁ else e₂), (max p q_val, if f then e₂ else e₁)]
         else []) := by
    intro cond p q_val e₁ e₂ f hpq_ne hf
    cases cond with
    | false => simp
    | true =>
        simp only [↓reduceIte, List.singleton_append]
        by_cases hpq : p < q_val
        · have hf_true : f = true := hf.trans ((hDec _).mpr hpq)
          rw [hf_true, min_eq_left (le_of_lt hpq), max_eq_right (le_of_lt hpq)]
          simp
        · have hqp : q_val < p := lt_of_le_of_ne (not_lt.mp hpq) hpq_ne.symm
          have hf_false : f = false := hf.trans ((hDecF _).mpr hpq)
          rw [hf_false, min_eq_right (le_of_lt hqp), max_eq_left (le_of_lt hqp)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.Perm.swap (q_val, e₂) (p, e₁) []

  have hSingleSide : ∀ (polys : List (List R3)) (ext : List RawPolyCrossing)
      (crTM crTB crMB : RawPolyCrossing) (posTM posTB posMB fT fM fB : Bool),
      RegularCrossingCatalog polys →
      (ext ++ [crTM, crTB, crMB]).Nodup →
      (∀ cr, cr ∈ ext ++ [crTM, crTB, crMB] ↔ cr ∈ rawPolyCrossings polys) →
      (crTM.cO = T.ckT.1 ∧ crTM.cU = T.ckM.1 ∧
       crTB.cO = T.ckT.1 ∧ crTB.cU = T.ckB.1 ∧
       crMB.cO = T.ckM.1 ∧ crMB.cU = T.ckB.1) →
      ext.map (fun cr => (cr.cU, cr.cO)) = extComps →
      ext.map RawPolyCrossing.isPos = extPos →
      (crTM.isPos = posTM ∧ crTB.isPos = posTB ∧ crMB.isPos = posMB) →
      ((crTM.kO : ℝ) + crTM.sO ≠ (crTB.kO : ℝ) + crTB.sO ∧
       (crTM.kU : ℝ) + crTM.sU ≠ (crMB.kO : ℝ) + crMB.sO ∧
       (crTB.kU : ℝ) + crTB.sU ≠ (crMB.kU : ℝ) + crMB.sU) →
      (fT = @decide ((crTM.kO : ℝ) + crTM.sO < (crTB.kO : ℝ) + crTB.sO) (Classical.propDecidable _) ∧
       fM = @decide ((crTM.kU : ℝ) + crTM.sU < (crMB.kO : ℝ) + crMB.sO) (Classical.propDecidable _) ∧
       fB = @decide ((crTB.kU : ℝ) + crTB.sU < (crMB.kU : ℝ) + crMB.sU) (Classical.propDecidable _)) →
      let can := ext ++ [crTM, crTB, crMB]
      let key := sideKey ext crTM crTB crMB
      (∀ c < polys.length, ((rawItems c).map key).Nodup) ∧
      (∀ c < polys.length, ∀ items : List R3CompItem,
        items.Perm (rawItems c) →
        List.Pairwise (fun a b => key a < key b) items →
        (compCrossingEvents can c).map Prod.snd =
          items.map (r3ItemPortTriple extPos posTM posTB posMB fT fM fB)) := by
    intro polys ext crTM crTB crMB posTM posTB posMB fT fM fB
      hCat hCanNd hCanMem hSlots hExtCompsEq hExtPosEq hPosEq hNe hFEq
    let can := ext ++ [crTM, crTB, crMB]
    let key := sideKey ext crTM crTB crMB
    let eval : R3CompItem → ℝ × ℕ × ℕ × ℕ :=
      fun it => (key it, r3ItemPortTriple extPos posTM posTB posMB fT fM fB it)
    have hCanPerm : can.Perm (rawPolyCrossings polys) :=
      (List.perm_ext_iff_of_nodup hCanNd hCat.1).mpr hCanMem
    have hN0_comps : extComps.length = ext.length := by
      rw [← hExtCompsEq, List.length_map]
    have hN0_pos : extPos.length = ext.length := by
      rw [← hExtPosEq, List.length_map]

    have hRawEvPerm : ∀ c : ℕ, (rawEvsOf can c).Perm ((rawItems c).map eval) := by
      intro c
      have hCanLen : can.length = ext.length + 3 := by simp [can]
      have hRange3 : List.range (ext.length + 3) =
          List.range ext.length ++ [ext.length, ext.length + 1, ext.length + 2] := by
        rw [show ext.length + 3 = (ext.length + 2) + 1 by omega, List.range_succ,
          show ext.length + 2 = (ext.length + 1) + 1 by omega, List.range_succ,
          List.range_succ, List.append_assoc, List.append_assoc]
        rfl
      dsimp only [rawEvsOf]
      rw [hCanLen, hRange3, List.flatMap_append]
      have hExtEq : ((List.range ext.length).flatMap (fun r =>
          match can[r]? with
          | none => []
          | some cr =>
              (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == c then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else []))) = (rawExtOf c).map eval := by
        dsimp only [rawExtOf]
        rw [hN0_comps, List.map_flatMap]
        apply List.flatMap_congr
        intro r hr
        rw [List.mem_range] at hr
        have hCanGet : can[r]? = some (ext[r]'hr) := by
          dsimp only [can]
          rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
        have hExtGet : ext[r]? = some (ext[r]'hr) := List.getElem?_eq_getElem hr
        have hPairGet : extComps.getD r (0, 0) = ((ext[r]'hr).cU, (ext[r]'hr).cO) := by
          rw [← hExtCompsEq, List.getD_eq_getElem _ (0, 0) (by simpa using hr)]
          simp
        have hPosGet : extPos.getD r true = (ext[r]'hr).isPos := by
          rw [← hExtPosEq, List.getD_eq_getElem _ true (by simpa using hr)]
          simp
        rw [hCanGet, hPairGet, List.map_append]
        dsimp only
        congr 1
        · by_cases hcU : ((ext[r]'hr).cU == c) = true
          · rw [if_pos hcU, if_pos hcU]
            dsimp only [List.map, eval, key, sideKey, r3ItemPortTriple]
            rw [hExtGet]
          · rw [if_neg hcU, if_neg hcU]
            rfl
        · by_cases hcO : ((ext[r]'hr).cO == c) = true
          · rw [if_pos hcO, if_pos hcO]
            dsimp only [List.map, eval, key, sideKey, r3ItemPortTriple]
            rw [hExtGet, hPosGet]
          · rw [if_neg hcO, if_neg hcO]
            rfl

      have hGet0 : can[ext.length]? = some crTM := by
        dsimp only [can]
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      have hGet1 : can[ext.length + 1]? = some crTB := by
        dsimp only [can]
        rw [List.getElem?_append_right (by omega), show ext.length + 1 - ext.length = 1 by omega]
        rfl
      have hGet2 : can[ext.length + 2]? = some crMB := by
        dsimp only [can]
        rw [List.getElem?_append_right (by omega), show ext.length + 2 - ext.length = 2 by omega]
        rfl

      rcases hSlots with ⟨hTM_O, hTM_U, hTB_O, hTB_U, hMB_O, hMB_U⟩
      rcases hPosEq with ⟨hpTM, hpTB, hpMB⟩
      rcases hNe with ⟨hneT, hneM, hneB⟩
      rcases hFEq with ⟨hfT_eq, hfM_eq, hfB_eq⟩

      let eTM_O : ℕ × ℕ × ℕ := (ext.length, if posTM then 3 else 1, if posTM then 1 else 3)
      let eTB_O : ℕ × ℕ × ℕ := (ext.length + 1, if posTB then 3 else 1, if posTB then 1 else 3)
      let eTM_U : ℕ × ℕ × ℕ := (ext.length, 0, 2)
      let eMB_O : ℕ × ℕ × ℕ := (ext.length + 2, if posMB then 3 else 1, if posMB then 1 else 3)
      let eTB_U : ℕ × ℕ × ℕ := (ext.length + 1, 0, 2)
      let eMB_U : ℕ × ℕ × ℕ := (ext.length + 2, 0, 2)

      let A₁ := if T.ckM.1 == c then [((crTM.kU : ℝ) + crTM.sU, eTM_U)] else []
      let A₂ := if T.ckT.1 == c then [((crTM.kO : ℝ) + crTM.sO, eTM_O)] else []
      let A₃ := if T.ckB.1 == c then [((crTB.kU : ℝ) + crTB.sU, eTB_U)] else []
      let A₄ := if T.ckT.1 == c then [((crTB.kO : ℝ) + crTB.sO, eTB_O)] else []
      let A₅ := if T.ckB.1 == c then [((crMB.kU : ℝ) + crMB.sU, eMB_U)] else []
      let A₆ := if T.ckM.1 == c then [((crMB.kO : ℝ) + crMB.sO, eMB_O)] else []

      have hLocExpand : ([ext.length, ext.length + 1, ext.length + 2].flatMap (fun r =>
          match can[r]? with
          | none => []
          | some cr =>
              (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == c then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else []))) = (A₁ ++ A₂) ++ (A₃ ++ A₄) ++ (A₅ ++ A₆) := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hGet0, hGet1, hGet2,
          hTM_O, hTM_U, hTB_O, hTB_U, hMB_O, hMB_U, hpTM, hpTB, hpMB, List.append_assoc]
        rfl

      have hLocT_eq : (if T.ckT.1 == c then
          [(min ((crTM.kO : ℝ) + crTM.sO) ((crTB.kO : ℝ) + crTB.sO),
              if fT then eTM_O else eTB_O),
           (max ((crTM.kO : ℝ) + crTM.sO) ((crTB.kO : ℝ) + crTB.sO),
              if fT then eTB_O else eTM_O)]
         else []) =
          (if T.ckT.1 == c then [R3CompItem.loc .T false, R3CompItem.loc .T true] else []).map eval := by
        by_cases hcT : (T.ckT.1 == c) = true
        · cases h_fT : fT <;>
            simp [hcT, eval, key, sideKey, r3ItemPortTriple, hN0_pos, eTM_O, eTB_O, h_fT]
        · simp [hcT]

      have hLocM_eq : (if T.ckM.1 == c then
          [(min ((crTM.kU : ℝ) + crTM.sU) ((crMB.kO : ℝ) + crMB.sO),
              if fM then eTM_U else eMB_O),
           (max ((crTM.kU : ℝ) + crTM.sU) ((crMB.kO : ℝ) + crMB.sO),
              if fM then eMB_O else eTM_U)]
         else []) =
          (if T.ckM.1 == c then [R3CompItem.loc .M false, R3CompItem.loc .M true] else []).map eval := by
        by_cases hcM : (T.ckM.1 == c) = true
        · cases h_fM : fM <;>
            simp [hcM, eval, key, sideKey, r3ItemPortTriple, hN0_pos, eTM_U, eMB_O, h_fM]
        · simp [hcM]

      have hLocB_eq : (if T.ckB.1 == c then
          [(min ((crTB.kU : ℝ) + crTB.sU) ((crMB.kU : ℝ) + crMB.sU),
              if fB then eTB_U else eMB_U),
           (max ((crTB.kU : ℝ) + crTB.sU) ((crMB.kU : ℝ) + crMB.sU),
              if fB then eMB_U else eTB_U)]
         else []) =
          (if T.ckB.1 == c then [R3CompItem.loc .B false, R3CompItem.loc .B true] else []).map eval := by
        by_cases hcB : (T.ckB.1 == c) = true
        · cases h_fB : fB <;>
            simp [hcB, eval, key, sideKey, r3ItemPortTriple, hN0_pos, eTB_U, eMB_U, h_fB]
        · simp [hcB]

      have hLocPerm : ((A₁ ++ A₂) ++ (A₃ ++ A₄) ++ (A₅ ++ A₆)).Perm ((rawLocOf c).map eval) := by
        have pReg := hPerm6 A₁ A₂ A₃ A₄ A₅ A₆
        have pT := hPairSwap (T.ckT.1 == c) _ _ eTM_O eTB_O fT hneT hfT_eq
        have pM := hPairSwap (T.ckM.1 == c) _ _ eTM_U eMB_O fM hneM hfM_eq
        have pB := hPairSwap (T.ckB.1 == c) _ _ eTB_U eMB_U fB hneB hfB_eq
        rw [hLocT_eq] at pT
        rw [hLocM_eq] at pM
        rw [hLocB_eq] at pB
        have pTMB := (pT.append pM).append pB
        dsimp only [rawLocOf]
        rw [List.map_append, List.map_append]
        exact pReg.trans pTMB

      rw [hExtEq, hLocExpand]
      dsimp only [rawItems]
      rw [List.map_append]
      exact (List.Perm.refl _).append hLocPerm

    have hCanFstNd_and_Strict : ∀ c < polys.length,
        ((compCrossingEvents can c).map Prod.fst).Nodup ∧
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents can c) := by
      intro c hc
      have hEvCrsPW : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1)
          (compCrossingEvents (rawPolyCrossings polys) c) := hCat.2.2.2.2 c hc
      have hCrsFstNd : ((compCrossingEvents (rawPolyCrossings polys) c).map Prod.fst).Nodup := by
        rw [List.Nodup, List.pairwise_map]
        exact hEvCrsPW.imp (fun h => ne_of_lt h)
      have hEvCanPermRaw : (compCrossingEvents can c).Perm (rawEvsOf can c) :=
        List.mergeSort_perm _ _
      have hEvCrsPermRaw : (compCrossingEvents (rawPolyCrossings polys) c).Perm
          (rawEvsOf (rawPolyCrossings polys) c) :=
        List.mergeSort_perm _ _
      have hFstPerm : ((compCrossingEvents can c).map Prod.fst).Perm
          ((compCrossingEvents (rawPolyCrossings polys) c).map Prod.fst) := by
        have p1 := hEvCanPermRaw.map Prod.fst
        rw [hRawEvsFst can c] at p1
        have p2 : (can.flatMap (crEventKeys c)).Perm
            ((rawPolyCrossings polys).flatMap (crEventKeys c)) := by
          have hPermFlat : ∀ {L₁ L₂ : List RawPolyCrossing}, L₁.Perm L₂ →
              (L₁.flatMap (crEventKeys c)).Perm (L₂.flatMap (crEventKeys c)) := by
            intro L₁ L₂ hp
            induction hp with
            | nil => simp
            | cons x _ ih =>
                simp only [List.flatMap_cons]
                exact (List.Perm.refl _).append ih
            | swap x y l =>
                simp only [List.flatMap_cons, ← List.append_assoc]
                exact List.perm_append_comm.append (List.Perm.refl _)
            | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          exact hPermFlat hCanPerm
        have p3 := (hEvCrsPermRaw.map Prod.fst).symm
        rw [hRawEvsFst (rawPolyCrossings polys) c] at p3
        exact (p1.trans p2).trans p3
      have hCanFstNd : ((compCrossingEvents can c).map Prod.fst).Nodup :=
        hFstPerm.nodup_iff.mpr hCrsFstNd
      have hPW_le : List.Pairwise (fun a b => a.1 ≤ b.1) (compCrossingEvents can c) := by
        have hms : List.Pairwise (fun a b => polyEventLe a b = true)
            ((rawEvsOf can c).mergeSort polyEventLe) :=
          List.pairwise_mergeSort hPolyEvLe_trans hPolyEvLe_total (rawEvsOf can c)
        exact hms.imp (fun h => hPolyEvLe_le _ _ h)
      have hPW_ne : List.Pairwise (fun a b => a.1 ≠ b.1) (compCrossingEvents can c) :=
        List.pairwise_map.mp hCanFstNd
      exact ⟨hCanFstNd, (hPW_le.and hPW_ne).imp (fun h => lt_of_le_of_ne h.1 h.2)⟩

    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨hCanFstNd, _⟩ := hCanFstNd_and_Strict c hc
      have hEvPermEval : (compCrossingEvents can c).Perm ((rawItems c).map eval) :=
        (List.mergeSort_perm _ _).trans (hRawEvPerm c)
      have hFstEval : ((rawItems c).map eval).map Prod.fst = (rawItems c).map key := by
        rw [List.map_map]
        rfl
      have hPermKey : ((compCrossingEvents can c).map Prod.fst).Perm ((rawItems c).map key) := by
        simpa [hFstEval] using hEvPermEval.map Prod.fst
      exact hPermKey.nodup_iff.mp hCanFstNd
    · intro c hc items hItPerm hItPW
      obtain ⟨_, hCanStrict⟩ := hCanFstNd_and_Strict c hc
      have hEvPermItems : (compCrossingEvents can c).Perm (items.map eval) :=
        ((List.mergeSort_perm _ _).trans (hRawEvPerm c)).trans (hItPerm.symm.map eval)
      have hItemsStrict : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (items.map eval) :=
        List.pairwise_map.mpr hItPW
      have hEvEq : compCrossingEvents can c = items.map eval :=
        List.Perm.eq_of_pairwise
          (fun _ _ _ _ h1 h2 => False.elim (lt_asymm h1 h2))
          hCanStrict hItemsStrict hEvPermItems
      rw [hEvEq, List.map_map]
      rfl

  
  have hSlots₁ :
      T.crTM₁.cO = T.ckT.1 ∧ T.crTM₁.cU = T.ckM.1 ∧
      T.crTB₁.cO = T.ckT.1 ∧ T.crTB₁.cU = T.ckB.1 ∧
      T.crMB₁.cO = T.ckM.1 ∧ T.crMB₁.cU = T.ckB.1 :=
    ⟨congrArg Prod.fst hTM₁_O, congrArg Prod.fst hTM₁_U,
     congrArg Prod.fst hTB₁_O, congrArg Prod.fst hTB₁_U,
     congrArg Prod.fst hMB₁_O, congrArg Prod.fst hMB₁_U⟩

  obtain ⟨hKey₁Nd, hSide₁Ev⟩ := hSingleSide polys₁ ext₁ T.crTM₁ T.crTB₁ T.crMB₁
    T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos (r3F_T1 T) (r3F_M1 T) (r3F_B1 T)
    hCat₁ hCan₁_nd hCan₁_mem hSlots₁ rfl rfl ⟨rfl, rfl, rfl⟩
    ⟨hSlabT.2.2.1, hSlabM.2.2.1, hSlabB.2.2.1⟩ ⟨rfl, rfl, rfl⟩

  have hItemsLen : itemsList.length = polys₁.length := by
    simp [itemsList]

  have hItemsGetD : ∀ c < polys₁.length, itemsList.getD c [] = sortedItems c := by
    intro c hc
    have hc' : c < itemsList.length := hItemsLen.symm ▸ hc
    rw [List.getD_eq_getElem _ [] hc']
    simp [itemsList]

  have hSortPerm : ∀ c : ℕ, (sortedItems c).Perm (rawItems c) :=
    fun c => List.mergeSort_perm _ _

  have hKey₁Le_trans : ∀ a b d : R3CompItem,
      @decide (key₁ a ≤ key₁ b) (Classical.propDecidable _) = true →
      @decide (key₁ b ≤ key₁ d) (Classical.propDecidable _) = true →
      @decide (key₁ a ≤ key₁ d) (Classical.propDecidable _) = true := by
    intro a b d hab hbd
    exact (hDec _).mpr (le_trans ((hDec _).mp hab) ((hDec _).mp hbd))

  have hKey₁Le_total : ∀ a b : R3CompItem,
      (@decide (key₁ a ≤ key₁ b) (Classical.propDecidable _) ||
       @decide (key₁ b ≤ key₁ a) (Classical.propDecidable _)) = true := by
    intro a b
    rw [Bool.or_eq_true, hDec, hDec]
    exact le_total (key₁ a) (key₁ b)

  have hSortPW₁ : ∀ c < polys₁.length,
      List.Pairwise (fun a b => key₁ a < key₁ b) (sortedItems c) := by
    intro c hc
    have hPW_le : List.Pairwise (fun a b => key₁ a ≤ key₁ b) (sortedItems c) := by
      have hms := List.pairwise_mergeSort hKey₁Le_trans hKey₁Le_total (rawItems c)
      exact hms.imp (fun h => (hDec _).mp h)
    have hNd : ((sortedItems c).map key₁).Nodup :=
      ((hSortPerm c).map key₁).nodup_iff.mpr (hKey₁Nd c hc)
    have hPW_ne : List.Pairwise (fun a b => key₁ a ≠ key₁ b) (sortedItems c) :=
      List.pairwise_map.mp hNd
    exact (hPW_le.and hPW_ne).imp (fun h => lt_of_le_of_ne h.1 h.2)

  have hSortPW₂ : ∀ c < polys₁.length,
      List.Pairwise (fun a b => key₂ a < key₂ b) (sortedItems c) := by
    intro c hc
    apply (hSortPW₁ c hc).imp_of_mem
    intro a b ha hb hlt
    exact (hKeyOrdEquiv c hc a ((hSortPerm c).subset ha) b ((hSortPerm c).subset hb)).mp hlt

  have hTableSpec : R3ItemTableSpec extComps extPos T.ckT.1 T.ckM.1 T.ckB.1 itemsList := by
    refine ⟨by simp [extComps, extPos], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pair hpair
      dsimp only [extComps] at hpair
      rw [List.mem_map] at hpair
      rcases hpair with ⟨cr, hcr, rfl⟩
      have hcr_crs := ((hMemExt₁ cr).mp hcr).1
      have hcat := hCat₁.2.1 cr hcr_crs
      rw [hItemsLen]
      exact ⟨hcat.1, hcat.2.2.1⟩
    · rw [hItemsLen]; exact hSlabT.1
    · rw [hItemsLen]; exact hSlabM.1
    · rw [hItemsLen]; exact hSlabB.1
    · intro c hc
      rw [hItemsLen] at hc
      rw [hItemsGetD c hc]
      exact hSortPerm c
    · have hAdjSpec : ∀ Y : R3StrandId,
          let cY := (locSlot Y).1
          ∃ idx : ℕ, ∃ h1 : idx + 1 < (itemsList.getD cY []).length,
            (itemsList.getD cY [])[idx]'(Nat.lt_of_succ_lt h1) = R3CompItem.loc Y false ∧
            (itemsList.getD cY [])[idx + 1]'h1 = R3CompItem.loc Y true := by
        intro Y
        let cY := (locSlot Y).1
        have hcY : cY < polys₁.length := (hLocSlab Y).1
        have hL : itemsList.getD cY [] = sortedItems cY := hItemsGetD cY hcY
        have hGetElemEq : ∀ {L₁ L₂ : List R3CompItem} (hEq : L₁ = L₂) (n : ℕ)
            (hn : n < L₁.length) (hn' : n < L₂.length), L₁[n]'hn = L₂[n]'hn' := by
          intro L₁ L₂ hEq n hn hn'
          subst hEq
          rfl
        have hMem0_raw : R3CompItem.loc Y false ∈ rawItems cY := by
          dsimp only [rawItems, rawLocOf]
          rw [List.mem_append]
          right
          cases Y <;> simp [cY, locSlot]
        have hMem1_raw : R3CompItem.loc Y true ∈ rawItems cY := by
          dsimp only [rawItems, rawLocOf]
          rw [List.mem_append]
          right
          cases Y <;> simp [cY, locSlot]
        have hMem0 : R3CompItem.loc Y false ∈ sortedItems cY :=
          (hSortPerm cY).mem_iff.mpr hMem0_raw
        have hMem1 : R3CompItem.loc Y true ∈ sortedItems cY :=
          (hSortPerm cY).mem_iff.mpr hMem1_raw
        rw [List.mem_iff_getElem] at hMem0 hMem1
        rcases hMem0 with ⟨idx₀, hidx₀, hGet₀⟩
        rcases hMem1 with ⟨idx₁, hidx₁, hGet₁⟩
        obtain ⟨hLt01, hNoMid⟩ := hGap Y
        have hPW_get := List.pairwise_iff_getElem.mp (hSortPW₁ cY hcY)
        have hIdxLt : idx₀ < idx₁ := by
          rcases lt_trichotomy idx₀ idx₁ with hlt | rfl | hgt
          · exact hlt
          · rw [← hGet₀, hGet₁] at hLt01
            exact False.elim (lt_irrefl _ hLt01)
          · have hRev := hPW_get idx₁ idx₀ hidx₁ hidx₀ hgt
            rw [hGet₀, hGet₁] at hRev
            exact False.elim (lt_asymm hLt01 hRev)
        have hAdj : idx₁ = idx₀ + 1 := by
          by_contra hne
          have hMidLt : idx₀ + 1 < idx₁ := by omega
          have hMidLen : idx₀ + 1 < (sortedItems cY).length := Nat.lt_trans hMidLt hidx₁
          let mid := (sortedItems cY)[idx₀ + 1]'hMidLen
          have hMidMem : mid ∈ rawItems cY :=
            (hSortPerm cY).subset (List.getElem_mem hMidLen)
          have h1 := hPW_get idx₀ (idx₀ + 1) hidx₀ hMidLen (Nat.lt_succ_self idx₀)
          have h2 := hPW_get (idx₀ + 1) idx₁ hMidLen hidx₁ hMidLt
          rw [hGet₀] at h1
          rw [hGet₁] at h2
          exact hNoMid mid hMidMem ⟨h1, h2⟩
        subst hAdj
        have h1_len : idx₀ + 1 < (itemsList.getD cY []).length := by
          rw [hL]
          exact hidx₁
        exact ⟨idx₀, h1_len,
          (hGetElemEq hL idx₀ _ hidx₀).trans hGet₀,
          (hGetElemEq hL (idx₀ + 1) h1_len hidx₁).trans hGet₁⟩
      intro X
      cases X
      · exact hAdjSpec .T
      · exact hAdjSpec .M
      · exact hAdjSpec .B

  have hEvs₁_eq :
      (List.range polys₁.length).map (fun c => (compCrossingEvents can₁ c).map Prod.snd) =
        itemsList.map (fun items => items.map
          (r3ItemPortTriple extPos T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
            (r3F_T1 T) (r3F_M1 T) (r3F_B1 T))) := by
    dsimp only [itemsList]
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    exact hSide₁Ev c hc (sortedItems c) (hSortPerm c) (hSortPW₁ c hc)

  have hShiftSlotComp : ∀ {ck : ℕ × ℕ} {c k₂ : ℕ},
      IsR3ShiftedSlot i.val m ck c k₂ → c = ck.1 := by
    intro ck c k₂ h
    unfold IsR3ShiftedSlot at h
    split_ifs at h with hEq
    · rw [h.1, hEq]
    · exact h.1

  have hSlots₂ :
      T.crTM₂.cO = T.ckT.1 ∧ T.crTM₂.cU = T.ckM.1 ∧
      T.crTB₂.cO = T.ckT.1 ∧ T.crTB₂.cU = T.ckB.1 ∧
      T.crMB₂.cO = T.ckM.1 ∧ T.crMB₂.cU = T.ckB.1 :=
    ⟨hShiftSlotComp hShTM_O, hShiftSlotComp hShTM_U,
     hShiftSlotComp hShTB_O, hShiftSlotComp hShTB_U,
     hShiftSlotComp hShMB_O, hShiftSlotComp hShMB_U⟩

  have hExtComps₂ : ext₂.map (fun cr => (cr.cU, cr.cO)) = extComps := by
    dsimp only [ext₂, extComps]
    rw [List.map_map]
    rfl

  obtain ⟨_, hSide₂Ev⟩ := hSingleSide polys₂ ext₂ T.crTM₂ T.crTB₂ T.crMB₂
    T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
    (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T))
    hCat₂ hCan₂_nd hCan₂_mem hSlots₂ hExtComps₂ hExtPos₂
    ⟨hPosTM, hPosTB, hPosMB⟩
    ⟨hSlabT.2.2.2.1, hSlabM.2.2.2.1, hSlabB.2.2.2.1⟩
    ⟨hSlabT.2.2.2.2.1.symm, hSlabM.2.2.2.2.1.symm, hSlabB.2.2.2.2.1.symm⟩

  have hEvs₂_eq :
      (List.range polys₂.length).map (fun c => (compCrossingEvents can₂ c).map Prod.snd) =
        itemsList.map (fun items => items.map
          (r3ItemPortTriple extPos T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
            (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T)))) := by
    rw [← hPolysLen]
    dsimp only [itemsList]
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    exact hSide₂Ev c (hPolysLen ▸ hc) (sortedItems c) (hSortPerm c) (hSortPW₂ c hc)

  exact ⟨ext₁, ext₂, itemsList,
    hCan₁_nd, hCan₁_mem, hCan₂_nd, hCan₂_mem,
    hExtLen, hCan₁_pos, hCan₂_pos, hExtCC,
    hItemsLen, hTableSpec, hEvs₁_eq, hEvs₂_eq⟩


theorem r3_item_table_to_arc_and_surf_sync (scs : List ℕ) (extComps : List (ℕ × ℕ)) (extPos : List Bool)
    (posTM posTB posMB : Bool) (cT cM cB : ℕ)
    (itemsList : List (List R3CompItem))
    (hSpec : R3ItemTableSpec extComps extPos cT cM cB itemsList) :
    ∃ (baseCr : PlanarDiagram) (baseSc : List ℕ)
      (aT aM aB mT mM mB bT bM bB : ℕ),
      baseCr.length = extPos.length ∧
      baseSc.length = 4 * extPos.length ∧
      List.Nodup [aT, aM, aB] ∧
      List.Nodup [bT, bM, bB] ∧
      List.Nodup [mT, mM, mB] ∧
      (∀ m ∈ [mT, mM, mB],
        m ∉ diagramAllArcsFlat baseCr ∧
        m ∉ [aT, aM, aB, bT, bM, bB]) ∧
      ∀ (fT fM fB : Bool),
        let allPos := extPos ++ [posTM, posTB, posMB]
        let evTriples := itemsList.map (fun items =>
          items.map (r3ItemPortTriple extPos posTM posTB posMB fT fM fB))
        let dummyBase : CheckerboardLink :=
          { crossings := baseCr
            numFree := 0
            cornerColor := []
            freeRightColor := []
            numSecondComps := 0
            portSurfComp := baseSc
            freeSurfComp := [] }
        let side := mkRawR3Side dummyBase posTM posTB posMB fT fM fB
          aT aM aB mT mM mB bT bM bB false
          (scs.getD cT 0) (scs.getD cM 0) (scs.getD cB 0)
        r3BuildCrossingsAndSurf scs allPos evTriples = (side.crossings, side.portSurfComp) :=
by
  rcases hSpec with ⟨hExtLen, hExtBounds, hcT, hcM, hcB, hPerm, hConsec⟩
  let C := itemsList.length
  let n₀ := extPos.length

  
  
  
  have flatMap_congr_mem : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro α β l f g h
    induction l with
    | nil => rfl
    | cons a tl ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at h
        simp only [List.flatMap_cons, h.1, ih h.2]

  have perm_flatMap_of_forall : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, (f x).Perm (g x)) → (l.flatMap f).Perm (l.flatMap g) := by
    intro α β l f g h
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at h
        rw [List.flatMap_cons, List.flatMap_cons]
        exact h.1.append (ih h.2)

  have range_map_getD_self : ∀ {α : Type} (xs : List α) (d : α),
      (List.range xs.length).map (fun idx => xs.getD idx d) = xs := by
    intro α xs d
    apply List.ext_getElem (by simp)
    intro i _ hi2
    simp [List.getD, List.getElem?_eq_getElem hi2]

  have range_map_getD_rot_perm : ∀ {α : Type} (xs : List α) (d : α),
      ((List.range xs.length).map (fun idx => xs.getD ((idx + 1) % xs.length) d)).Perm xs := by
    intro α xs d
    cases xs with
    | nil => simp
    | cons hd tl =>
        have hlen : (hd :: tl).length = tl.length + 1 := rfl
        rw [hlen, List.range_succ, List.map_append]
        have h1 : (List.range tl.length).map
            (fun idx => (hd :: tl).getD ((idx + 1) % (tl.length + 1)) d) = tl := by
          have hcong : (List.range tl.length).map
              (fun idx => (hd :: tl).getD ((idx + 1) % (tl.length + 1)) d) =
              (List.range tl.length).map (fun idx => tl.getD idx d) := by
            apply List.map_congr_left
            intro idx hidx
            have hlt : idx + 1 < tl.length + 1 := Nat.succ_lt_succ (List.mem_range.mp hidx)
            rw [Nat.mod_eq_of_lt hlt]
            simp [List.getD]
          rw [hcong, range_map_getD_self]
        have h2 : [tl.length].map
            (fun idx => (hd :: tl).getD ((idx + 1) % (tl.length + 1)) d) = [hd] := by
          simp [Nat.mod_self, List.getD]
        rw [h1, h2]
        exact @List.perm_append_comm _ tl [hd]

  have range_flatMap_beq_eq : ∀ {α : Type} (M x₀ : ℕ) (v : List α),
      x₀ < M → (List.range M).flatMap (fun c => if x₀ == c then v else []) = v := by
    intro α M x₀ v hx
    induction M with
    | zero => omega
    | succ M' ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        by_cases hlt : x₀ < M'
        · have hne : (x₀ == M') = false := beq_false_of_ne (by omega)
          rw [ih hlt, hne]
          simp
        · have heq : x₀ = M' := by omega
          subst heq
          have hzero : (List.range x₀).flatMap (fun c => if x₀ == c then v else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro c hc
            have hc_lt : c < x₀ := List.mem_range.mp hc
            have hne : (x₀ == c) = false := beq_false_of_ne (by omega)
            simp [hne]
          rw [hzero]
          simp

  have flatMap_comm_perm : ∀ {α β γ : Type} (xs : List α) (ys : List β) (H : α → β → List γ),
      (xs.flatMap (fun x => ys.flatMap (fun y => H x y))).Perm
        (ys.flatMap (fun y => xs.flatMap (fun x => H x y))) := by
    intro α β γ xs ys H
    induction xs with
    | nil =>
        have hnil : ys.flatMap (fun _ => ([] : List γ)) = [] := by simp
        simp [hnil]
    | cons a tl ih =>
        simp only [List.flatMap_cons]
        exact ((List.Perm.refl _).append ih).trans
          (List.flatMap_append_perm ys (fun y => H a y)
            (fun y => tl.flatMap (fun x => H x y)))

  
  
  
  let steps : List (ℕ × R3CompItem × R3CompItem) :=
    (List.range C).flatMap (fun c =>
      let items := itemsList.getD c []
      (List.range items.length).map (fun idx =>
        (c, items.getD idx (.ext 0 false),
         items.getD ((idx + 1) % items.length) (.ext 0 false))))
  let extItems : List R3CompItem :=
    (List.range n₀).flatMap (fun r => [R3CompItem.ext r false, R3CompItem.ext r true])
  let loc6 : List R3CompItem :=
    [R3CompItem.loc .T false, R3CompItem.loc .T true,
     R3CompItem.loc .M false, R3CompItem.loc .M true,
     R3CompItem.loc .B false, R3CompItem.loc .B true]
  let canon : List R3CompItem := extItems ++ loc6
  let cVal : R3StrandId → ℕ := fun X => match X with | .T => cT | .M => cM | .B => cB

  let rawExt : ℕ → List R3CompItem := fun c =>
    (List.range extComps.length).flatMap (fun r =>
      let pair := extComps.getD r (0, 0)
      (if pair.1 == c then [R3CompItem.ext r false] else []) ++
      (if pair.2 == c then [R3CompItem.ext r true] else []))
  let rawLoc : ℕ → List R3CompItem := fun c =>
    (if cT == c then [R3CompItem.loc .T false, R3CompItem.loc .T true] else []) ++
    (if cM == c then [R3CompItem.loc .M false, R3CompItem.loc .M true] else []) ++
    (if cB == c then [R3CompItem.loc .B false, R3CompItem.loc .B true] else [])

  have hRawLocPerm : ((List.range C).flatMap rawLoc).Perm loc6 := by
    have p1 := (List.flatMap_append_perm (List.range C)
      (fun c => (if cT == c then [R3CompItem.loc .T false, R3CompItem.loc .T true] else []) ++
                (if cM == c then [R3CompItem.loc .M false, R3CompItem.loc .M true] else []))
      (fun c => if cB == c then [R3CompItem.loc .B false, R3CompItem.loc .B true] else [])).symm
    have p2 := (List.flatMap_append_perm (List.range C)
      (fun c => if cT == c then [R3CompItem.loc .T false, R3CompItem.loc .T true] else [])
      (fun c => if cM == c then [R3CompItem.loc .M false, R3CompItem.loc .M true] else [])).symm
    have pTot : ((List.range C).flatMap rawLoc).Perm
        (((List.range C).flatMap (fun c =>
            if cT == c then [R3CompItem.loc .T false, R3CompItem.loc .T true] else []) ++
          (List.range C).flatMap (fun c =>
            if cM == c then [R3CompItem.loc .M false, R3CompItem.loc .M true] else [])) ++
         (List.range C).flatMap (fun c =>
            if cB == c then [R3CompItem.loc .B false, R3CompItem.loc .B true] else [])) :=
      p1.trans (p2.append (List.Perm.refl _))
    rw [range_flatMap_beq_eq C cT _ hcT,
        range_flatMap_beq_eq C cM _ hcM,
        range_flatMap_beq_eq C cB _ hcB] at pTot
    exact pTot

  have hRawExtPerm : ((List.range C).flatMap rawExt).Perm extItems := by
    have pComm : ((List.range C).flatMap rawExt).Perm
        ((List.range extComps.length).flatMap (fun r =>
          (List.range C).flatMap (fun c =>
            let pair := extComps.getD r (0, 0)
            (if pair.1 == c then [R3CompItem.ext r false] else []) ++
            (if pair.2 == c then [R3CompItem.ext r true] else [])))) :=
      flatMap_comm_perm (List.range C) (List.range extComps.length)
        (fun c r =>
          let pair := extComps.getD r (0, 0)
          (if pair.1 == c then [R3CompItem.ext r false] else []) ++
          (if pair.2 == c then [R3CompItem.ext r true] else []))
    have pComm' : ((List.range C).flatMap rawExt).Perm
        ((List.range n₀).flatMap (fun r =>
          (List.range C).flatMap (fun c =>
            let pair := extComps.getD r (0, 0)
            (if pair.1 == c then [R3CompItem.ext r false] else []) ++
            (if pair.2 == c then [R3CompItem.ext r true] else [])))) := by
      dsimp only [n₀]
      rw [← hExtLen]
      exact pComm
    refine pComm'.trans (perm_flatMap_of_forall (List.range n₀) _
      (fun r => [R3CompItem.ext r false, R3CompItem.ext r true]) ?_)
    intro r hr
    have hr_n0 : r < n₀ := List.mem_range.mp hr
    have hr_ec : r < extComps.length := by omega
    have hmem_ec : extComps.getD r (0, 0) ∈ extComps := by
      rw [List.getD, List.getElem?_eq_getElem hr_ec]
      exact List.getElem_mem hr_ec
    obtain ⟨hb1, hb2⟩ := hExtBounds _ hmem_ec
    have pSplit := (List.flatMap_append_perm (List.range C)
      (fun c => if (extComps.getD r (0, 0)).1 == c then [R3CompItem.ext r false] else [])
      (fun c => if (extComps.getD r (0, 0)).2 == c then [R3CompItem.ext r true] else [])).symm
    rw [range_flatMap_beq_eq C _ _ hb1, range_flatMap_beq_eq C _ _ hb2] at pSplit
    exact pSplit

  have hFlatPerm : ((List.range C).flatMap (fun c => itemsList.getD c [])).Perm canon := by
    have pItems : ((List.range C).flatMap (fun c => itemsList.getD c [])).Perm
        ((List.range C).flatMap (fun c => rawExt c ++ rawLoc c)) := by
      apply perm_flatMap_of_forall
      intro c hc
      exact hPerm c (List.mem_range.mp hc)
    have pSplit := (List.flatMap_append_perm (List.range C) rawExt rawLoc).symm
    exact (pItems.trans pSplit).trans (hRawExtPerm.append hRawLocPerm)

  have hStepsOutEq : steps.map (fun st => st.2.1) =
      (List.range C).flatMap (fun c => itemsList.getD c []) := by
    dsimp only [steps]
    rw [List.map_flatMap]
    apply flatMap_congr_mem
    intro c _
    rw [List.map_map]
    exact range_map_getD_self (itemsList.getD c []) (.ext 0 false)

  have hPermOut : (steps.map (fun st => st.2.1)).Perm canon := by
    rw [hStepsOutEq]
    exact hFlatPerm

  have hPermIn : (steps.map (fun st => st.2.2)).Perm canon := by
    have pRot : (steps.map (fun st => st.2.2)).Perm
        ((List.range C).flatMap (fun c => itemsList.getD c [])) := by
      dsimp only [steps]
      rw [List.map_flatMap]
      apply perm_flatMap_of_forall
      intro c _
      rw [List.map_map]
      exact range_map_getD_rot_perm (itemsList.getD c []) (.ext 0 false)
    exact pRot.trans hFlatPerm

  
  
  
  have hLocCompForce : ∀ (c : ℕ), c < C → ∀ (X : R3StrandId) (b : Bool),
      R3CompItem.loc X b ∈ itemsList.getD c [] → c = cVal X := by
    intro c hc X b hmem
    have hmem2 : R3CompItem.loc X b ∈ rawExt c ++ rawLoc c := (hPerm c hc).mem_iff.mp hmem
    rcases List.mem_append.mp hmem2 with hExt | hLoc
    · dsimp only [rawExt] at hExt
      rw [List.mem_flatMap] at hExt
      rcases hExt with ⟨r, _, hr_mem⟩
      rcases List.mem_append.mp hr_mem with hL | hR
      · split_ifs at hL <;> simp at hL
      · split_ifs at hR <;> simp at hR
    · dsimp only [rawLoc] at hLoc
      rcases List.mem_append.mp hLoc with hTM | hB
      · rcases List.mem_append.mp hTM with hT | hM
        · split_ifs at hT with heq
          · have hcEq : cT = c := beq_iff_eq.mp heq
            simp only [List.mem_cons, List.not_mem_nil, or_false, R3CompItem.loc.injEq] at hT
            rcases hT with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hcEq.symm
          · simp at hT
        · split_ifs at hM with heq
          · have hcEq : cM = c := beq_iff_eq.mp heq
            simp only [List.mem_cons, List.not_mem_nil, or_false, R3CompItem.loc.injEq] at hM
            rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hcEq.symm
          · simp at hM
      · split_ifs at hB with heq
        · have hcEq : cB = c := beq_iff_eq.mp heq
          simp only [List.mem_cons, List.not_mem_nil, or_false, R3CompItem.loc.injEq] at hB
          rcases hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hcEq.symm
        · simp at hB

  have getD_mem_of_lt : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α),
      i < xs.length → xs.getD i d ∈ xs := by
    intro α xs i d hi
    rw [List.getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

  have hStepMemProps : ∀ st ∈ steps,
      st.1 < C ∧ st.2.1 ∈ itemsList.getD st.1 [] ∧ st.2.2 ∈ itemsList.getD st.1 [] := by
    intro st hst
    dsimp only [steps] at hst
    rw [List.mem_flatMap] at hst
    rcases hst with ⟨c, hc_range, hst_map⟩
    rw [List.mem_map] at hst_map
    rcases hst_map with ⟨idx, hidx_range, rfl⟩
    have hc : c < C := List.mem_range.mp hc_range
    have hidx : idx < (itemsList.getD c []).length := List.mem_range.mp hidx_range
    have hmod : (idx + 1) % (itemsList.getD c []).length < (itemsList.getD c []).length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)
    exact ⟨hc, getD_mem_of_lt _ _ _ hidx, getD_mem_of_lt _ _ _ hmod⟩

  have hMidStepMem : ∀ X : R3StrandId,
      (cVal X, R3CompItem.loc X false, R3CompItem.loc X true) ∈ steps := by
    intro X
    have hcX : cVal X < C := by cases X <;> assumption
    obtain ⟨idx, h1, h0_eq, h1_eq⟩ := hConsec X
    have h0 : idx < (itemsList.getD (cVal X) []).length := Nat.lt_of_succ_lt h1
    dsimp only [steps]
    rw [List.mem_flatMap]
    refine ⟨cVal X, List.mem_range.mpr hcX, ?_⟩
    rw [List.mem_map]
    refine ⟨idx, List.mem_range.mpr h0, ?_⟩
    have hg0 : (itemsList.getD (cVal X) []).getD idx (.ext 0 false) = R3CompItem.loc X false := by
      rw [List.getD, List.getElem?_eq_getElem h0]
      exact h0_eq
    have hg1 : (itemsList.getD (cVal X) []).getD
        ((idx + 1) % (itemsList.getD (cVal X) []).length) (.ext 0 false) =
        R3CompItem.loc X true := by
      have h1' : idx + 1 < (itemsList.getD (cVal X) []).length := h1
      rw [Nat.mod_eq_of_lt h1', List.getD, List.getElem?_eq_getElem h1']
      exact h1_eq
    rw [hg0, hg1]

  
  
  
  have hEnExists : ∀ X : R3StrandId,
      ∃ k : ℕ, ∃ hk : k < steps.length,
        (steps[k]'hk).2.2 = R3CompItem.loc X false ∧ (steps[k]'hk).1 = cVal X := by
    intro X
    have hmem_can : R3CompItem.loc X false ∈ canon := by
      cases X <;> simp [canon, loc6]
    have hmem_map : R3CompItem.loc X false ∈ steps.map (fun st => st.2.2) :=
      hPermIn.mem_iff.mpr hmem_can
    rw [List.mem_map] at hmem_map
    rcases hmem_map with ⟨st, hst_mem, hst_eq⟩
    obtain ⟨hc, _, hm2⟩ := hStepMemProps st hst_mem
    rw [hst_eq] at hm2
    have hcEq : st.1 = cVal X := hLocCompForce st.1 hc X false hm2
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hst_mem
    exact ⟨k, hk, hst_eq, hcEq⟩

  have hMdExists : ∀ X : R3StrandId,
      ∃ k : ℕ, ∃ hk : k < steps.length,
        steps[k]'hk = (cVal X, R3CompItem.loc X false, R3CompItem.loc X true) := by
    intro X
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (hMidStepMem X)
    exact ⟨k, hk, heq⟩

  have hExExists : ∀ X : R3StrandId,
      ∃ k : ℕ, ∃ hk : k < steps.length,
        (steps[k]'hk).2.1 = R3CompItem.loc X true ∧ (steps[k]'hk).1 = cVal X := by
    intro X
    have hmem_can : R3CompItem.loc X true ∈ canon := by
      cases X <;> simp [canon, loc6]
    have hmem_map : R3CompItem.loc X true ∈ steps.map (fun st => st.2.1) :=
      hPermOut.mem_iff.mpr hmem_can
    rw [List.mem_map] at hmem_map
    rcases hmem_map with ⟨st, hst_mem, hst_eq⟩
    obtain ⟨hc, hm1, _⟩ := hStepMemProps st hst_mem
    rw [hst_eq] at hm1
    have hcEq : st.1 = cVal X := hLocCompForce st.1 hc X true hm1
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hst_mem
    exact ⟨k, hk, hst_eq, hcEq⟩

  let kEn : R3StrandId → ℕ := fun X => Classical.choose (hEnExists X)
  have hkEn : ∀ X : R3StrandId, ∃ hk : kEn X < steps.length,
      (steps[kEn X]'hk).2.2 = R3CompItem.loc X false ∧ (steps[kEn X]'hk).1 = cVal X :=
    fun X => Classical.choose_spec (hEnExists X)

  let kMd : R3StrandId → ℕ := fun X => Classical.choose (hMdExists X)
  have hkMd : ∀ X : R3StrandId, ∃ hk : kMd X < steps.length,
      steps[kMd X]'hk = (cVal X, R3CompItem.loc X false, R3CompItem.loc X true) :=
    fun X => Classical.choose_spec (hMdExists X)

  let kEx : R3StrandId → ℕ := fun X => Classical.choose (hExExists X)
  have hkEx : ∀ X : R3StrandId, ∃ hk : kEx X < steps.length,
      (steps[kEx X]'hk).2.1 = R3CompItem.loc X true ∧ (steps[kEx X]'hk).1 = cVal X :=
    fun X => Classical.choose_spec (hExExists X)

  let aT := kEn .T + 1; let aM := kEn .M + 1; let aB := kEn .B + 1
  let mT := kMd .T + 1; let mM := kMd .M + 1; let mB := kMd .B + 1
  let bT := kEx .T + 1; let bM := kEx .M + 1; let bB := kEx .B + 1

  have hkEn_inj : ∀ X Y : R3StrandId, kEn X + 1 = kEn Y + 1 → X = Y := by
    intro X Y heq
    have hk : kEn X = kEn Y := Nat.succ.inj heq
    obtain ⟨hx_lt, hx_eq, _⟩ := hkEn X
    obtain ⟨hy_lt, hy_eq, _⟩ := hkEn Y
    have hstep : (steps[kEn X]'hx_lt).2.2 = (steps[kEn Y]'hy_lt).2.2 := by simp [hk]
    rw [hx_eq, hy_eq] at hstep
    injection hstep

  have hkEx_inj : ∀ X Y : R3StrandId, kEx X + 1 = kEx Y + 1 → X = Y := by
    intro X Y heq
    have hk : kEx X = kEx Y := Nat.succ.inj heq
    obtain ⟨hx_lt, hx_eq, _⟩ := hkEx X
    obtain ⟨hy_lt, hy_eq, _⟩ := hkEx Y
    have hstep : (steps[kEx X]'hx_lt).2.1 = (steps[kEx Y]'hy_lt).2.1 := by simp [hk]
    rw [hx_eq, hy_eq] at hstep
    injection hstep

  have hkMd_inj : ∀ X Y : R3StrandId, kMd X + 1 = kMd Y + 1 → X = Y := by
    intro X Y heq
    have hk : kMd X = kMd Y := Nat.succ.inj heq
    obtain ⟨hx_lt, hx_eq⟩ := hkMd X
    obtain ⟨hy_lt, hy_eq⟩ := hkMd Y
    have hstep : (steps[kMd X]'hx_lt).2.1 = (steps[kMd Y]'hy_lt).2.1 := by simp [hk]
    rw [hx_eq, hy_eq] at hstep
    injection hstep

  have hNdA : List.Nodup [aT, aM, aB] := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | hmem2
      · exact nomatch hkEn_inj .T .M h
      · exact nomatch hkEn_inj .T .B (List.mem_singleton.mp hmem2)
    · intro hmem
      exact nomatch hkEn_inj .M .B (List.mem_singleton.mp hmem)

  have hNdB : List.Nodup [bT, bM, bB] := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | hmem2
      · exact nomatch hkEx_inj .T .M h
      · exact nomatch hkEx_inj .T .B (List.mem_singleton.mp hmem2)
    · intro hmem
      exact nomatch hkEx_inj .M .B (List.mem_singleton.mp hmem)

  have hNdM : List.Nodup [mT, mM, mB] := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | hmem2
      · exact nomatch hkMd_inj .T .M h
      · exact nomatch hkMd_inj .T .B (List.mem_singleton.mp hmem2)
    · intro hmem
      exact nomatch hkMd_inj .M .B (List.mem_singleton.mp hmem)

  have hkMd_ne_en : ∀ X Y : R3StrandId, kMd X + 1 ≠ kEn Y + 1 := by
    intro X Y heq
    have hk : kMd X = kEn Y := Nat.succ.inj heq
    obtain ⟨hx_lt, hx_eq⟩ := hkMd X
    obtain ⟨hy_lt, hy_eq, _⟩ := hkEn Y
    have hstep : (steps[kMd X]'hx_lt).2.2 = (steps[kEn Y]'hy_lt).2.2 := by simp [hk]
    rw [hx_eq, hy_eq] at hstep
    injection hstep with _ hb
    cases hb

  have hkMd_ne_ex : ∀ X Y : R3StrandId, kMd X + 1 ≠ kEx Y + 1 := by
    intro X Y heq
    have hk : kMd X = kEx Y := Nat.succ.inj heq
    obtain ⟨hx_lt, hx_eq⟩ := hkMd X
    obtain ⟨hy_lt, hy_eq, _⟩ := hkEx Y
    have hstep : (steps[kMd X]'hx_lt).2.1 = (steps[kEx Y]'hy_lt).2.1 := by simp [hk]
    rw [hx_eq, hy_eq] at hstep
    injection hstep with _ hb
    cases hb

  have hDisjAB : ∀ m ∈ [mT, mM, mB], m ∉ [aT, aM, aB, bT, bM, bB] := by
    have hNotMem : ∀ X : R3StrandId, kMd X + 1 ∉ [aT, aM, aB, bT, bM, bB] := by
      intro X hmem
      dsimp only [aT, aM, aB, bT, bM, bB] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact hkMd_ne_en X .T h
      · exact hkMd_ne_en X .M h
      · exact hkMd_ne_en X .B h
      · exact hkMd_ne_ex X .T h
      · exact hkMd_ne_ex X .M h
      · exact hkMd_ne_ex X .B h
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hNotMem .T
    · exact hNotMem .M
    · exact hNotMem .B

  
  
  
  let locOffsets : Bool → Bool → Bool → Bool → Bool → Bool → List ℕ :=
    fun bTM bTB bMB bFT bFM bFB =>
      let t0 : ℕ × ℕ := if bTM then (3, 1) else (1, 3)
      let t1 : ℕ × ℕ := if bTB then (7, 5) else (5, 7)
      let eT := if bFT then (t0, t1) else (t1, t0)
      let m0 : ℕ × ℕ := (0, 2)
      let m1 : ℕ × ℕ := if bMB then (11, 9) else (9, 11)
      let eM := if bFM then (m0, m1) else (m1, m0)
      let b0 : ℕ × ℕ := (4, 6)
      let b1 : ℕ × ℕ := (8, 10)
      let eB := if bFB then (b0, b1) else (b1, b0)
      [eT.1.2, eT.2.2, eM.1.2, eM.2.2, eB.1.2, eB.2.2,
       eT.1.1, eT.2.1, eM.1.1, eM.2.1, eB.1.1, eB.2.1]

  have hLocOffNodup : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (locOffsets b1 b2 b3 b4 b5 b6).Nodup := by
    intro b1 b2 b3 b4 b5 b6
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

  let outPort : Bool → Bool → Bool → R3CompItem → ℕ :=
    fun fT fM fB it =>
      let ev := r3ItemPortTriple extPos posTM posTB posMB fT fM fB it
      4 * ev.1 + ev.2.2
  let inPort : Bool → Bool → Bool → R3CompItem → ℕ :=
    fun fT fM fB it =>
      let ev := r3ItemPortTriple extPos posTM posTB posMB fT fM fB it
      4 * ev.1 + ev.2.1
  let stepArcFn : Bool → Bool → Bool → (ℕ × R3CompItem × R3CompItem) → (ℕ × ℕ × ℕ) :=
    fun fT fM fB st => (outPort fT fM fB st.2.1, inPort fT fM fB st.2.2, scs.getD st.1 0)
  let arcsOf : Bool → Bool → Bool → List (ℕ × ℕ × ℕ) :=
    fun fT fM fB => steps.map (stepArcFn fT fM fB)

  let pArcFn : Bool → Bool → Bool → ℕ → ℕ :=
    fun fT fM fB p =>
      let arcs := arcsOf fT fM fB
      match (List.range arcs.length).find? (fun k =>
        let e := arcs.getD k (0, 0, 0)
        (e.1 == p) || (e.2.1 == p)) with
      | some k => k + 1
      | none => 0

  let pSurfFn : Bool → Bool → Bool → ℕ → ℕ :=
    fun fT fM fB p =>
      let arcs := arcsOf fT fM fB
      match arcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
      | some e => e.2.2
      | none => 0

  
  let allPos := extPos ++ [posTM, posTB, posMB]
  have hBuildAlign : ∀ (fT fM fB : Bool),
      let evTriples := itemsList.map (fun items =>
        items.map (r3ItemPortTriple extPos posTM posTB posMB fT fM fB))
      r3BuildCrossingsAndSurf scs allPos evTriples =
        ((List.range (n₀ + 3)).map (fun r =>
          (pArcFn fT fM fB (4 * r), pArcFn fT fM fB (4 * r + 1),
           pArcFn fT fM fB (4 * r + 2), pArcFn fT fM fB (4 * r + 3),
           allPos.getD r true)),
         (List.range (4 * (n₀ + 3))).map (pSurfFn fT fM fB)) := by
    intro fT fM fB
    let tr := r3ItemPortTriple extPos posTM posTB posMB fT fM fB
    let evTriples := itemsList.map (fun items => items.map tr)
    have hAllPosLen : allPos.length = n₀ + 3 := by simp [allPos, n₀]
    have hDirArcsEq :
        (List.range evTriples.length).flatMap (fun c =>
          let evs := evTriples.getD c []
          if evs.isEmpty then []
          else
            (List.range evs.length).map (fun idx =>
              let evOut := evs.getD idx (0, 0, 0)
              let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0)
              (4 * evOut.1 + evOut.2.2, 4 * evIn.1 + evIn.2.1, scs.getD c 0))) =
        arcsOf fT fM fB := by
      have hEvLen : evTriples.length = C := by simp [evTriples, C]
      rw [hEvLen]
      dsimp only [arcsOf, steps]
      rw [List.map_flatMap]
      apply flatMap_congr_mem
      intro c hc_range
      have hc : c < itemsList.length := List.mem_range.mp hc_range
      have hEvGet : evTriples.getD c [] = (itemsList.getD c []).map tr := by
        simp [evTriples, List.getD, List.getElem?_eq_getElem hc]
      rw [hEvGet, List.map_map]
      cases hItems : itemsList.getD c [] with
      | nil => simp
      | cons a tl =>
          have hisEmpty : ((a :: tl).map tr).isEmpty = false := rfl
          rw [hisEmpty]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
          apply List.map_congr_left
          intro idx hidx_range
          have hidx : idx < (a :: tl).length := List.mem_range.mp hidx_range
          have hmod : (idx + 1) % (a :: tl).length < (a :: tl).length :=
            Nat.mod_lt _ (by simp)
          have hidx_map : idx < ((a :: tl).map tr).length := by rwa [List.length_map]
          have hmod_map : (idx + 1) % (a :: tl).length < ((a :: tl).map tr).length := by
            rwa [List.length_map]
          have hg1 : ((a :: tl).map tr).getD idx (0, 0, 0) =
              tr ((a :: tl).getD idx (.ext 0 false)) := by
            rw [List.getD, List.getElem?_eq_getElem hidx_map, List.getElem_map,
                List.getD, List.getElem?_eq_getElem hidx]
            rfl
          have hg2 : ((a :: tl).map tr).getD ((idx + 1) % (a :: tl).length) (0, 0, 0) =
              tr ((a :: tl).getD ((idx + 1) % (a :: tl).length) (.ext 0 false)) := by
            rw [List.getD, List.getElem?_eq_getElem hmod_map, List.getElem_map,
                List.getD, List.getElem?_eq_getElem hmod]
            rfl
          rw [hg1, hg2]
          rfl
    unfold r3BuildCrossingsAndSurf
    dsimp only
    rw [hAllPosLen, hDirArcsEq]
    rfl

  
  have hLoc6MapEq : ∀ (fT fM fB : Bool),
      loc6.map (outPort fT fM fB) ++ loc6.map (inPort fT fM fB) =
        (locOffsets posTM posTB posMB fT fM fB).map (fun d => 4 * n₀ + d) := by
    intro fT fM fB
    have hT0 : outPort fT fM fB (.loc .T false) =
        4 * n₀ + (if fT then (if posTM then 1 else 3) else (if posTB then 5 else 7)) ∧
        outPort fT fM fB (.loc .T true) =
        4 * n₀ + (if fT then (if posTB then 5 else 7) else (if posTM then 1 else 3)) ∧
        inPort fT fM fB (.loc .T false) =
        4 * n₀ + (if fT then (if posTM then 3 else 1) else (if posTB then 7 else 5)) ∧
        inPort fT fM fB (.loc .T true) =
        4 * n₀ + (if fT then (if posTB then 7 else 5) else (if posTM then 3 else 1)) := by
      cases posTM <;> cases posTB <;> cases fT <;>
        simp [outPort, inPort, r3ItemPortTriple, n₀] <;> omega
    have hM0 : outPort fT fM fB (.loc .M false) =
        4 * n₀ + (if fM then 2 else (if posMB then 9 else 11)) ∧
        outPort fT fM fB (.loc .M true) =
        4 * n₀ + (if fM then (if posMB then 9 else 11) else 2) ∧
        inPort fT fM fB (.loc .M false) =
        4 * n₀ + (if fM then 0 else (if posMB then 11 else 9)) ∧
        inPort fT fM fB (.loc .M true) =
        4 * n₀ + (if fM then (if posMB then 11 else 9) else 0) := by
      cases posMB <;> cases fM <;>
        simp [outPort, inPort, r3ItemPortTriple, n₀] <;> omega
    have hB0 : outPort fT fM fB (.loc .B false) =
        4 * n₀ + (if fB then 6 else 10) ∧
        outPort fT fM fB (.loc .B true) =
        4 * n₀ + (if fB then 10 else 6) ∧
        inPort fT fM fB (.loc .B false) =
        4 * n₀ + (if fB then 4 else 8) ∧
        inPort fT fM fB (.loc .B true) =
        4 * n₀ + (if fB then 8 else 4) := by
      cases fB <;> simp [outPort, inPort, r3ItemPortTriple, n₀] <;> omega
    dsimp only [loc6, locOffsets]
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        List.map_nil]
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        List.map_nil]
    rw [hT0.1, hT0.2.1, hM0.1, hM0.2.1, hB0.1, hB0.2.1,
        hT0.2.2.1, hT0.2.2.2, hM0.2.2.1, hM0.2.2.2, hB0.2.2.1, hB0.2.2.2]
    cases fT <;> cases fM <;> cases fB <;> cases posTM <;> cases posTB <;> cases posMB <;> rfl

  have hLocPortGe : ∀ (fT fM fB : Bool) (X : R3StrandId) (b : Bool),
      4 * n₀ ≤ outPort fT fM fB (.loc X b) ∧ 4 * n₀ ≤ inPort fT fM fB (.loc X b) := by
    intro fT fM fB X b
    have hmem_loc : R3CompItem.loc X b ∈ loc6 := by
      cases X <;> cases b <;> simp [loc6]
    have hmem_out : outPort fT fM fB (.loc X b) ∈
        loc6.map (outPort fT fM fB) ++ loc6.map (inPort fT fM fB) :=
      List.mem_append_left _ (List.mem_map_of_mem hmem_loc)
    have hmem_in : inPort fT fM fB (.loc X b) ∈
        loc6.map (outPort fT fM fB) ++ loc6.map (inPort fT fM fB) :=
      List.mem_append_right _ (List.mem_map_of_mem hmem_loc)
    rw [hLoc6MapEq fT fM fB, List.mem_map] at hmem_out hmem_in
    rcases hmem_out with ⟨d1, _, hd1⟩
    rcases hmem_in with ⟨d2, _, hd2⟩
    omega

  
  have hArcsPortsNodup : ∀ (fT fM fB : Bool),
      (((arcsOf fT fM fB).map (fun e => e.1)) ++
       ((arcsOf fT fM fB).map (fun e => e.2.1))).Nodup := by
    intro fT fM fB
    let outP := outPort fT fM fB
    let inP := inPort fT fM fB
    let extBlock4 : ℕ → List ℕ := fun r =>
      [outP (.ext r false), outP (.ext r true), inP (.ext r false), inP (.ext r true)]
    have hExtBlockDiv : ∀ (r p : ℕ), p ∈ extBlock4 r → p / 4 = r := by
      intro r p hp
      simp only [extBlock4, outP, inP, outPort, inPort, r3ItemPortTriple,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · omega
      · split_ifs <;> omega
      · omega
      · split_ifs <;> omega
    have hExtBlockLt : ∀ r < n₀, ∀ p ∈ extBlock4 r, p < 4 * n₀ := by
      intro r hr p hp
      have hdiv := hExtBlockDiv r p hp
      omega
    have hExtBlockNodup : ∀ r : ℕ, (extBlock4 r).Nodup := by
      intro r
      dsimp only [extBlock4, outP, inP, outPort, inPort, r3ItemPortTriple]
      cases extPos.getD r true <;> simp <;> omega
    have hExtFlatNodup : ((List.range n₀).flatMap extBlock4).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun r _ => hExtBlockNodup r, ?_⟩
      apply List.Nodup.pairwise_of_forall_ne List.nodup_range
      intro r1 _ r2 _ hne p hp1 hp2
      exact hne ((hExtBlockDiv r1 p hp1).symm.trans (hExtBlockDiv r2 p hp2))
    have hExtPerm : (extItems.map outP ++ extItems.map inP).Perm
        ((List.range n₀).flatMap extBlock4) := by
      dsimp only [extItems, extBlock4]
      rw [List.map_flatMap, List.map_flatMap]
      simpa using List.flatMap_append_perm (List.range n₀)
        (fun r => [outP (.ext r false), outP (.ext r true)])
        (fun r => [inP (.ext r false), inP (.ext r true)])
    have hExtPortsNodup : (extItems.map outP ++ extItems.map inP).Nodup :=
      hExtPerm.nodup_iff.mpr hExtFlatNodup
    have hExtPortsLt : ∀ p ∈ extItems.map outP ++ extItems.map inP, p < 4 * n₀ := by
      intro p hp
      have hp' : p ∈ (List.range n₀).flatMap extBlock4 := hExtPerm.mem_iff.mp hp
      rw [List.mem_flatMap] at hp'
      rcases hp' with ⟨r, hr_range, hpr⟩
      exact hExtBlockLt r (List.mem_range.mp hr_range) p hpr
    have hLocPortsNodup : (loc6.map outP ++ loc6.map inP).Nodup := by
      dsimp only [outP, inP]
      rw [hLoc6MapEq fT fM fB]
      exact (hLocOffNodup posTM posTB posMB fT fM fB).map (fun d1 d2 h => by omega)
    have hLocPortsGe : ∀ p ∈ loc6.map outP ++ loc6.map inP, 4 * n₀ ≤ p := by
      intro p hp
      dsimp only [outP, inP] at hp
      rw [hLoc6MapEq fT fM fB, List.mem_map] at hp
      rcases hp with ⟨d, _, rfl⟩
      omega
    have hCombinedNodup :
        ((extItems.map outP ++ extItems.map inP) ++
         (loc6.map outP ++ loc6.map inP)).Nodup := by
      rw [List.nodup_append]
      refine ⟨hExtPortsNodup, hLocPortsNodup, ?_⟩
      intro p1 hp1 p2 hp2 heq
      subst heq
      have hlt := hExtPortsLt p1 hp1
      have hge := hLocPortsGe p1 hp2
      omega
    have hCanonRegroup :
        (canon.map outP ++ canon.map inP).Perm
          ((extItems.map outP ++ extItems.map inP) ++ (loc6.map outP ++ loc6.map inP)) := by
      dsimp only [canon]
      rw [List.map_append, List.map_append]
      have ha1 : (extItems.map outP ++ loc6.map outP) ++ (extItems.map inP ++ loc6.map inP) =
          (extItems.map outP ++ (loc6.map outP ++ extItems.map inP)) ++ loc6.map inP := by
        simp [List.append_assoc]
      have ha2 : (extItems.map outP ++ extItems.map inP) ++ (loc6.map outP ++ loc6.map inP) =
          (extItems.map outP ++ (extItems.map inP ++ loc6.map outP)) ++ loc6.map inP := by
        simp [List.append_assoc]
      rw [ha1, ha2]
      exact ((List.Perm.refl _).append
        (@List.perm_append_comm _ (loc6.map outP) (extItems.map inP))).append (List.Perm.refl _)
    have hCanonNodup : (canon.map outP ++ canon.map inP).Nodup :=
      hCanonRegroup.nodup_iff.mpr hCombinedNodup
    have hMap1 : (arcsOf fT fM fB).map (fun e => e.1) =
        (steps.map (fun st => st.2.1)).map outP := by
      dsimp only [arcsOf, stepArcFn, outP]
      rw [List.map_map, List.map_map]
      rfl
    have hMap2 : (arcsOf fT fM fB).map (fun e => e.2.1) =
        (steps.map (fun st => st.2.2)).map inP := by
      dsimp only [arcsOf, stepArcFn, inP]
      rw [List.map_map, List.map_map]
      rfl
    rw [hMap1, hMap2]
    exact ((hPermOut.map outP).append (hPermIn.map inP)).nodup_iff.mpr hCanonNodup

  
  have hStepLookup : ∀ (fT fM fB : Bool) (k : ℕ) (hk : k < steps.length),
      let st := steps[k]'hk
      let pOut := outPort fT fM fB st.2.1
      let pIn := inPort fT fM fB st.2.2
      pArcFn fT fM fB pOut = k + 1 ∧
      pSurfFn fT fM fB pOut = scs.getD st.1 0 ∧
      pArcFn fT fM fB pIn = k + 1 ∧
      pSurfFn fT fM fB pIn = scs.getD st.1 0 := by
    intro fT fM fB k hk
    let arcs := arcsOf fT fM fB
    have hArcsLen : arcs.length = steps.length := by simp [arcs, arcsOf]
    have hk_arcs : k < arcs.length := hArcsLen.symm ▸ hk
    obtain ⟨hNd1, hNd2, hDisj12⟩ := List.nodup_append.mp (hArcsPortsNodup fT fM fB)
    have hUniq : ∀ (k' : ℕ) (hk' : k' < arcs.length) (p : ℕ),
        ((arcs[k]'hk_arcs).1 = p ∨ (arcs[k]'hk_arcs).2.1 = p) →
        ((arcs[k']'hk').1 = p ∨ (arcs[k']'hk').2.1 = p) →
        k' = k := by
      intro k' hk' p hm_k hm_k'
      rcases hm_k with hk1 | hk2 <;> rcases hm_k' with hk'1 | hk'2
      · have hlen1 : (arcs.map (fun e => e.1)).length = arcs.length := List.length_map _
        have hget : (arcs.map (fun e => e.1))[k']'(hlen1.symm ▸ hk') =
            (arcs.map (fun e => e.1))[k]'(hlen1.symm ▸ hk_arcs) := by
          simp [hk1, hk'1]
        exact (hNd1.getElem_inj_iff).mp hget
      · exfalso
        have hp1 : p ∈ arcs.map (fun e => e.1) := by
          rw [← hk1]; exact List.mem_map_of_mem (List.getElem_mem hk_arcs)
        have hp2 : p ∈ arcs.map (fun e => e.2.1) := by
          rw [← hk'2]; exact List.mem_map_of_mem (List.getElem_mem hk')
        exact hDisj12 p hp1 p hp2 rfl
      · exfalso
        have hp1 : p ∈ arcs.map (fun e => e.1) := by
          rw [← hk'1]; exact List.mem_map_of_mem (List.getElem_mem hk')
        have hp2 : p ∈ arcs.map (fun e => e.2.1) := by
          rw [← hk2]; exact List.mem_map_of_mem (List.getElem_mem hk_arcs)
        exact hDisj12 p hp1 p hp2 rfl
      · have hlen2 : (arcs.map (fun e => e.2.1)).length = arcs.length := List.length_map _
        have hget : (arcs.map (fun e => e.2.1))[k']'(hlen2.symm ▸ hk') =
            (arcs.map (fun e => e.2.1))[k]'(hlen2.symm ▸ hk_arcs) := by
          simp [hk2, hk'2]
        exact (hNd2.getElem_inj_iff).mp hget

    have hBoth : ∀ p : ℕ, ((arcs[k]'hk_arcs).1 = p ∨ (arcs[k]'hk_arcs).2.1 = p) →
        pArcFn fT fM fB p = k + 1 ∧ pSurfFn fT fM fB p = scs.getD (steps[k]'hk).1 0 := by
      intro p hp
      let predIdx : ℕ → Bool := fun k' =>
        let e := arcs.getD k' (0, 0, 0)
        (e.1 == p) || (e.2.1 == p)
      have hPredK : predIdx k = true := by
        dsimp only [predIdx]
        rw [List.getD, List.getElem?_eq_getElem hk_arcs]
        simp only [Option.getD_some, Bool.or_eq_true, beq_iff_eq]
        exact hp
      have hFindIdx : (List.range arcs.length).find? predIdx = some k := by
        cases hF : (List.range arcs.length).find? predIdx with
        | none =>
            have hfalse := (List.find?_eq_none.mp hF) k (List.mem_range.mpr hk_arcs)
            exact False.elim (hfalse hPredK)
        | some k' =>
            have hk'_mem : k' ∈ List.range arcs.length := List.mem_of_find?_eq_some hF
            have hk'_lt : k' < arcs.length := List.mem_range.mp hk'_mem
            have hk'_pred : predIdx k' = true := List.find?_some hF
            dsimp only [predIdx] at hk'_pred
            rw [List.getD, List.getElem?_eq_getElem hk'_lt] at hk'_pred
            simp only [Option.getD_some, Bool.or_eq_true, beq_iff_eq] at hk'_pred
            rw [hUniq k' hk'_lt p hp hk'_pred]
      have hpArc : pArcFn fT fM fB p = k + 1 := by
        dsimp only [pArcFn]
        change (match (List.range arcs.length).find? predIdx with
          | some k' => k' + 1 | none => 0) = k + 1
        rw [hFindIdx]
      have hpSurf : pSurfFn fT fM fB p = scs.getD (steps[k]'hk).1 0 := by
        have hArcsAsMap : arcs = (List.range arcs.length).map (fun k' => arcs.getD k' (0, 0, 0)) :=
          (range_map_getD_self arcs (0, 0, 0)).symm
        have hFindElem : arcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) =
            some (arcs[k]'hk_arcs) := by
          conv_lhs => rw [hArcsAsMap]
          rw [List.find?_map]
          change Option.map (fun k' => arcs.getD k' (0, 0, 0))
            ((List.range arcs.length).find? predIdx) = _
          rw [hFindIdx]
          simp [List.getD, List.getElem?_eq_getElem hk_arcs]
        dsimp only [pSurfFn]
        change (match arcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
          | some e => e.2.2 | none => 0) = _
        rw [hFindElem]
        simp [arcs, arcsOf, stepArcFn]
      exact ⟨hpArc, hpSurf⟩

    have hArcK : arcs[k]'hk_arcs =
        (outPort fT fM fB (steps[k]'hk).2.1,
         inPort fT fM fB (steps[k]'hk).2.2,
         scs.getD (steps[k]'hk).1 0) := by
      simp [arcs, arcsOf, stepArcFn]
    obtain ⟨ha1, hs1⟩ := hBoth (outPort fT fM fB (steps[k]'hk).2.1) (Or.inl (by rw [hArcK]))
    obtain ⟨ha2, hs2⟩ := hBoth (inPort fT fM fB (steps[k]'hk).2.2) (Or.inr (by rw [hArcK]))
    exact ⟨ha1, hs1, ha2, hs2⟩

  
  let pArc₀ := pArcFn true true true
  let pSurf₀ := pSurfFn true true true
  let baseCr : PlanarDiagram := (List.range n₀).map (fun r =>
    (pArc₀ (4 * r), pArc₀ (4 * r + 1), pArc₀ (4 * r + 2), pArc₀ (4 * r + 3),
     extPos.getD r true))
  let baseSc : List ℕ := (List.range (4 * n₀)).map pSurf₀

  have hNotInBase : ∀ X : R3StrandId, kMd X + 1 ∉ diagramAllArcsFlat baseCr := by
    intro X hmem
    dsimp only [diagramAllArcsFlat, baseCr] at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨cr, hcr_mem, h_in_cr⟩
    rw [List.mem_map] at hcr_mem
    rcases hcr_mem with ⟨r, hr_range, rfl⟩
    have hr : r < n₀ := List.mem_range.mp hr_range
    have hp_exists : ∃ p < 4 * n₀, pArc₀ p = kMd X + 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in_cr
      rcases h_in_cr with h | h | h | h
      · exact ⟨4 * r, by omega, h.symm⟩
      · exact ⟨4 * r + 1, by omega, h.symm⟩
      · exact ⟨4 * r + 2, by omega, h.symm⟩
      · exact ⟨4 * r + 3, by omega, h.symm⟩
    rcases hp_exists with ⟨p, hp_lt, hp_eq⟩
    let arcs₀ := arcsOf true true true
    let pred₀ : ℕ → Bool := fun k' =>
      let e := arcs₀.getD k' (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)
    have hFindSome : (List.range arcs₀.length).find? pred₀ = some (kMd X) := by
      dsimp only [pArc₀, pArcFn] at hp_eq
      change (match (List.range arcs₀.length).find? pred₀ with
        | some k' => k' + 1 | none => 0) = kMd X + 1 at hp_eq
      cases hF : (List.range arcs₀.length).find? pred₀ with
      | none => simp [hF] at hp_eq
      | some k' =>
          simp only [hF] at hp_eq
          exact congrArg some (Nat.succ.inj hp_eq)
    have hPredTrue : pred₀ (kMd X) = true := List.find?_some hFindSome
    obtain ⟨hk_md, hst_md⟩ := hkMd X
    have hk_md_arcs : kMd X < arcs₀.length := by simp [arcs₀, arcsOf, hk_md]
    dsimp only [pred₀] at hPredTrue
    rw [List.getD, List.getElem?_eq_getElem hk_md_arcs] at hPredTrue
    simp only [Option.getD_some, Bool.or_eq_true, beq_iff_eq] at hPredTrue
    have hArcMd : arcs₀[kMd X]'hk_md_arcs =
        (outPort true true true (.loc X false),
         inPort true true true (.loc X true),
         scs.getD (cVal X) 0) := by
      simp [arcs₀, arcsOf, stepArcFn, hst_md]
    rw [hArcMd] at hPredTrue
    dsimp only at hPredTrue
    have hGe1 := (hLocPortGe true true true X false).1
    have hGe2 := (hLocPortGe true true true X true).2
    rcases hPredTrue with h1 | h2 <;> omega

  have hDisjBase : ∀ m ∈ [mT, mM, mB],
      m ∉ diagramAllArcsFlat baseCr ∧ m ∉ [aT, aM, aB, bT, bM, bB] := by
    intro m hm
    refine ⟨?_, hDisjAB m hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hNotInBase .T
    · exact hNotInBase .M
    · exact hNotInBase .B

  have hBaseInv : ∀ (fT fM fB : Bool) (p : ℕ), p < 4 * n₀ →
      pArcFn fT fM fB p = pArc₀ p ∧ pSurfFn fT fM fB p = pSurf₀ p := by
    intro fT fM fB p hp
    have hOutEq : ∀ it : R3CompItem,
        (outPort fT fM fB it == p) = (outPort true true true it == p) := by
      intro it
      cases it with
      | ext r b => cases b <;> rfl
      | loc X b =>
          have h1 := (hLocPortGe fT fM fB X b).1
          have h2 := (hLocPortGe true true true X b).1
          rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]
    have hInEq : ∀ it : R3CompItem,
        (inPort fT fM fB it == p) = (inPort true true true it == p) := by
      intro it
      cases it with
      | ext r b => cases b <;> rfl
      | loc X b =>
          have h1 := (hLocPortGe fT fM fB X b).2
          have h2 := (hLocPortGe true true true X b).2
          rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]
    let arcs := arcsOf fT fM fB
    let arcs₀ := arcsOf true true true
    have hLen1 : arcs.length = steps.length := by simp [arcs, arcsOf]
    have hLen0 : arcs₀.length = steps.length := by simp [arcs₀, arcsOf]
    let pred1 : ℕ → Bool := fun k' =>
      let e := arcs.getD k' (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)
    let pred0 : ℕ → Bool := fun k' =>
      let e := arcs₀.getD k' (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)
    have hFindCongr : (List.range steps.length).find? pred1 =
        (List.range steps.length).find? pred0 := by
      apply List.find?_congr
      intro k' hk'_range
      have hk' : k' < steps.length := List.mem_range.mp hk'_range
      have hk'1 : k' < arcs.length := hLen1.symm ▸ hk'
      have hk'0 : k' < arcs₀.length := hLen0.symm ▸ hk'
      dsimp only [pred1, pred0]
      rw [List.getD, List.getElem?_eq_getElem hk'1,
          List.getD, List.getElem?_eq_getElem hk'0]
      simp only [Option.getD_some, arcs, arcs₀, arcsOf, List.getElem_map, stepArcFn]
      rw [hOutEq, hInEq]
    have hpArcEq : pArcFn fT fM fB p = pArc₀ p := by
      dsimp only [pArcFn, pArc₀]
      change (match (List.range arcs.length).find? pred1 with | some k' => k' + 1 | none => 0) =
             (match (List.range arcs₀.length).find? pred0 with | some k' => k' + 1 | none => 0)
      rw [hLen1, hLen0, hFindCongr]
    have hpSurfEq : pSurfFn fT fM fB p = pSurf₀ p := by
      have hMap1 : arcs = (List.range steps.length).map (fun k' => arcs.getD k' (0, 0, 0)) := by
        rw [← hLen1]; exact (range_map_getD_self arcs (0, 0, 0)).symm
      have hMap0 : arcs₀ = (List.range steps.length).map (fun k' => arcs₀.getD k' (0, 0, 0)) := by
        rw [← hLen0]; exact (range_map_getD_self arcs₀ (0, 0, 0)).symm
      dsimp only [pSurfFn, pSurf₀]
      change (match arcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
                | some e => e.2.2 | none => 0) =
             (match arcs₀.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
                | some e => e.2.2 | none => 0)
      conv_lhs => rw [hMap1, List.find?_map]
      conv_rhs => rw [hMap0, List.find?_map]
      change (match Option.map (fun k' => arcs.getD k' (0, 0, 0))
                ((List.range steps.length).find? pred1) with
              | some e => e.2.2 | none => 0) =
             (match Option.map (fun k' => arcs₀.getD k' (0, 0, 0))
                ((List.range steps.length).find? pred0) with
              | some e => e.2.2 | none => 0)
      rw [hFindCongr]
      cases hF : (List.range steps.length).find? pred0 with
      | none => rfl
      | some k' =>
          have hk' : k' < steps.length := List.mem_range.mp (List.mem_of_find?_eq_some hF)
          have hk'1 : k' < arcs.length := hLen1.symm ▸ hk'
          have hk'0 : k' < arcs₀.length := hLen0.symm ▸ hk'
          dsimp only [Option.map]
          rw [List.getD, List.getElem?_eq_getElem hk'1,
              List.getD, List.getElem?_eq_getElem hk'0]
          simp [arcs, arcs₀, arcsOf, stepArcFn]
    exact ⟨hpArcEq, hpSurfEq⟩

  
  
  
  refine ⟨baseCr, baseSc, aT, aM, aB, mT, mM, mB, bT, bM, bB,
    by simp [baseCr, n₀], by simp [baseSc, n₀],
    hNdA, hNdB, hNdM, hDisjBase, ?_⟩
  intro fT fM fB
  dsimp only
  rw [hBuildAlign fT fM fB]

  
  let sT := scs.getD cT 0
  let sM := scs.getD cM 0
  let sB := scs.getD cB 0

  have hStrandPorts : ∀ X : R3StrandId,
      let aX := kEn X + 1
      let mX := kMd X + 1
      let bX := kEx X + 1
      let sX := scs.getD (cVal X) 0
      pArcFn fT fM fB (inPort fT fM fB (.loc X false)) = aX ∧
      pSurfFn fT fM fB (inPort fT fM fB (.loc X false)) = sX ∧
      pArcFn fT fM fB (outPort fT fM fB (.loc X false)) = mX ∧
      pSurfFn fT fM fB (outPort fT fM fB (.loc X false)) = sX ∧
      pArcFn fT fM fB (inPort fT fM fB (.loc X true)) = mX ∧
      pSurfFn fT fM fB (inPort fT fM fB (.loc X true)) = sX ∧
      pArcFn fT fM fB (outPort fT fM fB (.loc X true)) = bX ∧
      pSurfFn fT fM fB (outPort fT fM fB (.loc X true)) = sX := by
    intro X
    obtain ⟨hk_en, hen_item, hen_c⟩ := hkEn X
    obtain ⟨hk_md, hmd_eq⟩ := hkMd X
    obtain ⟨hk_ex, hex_item, hex_c⟩ := hkEx X
    have hL_en := hStepLookup fT fM fB (kEn X) hk_en
    have hL_md := hStepLookup fT fM fB (kMd X) hk_md
    have hL_ex := hStepLookup fT fM fB (kEx X) hk_ex
    dsimp only at hL_en hL_md hL_ex ⊢
    rw [hen_item, hen_c] at hL_en
    rw [hmd_eq] at hL_md
    rw [hex_item, hex_c] at hL_ex
    exact ⟨hL_en.2.2.1, hL_en.2.2.2, hL_md.1, hL_md.2.1, hL_md.2.2.1, hL_md.2.2.2, hL_ex.1, hL_ex.2.1⟩

  have hPT := hStrandPorts .T
  have hPM := hStrandPorts .M
  have hPB := hStrandPorts .B
  dsimp only [cVal] at hPT hPM hPB

  
  have hTM_even :
      pArcFn fT fM fB (4 * n₀) = (if fM then aM else mM) ∧
      pArcFn fT fM fB (4 * n₀ + 2) = (if fM then mM else bM) ∧
      pSurfFn fT fM fB (4 * n₀) = sM ∧
      pSurfFn fT fM fB (4 * n₀ + 2) = sM := by
    cases fM <;>
      simp only [inPort, outPort, r3ItemPortTriple, add_zero, ↓reduceIte, Bool.false_eq_true] at hPM ⊢
    · exact ⟨hPM.2.2.2.2.1, hPM.2.2.2.2.2.2.1, hPM.2.2.2.2.2.1, hPM.2.2.2.2.2.2.2⟩
    · exact ⟨hPM.1, hPM.2.2.1, hPM.2.1, hPM.2.2.2.1⟩

  have hTM_odd :
      pArcFn fT fM fB (4 * n₀ + 1) =
        (if posTM then (if fT then mT else bT) else (if fT then aT else mT)) ∧
      pArcFn fT fM fB (4 * n₀ + 3) =
        (if posTM then (if fT then aT else mT) else (if fT then mT else bT)) ∧
      pSurfFn fT fM fB (4 * n₀ + 1) = sT ∧
      pSurfFn fT fM fB (4 * n₀ + 3) = sT := by
    cases fT <;> cases posTM <;>
      simp only [inPort, outPort, r3ItemPortTriple, ↓reduceIte, Bool.false_eq_true] at hPT ⊢
    · exact ⟨hPT.2.2.2.2.1, hPT.2.2.2.2.2.2.1, hPT.2.2.2.2.2.1, hPT.2.2.2.2.2.2.2⟩
    · exact ⟨hPT.2.2.2.2.2.2.1, hPT.2.2.2.2.1, hPT.2.2.2.2.2.2.2, hPT.2.2.2.2.2.1⟩
    · exact ⟨hPT.1, hPT.2.2.1, hPT.2.1, hPT.2.2.2.1⟩
    · exact ⟨hPT.2.2.1, hPT.1, hPT.2.2.2.1, hPT.2.1⟩

  have hTB_even :
      pArcFn fT fM fB (4 * (n₀ + 1)) = (if fB then aB else mB) ∧
      pArcFn fT fM fB (4 * (n₀ + 1) + 2) = (if fB then mB else bB) ∧
      pSurfFn fT fM fB (4 * n₀ + 4) = sB ∧
      pSurfFn fT fM fB (4 * n₀ + 6) = sB := by
    have ha4 : 4 * (n₀ + 1) = 4 * n₀ + 4 := by omega
    have ha6 : 4 * (n₀ + 1) + 2 = 4 * n₀ + 6 := by omega
    cases fB <;>
      simp only [inPort, outPort, r3ItemPortTriple, add_zero, ↓reduceIte, Bool.false_eq_true] at hPB ⊢
    · rw [← ha4, ← ha6]; exact ⟨hPB.2.2.2.2.1, hPB.2.2.2.2.2.2.1, hPB.2.2.2.2.2.1, hPB.2.2.2.2.2.2.2⟩
    · rw [← ha4, ← ha6]; exact ⟨hPB.1, hPB.2.2.1, hPB.2.1, hPB.2.2.2.1⟩

  have hTB_odd :
      pArcFn fT fM fB (4 * (n₀ + 1) + 1) =
        (if posTB then (if fT then bT else mT) else (if fT then mT else aT)) ∧
      pArcFn fT fM fB (4 * (n₀ + 1) + 3) =
        (if posTB then (if fT then mT else aT) else (if fT then bT else mT)) ∧
      pSurfFn fT fM fB (4 * n₀ + 5) = sT ∧
      pSurfFn fT fM fB (4 * n₀ + 7) = sT := by
    have ha5 : 4 * (n₀ + 1) + 1 = 4 * n₀ + 5 := by omega
    have ha7 : 4 * (n₀ + 1) + 3 = 4 * n₀ + 7 := by omega
    cases fT <;> cases posTB <;>
      simp only [inPort, outPort, r3ItemPortTriple, ↓reduceIte, Bool.false_eq_true] at hPT ⊢
    · rw [← ha5, ← ha7]; exact ⟨hPT.1, hPT.2.2.1, hPT.2.1, hPT.2.2.2.1⟩
    · rw [← ha5, ← ha7]; exact ⟨hPT.2.2.1, hPT.1, hPT.2.2.2.1, hPT.2.1⟩
    · rw [← ha5, ← ha7]; exact ⟨hPT.2.2.2.2.1, hPT.2.2.2.2.2.2.1, hPT.2.2.2.2.2.1, hPT.2.2.2.2.2.2.2⟩
    · rw [← ha5, ← ha7]; exact ⟨hPT.2.2.2.2.2.2.1, hPT.2.2.2.2.1, hPT.2.2.2.2.2.2.2, hPT.2.2.2.2.2.1⟩

  have hMB_even :
      pArcFn fT fM fB (4 * (n₀ + 2)) = (if fB then mB else aB) ∧
      pArcFn fT fM fB (4 * (n₀ + 2) + 2) = (if fB then bB else mB) ∧
      pSurfFn fT fM fB (4 * n₀ + 8) = sB ∧
      pSurfFn fT fM fB (4 * n₀ + 10) = sB := by
    have ha8 : 4 * (n₀ + 2) = 4 * n₀ + 8 := by omega
    have ha10 : 4 * (n₀ + 2) + 2 = 4 * n₀ + 10 := by omega
    cases fB <;>
      simp only [inPort, outPort, r3ItemPortTriple, add_zero, ↓reduceIte, Bool.false_eq_true] at hPB ⊢
    · rw [← ha8, ← ha10]; exact ⟨hPB.1, hPB.2.2.1, hPB.2.1, hPB.2.2.2.1⟩
    · rw [← ha8, ← ha10]; exact ⟨hPB.2.2.2.2.1, hPB.2.2.2.2.2.2.1, hPB.2.2.2.2.2.1, hPB.2.2.2.2.2.2.2⟩

  have hMB_odd :
      pArcFn fT fM fB (4 * (n₀ + 2) + 1) =
        (if posMB then (if fM then bM else mM) else (if fM then mM else aM)) ∧
      pArcFn fT fM fB (4 * (n₀ + 2) + 3) =
        (if posMB then (if fM then mM else aM) else (if fM then bM else mM)) ∧
      pSurfFn fT fM fB (4 * n₀ + 9) = sM ∧
      pSurfFn fT fM fB (4 * n₀ + 11) = sM := by
    have ha9 : 4 * (n₀ + 2) + 1 = 4 * n₀ + 9 := by omega
    have ha11 : 4 * (n₀ + 2) + 3 = 4 * n₀ + 11 := by omega
    cases fM <;> cases posMB <;>
      simp only [inPort, outPort, r3ItemPortTriple, ↓reduceIte, Bool.false_eq_true] at hPM ⊢
    · rw [← ha9, ← ha11]; exact ⟨hPM.1, hPM.2.2.1, hPM.2.1, hPM.2.2.2.1⟩
    · rw [← ha9, ← ha11]; exact ⟨hPM.2.2.1, hPM.1, hPM.2.2.2.1, hPM.2.1⟩
    · rw [← ha9, ← ha11]; exact ⟨hPM.2.2.2.2.1, hPM.2.2.2.2.2.2.1, hPM.2.2.2.2.2.1, hPM.2.2.2.2.2.2.2⟩
    · rw [← ha9, ← ha11]; exact ⟨hPM.2.2.2.2.2.2.1, hPM.2.2.2.2.1, hPM.2.2.2.2.2.2.2, hPM.2.2.2.2.2.1⟩

  
  have hPos0 : allPos.getD n₀ true = posTM := by
    dsimp only [allPos, n₀]
    simp [List.getD]
  have hPos1 : allPos.getD (n₀ + 1) true = posTB := by
    dsimp only [allPos, n₀]
    rw [List.getD, List.getElem?_append_right (Nat.le_add_right _ 1)]
    have hsub : extPos.length + 1 - extPos.length = 1 := by omega
    rw [hsub]
    rfl
  have hPos2 : allPos.getD (n₀ + 2) true = posMB := by
    dsimp only [allPos, n₀]
    rw [List.getD, List.getElem?_append_right (Nat.le_add_right _ 2)]
    have hsub : extPos.length + 2 - extPos.length = 2 := by omega
    rw [hsub]
    rfl

  apply Prod.ext
  · 
    dsimp only
    rw [List.range_add, List.map_append, List.map_map]
    have hBaseCrPart : (List.range n₀).map (fun r =>
        (pArcFn fT fM fB (4 * r), pArcFn fT fM fB (4 * r + 1),
         pArcFn fT fM fB (4 * r + 2), pArcFn fT fM fB (4 * r + 3),
         allPos.getD r true)) = baseCr := by
      dsimp only [baseCr]
      apply List.map_congr_left
      intro r hr_range
      have hr : r < n₀ := List.mem_range.mp hr_range
      rw [(hBaseInv fT fM fB (4 * r) (by omega)).1,
          (hBaseInv fT fM fB (4 * r + 1) (by omega)).1,
          (hBaseInv fT fM fB (4 * r + 2) (by omega)).1,
          (hBaseInv fT fM fB (4 * r + 3) (by omega)).1]
      have hPosExt : allPos.getD r true = extPos.getD r true := by
        dsimp only [allPos]
        rw [List.getD, List.getD, List.getElem?_append_left hr]
      rw [hPosExt]
    rw [hBaseCrPart]
    have hRange3 : List.range 3 = [0, 1, 2] := rfl
    rw [hRange3]
    simp only [List.map_cons, List.map_nil, Function.comp_apply, add_zero,
      hPos0, hPos1, hPos2,
      hTM_even.1, hTM_even.2.1, hTM_odd.1, hTM_odd.2.1,
      hTB_even.1, hTB_even.2.1, hTB_odd.1, hTB_odd.2.1,
      hMB_even.1, hMB_even.2.1, hMB_odd.1, hMB_odd.2.1,
      mkRawR3Side, mkSingleCrossing]
    cases fT <;> cases fM <;> cases fB <;> rfl
  · 
    dsimp only
    have hMul : 4 * (n₀ + 3) = 4 * n₀ + 12 := by omega
    rw [hMul, List.range_add, List.map_append, List.map_map]
    have hBaseScPart : (List.range (4 * n₀)).map (pSurfFn fT fM fB) = baseSc := by
      dsimp only [baseSc]
      apply List.map_congr_left
      intro p hp_range
      exact (hBaseInv fT fM fB p (List.mem_range.mp hp_range)).2
    rw [hBaseScPart]
    have hRange12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
    rw [hRange12]
    simp only [List.map_cons, List.map_nil, Function.comp_apply, add_zero,
      hTM_even.2.2.1, hTM_even.2.2.2, hTM_odd.2.2.1, hTM_odd.2.2.2,
      hTB_even.2.2.1, hTB_even.2.2.2, hTB_odd.2.2.1, hTB_odd.2.2.2,
      hMB_even.2.2.1, hMB_even.2.2.2, hMB_odd.2.2.1, hMB_odd.2.2.2,
      mkRawR3Side, mkSingleCrossing, sT, sM, sB]
    cases fT <;> cases fM <;> cases fB <;> simp [List.append_assoc]


theorem r3_valid_tail_color_forcing (L' base : CheckerboardLink)
    (posTM posTB posMB fT fM fB : Bool)
    (aT aM aB mT mM mB bT bM bB sT sM sB : ℕ)
    (hVal : IsValidCheckerboardLink L')
    (hBaseCC : base.cornerColor.length = 4 * base.crossings.length)
    (hBaseSC : base.portSurfComp.length = 4 * base.crossings.length)
    (hNdM : List.Nodup [mT, mM, mB])
    (hDisjM : ∀ m ∈ [mT, mM, mB],
      m ∉ diagramAllArcsFlat base.crossings ∧
      m ∉ [aT, aM, aB, bT, bM, bB])
    (hNF : L'.numFree = base.numFree)
    (hFRC : L'.freeRightColor = base.freeRightColor)
    (hNSC : L'.numSecondComps = base.numSecondComps)
    (hFSC : L'.freeSurfComp = base.freeSurfComp)
    (hTakeCC : L'.cornerColor.take (4 * base.crossings.length) = base.cornerColor) :
    let c0 := L'.cornerColor.getD (4 * base.crossings.length) false
    let cand := mkRawR3Side base posTM posTB posMB fT fM fB
      aT aM aB mT mM mB bT bM bB c0 sT sM sB
    L'.crossings = cand.crossings →
    L'.portSurfComp = cand.portSurfComp →
    L'.cornerColor.getD (4 * (base.crossings.length + 1)) false = !c0 ∧
    L'.cornerColor.getD (4 * (base.crossings.length + 2)) false = c0 ∧
    L' = cand :=
by
  intro c0 cand hCr hPSC
  let n₀ := base.crossings.length
  have hCandCrLen : cand.crossings.length = n₀ + 3 := by
    dsimp only [cand, mkRawR3Side, mkSingleCrossing, n₀]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hCrLen : L'.crossings.length = n₀ + 3 := by
    rw [hCr, hCandCrLen]
  rcases hVal with ⟨_, hCCLen, _, _, _, hCB1, hCB2, _⟩
  have hCCLen' : L'.cornerColor.length = 4 * (n₀ + 3) := by
    rw [hCCLen, hCrLen]
  have hBlock0 : ∀ r < n₀ + 3,
      L'.cornerColor.getD (4 * r + 0) false = L'.cornerColor.getD (4 * r) false := by
    intro r _
    simp
  have hBlock1 : ∀ r < n₀ + 3,
      L'.cornerColor.getD (4 * r + 1) false = !L'.cornerColor.getD (4 * r) false := by
    intro r hr
    have h := hCB1 r (by omega) 0 (by omega)
    simpa using h
  have hBlock2 : ∀ r < n₀ + 3,
      L'.cornerColor.getD (4 * r + 2) false = L'.cornerColor.getD (4 * r) false := by
    intro r hr
    have h := hCB1 r (by omega) 1 (by omega)
    change L'.cornerColor.getD (4 * r + 2) false = !L'.cornerColor.getD (4 * r + 1) false at h
    rw [h, hBlock1 r hr, Bool.not_not]
  have hBlock3 : ∀ r < n₀ + 3,
      L'.cornerColor.getD (4 * r + 3) false = !L'.cornerColor.getD (4 * r) false := by
    intro r hr
    have h := hCB1 r (by omega) 2 (by omega)
    change L'.cornerColor.getD (4 * r + 3) false = !L'.cornerColor.getD (4 * r + 2) false at h
    rw [h, hBlock2 r hr]

  have hSigmaUniq : ∀ (D : PlanarDiagram) (p qStar m : ℕ),
      p < 4 * D.length →
      qStar < 4 * D.length →
      qStar ≠ p →
      (diagramAllArcsFlat D).getD p 0 = m →
      (diagramAllArcsFlat D).getD qStar 0 = m →
      (∀ q < 4 * D.length, (diagramAllArcsFlat D).getD q 0 = m → q = p ∨ q = qStar) →
      sigmaArcFlat D p = qStar := by
    intro D p qStar m _hp hqStar hne hp_eq hqStar_eq hOnly
    unfold sigmaArcFlat
    dsimp only
    rw [hp_eq]
    have hPredStar : ((qStar != p) && ((diagramAllArcsFlat D).getD qStar 0 == m)) = true := by
      rw [hqStar_eq]
      simp [hne]
    cases hF : (List.range (4 * D.length)).find?
        (fun q => (q != p) && ((diagramAllArcsFlat D).getD q 0 == m)) with
    | none =>
        have hNone := (List.find?_eq_none.mp hF) qStar (List.mem_range.mpr hqStar)
        exact False.elim (hNone hPredStar)
    | some q =>
        have hq_lt : q < 4 * D.length := List.mem_range.mp (List.mem_of_find?_eq_some hF)
        have hPredQ := List.find?_some hF
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hPredQ
        rcases hOnly q hq_lt hPredQ.2 with rfl | rfl
        · exact False.elim (hPredQ.1 rfl)
        · rfl

  have hFlatLen : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons hd tl ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢
        omega

  let mkT12 := fun (pTM pTB pMB bFT bFM bFB : Bool) =>
    let inT_TM := if bFT then aT else mT
    let outT_TM := if bFT then mT else bT
    let inT_TB := if bFT then mT else aT
    let outT_TB := if bFT then bT else mT
    let inM_TM := if bFM then aM else mM
    let outM_TM := if bFM then mM else bM
    let inM_MB := if bFM then mM else aM
    let outM_MB := if bFM then bM else mM
    let inB_TB := if bFB then aB else mB
    let outB_TB := if bFB then mB else bB
    let inB_MB := if bFB then mB else aB
    let outB_MB := if bFB then bB else mB
    ([inM_TM, if pTM then outT_TM else inT_TM, outM_TM, if pTM then inT_TM else outT_TM,
      inB_TB, if pTB then outT_TB else inT_TB, outB_TB, if pTB then inT_TB else outT_TB,
      inB_MB, if pMB then outM_MB else inM_MB, outB_MB, if pMB then inM_MB else outM_MB] : List ℕ)

  let B := diagramAllArcsFlat base.crossings
  let T12 : List ℕ := mkT12 posTM posTB posMB fT fM fB
  have hBLen : B.length = 4 * n₀ := hFlatLen base.crossings
  have hArcsEq : diagramAllArcsFlat L'.crossings = B ++ T12 := by
    rw [hCr]
    dsimp only [T12, mkT12]
    cases fT <;> cases fM <;> cases fB <;>
      simp [cand, mkRawR3Side, mkSingleCrossing, diagramAllArcsFlat, List.flatMap_append, B]

  have hPrefixNe : ∀ m ∈ [mT, mM, mB], ∀ q < 4 * n₀,
      (diagramAllArcsFlat L'.crossings).getD q 0 ≠ m := by
    intro m hm q hq heq
    have hqB : q < B.length := by omega
    have hGet : (diagramAllArcsFlat L'.crossings).getD q 0 = B[q]'hqB := by
      rw [hArcsEq]
      simp [List.getD, List.getElem?_append_left hqB, List.getElem?_eq_getElem hqB]
    rw [hGet] at heq
    subst heq
    exact (hDisjM _ hm).1 (List.getElem_mem hqB)

  have hTailGetD : ∀ idx : ℕ,
      (diagramAllArcsFlat L'.crossings).getD (4 * n₀ + idx) 0 = T12.getD idx 0 := by
    intro idx
    rw [hArcsEq, ← hBLen]
    simp [List.getD, List.getElem?_append_right (Nat.le_add_right B.length idx)]

  have hmT_mem : mT ∈ [mT, mM, mB] := by simp
  have hmM_mem : mM ∈ [mT, mM, mB] := by simp
  have hNd1 := List.nodup_cons.mp hNdM
  have hNd2 := List.nodup_cons.mp hNd1.2
  have hmT_ne_mM : mT ≠ mM := fun h => hNd1.1 (by simp [h])
  have hmT_ne_mB : mT ≠ mB := fun h => hNd1.1 (by simp [h])
  have hmM_ne_mB : mM ≠ mB := fun h => hNd2.1 (by simp [h])
  have hmT_disj := (hDisjM mT hmT_mem).2
  have hmM_disj := (hDisjM mM hmM_mem).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmT_disj hmM_disj
  rcases hmT_disj with ⟨hmT_aT, hmT_aM, hmT_aB, hmT_bT, hmT_bM, hmT_bB⟩
  rcases hmM_disj with ⟨hmM_aT, hmM_aM, hmM_aB, hmM_bT, hmM_bM, hmM_bB⟩

  
  let j₁ : ℕ := if fT == posTM then 1 else 3
  let j₂ : ℕ := if fT == posTB then 3 else 1
  have hj₁_lt : j₁ < 4 := by dsimp [j₁]; split_ifs <;> omega
  have hj₂_lt : j₂ < 4 := by dsimp [j₂]; split_ifs <;> omega
  have hT12_j₁ : T12.getD j₁ 0 = mT := by
    dsimp only [T12, mkT12, j₁]
    cases fT <;> cases posTM <;> rfl
  have hT12_j₂ : T12.getD (4 + j₂) 0 = mT := by
    dsimp only [T12, mkT12, j₂]
    cases fT <;> cases posTB <;> rfl
  have hOnly_mT_gen : ∀ (pTM pTB pMB bFT bFM bFB : Bool), ∀ idx < 12,
      (mkT12 pTM pTB pMB bFT bFM bFB).getD idx 0 = mT →
      idx = (if bFT == pTM then 1 else 3) ∨ idx = 4 + (if bFT == pTB then 3 else 1) := by
    intro pTM pTB pMB bFT bFM bFB idx hidx h
    interval_cases idx
    · cases bFM
      · exact False.elim (hmT_ne_mM h.symm)
      · exact False.elim (hmT_aM h.symm)
    · cases bFT <;> cases pTM
      · exact Or.inl rfl
      · exact False.elim (hmT_bT h.symm)
      · exact False.elim (hmT_aT h.symm)
      · exact Or.inl rfl
    · cases bFM
      · exact False.elim (hmT_bM h.symm)
      · exact False.elim (hmT_ne_mM h.symm)
    · cases bFT <;> cases pTM
      · exact False.elim (hmT_bT h.symm)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact False.elim (hmT_aT h.symm)
    · cases bFB
      · exact False.elim (hmT_ne_mB h.symm)
      · exact False.elim (hmT_aB h.symm)
    · cases bFT <;> cases pTB
      · exact False.elim (hmT_aT h.symm)
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact False.elim (hmT_bT h.symm)
    · cases bFB
      · exact False.elim (hmT_bB h.symm)
      · exact False.elim (hmT_ne_mB h.symm)
    · cases bFT <;> cases pTB
      · exact Or.inr rfl
      · exact False.elim (hmT_aT h.symm)
      · exact False.elim (hmT_bT h.symm)
      · exact Or.inr rfl
    · cases bFB
      · exact False.elim (hmT_aB h.symm)
      · exact False.elim (hmT_ne_mB h.symm)
    · cases bFM <;> cases pMB
      · exact False.elim (hmT_aM h.symm)
      · exact False.elim (hmT_ne_mM h.symm)
      · exact False.elim (hmT_ne_mM h.symm)
      · exact False.elim (hmT_bM h.symm)
    · cases bFB
      · exact False.elim (hmT_ne_mB h.symm)
      · exact False.elim (hmT_bB h.symm)
    · cases bFM <;> cases pMB
      · exact False.elim (hmT_ne_mM h.symm)
      · exact False.elim (hmT_aM h.symm)
      · exact False.elim (hmT_bM h.symm)
      · exact False.elim (hmT_ne_mM h.symm)
  have hT12_only_mT : ∀ idx < 12, T12.getD idx 0 = mT → idx = j₁ ∨ idx = 4 + j₂ :=
    hOnly_mT_gen posTM posTB posMB fT fM fB

  have hSigma_mT : sigmaArcFlat L'.crossings (4 * n₀ + j₁) = 4 * (n₀ + 1) + j₂ := by
    apply hSigmaUniq L'.crossings (4 * n₀ + j₁) (4 * (n₀ + 1) + j₂) mT
    · omega
    · omega
    · omega
    · rw [hTailGetD, hT12_j₁]
    · rw [show 4 * (n₀ + 1) + j₂ = 4 * n₀ + (4 + j₂) by omega, hTailGetD, hT12_j₂]
    · intro q hq hq_eq
      by_cases hq_pre : q < 4 * n₀
      · exact False.elim (hPrefixNe mT hmT_mem q hq_pre hq_eq)
      · have hidx_lt : q - 4 * n₀ < 12 := by omega
        have hq_split : q = 4 * n₀ + (q - 4 * n₀) := by omega
        rw [hq_split, hTailGetD] at hq_eq
        rcases hT12_only_mT (q - 4 * n₀) hidx_lt hq_eq with h1 | h2
        · left; omega
        · right; omega

  have hcTB : L'.cornerColor.getD (4 * (n₀ + 1)) false = !c0 := by
    have hcb := hCB2 n₀ (by omega) j₁ hj₁_lt
    rw [hSigma_mT] at hcb
    have hLhs : L'.cornerColor.getD (4 * (n₀ + 1) + j₂) false =
        !L'.cornerColor.getD (4 * (n₀ + 1)) false := by
      dsimp only [j₂]
      split_ifs
      · exact hBlock3 (n₀ + 1) (by omega)
      · exact hBlock1 (n₀ + 1) (by omega)
    have hRhs : L'.cornerColor.getD (4 * n₀ + (j₁ + 3) % 4) false = c0 := by
      dsimp only [j₁, c0, n₀]
      split_ifs
      · exact hBlock0 base.crossings.length (by omega)
      · exact hBlock2 base.crossings.length (by omega)
    rw [hLhs, hRhs] at hcb
    have hnot := congrArg Bool.not hcb
    simpa using hnot

  
  let k₁ : ℕ := if fM then 2 else 0
  let k₂ : ℕ := if fM == posMB then 3 else 1
  have hk₁_lt : k₁ < 4 := by dsimp [k₁]; split_ifs <;> omega
  have hk₂_lt : k₂ < 4 := by dsimp [k₂]; split_ifs <;> omega
  have hT12_k₁ : T12.getD k₁ 0 = mM := by
    dsimp only [T12, mkT12, k₁]
    cases fM <;> rfl
  have hT12_k₂ : T12.getD (8 + k₂) 0 = mM := by
    dsimp only [T12, mkT12, k₂]
    cases fM <;> cases posMB <;> rfl
  have hOnly_mM_gen : ∀ (pTM pTB pMB bFT bFM bFB : Bool), ∀ idx < 12,
      (mkT12 pTM pTB pMB bFT bFM bFB).getD idx 0 = mM →
      idx = (if bFM then 2 else 0) ∨ idx = 8 + (if bFM == pMB then 3 else 1) := by
    intro pTM pTB pMB bFT bFM bFB idx hidx h
    interval_cases idx
    · cases bFM
      · exact Or.inl rfl
      · exact False.elim (hmM_aM h.symm)
    · cases bFT <;> cases pTM
      · exact False.elim (hmT_ne_mM h)
      · exact False.elim (hmM_bT h.symm)
      · exact False.elim (hmM_aT h.symm)
      · exact False.elim (hmT_ne_mM h)
    · cases bFM
      · exact False.elim (hmM_bM h.symm)
      · exact Or.inl rfl
    · cases bFT <;> cases pTM
      · exact False.elim (hmM_bT h.symm)
      · exact False.elim (hmT_ne_mM h)
      · exact False.elim (hmT_ne_mM h)
      · exact False.elim (hmM_aT h.symm)
    · cases bFB
      · exact False.elim (hmM_ne_mB h.symm)
      · exact False.elim (hmM_aB h.symm)
    · cases bFT <;> cases pTB
      · exact False.elim (hmM_aT h.symm)
      · exact False.elim (hmT_ne_mM h)
      · exact False.elim (hmT_ne_mM h)
      · exact False.elim (hmM_bT h.symm)
    · cases bFB
      · exact False.elim (hmM_bB h.symm)
      · exact False.elim (hmM_ne_mB h.symm)
    · cases bFT <;> cases pTB
      · exact False.elim (hmT_ne_mM h)
      · exact False.elim (hmM_aT h.symm)
      · exact False.elim (hmM_bT h.symm)
      · exact False.elim (hmT_ne_mM h)
    · cases bFB
      · exact False.elim (hmM_aB h.symm)
      · exact False.elim (hmM_ne_mB h.symm)
    · cases bFM <;> cases pMB
      · exact False.elim (hmM_aM h.symm)
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact False.elim (hmM_bM h.symm)
    · cases bFB
      · exact False.elim (hmM_ne_mB h.symm)
      · exact False.elim (hmM_bB h.symm)
    · cases bFM <;> cases pMB
      · exact Or.inr rfl
      · exact False.elim (hmM_aM h.symm)
      · exact False.elim (hmM_bM h.symm)
      · exact Or.inr rfl
  have hT12_only_mM : ∀ idx < 12, T12.getD idx 0 = mM → idx = k₁ ∨ idx = 8 + k₂ :=
    hOnly_mM_gen posTM posTB posMB fT fM fB

  have hSigma_mM : sigmaArcFlat L'.crossings (4 * n₀ + k₁) = 4 * (n₀ + 2) + k₂ := by
    apply hSigmaUniq L'.crossings (4 * n₀ + k₁) (4 * (n₀ + 2) + k₂) mM
    · omega
    · omega
    · omega
    · rw [hTailGetD, hT12_k₁]
    · rw [show 4 * (n₀ + 2) + k₂ = 4 * n₀ + (8 + k₂) by omega, hTailGetD, hT12_k₂]
    · intro q hq hq_eq
      by_cases hq_pre : q < 4 * n₀
      · exact False.elim (hPrefixNe mM hmM_mem q hq_pre hq_eq)
      · have hidx_lt : q - 4 * n₀ < 12 := by omega
        have hq_split : q = 4 * n₀ + (q - 4 * n₀) := by omega
        rw [hq_split, hTailGetD] at hq_eq
        rcases hT12_only_mM (q - 4 * n₀) hidx_lt hq_eq with h1 | h2
        · left; omega
        · right; omega

  have hcMB : L'.cornerColor.getD (4 * (n₀ + 2)) false = c0 := by
    have hcb := hCB2 n₀ (by omega) k₁ hk₁_lt
    rw [hSigma_mM] at hcb
    have hLhs : L'.cornerColor.getD (4 * (n₀ + 2) + k₂) false =
        !L'.cornerColor.getD (4 * (n₀ + 2)) false := by
      dsimp only [k₂]
      split_ifs
      · exact hBlock3 (n₀ + 2) (by omega)
      · exact hBlock1 (n₀ + 2) (by omega)
    have hRhs : L'.cornerColor.getD (4 * n₀ + (k₁ + 3) % 4) false = !c0 := by
      dsimp only [k₁, c0, n₀]
      split_ifs
      · exact hBlock1 base.crossings.length (by omega)
      · exact hBlock3 base.crossings.length (by omega)
    rw [hLhs, hRhs] at hcb
    have hnot := congrArg Bool.not hcb
    simpa using hnot

  
  let candTail12 : List Bool :=
    [c0, !c0, c0, !c0, !c0, !(!c0), !c0, !(!c0), c0, !c0, c0, !c0]
  have hCandCC : cand.cornerColor = base.cornerColor ++ candTail12 := by
    dsimp only [cand, mkRawR3Side, mkSingleCrossing, candTail12]
    cases fT <;> cases fM <;> cases fB <;> simp [List.append_assoc]
  have hCC_eq : L'.cornerColor = cand.cornerColor := by
    rw [hCandCC]
    apply List.ext_getElem
    · rw [List.length_append, hBaseCC, hCCLen']
      simp only [candTail12, List.length_cons, List.length_nil]
      omega
    · intro i h₁ h₂
      by_cases hi : i < 4 * n₀
      · have hi_base : i < base.cornerColor.length := by omega
        rw [List.getElem_append_left hi_base]
        have h_take_len : i < (L'.cornerColor.take (4 * base.crossings.length)).length := by
          rw [hTakeCC]; exact hi_base
        have h_eq1 : (L'.cornerColor.take (4 * base.crossings.length))[i]'h_take_len =
            L'.cornerColor[i]'h₁ := List.getElem_take
        rw [← h_eq1]
        have h_getD := congrArg (fun xs => xs.getD i false) hTakeCC
        simp only [List.getD, List.getElem?_eq_getElem h_take_len,
          List.getElem?_eq_getElem hi_base, Option.getD_some] at h_getD
        exact h_getD
      · have hi_ge : base.cornerColor.length ≤ i := by omega
        have hL_getD : L'.cornerColor[i]'h₁ = L'.cornerColor.getD i false := by
          simp [List.getD, List.getElem?_eq_getElem h₁]
        have hR_getD : (base.cornerColor ++ candTail12)[i]'h₂ =
            (base.cornerColor ++ candTail12).getD i false := by
          simp [List.getD, List.getElem?_eq_getElem h₂]
        rw [hL_getD, hR_getD]
        let k := i - 4 * n₀
        have hk_lt : k < 12 := by
          simp only [List.length_append, candTail12, List.length_cons, List.length_nil] at h₂
          omega
        have hi_eq : i = 4 * n₀ + k := by omega
        rw [hi_eq]
        have hAppR : (base.cornerColor ++ candTail12).getD (4 * n₀ + k) false =
            candTail12.getD k false := by
          have hBaseLen0 : 4 * n₀ = base.cornerColor.length := hBaseCC.symm
          rw [hBaseLen0]
          simp [List.getD, List.getElem?_append_right (Nat.le_add_right _ k)]
        rw [hAppR]
        interval_cases k
        · simp [candTail12, c0, n₀]
        · simpa [candTail12, c0, n₀] using hBlock1 base.crossings.length (by omega)
        · simpa [candTail12, c0, n₀] using hBlock2 base.crossings.length (by omega)
        · simpa [candTail12, c0, n₀] using hBlock3 base.crossings.length (by omega)
        · rw [show 4 * n₀ + 4 = 4 * (n₀ + 1) + 0 by omega, hBlock0 (n₀ + 1) (by omega), hcTB]
          rfl
        · rw [show 4 * n₀ + 5 = 4 * (n₀ + 1) + 1 by omega, hBlock1 (n₀ + 1) (by omega), hcTB]
          rfl
        · rw [show 4 * n₀ + 6 = 4 * (n₀ + 1) + 2 by omega, hBlock2 (n₀ + 1) (by omega), hcTB]
          rfl
        · rw [show 4 * n₀ + 7 = 4 * (n₀ + 1) + 3 by omega, hBlock3 (n₀ + 1) (by omega), hcTB]
          rfl
        · rw [show 4 * n₀ + 8 = 4 * (n₀ + 2) + 0 by omega, hBlock0 (n₀ + 2) (by omega), hcMB]
          rfl
        · rw [show 4 * n₀ + 9 = 4 * (n₀ + 2) + 1 by omega, hBlock1 (n₀ + 2) (by omega), hcMB]
          rfl
        · rw [show 4 * n₀ + 10 = 4 * (n₀ + 2) + 2 by omega, hBlock2 (n₀ + 2) (by omega), hcMB]
          rfl
        · rw [show 4 * n₀ + 11 = 4 * (n₀ + 2) + 3 by omega, hBlock3 (n₀ + 2) (by omega), hcMB]
          rfl

  have hEq : L' = cand := by
    have hCandEta : cand = CheckerboardLink.mk cand.crossings base.numFree cand.cornerColor
        base.freeRightColor base.numSecondComps cand.portSurfComp base.freeSurfComp := rfl
    rw [hCandEta]
    change CheckerboardLink.mk L'.crossings L'.numFree L'.cornerColor L'.freeRightColor
        L'.numSecondComps L'.portSurfComp L'.freeSurfComp = _
    rw [hCr, hNF, hCC_eq, hFRC, hNSC, hPSC, hFSC]

  exact ⟨hcTB, hcMB, hEq⟩


theorem r3_triad_arc_and_port_sync : ∀ (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
      (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
      (T : R3LocalTriadData),
      CommonTriRegular polys₁ polys₂ i L₁ A B C L₂ →
      TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂ →
      IsValidSurfLabeling polys₁ scs q →
      IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q) →
      IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q) →
      R3LocalTriadSpec polys₁ polys₂ i L₁ A B C T →
      ∃ (L₁' L₂' base : CheckerboardLink)
        (aT aM aB mT mM mB bT bM bB sT sM sB : ℕ),
        IsValidCheckerboardLink L₁' ∧
        IsValidCheckerboardLink L₂' ∧
        DiagramPermEquiv (extractCheckerboardLink polys₁ scs q) L₁' ∧
        DiagramPermEquiv L₂' (extractCheckerboardLink polys₂ scs q) ∧
        base.cornerColor.length = 4 * base.crossings.length ∧
        base.portSurfComp.length = 4 * base.crossings.length ∧
        List.Nodup [aT, aM, aB] ∧
        List.Nodup [bT, bM, bB] ∧
        List.Nodup [mT, mM, mB] ∧
        (∀ m ∈ [mT, mM, mB],
          m ∉ diagramAllArcsFlat base.crossings ∧
          m ∉ [aT, aM, aB, bT, bM, bB]) ∧
        r3Corner0 polys₁ T.crTB₁ = !r3Corner0 polys₁ T.crTM₁ ∧
        r3Corner0 polys₁ T.crMB₁ = r3Corner0 polys₁ T.crTM₁ ∧
        r3Corner0 polys₂ T.crTB₂ = !r3Corner0 polys₂ T.crTM₂ ∧
        r3Corner0 polys₂ T.crMB₂ = r3Corner0 polys₂ T.crTM₂ ∧
        L₁' = mkRawR3Side base T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
          (r3F_T1 T) (r3F_M1 T) (r3F_B1 T)
          aT aM aB mT mM mB bT bM bB (r3Corner0 polys₁ T.crTM₁) sT sM sB ∧
        L₂' = mkRawR3Side base T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
          (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T))
          aT aM aB mT mM mB bT bM bB (r3Corner0 polys₂ T.crTM₂) sT sM sB :=
by
  intro polys₁ polys₂ scs q i L₁ A B C L₂ T hCom hSync _hSurf hVal₁ hVal₂ hTriad
  obtain ⟨ext₁, ext₂, itemsList,
    hNd₁, hMem₁, hNd₂, hMem₂, _hExtLen, hPos₁, hPos₂, hExtCC,
    hItemsLen, hItemSpec, hEvs₁, hEvs₂⟩ :=
    r3_can_crossings_and_comp_items_sync polys₁ polys₂ scs q i L₁ A B C L₂ T
      hCom hSync hTriad
  let can₁ := ext₁ ++ [T.crTM₁, T.crTB₁, T.crMB₁]
  let can₂ := ext₂ ++ [T.crTM₂, T.crTB₂, T.crMB₂]
  let extComps := ext₁.map (fun cr => (cr.cU, cr.cO))
  let extPos := ext₁.map RawPolyCrossing.isPos
  rcases hSync with ⟨hPolysLen, _, hCat₁, hCat₂, _, _, _, hFreeGerm, _⟩
  let L₁' := extractFromCanCrossings polys₁ scs q can₁
  let L₂' := extractFromCanCrossings polys₂ scs q can₂
  obtain ⟨hVal₁', hPerm₁, _, hBuild₁⟩ :=
    canonical_crossing_perm_extraction polys₁ scs q can₁ hCat₁ hVal₁ hNd₁ hMem₁
  obtain ⟨hVal₂', _, hPerm₂, hBuild₂⟩ :=
    canonical_crossing_perm_extraction polys₂ scs q can₂ hCat₂ hVal₂ hNd₂ hMem₂
  obtain ⟨baseCr, baseSc, aT, aM, aB, mT, mM, mB, bT, bM, bB,
    hBaseCrLen, hBaseScLen, hNdA, hNdB, hNdM, hDisjM, hItemSync⟩ :=
    r3_item_table_to_arc_and_surf_sync scs extComps extPos
      T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
      T.ckT.1 T.ckM.1 T.ckB.1 itemsList hItemSpec
  let sT := scs.getD T.ckT.1 0
  let sM := scs.getD T.ckM.1 0
  let sB := scs.getD T.ckB.1 0
  let base : CheckerboardLink :=
    { crossings := baseCr
      numFree := L₁'.numFree
      cornerColor := ext₁.flatMap (CrossingCornerBlock polys₁)
      freeRightColor := L₁'.freeRightColor
      numSecondComps := q
      portSurfComp := baseSc
      freeSurfComp := L₁'.freeSurfComp }
  have hCCB_len : ∀ (P : List (List R3)) (cr : RawPolyCrossing),
      (CrossingCornerBlock P cr).length = 4 := by
    intro P cr
    simp [CrossingCornerBlock]
  have hFlatCC_len : ∀ (P : List (List R3)) (xs : List RawPolyCrossing),
      (xs.flatMap (CrossingCornerBlock P)).length = 4 * xs.length := by
    intro P xs
    induction xs with
    | nil => simp
    | cons hd tl ih =>
        rw [List.flatMap_cons, List.length_append, hCCB_len, ih, List.length_cons]
        omega
  have hExtPosLen : extPos.length = ext₁.length := by simp [extPos]
  have hBaseCrExt : base.crossings.length = ext₁.length := hBaseCrLen.trans hExtPosLen
  have hBaseCC : base.cornerColor.length = 4 * base.crossings.length := by
    dsimp only [base]
    rw [hFlatCC_len, hBaseCrExt]
  have hBaseSC : base.portSurfComp.length = 4 * base.crossings.length := by
    dsimp only [base]
    rw [hBaseScLen, hExtPosLen, hBaseCrExt]
  have hEmpty_eq : ∀ c < polys₁.length,
      (compCrossingEvents can₂ c).isEmpty = (compCrossingEvents can₁ c).isEmpty := by
    intro c hc
    have hc_items : c < itemsList.length := hItemsLen.symm ▸ hc
    have hc₂ : c < polys₂.length := hPolysLen ▸ hc
    have hGet₁ := congrArg (fun L => L[c]?) hEvs₁
    simp only [List.getElem?_map, List.getElem?_range hc, Option.map_some,
      List.getElem?_eq_getElem hc_items, Option.some.injEq] at hGet₁
    have hGet₂ := congrArg (fun L => L[c]?) hEvs₂
    simp only [List.getElem?_map, List.getElem?_range hc₂, Option.map_some,
      List.getElem?_eq_getElem hc_items, Option.some.injEq] at hGet₂
    have hE₁ : (compCrossingEvents can₁ c).isEmpty = (itemsList[c]'hc_items).isEmpty := by
      simpa using congrArg List.isEmpty hGet₁
    have hE₂ : (compCrossingEvents can₂ c).isEmpty = (itemsList[c]'hc_items).isEmpty := by
      simpa using congrArg List.isEmpty hGet₂
    exact hE₂.trans hE₁.symm
  let freeComps₁ := (List.range polys₁.length).filter (fun c =>
    (compCrossingEvents can₁ c).isEmpty)
  let freeComps₂ := (List.range polys₂.length).filter (fun c =>
    (compCrossingEvents can₂ c).isEmpty)
  have hFreeComps : freeComps₂ = freeComps₁ := by
    dsimp only [freeComps₁, freeComps₂]
    rw [← hPolysLen]
    apply List.filter_congr
    intro c hc
    exact hEmpty_eq c (List.mem_range.mp hc)
  have hNF₂ : L₂'.numFree = base.numFree := by
    dsimp only [L₂', L₁', base, extractFromCanCrossings]
    exact congrArg List.length hFreeComps
  have hFRC₂ : L₂'.freeRightColor = base.freeRightColor := by
    dsimp only [L₂', L₁', base, extractFromCanCrossings]
    change freeComps₂.map (fun c => FreeEdge0RightGerm polys₂ c) =
      freeComps₁.map (fun c => FreeEdge0RightGerm polys₁ c)
    rw [hFreeComps]
    apply List.map_congr_left
    intro c hc
    exact hFreeGerm c (List.mem_range.mp (List.mem_of_mem_filter hc))
  have hNSC₂ : L₂'.numSecondComps = base.numSecondComps := rfl
  have hFSC₂ : L₂'.freeSurfComp = base.freeSurfComp := by
    dsimp only [L₂', L₁', base, extractFromCanCrossings]
    exact congrArg (fun fc => fc.map (fun c => scs.getD c 0)) hFreeComps
  have hTailCC : ∀ (P : List (List R3)) (crA crB crC : RawPolyCrossing) (cc : List Bool),
      cc = base.cornerColor ++
        (CrossingCornerBlock P crA ++ (CrossingCornerBlock P crB ++ CrossingCornerBlock P crC)) →
      cc.take (4 * base.crossings.length) = base.cornerColor ∧
      cc.getD (4 * base.crossings.length) false = r3Corner0 P crA ∧
      cc.getD (4 * (base.crossings.length + 1)) false = r3Corner0 P crB ∧
      cc.getD (4 * (base.crossings.length + 2)) false = r3Corner0 P crC := by
    intro P crA crB crC cc hcc
    subst hcc
    have hGetD0 : ∀ (xs ys : List Bool), (xs ++ ys).getD xs.length false = ys.getD 0 false := by
      intro xs ys
      simp only [List.getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    have hLen0 : 4 * base.crossings.length = base.cornerColor.length := hBaseCC.symm
    have hLenA : (CrossingCornerBlock P crA).length = 4 := hCCB_len P crA
    have hLenB : (CrossingCornerBlock P crB).length = 4 := hCCB_len P crB
    have hLen1 : 4 * (base.crossings.length + 1) =
        (base.cornerColor ++ CrossingCornerBlock P crA).length := by
      rw [List.length_append, hBaseCC, hLenA]; omega
    have hLen2 : 4 * (base.crossings.length + 2) =
        (base.cornerColor ++ CrossingCornerBlock P crA ++ CrossingCornerBlock P crB).length := by
      rw [List.length_append, List.length_append, hBaseCC, hLenA, hLenB]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLen0]
      exact List.take_left
    · rw [hLen0, hGetD0]
      simp [r3Corner0, List.getD, hLenA]
    · rw [← List.append_assoc, hLen1, hGetD0]
      simp [r3Corner0, List.getD, hLenB]
    · rw [← List.append_assoc, ← List.append_assoc, hLen2, hGetD0]
      rfl
  have hCC₁_expand : L₁'.cornerColor = base.cornerColor ++
      (CrossingCornerBlock polys₁ T.crTM₁ ++
        (CrossingCornerBlock polys₁ T.crTB₁ ++ CrossingCornerBlock polys₁ T.crMB₁)) := by
    dsimp only [L₁', base, extractFromCanCrossings, can₁]
    simp [List.flatMap_append]
  obtain ⟨hTakeCC₁, hcTM₁_eq, hcTB₁_eq, hcMB₁_eq⟩ :=
    hTailCC polys₁ T.crTM₁ T.crTB₁ T.crMB₁ L₁'.cornerColor hCC₁_expand
  have hCC₂_expand : L₂'.cornerColor = base.cornerColor ++
      (CrossingCornerBlock polys₂ T.crTM₂ ++
        (CrossingCornerBlock polys₂ T.crTB₂ ++ CrossingCornerBlock polys₂ T.crMB₂)) := by
    dsimp only [L₂', base, extractFromCanCrossings, can₂]
    rw [List.flatMap_append, hExtCC]
    simp
  obtain ⟨hTakeCC₂, hcTM₂_eq, hcTB₂_eq, hcMB₂_eq⟩ :=
    hTailCC polys₂ T.crTM₂ T.crTB₂ T.crMB₂ L₂'.cornerColor hCC₂_expand
  have hPair₁ : (L₁'.crossings, L₁'.portSurfComp) =
      ((mkRawR3Side base T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
          (r3F_T1 T) (r3F_M1 T) (r3F_B1 T)
          aT aM aB mT mM mB bT bM bB
          (L₁'.cornerColor.getD (4 * base.crossings.length) false) sT sM sB).crossings,
       (mkRawR3Side base T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
          (r3F_T1 T) (r3F_M1 T) (r3F_B1 T)
          aT aM aB mT mM mB bT bM bB
          (L₁'.cornerColor.getD (4 * base.crossings.length) false) sT sM sB).portSurfComp) := by
    rw [hBuild₁, hPos₁, hEvs₁]
    exact hItemSync (r3F_T1 T) (r3F_M1 T) (r3F_B1 T)
  have hPair₂ : (L₂'.crossings, L₂'.portSurfComp) =
      ((mkRawR3Side base T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
          (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T))
          aT aM aB mT mM mB bT bM bB
          (L₂'.cornerColor.getD (4 * base.crossings.length) false) sT sM sB).crossings,
       (mkRawR3Side base T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
          (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T))
          aT aM aB mT mM mB bT bM bB
          (L₂'.cornerColor.getD (4 * base.crossings.length) false) sT sM sB).portSurfComp) := by
    rw [hBuild₂, hPos₂, hEvs₂]
    exact hItemSync (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T))
  obtain ⟨hColTB₁, hColMB₁, hEq₁⟩ :=
    r3_valid_tail_color_forcing L₁' base
      T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
      (r3F_T1 T) (r3F_M1 T) (r3F_B1 T)
      aT aM aB mT mM mB bT bM bB sT sM sB
      hVal₁' hBaseCC hBaseSC hNdM hDisjM
      rfl rfl rfl rfl hTakeCC₁
      (Prod.mk.inj hPair₁).1 (Prod.mk.inj hPair₁).2
  obtain ⟨hColTB₂, hColMB₂, hEq₂⟩ :=
    r3_valid_tail_color_forcing L₂' base
      T.crTM₁.isPos T.crTB₁.isPos T.crMB₁.isPos
      (!(r3F_T1 T)) (!(r3F_M1 T)) (!(r3F_B1 T))
      aT aM aB mT mM mB bT bM bB sT sM sB
      hVal₂' hBaseCC hBaseSC hNdM hDisjM
      hNF₂ hFRC₂ hNSC₂ hFSC₂ hTakeCC₂
      (Prod.mk.inj hPair₂).1 (Prod.mk.inj hPair₂).2
  rw [hcTM₁_eq, hcTB₁_eq] at hColTB₁
  rw [hcTM₁_eq, hcMB₁_eq] at hColMB₁
  rw [hcTM₁_eq] at hEq₁
  rw [hcTM₂_eq, hcTB₂_eq] at hColTB₂
  rw [hcTM₂_eq, hcMB₂_eq] at hColMB₂
  rw [hcTM₂_eq] at hEq₂
  exact ⟨L₁', L₂', base, aT, aM, aB, mT, mM, mB, bT, bM, bB, sT, sM, sB,
    hVal₁', hVal₂', hPerm₁, hPerm₂, hBaseCC, hBaseSC,
    hNdA, hNdB, hNdM, hDisjM,
    hColTB₁, hColMB₁, hColTB₂, hColMB₂, hEq₁, hEq₂⟩


theorem r3_triad_boolean_and_germ_sync : ∀ (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
      (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
      (T : R3LocalTriadData),
      CommonTriRegular polys₁ polys₂ i L₁ A B C L₂ →
      TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂ →
      R3LocalTriadSpec polys₁ polys₂ i L₁ A B C T →
      ∃ (cycOrder oT oM oB : Bool),
        (cycOrder == (oT == oM)) = T.crTM₁.isPos ∧
        (oT != oB) = T.crTB₁.isPos ∧
        (oM != oB) = T.crMB₁.isPos ∧
        (cycOrder == oT) = r3F_T1 T ∧
        (cycOrder == oM) = r3F_M1 T ∧
        (!oB) = r3F_B1 T ∧
        (((if r3F_T1 T then !r3Corner0 polys₁ T.crTM₁ else !r3Corner0 polys₁ T.crTB₁) =
          (if !(r3F_T1 T) then !r3Corner0 polys₂ T.crTM₂ else !r3Corner0 polys₂ T.crTB₂)) ∨
         ((if r3F_M1 T then r3Corner0 polys₁ T.crTM₁ else !r3Corner0 polys₁ T.crMB₁) =
          (if !(r3F_M1 T) then r3Corner0 polys₂ T.crTM₂ else !r3Corner0 polys₂ T.crMB₂))) :=
by
  intro polys₁ polys₂ scs q i L₁ A B C L₂ T hCom hSync hTriad
  have hReg₁ : IsRegularPolygonalLink polys₁ := hCom.1
  have hReg₂ : IsRegularPolygonalLink polys₂ := hCom.2.1

  have hGetD : ∀ {α : Type} (L : List α) (idx : ℕ) (d : α) (h : idx < L.length),
      L.getD idx d = L[idx]'h := by
    intro α L idx d h
    simp [List.getD, List.getElem?_eq_getElem h]

  have hAff2 : ∀ (a b : ℝ × ℝ) (s : ℝ),
      (1 - s) • a + s • b = a + s • (b - a) := by
    intro a b s
    ext <;> dsimp <;> ring

  have hAffSub2 : ∀ (a b : ℝ × ℝ) (s₁ s₂ : ℝ),
      ((1 - s₁) • a + s₁ • b) - (s₁ - s₂) • (b - a) = (1 - s₂) • a + s₂ • b := by
    intro a b s₁ s₂
    ext <;> dsimp <;> ring

  have hNodup3 : ∀ {α : Type} {x y z : α},
      List.Nodup [x, y, z] → x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro α x y z h
    rw [List.nodup_cons, List.nodup_cons] at h
    exact ⟨fun hxy => h.1 (by simp [hxy]),
           fun hxz => h.1 (by simp [hxz]),
           fun hyz => h.2.1 (by simp [hyz])⟩

  have hUnpackCr : ∀ (polys : List (List R3)), IsRegularPolygonalLink polys →
      ∀ cr ∈ rawPolyCrossings polys,
        let PU := polys.getD cr.cU []
        let PO := polys.getD cr.cO []
        let aU := projXY (PU.getD cr.kU 0)
        let bU := projXY (PU.getD ((cr.kU + 1) % PU.length) 0)
        let aO := projXY (PO.getD cr.kO 0)
        let bO := projXY (PO.getD ((cr.kO + 1) % PO.length) 0)
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        cr.du = bU - aU ∧
        cr.doVec = bO - aO ∧
        cr.pt = (1 - cr.sU) • aU + cr.sU • bU ∧
        cr.pt = (1 - cr.sO) • aO + cr.sO • bO ∧
        det2D (bO - aO) (bU - aU) ≠ 0 ∧
        (cr.isPos = true ↔ 0 < det2D (bO - aO) (bU - aU)) := by
    intro polys hReg cr hcr
    obtain ⟨r_val, hr_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr
    have hSpec := (regular_link_crossings_and_subarcs polys hReg).1 ⟨r_val, hr_lt⟩
    dsimp only at hSpec
    rw [hcr_eq] at hSpec
    obtain ⟨⟨cU_v, hcU_lt⟩, ⟨cO_v, hcO_lt⟩, ⟨kU_v, hkU_lt⟩, ⟨kO_v, hkO_lt⟩,
      hiU, hkU, hiO, hkO, _, hsU0, hsU1, hsO0, hsO1,
      hdu, hdo, hptU, hptO, hdet, hpos, _⟩ := hSpec
    dsimp only at hiU hkU hiO hkO hdu hdo hptU hptO hdet hpos
    subst hiU; subst hiO; subst hkU; subst hkO
    dsimp only
    rw [hGetD polys cr.cU [] hcU_lt, hGetD polys cr.cO [] hcO_lt]
    rw [hGetD (polys[cr.cU]'hcU_lt) cr.kU 0 hkU_lt,
        hGetD (polys[cr.cU]'hcU_lt) ((cr.kU + 1) % (polys[cr.cU]'hcU_lt).length) 0
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hkU_lt)),
        hGetD (polys[cr.cO]'hcO_lt) cr.kO 0 hkO_lt,
        hGetD (polys[cr.cO]'hcO_lt) ((cr.kO + 1) % (polys[cr.cO]'hcO_lt).length) 0
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hkO_lt))]
    refine ⟨hsU0, hsU1, hsO0, hsO1, hdu, hdo, hptU, hptO, ?_, ?_⟩
    · unfold det2D; rw [← hdu, ← hdo]; exact hdet
    · unfold det2D; rw [← hdu, ← hdo]; exact hpos

  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  rcases hTriad with ⟨hNd_ck, hTM₁_mem, hTB₁_mem, hMB₁_mem,
    _, _, _, hNd_pt₁, hAll₁,
    hTM₁_O, hTM₁_U, hTB₁_O, hTB₁_U, hMB₁_O, hMB₁_U,
    hTM₂_mem, hTB₂_mem, hMB₂_mem,
    _, _, _, _, hAll₂,
    _, _, _,
    hSh_TM₂_O, hSh_TM₂_U, hSh_TB₂_O, hSh_TB₂_U, hSh_MB₂_O, hSh_MB₂_U,
    hSlabT, hSlabM, _⟩

  
  
  
  let a_st : ℕ × ℕ → ℝ × ℝ := fun ck => projXY ((polys₁.getD ck.1 []).getD ck.2 0)
  let b_en : ℕ × ℕ → ℝ × ℝ := fun ck =>
    projXY ((polys₁.getD ck.1 []).getD ((ck.2 + 1) % (polys₁.getD ck.1 []).length) 0)
  let d_vec : ℕ × ℕ → ℝ × ℝ := fun ck => b_en ck - a_st ck

  have hCr₁_vec : ∀ cr ∈ rawPolyCrossings polys₁,
      cr.pt = a_st (cr.cU, cr.kU) + cr.sU • d_vec (cr.cU, cr.kU) ∧
      cr.pt = a_st (cr.cO, cr.kO) + cr.sO • d_vec (cr.cO, cr.kO) ∧
      det2D (d_vec (cr.cO, cr.kO)) (d_vec (cr.cU, cr.kU)) ≠ 0 ∧
      (cr.isPos = true ↔ 0 < det2D (d_vec (cr.cO, cr.kO)) (d_vec (cr.cU, cr.kU))) := by
    intro cr hcr
    obtain ⟨_, _, _, _, _, _, hptU, hptO, hdet, hpos⟩ := hUnpackCr polys₁ hReg₁ cr hcr
    dsimp only [a_st, b_en, d_vec]
    rw [hAff2] at hptU hptO
    exact ⟨hptU, hptO, hdet, hpos⟩

  obtain ⟨hTM₁_ptU, hTM₁_ptO, hDetTM, hPosTM_iff⟩ := hCr₁_vec T.crTM₁ hTM₁_mem
  obtain ⟨hTB₁_ptU, hTB₁_ptO, hDetTB, hPosTB_iff⟩ := hCr₁_vec T.crTB₁ hTB₁_mem
  obtain ⟨hMB₁_ptU, hMB₁_ptO, hDetMB, hPosMB_iff⟩ := hCr₁_vec T.crMB₁ hMB₁_mem
  rw [hTM₁_O, hTM₁_U] at hDetTM hPosTM_iff
  rw [hTM₁_U] at hTM₁_ptU
  rw [hTM₁_O] at hTM₁_ptO
  rw [hTB₁_O, hTB₁_U] at hDetTB hPosTB_iff
  rw [hTB₁_U] at hTB₁_ptU
  rw [hTB₁_O] at hTB₁_ptO
  rw [hMB₁_O, hMB₁_U] at hDetMB hPosMB_iff
  rw [hMB₁_U] at hMB₁_ptU
  rw [hMB₁_O] at hMB₁_ptO

  let dT := d_vec T.ckT
  let dM := d_vec T.ckM
  let dB := d_vec T.ckB
  let lamT : ℝ := T.crTB₁.sO - T.crTM₁.sO
  let uM : ℝ := T.crTM₁.sU - T.crMB₁.sO
  let sB : ℝ := T.crTB₁.sU - T.crMB₁.sU

  obtain ⟨hpt_TM_TB, hpt_TM_MB, hpt_TB_MB⟩ := hNodup3 hNd_pt₁

  have hlamT_ne : lamT ≠ 0 := by
    intro h0
    have hs : T.crTB₁.sO = T.crTM₁.sO := by dsimp [lamT] at h0; linarith
    apply hpt_TM_TB
    rw [hTM₁_ptO, hTB₁_ptO, hs]

  have hneg_uM_ne : -uM ≠ 0 := by
    intro h0
    have hs : T.crTM₁.sU = T.crMB₁.sO := by dsimp [uM] at h0; linarith
    apply hpt_TM_MB
    rw [hTM₁_ptU, hMB₁_ptO, hs]

  have hneg_sB_ne : -sB ≠ 0 := by
    intro h0
    have hs : T.crTB₁.sU = T.crMB₁.sU := by dsimp [sB] at h0; linarith
    apply hpt_TB_MB
    rw [hTB₁_ptU, hMB₁_ptU, hs]

  have hCol1 : lamT * dT.1 = sB * dB.1 - uM * dM.1 := by
    have h1 : T.crTB₁.pt.1 - T.crTM₁.pt.1 = lamT * dT.1 := by
      rw [hTB₁_ptO, hTM₁_ptO]; dsimp [dT, lamT]; ring
    have h2 : T.crTB₁.pt.1 - T.crMB₁.pt.1 = sB * dB.1 := by
      rw [hTB₁_ptU, hMB₁_ptU]; dsimp [dB, sB]; ring
    have h3 : T.crTM₁.pt.1 - T.crMB₁.pt.1 = uM * dM.1 := by
      rw [hTM₁_ptU, hMB₁_ptO]; dsimp [dM, uM]; ring
    linarith

  have hCol2 : lamT * dT.2 = sB * dB.2 - uM * dM.2 := by
    have h1 : T.crTB₁.pt.2 - T.crTM₁.pt.2 = lamT * dT.2 := by
      rw [hTB₁_ptO, hTM₁_ptO]; dsimp [dT, lamT]; ring
    have h2 : T.crTB₁.pt.2 - T.crMB₁.pt.2 = sB * dB.2 := by
      rw [hTB₁_ptU, hMB₁_ptU]; dsimp [dB, sB]; ring
    have h3 : T.crTM₁.pt.2 - T.crMB₁.pt.2 = uM * dM.2 := by
      rw [hTM₁_ptU, hMB₁_ptO]; dsimp [dM, uM]; ring
    linarith

  have hDetId1 : lamT * det2D dT dB = (-uM) * det2D dM dB := by
    calc lamT * det2D dT dB
      _ = (lamT * dT.1) * dB.2 - (lamT * dT.2) * dB.1 := by unfold det2D; ring
      _ = (sB * dB.1 - uM * dM.1) * dB.2 - (sB * dB.2 - uM * dM.2) * dB.1 := by rw [hCol1, hCol2]
      _ = (-uM) * det2D dM dB := by unfold det2D; ring

  have hDetId2 : lamT * det2D dT dM = (-sB) * det2D dM dB := by
    calc lamT * det2D dT dM
      _ = (lamT * dT.1) * dM.2 - (lamT * dT.2) * dM.1 := by unfold det2D; ring
      _ = (sB * dB.1 - uM * dM.1) * dM.2 - (sB * dB.2 - uM * dM.2) * dM.1 := by rw [hCol1, hCol2]
      _ = (-sB) * det2D dM dB := by unfold det2D; ring

  have hfT_iff : r3F_T1 T = true ↔ 0 < lamT := by
    unfold r3F_T1
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    have hk1 : T.crTM₁.kO = T.ckT.2 := congrArg Prod.snd hTM₁_O
    have hk2 : T.crTB₁.kO = T.ckT.2 := congrArg Prod.snd hTB₁_O
    rw [hk1, hk2]
    dsimp only [lamT]
    constructor <;> intro h <;> linarith

  have hfM_iff : r3F_M1 T = true ↔ 0 < -uM := by
    unfold r3F_M1
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    have hk1 : T.crTM₁.kU = T.ckM.2 := congrArg Prod.snd hTM₁_U
    have hk2 : T.crMB₁.kO = T.ckM.2 := congrArg Prod.snd hMB₁_O
    rw [hk1, hk2]
    dsimp only [uM]
    constructor <;> intro h <;> linarith

  have hfB_iff : r3F_B1 T = true ↔ 0 < -sB := by
    unfold r3F_B1
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    have hk1 : T.crTB₁.kU = T.ckB.2 := congrArg Prod.snd hTB₁_U
    have hk2 : T.crMB₁.kU = T.ckB.2 := congrArg Prod.snd hMB₁_U
    rw [hk1, hk2]
    dsimp only [sB]
    constructor <;> intro h <;> linarith

  have hSignProd : ∀ (b1 b2 b3 b4 : Bool) (x y z w : ℝ),
      x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 → x * y = z * w →
      (b1 = true ↔ 0 < x) → (b2 = true ↔ 0 < y) →
      (b3 = true ↔ 0 < z) → (b4 = true ↔ 0 < w) →
      (b1 == b2) = (b3 == b4) := by
    intro b1 b2 b3 b4 x y z w hx hy hz hw hprod hb1 hb2 hb3 hb4
    have eq_bool : ∀ (b : Bool) (u : ℝ), (b = true ↔ 0 < u) →
        ((0 < u → b = true) ∧ (u < 0 → b = false)) := by
      intro b u hiff
      refine ⟨hiff.mpr, fun hlt => ?_⟩
      cases b with
      | false => rfl
      | true => exfalso; have := hiff.mp rfl; linarith
    obtain ⟨hb1_pos, hb1_neg⟩ := eq_bool b1 x hb1
    obtain ⟨hb2_pos, hb2_neg⟩ := eq_bool b2 y hb2
    obtain ⟨hb3_pos, hb3_neg⟩ := eq_bool b3 z hb3
    obtain ⟨hb4_pos, hb4_neg⟩ := eq_bool b4 w hb4
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos <;>
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos <;>
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos <;>
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · rw [hb1_neg hx_neg, hb2_neg hy_neg, hb3_neg hz_neg, hb4_neg hw_neg]
    · exfalso; nlinarith
    · exfalso; nlinarith
    · rw [hb1_neg hx_neg, hb2_neg hy_neg, hb3_pos hz_pos, hb4_pos hw_pos]; rfl
    · exfalso; nlinarith
    · rw [hb1_neg hx_neg, hb2_pos hy_pos, hb3_neg hz_neg, hb4_pos hw_pos]
    · rw [hb1_neg hx_neg, hb2_pos hy_pos, hb3_pos hz_pos, hb4_neg hw_neg]; rfl
    · exfalso; nlinarith
    · exfalso; nlinarith
    · rw [hb1_pos hx_pos, hb2_neg hy_neg, hb3_neg hz_neg, hb4_pos hw_pos]; rfl
    · rw [hb1_pos hx_pos, hb2_neg hy_neg, hb3_pos hz_pos, hb4_neg hw_neg]
    · exfalso; nlinarith
    · rw [hb1_pos hx_pos, hb2_pos hy_pos, hb3_neg hz_neg, hb4_neg hw_neg]; rfl
    · exfalso; nlinarith
    · exfalso; nlinarith
    · rw [hb1_pos hx_pos, hb2_pos hy_pos, hb3_pos hz_pos, hb4_pos hw_pos]

  have hParity1 : (r3F_T1 T == T.crTB₁.isPos) = (r3F_M1 T == T.crMB₁.isPos) :=
    hSignProd (r3F_T1 T) T.crTB₁.isPos (r3F_M1 T) T.crMB₁.isPos
      lamT (det2D dT dB) (-uM) (det2D dM dB)
      hlamT_ne hDetTB hneg_uM_ne hDetMB hDetId1
      hfT_iff hPosTB_iff hfM_iff hPosMB_iff

  have hParity2 : (r3F_T1 T == T.crTM₁.isPos) = (r3F_B1 T == T.crMB₁.isPos) :=
    hSignProd (r3F_T1 T) T.crTM₁.isPos (r3F_B1 T) T.crMB₁.isPos
      lamT (det2D dT dM) (-sB) (det2D dM dB)
      hlamT_ne hDetTM hneg_sB_ne hDetMB hDetId2
      hfT_iff hPosTM_iff hfB_iff hPosMB_iff

  let cycOrder : Bool := (T.crTM₁.isPos == (T.crTB₁.isPos == T.crMB₁.isPos))
  let oB : Bool := !(r3F_B1 T)
  let oT : Bool := (T.crTB₁.isPos != oB)
  let oM : Bool := (T.crMB₁.isPos != oB)

  have hBool6 :
      (cycOrder == (oT == oM)) = T.crTM₁.isPos ∧
      (oT != oB) = T.crTB₁.isPos ∧
      (oM != oB) = T.crMB₁.isPos ∧
      (cycOrder == oT) = r3F_T1 T ∧
      (cycOrder == oM) = r3F_M1 T ∧
      (!oB) = r3F_B1 T := by
    dsimp only [cycOrder, oB, oT, oM]
    revert hParity1 hParity2
    cases T.crTM₁.isPos <;> cases T.crTB₁.isPos <;> cases T.crMB₁.isPos <;>
    cases r3F_T1 T <;> cases r3F_M1 T <;> cases r3F_B1 T <;> decide

  
  
  
  have hFirstGerm : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      ∀ (c_bg k : ℕ) (hc : c_bg < polys.length) (hk : k < (polys[c_bg]'hc).length)
        (cr_first : RawPolyCrossing) (_hcr : cr_first ∈ rawPolyCrossings polys)
        (isOver : Bool) (s_lo s_first : ℝ),
        0 < s_lo → s_lo ≤ s_first →
        (if isOver then cr_first.cO = c_bg ∧ cr_first.kO = k ∧ s_first = cr_first.sO
         else cr_first.cU = c_bg ∧ cr_first.kU = k ∧ s_first = cr_first.sU) →
        (∀ cr ∈ rawPolyCrossings polys,
          (cr.cU = c_bg → cr.kU = k → cr.sU ∉ Set.Ico s_lo s_first) ∧
          (cr.cO = c_bg → cr.kO = k → cr.sO ∉ Set.Ico s_lo s_first)) →
        let P := polys[c_bg]'hc
        let a₀ := projXY (P[k]'hk)
        let b₀ := projXY (P[(k + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
        let d := b₀ - a₀
        ∃ s_cut : ℝ, 0 ≤ s_cut ∧ s_cut < s_lo ∧
          ∀ s_star ∈ Set.Ioo s_cut s_lo,
            rayGermColor polys ((1 - s_star) • a₀ + s_star • b₀) (d.2, -d.1) =
              (if isOver then !r3Corner0 polys cr_first else r3Corner0 polys cr_first) := by
    intro polys hReg c_bg k hc hk cr_first hcr isOver s_lo s_first hs_lo_pos hs_le hRole hSlabEmpty
    dsimp only
    let P := polys[c_bg]'hc
    let a₀ := projXY (P[k]'hk)
    let b₀ := projXY (P[(k + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
    let d := b₀ - a₀
    have hLen3 : ∀ Q ∈ polys, 3 ≤ Q.length := fun Q hQ => (hReg.1.2.1 Q hQ).1
    have hPath := (ray_color_local_constancy_and_flip.1 polys hLen3).2
    have hFlip := ray_color_local_constancy_and_flip.2 polys hReg
    let crs := rawPolyCrossings polys
    have hSubarcs := regular_link_crossings_and_subarcs polys hReg
    rcases hSubarcs with ⟨hCrSpec, hEvSpec⟩

    obtain ⟨r_val, hr_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr
    let r_first : Fin crs.length := ⟨r_val, hr_lt⟩
    have hr_first_eq : crs[r_first.val]'r_first.isLt = cr_first := hcr_eq

    have hSpecF := hCrSpec r_first
    dsimp only at hSpecF
    rw [hr_first_eq] at hSpecF
    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, hne_UO, hsU0, hsU1, hsO0, hsO1,
      hdu, hdo, hptU, hptO, hdet, hpos, huniq⟩ := hSpecF

    have hpt_eq_UO := hptU.symm.trans hptO
    have hdet' : (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
                  projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).1 *
                 (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
                  projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).2 -
                 (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
                  projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).2 *
                 (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
                  projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).1 ≠ 0 := by
      rw [← hdu, ← hdo]; exact hdet
    have hpos' : cr_first.isPos = true ↔
        0 < (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
             projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).1 *
            (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
             projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).2 -
            (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
             projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).2 *
            (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
             projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).1 := by
      rw [← hdu, ← hdo]; exact hpos
    have huniq' : ∀ (j : Fin polys.length),
        ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
          projXY (plCurve (polys[j.val]'j.isLt) s) =
            (1 - cr_first.sU) • projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt) +
              cr_first.sU • projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) →
          (j = iU ∧ s = (kU.val : ℝ) + cr_first.sU) ∨ (j = iO ∧ s = (kO.val : ℝ) + cr_first.sO) :=
      fun j s hs hxy => huniq j s hs (hxy.trans hptU.symm)

    have hQ := crossing_quadrants_cb1_and_port_germs polys hReg hPath hFlip
      iU iO kU kO cr_first.sU cr_first.sO cr_first.isPos
      hne_UO hsU0 hsU1 hsO0 hsO1 hpt_eq_UO hdet' hpos' huniq'
    dsimp only at hQ
    rw [← hdu, ← hdo, ← hptU] at hQ
    rcases hQ with ⟨hQ_alt, _, _, hQ_inU, hQ_inO⟩

    let r0 := (-cr_first.du.1, -cr_first.du.2)
    let r2 := cr_first.du
    let r1 := if cr_first.isPos then cr_first.doVec else (-cr_first.doVec.1, -cr_first.doVec.2)
    let r3 := if cr_first.isPos then (-cr_first.doVec.1, -cr_first.doVec.2) else cr_first.doVec
    let rays := [r0, r1, r2, r3]
    let col := fun j : ℕ =>
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      rayGermColor polys cr_first.pt (u.1 + v.1, u.2 + v.2)
    have hcol0 : col 0 = r3Corner0 polys cr_first := rfl
    have hcol1 : col 1 = !r3Corner0 polys cr_first := by
      have h := hQ_alt 0 (by decide)
      dsimp only [col, rays, r0, r1, r2, r3] at h ⊢
      rw [← hcol0]
      exact h
    have hcol2 : col 2 = r3Corner0 polys cr_first := by
      have h := hQ_alt 1 (by decide)
      dsimp only [col, rays, r0, r1, r2, r3] at h hcol1 ⊢
      rw [hcol1, Bool.not_not] at h
      exact h
    have hcol3 : col 3 = !r3Corner0 polys cr_first := by
      have h := hQ_alt 2 (by decide)
      dsimp only [col, rays, r0, r1, r2, r3] at h hcol2 ⊢
      rw [hcol2] at h
      exact h
    have hcol_over : col (if cr_first.isPos then 3 else 1) = !r3Corner0 polys cr_first := by
      cases cr_first.isPos <;> simp [hcol1, hcol3]

    have hLocalRole :
        0 < s_first ∧ s_first < 1 ∧
        cr_first.pt = (1 - s_first) • a₀ + s_first • b₀ ∧
        (if isOver then cr_first.doVec else cr_first.du) = d ∧
        ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
          rayGermColor polys (cr_first.pt - τ • d) (d.2, -d.1) =
            (if isOver then !r3Corner0 polys cr_first else r3Corner0 polys cr_first) := by
      cases isOver with
      | true =>
        simp only [↓reduceIte] at hRole ⊢
        rcases hRole with ⟨hcO_eq, hkO_eq, hsf_eq⟩
        have hiO_eq : iO = ⟨c_bg, hc⟩ := Fin.ext (hiO.trans hcO_eq)
        subst hiO_eq
        have hkO_fin : kO = ⟨k, hk⟩ := Fin.ext (hkO.trans hkO_eq)
        subst hkO_fin
        subst hsf_eq
        have hd_do : cr_first.doVec = d := hdo
        rcases hQ_inO with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
        refine ⟨hsO0, hsO1, hptO, hd_do, τ₀, hτ₀_pos, fun τ hτ => ?_⟩
        rw [← hd_do]
        exact (hτ₀_germ τ hτ).trans hcol_over
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hRole ⊢
        rcases hRole with ⟨hcU_eq, hkU_eq, hsf_eq⟩
        have hiU_eq : iU = ⟨c_bg, hc⟩ := Fin.ext (hiU.trans hcU_eq)
        subst hiU_eq
        have hkU_fin : kU = ⟨k, hk⟩ := Fin.ext (hkU.trans hkU_eq)
        subst hkU_fin
        subst hsf_eq
        have hd_du : cr_first.du = d := hdu
        rcases hQ_inU with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
        refine ⟨hsU0, hsU1, hptU, hd_du, τ₀, hτ₀_pos, fun τ hτ => ?_⟩
        rw [← hd_du]
        exact (hτ₀_germ τ hτ).trans hcol0

    rcases hLocalRole with ⟨hsf0, hsf1, hpt_sf, hd_eq, τ₀, hτ₀_pos, hτ₀_germ⟩

    let evs := compCrossingEvents crs c_bg
    let ev_target : ℝ × ℕ × ℕ × ℕ :=
      if isOver then
        ((k : ℝ) + s_first, r_first.val,
          if cr_first.isPos then 3 else 1,
          if cr_first.isPos then 1 else 3)
      else
        ((k : ℝ) + s_first, r_first.val, 0, 2)

    have hev_mem : ev_target ∈ evs := by
      dsimp only [evs]
      unfold compCrossingEvents
      rw [List.mem_mergeSort, List.mem_flatMap]
      refine ⟨r_first.val, List.mem_range.mpr r_first.isLt, ?_⟩
      have hget : crs[r_first.val]? = some cr_first := by
        rw [List.getElem?_eq_getElem r_first.isLt, hr_first_eq]
      rw [hget]
      cases isOver with
      | true =>
        simp only [↓reduceIte] at hRole
        rcases hRole with ⟨hcO_eq, hkO_eq, hsf_eq⟩
        apply List.mem_append_right
        simp [ev_target, hcO_eq, hkO_eq, hsf_eq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hRole
        rcases hRole with ⟨hcU_eq, hkU_eq, hsf_eq⟩
        apply List.mem_append_left
        simp [ev_target, hcU_eq, hkU_eq, hsf_eq]

    obtain ⟨idx_f_val, hidx_f_lt, hev_eq⟩ := List.mem_iff_getElem.mp hev_mem
    let idx_first : Fin evs.length := ⟨idx_f_val, hidx_f_lt⟩
    have hM_pos : 0 < evs.length := Nat.zero_lt_of_lt idx_first.isLt

    have hPl_ev : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s_first →
        projXY (plCurve P (((k : ℝ) + s_first) - τ)) = cr_first.pt - τ • d := by
      have hEvF := (hEvSpec ⟨c_bg, hc⟩ idx_first).1
      dsimp only at hEvF
      change ∃ r : Fin crs.length,
        (evs[idx_first.val]'idx_first.isLt).2.1 = r.val ∧ _ at hEvF
      rcases hEvF with ⟨r_ev, hr_ev_eq, hBranch⟩
      rw [hev_eq] at hr_ev_eq hBranch
      have hr_val_eq : r_first.val = r_ev.val := by
        cases isOver <;> simpa [ev_target] using hr_ev_eq
      have hr_eq_fin : r_ev = r_first := Fin.ext hr_val_eq.symm
      subst hr_eq_fin
      rw [hr_first_eq] at hBranch
      cases isOver with
      | true =>
        simp only [↓reduceIte] at hRole hd_eq
        rcases hRole with ⟨_, _, hsf_eq⟩
        rcases hBranch with ⟨h0_bad, _⟩ | ⟨_, _, _, _, _, _, hpl_sub⟩
        · exfalso
          dsimp [ev_target] at h0_bad
          cases hpos_b : cr_first.isPos <;> simp [hpos_b] at h0_bad
        · intro τ hτ0 hτ1
          dsimp [ev_target] at hpl_sub
          rw [hd_eq.symm]
          exact hpl_sub τ hτ0 (hsf_eq ▸ hτ1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hRole hd_eq
        rcases hRole with ⟨_, _, hsf_eq⟩
        rcases hBranch with ⟨_, _, _, _, _, _, hpl_sub⟩ | ⟨_, _, _, hbad, _⟩
        · intro τ hτ0 hτ1
          dsimp [ev_target] at hpl_sub
          rw [hd_eq.symm]
          exact hpl_sub τ hτ0 (hsf_eq ▸ hτ1)
        · exfalso
          dsimp [ev_target] at hbad
          cases hpos_b : cr_first.isPos <;> simp [hpos_b] at hbad

    let idx_prev : Fin evs.length :=
      if h0 : idx_first.val = 0 then ⟨evs.length - 1, by omega⟩
      else ⟨idx_first.val - 1, by omega⟩
    have hnext_mod : (idx_prev.val + 1) % evs.length = idx_first.val := by
      by_cases h0 : idx_first.val = 0
      · simp only [idx_prev, dif_pos h0]
        have h1 : evs.length - 1 + 1 = evs.length := by omega
        rw [h1, Nat.mod_self, h0]
      · simp only [idx_prev, dif_neg h0]
        have h1 : idx_first.val - 1 + 1 = idx_first.val := by omega
        rw [h1, Nat.mod_eq_of_lt idx_first.isLt]

    have hEvPrevSpec := hEvSpec ⟨c_bg, hc⟩ idx_prev
    rcases hEvPrevSpec with ⟨⟨r_prev, _, hPrevBranch⟩, hSubArc⟩
    let a_ev := (evs[idx_prev.val]'idx_prev.isLt).1
    let b_ev := if h : idx_prev.val + 1 < evs.length then (evs[idx_prev.val + 1]'h).1
                else (evs[0]'hM_pos).1 + (P.length : ℝ)
    change
      a_ev < b_ev ∧
      (∀ m_z : ℤ, a_ev ≠ (m_z : ℝ)) ∧
      (∀ m_z : ℤ, b_ev ≠ (m_z : ℝ)) ∧
      (∀ τ : ℝ, plCurve P (b_ev - τ) =
        plCurve P ((evs[(idx_prev.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx_prev.isLt))).1 - τ)) ∧
      (Int.floor b_ev % (P.length : ℤ)).toNat =
        (Int.floor ((evs[(idx_prev.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx_prev.isLt))).1) % (P.length : ℤ)).toNat ∧
      (∀ t ∈ Set.Ioo a_ev b_ev, (∀ m_z : ℤ, t ≠ (m_z : ℝ)) →
        ∃ k' : Fin P.length,
          k'.val = (Int.floor t % (P.length : ℤ)).toNat ∧
          IsIsolatedEdgeInteriorPt2D polys ⟨c_bg, hc⟩ k' (t - (Int.floor t : ℝ))) at hSubArc
    rcases hSubArc with ⟨hab, ha_int, hb_int, hb_curve, hb_floor, h_isol⟩

    have hev_next_1 :
        (evs[(idx_prev.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx_prev.isLt))).1 =
        (k : ℝ) + s_first := by
      have hget_eq : (evs[(idx_prev.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx_prev.isLt))).1 =
          (evs[idx_f_val]'hidx_f_lt).1 := by
        congr 2
      rw [hget_eq, hev_eq]
      cases isOver <;> rfl

    have hfl_ksf : Int.floor ((k : ℝ) + s_first) = (k : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

    have hk2_val : (Int.floor b_ev % (P.length : ℤ)).toNat = k := by
      rw [hb_floor, hev_next_1, hfl_ksf,
          Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk),
          Int.toNat_natCast]

    have hPl_bev : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s_first →
        projXY (plCurve P (b_ev - τ)) = cr_first.pt - τ • d := by
      intro τ hτ0 hτ1
      rw [hb_curve τ, hev_next_1]
      exact hPl_ev τ hτ0 hτ1

    have hPrevBounds :
        b_ev = (Int.floor b_ev : ℝ) + s_first ∧
        a_ev < (Int.floor b_ev : ℝ) + s_lo := by
      obtain ⟨iU_p, iO_p, kU_p, kO_p, hiU_p, hkU_p, hiO_p, hkO_p, _,
        hsU0_p, hsU1_p, hsO0_p, hsO1_p, _, _, _, _, _, _, _⟩ := hCrSpec r_prev
      let cr_p := crs[r_prev.val]'r_prev.isLt
      have hcr_p_mem : cr_p ∈ crs := List.getElem_mem r_prev.isLt
      by_cases h0 : idx_first.val = 0
      · have hnot_lt : ¬ (idx_prev.val + 1 < evs.length) := by
          simp only [idx_prev, dif_pos h0]; omega
        have hbev_eq : b_ev = ((k + P.length : ℕ) : ℝ) + s_first := by
          dsimp only [b_ev]
          rw [dif_neg hnot_lt]
          have h0_ev : (evs[0]'hM_pos).1 = (k : ℝ) + s_first := by
            have hidx0 : idx_f_val = 0 := h0
            subst hidx0
            rw [hev_eq]
            cases isOver <;> rfl
          rw [h0_ev]
          push_cast; ring
        have hfl_bev : Int.floor b_ev = ((k + P.length : ℕ) : ℤ) := by
          rw [hbev_eq]
          exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        refine ⟨by rw [hfl_bev, hbev_eq]; push_cast; rfl, ?_⟩
        rw [hfl_bev]
        have ha_lt_len : a_ev < (P.length : ℝ) := by
          rcases hPrevBranch with ⟨_, _, hcU_c, ha_eq, _, _, _⟩ | ⟨hcO_c, ha_eq, _, _, _, _, _⟩
          · have hiU_c : iU_p = ⟨c_bg, hc⟩ := Fin.ext (hiU_p.trans hcU_c)
            subst hiU_c
            have hk_lt_P : cr_p.kU < P.length := hkU_p ▸ kU_p.isLt
            have hk_le_P : (cr_p.kU : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast hk_lt_P
            change a_ev = (cr_p.kU : ℝ) + cr_p.sU at ha_eq
            linarith
          · have hiO_c : iO_p = ⟨c_bg, hc⟩ := Fin.ext (hiO_p.trans hcO_c)
            subst hiO_c
            have hk_lt_P : cr_p.kO < P.length := hkO_p ▸ kO_p.isLt
            have hk_le_P : (cr_p.kO : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast hk_lt_P
            change a_ev = (cr_p.kO : ℝ) + cr_p.sO at ha_eq
            linarith
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        linarith
      · have hlt_M : idx_prev.val + 1 < evs.length := by
          simp only [idx_prev, dif_neg h0]; omega
        have hbev_eq : b_ev = (k : ℝ) + s_first := by
          dsimp only [b_ev]
          rw [dif_pos hlt_M]
          have h0_val : idx_f_val ≠ 0 := h0
          have hidx_eq : idx_prev.val + 1 = idx_f_val := by
            simp only [idx_prev, dif_neg h0]
            change idx_f_val - 1 + 1 = idx_f_val
            omega
          have hget_eq : (evs[idx_prev.val + 1]'hlt_M).1 = (evs[idx_f_val]'hidx_f_lt).1 := by
            congr 2
          rw [hget_eq, hev_eq]
          cases isOver <;> rfl
        have hfl_bev : Int.floor b_ev = (k : ℤ) := by rw [hbev_eq, hfl_ksf]
        refine ⟨by rw [hfl_bev, hbev_eq]; push_cast; rfl, ?_⟩
        rw [hfl_bev]
        push_cast
        by_contra hge
        push_neg at hge
        have ha_lt_ksf : a_ev < (k : ℝ) + s_first := hbev_eq ▸ hab
        rcases hPrevBranch with ⟨_, _, hcU_c, ha_eq, _, _, _⟩ | ⟨hcO_c, ha_eq, _, _, _, _, _⟩
        · change a_ev = (cr_p.kU : ℝ) + cr_p.sU at ha_eq
          have hk1 : (k : ℝ) < (cr_p.kU : ℝ) + 1 := by linarith
          have hk2 : (cr_p.kU : ℝ) < (k : ℝ) + 1 := by linarith
          have hk1_nat : k < cr_p.kU + 1 := by exact_mod_cast hk1
          have hk2_nat : cr_p.kU < k + 1 := by exact_mod_cast hk2
          have hk_eq : cr_p.kU = k := by omega
          rw [hk_eq] at ha_eq
          exact (hSlabEmpty cr_p hcr_p_mem).1 hcU_c hk_eq ⟨by linarith, by linarith⟩
        · change a_ev = (cr_p.kO : ℝ) + cr_p.sO at ha_eq
          have hk1 : (k : ℝ) < (cr_p.kO : ℝ) + 1 := by linarith
          have hk2 : (cr_p.kO : ℝ) < (k : ℝ) + 1 := by linarith
          have hk1_nat : k < cr_p.kO + 1 := by exact_mod_cast hk1
          have hk2_nat : cr_p.kO < k + 1 := by exact_mod_cast hk2
          have hk_eq : cr_p.kO = k := by omega
          rw [hk_eq] at ha_eq
          exact (hSlabEmpty cr_p hcr_p_mem).2 hcO_c hk_eq ⟨by linarith, by linarith⟩

    rcases hPrevBounds with ⟨hb_decomp, ha_lt_slo⟩
    let s_cut : ℝ := max 0 (a_ev - (Int.floor b_ev : ℝ))
    refine ⟨s_cut, le_max_left _ _, max_lt hs_lo_pos (by linarith), ?_⟩
    intro s_star hs_star
    have hs_star_gt0 : 0 < s_star := lt_of_le_of_lt (le_max_left _ _) hs_star.1
    have hs_star_gt_a : a_ev - (Int.floor b_ev : ℝ) < s_star :=
      lt_of_le_of_lt (le_max_right _ _) hs_star.1
    have hs_star_lt_lo : s_star < s_lo := hs_star.2
    have hs_star_lt_sf : s_star < s_first := lt_of_lt_of_le hs_star_lt_lo hs_le

    let τ_star : ℝ := s_first - s_star
    have hτ_star_pos : 0 < τ_star := by dsimp [τ_star]; linarith
    have hτ_star_lt_sf : τ_star < s_first := by dsimp [τ_star]; linarith
    have hbev_sub_τstar : b_ev - τ_star = (Int.floor b_ev : ℝ) + s_star := by
      conv_lhs => rw [hb_decomp]
      dsimp [τ_star]; ring

    have hP_pos_z : (0 : ℤ) < (P.length : ℤ) := Int.ofNat_lt.mpr (Nat.zero_lt_of_lt hk)
    have hk₁_lt : (Int.floor a_ev % (P.length : ℤ)).toNat < P.length := by
      have hnn := Int.emod_nonneg (Int.floor a_ev) (ne_of_gt hP_pos_z)
      have hlt := Int.emod_lt_of_pos (Int.floor a_ev) hP_pos_z
      exact (Int.toNat_lt hnn).mpr hlt
    let k₁ : Fin P.length := ⟨(Int.floor a_ev % (P.length : ℤ)).toNat, hk₁_lt⟩
    let k₂ : Fin P.length := ⟨k, hk⟩

    have ha_lt_min : a_ev < min b_ev ((Int.floor a_ev : ℝ) + 1) :=
      lt_min hab (Int.lt_floor_add_one a_ev)
    let t_anc : ℝ := (a_ev + min b_ev ((Int.floor a_ev : ℝ) + 1)) / 2
    have ht_anc_mem : t_anc ∈ Set.Ioo a_ev (min b_ev ((Int.floor a_ev : ℝ) + 1)) :=
      ⟨by dsimp [t_anc]; linarith, by dsimp [t_anc]; linarith⟩

    have hmax_lt_bev : max a_ev (Int.floor b_ev : ℝ) < b_ev := by
      refine max_lt hab ?_
      conv_rhs => rw [hb_decomp]
      linarith
    let τ₂ : ℝ := (1 / 2) * min τ₀ (min s_first (b_ev - max a_ev (Int.floor b_ev : ℝ)))
    have hτ₂_pos : 0 < τ₂ := by
      have h1 : 0 < min s_first (b_ev - max a_ev (Int.floor b_ev : ℝ)) :=
        lt_min hsf0 (by linarith)
      have h2 : 0 < min τ₀ (min s_first (b_ev - max a_ev (Int.floor b_ev : ℝ))) :=
        lt_min hτ₀_pos h1
      dsimp [τ₂]; linarith
    have hτ₂_lt_τ₀ : τ₂ < τ₀ := by
      have h1 := min_le_left τ₀ (min s_first (b_ev - max a_ev (Int.floor b_ev : ℝ)))
      dsimp [τ₂]; linarith
    have hτ₂_lt_sf : τ₂ < s_first := by
      have h1 := min_le_right τ₀ (min s_first (b_ev - max a_ev (Int.floor b_ev : ℝ)))
      have h2 := min_le_left s_first (b_ev - max a_ev (Int.floor b_ev : ℝ))
      dsimp [τ₂]; linarith
    have hτ₂_lt_gap : τ₂ < b_ev - max a_ev (Int.floor b_ev : ℝ) := by
      have h1 := min_le_right τ₀ (min s_first (b_ev - max a_ev (Int.floor b_ev : ℝ)))
      have h2 := min_le_right s_first (b_ev - max a_ev (Int.floor b_ev : ℝ))
      dsimp [τ₂]; linarith

    have ht_star_mem : b_ev - τ_star ∈ Set.Ioo (max a_ev (Int.floor b_ev : ℝ)) b_ev :=
      ⟨max_lt (by rw [hbev_sub_τstar]; linarith) (by rw [hbev_sub_τstar]; linarith),
       by linarith⟩
    have ht₂_mem : b_ev - τ₂ ∈ Set.Ioo (max a_ev (Int.floor b_ev : ℝ)) b_ev :=
      ⟨by linarith, by linarith⟩

    have hConst1 := subarc_right_germ_color_constancy polys hReg hPath ⟨c_bg, hc⟩ a_ev b_ev
      hab ha_int hb_int h_isol t_anc (b_ev - τ_star) k₁ k₂ ht_anc_mem ht_star_mem rfl hk2_val.symm
    have hConst2 := subarc_right_germ_color_constancy polys hReg hPath ⟨c_bg, hc⟩ a_ev b_ev
      hab ha_int hb_int h_isol t_anc (b_ev - τ₂) k₁ k₂ ht_anc_mem ht₂_mem rfl hk2_val.symm
    dsimp only at hConst1 hConst2

    have hxy_star : projXY (plCurve P (b_ev - τ_star)) = (1 - s_star) • a₀ + s_star • b₀ := by
      rw [hPl_bev τ_star (le_of_lt hτ_star_pos) (le_of_lt hτ_star_lt_sf), hpt_sf]
      exact hAffSub2 a₀ b₀ s_first s_star
    have hxy_τ₂ : projXY (plCurve P (b_ev - τ₂)) = cr_first.pt - τ₂ • d :=
      hPl_bev τ₂ (le_of_lt hτ₂_pos) (le_of_lt hτ₂_lt_sf)

    have hEq := hConst1.symm.trans hConst2
    change rayGermColor polys (projXY (plCurve P (b_ev - τ_star))) (d.2, -d.1) =
           rayGermColor polys (projXY (plCurve P (b_ev - τ₂))) (d.2, -d.1) at hEq
    rw [hxy_star, hxy_τ₂] at hEq
    exact hEq.trans (hτ₀_germ τ₂ ⟨hτ₂_pos, hτ₂_lt_τ₀⟩)

  
  have hShiftInj : ∀ (c k₁ k₂ : ℕ),
      shiftTriEdge i.val m c k₁ = shiftTriEdge i.val m c k₂ → k₁ = k₂ := by
    intro c k₁ k₂ heq
    unfold shiftTriEdge at heq
    split_ifs at heq <;> omega

  have hSlotBgEq : ∀ (ck : ℕ × ℕ) (c₂ k₂ : ℕ),
      ck ≠ (i.val, m) →
      IsR3ShiftedSlot i.val m ck c₂ k₂ →
      c₂ = ck.1 ∧ k₂ = shiftTriEdge i.val m ck.1 ck.2 := by
    intro ck c₂ k₂ hne hSh
    unfold IsR3ShiftedSlot at hSh
    rw [if_neg hne] at hSh
    exact hSh

  have hSlotOtherNe : ∀ (ck ck_other : ℕ × ℕ) (c₂ k₂ : ℕ),
      IsNonIncBgEdgeIdx polys₁ i m ck.1 ck.2 →
      ck_other ≠ ck →
      IsR3ShiftedSlot i.val m ck_other c₂ k₂ →
      ¬ (c₂ = ck.1 ∧ k₂ = shiftTriEdge i.val m ck.1 ck.2) := by
    intro ck ck_other c₂ k₂ hBg hne hSh ⟨hc_eq, hk_eq⟩
    rcases hBg with ⟨_, _, _, hck_ne_m, hck_ne_m1⟩
    unfold IsR3ShiftedSlot at hSh
    split_ifs at hSh with hmv
    · rcases hSh with ⟨hc₂_i, hk₂_m⟩
      have hck1_i : ck.1 = i.val := hc_eq.symm.trans hc₂_i
      unfold shiftTriEdge at hk_eq
      split_ifs at hk_eq with hcond
      · rcases hk₂_m with rfl | rfl <;> omega
      · rcases hk₂_m with rfl | rfl
        · exact hck_ne_m (Prod.ext hck1_i hk_eq.symm)
        · exact hck_ne_m1 (Prod.ext hck1_i hk_eq.symm)
    · rcases hSh with ⟨hc₂_o, hk₂_o⟩
      have hc_o_eq : ck_other.1 = ck.1 := hc₂_o.symm.trans hc_eq
      rw [hc_o_eq] at hk₂_o
      have hk_o_eq : ck_other.2 = ck.2 := hShiftInj ck.1 ck_other.2 ck.2 (hk₂_o.symm.trans hk_eq)
      exact hne (Prod.ext hc_o_eq hk_o_eq)

  
  have hlen_sync : polys₁.length = polys₂.length := hSync.1
  have hGermExt : ∀ x₀ : ℝ × ℝ, x₀ ∉ T2D → ∀ v : ℝ × ℝ,
      rayGermColor polys₂ x₀ v = rayGermColor polys₁ x₀ v :=
    hSync.2.2.2.2.2.2.1
  have hEdgeSync : ∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length, (c, k) ≠ (i.val, m) →
      let k' := shiftTriEdge i.val m c k
      k' < (polys₂.getD c []).length ∧
      (polys₂.getD c []).getD k' 0 = (polys₁.getD c []).getD k 0 ∧
      (polys₂.getD c []).getD ((k' + 1) % (polys₂.getD c []).length) 0 =
        (polys₁.getD c []).getD ((k + 1) % (polys₁.getD c []).length) 0 ∧
      polyEdgeSeg2D polys₂ c k' = polyEdgeSeg2D polys₁ c k :=
    hSync.2.2.2.2.2.2.2.2.1

  
  let slotSelf : Bool → RawPolyCrossing → ℕ × ℕ :=
    fun role cr => if role then (cr.cO, cr.kO) else (cr.cU, cr.kU)
  let slotOther : Bool → RawPolyCrossing → ℕ × ℕ :=
    fun role cr => if role then (cr.cU, cr.kU) else (cr.cO, cr.kO)
  let paramSelf : Bool → RawPolyCrossing → ℝ :=
    fun role cr => if role then (cr.kO : ℝ) + cr.sO else (cr.kU : ℝ) + cr.sU
  let fracSelf : Bool → RawPolyCrossing → ℝ :=
    fun role cr => if role then cr.sO else cr.sU

  have hBgSlotSync : ∀ (ck ck_o1 ck_o2 : ℕ × ℕ) (roleA roleB : Bool)
      (crA₁ crB₁ crC₁ crA₂ crB₂ crC₂ : RawPolyCrossing),
      ck ≠ (i.val, m) →
      ck_o1 ≠ ck → ck_o2 ≠ ck →
      crA₁ ∈ rawPolyCrossings polys₁ → crB₁ ∈ rawPolyCrossings polys₁ →
      crA₂ ∈ rawPolyCrossings polys₂ → crB₂ ∈ rawPolyCrossings polys₂ →
      (∀ cr ∈ rawPolyCrossings polys₁, cr.pt ∈ T2D → cr = crA₁ ∨ cr = crB₁ ∨ cr = crC₁) →
      (∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∈ T2D → cr = crA₂ ∨ cr = crB₂ ∨ cr = crC₂) →
      slotSelf roleA crA₁ = ck → slotOther roleA crA₁ = ck_o1 →
      slotSelf roleB crB₁ = ck → slotOther roleB crB₁ = ck_o2 →
      (crC₁.cO, crC₁.kO) = ck_o1 → (crC₁.cU, crC₁.kU) = ck_o2 →
      IsR3ShiftedSlot i.val m ck (slotSelf roleA crA₂).1 (slotSelf roleA crA₂).2 →
      IsR3ShiftedSlot i.val m ck_o1 (slotOther roleA crA₂).1 (slotOther roleA crA₂).2 →
      IsR3ShiftedSlot i.val m ck (slotSelf roleB crB₂).1 (slotSelf roleB crB₂).2 →
      IsR3ShiftedSlot i.val m ck_o2 (slotOther roleB crB₂).1 (slotOther roleB crB₂).2 →
      IsR3ShiftedSlot i.val m ck_o1 crC₂.cO crC₂.kO →
      IsR3ShiftedSlot i.val m ck_o2 crC₂.cU crC₂.kU →
      HasR3StrandSlab polys₁ polys₂ i m T2D ck
        (paramSelf roleA crA₁) (paramSelf roleB crB₁)
        (paramSelf roleA crA₂) (paramSelf roleB crB₂) →
      let f₁ := @decide (paramSelf roleA crA₁ < paramSelf roleB crB₁) (Classical.propDecidable _)
      (if f₁ then (if roleA then !r3Corner0 polys₁ crA₁ else r3Corner0 polys₁ crA₁)
             else (if roleB then !r3Corner0 polys₁ crB₁ else r3Corner0 polys₁ crB₁)) =
      (if !f₁ then (if roleA then !r3Corner0 polys₂ crA₂ else r3Corner0 polys₂ crA₂)
              else (if roleB then !r3Corner0 polys₂ crB₂ else r3Corner0 polys₂ crB₂)) := by
    intro ck ck_o1 ck_o2 roleA roleB crA₁ crB₁ crC₁ crA₂ crB₂ crC₂
      hck_ne_mv ho1_ne ho2_ne hA₁_mem hB₁_mem hA₂_mem hB₂_mem hTri₁ hTri₂
      hA₁_self hA₁_other hB₁_self hB₁_other hC₁_O hC₁_U
      hA₂_self hA₂_other hB₂_self hB₂_other hC₂_O hC₂_U hSlab
    dsimp only
    rcases hSlab with ⟨hc₁, hk₁_d, hpq₁_ne, hpq₂_ne, hOrdFlip, hSlabOr⟩
    rcases hSlabOr with ⟨hbad, _⟩ | ⟨hBg, s_lo, s_hi, hs_lo_pos, hs_lo_hi, hs_hi_1,
      hp₁_mem, hq₁_mem, hp₂_mem, hq₂_mem, hChord⟩
    · exact False.elim (hck_ne_mv hbad)

    let k' := shiftTriEdge i.val m ck.1 ck.2
    have hck_pair_ne : (ck.1, ck.2) ≠ (i.val, m) := by
      rcases ck with ⟨_, _⟩; exact hck_ne_mv
    obtain ⟨hk₂_d, hv0_eq, hv1_eq, _⟩ := hEdgeSync ck.1 hc₁ ck.2 hk₁_d hck_pair_ne
    have hc₂ : ck.1 < polys₂.length := hlen_sync ▸ hc₁
    have hP₁_getD : polys₁.getD ck.1 [] = polys₁[ck.1]'hc₁ := hGetD polys₁ ck.1 [] hc₁
    have hP₂_getD : polys₂.getD ck.1 [] = polys₂[ck.1]'hc₂ := hGetD polys₂ ck.1 [] hc₂
    have hk₁ : ck.2 < (polys₁[ck.1]'hc₁).length := hP₁_getD ▸ hk₁_d
    have hk₂ : k' < (polys₂[ck.1]'hc₂).length := hP₂_getD ▸ hk₂_d

    let a₀ := projXY ((polys₁.getD ck.1 []).getD ck.2 0)
    let b₀ := projXY ((polys₁.getD ck.1 []).getD ((ck.2 + 1) % (polys₁.getD ck.1 []).length) 0)
    let d := b₀ - a₀

    have ha₀_eq1 : projXY ((polys₁[ck.1]'hc₁)[ck.2]'hk₁) = a₀ := by
      dsimp only [a₀]; rw [hP₁_getD, hGetD _ ck.2 0 hk₁]
    have hb₀_eq1 : projXY ((polys₁[ck.1]'hc₁)[(ck.2 + 1) % (polys₁[ck.1]'hc₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁))) = b₀ := by
      dsimp only [b₀]; rw [hP₁_getD, hGetD _ _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁))]
    have ha₀_eq2 : projXY ((polys₂[ck.1]'hc₂)[k']'hk₂) = a₀ := by
      dsimp only [a₀]; rw [← hv0_eq, hP₂_getD, hGetD _ k' 0 hk₂]
    have hb₀_eq2 : projXY ((polys₂[ck.1]'hc₂)[(k' + 1) % (polys₂[ck.1]'hc₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂))) = b₀ := by
      dsimp only [b₀]; rw [← hv1_eq, hP₂_getD, hGetD _ _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂))]

    have hParamDecomp : ∀ (role : Bool) (cr : RawPolyCrossing) (k_e : ℕ),
        slotSelf role cr = (ck.1, k_e) →
        paramSelf role cr = (k_e : ℝ) + fracSelf role cr := by
      intro role cr k_e hsl
      cases role with
      | true =>
        dsimp [slotSelf, paramSelf, fracSelf] at hsl ⊢
        rw [(Prod.mk.inj hsl).2]
      | false =>
        dsimp [slotSelf, paramSelf, fracSelf] at hsl ⊢
        rw [(Prod.mk.inj hsl).2]

    have hA₂_sl : slotSelf roleA crA₂ = (ck.1, k') := by
      obtain ⟨h1, h2⟩ := hSlotBgEq ck _ _ hck_ne_mv hA₂_self
      exact Prod.ext h1 h2
    have hB₂_sl : slotSelf roleB crB₂ = (ck.1, k') := by
      obtain ⟨h1, h2⟩ := hSlotBgEq ck _ _ hck_ne_mv hB₂_self
      exact Prod.ext h1 h2

    have hpA₁ : paramSelf roleA crA₁ = (ck.2 : ℝ) + fracSelf roleA crA₁ :=
      hParamDecomp roleA crA₁ ck.2 hA₁_self
    have hpB₁ : paramSelf roleB crB₁ = (ck.2 : ℝ) + fracSelf roleB crB₁ :=
      hParamDecomp roleB crB₁ ck.2 hB₁_self
    have hpA₂ : paramSelf roleA crA₂ = (k' : ℝ) + fracSelf roleA crA₂ :=
      hParamDecomp roleA crA₂ k' hA₂_sl
    have hpB₂ : paramSelf roleB crB₂ = (k' : ℝ) + fracSelf roleB crB₂ :=
      hParamDecomp roleB crB₂ k' hB₂_sl

    let f₁ : Bool := @decide (paramSelf roleA crA₁ < paramSelf roleB crB₁) (Classical.propDecidable _)
    let cr_f₁ := if f₁ then crA₁ else crB₁
    let role_f₁ := if f₁ then roleA else roleB
    let s_f₁ := if f₁ then fracSelf roleA crA₁ else fracSelf roleB crB₁

    let cr_f₂ := if !f₁ then crA₂ else crB₂
    let role_f₂ := if !f₁ then roleA else roleB
    let s_f₂ := if !f₁ then fracSelf roleA crA₂ else fracSelf roleB crB₂

    have hsf₁_bounds : s_lo ≤ s_f₁ ∧ s_f₁ ≤ s_hi ∧
        s_f₁ ≤ fracSelf roleA crA₁ ∧ s_f₁ ≤ fracSelf roleB crB₁ := by
      rw [hpA₁] at hp₁_mem
      rw [hpB₁] at hq₁_mem
      by_cases hlt : paramSelf roleA crA₁ < paramSelf roleB crB₁
      · have hf₁_t : f₁ = true := decide_eq_true hlt
        dsimp only [s_f₁]; rw [hf₁_t]; simp only [↓reduceIte]
        rw [hpA₁, hpB₁] at hlt
        exact ⟨by linarith [hp₁_mem.1], by linarith [hp₁_mem.2], le_rfl, by linarith⟩
      · have hf₁_f : f₁ = false := decide_eq_false hlt
        dsimp only [s_f₁]; rw [hf₁_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hgt : paramSelf roleB crB₁ < paramSelf roleA crA₁ :=
          lt_of_le_of_ne (le_of_not_gt hlt) hpq₁_ne.symm
        rw [hpA₁, hpB₁] at hgt
        exact ⟨by linarith [hq₁_mem.1], by linarith [hq₁_mem.2], by linarith, le_rfl⟩

    have hsf₂_bounds : s_lo ≤ s_f₂ ∧ s_f₂ ≤ s_hi ∧
        s_f₂ ≤ fracSelf roleA crA₂ ∧ s_f₂ ≤ fracSelf roleB crB₂ := by
      rw [hpA₂] at hp₂_mem
      rw [hpB₂] at hq₂_mem
      by_cases hlt : paramSelf roleA crA₂ < paramSelf roleB crB₂
      · have hf₂_t : (!f₁) = true := hOrdFlip.symm.trans (decide_eq_true hlt)
        dsimp only [s_f₂]; rw [hf₂_t]; simp only [↓reduceIte]
        rw [hpA₂, hpB₂] at hlt
        exact ⟨by linarith [hp₂_mem.1], by linarith [hp₂_mem.2], le_rfl, by linarith⟩
      · have hf₂_f : (!f₁) = false := hOrdFlip.symm.trans (decide_eq_false hlt)
        dsimp only [s_f₂]; rw [hf₂_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hgt : paramSelf roleB crB₂ < paramSelf roleA crA₂ :=
          lt_of_le_of_ne (le_of_not_gt hlt) hpq₂_ne.symm
        rw [hpA₂, hpB₂] at hgt
        exact ⟨by linarith [hq₂_mem.1], by linarith [hq₂_mem.2], by linarith, le_rfl⟩

    have hcrf₁_mem : cr_f₁ ∈ rawPolyCrossings polys₁ := by
      dsimp [cr_f₁]; split_ifs <;> assumption
    have hcrf₂_mem : cr_f₂ ∈ rawPolyCrossings polys₂ := by
      dsimp [cr_f₂]; split_ifs <;> assumption

    have hRole₁ : if role_f₁ then cr_f₁.cO = ck.1 ∧ cr_f₁.kO = ck.2 ∧ s_f₁ = cr_f₁.sO
                  else cr_f₁.cU = ck.1 ∧ cr_f₁.kU = ck.2 ∧ s_f₁ = cr_f₁.sU := by
      dsimp only [role_f₁, cr_f₁, s_f₁]
      by_cases hf : f₁ = true
      · simp only [hf, ↓reduceIte]
        cases roleA with
        | true =>
          dsimp [slotSelf, fracSelf] at hA₁_self ⊢
          exact ⟨(Prod.mk.inj hA₁_self).1, (Prod.mk.inj hA₁_self).2, rfl⟩
        | false =>
          dsimp [slotSelf, fracSelf] at hA₁_self ⊢
          exact ⟨(Prod.mk.inj hA₁_self).1, (Prod.mk.inj hA₁_self).2, rfl⟩
      · have hf_f : f₁ = false := Bool.eq_false_iff.mpr hf
        simp only [hf_f, Bool.false_eq_true, ↓reduceIte]
        cases roleB with
        | true =>
          dsimp [slotSelf, fracSelf] at hB₁_self ⊢
          exact ⟨(Prod.mk.inj hB₁_self).1, (Prod.mk.inj hB₁_self).2, rfl⟩
        | false =>
          dsimp [slotSelf, fracSelf] at hB₁_self ⊢
          exact ⟨(Prod.mk.inj hB₁_self).1, (Prod.mk.inj hB₁_self).2, rfl⟩

    have hRole₂ : if role_f₂ then cr_f₂.cO = ck.1 ∧ cr_f₂.kO = k' ∧ s_f₂ = cr_f₂.sO
                  else cr_f₂.cU = ck.1 ∧ cr_f₂.kU = k' ∧ s_f₂ = cr_f₂.sU := by
      dsimp only [role_f₂, cr_f₂, s_f₂]
      by_cases hf : (!f₁) = true
      · simp only [hf, ↓reduceIte]
        cases roleA with
        | true =>
          dsimp [slotSelf, fracSelf] at hA₂_sl ⊢
          exact ⟨(Prod.mk.inj hA₂_sl).1, (Prod.mk.inj hA₂_sl).2, rfl⟩
        | false =>
          dsimp [slotSelf, fracSelf] at hA₂_sl ⊢
          exact ⟨(Prod.mk.inj hA₂_sl).1, (Prod.mk.inj hA₂_sl).2, rfl⟩
      · have hf_f : (!f₁) = false := Bool.eq_false_iff.mpr hf
        simp only [hf_f, Bool.false_eq_true, ↓reduceIte]
        cases roleB with
        | true =>
          dsimp [slotSelf, fracSelf] at hB₂_sl ⊢
          exact ⟨(Prod.mk.inj hB₂_sl).1, (Prod.mk.inj hB₂_sl).2, rfl⟩
        | false =>
          dsimp [slotSelf, fracSelf] at hB₂_sl ⊢
          exact ⟨(Prod.mk.inj hB₂_sl).1, (Prod.mk.inj hB₂_sl).2, rfl⟩

    have hEmpty₁ : ∀ cr ∈ rawPolyCrossings polys₁,
        (cr.cU = ck.1 → cr.kU = ck.2 → cr.sU ∉ Set.Ico s_lo s_f₁) ∧
        (cr.cO = ck.1 → cr.kO = ck.2 → cr.sO ∉ Set.Ico s_lo s_f₁) := by
      intro cr hcr
      obtain ⟨hsU0, hsU1, hsO0, hsO1, _, _, hptU, hptO, _, _⟩ := hUnpackCr polys₁ hReg₁ cr hcr
      refine ⟨?_, ?_⟩
      · intro hcU hkU hs_mem
        rw [hcU, hkU] at hptU
        have hpt_T2D : cr.pt ∈ T2D := by
          rw [hptU]
          exact (hChord cr.sU ⟨le_of_lt hsU0, le_of_lt hsU1⟩).mpr
            ⟨hs_mem.1, le_trans (le_of_lt hs_mem.2) hsf₁_bounds.2.1⟩
        rcases hTri₁ cr hcr hpt_T2D with rfl | rfl | rfl
        · cases roleA with
          | true =>
            dsimp [slotOther] at hA₁_other
            exact ho1_ne (hA₁_other.symm.trans (Prod.ext hcU hkU))
          | false =>
            dsimp [fracSelf] at hsf₁_bounds
            linarith [hs_mem.2, hsf₁_bounds.2.2.1]
        · cases roleB with
          | true =>
            dsimp [slotOther] at hB₁_other
            exact ho2_ne (hB₁_other.symm.trans (Prod.ext hcU hkU))
          | false =>
            dsimp [fracSelf] at hsf₁_bounds
            linarith [hs_mem.2, hsf₁_bounds.2.2.2]
        · exact ho2_ne (hC₁_U.symm.trans (Prod.ext hcU hkU))
      · intro hcO hkO hs_mem
        rw [hcO, hkO] at hptO
        have hpt_T2D : cr.pt ∈ T2D := by
          rw [hptO]
          exact (hChord cr.sO ⟨le_of_lt hsO0, le_of_lt hsO1⟩).mpr
            ⟨hs_mem.1, le_trans (le_of_lt hs_mem.2) hsf₁_bounds.2.1⟩
        rcases hTri₁ cr hcr hpt_T2D with rfl | rfl | rfl
        · cases roleA with
          | true =>
            dsimp [fracSelf] at hsf₁_bounds
            linarith [hs_mem.2, hsf₁_bounds.2.2.1]
          | false =>
            dsimp [slotOther] at hA₁_other
            exact ho1_ne (hA₁_other.symm.trans (Prod.ext hcO hkO))
        · cases roleB with
          | true =>
            dsimp [fracSelf] at hsf₁_bounds
            linarith [hs_mem.2, hsf₁_bounds.2.2.2]
          | false =>
            dsimp [slotOther] at hB₁_other
            exact ho2_ne (hB₁_other.symm.trans (Prod.ext hcO hkO))
        · exact ho1_ne (hC₁_O.symm.trans (Prod.ext hcO hkO))

    have hEmpty₂ : ∀ cr ∈ rawPolyCrossings polys₂,
        (cr.cU = ck.1 → cr.kU = k' → cr.sU ∉ Set.Ico s_lo s_f₂) ∧
        (cr.cO = ck.1 → cr.kO = k' → cr.sO ∉ Set.Ico s_lo s_f₂) := by
      intro cr hcr
      obtain ⟨hsU0, hsU1, hsO0, hsO1, _, _, hptU, hptO, _, _⟩ := hUnpackCr polys₂ hReg₂ cr hcr
      refine ⟨?_, ?_⟩
      · intro hcU hkU hs_mem
        rw [hcU, hkU, hv0_eq, hv1_eq] at hptU
        have hpt_T2D : cr.pt ∈ T2D := by
          rw [hptU]
          exact (hChord cr.sU ⟨le_of_lt hsU0, le_of_lt hsU1⟩).mpr
            ⟨hs_mem.1, le_trans (le_of_lt hs_mem.2) hsf₂_bounds.2.1⟩
        rcases hTri₂ cr hcr hpt_T2D with rfl | rfl | rfl
        · cases roleA with
          | true =>
            dsimp [slotOther] at hA₂_other
            exact hSlotOtherNe ck ck_o1 cr.cU cr.kU hBg ho1_ne hA₂_other ⟨hcU, hkU⟩
          | false =>
            dsimp [fracSelf] at hsf₂_bounds
            linarith [hs_mem.2, hsf₂_bounds.2.2.1]
        · cases roleB with
          | true =>
            dsimp [slotOther] at hB₂_other
            exact hSlotOtherNe ck ck_o2 cr.cU cr.kU hBg ho2_ne hB₂_other ⟨hcU, hkU⟩
          | false =>
            dsimp [fracSelf] at hsf₂_bounds
            linarith [hs_mem.2, hsf₂_bounds.2.2.2]
        · exact hSlotOtherNe ck ck_o2 cr.cU cr.kU hBg ho2_ne hC₂_U ⟨hcU, hkU⟩
      · intro hcO hkO hs_mem
        rw [hcO, hkO, hv0_eq, hv1_eq] at hptO
        have hpt_T2D : cr.pt ∈ T2D := by
          rw [hptO]
          exact (hChord cr.sO ⟨le_of_lt hsO0, le_of_lt hsO1⟩).mpr
            ⟨hs_mem.1, le_trans (le_of_lt hs_mem.2) hsf₂_bounds.2.1⟩
        rcases hTri₂ cr hcr hpt_T2D with rfl | rfl | rfl
        · cases roleA with
          | true =>
            dsimp [fracSelf] at hsf₂_bounds
            linarith [hs_mem.2, hsf₂_bounds.2.2.1]
          | false =>
            dsimp [slotOther] at hA₂_other
            exact hSlotOtherNe ck ck_o1 cr.cO cr.kO hBg ho1_ne hA₂_other ⟨hcO, hkO⟩
        · cases roleB with
          | true =>
            dsimp [fracSelf] at hsf₂_bounds
            linarith [hs_mem.2, hsf₂_bounds.2.2.2]
          | false =>
            dsimp [slotOther] at hB₂_other
            exact hSlotOtherNe ck ck_o2 cr.cO cr.kO hBg ho2_ne hB₂_other ⟨hcO, hkO⟩
        · exact hSlotOtherNe ck ck_o1 cr.cO cr.kO hBg ho1_ne hC₂_O ⟨hcO, hkO⟩

    obtain ⟨s_cut₁, hsc₁_0, hsc₁_lt, hGerm₁⟩ :=
      hFirstGerm polys₁ hReg₁ ck.1 ck.2 hc₁ hk₁ cr_f₁ hcrf₁_mem role_f₁ s_lo s_f₁
        hs_lo_pos hsf₁_bounds.1 hRole₁ hEmpty₁
    obtain ⟨s_cut₂, hsc₂_0, hsc₂_lt, hGerm₂⟩ :=
      hFirstGerm polys₂ hReg₂ ck.1 k' hc₂ hk₂ cr_f₂ hcrf₂_mem role_f₂ s_lo s_f₂
        hs_lo_pos hsf₂_bounds.1 hRole₂ hEmpty₂
    rw [ha₀_eq1, hb₀_eq1] at hGerm₁
    rw [ha₀_eq2, hb₀_eq2] at hGerm₂

    let s_star : ℝ := (max s_cut₁ s_cut₂ + s_lo) / 2
    have hmax_lt_lo : max s_cut₁ s_cut₂ < s_lo := max_lt hsc₁_lt hsc₂_lt
    have hs_star_1 : s_star ∈ Set.Ioo s_cut₁ s_lo :=
      ⟨lt_of_le_of_lt (le_max_left s_cut₁ s_cut₂) (by dsimp [s_star]; linarith),
       by dsimp [s_star]; linarith⟩
    have hs_star_2 : s_star ∈ Set.Ioo s_cut₂ s_lo :=
      ⟨lt_of_le_of_lt (le_max_right s_cut₁ s_cut₂) (by dsimp [s_star]; linarith),
       by dsimp [s_star]; linarith⟩
    have hs_star_01 : s_star ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hsc₁_0 (le_of_lt hs_star_1.1),
       le_of_lt (lt_trans hs_star_1.2 (lt_trans hs_lo_hi hs_hi_1))⟩
    have hp_not_T2D : (1 - s_star) • a₀ + s_star • b₀ ∉ T2D := by
      intro hmem
      have hs_in := (hChord s_star hs_star_01).mp hmem
      linarith [hs_in.1, hs_star_1.2]

    have hSyncAtStar := hGermExt ((1 - s_star) • a₀ + s_star • b₀) hp_not_T2D (d.2, -d.1)
    have hEqGerm : (if role_f₁ then !r3Corner0 polys₁ cr_f₁ else r3Corner0 polys₁ cr_f₁) =
        (if role_f₂ then !r3Corner0 polys₂ cr_f₂ else r3Corner0 polys₂ cr_f₂) :=
      (hGerm₁ s_star hs_star_1).symm.trans (hSyncAtStar.symm.trans (hGerm₂ s_star hs_star_2))

    dsimp only [role_f₁, cr_f₁, role_f₂, cr_f₂] at hEqGerm
    by_cases hlt : paramSelf roleA crA₁ < paramSelf roleB crB₁
    · have hf₁_t : f₁ = true := decide_eq_true hlt
      have hdec_t : @decide (paramSelf roleA crA₁ < paramSelf roleB crB₁) (Classical.propDecidable _) = true := hf₁_t
      simp only [hf₁_t, hdec_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEqGerm ⊢
      exact hEqGerm
    · have hf₁_f : f₁ = false := decide_eq_false hlt
      have hdec_f : @decide (paramSelf roleA crA₁ < paramSelf roleB crB₁) (Classical.propDecidable _) = false := hf₁_f
      simp only [hf₁_f, hdec_f, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hEqGerm ⊢
      exact hEqGerm

  
  obtain ⟨hck_TM, hck_TB, hck_MB⟩ := hNodup3 hNd_ck
  have hTri₁_TM_TB_MB : ∀ cr ∈ rawPolyCrossings polys₁, cr.pt ∈ T2D →
      cr = T.crTM₁ ∨ cr = T.crTB₁ ∨ cr = T.crMB₁ := by
    intro cr hcr hpt
    have h := hAll₁ cr hcr hpt
    simpa using h
  have hTri₂_TM_TB_MB : ∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∈ T2D →
      cr = T.crTM₂ ∨ cr = T.crTB₂ ∨ cr = T.crMB₂ := by
    intro cr hcr hpt
    have h := hAll₂ cr hcr hpt
    simpa using h

  refine ⟨cycOrder, oT, oM, oB,
    hBool6.1, hBool6.2.1, hBool6.2.2.1, hBool6.2.2.2.1, hBool6.2.2.2.2.1, hBool6.2.2.2.2.2, ?_⟩

  by_cases hT_mv : T.ckT = (i.val, m)
  · right
    have hM_not_mv : T.ckM ≠ (i.val, m) := fun hM => hck_TM (hT_mv.trans hM.symm)
    have hTri₁_M : ∀ cr ∈ rawPolyCrossings polys₁, cr.pt ∈ T2D →
        cr = T.crTM₁ ∨ cr = T.crMB₁ ∨ cr = T.crTB₁ := by
      intro cr hcr hpt
      rcases hTri₁_TM_TB_MB cr hcr hpt with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hTri₂_M : ∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∈ T2D →
        cr = T.crTM₂ ∨ cr = T.crMB₂ ∨ cr = T.crTB₂ := by
      intro cr hcr hpt
      rcases hTri₂_TM_TB_MB cr hcr hpt with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hRes := hBgSlotSync T.ckM T.ckT T.ckB false true
      T.crTM₁ T.crMB₁ T.crTB₁ T.crTM₂ T.crMB₂ T.crTB₂
      hM_not_mv hck_TM hck_MB.symm
      hTM₁_mem hMB₁_mem hTM₂_mem hMB₂_mem
      hTri₁_M hTri₂_M
      hTM₁_U hTM₁_O hMB₁_O hMB₁_U hTB₁_O hTB₁_U
      hSh_TM₂_U hSh_TM₂_O hSh_MB₂_O hSh_MB₂_U hSh_TB₂_O hSh_TB₂_U
      hSlabM
    exact hRes
  · left
    have hRes := hBgSlotSync T.ckT T.ckM T.ckB true true
      T.crTM₁ T.crTB₁ T.crMB₁ T.crTM₂ T.crTB₂ T.crMB₂
      hT_mv hck_TM.symm hck_TB.symm
      hTM₁_mem hTB₁_mem hTM₂_mem hTB₂_mem
      hTri₁_TM_TB_MB hTri₂_TM_TB_MB
      hTM₁_O hTM₁_U hTB₁_O hTB₁_U hMB₁_O hMB₁_U
      hSh_TM₂_O hSh_TM₂_U hSh_TB₂_O hSh_TB₂_U hSh_MB₂_O hSh_MB₂_U
      hSlabT
    exact hRes


theorem r3_tri_to_r3_template (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (c₁ k₁ c₂ k₂ : ℕ)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q))
    (hVal₂ : IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q))
    (hGeom : IsR3TriGeom polys₁ i L₁ A B C c₁ k₁ c₂ k₂) :
    R3TemplateStep
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) :=
by
  obtain ⟨T, hTriad⟩ :=
    r3_local_triad_geom polys₁ polys₂ scs q i L₁ A B C L₂ c₁ k₁ c₂ k₂ hCom hSync hGeom
  obtain ⟨L₁', L₂', base, aT, aM, aB, mT, mM, mB, bT, bM, bB, sT, sM, sB,
    hV₁', hV₂', hPerm₁, hPerm₂, hBaseCC, hBaseSC, hNdA, hNdB, hNdM, hDisjM,
    hcTB₁, hcMB₁, hcTB₂, hcMB₂, hL₁'_eq, hL₂'_eq⟩ :=
    r3_triad_arc_and_port_sync polys₁ polys₂ scs q i L₁ A B C L₂ T
      hCom hSync hSurf hVal₁ hVal₂ hTriad
  obtain ⟨cycOrder, oT, oM, oB, hPosTM, hPosTB, hPosMB, hfT, hfM, hfB, hGerm⟩ :=
    r3_triad_boolean_and_germ_sync polys₁ polys₂ scs q i L₁ A B C L₂ T
      hCom hSync hTriad
  have hcFlip : r3Corner0 polys₂ T.crTM₂ = !r3Corner0 polys₁ T.crTM₁ := by
    rw [hcTB₁, hcMB₁, hcTB₂, hcMB₂] at hGerm
    rcases hGerm with h1 | h2
    · cases hFT : r3F_T1 T <;> rw [hFT] at h1 <;>
        cases hC1 : r3Corner0 polys₁ T.crTM₁ <;>
        cases hC2 : r3Corner0 polys₂ T.crTM₂ <;>
        simp_all
    · cases hFM : r3F_M1 T <;> rw [hFM] at h2 <;>
        cases hC1 : r3Corner0 polys₁ T.crTM₁ <;>
        cases hC2 : r3Corner0 polys₂ T.crTM₂ <;>
        simp_all
  let cTri : Bool := (r3Corner0 polys₁ T.crTM₁ != cycOrder)
  have hbne_false : ∀ b : Bool, (b != false) = b := by intro b; cases b <;> rfl
  have hbne_true : ∀ b : Bool, (b != true) = !b := by intro b; cases b <;> rfl
  have hcTri_cancel : (cTri != cycOrder) = r3Corner0 polys₁ T.crTM₁ := by
    dsimp only [cTri]
    cases r3Corner0 polys₁ T.crTM₁ <;> cases cycOrder <;> rfl
  refine ⟨L₁', L₂', base, cycOrder, oT, oM, oB, cTri,
    aT, aM, aB, mT, mM, mB, bT, bM, bB, sT, sM, sB,
    hV₁', hV₂', hPerm₁, hPerm₂, hBaseCC, hBaseSC,
    hNdA, hNdB, hNdM, hDisjM, Or.inl ?_⟩
  unfold mkOrientedR3Pair
  apply Prod.ext
  · change mkRawR3Side base (cycOrder == (oT == oM)) (oT != oB) (oM != oB)
        ((cycOrder == oT) != false) ((cycOrder == oM) != false) ((!oB) != false)
        aT aM aB mT mM mB bT bM bB ((cTri != cycOrder) != false) sT sM sB = L₁'
    simp only [hbne_false, hcTri_cancel, hPosTM, hPosTB, hPosMB, hfT, hfM, hfB, hL₁'_eq]
  · change mkRawR3Side base (cycOrder == (oT == oM)) (oT != oB) (oM != oB)
        ((cycOrder == oT) != true) ((cycOrder == oM) != true) ((!oB) != true)
        aT aM aB mT mM mB bT bM bB ((cTri != cycOrder) != true) sT sM sB = L₂'
    simp only [hbne_true, hcTri_cancel, hcFlip, hPosTM, hPosTB, hPosMB, hfT, hfM, hfB, hL₂'_eq]


theorem atomic_step_to_diagram_template (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (hStep : AtomicRegularStep polys₁ polys₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q))
    (hVal₂ : IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q)) :
    DiagramTemplateStep
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) :=
by
  have perm_to_template : ∀ {M₁ M₂ : CheckerboardLink},
      IsValidCheckerboardLink M₁ →
      IsValidCheckerboardLink M₂ →
      DiagramPermEquiv M₁ M₂ →
      DiagramTemplateStep M₁ M₂ := by
    intro M₁ M₂ hV₁ hV₂ hPerm
    exact Or.inl (Or.inl ⟨M₂, M₂, hV₂, hV₂,
      Relation.ReflTransGen.single ⟨hV₁, hV₂, Or.inl hPerm⟩,
      Relation.ReflTransGen.refl, Or.inl rfl⟩)
  cases hStep with
  | cyclicShift hReg₁ hReg₂ hlen i hOther hShift =>
      exact perm_to_template hVal₁ hVal₂
        (cyclic_and_preserving_to_perm_equiv polys₁ polys₂ scs q hSurf hVal₁ hVal₂
          (Or.inl ⟨hReg₁, hReg₂, hlen, i, hOther, hShift⟩))
  | preservingTri i L₁ A B C L₂ hCom hPrev hNext hGeom =>
      have hSync := tri_ray_parity_and_external_sync polys₁ polys₂ scs q i L₁ A B C L₂ hCom hSurf
      exact perm_to_template hVal₁ hVal₂
        (cyclic_and_preserving_to_perm_equiv polys₁ polys₂ scs q hSurf hVal₁ hVal₂
          (Or.inr ⟨i, L₁, A, B, C, L₂, hCom, hSync, hPrev, hNext, hGeom⟩))
  | r1Tri i L₁ A B C L₂ hCom hBgDisj hTwist =>
      have hSync := tri_ray_parity_and_external_sync polys₁ polys₂ scs q i L₁ A B C L₂ hCom hSurf
      exact Or.inl
        (r1_and_r2_tri_to_non_r3_template polys₁ polys₂ scs q i L₁ A B C L₂
          hCom hSync hSurf hVal₁ hVal₂ (Or.inl ⟨hBgDisj, hTwist⟩))
  | r2Tri i L₁ A B C L₂ hCom hPrev hNext hPoke =>
      have hSync := tri_ray_parity_and_external_sync polys₁ polys₂ scs q i L₁ A B C L₂ hCom hSurf
      exact Or.inl
        (r1_and_r2_tri_to_non_r3_template polys₁ polys₂ scs q i L₁ A B C L₂
          hCom hSync hSurf hVal₁ hVal₂ (Or.inr ⟨hPrev, hNext, hPoke⟩))
  | r3Tri i L₁ A B C L₂ hCom hPrev hNext c₁ k₁ c₂ k₂ hBg₁ hBg₂ hNe hEnd₁ hEnd₂ hCross hBase₁ hBase₂ hOtherDisj =>
      have hSync := tri_ray_parity_and_external_sync polys₁ polys₂ scs q i L₁ A B C L₂ hCom hSurf
      exact Or.inr
        (r3_tri_to_r3_template polys₁ polys₂ scs q i L₁ A B C L₂ c₁ k₁ c₂ k₂
          hCom hSync hSurf hVal₁ hVal₂
          ⟨hPrev, hNext, hBg₁, hBg₂, hNe, hEnd₁, hEnd₂, hCross, hBase₁, hBase₂, hOtherDisj⟩)

