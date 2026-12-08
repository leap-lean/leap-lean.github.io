import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem extracted_link_combinatorics_and_port_pairing : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      1 ≤ polys.length →
      IsValidSurfLabeling polys scs q →
      let crs := rawPolyCrossings polys
      let n := crs.length
      let L := extractCheckerboardLink polys scs q
      L.crossings.length = n ∧
      L.numSecondComps = q ∧
      ((n = 0 ∧ 1 ≤ L.numFree) ∨
        (IsWellFormedDiagram L.crossings ∧
          ∀ p < 4 * n, refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p)) ∧
      L.cornerColor.length = 4 * n ∧
      L.freeRightColor.length = L.numFree ∧
      L.portSurfComp.length = 4 * n ∧
      L.freeSurfComp.length = L.numFree ∧
      (∀ p < 4 * n, L.portSurfComp.getD (sigmaArcFlat L.crossings p) 0 = L.portSurfComp.getD p 0) ∧
      (∀ r < n, ∀ j < 4, L.portSurfComp.getD (4 * r + (j + 2) % 4) 0 = L.portSurfComp.getD (4 * r + j) 0) ∧
      (∀ α ∈ L.portSurfComp, α ≤ L.numSecondComps) ∧
      (∀ α ∈ L.freeSurfComp, α ≤ L.numSecondComps) ∧
      (∀ α ≤ L.numSecondComps, α ∈ L.portSurfComp ++ L.freeSurfComp) ∧
      (∀ r : Fin n, ∀ j < 4,
        let cr := crs[r.val]'r.isLt
        let r0 := (-cr.du.1, -cr.du.2)
        let r2 := cr.du
        let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
        let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
        let rays := [r0, r1, r2, r3]
        let u := rays.getD j (0, 0)
        let v := rays.getD ((j + 1) % 4) (0, 0)
        L.cornerColor.getD (4 * r.val + j) false = rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2)) ∧
      (∀ p < 4 * n,
        sigmaArcFlat L.crossings p < 4 * n ∧
        sigmaArcFlat L.crossings (sigmaArcFlat L.crossings p) = p) ∧
      (∀ p < 4 * n, refPortIn L.crossings p = false →
        ∃ (c : Fin polys.length) (idx : Fin (compCrossingEvents crs c.val).length),
          let evs := compCrossingEvents crs c.val
          let evOut := evs[idx.val]'idx.isLt
          let evIn := evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
          p = 4 * evOut.2.1 + evOut.2.2.2 ∧
          sigmaArcFlat L.crossings p = 4 * evIn.2.1 + evIn.2.2.1) :=
by
  intro polys scs q hPolys hSurf crs n L
  rcases hSurf with ⟨hScsLen, hScsLe, hScsSurj⟩
  let freeComps := (List.range polys.length).filter (fun c =>
    (compCrossingEvents crs c).isEmpty)
  let compArcs : ℕ → List (ℕ × ℕ × ℕ) := fun c =>
    let evs := compCrossingEvents crs c
    if evs.isEmpty then []
    else
      (List.range evs.length).map (fun idx =>
        let evOut := evs.getD idx (0, 0, 0, 0)
        let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
        (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))
  let es : List (ℕ × ℕ × ℕ) := (List.range polys.length).flatMap compArcs
  let portArc : ℕ → ℕ := fun p =>
    match (List.range es.length).find? (fun k =>
      let e := es.getD k (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)) with
    | some k => k + 1
    | none => 0
  let portSurf : ℕ → ℕ := fun p =>
    match es.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
    | some e => e.2.2
    | none => 0
  let isPosAt : ℕ → Bool := fun r =>
    match crs[r]? with | some cr => cr.isPos | none => true
  let germFn : RawPolyCrossing → ℕ → Bool := fun cr j =>
    let r0 := (-cr.du.1, -cr.du.2)
    let r2 := cr.du
    let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
    let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
    let rays := [r0, r1, r2, r3]
    let u := rays.getD j (0, 0)
    let v := rays.getD ((j + 1) % 4) (0, 0)
    rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2)
  let blockFn : RawPolyCrossing → List Bool := fun cr => (List.range 4).map (germFn cr)

  have hL_crossings : L.crossings = (List.range n).map (fun r =>
      (portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3), isPosAt r)) := rfl
  have hL_numFree : L.numFree = freeComps.length := rfl
  have hL_nsc : L.numSecondComps = q := rfl
  have hL_psc : L.portSurfComp = (List.range (4 * n)).map portSurf := rfl
  have hL_fsc : L.freeSurfComp = freeComps.map (fun c => scs.getD c 0) := rfl
  have hL_cc : L.cornerColor = crs.flatMap blockFn := rfl
  have hL_len : L.crossings.length = n := by rw [hL_crossings]; simp
  have hL_frc_len : L.freeRightColor.length = L.numFree := by simp [L, extractCheckerboardLink]
  have hL_psc_len : L.portSurfComp.length = 4 * n := by rw [hL_psc]; simp
  have hL_fsc_len : L.freeSurfComp.length = L.numFree := by rw [hL_fsc, hL_numFree]; simp

  
  have h_nodup_flatMap : ∀ (l : List ℕ) (g : ℕ → List ℕ),
      l.Nodup →
      (∀ x ∈ l, (g x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ b ∈ g x, b ∉ g y) →
      (l.flatMap g).Nodup := by
    intro l g hl hg hdisj
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      rcases hl with ⟨ha_not_mem, htl_nd⟩
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨hg a (by simp),
        ih htl_nd (fun x hx => hg x (by simp [hx]))
          (fun x hx y hy hne => hdisj x (by simp [hx]) y (by simp [hy]) hne), ?_⟩
      intro b hb d hd heq
      subst heq
      rw [List.mem_flatMap] at hd
      rcases hd with ⟨y, hy, hby⟩
      have hne : a ≠ y := fun h => ha_not_mem (h ▸ hy)
      exact hdisj a (by simp) y (by simp [hy]) hne b hb hby

  have h_range_map_getD : ∀ {α : Type} (xs : List α) (d : α),
      (List.range xs.length).map (fun i => xs.getD i d) = xs := by
    intro α xs d
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem xs d hi₂

  
  have hCrBounds : ∀ cr ∈ crs, cr.cU < polys.length ∧ cr.cO < polys.length := by
    intro cr hcr
    dsimp only [crs, rawPolyCrossings] at hcr
    rw [List.mem_mergeSort] at hcr
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hcr
    rcases hcr with ⟨cU, hcU, kU, _, cO, hcO, kO, _, hOpt⟩
    unfold edgePairCrossingOpt at hOpt
    dsimp only at hOpt
    split_ifs at hOpt
    all_goals cases hOpt
    exact ⟨hcU, hcO⟩

  have h_block_len : ∀ xs : List RawPolyCrossing, (xs.flatMap blockFn).length = 4 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x tl ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have hx : (blockFn x).length = 4 := by simp [blockFn]
      omega

  have h_block_getD : ∀ (xs : List RawPolyCrossing) (r : Fin xs.length) (j : ℕ), j < 4 →
      (xs.flatMap blockFn).getD (4 * r.val + j) false = (blockFn (xs[r.val]'r.isLt)).getD j false := by
    intro xs
    induction xs with
    | nil => intro r; exact False.elim (Nat.not_lt_zero _ r.isLt)
    | cons x tl ih =>
      intro r j hj
      have hlen_tot : 4 * r.val + j < ((x :: tl).flatMap blockFn).length := by
        rw [h_block_len]; simp only [List.length_cons]; omega
      rw [List.getD_eq_getElem _ false hlen_tot]
      simp only [List.flatMap_cons]
      have hx_len : (blockFn x).length = 4 := by simp [blockFn]
      rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
      · have hidx : 4 * r.val + j < (blockFn x).length := by omega
        rw [List.getElem_append_left hidx]
        have hget_x : (x :: tl)[r.val]'r.isLt = x := by simp [hr0]
        rw [hget_x, List.getD_eq_getElem (blockFn x) false (by omega)]
        congr 1; omega
      · have hr_lt : r.val < tl.length + 1 := by simpa using r.isLt
        let r' : Fin tl.length := ⟨r.val - 1, by omega⟩
        have hge : (blockFn x).length ≤ 4 * r.val + j := by omega
        rw [List.getElem_append_right hge]
        have htl_lt : 4 * r'.val + j < (tl.flatMap blockFn).length := by
          rw [h_block_len]; omega
        have hsub : 4 * r.val + j - (blockFn x).length = 4 * r'.val + j := by
          dsimp only [r']; omega
        have h_lhs_eq : (tl.flatMap blockFn)[4 * r.val + j - (blockFn x).length]'(by omega) =
            (tl.flatMap blockFn).getD (4 * r'.val + j) false := by
          rw [List.getD_eq_getElem _ false htl_lt]
          congr 1
        rw [h_lhs_eq, ih r' j hj]
        have hr_succ : r.val = r'.val + 1 := by dsimp only [r']; omega
        have h_elem : (x :: tl)[r.val]'r.isLt = tl[r'.val]'r'.isLt := by simp [hr_succ]
        rw [h_elem]

  have hL_cc_len : L.cornerColor.length = 4 * n := by
    rw [hL_cc, h_block_len]

  have hL_cc_eq : ∀ r : Fin n, ∀ j < 4,
      let cr := crs[r.val]'r.isLt
      let r0 := (-cr.du.1, -cr.du.2)
      let r2 := cr.du
      let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
      let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
      let rays := [r0, r1, r2, r3]
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      L.cornerColor.getD (4 * r.val + j) false = rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2) := by
    intro r j hj
    dsimp only
    rw [hL_cc, h_block_getD crs r j hj]
    have hj_len : j < (blockFn (crs[r.val]'r.isLt)).length := by simp [blockFn, hj]
    rw [List.getD_eq_getElem _ false hj_len]
    simp [blockFn, germFn]

  
  let fOut : ℝ × ℕ × ℕ × ℕ → ℕ := fun ev => 4 * ev.2.1 + ev.2.2.2
  let fIn  : ℝ × ℕ × ℕ × ℕ → ℕ := fun ev => 4 * ev.2.1 + ev.2.2.1
  let rawStep : ℕ → ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun c r =>
    match crs[r]? with
    | none => []
    | some cr =>
        (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
        (if cr.cO == c then
          [((cr.kO : ℝ) + cr.sO, r,
            if cr.isPos then 3 else 1,
            if cr.isPos then 1 else 3)]
         else [])
  let rawEvs : ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun c => (List.range n).flatMap (rawStep c)
  let isTargetIn : ℕ → Bool := fun p =>
    let r := p / 4
    let j := p % 4
    match j with
    | 0 => true
    | 1 => !isPosAt r
    | 2 => false
    | _ => isPosAt r

  have h_evs_perm : ∀ c : ℕ, (compCrossingEvents crs c).Perm (rawEvs c) :=
    fun c => List.mergeSort_perm (rawEvs c) polyEventLe

  have h_rawStep_out : ∀ (c r : ℕ) (hr : r < n),
      let cr := crs[r]'hr
      ((rawStep c r).map fOut).Nodup ∧
      ∀ p : ℕ, p ∈ (rawStep c r).map fOut ↔
        (cr.cU = c ∧ p = 4 * r + 2) ∨
        (cr.cO = c ∧ p = 4 * r + (if cr.isPos then 1 else 3)) := by
    intro c r hr
    dsimp only [rawStep]
    rw [List.getElem?_eq_getElem hr]
    dsimp only
    set cr := crs[r]'hr
    constructor
    · by_cases hU : cr.cU = c <;> by_cases hO : cr.cO = c <;>
        cases cr.isPos <;> simp [hU, hO, fOut]
    · intro p
      by_cases hU : cr.cU = c <;> by_cases hO : cr.cO = c <;>
        simp [hU, hO, fOut]

  have h_rawStep_in : ∀ (c r : ℕ) (hr : r < n),
      let cr := crs[r]'hr
      ((rawStep c r).map fIn).Nodup ∧
      ∀ p : ℕ, p ∈ (rawStep c r).map fIn ↔
        (cr.cU = c ∧ p = 4 * r + 0) ∨
        (cr.cO = c ∧ p = 4 * r + (if cr.isPos then 3 else 1)) := by
    intro c r hr
    dsimp only [rawStep]
    rw [List.getElem?_eq_getElem hr]
    dsimp only
    set cr := crs[r]'hr
    constructor
    · by_cases hU : cr.cU = c <;> by_cases hO : cr.cO = c <;>
        cases cr.isPos <;> simp [hU, hO, fIn]
    · intro p
      by_cases hU : cr.cU = c <;> by_cases hO : cr.cO = c <;>
        simp [hU, hO, fIn]

  have h_rawEvs_out_nd : ∀ c : ℕ, ((rawEvs c).map fOut).Nodup := by
    intro c
    dsimp only [rawEvs]
    rw [List.map_flatMap]
    apply h_nodup_flatMap (List.range n) (List.map fOut ∘ rawStep c) List.nodup_range
    · intro r hr
      dsimp only [Function.comp_apply]
      exact (h_rawStep_out c r (List.mem_range.mp hr)).1
    · intro r₁ hr₁ r₂ hr₂ hne p hp₁ hp₂
      dsimp only [Function.comp_apply] at hp₁ hp₂
      have h1 := ((h_rawStep_out c r₁ (List.mem_range.mp hr₁)).2 p).mp hp₁
      have h2 := ((h_rawStep_out c r₂ (List.mem_range.mp hr₂)).2 p).mp hp₂
      apply hne
      rcases h1 with ⟨_, hp₁_eq⟩ | ⟨_, hp₁_eq⟩ <;> rcases h2 with ⟨_, hp₂_eq⟩ | ⟨_, hp₂_eq⟩
      · omega
      · split_ifs at hp₂_eq <;> omega
      · split_ifs at hp₁_eq <;> omega
      · split_ifs at hp₁_eq hp₂_eq <;> omega

  have h_rawEvs_in_nd : ∀ c : ℕ, ((rawEvs c).map fIn).Nodup := by
    intro c
    dsimp only [rawEvs]
    rw [List.map_flatMap]
    apply h_nodup_flatMap (List.range n) (List.map fIn ∘ rawStep c) List.nodup_range
    · intro r hr
      dsimp only [Function.comp_apply]
      exact (h_rawStep_in c r (List.mem_range.mp hr)).1
    · intro r₁ hr₁ r₂ hr₂ hne p hp₁ hp₂
      dsimp only [Function.comp_apply] at hp₁ hp₂
      have h1 := ((h_rawStep_in c r₁ (List.mem_range.mp hr₁)).2 p).mp hp₁
      have h2 := ((h_rawStep_in c r₂ (List.mem_range.mp hr₂)).2 p).mp hp₂
      apply hne
      rcases h1 with ⟨_, hp₁_eq⟩ | ⟨_, hp₁_eq⟩ <;> rcases h2 with ⟨_, hp₂_eq⟩ | ⟨_, hp₂_eq⟩
      · omega
      · split_ifs at hp₂_eq <;> omega
      · split_ifs at hp₁_eq <;> omega
      · split_ifs at hp₁_eq hp₂_eq <;> omega

  have h_compArcs_out_perm : ∀ c : ℕ, ((compArcs c).map Prod.fst).Perm ((rawEvs c).map fOut) := by
    intro c
    dsimp only [compArcs]
    cases hevs : compCrossingEvents crs c with
    | nil =>
      have hp := (h_evs_perm c).map fOut
      rw [hevs] at hp
      simpa using hp
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_map]
      have h_eq : List.map (Prod.fst ∘ fun idx =>
          let evOut := (hd :: tl).getD idx (0, 0, 0, 0)
          let evIn := (hd :: tl).getD ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))
          (List.range (hd :: tl).length) = (hd :: tl).map fOut := by
        change List.map (fOut ∘ fun idx => (hd :: tl).getD idx (0, 0, 0, 0))
            (List.range (hd :: tl).length) = (hd :: tl).map fOut
        rw [← List.map_map, h_range_map_getD]
      rw [h_eq, ← hevs]
      exact (h_evs_perm c).map fOut

  have h_compArcs_in_perm : ∀ c : ℕ, ((compArcs c).map (fun e => e.2.1)).Perm ((rawEvs c).map fIn) := by
    intro c
    dsimp only [compArcs]
    cases hevs : compCrossingEvents crs c with
    | nil =>
      have hp := (h_evs_perm c).map fIn
      rw [hevs] at hp
      simpa using hp
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_map]
      have h_shift : (List.range (hd :: tl).length).map
          (fun idx => (hd :: tl).getD ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0)) = tl ++ [hd] := by
        apply List.ext_getElem (by simp)
        intro i hi₁ _
        simp only [List.length_map, List.length_range, List.length_cons] at hi₁
        simp only [List.getElem_map, List.getElem_range]
        have hmod_lt : (i + 1) % (hd :: tl).length < (hd :: tl).length :=
          Nat.mod_lt _ (by simp)
        rw [List.getD_eq_getElem (hd :: tl) (0, 0, 0, 0) hmod_lt]
        simp only [List.length_cons]
        by_cases hi_tl : i < tl.length
        · have hmod : (i + 1) % (tl.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
          rw [List.getElem_append_left hi_tl]
          simp [hmod]
        · have hi_eq : i = tl.length := by omega
          subst hi_eq
          rw [List.getElem_append_right (le_refl tl.length)]
          simp [Nat.mod_self]
      have h_eq : List.map ((fun e : ℕ × ℕ × ℕ => e.2.1) ∘ fun idx =>
          let evOut := (hd :: tl).getD idx (0, 0, 0, 0)
          let evIn := (hd :: tl).getD ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))
          (List.range (hd :: tl).length) = (tl ++ [hd]).map fIn := by
        change List.map (fIn ∘ fun idx => (hd :: tl).getD ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0))
            (List.range (hd :: tl).length) = (tl ++ [hd]).map fIn
        rw [← List.map_map, h_shift]
      rw [h_eq]
      exact ((List.perm_append_singleton hd tl).map fIn).trans
        (by rw [← hevs]; exact (h_evs_perm c).map fIn)

  have h_comp_out_mem : ∀ (c p : ℕ),
      p ∈ (compArcs c).map Prod.fst ↔
        ∃ (r : ℕ) (hr : r < n),
          let cr := crs[r]'hr
          (cr.cU = c ∧ p = 4 * r + 2) ∨
          (cr.cO = c ∧ p = 4 * r + (if cr.isPos then 1 else 3)) := by
    intro c p
    rw [(h_compArcs_out_perm c).mem_iff]
    dsimp only [rawEvs]
    rw [List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr_mem, hp⟩
      have hr : r < n := List.mem_range.mp hr_mem
      exact ⟨r, hr, ((h_rawStep_out c r hr).2 p).mp hp⟩
    · rintro ⟨r, hr, hp⟩
      exact ⟨r, List.mem_range.mpr hr, ((h_rawStep_out c r hr).2 p).mpr hp⟩

  have h_comp_in_mem : ∀ (c p : ℕ),
      p ∈ (compArcs c).map (fun e => e.2.1) ↔
        ∃ (r : ℕ) (hr : r < n),
          let cr := crs[r]'hr
          (cr.cU = c ∧ p = 4 * r + 0) ∨
          (cr.cO = c ∧ p = 4 * r + (if cr.isPos then 3 else 1)) := by
    intro c p
    rw [(h_compArcs_in_perm c).mem_iff]
    dsimp only [rawEvs]
    rw [List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr_mem, hp⟩
      have hr : r < n := List.mem_range.mp hr_mem
      exact ⟨r, hr, ((h_rawStep_in c r hr).2 p).mp hp⟩
    · rintro ⟨r, hr, hp⟩
      exact ⟨r, List.mem_range.mpr hr, ((h_rawStep_in c r hr).2 p).mpr hp⟩

  let outPorts := es.map Prod.fst
  let inPorts := es.map (fun e => e.2.1)

  have h_outPorts_nd : outPorts.Nodup := by
    dsimp only [outPorts, es]
    rw [List.map_flatMap]
    apply h_nodup_flatMap (List.range polys.length) (List.map Prod.fst ∘ compArcs) List.nodup_range
    · intro c _
      dsimp only [Function.comp_apply]
      exact (h_compArcs_out_perm c).nodup_iff.mpr (h_rawEvs_out_nd c)
    · intro c₁ _ c₂ _ hne p hp₁ hp₂
      dsimp only [Function.comp_apply] at hp₁ hp₂
      rcases (h_comp_out_mem c₁ p).mp hp₁ with ⟨r₁, hr₁, h₁⟩
      rcases (h_comp_out_mem c₂ p).mp hp₂ with ⟨r₂, hr₂, h₂⟩
      apply hne
      rcases h₁ with ⟨hc₁, hp₁_eq⟩ | ⟨hc₁, hp₁_eq⟩ <;> rcases h₂ with ⟨hc₂, hp₂_eq⟩ | ⟨hc₂, hp₂_eq⟩
      · have hr_eq : r₁ = r₂ := by omega
        subst hr_eq; exact hc₁.symm.trans hc₂
      · exfalso
        split_ifs at hp₂_eq <;> omega
      · exfalso
        split_ifs at hp₁_eq <;> omega
      · have hr_eq : r₁ = r₂ := by
          split_ifs at hp₁_eq hp₂_eq <;> omega
        subst hr_eq; exact hc₁.symm.trans hc₂

  have h_inPorts_nd : inPorts.Nodup := by
    dsimp only [inPorts, es]
    rw [List.map_flatMap]
    apply h_nodup_flatMap (List.range polys.length) (List.map (fun e => e.2.1) ∘ compArcs)
      List.nodup_range
    · intro c _
      dsimp only [Function.comp_apply]
      exact (h_compArcs_in_perm c).nodup_iff.mpr (h_rawEvs_in_nd c)
    · intro c₁ _ c₂ _ hne p hp₁ hp₂
      dsimp only [Function.comp_apply] at hp₁ hp₂
      rcases (h_comp_in_mem c₁ p).mp hp₁ with ⟨r₁, hr₁, h₁⟩
      rcases (h_comp_in_mem c₂ p).mp hp₂ with ⟨r₂, hr₂, h₂⟩
      apply hne
      rcases h₁ with ⟨hc₁, hp₁_eq⟩ | ⟨hc₁, hp₂_eq_tmp⟩ <;>
        rcases h₂ with ⟨hc₂, hp₂_eq⟩ | ⟨hc₂, hp₃_eq⟩
      · have hr_eq : r₁ = r₂ := by omega
        subst hr_eq; exact hc₁.symm.trans hc₂
      · exfalso
        split_ifs at hp₃_eq <;> omega
      · exfalso
        split_ifs at hp₂_eq_tmp <;> omega
      · have hr_eq : r₁ = r₂ := by
          split_ifs at hp₂_eq_tmp hp₃_eq <;> omega
        subst hr_eq; exact hc₁.symm.trans hc₂

  have h_outPorts_mem : ∀ p : ℕ, p ∈ outPorts ↔ p < 4 * n ∧ isTargetIn p = false := by
    intro p
    dsimp only [outPorts, es]
    rw [List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨c, _, hp⟩
      rcases (h_comp_out_mem c p).mp hp with ⟨r, hr, hbranch⟩
      have hisPos : isPosAt r = (crs[r]'hr).isPos := by
        dsimp only [isPosAt]; rw [List.getElem?_eq_getElem hr]
      rcases hbranch with ⟨_, rfl⟩ | ⟨_, hp_eq⟩
      · refine ⟨by omega, ?_⟩
        dsimp only [isTargetIn]
        have hmod : (4 * r + 2) % 4 = 2 := by omega
        rw [hmod]; rfl
      · cases hpos : (crs[r]'hr).isPos
        · rw [hpos] at hp_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at hp_eq
          subst hp_eq
          refine ⟨by omega, ?_⟩
          dsimp only [isTargetIn]
          have hdiv : (4 * r + 3) / 4 = r := by omega
          have hmod : (4 * r + 3) % 4 = 3 := by omega
          rw [hdiv, hmod, hisPos, hpos]; rfl
        · rw [hpos] at hp_eq
          simp only [↓reduceIte] at hp_eq
          subst hp_eq
          refine ⟨by omega, ?_⟩
          dsimp only [isTargetIn]
          have hdiv : (4 * r + 1) / 4 = r := by omega
          have hmod : (4 * r + 1) % 4 = 1 := by omega
          rw [hdiv, hmod, hisPos, hpos]; rfl
    · rintro ⟨hp_lt, h_tgt⟩
      obtain ⟨r, j, hr, hj, rfl⟩ : ∃ r j, r < n ∧ j < 4 ∧ p = 4 * r + j :=
        ⟨p / 4, p % 4, by omega, by omega, by omega⟩
      let cr := crs[r]'hr
      have hcr_mem : cr ∈ crs := List.getElem_mem hr
      obtain ⟨hcU_lt, hcO_lt⟩ := hCrBounds cr hcr_mem
      have hisPos : isPosAt r = cr.isPos := by
        dsimp only [isPosAt, cr]; rw [List.getElem?_eq_getElem hr]
      dsimp only [isTargetIn] at h_tgt
      have hdiv : (4 * r + j) / 4 = r := by omega
      have hmod : (4 * r + j) % 4 = j := by omega
      rw [hdiv, hmod, hisPos] at h_tgt
      interval_cases j
      · simp at h_tgt
      · refine ⟨cr.cO, List.mem_range.mpr hcO_lt,
          (h_comp_out_mem cr.cO (4 * r + 1)).mpr ⟨r, hr, Or.inr ⟨rfl, ?_⟩⟩⟩
        have hpos : cr.isPos = true := by cases h : cr.isPos <;> simp [h] at h_tgt ⊢
        change 4 * r + 1 = 4 * r + (if cr.isPos then 1 else 3)
        rw [hpos]; rfl
      · exact ⟨cr.cU, List.mem_range.mpr hcU_lt,
          (h_comp_out_mem cr.cU (4 * r + 2)).mpr ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩⟩
      · refine ⟨cr.cO, List.mem_range.mpr hcO_lt,
          (h_comp_out_mem cr.cO (4 * r + 3)).mpr ⟨r, hr, Or.inr ⟨rfl, ?_⟩⟩⟩
        have hpos : cr.isPos = false := by cases h : cr.isPos <;> simp [h] at h_tgt ⊢
        change 4 * r + 3 = 4 * r + (if cr.isPos then 1 else 3)
        rw [hpos]; rfl

  have h_inPorts_mem : ∀ p : ℕ, p ∈ inPorts ↔ p < 4 * n ∧ isTargetIn p = true := by
    intro p
    dsimp only [inPorts, es]
    rw [List.map_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨c, _, hp⟩
      rcases (h_comp_in_mem c p).mp hp with ⟨r, hr, hbranch⟩
      have hisPos : isPosAt r = (crs[r]'hr).isPos := by
        dsimp only [isPosAt]; rw [List.getElem?_eq_getElem hr]
      rcases hbranch with ⟨_, rfl⟩ | ⟨_, hp_eq⟩
      · refine ⟨by omega, ?_⟩
        dsimp only [isTargetIn]
        have hmod : (4 * r + 0) % 4 = 0 := by omega
        rw [hmod]; rfl
      · cases hpos : (crs[r]'hr).isPos
        · rw [hpos] at hp_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at hp_eq
          subst hp_eq
          refine ⟨by omega, ?_⟩
          dsimp only [isTargetIn]
          have hdiv : (4 * r + 1) / 4 = r := by omega
          have hmod : (4 * r + 1) % 4 = 1 := by omega
          rw [hdiv, hmod, hisPos, hpos]; rfl
        · rw [hpos] at hp_eq
          simp only [↓reduceIte] at hp_eq
          subst hp_eq
          refine ⟨by omega, ?_⟩
          dsimp only [isTargetIn]
          have hdiv : (4 * r + 3) / 4 = r := by omega
          have hmod : (4 * r + 3) % 4 = 3 := by omega
          rw [hdiv, hmod, hisPos, hpos]; rfl
    · rintro ⟨hp_lt, h_tgt⟩
      obtain ⟨r, j, hr, hj, rfl⟩ : ∃ r j, r < n ∧ j < 4 ∧ p = 4 * r + j :=
        ⟨p / 4, p % 4, by omega, by omega, by omega⟩
      let cr := crs[r]'hr
      have hcr_mem : cr ∈ crs := List.getElem_mem hr
      obtain ⟨hcU_lt, hcO_lt⟩ := hCrBounds cr hcr_mem
      have hisPos : isPosAt r = cr.isPos := by
        dsimp only [isPosAt, cr]; rw [List.getElem?_eq_getElem hr]
      dsimp only [isTargetIn] at h_tgt
      have hdiv : (4 * r + j) / 4 = r := by omega
      have hmod : (4 * r + j) % 4 = j := by omega
      rw [hdiv, hmod, hisPos] at h_tgt
      interval_cases j
      · exact ⟨cr.cU, List.mem_range.mpr hcU_lt,
          (h_comp_in_mem cr.cU (4 * r + 0)).mpr ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩⟩
      · refine ⟨cr.cO, List.mem_range.mpr hcO_lt,
          (h_comp_in_mem cr.cO (4 * r + 1)).mpr ⟨r, hr, Or.inr ⟨rfl, ?_⟩⟩⟩
        have hpos : cr.isPos = false := by cases h : cr.isPos <;> simp [h] at h_tgt ⊢
        change 4 * r + 1 = 4 * r + (if cr.isPos then 3 else 1)
        rw [hpos]; rfl
      · simp at h_tgt
      · refine ⟨cr.cO, List.mem_range.mpr hcO_lt,
          (h_comp_in_mem cr.cO (4 * r + 3)).mpr ⟨r, hr, Or.inr ⟨rfl, ?_⟩⟩⟩
        have hpos : cr.isPos = true := by cases h : cr.isPos <;> simp [h] at h_tgt ⊢
        change 4 * r + 3 = 4 * r + (if cr.isPos then 3 else 1)
        rw [hpos]; rfl

  have h_es_len : es.length = 2 * n := by
    let modelStep : ℕ → List ℕ := fun r => [4 * r + 2, 4 * r + (if isPosAt r then 1 else 3)]
    let modelOut := (List.range n).flatMap modelStep
    have h_model_len : ∀ m : ℕ, ((List.range m).flatMap modelStep).length = 2 * m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih]
        simp [modelStep]; omega
    have h_model_nd : modelOut.Nodup := by
      apply h_nodup_flatMap (List.range n) modelStep List.nodup_range
      · intro r _; dsimp only [modelStep]; split_ifs <;> simp
      · intro r₁ _ r₂ _ hne p hp₁ hp₂
        apply hne
        dsimp only [modelStep] at hp₁ hp₂
        split_ifs at hp₁ hp₂ <;> simp at hp₁ hp₂ <;> omega
    have h_perm_model : outPorts.Perm modelOut := by
      rw [List.perm_ext_iff_of_nodup h_outPorts_nd h_model_nd]
      intro p
      rw [h_outPorts_mem]
      dsimp only [modelOut]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨hp_lt, h_tgt⟩
        obtain ⟨r, j, hr, hj, rfl⟩ : ∃ r j, r < n ∧ j < 4 ∧ p = 4 * r + j :=
          ⟨p / 4, p % 4, by omega, by omega, by omega⟩
        refine ⟨r, List.mem_range.mpr hr, ?_⟩
        dsimp only [isTargetIn] at h_tgt
        have hdiv : (4 * r + j) / 4 = r := by omega
        have hmod : (4 * r + j) % 4 = j := by omega
        rw [hdiv, hmod] at h_tgt
        dsimp only [modelStep]
        interval_cases j
        · simp at h_tgt
        · have hpos : isPosAt r = true := by cases h : isPosAt r <;> simp [h] at h_tgt ⊢
          simp [hpos]
        · simp
        · have hpos : isPosAt r = false := by cases h : isPosAt r <;> simp [h] at h_tgt ⊢
          simp [hpos]
      · rintro ⟨r, hr_mem, hp_step⟩
        have hr : r < n := List.mem_range.mp hr_mem
        dsimp only [modelStep] at hp_step
        cases hpos : isPosAt r <;> simp [hpos] at hp_step
        · rcases hp_step with rfl | rfl
          · refine ⟨by omega, ?_⟩
            dsimp only [isTargetIn]
            have hmod : (4 * r + 2) % 4 = 2 := by omega
            rw [hmod]; rfl
          · refine ⟨by omega, ?_⟩
            dsimp only [isTargetIn]
            have hdiv : (4 * r + 3) / 4 = r := by omega
            have hmod : (4 * r + 3) % 4 = 3 := by omega
            rw [hdiv, hmod, hpos]; rfl
        · rcases hp_step with rfl | rfl
          · refine ⟨by omega, ?_⟩
            dsimp only [isTargetIn]
            have hmod : (4 * r + 2) % 4 = 2 := by omega
            rw [hmod]; rfl
          · refine ⟨by omega, ?_⟩
            dsimp only [isTargetIn]
            have hdiv : (4 * r + 1) / 4 = r := by omega
            have hmod : (4 * r + 1) % 4 = 1 := by omega
            rw [hdiv, hmod, hpos]; rfl
    have h1 : es.length = outPorts.length := by simp [outPorts]
    rw [h1, h_perm_model.length_eq, h_model_len n]

  have h_flat_perm_split : ∀ xs : List (ℕ × ℕ × ℕ),
      (xs.flatMap (fun e => [e.1, e.2.1])).Perm (xs.map Prod.fst ++ xs.map (fun e => e.2.1)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons e tl ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append]
      exact (ih.cons e.2.1).cons e.1 |>.trans
        ((List.perm_middle (a := e.2.1) (l₁ := tl.map Prod.fst)
          (l₂ := tl.map (fun e => e.2.1))).symm.cons e.1)

  have h_ports_perm : (es.flatMap (fun e => [e.1, e.2.1])).Perm (List.range (4 * n)) := by
    have h_app_nd : (outPorts ++ inPorts).Nodup := by
      rw [List.nodup_append]
      refine ⟨h_outPorts_nd, h_inPorts_nd, ?_⟩
      intro a ha b hb hab
      subst hab
      have h1 := (h_outPorts_mem a).mp ha
      have h2 := (h_inPorts_mem a).mp hb
      rw [h1.2] at h2
      exact Bool.false_ne_true h2.2
    have h_flat_nd : (es.flatMap (fun e => [e.1, e.2.1])).Nodup :=
      (h_flat_perm_split es).nodup_iff.mpr h_app_nd
    rw [List.perm_ext_iff_of_nodup h_flat_nd List.nodup_range]
    intro p
    rw [(h_flat_perm_split es).mem_iff, List.mem_append, h_outPorts_mem, h_inPorts_mem, List.mem_range]
    cases isTargetIn p <;> simp

  
  have h_flat_nd : (es.flatMap (fun e => [e.1, e.2.1])).Nodup :=
    h_ports_perm.nodup_iff.mpr List.nodup_range

  have h_pair_ne : ∀ (xs : List (ℕ × ℕ × ℕ)),
      (xs.flatMap (fun e => [e.1, e.2.1])).Nodup →
      ∀ k : Fin xs.length, (xs[k.val]'k.isLt).1 ≠ (xs[k.val]'k.isLt).2.1 := by
    intro xs
    induction xs with
    | nil => intro _ k; exact False.elim (Nat.not_lt_zero _ k.isLt)
    | cons hd tl ih =>
      intro hnd k
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rcases hnd with ⟨hhd1, hhd2, htl_nd⟩
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · have hget : (hd :: tl)[k.val]'k.isLt = hd := by simp [hk0]
        rw [hget]
        intro heq
        exact hhd1 (by simp [heq])
      · have hk_lt : k.val < tl.length + 1 := by simpa using k.isLt
        let k' : Fin tl.length := ⟨k.val - 1, by omega⟩
        have hget : (hd :: tl)[k.val]'k.isLt = tl[k'.val]'k'.isLt := by
          have hk_succ : k.val = k'.val + 1 := by dsimp only [k']; omega
          simp [hk_succ]
        rw [hget]
        exact ih htl_nd k'

  have h_pair_uniq : ∀ (xs : List (ℕ × ℕ × ℕ)),
      (xs.flatMap (fun e => [e.1, e.2.1])).Nodup →
      ∀ (k₁ k₂ : Fin xs.length) (p : ℕ),
        (p = (xs[k₁.val]'k₁.isLt).1 ∨ p = (xs[k₁.val]'k₁.isLt).2.1) →
        (p = (xs[k₂.val]'k₂.isLt).1 ∨ p = (xs[k₂.val]'k₂.isLt).2.1) →
        k₁ = k₂ := by
    intro xs
    induction xs with
    | nil => intro _ k₁; exact False.elim (Nat.not_lt_zero _ k₁.isLt)
    | cons hd tl ih =>
      intro hnd k₁ k₂ p hp₁ hp₂
      have hk₁_lt : k₁.val < tl.length + 1 := by simpa using k₁.isLt
      have hk₂_lt : k₂.val < tl.length + 1 := by simpa using k₂.isLt
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rcases hnd with ⟨hhd1, hhd2, htl_nd⟩
      have h_mem_tl : ∀ (m : Fin tl.length) (q : ℕ),
          (q = (tl[m.val]'m.isLt).1 ∨ q = (tl[m.val]'m.isLt).2.1) →
          q ∈ tl.flatMap (fun e => [e.1, e.2.1]) := by
        intro m q hq
        rw [List.mem_flatMap]
        refine ⟨tl[m.val]'m.isLt, List.getElem_mem m.isLt, ?_⟩
        rcases hq with rfl | rfl <;> simp
      rcases Nat.eq_zero_or_pos k₁.val with hk₁0 | hk₁_pos <;>
        rcases Nat.eq_zero_or_pos k₂.val with hk₂0 | hk₂_pos
      · exact Fin.ext (hk₁0.trans hk₂0.symm)
      · exfalso
        let m₂ : Fin tl.length := ⟨k₂.val - 1, by omega⟩
        have hg₁ : (hd :: tl)[k₁.val]'k₁.isLt = hd := by simp [hk₁0]
        have hg₂ : (hd :: tl)[k₂.val]'k₂.isLt = tl[m₂.val]'m₂.isLt := by
          have hs : k₂.val = m₂.val + 1 := by dsimp only [m₂]; omega
          simp [hs]
        rw [hg₁] at hp₁
        rw [hg₂] at hp₂
        have hp_tl := h_mem_tl m₂ p hp₂
        rcases hp₁ with rfl | rfl
        · exact hhd1 (by simp [hp_tl])
        · exact hhd2 hp_tl
      · exfalso
        let m₁ : Fin tl.length := ⟨k₁.val - 1, by omega⟩
        have hg₁ : (hd :: tl)[k₁.val]'k₁.isLt = tl[m₁.val]'m₁.isLt := by
          have hs : k₁.val = m₁.val + 1 := by dsimp only [m₁]; omega
          simp [hs]
        have hg₂ : (hd :: tl)[k₂.val]'k₂.isLt = hd := by simp [hk₂0]
        rw [hg₁] at hp₁
        rw [hg₂] at hp₂
        have hp_tl := h_mem_tl m₁ p hp₁
        rcases hp₂ with rfl | rfl
        · exact hhd1 (by simp [hp_tl])
        · exact hhd2 hp_tl
      · let m₁ : Fin tl.length := ⟨k₁.val - 1, by omega⟩
        let m₂ : Fin tl.length := ⟨k₂.val - 1, by omega⟩
        have hg₁ : (hd :: tl)[k₁.val]'k₁.isLt = tl[m₁.val]'m₁.isLt := by
          have hs : k₁.val = m₁.val + 1 := by dsimp only [m₁]; omega
          simp [hs]
        have hg₂ : (hd :: tl)[k₂.val]'k₂.isLt = tl[m₂.val]'m₂.isLt := by
          have hs : k₂.val = m₂.val + 1 := by dsimp only [m₂]; omega
          simp [hs]
        rw [hg₁] at hp₁
        rw [hg₂] at hp₂
        have hm_eq := congrArg Fin.val (ih htl_nd m₁ m₂ p hp₁ hp₂)
        dsimp only [m₁, m₂] at hm_eq
        exact Fin.ext (by omega)

  have h_lookup : ∀ (k : Fin es.length) (p : ℕ),
      (p = (es[k.val]'k.isLt).1 ∨ p = (es[k.val]'k.isLt).2.1) →
      portArc p = k.val + 1 ∧ portSurf p = (es[k.val]'k.isLt).2.2 := by
    intro k p hp
    let predE : (ℕ × ℕ × ℕ) → Bool := fun e => (e.1 == p) || (e.2.1 == p)
    let getEs : ℕ → ℕ × ℕ × ℕ := fun idx => es.getD idx (0, 0, 0)
    have h_pred_k : (predE ∘ getEs) k.val = true := by
      dsimp only [Function.comp_apply, predE, getEs]
      rw [List.getD_eq_getElem es (0, 0, 0) k.isLt]
      rcases hp with rfl | rfl <;> simp
    have h_find_idx : (List.range es.length).find? (predE ∘ getEs) = some k.val := by
      cases hfind : (List.range es.length).find? (predE ∘ getEs) with
      | none =>
        exfalso
        exact List.find?_eq_none.mp hfind k.val (List.mem_range.mpr k.isLt) h_pred_k
      | some z =>
        have hz_lt : z < es.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hz_pred : (predE ∘ getEs) z = true := List.find?_some hfind
        dsimp only [Function.comp_apply, predE, getEs] at hz_pred
        rw [List.getD_eq_getElem es (0, 0, 0) hz_lt] at hz_pred
        simp only [Bool.or_eq_true, beq_iff_eq] at hz_pred
        have hz_or : p = (es[z]'hz_lt).1 ∨ p = (es[z]'hz_lt).2.1 := by
          rcases hz_pred with h1 | h2
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        have hfin_eq := h_pair_uniq es h_flat_nd ⟨z, hz_lt⟩ k p hz_or hp
        exact congrArg some (congrArg Fin.val hfin_eq)
    constructor
    · change (match (List.range es.length).find? (predE ∘ getEs) with
          | some idx => idx + 1 | none => 0) = k.val + 1
      rw [h_find_idx]
    · have h_es_eq : es = (List.range es.length).map getEs := (h_range_map_getD es (0, 0, 0)).symm
      have h_find_es : es.find? predE = some (es[k.val]'k.isLt) := by
        conv_lhs => rw [h_es_eq]
        rw [List.find?_map, h_find_idx]
        simp only [Option.map_some, getEs]
        rw [List.getD_eq_getElem es (0, 0, 0) k.isLt]
      change (match es.find? predE with | some e => e.2.2 | none => 0) = (es[k.val]'k.isLt).2.2
      rw [h_find_es]

  have h_port_exists : ∀ p < 4 * n, ∃ k : Fin es.length,
      p = (es[k.val]'k.isLt).1 ∨ p = (es[k.val]'k.isLt).2.1 := by
    intro p hp
    have hmem : p ∈ es.flatMap (fun e => [e.1, e.2.1]) :=
      h_ports_perm.mem_iff.mpr (List.mem_range.mpr hp)
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨e, he_mem, hp_e⟩
    rw [List.mem_iff_getElem] at he_mem
    rcases he_mem with ⟨k, hk, rfl⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_e
    exact hp_e

  have h_diag_arcs : diagramAllArcsFlat L.crossings = (List.range (4 * n)).map portArc := by
    rw [hL_crossings]
    have h_gen : ∀ m : ℕ,
        diagramAllArcsFlat ((List.range m).map (fun r =>
          (portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3), isPosAt r))) =
          (List.range (4 * m)).map portArc := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.map_append]
        unfold diagramAllArcsFlat
        rw [List.flatMap_append]
        change diagramAllArcsFlat ((List.range m).map _) ++
            [portArc (4 * m), portArc (4 * m + 1), portArc (4 * m + 2), portArc (4 * m + 3)] = _
        rw [ih]
        have h4 : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by omega
        rw [h4, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
        simp [List.map_append]
    exact h_gen n

  have h_wf_of_pos : 1 ≤ n → IsWellFormedDiagram L.crossings := by
    intro hn1
    have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
      intro x ys
      induction ys with
      | nil => exact List.Perm.refl _
      | cons y tl ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y tl)
    have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl _
      | cons x tl ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList tl)).trans (ih.cons x)
    have h_ins_pw : ∀ (x : ℕ) (ys : List ℕ),
        List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
      intro x ys hys
      induction ys with
      | nil => simp [insertSortedNat]
      | cons y tl ih =>
        rw [List.pairwise_cons] at hys
        rcases hys with ⟨hy_le, htl_pw⟩
        unfold insertSortedNat
        split_ifs with hble
        · rw [Nat.ble_eq] at hble
          rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr ⟨hy_le, htl_pw⟩⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact hble
          · exact le_trans hble (hy_le z hztl)
        · have hyx : y ≤ x := by rw [Nat.ble_eq] at hble; omega
          rw [List.pairwise_cons]
          refine ⟨?_, ih htl_pw⟩
          intro z hz
          have hz' := (h_ins_perm x tl).mem_iff.mp hz
          rcases List.mem_cons.mp hz' with rfl | hztl
          · exact hyx
          · exact hy_le z hztl
    have h_sort_pw : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
      intro xs
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons x tl ih => exact h_ins_pw x (sortNatList tl) ih
    have h_tgt_pw : ∀ m : ℕ,
        List.Pairwise (· ≤ ·) ((List.range m).flatMap (fun k => [k + 1, k + 1])) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.pairwise_append]
        refine ⟨ih, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_flatMap] at ha
        rcases ha with ⟨k, hk_mem, ha_k⟩
        have hk : k < m := List.mem_range.mp hk_mem
        simp at ha_k hb
        omega
    have h_map_flat : (es.flatMap (fun e => [e.1, e.2.1])).map portArc =
        (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) := by
      conv_lhs => rw [(h_range_map_getD es (0, 0, 0)).symm]
      rw [List.map_flatMap, List.flatMap_map, h_es_len]
      apply List.flatMap_congr
      intro k hk_mem
      have hk : k < es.length := by rw [h_es_len]; exact List.mem_range.mp hk_mem
      rw [List.getD_eq_getElem es (0, 0, 0) hk]
      have h1 := (h_lookup ⟨k, hk⟩ (es[k]'hk).1 (Or.inl rfl)).1
      have h2 := (h_lookup ⟨k, hk⟩ (es[k]'hk).2.1 (Or.inr rfl)).1
      simp [h1, h2]
    have h_arcs_perm : (diagramAllArcsFlat L.crossings).Perm
        ((List.range (2 * n)).flatMap (fun k => [k + 1, k + 1])) := by
      rw [h_diag_arcs, ← h_map_flat]
      exact (h_ports_perm.symm).map portArc
    have h_sort_eq : sortNatList (diagramAllArcsFlat L.crossings) =
        (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) :=
      List.Perm.eq_of_pairwise' (h_sort_pw _) (h_tgt_pw (2 * n))
        ((h_sort_perm _).trans h_arcs_perm)
    unfold IsWellFormedDiagram isWellFormedDiagramBool
    dsimp only
    rw [hL_len, h_sort_eq]
    simp [Nat.ble_eq, hn1]

  have h_ref_eq_target : ∀ p < 4 * n, refPortIn L.crossings p = isTargetIn p := by
    intro p hp
    unfold refPortIn
    dsimp only [isTargetIn]
    have hr : p / 4 < L.crossings.length := by rw [hL_len]; omega
    simp only [hr, ↓reduceDIte]
    have h_cr_pos : crossingIsPos (L.crossings[p / 4]'hr) = isPosAt (p / 4) := by
      simp [hL_crossings, crossingIsPos]
    rw [h_cr_pos]; rfl

  have h_sigma_pair : ∀ (k : Fin es.length),
      let e := es[k.val]'k.isLt
      e.1 < 4 * n ∧ e.2.1 < 4 * n ∧
      refPortIn L.crossings e.1 = false ∧
      refPortIn L.crossings e.2.1 = true ∧
      sigmaArcFlat L.crossings e.1 = e.2.1 ∧
      sigmaArcFlat L.crossings e.2.1 = e.1 := by
    intro k
    dsimp only
    set e := es[k.val]'k.isLt
    have he1_out : e.1 ∈ outPorts := by
      dsimp only [outPorts]
      exact List.mem_map.mpr ⟨e, List.getElem_mem k.isLt, rfl⟩
    have he2_in : e.2.1 ∈ inPorts := by
      dsimp only [inPorts]
      exact List.mem_map.mpr ⟨e, List.getElem_mem k.isLt, rfl⟩
    obtain ⟨he1_lt, he1_tgt⟩ := (h_outPorts_mem e.1).mp he1_out
    obtain ⟨he2_lt, he2_tgt⟩ := (h_inPorts_mem e.2.1).mp he2_in
    have he1_ref : refPortIn L.crossings e.1 = false := (h_ref_eq_target e.1 he1_lt).trans he1_tgt
    have he2_ref : refPortIn L.crossings e.2.1 = true := (h_ref_eq_target e.2.1 he2_lt).trans he2_tgt
    have he_ne : e.1 ≠ e.2.1 := h_pair_ne es h_flat_nd k
    have h_arcs_getD : ∀ q < 4 * n, (diagramAllArcsFlat L.crossings).getD q 0 = portArc q := by
      intro q hq
      rw [h_diag_arcs, List.getD_eq_getElem _ 0 (by simp [hq])]
      simp
    have h_eval_sigma : ∀ (p p' : ℕ), p < 4 * n → p' < 4 * n → p' ≠ p →
        (p = e.1 ∧ p' = e.2.1 ∨ p = e.2.1 ∧ p' = e.1) →
        sigmaArcFlat L.crossings p = p' := by
      intro p p' hp hp' hne hcases
      have hp_or : p = e.1 ∨ p = e.2.1 := by rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
      have hp'_or : p' = e.1 ∨ p' = e.2.1 := by rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
      have h_pa_p : portArc p = k.val + 1 := (h_lookup k p hp_or).1
      have h_pa_p' : portArc p' = k.val + 1 := (h_lookup k p' hp'_or).1
      unfold sigmaArcFlat
      dsimp only
      let arcs := diagramAllArcsFlat L.crossings
      let lbl := arcs.getD p 0
      let predQ : ℕ → Bool := fun q => (q != p) && (arcs.getD q 0 == lbl)
      have h_lbl : lbl = k.val + 1 := (h_arcs_getD p hp).trans h_pa_p
      have h_pred_p' : predQ p' = true := by
        dsimp only [predQ]
        rw [h_arcs_getD p' hp', h_pa_p', h_lbl]
        simp [hne]
      have h_find : (List.range (4 * L.crossings.length)).find? predQ = some p' := by
        cases hfq : (List.range (4 * L.crossings.length)).find? predQ with
        | none =>
          exfalso
          have hp'_mem : p' ∈ List.range (4 * L.crossings.length) := by
            rw [hL_len, List.mem_range]; exact hp'
          exact List.find?_eq_none.mp hfq p' hp'_mem h_pred_p'
        | some q₀ =>
          have hq₀_lt : q₀ < 4 * n := by
            have hm := List.mem_of_find?_eq_some hfq
            rw [hL_len, List.mem_range] at hm
            exact hm
          have hq₀_pred : predQ q₀ = true := List.find?_some hfq
          dsimp only [predQ] at hq₀_pred
          rw [h_arcs_getD q₀ hq₀_lt, h_lbl] at hq₀_pred
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq₀_pred
          rcases hq₀_pred with ⟨hq₀_ne, hq₀_pa⟩
          obtain ⟨k', hk'_or⟩ := h_port_exists q₀ hq₀_lt
          have hk'_pa : portArc q₀ = k'.val + 1 := (h_lookup k' q₀ hk'_or).1
          have hk'_eq : k' = k := Fin.ext (by omega)
          subst hk'_eq
          change q₀ = e.1 ∨ q₀ = e.2.1 at hk'_or
          have hq₀_eq : q₀ = p' := by
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk'_or with rfl | rfl <;>
              first | rfl | exact False.elim (hq₀_ne rfl)
          exact congrArg some hq₀_eq
      change (match (List.range (4 * L.crossings.length)).find? predQ with
          | some q => q | none => p) = p'
      rw [h_find]
    exact ⟨he1_lt, he2_lt, he1_ref, he2_ref,
      h_eval_sigma e.1 e.2.1 he1_lt he2_lt he_ne.symm (Or.inl ⟨rfl, rfl⟩),
      h_eval_sigma e.2.1 e.1 he2_lt he1_lt he_ne (Or.inr ⟨rfl, rfl⟩)⟩

  have h_es_unpack : ∀ k : Fin es.length,
      let e := es[k.val]'k.isLt
      ∃ (c : Fin polys.length) (idx : Fin (compCrossingEvents crs c.val).length),
        let evs := compCrossingEvents crs c.val
        let evOut := evs[idx.val]'idx.isLt
        let evIn := evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        e = (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c.val 0) := by
    intro k
    have hmem : es[k.val]'k.isLt ∈ es := List.getElem_mem k.isLt
    dsimp only [es] at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨c, hc_mem, he_mem⟩
    rw [List.mem_range] at hc_mem
    dsimp only [compArcs] at he_mem
    split_ifs at he_mem with hemp
    · simp at he_mem
    · rw [List.mem_map] at he_mem
      rcases he_mem with ⟨idx, hidx_mem, he_eq⟩
      rw [List.mem_range] at hidx_mem
      refine ⟨⟨c, hc_mem⟩, ⟨idx, hidx_mem⟩, ?_⟩
      dsimp only
      rw [← he_eq]
      have hmod : (idx + 1) % (compCrossingEvents crs c).length < (compCrossingEvents crs c).length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_mem)
      rw [List.getD_eq_getElem _ (0, 0, 0, 0) hidx_mem,
          List.getD_eq_getElem _ (0, 0, 0, 0) hmod]

  have h_psc_getD : ∀ q < 4 * n, L.portSurfComp.getD q 0 = portSurf q := by
    intro q hq
    rw [hL_psc, List.getD_eq_getElem _ 0 (by simp [hq])]
    simp

  have h_port_surf_parity : ∀ (r : ℕ) (hr : r < n) (m : ℕ), m < 4 →
      L.portSurfComp.getD (4 * r + m) 0 =
        if m % 2 = 0 then scs.getD (crs[r]'hr).cU 0 else scs.getD (crs[r]'hr).cO 0 := by
    intro r hr m hm
    have hp_lt : 4 * r + m < 4 * n := by omega
    rw [h_psc_getD (4 * r + m) hp_lt]
    obtain ⟨k, hk_or⟩ := h_port_exists (4 * r + m) hp_lt
    rw [(h_lookup k (4 * r + m) hk_or).2]
    obtain ⟨c, idx, he_eq⟩ := h_es_unpack k
    dsimp only at he_eq
    let evs := compCrossingEvents crs c.val
    let evOut := evs[idx.val]'idx.isLt
    let evIn := evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
    have he_22 : (es[k.val]'k.isLt).2.2 = scs.getD c.val 0 := by rw [he_eq]
    rw [he_22]
    rcases hk_or with hp_out | hp_in
    · have he1_eq : 4 * r + m = fOut evOut := by rw [hp_out, he_eq]
      have h_mem_out : fOut evOut ∈ (rawEvs c.val).map fOut :=
        ((h_evs_perm c.val).map fOut).mem_iff.mp
          (List.mem_map.mpr ⟨evOut, List.getElem_mem idx.isLt, rfl⟩)
      dsimp only [rawEvs] at h_mem_out
      rw [List.map_flatMap, List.mem_flatMap] at h_mem_out
      rcases h_mem_out with ⟨r₁, hr₁_mem, h_step⟩
      have hr₁ : r₁ < n := List.mem_range.mp hr₁_mem
      rcases ((h_rawStep_out c.val r₁ hr₁).2 (fOut evOut)).mp h_step with ⟨hcU, h_eq⟩ | ⟨hcO, h_eq⟩
      · rw [← he1_eq] at h_eq
        have hr_eq : r₁ = r := by omega
        have hm_eq : m = 2 := by omega
        subst hr_eq; subst hm_eq
        simp [hcU]
      · rw [← he1_eq] at h_eq
        cases hpos : (crs[r₁]'hr₁).isPos <;> rw [hpos] at h_eq <;> simp at h_eq
        · have hr_eq : r₁ = r := by omega
          have hm_eq : m = 3 := by omega
          subst hr_eq; subst hm_eq
          simp [hcO]
        · have hr_eq : r₁ = r := by omega
          have hm_eq : m = 1 := by omega
          subst hr_eq; subst hm_eq
          simp [hcO]
    · have he2_eq : 4 * r + m = fIn evIn := by rw [hp_in, he_eq]
      have hmod_lt : (idx.val + 1) % evs.length < evs.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)
      have h_mem_in : fIn evIn ∈ (rawEvs c.val).map fIn :=
        ((h_evs_perm c.val).map fIn).mem_iff.mp
          (List.mem_map.mpr ⟨evIn, List.getElem_mem hmod_lt, rfl⟩)
      dsimp only [rawEvs] at h_mem_in
      rw [List.map_flatMap, List.mem_flatMap] at h_mem_in
      rcases h_mem_in with ⟨r₂, hr₂_mem, h_step⟩
      have hr₂ : r₂ < n := List.mem_range.mp hr₂_mem
      rcases ((h_rawStep_in c.val r₂ hr₂).2 (fIn evIn)).mp h_step with ⟨hcU, h_eq⟩ | ⟨hcO, h_eq⟩
      · rw [← he2_eq] at h_eq
        have hr_eq : r₂ = r := by omega
        have hm_eq : m = 0 := by omega
        subst hr_eq; subst hm_eq
        simp [hcU]
      · rw [← he2_eq] at h_eq
        cases hpos : (crs[r₂]'hr₂).isPos <;> rw [hpos] at h_eq <;> simp at h_eq
        · have hr_eq : r₂ = r := by omega
          have hm_eq : m = 1 := by omega
          subst hr_eq; subst hm_eq
          simp [hcO]
        · have hr_eq : r₂ = r := by omega
          have hm_eq : m = 3 := by omega
          subst hr_eq; subst hm_eq
          simp [hcO]

  
  refine ⟨hL_len, hL_nsc, ?_, hL_cc_len, hL_frc_len, hL_psc_len, hL_fsc_len,
    ?_, ?_, ?_, ?_, ?_, hL_cc_eq, ?_, ?_⟩
  · 
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · left
      refine ⟨hn0, ?_⟩
      have hcrs_nil : crs = [] := List.length_eq_zero_iff.mp hn0
      have hfree_eq : freeComps = List.range polys.length := by
        dsimp only [freeComps]
        rw [List.filter_eq_self]
        intro c _
        rw [hcrs_nil]
        unfold compCrossingEvents
        simp
      rw [hL_numFree, hfree_eq, List.length_range]
      exact hPolys
    · right
      refine ⟨h_wf_of_pos hn_pos, ?_⟩
      intro p hp
      obtain ⟨k, hk_or⟩ := h_port_exists p hp
      obtain ⟨_, _, he1_ref, he2_ref, hsig1, hsig2⟩ := h_sigma_pair k
      rcases hk_or with rfl | rfl
      · rw [hsig1, he2_ref, he1_ref]; rfl
      · rw [hsig2, he1_ref, he2_ref]; rfl
  · 
    intro p hp
    obtain ⟨k, hk_or⟩ := h_port_exists p hp
    obtain ⟨he1_lt, he2_lt, _, _, hsig1, hsig2⟩ := h_sigma_pair k
    have hs1 := (h_lookup k (es[k.val]'k.isLt).1 (Or.inl rfl)).2
    have hs2 := (h_lookup k (es[k.val]'k.isLt).2.1 (Or.inr rfl)).2
    rcases hk_or with rfl | rfl
    · rw [hsig1, h_psc_getD _ he2_lt, h_psc_getD _ he1_lt, hs2, hs1]
    · rw [hsig2, h_psc_getD _ he1_lt, h_psc_getD _ he2_lt, hs1, hs2]
  · 
    intro r hr j hj
    rw [h_port_surf_parity r hr ((j + 2) % 4) (by omega), h_port_surf_parity r hr j hj]
    have hmod2 : ((j + 2) % 4) % 2 = j % 2 := by omega
    rw [hmod2]
  · 
    intro α hα
    rw [hL_nsc]
    rw [hL_psc, List.mem_map] at hα
    rcases hα with ⟨p, hp_mem, rfl⟩
    obtain ⟨k, hk_or⟩ := h_port_exists p (List.mem_range.mp hp_mem)
    rw [(h_lookup k p hk_or).2]
    obtain ⟨c, _, he_eq⟩ := h_es_unpack k
    dsimp only at he_eq
    have he_22 : (es[k.val]'k.isLt).2.2 = scs.getD c.val 0 := by rw [he_eq]
    rw [he_22]
    have hc_scs : c.val < scs.length := by rw [hScsLen]; exact c.isLt
    rw [List.getD_eq_getElem scs 0 hc_scs]
    exact hScsLe _ (List.getElem_mem hc_scs)
  · 
    intro α hα
    rw [hL_nsc]
    rw [hL_fsc, List.mem_map] at hα
    rcases hα with ⟨c, hc_mem, rfl⟩
    dsimp only [freeComps] at hc_mem
    rw [List.mem_filter, List.mem_range] at hc_mem
    have hc_scs : c < scs.length := by rw [hScsLen]; exact hc_mem.1
    rw [List.getD_eq_getElem scs 0 hc_scs]
    exact hScsLe _ (List.getElem_mem hc_scs)
  · 
    intro α hα
    rw [hL_nsc] at hα
    have hα_mem : α ∈ scs := hScsSurj α hα
    rw [List.mem_iff_getElem] at hα_mem
    rcases hα_mem with ⟨c, hc_scs, hscs_c⟩
    have hc_polys : c < polys.length := by rw [← hScsLen]; exact hc_scs
    have hgetD_c : scs.getD c 0 = α := by rw [List.getD_eq_getElem scs 0 hc_scs, hscs_c]
    cases hemp : (compCrossingEvents crs c).isEmpty
    · 
      rw [List.mem_append]
      left
      have hevs_pos : 0 < (compCrossingEvents crs c).length := by
        cases hlist : compCrossingEvents crs c with
        | nil => rw [hlist] at hemp; simp at hemp
        | cons _ _ => simp
      let evs := compCrossingEvents crs c
      let e₀ : ℕ × ℕ × ℕ :=
        let evOut := evs.getD 0 (0, 0, 0, 0)
        let evIn := evs.getD ((0 + 1) % evs.length) (0, 0, 0, 0)
        (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)
      have he₀_comp : e₀ ∈ compArcs c := by
        dsimp only [compArcs]
        rw [hemp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr hevs_pos, rfl⟩
      have he₀_es : e₀ ∈ es := by
        dsimp only [es]
        rw [List.mem_flatMap]
        exact ⟨c, List.mem_range.mpr hc_polys, he₀_comp⟩
      rw [List.mem_iff_getElem] at he₀_es
      rcases he₀_es with ⟨k₀, hk₀, he₀_eq⟩
      obtain ⟨hp₀_lt, _, _, _, _, _⟩ := h_sigma_pair ⟨k₀, hk₀⟩
      dsimp only at hp₀_lt
      have hps_p₀ : portSurf (es[k₀]'hk₀).1 = α := by
        rw [(h_lookup ⟨k₀, hk₀⟩ (es[k₀]'hk₀).1 (Or.inl rfl)).2, he₀_eq]
        exact hgetD_c
      rw [hL_psc, List.mem_map]
      exact ⟨(es[k₀]'hk₀).1, List.mem_range.mpr hp₀_lt, hps_p₀⟩
    · 
      rw [List.mem_append]
      right
      rw [hL_fsc, List.mem_map]
      refine ⟨c, ?_, hgetD_c⟩
      dsimp only [freeComps]
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hc_polys, hemp⟩
  · 
    intro p hp
    obtain ⟨k, hk_or⟩ := h_port_exists p hp
    obtain ⟨he1_lt, he2_lt, _, _, hsig1, hsig2⟩ := h_sigma_pair k
    rcases hk_or with rfl | rfl
    · rw [hsig1, hsig2]; exact ⟨he2_lt, rfl⟩
    · rw [hsig2, hsig1]; exact ⟨he1_lt, rfl⟩
  · 
    intro p hp hOut
    obtain ⟨k, hk_or⟩ := h_port_exists p hp
    obtain ⟨_, _, _, he2_ref, hsig1, _⟩ := h_sigma_pair k
    rcases hk_or with rfl | rfl
    · obtain ⟨c, idx, he_eq⟩ := h_es_unpack k
      dsimp only at he_eq
      refine ⟨c, idx, ?_, ?_⟩
      · rw [he_eq]
      · rw [hsig1, he_eq]
    · rw [he2_ref] at hOut
      simp at hOut


theorem regular_link_crossings_and_subarcs : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      let crs := rawPolyCrossings polys
      (∀ r : Fin crs.length,
        let cr := crs[r.val]'r.isLt
        ∃ (iU iO : Fin polys.length)
          (kU : Fin (polys[iU.val]'iU.isLt).length)
          (kO : Fin (polys[iO.val]'iO.isLt).length),
          iU.val = cr.cU ∧
          kU.val = cr.kU ∧
          iO.val = cr.cO ∧
          kO.val = cr.kO ∧
          (iU.val, kU.val) ≠ (iO.val, kO.val) ∧
          0 < cr.sU ∧ cr.sU < 1 ∧
          0 < cr.sO ∧ cr.sO < 1 ∧
          let PU := polys[iU.val]'iU.isLt
          let PO := polys[iO.val]'iO.isLt
          let aU := projXY (PU[kU.val]'kU.isLt)
          let bU := projXY (PU[(kU.val + 1) % PU.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt)))
          let aO := projXY (PO[kO.val]'kO.isLt)
          let bO := projXY (PO[(kO.val + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)))
          cr.du = bU - aU ∧
          cr.doVec = bO - aO ∧
          cr.pt = (1 - cr.sU) • aU + cr.sU • bU ∧
          cr.pt = (1 - cr.sO) • aO + cr.sO • bO ∧
          cr.doVec.1 * cr.du.2 - cr.doVec.2 * cr.du.1 ≠ 0 ∧
          (cr.isPos = true ↔ 0 < cr.doVec.1 * cr.du.2 - cr.doVec.2 * cr.du.1) ∧
          (∀ (j : Fin polys.length),
            ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
              projXY (plCurve (polys[j.val]'j.isLt) s) = cr.pt →
              (j = iU ∧ s = (kU.val : ℝ) + cr.sU) ∨ (j = iO ∧ s = (kO.val : ℝ) + cr.sO))) ∧
      (∀ (c : Fin polys.length) (idx : Fin (compCrossingEvents crs c.val).length),
        let P := polys[c.val]'c.isLt
        let evs := compCrossingEvents crs c.val
        let ev := evs[idx.val]'idx.isLt
        (∃ r : Fin crs.length,
          let cr := crs[r.val]'r.isLt
          ev.2.1 = r.val ∧
          ((ev.2.2.1 = 0 ∧ ev.2.2.2 = 2 ∧
            cr.cU = c.val ∧
            ev.1 = (cr.kU : ℝ) + cr.sU ∧
            (Int.floor ev.1 % (P.length : ℤ)).toNat = cr.kU ∧
            (∀ τ : ℝ, 0 ≤ τ → cr.sU + τ ≤ 1 → projXY (plCurve P (ev.1 + τ)) = cr.pt + τ • cr.du) ∧
            (∀ τ : ℝ, 0 ≤ τ → τ ≤ cr.sU → projXY (plCurve P (ev.1 - τ)) = cr.pt - τ • cr.du)) ∨
           (cr.cO = c.val ∧
            ev.1 = (cr.kO : ℝ) + cr.sO ∧
            (Int.floor ev.1 % (P.length : ℤ)).toNat = cr.kO ∧
            ev.2.2.1 = (if cr.isPos then 3 else 1) ∧
            ev.2.2.2 = (if cr.isPos then 1 else 3) ∧
            (∀ τ : ℝ, 0 ≤ τ → cr.sO + τ ≤ 1 → projXY (plCurve P (ev.1 + τ)) = cr.pt + τ • cr.doVec) ∧
            (∀ τ : ℝ, 0 ≤ τ → τ ≤ cr.sO → projXY (plCurve P (ev.1 - τ)) = cr.pt - τ • cr.doVec)))) ∧
        (let a := ev.1
         let b := if h : idx.val + 1 < evs.length then (evs[idx.val + 1]'h).1
                  else (evs[0]'(Nat.zero_lt_of_lt idx.isLt)).1 + (P.length : ℝ)
         a < b ∧
         (∀ m : ℤ, a ≠ (m : ℝ)) ∧
         (∀ m : ℤ, b ≠ (m : ℝ)) ∧
         (∀ τ : ℝ, plCurve P (b - τ) =
           plCurve P ((evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).1 - τ)) ∧
         (Int.floor b % (P.length : ℤ)).toNat =
           (Int.floor ((evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).1) % (P.length : ℤ)).toNat ∧
         (∀ t ∈ Set.Ioo a b, (∀ m : ℤ, t ≠ (m : ℝ)) →
           ∃ k : Fin P.length,
             k.val = (Int.floor t % (P.length : ℤ)).toNat ∧
             IsIsolatedEdgeInteriorPt2D polys c k (t - (Int.floor t : ℝ))))) :=
by
  intro polys hReg
  dsimp only
  let crs := rawPolyCrossings polys

  
  have h_getElem_congr : ∀ {α : Type} (L : List α) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro α L a b _ _ hab
    subst hab
    rfl

  have h_getD : ∀ {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length),
      xs.getD i d = xs[i]'hi := by
    intro α xs i d hi
    simp [List.getD, List.getElem?_eq_getElem hi]

  
  
  
  
  have h_pl_period : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (t : ℝ) (m : ℤ), plCurve P (t + (m : ℝ) * (P.length : ℝ)) = plCurve P t := by
    intro P hP t m
    have hn0 : P.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast (show 0 < P.length by omega)
    have hn_ne : (P.length : ℝ) ≠ 0 := ne_of_gt hn_pos
    have h_div : (t + (m : ℝ) * (P.length : ℝ)) / (P.length : ℝ) = t / (P.length : ℝ) + (m : ℝ) := by
      rw [add_div, mul_div_cancel_right₀ _ hn_ne]
    have h_fl : Int.floor ((t + (m : ℝ) * (P.length : ℝ)) / (P.length : ℝ)) =
        Int.floor (t / (P.length : ℝ)) + m := by
      rw [h_div, Int.floor_add_intCast]
    have h_rem : (t + (m : ℝ) * (P.length : ℝ)) -
        (P.length : ℝ) * (Int.floor ((t + (m : ℝ) * (P.length : ℝ)) / (P.length : ℝ)) : ℝ) =
        t - (P.length : ℝ) * (Int.floor (t / (P.length : ℝ)) : ℝ) := by
      rw [h_fl, Int.cast_add]
      ring
    let evalS : ℝ → R3 := fun s =>
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      (1 - α) • P[k % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) +
        α • P[(k + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0))
    unfold plCurve
    rw [dif_neg hn0, dif_neg hn0]
    exact congrArg evalS h_rem

  have h_pl_half : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (k : Fin P.length) (α : ℝ), 0 ≤ α → α < 1 →
        plCurve P ((k.val : ℝ) + α) =
          (1 - α) • (P[k.val]'k.isLt) +
          α • (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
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
    rw [h_eq1]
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
    change evalM (Int.floor ((k.val : ℝ) + α)).toNat = _
    rw [congrArg evalM hm_eq]
    dsimp only [evalM]
    have hβ : ((k.val : ℝ) + α) - (k.val : ℝ) = α := by ring
    have hget1 : P[k.val % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) = P[k.val]'k.isLt :=
      h_getElem_congr P _ _ _ _ (Nat.mod_eq_of_lt k.isLt)
    rw [hβ, hget1]

  have h_pl_seg : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (k : Fin P.length) (α : ℝ), 0 ≤ α → α ≤ 1 →
        let p1 := P[k.val]'k.isLt
        let p2 := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        plCurve P ((k.val : ℝ) + α) = (1 - α) • p1 + α • p2 ∧
        projXY (plCurve P ((k.val : ℝ) + α)) = (1 - α) • projXY p1 + α • projXY p2 ∧
        projZ (plCurve P ((k.val : ℝ) + α)) = projZ p1 + α * (projZ p2 - projZ p1) := by
    intro P hP k α hα0 hα1
    dsimp only
    have h_curve : plCurve P ((k.val : ℝ) + α) =
        (1 - α) • (P[k.val]'k.isLt) +
        α • (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      rcases lt_or_eq_of_le hα1 with hα_lt | rfl
      · exact h_pl_half P hP k α hα0 hα_lt
      · rw [sub_self, zero_smul, one_smul, zero_add]
        by_cases hk1 : k.val + 1 < P.length
        · have hcast : (k.val : ℝ) + 1 = (((k.val + 1 : ℕ) : ℝ) + 0) := by push_cast; ring
          rw [hcast, h_pl_half P hP ⟨k.val + 1, hk1⟩ 0 le_rfl zero_lt_one]
          simp only [sub_zero, one_smul, zero_smul, add_zero]
          exact h_getElem_congr P _ _ _ _ (Nat.mod_eq_of_lt hk1).symm
        · have hk_eq : k.val + 1 = P.length := by omega
          have hcast : (k.val : ℝ) + 1 = (((0 : ℕ) : ℝ) + 0) + ((1 : ℤ) : ℝ) * (P.length : ℝ) := by
            have : ((k.val + 1 : ℕ) : ℝ) = (P.length : ℝ) := by exact_mod_cast hk_eq
            push_cast at this ⊢
            linarith
          rw [hcast, h_pl_period P hP (((0 : ℕ) : ℝ) + 0) 1,
              h_pl_half P hP ⟨0, by omega⟩ 0 le_rfl zero_lt_one]
          simp only [sub_zero, one_smul, zero_smul, add_zero]
          exact h_getElem_congr P _ _ _ _ (by rw [hk_eq, Nat.mod_self])
    refine ⟨h_curve, ?_, ?_⟩
    · rw [h_curve]
      ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply]
    · rw [h_curve]
      simp only [projZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have h_pl_shift : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (k : Fin P.length) (s : ℝ), 0 < s → s < 1 →
        let a := projXY (P[k.val]'k.isLt)
        let b := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let pt := (1 - s) • a + s • b
        let d := b - a
        (Int.floor ((k.val : ℝ) + s) % (P.length : ℤ)).toNat = k.val ∧
        (∀ τ : ℝ, 0 ≤ τ → s + τ ≤ 1 → projXY (plCurve P (((k.val : ℝ) + s) + τ)) = pt + τ • d) ∧
        (∀ τ : ℝ, 0 ≤ τ → τ ≤ s → projXY (plCurve P (((k.val : ℝ) + s) - τ)) = pt - τ • d) := by
    intro P hP k s hs0 hs1
    dsimp only
    have hfl : Int.floor ((k.val : ℝ) + s) = (k.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hmod : ((k.val : ℤ) % (P.length : ℤ)) = (k.val : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg k.val) (by exact_mod_cast k.isLt)
    refine ⟨by rw [hfl, hmod]; exact Int.toNat_natCast k.val, ?_, ?_⟩
    · intro τ hτ0 hτ1
      have h_assoc : ((k.val : ℝ) + s) + τ = (k.val : ℝ) + (s + τ) := by ring
      rw [h_assoc, (h_pl_seg P hP k (s + τ) (by linarith) hτ1).2.1]
      ext <;> { dsimp; ring }
    · intro τ hτ0 hτ1
      have h_assoc : ((k.val : ℝ) + s) - τ = (k.val : ℝ) + (s - τ) := by ring
      rw [h_assoc, (h_pl_seg P hP k (s - τ) (by linarith) (by linarith)).2.1]
      ext <;> { dsimp; ring }

  have h_pl_canon : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (t : ℝ), 0 < t → t < 2 * (P.length : ℝ) → (∀ m : ℤ, t ≠ (m : ℝ)) →
        let k_nat := (Int.floor t % (P.length : ℤ)).toNat
        let α := t - (Int.floor t : ℝ)
        k_nat < P.length ∧
        0 < α ∧ α < 1 ∧
        plCurve P t = plCurve P ((k_nat : ℝ) + α) ∧
        ((k_nat : ℝ) + α = t ∨ (k_nat : ℝ) + α = t - (P.length : ℝ)) := by
    intro P hP t ht0 ht2 ht_int
    dsimp only
    let m := Int.floor t
    let L : ℤ := (P.length : ℤ)
    have hL_pos : 0 < L := by dsimp [L]; omega
    have hmod_nonneg : 0 ≤ m % L := Int.emod_nonneg m (ne_of_gt hL_pos)
    have hmod_lt : m % L < L := Int.emod_lt_of_pos m hL_pos
    let k_nat := (m % L).toNat
    have hk_cast : (k_nat : ℤ) = m % L := Int.toNat_of_nonneg hmod_nonneg
    have hk_lt : k_nat < P.length := by
      have : (k_nat : ℤ) < (P.length : ℤ) := by rw [hk_cast]; exact hmod_lt
      exact_mod_cast this
    have hm_le : (m : ℝ) ≤ t := Int.floor_le t
    have hm_lt : (m : ℝ) < t := lt_of_le_of_ne hm_le (Ne.symm (ht_int m))
    have ht_lt_m1 : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
    have hα0 : 0 < t - (m : ℝ) := by linarith
    have hα1 : t - (m : ℝ) < 1 := by linarith
    have hm0 : 0 ≤ m := by
      by_contra hneg
      have hm1 : m + 1 ≤ 0 := by omega
      have hm1_r : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast hm1
      linarith
    have hm2L : m < 2 * L := by
      by_contra hge
      push_neg at hge
      have hge_r : 2 * (P.length : ℝ) ≤ (m : ℝ) := by
        have : ((2 * L : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        dsimp [L] at this
        push_cast at this
        exact this
      linarith
    by_cases h_ltL : m < L
    · have hmod_eq : m % L = m := Int.emod_eq_of_lt hm0 h_ltL
      have hk_m : (k_nat : ℝ) = (m : ℝ) := by
        have : (k_nat : ℤ) = m := hk_cast.trans hmod_eq
        exact_mod_cast this
      have hsum : (k_nat : ℝ) + (t - (m : ℝ)) = t := by rw [hk_m]; ring
      exact ⟨hk_lt, hα0, hα1, by rw [hsum], Or.inl hsum⟩
    · have hgeL : L ≤ m := le_of_not_gt h_ltL
      have hsub0 : 0 ≤ m - L := by omega
      have hsub_lt : m - L < L := by omega
      have hmod_eq : m % L = m - L := by
        have hm_split : m = (m - L) + L := by omega
        conv_lhs => rw [hm_split]
        rw [Int.add_emod_right, Int.emod_eq_of_lt hsub0 hsub_lt]
      have hk_m : (k_nat : ℝ) = (m : ℝ) - (P.length : ℝ) := by
        have : (k_nat : ℤ) = m - (P.length : ℤ) := hk_cast.trans hmod_eq
        exact_mod_cast this
      have hsum : (k_nat : ℝ) + (t - (m : ℝ)) = t - (P.length : ℝ) := by rw [hk_m]; ring
      have ht_shift : t = ((k_nat : ℝ) + (t - (m : ℝ))) + ((1 : ℤ) : ℝ) * (P.length : ℝ) := by
        rw [hsum]; push_cast; ring
      refine ⟨hk_lt, hα0, hα1, ?_, Or.inr hsum⟩
      conv_lhs => rw [ht_shift]
      exact h_pl_period P hP ((k_nat : ℝ) + (t - (m : ℝ))) 1

  
  
  
  
  let crKey : RawPolyCrossing → ℕ × ℕ × ℕ × ℕ := fun cr => (cr.cU, cr.kU, cr.cO, cr.kO)

  have h_opt_key : ∀ (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      crKey cr = (cU, kU, cO, kO) := by
    intro cU kU cO kO cr h
    unfold edgePairCrossingOpt at h
    dsimp only at h
    split_ifs at h with h1 h2
    injection h with hcr
    rw [← hcr]

  have h_key_nodup : (crs.map crKey).Nodup := by
    dsimp only [crs]
    unfold rawPolyCrossings
    dsimp only
    rw [((List.mergeSort_perm _ rawCrossingLe).map crKey).nodup_iff]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, List.Nodup.pairwise_of_forall_ne List.nodup_range ?_⟩
    · intro cU _
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, List.Nodup.pairwise_of_forall_ne List.nodup_range ?_⟩
      · intro kU _
        rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨?_, List.Nodup.pairwise_of_forall_ne List.nodup_range ?_⟩
        · intro cO _
          rw [List.map_filterMap]
          apply List.Nodup.filterMap _ List.nodup_range
          intro kO₁ kO₂ q hq₁ hq₂
          simp only [Option.mem_def, Option.map_eq_some_iff] at hq₁ hq₂
          rcases hq₁ with ⟨cr₁, hcr₁, rfl⟩
          rcases hq₂ with ⟨cr₂, hcr₂, heq⟩
          have hk₁ := h_opt_key cU kU cO kO₁ cr₁ hcr₁
          have hk₂ := h_opt_key cU kU cO kO₂ cr₂ hcr₂
          have hcomb : (cU, kU, cO, kO₂) = (cU, kU, cO, kO₁) := hk₂.symm.trans (heq.trans hk₁)
          exact (congrArg (fun x => x.2.2.2) hcomb).symm
        · intro cO₁ _ cO₂ _ hne q hq₁ hq₂
          dsimp only at hq₁ hq₂
          rw [List.map_filterMap, List.mem_filterMap] at hq₁ hq₂
          rcases hq₁ with ⟨kO₁, _, hopt₁⟩
          rcases hq₂ with ⟨kO₂, _, hopt₂⟩
          simp only [Option.map_eq_some_iff] at hopt₁ hopt₂
          rcases hopt₁ with ⟨cr₁, hcr₁, rfl⟩
          rcases hopt₂ with ⟨cr₂, hcr₂, heq⟩
          have hk₁ := h_opt_key cU kU cO₁ kO₁ cr₁ hcr₁
          have hk₂ := h_opt_key cU kU cO₂ kO₂ cr₂ hcr₂
          have hcomb : (cU, kU, cO₂, kO₂) = (cU, kU, cO₁, kO₁) := hk₂.symm.trans (heq.trans hk₁)
          exact hne (congrArg (fun x => x.2.2.1) hcomb).symm
      · intro kU₁ _ kU₂ _ hne q hq₁ hq₂
        dsimp only at hq₁ hq₂
        rw [List.map_flatMap, List.mem_flatMap] at hq₁ hq₂
        rcases hq₁ with ⟨cO₁, _, hq₁⟩
        rcases hq₂ with ⟨cO₂, _, hq₂⟩
        rw [List.map_filterMap, List.mem_filterMap] at hq₁ hq₂
        rcases hq₁ with ⟨kO₁, _, hopt₁⟩
        rcases hq₂ with ⟨kO₂, _, hopt₂⟩
        simp only [Option.map_eq_some_iff] at hopt₁ hopt₂
        rcases hopt₁ with ⟨cr₁, hcr₁, rfl⟩
        rcases hopt₂ with ⟨cr₂, hcr₂, heq⟩
        have hk₁ := h_opt_key cU kU₁ cO₁ kO₁ cr₁ hcr₁
        have hk₂ := h_opt_key cU kU₂ cO₂ kO₂ cr₂ hcr₂
        have hcomb : (cU, kU₂, cO₂, kO₂) = (cU, kU₁, cO₁, kO₁) := hk₂.symm.trans (heq.trans hk₁)
        exact hne (congrArg (fun x => x.2.1) hcomb).symm
    · intro cU₁ _ cU₂ _ hne q hq₁ hq₂
      dsimp only at hq₁ hq₂
      rw [List.map_flatMap, List.mem_flatMap] at hq₁ hq₂
      rcases hq₁ with ⟨kU₁, _, hq₁⟩
      rcases hq₂ with ⟨kU₂, _, hq₂⟩
      rw [List.map_flatMap, List.mem_flatMap] at hq₁ hq₂
      rcases hq₁ with ⟨cO₁, _, hq₁⟩
      rcases hq₂ with ⟨cO₂, _, hq₂⟩
      rw [List.map_filterMap, List.mem_filterMap] at hq₁ hq₂
      rcases hq₁ with ⟨kO₁, _, hopt₁⟩
      rcases hq₂ with ⟨kO₂, _, hopt₂⟩
      simp only [Option.map_eq_some_iff] at hopt₁ hopt₂
      rcases hopt₁ with ⟨cr₁, hcr₁, rfl⟩
      rcases hopt₂ with ⟨cr₂, hcr₂, heq⟩
      have hk₁ := h_opt_key cU₁ kU₁ cO₁ kO₁ cr₁ hcr₁
      have hk₂ := h_opt_key cU₂ kU₂ cO₂ kO₂ cr₂ hcr₂
      have hcomb : (cU₂, kU₂, cO₂, kO₂) = (cU₁, kU₁, cO₁, kO₁) := hk₂.symm.trans (heq.trans hk₁)
      exact hne (congrArg (fun x => x.1) hcomb).symm

  have h_cr_sound : ∀ r : Fin crs.length,
      let cr := crs[r.val]'r.isLt
      ∃ (iU iO : Fin polys.length)
        (kU : Fin (polys[iU.val]'iU.isLt).length)
        (kO : Fin (polys[iO.val]'iO.isLt).length),
        iU.val = cr.cU ∧
        kU.val = cr.kU ∧
        iO.val = cr.cO ∧
        kO.val = cr.kO ∧
        (iU.val, kU.val) ≠ (iO.val, kO.val) ∧
        0 < cr.sU ∧ cr.sU < 1 ∧
        0 < cr.sO ∧ cr.sO < 1 ∧
        let PU := polys[iU.val]'iU.isLt
        let PO := polys[iO.val]'iO.isLt
        let pU1 := PU[kU.val]'kU.isLt
        let pU2 := PU[(kU.val + 1) % PU.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))
        let pO1 := PO[kO.val]'kO.isLt
        let pO2 := PO[(kO.val + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))
        let aU := projXY pU1
        let bU := projXY pU2
        let aO := projXY pO1
        let bO := projXY pO2
        cr.du = bU - aU ∧
        cr.doVec = bO - aO ∧
        cr.pt = (1 - cr.sU) • aU + cr.sU • bU ∧
        cr.pt = (1 - cr.sO) • aO + cr.sO • bO ∧
        projZ pU1 + cr.sU * (projZ pU2 - projZ pU1) < projZ pO1 + cr.sO * (projZ pO2 - projZ pO1) ∧
        cr.doVec.1 * cr.du.2 - cr.doVec.2 * cr.du.1 ≠ 0 ∧
        (cr.isPos = true ↔ 0 < cr.doVec.1 * cr.du.2 - cr.doVec.2 * cr.du.1) := by
    intro r
    dsimp only
    have h_mem_crs : crs[r.val]'r.isLt ∈ crs := List.getElem_mem r.isLt
    have h_mem_unsorted : crs[r.val]'r.isLt ∈
        (List.range polys.length).flatMap (fun cU =>
          (List.range (polys.getD cU []).length).flatMap (fun kU =>
            (List.range polys.length).flatMap (fun cO =>
              (List.range (polys.getD cO []).length).filterMap (fun kO =>
                edgePairCrossingOpt polys cU kU cO kO)))) :=
      (List.mergeSort_perm _ rawCrossingLe).mem_iff.mp h_mem_crs
    obtain ⟨cU, hcU_mem, h1⟩ := List.mem_flatMap.mp h_mem_unsorted
    obtain ⟨kU, hkU_mem, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨cO, hcO_mem, h3⟩ := List.mem_flatMap.mp h2
    obtain ⟨kO, hkO_mem, hOpt⟩ := List.mem_filterMap.mp h3
    rw [List.mem_range] at hcU_mem hkU_mem hcO_mem hkO_mem
    have hPU_eq : polys.getD cU [] = polys[cU]'hcU_mem := h_getD polys cU [] hcU_mem
    have hPO_eq : polys.getD cO [] = polys[cO]'hcO_mem := h_getD polys cO [] hcO_mem
    rw [hPU_eq] at hkU_mem
    rw [hPO_eq] at hkO_mem
    let iU : Fin polys.length := ⟨cU, hcU_mem⟩
    let iO : Fin polys.length := ⟨cO, hcO_mem⟩
    let PU := polys[iU.val]'iU.isLt
    let PO := polys[iO.val]'iO.isLt
    let kU_f : Fin PU.length := ⟨kU, hkU_mem⟩
    let kO_f : Fin PO.length := ⟨kO, hkO_mem⟩
    have hkU1_lt : (kU + 1) % PU.length < PU.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hkU_mem)
    have hkO1_lt : (kO + 1) % PO.length < PO.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hkO_mem)
    unfold edgePairCrossingOpt at hOpt
    rw [hPU_eq, hPO_eq] at hOpt
    dsimp only at hOpt
    rw [h_getD PU kU 0 hkU_mem, h_getD PU ((kU + 1) % PU.length) 0 hkU1_lt,
        h_getD PO kO 0 hkO_mem, h_getD PO ((kO + 1) % PO.length) 0 hkO1_lt] at hOpt
    split_ifs at hOpt with hdet_b hcond_b
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hdet_b hcond_b
    injection hOpt with hcr_eq
    rcases hcond_b with ⟨hs0, hs1, ht0, ht1, hzUO⟩
    refine ⟨iU, iO, kU_f, kO_f, ?_⟩
    rw [← hcr_eq]
    dsimp only [iU, iO, kU_f, kO_f, PU, PO]
    refine ⟨rfl, rfl, rfl, rfl, ?_, hs0, hs1, ht0, ht1, ?_, ?_, ?_, ?_, hzUO, ?_, ?_⟩
    · intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      apply hdet_b
      ring
    · ext <;> rfl
    · ext <;> rfl
    · ext <;> { dsimp; ring }
    · have h_cramer_pt : ∀ (a1x a1y a2x a2y b1x b1y b2x b2y : ℝ),
          let dx1 := a2x - a1x
          let dy1 := a2y - a1y
          let dx2 := b2x - b1x
          let dy2 := b2y - b1y
          let det := dx1 * dy2 - dy1 * dx2
          det ≠ 0 →
          let s := ((b1x - a1x) * dy2 - (b1y - a1y) * dx2) / det
          let t := ((b1x - a1x) * dy1 - (b1y - a1y) * dx1) / det
          (a1x + s * dx1, a1y + s * dy1) = ((1 - t) • (b1x, b1y) + t • (b2x, b2y)) := by
        dsimp only
        intro a1x a1y a2x a2y b1x b1y b2x b2y hdet0
        let det0 := (a2x - a1x) * (b2y - b1y) - (a2y - a1y) * (b2x - b1x)
        let numS := (b1x - a1x) * (b2y - b1y) - (b1y - a1y) * (b2x - b1x)
        let numT := (b1x - a1x) * (a2y - a1y) - (b1y - a1y) * (a2x - a1x)
        have hdet0' : det0 ≠ 0 := hdet0
        ext
        · dsimp only
          apply mul_right_cancel₀ hdet0'
          calc (a1x + numS / det0 * (a2x - a1x)) * det0
              = a1x * det0 + (numS / det0 * det0) * (a2x - a1x) := by ring
            _ = a1x * det0 + numS * (a2x - a1x) := by rw [div_mul_cancel₀ _ hdet0']
            _ = (det0 - numT) * b1x + numT * b2x := by dsimp [det0, numS, numT]; ring
            _ = (det0 - numT / det0 * det0) * b1x + (numT / det0 * det0) * b2x := by
                  rw [div_mul_cancel₀ _ hdet0']
            _ = ((1 - numT / det0) * b1x + numT / det0 * b2x) * det0 := by ring
        · dsimp only
          apply mul_right_cancel₀ hdet0'
          calc (a1y + numS / det0 * (a2y - a1y)) * det0
              = a1y * det0 + (numS / det0 * det0) * (a2y - a1y) := by ring
            _ = a1y * det0 + numS * (a2y - a1y) := by rw [div_mul_cancel₀ _ hdet0']
            _ = (det0 - numT) * b1y + numT * b2y := by dsimp [det0, numS, numT]; ring
            _ = (det0 - numT / det0 * det0) * b1y + (numT / det0 * det0) * b2y := by
                  rw [div_mul_cancel₀ _ hdet0']
            _ = ((1 - numT / det0) * b1y + numT / det0 * b2y) * det0 := by ring
      exact h_cramer_pt _ _ _ _ _ _ _ _ hdet_b
    · intro h0
      apply hdet_b
      linarith
    · rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

  have h_cr_comp : ∀ (iU iO : Fin polys.length)
      (kU : Fin (polys[iU.val]'iU.isLt).length)
      (kO : Fin (polys[iO.val]'iO.isLt).length)
      (s t : ℝ),
      let PU := polys[iU.val]'iU.isLt
      let PO := polys[iO.val]'iO.isLt
      let pU1 := PU[kU.val]'kU.isLt
      let pU2 := PU[(kU.val + 1) % PU.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))
      let pO1 := PO[kO.val]'kO.isLt
      let pO2 := PO[(kO.val + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))
      let aU := projXY pU1
      let bU := projXY pU2
      let aO := projXY pO1
      let bO := projXY pO2
      0 < s → s < 1 → 0 < t → t < 1 →
      (bU - aU).1 * (bO - aO).2 - (bU - aU).2 * (bO - aO).1 ≠ 0 →
      (1 - s) • aU + s • bU = (1 - t) • aO + t • bO →
      projZ pU1 + s * (projZ pU2 - projZ pU1) < projZ pO1 + t * (projZ pO2 - projZ pO1) →
      ∃ r : Fin crs.length,
        let cr := crs[r.val]'r.isLt
        cr.cU = iU.val ∧ cr.kU = kU.val ∧ cr.sU = s ∧
        cr.cO = iO.val ∧ cr.kO = kO.val ∧ cr.sO = t := by
    dsimp only
    intro iU iO kU kO s t hs0 hs1 ht0 ht1 hdet hpt hz
    let PU := polys[iU.val]'iU.isLt
    let PO := polys[iO.val]'iO.isLt
    have hkU1_lt : (kU.val + 1) % PU.length < PU.length := Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt)
    have hkO1_lt : (kO.val + 1) % PO.length < PO.length := Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)
    let pU1 := PU[kU.val]'kU.isLt
    let pU2 := PU[(kU.val + 1) % PU.length]'hkU1_lt
    let pO1 := PO[kO.val]'kO.isLt
    let pO2 := PO[(kO.val + 1) % PO.length]'hkO1_lt
    let aU := projXY pU1
    let bU := projXY pU2
    let aO := projXY pO1
    let bO := projXY pO2
    let dx1 := bU.1 - aU.1
    let dy1 := bU.2 - aU.2
    let dx2 := bO.1 - aO.1
    let dy2 := bO.2 - aO.2
    let det := dx1 * dy2 - dy1 * dx2
    have hdet' : det ≠ 0 := hdet
    have hpt1 : (1 - s) * aU.1 + s * bU.1 = (1 - t) * aO.1 + t * bO.1 := congrArg Prod.fst hpt
    have hpt2 : (1 - s) * aU.2 + s * bU.2 = (1 - t) * aO.2 + t * bO.2 := congrArg Prod.snd hpt
    have hrx : aO.1 - aU.1 = s * dx1 - t * dx2 := by dsimp [dx1, dx2]; linarith
    have hry : aO.2 - aU.2 = s * dy1 - t * dy2 := by dsimp [dy1, dy2]; linarith
    have hs_eq : ((aO.1 - aU.1) * dy2 - (aO.2 - aU.2) * dx2) / det = s := by
      have hnum : (aO.1 - aU.1) * dy2 - (aO.2 - aU.2) * dx2 = s * det := by
        rw [hrx, hry]; dsimp [det]; ring
      rw [hnum, mul_div_cancel_right₀ s hdet']
    have ht_eq : ((aO.1 - aU.1) * dy1 - (aO.2 - aU.2) * dx1) / det = t := by
      have hnum : (aO.1 - aU.1) * dy1 - (aO.2 - aU.2) * dx1 = t * det := by
        rw [hrx, hry]; dsimp [det]; ring
      rw [hnum, mul_div_cancel_right₀ t hdet']
    have hPU_eq : polys.getD iU.val [] = PU := h_getD polys iU.val [] iU.isLt
    have hPO_eq : polys.getD iO.val [] = PO := h_getD polys iO.val [] iO.isLt
    have hOpt_some : ∃ cr₀ : RawPolyCrossing,
        edgePairCrossingOpt polys iU.val kU.val iO.val kO.val = some cr₀ ∧
        cr₀.cU = iU.val ∧ cr₀.kU = kU.val ∧ cr₀.sU = s ∧
        cr₀.cO = iO.val ∧ cr₀.kO = kO.val ∧ cr₀.sO = t := by
      unfold edgePairCrossingOpt
      rw [hPU_eq, hPO_eq]
      dsimp only
      rw [h_getD PU kU.val 0 kU.isLt, h_getD PU ((kU.val + 1) % PU.length) 0 hkU1_lt,
          h_getD PO kO.val 0 kO.isLt, h_getD PO ((kO.val + 1) % PO.length) 0 hkO1_lt]
      have hdet_dec : (@decide (det = 0) (Classical.propDecidable _)) = false :=
        (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hdet
      rw [hdet_dec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let condProp : Prop :=
        0 < ((aO.1 - aU.1) * dy2 - (aO.2 - aU.2) * dx2) / det ∧
        ((aO.1 - aU.1) * dy2 - (aO.2 - aU.2) * dx2) / det < 1 ∧
        0 < ((aO.1 - aU.1) * dy1 - (aO.2 - aU.2) * dx1) / det ∧
        ((aO.1 - aU.1) * dy1 - (aO.2 - aU.2) * dx1) / det < 1 ∧
        projZ pU1 + (((aO.1 - aU.1) * dy2 - (aO.2 - aU.2) * dx2) / det) * (projZ pU2 - projZ pU1) <
          projZ pO1 + (((aO.1 - aU.1) * dy1 - (aO.2 - aU.2) * dx1) / det) * (projZ pO2 - projZ pO1)
      have hcond_true : condProp := by
        dsimp only [condProp]
        rw [hs_eq, ht_eq]
        exact ⟨hs0, hs1, ht0, ht1, hz⟩
      have hcond_dec : (@decide condProp (Classical.propDecidable condProp)) = true := by
        rw [@decide_eq_true_eq condProp (Classical.propDecidable condProp)]
        exact hcond_true
      rw [hcond_dec]
      simp only [↓reduceIte]
      refine ⟨_, rfl, rfl, rfl, hs_eq, rfl, rfl, ht_eq⟩
    obtain ⟨cr₀, hOpt₀, hcU₀, hkU₀, hsU₀, hcO₀, hkO₀, hsO₀⟩ := hOpt_some
    have h_mem_unsorted : cr₀ ∈
        (List.range polys.length).flatMap (fun cU =>
          (List.range (polys.getD cU []).length).flatMap (fun kU =>
            (List.range polys.length).flatMap (fun cO =>
              (List.range (polys.getD cO []).length).filterMap (fun kO =>
                edgePairCrossingOpt polys cU kU cO kO)))) := by
      refine List.mem_flatMap.mpr ⟨iU.val, List.mem_range.mpr iU.isLt, ?_⟩
      refine List.mem_flatMap.mpr ⟨kU.val, List.mem_range.mpr (by rw [hPU_eq]; exact kU.isLt), ?_⟩
      refine List.mem_flatMap.mpr ⟨iO.val, List.mem_range.mpr iO.isLt, ?_⟩
      exact List.mem_filterMap.mpr ⟨kO.val, List.mem_range.mpr (by rw [hPO_eq]; exact kO.isLt), hOpt₀⟩
    have h_mem_crs : cr₀ ∈ crs :=
      (List.mergeSort_perm _ rawCrossingLe).mem_iff.mpr h_mem_unsorted
    obtain ⟨r_val, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp h_mem_crs
    refine ⟨⟨r_val, hr_lt⟩, ?_⟩
    dsimp only
    rw [hr_eq]
    exact ⟨hcU₀, hkU₀, hsU₀, hcO₀, hkO₀, hsO₀⟩

  
  
  
  
  have h_polyEventLe_iff : ∀ (x y : ℝ × ℕ × ℕ × ℕ),
      polyEventLe x y = true ↔
        x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2.1 ≤ y.2.2.1))) := by
    intro x y
    unfold polyEventLe
    by_cases h1 : x.1 = y.1
    · have hd1 : (@decide (x.1 ≠ y.1) (Classical.propDecidable _)) = false :=
        (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr (not_not.mpr h1)
      change (if (@decide (x.1 ≠ y.1) (Classical.propDecidable _)) = true then _ else _) = true ↔ _
      rw [hd1, if_neg Bool.noConfusion]
      by_cases h2 : x.2.1 = y.2.1
      · simp [h1, h2]
      · have hbne : (x.2.1 != y.2.1) = true := bne_iff_ne.mpr h2
        rw [if_pos hbne, decide_eq_true_eq]
        constructor
        · intro hle
          exact Or.inr ⟨h1, Or.inl (lt_of_le_of_ne hle h2)⟩
        · rintro (hlt | ⟨_, hlt2 | ⟨heq2, _⟩⟩)
          · linarith
          · exact le_of_lt hlt2
          · exact False.elim (h2 heq2)
    · have hd1 : (@decide (x.1 ≠ y.1) (Classical.propDecidable _)) = true := by
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        exact h1
      change (if (@decide (x.1 ≠ y.1) (Classical.propDecidable _)) = true then _ else _) = true ↔ _
      rw [hd1, if_pos rfl, @decide_eq_true_eq _ (Classical.propDecidable _)]
      constructor
      · intro hle
        exact Or.inl (lt_of_le_of_ne hle h1)
      · rintro (hlt | ⟨heq1, _⟩)
        · exact le_of_lt hlt
        · exact False.elim (h1 heq1)

  have h_polyEventLe_trans : ∀ (a b c : ℝ × ℕ × ℕ × ℕ),
      polyEventLe a b = true → polyEventLe b c = true → polyEventLe a c = true := by
    intro a b c hab hbc
    rw [h_polyEventLe_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩ <;>
    rcases hbc with g1 | ⟨ge1, g2 | ⟨ge2, g3⟩⟩
    · exact Or.inl (lt_trans h1 g1)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨he1.trans ge1, Or.inl (lt_trans h2 g2)⟩
    · exact Or.inr ⟨he1.trans ge1, Or.inl (by omega)⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨he1.trans ge1, Or.inl (by omega)⟩
    · exact Or.inr ⟨he1.trans ge1, Or.inr ⟨he2.trans ge2, le_trans h3 g3⟩⟩

  have h_polyEventLe_total : ∀ (a b : ℝ × ℕ × ℕ × ℕ),
      (polyEventLe a b || polyEventLe b a) = true := by
    intro a b
    rw [Bool.or_eq_true, h_polyEventLe_iff, h_polyEventLe_iff]
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
      · rcases le_total a.2.2.1 b.2.2.1 with h3 | h3
        · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h1)

  have h_events_spec : ∀ (c L_len : ℕ),
      1 ≤ L_len →
      (∀ r : Fin crs.length,
        let cr := crs[r.val]'r.isLt
        (cr.cU = c → cr.kU < L_len ∧ 0 < cr.sU ∧ cr.sU < 1) ∧
        (cr.cO = c → cr.kO < L_len ∧ 0 < cr.sO ∧ cr.sO < 1)) →
      (∀ r : Fin crs.length,
        let cr := crs[r.val]'r.isLt
        ¬ (cr.cU = c ∧ cr.cO = c ∧ (cr.kU : ℝ) + cr.sU = (cr.kO : ℝ) + cr.sO)) →
      (∀ r₁ r₂ : Fin crs.length, ∀ t : ℝ,
        let cr₁ := crs[r₁.val]'r₁.isLt
        let cr₂ := crs[r₂.val]'r₂.isLt
        ((cr₁.cU = c ∧ t = (cr₁.kU : ℝ) + cr₁.sU) ∨ (cr₁.cO = c ∧ t = (cr₁.kO : ℝ) + cr₁.sO)) →
        ((cr₂.cU = c ∧ t = (cr₂.kU : ℝ) + cr₂.sU) ∨ (cr₂.cO = c ∧ t = (cr₂.kO : ℝ) + cr₂.sO)) →
        r₁ = r₂) →
      let evs := compCrossingEvents crs c
      (∀ r : Fin crs.length,
        let cr := crs[r.val]'r.isLt
        (cr.cU = c → ((cr.kU : ℝ) + cr.sU) ∈ evs.map Prod.fst) ∧
        (cr.cO = c → ((cr.kO : ℝ) + cr.sO) ∈ evs.map Prod.fst)) ∧
      (∀ idx : Fin evs.length,
        let ev := evs[idx.val]'idx.isLt
        (∃ r : Fin crs.length,
          let cr := crs[r.val]'r.isLt
          ev.2.1 = r.val ∧
          ((ev.2.2.1 = 0 ∧ ev.2.2.2 = 2 ∧ cr.cU = c ∧ ev.1 = (cr.kU : ℝ) + cr.sU) ∨
           (cr.cO = c ∧ ev.1 = (cr.kO : ℝ) + cr.sO ∧
            ev.2.2.1 = (if cr.isPos then 3 else 1) ∧
            ev.2.2.2 = (if cr.isPos then 1 else 3)))) ∧
        (let a := ev.1
         let b := if h : idx.val + 1 < evs.length then (evs[idx.val + 1]'h).1
                  else (evs[0]'(Nat.zero_lt_of_lt idx.isLt)).1 + (L_len : ℝ)
         let evNext := evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
         0 < a ∧ b < 2 * (L_len : ℝ) ∧ a < b ∧
         (∀ m : ℤ, a ≠ (m : ℝ)) ∧
         (∀ m : ℤ, b ≠ (m : ℝ)) ∧
         (b = evNext.1 ∨ b = evNext.1 + (L_len : ℝ)) ∧
         (Int.floor b % (L_len : ℤ)).toNat = (Int.floor evNext.1 % (L_len : ℤ)).toNat ∧
         (∀ t ∈ Set.Ioo a b, t ∉ evs.map Prod.fst ∧ t - (L_len : ℝ) ∉ evs.map Prod.fst))) := by
    intro c L_len hL_len hBounds hSelfNe hPairNe
    dsimp only
    let perCr : ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun r =>
      match crs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else [])
    let rawEvs := (List.range crs.length).flatMap perCr
    let evs := compCrossingEvents crs c
    have hPerm : evs.Perm rawEvs := List.mergeSort_perm rawEvs polyEventLe

    have hEvMem : ∀ r : Fin crs.length,
        let cr := crs[r.val]'r.isLt
        (cr.cU = c → ((cr.kU : ℝ) + cr.sU) ∈ evs.map Prod.fst) ∧
        (cr.cO = c → ((cr.kO : ℝ) + cr.sO) ∈ evs.map Prod.fst) := by
      intro r
      dsimp only
      let cr := crs[r.val]'r.isLt
      constructor
      · intro hcU
        have h_in_per : ((cr.kU : ℝ) + cr.sU, r.val, 0, 2) ∈ perCr r.val := by
          dsimp only [perCr]
          rw [List.getElem?_eq_getElem r.isLt]
          simp [cr, hcU]
        have h_in_raw : ((cr.kU : ℝ) + cr.sU, r.val, 0, 2) ∈ rawEvs :=
          List.mem_flatMap.mpr ⟨r.val, List.mem_range.mpr r.isLt, h_in_per⟩
        exact List.mem_map_of_mem (hPerm.mem_iff.mpr h_in_raw)
      · intro hcO
        let eO : ℝ × ℕ × ℕ × ℕ :=
          ((cr.kO : ℝ) + cr.sO, r.val, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)
        have h_in_per : eO ∈ perCr r.val := by
          dsimp only [perCr, eO]
          rw [List.getElem?_eq_getElem r.isLt]
          simp [cr, hcO]
        have h_in_raw : eO ∈ rawEvs :=
          List.mem_flatMap.mpr ⟨r.val, List.mem_range.mpr r.isLt, h_in_per⟩
        exact List.mem_map_of_mem (hPerm.mem_iff.mpr h_in_raw)

    have hEvProv : ∀ e ∈ evs,
        ∃ r : Fin crs.length,
          let cr := crs[r.val]'r.isLt
          e.2.1 = r.val ∧
          ((e.2.2.1 = 0 ∧ e.2.2.2 = 2 ∧ cr.cU = c ∧ e.1 = (cr.kU : ℝ) + cr.sU) ∨
           (cr.cO = c ∧ e.1 = (cr.kO : ℝ) + cr.sO ∧
            e.2.2.1 = (if cr.isPos then 3 else 1) ∧
            e.2.2.2 = (if cr.isPos then 1 else 3))) := by
      intro e he
      have he_raw : e ∈ rawEvs := hPerm.mem_iff.mp he
      obtain ⟨r_val, hr_mem, he_per⟩ := List.mem_flatMap.mp he_raw
      rw [List.mem_range] at hr_mem
      dsimp only [perCr] at he_per
      rw [List.getElem?_eq_getElem hr_mem] at he_per
      dsimp only at he_per
      refine ⟨⟨r_val, hr_mem⟩, ?_⟩
      dsimp only
      rw [List.mem_append] at he_per
      rcases he_per with hL | hR
      · by_cases hcU : (crs[r_val]'hr_mem).cU = c
        · simp only [hcU, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hL
          subst hL
          exact ⟨rfl, Or.inl ⟨rfl, rfl, hcU, rfl⟩⟩
        · simp [hcU] at hL
      · by_cases hcO : (crs[r_val]'hr_mem).cO = c
        · simp only [hcO, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hR
          subst hR
          exact ⟨rfl, Or.inr ⟨hcO, rfl, rfl, rfl⟩⟩
        · simp [hcO] at hR

    have hEvElemBounds : ∀ e ∈ evs,
        0 < e.1 ∧ e.1 < (L_len : ℝ) ∧ (∀ m : ℤ, e.1 ≠ (m : ℝ)) := by
      intro e he
      obtain ⟨r, _, hBranch⟩ := hEvProv e he
      have hks : ∃ (k : ℕ) (s : ℝ), k < L_len ∧ 0 < s ∧ s < 1 ∧ e.1 = (k : ℝ) + s := by
        rcases hBranch with ⟨_, _, hcU, he1⟩ | ⟨hcO, he1, _, _⟩
        · obtain ⟨hk, hs0, hs1⟩ := (hBounds r).1 hcU
          exact ⟨_, _, hk, hs0, hs1, he1⟩
        · obtain ⟨hk, hs0, hs1⟩ := (hBounds r).2 hcO
          exact ⟨_, _, hk, hs0, hs1, he1⟩
      rcases hks with ⟨k, s, hk, hs0, hs1, he1⟩
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : (k : ℝ) + 1 ≤ (L_len : ℝ) := by exact_mod_cast hk
      refine ⟨by linarith, by linarith, ?_⟩
      intro m hm
      have hfl1 : Int.floor e.1 = (k : ℤ) := by
        rw [he1, Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hfl2 : Int.floor e.1 = m := by
        rw [hm, Int.floor_intCast]
      have hmk : (m : ℝ) = (k : ℝ) := by
        have : m = (k : ℤ) := hfl2.symm.trans hfl1
        exact_mod_cast this
      linarith

    have hFstNodup : (evs.map Prod.fst).Nodup := by
      rw [(hPerm.map Prod.fst).nodup_iff]
      dsimp only [rawEvs]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, List.Nodup.pairwise_of_forall_ne List.nodup_range ?_⟩
      · intro r_val hr_mem
        rw [List.mem_range] at hr_mem
        dsimp only [perCr]
        rw [List.getElem?_eq_getElem hr_mem]
        dsimp only
        rw [List.map_append]
        let cr := crs[r_val]'hr_mem
        by_cases hcU : cr.cU = c <;> by_cases hcO : cr.cO = c
        · simp only [cr, hcU, hcO, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true]
          intro heq
          exact hSelfNe ⟨r_val, hr_mem⟩ ⟨hcU, hcO, heq⟩
        · simp [cr, hcU, hcO]
        · simp [cr, hcU, hcO]
        · simp [cr, hcU, hcO]
      · intro r₁ hr₁ r₂ hr₂ hne t ht₁ ht₂
        rw [List.mem_range] at hr₁ hr₂
        have h_branch : ∀ (rv : ℕ) (hrv : rv < crs.length),
            t ∈ (perCr rv).map Prod.fst →
            let cr := crs[rv]'hrv
            (cr.cU = c ∧ t = (cr.kU : ℝ) + cr.sU) ∨ (cr.cO = c ∧ t = (cr.kO : ℝ) + cr.sO) := by
          intro rv hrv ht_mem
          dsimp only [perCr] at ht_mem
          rw [List.getElem?_eq_getElem hrv] at ht_mem
          dsimp only at ht_mem
          rw [List.map_append, List.mem_append] at ht_mem
          rcases ht_mem with hL | hR
          · by_cases hcU : (crs[rv]'hrv).cU = c
            · simp only [hcU, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
                List.mem_singleton] at hL
              exact Or.inl ⟨hcU, hL⟩
            · simp [hcU] at hL
          · by_cases hcO : (crs[rv]'hrv).cO = c
            · simp only [hcO, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
                List.mem_singleton] at hR
              exact Or.inr ⟨hcO, hR⟩
            · simp [hcO] at hR
        have hfin_eq := hPairNe ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ t (h_branch r₁ hr₁ ht₁) (h_branch r₂ hr₂ ht₂)
        exact hne (congrArg Fin.val hfin_eq)

    have hPairwiseSort : evs.Pairwise (fun a b => polyEventLe a b = true) :=
      List.pairwise_mergeSort h_polyEventLe_trans h_polyEventLe_total rawEvs

    have hStrictMono : ∀ (i j : ℕ) (hi : i < evs.length) (hj : j < evs.length),
        i < j → (evs[i]'hi).1 < (evs[j]'hj).1 := by
      intro i j hi hj hij
      have hle_ev := (List.pairwise_iff_getElem.mp hPairwiseSort) i j hi hj hij
      rw [h_polyEventLe_iff] at hle_ev
      have hle_fst : (evs[i]'hi).1 ≤ (evs[j]'hj).1 := by
        rcases hle_ev with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      have hinj := List.nodup_iff_injective_getElem.mp hFstNodup
      have hne_fst : (evs[i]'hi).1 ≠ (evs[j]'hj).1 := by
        intro heq
        have hi_map : i < (evs.map Prod.fst).length := by simpa using hi
        have hj_map : j < (evs.map Prod.fst).length := by simpa using hj
        have h_get_eq : (evs.map Prod.fst)[i]'hi_map = (evs.map Prod.fst)[j]'hj_map := by
          simpa using heq
        have hfin := @hinj ⟨i, hi_map⟩ ⟨j, hj_map⟩ h_get_eq
        exact (ne_of_lt hij) (congrArg Fin.val hfin)
      exact lt_of_le_of_ne hle_fst hne_fst

    have hMonoLe : ∀ (i j : ℕ) (hi : i < evs.length) (hj : j < evs.length),
        i ≤ j → (evs[i]'hi).1 ≤ (evs[j]'hj).1 := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hStrictMono i j hi hj hlt)

    refine ⟨hEvMem, fun idx => ?_⟩
    have hevs_pos : 0 < evs.length := Nat.zero_lt_of_lt idx.isLt
    let ev := evs[idx.val]'idx.isLt
    have hev_mem : ev ∈ evs := List.getElem_mem idx.isLt
    obtain ⟨ha_pos, ha_lt_L, ha_int⟩ := hEvElemBounds ev hev_mem
    refine ⟨hEvProv ev hev_mem, ?_⟩
    let evNext := evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ hevs_pos)
    by_cases h_next : idx.val + 1 < evs.length
    · rw [dif_pos h_next]
      have h_mod : (idx.val + 1) % evs.length = idx.val + 1 := Nat.mod_eq_of_lt h_next
      have hevNext_eq : evNext = evs[idx.val + 1]'h_next :=
        h_getElem_congr evs _ _ _ _ h_mod
      have hnext_mem : evs[idx.val + 1]'h_next ∈ evs := List.getElem_mem h_next
      obtain ⟨_, hb_lt_L, hb_int⟩ := hEvElemBounds _ hnext_mem
      have hab : ev.1 < (evs[idx.val + 1]'h_next).1 :=
        hStrictMono idx.val (idx.val + 1) idx.isLt h_next (Nat.lt_succ_self _)
      have hL_pos_r : (0 : ℝ) < (L_len : ℝ) := by exact_mod_cast (show 0 < L_len by omega)
      refine ⟨ha_pos, by linarith, hab, ha_int, hb_int,
        Or.inl (congrArg Prod.fst hevNext_eq.symm),
        by exact congrArg (fun x => (Int.floor x.1 % (L_len : ℤ)).toNat) hevNext_eq.symm, ?_⟩
      intro t ht
      refine ⟨?_, ?_⟩
      · intro ht_mem
        rcases List.mem_map.mp ht_mem with ⟨e, he_mem, rfl⟩
        obtain ⟨u, hu_lt, rfl⟩ := List.mem_iff_getElem.mp he_mem
        by_cases hu_le : u ≤ idx.val
        · have hle := hMonoLe u idx.val hu_lt idx.isLt hu_le
          exact not_lt_of_ge hle ht.1
        · have hu_ge : idx.val + 1 ≤ u := by omega
          have hge := hMonoLe (idx.val + 1) u h_next hu_lt hu_ge
          exact not_lt_of_ge hge ht.2
      · intro ht_sub_mem
        rcases List.mem_map.mp ht_sub_mem with ⟨e, he_mem, he_eq⟩
        have he_pos := (hEvElemBounds e he_mem).1
        linarith [ht.2]
    · rw [dif_neg h_next]
      have hidx_evs : idx.val < evs.length := idx.isLt
      have h_end : idx.val + 1 = evs.length := by omega
      have h_mod : (idx.val + 1) % evs.length = 0 := by rw [h_end, Nat.mod_self]
      have hevNext_eq : evNext = evs[0]'hevs_pos :=
        h_getElem_congr evs _ _ _ _ h_mod
      have h0_mem : evs[0]'hevs_pos ∈ evs := List.getElem_mem hevs_pos
      obtain ⟨h0_pos, h0_lt_L, h0_int⟩ := hEvElemBounds _ h0_mem
      have hab : ev.1 < (evs[0]'hevs_pos).1 + (L_len : ℝ) := by linarith
      have hb_int : ∀ m : ℤ, (evs[0]'hevs_pos).1 + (L_len : ℝ) ≠ (m : ℝ) := by
        intro m hm
        apply h0_int (m - (L_len : ℤ))
        push_cast
        linarith
      have hb_floor :
          (Int.floor ((evs[0]'hevs_pos).1 + (L_len : ℝ)) % (L_len : ℤ)).toNat =
          (Int.floor evNext.1 % (L_len : ℤ)).toNat := by
        rw [hevNext_eq]
        have hcast : (L_len : ℝ) = ((L_len : ℤ) : ℝ) := by simp
        rw [hcast, Int.floor_add_intCast, Int.add_emod_right]
      refine ⟨ha_pos, by linarith, hab, ha_int, hb_int,
        Or.inr (congrArg (fun x => x.1 + (L_len : ℝ)) hevNext_eq.symm), hb_floor, ?_⟩
      intro t ht
      refine ⟨?_, ?_⟩
      · intro ht_mem
        rcases List.mem_map.mp ht_mem with ⟨e, he_mem, rfl⟩
        obtain ⟨u, hu_lt, rfl⟩ := List.mem_iff_getElem.mp he_mem
        have hu_evs : u < evs.length := hu_lt
        have hu_le : u ≤ idx.val := by omega
        have hle := hMonoLe u idx.val hu_lt idx.isLt hu_le
        exact not_lt_of_ge hle ht.1
      · intro ht_sub_mem
        rcases List.mem_map.mp ht_sub_mem with ⟨e, he_mem, he_eq⟩
        obtain ⟨u, hu_lt, rfl⟩ := List.mem_iff_getElem.mp he_mem
        have hge := hMonoLe 0 u hevs_pos hu_lt (Nat.zero_le u)
        linarith [ht.2]

  
  
  
  rcases hReg with ⟨⟨_hPolysLen, hSimple, hDisj⟩, _hNonVert, hVertAvoid, hTrans⟩

  have hPolyLen1 : ∀ i : Fin polys.length, 1 ≤ (polys[i.val]'i.isLt).length := by
    intro i
    have h3 := (hSimple (polys[i.val]'i.isLt) (List.getElem_mem i.isLt)).1
    omega

  
  have hPart1 : ∀ r : Fin crs.length,
      let cr := crs[r.val]'r.isLt
      ∃ (iU iO : Fin polys.length)
        (kU : Fin (polys[iU.val]'iU.isLt).length)
        (kO : Fin (polys[iO.val]'iO.isLt).length),
        iU.val = cr.cU ∧
        kU.val = cr.kU ∧
        iO.val = cr.cO ∧
        kO.val = cr.kO ∧
        (iU.val, kU.val) ≠ (iO.val, kO.val) ∧
        0 < cr.sU ∧ cr.sU < 1 ∧
        0 < cr.sO ∧ cr.sO < 1 ∧
        let PU := polys[iU.val]'iU.isLt
        let PO := polys[iO.val]'iO.isLt
        let aU := projXY (PU[kU.val]'kU.isLt)
        let bU := projXY (PU[(kU.val + 1) % PU.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt)))
        let aO := projXY (PO[kO.val]'kO.isLt)
        let bO := projXY (PO[(kO.val + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)))
        cr.du = bU - aU ∧
        cr.doVec = bO - aO ∧
        cr.pt = (1 - cr.sU) • aU + cr.sU • bU ∧
        cr.pt = (1 - cr.sO) • aO + cr.sO • bO ∧
        cr.doVec.1 * cr.du.2 - cr.doVec.2 * cr.du.1 ≠ 0 ∧
        (cr.isPos = true ↔ 0 < cr.doVec.1 * cr.du.2 - cr.doVec.2 * cr.du.1) ∧
        (∀ (j : Fin polys.length),
          ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
            projXY (plCurve (polys[j.val]'j.isLt) s) = cr.pt →
            (j = iU ∧ s = (kU.val : ℝ) + cr.sU) ∨ (j = iO ∧ s = (kO.val : ℝ) + cr.sO)) := by
    intro r
    dsimp only
    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, hne_edge, hsU0, hsU1, hsO0, hsO1,
      hdu, hdo, hptU, hptO, hzUO, hdetOU, hisPos⟩ := h_cr_sound r
    let cr := crs[r.val]'r.isLt
    let PU := polys[iU.val]'iU.isLt
    let PO := polys[iO.val]'iO.isLt
    have hsegU := h_pl_seg PU (hPolyLen1 iU) kU cr.sU (le_of_lt hsU0) (le_of_lt hsU1)
    have hsegO := h_pl_seg PO (hPolyLen1 iO) kO cr.sO (le_of_lt hsO0) (le_of_lt hsO1)
    have hxyU : projXY (plCurve PU ((kU.val : ℝ) + cr.sU)) = cr.pt :=
      hsegU.2.1.trans hptU.symm
    have hxyO : projXY (plCurve PO ((kO.val : ℝ) + cr.sO)) = cr.pt :=
      hsegO.2.1.trans hptO.symm
    have hne_param : (iU.val, (kU.val : ℝ) + cr.sU) ≠ (iO.val, (kO.val : ℝ) + cr.sO) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨hi_val, hs_eq⟩
      have hi_eq : iU = iO := Fin.ext hi_val
      subst hi_eq
      have hz_eq : projZ (plCurve PU ((kU.val : ℝ) + cr.sU)) =
          projZ (plCurve PU ((kO.val : ℝ) + cr.sO)) := by rw [hs_eq]
      rw [hsegU.2.2, hsegO.2.2] at hz_eq
      exact (ne_of_lt hzUO) hz_eq
    have hsU_Ioo : (kU.val : ℝ) + cr.sU ∈ Set.Ioo (kU.val : ℝ) ((kU.val : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    have hsO_Ioo : (kO.val : ℝ) + cr.sO ∈ Set.Ioo (kO.val : ℝ) ((kO.val : ℝ) + 1) :=
      ⟨by linarith, by linarith⟩
    have hUniq := (hTrans iU iO kU kO _ hsU_Ioo _ hsO_Ioo hne_param (hxyU.trans hxyO.symm)).2
    refine ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, hne_edge, hsU0, hsU1, hsO0, hsO1,
      hdu, hdo, hptU, hptO, hdetOU, hisPos, ?_⟩
    intro j s hs hxy_j
    exact hUniq j s hs (hxy_j.trans hxyU.symm)

  refine ⟨hPart1, ?_⟩

  
  intro c idx
  let P := polys[c.val]'c.isLt
  have hP1 : 1 ≤ P.length := hPolyLen1 c

  
  have hBounds_c : ∀ r : Fin crs.length,
      let cr := crs[r.val]'r.isLt
      (cr.cU = c.val → cr.kU < P.length ∧ 0 < cr.sU ∧ cr.sU < 1) ∧
      (cr.cO = c.val → cr.kO < P.length ∧ 0 < cr.sO ∧ cr.sO < 1) := by
    intro r
    dsimp only
    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, _, hsU0, hsU1, hsO0, hsO1, _⟩ := h_cr_sound r
    constructor
    · intro hcU
      have hiU_eq : iU = c := Fin.ext (hiU.trans hcU)
      subst hiU_eq
      exact ⟨hkU ▸ kU.isLt, hsU0, hsU1⟩
    · intro hcO
      have hiO_eq : iO = c := Fin.ext (hiO.trans hcO)
      subst hiO_eq
      exact ⟨hkO ▸ kO.isLt, hsO0, hsO1⟩

  have hSelfNe_c : ∀ r : Fin crs.length,
      let cr := crs[r.val]'r.isLt
      ¬ (cr.cU = c.val ∧ cr.cO = c.val ∧ (cr.kU : ℝ) + cr.sU = (cr.kO : ℝ) + cr.sO) := by
    dsimp only
    intro r ⟨hcU, hcO, hs_eq⟩
    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, _, hsU0, hsU1, hsO0, hsO1,
      _, _, _, _, hzUO, _, _⟩ := h_cr_sound r
    have hiU_eq : iU = c := Fin.ext (hiU.trans hcU)
    have hiO_eq : iO = c := Fin.ext (hiO.trans hcO)
    subst hiU_eq hiO_eq
    have hsegU := (h_pl_seg P hP1 kU _ (le_of_lt hsU0) (le_of_lt hsU1)).2.2
    have hsegO := (h_pl_seg P hP1 kO _ (le_of_lt hsO0) (le_of_lt hsO1)).2.2
    have hs_eq' : (kU.val : ℝ) + (crs[r.val]'r.isLt).sU = (kO.val : ℝ) + (crs[r.val]'r.isLt).sO := by
      rw [hkU, hkO]; exact hs_eq
    have hz_eq : projZ (plCurve P ((kU.val : ℝ) + (crs[r.val]'r.isLt).sU)) =
        projZ (plCurve P ((kO.val : ℝ) + (crs[r.val]'r.isLt).sO)) := by rw [hs_eq']
    rw [hsegU, hsegO] at hz_eq
    exact (ne_of_lt hzUO) hz_eq

  have hPairNe_c : ∀ r₁ r₂ : Fin crs.length, ∀ t : ℝ,
      let cr₁ := crs[r₁.val]'r₁.isLt
      let cr₂ := crs[r₂.val]'r₂.isLt
      ((cr₁.cU = c.val ∧ t = (cr₁.kU : ℝ) + cr₁.sU) ∨ (cr₁.cO = c.val ∧ t = (cr₁.kO : ℝ) + cr₁.sO)) →
      ((cr₂.cU = c.val ∧ t = (cr₂.kU : ℝ) + cr₂.sU) ∨ (cr₂.cO = c.val ∧ t = (cr₂.kO : ℝ) + cr₂.sO)) →
      r₁ = r₂ := by
    dsimp only
    intro r₁ r₂ t h₁ h₂
    have h_pt_of_branch : ∀ (r : Fin crs.length),
        let cr := crs[r.val]'r.isLt
        ((cr.cU = c.val ∧ t = (cr.kU : ℝ) + cr.sU) ∨ (cr.cO = c.val ∧ t = (cr.kO : ℝ) + cr.sO)) →
        projXY (plCurve P t) = cr.pt := by
      dsimp only
      intro r hbr
      obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, _, hsU0, hsU1, hsO0, hsO1,
        _, _, hptU, hptO, _, _, _⟩ := h_cr_sound r
      rcases hbr with ⟨hcU, rfl⟩ | ⟨hcO, rfl⟩
      · have hiU_eq : iU = c := Fin.ext (hiU.trans hcU)
        subst hiU_eq
        rw [← hkU]
        exact ((h_pl_seg P hP1 kU _ (le_of_lt hsU0) (le_of_lt hsU1)).2.1).trans hptU.symm
      · have hiO_eq : iO = c := Fin.ext (hiO.trans hcO)
        subst hiO_eq
        rw [← hkO]
        exact ((h_pl_seg P hP1 kO _ (le_of_lt hsO0) (le_of_lt hsO1)).2.1).trans hptO.symm
    have hpt12 : (crs[r₂.val]'r₂.isLt).pt = (crs[r₁.val]'r₁.isLt).pt :=
      (h_pt_of_branch r₂ h₂).symm.trans (h_pt_of_branch r₁ h₁)
    obtain ⟨iU₁, iO₁, kU₁, kO₁, hiU₁, hkU₁, hiO₁, hkO₁, _, hsU0₁, hsU1₁, hsO0₁, hsO1₁,
      _, _, _, _, hzUO₁, _, _⟩ := h_cr_sound r₁
    obtain ⟨iU₂, iO₂, kU₂, kO₂, hiU₂, hkU₂, hiO₂, hkO₂, _, hsU0₂, hsU1₂, hsO0₂, hsO1₂,
      _, _, hptU₂, hptO₂, hzUO₂, _, _⟩ := h_cr_sound r₂
    obtain ⟨iU₁', iO₁', kU₁', kO₁', hiU₁', hkU₁', hiO₁', hkO₁', _, _, _, _, _,
      _, _, _, _, _, _, hUniq₁⟩ := hPart1 r₁
    have hiU₁_eq : iU₁' = iU₁ := Fin.ext (hiU₁'.trans hiU₁.symm)
    have hiO₁_eq : iO₁' = iO₁ := Fin.ext (hiO₁'.trans hiO₁.symm)
    subst iU₁' iO₁'
    have hkU₁_eq : kU₁' = kU₁ := Fin.ext (hkU₁'.trans hkU₁.symm)
    have hkO₁_eq : kO₁' = kO₁ := Fin.ext (hkO₁'.trans hkO₁.symm)
    subst kU₁' kO₁'
    let cr₁ := crs[r₁.val]'r₁.isLt
    let cr₂ := crs[r₂.val]'r₂.isLt
    let tU₁ := (kU₁.val : ℝ) + cr₁.sU
    let tO₁ := (kO₁.val : ℝ) + cr₁.sO
    let tU₂ := (kU₂.val : ℝ) + cr₂.sU
    let tO₂ := (kO₂.val : ℝ) + cr₂.sO
    have hsegU₁ := h_pl_seg (polys[iU₁.val]'iU₁.isLt) (hPolyLen1 iU₁) kU₁ cr₁.sU (le_of_lt hsU0₁) (le_of_lt hsU1₁)
    have hsegO₁ := h_pl_seg (polys[iO₁.val]'iO₁.isLt) (hPolyLen1 iO₁) kO₁ cr₁.sO (le_of_lt hsO0₁) (le_of_lt hsO1₁)
    have hsegU₂ := h_pl_seg (polys[iU₂.val]'iU₂.isLt) (hPolyLen1 iU₂) kU₂ cr₂.sU (le_of_lt hsU0₂) (le_of_lt hsU1₂)
    have hsegO₂ := h_pl_seg (polys[iO₂.val]'iO₂.isLt) (hPolyLen1 iO₂) kO₂ cr₂.sO (le_of_lt hsO0₂) (le_of_lt hsO1₂)
    have hz₁_lt : projZ (plCurve (polys[iU₁.val]'iU₁.isLt) tU₁) <
        projZ (plCurve (polys[iO₁.val]'iO₁.isLt) tO₁) := by
      rw [hsegU₁.2.2, hsegO₁.2.2]; exact hzUO₁
    have hz₂_lt : projZ (plCurve (polys[iU₂.val]'iU₂.isLt) tU₂) <
        projZ (plCurve (polys[iO₂.val]'iO₂.isLt) tO₂) := by
      rw [hsegU₂.2.2, hsegO₂.2.2]; exact hzUO₂
    have htU₂_Ico : tU₂ ∈ Set.Ico (0 : ℝ) ((polys[iU₂.val]'iU₂.isLt).length : ℝ) := by
      refine ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ (kU₂.val : ℝ) := Nat.cast_nonneg _
        dsimp [tU₂]; linarith
      · have : (kU₂.val : ℝ) + 1 ≤ ((polys[iU₂.val]'iU₂.isLt).length : ℝ) := by exact_mod_cast kU₂.isLt
        dsimp [tU₂]; linarith
    have htO₂_Ico : tO₂ ∈ Set.Ico (0 : ℝ) ((polys[iO₂.val]'iO₂.isLt).length : ℝ) := by
      refine ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ (kO₂.val : ℝ) := Nat.cast_nonneg _
        dsimp [tO₂]; linarith
      · have : (kO₂.val : ℝ) + 1 ≤ ((polys[iO₂.val]'iO₂.isLt).length : ℝ) := by exact_mod_cast kO₂.isLt
        dsimp [tO₂]; linarith
    have hU₂_mem := hUniq₁ iU₂ tU₂ htU₂_Ico (hsegU₂.2.1.trans (hptU₂.symm.trans hpt12))
    have hO₂_mem := hUniq₁ iO₂ tO₂ htO₂_Ico (hsegO₂.2.1.trans (hptO₂.symm.trans hpt12))
    have h_match : (iU₂ = iU₁ ∧ tU₂ = tU₁) ∧ (iO₂ = iO₁ ∧ tO₂ = tO₁) := by
      rcases hU₂_mem with ⟨hU_i, hU_t⟩ | ⟨hU_i, hU_t⟩ <;>
      rcases hO₂_mem with ⟨hO_i, hO_t⟩ | ⟨hO_i, hO_t⟩
      · subst hU_i hO_i
        rw [hU_t, hO_t] at hz₂_lt
        exact False.elim (lt_irrefl _ hz₂_lt)
      · exact ⟨⟨hU_i, hU_t⟩, ⟨hO_i, hO_t⟩⟩
      · subst hU_i hO_i
        rw [hU_t, hO_t] at hz₂_lt
        exact False.elim (lt_asymm hz₁_lt hz₂_lt)
      · subst hU_i hO_i
        rw [hU_t, hO_t] at hz₂_lt
        exact False.elim (lt_irrefl _ hz₂_lt)
    rcases h_match with ⟨⟨hiU_eq, htU_eq⟩, ⟨hiO_eq, htO_eq⟩⟩
    have hkU_eq : kU₂.val = kU₁.val := by
      have hfl₁ : Int.floor tU₁ = (kU₁.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by dsimp [tU₁]; push_cast; linarith, by dsimp [tU₁]; push_cast; linarith⟩
      have hfl₂ : Int.floor tU₂ = (kU₂.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by dsimp [tU₂]; push_cast; linarith, by dsimp [tU₂]; push_cast; linarith⟩
      have : (kU₂.val : ℤ) = (kU₁.val : ℤ) := hfl₂.symm.trans ((congrArg Int.floor htU_eq).trans hfl₁)
      exact_mod_cast this
    have hkO_eq : kO₂.val = kO₁.val := by
      have hfl₁ : Int.floor tO₁ = (kO₁.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by dsimp [tO₁]; push_cast; linarith, by dsimp [tO₁]; push_cast; linarith⟩
      have hfl₂ : Int.floor tO₂ = (kO₂.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by dsimp [tO₂]; push_cast; linarith, by dsimp [tO₂]; push_cast; linarith⟩
      have : (kO₂.val : ℤ) = (kO₁.val : ℤ) := hfl₂.symm.trans ((congrArg Int.floor htO_eq).trans hfl₁)
      exact_mod_cast this
    have hkey_eq : crKey cr₁ = crKey cr₂ := by
      dsimp only [crKey, cr₁, cr₂]
      rw [← hiU₁, ← hkU₁, ← hiO₁, ← hkO₁, ← hiU₂, ← hkU₂, ← hiO₂, ← hkO₂]
      exact Prod.ext (congrArg Fin.val hiU_eq.symm)
        (Prod.ext hkU_eq.symm (Prod.ext (congrArg Fin.val hiO_eq.symm) hkO_eq.symm))
    have hinj := List.nodup_iff_injective_getElem.mp h_key_nodup
    have hr₁_map : r₁.val < (crs.map crKey).length := by simp
    have hr₂_map : r₂.val < (crs.map crKey).length := by simp
    have h_get_eq : (crs.map crKey)[r₁.val]'hr₁_map = (crs.map crKey)[r₂.val]'hr₂_map := by
      simpa using hkey_eq
    have hfin_map : (⟨r₁.val, hr₁_map⟩ : Fin (crs.map crKey).length) = ⟨r₂.val, hr₂_map⟩ :=
      @hinj ⟨r₁.val, hr₁_map⟩ ⟨r₂.val, hr₂_map⟩ h_get_eq
    have hval_eq : r₁.val = r₂.val := congrArg (@Fin.val (crs.map crKey).length) hfin_map
    exact Fin.ext hval_eq

  obtain ⟨hEvMem_c, hEvIdx_c⟩ :=
    h_events_spec c.val P.length hP1 hBounds_c hSelfNe_c hPairNe_c
  obtain ⟨⟨r_ev, hr_ev_val, hEvBranch⟩,
    ha_pos, hb_lt_2L, hab, ha_int, hb_int, hb_or, hb_floor, h_gap⟩ := hEvIdx_c idx

  refine ⟨?_, ?_⟩
  · 
    refine ⟨r_ev, hr_ev_val, ?_⟩
    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, _, hsU0, hsU1, hsO0, hsO1,
      hdu, hdo, hptU, hptO, _, _, _⟩ := h_cr_sound r_ev
    rcases hEvBranch with ⟨hj1, hj2, hcU, hev1⟩ | ⟨hcO, hev1, hj1, hj2⟩
    · left
      have hiU_eq : iU = c := Fin.ext (hiU.trans hcU)
      subst hiU_eq
      obtain ⟨hfl_mod, hplus, hminus⟩ := h_pl_shift P hP1 kU (crs[r_ev.val]'r_ev.isLt).sU hsU0 hsU1
      refine ⟨hj1, hj2, hcU, hev1, ?_, ?_, ?_⟩
      · rw [hev1, ← hkU]; exact hfl_mod
      · intro τ hτ0 hτ1
        rw [hev1, ← hkU, hplus τ hτ0 hτ1, ← hptU, ← hdu]
      · intro τ hτ0 hτ1
        rw [hev1, ← hkU, hminus τ hτ0 hτ1, ← hptU, ← hdu]
    · right
      have hiO_eq : iO = c := Fin.ext (hiO.trans hcO)
      subst hiO_eq
      obtain ⟨hfl_mod, hplus, hminus⟩ := h_pl_shift P hP1 kO (crs[r_ev.val]'r_ev.isLt).sO hsO0 hsO1
      refine ⟨hcO, hev1, ?_, hj1, hj2, ?_, ?_⟩
      · rw [hev1, ← hkO]; exact hfl_mod
      · intro τ hτ0 hτ1
        rw [hev1, ← hkO, hplus τ hτ0 hτ1, ← hptO, ← hdo]
      · intro τ hτ0 hτ1
        rw [hev1, ← hkO, hminus τ hτ0 hτ1, ← hptO, ← hdo]

  · 
    refine ⟨hab, ha_int, hb_int, ?_, hb_floor, ?_⟩
    · intro τ
      rcases hb_or with hb_eq | hb_eq
      · rw [hb_eq]
      · rw [hb_eq]
        have h_shift :
            ((compCrossingEvents crs c.val)[(idx.val + 1) % (compCrossingEvents crs c.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).1 + (P.length : ℝ) - τ =
            (((compCrossingEvents crs c.val)[(idx.val + 1) % (compCrossingEvents crs c.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).1 - τ) + ((1 : ℤ) : ℝ) * (P.length : ℝ) := by
          push_cast; ring
        rw [h_shift]
        exact h_pl_period P hP1 _ 1
    · intro t ht ht_int
      have ht0 : 0 < t := lt_trans ha_pos ht.1
      have ht2L : t < 2 * (P.length : ℝ) := lt_trans ht.2 hb_lt_2L
      obtain ⟨hk_lt, hα0, hα1, _, ht_mod_or⟩ := h_pl_canon P hP1 t ht0 ht2L ht_int
      let k : Fin P.length := ⟨(Int.floor t % (P.length : ℤ)).toNat, hk_lt⟩
      let α : ℝ := t - (Int.floor t : ℝ)
      let t_mod : ℝ := (k.val : ℝ) + α
      have ht_mod_not_mem : t_mod ∉ (compCrossingEvents crs c.val).map Prod.fst := by
        obtain ⟨h_not1, h_not2⟩ := h_gap t ht
        rcases ht_mod_or with h_eq | h_eq
        · change (k.val : ℝ) + α = t at h_eq
          rw [show t_mod = t from h_eq]; exact h_not1
        · change (k.val : ℝ) + α = t - (P.length : ℝ) at h_eq
          rw [show t_mod = t - (P.length : ℝ) from h_eq]; exact h_not2
      refine ⟨k, rfl, ⟨hα0, hα1⟩, ?_⟩
      dsimp only
      intro j s hs hxy_s
      by_contra hne_jc
      let Q := polys[j.val]'j.isLt
      have hQ1 : 1 ≤ Q.length := hPolyLen1 j
      have hsegP := h_pl_seg P hP1 k α (le_of_lt hα0) (le_of_lt hα1)
      have ht_mod_Ioo : t_mod ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) :=
        ⟨by dsimp [t_mod]; linarith, by dsimp [t_mod]; linarith⟩
      have ht_mod_Ico : t_mod ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := by
        refine ⟨?_, ?_⟩
        · have : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
          dsimp [t_mod]; linarith
        · have : (k.val : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k.isLt
          dsimp [t_mod]; linarith
      
      let ms := Int.floor s
      have hms0 : 0 ≤ ms := by
        by_contra hneg
        have hm1 : ms + 1 ≤ 0 := by omega
        have hm1_r : (ms : ℝ) + 1 ≤ 0 := by exact_mod_cast hm1
        linarith [hs.1, Int.lt_floor_add_one s]
      have hms_lt : ms < (Q.length : ℤ) := by
        by_contra hge
        push_neg at hge
        have hge_r : (Q.length : ℝ) ≤ (ms : ℝ) := by exact_mod_cast hge
        linarith [hs.2, Int.floor_le s]
      let ks_nat := ms.toNat
      have hks_cast : (ks_nat : ℤ) = ms := Int.toNat_of_nonneg hms0
      have hks_lt : ks_nat < Q.length := by
        have : (ks_nat : ℤ) < (Q.length : ℤ) := by rw [hks_cast]; exact hms_lt
        exact_mod_cast this
      let ks : Fin Q.length := ⟨ks_nat, hks_lt⟩
      have hks_real : (ks.val : ℝ) = (ms : ℝ) := by
        have : (ks.val : ℤ) = ms := hks_cast
        exact_mod_cast this
      let αs : ℝ := s - (ks.val : ℝ)
      have hs_decomp : s = (ks.val : ℝ) + αs := by dsimp [αs]; ring
      have hαs0 : 0 ≤ αs := by
        dsimp [αs]; rw [hks_real]; linarith [Int.floor_le s]
      have hαs1 : αs < 1 := by
        dsimp [αs]; rw [hks_real]; linarith [Int.lt_floor_add_one s]
      have hsegQ := h_pl_seg Q hQ1 ks αs hαs0 (le_of_lt hαs1)
      
      have hαs_pos : 0 < αs := by
        rcases eq_or_lt_of_le hαs0 with h0 | hpos
        · exfalso
          have hs_eq_ks : s = (ks.val : ℝ) := by linarith [hs_decomp, h0]
          have hpl_Q_vert : plCurve Q s = Q[ks.val]'ks.isLt := by
            rw [hs_decomp, hsegQ.1, ← h0]
            simp
          have hxy_vert : projXY (Q[ks.val]'ks.isLt) = projXY (plCurve P t_mod) := by
            rw [← hpl_Q_vert, hxy_s, hsegP.2.1]
          obtain ⟨hjc, ht_mod_int⟩ := hVertAvoid j ks c t_mod ht_mod_Ico hxy_vert
          have hfl1 : Int.floor t_mod = (k.val : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by dsimp [t_mod]; push_cast; linarith, by dsimp [t_mod]; push_cast; linarith⟩
          have hfl2 : Int.floor t_mod = (ks.val : ℤ) := by
            rw [ht_mod_int, Int.floor_natCast]
          have h_k_ks : (k.val : ℝ) = (ks.val : ℝ) := by
            have : (k.val : ℤ) = (ks.val : ℤ) := hfl1.symm.trans hfl2
            exact_mod_cast this
          dsimp [t_mod] at ht_mod_int
          linarith
        · exact hpos
      have hs_Ioo : s ∈ Set.Ioo (ks.val : ℝ) ((ks.val : ℝ) + 1) :=
        ⟨by linarith [hs_decomp], by linarith [hs_decomp]⟩
      have hpair_ne : (c.val, t_mod) ≠ (j.val, s) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hcj_val, hts⟩
        exact hne_jc ⟨Fin.ext hcj_val.symm, hts.symm⟩
      have hxy_eq_PQ : projXY (plCurve P t_mod) = projXY (plCurve Q s) :=
        hsegP.2.1.trans hxy_s.symm
      have hdet_cj := (hTrans c j k ks t_mod ht_mod_Ioo s hs_Ioo hpair_ne hxy_eq_PQ).1
      
      have h3D_ne : plCurve P t_mod ≠ plCurve Q s := by
        intro h3D_eq
        by_cases hjc : j = c
        · have hQP : polys[j.val]'j.isLt = P := by
            dsimp only [P]; congr 1; exact congrArg Fin.val hjc
          have hs_P : s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := by rwa [← hQP]
          have h3D_eq_P : plCurve P t_mod = plCurve P s := by
            dsimp only [Q] at h3D_eq; rwa [hQP] at h3D_eq
          have hinj_P := (hSimple P (List.getElem_mem c.isLt)).2
          have hts := hinj_P t_mod ht_mod_Ico s hs_P h3D_eq_P
          exact hne_jc ⟨hjc, hts.symm⟩
        · have hmemP : plCurve P t_mod ∈ plPolyImage P := ⟨t_mod, ht_mod_Ico, rfl⟩
          have hmemQ : plCurve Q s ∈ plPolyImage Q := ⟨s, hs, rfl⟩
          rw [h3D_eq] at hmemP
          exact Set.disjoint_left.mp (hDisj c j (Ne.symm hjc)) hmemP hmemQ
      have hz_ne : projZ (plCurve P t_mod) ≠ projZ (plCurve Q s) := by
        intro hz_eq
        apply h3D_ne
        ext i
        fin_cases i
        · exact congrArg Prod.fst hxy_eq_PQ
        · exact congrArg Prod.snd hxy_eq_PQ
        · exact hz_eq
      have h2D_seg_eq :
          (1 - α) • projXY (P[k.val]'k.isLt) +
            α • projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
          (1 - αs) • projXY (Q[ks.val]'ks.isLt) +
            αs • projXY (Q[(ks.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ks.isLt))) :=
        hsegP.2.1.symm.trans
          (hxy_eq_PQ.trans ((congrArg (fun u => projXY (plCurve Q u)) hs_decomp).trans hsegQ.2.1))
      
      rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
      · rw [hsegP.2.2, hs_decomp, hsegQ.2.2] at hz_lt
        obtain ⟨r_hit, hcU_hit, hkU_hit, hsU_hit, _, _, _⟩ :=
          h_cr_comp c j k ks α αs hα0 hα1 hαs_pos hαs1 hdet_cj h2D_seg_eq hz_lt
        have h_in_evs := (hEvMem_c r_hit).1 hcU_hit
        rw [hkU_hit, hsU_hit] at h_in_evs
        exact ht_mod_not_mem h_in_evs
      · rw [hsegP.2.2, hs_decomp, hsegQ.2.2] at hz_gt
        have hdet_jc :
            (projXY (Q[(ks.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ks.isLt))) -
               projXY (Q[ks.val]'ks.isLt)).1 *
            (projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
               projXY (P[k.val]'k.isLt)).2 -
            (projXY (Q[(ks.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ks.isLt))) -
               projXY (Q[ks.val]'ks.isLt)).2 *
            (projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
               projXY (P[k.val]'k.isLt)).1 ≠ 0 := by
          intro h0
          apply hdet_cj
          linarith
        obtain ⟨r_hit, _, _, _, hcO_hit, hkO_hit, hsO_hit⟩ :=
          h_cr_comp j c ks k αs α hαs_pos hαs1 hα0 hα1 hdet_jc h2D_seg_eq.symm hz_gt
        have h_in_evs := (hEvMem_c r_hit).2 hcO_hit
        rw [hkO_hit, hsO_hit] at h_in_evs
        exact ht_mod_not_mem h_in_evs


theorem crossing_quadrants_cb1_and_port_germs : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      (∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t)) →
        rayColor polys (γ 0) = rayColor polys (γ 1)) →
      (∀ (i : Fin polys.length) (k : Fin (polys[i.val]'i.isLt).length) (α : ℝ),
        IsIsolatedEdgeInteriorPt2D polys i k α →
        let P := polys[i.val]'i.isLt
        let qa := projXY (P[k.val]'k.isLt)
        let qb := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let pStar := (1 - α) • qa + α • qb
        let d := qb - qa
        ∀ v₁ v₂ : ℝ × ℝ,
          0 < d.1 * v₁.2 - d.2 * v₁.1 →
          d.1 * v₂.2 - d.2 * v₂.1 < 0 →
          rayGermColor polys pStar v₁ = !rayGermColor polys pStar v₂) →
      ∀ (iU iO : Fin polys.length)
        (kU : Fin (polys[iU.val]'iU.isLt).length)
        (kO : Fin (polys[iO.val]'iO.isLt).length)
        (sU sO : ℝ) (isPos : Bool),
        (iU.val, kU.val) ≠ (iO.val, kO.val) →
        0 < sU → sU < 1 → 0 < sO → sO < 1 →
        let PU := polys[iU.val]'iU.isLt
        let PO := polys[iO.val]'iO.isLt
        let aU := projXY (PU[kU.val]'kU.isLt)
        let bU := projXY (PU[(kU.val + 1) % PU.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt)))
        let aO := projXY (PO[kO.val]'kO.isLt)
        let bO := projXY (PO[(kO.val + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)))
        let du := bU - aU
        let doVec := bO - aO
        let pt := (1 - sU) • aU + sU • bU
        pt = (1 - sO) • aO + sO • bO →
        doVec.1 * du.2 - doVec.2 * du.1 ≠ 0 →
        (isPos = true ↔ 0 < doVec.1 * du.2 - doVec.2 * du.1) →
        (∀ (j : Fin polys.length),
          ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
            projXY (plCurve (polys[j.val]'j.isLt) s) = pt →
            (j = iU ∧ s = (kU.val : ℝ) + sU) ∨ (j = iO ∧ s = (kO.val : ℝ) + sO)) →
        let r0 := (-du.1, -du.2)
        let r2 := du
        let r1 := if isPos then doVec else (-doVec.1, -doVec.2)
        let r3 := if isPos then (-doVec.1, -doVec.2) else doVec
        let rays := [r0, r1, r2, r3]
        let col := fun j : ℕ =>
          let u := rays.getD j (0, 0)
          let v := rays.getD ((j + 1) % 4) (0, 0)
          rayGermColor polys pt (u.1 + v.1, u.2 + v.2)
        (∀ j < 4, col ((j + 1) % 4) = !col j) ∧
        (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
          rayGermColor polys (pt + τ • du) (du.2, -du.1) = col 1) ∧
        (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
          rayGermColor polys (pt + τ • doVec) (doVec.2, -doVec.1) =
            col (((if isPos then 1 else 3) + 3) % 4)) ∧
        (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
          rayGermColor polys (pt - τ • du) (du.2, -du.1) = col 0) ∧
        (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
          rayGermColor polys (pt - τ • doVec) (doVec.2, -doVec.1) =
            col (if isPos then 3 else 1)) :=
by
  intro polys hReg hPath hFlip iU iO kU kO sU sO isPos hne hsU0 hsU1 hsO0 hsO1
    PU PO aU bU aO bO du doVec pt hpt hdet hpos huniq r0 r2 r1 r3 rays col

  
  have h_projXY_lin : ∀ (α β : ℝ) (x y : R3),
      projXY (α • x + β • y) = α • projXY x + β • projXY y := by
    intro α β x y
    ext <;> simp [projXY]

  have h_len_ne_zero : ∀ j : Fin polys.length, (polys[j.val]'j.isLt).length ≠ 0 := by
    intro j
    have hmem : polys[j.val]'j.isLt ∈ polys := List.getElem_mem j.isLt
    have h3 : 3 ≤ (polys[j.val]'j.isLt).length := (hReg.1.2.1 _ hmem).1
    omega

  have h_plCurve_unit : ∀ (Q : List R3) (hQ : Q.length ≠ 0) (m : Fin Q.length) (β : ℝ),
      β ∈ Set.Ico (0 : ℝ) 1 →
      (m.val : ℝ) + β ∈ Set.Ico (0 : ℝ) (Q.length : ℝ) ∧
      projXY (plCurve Q ((m.val : ℝ) + β)) =
        (1 - β) • projXY (Q[m.val]'m.isLt) +
        β • projXY (Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ))) := by
    intro Q hQ m β hβ
    have hm_lt : m.val < Q.length := m.isLt
    have hm1_le : (m.val : ℝ) + 1 ≤ (Q.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hm_lt
    have hm_nonneg : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
    have ht_nonneg : 0 ≤ (m.val : ℝ) + β := by linarith [hβ.1]
    have ht_lt : (m.val : ℝ) + β < (Q.length : ℝ) := by linarith [hβ.2]
    refine ⟨⟨ht_nonneg, ht_lt⟩, ?_⟩
    have hQ_pos : (0 : ℝ) < (Q.length : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    have hfl_div : Int.floor (((m.val : ℝ) + β) / (Q.length : ℝ)) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simp [div_nonneg ht_nonneg (le_of_lt hQ_pos)],
        by simp [(div_lt_one hQ_pos).mpr ht_lt]⟩
    have hfl_s : Int.floor ((m.val : ℝ) + β) = (m.val : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hβ.1], by push_cast; linarith [hβ.2]⟩
    have h_sub : (m.val : ℝ) + β - (m.val : ℝ) = β := by ring
    have h_mod : m.val % Q.length = m.val := Nat.mod_eq_of_lt hm_lt
    have h_pl_eq : plCurve Q ((m.val : ℝ) + β) =
        (1 - β) • (Q[m.val]'m.isLt) +
        β • (Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ))) := by
      unfold plCurve
      simp only [hQ, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
        hfl_s, Int.toNat_natCast, h_sub, h_mod]
    rw [h_pl_eq, h_projXY_lin]

  have h_plCurve_decomp : ∀ (Q : List R3) (hQ : Q.length ≠ 0) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) (Q.length : ℝ) →
      ∃ (m : Fin Q.length) (β : ℝ),
        β ∈ Set.Ico (0 : ℝ) 1 ∧
        s = (m.val : ℝ) + β ∧
        projXY (plCurve Q s) =
          (1 - β) • projXY (Q[m.val]'m.isLt) +
          β • projXY (Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ))) := by
    intro Q hQ s hs
    let z : ℤ := Int.floor s
    have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hs.1
    have hz_lt : z < (Q.length : ℤ) := Int.floor_lt.mpr hs.2
    have hm_lt : z.toNat < Q.length := (Int.toNat_lt hz0).mpr hz_lt
    let m : Fin Q.length := ⟨z.toNat, hm_lt⟩
    have hm_cast : (m.val : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz0
    let β : ℝ := s - (m.val : ℝ)
    have hβ0 : 0 ≤ β := by
      dsimp only [β]
      rw [hm_cast]
      linarith [Int.floor_le s]
    have hβ1 : β < 1 := by
      dsimp only [β]
      rw [hm_cast]
      linarith [Int.lt_floor_add_one s]
    have hs_eq : s = (m.val : ℝ) + β := by
      dsimp only [β]
      ring
    refine ⟨m, β, ⟨hβ0, hβ1⟩, hs_eq, ?_⟩
    rw [hs_eq]
    exact (h_plCurve_unit Q hQ m β ⟨hβ0, hβ1⟩).2

  
  have h_seg_open_compl : ∀ a b : ℝ × ℝ, IsOpen (segment ℝ a b)ᶜ := by
    intro a b
    rw [segment_eq_image]
    have hcont : Continuous (fun θ : ℝ => (1 - θ) • a + θ • b) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    exact (isCompact_Icc.image hcont).isClosed.isOpen_compl

  have h_pt_not_bg : ∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
      (j.val, m.val) ≠ (iU.val, kU.val) →
      (j.val, m.val) ≠ (iO.val, kO.val) →
      let Pj := polys[j.val]'j.isLt
      pt ∉ segment ℝ (projXY (Pj[m.val]'m.isLt))
        (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro j m hneU hneO
    dsimp only
    rw [segment_eq_image]
    rintro ⟨β, hβ, hβ_eq⟩
    let Pj := polys[j.val]'j.isLt
    have hPj : Pj.length ≠ 0 := h_len_ne_zero j
    rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt1
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hβ_eq
      let m' : Fin Pj.length :=
        ⟨(m.val + 1) % Pj.length, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      obtain ⟨hs_mem, hs_ev⟩ := h_plCurve_unit Pj hPj m' 0 ⟨le_rfl, zero_lt_one⟩
      simp only [add_zero, sub_zero, one_smul, zero_smul] at hs_mem hs_ev
      rcases huniq j (m'.val : ℝ) hs_mem (hs_ev.trans hβ_eq) with ⟨_, hs_eq⟩ | ⟨_, hs_eq⟩
      · have hfl1 : Int.floor (m'.val : ℝ) = (m'.val : ℤ) := Int.floor_natCast m'.val
        have hfl2 : Int.floor ((kU.val : ℝ) + sU) = (kU.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hm'_eq : (m'.val : ℤ) = (kU.val : ℤ) := by rw [← hfl1, hs_eq, hfl2]
        have hm'_real : (m'.val : ℝ) = (kU.val : ℝ) := by exact_mod_cast hm'_eq
        linarith
      · have hfl1 : Int.floor (m'.val : ℝ) = (m'.val : ℤ) := Int.floor_natCast m'.val
        have hfl2 : Int.floor ((kO.val : ℝ) + sO) = (kO.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hm'_eq : (m'.val : ℤ) = (kO.val : ℤ) := by rw [← hfl1, hs_eq, hfl2]
        have hm'_real : (m'.val : ℝ) = (kO.val : ℝ) := by exact_mod_cast hm'_eq
        linarith
    · obtain ⟨hs_mem, hs_ev⟩ := h_plCurve_unit Pj hPj m β ⟨hβ.1, hβ_lt1⟩
      rcases huniq j ((m.val : ℝ) + β) hs_mem (hs_ev.trans hβ_eq) with
        ⟨hj_eq, hs_eq⟩ | ⟨hj_eq, hs_eq⟩
      · have hfl1 : Int.floor ((m.val : ℝ) + β) = (m.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hβ.1], by push_cast; linarith⟩
        have hfl2 : Int.floor ((kU.val : ℝ) + sU) = (kU.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hm_eq : m.val = kU.val := by
          exact_mod_cast hfl1.symm.trans ((congrArg Int.floor hs_eq).trans hfl2)
        exact hneU (Prod.ext (congrArg Fin.val hj_eq) hm_eq)
      · have hfl1 : Int.floor ((m.val : ℝ) + β) = (m.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hβ.1], by push_cast; linarith⟩
        have hfl2 : Int.floor ((kO.val : ℝ) + sO) = (kO.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hm_eq : m.val = kO.val := by
          exact_mod_cast hfl1.symm.trans ((congrArg Int.floor hs_eq).trans hfl2)
        exact hneO (Prod.ext (congrArg Fin.val hj_eq) hm_eq)

  let U_bg : Set (ℝ × ℝ) :=
    ⋂ (j : Fin polys.length), ⋂ (m : Fin (polys[j.val]'j.isLt).length),
      if (j.val, m.val) = (iU.val, kU.val) ∨ (j.val, m.val) = (iO.val, kO.val) then
        Set.univ
      else
        let Pj := polys[j.val]'j.isLt
        (segment ℝ (projXY (Pj[m.val]'m.isLt))
          (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))))ᶜ

  have hU_open : IsOpen U_bg := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro m
    split_ifs
    · exact isOpen_univ
    · exact h_seg_open_compl _ _

  have hpt_U : pt ∈ U_bg := by
    simp only [U_bg, Set.mem_iInter]
    intro j m
    split_ifs with h_or
    · exact Set.mem_univ pt
    · push_neg at h_or
      exact h_pt_not_bg j m h_or.1 h_or.2

  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open pt hpt_U

  have h_ball_bg : ∀ (q : ℝ × ℝ), dist q pt < ρ →
      ∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
        (j.val, m.val) ≠ (iU.val, kU.val) →
        (j.val, m.val) ≠ (iO.val, kO.val) →
        let Pj := polys[j.val]'j.isLt
        q ∉ segment ℝ (projXY (Pj[m.val]'m.isLt))
          (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro q hq j m hneU hneO
    have hmem := hρ_sub (Metric.mem_ball.mpr hq)
    simp only [U_bg, Set.mem_iInter] at hmem
    have hjm := hmem j m
    rw [if_neg (by push_neg; exact ⟨hneU, hneO⟩)] at hjm
    exact hjm

  
  have hAvoidBall : ∀ q : ℝ × ℝ, dist q pt < ρ →
      du.1 * (q.2 - pt.2) - du.2 * (q.1 - pt.1) ≠ 0 →
      doVec.1 * (q.2 - pt.2) - doVec.2 * (q.1 - pt.1) ≠ 0 →
      AvoidsLinkEdges2D polys q := by
    intro q hq hdu_q hdo_q e he
    simp only [linkEdges2D, List.mem_flatMap] at he
    rcases he with ⟨P, hP_mem, he_P⟩
    rw [List.mem_iff_getElem] at hP_mem
    rcases hP_mem with ⟨j_val, hj_lt, rfl⟩
    let j : Fin polys.length := ⟨j_val, hj_lt⟩
    let Pj := polys[j.val]'j.isLt
    simp only [polyEdges2D, List.mem_map, List.mem_range] at he_P
    rcases he_P with ⟨m_val, hm_lt, he_eq⟩
    let m : Fin Pj.length := ⟨m_val, hm_lt⟩
    have h_mod_lt : (m.val + 1) % Pj.length < Pj.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)
    have h_get1 : Pj.getD m.val 0 = Pj[m.val]'m.isLt :=
      List.getD_eq_getElem Pj 0 m.isLt
    have h_get2 : Pj.getD ((m.val + 1) % Pj.length) 0 = Pj[(m.val + 1) % Pj.length]'h_mod_lt :=
      List.getD_eq_getElem Pj 0 h_mod_lt
    change (projXY (Pj.getD m.val 0), projXY (Pj.getD ((m.val + 1) % Pj.length) 0)) = e at he_eq
    rw [h_get1, h_get2] at he_eq
    rw [← he_eq]
    by_cases hU : (j.val, m.val) = (iU.val, kU.val)
    · have hj_eq : j = iU := Fin.ext (Prod.mk.inj hU).1
      subst hj_eq
      have hm_eq : m = kU := Fin.ext (Prod.mk.inj hU).2
      subst hm_eq
      rw [segment_eq_image]
      rintro ⟨θ, _, hθ_eq⟩
      apply hdu_q
      have hq1 : q.1 = (1 - θ) * aU.1 + θ * bU.1 := (Prod.mk.inj hθ_eq).1.symm
      have hq2 : q.2 = (1 - θ) * aU.2 + θ * bU.2 := (Prod.mk.inj hθ_eq).2.symm
      have hpt1 : pt.1 = (1 - sU) * aU.1 + sU * bU.1 := rfl
      have hpt2 : pt.2 = (1 - sU) * aU.2 + sU * bU.2 := rfl
      have hdu1 : du.1 = bU.1 - aU.1 := rfl
      have hdu2 : du.2 = bU.2 - aU.2 := rfl
      rw [hq1, hq2, hpt1, hpt2, hdu1, hdu2]
      ring
    · by_cases hO : (j.val, m.val) = (iO.val, kO.val)
      · have hj_eq : j = iO := Fin.ext (Prod.mk.inj hO).1
        subst hj_eq
        have hm_eq : m = kO := Fin.ext (Prod.mk.inj hO).2
        subst hm_eq
        rw [segment_eq_image]
        rintro ⟨θ, _, hθ_eq⟩
        apply hdo_q
        have hq1 : q.1 = (1 - θ) * aO.1 + θ * bO.1 := (Prod.mk.inj hθ_eq).1.symm
        have hq2 : q.2 = (1 - θ) * aO.2 + θ * bO.2 := (Prod.mk.inj hθ_eq).2.symm
        have hpt1 : pt.1 = (1 - sO) * aO.1 + sO * bO.1 := (Prod.mk.inj hpt).1
        have hpt2 : pt.2 = (1 - sO) * aO.2 + sO * bO.2 := (Prod.mk.inj hpt).2
        have hdo1 : doVec.1 = bO.1 - aO.1 := rfl
        have hdo2 : doVec.2 = bO.2 - aO.2 := rfl
        rw [hq1, hq2, hpt1, hpt2, hdo1, hdo2]
        ring
      · exact h_ball_bg q hq j m hU hO

  
  have hIsoU : ∀ τ : ℝ, τ ≠ 0 → dist (pt + τ • du) pt < ρ → sU + τ ∈ Set.Ioo (0 : ℝ) 1 →
      IsIsolatedEdgeInteriorPt2D polys iU kU (sU + τ) ∧
      (1 - (sU + τ)) • aU + (sU + τ) • bU = pt + τ • du := by
    intro τ hτ hdist h_mem
    have hp_eq : (1 - (sU + τ)) • aU + (sU + τ) • bU = pt + τ • du := by
      ext <;> simp [pt, du] <;> ring
    refine ⟨⟨h_mem, ?_⟩, hp_eq⟩
    dsimp only
    intro j s hs hxy
    rw [hp_eq] at hxy
    let Pj := polys[j.val]'j.isLt
    obtain ⟨m, β, hβ, hs_eq, hpl_eq⟩ := h_plCurve_decomp Pj (h_len_ne_zero j) s hs
    have hseg_eq :
        (1 - β) • projXY (Pj[m.val]'m.isLt) +
        β • projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) =
          pt + τ • du := hpl_eq.symm.trans hxy
    have h_in_seg : pt + τ • du ∈ segment ℝ (projXY (Pj[m.val]'m.isLt))
        (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
      rw [segment_eq_image]
      exact ⟨β, ⟨hβ.1, le_of_lt hβ.2⟩, hseg_eq⟩
    have h_not_O : (j.val, m.val) ≠ (iO.val, kO.val) := by
      intro hO
      have hj_eq : j = iO := Fin.ext (Prod.mk.inj hO).1
      subst hj_eq
      have hm_eq : m = kO := Fin.ext (Prod.mk.inj hO).2
      subst hm_eq
      have hseg_O : (1 - β) • aO + β • bO = (1 - sO) • aO + sO • bO + τ • du := by
        calc (1 - β) • aO + β • bO
            = pt + τ • du := hseg_eq
          _ = (1 - sO) • aO + sO • bO + τ • du := by rw [hpt]
      have hx1 : (1 - β) * aO.1 + β * bO.1 = (1 - sO) * aO.1 + sO * bO.1 + τ * du.1 := by
        simpa using (Prod.mk.inj hseg_O).1
      have hx2 : (1 - β) * aO.2 + β * bO.2 = (1 - sO) * aO.2 + sO * bO.2 + τ * du.2 := by
        simpa using (Prod.mk.inj hseg_O).2
      have h_zero : τ * (doVec.1 * du.2 - doVec.2 * du.1) = 0 := by
        have hdo1 : doVec.1 = bO.1 - aO.1 := rfl
        have hdo2 : doVec.2 = bO.2 - aO.2 := rfl
        calc τ * (doVec.1 * du.2 - doVec.2 * du.1)
            = doVec.1 * ((1 - sO) * aO.2 + sO * bO.2 + τ * du.2 - ((1 - sO) * aO.2 + sO * bO.2)) -
              doVec.2 * ((1 - sO) * aO.1 + sO * bO.1 + τ * du.1 - ((1 - sO) * aO.1 + sO * bO.1)) := by
                ring
          _ = doVec.1 * ((1 - β) * aO.2 + β * bO.2 - ((1 - sO) * aO.2 + sO * bO.2)) -
              doVec.2 * ((1 - β) * aO.1 + β * bO.1 - ((1 - sO) * aO.1 + sO * bO.1)) := by
                rw [hx1, hx2]
          _ = 0 := by rw [hdo1, hdo2]; ring
      exact (mul_ne_zero hτ hdet) h_zero
    have hU : (j.val, m.val) = (iU.val, kU.val) := by
      by_contra h_not_U
      exact h_ball_bg (pt + τ • du) hdist j m h_not_U h_not_O h_in_seg
    have hj_eq : j = iU := Fin.ext (Prod.mk.inj hU).1
    subst hj_eq
    have hm_eq : m = kU := Fin.ext (Prod.mk.inj hU).2
    subst hm_eq
    refine ⟨rfl, ?_⟩
    have hx1 : (1 - β) * aU.1 + β * bU.1 = (1 - (sU + τ)) * aU.1 + (sU + τ) * bU.1 := by
      have h1 := (Prod.mk.inj (hseg_eq.trans hp_eq.symm)).1
      simpa using h1
    have hx2 : (1 - β) * aU.2 + β * bU.2 = (1 - (sU + τ)) * aU.2 + (sU + τ) * bU.2 := by
      have h2 := (Prod.mk.inj (hseg_eq.trans hp_eq.symm)).2
      simpa using h2
    have h_diff_zero : (β - (sU + τ)) * (doVec.1 * du.2 - doVec.2 * du.1) = 0 := by
      have hdu1 : du.1 = bU.1 - aU.1 := rfl
      have hdu2 : du.2 = bU.2 - aU.2 := rfl
      calc (β - (sU + τ)) * (doVec.1 * du.2 - doVec.2 * du.1)
          = doVec.1 * (((1 - β) * aU.2 + β * bU.2) - ((1 - (sU + τ)) * aU.2 + (sU + τ) * bU.2)) -
            doVec.2 * (((1 - β) * aU.1 + β * bU.1) - ((1 - (sU + τ)) * aU.1 + (sU + τ) * bU.1)) := by
              rw [hdu1, hdu2]; ring
        _ = 0 := by rw [hx1, hx2]; ring
    have hβ_eq : β - (sU + τ) = 0 := (mul_eq_zero.mp h_diff_zero).resolve_right hdet
    rw [hs_eq]
    linarith

  have hIsoO : ∀ τ : ℝ, τ ≠ 0 → dist (pt + τ • doVec) pt < ρ → sO + τ ∈ Set.Ioo (0 : ℝ) 1 →
      IsIsolatedEdgeInteriorPt2D polys iO kO (sO + τ) ∧
      (1 - (sO + τ)) • aO + (sO + τ) • bO = pt + τ • doVec := by
    intro τ hτ hdist h_mem
    have hp_eq : (1 - (sO + τ)) • aO + (sO + τ) • bO = pt + τ • doVec := by
      rw [hpt]
      ext <;> simp [doVec] <;> ring
    refine ⟨⟨h_mem, ?_⟩, hp_eq⟩
    dsimp only
    intro j s hs hxy
    rw [hp_eq] at hxy
    let Pj := polys[j.val]'j.isLt
    obtain ⟨m, β, hβ, hs_eq, hpl_eq⟩ := h_plCurve_decomp Pj (h_len_ne_zero j) s hs
    have hseg_eq :
        (1 - β) • projXY (Pj[m.val]'m.isLt) +
        β • projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) =
          pt + τ • doVec := hpl_eq.symm.trans hxy
    have h_in_seg : pt + τ • doVec ∈ segment ℝ (projXY (Pj[m.val]'m.isLt))
        (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
      rw [segment_eq_image]
      exact ⟨β, ⟨hβ.1, le_of_lt hβ.2⟩, hseg_eq⟩
    have h_not_U : (j.val, m.val) ≠ (iU.val, kU.val) := by
      intro hU
      have hj_eq : j = iU := Fin.ext (Prod.mk.inj hU).1
      subst hj_eq
      have hm_eq : m = kU := Fin.ext (Prod.mk.inj hU).2
      subst hm_eq
      have hx1 : (1 - β) * aU.1 + β * bU.1 = (1 - sU) * aU.1 + sU * bU.1 + τ * doVec.1 := by
        simpa [pt] using (Prod.mk.inj hseg_eq).1
      have hx2 : (1 - β) * aU.2 + β * bU.2 = (1 - sU) * aU.2 + sU * bU.2 + τ * doVec.2 := by
        simpa [pt] using (Prod.mk.inj hseg_eq).2
      have h_zero : τ * (doVec.1 * du.2 - doVec.2 * du.1) = 0 := by
        have hdu1 : du.1 = bU.1 - aU.1 := rfl
        have hdu2 : du.2 = bU.2 - aU.2 := rfl
        calc τ * (doVec.1 * du.2 - doVec.2 * du.1)
            = du.2 * ((1 - sU) * aU.1 + sU * bU.1 + τ * doVec.1 - ((1 - sU) * aU.1 + sU * bU.1)) -
              du.1 * ((1 - sU) * aU.2 + sU * bU.2 + τ * doVec.2 - ((1 - sU) * aU.2 + sU * bU.2)) := by
                ring
          _ = du.2 * ((1 - β) * aU.1 + β * bU.1 - ((1 - sU) * aU.1 + sU * bU.1)) -
              du.1 * ((1 - β) * aU.2 + β * bU.2 - ((1 - sU) * aU.2 + sU * bU.2)) := by
                rw [hx1, hx2]
          _ = 0 := by rw [hdu1, hdu2]; ring
      exact (mul_ne_zero hτ hdet) h_zero
    have hO : (j.val, m.val) = (iO.val, kO.val) := by
      by_contra h_not_O
      exact h_ball_bg (pt + τ • doVec) hdist j m h_not_U h_not_O h_in_seg
    have hj_eq : j = iO := Fin.ext (Prod.mk.inj hO).1
    subst hj_eq
    have hm_eq : m = kO := Fin.ext (Prod.mk.inj hO).2
    subst hm_eq
    refine ⟨rfl, ?_⟩
    have hx1 : (1 - β) * aO.1 + β * bO.1 = (1 - (sO + τ)) * aO.1 + (sO + τ) * bO.1 := by
      simpa using (Prod.mk.inj (hseg_eq.trans hp_eq.symm)).1
    have hx2 : (1 - β) * aO.2 + β * bO.2 = (1 - (sO + τ)) * aO.2 + (sO + τ) * bO.2 := by
      simpa using (Prod.mk.inj (hseg_eq.trans hp_eq.symm)).2
    have h_diff_zero : (β - (sO + τ)) * (doVec.1 * du.2 - doVec.2 * du.1) = 0 := by
      have hdo1 : doVec.1 = bO.1 - aO.1 := rfl
      have hdo2 : doVec.2 = bO.2 - aO.2 := rfl
      calc (β - (sO + τ)) * (doVec.1 * du.2 - doVec.2 * du.1)
          = du.2 * (((1 - β) * aO.1 + β * bO.1) - ((1 - (sO + τ)) * aO.1 + (sO + τ) * bO.1)) -
            du.1 * (((1 - β) * aO.2 + β * bO.2) - ((1 - (sO + τ)) * aO.2 + (sO + τ) * bO.2)) := by
              rw [hdo1, hdo2]; ring
        _ = 0 := by rw [hx1, hx2]; ring
    have hβ_eq : β - (sO + τ) = 0 := (mul_eq_zero.mp h_diff_zero).resolve_right hdet
    rw [hs_eq]
    linarith

  
  have h_germ_ev : ∀ (x₀ w : ℝ × ℝ) (b : Bool),
      (∃ δ₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ₀,
        rayColor polys (x₀.1 + ε * w.1, x₀.2 + ε * w.2) = b) →
      rayGermColor polys x₀ w = b := by
    intro x₀ w b ⟨δ₀, hδ₀, hev⟩
    unfold rayGermColor
    cases b
    · apply (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr
      rintro ⟨δ', hδ', htr⟩
      let ε := min δ₀ δ' / 2
      have hmin : 0 < min δ₀ δ' := lt_min hδ₀ hδ'
      have hε0 : 0 < ε := half_pos hmin
      have h_half : ε < min δ₀ δ' := half_lt_self hmin
      have hε1 : ε < δ₀ := lt_of_lt_of_le h_half (min_le_left δ₀ δ')
      have hε2 : ε < δ' := lt_of_lt_of_le h_half (min_le_right δ₀ δ')
      have hc1 := hev ε ⟨hε0, hε1⟩
      have hc2 := htr ε ⟨hε0, hε2⟩
      rw [hc1] at hc2
      exact Bool.false_ne_true hc2
    · exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr ⟨δ₀, hδ₀, hev⟩

  have h_dist_ray : ∀ (x₀ w : ℝ × ℝ) (r ε : ℝ),
      0 < ε → ε < r / (max |w.1| |w.2| + 1) →
      dist (x₀.1 + ε * w.1, x₀.2 + ε * w.2) x₀ < r := by
    intro x₀ w r ε hε_pos hε_lt
    have hM_pos : 0 < max |w.1| |w.2| + 1 := by
      have h0 : 0 ≤ max |w.1| |w.2| := le_trans (abs_nonneg w.1) (le_max_left _ _)
      linarith
    have hεM : ε * (max |w.1| |w.2| + 1) < r := (lt_div_iff₀ hM_pos).mp hε_lt
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only
    have hs1 : x₀.1 + ε * w.1 - x₀.1 = ε * w.1 := by ring
    have hs2 : x₀.2 + ε * w.2 - x₀.2 = ε * w.2 := by ring
    rw [hs1, hs2, abs_mul, abs_mul, abs_of_pos hε_pos]
    have hle1 : ε * |w.1| ≤ ε * max |w.1| |w.2| :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hε_pos)
    have hle2 : ε * |w.2| ≤ ε * max |w.1| |w.2| :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hε_pos)
    have hmax_le : max (ε * |w.1|) (ε * |w.2|) ≤ ε * max |w.1| |w.2| := max_le hle1 hle2
    linarith

  have hWedge : ∀ (u v : ℝ × ℝ),
      0 < u.1 * v.2 - u.2 * v.1 →
      (∀ q : ℝ × ℝ, dist q pt < ρ →
        0 < u.1 * (q.2 - pt.2) - u.2 * (q.1 - pt.1) →
        v.1 * (q.2 - pt.2) - v.2 * (q.1 - pt.1) < 0 →
        AvoidsLinkEdges2D polys q) →
      let c := rayGermColor polys pt (u.1 + v.1, u.2 + v.2)
      (∀ τ : ℝ, 0 < τ → dist (pt + τ • u) pt < ρ →
        rayGermColor polys (pt + τ • u) v = c) ∧
      (∀ τ : ℝ, 0 < τ → dist (pt + τ • v) pt < ρ →
        rayGermColor polys (pt + τ • v) u = c) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (pt + τ • u) (-u.2, u.1) = c) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (pt + τ • v) (v.2, -v.1) = c) := by
    intro u v hD hW_avoid
    let c := rayGermColor polys pt (u.1 + v.1, u.2 + v.2)
    let D := u.1 * v.2 - u.2 * v.1
    let InW : (ℝ × ℝ) → Prop := fun q =>
      dist q pt < ρ ∧
      0 < u.1 * (q.2 - pt.2) - u.2 * (q.1 - pt.1) ∧
      v.1 * (q.2 - pt.2) - v.2 * (q.1 - pt.1) < 0
    have hW_const : ∀ q₁ q₂ : ℝ × ℝ, InW q₁ → InW q₂ → rayColor polys q₁ = rayColor polys q₂ := by
      intro q₁ q₂ hq₁ hq₂
      let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • q₁ + t • q₂
      have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn
      have hγ_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t) := by
        intro t ht
        have h_ball : dist (γ t) pt < ρ :=
          Metric.mem_ball.mp
            (convex_ball pt ρ (Metric.mem_ball.mpr hq₁.1) (Metric.mem_ball.mpr hq₂.1)
              (by linarith [ht.2]) ht.1 (by ring))
        have h_det_u : 0 < u.1 * ((γ t).2 - pt.2) - u.2 * ((γ t).1 - pt.1) := by
          have heq : u.1 * ((γ t).2 - pt.2) - u.2 * ((γ t).1 - pt.1) =
              (1 - t) * (u.1 * (q₁.2 - pt.2) - u.2 * (q₁.1 - pt.1)) +
              t * (u.1 * (q₂.2 - pt.2) - u.2 * (q₂.1 - pt.1)) := by
            simp only [γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [heq]
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp [hq₁.2.1]
          · have h1 : 0 ≤ (1 - t) * (u.1 * (q₁.2 - pt.2) - u.2 * (q₁.1 - pt.1)) :=
              mul_nonneg (by linarith [ht.2]) (le_of_lt hq₁.2.1)
            have h2 : 0 < t * (u.1 * (q₂.2 - pt.2) - u.2 * (q₂.1 - pt.1)) :=
              mul_pos ht_pos hq₂.2.1
            linarith
        have h_det_v : v.1 * ((γ t).2 - pt.2) - v.2 * ((γ t).1 - pt.1) < 0 := by
          have heq : v.1 * ((γ t).2 - pt.2) - v.2 * ((γ t).1 - pt.1) =
              (1 - t) * (v.1 * (q₁.2 - pt.2) - v.2 * (q₁.1 - pt.1)) +
              t * (v.1 * (q₂.2 - pt.2) - v.2 * (q₂.1 - pt.1)) := by
            simp only [γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [heq]
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp [hq₁.2.2]
          · have h1 : (1 - t) * (v.1 * (q₁.2 - pt.2) - v.2 * (q₁.1 - pt.1)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (le_of_lt hq₁.2.2)
            have h2 : t * (v.1 * (q₂.2 - pt.2) - v.2 * (q₂.1 - pt.1)) < 0 :=
              mul_neg_of_pos_of_neg ht_pos hq₂.2.2
            linarith
        exact hW_avoid (γ t) h_ball h_det_u h_det_v
      have h01 := hPath γ hγ_cont hγ_avoid
      have hγ0 : γ 0 = q₁ := by ext <;> simp [γ]
      have hγ1 : γ 1 = q₂ := by ext <;> simp [γ]
      rw [hγ0, hγ1] at h01
      exact h01
    let b : ℝ × ℝ := (u.1 + v.1, u.2 + v.2)
    have hb_den : 0 < max |b.1| |b.2| + 1 := by
      have h0 : 0 ≤ max |b.1| |b.2| := le_trans (abs_nonneg b.1) (le_max_left _ _)
      linarith
    let δ_b : ℝ := ρ / (max |b.1| |b.2| + 1)
    have hδ_b_pos : 0 < δ_b := div_pos hρ_pos hb_den
    have h_bis_in : ∀ ε ∈ Set.Ioo (0 : ℝ) δ_b, InW (pt.1 + ε * b.1, pt.2 + ε * b.2) := by
      intro ε hε
      refine ⟨h_dist_ray pt b ρ ε hε.1 hε.2, ?_, ?_⟩
      · have heq : u.1 * ((pt.2 + ε * b.2) - pt.2) - u.2 * ((pt.1 + ε * b.1) - pt.1) = ε * D := by
          dsimp only [b, D]; ring
        rw [heq]
        exact mul_pos hε.1 hD
      · have heq : v.1 * ((pt.2 + ε * b.2) - pt.2) - v.2 * ((pt.1 + ε * b.1) - pt.1) = -(ε * D) := by
          dsimp only [b, D]; ring
        rw [heq]
        exact neg_lt_zero.mpr (mul_pos hε.1 hD)
    let q_ref : ℝ × ℝ := (pt.1 + (δ_b / 2) * b.1, pt.2 + (δ_b / 2) * b.2)
    have hq_ref_in : InW q_ref := h_bis_in (δ_b / 2) ⟨by linarith, by linarith⟩
    have hc_eq : c = rayColor polys q_ref :=
      h_germ_ev pt b (rayColor polys q_ref)
        ⟨δ_b, hδ_b_pos, fun ε hε => hW_const _ q_ref (h_bis_in ε hε) hq_ref_in⟩
    have hW_col : ∀ q : ℝ × ℝ, InW q → rayColor polys q = c :=
      fun q hq => (hW_const q q_ref hq hq_ref_in).trans hc_eq.symm
    have hu_sq : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      by_contra hle
      push_neg at hle
      have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have hu2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      rw [hu1, hu2] at hD
      norm_num at hD
    have hv_sq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      by_contra hle
      push_neg at hle
      have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      rw [hv1, hv2] at hD
      norm_num at hD
    have hu_den : 0 < max |u.1| |u.2| + 1 := by
      have h0 : 0 ≤ max |u.1| |u.2| := le_trans (abs_nonneg u.1) (le_max_left _ _)
      linarith
    have hv_den : 0 < max |v.1| |v.2| + 1 := by
      have h0 : 0 ≤ max |v.1| |v.2| := le_trans (abs_nonneg v.1) (le_max_left _ _)
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ hdist
      let rem := ρ - dist (pt + τ • u) pt
      have hrem_pos : 0 < rem := by dsimp only [rem]; linarith
      let δ₁ := rem / (max |v.1| |v.2| + 1)
      apply h_germ_ev (pt + τ • u) v c
      refine ⟨δ₁, div_pos hrem_pos hv_den, ?_⟩
      intro ε hε
      apply hW_col
      refine ⟨?_, ?_, ?_⟩
      · have hd1 := h_dist_ray (pt + τ • u) v rem ε hε.1 hε.2
        have htri := dist_triangle ((pt + τ • u).1 + ε * v.1, (pt + τ • u).2 + ε * v.2)
          (pt + τ • u) pt
        dsimp only [rem] at hd1
        linarith
      · have heq : u.1 * (((pt + τ • u).2 + ε * v.2) - pt.2) -
            u.2 * (((pt + τ • u).1 + ε * v.1) - pt.1) = ε * D := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, D]
          ring
        rw [heq]
        exact mul_pos hε.1 hD
      · have heq : v.1 * (((pt + τ • u).2 + ε * v.2) - pt.2) -
            v.2 * (((pt + τ • u).1 + ε * v.1) - pt.1) = -(τ * D) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, D]
          ring
        rw [heq]
        exact neg_lt_zero.mpr (mul_pos hτ hD)
    · intro τ hτ hdist
      let rem := ρ - dist (pt + τ • v) pt
      have hrem_pos : 0 < rem := by dsimp only [rem]; linarith
      let δ₂ := rem / (max |u.1| |u.2| + 1)
      apply h_germ_ev (pt + τ • v) u c
      refine ⟨δ₂, div_pos hrem_pos hu_den, ?_⟩
      intro ε hε
      apply hW_col
      refine ⟨?_, ?_, ?_⟩
      · have hd1 := h_dist_ray (pt + τ • v) u rem ε hε.1 hε.2
        have htri := dist_triangle ((pt + τ • v).1 + ε * u.1, (pt + τ • v).2 + ε * u.2)
          (pt + τ • v) pt
        dsimp only [rem] at hd1
        linarith
      · have heq : u.1 * (((pt + τ • v).2 + ε * u.2) - pt.2) -
            u.2 * (((pt + τ • v).1 + ε * u.1) - pt.1) = τ * D := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, D]
          ring
        rw [heq]
        exact mul_pos hτ hD
      · have heq : v.1 * (((pt + τ • v).2 + ε * u.2) - pt.2) -
            v.2 * (((pt + τ • v).1 + ε * u.1) - pt.1) = -(ε * D) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, D]
          ring
        rw [heq]
        exact neg_lt_zero.mpr (mul_pos hε.1 hD)
    · let w : ℝ × ℝ := (-u.2, u.1)
      have hw_den : 0 < max |w.1| |w.2| + 1 := by
        have h0 : 0 ≤ max |w.1| |w.2| := le_trans (abs_nonneg w.1) (le_max_left _ _)
        linarith
      let τ₀ := (ρ / 2) / (max |u.1| |u.2| + 1)
      refine ⟨τ₀, div_pos (by linarith) hu_den, ?_⟩
      intro τ hτ
      have hτ_dist : dist (pt + τ • u) pt < ρ / 2 := by
        have hpt_eq : pt + τ • u = (pt.1 + τ * u.1, pt.2 + τ * u.2) := Prod.ext rfl rfl
        rw [hpt_eq]
        exact h_dist_ray pt u (ρ / 2) τ hτ.1 hτ.2
      let K := |v.1 * w.2 - v.2 * w.1| + 1
      have hK_pos : 0 < K := by
        have h0 : 0 ≤ |v.1 * w.2 - v.2 * w.1| := abs_nonneg _
        dsimp only [K]; linarith
      let δ₃ := min ((ρ / 2) / (max |w.1| |w.2| + 1)) ((τ * D) / K)
      have hδ₃_pos : 0 < δ₃ :=
        lt_min (div_pos (by linarith) hw_den) (div_pos (mul_pos hτ.1 hD) hK_pos)
      apply h_germ_ev (pt + τ • u) w c
      refine ⟨δ₃, hδ₃_pos, ?_⟩
      intro ε hε
      apply hW_col
      refine ⟨?_, ?_, ?_⟩
      · have hε_w : ε < (ρ / 2) / (max |w.1| |w.2| + 1) :=
          lt_of_lt_of_le hε.2 (min_le_left _ _)
        have hd1 := h_dist_ray (pt + τ • u) w (ρ / 2) ε hε.1 hε_w
        have htri := dist_triangle ((pt + τ • u).1 + ε * w.1, (pt + τ • u).2 + ε * w.2)
          (pt + τ • u) pt
        linarith
      · have heq : u.1 * (((pt + τ • u).2 + ε * w.2) - pt.2) -
            u.2 * (((pt + τ • u).1 + ε * w.1) - pt.1) = ε * (u.1 ^ 2 + u.2 ^ 2) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, w]
          ring
        rw [heq]
        exact mul_pos hε.1 hu_sq
      · have hε_K : ε * K < τ * D :=
          (lt_div_iff₀ hK_pos).mp (lt_of_lt_of_le hε.2 (min_le_right _ _))
        have h_vw_le : v.1 * w.2 - v.2 * w.1 < K := by
          have habs : v.1 * w.2 - v.2 * w.1 ≤ |v.1 * w.2 - v.2 * w.1| := le_abs_self _
          dsimp only [K]; linarith
        have h_prod : ε * (v.1 * w.2 - v.2 * w.1) < ε * K :=
          mul_lt_mul_of_pos_left h_vw_le hε.1
        have heq : v.1 * (((pt + τ • u).2 + ε * w.2) - pt.2) -
            v.2 * (((pt + τ • u).1 + ε * w.1) - pt.1) =
              -(τ * D) + ε * (v.1 * w.2 - v.2 * w.1) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, D]
          ring
        rw [heq]
        linarith
    · let w : ℝ × ℝ := (v.2, -v.1)
      have hw_den : 0 < max |w.1| |w.2| + 1 := by
        have h0 : 0 ≤ max |w.1| |w.2| := le_trans (abs_nonneg w.1) (le_max_left _ _)
        linarith
      let τ₀ := (ρ / 2) / (max |v.1| |v.2| + 1)
      refine ⟨τ₀, div_pos (by linarith) hv_den, ?_⟩
      intro τ hτ
      have hτ_dist : dist (pt + τ • v) pt < ρ / 2 := by
        have hpt_eq : pt + τ • v = (pt.1 + τ * v.1, pt.2 + τ * v.2) := Prod.ext rfl rfl
        rw [hpt_eq]
        exact h_dist_ray pt v (ρ / 2) τ hτ.1 hτ.2
      let K := |u.1 * w.2 - u.2 * w.1| + 1
      have hK_pos : 0 < K := by
        have h0 : 0 ≤ |u.1 * w.2 - u.2 * w.1| := abs_nonneg _
        dsimp only [K]; linarith
      let δ₄ := min ((ρ / 2) / (max |w.1| |w.2| + 1)) ((τ * D) / K)
      have hδ₄_pos : 0 < δ₄ :=
        lt_min (div_pos (by linarith) hw_den) (div_pos (mul_pos hτ.1 hD) hK_pos)
      apply h_germ_ev (pt + τ • v) w c
      refine ⟨δ₄, hδ₄_pos, ?_⟩
      intro ε hε
      apply hW_col
      refine ⟨?_, ?_, ?_⟩
      · have hε_w : ε < (ρ / 2) / (max |w.1| |w.2| + 1) :=
          lt_of_lt_of_le hε.2 (min_le_left _ _)
        have hd1 := h_dist_ray (pt + τ • v) w (ρ / 2) ε hε.1 hε_w
        have htri := dist_triangle ((pt + τ • v).1 + ε * w.1, (pt + τ • v).2 + ε * w.2)
          (pt + τ • v) pt
        linarith
      · have hε_K : ε * K < τ * D :=
          (lt_div_iff₀ hK_pos).mp (lt_of_lt_of_le hε.2 (min_le_right _ _))
        have h_uw_ge : -K < u.1 * w.2 - u.2 * w.1 := by
          have habs : -|u.1 * w.2 - u.2 * w.1| ≤ u.1 * w.2 - u.2 * w.1 := neg_abs_le _
          dsimp only [K]; linarith
        have h_prod : ε * (-K) < ε * (u.1 * w.2 - u.2 * w.1) :=
          mul_lt_mul_of_pos_left h_uw_ge hε.1
        have heq : u.1 * (((pt + τ • v).2 + ε * w.2) - pt.2) -
            u.2 * (((pt + τ • v).1 + ε * w.1) - pt.1) =
              τ * D + ε * (u.1 * w.2 - u.2 * w.1) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, D]
          ring
        rw [heq]
        linarith
      · have heq : v.1 * (((pt + τ • v).2 + ε * w.2) - pt.2) -
            v.2 * (((pt + τ • v).1 + ε * w.1) - pt.1) = -(ε * (v.1 ^ 2 + v.2 ^ 2)) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, w]
          ring
        rw [heq]
        exact neg_lt_zero.mpr (mul_pos hε.1 hv_sq)

  
  have hr0_get : rays.getD 0 (0, 0) = (-du.1, -du.2) := rfl
  have hr1_get : rays.getD 1 (0, 0) = r1 := rfl
  have hr2_get : rays.getD 2 (0, 0) = du := rfl
  have hr3_get : rays.getD 3 (0, 0) = r3 := rfl
  have hr1_true : isPos = true → r1 = doVec := fun h => if_pos h
  have hr3_true : isPos = true → r3 = (-doVec.1, -doVec.2) := fun h => if_pos h
  have hr1_false : isPos = false → r1 = (-doVec.1, -doVec.2) :=
    fun h => if_neg (by rw [h]; exact Bool.false_ne_true)
  have hr3_false : isPos = false → r3 = doVec :=
    fun h => if_neg (by rw [h]; exact Bool.false_ne_true)

  have h_det_sign :
      (isPos = true ∧ 0 < doVec.1 * du.2 - doVec.2 * du.1) ∨
      (isPos = false ∧ doVec.1 * du.2 - doVec.2 * du.1 < 0) := by
    cases h_ip : isPos
    · right
      refine ⟨rfl, lt_of_le_of_ne ?_ hdet⟩
      by_contra hgt
      push_neg at hgt
      have htr := hpos.mpr hgt
      rw [h_ip] at htr
      exact Bool.false_ne_true htr
    · exact Or.inl ⟨rfl, hpos.mp h_ip⟩

  have h_rays_det : ∀ j < 4,
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      0 < u.1 * v.2 - u.2 * v.1 := by
    intro j hj
    dsimp only
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · change 0 < (rays.getD 0 (0, 0)).1 * (rays.getD 1 (0, 0)).2 -
          (rays.getD 0 (0, 0)).2 * (rays.getD 1 (0, 0)).1
      rw [hr0_get, hr1_get]
      rcases h_det_sign with ⟨h_ip, h_sg⟩ | ⟨h_ip, h_sg⟩
      · rw [hr1_true h_ip]
        have heq : (-du.1) * doVec.2 - (-du.2) * doVec.1 = doVec.1 * du.2 - doVec.2 * du.1 := by ring
        dsimp only; linarith
      · rw [hr1_false h_ip]
        have heq : (-du.1) * (-doVec.2) - (-du.2) * (-doVec.1) =
            -(doVec.1 * du.2 - doVec.2 * du.1) := by ring
        dsimp only; linarith
    · change 0 < (rays.getD 1 (0, 0)).1 * (rays.getD 2 (0, 0)).2 -
          (rays.getD 1 (0, 0)).2 * (rays.getD 2 (0, 0)).1
      rw [hr1_get, hr2_get]
      rcases h_det_sign with ⟨h_ip, h_sg⟩ | ⟨h_ip, h_sg⟩
      · rw [hr1_true h_ip]; exact h_sg
      · rw [hr1_false h_ip]
        have heq : (-doVec.1) * du.2 - (-doVec.2) * du.1 = -(doVec.1 * du.2 - doVec.2 * du.1) := by ring
        dsimp only; linarith
    · change 0 < (rays.getD 2 (0, 0)).1 * (rays.getD 3 (0, 0)).2 -
          (rays.getD 2 (0, 0)).2 * (rays.getD 3 (0, 0)).1
      rw [hr2_get, hr3_get]
      rcases h_det_sign with ⟨h_ip, h_sg⟩ | ⟨h_ip, h_sg⟩
      · rw [hr3_true h_ip]
        have heq : du.1 * (-doVec.2) - du.2 * (-doVec.1) = doVec.1 * du.2 - doVec.2 * du.1 := by ring
        dsimp only; linarith
      · rw [hr3_false h_ip]
        have heq : du.1 * doVec.2 - du.2 * doVec.1 = -(doVec.1 * du.2 - doVec.2 * du.1) := by ring
        linarith
    · change 0 < (rays.getD 3 (0, 0)).1 * (rays.getD 0 (0, 0)).2 -
          (rays.getD 3 (0, 0)).2 * (rays.getD 0 (0, 0)).1
      rw [hr3_get, hr0_get]
      rcases h_det_sign with ⟨h_ip, h_sg⟩ | ⟨h_ip, h_sg⟩
      · rw [hr3_true h_ip]
        have heq : (-doVec.1) * (-du.2) - (-doVec.2) * (-du.1) =
            doVec.1 * du.2 - doVec.2 * du.1 := by ring
        dsimp only; linarith
      · rw [hr3_false h_ip]
        have heq : doVec.1 * (-du.2) - doVec.2 * (-du.1) =
            -(doVec.1 * du.2 - doVec.2 * du.1) := by ring
        dsimp only; linarith

  have h_rays_avoid : ∀ j < 4,
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      ∀ q : ℝ × ℝ, dist q pt < ρ →
        0 < u.1 * (q.2 - pt.2) - u.2 * (q.1 - pt.1) →
        v.1 * (q.2 - pt.2) - v.2 * (q.1 - pt.1) < 0 →
        AvoidsLinkEdges2D polys q := by
    intro j hj
    dsimp only
    intro q hq hu_q hv_q
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · change 0 < (rays.getD 0 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 0 (0, 0)).2 * (q.1 - pt.1) at hu_q
      change (rays.getD 1 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 1 (0, 0)).2 * (q.1 - pt.1) < 0 at hv_q
      rw [hr0_get] at hu_q
      rw [hr1_get] at hv_q
      dsimp only at hu_q
      cases h_ip : isPos
      · rw [hr1_false h_ip] at hv_q; dsimp only at hv_q
        exact hAvoidBall q hq (by linarith) (by linarith)
      · rw [hr1_true h_ip] at hv_q
        exact hAvoidBall q hq (by linarith) (by linarith)
    · change 0 < (rays.getD 1 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 1 (0, 0)).2 * (q.1 - pt.1) at hu_q
      change (rays.getD 2 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 2 (0, 0)).2 * (q.1 - pt.1) < 0 at hv_q
      rw [hr1_get] at hu_q
      rw [hr2_get] at hv_q
      cases h_ip : isPos
      · rw [hr1_false h_ip] at hu_q; dsimp only at hu_q
        exact hAvoidBall q hq (by linarith) (by linarith)
      · rw [hr1_true h_ip] at hu_q
        exact hAvoidBall q hq (by linarith) (by linarith)
    · change 0 < (rays.getD 2 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 2 (0, 0)).2 * (q.1 - pt.1) at hu_q
      change (rays.getD 3 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 3 (0, 0)).2 * (q.1 - pt.1) < 0 at hv_q
      rw [hr2_get] at hu_q
      rw [hr3_get] at hv_q
      cases h_ip : isPos
      · rw [hr3_false h_ip] at hv_q
        exact hAvoidBall q hq (by linarith) (by linarith)
      · rw [hr3_true h_ip] at hv_q; dsimp only at hv_q
        exact hAvoidBall q hq (by linarith) (by linarith)
    · change 0 < (rays.getD 3 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 3 (0, 0)).2 * (q.1 - pt.1) at hu_q
      change (rays.getD 0 (0, 0)).1 * (q.2 - pt.2) - (rays.getD 0 (0, 0)).2 * (q.1 - pt.1) < 0 at hv_q
      rw [hr3_get] at hu_q
      rw [hr0_get] at hv_q
      dsimp only at hv_q
      cases h_ip : isPos
      · rw [hr3_false h_ip] at hu_q
        exact hAvoidBall q hq (by linarith) (by linarith)
      · rw [hr3_true h_ip] at hu_q; dsimp only at hu_q
        exact hAvoidBall q hq (by linarith) (by linarith)

  have hW_all : ∀ j, j < 4 →
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      (∀ τ : ℝ, 0 < τ → dist (pt + τ • u) pt < ρ →
        rayGermColor polys (pt + τ • u) v = col j) ∧
      (∀ τ : ℝ, 0 < τ → dist (pt + τ • v) pt < ρ →
        rayGermColor polys (pt + τ • v) u = col j) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (pt + τ • u) (-u.2, u.1) = col j) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (pt + τ • v) (v.2, -v.1) = col j) :=
    fun j hj => hWedge (rays.getD j (0, 0)) (rays.getD ((j + 1) % 4) (0, 0))
      (h_rays_det j hj) (h_rays_avoid j hj)

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    intro j hj
    let m := (j + 1) % 4
    have hm_lt : m < 4 := Nat.mod_lt _ (by decide)
    let u_j := rays.getD j (0, 0)
    let r_m := rays.getD m (0, 0)
    let v_m := rays.getD ((m + 1) % 4) (0, 0)
    have hrm_den : 0 < max |r_m.1| |r_m.2| + 1 := by
      have h0 : 0 ≤ max |r_m.1| |r_m.2| := le_trans (abs_nonneg r_m.1) (le_max_left _ _)
      linarith
    let s_margin := min (min sU (1 - sU)) (min sO (1 - sO))
    have hs_margin_pos : 0 < s_margin :=
      lt_min (lt_min hsU0 (by linarith)) (lt_min hsO0 (by linarith))
    let ρ_step := ρ / (max |r_m.1| |r_m.2| + 1)
    have h_min_pos : 0 < min ρ_step s_margin :=
      lt_min (div_pos hρ_pos hrm_den) hs_margin_pos
    let τ_star := min ρ_step s_margin / 2
    have hτ_pos : 0 < τ_star := half_pos h_min_pos
    have hτ_half : τ_star < min ρ_step s_margin := half_lt_self h_min_pos
    have hτ_ne : τ_star ≠ 0 := ne_of_gt hτ_pos
    have hτ_neg_ne : -τ_star ≠ 0 := neg_ne_zero.mpr hτ_ne
    have hτ_lt_rho : τ_star < ρ / (max |r_m.1| |r_m.2| + 1) :=
      lt_of_lt_of_le hτ_half (min_le_left ρ_step s_margin)
    have hτ_lt_sm : τ_star < s_margin :=
      lt_of_lt_of_le hτ_half (min_le_right ρ_step s_margin)
    have hτ_lt_sU0 : τ_star < sU :=
      lt_of_lt_of_le hτ_lt_sm (le_trans (min_le_left _ _) (min_le_left _ _))
    have hτ_lt_sU1 : τ_star < 1 - sU :=
      lt_of_lt_of_le hτ_lt_sm (le_trans (min_le_left _ _) (min_le_right _ _))
    have hτ_lt_sO0 : τ_star < sO :=
      lt_of_lt_of_le hτ_lt_sm (le_trans (min_le_right _ _) (min_le_left _ _))
    have hτ_lt_sO1 : τ_star < 1 - sO :=
      lt_of_lt_of_le hτ_lt_sm (le_trans (min_le_right _ _) (min_le_right _ _))
    have hτ_dist : dist (pt + τ_star • r_m) pt < ρ := by
      have hpt_eq : pt + τ_star • r_m = (pt.1 + τ_star * r_m.1, pt.2 + τ_star * r_m.2) :=
        Prod.ext rfl rfl
      rw [hpt_eq]
      exact h_dist_ray pt r_m ρ τ_star hτ_pos hτ_lt_rho
    have h_germ_j : rayGermColor polys (pt + τ_star • r_m) u_j = col j :=
      (hW_all j hj).2.1 τ_star hτ_pos hτ_dist
    have h_germ_m : rayGermColor polys (pt + τ_star • r_m) v_m = col m :=
      (hW_all m hm_lt).1 τ_star hτ_pos hτ_dist
    have hdet_jm : 0 < u_j.1 * r_m.2 - u_j.2 * r_m.1 := h_rays_det j hj
    have hdet_mv : 0 < r_m.1 * v_m.2 - r_m.2 * v_m.1 := h_rays_det m hm_lt
    have h_rm_cases :
        r_m = du ∨ r_m = (-du.1, -du.2) ∨ r_m = doVec ∨ r_m = (-doVec.1, -doVec.2) := by
      change rays.getD m (0, 0) = du ∨ rays.getD m (0, 0) = (-du.1, -du.2) ∨
        rays.getD m (0, 0) = doVec ∨ rays.getD m (0, 0) = (-doVec.1, -doVec.2)
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with hm0 | hm1 | hm2 | hm3
      · rw [hm0, hr0_get]; exact Or.inr (Or.inl rfl)
      · rw [hm1, hr1_get]
        cases h_ip : isPos
        · exact Or.inr (Or.inr (Or.inr (hr1_false h_ip)))
        · exact Or.inr (Or.inr (Or.inl (hr1_true h_ip)))
      · rw [hm2, hr2_get]; exact Or.inl rfl
      · rw [hm3, hr3_get]
        cases h_ip : isPos
        · exact Or.inr (Or.inr (Or.inl (hr3_false h_ip)))
        · exact Or.inr (Or.inr (Or.inr (hr3_true h_ip)))
    rcases h_rm_cases with h_rm | h_rm | h_rm | h_rm
    · have hdist_U : dist (pt + τ_star • du) pt < ρ := by rw [← h_rm]; exact hτ_dist
      obtain ⟨h_iso, hp_star⟩ := hIsoU τ_star hτ_ne hdist_U ⟨by linarith, by linarith⟩
      have hd1 : 0 < du.1 * v_m.2 - du.2 * v_m.1 := by rw [← h_rm]; exact hdet_mv
      have hd2 : du.1 * u_j.2 - du.2 * u_j.1 < 0 := by
        have heq : du.1 * u_j.2 - du.2 * u_j.1 = -(u_j.1 * du.2 - u_j.2 * du.1) := by ring
        rw [h_rm] at hdet_jm
        linarith
      have hfl := hFlip iU kU (sU + τ_star) h_iso v_m u_j hd1 hd2
      change rayGermColor polys ((1 - (sU + τ_star)) • aU + (sU + τ_star) • bU) v_m =
        !rayGermColor polys ((1 - (sU + τ_star)) • aU + (sU + τ_star) • bU) u_j at hfl
      rw [hp_star, ← h_rm, h_germ_m, h_germ_j] at hfl
      exact hfl
    · have h_shift : pt + (-τ_star) • du = pt + τ_star • r_m := by
        rw [h_rm]; ext <;> simp <;> ring
      have hdist_U : dist (pt + (-τ_star) • du) pt < ρ := by rw [h_shift]; exact hτ_dist
      obtain ⟨h_iso, hp_star⟩ := hIsoU (-τ_star) hτ_neg_ne hdist_U ⟨by linarith, by linarith⟩
      have hd1 : 0 < du.1 * u_j.2 - du.2 * u_j.1 := by
        have heq : du.1 * u_j.2 - du.2 * u_j.1 = u_j.1 * (-du.2) - u_j.2 * (-du.1) := by ring
        rw [h_rm] at hdet_jm
        dsimp only at hdet_jm
        linarith
      have hd2 : du.1 * v_m.2 - du.2 * v_m.1 < 0 := by
        have heq : du.1 * v_m.2 - du.2 * v_m.1 = -((-du.1) * v_m.2 - (-du.2) * v_m.1) := by ring
        rw [h_rm] at hdet_mv
        dsimp only at hdet_mv
        linarith
      have hfl := hFlip iU kU (sU + -τ_star) h_iso u_j v_m hd1 hd2
      change rayGermColor polys ((1 - (sU + -τ_star)) • aU + (sU + -τ_star) • bU) u_j =
        !rayGermColor polys ((1 - (sU + -τ_star)) • aU + (sU + -τ_star) • bU) v_m at hfl
      rw [hp_star, h_shift, h_germ_j, h_germ_m] at hfl
      rw [hfl, Bool.not_not]
    · have hdist_O : dist (pt + τ_star • doVec) pt < ρ := by rw [← h_rm]; exact hτ_dist
      obtain ⟨h_iso, hp_star⟩ := hIsoO τ_star hτ_ne hdist_O ⟨by linarith, by linarith⟩
      have hd1 : 0 < doVec.1 * v_m.2 - doVec.2 * v_m.1 := by rw [← h_rm]; exact hdet_mv
      have hd2 : doVec.1 * u_j.2 - doVec.2 * u_j.1 < 0 := by
        have heq : doVec.1 * u_j.2 - doVec.2 * u_j.1 = -(u_j.1 * doVec.2 - u_j.2 * doVec.1) := by ring
        rw [h_rm] at hdet_jm
        linarith
      have hfl := hFlip iO kO (sO + τ_star) h_iso v_m u_j hd1 hd2
      change rayGermColor polys ((1 - (sO + τ_star)) • aO + (sO + τ_star) • bO) v_m =
        !rayGermColor polys ((1 - (sO + τ_star)) • aO + (sO + τ_star) • bO) u_j at hfl
      rw [hp_star, ← h_rm, h_germ_m, h_germ_j] at hfl
      exact hfl
    · have h_shift : pt + (-τ_star) • doVec = pt + τ_star • r_m := by
        rw [h_rm]; ext <;> simp <;> ring
      have hdist_O : dist (pt + (-τ_star) • doVec) pt < ρ := by rw [h_shift]; exact hτ_dist
      obtain ⟨h_iso, hp_star⟩ := hIsoO (-τ_star) hτ_neg_ne hdist_O ⟨by linarith, by linarith⟩
      have hd1 : 0 < doVec.1 * u_j.2 - doVec.2 * u_j.1 := by
        have heq : doVec.1 * u_j.2 - doVec.2 * u_j.1 = u_j.1 * (-doVec.2) - u_j.2 * (-doVec.1) := by
          ring
        rw [h_rm] at hdet_jm
        dsimp only at hdet_jm
        linarith
      have hd2 : doVec.1 * v_m.2 - doVec.2 * v_m.1 < 0 := by
        have heq : doVec.1 * v_m.2 - doVec.2 * v_m.1 = -((-doVec.1) * v_m.2 - (-doVec.2) * v_m.1) := by
          ring
        rw [h_rm] at hdet_mv
        dsimp only at hdet_mv
        linarith
      have hfl := hFlip iO kO (sO + -τ_star) h_iso u_j v_m hd1 hd2
      change rayGermColor polys ((1 - (sO + -τ_star)) • aO + (sO + -τ_star) • bO) u_j =
        !rayGermColor polys ((1 - (sO + -τ_star)) • aO + (sO + -τ_star) • bO) v_m at hfl
      rw [hp_star, h_shift, h_germ_j, h_germ_m] at hfl
      rw [hfl, Bool.not_not]
  · 
    exact (hW_all 1 (by decide)).2.2.2
  · 
    cases h_ip : isPos
    · rcases (hW_all 2 (by decide)).2.2.2 with ⟨τ₀, hτ₀, hg⟩
      have hv_eq : rays.getD ((2 + 1) % 4) (0, 0) = doVec := hr3_get.trans (hr3_false h_ip)
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      have h1 := hg τ hτ
      rw [hv_eq] at h1
      exact h1
    · rcases (hW_all 0 (by decide)).2.2.2 with ⟨τ₀, hτ₀, hg⟩
      have hv_eq : rays.getD ((0 + 1) % 4) (0, 0) = doVec := hr1_get.trans (hr1_true h_ip)
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      have h1 := hg τ hτ
      rw [hv_eq] at h1
      exact h1
  · 
    rcases (hW_all 0 (by decide)).2.2.1 with ⟨τ₀, hτ₀, hg⟩
    refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
    have h1 := hg τ hτ
    rw [hr0_get] at h1
    have hp_eq : pt + τ • (-du.1, -du.2) = pt - τ • du := by
      ext <;> simp <;> ring
    have hn_eq : (- -du.2, -du.1) = (du.2, -du.1) := by
      ext <;> simp
    rw [hp_eq, hn_eq] at h1
    exact h1
  · 
    cases h_ip : isPos
    · rcases (hW_all 1 (by decide)).2.2.1 with ⟨τ₀, hτ₀, hg⟩
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      have h1 := hg τ hτ
      have hu_eq : rays.getD 1 (0, 0) = (-doVec.1, -doVec.2) := hr1_get.trans (hr1_false h_ip)
      rw [hu_eq] at h1
      have hp_eq : pt + τ • (-doVec.1, -doVec.2) = pt - τ • doVec := by
        ext <;> simp <;> ring
      have hn_eq : (- -doVec.2, -doVec.1) = (doVec.2, -doVec.1) := by
        ext <;> simp
      rw [hp_eq, hn_eq] at h1
      exact h1
    · rcases (hW_all 3 (by decide)).2.2.1 with ⟨τ₀, hτ₀, hg⟩
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      have h1 := hg τ hτ
      have hu_eq : rays.getD 3 (0, 0) = (-doVec.1, -doVec.2) := hr3_get.trans (hr3_true h_ip)
      rw [hu_eq] at h1
      have hp_eq : pt + τ • (-doVec.1, -doVec.2) = pt - τ • doVec := by
        ext <;> simp <;> ring
      have hn_eq : (- -doVec.2, -doVec.1) = (doVec.2, -doVec.1) := by
        ext <;> simp
      rw [hp_eq, hn_eq] at h1
      exact h1


theorem subarc_right_germ_color_constancy : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      (∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t)) →
        rayColor polys (γ 0) = rayColor polys (γ 1)) →
      ∀ (c : Fin polys.length) (a b : ℝ),
        let P := polys[c.val]'c.isLt
        a < b →
        (∀ m : ℤ, a ≠ (m : ℝ)) →
        (∀ m : ℤ, b ≠ (m : ℝ)) →
        (∀ t ∈ Set.Ioo a b, (∀ m : ℤ, t ≠ (m : ℝ)) →
          ∃ k : Fin P.length,
            k.val = (Int.floor t % (P.length : ℤ)).toNat ∧
            IsIsolatedEdgeInteriorPt2D polys c k (t - (Int.floor t : ℝ))) →
        ∀ (t₁ t₂ : ℝ) (k₁ k₂ : Fin P.length),
          t₁ ∈ Set.Ioo a (min b ((Int.floor a : ℝ) + 1)) →
          t₂ ∈ Set.Ioo (max a (Int.floor b : ℝ)) b →
          k₁.val = (Int.floor a % (P.length : ℤ)).toNat →
          k₂.val = (Int.floor b % (P.length : ℤ)).toNat →
          let d₁ := projXY (P[(k₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P[k₁.val]'k₁.isLt)
          let d₂ := projXY (P[(k₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P[k₂.val]'k₂.isLt)
          rayGermColor polys (projXY (plCurve P t₁)) (d₁.2, -d₁.1) =
            rayGermColor polys (projXY (plCurve P t₂)) (d₂.2, -d₂.1) :=
by
  intro polys hReg hPath c
  let P := polys[c.val]'c.isLt
  have hLen3 : 3 ≤ P.length := (hReg.1.2.1 P (List.getElem_mem c.isLt)).1
  have hP_pos : 0 < P.length := by omega
  have hP_int_pos : (0 : ℤ) < (P.length : ℤ) := by exact_mod_cast hP_pos

  have hProjLinear : ∀ (a₁ a₂ : ℝ) (u₁ u₂ : R3),
      projXY (a₁ • u₁ + a₂ • u₂) = a₁ • projXY u₁ + a₂ • projXY u₂ := by
    intro a₁ a₂ u₁ u₂
    ext <;> simp [projXY]

  have hGermEqOfLocal : ∀ (x₁ v₁ x₂ v₂ : ℝ × ℝ) (δ₀ : ℝ),
      0 < δ₀ →
      (∀ ε ∈ Set.Ioo (0 : ℝ) δ₀,
        rayColor polys (x₁.1 + ε * v₁.1, x₁.2 + ε * v₁.2) =
          rayColor polys (x₂.1 + ε * v₂.1, x₂.2 + ε * v₂.2)) →
      rayGermColor polys x₁ v₁ = rayGermColor polys x₂ v₂ := by
    intro x₁ v₁ x₂ v₂ δ₀ hδ₀ h_eq
    unfold rayGermColor
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨δ, hδ_pos, hδ⟩
      refine ⟨min δ δ₀, lt_min hδ_pos hδ₀, fun ε hε => ?_⟩
      have hε_δ : ε ∈ Set.Ioo (0 : ℝ) δ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      have hε_0 : ε ∈ Set.Ioo (0 : ℝ) δ₀ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
      rw [← h_eq ε hε_0]
      exact hδ ε hε_δ
    · rintro ⟨δ, hδ_pos, hδ⟩
      refine ⟨min δ δ₀, lt_min hδ_pos hδ₀, fun ε hε => ?_⟩
      have hε_δ : ε ∈ Set.Ioo (0 : ℝ) δ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      have hε_0 : ε ∈ Set.Ioo (0 : ℝ) δ₀ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
      rw [h_eq ε hε_0]
      exact hδ ε hε_δ

  have hGermPosSmul : ∀ (x₀ v : ℝ × ℝ) (L : ℝ),
      0 < L →
      rayGermColor polys x₀ (L • v) = rayGermColor polys x₀ v := by
    intro x₀ v L hL
    have hL_ne : L ≠ 0 := ne_of_gt hL
    unfold rayGermColor
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · rintro ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ * L, mul_pos hδ_pos hL, fun ε' hε' => ?_⟩
      have hε_mem : ε' / L ∈ Set.Ioo (0 : ℝ) δ :=
        ⟨div_pos hε'.1 hL, (div_lt_iff₀ hL).mpr hε'.2⟩
      have h := hδ (ε' / L) hε_mem
      have hc1 : ε' / L * (L * v.1) = ε' * v.1 := by
        rw [← mul_assoc, div_mul_cancel₀ ε' hL_ne]
      have hc2 : ε' / L * (L * v.2) = ε' * v.2 := by
        rw [← mul_assoc, div_mul_cancel₀ ε' hL_ne]
      rw [hc1, hc2] at h
      exact h
    · rintro ⟨δ', hδ'_pos, hδ'⟩
      refine ⟨δ' / L, div_pos hδ'_pos hL, fun ε hε => ?_⟩
      have hε'_mem : ε * L ∈ Set.Ioo (0 : ℝ) δ' :=
        ⟨mul_pos hε.1 hL, (lt_div_iff₀ hL).mp hε.2⟩
      have h := hδ' (ε * L) hε'_mem
      simpa only [mul_assoc] using h

  have hSqPosOfNe : ∀ d : ℝ × ℝ, d ≠ 0 → 0 < d.1 ^ 2 + d.2 ^ 2 := by
    intro d hd
    by_contra hle
    have h1_nonneg : 0 ≤ d.1 ^ 2 := sq_nonneg d.1
    have h2_nonneg : 0 ≤ d.2 ^ 2 := sq_nonneg d.2
    have h1_zero : d.1 ^ 2 = 0 := by linarith
    have h2_zero : d.2 ^ 2 = 0 := by linarith
    exact hd (Prod.ext (sq_eq_zero_iff.mp h1_zero) (sq_eq_zero_iff.mp h2_zero))

  have hCompactClear : ∀ (K : Set (ℝ × ℝ)) (P_skip : (ℝ × ℝ) × (ℝ × ℝ) → Prop)
      (es : List ((ℝ × ℝ) × (ℝ × ℝ))),
      IsCompact K → K.Nonempty →
      (∀ e ∈ es, ¬ P_skip e → ∀ x ∈ K, x ∉ segment ℝ e.1 e.2) →
      ∃ r : ℝ, 0 < r ∧
        ∀ e ∈ es, ¬ P_skip e → ∀ x ∈ K, ∀ q : ℝ × ℝ, dist q x < r → q ∉ segment ℝ e.1 e.2 := by
    intro K P_skip es hK_comp hK_ne
    induction es with
    | nil =>
        intro _
        exact ⟨1, zero_lt_one, fun _ he => False.elim (List.not_mem_nil he)⟩
    | cons e rest ih =>
        intro h_disj
        obtain ⟨r_rest, hr_rest_pos, hr_rest⟩ :=
          ih (fun e' he' => h_disj e' (List.mem_cons_of_mem e he'))
        by_cases hskip : P_skip e
        · refine ⟨r_rest, hr_rest_pos, fun e' he' hns => ?_⟩
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact False.elim (hns hskip)
          · exact hr_rest e' hmem hns
        · let S_e : Set (ℝ × ℝ) := segment ℝ e.1 e.2
          have hSe_comp : IsCompact S_e := by
            dsimp only [S_e]
            rw [segment_eq_image ℝ e.1 e.2]
            exact isCompact_Icc.image
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))
          have hSe_ne : S_e.Nonempty := ⟨e.1, left_mem_segment ℝ e.1 e.2⟩
          have hProd_comp : IsCompact (K ×ˢ S_e) := hK_comp.prod hSe_comp
          have hProd_ne : (K ×ˢ S_e).Nonempty := hK_ne.prod hSe_ne
          have hDist_cont : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dist z.1 z.2) (K ×ˢ S_e) :=
            (continuous_fst.dist continuous_snd).continuousOn
          obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hProd_comp.exists_isMinOn hProd_ne hDist_cont
          have hx₀_not : x₀ ∉ S_e := h_disj e (by simp) hskip x₀ hx₀
          have hne_xy : x₀ ≠ y₀ := fun heq => hx₀_not (heq ▸ hy₀)
          have hr_e_pos : 0 < dist x₀ y₀ := dist_pos.mpr hne_xy
          refine ⟨min (dist x₀ y₀) r_rest, lt_min hr_e_pos hr_rest_pos,
            fun e' he' hns x hx q hq hmem_seg => ?_⟩
          rcases List.mem_cons.mp he' with rfl | hmem
          · have hmin_xq : dist x₀ y₀ ≤ dist x q :=
              hmin (show (x, q) ∈ K ×ˢ S_e from ⟨hx, hmem_seg⟩)
            have hlt : dist q x < dist x₀ y₀ := lt_of_lt_of_le hq (min_le_left _ _)
            rw [dist_comm x q] at hmin_xq
            linarith
          · have hlt : dist q x < r_rest := lt_of_lt_of_le hq (min_le_right _ _)
            exact hr_rest e' hmem hns x hx q hlt hmem_seg

  have hPlEval : ∀ (Q : List R3), 0 < Q.length →
      ∀ (t : ℝ) (k : Fin Q.length),
        k.val = (Int.floor t % (Q.length : ℤ)).toNat →
        let qa := projXY (Q[k.val]'k.isLt)
        let qb := projXY (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let α := t - (Int.floor t : ℝ)
        projXY (plCurve Q t) = (1 - α) • qa + α • qb := by
    intro Q hQ_pos t k hk
    dsimp only
    let n : ℕ := Q.length
    have hn_ne : Q.length ≠ 0 := Nat.ne_of_gt hQ_pos
    have hn_int_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hQ_pos
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hQ_pos
    let m : ℤ := Int.floor t
    let α : ℝ := t - (m : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp only [α, m]
      linarith [Int.floor_le t]
    have hα1 : α < 1 := by
      dsimp only [α, m]
      linarith [Int.lt_floor_add_one t]
    let q₀ : ℤ := m / (n : ℤ)
    let r₀ : ℤ := m % (n : ℤ)
    have h_div_mod : (n : ℤ) * q₀ + r₀ = m := Int.mul_ediv_add_emod m (n : ℤ)
    have hr₀_nonneg : 0 ≤ r₀ := Int.emod_nonneg m (ne_of_gt hn_int_pos)
    have hr₀_lt : r₀ < (n : ℤ) := Int.emod_lt_of_pos m hn_int_pos
    have hr₀_le : r₀ + 1 ≤ (n : ℤ) := by omega
    have hr₀_real_nonneg : (0 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀_nonneg
    have hr₀_real_le : (r₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hr₀_le
    have hm_real : (m : ℝ) = (n : ℝ) * (q₀ : ℝ) + (r₀ : ℝ) := by exact_mod_cast h_div_mod.symm
    have ht_decomp : t = (n : ℝ) * (q₀ : ℝ) + ((r₀ : ℝ) + α) := by
      dsimp only [α]
      linarith
    have h_div_eq : t / (n : ℝ) = (q₀ : ℝ) + ((r₀ : ℝ) + α) / (n : ℝ) := by
      have hn_real_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real_pos
      rw [ht_decomp, add_div, mul_div_cancel_left₀ _ hn_real_ne]
    have h_rem_nonneg : 0 ≤ ((r₀ : ℝ) + α) / (n : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hn_real_pos)
    have h_rem_lt1 : ((r₀ : ℝ) + α) / (n : ℝ) < 1 :=
      (div_lt_one hn_real_pos).mpr (by linarith)
    have hfl_div : Int.floor (t / (n : ℝ)) = q₀ :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    let s : ℝ := t - (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ)
    have hs_eq : s = (r₀ : ℝ) + α := by
      dsimp only [s]
      rw [hfl_div]
      linarith
    have hfl_s : Int.floor s = r₀ :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hk_nat : (Int.floor s).toNat = k.val := by
      rw [hfl_s]
      exact hk.symm
    have hk_int : (k.val : ℤ) = r₀ := by
      rw [hk]
      exact Int.toNat_of_nonneg hr₀_nonneg
    have hk_real : (k.val : ℝ) = (r₀ : ℝ) := by exact_mod_cast hk_int
    have hs_sub : s - ((Int.floor s).toNat : ℝ) = α := by
      rw [hk_nat, hk_real, hs_eq]
      ring
    have hk_mod : k.val % n = k.val := Nat.mod_eq_of_lt k.isLt
    unfold plCurve
    simp only [hn_ne, ↓reduceDIte]
    change projXY ((1 - (s - ((Int.floor s).toNat : ℝ))) •
        Q[(Int.floor s).toNat % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) +
      (s - ((Int.floor s).toNat : ℝ)) •
        Q[((Int.floor s).toNat + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne))) = _
    rw [hProjLinear, hs_sub]
    have h_idx0 : Q[(Int.floor s).toNat % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) =
        Q[k.val]'k.isLt := by
      congr 1
      rw [hk_nat, hk_mod]
    have h_idx1 : Q[((Int.floor s).toNat + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) =
        Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
      congr 1
      rw [hk_nat]
    rw [h_idx0, h_idx1]

  have hPlEvalFin : ∀ (Q : List R3), 0 < Q.length →
      ∀ (m : Fin Q.length) (β : ℝ), β ∈ Set.Ico (0 : ℝ) 1 →
        projXY (plCurve Q ((m.val : ℝ) + β)) =
          (1 - β) • projXY (Q[m.val]'m.isLt) +
            β • projXY (Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) := by
    intro Q hQ_pos m β hβ
    have hfl : Int.floor ((m.val : ℝ) + β) = (m.val : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hβ.1], by push_cast; linarith [hβ.2]⟩
    have hm_mod : (m.val : ℤ) % (Q.length : ℤ) = (m.val : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast m.isLt)
    have hm_tonat : (Int.floor ((m.val : ℝ) + β) % (Q.length : ℤ)).toNat = m.val := by
      rw [hfl, hm_mod, Int.toNat_natCast]
    have h := hPlEval Q hQ_pos ((m.val : ℝ) + β) m hm_tonat.symm
    dsimp only at h
    have hsub : (m.val : ℝ) + β - (Int.floor ((m.val : ℝ) + β) : ℝ) = β := by
      rw [hfl]; push_cast; ring
    rw [hsub] at h
    exact h

  have hEdgesMem : ∀ e ∈ linkEdges2D polys,
      ∃ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
        let Pj := polys[j.val]'j.isLt
        e = (projXY (Pj[m.val]'m.isLt),
             projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro e he
    unfold linkEdges2D polyEdges2D at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨Pj, hPj_mem, he_Pj⟩
    rw [List.mem_iff_getElem] at hPj_mem
    rcases hPj_mem with ⟨j_val, hj_lt, rfl⟩
    rw [List.mem_map] at he_Pj
    rcases he_Pj with ⟨m_val, hm_range, he_eq⟩
    rw [List.mem_range] at hm_range
    let j : Fin polys.length := ⟨j_val, hj_lt⟩
    let m : Fin (polys[j.val]'j.isLt).length := ⟨m_val, hm_range⟩
    refine ⟨j, m, ?_⟩
    dsimp only [j, m]
    rw [← he_eq]
    have hm1_lt : (m_val + 1) % (polys[j_val]'hj_lt).length < (polys[j_val]'hj_lt).length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hm_range)
    simp [List.getD, List.getElem?_eq_getElem hm_range, List.getElem?_eq_getElem hm1_lt]

  have hIsolBg : ∀ (k : Fin P.length) (α : ℝ),
      IsIsolatedEdgeInteriorPt2D polys c k α →
      let qa := projXY (P[k.val]'k.isLt)
      let qb := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      let pStar := (1 - α) • qa + α • qb
      ∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
        ¬ (j = c ∧ m.val = k.val) →
        let Pj := polys[j.val]'j.isLt
        pStar ∉ segment ℝ (projXY (Pj[m.val]'m.isLt))
          (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro k α hIso
    dsimp only
    rcases hIso with ⟨hα_mem, hIsoUniq⟩
    intro j m hne hseg
    let Pj := polys[j.val]'j.isLt
    have hPj_pos : 0 < Pj.length := Nat.zero_lt_of_lt m.isLt
    rw [segment_eq_image ℝ] at hseg
    rcases hseg with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
    rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
    · let s : ℝ := (m.val : ℝ) + β
      have hs_mem : s ∈ Set.Ico (0 : ℝ) (Pj.length : ℝ) := by
        have hm1 : (m.val : ℝ) + 1 ≤ (Pj.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
        have hm0 : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
        exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
      have hpl : projXY (plCurve Pj s) =
          (1 - α) • projXY (P[k.val]'k.isLt) +
            α • projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
        rw [hPlEvalFin Pj hPj_pos m β ⟨hβ0, hβ_lt⟩]
        exact hβ_eq
      obtain ⟨hj_eq, hs_eq⟩ := hIsoUniq j s hs_mem hpl
      have hm_eq : m.val = k.val := by
        by_contra hmk_ne
        rcases lt_or_gt_of_ne hmk_ne with hlt | hgt
        · have hle : (m.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
          dsimp [s] at hs_eq
          linarith [hα_mem.1]
        · have hle : (k.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
          dsimp [s] at hs_eq
          linarith [hα_mem.2]
      exact hne ⟨hj_eq, hm_eq⟩
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hβ_eq
      let m' : Fin Pj.length := ⟨(m.val + 1) % Pj.length, Nat.mod_lt _ hPj_pos⟩
      let s : ℝ := (m'.val : ℝ)
      have hs_mem : s ∈ Set.Ico (0 : ℝ) (Pj.length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr m'.isLt⟩
      have hpl : projXY (plCurve Pj s) =
          (1 - α) • projXY (P[k.val]'k.isLt) +
            α • projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
        have h0 := hPlEvalFin Pj hPj_pos m' 0 ⟨le_rfl, zero_lt_one⟩
        simp only [add_zero, sub_zero, one_smul, zero_smul] at h0
        rw [h0]
        exact hβ_eq
      obtain ⟨_, hs_eq⟩ := hIsoUniq j s hs_mem hpl
      dsimp only [s] at hs_eq
      have hgt : (k.val : ℝ) < (m'.val : ℝ) := by linarith [hα_mem.1]
      have hlt : (m'.val : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by push_cast; linarith [hα_mem.2]
      have hgt_nat : k.val < m'.val := by exact_mod_cast hgt
      have hlt_nat : m'.val < k.val + 1 := by exact_mod_cast hlt
      omega

  have hVertProps : ∀ (M : ℤ) (k_in k_out : Fin P.length),
      k_in.val = ((M - 1) % (P.length : ℤ)).toNat →
      k_out.val = (M % (P.length : ℤ)).toNat →
      (k_in.val + 1) % P.length = k_out.val ∧
      let q_prev := projXY (P[k_in.val]'k_in.isLt)
      let V := projXY (P[k_out.val]'k_out.isLt)
      let q_next := projXY (P[(k_out.val + 1) % P.length]'(Nat.mod_lt _ hP_pos))
      V - q_prev ≠ 0 ∧
      q_next - V ≠ 0 ∧
      (∀ (κ₁ κ₂ : ℝ), 0 < κ₁ → 0 < κ₂ → κ₂ • (q_next - V) ≠ -(κ₁ • (V - q_prev))) ∧
      (∀ (j : Fin polys.length) (m : Fin (polys[j.val]'j.isLt).length),
        ¬ (j = c ∧ m.val = k_in.val) →
        ¬ (j = c ∧ m.val = k_out.val) →
        let Pj := polys[j.val]'j.isLt
        V ∉ segment ℝ (projXY (Pj[m.val]'m.isLt))
          (projXY (Pj[(m.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))))) := by
    intro M k_in k_out hk_in hk_out
    have hr_in_nonneg : 0 ≤ (M - 1) % (P.length : ℤ) := Int.emod_nonneg _ (ne_of_gt hP_int_pos)
    have hr_out_nonneg : 0 ≤ M % (P.length : ℤ) := Int.emod_nonneg _ (ne_of_gt hP_int_pos)
    have hk_in_int : (k_in.val : ℤ) = (M - 1) % (P.length : ℤ) := by
      rw [hk_in]; exact Int.toNat_of_nonneg hr_in_nonneg
    have hk_out_int : (k_out.val : ℤ) = M % (P.length : ℤ) := by
      rw [hk_out]; exact Int.toNat_of_nonneg hr_out_nonneg
    have h_succ_int : (((k_in.val + 1) % P.length : ℕ) : ℤ) = (k_out.val : ℤ) := by
      rw [Int.natCast_emod]
      push_cast
      rw [hk_in_int, Int.emod_add_emod, sub_add_cancel, ← hk_out_int]
    have h_succ : (k_in.val + 1) % P.length = k_out.val := by exact_mod_cast h_succ_int
    have hk_ne : k_in.val ≠ k_out.val := by
      intro heq
      have hmod : (k_in.val + 1) % P.length = k_in.val := h_succ.trans heq.symm
      by_cases hlt : k_in.val + 1 < P.length
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        omega
      · have heqL : k_in.val + 1 = P.length := by omega
        rw [heqL, Nat.mod_self] at hmod
        omega
    have hP_succ_eq : P[(k_in.val + 1) % P.length]'(Nat.mod_lt _ hP_pos) = P[k_out.val]'k_out.isLt := by
      congr 1
    let q_prev := projXY (P[k_in.val]'k_in.isLt)
    let V := projXY (P[k_out.val]'k_out.isLt)
    let q_next := projXY (P[(k_out.val + 1) % P.length]'(Nat.mod_lt _ hP_pos))
    have hd_in_ne : V - q_prev ≠ 0 := by
      apply sub_ne_zero.mpr
      dsimp only [V, q_prev]
      rw [← hP_succ_eq]
      exact hReg.2.1 P (List.getElem_mem c.isLt) k_in
    have hd_out_ne : q_next - V ≠ 0 :=
      sub_ne_zero.mpr (hReg.2.1 P (List.getElem_mem c.isLt) k_out)
    refine ⟨h_succ, hd_in_ne, hd_out_ne, ?_, ?_⟩
    · intro κ₁ κ₂ hκ₁ hκ₂ h_anti
      let μ : ℝ := (1 / 2) * min (1 / κ₁) (1 / κ₂)
      have hμ_pos : 0 < μ := by
        dsimp only [μ]
        exact mul_pos (by norm_num) (lt_min (one_div_pos.mpr hκ₁) (one_div_pos.mpr hκ₂))
      let δ₁ : ℝ := μ * κ₁
      let δ₂ : ℝ := μ * κ₂
      have hδ₁_pos : 0 < δ₁ := mul_pos hμ_pos hκ₁
      have hδ₂_pos : 0 < δ₂ := mul_pos hμ_pos hκ₂
      have hδ₁_le : δ₁ ≤ 1 / 2 := by
        have hmin1 : min (1 / κ₁) (1 / κ₂) ≤ 1 / κ₁ := min_le_left _ _
        have hμ_le : μ ≤ (1 / 2) * (1 / κ₁) := mul_le_mul_of_nonneg_left hmin1 (by norm_num)
        calc δ₁ = μ * κ₁ := rfl
          _ ≤ ((1 / 2) * (1 / κ₁)) * κ₁ := mul_le_mul_of_nonneg_right hμ_le (le_of_lt hκ₁)
          _ = (1 / 2) * ((1 / κ₁) * κ₁) := by ring
          _ = 1 / 2 := by rw [one_div_mul_cancel (ne_of_gt hκ₁), mul_one]
      have hδ₂_le : δ₂ ≤ 1 / 2 := by
        have hmin2 : min (1 / κ₁) (1 / κ₂) ≤ 1 / κ₂ := min_le_right _ _
        have hμ_le : μ ≤ (1 / 2) * (1 / κ₂) := mul_le_mul_of_nonneg_left hmin2 (by norm_num)
        calc δ₂ = μ * κ₂ := rfl
          _ ≤ ((1 / 2) * (1 / κ₂)) * κ₂ := mul_le_mul_of_nonneg_right hμ_le (le_of_lt hκ₂)
          _ = (1 / 2) * ((1 / κ₂) * κ₂) := by ring
          _ = 1 / 2 := by rw [one_div_mul_cancel (ne_of_gt hκ₂), mul_one]
      let s₁ : ℝ := (k_in.val : ℝ) + (1 - δ₁)
      let s₂ : ℝ := (k_out.val : ℝ) + δ₂
      have hs₁_mem : s₁ ∈ Set.Ioo (k_in.val : ℝ) ((k_in.val : ℝ) + 1) :=
        ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
      have hs₂_mem : s₂ ∈ Set.Ioo (k_out.val : ℝ) ((k_out.val : ℝ) + 1) :=
        ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
      have hpair_ne : (c.val, s₁) ≠ (c.val, s₂) := by
        intro hp_eq
        have hs_eq : s₁ = s₂ := (Prod.mk.inj hp_eq).2
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hle : (k_in.val : ℝ) + 1 ≤ (k_out.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
          linarith [hs₁_mem.2, hs₂_mem.1]
        · have hle : (k_out.val : ℝ) + 1 ≤ (k_in.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
          linarith [hs₂_mem.2, hs₁_mem.1]
      have hanti1 : κ₂ * (q_next.1 - V.1) = -(κ₁ * (V.1 - q_prev.1)) := by
        have h := congrArg Prod.fst h_anti
        simpa using h
      have hanti2 : κ₂ * (q_next.2 - V.2) = -(κ₁ * (V.2 - q_prev.2)) := by
        have h := congrArg Prod.snd h_anti
        simpa using h
      have hproj_eq : projXY (plCurve P s₁) = projXY (plCurve P s₂) := by
        have h1 := hPlEvalFin P hP_pos k_in (1 - δ₁) ⟨by linarith, by linarith⟩
        have h2 := hPlEvalFin P hP_pos k_out δ₂ ⟨le_of_lt hδ₂_pos, by linarith⟩
        change projXY (plCurve P s₁) = _ at h1
        change projXY (plCurve P s₂) = _ at h2
        rw [hP_succ_eq] at h1
        rw [h1, h2]
        dsimp only [q_prev, V, q_next] at hanti1 hanti2 ⊢
        ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, δ₁, δ₂]
          linear_combination -μ * hanti1
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, δ₁, δ₂]
          linear_combination -μ * hanti2
      have hdet := (hReg.2.2.2 c c k_in k_out s₁ hs₁_mem s₂ hs₂_mem hpair_ne hproj_eq).1
      rw [hP_succ_eq] at hdet
      change (V - q_prev).1 * (q_next - V).2 - (V - q_prev).2 * (q_next - V).1 ≠ 0 at hdet
      have hdet_zero :
          κ₁ * κ₂ * ((V - q_prev).1 * (q_next - V).2 - (V - q_prev).2 * (q_next - V).1) = 0 := by
        dsimp only [Prod.fst_sub, Prod.snd_sub]
        linear_combination
          (κ₁ * (V.1 - q_prev.1)) * hanti2 - (κ₁ * (V.2 - q_prev.2)) * hanti1
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hκ₁) (ne_of_gt hκ₂)) hdet hdet_zero
    · intro j m hne_in hne_out
      dsimp only
      intro hseg
      let Pj := polys[j.val]'j.isLt
      have hPj_pos : 0 < Pj.length := Nat.zero_lt_of_lt m.isLt
      rw [segment_eq_image ℝ] at hseg
      rcases hseg with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
      rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
      · let s : ℝ := (m.val : ℝ) + β
        have hs_mem : s ∈ Set.Ico (0 : ℝ) (Pj.length : ℝ) := by
          have hm1 : (m.val : ℝ) + 1 ≤ (Pj.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
          exact ⟨by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) m.val], by dsimp [s]; linarith⟩
        have hpl : projXY (plCurve Pj s) = V := by
          rw [hPlEvalFin Pj hPj_pos m β ⟨hβ0, hβ_lt⟩]
          exact hβ_eq
        obtain ⟨hcj, hs_eq⟩ := hReg.2.2.1 c k_out j s hs_mem hpl.symm
        have hm_eq : m.val = k_out.val := by
          by_contra hmk_ne
          rcases lt_or_gt_of_ne hmk_ne with hlt | hgt
          · have hle : (m.val : ℝ) + 1 ≤ (k_out.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            dsimp [s] at hs_eq; linarith
          · have hle : (k_out.val : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            dsimp [s] at hs_eq; linarith
        exact hne_out ⟨hcj.symm, hm_eq⟩
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hβ_eq
        let m' : Fin Pj.length := ⟨(m.val + 1) % Pj.length, Nat.mod_lt _ hPj_pos⟩
        let s : ℝ := (m'.val : ℝ)
        have hs_mem : s ∈ Set.Ico (0 : ℝ) (Pj.length : ℝ) :=
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr m'.isLt⟩
        have hpl : projXY (plCurve Pj s) = V := by
          have h0 := hPlEvalFin Pj hPj_pos m' 0 ⟨le_rfl, zero_lt_one⟩
          simp only [add_zero, sub_zero, one_smul, zero_smul] at h0
          rw [h0]
          exact hβ_eq
        obtain ⟨hcj, hs_eq⟩ := hReg.2.2.1 c k_out j s hs_mem hpl.symm
        have hm'_eq : m'.val = k_out.val := Nat.cast_injective hs_eq
        have hPj_eq_P : Pj = P := by
          dsimp only [Pj, P]
          congr 1
          exact congrArg Fin.val hcj.symm
        have hlen_eq : Pj.length = P.length := congrArg List.length hPj_eq_P
        let m_nat : ℕ := m.val
        have hm'_raw : (m_nat + 1) % Pj.length = k_out.val := hm'_eq
        have hmod_eq : (m_nat + 1) % P.length = (k_in.val + 1) % P.length := by
          rw [hlen_eq] at hm'_raw
          exact hm'_raw.trans h_succ.symm
        have hm_lt : m_nat < P.length := hlen_eq ▸ m.isLt
        have hmk_eq : m.val = k_in.val := by
          change m_nat = k_in.val
          by_cases hm1 : m_nat + 1 < P.length <;> by_cases hk1 : k_in.val + 1 < P.length
          · rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hk1] at hmod_eq; omega
          · have hkL : k_in.val + 1 = P.length := by omega
            rw [Nat.mod_eq_of_lt hm1, hkL, Nat.mod_self] at hmod_eq; omega
          · have hmL : m_nat + 1 = P.length := by omega
            rw [hmL, Nat.mod_self, Nat.mod_eq_of_lt hk1] at hmod_eq; omega
          · omega
        exact hne_in ⟨hcj.symm, hmk_eq⟩

  have hSingleEdge : ∀ (qa qb : ℝ × ℝ) (α₁ α₂ : ℝ),
      qb - qa ≠ 0 →
      (∀ α ∈ Set.uIcc α₁ α₂, ∀ e ∈ linkEdges2D polys,
        e ≠ (qa, qb) → (1 - α) • qa + α • qb ∉ segment ℝ e.1 e.2) →
      let d := qb - qa
      rayGermColor polys ((1 - α₁) • qa + α₁ • qb) (d.2, -d.1) =
        rayGermColor polys ((1 - α₂) • qa + α₂ • qb) (d.2, -d.1) := by
    intro qa qb α₁ α₂ hd_ne h_bg
    dsimp only
    let p₁ : ℝ × ℝ := (1 - α₁) • qa + α₁ • qb
    let p₂ : ℝ × ℝ := (1 - α₂) • qa + α₂ • qb
    let d : ℝ × ℝ := qb - qa
    let n_R : ℝ × ℝ := (d.2, -d.1)
    let p : ℝ → ℝ × ℝ := fun s => (1 - s) • p₁ + s • p₂
    let K : Set (ℝ × ℝ) := p '' Set.Icc (0 : ℝ) 1
    have hp_cont : Continuous p :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hK_comp : IsCompact K := isCompact_Icc.image hp_cont
    have hK_ne : K.Nonempty := ⟨p 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    have hp_affine : ∀ s : ℝ, p s = (1 - ((1 - s) * α₁ + s * α₂)) • qa + ((1 - s) * α₁ + s * α₂) • qb := by
      intro s
      dsimp only [p, p₁, p₂]
      ext <;> simp <;> ring
    have hK_disj : ∀ e ∈ linkEdges2D polys, ¬ (e = (qa, qb)) → ∀ x ∈ K, x ∉ segment ℝ e.1 e.2 := by
      intro e he hne_e x hx
      rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rw [hp_affine s]
      have hα_uIcc : (1 - s) * α₁ + s * α₂ ∈ Set.uIcc α₁ α₂ := by
        rw [← Set.Icc_min_max]
        have hlo1 : (1 - s) * min α₁ α₂ ≤ (1 - s) * α₁ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        have hlo2 : s * min α₁ α₂ ≤ s * α₂ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hs0
        have hhi1 : (1 - s) * α₁ ≤ (1 - s) * max α₁ α₂ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        have hhi2 : s * α₂ ≤ s * max α₁ α₂ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hs0
        exact ⟨by linarith, by linarith⟩
      exact h_bg _ hα_uIcc e he hne_e
    obtain ⟨r, hr_pos, hr_clear⟩ :=
      hCompactClear K (fun e => e = (qa, qb)) (linkEdges2D polys) hK_comp hK_ne hK_disj
    let M_n : ℝ := max |n_R.1| |n_R.2|
    have hMn_nonneg : 0 ≤ M_n := le_trans (abs_nonneg _) (le_max_left _ _)
    have hMn1_pos : 0 < M_n + 1 := by linarith
    let δ₀ : ℝ := r / (M_n + 1)
    have hδ₀_pos : 0 < δ₀ := div_pos hr_pos hMn1_pos
    have hd_sq_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := hSqPosOfNe d hd_ne
    apply hGermEqOfLocal p₁ n_R p₂ n_R δ₀ hδ₀_pos
    intro ε hε
    let γ_ε : ℝ → ℝ × ℝ := fun s => p s + ε • n_R
    have hγ_cont : ContinuousOn γ_ε (Set.Icc (0 : ℝ) 1) :=
      (hp_cont.add continuous_const).continuousOn
    have hγ_avoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ_ε s) := by
      intro s hs e he
      by_cases he_eq : e = (qa, qb)
      · subst he_eq
        intro hseg
        rw [segment_eq_image ℝ] at hseg
        rcases hseg with ⟨β, _, hβ_eq⟩
        dsimp only at hβ_eq
        have h_eq : (1 - β) • qa + β • qb =
            (1 - ((1 - s) * α₁ + s * α₂)) • qa + ((1 - s) * α₁ + s * α₂) • qb + ε • n_R := by
          rw [hβ_eq]
          dsimp only [γ_ε]
          rw [hp_affine s]
        have h1 : (1 - β) * qa.1 + β * qb.1 =
            (1 - ((1 - s) * α₁ + s * α₂)) * qa.1 + ((1 - s) * α₁ + s * α₂) * qb.1 +
              ε * (qb.2 - qa.2) := by
          have h := congrArg Prod.fst h_eq
          simpa [n_R, d] using h
        have h2 : (1 - β) * qa.2 + β * qb.2 =
            (1 - ((1 - s) * α₁ + s * α₂)) * qa.2 + ((1 - s) * α₁ + s * α₂) * qb.2 +
              ε * -(qb.1 - qa.1) := by
          have h := congrArg Prod.snd h_eq
          simpa [n_R, d] using h
        have h_zero : ε * (d.1 ^ 2 + d.2 ^ 2) = 0 := by
          simp only [d, Prod.fst_sub, Prod.snd_sub]
          linear_combination -(qb.2 - qa.2) * h1 + (qb.1 - qa.1) * h2
        have h_pos : 0 < ε * (d.1 ^ 2 + d.2 ^ 2) := mul_pos hε.1 hd_sq_pos
        linarith
      · have hdist : dist (γ_ε s) (p s) < r := by
          have h_bd : ε * M_n < r := by
            have hlt1 : ε * M_n < ε * (M_n + 1) := by linarith [hε.1]
            have hlt2 : ε * (M_n + 1) < δ₀ * (M_n + 1) := mul_lt_mul_of_pos_right hε.2 hMn1_pos
            have heq_r : δ₀ * (M_n + 1) = r := div_mul_cancel₀ r (ne_of_gt hMn1_pos)
            linarith
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq]
            have hsub : (γ_ε s).1 - (p s).1 = ε * n_R.1 := by simp [γ_ε]
            rw [hsub, abs_mul, abs_of_pos hε.1]
            have hle : ε * |n_R.1| ≤ ε * M_n :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hε.1)
            linarith
          · rw [Real.dist_eq]
            have hsub : (γ_ε s).2 - (p s).2 = ε * n_R.2 := by simp [γ_ε]
            rw [hsub, abs_mul, abs_of_pos hε.1]
            have hle : ε * |n_R.2| ≤ ε * M_n :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hε.1)
            linarith
        exact hr_clear e he he_eq (p s) ⟨s, hs, rfl⟩ (γ_ε s) hdist
    have hpath_eq := hPath γ_ε hγ_cont hγ_avoid
    have h0 : γ_ε 0 = (p₁.1 + ε * n_R.1, p₁.2 + ε * n_R.2) := by
      ext <;> simp [γ_ε, p]
    have h1 : γ_ε 1 = (p₂.1 + ε * n_R.1, p₂.2 + ε * n_R.2) := by
      ext <;> simp [γ_ε, p]
    rw [h0, h1] at hpath_eq
    exact hpath_eq

  have hUnitAbs : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → |x| ≤ 1 ∧ |y| ≤ 1 := by
    intro x y hxy
    have hy_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    have hx_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    exact ⟨(sq_le_one_iff_abs_le_one x).mp (by linarith),
           (sq_le_one_iff_abs_le_one y).mp (by linarith)⟩

  have hCoordBound : ∀ (c₁ c₂ c₃ u₁ u₂ u₃ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      |u₁| ≤ 1 → |u₂| ≤ 1 → |u₃| ≤ 1 →
      |c₁ * u₁ + c₂ * u₂ + c₃ * u₃| ≤ c₁ + c₂ + c₃ := by
    intro c₁ c₂ c₃ u₁ u₂ u₃ hc₁ hc₂ hc₃ hu₁ hu₂ hu₃
    have h1 : |c₁ * u₁| ≤ c₁ := by
      rw [abs_mul, abs_of_nonneg hc₁]; exact mul_le_of_le_one_right hc₁ hu₁
    have h2 : |c₂ * u₂| ≤ c₂ := by
      rw [abs_mul, abs_of_nonneg hc₂]; exact mul_le_of_le_one_right hc₂ hu₂
    have h3 : |c₃ * u₃| ≤ c₃ := by
      rw [abs_mul, abs_of_nonneg hc₃]; exact mul_le_of_le_one_right hc₃ hu₃
    have h12 := abs_add_le (c₁ * u₁) (c₂ * u₂)
    have h123 := abs_add_le (c₁ * u₁ + c₂ * u₂) (c₃ * u₃)
    linarith

  have hConvPos : ∀ (t X Y : ℝ), 0 ≤ t → t ≤ 1 → 0 < X → 0 < Y → 0 < (1 - t) * X + t * Y := by
    intro t X Y ht0 ht1 hX hY
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith) (le_of_lt hX))
        (mul_pos ht_pos hY)

  
  have hCornerBridge : ∀ (q_prev V q_next : ℝ × ℝ),
      V - q_prev ≠ 0 →
      q_next - V ≠ 0 →
      (∀ (κ₁ κ₂ : ℝ), 0 < κ₁ → 0 < κ₂ → κ₂ • (q_next - V) ≠ -(κ₁ • (V - q_prev))) →
      (∀ e ∈ linkEdges2D polys,
        ¬ (e = (q_prev, V) ∨ e = (V, q_next)) → V ∉ segment ℝ e.1 e.2) →
      let d_in := V - q_prev
      let d_out := q_next - V
      ∃ τ_V : ℝ, 0 < τ_V ∧ τ_V ≤ 1 / 2 ∧
        ∀ τ₁ ∈ Set.Ioo (0 : ℝ) τ_V, ∀ τ₂ ∈ Set.Ioo (0 : ℝ) τ_V,
          rayGermColor polys ((1 - τ₁) • V + τ₁ • q_prev) (d_in.2, -d_in.1) =
            rayGermColor polys ((1 - τ₂) • V + τ₂ • q_next) (d_out.2, -d_out.1) := by
    intro q_prev V q_next hd_in_ne hd_out_ne hNoFold hV_bg
    dsimp only
    obtain ⟨ρ_V, hρ_pos, hρ_clear⟩ :=
      hCompactClear {V} (fun e => e = (q_prev, V) ∨ e = (V, q_next)) (linkEdges2D polys)
        isCompact_singleton (Set.singleton_nonempty V)
        (fun e he hns x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hV_bg e he hns)
    let d_in : ℝ × ℝ := V - q_prev
    let d_out : ℝ × ℝ := q_next - V
    have hd_in_sq_pos : 0 < d_in.1 ^ 2 + d_in.2 ^ 2 := hSqPosOfNe d_in hd_in_ne
    have hd_out_sq_pos : 0 < d_out.1 ^ 2 + d_out.2 ^ 2 := hSqPosOfNe d_out hd_out_ne
    let L_in : ℝ := Real.sqrt (d_in.1 ^ 2 + d_in.2 ^ 2)
    let L_out : ℝ := Real.sqrt (d_out.1 ^ 2 + d_out.2 ^ 2)
    have hL_in_pos : 0 < L_in := Real.sqrt_pos_of_pos hd_in_sq_pos
    have hL_out_pos : 0 < L_out := Real.sqrt_pos_of_pos hd_out_sq_pos
    have hL_in_ne : L_in ≠ 0 := ne_of_gt hL_in_pos
    have hL_out_ne : L_out ≠ 0 := ne_of_gt hL_out_pos
    have hL_in_sq : L_in ^ 2 = d_in.1 ^ 2 + d_in.2 ^ 2 := Real.sq_sqrt (le_of_lt hd_in_sq_pos)
    have hL_out_sq : L_out ^ 2 = d_out.1 ^ 2 + d_out.2 ^ 2 := Real.sq_sqrt (le_of_lt hd_out_sq_pos)
    let dhat_in : ℝ × ℝ := (d_in.1 / L_in, d_in.2 / L_in)
    let dhat_out : ℝ × ℝ := (d_out.1 / L_out, d_out.2 / L_out)
    let u_in : ℝ × ℝ := (-dhat_in.1, -dhat_in.2)
    let u_out : ℝ × ℝ := dhat_out
    let n_in : ℝ × ℝ := (dhat_in.2, -dhat_in.1)
    let n_out : ℝ × ℝ := (dhat_out.2, -dhat_out.1)
    let w_V : ℝ × ℝ := (n_in.1 + n_out.1, n_in.2 + n_out.2)
    have hdhat_in_unit : dhat_in.1 ^ 2 + dhat_in.2 ^ 2 = 1 := by
      dsimp only [dhat_in]
      rw [div_pow, div_pow, ← add_div, ← hL_in_sq, div_self (pow_ne_zero 2 hL_in_ne)]
    have hdhat_out_unit : dhat_out.1 ^ 2 + dhat_out.2 ^ 2 = 1 := by
      dsimp only [dhat_out]
      rw [div_pow, div_pow, ← add_div, ← hL_out_sq, div_self (pow_ne_zero 2 hL_out_ne)]
    obtain ⟨hdhat_in_1, hdhat_in_2⟩ := hUnitAbs dhat_in.1 dhat_in.2 hdhat_in_unit
    obtain ⟨hdhat_out_1, hdhat_out_2⟩ := hUnitAbs dhat_out.1 dhat_out.2 hdhat_out_unit
    have hu_in_1 : |u_in.1| ≤ 1 := by dsimp [u_in]; rw [abs_neg]; exact hdhat_in_1
    have hu_in_2 : |u_in.2| ≤ 1 := by dsimp [u_in]; rw [abs_neg]; exact hdhat_in_2
    have hn_in_1 : |n_in.1| ≤ 1 := hdhat_in_2
    have hn_in_2 : |n_in.2| ≤ 1 := by dsimp [n_in]; rw [abs_neg]; exact hdhat_in_1
    have hn_out_1 : |n_out.1| ≤ 1 := hdhat_out_2
    have hn_out_2 : |n_out.2| ≤ 1 := by dsimp [n_out]; rw [abs_neg]; exact hdhat_out_1
    let Δ : ℝ := dhat_in.1 * dhat_out.2 - dhat_in.2 * dhat_out.1
    have hdot_nin_uin : dot2D n_in u_in = 0 := by dsimp [dot2D, n_in, u_in]; ring
    have hdot_nout_uout : dot2D n_out u_out = 0 := by dsimp [dot2D, n_out, u_out]; ring
    have hdot_nin_uout : dot2D n_in u_out = -Δ := by dsimp [dot2D, n_in, u_out, Δ]; ring
    have hdot_nout_uin : dot2D n_out u_in = -Δ := by dsimp [dot2D, n_out, u_in, Δ]; ring
    have hdot_nin_self : dot2D n_in n_in = 1 := by
      dsimp [dot2D, n_in]; linear_combination hdhat_in_unit
    have hdot_nout_self : dot2D n_out n_out = 1 := by
      dsimp [dot2D, n_out]; linear_combination hdhat_out_unit
    have hdot_comm : dot2D n_out n_in = dot2D n_in n_out := by dsimp [dot2D]; ring
    have hBisectId : 2 * (1 + dot2D n_in n_out) = (n_in.1 + n_out.1) ^ 2 + (n_in.2 + n_out.2) ^ 2 := by
      dsimp [dot2D, n_in, n_out]
      linear_combination -hdhat_in_unit - hdhat_out_unit
    have hBisectPos : 0 < 1 + dot2D n_in n_out := by
      by_contra hle
      have hsq_le : (n_in.1 + n_out.1) ^ 2 + (n_in.2 + n_out.2) ^ 2 ≤ 0 := by linarith
      have hs1_nonneg : 0 ≤ (n_in.1 + n_out.1) ^ 2 := sq_nonneg _
      have hs2_nonneg : 0 ≤ (n_in.2 + n_out.2) ^ 2 := sq_nonneg _
      have hz1 : n_in.1 + n_out.1 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hz2 : n_in.2 + n_out.2 = 0 := sq_eq_zero_iff.mp (by linarith)
      have h_anti : (1 / L_out) • d_out = -((1 / L_in) • d_in) := by
        dsimp only [n_in, n_out, dhat_in, dhat_out] at hz1 hz2
        ext
        · simp only [Prod.smul_fst, Prod.fst_neg, smul_eq_mul, one_div]
          linarith [show d_out.1 / L_out = L_out⁻¹ * d_out.1 by ring,
                    show d_in.1 / L_in = L_in⁻¹ * d_in.1 by ring]
        · simp only [Prod.smul_snd, Prod.snd_neg, smul_eq_mul, one_div]
          linarith [show d_out.2 / L_out = L_out⁻¹ * d_out.2 by ring,
                    show d_in.2 / L_in = L_in⁻¹ * d_in.2 by ring]
      exact hNoFold (1 / L_in) (1 / L_out)
        (one_div_pos.mpr hL_in_pos) (one_div_pos.mpr hL_out_pos) h_anti
    have hDotGtNegOne : -1 < dot2D n_in n_out := by linarith
    have hSegInRay : ∀ w ∈ segment ℝ q_prev V,
        ∃ s : ℝ, 0 ≤ s ∧ (w.1 - V.1, w.2 - V.2) = (s * u_in.1, s * u_in.2) := by
      intro w hw
      rw [segment_eq_image ℝ] at hw
      rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨(1 - θ) * L_in, mul_nonneg (by linarith) (le_of_lt hL_in_pos), ?_⟩
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, u_in, dhat_in, d_in, Prod.fst_sub]
        calc (1 - θ) * q_prev.1 + θ * V.1 - V.1
            = -(1 - θ) * (V.1 - q_prev.1) := by ring
          _ = -(1 - θ) * (L_in * ((V.1 - q_prev.1) / L_in)) := by rw [mul_div_cancel₀ _ hL_in_ne]
          _ = (1 - θ) * L_in * -((V.1 - q_prev.1) / L_in) := by ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, u_in, dhat_in, d_in, Prod.snd_sub]
        calc (1 - θ) * q_prev.2 + θ * V.2 - V.2
            = -(1 - θ) * (V.2 - q_prev.2) := by ring
          _ = -(1 - θ) * (L_in * ((V.2 - q_prev.2) / L_in)) := by rw [mul_div_cancel₀ _ hL_in_ne]
          _ = (1 - θ) * L_in * -((V.2 - q_prev.2) / L_in) := by ring
    have hSegOutRay : ∀ w ∈ segment ℝ V q_next,
        ∃ s : ℝ, 0 ≤ s ∧ (w.1 - V.1, w.2 - V.2) = (s * u_out.1, s * u_out.2) := by
      intro w hw
      rw [segment_eq_image ℝ] at hw
      rcases hw with ⟨θ, ⟨hθ0, _⟩, rfl⟩
      refine ⟨θ * L_out, mul_nonneg hθ0 (le_of_lt hL_out_pos), ?_⟩
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, u_out, dhat_out, d_out, Prod.fst_sub]
        calc (1 - θ) * V.1 + θ * q_next.1 - V.1
            = θ * (q_next.1 - V.1) := by ring
          _ = θ * (L_out * ((q_next.1 - V.1) / L_out)) := by rw [mul_div_cancel₀ _ hL_out_ne]
          _ = θ * L_out * ((q_next.1 - V.1) / L_out) := by ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, u_out, dhat_out, d_out, Prod.snd_sub]
        calc (1 - θ) * V.2 + θ * q_next.2 - V.2
            = θ * (q_next.2 - V.2) := by ring
          _ = θ * (L_out * ((q_next.2 - V.2) / L_out)) := by rw [mul_div_cancel₀ _ hL_out_ne]
          _ = θ * L_out * ((q_next.2 - V.2) / L_out) := by ring
    let τ_V : ℝ := min (1 / 2) (min (ρ_V / (4 * L_in)) (ρ_V / (4 * L_out)))
    have hτV_pos : 0 < τ_V :=
      lt_min (by norm_num)
        (lt_min (div_pos hρ_pos (by linarith)) (div_pos hρ_pos (by linarith)))
    have hτV_half : τ_V ≤ 1 / 2 := min_le_left _ _
    refine ⟨τ_V, hτV_pos, hτV_half, fun τ₁ hτ₁ τ₂ hτ₂ => ?_⟩
    let A₁ : ℝ := τ₁ * L_in
    let A₂ : ℝ := τ₂ * L_out
    have hA₁_pos : 0 < A₁ := mul_pos hτ₁.1 hL_in_pos
    have hA₂_pos : 0 < A₂ := mul_pos hτ₂.1 hL_out_pos
    have hA₁_lt : A₁ < ρ_V / 4 := by
      have hlt : τ₁ < ρ_V / (4 * L_in) :=
        lt_of_lt_of_le hτ₁.2 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hm := mul_lt_mul_of_pos_right hlt hL_in_pos
      have hrhs : ρ_V / (4 * L_in) * L_in = ρ_V / 4 := by
        calc ρ_V / (4 * L_in) * L_in = (ρ_V / 4) / L_in * L_in := by rw [div_div]
          _ = ρ_V / 4 := div_mul_cancel₀ _ hL_in_ne
      dsimp only [A₁]
      linarith
    have hA₂_lt : A₂ < ρ_V / 4 := by
      have hlt : τ₂ < ρ_V / (4 * L_out) :=
        lt_of_lt_of_le hτ₂.2 (le_trans (min_le_right _ _) (min_le_right _ _))
      have hm := mul_lt_mul_of_pos_right hlt hL_out_pos
      have hrhs : ρ_V / (4 * L_out) * L_out = ρ_V / 4 := by
        calc ρ_V / (4 * L_out) * L_out = (ρ_V / 4) / L_out * L_out := by rw [div_div]
          _ = ρ_V / 4 := div_mul_cancel₀ _ hL_out_ne
      dsimp only [A₂]
      linarith
    let p_in : ℝ × ℝ := (1 - τ₁) • V + τ₁ • q_prev
    let p_out : ℝ × ℝ := (1 - τ₂) • V + τ₂ • q_next
    have hp_in_eq : p_in = (V.1 + A₁ * u_in.1, V.2 + A₁ * u_in.2) := by
      dsimp only [p_in, A₁, u_in, dhat_in, d_in]
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, Prod.fst_sub]
        calc (1 - τ₁) * V.1 + τ₁ * q_prev.1 = V.1 - τ₁ * (V.1 - q_prev.1) := by ring
          _ = V.1 - τ₁ * (L_in * ((V.1 - q_prev.1) / L_in)) := by rw [mul_div_cancel₀ _ hL_in_ne]
          _ = V.1 + τ₁ * L_in * -((V.1 - q_prev.1) / L_in) := by ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_sub]
        calc (1 - τ₁) * V.2 + τ₁ * q_prev.2 = V.2 - τ₁ * (V.2 - q_prev.2) := by ring
          _ = V.2 - τ₁ * (L_in * ((V.2 - q_prev.2) / L_in)) := by rw [mul_div_cancel₀ _ hL_in_ne]
          _ = V.2 + τ₁ * L_in * -((V.2 - q_prev.2) / L_in) := by ring
    have hp_out_eq : p_out = (V.1 + A₂ * u_out.1, V.2 + A₂ * u_out.2) := by
      dsimp only [p_out, A₂, u_out, dhat_out, d_out]
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, Prod.fst_sub]
        calc (1 - τ₂) * V.1 + τ₂ * q_next.1 = V.1 + τ₂ * (q_next.1 - V.1) := by ring
          _ = V.1 + τ₂ * (L_out * ((q_next.1 - V.1) / L_out)) := by rw [mul_div_cancel₀ _ hL_out_ne]
          _ = V.1 + τ₂ * L_out * ((q_next.1 - V.1) / L_out) := by ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_sub]
        calc (1 - τ₂) * V.2 + τ₂ * q_next.2 = V.2 + τ₂ * (q_next.2 - V.2) := by ring
          _ = V.2 + τ₂ * (L_out * ((q_next.2 - V.2) / L_out)) := by rw [mul_div_cancel₀ _ hL_out_ne]
          _ = V.2 + τ₂ * L_out * ((q_next.2 - V.2) / L_out) := by ring
    let δ_br : ℝ := if 0 ≤ Δ then ρ_V / 8 else min (ρ_V / 8) ((1 / 2) * min A₁ A₂ * (-Δ))
    have hδ_br_pos : 0 < δ_br := by
      dsimp only [δ_br]
      split_ifs with hΔ
      · linarith
      · have hminA : 0 < min A₁ A₂ := lt_min hA₁_pos hA₂_pos
        exact lt_min (by linarith) (mul_pos (by linarith) (by linarith))
    have hδ_br_le : δ_br ≤ ρ_V / 8 := by
      dsimp only [δ_br]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hUnitGerms : rayGermColor polys p_in n_in = rayGermColor polys p_out n_out := by
      apply hGermEqOfLocal p_in n_in p_out n_out δ_br hδ_br_pos
      intro ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_lt_ρ : ε < ρ_V / 8 := lt_of_lt_of_le hε.2 hδ_br_le
      let z_in : ℝ × ℝ := (p_in.1 + ε * n_in.1, p_in.2 + ε * n_in.2)
      let z_mid : ℝ × ℝ := (V.1 + ε * w_V.1, V.2 + ε * w_V.2)
      let z_out : ℝ × ℝ := (p_out.1 + ε * n_out.1, p_out.2 + ε * n_out.2)
      let γ₁ : ℝ → ℝ × ℝ := fun t => (1 - t) • z_in + t • z_mid
      let γ₂ : ℝ → ℝ × ℝ := fun t => (1 - t) • z_mid + t • z_out
      let subV : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 - V.1, x.2 - V.2)
      have hdot_conv : ∀ (n a b : ℝ × ℝ) (t : ℝ),
          dot2D n (subV ((1 - t) • a + t • b)) =
            (1 - t) * dot2D n (subV a) + t * dot2D n (subV b) := by
        intro n a b t
        dsimp only [dot2D, subV]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      have hsub_zin : subV z_in = (A₁ * u_in.1 + ε * n_in.1, A₁ * u_in.2 + ε * n_in.2) := by
        dsimp only [subV, z_in]; rw [hp_in_eq]; ext <;> simp <;> ring
      have hsub_zmid : subV z_mid = (ε * (n_in.1 + n_out.1), ε * (n_in.2 + n_out.2)) := by
        dsimp only [subV, z_mid, w_V]; ext <;> simp
      have hsub_zout : subV z_out = (A₂ * u_out.1 + ε * n_out.1, A₂ * u_out.2 + ε * n_out.2) := by
        dsimp only [subV, z_out]; rw [hp_out_eq]; ext <;> simp <;> ring
      have hdot_nin_zin : 0 < dot2D n_in (subV z_in) := by
        have heq : dot2D n_in (subV z_in) = A₁ * dot2D n_in u_in + ε * dot2D n_in n_in := by
          rw [hsub_zin]; dsimp [dot2D]; ring
        rw [heq, hdot_nin_uin, hdot_nin_self]; linarith
      have hdot_nin_zmid : 0 < dot2D n_in (subV z_mid) := by
        have heq : dot2D n_in (subV z_mid) = ε * (dot2D n_in n_in + dot2D n_in n_out) := by
          rw [hsub_zmid]; dsimp [dot2D]; ring
        rw [heq, hdot_nin_self]
        exact mul_pos hε_pos hBisectPos
      have hdot_nout_zmid : 0 < dot2D n_out (subV z_mid) := by
        have heq : dot2D n_out (subV z_mid) = ε * (dot2D n_out n_in + dot2D n_out n_out) := by
          rw [hsub_zmid]; dsimp [dot2D]; ring
        rw [heq, hdot_comm, hdot_nout_self, show dot2D n_in n_out + 1 = 1 + dot2D n_in n_out by ring]
        exact mul_pos hε_pos hBisectPos
      have hdot_nout_zout : 0 < dot2D n_out (subV z_out) := by
        have heq : dot2D n_out (subV z_out) = A₂ * dot2D n_out u_out + ε * dot2D n_out n_out := by
          rw [hsub_zout]; dsimp [dot2D]; ring
        rw [heq, hdot_nout_uout, hdot_nout_self]; linarith
      have hγ₁_cont : ContinuousOn γ₁ (Set.Icc (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn
      have hγ₂_cont : ContinuousOn γ₂ (Set.Icc (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn
      have hγ₁_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ₁ t) := by
        intro t ⟨ht0, ht1⟩ e he
        have hc1_nonneg : 0 ≤ (1 - t) * A₁ := mul_nonneg (by linarith) (le_of_lt hA₁_pos)
        have hc1_le : (1 - t) * A₁ ≤ A₁ := mul_le_of_le_one_left (le_of_lt hA₁_pos) (by linarith)
        have hc3_nonneg : 0 ≤ t * ε := mul_nonneg ht0 (le_of_lt hε_pos)
        have hc3_le : t * ε ≤ ε := mul_le_of_le_one_left (le_of_lt hε_pos) ht1
        have hdist1 : dist (γ₁ t) V < ρ_V := by
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq]
            have hsub : (γ₁ t).1 - V.1 =
                ((1 - t) * A₁) * u_in.1 + ε * n_in.1 + (t * ε) * n_out.1 := by
              dsimp only [γ₁, z_in, z_mid, w_V]; rw [hp_in_eq]; simp; ring
            rw [hsub]
            have hbd := hCoordBound ((1 - t) * A₁) ε (t * ε) u_in.1 n_in.1 n_out.1
              hc1_nonneg (le_of_lt hε_pos) hc3_nonneg hu_in_1 hn_in_1 hn_out_1
            linarith
          · rw [Real.dist_eq]
            have hsub : (γ₁ t).2 - V.2 =
                ((1 - t) * A₁) * u_in.2 + ε * n_in.2 + (t * ε) * n_out.2 := by
              dsimp only [γ₁, z_in, z_mid, w_V]; rw [hp_in_eq]; simp; ring
            rw [hsub]
            have hbd := hCoordBound ((1 - t) * A₁) ε (t * ε) u_in.2 n_in.2 n_out.2
              hc1_nonneg (le_of_lt hε_pos) hc3_nonneg hu_in_2 hn_in_2 hn_out_2
            linarith
        have hpos_nin : 0 < dot2D n_in (subV (γ₁ t)) := by
          dsimp only [γ₁]
          rw [hdot_conv]
          exact hConvPos t _ _ ht0 ht1 hdot_nin_zin hdot_nin_zmid
        by_cases he_in : e = (q_prev, V)
        · subst he_in
          intro hseg
          obtain ⟨s, _, hs_eq⟩ := hSegInRay (γ₁ t) hseg
          have hzero : dot2D n_in (subV (γ₁ t)) = 0 := by
            change dot2D n_in ((γ₁ t).1 - V.1, (γ₁ t).2 - V.2) = 0
            rw [hs_eq]
            have hlin : dot2D n_in (s * u_in.1, s * u_in.2) = s * dot2D n_in u_in := by
              dsimp [dot2D]; ring
            rw [hlin, hdot_nin_uin, mul_zero]
          linarith
        · by_cases he_out : e = (V, q_next)
          · subst he_out
            intro hseg
            obtain ⟨s, hs0, hs_eq⟩ := hSegOutRay (γ₁ t) hseg
            by_cases hΔ : 0 ≤ Δ
            · have hle0 : dot2D n_in (subV (γ₁ t)) ≤ 0 := by
                change dot2D n_in ((γ₁ t).1 - V.1, (γ₁ t).2 - V.2) ≤ 0
                rw [hs_eq]
                have hlin : dot2D n_in (s * u_out.1, s * u_out.2) = s * dot2D n_in u_out := by
                  dsimp [dot2D]; ring
                rw [hlin, hdot_nin_uout]
                have hsΔ : 0 ≤ s * Δ := mul_nonneg hs0 hΔ
                linarith
              linarith
            · have hnegΔ : 0 < -Δ := by linarith
              have hδ_le_A₁ : δ_br ≤ (1 / 2) * A₁ * (-Δ) := by
                simp only [δ_br, hΔ, ↓reduceIte]
                have hmin_le : min A₁ A₂ ≤ A₁ := min_le_left _ _
                have hm1 : (1 / 2) * min A₁ A₂ ≤ (1 / 2) * A₁ := by linarith
                exact le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right hm1 (le_of_lt hnegΔ))
              have hA₁Δ_pos : 0 < A₁ * (-Δ) := mul_pos hA₁_pos hnegΔ
              have hε_lt_A₁Δ : ε < A₁ * (-Δ) := by linarith [hε.2]
              have hdot_nout_zin : 0 < dot2D n_out (subV z_in) := by
                have heq : dot2D n_out (subV z_in) =
                    A₁ * dot2D n_out u_in + ε * dot2D n_out n_in := by
                  rw [hsub_zin]; dsimp [dot2D]; ring
                rw [heq, hdot_nout_uin, hdot_comm]
                have hgt : ε * (-1) < ε * dot2D n_in n_out :=
                  mul_lt_mul_of_pos_left hDotGtNegOne hε_pos
                linarith
              have hpos_nout : 0 < dot2D n_out (subV (γ₁ t)) := by
                dsimp only [γ₁]; rw [hdot_conv]
                exact hConvPos t _ _ ht0 ht1 hdot_nout_zin hdot_nout_zmid
              have hzero : dot2D n_out (subV (γ₁ t)) = 0 := by
                change dot2D n_out ((γ₁ t).1 - V.1, (γ₁ t).2 - V.2) = 0
                rw [hs_eq]
                have hlin : dot2D n_out (s * u_out.1, s * u_out.2) = s * dot2D n_out u_out := by
                  dsimp [dot2D]; ring
                rw [hlin, hdot_nout_uout, mul_zero]
              linarith
          · exact hρ_clear e he (fun h => h.elim he_in he_out) V (Set.mem_singleton V) (γ₁ t) hdist1
      have hγ₂_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ₂ t) := by
        intro t ⟨ht0, ht1⟩ e he
        have hc1_nonneg : 0 ≤ t * A₂ := mul_nonneg ht0 (le_of_lt hA₂_pos)
        have hc1_le : t * A₂ ≤ A₂ := mul_le_of_le_one_left (le_of_lt hA₂_pos) ht1
        have hc2_nonneg : 0 ≤ (1 - t) * ε := mul_nonneg (by linarith) (le_of_lt hε_pos)
        have hc2_le : (1 - t) * ε ≤ ε := mul_le_of_le_one_left (le_of_lt hε_pos) (by linarith)
        have hdist2 : dist (γ₂ t) V < ρ_V := by
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq]
            have hsub : (γ₂ t).1 - V.1 =
                (t * A₂) * u_out.1 + ((1 - t) * ε) * n_in.1 + ε * n_out.1 := by
              dsimp only [γ₂, z_mid, z_out, w_V]; rw [hp_out_eq]; simp; ring
            rw [hsub]
            have hbd := hCoordBound (t * A₂) ((1 - t) * ε) ε u_out.1 n_in.1 n_out.1
              hc1_nonneg hc2_nonneg (le_of_lt hε_pos) hdhat_out_1 hn_in_1 hn_out_1
            linarith
          · rw [Real.dist_eq]
            have hsub : (γ₂ t).2 - V.2 =
                (t * A₂) * u_out.2 + ((1 - t) * ε) * n_in.2 + ε * n_out.2 := by
              dsimp only [γ₂, z_mid, z_out, w_V]; rw [hp_out_eq]; simp; ring
            rw [hsub]
            have hbd := hCoordBound (t * A₂) ((1 - t) * ε) ε u_out.2 n_in.2 n_out.2
              hc1_nonneg hc2_nonneg (le_of_lt hε_pos) hdhat_out_2 hn_in_2 hn_out_2
            linarith
        have hpos_nout : 0 < dot2D n_out (subV (γ₂ t)) := by
          dsimp only [γ₂]
          rw [hdot_conv]
          exact hConvPos t _ _ ht0 ht1 hdot_nout_zmid hdot_nout_zout
        by_cases he_out : e = (V, q_next)
        · subst he_out
          intro hseg
          obtain ⟨s, _, hs_eq⟩ := hSegOutRay (γ₂ t) hseg
          have hzero : dot2D n_out (subV (γ₂ t)) = 0 := by
            change dot2D n_out ((γ₂ t).1 - V.1, (γ₂ t).2 - V.2) = 0
            rw [hs_eq]
            have hlin : dot2D n_out (s * u_out.1, s * u_out.2) = s * dot2D n_out u_out := by
              dsimp [dot2D]; ring
            rw [hlin, hdot_nout_uout, mul_zero]
          linarith
        · by_cases he_in : e = (q_prev, V)
          · subst he_in
            intro hseg
            obtain ⟨s, hs0, hs_eq⟩ := hSegInRay (γ₂ t) hseg
            by_cases hΔ : 0 ≤ Δ
            · have hle0 : dot2D n_out (subV (γ₂ t)) ≤ 0 := by
                change dot2D n_out ((γ₂ t).1 - V.1, (γ₂ t).2 - V.2) ≤ 0
                rw [hs_eq]
                have hlin : dot2D n_out (s * u_in.1, s * u_in.2) = s * dot2D n_out u_in := by
                  dsimp [dot2D]; ring
                rw [hlin, hdot_nout_uin]
                have hsΔ : 0 ≤ s * Δ := mul_nonneg hs0 hΔ
                linarith
              linarith
            · have hnegΔ : 0 < -Δ := by linarith
              have hδ_le_A₂ : δ_br ≤ (1 / 2) * A₂ * (-Δ) := by
                simp only [δ_br, hΔ, ↓reduceIte]
                have hmin_le : min A₁ A₂ ≤ A₂ := min_le_right _ _
                have hm1 : (1 / 2) * min A₁ A₂ ≤ (1 / 2) * A₂ := by linarith
                exact le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right hm1 (le_of_lt hnegΔ))
              have hA₂Δ_pos : 0 < A₂ * (-Δ) := mul_pos hA₂_pos hnegΔ
              have hε_lt_A₂Δ : ε < A₂ * (-Δ) := by linarith [hε.2]
              have hdot_nin_zout : 0 < dot2D n_in (subV z_out) := by
                have heq : dot2D n_in (subV z_out) =
                    A₂ * dot2D n_in u_out + ε * dot2D n_in n_out := by
                  rw [hsub_zout]; dsimp [dot2D]; ring
                rw [heq, hdot_nin_uout]
                have hgt : ε * (-1) < ε * dot2D n_in n_out :=
                  mul_lt_mul_of_pos_left hDotGtNegOne hε_pos
                linarith
              have hpos_nin : 0 < dot2D n_in (subV (γ₂ t)) := by
                dsimp only [γ₂]; rw [hdot_conv]
                exact hConvPos t _ _ ht0 ht1 hdot_nin_zmid hdot_nin_zout
              have hzero : dot2D n_in (subV (γ₂ t)) = 0 := by
                change dot2D n_in ((γ₂ t).1 - V.1, (γ₂ t).2 - V.2) = 0
                rw [hs_eq]
                have hlin : dot2D n_in (s * u_in.1, s * u_in.2) = s * dot2D n_in u_in := by
                  dsimp [dot2D]; ring
                rw [hlin, hdot_nin_uin, mul_zero]
              linarith
          · exact hρ_clear e he (fun h => h.elim he_in he_out) V (Set.mem_singleton V) (γ₂ t) hdist2
      have hp1 := hPath γ₁ hγ₁_cont hγ₁_avoid
      have hp2 := hPath γ₂ hγ₂_cont hγ₂_avoid
      have h10 : γ₁ 0 = z_in := by ext <;> simp [γ₁]
      have h11 : γ₁ 1 = z_mid := by ext <;> simp [γ₁]
      have h20 : γ₂ 0 = z_mid := by ext <;> simp [γ₂]
      have h21 : γ₂ 1 = z_out := by ext <;> simp [γ₂]
      rw [h10, h11] at hp1
      rw [h20, h21] at hp2
      exact hp1.trans hp2
    have h_nin_smul : (d_in.2, -d_in.1) = L_in • n_in := by
      dsimp only [n_in, dhat_in]
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, mul_div_cancel₀ _ hL_in_ne]
      · simp only [Prod.smul_snd, smul_eq_mul, mul_neg, mul_div_cancel₀ _ hL_in_ne]
    have h_nout_smul : (d_out.2, -d_out.1) = L_out • n_out := by
      dsimp only [n_out, dhat_out]
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, mul_div_cancel₀ _ hL_out_ne]
      · simp only [Prod.smul_snd, smul_eq_mul, mul_neg, mul_div_cancel₀ _ hL_out_ne]
    change rayGermColor polys p_in (d_in.2, -d_in.1) = rayGermColor polys p_out (d_out.2, -d_out.1)
    rw [h_nin_smul, h_nout_smul,
        hGermPosSmul p_in n_in L_in hL_in_pos,
        hGermPosSmul p_out n_out L_out hL_out_pos]
    exact hUnitGerms

  have hEdgeStep : ∀ (a b : ℝ),
      (∀ t ∈ Set.Ioo a b, (∀ m : ℤ, t ≠ (m : ℝ)) →
        ∃ k : Fin P.length,
          k.val = (Int.floor t % (P.length : ℤ)).toNat ∧
          IsIsolatedEdgeInteriorPt2D polys c k (t - (Int.floor t : ℝ))) →
      ∀ (m : ℤ) (k : Fin P.length),
        k.val = (m % (P.length : ℤ)).toNat →
        ∀ (u₁ u₂ : ℝ),
          u₁ ∈ Set.Ioo a b → u₁ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) →
          u₂ ∈ Set.Ioo a b → u₂ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) →
          let d := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ hP_pos)) -
                   projXY (P[k.val]'k.isLt)
          rayGermColor polys (projXY (plCurve P u₁)) (d.2, -d.1) =
            rayGermColor polys (projXY (plCurve P u₂)) (d.2, -d.1) := by
    intro a b h_isol m k hk u₁ u₂ hu₁_ab hu₁_m hu₂_ab hu₂_m
    dsimp only
    let qa := projXY (P[k.val]'k.isLt)
    let qb := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ hP_pos))
    have hd_ne : qb - qa ≠ 0 :=
      sub_ne_zero.mpr (hReg.2.1 P (List.getElem_mem c.isLt) k)
    let α₁ : ℝ := u₁ - (m : ℝ)
    let α₂ : ℝ := u₂ - (m : ℝ)
    have h_bg : ∀ α ∈ Set.uIcc α₁ α₂, ∀ e ∈ linkEdges2D polys,
        e ≠ (qa, qb) → (1 - α) • qa + α • qb ∉ segment ℝ e.1 e.2 := by
      intro α hα e he he_ne
      rw [← Set.Icc_min_max] at hα
      rcases hα with ⟨hα_lo, hα_hi⟩
      have hmin_gt0 : 0 < min α₁ α₂ := lt_min (by dsimp [α₁]; linarith [hu₁_m.1])
        (by dsimp [α₂]; linarith [hu₂_m.1])
      have hmax_lt1 : max α₁ α₂ < 1 := max_lt (by dsimp [α₁]; linarith [hu₁_m.2])
        (by dsimp [α₂]; linarith [hu₂_m.2])
      have hmin_gta : a - (m : ℝ) < min α₁ α₂ := lt_min (by dsimp [α₁]; linarith [hu₁_ab.1])
        (by dsimp [α₂]; linarith [hu₂_ab.1])
      have hmax_ltb : max α₁ α₂ < b - (m : ℝ) := max_lt (by dsimp [α₁]; linarith [hu₁_ab.2])
        (by dsimp [α₂]; linarith [hu₂_ab.2])
      let t : ℝ := (m : ℝ) + α
      have ht_ab : t ∈ Set.Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      have ht_m : t ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) :=
        ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      have hfl_t : Int.floor t = m :=
        Int.floor_eq_iff.mpr ⟨le_of_lt ht_m.1, ht_m.2⟩
      have ht_not_int : ∀ z : ℤ, t ≠ (z : ℝ) := by
        intro z hz
        have hmz : m = z := by rw [← hfl_t, hz, Int.floor_intCast]
        subst hmz
        linarith [ht_m.1]
      obtain ⟨k', hk'_val, hIso⟩ := h_isol t ht_ab ht_not_int
      have hk'_eq : k' = k := Fin.ext (by rw [hk'_val, hfl_t, ← hk])
      have hsub_t : t - (Int.floor t : ℝ) = α := by rw [hfl_t]; dsimp [t]; ring
      rw [hk'_eq, hsub_t] at hIso
      obtain ⟨j, m_e, he_eq⟩ := hEdgesMem e he
      have hne_jm : ¬ (j = c ∧ m_e.val = k.val) := by
        rintro ⟨rfl, hmk⟩
        apply he_ne
        rw [he_eq]
        have hm_fin : m_e = k := Fin.ext hmk
        rw [hm_fin]
      rw [he_eq]
      exact hIsolBg k α hIso j m_e hne_jm
    have hfl₁ : Int.floor u₁ = m := Int.floor_eq_iff.mpr ⟨le_of_lt hu₁_m.1, hu₁_m.2⟩
    have hfl₂ : Int.floor u₂ = m := Int.floor_eq_iff.mpr ⟨le_of_lt hu₂_m.1, hu₂_m.2⟩
    have hpl₁ : projXY (plCurve P u₁) = (1 - α₁) • qa + α₁ • qb := by
      have h := hPlEval P hP_pos u₁ k (by rw [hfl₁]; exact hk)
      dsimp only at h
      rw [hfl₁] at h
      exact h
    have hpl₂ : projXY (plCurve P u₂) = (1 - α₂) • qa + α₂ • qb := by
      have h := hPlEval P hP_pos u₂ k (by rw [hfl₂]; exact hk)
      dsimp only at h
      rw [hfl₂] at h
      exact h
    rw [hpl₁, hpl₂]
    exact hSingleEdge qa qb α₁ α₂ hd_ne h_bg

  have hVertStep : ∀ (M : ℤ) (k_in k_out : Fin P.length),
      k_in.val = ((M - 1) % (P.length : ℤ)).toNat →
      k_out.val = (M % (P.length : ℤ)).toNat →
      let d_in := projXY (P[(k_in.val + 1) % P.length]'(Nat.mod_lt _ hP_pos)) -
                  projXY (P[k_in.val]'k_in.isLt)
      let d_out := projXY (P[(k_out.val + 1) % P.length]'(Nat.mod_lt _ hP_pos)) -
                   projXY (P[k_out.val]'k_out.isLt)
      ∃ τ_V : ℝ, 0 < τ_V ∧ τ_V ≤ 1 / 2 ∧
        ∀ τ₁ ∈ Set.Ioo (0 : ℝ) τ_V, ∀ τ₂ ∈ Set.Ioo (0 : ℝ) τ_V,
          rayGermColor polys (projXY (plCurve P ((M : ℝ) - τ₁))) (d_in.2, -d_in.1) =
            rayGermColor polys (projXY (plCurve P ((M : ℝ) + τ₂))) (d_out.2, -d_out.1) := by
    intro M k_in k_out hk_in hk_out
    dsimp only
    obtain ⟨h_succ, hd_in_ne, hd_out_ne, hNoFold, hVertBg⟩ :=
      hVertProps M k_in k_out hk_in hk_out
    let q_prev := projXY (P[k_in.val]'k_in.isLt)
    let V := projXY (P[k_out.val]'k_out.isLt)
    let q_next := projXY (P[(k_out.val + 1) % P.length]'(Nat.mod_lt _ hP_pos))
    have hP_succ_eq : P[(k_in.val + 1) % P.length]'(Nat.mod_lt _ hP_pos) = P[k_out.val]'k_out.isLt := by
      congr 1
    have hV_bg : ∀ e ∈ linkEdges2D polys,
        ¬ (e = (q_prev, V) ∨ e = (V, q_next)) → V ∉ segment ℝ e.1 e.2 := by
      intro e he hns
      obtain ⟨j, m_e, he_eq⟩ := hEdgesMem e he
      have hne_in : ¬ (j = c ∧ m_e.val = k_in.val) := by
        rintro ⟨rfl, hmk⟩
        apply hns; left
        rw [he_eq]
        have hm_fin : m_e = k_in := Fin.ext hmk
        subst hm_fin
        dsimp only [q_prev, V]
        rw [hP_succ_eq]
      have hne_out : ¬ (j = c ∧ m_e.val = k_out.val) := by
        rintro ⟨rfl, hmk⟩
        apply hns; right
        rw [he_eq]
        have hm_fin : m_e = k_out := Fin.ext hmk
        subst hm_fin
        rfl
      rw [he_eq]
      exact hVertBg j m_e hne_in hne_out
    obtain ⟨τ_V, hτV_pos, hτV_half, hBr⟩ :=
      hCornerBridge q_prev V q_next hd_in_ne hd_out_ne hNoFold hV_bg
    refine ⟨τ_V, hτV_pos, hτV_half, fun τ₁ hτ₁ τ₂ hτ₂ => ?_⟩
    have hτ₁_lt1 : τ₁ < 1 := lt_of_lt_of_le hτ₁.2 (by linarith)
    have hτ₂_lt1 : τ₂ < 1 := lt_of_lt_of_le hτ₂.2 (by linarith)
    have hfl₁ : Int.floor ((M : ℝ) - τ₁) = M - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hτ₁.1]⟩
    have hfl₂ : Int.floor ((M : ℝ) + τ₂) = M :=
      Int.floor_eq_iff.mpr ⟨by linarith [hτ₂.1], by linarith⟩
    have hpl₁ : projXY (plCurve P ((M : ℝ) - τ₁)) = (1 - τ₁) • V + τ₁ • q_prev := by
      have h := hPlEval P hP_pos ((M : ℝ) - τ₁) k_in (by rw [hfl₁]; exact hk_in)
      dsimp only at h
      rw [hfl₁, hP_succ_eq] at h
      rw [h]
      dsimp only [q_prev, V]
      ext <;> push_cast <;> simp <;> ring
    have hpl₂ : projXY (plCurve P ((M : ℝ) + τ₂)) = (1 - τ₂) • V + τ₂ • q_next := by
      have h := hPlEval P hP_pos ((M : ℝ) + τ₂) k_out (by rw [hfl₂]; exact hk_out)
      dsimp only at h
      rw [hfl₂] at h
      rw [h]
      dsimp only [V, q_next]
      ext <;> simp
    rw [hpl₁, hpl₂, hP_succ_eq]
    exact hBr τ₁ hτ₁ τ₂ hτ₂

  intro a b
  dsimp only
  intro hab ha_int hb_int h_isol t₁ t₂ k₁ k₂ ht₁ ht₂ hk₁ hk₂
  have ha_gt_fl : (Int.floor a : ℝ) < a :=
    lt_of_le_of_ne (Int.floor_le a) (ha_int (Int.floor a)).symm
  have ha_lt_fl1 : a < (Int.floor a : ℝ) + 1 := Int.lt_floor_add_one a

  have hInd : ∀ (K : ℕ) (b' : ℝ),
      a < b' →
      (∀ m : ℤ, b' ≠ (m : ℝ)) →
      Int.floor b' - Int.floor a = (K : ℤ) →
      (∀ t ∈ Set.Ioo a b', (∀ m : ℤ, t ≠ (m : ℝ)) →
        ∃ k : Fin P.length,
          k.val = (Int.floor t % (P.length : ℤ)).toNat ∧
          IsIsolatedEdgeInteriorPt2D polys c k (t - (Int.floor t : ℝ))) →
      ∀ (u₁ u₂ : ℝ) (k₂' : Fin P.length),
        u₁ ∈ Set.Ioo a (min b' ((Int.floor a : ℝ) + 1)) →
        u₂ ∈ Set.Ioo (max a (Int.floor b' : ℝ)) b' →
        k₂'.val = (Int.floor b' % (P.length : ℤ)).toNat →
        let d₁ := projXY (P[(k₁.val + 1) % P.length]'(Nat.mod_lt _ hP_pos)) -
                  projXY (P[k₁.val]'k₁.isLt)
        let d₂' := projXY (P[(k₂'.val + 1) % P.length]'(Nat.mod_lt _ hP_pos)) -
                   projXY (P[k₂'.val]'k₂'.isLt)
        rayGermColor polys (projXY (plCurve P u₁)) (d₁.2, -d₁.1) =
          rayGermColor polys (projXY (plCurve P u₂)) (d₂'.2, -d₂'.1) := by
    intro K
    induction K with
    | zero =>
        intro b' _ _ hK0 h_isol' u₁ u₂ k₂' hu₁ hu₂ hk₂'
        dsimp only
        have hfl_eq : Int.floor b' = Int.floor a := by omega
        have hk_eq : k₂' = k₁ := Fin.ext (by rw [hk₂', hfl_eq, ← hk₁])
        rw [hk_eq]
        have hb'_lt_fl1 : b' < (Int.floor a : ℝ) + 1 := by
          have h := Int.lt_floor_add_one b'
          rw [hfl_eq] at h
          exact h
        have hu₁_ab : u₁ ∈ Set.Ioo a b' :=
          ⟨hu₁.1, lt_of_lt_of_le hu₁.2 (min_le_left _ _)⟩
        have hu₁_fl : u₁ ∈ Set.Ioo (Int.floor a : ℝ) ((Int.floor a : ℝ) + 1) :=
          ⟨lt_trans ha_gt_fl hu₁.1, lt_of_lt_of_le hu₁.2 (min_le_right _ _)⟩
        have hu₂_ab : u₂ ∈ Set.Ioo a b' :=
          ⟨lt_of_le_of_lt (le_max_left _ _) hu₂.1, hu₂.2⟩
        have hu₂_fl : u₂ ∈ Set.Ioo (Int.floor a : ℝ) ((Int.floor a : ℝ) + 1) :=
          ⟨lt_trans ha_gt_fl hu₂_ab.1, lt_trans hu₂.2 hb'_lt_fl1⟩
        exact hEdgeStep a b' h_isol' (Int.floor a) k₁ hk₁ u₁ u₂ hu₁_ab hu₁_fl hu₂_ab hu₂_fl
    | succ K ih =>
        intro b' _ hb'_int hK_succ h_isol' u₁ u₂ k₂' hu₁ hu₂ hk₂'
        dsimp only
        let M : ℤ := Int.floor b'
        have hfl_a_le : Int.floor a + 1 ≤ M := by dsimp [M]; omega
        have hfl_a_real : (Int.floor a : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hfl_a_le
        have ha_lt_M : a < (M : ℝ) := lt_of_lt_of_le ha_lt_fl1 hfl_a_real
        have hu₁_lt_fl1 : u₁ < (Int.floor a : ℝ) + 1 :=
          lt_of_lt_of_le hu₁.2 (min_le_right _ _)
        have hu₁_lt_M : u₁ < (M : ℝ) := lt_of_lt_of_le hu₁_lt_fl1 hfl_a_real
        have hM_lt_b' : (M : ℝ) < b' :=
          lt_of_le_of_ne (Int.floor_le b') (hb'_int M).symm
        have hb'_lt_M1 : b' < (M : ℝ) + 1 := Int.lt_floor_add_one b'
        have hr_prev_nonneg : 0 ≤ (M - 1) % (P.length : ℤ) :=
          Int.emod_nonneg _ (ne_of_gt hP_int_pos)
        have hr_prev_lt : (M - 1) % (P.length : ℤ) < (P.length : ℤ) :=
          Int.emod_lt_of_pos _ hP_int_pos
        let k_prev : Fin P.length :=
          ⟨((M - 1) % (P.length : ℤ)).toNat, (Int.toNat_lt hr_prev_nonneg).mpr hr_prev_lt⟩
        obtain ⟨τ_V, hτV_pos, hτV_half, hBr⟩ := hVertStep M k_prev k₂' rfl hk₂'
        let τ₁ : ℝ := (1 / 2) * min τ_V (min ((M : ℝ) - a) ((M : ℝ) - u₁))
        let τ₂ : ℝ := (1 / 2) * min τ_V (b' - (M : ℝ))
        have hτ₁_pos : 0 < τ₁ := by
          have h1 : 0 < min ((M : ℝ) - a) ((M : ℝ) - u₁) :=
            lt_min (by linarith) (by linarith)
          have h2 : 0 < min τ_V (min ((M : ℝ) - a) ((M : ℝ) - u₁)) := lt_min hτV_pos h1
          dsimp only [τ₁]; linarith
        have hτ₁_lt_V : τ₁ < τ_V := by
          have h1 : min τ_V (min ((M : ℝ) - a) ((M : ℝ) - u₁)) ≤ τ_V := min_le_left _ _
          dsimp only [τ₁]; linarith
        have hτ₁_lt_Ma : τ₁ < (M : ℝ) - a := by
          have h1 : min τ_V (min ((M : ℝ) - a) ((M : ℝ) - u₁)) ≤
              min ((M : ℝ) - a) ((M : ℝ) - u₁) := min_le_right _ _
          have h2 : min ((M : ℝ) - a) ((M : ℝ) - u₁) ≤ (M : ℝ) - a := min_le_left _ _
          dsimp only [τ₁]; linarith
        have hτ₁_lt_Mu : τ₁ < (M : ℝ) - u₁ := by
          have h1 : min τ_V (min ((M : ℝ) - a) ((M : ℝ) - u₁)) ≤
              min ((M : ℝ) - a) ((M : ℝ) - u₁) := min_le_right _ _
          have h2 : min ((M : ℝ) - a) ((M : ℝ) - u₁) ≤ (M : ℝ) - u₁ := min_le_right _ _
          dsimp only [τ₁]; linarith
        have hτ₂_pos : 0 < τ₂ := by
          have h1 : 0 < min τ_V (b' - (M : ℝ)) := lt_min hτV_pos (by linarith)
          dsimp only [τ₂]; linarith
        have hτ₂_lt_V : τ₂ < τ_V := by
          have h1 : min τ_V (b' - (M : ℝ)) ≤ τ_V := min_le_left _ _
          dsimp only [τ₂]; linarith
        have hτ₂_lt_bM : τ₂ < b' - (M : ℝ) := by
          have h1 : min τ_V (b' - (M : ℝ)) ≤ b' - (M : ℝ) := min_le_right _ _
          dsimp only [τ₂]; linarith
        let b_mid : ℝ := (M : ℝ) - τ₁ / 2
        have hb_mid_gt_a : a < b_mid := by dsimp [b_mid]; linarith
        have hb_mid_lt_b' : b_mid < b' := by dsimp [b_mid]; linarith
        have hfl_b_mid : Int.floor b_mid = M - 1 :=
          Int.floor_eq_iff.mpr ⟨by dsimp [b_mid]; push_cast; linarith,
                                by dsimp [b_mid]; push_cast; linarith⟩
        have hb_mid_int : ∀ m : ℤ, b_mid ≠ (m : ℝ) := by
          intro m hm
          have hm_eq : M - 1 = m := by rw [← hfl_b_mid, hm, Int.floor_intCast]
          subst hm_eq
          dsimp [b_mid] at hm
          push_cast at hm
          linarith
        have hK_mid : Int.floor b_mid - Int.floor a = (K : ℤ) := by
          rw [hfl_b_mid]
          dsimp [M] at hK_succ ⊢
          omega
        have h_isol_mid : ∀ t ∈ Set.Ioo a b_mid, (∀ m : ℤ, t ≠ (m : ℝ)) →
            ∃ k : Fin P.length,
              k.val = (Int.floor t % (P.length : ℤ)).toNat ∧
              IsIsolatedEdgeInteriorPt2D polys c k (t - (Int.floor t : ℝ)) :=
          fun t ht => h_isol' t ⟨ht.1, lt_trans ht.2 hb_mid_lt_b'⟩
        have hu₁_mid : u₁ ∈ Set.Ioo a (min b_mid ((Int.floor a : ℝ) + 1)) :=
          ⟨hu₁.1, lt_min (by dsimp [b_mid]; linarith) hu₁_lt_fl1⟩
        have hu_prev_mid : (M : ℝ) - τ₁ ∈ Set.Ioo (max a (Int.floor b_mid : ℝ)) b_mid := by
          refine ⟨max_lt (by linarith) ?_, by dsimp [b_mid]; linarith⟩
          rw [hfl_b_mid]
          push_cast
          linarith
        have hk_prev_mid : k_prev.val = (Int.floor b_mid % (P.length : ℤ)).toNat := by
          rw [hfl_b_mid]
        have h_eq1 := ih b_mid hb_mid_gt_a hb_mid_int hK_mid h_isol_mid
          u₁ ((M : ℝ) - τ₁) k_prev hu₁_mid hu_prev_mid hk_prev_mid
        have h_eq2 := hBr τ₁ ⟨hτ₁_pos, hτ₁_lt_V⟩ τ₂ ⟨hτ₂_pos, hτ₂_lt_V⟩
        have hMτ₂_ab : (M : ℝ) + τ₂ ∈ Set.Ioo a b' := ⟨by linarith, by linarith⟩
        have hMτ₂_M : (M : ℝ) + τ₂ ∈ Set.Ioo (M : ℝ) ((M : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        have hu₂_ab : u₂ ∈ Set.Ioo a b' :=
          ⟨lt_of_le_of_lt (le_max_left _ _) hu₂.1, hu₂.2⟩
        have hu₂_M : u₂ ∈ Set.Ioo (M : ℝ) ((M : ℝ) + 1) :=
          ⟨lt_of_le_of_lt (le_max_right _ _) hu₂.1, lt_trans hu₂.2 hb'_lt_M1⟩
        have h_eq3 := hEdgeStep a b' h_isol' M k₂' hk₂'
          ((M : ℝ) + τ₂) u₂ hMτ₂_ab hMτ₂_M hu₂_ab hu₂_M
        exact h_eq1.trans (h_eq2.trans h_eq3)

  have hfl_nonneg : 0 ≤ Int.floor b - Int.floor a :=
    sub_nonneg.mpr (Int.floor_mono (le_of_lt hab))
  let K : ℕ := (Int.floor b - Int.floor a).toNat
  have hK_eq : Int.floor b - Int.floor a = (K : ℤ) :=
    (Int.toNat_of_nonneg hfl_nonneg).symm
  exact hInd K b hab hb_int hK_eq h_isol t₁ t₂ k₂ ht₁ ht₂ hk₂


theorem extracted_checkerboard_link_valid : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys →
      IsValidSurfLabeling polys scs q →
      (∀ pt : ℝ × ℝ, AvoidsLinkEdges2D polys pt →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ q' : ℝ × ℝ, dist q' pt < δ →
            AvoidsLinkEdges2D polys q' ∧ rayColor polys q' = rayColor polys pt) →
      (∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t)) →
        rayColor polys (γ 0) = rayColor polys (γ 1)) →
      (∀ (i : Fin polys.length) (k : Fin (polys[i.val]'i.isLt).length) (α : ℝ),
        IsIsolatedEdgeInteriorPt2D polys i k α →
        let P := polys[i.val]'i.isLt
        let qa := projXY (P[k.val]'k.isLt)
        let qb := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let pStar := (1 - α) • qa + α • qb
        let d := qb - qa
        ∀ v₁ v₂ : ℝ × ℝ,
          0 < d.1 * v₁.2 - d.2 * v₁.1 →
          d.1 * v₂.2 - d.2 * v₂.1 < 0 →
          rayGermColor polys pStar v₁ = !rayGermColor polys pStar v₂) →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q) ∧
        (extractCheckerboardLink polys scs q).numSecondComps = q :=
by
  intro polys scs q hReg hSurf _hBall hPath hFlip
  let crs := rawPolyCrossings polys
  let n := crs.length
  let L := extractCheckerboardLink polys scs q
  have hComb := extracted_link_combinatorics_and_port_pairing polys scs q hReg.1.1 hSurf
  change
    L.crossings.length = n ∧
    L.numSecondComps = q ∧
    ((n = 0 ∧ 1 ≤ L.numFree) ∨
      (IsWellFormedDiagram L.crossings ∧
        ∀ p < 4 * n, refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p)) ∧
    L.cornerColor.length = 4 * n ∧
    L.freeRightColor.length = L.numFree ∧
    L.portSurfComp.length = 4 * n ∧
    L.freeSurfComp.length = L.numFree ∧
    (∀ p < 4 * n, L.portSurfComp.getD (sigmaArcFlat L.crossings p) 0 = L.portSurfComp.getD p 0) ∧
    (∀ r < n, ∀ j < 4, L.portSurfComp.getD (4 * r + (j + 2) % 4) 0 = L.portSurfComp.getD (4 * r + j) 0) ∧
    (∀ α ∈ L.portSurfComp, α ≤ L.numSecondComps) ∧
    (∀ α ∈ L.freeSurfComp, α ≤ L.numSecondComps) ∧
    (∀ α ≤ L.numSecondComps, α ∈ L.portSurfComp ++ L.freeSurfComp) ∧
    (∀ r : Fin n, ∀ j < 4,
      let cr := crs[r.val]'r.isLt
      let r0 := (-cr.du.1, -cr.du.2)
      let r2 := cr.du
      let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
      let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
      let rays := [r0, r1, r2, r3]
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      L.cornerColor.getD (4 * r.val + j) false = rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2)) ∧
    (∀ p < 4 * n,
      sigmaArcFlat L.crossings p < 4 * n ∧
      sigmaArcFlat L.crossings (sigmaArcFlat L.crossings p) = p) ∧
    (∀ p < 4 * n, refPortIn L.crossings p = false →
      ∃ (c : Fin polys.length) (idx : Fin (compCrossingEvents crs c.val).length),
        let evs := compCrossingEvents crs c.val
        let evOut := evs[idx.val]'idx.isLt
        let evIn := evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        p = 4 * evOut.2.1 + evOut.2.2.2 ∧
        sigmaArcFlat L.crossings p = 4 * evIn.2.1 + evIn.2.2.1) at hComb
  rcases hComb with ⟨hL_len, hL_nsc, h_wf_or_free, h_cc_len, h_frc_len, h_psc_len, h_fsc_len,
    h_psc_arc, h_psc_opp, h_psc_le, h_fsc_le, h_surf_surj, h_cc_eq, h_sigma_inv, h_out_decomp⟩

  have hSubarcs := regular_link_crossings_and_subarcs polys hReg
  rcases hSubarcs with ⟨hCrSpec, hEvSpec⟩

  have hGermCr : ∀ r : Fin n,
      let cr := crs[r.val]'r.isLt
      (∀ j < 4,
        L.cornerColor.getD (4 * r.val + (j + 1) % 4) false =
          !L.cornerColor.getD (4 * r.val + j) false) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (cr.pt + τ • cr.du) (cr.du.2, -cr.du.1) =
          L.cornerColor.getD (4 * r.val + 1) false) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (cr.pt + τ • cr.doVec) (cr.doVec.2, -cr.doVec.1) =
          L.cornerColor.getD (4 * r.val + ((if cr.isPos then 1 else 3) + 3) % 4) false) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (cr.pt - τ • cr.du) (cr.du.2, -cr.du.1) =
          L.cornerColor.getD (4 * r.val + 0) false) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys (cr.pt - τ • cr.doVec) (cr.doVec.2, -cr.doVec.1) =
          L.cornerColor.getD (4 * r.val + (if cr.isPos then 3 else 1)) false) := by
    intro r
    dsimp only
    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, hne, hsU0, hsU1, hsO0, hsO1,
      hdu, hdo, hptU, hptO, hdet, hpos, huniq⟩ := hCrSpec r
    let cr := crs[r.val]'r.isLt
    let PU := polys[iU.val]'iU.isLt
    let PO := polys[iO.val]'iO.isLt
    let aU := projXY (PU[kU.val]'kU.isLt)
    let bU := projXY (PU[(kU.val + 1) % PU.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt)))
    let aO := projXY (PO[kO.val]'kO.isLt)
    let bO := projXY (PO[(kO.val + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)))
    have hpt_eq : (1 - cr.sU) • aU + cr.sU • bU = (1 - cr.sO) • aO + cr.sO • bO :=
      hptU.symm.trans hptO
    have hdet' : (bO - aO).1 * (bU - aU).2 - (bO - aO).2 * (bU - aU).1 ≠ 0 := by
      rw [← hdu, ← hdo]; exact hdet
    have hpos' : cr.isPos = true ↔ 0 < (bO - aO).1 * (bU - aU).2 - (bO - aO).2 * (bU - aU).1 := by
      rw [← hdu, ← hdo]; exact hpos
    have huniq' : ∀ (j : Fin polys.length),
        ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
          projXY (plCurve (polys[j.val]'j.isLt) s) = (1 - cr.sU) • aU + cr.sU • bU →
          (j = iU ∧ s = (kU.val : ℝ) + cr.sU) ∨ (j = iO ∧ s = (kO.val : ℝ) + cr.sO) :=
      fun j s hs hxy => huniq j s hs (hxy.trans hptU.symm)
    have hQ := crossing_quadrants_cb1_and_port_germs polys hReg hPath hFlip
      iU iO kU kO cr.sU cr.sO cr.isPos hne hsU0 hsU1 hsO0 hsO1 hpt_eq hdet' hpos' huniq'
    dsimp only at hQ
    rw [← hdu, ← hdo, ← hptU] at hQ
    rcases hQ with ⟨hQ_alt, hQ_outU, hQ_outO, hQ_inU, hQ_inO⟩
    have hcol : ∀ m < 4,
        (let r0 := (-cr.du.1, -cr.du.2)
         let r2 := cr.du
         let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
         let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
         let rays := [r0, r1, r2, r3]
         let u := rays.getD m (0, 0)
         let v := rays.getD ((m + 1) % 4) (0, 0)
         rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2)) =
        L.cornerColor.getD (4 * r.val + m) false := by
      intro m hm
      exact (h_cc_eq r m hm).symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj1 : (j + 1) % 4 < 4 := by omega
      have h1 := hQ_alt j hj
      rw [hcol ((j + 1) % 4) hj1, hcol j hj] at h1
      exact h1
    · rcases hQ_outU with ⟨τ₀, hτ₀, hgerms⟩
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      exact (hgerms τ hτ).trans (hcol 1 (by omega))
    · rcases hQ_outO with ⟨τ₀, hτ₀, hgerms⟩
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      exact (hgerms τ hτ).trans (hcol (((if cr.isPos then 1 else 3) + 3) % 4) (by omega))
    · rcases hQ_inU with ⟨τ₀, hτ₀, hgerms⟩
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      exact (hgerms τ hτ).trans (hcol 0 (by omega))
    · rcases hQ_inO with ⟨τ₀, hτ₀, hgerms⟩
      refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
      have hm_lt : (if cr.isPos then 3 else 1) < 4 := by cases cr.isPos <;> simp
      exact (hgerms τ hτ).trans (hcol (if cr.isPos then 3 else 1) hm_lt)

  have hCB1 : ∀ r < n, ∀ j < 4,
      L.cornerColor.getD (4 * r + (j + 1) % 4) false = !L.cornerColor.getD (4 * r + j) false := by
    intro r hr j hj
    exact (hGermCr ⟨r, hr⟩).1 j hj

  have hCB2_out : ∀ r < n, ∀ j < 4,
      refPortIn L.crossings (4 * r + j) = false →
      L.cornerColor.getD (sigmaArcFlat L.crossings (4 * r + j)) false =
        L.cornerColor.getD (4 * r + (j + 3) % 4) false := by
    intro r hr j hj hOut
    obtain ⟨c, idx, hp_eq, hsig_eq⟩ := h_out_decomp (4 * r + j) (by omega) hOut
    let P := polys[c.val]'c.isLt
    let evs := compCrossingEvents crs c.val
    have h_evs_pos : 0 < evs.length := Nat.zero_lt_of_lt idx.isLt
    let idx' : Fin evs.length := ⟨(idx.val + 1) % evs.length, Nat.mod_lt _ h_evs_pos⟩
    let evOut := evs[idx.val]'idx.isLt
    let evIn := evs[idx'.val]'idx'.isLt
    change 4 * r + j = 4 * evOut.2.1 + evOut.2.2.2 at hp_eq
    change sigmaArcFlat L.crossings (4 * r + j) = 4 * evIn.2.1 + evIn.2.2.1 at hsig_eq

    have hEvOutSpec := hEvSpec c idx
    rcases hEvOutSpec with ⟨⟨r_out, hr_out_eq, hOutBranch⟩, hSubArc⟩
    let a := evOut.1
    let b := if h : idx.val + 1 < evs.length then (evs[idx.val + 1]'h).1
             else (evs[0]'h_evs_pos).1 + (P.length : ℝ)
    change
      a < b ∧
      (∀ m : ℤ, a ≠ (m : ℝ)) ∧
      (∀ m : ℤ, b ≠ (m : ℝ)) ∧
      (∀ τ : ℝ, plCurve P (b - τ) = plCurve P (evIn.1 - τ)) ∧
      (Int.floor b % (P.length : ℤ)).toNat = (Int.floor evIn.1 % (P.length : ℤ)).toNat ∧
      (∀ t ∈ Set.Ioo a b, (∀ m : ℤ, t ≠ (m : ℝ)) →
        ∃ k : Fin P.length,
          k.val = (Int.floor t % (P.length : ℤ)).toNat ∧
          IsIsolatedEdgeInteriorPt2D polys c k (t - (Int.floor t : ℝ))) at hSubArc
    rcases hSubArc with ⟨hab, ha_int, hb_int, hb_curve, hb_floor, h_isol⟩

    have hEvInSpec := (hEvSpec c idx').1
    rcases hEvInSpec with ⟨r_in, hr_in_eq, hInBranch⟩

    have hEndOut : ∃ (k₁ : Fin P.length) (τ_out_lim : ℝ),
        0 < τ_out_lim ∧
        k₁.val = (Int.floor a % (P.length : ℤ)).toNat ∧
        ∀ τ ∈ Set.Ioo (0 : ℝ) τ_out_lim,
          let d₁ := projXY (P[(k₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P[k₁.val]'k₁.isLt)
          rayGermColor polys (projXY (plCurve P (a + τ))) (d₁.2, -d₁.1) =
            L.cornerColor.getD (4 * r + (j + 3) % 4) false := by
      obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, _, hsU0, hsU1, hsO0, hsO1,
        hdu, hdo, _, _, _, _, _⟩ := hCrSpec r_out
      have hG_out := hGermCr r_out
      dsimp only at hG_out
      rcases hOutBranch with ⟨_, h_jout, hcU_c, _, hfl_kU, hpl_add, _⟩ |
                             ⟨hcO_c, _, hfl_kO, _, h_jout, hpl_add, _⟩
      · change evOut.2.1 = r_out.val at hr_out_eq
        change evOut.2.2.2 = 2 at h_jout
        have hp_eq' : 4 * r + j = 4 * r_out.val + 2 := by rw [← hr_out_eq, ← h_jout]; exact hp_eq
        have hr_eq : r_out.val = r := by omega
        have hj_eq : j = 2 := by omega
        have hiU_c : iU = c := Fin.ext (hiU.trans hcU_c)
        subst hiU_c
        rcases hG_out.2.1 with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
        refine ⟨kU, min τ₀ (1 - (crs[r_out.val]'r_out.isLt).sU),
          lt_min hτ₀_pos (by linarith), hkU.trans hfl_kU.symm, ?_⟩
        intro τ hτ
        dsimp only
        have hτ_pos : 0 < τ := hτ.1
        have hτ_lt0 : τ < τ₀ := lt_of_lt_of_le hτ.2 (min_le_left _ _)
        have hτ_le1 : (crs[r_out.val]'r_out.isLt).sU + τ ≤ 1 := by
          have hle := le_trans (le_of_lt hτ.2) (min_le_right _ _)
          linarith
        rw [hpl_add τ (le_of_lt hτ_pos) hτ_le1, ← hdu, hτ₀_germ τ ⟨hτ_pos, hτ_lt0⟩, ← hr_eq, hj_eq]
      · change evOut.2.1 = r_out.val at hr_out_eq
        change evOut.2.2.2 = (if (crs[r_out.val]'r_out.isLt).isPos then 1 else 3) at h_jout
        have hjout_lt : (if (crs[r_out.val]'r_out.isLt).isPos then 1 else 3) < 4 := by
          cases (crs[r_out.val]'r_out.isLt).isPos <;> simp
        have hp_eq' : 4 * r + j =
            4 * r_out.val + (if (crs[r_out.val]'r_out.isLt).isPos then 1 else 3) :=
          hp_eq.trans (by rw [hr_out_eq, h_jout])
        have hr_eq : r_out.val = r := by omega
        have hj_eq : j = (if (crs[r_out.val]'r_out.isLt).isPos then 1 else 3) := by omega
        have hiO_c : iO = c := Fin.ext (hiO.trans hcO_c)
        subst hiO_c
        rcases hG_out.2.2.1 with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
        refine ⟨kO, min τ₀ (1 - (crs[r_out.val]'r_out.isLt).sO),
          lt_min hτ₀_pos (by linarith), hkO.trans hfl_kO.symm, ?_⟩
        intro τ hτ
        dsimp only
        have hτ_pos : 0 < τ := hτ.1
        have hτ_lt0 : τ < τ₀ := lt_of_lt_of_le hτ.2 (min_le_left _ _)
        have hτ_le1 : (crs[r_out.val]'r_out.isLt).sO + τ ≤ 1 := by
          have hle := le_trans (le_of_lt hτ.2) (min_le_right _ _)
          linarith
        rw [hpl_add τ (le_of_lt hτ_pos) hτ_le1, ← hdo, hτ₀_germ τ ⟨hτ_pos, hτ_lt0⟩, ← hr_eq, hj_eq]

    have hEndIn : ∃ (k₂ : Fin P.length) (τ_in_lim : ℝ),
        0 < τ_in_lim ∧
        k₂.val = (Int.floor b % (P.length : ℤ)).toNat ∧
        ∀ τ ∈ Set.Ioo (0 : ℝ) τ_in_lim,
          let d₂ := projXY (P[(k₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P[k₂.val]'k₂.isLt)
          rayGermColor polys (projXY (plCurve P (b - τ))) (d₂.2, -d₂.1) =
            L.cornerColor.getD (sigmaArcFlat L.crossings (4 * r + j)) false := by
      obtain ⟨iU', iO', kU', kO', hiU', hkU', hiO', hkO', _, hsU0', _, hsO0', _,
        hdu', hdo', _, _, _, _, _⟩ := hCrSpec r_in
      have hG_in := hGermCr r_in
      dsimp only at hG_in
      rcases hInBranch with ⟨h_jin, _, hcU_c, _, hfl_kU, _, hpl_sub⟩ |
                            ⟨hcO_c, _, hfl_kO, h_jin, _, _, hpl_sub⟩
      · have hiU_c : iU' = c := Fin.ext (hiU'.trans hcU_c)
        subst hiU_c
        rcases hG_in.2.2.2.1 with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
        refine ⟨kU', min τ₀ (crs[r_in.val]'r_in.isLt).sU,
          lt_min hτ₀_pos hsU0', hkU'.trans (hfl_kU.symm.trans hb_floor.symm), ?_⟩
        intro τ hτ
        dsimp only
        have hτ_pos : 0 < τ := hτ.1
        have hτ_lt0 : τ < τ₀ := lt_of_lt_of_le hτ.2 (min_le_left _ _)
        have hτ_le_s : τ ≤ (crs[r_in.val]'r_in.isLt).sU :=
          le_trans (le_of_lt hτ.2) (min_le_right _ _)
        rw [hb_curve τ, hpl_sub τ (le_of_lt hτ_pos) hτ_le_s, ← hdu',
          hτ₀_germ τ ⟨hτ_pos, hτ_lt0⟩, hsig_eq, hr_in_eq, h_jin]
      · have hiO_c : iO' = c := Fin.ext (hiO'.trans hcO_c)
        subst hiO_c
        rcases hG_in.2.2.2.2 with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
        refine ⟨kO', min τ₀ (crs[r_in.val]'r_in.isLt).sO,
          lt_min hτ₀_pos hsO0', hkO'.trans (hfl_kO.symm.trans hb_floor.symm), ?_⟩
        intro τ hτ
        dsimp only
        have hτ_pos : 0 < τ := hτ.1
        have hτ_lt0 : τ < τ₀ := lt_of_lt_of_le hτ.2 (min_le_left _ _)
        have hτ_le_s : τ ≤ (crs[r_in.val]'r_in.isLt).sO :=
          le_trans (le_of_lt hτ.2) (min_le_right _ _)
        rw [hb_curve τ, hpl_sub τ (le_of_lt hτ_pos) hτ_le_s, ← hdo',
          hτ₀_germ τ ⟨hτ_pos, hτ_lt0⟩, hsig_eq, hr_in_eq, h_jin]

    obtain ⟨k₁, τ_out_lim, hτ_out_pos, hk₁_val, hOutGerm⟩ := hEndOut
    obtain ⟨k₂, τ_in_lim, hτ_in_pos, hk₂_val, hInGerm⟩ := hEndIn

    have ha_fl := Int.floor_eq_iff.mp (rfl : Int.floor a = Int.floor a)
    have ha_gt_fl : (Int.floor a : ℝ) < a :=
      lt_of_le_of_ne ha_fl.1 (ha_int (Int.floor a)).symm
    have hb_fl := Int.floor_eq_iff.mp (rfl : Int.floor b = Int.floor b)
    have hb_gt_fl : (Int.floor b : ℝ) < b :=
      lt_of_le_of_ne hb_fl.1 (hb_int (Int.floor b)).symm

    let τ₁ : ℝ := (1 / 2) * min τ_out_lim (min (b - a) ((Int.floor a : ℝ) + 1 - a))
    have hτ₁_pos : 0 < τ₁ := by
      have h1 : 0 < min (b - a) ((Int.floor a : ℝ) + 1 - a) := lt_min (by linarith) (by linarith)
      have h2 : 0 < min τ_out_lim (min (b - a) ((Int.floor a : ℝ) + 1 - a)) := lt_min hτ_out_pos h1
      dsimp only [τ₁]; linarith
    have hτ₁_lt_lim : τ₁ < τ_out_lim := by
      have h1 : min τ_out_lim (min (b - a) ((Int.floor a : ℝ) + 1 - a)) ≤ τ_out_lim :=
        min_le_left _ _
      dsimp only [τ₁]; linarith
    have hτ₁_lt_ba : τ₁ < b - a := by
      have h1 : min τ_out_lim (min (b - a) ((Int.floor a : ℝ) + 1 - a)) ≤
          min (b - a) ((Int.floor a : ℝ) + 1 - a) := min_le_right _ _
      have h2 : min (b - a) ((Int.floor a : ℝ) + 1 - a) ≤ b - a := min_le_left _ _
      dsimp only [τ₁]; linarith
    have hτ₁_lt_fl : τ₁ < (Int.floor a : ℝ) + 1 - a := by
      have h1 : min τ_out_lim (min (b - a) ((Int.floor a : ℝ) + 1 - a)) ≤
          min (b - a) ((Int.floor a : ℝ) + 1 - a) := min_le_right _ _
      have h2 : min (b - a) ((Int.floor a : ℝ) + 1 - a) ≤ (Int.floor a : ℝ) + 1 - a :=
        min_le_right _ _
      dsimp only [τ₁]; linarith

    let τ₂ : ℝ := (1 / 2) * min τ_in_lim (min (b - a) (b - (Int.floor b : ℝ)))
    have hτ₂_pos : 0 < τ₂ := by
      have h1 : 0 < min (b - a) (b - (Int.floor b : ℝ)) := lt_min (by linarith) (by linarith)
      have h2 : 0 < min τ_in_lim (min (b - a) (b - (Int.floor b : ℝ))) := lt_min hτ_in_pos h1
      dsimp only [τ₂]; linarith
    have hτ₂_lt_lim : τ₂ < τ_in_lim := by
      have h1 : min τ_in_lim (min (b - a) (b - (Int.floor b : ℝ))) ≤ τ_in_lim := min_le_left _ _
      dsimp only [τ₂]; linarith
    have hτ₂_lt_ba : τ₂ < b - a := by
      have h1 : min τ_in_lim (min (b - a) (b - (Int.floor b : ℝ))) ≤
          min (b - a) (b - (Int.floor b : ℝ)) := min_le_right _ _
      have h2 : min (b - a) (b - (Int.floor b : ℝ)) ≤ b - a := min_le_left _ _
      dsimp only [τ₂]; linarith
    have hτ₂_lt_fl : τ₂ < b - (Int.floor b : ℝ) := by
      have h1 : min τ_in_lim (min (b - a) (b - (Int.floor b : ℝ))) ≤
          min (b - a) (b - (Int.floor b : ℝ)) := min_le_right _ _
      have h2 : min (b - a) (b - (Int.floor b : ℝ)) ≤ b - (Int.floor b : ℝ) := min_le_right _ _
      dsimp only [τ₂]; linarith

    have ht₁_mem : a + τ₁ ∈ Set.Ioo a (min b ((Int.floor a : ℝ) + 1)) :=
      ⟨by linarith, lt_min (by linarith) (by linarith)⟩
    have ht₂_mem : b - τ₂ ∈ Set.Ioo (max a (Int.floor b : ℝ)) b :=
      ⟨max_lt (by linarith) (by linarith), by linarith⟩

    have hConst := subarc_right_germ_color_constancy polys hReg hPath c a b
      hab ha_int hb_int h_isol (a + τ₁) (b - τ₂) k₁ k₂ ht₁_mem ht₂_mem hk₁_val hk₂_val
    dsimp only at hConst
    have h1 := hOutGerm τ₁ ⟨hτ₁_pos, hτ₁_lt_lim⟩
    have h2 := hInGerm τ₂ ⟨hτ₂_pos, hτ₂_lt_lim⟩
    dsimp only at h1 h2
    exact h2.symm.trans (hConst.symm.trans h1)

  have hCB2 : ∀ r < n, ∀ j < 4,
      L.cornerColor.getD (sigmaArcFlat L.crossings (4 * r + j)) false =
        L.cornerColor.getD (4 * r + (j + 3) % 4) false := by
    intro r hr j hj
    cases h_in : refPortIn L.crossings (4 * r + j)
    · exact hCB2_out r hr j hj h_in
    · have h_ref_alt : ∀ p < 4 * n,
          refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p := by
        rcases h_wf_or_free with ⟨hn0, _⟩ | ⟨_, halt⟩
        · omega
        · exact halt
      let p' := 4 * r + j
      have hp'_lt : p' < 4 * n := by omega
      let p := sigmaArcFlat L.crossings p'
      obtain ⟨hp_lt, hp_inv⟩ := h_sigma_inv p' hp'_lt
      have hp_out : refPortIn L.crossings p = false := by
        have h := h_ref_alt p' hp'_lt
        change refPortIn L.crossings p = !refPortIn L.crossings p' at h
        rw [h_in] at h
        exact h
      let r₀ := p / 4
      let j₀ := p % 4
      have hr₀ : r₀ < n := by omega
      have hj₀ : j₀ < 4 := by omega
      have hp_decomp : 4 * r₀ + j₀ = p := by omega
      have hp'_out_eq : L.cornerColor.getD p' false =
          L.cornerColor.getD (4 * r₀ + (j₀ + 3) % 4) false := by
        have h := hCB2_out r₀ hr₀ j₀ hj₀ (by rw [hp_decomp]; exact hp_out)
        rw [hp_decomp, hp_inv] at h
        exact h
      have h_alt0 : L.cornerColor.getD p false =
          !L.cornerColor.getD (4 * r₀ + (j₀ + 3) % 4) false := by
        have h := hCB1 r₀ hr₀ ((j₀ + 3) % 4) (by omega)
        have hmod : ((j₀ + 3) % 4 + 1) % 4 = j₀ := by omega
        rw [hmod, hp_decomp] at h
        exact h
      have h_altr : L.cornerColor.getD p' false =
          !L.cornerColor.getD (4 * r + (j + 3) % 4) false := by
        have h := hCB1 r hr ((j + 3) % 4) (by omega)
        have hmod : ((j + 3) % 4 + 1) % 4 = j := by omega
        rw [hmod] at h
        exact h
      have h_not_eq : (!L.cornerColor.getD p false) =
          (!L.cornerColor.getD (4 * r + (j + 3) % 4) false) := by
        rw [h_alt0, Bool.not_not, ← hp'_out_eq, h_altr]
      exact Bool.not_injective h_not_eq

  refine ⟨?_, hL_nsc⟩
  unfold IsValidCheckerboardLink
  dsimp only
  rw [hL_len]
  exact ⟨h_wf_or_free, h_cc_len, h_frc_len, h_psc_len, h_fsc_len,
    hCB1, hCB2, h_psc_arc, h_psc_opp, h_psc_le, h_fsc_le, h_surf_surj⟩


theorem crossing_perm_and_arc_relabel_movies : (∀ (L : CheckerboardLink) (π_cr : Equiv.Perm (Fin L.crossings.length)),
      IsValidCheckerboardLink L →
      ValidSymmZeroMovie L (permuteCrossingsLink L π_cr)) ∧
    (∀ (L : CheckerboardLink) (π_arc : ℕ → ℕ),
      IsValidCheckerboardLink L →
      Set.BijOn π_arc (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) →
      ValidSymmZeroMovie L { L with crossings := relabelCrossingArcs π_arc L.crossings }) :=
by
  
  
  
  have h_insert_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl [x]
    | cons y tl ih =>
      unfold insertSortedNat
      split_ifs
      · exact List.Perm.refl _
      · exact (ih.cons y).trans (List.Perm.swap x y tl)

  have h_insert_sorted : ∀ (x : ℕ) (ys : List ℕ),
      List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
    intro x ys hys
    induction ys with
    | nil => simp [insertSortedNat]
    | cons y tl ih =>
      rw [List.pairwise_cons] at hys
      unfold insertSortedNat
      split_ifs with hble
      · have hxy : x ≤ y := by simpa [Nat.ble_eq] using hble
        rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr hys⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hztl
        · exact hxy
        · exact le_trans hxy (hys.1 z hztl)
      · have hyx : y ≤ x := by
          have : ¬ x ≤ y := by simpa [Nat.ble_eq] using hble
          omega
        rw [List.pairwise_cons]
        refine ⟨?_, ih hys.2⟩
        intro z hz
        have hz' : z ∈ x :: tl := (h_insert_perm x tl).subset hz
        rcases List.mem_cons.mp hz' with rfl | hztl
        · exact hyx
        · exact hys.1 z hztl

  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl []
    | cons x tl ih =>
      unfold sortNatList
      exact (h_insert_perm x (sortNatList tl)).trans (ih.cons x)

  have h_sort_sorted : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
    intro xs
    induction xs with
    | nil => simp [sortNatList]
    | cons x tl ih =>
      unfold sortNatList
      exact h_insert_sorted x (sortNatList tl) ih

  have h_sort_eq_of_perm : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → sortNatList l₁ = sortNatList l₂ := by
    intro l₁ l₂ hp
    exact List.Perm.eq_of_pairwise
      (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2)
      (h_sort_sorted l₁) (h_sort_sorted l₂)
      ((h_sort_perm l₁).trans (hp.trans (h_sort_perm l₂).symm))

  have h_arcs_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c tl ih =>
      simp [diagramAllArcsFlat, ih]
      omega

  have h_arcs_getD : ∀ (D : PlanarDiagram) (r : ℕ) (hr : r < D.length) (j : ℕ) (hj : j < 4),
      (diagramAllArcsFlat D).getD (4 * r + j) 0 =
        match j with
        | 0 => (D[r]'hr).1
        | 1 => (D[r]'hr).2.1
        | 2 => (D[r]'hr).2.2.1
        | _ => (D[r]'hr).2.2.2.1 := by
    intro D
    induction D with
    | nil => intro r hr; simp at hr
    | cons c tl ih =>
      intro r hr j hj
      have hr_len : r < tl.length + 1 := by simpa using hr
      have hp : 4 * r + j < (diagramAllArcsFlat (c :: tl)).length := by
        rw [h_arcs_len]; simp only [List.length_cons]; omega
      rw [List.getD_eq_getElem _ 0 hp]
      cases r with
      | zero =>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
      | succ r' =>
        have hr' : r' < tl.length := by omega
        have hp' : 4 * r' + j < (diagramAllArcsFlat tl).length := by rw [h_arcs_len]; omega
        have h_idx : 4 * (r' + 1) + j = (4 * r' + j) + 1 + 1 + 1 + 1 := by omega
        have h_lhs : (diagramAllArcsFlat (c :: tl))[4 * (r' + 1) + j]'hp =
            (diagramAllArcsFlat tl)[4 * r' + j]'hp' := by
          change (c.1 :: c.2.1 :: c.2.2.1 :: c.2.2.2.1 :: diagramAllArcsFlat tl)[4 * (r' + 1) + j]'hp = _
          simp only [h_idx, List.getElem_cons_succ]
        rw [h_lhs, ← List.getD_eq_getElem _ 0 hp']
        simpa using ih r' hr' j hj

  have h_target_count : ∀ (m a : ℕ),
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
        have hok : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
        simp [hnot, hok]
      · have hiff : (1 ≤ a ∧ a ≤ m) ↔ (1 ≤ a ∧ a ≤ m + 1) := by omega
        have hcnt0 : ([m + 1, m + 1] : List ℕ).count a = 0 := by
          rw [List.count_eq_zero]
          simp [ha]
        simp only [hcnt0, add_zero, hiff]

  have h_count_map_filter : ∀ (idxs : List ℕ) (f : ℕ → ℕ) (lbl : ℕ),
      (idxs.map f).count lbl = (idxs.filter (fun q => f q == lbl)).length := by
    intro idxs f lbl
    induction idxs with
    | nil => rfl
    | cons q tl ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hq : f q = lbl
      · subst hq
        simp [ih, Nat.add_comm]
      · have hbeq : (f q == lbl) = false := beq_false_of_ne hq
        have hne' : lbl ≠ f q := Ne.symm hq
        rw [hbeq]
        simp [ih, hq, hne']

  have h_wf_counts : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      1 ≤ D.length ∧
      (∀ a : ℕ, (diagramAllArcsFlat D).count a = if 1 ≤ a ∧ a ≤ 2 * D.length then 2 else 0) ∧
      (∀ a ∈ diagramAllArcsFlat D, a ∈ Set.Icc 1 (2 * D.length)) := by
    intro D hWF
    unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF
    rw [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hWF
    obtain ⟨hn, hsort⟩ := hWF
    have hperm : (diagramAllArcsFlat D).Perm
        ((List.range (2 * D.length)).flatMap (fun k => [k + 1, k + 1])) := by
      have hp := (h_sort_perm (diagramAllArcsFlat D)).symm
      rw [hsort] at hp
      exact hp
    have hcnt : ∀ a : ℕ, (diagramAllArcsFlat D).count a =
        if 1 ≤ a ∧ a ≤ 2 * D.length then 2 else 0 := by
      intro a
      rw [hperm.count_eq a, h_target_count]
    refine ⟨hn, hcnt, ?_⟩
    intro a ha
    have hpos : 0 < (diagramAllArcsFlat D).count a := List.count_pos_iff.mpr ha
    rw [hcnt a] at hpos
    split_ifs at hpos with hmem
    · exact hmem
    · omega

  have h_partner : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      ∀ p < 4 * D.length,
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
        (∀ q < 4 * D.length, q ≠ p →
          ((diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 ↔
            q = sigmaArcFlat D p)) := by
    intro D hWF p hp
    obtain ⟨_, hcnt, _⟩ := h_wf_counts D hWF
    set n := D.length
    set arcs := diagramAllArcsFlat D
    have harcs_len : arcs.length = 4 * n := h_arcs_len D
    have hp_len : p < arcs.length := by omega
    set lbl := arcs.getD p 0
    have hlbl_mem : lbl ∈ arcs := by
      have : lbl = arcs[p]'hp_len := List.getD_eq_getElem arcs 0 hp_len
      rw [this]
      exact List.getElem_mem hp_len
    have hlbl_cnt : arcs.count lbl = 2 := by
      have hpos : 0 < arcs.count lbl := List.count_pos_iff.mpr hlbl_mem
      have hc := hcnt lbl
      split_ifs at hc with hmem
      · exact hc
      · omega
    have harcs_eq_map : arcs = (List.range (4 * n)).map (fun q => arcs.getD q 0) := by
      apply List.ext_getElem
      · simp [harcs_len]
      · intro q hq1 hq2
        simp only [List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem arcs 0 hq1).symm
    set occ := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)
    have hocc_len : occ.length = 2 := by
      have hm := h_count_map_filter (List.range (4 * n)) (fun q => arcs.getD q 0) lbl
      rw [← harcs_eq_map, hlbl_cnt] at hm
      exact hm.symm
    have hocc_nodup : occ.Nodup := List.nodup_range.filter _
    have hocc_mem : ∀ q : ℕ, q ∈ occ ↔ q < 4 * n ∧ arcs.getD q 0 = lbl := by
      intro q
      simp [occ, List.mem_filter, List.mem_range, beq_iff_eq]
    have hp_occ : p ∈ occ := (hocc_mem p).mpr ⟨hp, rfl⟩
    have hex_q0 : ∃ q₀ : ℕ, q₀ < 4 * n ∧ q₀ ≠ p ∧ arcs.getD q₀ 0 = lbl ∧
        ∀ q < 4 * n, q ≠ p → (arcs.getD q 0 = lbl ↔ q = q₀) := by
      rcases occ with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
      · simp at hocc_len
      · simp at hocc_len
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true] at hocc_nodup
        have hp_xy : p = x ∨ p = y := by simpa using hp_occ
        rcases hp_xy with rfl | rfl
        · have hy_mem : y < 4 * n ∧ arcs.getD y 0 = lbl := (hocc_mem y).mp (by simp)
          refine ⟨y, hy_mem.1, Ne.symm hocc_nodup.1, hy_mem.2, ?_⟩
          intro q hq hqp
          constructor
          · intro hqlbl
            have hq_in : q ∈ [p, y] := (hocc_mem q).mpr ⟨hq, hqlbl⟩
            rcases (show q = p ∨ q = y by simpa using hq_in) with rfl | rfl
            · exact False.elim (hqp rfl)
            · rfl
          · rintro rfl; exact hy_mem.2
        · have hx_mem : x < 4 * n ∧ arcs.getD x 0 = lbl := (hocc_mem x).mp (by simp)
          refine ⟨x, hx_mem.1, hocc_nodup.1, hx_mem.2, ?_⟩
          intro q hq hqp
          constructor
          · intro hqlbl
            have hq_in : q ∈ [x, p] := (hocc_mem q).mpr ⟨hq, hqlbl⟩
            rcases (show q = x ∨ q = p by simpa using hq_in) with rfl | rfl
            · rfl
            · exact False.elim (hqp rfl)
          · rintro rfl; exact hx_mem.2
      · simp at hocc_len
    obtain ⟨q₀, hq₀_lt, hq₀_ne, hq₀_lbl, hq₀_uniq⟩ := hex_q0
    have hsig_eq : sigmaArcFlat D p = q₀ := by
      unfold sigmaArcFlat
      dsimp only
      cases hfind : (List.range (4 * D.length)).find? (fun q =>
          (q != p) && ((diagramAllArcsFlat D).getD q 0 == (diagramAllArcsFlat D).getD p 0)) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind q₀ (List.mem_range.mpr hq₀_lt)
        apply hnone
        rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact ⟨hq₀_ne, hq₀_lbl⟩
      | some q' =>
        dsimp only
        have hq'_lt : q' < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hq'_pred := List.find?_some hfind
        rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq'_pred
        exact (hq₀_uniq q' hq'_lt hq'_pred.1).mp hq'_pred.2
    rw [hsig_eq]
    exact ⟨hq₀_lt, hq₀_ne, hq₀_lbl, hq₀_uniq⟩

  
  
  
  have movie_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink} {d₁ d₂ : ℤ},
      CheckerboardMovie M₁ M₂ d₁ → CheckerboardMovie M₂ M₃ d₂ →
      CheckerboardMovie M₁ M₃ (d₁ + d₂) := by
    intro M₁ M₂ M₃ d₁ d₂ h₁ h₂
    induction h₁ with
    | refl _ _ => simpa only [zero_add] using h₂
    | step M_a M_b _ da db hMa hMb hStep _ ih =>
        simpa only [add_assoc] using
          CheckerboardMovie.step M_a M_b M₃ da (db + d₂) hMa hMb hStep (ih h₂)

  have symm_refl : ∀ {M : CheckerboardLink},
      IsValidCheckerboardLink M → ValidSymmZeroMovie M M :=
    fun hM => ⟨hM, hM, CheckerboardMovie.refl _ hM, CheckerboardMovie.refl _ hM⟩

  have symm_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink},
      ValidSymmZeroMovie M₁ M₂ → ValidSymmZeroMovie M₂ M₃ → ValidSymmZeroMovie M₁ M₃ := by
    intro M₁ M₂ M₃ h₁ h₂
    refine ⟨h₁.1, h₂.2.1, ?_, ?_⟩
    · simpa using movie_trans h₁.2.2.1 h₂.2.2.1
    · simpa using movie_trans h₂.2.2.2 h₁.2.2.2

  
  
  
  let portMap : ∀ (m : ℕ), Equiv.Perm (Fin m) → ℕ → ℕ :=
    fun m ρ p => if h : p / 4 < m then 4 * (ρ ⟨p / 4, h⟩).val + p % 4 else p

  have h_pm_lt : ∀ (m : ℕ) (ρ : Equiv.Perm (Fin m)) (p : ℕ),
      p < 4 * m ↔ portMap m ρ p < 4 * m := by
    intro m ρ p
    dsimp only [portMap]
    by_cases h : p / 4 < m
    · rw [dif_pos h]
      have h_lt := (ρ ⟨p / 4, h⟩).isLt
      omega
    · rw [dif_neg h]

  have h_pm_left : ∀ (m : ℕ) (ρ : Equiv.Perm (Fin m)) (p : ℕ),
      portMap m ρ.symm (portMap m ρ p) = p := by
    intro m ρ p
    dsimp only [portMap]
    by_cases h : p / 4 < m
    · rw [dif_pos h]
      have h_lt := (ρ ⟨p / 4, h⟩).isLt
      have hdiv : (4 * (ρ ⟨p / 4, h⟩).val + p % 4) / 4 = (ρ ⟨p / 4, h⟩).val := by omega
      have hmod : (4 * (ρ ⟨p / 4, h⟩).val + p % 4) % 4 = p % 4 := by omega
      have h' : (4 * (ρ ⟨p / 4, h⟩).val + p % 4) / 4 < m := by omega
      rw [dif_pos h', hmod]
      have hfin : (⟨(4 * (ρ ⟨p / 4, h⟩).val + p % 4) / 4, h'⟩ : Fin m) = ρ ⟨p / 4, h⟩ :=
        Fin.ext hdiv
      rw [hfin, ρ.symm_apply_apply]
      dsimp only
      omega
    · rw [dif_neg h, dif_neg h]

  have h_pm_right : ∀ (m : ℕ) (ρ : Equiv.Perm (Fin m)) (p : ℕ),
      portMap m ρ (portMap m ρ.symm p) = p :=
    fun m ρ p => h_pm_left m ρ.symm p

  have h_pm_block : ∀ (m : ℕ) (ρ : Equiv.Perm (Fin m)) (r : ℕ) (hr : r < m) (j : ℕ) (_ : j < 4),
      portMap m ρ (4 * r + j) = 4 * (ρ ⟨r, hr⟩).val + j := by
    intro m ρ r hr j hj
    dsimp only [portMap]
    have hdiv : (4 * r + j) / 4 = r := by omega
    have hmod : (4 * r + j) % 4 = j := by omega
    have h' : (4 * r + j) / 4 < m := by omega
    rw [dif_pos h', hmod]
    have hfin : (⟨(4 * r + j) / 4, h'⟩ : Fin m) = ⟨r, hr⟩ := Fin.ext hdiv
    rw [hfin]

  have h_perm_valid : ∀ (L : CheckerboardLink) (π : Equiv.Perm (Fin L.crossings.length)),
      IsValidCheckerboardLink L → IsValidCheckerboardLink (permuteCrossingsLink L π) := by
    intro L π hL
    let n := L.crossings.length
    set L' := permuteCrossingsLink L π
    have hL'_cr_len : L'.crossings.length = n := by simp [L', permuteCrossingsLink, n]
    have hL'_cc_len : L'.cornerColor.length = 4 * n := by simp [L', permuteCrossingsLink, n]
    have hL'_psc_len : L'.portSurfComp.length = 4 * n := by simp [L', permuteCrossingsLink, n]
    have h_cc_eval : ∀ p < 4 * n,
        L'.cornerColor.getD p false = L.cornerColor.getD (portMap n π p) false := by
      intro p hp
      have hp' : p < L'.cornerColor.length := by omega
      have hdiv : p / 4 < n := by omega
      rw [List.getD_eq_getElem _ false hp']
      simp [L', permuteCrossingsLink, portMap, n, dif_pos hdiv]
    have h_psc_eval : ∀ p < 4 * n,
        L'.portSurfComp.getD p 0 = L.portSurfComp.getD (portMap n π p) 0 := by
      intro p hp
      have hp' : p < L'.portSurfComp.length := by omega
      have hdiv : p / 4 < n := by omega
      rw [List.getD_eq_getElem _ 0 hp']
      simp [L', permuteCrossingsLink, portMap, n, dif_pos hdiv]
    have h_arcs_eval : ∀ p < 4 * n,
        (diagramAllArcsFlat L'.crossings).getD p 0 =
          (diagramAllArcsFlat L.crossings).getD (portMap n π p) 0 := by
      intro p hp
      have hdiv : p / 4 < n := by omega
      have hdiv' : p / 4 < L'.crossings.length := by omega
      have hmod : p % 4 < 4 := by omega
      have hp_eq : p = 4 * (p / 4) + p % 4 := by omega
      have hpm_eq : portMap n π p = 4 * (π ⟨p / 4, hdiv⟩).val + p % 4 := by
        dsimp only [portMap]; rw [dif_pos hdiv]
      conv_lhs => rw [hp_eq]
      rw [hpm_eq, h_arcs_getD L'.crossings (p / 4) hdiv' (p % 4) hmod,
        h_arcs_getD L.crossings (π ⟨p / 4, hdiv⟩).val (π ⟨p / 4, hdiv⟩).isLt (p % 4) hmod]
      have hcr_eq : L'.crossings[p / 4]'hdiv' =
          L.crossings[(π ⟨p / 4, hdiv⟩).val]'(π ⟨p / 4, hdiv⟩).isLt := by
        simp [L', permuteCrossingsLink]
      rw [hcr_eq]
    have h_ref_eval : ∀ p < 4 * n,
        refPortIn L'.crossings p = refPortIn L.crossings (portMap n π p) := by
      intro p hp
      have hdiv : p / 4 < n := by omega
      have hdiv' : p / 4 < L'.crossings.length := by omega
      have hpm_eq : portMap n π p = 4 * (π ⟨p / 4, hdiv⟩).val + p % 4 := by
        dsimp only [portMap]; rw [dif_pos hdiv]
      have hdiv2 : (portMap n π p) / 4 = (π ⟨p / 4, hdiv⟩).val := by omega
      have hmod2 : (portMap n π p) % 4 = p % 4 := by omega
      have hlt2 : (portMap n π p) / 4 < L.crossings.length := by
        rw [hdiv2]; exact (π ⟨p / 4, hdiv⟩).isLt
      unfold refPortIn
      dsimp only
      rw [dif_pos hdiv', dif_pos hlt2, hmod2]
      have hcr_eq : L'.crossings[p / 4]'hdiv' =
          L.crossings[(portMap n π p) / 4]'hlt2 := by
        simp only [L', permuteCrossingsLink, List.getElem_ofFn]
        congr 1
        exact hdiv2.symm
      rw [hcr_eq]
    have h_wf_and_sigma : IsWellFormedDiagram L.crossings →
        IsWellFormedDiagram L'.crossings ∧
        ∀ p < 4 * n,
          sigmaArcFlat L'.crossings p =
            portMap n π.symm (sigmaArcFlat L.crossings (portMap n π p)) := by
      intro hWF
      have hcr_perm : L'.crossings.Perm L.crossings := by
        have h1 : L'.crossings = List.ofFn ((fun r : Fin n => L.crossings[r.val]'r.isLt) ∘ π) := rfl
        rw [h1]
        exact (Equiv.Perm.ofFn_comp_perm π (fun r : Fin n => L.crossings[r.val]'r.isLt)).trans
          (by rw [List.ofFn_getElem])
      have harcs_perm : (diagramAllArcsFlat L'.crossings).Perm (diagramAllArcsFlat L.crossings) :=
        List.Perm.flatMap_right _ hcr_perm
      have hWF' : IsWellFormedDiagram L'.crossings := by
        unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF ⊢
        rw [hL'_cr_len, h_sort_eq_of_perm harcs_perm]
        exact hWF
      refine ⟨hWF', ?_⟩
      intro p hp
      set p₁ := portMap n π p
      have hp₁ : p₁ < 4 * n := (h_pm_lt n π p).mp hp
      obtain ⟨hq₁_lt, hq₁_ne, hq₁_lbl, _⟩ := h_partner L.crossings hWF p₁ hp₁
      set q₁ := sigmaArcFlat L.crossings p₁
      set q := portMap n π.symm q₁
      have hq_lt : q < 4 * n := (h_pm_lt n π.symm q₁).mp hq₁_lt
      have hq_pm : portMap n π q = q₁ := h_pm_right n π q₁
      have hq_ne : q ≠ p := by
        intro heq
        apply hq₁_ne
        calc q₁ = portMap n π q := hq_pm.symm
          _ = portMap n π p := by rw [heq]
          _ = p₁ := rfl
      have hq_lbl' : (diagramAllArcsFlat L'.crossings).getD q 0 =
          (diagramAllArcsFlat L'.crossings).getD p 0 := by
        rw [h_arcs_eval q hq_lt, hq_pm, hq₁_lbl, ← h_arcs_eval p hp]
      have hpart' := (h_partner L'.crossings hWF' p (by omega)).2.2.2 q (by omega) hq_ne
      exact (hpart'.mp hq_lbl').symm

    rcases hL with ⟨h1, hcc_len, hfrc_len, hpsc_len, hfsc_len,
      hcb1, hcb2, hsc_arc, hsc_opp, hpsc_le, hfsc_le, hsurf_surj⟩
    have h_psc_mem : ∀ α : ℕ, α ∈ L'.portSurfComp ↔ α ∈ L.portSurfComp := by
      intro α
      constructor
      · intro hmem
        obtain ⟨p, hp_len, rfl⟩ := List.getElem_of_mem hmem
        have hp : p < 4 * n := by omega
        have hq : portMap n π p < L.portSurfComp.length := by
          have := (h_pm_lt n π p).mp hp; omega
        have heq : L'.portSurfComp[p]'hp_len = L.portSurfComp[portMap n π p]'hq := by
          rw [← List.getD_eq_getElem _ 0 hp_len, h_psc_eval p hp, List.getD_eq_getElem _ 0 hq]
        rw [heq]
        exact List.getElem_mem hq
      · intro hmem
        obtain ⟨q, hq_len, rfl⟩ := List.getElem_of_mem hmem
        have hq : q < 4 * n := by omega
        set p := portMap n π.symm q
        have hp : p < 4 * n := (h_pm_lt n π.symm q).mp hq
        have hp_len : p < L'.portSurfComp.length := by omega
        have heq : L.portSurfComp[q]'hq_len = L'.portSurfComp[p]'hp_len := by
          rw [← List.getD_eq_getElem _ 0 hp_len, h_psc_eval p hp, h_pm_right n π q,
            List.getD_eq_getElem _ 0 hq_len]
        rw [heq]
        exact List.getElem_mem hp_len

    refine ⟨?_, ?_, hfrc_len, ?_, hfsc_len, ?_, ?_, ?_, ?_, ?_, hfsc_le, ?_⟩
    · rcases h1 with ⟨hn0, hnf⟩ | ⟨hWF, hRef⟩
      · left; exact ⟨by omega, hnf⟩
      · right
        obtain ⟨hWF', hSig⟩ := h_wf_and_sigma hWF
        refine ⟨hWF', ?_⟩
        intro p hp
        have hp_n : p < 4 * n := by omega
        set p₁ := portMap n π p
        have hp₁ : p₁ < 4 * n := (h_pm_lt n π p).mp hp_n
        have hq₁ : sigmaArcFlat L.crossings p₁ < 4 * n := (h_partner L.crossings hWF p₁ hp₁).1
        have hq : portMap n π.symm (sigmaArcFlat L.crossings p₁) < 4 * n :=
          (h_pm_lt n π.symm _).mp hq₁
        rw [hSig p hp_n, h_ref_eval _ hq, h_pm_right n π _, hRef p₁ hp₁, h_ref_eval p hp_n]
    · omega
    · omega
    · intro r hr j hj
      have hr_n : r < n := by omega
      set r₁ := (π ⟨r, hr_n⟩).val
      have hr₁ : r₁ < n := (π ⟨r, hr_n⟩).isLt
      rw [h_cc_eval (4 * r + (j + 1) % 4) (by omega), h_cc_eval (4 * r + j) (by omega),
        h_pm_block n π r hr_n ((j + 1) % 4) (by omega), h_pm_block n π r hr_n j hj]
      exact hcb1 r₁ hr₁ j hj
    · intro r hr j hj
      have hr_n : r < n := by omega
      have hWF : IsWellFormedDiagram L.crossings := by
        rcases h1 with ⟨hn0, _⟩ | ⟨hWF, _⟩
        · omega
        · exact hWF
      obtain ⟨_, hSig⟩ := h_wf_and_sigma hWF
      set r₁ := (π ⟨r, hr_n⟩).val
      have hr₁ : r₁ < n := (π ⟨r, hr_n⟩).isLt
      have hp_n : 4 * r + j < 4 * n := by omega
      have hq₁ : sigmaArcFlat L.crossings (4 * r₁ + j) < 4 * n :=
        (h_partner L.crossings hWF (4 * r₁ + j) (by omega)).1
      have hq : portMap n π.symm (sigmaArcFlat L.crossings (4 * r₁ + j)) < 4 * n :=
        (h_pm_lt n π.symm _).mp hq₁
      rw [hSig (4 * r + j) hp_n, h_pm_block n π r hr_n j hj,
        h_cc_eval _ hq, h_pm_right n π _, hcb2 r₁ hr₁ j hj,
        h_cc_eval (4 * r + (j + 3) % 4) (by omega),
        h_pm_block n π r hr_n ((j + 3) % 4) (by omega)]
    · intro p hp
      have hp_n : p < 4 * n := by omega
      have hWF : IsWellFormedDiagram L.crossings := by
        rcases h1 with ⟨hn0, _⟩ | ⟨hWF, _⟩
        · omega
        · exact hWF
      obtain ⟨_, hSig⟩ := h_wf_and_sigma hWF
      set p₁ := portMap n π p
      have hp₁ : p₁ < 4 * n := (h_pm_lt n π p).mp hp_n
      have hq₁ : sigmaArcFlat L.crossings p₁ < 4 * n :=
        (h_partner L.crossings hWF p₁ hp₁).1
      have hq : portMap n π.symm (sigmaArcFlat L.crossings p₁) < 4 * n :=
        (h_pm_lt n π.symm _).mp hq₁
      rw [hSig p hp_n, h_psc_eval _ hq, h_pm_right n π _, hsc_arc p₁ hp₁, h_psc_eval p hp_n]
    · intro r hr j hj
      have hr_n : r < n := by omega
      set r₁ := (π ⟨r, hr_n⟩).val
      have hr₁ : r₁ < n := (π ⟨r, hr_n⟩).isLt
      rw [h_psc_eval (4 * r + (j + 2) % 4) (by omega), h_psc_eval (4 * r + j) (by omega),
        h_pm_block n π r hr_n ((j + 2) % 4) (by omega), h_pm_block n π r hr_n j hj]
      exact hsc_opp r₁ hr₁ j hj
    · intro α hα
      exact hpsc_le α ((h_psc_mem α).mp hα)
    · intro α hα
      have hmem := hsurf_surj α hα
      rw [List.mem_append] at hmem ⊢
      exact hmem.imp (fun h => (h_psc_mem α).mpr h) id

  have h_perm_one : ∀ (L : CheckerboardLink), IsValidCheckerboardLink L →
      permuteCrossingsLink L (1 : Equiv.Perm (Fin L.crossings.length)) = L := by
    intro L hL
    have hcc : L.cornerColor.length = 4 * L.crossings.length := hL.2.1
    have hpsc : L.portSurfComp.length = 4 * L.crossings.length := hL.2.2.2.1
    have h1 : (permuteCrossingsLink L 1).crossings = L.crossings := by
      simpa [permuteCrossingsLink] using List.ofFn_getElem (xs := L.crossings)
    have h2 : (permuteCrossingsLink L 1).cornerColor = L.cornerColor := by
      apply List.ext_getElem (by simp [permuteCrossingsLink, hcc])
      intro p hp1 hp2
      have hdiv : p / 4 < L.crossings.length := by omega
      have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
      simp only [permuteCrossingsLink, List.getElem_map, List.getElem_range, dif_pos hdiv,
        Equiv.Perm.coe_one, id_eq, hp_eq]
      exact List.getD_eq_getElem L.cornerColor false hp2
    have h3 : (permuteCrossingsLink L 1).portSurfComp = L.portSurfComp := by
      apply List.ext_getElem (by simp [permuteCrossingsLink, hpsc])
      intro p hp1 hp2
      have hdiv : p / 4 < L.crossings.length := by omega
      have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
      simp only [permuteCrossingsLink, List.getElem_map, List.getElem_range, dif_pos hdiv,
        Equiv.Perm.coe_one, id_eq, hp_eq]
      exact List.getD_eq_getElem L.portSurfComp 0 hp2
    cases L
    dsimp only [permuteCrossingsLink] at h1 h2 h3 ⊢
    rw [h1, h2, h3]

  have h_perm_mul : ∀ (L : CheckerboardLink) (g f : Equiv.Perm (Fin L.crossings.length))
      (hlen : (permuteCrossingsLink L g).crossings.length = L.crossings.length),
      permuteCrossingsLink (permuteCrossingsLink L g)
        ((finCongr hlen).trans (f.trans (finCongr hlen).symm)) =
        permuteCrossingsLink L (g * f) := by
    intro L g f hlen
    let n := L.crossings.length
    set L₁ := permuteCrossingsLink L g
    set f' := (finCongr hlen).trans (f.trans (finCongr hlen).symm)
    have hf'_val : ∀ (k : ℕ) (hk₁ : k < L₁.crossings.length) (hk : k < n),
        (f' ⟨k, hk₁⟩).val = (f ⟨k, hk⟩).val := by
      intro k hk₁ hk
      simp [f', finCongr_apply]
    have h1 : (permuteCrossingsLink L₁ f').crossings =
        (permuteCrossingsLink L (g * f)).crossings := by
      apply List.ext_getElem (by simp [permuteCrossingsLink, hlen, n])
      intro r hr1 hr2
      simp only [permuteCrossingsLink, List.getElem_ofFn, L₁, Equiv.Perm.mul_apply]
      congr 1
    have h2 : (permuteCrossingsLink L₁ f').cornerColor =
        (permuteCrossingsLink L (g * f)).cornerColor := by
      apply List.ext_getElem (by simp [permuteCrossingsLink, hlen, n])
      intro p hp1 hp2
      have hp_4n : p < 4 * n := by simpa [permuteCrossingsLink, n] using hp2
      have hdiv_n : p / 4 < L.crossings.length := by omega
      have hdiv_1 : p / 4 < L₁.crossings.length := by omega
      simp only [permuteCrossingsLink, List.getElem_map, List.getElem_range,
        dif_pos hdiv_1, dif_pos hdiv_n]
      rw [hf'_val (p / 4) hdiv_1 hdiv_n]
      set q := 4 * (f ⟨p / 4, hdiv_n⟩).val + p % 4
      have hq_lt : q < 4 * n := by
        have := (f ⟨p / 4, hdiv_n⟩).isLt; omega
      have hq_len : q < L₁.cornerColor.length := by
        simpa [L₁, permuteCrossingsLink, n] using hq_lt
      rw [List.getD_eq_getElem _ false hq_len]
      have hq_div : q / 4 < L.crossings.length := by omega
      have hq_mod : q % 4 = p % 4 := by omega
      have hq_fin : (⟨q / 4, hq_div⟩ : Fin L.crossings.length) = f ⟨p / 4, hdiv_n⟩ := by
        apply Fin.ext; dsimp [q]; omega
      simp only [L₁, permuteCrossingsLink, List.getElem_map, List.getElem_range,
        dif_pos hq_div, hq_fin, hq_mod, Equiv.Perm.mul_apply]
    have h3 : (permuteCrossingsLink L₁ f').portSurfComp =
        (permuteCrossingsLink L (g * f)).portSurfComp := by
      apply List.ext_getElem (by simp [permuteCrossingsLink, hlen, n])
      intro p hp1 hp2
      have hp_4n : p < 4 * n := by simpa [permuteCrossingsLink, n] using hp2
      have hdiv_n : p / 4 < L.crossings.length := by omega
      have hdiv_1 : p / 4 < L₁.crossings.length := by omega
      simp only [permuteCrossingsLink, List.getElem_map, List.getElem_range,
        dif_pos hdiv_1, dif_pos hdiv_n]
      rw [hf'_val (p / 4) hdiv_1 hdiv_n]
      set q := 4 * (f ⟨p / 4, hdiv_n⟩).val + p % 4
      have hq_lt : q < 4 * n := by
        have := (f ⟨p / 4, hdiv_n⟩).isLt; omega
      have hq_len : q < L₁.portSurfComp.length := by
        simpa [L₁, permuteCrossingsLink, n] using hq_lt
      rw [List.getD_eq_getElem _ 0 hq_len]
      have hq_div : q / 4 < L.crossings.length := by omega
      have hq_mod : q % 4 = p % 4 := by omega
      have hq_fin : (⟨q / 4, hq_div⟩ : Fin L.crossings.length) = f ⟨p / 4, hdiv_n⟩ := by
        apply Fin.ext; dsimp [q]; omega
      simp only [L₁, permuteCrossingsLink, List.getElem_map, List.getElem_range,
        dif_pos hq_div, hq_fin, hq_mod, Equiv.Perm.mul_apply]
    cases L
    dsimp only [permuteCrossingsLink, L₁] at h1 h2 h3 ⊢
    rw [h1, h2, h3]

  
  
  
  have h_adj_step : ∀ (M : CheckerboardLink) (r : ℕ) (hr : r + 1 < M.crossings.length),
      IsValidCheckerboardLink M →
      ElementaryMovieStep M
        (permuteCrossingsLink M (Equiv.swap ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩)) 0 := by
    intro M r hr hM
    set n := M.crossings.length
    set τ := Equiv.swap (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin n) ⟨r + 1, hr⟩
    have hcc : M.cornerColor.length = 4 * n := hM.2.1
    have hpsc : M.portSurfComp.length = 4 * n := hM.2.2.2.1
    have h_cr_eq : swapListAdj M.crossings r =
        List.ofFn (fun k : Fin n => M.crossings[(τ k).val]'(τ k).isLt) := by
      unfold swapListAdj
      rw [dif_pos hr]
      apply List.ext_getElem (by simp [n])
      intro k hk1 hk2
      have hk_n : k < n := by simpa using hk2
      simp only [List.getElem_set, List.getElem_ofFn]
      by_cases hk_r1 : r + 1 = k
      · subst hk_r1
        rw [if_pos rfl]
        have hτ : τ ⟨r + 1, hr⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Equiv.swap_apply_right _ _
        simp [hτ]
      · rw [if_neg hk_r1]
        by_cases hk_r : r = k
        · subst hk_r
          rw [if_pos rfl]
          have hτ : τ ⟨r, Nat.lt_of_succ_lt hr⟩ = ⟨r + 1, hr⟩ := Equiv.swap_apply_left _ _
          simp [hτ]
        · rw [if_neg hk_r]
          have hne1 : (⟨k, hk_n⟩ : Fin n) ≠ ⟨r, Nat.lt_of_succ_lt hr⟩ :=
            fun h => hk_r (congrArg Fin.val h).symm
          have hne2 : (⟨k, hk_n⟩ : Fin n) ≠ ⟨r + 1, hr⟩ :=
            fun h => hk_r1 (congrArg Fin.val h).symm
          have hτ : τ ⟨k, hk_n⟩ = ⟨k, hk_n⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
          simp [hτ]
    have h_blk_eq : ∀ {α : Type} (xs : List α) (defVal : α),
        xs.length = 4 * n →
        swapPortBlock4 xs r defVal =
          (List.range (4 * n)).map (fun p =>
            if h : p / 4 < n then xs.getD (4 * (τ ⟨p / 4, h⟩).val + p % 4) defVal
            else defVal) := by
      intro α xs defVal hlen
      unfold swapPortBlock4
      apply List.ext_getElem (by simp [hlen])
      intro p hp1 hp2
      have hp_4n : p < 4 * n := by simpa using hp2
      have hdiv : p / 4 < n := by omega
      simp only [List.getElem_map, List.getElem_range, dif_pos hdiv]
      by_cases h1 : p / 4 = r
      · have hbeq : (p / 4 == r) = true := beq_iff_eq.mpr h1
        rw [hbeq, if_pos rfl]
        have hfin : (⟨p / 4, hdiv⟩ : Fin n) = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext h1
        have hτ : τ ⟨r, Nat.lt_of_succ_lt hr⟩ = ⟨r + 1, hr⟩ := Equiv.swap_apply_left _ _
        rw [hfin, hτ]
      · have hbeq1 : (p / 4 == r) = false := beq_false_of_ne h1
        rw [hbeq1]
        by_cases h2 : p / 4 = r + 1
        · have hbeq2 : (p / 4 == r + 1) = true := beq_iff_eq.mpr h2
          rw [hbeq2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hfin : (⟨p / 4, hdiv⟩ : Fin n) = ⟨r + 1, hr⟩ := Fin.ext h2
          have hτ : τ ⟨r + 1, hr⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Equiv.swap_apply_right _ _
          rw [hfin, hτ]
        · have hbeq2 : (p / 4 == r + 1) = false := beq_false_of_ne h2
          rw [hbeq2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne1 : (⟨p / 4, hdiv⟩ : Fin n) ≠ ⟨r, Nat.lt_of_succ_lt hr⟩ :=
            fun h => h1 (congrArg Fin.val h)
          have hne2 : (⟨p / 4, hdiv⟩ : Fin n) ≠ ⟨r + 1, hr⟩ :=
            fun h => h2 (congrArg Fin.val h)
          have hτ : τ ⟨p / 4, hdiv⟩ = ⟨p / 4, hdiv⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
          have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
          rw [hτ]
          dsimp only
          rw [hp_eq]
    have h_rec_eq : { M with
        crossings := swapListAdj M.crossings r
        cornerColor := swapPortBlock4 M.cornerColor r false
        portSurfComp := swapPortBlock4 M.portSurfComp r 0 } = permuteCrossingsLink M τ := by
      unfold permuteCrossingsLink
      rw [h_cr_eq, h_blk_eq M.cornerColor false hcc, h_blk_eq M.portSurfComp 0 hpsc]
    rw [← h_rec_eq]
    exact ElementaryMovieStep.swapCrossings M r hr

  have h_adj_symm : ∀ (M : CheckerboardLink) (r : ℕ) (hr : r + 1 < M.crossings.length),
      IsValidCheckerboardLink M →
      ValidSymmZeroMovie M
        (permuteCrossingsLink M (Equiv.swap ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩)) := by
    intro M r hr hM
    set τ := Equiv.swap (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin M.crossings.length) ⟨r + 1, hr⟩
    set M' := permuteCrossingsLink M τ
    have hM' : IsValidCheckerboardLink M' := h_perm_valid M τ hM
    have h_fwd : CheckerboardMovie M M' 0 :=
      CheckerboardMovie.step M M' M' 0 0 hM hM' (h_adj_step M r hr hM) (CheckerboardMovie.refl M' hM')
    have hlen : M'.crossings.length = M.crossings.length := by simp [M', permuteCrossingsLink]
    have hr' : r + 1 < M'.crossings.length := by omega
    set τ' := Equiv.swap (⟨r, Nat.lt_of_succ_lt hr'⟩ : Fin M'.crossings.length) ⟨r + 1, hr'⟩
    have hstep_rev := h_adj_step M' r hr' hM'
    have hτ'_eq : τ' = (finCongr hlen).trans (τ.trans (finCongr hlen).symm) := by
      ext k
      simp only [τ', τ, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.swap_apply_def]
      by_cases hk1 : k.val = r
      · have h1 : k = ⟨r, Nat.lt_of_succ_lt hr'⟩ := Fin.ext hk1
        have h2 : Fin.cast hlen k = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext hk1
        simp [h1, h2]
      · have h1 : k ≠ ⟨r, Nat.lt_of_succ_lt hr'⟩ := fun h => hk1 (congrArg Fin.val h)
        have h2 : Fin.cast hlen k ≠ ⟨r, Nat.lt_of_succ_lt hr⟩ := fun h => hk1 (congrArg Fin.val h)
        by_cases hk2 : k.val = r + 1
        · have h3 : k = ⟨r + 1, hr'⟩ := Fin.ext hk2
          have h4 : Fin.cast hlen k = ⟨r + 1, hr⟩ := Fin.ext hk2
          simp [h1, h2, h3, h4]
        · have h3 : k ≠ ⟨r + 1, hr'⟩ := fun h => hk2 (congrArg Fin.val h)
          have h4 : Fin.cast hlen k ≠ ⟨r + 1, hr⟩ := fun h => hk2 (congrArg Fin.val h)
          simp [h1, h2, h3, h4]
    have h_back_eq : permuteCrossingsLink M' τ' = M := by
      rw [hτ'_eq, h_perm_mul M τ τ hlen, Equiv.swap_mul_self, h_perm_one M hM]
    rw [h_back_eq] at hstep_rev
    have h_rev : CheckerboardMovie M' M 0 :=
      CheckerboardMovie.step M' M M 0 0 hM' hM hstep_rev (CheckerboardMovie.refl M hM)
    exact ⟨hM, hM', h_fwd, h_rev⟩

  let adjGen : ∀ (n : ℕ), ℕ → Equiv.Perm (Fin n) :=
    fun n r => if hr : r + 1 < n then Equiv.swap ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩ else 1

  have h_factor_dist : ∀ (n d a : ℕ) (had : a + d + 1 < n),
      ∃ rs : List ℕ, (∀ r ∈ rs, r + 1 < n) ∧
        (rs.map (adjGen n)).prod = Equiv.swap ⟨a, by omega⟩ ⟨a + d + 1, had⟩ := by
    intro n d
    induction d with
    | zero =>
      intro a had
      refine ⟨[a], ?_, ?_⟩
      · intro r hr; simp at hr; omega
      · simp [adjGen, dif_pos had]
    | succ d ih =>
      intro a had
      have had0 : a + d + 1 < n := by omega
      obtain ⟨rs₀, hrs₀_lt, hrs₀_prod⟩ := ih a had0
      let u : Fin n := ⟨a, by omega⟩
      let v : Fin n := ⟨a + d + 1, had0⟩
      let w : Fin n := ⟨a + (d + 1) + 1, had⟩
      have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
      have huw : u ≠ w := fun h => by have := congrArg Fin.val h; dsimp [u, w] at this; omega
      have hvw_lt : (a + d + 1) + 1 < n := by omega
      refine ⟨[a + d + 1] ++ rs₀ ++ [a + d + 1], ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | hr₀) | rfl
        · exact hvw_lt
        · exact hrs₀_lt r hr₀
        · exact hvw_lt
      · rw [List.map_append, List.map_append, List.prod_append, List.prod_append, hrs₀_prod]
        have h_gen : ([a + d + 1].map (adjGen n)).prod = Equiv.swap v w := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            adjGen, dif_pos hvw_lt]
          congr 1 <;> exact Fin.ext (by dsimp [v, w]; omega)
        rw [h_gen]
        change (Equiv.swap v w * Equiv.swap u v) * Equiv.swap v w = Equiv.swap u w
        rw [Equiv.mul_swap_eq_swap_mul (Equiv.swap v w) u v,
          Equiv.swap_apply_of_ne_of_ne huv huw, Equiv.swap_apply_left,
          mul_assoc, Equiv.swap_mul_self, mul_one]

  have h_factor_swap : ∀ (n : ℕ) (x y : Fin n), x ≠ y →
      ∃ rs : List ℕ, (∀ r ∈ rs, r + 1 < n) ∧ (rs.map (adjGen n)).prod = Equiv.swap x y := by
    intro n x y hxy
    have hval_ne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have heq : x.val + (y.val - x.val - 1) + 1 = y.val := by omega
      have had : x.val + (y.val - x.val - 1) + 1 < n := by omega
      obtain ⟨rs, hrs_lt, hrs_prod⟩ := h_factor_dist n (y.val - x.val - 1) x.val had
      refine ⟨rs, hrs_lt, hrs_prod.trans ?_⟩
      congr 1
      exact Fin.ext heq
    · have heq : y.val + (x.val - y.val - 1) + 1 = x.val := by omega
      have had : y.val + (x.val - y.val - 1) + 1 < n := by omega
      obtain ⟨rs, hrs_lt, hrs_prod⟩ := h_factor_dist n (x.val - y.val - 1) y.val had
      refine ⟨rs, hrs_lt, hrs_prod.trans ?_⟩
      rw [Equiv.swap_comm x y]
      congr 1
      exact Fin.ext heq

  have h_factor_perm : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
      ∃ rs : List ℕ, (∀ r ∈ rs, r + 1 < n) ∧ (rs.map (adjGen n)).prod = π := by
    intro n π
    refine Equiv.Perm.swap_induction_on π ?_ ?_
    · exact ⟨[], by simp, by simp⟩
    · intro f x y hxy ih
      obtain ⟨rs₁, h₁_lt, h₁_prod⟩ := h_factor_swap n x y hxy
      obtain ⟨rs₂, h₂_lt, h₂_prod⟩ := ih
      refine ⟨rs₁ ++ rs₂, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr₁ | hr₂
        · exact h₁_lt r hr₁
        · exact h₂_lt r hr₂
      · rw [List.map_append, List.prod_append, h₁_prod, h₂_prod]

  
  
  
  have h_word_movie : ∀ (n : ℕ) (rs : List ℕ),
      (∀ r ∈ rs, r + 1 < n) →
      ∀ (M : CheckerboardLink) (h_n : M.crossings.length = n),
        IsValidCheckerboardLink M →
        ValidSymmZeroMovie M
          (permuteCrossingsLink M
            ((finCongr h_n).trans (((rs.map (adjGen n)).prod).trans (finCongr h_n).symm))) := by
    intro n rs
    induction rs with
    | nil =>
      intro _ M h_n hM
      have h1 : (finCongr h_n).trans (((([] : List ℕ).map (adjGen n)).prod).trans (finCongr h_n).symm) =
          (1 : Equiv.Perm (Fin M.crossings.length)) := by
        ext k
        simp [finCongr_apply]
      rw [h1, h_perm_one M hM]
      exact symm_refl hM
    | cons r tl ih =>
      intro hrs M h_n hM
      have hr_n : r + 1 < n := hrs r (by simp)
      have hr_M : r + 1 < M.crossings.length := by omega
      set g : Equiv.Perm (Fin M.crossings.length) :=
        Equiv.swap ⟨r, Nat.lt_of_succ_lt hr_M⟩ ⟨r + 1, hr_M⟩
      set f : Equiv.Perm (Fin M.crossings.length) :=
        (finCongr h_n).trans (((tl.map (adjGen n)).prod).trans (finCongr h_n).symm)
      set M_mid := permuteCrossingsLink M g
      have h_mov1 : ValidSymmZeroMovie M M_mid := h_adj_symm M r hr_M hM
      have hlen_mid : M_mid.crossings.length = M.crossings.length := by
        simp [M_mid, permuteCrossingsLink]
      have h_n_mid : M_mid.crossings.length = n := hlen_mid.trans h_n
      have h_mov2 := ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)) M_mid h_n_mid h_mov1.2.1
      have h_cast_f : (finCongr h_n_mid).trans
          (((tl.map (adjGen n)).prod).trans (finCongr h_n_mid).symm) =
          (finCongr hlen_mid).trans (f.trans (finCongr hlen_mid).symm) := by
        ext k
        simp [f, finCongr_apply]
      have h_gf_eq : g * f =
          (finCongr h_n).trans ((((r :: tl).map (adjGen n)).prod).trans (finCongr h_n).symm) := by
        ext k
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, Equiv.trans_apply,
          finCongr_apply, Fin.val_cast, f]
        have hg_adj : adjGen n r = Equiv.swap ⟨r, Nat.lt_of_succ_lt hr_n⟩ ⟨r + 1, hr_n⟩ := by
          simp [adjGen, dif_pos hr_n]
        rw [hg_adj]
        set u := (tl.map (adjGen n)).prod (Fin.cast h_n k)
        simp only [g, Equiv.swap_apply_def]
        by_cases hu1 : u.val = r
        · have h1 : Fin.cast h_n.symm u = ⟨r, Nat.lt_of_succ_lt hr_M⟩ := Fin.ext hu1
          have h2 : u = ⟨r, Nat.lt_of_succ_lt hr_n⟩ := Fin.ext hu1
          simp [h1, h2]
        · have h1 : Fin.cast h_n.symm u ≠ ⟨r, Nat.lt_of_succ_lt hr_M⟩ :=
            fun h => hu1 (congrArg Fin.val h)
          have h2 : u ≠ ⟨r, Nat.lt_of_succ_lt hr_n⟩ :=
            fun h => hu1 (congrArg Fin.val h)
          by_cases hu2 : u.val = r + 1
          · have h3 : Fin.cast h_n.symm u = ⟨r + 1, hr_M⟩ := Fin.ext hu2
            have h4 : u = ⟨r + 1, hr_n⟩ := Fin.ext hu2
            simp [h1, h2, h3, h4]
          · have h3 : Fin.cast h_n.symm u ≠ ⟨r + 1, hr_M⟩ :=
              fun h => hu2 (congrArg Fin.val h)
            have h4 : u ≠ ⟨r + 1, hr_n⟩ :=
              fun h => hu2 (congrArg Fin.val h)
            simp [h1, h2, h3, h4]
      rw [h_cast_f, h_perm_mul M g f hlen_mid, h_gf_eq] at h_mov2
      exact symm_trans h_mov1 h_mov2

  
  
  
  have h_relabel_arcs_flat : ∀ (π : ℕ → ℕ) (D : PlanarDiagram),
      diagramAllArcsFlat (relabelCrossingArcs π D) = (diagramAllArcsFlat D).map π := by
    intro π D
    induction D with
    | nil => rfl
    | cons c tl ih =>
      change [π c.1, π c.2.1, π c.2.2.1, π c.2.2.2.1] ++
          diagramAllArcsFlat (relabelCrossingArcs π tl) =
        [π c.1, π c.2.1, π c.2.2.1, π c.2.2.2.1] ++ (diagramAllArcsFlat tl).map π
      rw [ih]

  have h_count_map_eq : ∀ (π : ℕ → ℕ) (xs : List ℕ) (a b : ℕ),
      (∀ x ∈ xs, (π x = b ↔ x = a)) →
      (xs.map π).count b = xs.count a := by
    intro π xs a b hiff
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      have htl := ih (fun y hy => hiff y (List.mem_cons_of_mem x hy))
      have hx := hiff x (List.mem_cons_self)
      simp only [List.map_cons]
      by_cases hxa : x = a
      · have hπx : π x = b := hx.mpr hxa
        subst hxa
        simp [hπx, htl]
      · have hπx : π x ≠ b := fun h => hxa (hx.mp h)
        have hxa' : a ≠ x := Ne.symm hxa
        have hπx' : b ≠ π x := Ne.symm hπx
        simp [hxa, hxa', hπx, hπx', htl]

  refine ⟨?_, ?_⟩
  · 
    intro L π_cr hL
    obtain ⟨rs, hrs_lt, hrs_prod⟩ := h_factor_perm L.crossings.length π_cr
    have hmov := h_word_movie L.crossings.length rs hrs_lt L rfl hL
    rw [hrs_prod] at hmov
    have hcast_id : (finCongr (rfl : L.crossings.length = L.crossings.length)).trans
        (π_cr.trans (finCongr rfl).symm) = π_cr := by
      ext k; rfl
    rw [hcast_id] at hmov
    exact hmov
  · 
    intro L π_arc hL hBij
    set n := L.crossings.length
    set L' : CheckerboardLink := { L with crossings := relabelCrossingArcs π_arc L.crossings }
    by_cases hn0 : n = 0
    · have hnil : L.crossings = [] := List.eq_nil_of_length_eq_zero hn0
      have hL'_eq : L' = L := by
        cases L
        dsimp only [L', relabelCrossingArcs] at hnil ⊢
        rw [hnil]
        rfl
      rw [hL'_eq]
      exact symm_refl hL
    · have hL'_len : L'.crossings.length = n := by
        simp [L', relabelCrossingArcs, n]
      rcases hL.1 with ⟨h0, _⟩ | ⟨hWF, hRef⟩
      · exact False.elim (hn0 h0)
      · obtain ⟨hn1, hcnt, harcs_mem⟩ := h_wf_counts L.crossings hWF
        set arcs := diagramAllArcsFlat L.crossings
        set arcs' := diagramAllArcsFlat L'.crossings
        have harcs'_eq : arcs' = arcs.map π_arc := h_relabel_arcs_flat π_arc L.crossings
        have harcs_len : arcs.length = 4 * n := h_arcs_len L.crossings
        have harcs'_len : arcs'.length = 4 * n := by
          rw [h_arcs_len L'.crossings, hL'_len]
        have hWF' : IsWellFormedDiagram L'.crossings := by
          have harcs'_perm : arcs'.Perm arcs := by
            rw [List.perm_iff_count]
            intro b
            rw [harcs'_eq]
            by_cases hb : b ∈ Set.Icc 1 (2 * n)
            · obtain ⟨a, ha, rfl⟩ := hBij.surjOn hb
              rw [h_count_map_eq π_arc arcs a (π_arc a)]
              · rw [hcnt a, hcnt (π_arc a)]
                simp only [Set.mem_Icc] at ha hb
                rw [if_pos ha, if_pos hb]
              · intro x hx
                constructor
                · exact fun h => hBij.injOn (harcs_mem x hx) ha h
                · exact congrArg π_arc
            · have hnot : ¬ (1 ≤ b ∧ b ≤ 2 * n) := by simpa [Set.mem_Icc] using hb
              rw [hcnt b, if_neg hnot, List.count_eq_zero, List.mem_map]
              rintro ⟨x, hx, rfl⟩
              exact hb (hBij.mapsTo (harcs_mem x hx))
          unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF ⊢
          rw [hL'_len, h_sort_eq_of_perm harcs'_perm]
          exact hWF
        have h_ref_eq : ∀ p : ℕ, refPortIn L'.crossings p = refPortIn L.crossings p := by
          intro p
          unfold refPortIn
          dsimp only
          by_cases hdiv : p / 4 < n
          · have hdiv' : p / 4 < L'.crossings.length := by omega
            rw [dif_pos hdiv', dif_pos hdiv]
            have hpos_eq : crossingIsPos (L'.crossings[p / 4]'hdiv') =
                crossingIsPos (L.crossings[p / 4]'hdiv) := by
              simp [L', relabelCrossingArcs, crossingIsPos]
            rw [hpos_eq]
          · have hdiv' : ¬ (p / 4 < L'.crossings.length) := by omega
            rw [dif_neg hdiv', dif_neg hdiv]
        have h_sig_eq : ∀ p < 4 * n,
            sigmaArcFlat L'.crossings p = sigmaArcFlat L.crossings p := by
          intro p hp
          obtain ⟨hq_lt, hq_ne, hq_lbl, _⟩ := h_partner L.crossings hWF p hp
          set q := sigmaArcFlat L.crossings p
          have hp_len : p < arcs.length := by omega
          have hq_len : q < arcs.length := by omega
          have hp'_len : p < arcs'.length := by omega
          have hq'_len : q < arcs'.length := by omega
          have hq_lbl' : arcs'.getD q 0 = arcs'.getD p 0 := by
            rw [List.getD_eq_getElem _ 0 hq'_len, List.getD_eq_getElem _ 0 hp'_len]
            have h1 : arcs'[q]'hq'_len = π_arc (arcs[q]'hq_len) := by
              simp [harcs'_eq]
            have h2 : arcs'[p]'hp'_len = π_arc (arcs[p]'hp_len) := by
              simp [harcs'_eq]
            rw [h1, h2, ← List.getD_eq_getElem _ 0 hq_len, ← List.getD_eq_getElem _ 0 hp_len,
              hq_lbl]
          have hpart' := (h_partner L'.crossings hWF' p (by omega)).2.2.2 q (by omega) hq_ne
          exact (hpart'.mp hq_lbl').symm
        have hVal' : IsValidCheckerboardLink L' := by
          rcases hL with ⟨_, hcc_len, hfrc_len, hpsc_len, hfsc_len,
            hcb1, hcb2, hsc_arc, hsc_opp, hpsc_le, hfsc_le, hsurf_surj⟩
          refine ⟨Or.inr ⟨hWF', ?_⟩, ?_, hfrc_len, ?_, hfsc_len,
            ?_, ?_, ?_, ?_, hpsc_le, hfsc_le, hsurf_surj⟩
          · intro p hp
            have hp_n : p < 4 * n := by omega
            rw [h_sig_eq p hp_n, h_ref_eq, h_ref_eq, hRef p hp_n]
          · simpa [hL'_len] using hcc_len
          · simpa [hL'_len] using hpsc_len
          · intro r hr j hj
            exact hcb1 r (by omega) j hj
          · intro r hr j hj
            have hr_n : r < n := by omega
            rw [h_sig_eq (4 * r + j) (by omega)]
            exact hcb2 r hr_n j hj
          · intro p hp
            have hp_n : p < 4 * n := by omega
            rw [h_sig_eq p hp_n]
            exact hsc_arc p hp_n
          · intro r hr j hj
            exact hsc_opp r (by omega) j hj
        have h_fwd : CheckerboardMovie L L' 0 :=
          CheckerboardMovie.step L L' L' 0 0 hL hVal'
            (ElementaryMovieStep.arcRelabel L π_arc hBij)
            (CheckerboardMovie.refl L' hVal')
        let π_inv : ℕ → ℕ := fun y =>
          if hy : y ∈ Set.Icc 1 (2 * n) then Classical.choose (hBij.surjOn hy) else y
        have hπ_inv_spec : ∀ y ∈ Set.Icc 1 (2 * n),
            π_inv y ∈ Set.Icc 1 (2 * n) ∧ π_arc (π_inv y) = y := by
          intro y hy
          dsimp only [π_inv]
          rw [dif_pos hy]
          exact Classical.choose_spec (hBij.surjOn hy)
        have hπ_inv_left : ∀ x ∈ Set.Icc 1 (2 * n), π_inv (π_arc x) = x := by
          intro x hx
          have hπx : π_arc x ∈ Set.Icc 1 (2 * n) := hBij.mapsTo hx
          obtain ⟨hmem, heq⟩ := hπ_inv_spec (π_arc x) hπx
          exact hBij.injOn hmem hx heq
        have hBij_inv : Set.BijOn π_inv
            (Set.Icc 1 (2 * L'.crossings.length))
            (Set.Icc 1 (2 * L'.crossings.length)) := by
          rw [hL'_len]
          refine ⟨fun y hy => (hπ_inv_spec y hy).1, ?_, ?_⟩
          · intro y₁ hy₁ y₂ hy₂ heq
            rw [← (hπ_inv_spec y₁ hy₁).2, ← (hπ_inv_spec y₂ hy₂).2, heq]
          · intro x hx
            exact ⟨π_arc x, hBij.mapsTo hx, hπ_inv_left x hx⟩
        have h_cr_back : relabelCrossingArcs π_inv L'.crossings = L.crossings := by
          apply List.ext_getElem (by simp [L', relabelCrossingArcs])
          intro r hr1 hr2
          simp only [L', relabelCrossingArcs, List.getElem_map]
          set c := L.crossings[r]'hr2
          have hc_mem : c ∈ L.crossings := List.getElem_mem hr2
          have hc1 : c.1 ∈ Set.Icc 1 (2 * n) :=
            harcs_mem c.1 (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩)
          have hc2 : c.2.1 ∈ Set.Icc 1 (2 * n) :=
            harcs_mem c.2.1 (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩)
          have hc3 : c.2.2.1 ∈ Set.Icc 1 (2 * n) :=
            harcs_mem c.2.2.1 (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩)
          have hc4 : c.2.2.2.1 ∈ Set.Icc 1 (2 * n) :=
            harcs_mem c.2.2.2.1 (List.mem_flatMap.mpr ⟨c, hc_mem, by simp⟩)
          rw [hπ_inv_left c.1 hc1, hπ_inv_left c.2.1 hc2,
            hπ_inv_left c.2.2.1 hc3, hπ_inv_left c.2.2.2.1 hc4]
        have h_L_back : { L' with crossings := relabelCrossingArcs π_inv L'.crossings } = L := by
          cases L
          dsimp only [L'] at h_cr_back ⊢
          rw [h_cr_back]
        have hstep_rev := ElementaryMovieStep.arcRelabel L' π_inv hBij_inv
        rw [h_L_back] at hstep_rev
        have h_rev : CheckerboardMovie L' L 0 :=
          CheckerboardMovie.step L' L L 0 0 hVal' hL hstep_rev (CheckerboardMovie.refl L hL)
        exact ⟨hL, hVal', h_fwd, h_rev⟩

