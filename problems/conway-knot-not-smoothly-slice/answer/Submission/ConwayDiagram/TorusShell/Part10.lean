import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part09

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slit_annulus_is_comb_oriented_surf2 : ∀ (n k s_in s_out : ℕ) (tris : List (CombTri n))
      (cyc_in cyc_out : List (Fin n)) (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length)
      (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
      (plusVerts minusVerts : Fin (k + 1) → List (Fin n)),
      IsCombOrientedSurf2 n tris →
      3 ≤ cyc_in.length → 3 ≤ cyc_out.length →
      cyc_in.Nodup → cyc_out.Nodup →
      (combBdryEdges tris).Perm (cycEdgeList cyc_in ++ cycEdgeList cyc_out) →
      IsValidAnnulusSlitData n k s_in s_out tris cyc_in cyc_out hIn hOut
        alpha hk_len plusVerts minusVerts →
      IsCombOrientedSurf2 (n + (k + 1)) (slitTris tris alpha hk_len minusVerts) :=
by
  intro n k s_in s_out tris cyc_in cyc_out hIn hOut alpha hk_len plusVerts minusVerts
    hSurf h3In _h3Out hNodupIn _hNodupOut hPerm hData
  obtain ⟨hNe, hNodupTris, hNodupEdges, hDistinct, hFans, hConn⟩ := hSurf
  obtain ⟨hk1, hAlphaNodup, hs_in, hStartIn, _hs_out, _hStartOut,
      hAlphaInIff, _hAlphaOutIff, hSeamEdges, hChord, hSectors⟩ := hData

  let n_cut : ℕ := n + (k + 1)
  let π_cut : Fin n_cut → Fin n := slitPi alpha hk_len
  let tris_cut : List (CombTri n_cut) := slitTris tris alpha hk_len minusVerts
  let liftTri : CombTri n → CombTri n_cut := fun t =>
    (slitCorner alpha hk_len minusVerts t.1 (t.2.1, t.2.2),
     slitCorner alpha hk_len minusVerts t.2.1 (t.2.2, t.1),
     slitCorner alpha hk_len minusVerts t.2.2 (t.1, t.2.1))
  let projTri : CombTri n_cut → CombTri n := fun t' =>
    (π_cut t'.1, π_cut t'.2.1, π_cut t'.2.2)
  let cornerPred : Fin n → Fin n × Fin n → Fin (k + 1) → Bool := fun v arr i =>
    decide (alpha[i.val]'(by have := i.isLt; omega) = v ∧ arr ∈ combLinFanArrows (minusVerts i))

  
  have hPi_castAdd : ∀ v : Fin n, π_cut (Fin.castAdd (k + 1) v) = v := by
    intro v
    dsimp only [π_cut, slitPi]
    have hv : (Fin.castAdd (k + 1) v).val < n := by
      rw [Fin.val_castAdd]
      exact v.isLt
    simp only [hv, ↓reduceDIte]
    ext
    exact Fin.val_castAdd (k + 1) v

  have hPi_natAdd : ∀ i : Fin (k + 1),
      π_cut (Fin.natAdd n i) = alpha[i.val]'(by have := i.isLt; omega) := by
    intro i
    dsimp only [π_cut, slitPi]
    have hi : ¬ ((Fin.natAdd n i).val < n) := by
      rw [Fin.val_natAdd]
      omega
    simp only [hi, ↓reduceDIte]
    congr 1
    rw [Fin.val_natAdd]
    omega

  have hCorner_def : ∀ (v : Fin n) (arr : Fin n × Fin n),
      slitCorner alpha hk_len minusVerts v arr =
        match (List.finRange (k + 1)).find? (cornerPred v arr) with
        | some i => Fin.natAdd n i
        | none   => Fin.castAdd (k + 1) v := fun _ _ => rfl

  have hPi_corner : ∀ (v : Fin n) (arr : Fin n × Fin n),
      π_cut (slitCorner alpha hk_len minusVerts v arr) = v := by
    intro v arr
    rw [hCorner_def]
    cases ho : (List.finRange (k + 1)).find? (cornerPred v arr) with
    | none => exact hPi_castAdd v
    | some i =>
      have hpred := List.find?_some ho
      dsimp only [cornerPred] at hpred
      have hi := of_decide_eq_true hpred
      rw [hPi_natAdd i]
      exact hi.1

  have hCorner_not_mem : ∀ (w : Fin n), w ∉ alpha → ∀ (arr : Fin n × Fin n),
      slitCorner alpha hk_len minusVerts w arr = Fin.castAdd (k + 1) w := by
    intro w hw arr
    rw [hCorner_def]
    have hnone : (List.finRange (k + 1)).find? (cornerPred w arr) = none := by
      rw [List.find?_eq_none]
      intro i _ hi
      dsimp only [cornerPred] at hi
      have h_eq := (of_decide_eq_true hi).1
      exact hw (h_eq ▸ List.getElem_mem (by have := i.isLt; omega))
    rw [hnone]

  have hCorner_natAdd_iff : ∀ (v : Fin n) (arr : Fin n × Fin n) (j : Fin (k + 1)),
      slitCorner alpha hk_len minusVerts v arr = Fin.natAdd n j ↔
        (alpha[j.val]'(by have := j.isLt; omega) = v ∧ arr ∈ combLinFanArrows (minusVerts j)) := by
    intro v arr j
    rw [hCorner_def]
    constructor
    · intro hEq
      cases ho : (List.finRange (k + 1)).find? (cornerPred v arr) with
      | none =>
        rw [ho] at hEq
        have hval := congrArg Fin.val hEq
        rw [Fin.val_castAdd, Fin.val_natAdd] at hval
        have := v.isLt
        omega
      | some i =>
        rw [ho] at hEq
        have hij : i = j := Fin.natAdd_injective (k + 1) n hEq
        subst hij
        have hpred := List.find?_some ho
        dsimp only [cornerPred] at hpred
        exact of_decide_eq_true hpred
    · intro hConj
      have hpj : cornerPred v arr j = true := decide_eq_true hConj
      cases ho : (List.finRange (k + 1)).find? (cornerPred v arr) with
      | none =>
        exfalso
        exact List.find?_eq_none.mp ho j (List.mem_finRange j) hpj
      | some i =>
        have hpred := List.find?_some ho
        dsimp only [cornerPred] at hpred
        have hi := of_decide_eq_true hpred
        have h_alpha_eq : alpha[i.val]'(by have := i.isLt; omega) =
            alpha[j.val]'(by have := j.isLt; omega) := hi.1.trans hConj.1.symm
        have hij_val : i.val = j.val :=
          (hAlphaNodup.getElem_inj_iff).mp h_alpha_eq
        have hij : i = j := Fin.ext hij_val
        rw [hij]

  have hCorner_castAdd_alpha_iff : ∀ (j : Fin (k + 1)) (arr : Fin n × Fin n),
      let v_j := alpha[j.val]'(by have := j.isLt; omega)
      slitCorner alpha hk_len minusVerts v_j arr = Fin.castAdd (k + 1) v_j ↔
        arr ∉ combLinFanArrows (minusVerts j) := by
    intro j arr v_j
    constructor
    · intro hEq hMem
      have hNat : slitCorner alpha hk_len minusVerts v_j arr = Fin.natAdd n j :=
        (hCorner_natAdd_iff v_j arr j).mpr ⟨rfl, hMem⟩
      have hval := congrArg Fin.val (hEq.symm.trans hNat)
      rw [Fin.val_castAdd, Fin.val_natAdd] at hval
      have := v_j.isLt
      omega
    · intro hNotMem
      rw [hCorner_def]
      have hnone : (List.finRange (k + 1)).find? (cornerPred v_j arr) = none := by
        rw [List.find?_eq_none]
        intro i _ hi
        dsimp only [cornerPred] at hi
        have h_i := of_decide_eq_true hi
        have hij_val : i.val = j.val := (hAlphaNodup.getElem_inj_iff).mp h_i.1
        have hij : i = j := Fin.ext hij_val
        subst hij
        exact hNotMem h_i.2
      rw [hnone]

  
  have hProjLift : ∀ t : CombTri n, projTri (liftTri t) = t := by
    intro t
    rcases t with ⟨a, b, c⟩
    dsimp only [projTri, liftTri]
    rw [hPi_corner, hPi_corner, hPi_corner]

  have hMapTris : tris_cut.map projTri = tris := by
    change (tris.map liftTri).map projTri = tris
    rw [List.map_map]
    have hcomp : projTri ∘ liftTri = id := funext hProjLift
    rw [hcomp, List.map_id]

  have hMapEdges : (combDirEdges tris_cut).map (Prod.map π_cut π_cut) = combDirEdges tris := by
    change (combDirEdges (tris.map liftTri)).map (Prod.map π_cut π_cut) = combDirEdges tris
    unfold combDirEdges
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext t
    dsimp only [liftTri]
    simp only [List.map_cons, List.map_nil]
    dsimp only [Prod.map]
    simp only [hPi_corner]

  have hCutNe : tris_cut ≠ [] := by
    intro hNil
    rw [hNil, List.map_nil] at hMapTris
    exact hNe hMapTris.symm

  have hCutNodupTris : tris_cut.Nodup :=
    List.Nodup.of_map projTri (hMapTris.symm ▸ hNodupTris)

  have hCutNodupEdges : (combDirEdges tris_cut).Nodup :=
    List.Nodup.of_map (Prod.map π_cut π_cut) (hMapEdges.symm ▸ hNodupEdges)

  have hCutDistinct : ∀ t' ∈ tris_cut, t'.1 ≠ t'.2.1 ∧ t'.2.1 ≠ t'.2.2 ∧ t'.2.2 ≠ t'.1 := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have := congrArg π_cut hEq
      dsimp only [liftTri] at this
      rw [hPi_corner, hPi_corner] at this
      exact h12 this
    · intro hEq
      have := congrArg π_cut hEq
      dsimp only [liftTri] at this
      rw [hPi_corner, hPi_corner] at this
      exact h23 this
    · intro hEq
      have := congrArg π_cut hEq
      dsimp only [liftTri] at this
      rw [hPi_corner, hPi_corner] at this
      exact h31 this

  
  let linkAtCorner (x' : Fin n_cut) (arr : Fin n × Fin n) : Option (Fin n_cut × Fin n_cut) :=
    let v := π_cut x'
    if x' = slitCorner alpha hk_len minusVerts v arr then
      some (slitCorner alpha hk_len minusVerts arr.1 (arr.2, v),
            slitCorner alpha hk_len minusVerts arr.2 (v, arr.1))
    else none

  have hLinkEq : ∀ x' : Fin n_cut,
      combLinkArrows tris_cut x' =
        (combLinkArrows tris (π_cut x')).filterMap (linkAtCorner x') := by
    intro x'
    let v := π_cut x'
    change (tris.map liftTri).filterMap _ =
      (tris.filterMap _).filterMap (linkAtCorner x')
    rw [List.filterMap_map, List.filterMap_filterMap]
    refine List.filterMap_congr ?_
    intro t ht
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    rcases t with ⟨a, b, c⟩
    dsimp only [Function.comp_apply, liftTri, linkAtCorner]
    change (if x' = slitCorner alpha hk_len minusVerts a (b, c) then
              some (slitCorner alpha hk_len minusVerts b (c, a),
                    slitCorner alpha hk_len minusVerts c (a, b))
            else if x' = slitCorner alpha hk_len minusVerts b (c, a) then
              some (slitCorner alpha hk_len minusVerts c (a, b),
                    slitCorner alpha hk_len minusVerts a (b, c))
            else if x' = slitCorner alpha hk_len minusVerts c (a, b) then
              some (slitCorner alpha hk_len minusVerts a (b, c),
                    slitCorner alpha hk_len minusVerts b (c, a))
            else none) =
      Option.bind
        (if v = a then some (b, c)
         else if v = b then some (c, a)
         else if v = c then some (a, b)
         else none)
        (fun arr =>
          if x' = slitCorner alpha hk_len minusVerts v arr then
            some (slitCorner alpha hk_len minusVerts arr.1 (arr.2, v),
                  slitCorner alpha hk_len minusVerts arr.2 (v, arr.1))
          else none)
    have hnot_a : v ≠ a → x' ≠ slitCorner alpha hk_len minusVerts a (b, c) := by
      intro hne hEq
      apply hne
      calc v = π_cut x' := rfl
        _ = π_cut (slitCorner alpha hk_len minusVerts a (b, c)) := by rw [hEq]
        _ = a := hPi_corner a (b, c)
    have hnot_b : v ≠ b → x' ≠ slitCorner alpha hk_len minusVerts b (c, a) := by
      intro hne hEq
      apply hne
      calc v = π_cut x' := rfl
        _ = π_cut (slitCorner alpha hk_len minusVerts b (c, a)) := by rw [hEq]
        _ = b := hPi_corner b (c, a)
    have hnot_c : v ≠ c → x' ≠ slitCorner alpha hk_len minusVerts c (a, b) := by
      intro hne hEq
      apply hne
      calc v = π_cut x' := rfl
        _ = π_cut (slitCorner alpha hk_len minusVerts c (a, b)) := by rw [hEq]
        _ = c := hPi_corner c (a, b)
    by_cases hva : v = a
    · have hvb : v ≠ b := by rw [hva]; exact h12
      have hvc : v ≠ c := by rw [hva]; exact h31.symm
      have hxb : x' ≠ slitCorner alpha hk_len minusVerts b (c, a) := hnot_b hvb
      have hxc : x' ≠ slitCorner alpha hk_len minusVerts c (a, b) := hnot_c hvc
      simp only [hva, ↓reduceIte, Option.bind]
      by_cases hx : x' = slitCorner alpha hk_len minusVerts a (b, c)
      · simp only [hx, ↓reduceIte]
      · simp only [hx, hxb, hxc, ↓reduceIte]
    · have hxa : x' ≠ slitCorner alpha hk_len minusVerts a (b, c) := hnot_a hva
      simp only [hxa, hva, ↓reduceIte]
      by_cases hvb : v = b
      · have hvc : v ≠ c := by rw [hvb]; exact h23
        have hxc : x' ≠ slitCorner alpha hk_len minusVerts c (a, b) := hnot_c hvc
        simp only [hvb, ↓reduceIte, Option.bind]
        by_cases hx : x' = slitCorner alpha hk_len minusVerts b (c, a)
        · simp only [hx, ↓reduceIte]
        · simp only [hx, hxc, ↓reduceIte]
      · have hxb : x' ≠ slitCorner alpha hk_len minusVerts b (c, a) := hnot_b hvb
        simp only [hxb, hvb, ↓reduceIte]
        by_cases hvc : v = c
        · simp only [hvc, ↓reduceIte, Option.bind]
        · have hxc : x' ≠ slitCorner alpha hk_len minusVerts c (a, b) := hnot_c hvc
          simp only [hxc, hvc, ↓reduceIte, Option.bind]

  have hArrowRot : ∀ {v p q : Fin n}, (p, q) ∈ combLinkArrows tris v →
      (∃ t ∈ tris, v ∈ combTriFinset t ∧ p ∈ combTriFinset t ∧ q ∈ combTriFinset t) ∧
      v ≠ p ∧ p ≠ q ∧ q ≠ v ∧
      (q, v) ∈ combLinkArrows tris p ∧ (v, p) ∈ combLinkArrows tris q := by
    intro v p q hmem
    unfold combLinkArrows at hmem ⊢
    rcases List.mem_filterMap.mp hmem with ⟨t, ht, hopt⟩
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    rcases t with ⟨a, b, c⟩
    dsimp only at h12 h23 h31 hopt
    by_cases hva : v = a
    · simp only [hva, ↓reduceIte] at hopt
      injection hopt with hpq
      injection hpq with hbp hcq
      subst v; subst p; subst q
      refine ⟨⟨(a, b, c), ht, by simp [combTriFinset], by simp [combTriFinset], by simp [combTriFinset]⟩,
        h12, h23, h31, ?_, ?_⟩
      · exact List.mem_filterMap.mpr ⟨(a, b, c), ht, by simp [h12.symm]⟩
      · exact List.mem_filterMap.mpr ⟨(a, b, c), ht, by simp [h31, h23.symm]⟩
    · simp only [hva, ↓reduceIte] at hopt
      by_cases hvb : v = b
      · simp only [hvb, ↓reduceIte] at hopt
        injection hopt with hpq
        injection hpq with hcp haq
        subst v; subst p; subst q
        refine ⟨⟨(a, b, c), ht, by simp [combTriFinset], by simp [combTriFinset], by simp [combTriFinset]⟩,
          h23, h31, h12, ?_, ?_⟩
        · exact List.mem_filterMap.mpr ⟨(a, b, c), ht, by simp [h31, h23.symm]⟩
        · exact List.mem_filterMap.mpr ⟨(a, b, c), ht, by simp⟩
      · simp only [hvb, ↓reduceIte] at hopt
        by_cases hvc : v = c
        · simp only [hvc, ↓reduceIte] at hopt
          injection hopt with hpq
          injection hpq with hap hbq
          subst v; subst p; subst q
          refine ⟨⟨(a, b, c), ht, by simp [combTriFinset], by simp [combTriFinset], by simp [combTriFinset]⟩,
            h31, h12, h23, ?_, ?_⟩
          · exact List.mem_filterMap.mpr ⟨(a, b, c), ht, by simp⟩
          · exact List.mem_filterMap.mpr ⟨(a, b, c), ht, by simp [h12.symm]⟩
        · simp only [hvc, ↓reduceIte] at hopt
          cases hopt

  have hArrowsNodup : ∀ v : Fin n, (combLinkArrows tris v).Nodup := by
    intro v
    obtain ⟨us, hus_nodup, _, hCases⟩ := (hFans v).2
    rcases hCases with ⟨_, hP⟩ | ⟨_, hP⟩
    · refine (hP.nodup_iff).mpr ?_
      refine List.Nodup.map ?_ (List.nodup_finRange us.length)
      intro i j hij
      have hfst := congrArg Prod.fst hij
      dsimp only at hfst
      exact Fin.ext ((hus_nodup.getElem_inj_iff).mp hfst)
    · refine (hP.nodup_iff).mpr ?_
      refine List.Nodup.map ?_ (List.nodup_finRange (us.length - 1))
      intro i j hij
      have hfst := congrArg Prod.fst hij
      dsimp only at hfst
      exact Fin.ext ((hus_nodup.getElem_inj_iff).mp hfst)

  have hMemLinFan : ∀ {α : Type} {L : List α} {a b : α},
      (a, b) ∈ combLinFanArrows L ↔
        ∃ (r : ℕ) (hr : r + 1 < L.length),
          a = L[r]'(Nat.lt_of_succ_lt hr) ∧ b = L[r + 1]'hr := by
    intro α L a b
    unfold combLinFanArrows
    rw [List.mem_map]
    constructor
    · rintro ⟨idx, _, hEq⟩
      injection hEq with ha hb
      exact ⟨idx.val, Nat.add_lt_of_lt_sub idx.isLt, ha.symm, hb.symm⟩
    · rintro ⟨r, hr, rfl, rfl⟩
      have hr_sub : r < L.length - 1 := by omega
      exact ⟨⟨r, hr_sub⟩, List.mem_finRange _, rfl⟩

  have hLinFanEndsMem : ∀ {α : Type} {L : List α} {arr : α × α},
      arr ∈ combLinFanArrows L → arr.1 ∈ L ∧ arr.2 ∈ L := by
    intro α L ⟨a, b⟩ hmem
    rcases hMemLinFan.mp hmem with ⟨r, hr, ha, hb⟩
    exact ⟨ha ▸ List.getElem_mem _, hb ▸ List.getElem_mem _⟩

  have hNotMemLinFanHead : ∀ {L : List (Fin n)} (hNod : L.Nodup) (hPos : 0 < L.length)
      {a b : Fin n}, b = L[0]'hPos → (a, b) ∉ combLinFanArrows L := by
    intro L hNod hPos a b hb hmem
    rcases hMemLinFan.mp hmem with ⟨r, hr, _, hbr⟩
    have hEq : L[r + 1]'hr = L[0]'hPos := hbr.symm.trans hb
    have hIdx := (hNod.getElem_inj_iff).mp hEq
    omega

  have hNotMemLinFanLast : ∀ {L : List (Fin n)} (hNod : L.Nodup) (hPos : 0 < L.length)
      {a b : Fin n}, a = L[L.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one) →
        (a, b) ∉ combLinFanArrows L := by
    intro L hNod hPos a b ha hmem
    rcases hMemLinFan.mp hmem with ⟨r, hr, har, _⟩
    have hEq : L[r]'(Nat.lt_of_succ_lt hr) =
        L[L.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one) := har.symm.trans ha
    have hIdx := (hNod.getElem_inj_iff).mp hEq
    omega

  have hFilterMapEqMap : ∀ {α β : Type} (L : List α) (g : α → Option β) (f : α → β),
      (∀ x ∈ L, g x = some (f x)) → L.filterMap g = L.map f := by
    intro α β L g f hgf
    induction L with
    | nil => rfl
    | cons x tl ih =>
      have hx := hgf x List.mem_cons_self
      have htl := ih (fun y hy => hgf y (List.mem_cons_of_mem x hy))
      simp only [List.filterMap_cons, hx, htl, List.map_cons]

  have hMapCycEdge : ∀ {α β : Type} (f : α → β) (L : List α),
      (cycEdgeList L).map (Prod.map f f) = cycEdgeList (L.map f) := by
    intro α β f L
    refine List.ext_getElem ?_ ?_
    · simp [cycEdgeList]
    · intro r h₁ h₂
      simp [cycEdgeList]

  have hMapLinFan : ∀ {α β : Type} (f : α → β) (L : List α),
      (combLinFanArrows L).map (Prod.map f f) = combLinFanArrows (L.map f) := by
    intro α β f L
    refine List.ext_getElem ?_ ?_
    · simp [combLinFanArrows]
    · intro r h₁ h₂
      simp [combLinFanArrows]

  have hTriMemOfArrowsPos : ∀ x' : Fin n_cut,
      0 < (combLinkArrows tris_cut x').length →
      ∃ t' ∈ tris_cut, x' ∈ combTriFinset t' := by
    intro x' hpos
    have hne : combLinkArrows tris_cut x' ≠ [] := by
      intro hnil
      rw [hnil] at hpos
      exact Nat.lt_irrefl 0 hpos
    obtain ⟨arr', harr'⟩ := List.exists_mem_of_ne_nil _ hne
    unfold combLinkArrows at harr'
    rcases List.mem_filterMap.mp harr' with ⟨t', ht', hopt⟩
    refine ⟨t', ht', ?_⟩
    by_cases h1 : x' = t'.1
    · simp [combTriFinset, h1]
    · simp only [h1, ↓reduceIte] at hopt
      by_cases h2 : x' = t'.2.1
      · simp [combTriFinset, h2]
      · simp only [h2, ↓reduceIte] at hopt
        by_cases h3 : x' = t'.2.2
        · simp [combTriFinset, h3]
        · simp only [h3, ↓reduceIte] at hopt
          cases hopt

  
  let liftUnsplitNb (u w : Fin n) : Fin n_cut :=
    match (List.finRange (k + 1)).find? (fun j =>
      decide (alpha[j.val]'(by have := j.isLt; omega) = w ∧ u ∈ minusVerts j)) with
    | some j => Fin.natAdd n j
    | none   => Fin.castAdd (k + 1) w

  have hPi_liftUnsplit : ∀ u w : Fin n, π_cut (liftUnsplitNb u w) = w := by
    intro u w
    dsimp only [liftUnsplitNb]
    cases ho : (List.finRange (k + 1)).find? (fun j =>
        decide (alpha[j.val]'(by have := j.isLt; omega) = w ∧ u ∈ minusVerts j)) with
    | none => exact hPi_castAdd w
    | some j =>
      have hpred := List.find?_some ho
      have hj := of_decide_eq_true hpred
      rw [hPi_natAdd j]
      exact hj.1

  have hUniqueSector : ∀ {u w : Fin n} (hu : u ∉ alpha) {arr_w : Fin n × Fin n},
      arr_w ∈ combLinkArrows tris w →
      (arr_w.1 = u ∨ arr_w.2 = u) →
      slitCorner alpha hk_len minusVerts w arr_w = liftUnsplitNb u w := by
    intro u w hu arr_w harr_w hu_end
    rw [hCorner_def]
    dsimp only [liftUnsplitNb]
    have hPredEq : cornerPred w arr_w =
        (fun j : Fin (k + 1) =>
          decide (alpha[j.val]'(by have := j.isLt; omega) = w ∧ u ∈ minusVerts j)) := by
      funext j
      dsimp only [cornerPred]
      refine decide_eq_decide.mpr ?_
      constructor
      · rintro ⟨hjw, hmem_mv⟩
        refine ⟨hjw, ?_⟩
        obtain ⟨hm1, hm2⟩ := hLinFanEndsMem hmem_mv
        rcases hu_end with rfl | rfl
        · exact hm1
        · exact hm2
      · rintro ⟨hjw, hu_mv⟩
        refine ⟨hjw, ?_⟩
        obtain ⟨_, _, _, _, _, _, hPerm_j, hDisj_j, _, _, _⟩ := hSectors j
        have harr_j : arr_w ∈ combLinkArrows tris (alpha[j.val]'(by have := j.isLt; omega)) := by
          rwa [hjw]
        have h_in_app := (hPerm_j.mem_iff).mp harr_j
        rcases List.mem_append.mp h_in_app with h_pv | h_mv
        · exfalso
          obtain ⟨hp1, hp2⟩ := hLinFanEndsMem h_pv
          have hu_pv : u ∈ plusVerts j := by
            rcases hu_end with rfl | rfl
            · exact hp1
            · exact hp2
          exact hDisj_j u hu ⟨hu_pv, hu_mv⟩
        · exact h_mv
    rw [hPredEq]

  have hUnsplitValid : ∀ (u : Fin n), u ∉ alpha →
      let u_cut := Fin.castAdd (k + 1) u
      (∃ t' ∈ tris_cut, u_cut ∈ combTriFinset t') ∧
      IsValidCombFan (combLinkArrows tris_cut u_cut) u_cut := by
    intro u hu u_cut
    have hPi_u : π_cut u_cut = u := hPi_castAdd u
    have hLinkOnU : ∀ arr ∈ combLinkArrows tris u,
        linkAtCorner u_cut arr =
          some (Prod.map (liftUnsplitNb u) (liftUnsplitNb u) arr) := by
      rintro ⟨p, q⟩ hpq
      obtain ⟨_, _, _, _, hqu, hup⟩ := hArrowRot hpq
      dsimp only [linkAtCorner, Prod.map]
      rw [hPi_u]
      have hself : u_cut = slitCorner alpha hk_len minusVerts u (p, q) :=
        (hCorner_not_mem u hu (p, q)).symm
      simp only [hself, ↓reduceIte]
      rw [hUniqueSector hu hqu (Or.inr rfl),
          hUniqueSector hu hup (Or.inl rfl)]
    obtain ⟨us, hus_nodup, hu_not_us, hFanCases⟩ := (hFans u).2
    let us' : List (Fin n_cut) := us.map (liftUnsplitNb u)
    have hMapUs : us'.map π_cut = us := by
      dsimp only [us']
      rw [List.map_map]
      have hcomp : π_cut ∘ liftUnsplitNb u = id := funext (hPi_liftUnsplit u)
      rw [hcomp, List.map_id]
    have hus'_nodup : us'.Nodup :=
      List.Nodup.of_map π_cut (hMapUs.symm ▸ hus_nodup)
    have hu_not_us' : u_cut ∉ us' := by
      intro hmem
      have : π_cut u_cut ∈ us'.map π_cut := List.mem_map_of_mem hmem
      rw [hPi_u, hMapUs] at this
      exact hu_not_us this
    have hus'_len : us'.length = us.length := List.length_map _
    rcases hFanCases with ⟨h3, hPermOrig⟩ | ⟨h2, hPermOrig⟩
    · have hPermCut : (combLinkArrows tris_cut u_cut).Perm (cycEdgeList us') := by
        rw [hLinkEq u_cut, hPi_u]
        have h1 := hPermOrig.filterMap (linkAtCorner u_cut)
        have hEqRhs : (cycEdgeList us).filterMap (linkAtCorner u_cut) = cycEdgeList us' := by
          rw [hFilterMapEqMap (cycEdgeList us) (linkAtCorner u_cut)
            (Prod.map (liftUnsplitNb u) (liftUnsplitNb u))
            (fun arr harr => hLinkOnU arr ((hPermOrig.mem_iff).mpr harr))]
          exact hMapCycEdge (liftUnsplitNb u) us
        change ((combLinkArrows tris u).filterMap (linkAtCorner u_cut)).Perm (cycEdgeList us')
        exact hEqRhs ▸ h1
      have hLenPos : 0 < (combLinkArrows tris_cut u_cut).length := by
        rw [hPermCut.length_eq]
        simp only [cycEdgeList, List.length_map, List.length_finRange, hus'_len]
        omega
      exact ⟨hTriMemOfArrowsPos u_cut hLenPos,
        ⟨us', hus'_nodup, hu_not_us', Or.inl ⟨by omega, hPermCut⟩⟩⟩
    · have hPermCut : (combLinkArrows tris_cut u_cut).Perm (combLinFanArrows us') := by
        rw [hLinkEq u_cut, hPi_u]
        have h1 := hPermOrig.filterMap (linkAtCorner u_cut)
        have hEqRhs : (combLinFanArrows us).filterMap (linkAtCorner u_cut) =
            combLinFanArrows us' := by
          rw [hFilterMapEqMap (combLinFanArrows us) (linkAtCorner u_cut)
            (Prod.map (liftUnsplitNb u) (liftUnsplitNb u))
            (fun arr harr => hLinkOnU arr ((hPermOrig.mem_iff).mpr harr))]
          exact hMapLinFan (liftUnsplitNb u) us
        change ((combLinkArrows tris u).filterMap (linkAtCorner u_cut)).Perm (combLinFanArrows us')
        exact hEqRhs ▸ h1
      have hLenPos : 0 < (combLinkArrows tris_cut u_cut).length := by
        rw [hPermCut.length_eq]
        simp only [combLinFanArrows, List.length_map, List.length_finRange, hus'_len]
        omega
      exact ⟨hTriMemOfArrowsPos u_cut hLenPos,
        ⟨us', hus'_nodup, hu_not_us', Or.inr ⟨by omega, hPermCut⟩⟩⟩

  
  have hEnd_lt_k : ∀ (j : Fin (k + 1)) (hj : j.val < k),
      let pv := plusVerts j
      let mv := minusVerts j
      ∀ (hp : 0 < pv.length) (hm : 0 < mv.length),
        pv[0]'hp = alpha[j.val + 1]'(by omega) ∧
        mv[mv.length - 1]'(Nat.sub_lt hm Nat.zero_lt_one) = alpha[j.val + 1]'(by omega) := by
    intro j hj pv mv hp hm
    obtain ⟨_, _, _, _, _, _, _, _, h0_cl, hmid_cl, _⟩ := hSectors j
    by_cases hj0 : j.val = 0
    · obtain ⟨hp0, _, _, hmL⟩ := h0_cl hj0 hk1 hp hm
      have hidx : alpha[1]'(by omega) = alpha[j.val + 1]'(by omega) := by
        congr 1; omega
      exact ⟨hp0.trans hidx, hmL.trans hidx⟩
    · obtain ⟨hp0, _, _, hmL⟩ := hmid_cl ⟨by omega, hj⟩ hp hm
      exact ⟨hp0, hmL⟩

  have hEnd_pos : ∀ (j : Fin (k + 1)) (hj : 0 < j.val),
      let pv := plusVerts j
      let mv := minusVerts j
      ∀ (hp : 0 < pv.length) (hm : 0 < mv.length),
        pv[pv.length - 1]'(Nat.sub_lt hp Nat.zero_lt_one) = alpha[j.val - 1]'(by omega) ∧
        mv[0]'hm = alpha[j.val - 1]'(by omega) := by
    intro j hj pv mv hp hm
    obtain ⟨_, _, _, _, _, _, _, _, _, hmid_cl, hk_cl⟩ := hSectors j
    have hj_bound := j.isLt
    by_cases hjk : j.val = k
    · obtain ⟨_, hpL, hm0, _⟩ := hk_cl hjk hp hm
      have hidx : alpha[k - 1]'(by omega) = alpha[j.val - 1]'(by omega) := by
        congr 1; omega
      exact ⟨hpL.trans hidx, hm0.trans hidx⟩
    · obtain ⟨_, hpL, hm0, _⟩ := hmid_cl ⟨hj, by omega⟩ hp hm
      exact ⟨hpL, hm0⟩

  have hSeamNbAdj : ∀ (i j : Fin (k + 1)) {p q w : Fin n},
      (p, q) ∈ combLinkArrows tris (alpha[i.val]'(by have := i.isLt; omega)) →
      (w = p ∨ w = q) →
      w = alpha[j.val]'(by have := j.isLt; omega) →
      j.val + 1 = i.val ∨ i.val + 1 = j.val := by
    intro i j p q w hpq hw h_wj
    obtain ⟨⟨t, ht, hv_t, hp_t, hq_t⟩, hvp, _, hqv, _, _⟩ := hArrowRot hpq
    have hw_t : w ∈ combTriFinset t := by
      rcases hw with rfl | rfl
      · exact hp_t
      · exact hq_t
    have hw_ne : w ≠ alpha[i.val]'(by have := i.isLt; omega) := by
      rcases hw with rfl | rfl
      · exact hvp.symm
      · exact hqv
    have hij_ne : j.val ≠ i.val := by
      intro hEq
      apply hw_ne
      rw [h_wj]
      congr 1
    have hnot1 : ¬ (i.val + 2 ≤ j.val) := by
      intro hle
      exact hChord i j hle t ht ⟨hv_t, h_wj ▸ hw_t⟩
    have hnot2 : ¬ (j.val + 2 ≤ i.val) := by
      intro hle
      exact hChord j i hle t ht ⟨h_wj ▸ hw_t, hv_t⟩
    omega

  let liftMinusNb (w : Fin n) : Fin n_cut :=
    match (List.finRange (k + 1)).find? (fun j =>
      decide (alpha[j.val]'(by have := j.isLt; omega) = w)) with
    | some j => Fin.natAdd n j
    | none   => Fin.castAdd (k + 1) w

  have hPi_liftMinus : ∀ w : Fin n, π_cut (liftMinusNb w) = w := by
    intro w
    dsimp only [liftMinusNb]
    cases ho : (List.finRange (k + 1)).find? (fun j =>
        decide (alpha[j.val]'(by have := j.isLt; omega) = w)) with
    | none => exact hPi_castAdd w
    | some j =>
      have hpred := List.find?_some ho
      have hj := of_decide_eq_true hpred
      rw [hPi_natAdd j]
      exact hj

  have hLiftMinusNotMem : ∀ w : Fin n, w ∉ alpha → liftMinusNb w = Fin.castAdd (k + 1) w := by
    intro w hw
    dsimp only [liftMinusNb]
    have hnone : (List.finRange (k + 1)).find? (fun j =>
        decide (alpha[j.val]'(by have := j.isLt; omega) = w)) = none := by
      rw [List.find?_eq_none]
      intro j _ hj
      have hj_eq := of_decide_eq_true hj
      exact hw (hj_eq ▸ List.getElem_mem (by have := j.isLt; omega))
    rw [hnone]

  have hLiftMinusAlpha : ∀ j : Fin (k + 1),
      liftMinusNb (alpha[j.val]'(by have := j.isLt; omega)) = Fin.natAdd n j := by
    intro j
    dsimp only [liftMinusNb]
    cases ho : (List.finRange (k + 1)).find? (fun m =>
        decide (alpha[m.val]'(by have := m.isLt; omega) =
          alpha[j.val]'(by have := j.isLt; omega))) with
    | none =>
      exfalso
      exact List.find?_eq_none.mp ho j (List.mem_finRange j) (decide_eq_true rfl)
    | some m =>
      have hpred := List.find?_some ho
      have hm_eq := of_decide_eq_true hpred
      have hmj : m = j := Fin.ext ((hAlphaNodup.getElem_inj_iff).mp hm_eq)
      rw [hmj]

  have hSeamBanksValid : ∀ i : Fin (k + 1),
      let v_plus := Fin.castAdd (k + 1) (alpha[i.val]'(by have := i.isLt; omega))
      let v_minus := Fin.natAdd n i
      ((∃ t' ∈ tris_cut, v_plus ∈ combTriFinset t') ∧
       IsValidCombFan (combLinkArrows tris_cut v_plus) v_plus) ∧
      ((∃ t' ∈ tris_cut, v_minus ∈ combTriFinset t') ∧
       IsValidCombFan (combLinkArrows tris_cut v_minus) v_minus) := by
    intro i v_plus v_minus
    let v_i : Fin n := alpha[i.val]'(by have := i.isLt; omega)
    let pv_i := plusVerts i
    let mv_i := minusVerts i
    obtain ⟨hpv2, hpv_nodup, hvi_not_pv, hmv2, hmv_nodup, hvi_not_mv,
        hPerm_i, _, _, _, _⟩ := hSectors i
    have hpv_pos : 0 < pv_i.length := by dsimp only [pv_i]; omega
    have hmv_pos : 0 < mv_i.length := by dsimp only [mv_i]; omega
    have hAppNodup : (combLinFanArrows pv_i ++ combLinFanArrows mv_i).Nodup :=
      (hPerm_i.nodup_iff).mp (hArrowsNodup v_i)
    have hDisjArrows : ∀ arr ∈ combLinFanArrows pv_i, arr ∉ combLinFanArrows mv_i := by
      intro arr harr hmem_mv
      exact (List.nodup_append.mp hAppNodup).2.2 arr harr arr hmem_mv rfl

    refine ⟨?_, ?_⟩
    · 
      have hPi_vp : π_cut v_plus = v_i := hPi_castAdd v_i
      have hNilMv : (combLinFanArrows mv_i).filterMap (linkAtCorner v_plus) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro arr harr
        dsimp only [linkAtCorner]
        rw [hPi_vp]
        have hne : v_plus ≠ slitCorner alpha hk_len minusVerts v_i arr := by
          intro hEq
          exact (hCorner_castAdd_alpha_iff i arr).mp hEq.symm harr
        simp only [hne, ↓reduceIte]
      have hMapPv : (combLinFanArrows pv_i).filterMap (linkAtCorner v_plus) =
          (combLinFanArrows pv_i).map (Prod.map (Fin.castAdd (k + 1)) (Fin.castAdd (k + 1))) := by
        refine hFilterMapEqMap _ _ _ ?_
        rintro ⟨p, q⟩ hpq
        have hpq_arrows : (p, q) ∈ combLinkArrows tris v_i :=
          (hPerm_i.mem_iff).mpr (List.mem_append_left _ hpq)
        rcases hMemLinFan.mp hpq with ⟨r, hr, hp_eq, hq_eq⟩
        have h_not_mv : (p, q) ∉ combLinFanArrows mv_i := hDisjArrows (p, q) hpq
        have hself : v_plus = slitCorner alpha hk_len minusVerts v_i (p, q) :=
          ((hCorner_castAdd_alpha_iff i (p, q)).mpr h_not_mv).symm
        dsimp only [linkAtCorner, Prod.map]
        rw [hPi_vp]
        simp only [hself, ↓reduceIte]
        congr 1
        refine Prod.ext ?_ ?_
        · by_cases hp_al : p ∈ alpha
          · rcases List.mem_iff_getElem.mp hp_al with ⟨jr, hjr, hp_j⟩
            let j : Fin (k + 1) := ⟨jr, hk_len ▸ hjr⟩
            have hp_j' : p = alpha[j.val]'(by have := j.isLt; omega) := hp_j.symm
            rcases hSeamNbAdj i j hpq_arrows (Or.inl rfl) hp_j' with hprev | hnext
            · exfalso
              have hi_pos : 0 < i.val := by omega
              have hlast := (hEnd_pos i hi_pos hpv_pos hmv_pos).1
              have hEqElem : pv_i[r]'(Nat.lt_of_succ_lt hr) =
                  pv_i[pv_i.length - 1]'(Nat.sub_lt hpv_pos Nat.zero_lt_one) := by
                rw [← hp_eq, hp_j', hlast]
                congr 1; omega
              have := (hpv_nodup.getElem_inj_iff).mp hEqElem
              omega
            · obtain ⟨hpvj2, _, _, hmvj2, hmvj_nod, _, _, _, _, _, _⟩ := hSectors j
              have hpvj_pos : 0 < (plusVerts j).length := by omega
              have hmvj_pos : 0 < (minusVerts j).length := by omega
              have hhead := (hEnd_pos j (by omega) hpvj_pos hmvj_pos).2
              have hv_eq_head : v_i = (minusVerts j)[0]'hmvj_pos := by
                rw [hhead]; dsimp only [v_i]; congr 1; omega
              have hnot_mvj : (q, v_i) ∉ combLinFanArrows (minusVerts j) :=
                hNotMemLinFanHead hmvj_nod hmvj_pos hv_eq_head
              rw [hp_j']
              exact (hCorner_castAdd_alpha_iff j (q, v_i)).mpr hnot_mvj
          · exact hCorner_not_mem p hp_al (q, v_i)
        · by_cases hq_al : q ∈ alpha
          · rcases List.mem_iff_getElem.mp hq_al with ⟨jr, hjr, hq_j⟩
            let j : Fin (k + 1) := ⟨jr, hk_len ▸ hjr⟩
            have hq_j' : q = alpha[j.val]'(by have := j.isLt; omega) := hq_j.symm
            rcases hSeamNbAdj i j hpq_arrows (Or.inr rfl) hq_j' with hprev | hnext
            · obtain ⟨hpvj2, _, _, hmvj2, hmvj_nod, _, _, _, _, _, _⟩ := hSectors j
              have hpvj_pos : 0 < (plusVerts j).length := by omega
              have hmvj_pos : 0 < (minusVerts j).length := by omega
              have hj_lt : j.val < k := by have := i.isLt; omega
              have hlast := (hEnd_lt_k j hj_lt hpvj_pos hmvj_pos).2
              have hv_eq_last : v_i =
                  (minusVerts j)[(minusVerts j).length - 1]'(Nat.sub_lt hmvj_pos Nat.zero_lt_one) := by
                rw [hlast]; dsimp only [v_i]; congr 1; omega
              have hnot_mvj : (v_i, p) ∉ combLinFanArrows (minusVerts j) :=
                hNotMemLinFanLast hmvj_nod hmvj_pos hv_eq_last
              rw [hq_j']
              exact (hCorner_castAdd_alpha_iff j (v_i, p)).mpr hnot_mvj
            · exfalso
              have hi_lt : i.val < k := by have := j.isLt; omega
              have hhead := (hEnd_lt_k i hi_lt hpv_pos hmv_pos).1
              have hEqElem : pv_i[r + 1]'hr = pv_i[0]'hpv_pos := by
                rw [← hq_eq, hq_j', hhead]
                congr 1; omega
              have := (hpv_nodup.getElem_inj_iff).mp hEqElem
              omega
          · exact hCorner_not_mem q hq_al (v_i, p)
      let pv_cut := pv_i.map (Fin.castAdd (k + 1))
      have hPermVp : (combLinkArrows tris_cut v_plus).Perm (combLinFanArrows pv_cut) := by
        rw [hLinkEq v_plus, hPi_vp]
        have h1 : ((combLinkArrows tris v_i).filterMap (linkAtCorner v_plus)).Perm
            ((combLinFanArrows pv_i ++ combLinFanArrows mv_i).filterMap (linkAtCorner v_plus)) :=
          hPerm_i.filterMap (linkAtCorner v_plus)
        rw [List.filterMap_append, hNilMv, List.append_nil, hMapPv,
            hMapLinFan (Fin.castAdd (k + 1)) pv_i] at h1
        exact h1
      have hpv_cut_nodup : pv_cut.Nodup :=
        hpv_nodup.map (Fin.castAdd_injective n (k + 1))
      have hvp_not_mem : v_plus ∉ pv_cut := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨x, hx, hEq⟩
        have hxv : x = v_i := Fin.castAdd_injective n (k + 1) hEq
        rw [hxv] at hx
        exact hvi_not_pv hx
      have hpv_cut_len : 2 ≤ pv_cut.length := by
        dsimp only [pv_cut]; rw [List.length_map]; exact hpv2
      have hLenPos : 0 < (combLinkArrows tris_cut v_plus).length := by
        rw [hPermVp.length_eq]
        simp only [combLinFanArrows, List.length_map, List.length_finRange]
        omega
      exact ⟨hTriMemOfArrowsPos v_plus hLenPos,
        ⟨pv_cut, hpv_cut_nodup, hvp_not_mem, Or.inr ⟨hpv_cut_len, hPermVp⟩⟩⟩

    · 
      have hPi_vm : π_cut v_minus = v_i := hPi_natAdd i
      have hNilPv : (combLinFanArrows pv_i).filterMap (linkAtCorner v_minus) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro arr harr
        dsimp only [linkAtCorner]
        rw [hPi_vm]
        have hne : v_minus ≠ slitCorner alpha hk_len minusVerts v_i arr := by
          intro hEq
          have hmem_mv := ((hCorner_natAdd_iff v_i arr i).mp hEq.symm).2
          exact hDisjArrows arr harr hmem_mv
        simp only [hne, ↓reduceIte]
      have hMapMv : (combLinFanArrows mv_i).filterMap (linkAtCorner v_minus) =
          (combLinFanArrows mv_i).map (Prod.map liftMinusNb liftMinusNb) := by
        refine hFilterMapEqMap _ _ _ ?_
        rintro ⟨p, q⟩ hpq
        have hpq_arrows : (p, q) ∈ combLinkArrows tris v_i :=
          (hPerm_i.mem_iff).mpr (List.mem_append_right _ hpq)
        obtain ⟨_, _, _, _, hqv_p, hvp_q⟩ := hArrowRot hpq_arrows
        rcases hMemLinFan.mp hpq with ⟨r, hr, hp_eq, hq_eq⟩
        have hself : v_minus = slitCorner alpha hk_len minusVerts v_i (p, q) :=
          ((hCorner_natAdd_iff v_i (p, q) i).mpr ⟨rfl, hpq⟩).symm
        dsimp only [linkAtCorner, Prod.map]
        rw [hPi_vm]
        simp only [hself, ↓reduceIte]
        congr 1
        refine Prod.ext ?_ ?_
        · by_cases hp_al : p ∈ alpha
          · rcases List.mem_iff_getElem.mp hp_al with ⟨jr, hjr, hp_j⟩
            let j : Fin (k + 1) := ⟨jr, hk_len ▸ hjr⟩
            have hp_j' : p = alpha[j.val]'(by have := j.isLt; omega) := hp_j.symm
            rcases hSeamNbAdj i j hpq_arrows (Or.inl rfl) hp_j' with hprev | hnext
            · obtain ⟨hpvj2, hpvj_nod, _, hmvj2, _, _, hPerm_j, _, _, _, _⟩ := hSectors j
              have hpvj_pos : 0 < (plusVerts j).length := by omega
              have hmvj_pos : 0 < (minusVerts j).length := by omega
              have hj_lt : j.val < k := by have := i.isLt; omega
              have hhead := (hEnd_lt_k j hj_lt hpvj_pos hmvj_pos).1
              have hv_eq_head : v_i = (plusVerts j)[0]'hpvj_pos := by
                rw [hhead]; dsimp only [v_i]; congr 1; omega
              have hnot_pvj : (q, v_i) ∉ combLinFanArrows (plusVerts j) :=
                hNotMemLinFanHead hpvj_nod hpvj_pos hv_eq_head
              have hqv_j : (q, v_i) ∈ combLinkArrows tris (alpha[j.val]'(by have := j.isLt; omega)) := by
                rwa [← hp_j']
              have hmvj_mem : (q, v_i) ∈ combLinFanArrows (minusVerts j) := by
                rcases List.mem_append.mp ((hPerm_j.mem_iff).mp hqv_j) with hpv | hmv
                · exact absurd hpv hnot_pvj
                · exact hmv
              rw [hp_j', hLiftMinusAlpha j]
              exact (hCorner_natAdd_iff _ (q, v_i) j).mpr ⟨rfl, hmvj_mem⟩
            · exfalso
              have hi_lt : i.val < k := by have := j.isLt; omega
              have hlast := (hEnd_lt_k i hi_lt hpv_pos hmv_pos).2
              have hEqElem : mv_i[r]'(Nat.lt_of_succ_lt hr) =
                  mv_i[mv_i.length - 1]'(Nat.sub_lt hmv_pos Nat.zero_lt_one) := by
                rw [← hp_eq, hp_j', hlast]
                congr 1; omega
              have := (hmv_nodup.getElem_inj_iff).mp hEqElem
              omega
          · rw [hCorner_not_mem p hp_al (q, v_i), hLiftMinusNotMem p hp_al]
        · by_cases hq_al : q ∈ alpha
          · rcases List.mem_iff_getElem.mp hq_al with ⟨jr, hjr, hq_j⟩
            let j : Fin (k + 1) := ⟨jr, hk_len ▸ hjr⟩
            have hq_j' : q = alpha[j.val]'(by have := j.isLt; omega) := hq_j.symm
            rcases hSeamNbAdj i j hpq_arrows (Or.inr rfl) hq_j' with hprev | hnext
            · exfalso
              have hi_pos : 0 < i.val := by omega
              have hhead := (hEnd_pos i hi_pos hpv_pos hmv_pos).2
              have hEqElem : mv_i[r + 1]'hr = mv_i[0]'hmv_pos := by
                rw [← hq_eq, hq_j', hhead]
                congr 1; omega
              have := (hmv_nodup.getElem_inj_iff).mp hEqElem
              omega
            · obtain ⟨hpvj2, hpvj_nod, _, hmvj2, _, _, hPerm_j, _, _, _, _⟩ := hSectors j
              have hpvj_pos : 0 < (plusVerts j).length := by omega
              have hmvj_pos : 0 < (minusVerts j).length := by omega
              have hlast := (hEnd_pos j (by omega) hpvj_pos hmvj_pos).1
              have hv_eq_last : v_i =
                  (plusVerts j)[(plusVerts j).length - 1]'(Nat.sub_lt hpvj_pos Nat.zero_lt_one) := by
                rw [hlast]; dsimp only [v_i]; congr 1; omega
              have hnot_pvj : (v_i, p) ∉ combLinFanArrows (plusVerts j) :=
                hNotMemLinFanLast hpvj_nod hpvj_pos hv_eq_last
              have hvp_j : (v_i, p) ∈ combLinkArrows tris (alpha[j.val]'(by have := j.isLt; omega)) := by
                rwa [← hq_j']
              have hmvj_mem : (v_i, p) ∈ combLinFanArrows (minusVerts j) := by
                rcases List.mem_append.mp ((hPerm_j.mem_iff).mp hvp_j) with hpv | hmv
                · exact absurd hpv hnot_pvj
                · exact hmv
              rw [hq_j', hLiftMinusAlpha j]
              exact (hCorner_natAdd_iff _ (v_i, p) j).mpr ⟨rfl, hmvj_mem⟩
          · rw [hCorner_not_mem q hq_al (v_i, p), hLiftMinusNotMem q hq_al]
      let mv_cut := mv_i.map liftMinusNb
      have hPermVm : (combLinkArrows tris_cut v_minus).Perm (combLinFanArrows mv_cut) := by
        rw [hLinkEq v_minus, hPi_vm]
        have h1 : ((combLinkArrows tris v_i).filterMap (linkAtCorner v_minus)).Perm
            ((combLinFanArrows pv_i ++ combLinFanArrows mv_i).filterMap (linkAtCorner v_minus)) :=
          hPerm_i.filterMap (linkAtCorner v_minus)
        rw [List.filterMap_append, hNilPv, List.nil_append, hMapMv,
            hMapLinFan liftMinusNb mv_i] at h1
        exact h1
      have hMapMvPi : mv_cut.map π_cut = mv_i := by
        dsimp only [mv_cut]
        rw [List.map_map]
        have hcomp : π_cut ∘ liftMinusNb = id := funext hPi_liftMinus
        rw [hcomp, List.map_id]
      have hmv_cut_nodup : mv_cut.Nodup :=
        List.Nodup.of_map π_cut (hMapMvPi.symm ▸ hmv_nodup)
      have hvm_not_mem : v_minus ∉ mv_cut := by
        intro hmem
        have : π_cut v_minus ∈ mv_cut.map π_cut := List.mem_map_of_mem hmem
        rw [hPi_vm, hMapMvPi] at this
        exact hvi_not_mv this
      have hmv_cut_len : 2 ≤ mv_cut.length := by
        dsimp only [mv_cut]; rw [List.length_map]; exact hmv2
      have hLenPos : 0 < (combLinkArrows tris_cut v_minus).length := by
        rw [hPermVm.length_eq]
        simp only [combLinFanArrows, List.length_map, List.length_finRange]
        omega
      exact ⟨hTriMemOfArrowsPos v_minus hLenPos,
        ⟨mv_cut, hmv_cut_nodup, hvm_not_mem, Or.inr ⟨hmv_cut_len, hPermVm⟩⟩⟩

  
  let AdjCut : Fin n_cut → Fin n_cut → Prop :=
    fun a' b' => ∃ t' ∈ tris_cut, a' ∈ combTriFinset t' ∧ b' ∈ combTriFinset t'
  let RCut : Fin n_cut → Fin n_cut → Prop := Relation.ReflTransGen AdjCut

  have hRCut_symm : ∀ {x' y' : Fin n_cut}, RCut x' y' → RCut y' x' := by
    intro x' y' h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      rcases hab with ⟨t', ht', ha', hb'⟩
      exact (Relation.ReflTransGen.single ⟨t', ht', hb', ha'⟩).trans ih

  have hLiftDirEdge : ∀ {a b : Fin n}, (a, b) ∈ combDirEdges tris →
      ∃ w : Fin n,
        (b, w) ∈ combLinkArrows tris a ∧
        (w, a) ∈ combLinkArrows tris b ∧
        RCut (slitCorner alpha hk_len minusVerts a (b, w))
             (slitCorner alpha hk_len minusVerts b (w, a)) := by
    intro a b hab
    unfold combDirEdges at hab
    rcases List.mem_flatMap.mp hab with ⟨t, ht, he⟩
    obtain ⟨h12, h23, h31⟩ := hDistinct t ht
    have ht' : liftTri t ∈ tris_cut := List.mem_map_of_mem ht
    rcases t with ⟨x, y, z⟩
    dsimp only at h12 h23 h31 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with hxy | hyz | hzx
    · injection hxy with ha hb; subst ha; subst hb
      refine ⟨z, ?_, ?_, Relation.ReflTransGen.single ⟨liftTri (a, b, z), ht', ?_, ?_⟩⟩
      · unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨(a, b, z), ht, by simp⟩
      · unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨(a, b, z), ht, by simp [h12.symm]⟩
      · simp [liftTri, combTriFinset]
      · simp [liftTri, combTriFinset]
    · injection hyz with ha hb; subst ha; subst hb
      refine ⟨x, ?_, ?_, Relation.ReflTransGen.single ⟨liftTri (x, a, b), ht', ?_, ?_⟩⟩
      · unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨(x, a, b), ht, by simp [h12.symm]⟩
      · unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨(x, a, b), ht, by simp [h31, h23.symm]⟩
      · simp [liftTri, combTriFinset]
      · simp [liftTri, combTriFinset]
    · injection hzx with ha hb; subst ha; subst hb
      refine ⟨y, ?_, ?_, Relation.ReflTransGen.single ⟨liftTri (b, y, a), ht', ?_, ?_⟩⟩
      · unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨(b, y, a), ht, by simp [h31, h23.symm]⟩
      · unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨(b, y, a), ht, by simp⟩
      · simp [liftTri, combTriFinset]
      · simp [liftTri, combTriFinset]

  let vPlus (m : ℕ) (hm : m < k + 1) : Fin n_cut :=
    Fin.castAdd (k + 1) (alpha[m]'(by omega))
  let vMinus (m : ℕ) (hm : m < k + 1) : Fin n_cut :=
    Fin.natAdd n ⟨m, hm⟩
  let base : Fin n_cut := vPlus 0 (Nat.zero_lt_succ k)

  have hPlusSpine : ∀ (m : ℕ) (hm : m < k + 1), RCut (vPlus m hm) base := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm1
      have hm_k : m < k := by omega
      have hm_lt : m < k + 1 := by omega
      have hed := (hSeamEdges ⟨m, hm_k⟩).1
      obtain ⟨w, hbw, hwa, hrc⟩ := hLiftDirEdge hed
      obtain ⟨hpvm2, _, _, hmvm2, hmvm_nod, _, _, _, _, _, _⟩ := hSectors ⟨m, hm_lt⟩
      obtain ⟨hpvm1_2, _, _, hmvm1_2, hmvm1_nod, _, _, _, _, _, _⟩ := hSectors ⟨m + 1, hm1⟩
      have hpvm_pos : 0 < (plusVerts ⟨m, hm_lt⟩).length := by omega
      have hmvm_pos : 0 < (minusVerts ⟨m, hm_lt⟩).length := by omega
      have hpvm1_pos : 0 < (plusVerts ⟨m + 1, hm1⟩).length := by omega
      have hmvm1_pos : 0 < (minusVerts ⟨m + 1, hm1⟩).length := by omega
      have hlast_m := (hEnd_lt_k ⟨m, hm_lt⟩ hm_k hpvm_pos hmvm_pos).2
      have hhead_m1 := (hEnd_pos ⟨m + 1, hm1⟩ (Nat.succ_pos m) hpvm1_pos hmvm1_pos).2
      have hnot_m : (alpha[m + 1]'(by omega), w) ∉ combLinFanArrows (minusVerts ⟨m, hm_lt⟩) :=
        hNotMemLinFanLast hmvm_nod hmvm_pos hlast_m.symm
      have hnot_m1 : (w, alpha[m]'(by omega)) ∉ combLinFanArrows (minusVerts ⟨m + 1, hm1⟩) :=
        hNotMemLinFanHead hmvm1_nod hmvm1_pos (by rw [hhead_m1]; rfl)
      have hc1 : slitCorner alpha hk_len minusVerts (alpha[m]'(by omega))
          (alpha[m + 1]'(by omega), w) = vPlus m hm_lt :=
        (hCorner_castAdd_alpha_iff ⟨m, hm_lt⟩ _).mpr hnot_m
      have hc2 : slitCorner alpha hk_len minusVerts (alpha[m + 1]'(by omega))
          (w, alpha[m]'(by omega)) = vPlus (m + 1) hm1 :=
        (hCorner_castAdd_alpha_iff ⟨m + 1, hm1⟩ _).mpr hnot_m1
      rw [hc1, hc2] at hrc
      exact (hRCut_symm hrc).trans (ih hm_lt)

  have hMinusSpine : ∀ (m : ℕ) (hm : m < k + 1),
      RCut (vMinus m hm) (vMinus 0 (Nat.zero_lt_succ k)) := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm1
      have hm_k : m < k := by omega
      have hm_lt : m < k + 1 := by omega
      have hed := (hSeamEdges ⟨m, hm_k⟩).2
      obtain ⟨w, hbw, hwa, hrc⟩ := hLiftDirEdge hed
      obtain ⟨hpvm2, hpvm_nod, _, hmvm2, _, _, hPerm_m, _, _, _, _⟩ := hSectors ⟨m, hm_lt⟩
      obtain ⟨hpvm1_2, hpvm1_nod, _, hmvm1_2, _, _, hPerm_m1, _, _, _, _⟩ := hSectors ⟨m + 1, hm1⟩
      have hpvm_pos : 0 < (plusVerts ⟨m, hm_lt⟩).length := by omega
      have hmvm_pos : 0 < (minusVerts ⟨m, hm_lt⟩).length := by omega
      have hpvm1_pos : 0 < (plusVerts ⟨m + 1, hm1⟩).length := by omega
      have hmvm1_pos : 0 < (minusVerts ⟨m + 1, hm1⟩).length := by omega
      have hlast_p1 := (hEnd_pos ⟨m + 1, hm1⟩ (Nat.succ_pos m) hpvm1_pos hmvm1_pos).1
      have hhead_p := (hEnd_lt_k ⟨m, hm_lt⟩ hm_k hpvm_pos hmvm_pos).1
      have hnot_p1 : (alpha[m]'(by omega), w) ∉ combLinFanArrows (plusVerts ⟨m + 1, hm1⟩) :=
        hNotMemLinFanLast hpvm1_nod hpvm1_pos (by rw [hlast_p1]; rfl)
      have hnot_p : (w, alpha[m + 1]'(by omega)) ∉ combLinFanArrows (plusVerts ⟨m, hm_lt⟩) :=
        hNotMemLinFanHead hpvm_nod hpvm_pos hhead_p.symm
      have hmem_m1 : (alpha[m]'(by omega), w) ∈ combLinFanArrows (minusVerts ⟨m + 1, hm1⟩) := by
        rcases List.mem_append.mp ((hPerm_m1.mem_iff).mp hbw) with hp | hm_arr
        · exact absurd hp hnot_p1
        · exact hm_arr
      have hmem_m : (w, alpha[m + 1]'(by omega)) ∈ combLinFanArrows (minusVerts ⟨m, hm_lt⟩) := by
        rcases List.mem_append.mp ((hPerm_m.mem_iff).mp hwa) with hp | hm_arr
        · exact absurd hp hnot_p
        · exact hm_arr
      have hc1 : slitCorner alpha hk_len minusVerts (alpha[m + 1]'(by omega))
          (alpha[m]'(by omega), w) = vMinus (m + 1) hm1 :=
        (hCorner_natAdd_iff _ _ ⟨m + 1, hm1⟩).mpr ⟨rfl, hmem_m1⟩
      have hc2 : slitCorner alpha hk_len minusVerts (alpha[m]'(by omega))
          (w, alpha[m + 1]'(by omega)) = vMinus m hm_lt :=
        (hCorner_natAdd_iff _ _ ⟨m, hm_lt⟩).mpr ⟨rfl, hmem_m⟩
      rw [hc1, hc2] at hrc
      exact hrc.trans (ih hm_lt)

  
  let M_in : ℕ := cyc_in.length
  let aSeq (j : ℕ) : Fin n := cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ))

  have ha0 : aSeq 0 = alpha[0]'(by omega) := by
    dsimp only [aSeq]
    rw [Nat.cast_zero, add_zero]
    exact hStartIn

  have haM : aSeq M_in = alpha[0]'(by omega) := by
    dsimp only [aSeq, cycGet, M_in] at hStartIn ⊢
    have hmod : ((s_in : ℤ) + (cyc_in.length : ℤ)) % (cyc_in.length : ℤ) =
        (s_in : ℤ) % (cyc_in.length : ℤ) := Int.add_emod_right _ _
    simp only [hmod]
    exact hStartIn

  have hCycInEdge : ∀ m : ℤ,
      (cycGet cyc_in hIn m, cycGet cyc_in hIn (m + 1)) ∈ combDirEdges tris := by
    intro m
    let r : ℕ := (m % (M_in : ℤ)).toNat
    have hr_nonneg : 0 ≤ m % (M_in : ℤ) := Int.emod_nonneg m (by dsimp [M_in]; omega)
    have hr_lt_int : m % (M_in : ℤ) < (M_in : ℤ) := Int.emod_lt_of_pos m (by dsimp [M_in]; omega)
    have hr_cast : (r : ℤ) = m % (M_in : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r < M_in := by omega
    have h1_mod : (1 : ℤ) % (M_in : ℤ) = 1 :=
      Int.emod_eq_of_lt (by omega) (by dsimp [M_in]; omega)
    have hmod1 : ((m + 1) % (M_in : ℤ)).toNat = (r + 1) % M_in := by
      have h1 : (m + 1) % (M_in : ℤ) = (((r + 1) % M_in : ℕ) : ℤ) := by
        rw [Int.add_emod, ← hr_cast, h1_mod,
            show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
            ← Int.natCast_emod (r + 1) M_in]
      rw [h1, Int.toNat_natCast]
    have hInCyc : (cycGet cyc_in hIn m, cycGet cyc_in hIn (m + 1)) ∈ cycEdgeList cyc_in := by
      unfold cycEdgeList
      rw [List.mem_map]
      refine ⟨⟨r, hr_lt⟩, List.mem_finRange _, ?_⟩
      dsimp only [cycGet]
      refine Prod.ext rfl ?_
      dsimp only [M_in] at hmod1
      simp only [hmod1]
    have hInBdry : (cycGet cyc_in hIn m, cycGet cyc_in hIn (m + 1)) ∈ combBdryEdges tris :=
      (hPerm.mem_iff).mpr (List.mem_append_left _ hInCyc)
    unfold combBdryEdges at hInBdry
    exact (List.mem_filter.mp hInBdry).1

  have ha_not_alpha : ∀ j : ℕ, 1 ≤ j → j < M_in → aSeq j ∉ alpha := by
    intro j hj1 hjM hmem_al
    have hs_mod : ((s_in : ℤ) % (M_in : ℤ)).toNat = s_in := by
      rw [Int.emod_eq_of_lt (by omega) (by dsimp [M_in] at *; omega), Int.toNat_natCast]
    let idx : ℕ := (((s_in : ℤ) + (j : ℤ)) % (M_in : ℤ)).toNat
    have hidx_ne : idx ≠ s_in := by
      dsimp only [idx]
      by_cases hlt : s_in + j < M_in
      · have h_eq : ((s_in : ℤ) + (j : ℤ)) % (M_in : ℤ) = ((s_in + j : ℕ) : ℤ) := by
          rw [show (s_in : ℤ) + (j : ℤ) = ((s_in + j : ℕ) : ℤ) by push_cast; ring]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [h_eq, Int.toNat_natCast]
        omega
      · have h_eq : ((s_in : ℤ) + (j : ℤ)) % (M_in : ℤ) = ((s_in + j - M_in : ℕ) : ℤ) := by
          have hsplit : (s_in : ℤ) + (j : ℤ) = ((s_in + j - M_in : ℕ) : ℤ) + 1 * (M_in : ℤ) := by
            omega
          rw [hsplit, Int.add_mul_emod_self_right]
          exact Int.emod_eq_of_lt (by omega) (by dsimp [M_in] at *; omega)
        rw [h_eq, Int.toNat_natCast]
        omega
    have ha_ne_a0 : aSeq j ≠ alpha[0]'(by omega) := by
      rw [← hStartIn]
      dsimp only [aSeq, cycGet, M_in] at hs_mod hidx_ne ⊢
      intro hEq
      have hInj := (hNodupIn.getElem_inj_iff).mp hEq
      rw [hs_mod] at hInj
      exact hidx_ne hInj
    have ha_in_cyc : aSeq j ∈ cyc_in := by
      dsimp only [aSeq, cycGet]
      exact List.getElem_mem _
    rcases List.mem_iff_getElem.mp hmem_al with ⟨qr, hqr, hq_eq⟩
    let q : Fin (k + 1) := ⟨qr, hk_len ▸ hqr⟩
    have hq_in : alpha[q.val]'(by have := q.isLt; omega) ∈ cyc_in := hq_eq ▸ ha_in_cyc
    have hq0 : q.val = 0 := (hAlphaInIff q).mp hq_in
    apply ha_ne_a0
    rw [← hq_eq]
    congr 1

  have hBridgeStart : RCut (vMinus 0 (Nat.zero_lt_succ k)) (Fin.castAdd (k + 1) (aSeq 1)) := by
    have hed : (alpha[0]'(by omega), aSeq 1) ∈ combDirEdges tris := by
      rw [← ha0]
      simpa only [aSeq, Nat.cast_zero, add_zero, Nat.cast_one] using hCycInEdge (s_in : ℤ)
    obtain ⟨w, hbw, _, hrc⟩ := hLiftDirEdge hed
    have ha1_not_al : aSeq 1 ∉ alpha := ha_not_alpha 1 (le_refl 1) (by dsimp [M_in]; omega)
    let i0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨hpv0_2, _, _, hmv0_2, _, _, hPerm_0, hDisj_0, h0_cl, _, _⟩ := hSectors i0
    have hpv0_pos : 0 < (plusVerts i0).length := by omega
    have hmv0_pos : 0 < (minusVerts i0).length := by omega
    obtain ⟨_, _, hmv0_head, _⟩ := h0_cl rfl hk1 hpv0_pos hmv0_pos
    have ha1_mv0 : aSeq 1 ∈ minusVerts i0 := by
      have h_eq : aSeq 1 = (minusVerts i0)[0]'hmv0_pos := by
        dsimp only [aSeq]; rw [Nat.cast_one]; exact hmv0_head.symm
      exact h_eq ▸ List.getElem_mem hmv0_pos
    have hnot_pv0 : (aSeq 1, w) ∉ combLinFanArrows (plusVerts i0) := by
      intro h_pv
      exact hDisj_0 (aSeq 1) ha1_not_al ⟨(hLinFanEndsMem h_pv).1, ha1_mv0⟩
    have hmem_mv0 : (aSeq 1, w) ∈ combLinFanArrows (minusVerts i0) := by
      rcases List.mem_append.mp ((hPerm_0.mem_iff).mp hbw) with hp | hm
      · exact absurd hp hnot_pv0
      · exact hm
    have hc1 : slitCorner alpha hk_len minusVerts (alpha[0]'(by omega)) (aSeq 1, w) =
        vMinus 0 (Nat.zero_lt_succ k) :=
      (hCorner_natAdd_iff _ _ i0).mpr ⟨rfl, hmem_mv0⟩
    have hc2 : slitCorner alpha hk_len minusVerts (aSeq 1) (w, alpha[0]'(by omega)) =
        Fin.castAdd (k + 1) (aSeq 1) :=
      hCorner_not_mem (aSeq 1) ha1_not_al _
    rw [hc1, hc2] at hrc
    exact hrc

  have hBridgeMid : ∀ j : ℕ, 1 ≤ j → j < M_in →
      RCut (vMinus 0 (Nat.zero_lt_succ k)) (Fin.castAdd (k + 1) (aSeq j)) := by
    intro j
    induction j with
    | zero => intro h1 _; omega
    | succ j ih =>
      intro _ hj1_lt
      by_cases hj0 : j = 0
      · subst hj0; exact hBridgeStart
      · have hj_ge1 : 1 ≤ j := by omega
        have hj_lt : j < M_in := by omega
        have hed : (aSeq j, aSeq (j + 1)) ∈ combDirEdges tris := by
          have h_add : (s_in : ℤ) + ((j + 1 : ℕ) : ℤ) = ((s_in : ℤ) + (j : ℤ)) + 1 := by
            push_cast; ring
          dsimp only [aSeq]
          rw [h_add]
          exact hCycInEdge ((s_in : ℤ) + (j : ℤ))
        obtain ⟨w, _, _, hrc⟩ := hLiftDirEdge hed
        have hc1 := hCorner_not_mem (aSeq j) (ha_not_alpha j hj_ge1 hj_lt) (aSeq (j + 1), w)
        have hc2 := hCorner_not_mem (aSeq (j + 1))
          (ha_not_alpha (j + 1) (by omega) hj1_lt) (w, aSeq j)
        rw [hc1, hc2] at hrc
        exact (ih hj_ge1 hj_lt).trans hrc

  have hBridgeEnd : RCut (Fin.castAdd (k + 1) (aSeq (M_in - 1))) base := by
    have hed : (aSeq (M_in - 1), alpha[0]'(by omega)) ∈ combDirEdges tris := by
      rw [← haM]
      have h_add : (s_in : ℤ) + (M_in : ℤ) = ((s_in : ℤ) + ((M_in - 1 : ℕ) : ℤ)) + 1 := by
        dsimp only [M_in] at *; omega
      dsimp only [aSeq]
      rw [h_add]
      exact hCycInEdge ((s_in : ℤ) + ((M_in - 1 : ℕ) : ℤ))
    obtain ⟨w, _, hwa, hrc⟩ := hLiftDirEdge hed
    have haL_not_al : aSeq (M_in - 1) ∉ alpha :=
      ha_not_alpha (M_in - 1) (by dsimp [M_in]; omega) (by dsimp [M_in]; omega)
    let i0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨hpv0_2, _, _, hmv0_2, _, _, _, hDisj_0, h0_cl, _, _⟩ := hSectors i0
    have hpv0_pos : 0 < (plusVerts i0).length := by omega
    have hmv0_pos : 0 < (minusVerts i0).length := by omega
    obtain ⟨_, hpv0_last, _, _⟩ := h0_cl rfl hk1 hpv0_pos hmv0_pos
    have haL_pv0 : aSeq (M_in - 1) ∈ plusVerts i0 := by
      have h_eq : aSeq (M_in - 1) =
          (plusVerts i0)[(plusVerts i0).length - 1]'(Nat.sub_lt hpv0_pos Nat.zero_lt_one) :=
        hpv0_last.symm
      exact h_eq ▸ List.getElem_mem _
    have hnot_mv0 : (w, aSeq (M_in - 1)) ∉ combLinFanArrows (minusVerts i0) := by
      intro h_mv
      exact hDisj_0 (aSeq (M_in - 1)) haL_not_al ⟨haL_pv0, (hLinFanEndsMem h_mv).2⟩
    have hc1 : slitCorner alpha hk_len minusVerts (aSeq (M_in - 1)) (alpha[0]'(by omega), w) =
        Fin.castAdd (k + 1) (aSeq (M_in - 1)) :=
      hCorner_not_mem (aSeq (M_in - 1)) haL_not_al _
    have hc2 : slitCorner alpha hk_len minusVerts (alpha[0]'(by omega)) (w, aSeq (M_in - 1)) =
        base :=
      (hCorner_castAdd_alpha_iff i0 _).mpr hnot_mv0
    rw [hc1, hc2] at hrc
    exact hrc

  have hMinus0Base : RCut (vMinus 0 (Nat.zero_lt_succ k)) base :=
    (hBridgeMid (M_in - 1) (by dsimp [M_in]; omega) (by dsimp [M_in]; omega)).trans hBridgeEnd

  have hSeamRCut : ∀ x' : Fin n_cut, π_cut x' ∈ alpha → RCut x' base := by
    intro x' hx_al
    by_cases hx : x'.val < n
    · rcases List.mem_iff_getElem.mp hx_al with ⟨m, hm, hm_eq⟩
      have hm_lt : m < k + 1 := hk_len ▸ hm
      have hx_eq : x' = vPlus m hm_lt := by
        ext
        dsimp only [vPlus]
        rw [Fin.val_castAdd]
        have hpi : π_cut x' = ⟨x'.val, hx⟩ := by
          dsimp only [π_cut, slitPi]
          simp only [hx, ↓reduceDIte]
        have hval := congrArg Fin.val (hm_eq.trans hpi)
        exact hval.symm
      rw [hx_eq]
      exact hPlusSpine m hm_lt
    · have hm_lt : x'.val - n < k + 1 := by have := x'.isLt; dsimp only [n_cut] at *; omega
      have hx_eq : x' = vMinus (x'.val - n) hm_lt := by
        ext
        dsimp only [vMinus]
        rw [Fin.val_natAdd]
        dsimp only
        omega
      rw [hx_eq]
      exact (hMinusSpine (x'.val - n) hm_lt).trans hMinus0Base

  have hAllToBase : ∀ (w : Fin n),
      Relation.ReflTransGen (fun a b => ∃ t ∈ tris, a ∈ combTriFinset t ∧ b ∈ combTriFinset t)
        w (alpha[0]'(by omega)) →
      ∀ w' : Fin n_cut, π_cut w' = w → RCut w' base := by
    intro w hRel
    refine Relation.ReflTransGen.head_induction_on hRel ?_ ?_
    · intro w' hw'
      exact hSeamRCut w' (hw' ▸ List.getElem_mem (by omega))
    · intro a b hab _ ih w' hw'
      by_cases ha_al : a ∈ alpha
      · exact hSeamRCut w' (hw' ▸ ha_al)
      · have hw'_lt : w'.val < n := by
          by_contra hge
          have hpi : π_cut w' = alpha[w'.val - n]'(by have := w'.isLt; omega) := by
            dsimp only [π_cut, slitPi]
            simp only [hge, ↓reduceDIte]
          exact ha_al (hw' ▸ hpi ▸ List.getElem_mem _)
        have hw'_eq : w' = Fin.castAdd (k + 1) a := by
          ext
          rw [Fin.val_castAdd]
          have hpi : π_cut w' = ⟨w'.val, hw'_lt⟩ := by
            dsimp only [π_cut, slitPi]
            simp only [hw'_lt, ↓reduceDIte]
          exact congrArg Fin.val (hpi.symm.trans hw')
        rcases hab with ⟨t, ht, ha_t, hb_t⟩
        let t' := liftTri t
        have ht' : t' ∈ tris_cut := List.mem_map_of_mem ht
        have hw'_mem : w' ∈ combTriFinset t' := by
          rw [hw'_eq]
          simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_t ⊢
          rcases ha_t with rfl | rfl | rfl
          · left; exact (hCorner_not_mem t.1 ha_al _).symm
          · right; left; exact (hCorner_not_mem t.2.1 ha_al _).symm
          · right; right; exact (hCorner_not_mem t.2.2 ha_al _).symm
        obtain ⟨z', hz'_mem, hz'_pi⟩ : ∃ z' ∈ combTriFinset t', π_cut z' = b := by
          simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hb_t
          rcases hb_t with rfl | rfl | rfl
          · exact ⟨t'.1, by simp [combTriFinset], hPi_corner _ _⟩
          · exact ⟨t'.2.1, by simp [combTriFinset], hPi_corner _ _⟩
          · exact ⟨t'.2.2, by simp [combTriFinset], hPi_corner _ _⟩
        exact (Relation.ReflTransGen.single ⟨t', ht', hw'_mem, hz'_mem⟩).trans (ih z' hz'_pi)

  have hCutConn : ∀ u' v' : Fin n_cut, RCut u' v' := by
    intro u' v'
    have hu := hAllToBase (π_cut u') (hConn (π_cut u') _) u' rfl
    have hv := hAllToBase (π_cut v') (hConn (π_cut v') _) v' rfl
    exact hu.trans (hRCut_symm hv)

  
  have hCutFans : ∀ x' : Fin n_cut,
      (∃ t' ∈ tris_cut, x' ∈ combTriFinset t') ∧
      IsValidCombFan (combLinkArrows tris_cut x') x' := by
    intro x'
    by_cases hx : x'.val < n
    · let u : Fin n := ⟨x'.val, hx⟩
      have hx_eq : x' = Fin.castAdd (k + 1) u := by
        ext; exact (Fin.val_castAdd (k + 1) u).symm
      rw [hx_eq]
      by_cases hu : u ∈ alpha
      · rcases List.mem_iff_getElem.mp hu with ⟨r, hr, hur⟩
        let i : Fin (k + 1) := ⟨r, hk_len ▸ hr⟩
        have hu_eq : u = alpha[i.val]'(by have := i.isLt; omega) := hur.symm
        rw [hu_eq]
        exact (hSeamBanksValid i).1
      · exact hUnsplitValid u hu
    · let i : Fin (k + 1) := ⟨x'.val - n, by have := x'.isLt; dsimp only [n_cut] at *; omega⟩
      have hx_eq : x' = Fin.natAdd n i := by
        ext
        rw [Fin.val_natAdd]
        dsimp only [i]
        omega
      rw [hx_eq]
      exact (hSeamBanksValid i).2

  exact ⟨hCutNe, hCutNodupTris, hCutNodupEdges, hCutDistinct, hCutFans, hCutConn⟩


theorem slit_annulus_bdry_cycle_and_euler : ∀ (n k s_in s_out : ℕ) (tris : List (CombTri n))
      (cyc_in cyc_out : List (Fin n)) (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length)
      (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
      (plusVerts minusVerts : Fin (k + 1) → List (Fin n)),
      IsCombOrientedSurf2 n tris →
      combNegTwoChi n tris = 0 →
      (h3In : 3 ≤ cyc_in.length) → (h3Out : 3 ≤ cyc_out.length) →
      cyc_in.Nodup → cyc_out.Nodup →
      Disjoint ({v : Fin n | v ∈ cyc_in}) ({v : Fin n | v ∈ cyc_out}) →
      (combBdryEdges tris).Perm (cycEdgeList cyc_in ++ cycEdgeList cyc_out) →
      IsValidAnnulusSlitData n k s_in s_out tris cyc_in cyc_out hIn hOut
        alpha hk_len plusVerts minusVerts →
      (hk : 1 ≤ k) →
      let n_cut : ℕ := n + (k + 1)
      let π_cut : Fin n_cut → Fin n := slitPi alpha hk_len
      let tris_cut : List (CombTri n_cut) := slitTris tris alpha hk_len minusVerts
      let bdry_cut : List (Fin n_cut) :=
        slitBdryCut cyc_in cyc_out hIn hOut s_in s_out alpha hk_len
      let M_in := cyc_in.length
      let M_out := cyc_out.length
      let L := M_in + k + M_out + k
      ∀ hLen : bdry_cut.length = cyc_in.length + k + cyc_out.length + k,
        combNegTwoChi n_cut tris_cut = -2 ∧
        IsCombBdryCycle tris_cut bdry_cut ∧
        (∀ j : ℕ, ∀ hj : j ≤ M_in,
          π_cut (bdry_cut[j]'(by dsimp only [M_in] at *; omega)) =
            cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ))) ∧
        (∀ j : ℕ, ∀ hj : j ≤ M_out,
          let hRev : 0 < cyc_out.reverse.length :=
            Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
          π_cut (bdry_cut[M_in + k + M_out - j]'(by dsimp only [M_in, M_out] at *; omega)) =
            cycGet cyc_out.reverse hRev ((s_out : ℤ) + (j : ℤ))) ∧
        (∀ i : ℕ, ∀ hi : i ≤ k,
          π_cut (bdry_cut[(L - i) % L]'(by
            rw [hLen]; exact Nat.mod_lt _ (Nat.add_pos_right _ hk))) =
            π_cut (bdry_cut[M_in + i]'(by dsimp only [M_in, M_out] at *; omega))) :=
by
  intro n k s_in s_out tris cyc_in cyc_out hIn hOut alpha hk_len plusVerts minusVerts
    hSurf hChi h3In h3Out hNodupIn hNodupOut hDisj hPerm hData hk
    n_cut π_cut tris_cut bdry_cut M_in M_out L hLen
  have hMin_eq : M_in = cyc_in.length := rfl
  have hMout_eq : M_out = cyc_out.length := rfl
  have hL_eq : L = M_in + k + M_out + k := rfl
  have hRev : 0 < cyc_out.reverse.length :=
    Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
  obtain ⟨_, hAlphaNodup, hsInLt, hsInEq, hsOutLt, hsOutEq,
    hAlphaIn, hAlphaOut, hSeamEdges, hChordless, hFans⟩ := hData

  have hPi_cast : ∀ v : Fin n, π_cut (Fin.castAdd (k + 1) v) = v := by
    intro v
    dsimp only [π_cut, slitPi]
    have hv : (Fin.castAdd (k + 1) v).val < n := v.isLt
    simp only [hv, ↓reduceDIte]
    ext
    rfl

  have hPi_nat : ∀ i : Fin (k + 1),
      π_cut (Fin.natAdd n i) = alpha[i.val]'(by have := i.isLt; omega) := by
    intro i
    dsimp only [π_cut, slitPi]
    have hnot : ¬ ((Fin.natAdd n i).val < n) := by
      simp only [Fin.val_natAdd]; omega
    simp only [hnot, ↓reduceDIte]
    have hsub : (Fin.natAdd n i).val - n = i.val := by
      simp only [Fin.val_natAdd]; omega
    simp only [hsub]

  have hCycGet_mem : ∀ (C : List (Fin n)) (hC : 0 < C.length) (z : ℤ),
      cycGet C hC z ∈ C := by
    intro C hC z
    exact List.getElem_mem _

  have hCycGet_add_len : ∀ (C : List (Fin n)) (hC : 0 < C.length) (z : ℤ),
      cycGet C hC (z + (C.length : ℤ)) = cycGet C hC z := by
    intro C hC z
    dsimp only [cycGet]
    simp only [Int.add_emod_right]

  have hCycGet_shift_inj : ∀ (C : List (Fin n)) (hC : 0 < C.length),
      C.Nodup → ∀ (s : ℤ) {j₁ j₂ : ℕ}, j₁ < C.length → j₂ < C.length →
      cycGet C hC (s + (j₁ : ℤ)) = cycGet C hC (s + (j₂ : ℤ)) → j₁ = j₂ := by
    clear hSurf hChi hDisj hPerm hSeamEdges hChordless hFans
    intro C hC hNodup s j₁ j₂ hj₁ hj₂ hEq
    dsimp only [cycGet] at hEq
    have hInj := (List.Nodup.getElem_inj_iff hNodup).mp hEq
    have h0₁ : 0 ≤ (s + (j₁ : ℤ)) % (C.length : ℤ) := Int.emod_nonneg _ (by omega)
    have h0₂ : 0 ≤ (s + (j₂ : ℤ)) % (C.length : ℤ) := Int.emod_nonneg _ (by omega)
    have hModEq : (s + (j₁ : ℤ)) % (C.length : ℤ) = (s + (j₂ : ℤ)) % (C.length : ℤ) := by
      rw [← Int.toNat_of_nonneg h0₁, ← Int.toNat_of_nonneg h0₂, hInj]
    have hSub₁ : ((s + (j₁ : ℤ)) - s) % (C.length : ℤ) =
        ((s + (j₁ : ℤ)) % (C.length : ℤ) - s % (C.length : ℤ)) % (C.length : ℤ) :=
      Int.sub_emod _ _ _
    have hSub₂ : ((s + (j₂ : ℤ)) - s) % (C.length : ℤ) =
        ((s + (j₂ : ℤ)) % (C.length : ℤ) - s % (C.length : ℤ)) % (C.length : ℤ) :=
      Int.sub_emod _ _ _
    have hJMod : (j₁ : ℤ) % (C.length : ℤ) = (j₂ : ℤ) % (C.length : ℤ) := by
      have h1 : (s + (j₁ : ℤ)) - s = (j₁ : ℤ) := by ring
      have h2 : (s + (j₂ : ℤ)) - s = (j₂ : ℤ) := by ring
      rw [← h1, ← h2, hSub₁, hSub₂, hModEq]
    rw [Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at hJMod
    omega

  let alphaIdxOpt : Fin n → Option (Fin (k + 1)) := fun v =>
    (List.finRange (k + 1)).find? (fun i =>
      decide (alpha[i.val]'(by have := i.isLt; omega) = v))

  have hIdx_none : ∀ v : Fin n, alphaIdxOpt v = none ↔ v ∉ alpha := by
    clear hSurf hChi hDisj hPerm hSeamEdges hChordless hFans
    intro v
    dsimp only [alphaIdxOpt]
    rw [List.find?_eq_none]
    simp only [List.mem_finRange, decide_eq_true_eq, forall_true_left]
    constructor
    · intro hAll hv
      rcases List.mem_iff_getElem.mp hv with ⟨r, hr, rfl⟩
      exact hAll ⟨r, by omega⟩ rfl
    · intro hv i hEq
      exact hv (hEq ▸ List.getElem_mem _)

  have hIdx_some : ∀ (v : Fin n) (i : Fin (k + 1)),
      alphaIdxOpt v = some i ↔ alpha[i.val]'(by have := i.isLt; omega) = v := by
    clear hSurf hChi hDisj hPerm hSeamEdges hChordless hFans
    intro v i
    constructor
    · intro hSome
      have hp := List.find?_some hSome
      simpa only [decide_eq_true_eq] using hp
    · intro hEq
      cases hFind : alphaIdxOpt v with
      | none =>
          exfalso
          exact ((hIdx_none v).mp hFind) (hEq ▸ List.getElem_mem _)
      | some i' =>
          have hp := List.find?_some hFind
          simp only [decide_eq_true_eq] at hp
          have hVal : i'.val = i.val :=
            (List.Nodup.getElem_inj_iff hAlphaNodup).mp (hp.trans hEq.symm)
          exact congr_arg some (Fin.ext hVal)

  have hIn_not_alpha : ∀ (j : ℕ), 1 ≤ j → j < M_in →
      cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ)) ∉ alpha := by
    clear hSurf hChi hDisj hPerm hSeamEdges hChordless hFans
    intro j hj1 hjLt hMem
    rcases List.mem_iff_getElem.mp hMem with ⟨r, hr, hEq⟩
    have hr_in : alpha[r]'hr ∈ cyc_in := hEq.symm ▸ hCycGet_mem cyc_in hIn _
    have hr0 : r = 0 := (hAlphaIn ⟨r, by omega⟩).mp hr_in
    subst hr0
    have hEq0 : cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ)) =
        cycGet cyc_in hIn ((s_in : ℤ) + ((0 : ℕ) : ℤ)) := by
      simpa only [Nat.cast_zero, add_zero] using hEq.symm.trans hsInEq.symm
    have hj0 : j = 0 := hCycGet_shift_inj cyc_in hIn hNodupIn (s_in : ℤ) (by omega) hIn hEq0
    omega

  have hOut_not_alpha : ∀ (j : ℕ), 1 ≤ j → j < M_out →
      cycGet cyc_out.reverse hRev ((s_out : ℤ) + (j : ℤ)) ∉ alpha := by
    clear hSurf hChi hDisj hPerm hSeamEdges hChordless hFans
    intro j hj1 hjLt hMem
    rcases List.mem_iff_getElem.mp hMem with ⟨r, hr, hEq⟩
    have hr_rev : alpha[r]'hr ∈ cyc_out.reverse :=
      hEq.symm ▸ hCycGet_mem cyc_out.reverse hRev _
    have hr_out : alpha[r]'hr ∈ cyc_out := List.mem_reverse.mp hr_rev
    have hrk : r = k := (hAlphaOut ⟨r, by omega⟩).mp hr_out
    subst hrk
    have hEq0 : cycGet cyc_out.reverse hRev ((s_out : ℤ) + (j : ℤ)) =
        cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((0 : ℕ) : ℤ)) := by
      simpa only [Nat.cast_zero, add_zero] using hEq.symm.trans hsOutEq.symm
    have hjLtRev : j < cyc_out.reverse.length := by
      rw [cyc_out.length_reverse]; omega
    have hj0 : j = 0 :=
      hCycGet_shift_inj cyc_out.reverse hRev (List.nodup_reverse.mpr hNodupOut)
        (s_out : ℤ) hjLtRev hRev hEq0
    omega

  have hLookup :
      (∀ h0 : 0 < bdry_cut.length,
        bdry_cut[0]'h0 = Fin.natAdd n ⟨0, Nat.zero_lt_succ k⟩) ∧
      (∀ (j : ℕ), 1 ≤ j → j < M_in → ∀ hj : j < bdry_cut.length,
        bdry_cut[j]'hj = Fin.castAdd (k + 1) (cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ)))) ∧
      (∀ (i : ℕ) (hi : i ≤ k) (hidx : M_in + i < bdry_cut.length),
        bdry_cut[M_in + i]'hidx = Fin.castAdd (k + 1) (alpha[i]'(by omega))) ∧
      (∀ (idx : ℕ), M_in + k + 1 ≤ idx → idx < M_in + k + M_out →
        ∀ hidx : idx < bdry_cut.length,
        bdry_cut[idx]'hidx = Fin.castAdd (k + 1)
          (cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_in + k + M_out - idx : ℕ) : ℤ)))) ∧
      (∀ (m : ℕ) (hm : m < k) (hidx : M_in + k + M_out + m < bdry_cut.length),
        bdry_cut[M_in + k + M_out + m]'hidx = Fin.natAdd n ⟨k - m, by omega⟩) := by
    clear hSurf hChi hNodupIn hNodupOut hDisj hPerm hAlphaNodup hsInLt hsInEq hsOutLt hsOutEq
      hAlphaIn hAlphaOut hSeamEdges hChordless hFans
      hPi_cast hPi_nat hCycGet_mem hCycGet_add_len hCycGet_shift_inj
      hIdx_none hIdx_some hIn_not_alpha hOut_not_alpha
    let P₁ : List (Fin n_cut) := [Fin.natAdd n ⟨0, Nat.zero_lt_succ k⟩]
    let P₂ : List (Fin n_cut) := (List.range (cyc_in.length - 1)).map fun r =>
      Fin.castAdd (k + 1) (cycGet cyc_in hIn ((s_in : ℤ) + ((r + 1 : ℕ) : ℤ)))
    let P₃ : List (Fin n_cut) := (List.finRange k).map fun i =>
      Fin.castAdd (k + 1) (alpha[i.val]'(by have := i.isLt; omega))
    let P₄ : List (Fin n_cut) := [Fin.castAdd (k + 1) (alpha[k]'(by omega))]
    let P₅ : List (Fin n_cut) := (List.range (cyc_out.length - 1)).map fun r =>
      Fin.castAdd (k + 1) (cycGet cyc_out.reverse hRev
        ((s_out : ℤ) + ((cyc_out.length - 1 - r : ℕ) : ℤ)))
    let P₆ : List (Fin n_cut) := (List.finRange k).map fun m =>
      Fin.natAdd n ⟨k - m.val, by have := m.isLt; omega⟩
    have hBdryDef : bdry_cut = P₁ ++ P₂ ++ P₃ ++ P₄ ++ P₅ ++ P₆ := rfl
    have hLen1 : P₁.length = 1 := rfl
    have hLen12 : (P₁ ++ P₂).length = M_in := by
      simp only [P₁, P₂, List.length_append, List.length_singleton, List.length_map,
        List.length_range]; omega
    have hLen123 : (P₁ ++ P₂ ++ P₃).length = M_in + k := by
      rw [List.length_append, hLen12]
      simp only [P₃, List.length_map, List.length_finRange]
    have hLen1234 : (P₁ ++ P₂ ++ P₃ ++ P₄).length = M_in + k + 1 := by
      rw [List.length_append, hLen123]; rfl
    have hLen12345 : (P₁ ++ P₂ ++ P₃ ++ P₄ ++ P₅).length = M_in + k + M_out := by
      rw [List.length_append, hLen1234]
      simp only [P₅, List.length_map, List.length_range]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      simp only [hBdryDef]
      rw [List.getElem_append_left (by rw [hLen12345]; omega)]
      rw [List.getElem_append_left (by rw [hLen1234]; omega)]
      rw [List.getElem_append_left (by rw [hLen123]; omega)]
      rw [List.getElem_append_left (by rw [hLen12]; omega)]
      rw [List.getElem_append_left (by rw [hLen1]; omega)]
      rfl
    · intro j hj1 hjLt hj
      simp only [hBdryDef]
      rw [List.getElem_append_left (by rw [hLen12345]; omega)]
      rw [List.getElem_append_left (by rw [hLen1234]; omega)]
      rw [List.getElem_append_left (by rw [hLen123]; omega)]
      rw [List.getElem_append_left (by rw [hLen12]; omega)]
      rw [List.getElem_append_right (by rw [hLen1]; omega)]
      simp only [hLen1, P₂, List.getElem_map, List.getElem_range]
      have hadd : j - 1 + 1 = j := by omega
      simp only [hadd]
    · intro i hi hidx
      simp only [hBdryDef]
      rw [List.getElem_append_left (by rw [hLen12345]; omega)]
      rw [List.getElem_append_left (by rw [hLen1234]; omega)]
      by_cases hiLt : i < k
      · rw [List.getElem_append_left (by rw [hLen123]; omega)]
        rw [List.getElem_append_right (by rw [hLen12]; omega)]
        simp only [hLen12, Nat.add_sub_cancel_left, P₃, List.getElem_map, List.getElem_finRange,
          Fin.val_cast]
      · rw [List.getElem_append_right (by rw [hLen123]; omega)]
        have hiEq : i = k := by omega
        simp only [P₄, List.getElem_singleton, hiEq]
    · intro idx hLo hHi hidx
      simp only [hBdryDef]
      rw [List.getElem_append_left (by rw [hLen12345]; omega)]
      rw [List.getElem_append_right (by rw [hLen1234]; omega)]
      simp only [hLen1234, P₅, List.getElem_map, List.getElem_range]
      have hsub : cyc_out.length - 1 - (idx - (M_in + k + 1)) = M_in + k + M_out - idx := by omega
      simp only [hsub]
    · intro m hm hidx
      simp only [hBdryDef]
      rw [List.getElem_append_right (by rw [hLen12345]; omega)]
      simp only [hLen12345, Nat.add_sub_cancel_left, P₆, List.getElem_map, List.getElem_finRange,
        Fin.val_cast]

  obtain ⟨hBdry_0, hBdry_in, hBdry_mid, hBdry_out, hBdry_ret⟩ := hLookup

  have hS1 :
      bdry_cut.Nodup ∧
      (∀ j : ℕ, ∀ hj : j ≤ M_in,
        π_cut (bdry_cut[j]'(by omega)) = cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ))) ∧
      (∀ j : ℕ, ∀ hj : j ≤ M_out,
        π_cut (bdry_cut[M_in + k + M_out - j]'(by omega)) =
          cycGet cyc_out.reverse hRev ((s_out : ℤ) + (j : ℤ))) ∧
      (∀ i : ℕ, ∀ hi : i ≤ k,
        π_cut (bdry_cut[(L - i) % L]'(by
          rw [hLen, ← hMin_eq, ← hMout_eq, ← hL_eq]
          exact Nat.mod_lt _ (by omega))) =
          π_cut (bdry_cut[M_in + i]'(by omega))) := by
    clear hSurf hChi hPerm hSeamEdges hChordless hFans hIdx_none hIdx_some
    have hInMap : ∀ j : ℕ, ∀ hj : j ≤ M_in,
        π_cut (bdry_cut[j]'(by omega)) = cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ)) := by
      intro j hj
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjPos
      · rw [hBdry_0, hPi_nat]
        simpa only [Nat.cast_zero, add_zero] using hsInEq.symm
      · rcases lt_or_eq_of_le hj with hjLt | rfl
        · rw [hBdry_in j hjPos hjLt, hPi_cast]
        · have hM0 : bdry_cut[M_in]'(by omega) = bdry_cut[M_in + 0]'(by omega) := rfl
          rw [hM0, hBdry_mid 0 (Nat.zero_le k), hPi_cast, hMin_eq,
              hCycGet_add_len cyc_in hIn (s_in : ℤ)]
          exact hsInEq.symm

    have hOutMap : ∀ j : ℕ, ∀ hj : j ≤ M_out,
        π_cut (bdry_cut[M_in + k + M_out - j]'(by omega)) =
          cycGet cyc_out.reverse hRev ((s_out : ℤ) + (j : ℤ)) := by
      intro j hj
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjPos
      · have hIdx0 : bdry_cut[M_in + k + M_out - 0]'(by omega) =
            bdry_cut[M_in + k + M_out + 0]'(by omega) := rfl
        rw [hIdx0, hBdry_ret 0 hk, hPi_nat]
        simpa only [Nat.sub_zero, Nat.cast_zero, add_zero] using hsOutEq.symm
      · rcases lt_or_eq_of_le hj with hjLt | rfl
        · rw [hBdry_out (M_in + k + M_out - j) (by omega) (by omega), hPi_cast]
          have hsub : M_in + k + M_out - (M_in + k + M_out - j) = j := by omega
          simp only [hsub]
        · have hIdxM : bdry_cut[M_in + k + M_out - M_out]'(by omega) =
              bdry_cut[M_in + k]'(by omega) := by congr 1; omega
          rw [hIdxM, hBdry_mid k le_rfl, hPi_cast]
          have hLenRev : (M_out : ℤ) = (cyc_out.reverse.length : ℤ) := by
            simp only [hMout_eq, List.length_reverse]
          rw [hLenRev, hCycGet_add_len cyc_out.reverse hRev (s_out : ℤ)]
          exact hsOutEq.symm

    have hCutPair : ∀ i : ℕ, ∀ hi : i ≤ k,
        π_cut (bdry_cut[(L - i) % L]'(by
          rw [hLen, ← hMin_eq, ← hMout_eq, ← hL_eq]
          exact Nat.mod_lt _ (by omega))) =
          π_cut (bdry_cut[M_in + i]'(by omega)) := by
      intro i hi
      rw [hBdry_mid i hi, hPi_cast]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hiPos
      · have hMod0 : (L - 0) % L = 0 := by simp only [Nat.sub_zero, Nat.mod_self]
        have hEqIdx : bdry_cut[(L - 0) % L]'(by
            rw [hLen, ← hMin_eq, ← hMout_eq, ← hL_eq]
            exact Nat.mod_lt _ (by omega)) = bdry_cut[0]'(by omega) := by
          simp only [hMod0]
        rw [hEqIdx, hBdry_0, hPi_nat]
      · have hLt : L - i < L := by omega
        have hMod : (L - i) % L = M_in + k + M_out + (k - i) := by
          rw [Nat.mod_eq_of_lt hLt]; omega
        have hEqIdx : bdry_cut[(L - i) % L]'(by
            rw [hLen, ← hMin_eq, ← hMout_eq, ← hL_eq]
            exact Nat.mod_lt _ (by omega)) =
            bdry_cut[M_in + k + M_out + (k - i)]'(by omega) := by
          simp only [hMod]
        rw [hEqIdx, hBdry_ret (k - i) (by omega), hPi_nat]
        have hkk : k - (k - i) = i := by omega
        simp only [hkk]

    have hValClass : ∀ (x : ℕ) (hx : x < bdry_cut.length),
        (x = 0 → (bdry_cut[x]'hx).val = n) ∧
        (1 ≤ x ∧ x < M_in + k + M_out → (bdry_cut[x]'hx).val < n) ∧
        (M_in + k + M_out ≤ x → (bdry_cut[x]'hx).val = n + (k - (x - (M_in + k + M_out)))) := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩
      · intro hx0; subst hx0; rw [hBdry_0]; simp only [Fin.val_natAdd, add_zero]
      · rintro ⟨hx1, hxLt⟩
        by_cases h1 : x < M_in
        · rw [hBdry_in x hx1 h1]; simp only [Fin.val_castAdd]; exact Fin.isLt _
        · by_cases h2 : x ≤ M_in + k
          · have hEqX : bdry_cut[x]'hx = bdry_cut[M_in + (x - M_in)]'(by omega) := by
              congr 1; omega
            rw [hEqX, hBdry_mid (x - M_in) (by omega)]
            simp only [Fin.val_castAdd]; exact Fin.isLt _
          · rw [hBdry_out x (by omega) hxLt]; simp only [Fin.val_castAdd]; exact Fin.isLt _
      · intro hxGe
        have hEqX : bdry_cut[x]'hx =
            bdry_cut[M_in + k + M_out + (x - (M_in + k + M_out))]'(by omega) := by
          congr 1; omega
        rw [hEqX, hBdry_ret (x - (M_in + k + M_out)) (by omega)]
        simp only [Fin.val_natAdd]

    have hBdryNodup : bdry_cut.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro p q hpq
      have hp := p.isLt
      have hq := q.isLt
      have hValEq : (bdry_cut[p.val]'hp).val = (bdry_cut[q.val]'hq).val :=
        congr_arg Fin.val hpq
      have hCp := hValClass p.val hp
      have hCq := hValClass q.val hq
      by_cases hp0 : p.val = 0
      · by_cases hq0 : q.val = 0
        · exact Fin.ext (hp0.trans hq0.symm)
        · exfalso
          by_cases hqHi : M_in + k + M_out ≤ q.val
          · have hv1 := hCp.1 hp0; have hv2 := hCq.2.2 hqHi; omega
          · have hv1 := hCp.1 hp0; have hv2 := hCq.2.1 ⟨by omega, by omega⟩; omega
      · by_cases hpHi : M_in + k + M_out ≤ p.val
        · by_cases hq0 : q.val = 0
          · exfalso; have hv1 := hCp.2.2 hpHi; have hv2 := hCq.1 hq0; omega
          · by_cases hqHi : M_in + k + M_out ≤ q.val
            · have hv1 := hCp.2.2 hpHi; have hv2 := hCq.2.2 hqHi; exact Fin.ext (by omega)
            · exfalso; have hv1 := hCp.2.2 hpHi; have hv2 := hCq.2.1 ⟨by omega, by omega⟩; omega
        · by_cases hq0 : q.val = 0
          · exfalso; have hv1 := hCp.2.1 ⟨by omega, by omega⟩; have hv2 := hCq.1 hq0; omega
          · by_cases hqHi : M_in + k + M_out ≤ q.val
            · exfalso; have hv1 := hCp.2.1 ⟨by omega, by omega⟩; have hv2 := hCq.2.2 hqHi; omega
            · have hPiEq : π_cut (bdry_cut[p.val]'hp) = π_cut (bdry_cut[q.val]'hq) :=
                congr_arg π_cut hpq
              by_cases hp1 : p.val < M_in
              · have hpPi : π_cut (bdry_cut[p.val]'hp) =
                    cycGet cyc_in hIn ((s_in : ℤ) + (p.val : ℤ)) := hInMap p.val (le_of_lt hp1)
                have hpNotA : π_cut (bdry_cut[p.val]'hp) ∉ alpha :=
                  hpPi ▸ hIn_not_alpha p.val (by omega) hp1
                have hpInCyc : π_cut (bdry_cut[p.val]'hp) ∈ cyc_in :=
                  hpPi ▸ hCycGet_mem cyc_in hIn _
                by_cases hq1 : q.val < M_in
                · have hqPi : π_cut (bdry_cut[q.val]'hq) =
                      cycGet cyc_in hIn ((s_in : ℤ) + (q.val : ℤ)) := hInMap q.val (le_of_lt hq1)
                  rw [hpPi, hqPi] at hPiEq
                  exact Fin.ext (hCycGet_shift_inj cyc_in hIn hNodupIn (s_in : ℤ)
                    (by omega) (by omega) hPiEq)
                · exfalso
                  by_cases hq2 : q.val ≤ M_in + k
                  · have hqEq : bdry_cut[q.val]'hq =
                        bdry_cut[M_in + (q.val - M_in)]'(by omega) := by congr 1; omega
                    rw [hqEq, hBdry_mid (q.val - M_in) (by omega), hPi_cast] at hPiEq
                    exact hpNotA (hPiEq ▸ List.getElem_mem _)
                  · rw [hBdry_out q.val (by omega) (by omega), hPi_cast] at hPiEq
                    have hqInOut : π_cut (bdry_cut[p.val]'hp) ∈ cyc_out :=
                      hPiEq ▸ List.mem_reverse.mp (hCycGet_mem cyc_out.reverse hRev _)
                    exact Set.disjoint_left.mp hDisj hpInCyc hqInOut
              · by_cases hp2 : p.val ≤ M_in + k
                · have hpEq : bdry_cut[p.val]'hp =
                      bdry_cut[M_in + (p.val - M_in)]'(by omega) := by congr 1; omega
                  have hpPi : π_cut (bdry_cut[p.val]'hp) = alpha[p.val - M_in]'(by omega) := by
                    rw [hpEq, hBdry_mid (p.val - M_in) (by omega), hPi_cast]
                  have hpInA : π_cut (bdry_cut[p.val]'hp) ∈ alpha := hpPi ▸ List.getElem_mem _
                  by_cases hq1 : q.val < M_in
                  · exfalso
                    have hqPi := hInMap q.val (le_of_lt hq1)
                    exact hIn_not_alpha q.val (by omega) hq1 (hqPi ▸ hPiEq ▸ hpInA)
                  · by_cases hq2 : q.val ≤ M_in + k
                    · have hqEq : bdry_cut[q.val]'hq =
                          bdry_cut[M_in + (q.val - M_in)]'(by omega) := by congr 1; omega
                      have hqPi : π_cut (bdry_cut[q.val]'hq) = alpha[q.val - M_in]'(by omega) := by
                        rw [hqEq, hBdry_mid (q.val - M_in) (by omega), hPi_cast]
                      rw [hpPi, hqPi] at hPiEq
                      have hSubEq := (List.Nodup.getElem_inj_iff hAlphaNodup).mp hPiEq
                      exact Fin.ext (by omega)
                    · exfalso
                      rw [hBdry_out q.val (by omega) (by omega), hPi_cast] at hPiEq
                      exact hOut_not_alpha (M_in + k + M_out - q.val) (by omega) (by omega)
                        (hPiEq ▸ hpInA)
                · have hpPi : π_cut (bdry_cut[p.val]'hp) =
                      cycGet cyc_out.reverse hRev
                        ((s_out : ℤ) + ((M_in + k + M_out - p.val : ℕ) : ℤ)) := by
                    rw [hBdry_out p.val (by omega) (by omega), hPi_cast]
                  have hpNotA : π_cut (bdry_cut[p.val]'hp) ∉ alpha :=
                    hpPi ▸ hOut_not_alpha (M_in + k + M_out - p.val) (by omega) (by omega)
                  have hpInOut : π_cut (bdry_cut[p.val]'hp) ∈ cyc_out :=
                    hpPi ▸ List.mem_reverse.mp (hCycGet_mem cyc_out.reverse hRev _)
                  by_cases hq1 : q.val < M_in
                  · exfalso
                    have hqPi := hInMap q.val (le_of_lt hq1)
                    have hqInCyc : π_cut (bdry_cut[p.val]'hp) ∈ cyc_in :=
                      hPiEq ▸ hqPi ▸ hCycGet_mem cyc_in hIn _
                    exact Set.disjoint_left.mp hDisj hqInCyc hpInOut
                  · by_cases hq2 : q.val ≤ M_in + k
                    · exfalso
                      have hqEq : bdry_cut[q.val]'hq =
                          bdry_cut[M_in + (q.val - M_in)]'(by omega) := by congr 1; omega
                      rw [hqEq, hBdry_mid (q.val - M_in) (by omega), hPi_cast] at hPiEq
                      exact hpNotA (hPiEq ▸ List.getElem_mem _)
                    · have hqPi : π_cut (bdry_cut[q.val]'hq) =
                          cycGet cyc_out.reverse hRev
                            ((s_out : ℤ) + ((M_in + k + M_out - q.val : ℕ) : ℤ)) := by
                        rw [hBdry_out q.val (by omega) (by omega), hPi_cast]
                      rw [hpPi, hqPi] at hPiEq
                      have hpRevLt : M_in + k + M_out - p.val < cyc_out.reverse.length := by
                        rw [cyc_out.length_reverse]; omega
                      have hqRevLt : M_in + k + M_out - q.val < cyc_out.reverse.length := by
                        rw [cyc_out.length_reverse]; omega
                      have hSubEq :=
                        hCycGet_shift_inj cyc_out.reverse hRev
                          (List.nodup_reverse.mpr hNodupOut) (s_out : ℤ) hpRevLt hqRevLt hPiEq
                      exact Fin.ext (by omega)

    exact ⟨hBdryNodup, hInMap, hOutMap, hCutPair⟩

  let liftE : Fin n × Fin n → Fin n_cut × Fin n_cut := fun e =>
    match alphaIdxOpt e.1, alphaIdxOpt e.2 with
    | none, none =>
        (Fin.castAdd (k + 1) e.1, Fin.castAdd (k + 1) e.2)
    | some i, none =>
        (if e.2 ∈ minusVerts i then Fin.natAdd n i else Fin.castAdd (k + 1) e.1,
         Fin.castAdd (k + 1) e.2)
    | none, some j =>
        (Fin.castAdd (k + 1) e.1,
         if e.1 ∈ minusVerts j then Fin.natAdd n j else Fin.castAdd (k + 1) e.2)
    | some i, some j =>
        if i.val < j.val then
          (Fin.castAdd (k + 1) e.1, Fin.castAdd (k + 1) e.2)
        else
          (Fin.natAdd n i, Fin.natAdd n j)

  let plusCut : List (Fin n × Fin n) :=
    (List.finRange k).map fun i =>
      (alpha[i.val]'(by have := i.isLt; omega),
       alpha[i.val + 1]'(by have := i.isLt; omega))
  let minusCut : List (Fin n × Fin n) :=
    (List.finRange k).map fun m =>
      (alpha[k - m.val]'(by have := m.isLt; omega),
       alpha[k - 1 - m.val]'(by have := m.isLt; omega))
  let cutOrig : List (Fin n × Fin n) := plusCut ++ minusCut

  have hPerm_s2 : (combBdryEdges tris_cut).Perm ((combBdryEdges tris ++ cutOrig).map liftE) := by
    clear hChi h3In h3Out hNodupIn hNodupOut hDisj hLen
      hMin_eq hMout_eq hL_eq
      hsInLt hsInEq hsOutLt hsOutEq
      hCycGet_mem hCycGet_add_len hCycGet_shift_inj hIn_not_alpha hOut_not_alpha
      hBdry_0 hBdry_in hBdry_mid hBdry_out hBdry_ret hS1
    have hDirNodup : (combDirEdges tris).Nodup := hSurf.2.2.1
    have hTriNe : ∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := hSurf.2.2.2.1

    have hLift_pi : ∀ e : Fin n × Fin n, (π_cut (liftE e).1, π_cut (liftE e).2) = e := by
      rintro ⟨x, y⟩
      dsimp only [liftE]
      cases hx : alphaIdxOpt x <;> cases hy : alphaIdxOpt y <;> dsimp only
      · rw [hPi_cast, hPi_cast]
      · rename_i j
        have hj := (hIdx_some y j).mp hy
        split_ifs <;> simp only [hPi_cast, hPi_nat, hj]
      · rename_i i
        have hi := (hIdx_some x i).mp hx
        split_ifs <;> simp only [hPi_cast, hPi_nat, hi]
      · rename_i i j
        have hi := (hIdx_some x i).mp hx
        have hj := (hIdx_some y j).mp hy
        split_ifs <;> simp only [hPi_cast, hPi_nat, hi, hj]

    have hLift_swap : ∀ x y : Fin n, ¬ (x ∈ alpha ∧ y ∈ alpha) →
        liftE (y, x) = ((liftE (x, y)).2, (liftE (x, y)).1) := by
      intro x y hNotBoth
      dsimp only [liftE]
      cases hx : alphaIdxOpt x with
      | none =>
          cases hy : alphaIdxOpt y <;> rfl
      | some i =>
          cases hy : alphaIdxOpt y with
          | none => rfl
          | some j =>
              exfalso
              exact hNotBoth ⟨(hIdx_some x i).mp hx ▸ List.getElem_mem _,
                              (hIdx_some y j).mp hy ▸ List.getElem_mem _⟩

    have hCorner_not_alpha : ∀ (v : Fin n) (arr : Fin n × Fin n), v ∉ alpha →
        slitCorner alpha hk_len minusVerts v arr = Fin.castAdd (k + 1) v := by
      intro v arr hv
      unfold slitCorner
      have hNone : (List.finRange (k + 1)).find? (fun i =>
          decide (alpha[i.val]'(by have := i.isLt; omega) = v ∧
            arr ∈ combLinFanArrows (minusVerts i))) = none := by
        rw [List.find?_eq_none]
        intro i _ hDec
        simp only [decide_eq_true_eq] at hDec
        exact hv (hDec.1 ▸ List.getElem_mem _)
      rw [hNone]

    have hCorner_alpha : ∀ (i : Fin (k + 1)) (arr : Fin n × Fin n),
        slitCorner alpha hk_len minusVerts (alpha[i.val]'(by have := i.isLt; omega)) arr =
          if arr ∈ combLinFanArrows (minusVerts i) then Fin.natAdd n i
          else Fin.castAdd (k + 1) (alpha[i.val]'(by have := i.isLt; omega)) := by
      intro i arr
      unfold slitCorner
      by_cases hMem : arr ∈ combLinFanArrows (minusVerts i)
      · rw [if_pos hMem]
        cases hFind : (List.finRange (k + 1)).find? (fun i' =>
            decide (alpha[i'.val]'(by have := i'.isLt; omega) =
              alpha[i.val]'(by have := i.isLt; omega) ∧
              arr ∈ combLinFanArrows (minusVerts i'))) with
        | none =>
            exfalso
            have hAll := (List.find?_eq_none.mp hFind) i (List.mem_finRange i)
            simp only [decide_eq_true_eq] at hAll
            exact hAll ⟨trivial, hMem⟩
        | some i' =>
            have hp := List.find?_some hFind
            simp only [decide_eq_true_eq] at hp
            have hEqVal : i'.val = i.val := (List.Nodup.getElem_inj_iff hAlphaNodup).mp hp.1
            exact congr_arg (Fin.natAdd n) (Fin.ext hEqVal)
      · rw [if_neg hMem]
        have hNone : (List.finRange (k + 1)).find? (fun i' =>
            decide (alpha[i'.val]'(by have := i'.isLt; omega) =
              alpha[i.val]'(by have := i.isLt; omega) ∧
              arr ∈ combLinFanArrows (minusVerts i'))) = none := by
          rw [List.find?_eq_none]
          intro i' _ hDec
          simp only [decide_eq_true_eq] at hDec
          have hEq : i' = i := Fin.ext ((List.Nodup.getElem_inj_iff hAlphaNodup).mp hDec.1)
          exact hMem (hEq ▸ hDec.2)
        rw [hNone]

    have hFan_mem : ∀ {us : List (Fin n)} {a b : Fin n},
        (a, b) ∈ combLinFanArrows us → a ∈ us ∧ b ∈ us := by
      intro us a b hMem
      simp only [combLinFanArrows, List.mem_map] at hMem
      rcases hMem with ⟨q, _, hEq⟩
      rw [Prod.mk.injEq] at hEq
      exact ⟨hEq.1 ▸ List.getElem_mem _, hEq.2 ▸ List.getElem_mem _⟩

    have hFan_not_first : ∀ {us : List (Fin n)} (hNodup : us.Nodup) (hPos : 0 < us.length)
        (a : Fin n), (a, us[0]'hPos) ∉ combLinFanArrows us := by
      intro us hNodup hPos a hMem
      simp only [combLinFanArrows, List.mem_map] at hMem
      rcases hMem with ⟨q, _, hEq⟩
      have h2 : us[q.val + 1]'(Nat.add_lt_of_lt_sub q.isLt) = us[0]'hPos := (Prod.mk.inj hEq).2
      have hIdx := (List.Nodup.getElem_inj_iff hNodup).mp h2
      omega

    have hFan_not_last : ∀ {us : List (Fin n)} (hNodup : us.Nodup) (hPos : 0 < us.length)
        (b : Fin n),
        (us[us.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one), b) ∉ combLinFanArrows us := by
      intro us hNodup hPos b hMem
      simp only [combLinFanArrows, List.mem_map] at hMem
      rcases hMem with ⟨q, _, hEq⟩
      have h1 : us[q.val]'(Nat.lt_of_lt_of_le q.isLt (Nat.sub_le _ _)) =
          us[us.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one) := (Prod.mk.inj hEq).1
      have hIdx := (List.Nodup.getElem_inj_iff hNodup).mp h1
      have hqLt := q.isLt
      omega

    have hLink_shift : ∀ {t : CombTri n}, t ∈ tris → ∀ {x y z : Fin n},
        ((x, y, z) = (t.1, t.2.1, t.2.2) ∨
         (x, y, z) = (t.2.1, t.2.2, t.1) ∨
         (x, y, z) = (t.2.2, t.1, t.2.1)) →
        x ≠ y ∧ x ∈ combTriFinset t ∧ y ∈ combTriFinset t ∧
        (y, z) ∈ combLinkArrows tris x := by
      intro t ht x y z hCyc
      obtain ⟨h12, h23, h31⟩ := hTriNe t ht
      rcases hCyc with hEq | hEq | hEq
      · rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
        refine ⟨h12, by simp [combTriFinset], by simp [combTriFinset], ?_⟩
        exact List.mem_filterMap.mpr ⟨t, ht, by simp⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
        refine ⟨h23, by simp [combTriFinset], by simp [combTriFinset], ?_⟩
        exact List.mem_filterMap.mpr ⟨t, ht, by simp [Ne.symm h12]⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
        refine ⟨h31, by simp [combTriFinset], by simp [combTriFinset], ?_⟩
        exact List.mem_filterMap.mpr ⟨t, ht, by simp [h31, Ne.symm h23]⟩

    have hCorner_pair : ∀ {t : CombTri n}, t ∈ tris → ∀ {x y z : Fin n},
        ((x, y, z) = (t.1, t.2.1, t.2.2) ∨
         (x, y, z) = (t.2.1, t.2.2, t.1) ∨
         (x, y, z) = (t.2.2, t.1, t.2.1)) →
        (slitCorner alpha hk_len minusVerts x (y, z),
         slitCorner alpha hk_len minusVerts y (z, x)) = liftE (x, y) := by
      intro t ht x y z hCyc
      have hCyc2 : (y, z, x) = (t.1, t.2.1, t.2.2) ∨
          (y, z, x) = (t.2.1, t.2.2, t.1) ∨
          (y, z, x) = (t.2.2, t.1, t.2.1) := by
        rcases hCyc with h1 | h2 | h3
        · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
          rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl rfl)
        · rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
          rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr rfl)
        · rcases Prod.mk.inj h3 with ⟨rfl, h3'⟩
          rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
          exact Or.inl rfl
      obtain ⟨hxy, hxTri, hyTri, hLinkX⟩ := hLink_shift ht hCyc
      obtain ⟨_, _, _, hLinkY⟩ := hLink_shift ht hCyc2
      dsimp only [liftE]
      cases hx : alphaIdxOpt x <;> cases hy : alphaIdxOpt y <;> dsimp only
      · rw [hCorner_not_alpha x (y, z) ((hIdx_none x).mp hx),
            hCorner_not_alpha y (z, x) ((hIdx_none y).mp hy)]
      · rename_i j
        have hxNot := (hIdx_none x).mp hx
        have hyEq := (hIdx_some y j).mp hy
        rw [hCorner_not_alpha x (y, z) hxNot]
        obtain ⟨_, _, _, _, _, _, hPermJ, hDisjJ, _, _, _⟩ := hFans j
        have hCornerY : slitCorner alpha hk_len minusVerts y (z, x) =
            if (z, x) ∈ combLinFanArrows (minusVerts j) then Fin.natAdd n j
            else Fin.castAdd (k + 1) y := by
          simpa only [hyEq] using hCorner_alpha j (z, x)
        rw [hCornerY]
        have hIff : (z, x) ∈ combLinFanArrows (minusVerts j) ↔ x ∈ minusVerts j := by
          constructor
          · intro hM; exact (hFan_mem hM).2
          · intro hxM
            rcases List.mem_append.mp (hPermJ.mem_iff.mp (hyEq ▸ hLinkY)) with hP | hM
            · exfalso; exact hDisjJ x hxNot ⟨(hFan_mem hP).2, hxM⟩
            · exact hM
        by_cases hxM : x ∈ minusVerts j
        · rw [if_pos (hIff.mpr hxM), if_pos hxM]
        · rw [if_neg (fun h => hxM (hIff.mp h)), if_neg hxM]
      · rename_i i
        have hxEq := (hIdx_some x i).mp hx
        have hyNot := (hIdx_none y).mp hy
        rw [hCorner_not_alpha y (z, x) hyNot]
        obtain ⟨_, _, _, _, _, _, hPermI, hDisjI, _, _, _⟩ := hFans i
        have hCornerX : slitCorner alpha hk_len minusVerts x (y, z) =
            if (y, z) ∈ combLinFanArrows (minusVerts i) then Fin.natAdd n i
            else Fin.castAdd (k + 1) x := by
          simpa only [hxEq] using hCorner_alpha i (y, z)
        rw [hCornerX]
        have hIff : (y, z) ∈ combLinFanArrows (minusVerts i) ↔ y ∈ minusVerts i := by
          constructor
          · intro hM; exact (hFan_mem hM).1
          · intro hyM
            rcases List.mem_append.mp (hPermI.mem_iff.mp (hxEq ▸ hLinkX)) with hP | hM
            · exfalso; exact hDisjI y hyNot ⟨(hFan_mem hP).1, hyM⟩
            · exact hM
        by_cases hyM : y ∈ minusVerts i
        · rw [if_pos (hIff.mpr hyM), if_pos hyM]
        · rw [if_neg (fun h => hyM (hIff.mp h)), if_neg hyM]
      · rename_i i j
        have hxEq := (hIdx_some x i).mp hx
        have hyEq := (hIdx_some y j).mp hy
        have hij_ne : i.val ≠ j.val := fun hEqVal =>
          hxy (hxEq.symm.trans ((Fin.ext hEqVal) ▸ hyEq))
        have hNotIJ2 : ¬ (i.val + 2 ≤ j.val) := fun h2 =>
          hChordless i j h2 t ht ⟨hxEq.symm ▸ hxTri, hyEq.symm ▸ hyTri⟩
        have hNotJI2 : ¬ (j.val + 2 ≤ i.val) := fun h2 =>
          hChordless j i h2 t ht ⟨hyEq.symm ▸ hyTri, hxEq.symm ▸ hxTri⟩
        have hCornerX : slitCorner alpha hk_len minusVerts x (y, z) =
            if (y, z) ∈ combLinFanArrows (minusVerts i) then Fin.natAdd n i
            else Fin.castAdd (k + 1) x := by
          simpa only [hxEq] using hCorner_alpha i (y, z)
        have hCornerY : slitCorner alpha hk_len minusVerts y (z, x) =
            if (z, x) ∈ combLinFanArrows (minusVerts j) then Fin.natAdd n j
            else Fin.castAdd (k + 1) y := by
          simpa only [hyEq] using hCorner_alpha j (z, x)
        rw [hCornerX, hCornerY]
        obtain ⟨hpLenI, hpNodupI, _, hmLenI, hmNodupI, _, hPermI, _, hEnd0I, hEndMidI, hEndKI⟩ := hFans i
        obtain ⟨hpLenJ, hpNodupJ, _, hmLenJ, hmNodupJ, _, hPermJ, _, hEnd0J, hEndMidJ, hEndKJ⟩ := hFans j
        have hpPosI : 0 < (plusVerts i).length := by omega
        have hmPosI : 0 < (minusVerts i).length := by omega
        have hpPosJ : 0 < (plusVerts j).length := by omega
        have hmPosJ : 0 < (minusVerts j).length := by omega
        by_cases hlt : i.val < j.val
        · have hjSucc : j.val = i.val + 1 := by omega
          have hiLtK : i.val < k := by have := j.isLt; omega
          have hjPos : 0 < j.val := by omega
          have hmLastI : (minusVerts i)[(minusVerts i).length - 1]'(Nat.sub_lt hmPosI Nat.zero_lt_one) = y := by
            by_cases hi0 : i.val = 0
            · have hE := (hEnd0I hi0 hk hpPosI hmPosI).2.2.2
              have hj1 : j.val = 1 := by omega
              exact hE.trans (by simp only [← hyEq, hj1])
            · have hE := (hEndMidI ⟨by omega, hiLtK⟩ hpPosI hmPosI).2.2.2
              exact hE.trans (by simp only [← hyEq, hjSucc])
          have hmFirstJ : (minusVerts j)[0]'hmPosJ = x := by
            by_cases hjK : j.val = k
            · have hE := (hEndKJ hjK hpPosJ hmPosJ).2.2.1
              have hiKm1 : i.val = k - 1 := by omega
              exact hE.trans (by simp only [← hxEq, hiKm1])
            · have hjLtK : j.val < k := by have := j.isLt; omega
              have hE := (hEndMidJ ⟨hjPos, hjLtK⟩ hpPosJ hmPosJ).2.2.1
              have hjSub : j.val - 1 = i.val := by omega
              exact hE.trans (by simp only [← hxEq, hjSub])
          rw [if_neg (hmLastI ▸ hFan_not_last hmNodupI hmPosI z),
              if_neg (hmFirstJ ▸ hFan_not_first hmNodupJ hmPosJ z),
              if_pos hlt]
        · have hiSucc : i.val = j.val + 1 := by omega
          have hjLtK : j.val < k := by have := i.isLt; omega
          have hiPos : 0 < i.val := by omega
          have hpLastI : (plusVerts i)[(plusVerts i).length - 1]'(Nat.sub_lt hpPosI Nat.zero_lt_one) = y := by
            by_cases hiK : i.val = k
            · have hE := (hEndKI hiK hpPosI hmPosI).2.1
              have hjKm1 : j.val = k - 1 := by omega
              exact hE.trans (by simp only [← hyEq, hjKm1])
            · have hiLtK : i.val < k := by have := i.isLt; omega
              have hE := (hEndMidI ⟨hiPos, hiLtK⟩ hpPosI hmPosI).2.1
              have hiSub : i.val - 1 = j.val := by omega
              exact hE.trans (by simp only [← hyEq, hiSub])
          have hpFirstJ : (plusVerts j)[0]'hpPosJ = x := by
            by_cases hj0 : j.val = 0
            · have hE := (hEnd0J hj0 hk hpPosJ hmPosJ).1
              have hi1 : i.val = 1 := by omega
              exact hE.trans (by simp only [← hxEq, hi1])
            · have hE := (hEndMidJ ⟨by omega, hjLtK⟩ hpPosJ hmPosJ).1
              exact hE.trans (by simp only [← hxEq, hiSucc])
          have hNotPI : (y, z) ∉ combLinFanArrows (plusVerts i) :=
            hpLastI ▸ hFan_not_last hpNodupI hpPosI z
          have hNotPJ : (z, x) ∉ combLinFanArrows (plusVerts j) :=
            hpFirstJ ▸ hFan_not_first hpNodupJ hpPosJ z
          have hInMI : (y, z) ∈ combLinFanArrows (minusVerts i) := by
            rcases List.mem_append.mp (hPermI.mem_iff.mp (hxEq ▸ hLinkX)) with hP | hM
            · exact absurd hP hNotPI
            · exact hM
          have hInMJ : (z, x) ∈ combLinFanArrows (minusVerts j) := by
            rcases List.mem_append.mp (hPermJ.mem_iff.mp (hyEq ▸ hLinkY)) with hP | hM
            · exact absurd hP hNotPJ
            · exact hM
          rw [if_pos hInMI, if_pos hInMJ, if_neg hlt]

    have hDirEdges_eq : combDirEdges tris_cut = (combDirEdges tris).map liftE := by
      dsimp only [combDirEdges, tris_cut, slitTris]
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun t ht => ?_
      simp only [List.map_cons, List.map_nil]
      rw [hCorner_pair ht (Or.inl rfl),
          hCorner_pair ht (Or.inr (Or.inl rfl)),
          hCorner_pair ht (Or.inr (Or.inr rfl))]

    let P_pred : Fin n × Fin n → Bool := fun e =>
      decide (((liftE e).2, (liftE e).1) ∉ (combDirEdges tris).map liftE)
    have hFilterEq : combBdryEdges tris_cut = ((combDirEdges tris).filter P_pred).map liftE := by
      unfold combBdryEdges
      rw [hDirEdges_eq, List.filter_map]
      rfl
    rw [hFilterEq]
    refine List.Perm.map liftE ?_
    have hNodupLHS : ((combDirEdges tris).filter P_pred).Nodup := hDirNodup.filter _
    have hNodupPlus : plusCut.Nodup := by
      refine (List.nodup_finRange k).map fun i₁ i₂ hEq => ?_
      exact Fin.ext ((List.Nodup.getElem_inj_iff hAlphaNodup).mp (Prod.mk.inj hEq).1)
    have hNodupMinus : minusCut.Nodup := by
      refine (List.nodup_finRange k).map fun m₁ m₂ hEq => ?_
      have hSub := (List.Nodup.getElem_inj_iff hAlphaNodup).mp (Prod.mk.inj hEq).1
      have hm1 := m₁.isLt; have hm2 := m₂.isLt
      exact Fin.ext (by omega)
    have hCutNodup : cutOrig.Nodup := by
      refine List.nodup_append.mpr ⟨hNodupPlus, hNodupMinus, ?_⟩
      rintro e heP _ heM rfl
      simp only [plusCut, List.mem_map] at heP
      simp only [minusCut, List.mem_map] at heM
      rcases heP with ⟨i, _, rfl⟩
      rcases heM with ⟨m, _, hEq⟩
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      have hiEq := (List.Nodup.getElem_inj_iff hAlphaNodup).mp h1
      have hi1Eq := (List.Nodup.getElem_inj_iff hAlphaNodup).mp h2
      omega
    have hCycEdge_mem : ∀ {C : List (Fin n)} {e : Fin n × Fin n},
        e ∈ cycEdgeList C → e.1 ∈ C ∧ e.2 ∈ C := by
      intro C e he
      simp only [cycEdgeList, List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      exact ⟨List.getElem_mem _, List.getElem_mem _⟩
    have hNodupRHS : (combBdryEdges tris ++ cutOrig).Nodup := by
      refine List.nodup_append.mpr ⟨hDirNodup.filter _, hCutNodup, ?_⟩
      rintro e heB _ heC rfl
      have heInOrOut : e ∈ cycEdgeList cyc_in ∨ e ∈ cycEdgeList cyc_out :=
        List.mem_append.mp (hPerm.mem_iff.mp heB)
      have heAlphaPair : ∃ (r s : Fin (k + 1)), r ≠ s ∧
          e = (alpha[r.val]'(by have := r.isLt; omega),
               alpha[s.val]'(by have := s.isLt; omega)) := by
        rcases List.mem_append.mp heC with heP | heM
        · simp only [plusCut, List.mem_map] at heP
          rcases heP with ⟨i, _, rfl⟩
          exact ⟨⟨i.val, by have := i.isLt; omega⟩,
                 ⟨i.val + 1, by have := i.isLt; omega⟩,
                 by intro h; have := Fin.mk.inj h; omega, rfl⟩
        · simp only [minusCut, List.mem_map] at heM
          rcases heM with ⟨m, _, rfl⟩
          exact ⟨⟨k - m.val, by have := m.isLt; omega⟩,
                 ⟨k - 1 - m.val, by have := m.isLt; omega⟩,
                 by intro h; have := Fin.mk.inj h; have := m.isLt; omega, rfl⟩
      rcases heAlphaPair with ⟨r, s, hrs, rfl⟩
      rcases heInOrOut with hInE | hOutE
      · obtain ⟨h1, h2⟩ := hCycEdge_mem hInE
        exact hrs (Fin.ext (((hAlphaIn r).mp h1).trans ((hAlphaIn s).mp h2).symm))
      · obtain ⟨h1, h2⟩ := hCycEdge_mem hOutE
        exact hrs (Fin.ext (((hAlphaOut r).mp h1).trans ((hAlphaOut s).mp h2).symm))
    rw [List.perm_ext_iff_of_nodup hNodupLHS hNodupRHS]
    intro e
    simp only [List.mem_filter, P_pred, decide_eq_true_eq, List.mem_append]
    constructor
    · rintro ⟨heDir, hNotMap⟩
      rcases e with ⟨x, y⟩
      by_cases hBoth : x ∈ alpha ∧ y ∈ alpha
      · right
        rcases List.mem_iff_getElem.mp hBoth.1 with ⟨ri, hri, hxi⟩
        rcases List.mem_iff_getElem.mp hBoth.2 with ⟨rj, hrj, hyj⟩
        let i : Fin (k + 1) := ⟨ri, by omega⟩
        let j : Fin (k + 1) := ⟨rj, by omega⟩
        simp only [combDirEdges, List.mem_flatMap] at heDir
        rcases heDir with ⟨t, ht, hMemT⟩
        have hCycT : (x, y, t.2.2) = (t.1, t.2.1, t.2.2) ∨
            (x, y, t.1) = (t.2.1, t.2.2, t.1) ∨
            (x, y, t.2.1) = (t.2.2, t.1, t.2.1) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemT
          rcases hMemT with h1 | h2 | h3
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact Or.inl rfl
          · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
          · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr rfl)
        have hProps : x ≠ y ∧ x ∈ combTriFinset t ∧ y ∈ combTriFinset t := by
          rcases hCycT with hc | hc | hc
          · obtain ⟨h1, h2, h3, _⟩ := hLink_shift ht (Or.inl hc); exact ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3, _⟩ := hLink_shift ht (Or.inr (Or.inl hc)); exact ⟨h1, h2, h3⟩
          · obtain ⟨h1, h2, h3, _⟩ := hLink_shift ht (Or.inr (Or.inr hc)); exact ⟨h1, h2, h3⟩
        obtain ⟨hxy, hxTri, hyTri⟩ := hProps
        have hij_ne : ri ≠ rj := fun h => hxy (hxi ▸ hyj ▸ by simp only [h])
        have hNotIJ2 : ¬ (ri + 2 ≤ rj) := fun h2 =>
          hChordless i j h2 t ht ⟨hxi ▸ hxTri, hyj ▸ hyTri⟩
        have hNotJI2 : ¬ (rj + 2 ≤ ri) := fun h2 =>
          hChordless j i h2 t ht ⟨hyj ▸ hyTri, hxi ▸ hxTri⟩
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · have hrj : rj = ri + 1 := by omega
          have hriK : ri < k := by omega
          exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨ri, hriK⟩, List.mem_finRange _,
            Prod.ext hxi (by simpa only [hrj] using hyj)⟩)
        · have hri : ri = rj + 1 := by omega
          have hrjK : rj < k := by omega
          let m : Fin k := ⟨k - 1 - rj, by omega⟩
          have hkm1 : k - m.val = ri := by dsimp only [m]; omega
          have hkm2 : k - 1 - m.val = rj := by dsimp only [m]; omega
          exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_finRange _,
            Prod.ext (by simpa only [hkm1] using hxi) (by simpa only [hkm2] using hyj)⟩)
      · left
        simp only [combBdryEdges, List.mem_filter, decide_eq_true_eq]
        refine ⟨heDir, fun hyx => hNotMap ?_⟩
        rw [← hLift_swap x y hBoth]
        exact List.mem_map_of_mem hyx
    · rintro (heB | heC)
      · simp only [combBdryEdges, List.mem_filter, decide_eq_true_eq] at heB
        refine ⟨heB.1, ?_⟩
        rintro hInMap'
        rcases List.mem_map.mp hInMap' with ⟨d, hdDir, hdEq⟩
        have hdSwap : d = (e.2, e.1) := by
          have h1 := (hLift_pi d).symm
          rw [hdEq] at h1
          have h2 := hLift_pi e
          exact h1.trans (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1)
        exact heB.2 (hdSwap ▸ hdDir)
      · rcases List.mem_append.mp heC with heP | heM
        · simp only [plusCut, List.mem_map] at heP
          rcases heP with ⟨i, _, rfl⟩
          refine ⟨(hSeamEdges i).1, ?_⟩
          intro hInMap'
          rcases List.mem_map.mp hInMap' with ⟨d, _, hdEq⟩
          have hd : d = (alpha[i.val + 1]'(by have := i.isLt; omega),
                         alpha[i.val]'(by have := i.isLt; omega)) := by
            have h1 := (hLift_pi d).symm
            rw [hdEq] at h1
            have h2 := hLift_pi (alpha[i.val]'(by have := i.isLt; omega),
                                 alpha[i.val + 1]'(by have := i.isLt; omega))
            exact h1.trans (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1)
          subst hd
          let i₀ : Fin (k + 1) := ⟨i.val, by have := i.isLt; omega⟩
          let i₁ : Fin (k + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
          have hI0 : alphaIdxOpt (alpha[i.val]'(by have := i.isLt; omega)) = some i₀ :=
            (hIdx_some _ i₀).mpr rfl
          have hI1 : alphaIdxOpt (alpha[i.val + 1]'(by have := i.isLt; omega)) = some i₁ :=
            (hIdx_some _ i₁).mpr rfl
          have hFstEq : (liftE (alpha[i.val + 1]'(by have := i.isLt; omega),
                                alpha[i.val]'(by have := i.isLt; omega))).1.val =
              (liftE (alpha[i.val]'(by have := i.isLt; omega),
                      alpha[i.val + 1]'(by have := i.isLt; omega))).2.val :=
            congr_arg Fin.val (Prod.mk.inj hdEq).1
          dsimp only [liftE] at hFstEq
          rw [hI1, hI0] at hFstEq
          dsimp only at hFstEq
          have hlt01 : i₀.val < i₁.val := by dsimp only [i₀, i₁]; omega
          have hnlt10 : ¬ (i₁.val < i₀.val) := by dsimp only [i₀, i₁]; omega
          rw [if_neg hnlt10, if_pos hlt01] at hFstEq
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hFstEq
          have hltN := (alpha[i.val + 1]'(by have := i.isLt; omega)).isLt
          omega
        · simp only [minusCut, List.mem_map] at heM
          rcases heM with ⟨m, _, rfl⟩
          let j : Fin k := ⟨k - 1 - m.val, by have := m.isLt; omega⟩
          have hj1 : j.val + 1 = k - m.val := by dsimp only [j]; have := m.isLt; omega
          have heDir : (alpha[k - m.val]'(by have := m.isLt; omega),
                        alpha[k - 1 - m.val]'(by have := m.isLt; omega)) ∈ combDirEdges tris := by
            simpa only [hj1] using (hSeamEdges j).2
          refine ⟨heDir, ?_⟩
          intro hInMap'
          rcases List.mem_map.mp hInMap' with ⟨d, _, hdEq⟩
          have hd : d = (alpha[k - 1 - m.val]'(by have := m.isLt; omega),
                         alpha[k - m.val]'(by have := m.isLt; omega)) := by
            have h1 := (hLift_pi d).symm
            rw [hdEq] at h1
            have h2 := hLift_pi (alpha[k - m.val]'(by have := m.isLt; omega),
                                 alpha[k - 1 - m.val]'(by have := m.isLt; omega))
            exact h1.trans (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1)
          subst hd
          let i₀ : Fin (k + 1) := ⟨k - 1 - m.val, by have := m.isLt; omega⟩
          let i₁ : Fin (k + 1) := ⟨k - m.val, by have := m.isLt; omega⟩
          have hI0 : alphaIdxOpt (alpha[k - 1 - m.val]'(by have := m.isLt; omega)) = some i₀ :=
            (hIdx_some _ i₀).mpr rfl
          have hI1 : alphaIdxOpt (alpha[k - m.val]'(by have := m.isLt; omega)) = some i₁ :=
            (hIdx_some _ i₁).mpr rfl
          have hFstEq : (liftE (alpha[k - 1 - m.val]'(by have := m.isLt; omega),
                                alpha[k - m.val]'(by have := m.isLt; omega))).1.val =
              (liftE (alpha[k - m.val]'(by have := m.isLt; omega),
                      alpha[k - 1 - m.val]'(by have := m.isLt; omega))).2.val :=
            congr_arg Fin.val (Prod.mk.inj hdEq).1
          dsimp only [liftE] at hFstEq
          rw [hI0, hI1] at hFstEq
          dsimp only at hFstEq
          have hlt01 : i₀.val < i₁.val := by dsimp only [i₀, i₁]; have := m.isLt; omega
          have hnlt10 : ¬ (i₁.val < i₀.val) := by dsimp only [i₀, i₁]; omega
          rw [if_pos hlt01, if_neg hnlt10] at hFstEq
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hFstEq
          have hltN := (alpha[k - 1 - m.val]'(by have := m.isLt; omega)).isLt
          omega

  have hPerm_s3 :
      ((cycEdgeList cyc_in ++ cycEdgeList cyc_out ++ cutOrig).map liftE).Perm
        (cycEdgeList bdry_cut) := by
    clear hSurf hChi hDisj hPerm hSeamEdges hChordless
      hPi_cast hPi_nat hS1 hPerm_s2
    have hPerm_shifted : ∀ (C : List (Fin n)) (hC : 0 < C.length),
        C.Nodup → ∀ s : ℤ,
        (cycEdgeList C).Perm ((List.finRange C.length).map fun j =>
          (cycGet C hC (s + (j.val : ℤ)), cycGet C hC (s + (j.val : ℤ) + 1))) := by
      clear hFans hIdx_none hIdx_some
        hLen hBdry_0 hBdry_in hBdry_mid hBdry_out hBdry_ret
        hIn_not_alpha hOut_not_alpha
      intro C hC hNodup s
      let sh := (List.finRange C.length).map fun j =>
        (cycGet C hC (s + (j.val : ℤ)), cycGet C hC (s + (j.val : ℤ) + 1))
      have hMapFst : (cycEdgeList C).map Prod.fst = C := by
        refine List.ext_getElem ?_ ?_
        · simp only [cycEdgeList, List.length_map, List.length_finRange]
        · intro i h1 h2
          simp only [cycEdgeList, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hNodupCyc : (cycEdgeList C).Nodup :=
        List.Nodup.of_map Prod.fst (hMapFst.symm ▸ hNodup)
      have hNodupSh : sh.Nodup := by
        refine (List.nodup_finRange C.length).map fun j₁ j₂ hEq => ?_
        exact Fin.ext (hCycGet_shift_inj C hC hNodup s j₁.isLt j₂.isLt (Prod.mk.inj hEq).1)
      rw [List.perm_ext_iff_of_nodup hNodupCyc hNodupSh]
      intro e
      simp only [cycEdgeList, sh, List.mem_map, List.mem_finRange, true_and]
      let M : ℤ := (C.length : ℤ)
      constructor
      · rintro ⟨i, rfl⟩
        let r : ℤ := ((i.val : ℤ) - s) % M
        have hr0 : 0 ≤ r := Int.emod_nonneg _ (by dsimp only [M]; omega)
        have hrLt : r < M := Int.emod_lt_of_pos _ (by dsimp only [M]; omega)
        let j : Fin C.length := ⟨r.toNat, by dsimp only [M] at hrLt; omega⟩
        have hjVal : (j.val : ℤ) = r := Int.toNat_of_nonneg hr0
        refine ⟨j, ?_⟩
        have hiMod : (i.val : ℤ) % M = (i.val : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by dsimp only [M]; have := i.isLt; omega)
        have hMod1 : (s + (j.val : ℤ)) % M = (i.val : ℤ) := by
          rw [hjVal]
          dsimp only [r]
          rw [Int.add_emod s (((i.val : ℤ) - s) % M) M, Int.emod_emod, ← Int.add_emod,
              show s + ((i.val : ℤ) - s) = (i.val : ℤ) by ring]
          exact hiMod
        have hMod2 : (s + (j.val : ℤ) + 1) % M = (((i.val + 1) % C.length : ℕ) : ℤ) := by
          rw [Int.add_emod (s + (j.val : ℤ)) 1 M, hMod1, ← hiMod, ← Int.add_emod]
          rw [show (i.val : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ) by push_cast; ring]
          exact (Int.natCast_emod (i.val + 1) C.length).symm
        refine Prod.ext ?_ ?_
        · unfold cycGet; simp only [M] at hMod1; simp only [hMod1, Int.toNat_natCast]
        · unfold cycGet; simp only [M] at hMod2; simp only [hMod2, Int.toNat_natCast]
      · rintro ⟨j, rfl⟩
        let r : ℤ := (s + (j.val : ℤ)) % M
        have hr0 : 0 ≤ r := Int.emod_nonneg _ (by dsimp only [M]; omega)
        have hrLt : r < M := Int.emod_lt_of_pos _ (by dsimp only [M]; omega)
        let i : Fin C.length := ⟨r.toNat, by dsimp only [M] at hrLt; omega⟩
        have hiVal : (i.val : ℤ) = r := Int.toNat_of_nonneg hr0
        refine ⟨i, ?_⟩
        have hiMod : (i.val : ℤ) % M = (i.val : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by dsimp only [M]; have := i.isLt; omega)
        have hMod1 : (s + (j.val : ℤ)) % M = (i.val : ℤ) := hiVal.symm
        have hMod2 : (s + (j.val : ℤ) + 1) % M = (((i.val + 1) % C.length : ℕ) : ℤ) := by
          rw [Int.add_emod (s + (j.val : ℤ)) 1 M, hMod1, ← hiMod, ← Int.add_emod,
              show (i.val : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ) by push_cast; ring]
          exact (Int.natCast_emod (i.val + 1) C.length).symm
        refine Prod.ext ?_ ?_
        · unfold cycGet; simp only [M] at hMod1; simp only [hMod1, Int.toNat_natCast]
        · unfold cycGet; simp only [M] at hMod2; simp only [hMod2, Int.toNat_natCast]

    let p₀ : ℕ := M_out - 1 - s_out
    have hRevDual : ∀ (q : ℕ), q ≤ M_out →
        cycGet cyc_out hOut ((p₀ : ℤ) + (q : ℤ)) =
          cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_out - q : ℕ) : ℤ)) := by
      clear hFans hIdx_none hIdx_some
        hLen hBdry_0 hBdry_in hBdry_mid hBdry_out hBdry_ret
        hIn_not_alpha hOut_not_alpha hPerm_shifted
      intro q hq
      let z_fwd : ℤ := (p₀ : ℤ) + (q : ℤ)
      let z_rev : ℤ := (s_out : ℤ) + ((M_out - q : ℕ) : ℤ)
      have hLenRevZ : (cyc_out.reverse.length : ℤ) = (M_out : ℤ) := by
        simp only [List.length_reverse, hMout_eq]
      have hr0 : 0 ≤ z_rev % (M_out : ℤ) := Int.emod_nonneg _ (by omega)
      have hrLt : z_rev % (M_out : ℤ) < (M_out : ℤ) := Int.emod_lt_of_pos _ (by omega)
      let idx_rev : ℕ := (z_rev % (M_out : ℤ)).toNat
      have hIdxVal : (idx_rev : ℤ) = z_rev % (M_out : ℤ) := Int.toNat_of_nonneg hr0
      have hIdxLt : idx_rev < M_out := by omega
      let k_idx : ℕ := M_out - 1 - idx_rev
      have hkVal : (k_idx : ℤ) = (M_out : ℤ) - 1 - z_rev % (M_out : ℤ) := by
        dsimp only [k_idx]; omega
      have hSum : z_fwd = (2 * (M_out : ℤ) - 1) - z_rev := by
        dsimp only [z_fwd, z_rev, p₀]; omega
      have h2M : (2 * (M_out : ℤ) - 1) % (M_out : ℤ) = ((M_out : ℤ) - 1) % (M_out : ℤ) := by
        have hEq : 2 * (M_out : ℤ) - 1 = ((M_out : ℤ) - 1) + 1 * (M_out : ℤ) := by ring
        rw [hEq, Int.add_mul_emod_self_right]
      have hModFwd : z_fwd % (M_out : ℤ) = (k_idx : ℤ) := by
        rw [hSum, Int.sub_emod, h2M, ← Int.emod_emod z_rev (M_out : ℤ), ← Int.sub_emod, ← hkVal]
        exact Int.emod_eq_of_lt (by omega) (by dsimp only [k_idx]; omega)
      unfold cycGet
      have h1 : (((p₀ : ℤ) + (q : ℤ)) % (cyc_out.length : ℤ)).toNat = k_idx := by
        rw [← hMout_eq]; change (z_fwd % (M_out : ℤ)).toNat = k_idx
        rw [hModFwd, Int.toNat_natCast]
      have h2 : (((s_out : ℤ) + ((M_out - q : ℕ) : ℤ)) % (cyc_out.reverse.length : ℤ)).toNat =
          idx_rev := by
        rw [hLenRevZ]
      simp only [h1, h2, List.getElem_reverse, k_idx]
      simp only [hMout_eq]

    let i_zero : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    let i_last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hEnds :
        cycGet cyc_in hIn ((s_in : ℤ) + 1) ∈ minusVerts i_zero ∧
        cycGet cyc_in hIn ((s_in : ℤ) + ((M_in - 1 : ℕ) : ℤ)) ∉ minusVerts i_zero ∧
        cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_out - 1 : ℕ) : ℤ)) ∉ minusVerts i_last ∧
        cycGet cyc_out.reverse hRev ((s_out : ℤ) + 1) ∈ minusVerts i_last := by
      obtain ⟨hp0_ge, _, _, hm0_ge, _, _, _, hDisj0, hEnd0_0, _, _⟩ := hFans i_zero
      obtain ⟨hpk_ge, _, _, hmk_ge, _, _, _, hDisjk, _, _, hEndk_k⟩ := hFans i_last
      have hp0_pos : 0 < (plusVerts i_zero).length := by omega
      have hm0_pos : 0 < (minusVerts i_zero).length := by omega
      have hpk_pos : 0 < (plusVerts i_last).length := by omega
      have hmk_pos : 0 < (minusVerts i_last).length := by omega
      obtain ⟨_, hPv0_last, hMv0_first, _⟩ := hEnd0_0 rfl hk hp0_pos hm0_pos
      obtain ⟨hPvk_first, _, _, hMvk_last⟩ := hEndk_k rfl hpk_pos hmk_pos
      refine ⟨hMv0_first ▸ List.getElem_mem _, ?_, ?_, hMvk_last ▸ List.getElem_mem _⟩
      · intro hInMv
        have hNotA := hIn_not_alpha (M_in - 1) (by omega) (by omega)
        have hInPv : cycGet cyc_in hIn ((s_in : ℤ) + ((M_in - 1 : ℕ) : ℤ)) ∈ plusVerts i_zero := by
          rw [hMin_eq]; exact hPv0_last ▸ List.getElem_mem _
        exact hDisj0 _ hNotA ⟨hInPv, hInMv⟩
      · intro hInMv
        have hNotA := hOut_not_alpha (M_out - 1) (by omega) (by omega)
        have hInPv : cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_out - 1 : ℕ) : ℤ)) ∈
            plusVerts i_last := by
          rw [hMout_eq]; exact hPvk_first ▸ List.getElem_mem _
        exact hDisjk _ hNotA ⟨hInPv, hInMv⟩
    clear hFans
    obtain ⟨hA1_in_mv0, hAlast_not_mv0, hB1_not_mvk, hBlast_in_mvk⟩ := hEnds

    let shiftedIn : List (Fin n × Fin n) :=
      (List.finRange M_in).map fun j =>
        (cycGet cyc_in hIn ((s_in : ℤ) + (j.val : ℤ)),
         cycGet cyc_in hIn ((s_in : ℤ) + (j.val : ℤ) + 1))
    let shiftedOut : List (Fin n × Fin n) :=
      (List.finRange M_out).map fun q =>
        (cycGet cyc_out hOut ((p₀ : ℤ) + (q.val : ℤ)),
         cycGet cyc_out hOut ((p₀ : ℤ) + (q.val : ℤ) + 1))
    let W_edges : List (Fin n_cut × Fin n_cut) :=
      shiftedIn.map liftE ++ plusCut.map liftE ++ shiftedOut.map liftE ++ minusCut.map liftE

    have hLenW1 : (shiftedIn.map liftE).length = M_in := by
      simp only [shiftedIn, List.length_map, List.length_finRange]
    have hLenW12 : (shiftedIn.map liftE ++ plusCut.map liftE).length = M_in + k := by
      rw [List.length_append, hLenW1]
      simp only [plusCut, List.length_map, List.length_finRange]
    have hLenW123 : (shiftedIn.map liftE ++ plusCut.map liftE ++ shiftedOut.map liftE).length =
        M_in + k + M_out := by
      rw [List.length_append, hLenW12]
      simp only [shiftedOut, List.length_map, List.length_finRange]
    have hLenW : W_edges.length = L := by
      dsimp only [W_edges]
      rw [List.length_append, hLenW123]
      simp only [minusCut, List.length_map, List.length_finRange, hL_eq]

    have hW_eq_cyc : W_edges = cycEdgeList bdry_cut := by
      clear hPerm_shifted
      have hCycLen : (cycEdgeList bdry_cut).length = L := by
        simp only [cycEdgeList, List.length_map, List.length_finRange]; omega
      refine List.ext_getElem (hLenW.trans hCycLen.symm) fun idx h1 h2 => ?_
      have hIdxL : idx < L := hLenW ▸ h1
      have hLenBdryL : bdry_cut.length = L := by omega
      have hCycElem : (cycEdgeList bdry_cut)[idx]'h2 =
          (bdry_cut[idx]'(by omega),
           bdry_cut[(idx + 1) % L]'(by rw [hLenBdryL]; exact Nat.mod_lt _ (by omega))) := by
        simp only [cycEdgeList, List.getElem_map, List.getElem_finRange, Fin.val_cast, hLenBdryL]
      rw [hCycElem]
      dsimp only [W_edges]
      by_cases hb1 : idx < M_in
      · rw [List.getElem_append_left (by rw [hLenW123]; omega)]
        rw [List.getElem_append_left (by rw [hLenW12]; omega)]
        rw [List.getElem_append_left (by rw [hLenW1]; omega)]
        simp only [shiftedIn, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        have hMod : (idx + 1) % L = idx + 1 := Nat.mod_eq_of_lt (by omega)
        have hNextEq : bdry_cut[(idx + 1) % L]'(by rw [hLenBdryL]; exact Nat.mod_lt _ (by omega)) =
            bdry_cut[idx + 1]'(by omega) := by simp only [hMod]
        rw [hNextEq]
        rcases eq_or_lt_of_le (Nat.zero_le idx) with rfl | hIdxPos
        · have ha0 : cycGet cyc_in hIn ((s_in : ℤ) + ((0 : ℕ) : ℤ)) = alpha[0]'(by omega) := by
            simpa only [Nat.cast_zero, add_zero] using hsInEq
          have ha1Eq : (s_in : ℤ) + ((0 : ℕ) : ℤ) + 1 = (s_in : ℤ) + ((1 : ℕ) : ℤ) := by ring
          rw [ha0, ha1Eq]
          have hI0 : alphaIdxOpt (alpha[0]'(by omega)) = some i_zero := (hIdx_some _ i_zero).mpr rfl
          have hI1 : alphaIdxOpt (cycGet cyc_in hIn ((s_in : ℤ) + ((1 : ℕ) : ℤ))) = none :=
            (hIdx_none _).mpr (hIn_not_alpha 1 le_rfl (by omega))
          dsimp only [liftE]
          rw [hI0, hI1]; dsimp only
          have ha1Mem : cycGet cyc_in hIn ((s_in : ℤ) + ((1 : ℕ) : ℤ)) ∈ minusVerts i_zero := by
            simpa only [Nat.cast_one] using hA1_in_mv0
          rw [if_pos ha1Mem, hBdry_0, hBdry_in 1 le_rfl (by omega)]
        · by_cases hIdxLast : idx + 1 < M_in
          · have ha1Eq : (s_in : ℤ) + (idx : ℤ) + 1 = (s_in : ℤ) + ((idx + 1 : ℕ) : ℤ) := by
              push_cast; ring
            rw [ha1Eq]
            have hI1 : alphaIdxOpt (cycGet cyc_in hIn ((s_in : ℤ) + (idx : ℤ))) = none :=
              (hIdx_none _).mpr (hIn_not_alpha idx hIdxPos hb1)
            have hI2 : alphaIdxOpt (cycGet cyc_in hIn ((s_in : ℤ) + ((idx + 1 : ℕ) : ℤ))) = none :=
              (hIdx_none _).mpr (hIn_not_alpha (idx + 1) (by omega) hIdxLast)
            dsimp only [liftE]
            rw [hI1, hI2]; dsimp only
            rw [hBdry_in idx hIdxPos hb1, hBdry_in (idx + 1) (by omega) hIdxLast]
          · have hIdxEq : idx = M_in - 1 := by omega
            have ha2 : cycGet cyc_in hIn ((s_in : ℤ) + (idx : ℤ) + 1) = alpha[0]'(by omega) := by
              have hZ : (s_in : ℤ) + (idx : ℤ) + 1 = (s_in : ℤ) + (cyc_in.length : ℤ) := by omega
              rw [hZ, hCycGet_add_len cyc_in hIn (s_in : ℤ), hsInEq]
            rw [ha2]
            have hI1 : alphaIdxOpt (cycGet cyc_in hIn ((s_in : ℤ) + (idx : ℤ))) = none :=
              (hIdx_none _).mpr (hIn_not_alpha idx hIdxPos hb1)
            have hI2 : alphaIdxOpt (alpha[0]'(by omega)) = some i_zero :=
              (hIdx_some _ i_zero).mpr rfl
            dsimp only [liftE]
            rw [hI1, hI2]; dsimp only
            have hNotMv : cycGet cyc_in hIn ((s_in : ℤ) + (idx : ℤ)) ∉ minusVerts i_zero := by
              simpa only [hIdxEq] using hAlast_not_mv0
            rw [if_neg hNotMv, hBdry_in idx hIdxPos hb1]
            have hBdryM : bdry_cut[idx + 1]'(by omega) = bdry_cut[M_in + 0]'(by omega) := by
              congr 1; omega
            rw [hBdryM, hBdry_mid 0 (Nat.zero_le k)]
      · by_cases hb2 : idx < M_in + k
        · rw [List.getElem_append_left (by rw [hLenW123]; omega)]
          rw [List.getElem_append_left (by rw [hLenW12]; omega)]
          rw [List.getElem_append_right (by rw [hLenW1]; omega)]
          simp only [hLenW1, plusCut, List.getElem_map, List.getElem_finRange, Fin.val_cast]
          let i : ℕ := idx - M_in
          let fi0 : Fin (k + 1) := ⟨i, by dsimp only [i]; omega⟩
          let fi1 : Fin (k + 1) := ⟨i + 1, by dsimp only [i]; omega⟩
          have hI0 : alphaIdxOpt (alpha[idx - M_in]'(by omega)) = some fi0 :=
            (hIdx_some _ fi0).mpr rfl
          have hI1 : alphaIdxOpt (alpha[idx - M_in + 1]'(by omega)) = some fi1 :=
            (hIdx_some _ fi1).mpr rfl
          dsimp only [liftE]
          rw [hI0, hI1]; dsimp only
          rw [if_pos (show fi0.val < fi1.val by dsimp only [fi0, fi1]; omega)]
          have hMod : (idx + 1) % L = M_in + (i + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; dsimp only [i]; omega
          have hEq1 : bdry_cut[idx]'(by omega) = bdry_cut[M_in + i]'(by dsimp only [i]; omega) := by
            congr 1; dsimp only [i]; omega
          have hEq2 : bdry_cut[(idx + 1) % L]'(by rw [hLenBdryL]; exact Nat.mod_lt _ (by omega)) =
              bdry_cut[M_in + (i + 1)]'(by dsimp only [i]; omega) := by
            simp only [hMod]
          rw [hEq1, hEq2, hBdry_mid i (by dsimp only [i]; omega),
              hBdry_mid (i + 1) (by dsimp only [i]; omega)]
        · by_cases hb3 : idx < M_in + k + M_out
          · rw [List.getElem_append_left (by rw [hLenW123]; omega)]
            rw [List.getElem_append_right (by rw [hLenW12]; omega)]
            simp only [hLenW12, shiftedOut, List.getElem_map, List.getElem_finRange, Fin.val_cast]
            let q : ℕ := idx - (M_in + k)
            have hqLt : q < M_out := by dsimp only [q]; omega
            have hMod : (idx + 1) % L = idx + 1 := Nat.mod_eq_of_lt (by omega)
            have hNextEq : bdry_cut[(idx + 1) % L]'(by rw [hLenBdryL]; exact Nat.mod_lt _ (by omega)) =
                bdry_cut[idx + 1]'(by omega) := by simp only [hMod]
            rw [hNextEq]
            have hZ1 : (p₀ : ℤ) + ((idx - (M_in + k) : ℕ) : ℤ) = (p₀ : ℤ) + (q : ℤ) := rfl
            have hZ2 : (p₀ : ℤ) + ((idx - (M_in + k) : ℕ) : ℤ) + 1 =
                (p₀ : ℤ) + ((q + 1 : ℕ) : ℤ) := by dsimp only [q]; push_cast; ring
            rw [hZ1, hZ2, hRevDual q (le_of_lt hqLt), hRevDual (q + 1) (by omega)]
            rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hqPos
            · have hIdxEq : idx = M_in + k := by dsimp only [q] at hq0; omega
              have hqZero : q = 0 := hq0.symm
              rw [hqZero]; simp only [Nat.sub_zero]
              have hb0 : cycGet cyc_out.reverse hRev ((s_out : ℤ) + (M_out : ℤ)) =
                  alpha[k]'(by omega) := by
                have hLenRev : (M_out : ℤ) = (cyc_out.reverse.length : ℤ) := by
                  simp only [hMout_eq, List.length_reverse]
                rw [hLenRev, hCycGet_add_len cyc_out.reverse hRev (s_out : ℤ), hsOutEq]
              rw [hb0]
              have hI1 : alphaIdxOpt (alpha[k]'(by omega)) = some i_last :=
                (hIdx_some _ i_last).mpr rfl
              have hI2 : alphaIdxOpt
                  (cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_out - 1 : ℕ) : ℤ))) = none :=
                (hIdx_none _).mpr (hOut_not_alpha (M_out - 1) (by omega) (by omega))
              dsimp only [liftE]
              rw [hI1, hI2]; dsimp only
              rw [if_neg hB1_not_mvk]
              have hEq1 : bdry_cut[idx]'(by omega) = bdry_cut[M_in + k]'(by omega) := by
                simp only [hIdxEq]
              have hEq2 : bdry_cut[idx + 1]'(by omega) = bdry_cut[M_in + k + 1]'(by omega) := by
                congr 1; omega
              rw [hEq1, hEq2, hBdry_mid k le_rfl, hBdry_out (M_in + k + 1) le_rfl (by omega)]
              have hSub1 : M_in + k + M_out - (M_in + k + 1) = M_out - 1 := by omega
              simp only [hSub1]
            · by_cases hqLast : q + 1 < M_out
              · have hI1 : alphaIdxOpt
                    (cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_out - q : ℕ) : ℤ))) = none :=
                  (hIdx_none _).mpr (hOut_not_alpha (M_out - q) (by omega) (by omega))
                have hI2 : alphaIdxOpt
                    (cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((M_out - (q + 1) : ℕ) : ℤ))) = none :=
                  (hIdx_none _).mpr (hOut_not_alpha (M_out - (q + 1)) (by omega) (by omega))
                dsimp only [liftE]
                rw [hI1, hI2]; dsimp only
                rw [hBdry_out idx (by dsimp only [q] at hqPos; omega) hb3,
                    hBdry_out (idx + 1) (by dsimp only [q] at hqPos; omega)
                      (by dsimp only [q] at hqLast; omega)]
                have hSub1 : M_in + k + M_out - idx = M_out - q := by dsimp only [q]; omega
                have hSub2 : M_in + k + M_out - (idx + 1) = M_out - (q + 1) := by
                  dsimp only [q]; omega
                simp only [hSub1, hSub2]
              · have hqEq : q = M_out - 1 := by omega
                have hSub1 : M_out - q = 1 := by omega
                have hSub2 : M_out - (q + 1) = 0 := by omega
                rw [hSub1, hSub2]
                have hbM : cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((0 : ℕ) : ℤ)) =
                    alpha[k]'(by omega) := by
                  simpa only [Nat.cast_zero, add_zero] using hsOutEq
                rw [hbM]
                have hI1 : alphaIdxOpt
                    (cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((1 : ℕ) : ℤ))) = none :=
                  (hIdx_none _).mpr (hOut_not_alpha 1 le_rfl (by omega))
                have hI2 : alphaIdxOpt (alpha[k]'(by omega)) = some i_last :=
                  (hIdx_some _ i_last).mpr rfl
                dsimp only [liftE]
                rw [hI1, hI2]; dsimp only
                have hInMvk : cycGet cyc_out.reverse hRev ((s_out : ℤ) + ((1 : ℕ) : ℤ)) ∈
                    minusVerts i_last := by
                  simpa only [Nat.cast_one] using hBlast_in_mvk
                rw [if_pos hInMvk, hBdry_out idx (by omega) hb3]
                have hEqNext : bdry_cut[idx + 1]'(by omega) =
                    bdry_cut[M_in + k + M_out + 0]'(by omega) := by
                  congr 1; dsimp only [q] at hqEq; omega
                rw [hEqNext, hBdry_ret 0 hk]
                have hSubIdx : M_in + k + M_out - idx = 1 := by dsimp only [q] at hqEq; omega
                simp only [hSubIdx, Nat.sub_zero, i_last]
          · rw [List.getElem_append_right (by rw [hLenW123]; omega)]
            simp only [hLenW123, minusCut, List.getElem_map, List.getElem_finRange, Fin.val_cast]
            let m : ℕ := idx - (M_in + k + M_out)
            have hmLt : m < k := by dsimp only [m]; omega
            let fm0 : Fin (k + 1) := ⟨k - m, by omega⟩
            let fm1 : Fin (k + 1) := ⟨k - 1 - m, by omega⟩
            have hI0 : alphaIdxOpt (alpha[k - (idx - (M_in + k + M_out))]'(by omega)) = some fm0 :=
              (hIdx_some _ fm0).mpr rfl
            have hI1 : alphaIdxOpt (alpha[k - 1 - (idx - (M_in + k + M_out))]'(by omega)) = some fm1 :=
              (hIdx_some _ fm1).mpr rfl
            dsimp only [liftE]
            rw [hI0, hI1]; dsimp only
            rw [if_neg (show ¬ (fm0.val < fm1.val) by dsimp only [fm0, fm1]; omega)]
            have hEq1 : bdry_cut[idx]'(by omega) =
                bdry_cut[M_in + k + M_out + m]'(by dsimp only [m]; omega) := by
              congr 1; dsimp only [m]; omega
            rw [hEq1, hBdry_ret m hmLt]
            by_cases hmLast : m + 1 < k
            · have hMod : (idx + 1) % L = M_in + k + M_out + (m + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; dsimp only [m]; omega
              have hEq2 : bdry_cut[(idx + 1) % L]'(by rw [hLenBdryL]; exact Nat.mod_lt _ (by omega)) =
                  bdry_cut[M_in + k + M_out + (m + 1)]'(by omega) := by
                simp only [hMod]
              rw [hEq2, hBdry_ret (m + 1) hmLast]
              refine Prod.ext (Fin.ext (by simp only [Fin.val_natAdd, fm0])) (Fin.ext ?_)
              simp only [Fin.val_natAdd, fm1]; omega
            · have hIdx1Eq : idx + 1 = L := by dsimp only [m] at hmLast; omega
              have hMod : (idx + 1) % L = 0 := by rw [hIdx1Eq, Nat.mod_self]
              have hEq2 : bdry_cut[(idx + 1) % L]'(by rw [hLenBdryL]; exact Nat.mod_lt _ (by omega)) =
                  bdry_cut[0]'(by omega) := by
                simp only [hMod]
              rw [hEq2, hBdry_0]
              refine Prod.ext (Fin.ext (by simp only [Fin.val_natAdd, fm0])) (Fin.ext ?_)
              simp only [Fin.val_natAdd, fm1]; omega

    rw [← hW_eq_cyc]
    dsimp only [W_edges, cutOrig]
    rw [← List.map_append, ← List.map_append, ← List.map_append]
    refine List.Perm.map liftE ?_
    have hpIn : (cycEdgeList cyc_in).Perm shiftedIn :=
      hPerm_shifted cyc_in hIn hNodupIn (s_in : ℤ)
    have hpOut : (cycEdgeList cyc_out).Perm shiftedOut :=
      hPerm_shifted cyc_out hOut hNodupOut (p₀ : ℤ)
    have hStep1 :
        (cycEdgeList cyc_in ++ cycEdgeList cyc_out ++ (plusCut ++ minusCut)).Perm
          (shiftedIn ++ shiftedOut ++ (plusCut ++ minusCut)) :=
      (hpIn.append hpOut).append_right (plusCut ++ minusCut)
    have hStep2 :
        (shiftedIn ++ shiftedOut ++ (plusCut ++ minusCut)).Perm
          (shiftedIn ++ plusCut ++ shiftedOut ++ minusCut) := by
      rw [List.append_assoc shiftedIn shiftedOut (plusCut ++ minusCut),
          ← List.append_assoc shiftedOut plusCut minusCut,
          List.append_assoc shiftedIn plusCut shiftedOut,
          List.append_assoc shiftedIn (plusCut ++ shiftedOut) minusCut]
      exact List.Perm.append_left shiftedIn
        ((@List.perm_append_comm _ shiftedOut plusCut).append_right minusCut)
    exact hStep1.trans hStep2

  have hPermMid :
      ((combBdryEdges tris ++ cutOrig).map liftE).Perm
        ((cycEdgeList cyc_in ++ cycEdgeList cyc_out ++ cutOrig).map liftE) :=
    List.Perm.map liftE (hPerm.append_right cutOrig)

  have hPermCut : (combBdryEdges tris_cut).Perm (cycEdgeList bdry_cut) :=
    hPerm_s2.trans (hPermMid.trans hPerm_s3)

  have hBdryCyc : IsCombBdryCycle tris_cut bdry_cut :=
    ⟨by omega, hS1.1, hPermCut⟩

  have hChiCut : combNegTwoChi n_cut tris_cut = -2 := by
    have hTriLen : tris_cut.length = tris.length := by
      dsimp only [tris_cut, slitTris]
      exact List.length_map _
    have hOrigBdryLen : (combBdryEdges tris).length = cyc_in.length + cyc_out.length := by
      rw [hPerm.length_eq, List.length_append]
      simp only [cycEdgeList, List.length_map, List.length_finRange]
    have hCutBdryLen :
        (combBdryEdges tris_cut).length = cyc_in.length + k + cyc_out.length + k := by
      rw [hPermCut.length_eq]
      simp only [cycEdgeList, List.length_map, List.length_finRange, hLen]
    unfold combNegTwoChi at hChi ⊢
    dsimp only [n_cut]
    rw [hOrigBdryLen] at hChi
    rw [hTriLen, hCutBdryLen]
    omega

  exact ⟨hChiCut, hBdryCyc, hS1.2.1, hS1.2.2.1, hS1.2.2.2⟩


theorem slit_annulus_push_bary_and_twin_iff : ∀ (n k s_in s_out : ℕ) (tris : List (CombTri n))
      (cyc_in cyc_out : List (Fin n)) (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length)
      (alpha : List (Fin n)) (hk_len : alpha.length = k + 1)
      (plusVerts minusVerts : Fin (k + 1) → List (Fin n)),
      IsCombOrientedSurf2 n tris →
      (h3In : 3 ≤ cyc_in.length) → (h3Out : 3 ≤ cyc_out.length) →
      IsValidAnnulusSlitData n k s_in s_out tris cyc_in cyc_out hIn hOut
        alpha hk_len plusVerts minusVerts →
      (hk : 1 ≤ k) →
      let n_cut : ℕ := n + (k + 1)
      let π_cut : Fin n_cut → Fin n := slitPi alpha hk_len
      let tris_cut : List (CombTri n_cut) := slitTris tris alpha hk_len minusVerts
      let bdry_cut : List (Fin n_cut) :=
        slitBdryCut cyc_in cyc_out hIn hOut s_in s_out alpha hk_len
      let M_in := cyc_in.length
      let M_out := cyc_out.length
      let L := M_in + k + M_out + k
      ∀ hLen : bdry_cut.length = cyc_in.length + k + cyc_out.length + k,
        pushBary π_cut '' combCarrier n_cut tris_cut = combCarrier n tris ∧
        (∀ w₁ ∈ combCarrier n_cut tris_cut, ∀ w₂ ∈ combCarrier n_cut tris_cut,
          pushBary π_cut w₁ = pushBary π_cut w₂ ↔
            w₁ = w₂ ∨
            ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
              let wR : Fin n_cut → ℝ :=
                (1 - lam) • (Pi.single (bdry_cut[M_in + i.val]'(by
                  have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ) +
                lam • (Pi.single (bdry_cut[M_in + i.val + 1]'(by
                  have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)
              let wL : Fin n_cut → ℝ :=
                (1 - lam) • (Pi.single (bdry_cut[(L - i.val) % L]'(by
                  rw [hLen]; exact Nat.mod_lt _ (Nat.add_pos_right _ hk))) (1 : ℝ) : Fin n_cut → ℝ) +
                lam • (Pi.single (bdry_cut[L - 1 - i.val]'(by
                  have hi := i.isLt; dsimp only [L, M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)
              (w₁ = wL ∧ w₂ = wR) ∨ (w₁ = wR ∧ w₂ = wL)) :=
by
  intro n k s_in s_out tris cyc_in cyc_out hIn hOut alpha hk_len plusVerts minusVerts
    hSurf h3In h3Out hData hk n_cut π_cut tris_cut bdry_cut M_in M_out L hLen
  have hTriNe : ∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := hSurf.2.2.2.1
  rcases hData with ⟨_, hNodupAlpha, _, _, _, _, _, _, _, hChordless, hSector⟩

  
  let vPlus : Fin (k + 1) → Fin n_cut := fun r =>
    Fin.castAdd (k + 1) (alpha[r.val]'(by have := r.isLt; omega))
  let vMinus : Fin (k + 1) → Fin n_cut := fun r =>
    Fin.natAdd n r
  let liftTri : CombTri n → CombTri n_cut := fun t =>
    (slitCorner alpha hk_len minusVerts t.1 (t.2.1, t.2.2),
     slitCorner alpha hk_len minusVerts t.2.1 (t.2.2, t.1),
     slitCorner alpha hk_len minusVerts t.2.2 (t.1, t.2.1))
  have hTrisCutEq : tris_cut = tris.map liftTri := rfl

  have hPi_cast : ∀ v : Fin n, π_cut (Fin.castAdd (k + 1) v) = v := by
    intro v
    dsimp only [π_cut, slitPi]
    have hv : (Fin.castAdd (k + 1) v).val < n := by
      rw [Fin.val_castAdd]
      exact v.isLt
    simp only [hv, ↓reduceDIte]
    ext
    exact Fin.val_castAdd (k + 1) v

  have hPi_nat : ∀ r : Fin (k + 1),
      π_cut (Fin.natAdd n r) = alpha[r.val]'(by have := r.isLt; omega) := by
    intro r
    dsimp only [π_cut, slitPi]
    have hnot : ¬ ((Fin.natAdd n r).val < n) := by
      rw [Fin.val_natAdd]
      omega
    simp only [hnot, ↓reduceDIte]
    have hsub : (Fin.natAdd n r).val - n = r.val := by
      rw [Fin.val_natAdd]
      omega
    simp only [hsub]

  have hPi_vPlus : ∀ r : Fin (k + 1),
      π_cut (vPlus r) = alpha[r.val]'(by have := r.isLt; omega) :=
    fun r => hPi_cast _

  have hPi_vMinus : ∀ r : Fin (k + 1),
      π_cut (vMinus r) = alpha[r.val]'(by have := r.isLt; omega) :=
    fun r => hPi_nat r

  have hPi_corner : ∀ (v : Fin n) (arr : Fin n × Fin n),
      π_cut (slitCorner alpha hk_len minusVerts v arr) = v := by
    intro v arr
    dsimp only [slitCorner]
    split
    · rename_i r hfind
      have hr := List.find?_some hfind
      simp only [decide_eq_true_eq] at hr
      exact (hPi_nat r).trans hr.1
    · exact hPi_cast v

  have hFiber_alpha : ∀ (r : Fin (k + 1)) (z' : Fin n_cut),
      π_cut z' = alpha[r.val]'(by have := r.isLt; omega) ↔
        z' = vPlus r ∨ z' = vMinus r := by
    intro r z'
    constructor
    · intro hEq
      by_cases hz : z'.val < n
      · dsimp only [π_cut, slitPi] at hEq
        simp only [hz, ↓reduceDIte] at hEq
        left
        apply Fin.ext
        rw [Fin.val_castAdd]
        exact congr_arg Fin.val hEq
      · dsimp only [π_cut, slitPi] at hEq
        simp only [hz, ↓reduceDIte] at hEq
        right
        have hidx : z'.val - n = r.val := (hNodupAlpha.getElem_inj_iff).mp hEq
        apply Fin.ext
        rw [Fin.val_natAdd]
        have := z'.isLt
        omega
    · rintro (rfl | rfl)
      · exact hPi_vPlus r
      · exact hPi_vMinus r

  
  have hSum_push : ∀ w' : Fin n_cut → ℝ,
      ∑ v : Fin n, pushBary π_cut w' v = ∑ x' : Fin n_cut, w' x' :=
    fun w' => Finset.sum_fiberwise Finset.univ π_cut w'

  have hPush_add : ∀ x y : Fin n_cut → ℝ,
      pushBary π_cut (x + y) = pushBary π_cut x + pushBary π_cut y := by
    intro x y
    ext v
    simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]

  have hPush_smul : ∀ (c : ℝ) (x : Fin n_cut → ℝ),
      pushBary π_cut (c • x) = c • pushBary π_cut x := by
    intro c x
    ext v
    simp only [pushBary, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

  have hPush_single : ∀ (x' : Fin n_cut) (c : ℝ),
      pushBary π_cut (Pi.single x' c : Fin n_cut → ℝ) =
        (Pi.single (π_cut x') c : Fin n → ℝ) := by
    intro x' c
    ext v
    simp only [pushBary, Pi.single_apply]
    by_cases hv : π_cut x' = v
    · subst hv
      rw [Finset.sum_eq_single x']
      · simp
      · intro b _ hbx
        simp [hbx]
      · intro hx
        exfalso
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x', rfl⟩)
    · rw [Finset.sum_eq_zero]
      · have hne : v ≠ π_cut x' := Ne.symm hv
        simp [hne]
      · intro b hb
        have hb_eq : π_cut b = v := (Finset.mem_filter.mp hb).2
        have hbx : b ≠ x' := fun h => hv (h ▸ hb_eq)
        simp [hbx]

  have hSum_single : ∀ {m : ℕ} (x : Fin m),
      ∑ z : Fin m, (Pi.single x (1 : ℝ) : Fin m → ℝ) z = 1 := by
    intro m x
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hbx
      simp [hbx]
    · intro hx
      exfalso
      exact hx (Finset.mem_univ x)

  have hExpand1 : ∀ {m : ℕ} (f : Fin m → ℝ) (x₀ : Fin m),
      (∀ z : Fin m, z ≠ x₀ → f z = 0) →
      (∑ z : Fin m, f z = 1) →
      f = (Pi.single x₀ (1 : ℝ) : Fin m → ℝ) := by
    intro m f x₀ hzero hsum
    have hx₀ : f x₀ = 1 := by
      rw [← hsum, Finset.sum_eq_single x₀]
      · intro b _ hbx
        exact hzero b hbx
      · intro hx
        exfalso
        exact hx (Finset.mem_univ x₀)
    ext z
    by_cases hz : z = x₀
    · subst hz
      rw [hx₀, Pi.single_eq_same]
    · rw [hzero z hz, Pi.single_eq_of_ne hz]

  have hExpand2 : ∀ {m : ℕ} (f : Fin m → ℝ) (x₀ x₁ : Fin m),
      x₀ ≠ x₁ →
      (∀ z : Fin m, z ≠ x₀ → z ≠ x₁ → f z = 0) →
      f = f x₀ • (Pi.single x₀ (1 : ℝ) : Fin m → ℝ) +
          f x₁ • (Pi.single x₁ (1 : ℝ) : Fin m → ℝ) ∧
      ∑ z : Fin m, f z = f x₀ + f x₁ := by
    intro m f x₀ x₁ h01 hzero
    have hfun :
        f = f x₀ • (Pi.single x₀ (1 : ℝ) : Fin m → ℝ) +
            f x₁ • (Pi.single x₁ (1 : ℝ) : Fin m → ℝ) := by
      ext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : z = x₀
      · subst h0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne h01]
        ring
      · by_cases h1 : z = x₁
        · subst h1
          rw [Pi.single_eq_of_ne (Ne.symm h01), Pi.single_eq_same]
          ring
        · rw [hzero z h0 h1, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
          ring
    refine ⟨hfun, ?_⟩
    conv_lhs => rw [hfun]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hSum_single, mul_one]

  have hExpand3 : ∀ {m : ℕ} (f : Fin m → ℝ) (a b c : Fin m),
      (a ≠ b ∧ b ≠ c ∧ c ≠ a) →
      (∀ z : Fin m, z ∉ ({a, b, c} : Finset (Fin m)) → f z = 0) →
      f = f a • (Pi.single a (1 : ℝ) : Fin m → ℝ) +
          f b • (Pi.single b (1 : ℝ) : Fin m → ℝ) +
          f c • (Pi.single c (1 : ℝ) : Fin m → ℝ) ∧
      ∑ z : Fin m, f z = f a + f b + f c := by
    intro m f a b c ⟨hab, hbc, hca⟩ hzero
    have hfun :
        f = f a • (Pi.single a (1 : ℝ) : Fin m → ℝ) +
            f b • (Pi.single b (1 : ℝ) : Fin m → ℝ) +
            f c • (Pi.single c (1 : ℝ) : Fin m → ℝ) := by
      ext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ha : z = a
      · subst ha
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne (Ne.symm hca)]
        ring
      · by_cases hb : z = b
        · subst hb
          rw [Pi.single_eq_of_ne (Ne.symm hab), Pi.single_eq_same, Pi.single_eq_of_ne hbc]
          ring
        · by_cases hc : z = c
          · subst hc
            rw [Pi.single_eq_of_ne hca, Pi.single_eq_of_ne (Ne.symm hbc), Pi.single_eq_same]
            ring
          · have hnot : z ∉ ({a, b, c} : Finset (Fin m)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ha, hb, hc⟩
            rw [hzero z hnot, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hc]
            ring
    refine ⟨hfun, ?_⟩
    conv_lhs => rw [hfun]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hSum_single, mul_one]

  
  have hMaps_tri : ∀ t : CombTri n, ∀ x' ∈ combTriFinset (liftTri t),
      π_cut x' ∈ combTriFinset t := by
    intro t x' hx'
    simp only [combTriFinset, liftTri, Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
    rcases hx' with rfl | rfl | rfl
    · exact Or.inl (hPi_corner t.1 (t.2.1, t.2.2))
    · exact Or.inr (Or.inl (hPi_corner t.2.1 (t.2.2, t.1)))
    · exact Or.inr (Or.inr (hPi_corner t.2.2 (t.1, t.2.1)))

  have hInj_tri : ∀ t ∈ tris, ∀ x' ∈ combTriFinset (liftTri t),
      ∀ y' ∈ combTriFinset (liftTri t), π_cut x' = π_cut y' → x' = y' := by
    intro t ht x' hx' y' hy' hEq
    obtain ⟨hab, hbc, hca⟩ := hTriNe t ht
    simp only [combTriFinset, liftTri, Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · rfl
    · exfalso; rw [hPi_corner, hPi_corner] at hEq; exact hab hEq
    · exfalso; rw [hPi_corner, hPi_corner] at hEq; exact hca hEq.symm
    · exfalso; rw [hPi_corner, hPi_corner] at hEq; exact hab hEq.symm
    · rfl
    · exfalso; rw [hPi_corner, hPi_corner] at hEq; exact hbc hEq
    · exfalso; rw [hPi_corner, hPi_corner] at hEq; exact hca hEq
    · exfalso; rw [hPi_corner, hPi_corner] at hEq; exact hbc hEq.symm
    · rfl

  have hFiber_tri : ∀ t ∈ tris, ∀ w' ∈ simplexCarrier n_cut (combTriFinset (liftTri t)),
      ∀ x' ∈ combTriFinset (liftTri t),
      pushBary π_cut w' (π_cut x') = w' x' := by
    intro t ht w' hw' x' hx'
    dsimp only [pushBary]
    rw [Finset.sum_eq_single x']
    · intro z' hz' hzx
      have hz_pi : π_cut z' = π_cut x' := (Finset.mem_filter.mp hz').2
      have hz_not : z' ∉ combTriFinset (liftTri t) := fun hz_in =>
        hzx (hInj_tri t ht z' hz_in x' hx' hz_pi)
      exact hw'.2.2 z' hz_not
    · intro hx_not
      exfalso
      exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x', rfl⟩)

  have hPos_lift : ∀ t ∈ tris, ∀ w' ∈ simplexCarrier n_cut (combTriFinset (liftTri t)),
      ∀ v : Fin n, 0 < pushBary π_cut w' v →
      ∃ x' ∈ combTriFinset (liftTri t),
        π_cut x' = v ∧ w' x' = pushBary π_cut w' v ∧ v ∈ combTriFinset t := by
    intro t ht w' hw' v hv_pos
    have hex : ∃ x' ∈ combTriFinset (liftTri t), π_cut x' = v := by
      by_contra hnone
      have hzero : pushBary π_cut w' v = 0 := by
        dsimp only [pushBary]
        apply Finset.sum_eq_zero
        intro z' hz'
        have hz_pi : π_cut z' = v := (Finset.mem_filter.mp hz').2
        have hz_not : z' ∉ combTriFinset (liftTri t) := fun hz_in =>
          hnone ⟨z', hz_in, hz_pi⟩
        exact hw'.2.2 z' hz_not
      linarith
    obtain ⟨x', hx'_mem, hx'_pi⟩ := hex
    refine ⟨x', hx'_mem, hx'_pi, ?_, ?_⟩
    · rw [← hx'_pi, hFiber_tri t ht w' hw' x' hx'_mem]
    · rw [← hx'_pi]
      exact hMaps_tri t x' hx'_mem

  have hPush_mem_simplex : ∀ t : CombTri n,
      ∀ w' ∈ simplexCarrier n_cut (combTriFinset (liftTri t)),
      pushBary π_cut w' ∈ simplexCarrier n (combTriFinset t) := by
    intro t w' hw'
    refine ⟨?_, ?_, ?_⟩
    · intro v
      exact Finset.sum_nonneg fun i _ => hw'.1 i
    · exact (hSum_push w').trans hw'.2.1
    · intro v hv_not
      dsimp only [pushBary]
      apply Finset.sum_eq_zero
      intro z' hz'
      have hz_pi : π_cut z' = v := (Finset.mem_filter.mp hz').2
      have hz_not : z' ∉ combTriFinset (liftTri t) := fun hz_in =>
        hv_not (hz_pi ▸ hMaps_tri t z' hz_in)
      exact hw'.2.2 z' hz_not

  have hConj1 : pushBary π_cut '' combCarrier n_cut tris_cut = combCarrier n tris := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨w', ⟨t', ht'_mem, hw'⟩, rfl⟩
      rw [hTrisCutEq] at ht'_mem
      rcases List.mem_map.mp ht'_mem with ⟨t, ht, rfl⟩
      exact ⟨t, ht, hPush_mem_simplex t w' hw'⟩
    · rintro w ⟨t, ht, hw⟩
      let a' := (liftTri t).1
      let b' := (liftTri t).2.1
      let c' := (liftTri t).2.2
      obtain ⟨hw_eq, hw_sum_raw⟩ := hExpand3 w t.1 t.2.1 t.2.2 (hTriNe t ht) hw.2.2
      have hw_sum : w t.1 + w t.2.1 + w t.2.2 = 1 := hw_sum_raw.symm.trans hw.2.1
      let w' : Fin n_cut → ℝ :=
        w t.1 • (Pi.single a' (1 : ℝ) : Fin n_cut → ℝ) +
        w t.2.1 • (Pi.single b' (1 : ℝ) : Fin n_cut → ℝ) +
        w t.2.2 • (Pi.single c' (1 : ℝ) : Fin n_cut → ℝ)
      have hw'_mem : w' ∈ combCarrier n_cut tris_cut := by
        refine ⟨liftTri t, ?_, ?_, ?_, ?_⟩
        · rw [hTrisCutEq]
          exact List.mem_map_of_mem ht
        · intro z'
          dsimp only [w']
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : 0 ≤ (Pi.single a' (1 : ℝ) : Fin n_cut → ℝ) z' := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          have h2 : 0 ≤ (Pi.single b' (1 : ℝ) : Fin n_cut → ℝ) z' := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          have h3 : 0 ≤ (Pi.single c' (1 : ℝ) : Fin n_cut → ℝ) z' := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          exact add_nonneg
            (add_nonneg (mul_nonneg (hw.1 t.1) h1) (mul_nonneg (hw.1 t.2.1) h2))
            (mul_nonneg (hw.1 t.2.2) h3)
        · dsimp only [w']
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSum_single, mul_one]
          exact hw_sum
        · intro z' hz'
          simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
          rcases hz' with ⟨hza, hzb, hzc⟩
          dsimp only [w', a', b', c']
          simp [hza, hzb, hzc]
      refine ⟨w', hw'_mem, ?_⟩
      dsimp only [w', a', b', c', liftTri]
      rw [hPush_add, hPush_add, hPush_smul, hPush_smul, hPush_smul,
        hPush_single, hPush_single, hPush_single,
        hPi_corner, hPi_corner, hPi_corner]
      exact hw_eq.symm

  
  obtain ⟨hBdry_R0, hBdry_R1, hBdry_L0, hBdry_L1⟩ :
      (∀ (i : Fin k) (h : M_in + i.val < bdry_cut.length),
        bdry_cut[M_in + i.val]'h = vPlus ⟨i.val, by have := i.isLt; omega⟩) ∧
      (∀ (i : Fin k) (h : M_in + i.val + 1 < bdry_cut.length),
        bdry_cut[M_in + i.val + 1]'h = vPlus ⟨i.val + 1, by have := i.isLt; omega⟩) ∧
      (∀ (i : Fin k) (h : (L - i.val) % L < bdry_cut.length),
        bdry_cut[(L - i.val) % L]'h = vMinus ⟨i.val, by have := i.isLt; omega⟩) ∧
      (∀ (i : Fin k) (h : L - 1 - i.val < bdry_cut.length),
        bdry_cut[L - 1 - i.val]'h = vMinus ⟨i.val + 1, by have := i.isLt; omega⟩) := by
    let hRev : 0 < cyc_out.reverse.length :=
      Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
    let P₁ : List (Fin n_cut) := [Fin.natAdd n ⟨0, Nat.zero_lt_succ k⟩]
    let P₂ : List (Fin n_cut) := (List.range (cyc_in.length - 1)).map fun r =>
      Fin.castAdd (k + 1) (cycGet cyc_in hIn ((s_in : ℤ) + ((r + 1 : ℕ) : ℤ)))
    let P₃ : List (Fin n_cut) := (List.finRange k).map fun i =>
      Fin.castAdd (k + 1) (alpha[i.val]'(by have := i.isLt; omega))
    let P₄ : List (Fin n_cut) := [Fin.castAdd (k + 1) (alpha[k]'(by omega))]
    let P₅ : List (Fin n_cut) := (List.range (cyc_out.length - 1)).map fun r =>
      Fin.castAdd (k + 1) (cycGet cyc_out.reverse hRev
        ((s_out : ℤ) + ((cyc_out.length - 1 - r : ℕ) : ℤ)))
    let P₆ : List (Fin n_cut) := (List.finRange k).map fun m =>
      Fin.natAdd n ⟨k - m.val, by have := m.isLt; omega⟩
    have hBdryEq : bdry_cut = ((((P₁ ++ P₂) ++ P₃) ++ P₄) ++ P₅) ++ P₆ := rfl
    have hLen1 : P₁.length = 1 := rfl
    have hLen12 : (P₁ ++ P₂).length = M_in := by
      dsimp only [P₁, P₂, M_in]
      simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
      omega
    have hLen123 : ((P₁ ++ P₂) ++ P₃).length = M_in + k := by
      rw [List.length_append, hLen12]
      simp only [P₃, List.length_map, List.length_finRange]
    have hLen1234 : (((P₁ ++ P₂) ++ P₃) ++ P₄).length = M_in + k + 1 := by
      rw [List.length_append, hLen123]
      rfl
    have hLen12345 : ((((P₁ ++ P₂) ++ P₃) ++ P₄) ++ P₅).length = M_in + k + M_out := by
      rw [List.length_append, hLen1234]
      dsimp only [P₅, M_out]
      simp only [List.length_map, List.length_range]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i h
      have hi := i.isLt
      simp only [hBdryEq]
      rw [List.getElem_append_left (by rw [hLen12345]; omega),
          List.getElem_append_left (by rw [hLen1234]; omega),
          List.getElem_append_left (by rw [hLen123]; omega),
          List.getElem_append_right (by rw [hLen12]; omega)]
      have hidx : M_in + i.val - (P₁ ++ P₂).length = i.val := by rw [hLen12]; omega
      simp only [hidx, P₃, List.getElem_map, List.getElem_finRange, Fin.val_cast, vPlus]
    · intro i h
      have hi := i.isLt
      simp only [hBdryEq]
      by_cases hi1 : i.val + 1 < k
      · rw [List.getElem_append_left (by rw [hLen12345]; omega),
            List.getElem_append_left (by rw [hLen1234]; omega),
            List.getElem_append_left (by rw [hLen123]; omega),
            List.getElem_append_right (by rw [hLen12]; omega)]
        have hidx : M_in + i.val + 1 - (P₁ ++ P₂).length = i.val + 1 := by rw [hLen12]; omega
        simp only [hidx, P₃, List.getElem_map, List.getElem_finRange, Fin.val_cast, vPlus]
      · have hik : i.val + 1 = k := by omega
        rw [List.getElem_append_left (by rw [hLen12345]; omega),
            List.getElem_append_left (by rw [hLen1234]; omega),
            List.getElem_append_right (by rw [hLen123]; omega)]
        have hidx : M_in + i.val + 1 - ((P₁ ++ P₂) ++ P₃).length = 0 := by rw [hLen123]; omega
        simp only [hidx, P₄, List.getElem_singleton, vPlus, hik]
    · intro i h
      have hi := i.isLt
      simp only [hBdryEq]
      by_cases hi0 : i.val = 0
      · have hmod0 : (L - i.val) % L = 0 := by
          rw [hi0, Nat.sub_zero, Nat.mod_self]
        simp only [hmod0]
        rw [List.getElem_append_left (by rw [hLen12345]; dsimp only [M_in, M_out]; omega),
            List.getElem_append_left (by rw [hLen1234]; dsimp only [M_in]; omega),
            List.getElem_append_left (by rw [hLen123]; dsimp only [M_in]; omega),
            List.getElem_append_left (by rw [hLen12]; dsimp only [M_in]; omega),
            List.getElem_append_left (by rw [hLen1]; omega)]
        simp only [P₁, List.getElem_singleton, vMinus]
        apply Fin.ext
        simp [hi0]
      · have hmod : (L - i.val) % L = L - i.val := by
          apply Nat.mod_eq_of_lt
          dsimp only [L, M_in, M_out] at *
          omega
        simp only [hmod]
        rw [List.getElem_append_right (by rw [hLen12345]; dsimp only [L, M_in, M_out] at *; omega)]
        have hidx : L - i.val - ((((P₁ ++ P₂) ++ P₃) ++ P₄) ++ P₅).length = k - i.val := by
          rw [hLen12345]
          dsimp only [L]
          omega
        simp only [hidx, P₆, List.getElem_map, List.getElem_finRange, Fin.val_cast, vMinus]
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
    · intro i h
      have hi := i.isLt
      simp only [hBdryEq]
      rw [List.getElem_append_right (by rw [hLen12345]; dsimp only [L, M_in, M_out] at *; omega)]
      have hidx : L - 1 - i.val - ((((P₁ ++ P₂) ++ P₃) ++ P₄) ++ P₅).length = k - 1 - i.val := by
        rw [hLen12345]
        dsimp only [L]
        omega
      simp only [hidx, P₆, List.getElem_map, List.getElem_finRange, Fin.val_cast, vMinus]
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega

  
  have hCorner_unsplit : ∀ (u : Fin n) (arr : Fin n × Fin n),
      u ∉ alpha →
      slitCorner alpha hk_len minusVerts u arr = Fin.castAdd (k + 1) u := by
    intro u arr hu_not
    dsimp only [slitCorner]
    have hnone :
        (List.finRange (k + 1)).find? (fun i =>
          decide (alpha[i.val]'(by have := i.isLt; omega) = u ∧
            arr ∈ combLinFanArrows (minusVerts i))) = none := by
      rw [List.find?_eq_none]
      intro r _ hr
      simp only [decide_eq_true_eq] at hr
      exact hu_not (hr.1 ▸ List.getElem_mem _)
    rw [hnone]

  have hCorner_alpha : ∀ (r : Fin (k + 1)) (arr : Fin n × Fin n),
      slitCorner alpha hk_len minusVerts (alpha[r.val]'(by have := r.isLt; omega)) arr =
        if arr ∈ combLinFanArrows (minusVerts r) then vMinus r else vPlus r := by
    intro r arr
    dsimp only [slitCorner]
    by_cases hIn : arr ∈ combLinFanArrows (minusVerts r)
    · have hisSome :
          ((List.finRange (k + 1)).find? (fun i =>
            decide (alpha[i.val]'(by have := i.isLt; omega) =
              alpha[r.val]'(by have := r.isLt; omega) ∧
              arr ∈ combLinFanArrows (minusVerts i)))).isSome = true := by
        rw [List.find?_isSome]
        exact ⟨r, List.mem_finRange r, decide_eq_true ⟨rfl, hIn⟩⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hisSome
      simp only [hq, hIn, ↓reduceIte]
      have hq_prop := List.find?_some hq
      simp only [decide_eq_true_eq] at hq_prop
      have hqr_val : q.val = r.val := (hNodupAlpha.getElem_inj_iff).mp hq_prop.1
      have hqr : q = r := Fin.ext hqr_val
      rw [hqr]
    · have hnone :
          (List.finRange (k + 1)).find? (fun i =>
            decide (alpha[i.val]'(by have := i.isLt; omega) =
              alpha[r.val]'(by have := r.isLt; omega) ∧
              arr ∈ combLinFanArrows (minusVerts i))) = none := by
        rw [List.find?_eq_none]
        intro q _ hq
        simp only [decide_eq_true_eq] at hq
        have hqr_val : q.val = r.val := (hNodupAlpha.getElem_inj_iff).mp hq.1
        have hqr : q = r := Fin.ext hqr_val
        exact hIn (hqr ▸ hq.2)
      simp only [hnone, hIn, ↓reduceIte, vPlus]

  have hTriLink3 : ∀ t ∈ tris,
      (t.2.1, t.2.2) ∈ combLinkArrows tris t.1 ∧
      (t.2.2, t.1) ∈ combLinkArrows tris t.2.1 ∧
      (t.1, t.2.1) ∈ combLinkArrows tris t.2.2 := by
    intro t ht
    obtain ⟨hab, hbc, hca⟩ := hTriNe t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [combLinkArrows, List.mem_filterMap]
      exact ⟨t, ht, by simp⟩
    · rw [combLinkArrows, List.mem_filterMap]
      exact ⟨t, ht, by simp [Ne.symm hab]⟩
    · rw [combLinkArrows, List.mem_filterMap]
      exact ⟨t, ht, by simp [hca, Ne.symm hbc]⟩

  have hTri_arrow : ∀ t ∈ tris, ∀ x' ∈ combTriFinset (liftTri t),
      ∃ arr : Fin n × Fin n,
        x' = slitCorner alpha hk_len minusVerts (π_cut x') arr ∧
        arr ∈ combLinkArrows tris (π_cut x') ∧
        (∀ u ∈ combTriFinset t, u = π_cut x' ∨ u = arr.1 ∨ u = arr.2) := by
    intro t ht x' hx'
    obtain ⟨hL1, hL2, hL3⟩ := hTriLink3 t ht
    simp only [combTriFinset, liftTri, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · refine ⟨(t.2.1, t.2.2), ?_, ?_, ?_⟩
      · rw [hPi_corner]
      · rw [hPi_corner]; exact hL1
      · intro u hu
        rw [hPi_corner]
        simpa only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu
    · refine ⟨(t.2.2, t.1), ?_, ?_, ?_⟩
      · rw [hPi_corner]
      · rw [hPi_corner]; exact hL2
      · intro u hu
        rw [hPi_corner]
        simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · refine ⟨(t.1, t.2.1), ?_, ?_, ?_⟩
      · rw [hPi_corner]
      · rw [hPi_corner]; exact hL3
      · intro u hu
        rw [hPi_corner]
        simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h

  have hFan_mem : ∀ {us : List (Fin n)} {arr : Fin n × Fin n},
      arr ∈ combLinFanArrows us → arr.1 ∈ us ∧ arr.2 ∈ us := by
    intro us arr harr
    dsimp only [combLinFanArrows] at harr
    rcases List.mem_map.mp harr with ⟨q, _, rfl⟩
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩

  have hFan_not_last_fst : ∀ {us : List (Fin n)}, us.Nodup →
      ∀ (h0 : 0 < us.length) (y : Fin n),
      (us[us.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one), y) ∉ combLinFanArrows us := by
    intro us hus h0 y hmem
    dsimp only [combLinFanArrows] at hmem
    rcases List.mem_map.mp hmem with ⟨q, _, hEq⟩
    have h1 := congr_arg Prod.fst hEq
    dsimp only at h1
    have hq_eq : q.val = us.length - 1 := (hus.getElem_inj_iff).mp h1
    have hq_lt := q.isLt
    omega

  have hFan_not_first_snd : ∀ {us : List (Fin n)}, us.Nodup →
      ∀ (h0 : 0 < us.length) (x : Fin n),
      (x, us[0]'h0) ∉ combLinFanArrows us := by
    intro us hus h0 x hmem
    dsimp only [combLinFanArrows] at hmem
    rcases List.mem_map.mp hmem with ⟨q, _, hEq⟩
    have h2 := congr_arg Prod.snd hEq
    dsimp only at h2
    have hq_eq : q.val + 1 = 0 := (hus.getElem_inj_iff).mp h2
    omega

  have hUnique_sector : ∀ t ∈ tris, ∀ (r : Fin (k + 1)) (u : Fin n),
      u ∉ alpha → u ∈ combTriFinset t →
      ∀ x' ∈ combTriFinset (liftTri t),
      π_cut x' = alpha[r.val]'(by have := r.isLt; omega) →
      x' = if u ∈ minusVerts r then vMinus r else vPlus r := by
    intro t ht r u hu_not hu_in x' hx'_mem hx'_pi
    obtain ⟨arr, hx'_eq, harr_lk, hFin_mem⟩ := hTri_arrow t ht x' hx'_mem
    have hu_3 := hFin_mem u hu_in
    rw [hx'_pi] at hx'_eq harr_lk hu_3
    rw [hx'_eq, hCorner_alpha r arr]
    have hu_ne : u ≠ alpha[r.val]'(by have := r.isLt; omega) := fun h =>
      hu_not (h ▸ List.getElem_mem _)
    have hu_arr : u = arr.1 ∨ u = arr.2 := by
      rcases hu_3 with h | h | h
      · exact absurd h hu_ne
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨_, _, _, _, _, _, hPerm_r, hDisj_r, _, _, _⟩ := hSector r
    have hIff : arr ∈ combLinFanArrows (minusVerts r) ↔ u ∈ minusVerts r := by
      constructor
      · intro harr_mv
        obtain ⟨h1, h2⟩ := hFan_mem harr_mv
        rcases hu_arr with rfl | rfl
        · exact h1
        · exact h2
      · intro hu_mv
        have harr_union := List.mem_append.mp (hPerm_r.mem_iff.mp harr_lk)
        rcases harr_union with harr_pv | harr_mv
        · exfalso
          obtain ⟨h1, h2⟩ := hFan_mem harr_pv
          have hu_pv : u ∈ plusVerts r := by
            rcases hu_arr with rfl | rfl
            · exact h1
            · exact h2
          exact hDisj_r u hu_not ⟨hu_pv, hu_mv⟩
        · exact harr_mv
    by_cases hu_mv : u ∈ minusVerts r
    · have harr_in : arr ∈ combLinFanArrows (minusVerts r) := hIff.mpr hu_mv
      simp only [harr_in, hu_mv, ↓reduceIte]
    · have hnarr : arr ∉ combLinFanArrows (minusVerts r) := fun h => hu_mv (hIff.mp h)
      simp only [hnarr, hu_mv, ↓reduceIte]

  have hCut_edge_sign : ∀ (i : Fin k) (t : CombTri n), t ∈ tris →
      ∀ x'₀ ∈ combTriFinset (liftTri t), ∀ x'₁ ∈ combTriFinset (liftTri t),
      π_cut x'₀ = alpha[i.val]'(by have := i.isLt; omega) →
      π_cut x'₁ = alpha[i.val + 1]'(by have := i.isLt; omega) →
      (x'₀ = vPlus ⟨i.val, by have := i.isLt; omega⟩ ∧
       x'₁ = vPlus ⟨i.val + 1, by have := i.isLt; omega⟩) ∨
      (x'₀ = vMinus ⟨i.val, by have := i.isLt; omega⟩ ∧
       x'₁ = vMinus ⟨i.val + 1, by have := i.isLt; omega⟩) := by
    rintro i ⟨a, b, c⟩ ht x'₀ hx'₀ x'₁ hx'₁ hpi₀ hpi₁
    have hi := i.isLt
    let r₀ : Fin (k + 1) := ⟨i.val, by omega⟩
    let r₁ : Fin (k + 1) := ⟨i.val + 1, by omega⟩
    let v₀ : Fin n := alpha[i.val]'(by omega)
    let v₁ : Fin n := alpha[i.val + 1]'(by omega)
    have hv01 : v₀ ≠ v₁ := by
      intro hEq
      have hidx : i.val = i.val + 1 := (hNodupAlpha.getElem_inj_iff).mp hEq
      omega
    obtain ⟨hpv₀_len, hpv₀_nodup, _, hmv₀_len, hmv₀_nodup, _, hPerm₀, _, hEnd₀_0, hEnd₀_mid, _⟩ :=
      hSector r₀
    obtain ⟨hpv₁_len, hpv₁_nodup, _, hmv₁_len, hmv₁_nodup, _, hPerm₁, _, _, hEnd₁_mid, hEnd₁_k⟩ :=
      hSector r₁
    have hpv₀_pos : 0 < (plusVerts r₀).length := by omega
    have hmv₀_pos : 0 < (minusVerts r₀).length := by omega
    have hpv₁_pos : 0 < (plusVerts r₁).length := by omega
    have hmv₁_pos : 0 < (minusVerts r₁).length := by omega
    have hr₀_ends :
        (plusVerts r₀)[0]'hpv₀_pos = v₁ ∧
        (minusVerts r₀)[(minusVerts r₀).length - 1]'(Nat.sub_lt hmv₀_pos Nat.zero_lt_one) = v₁ := by
      by_cases h0 : i.val = 0
      · obtain ⟨hA, _, _, hD⟩ := hEnd₀_0 h0 hk hpv₀_pos hmv₀_pos
        refine ⟨hA.trans ?_, hD.trans ?_⟩ <;> simp [v₁, h0]
      · obtain ⟨hA, _, _, hD⟩ := hEnd₀_mid ⟨by dsimp [r₀]; omega, hi⟩ hpv₀_pos hmv₀_pos
        exact ⟨hA, hD⟩
    have hr₁_ends :
        (plusVerts r₁)[(plusVerts r₁).length - 1]'(Nat.sub_lt hpv₁_pos Nat.zero_lt_one) = v₀ ∧
        (minusVerts r₁)[0]'hmv₁_pos = v₀ := by
      by_cases hk1 : i.val + 1 < k
      · obtain ⟨_, hB, hC, _⟩ := hEnd₁_mid ⟨by dsimp [r₁]; omega, hk1⟩ hpv₁_pos hmv₁_pos
        exact ⟨hB, hC⟩
      · have hik : i.val + 1 = k := by omega
        obtain ⟨_, hB, hC, _⟩ := hEnd₁_k hik hpv₁_pos hmv₁_pos
        have hsub : k - 1 = i.val := by omega
        refine ⟨hB.trans ?_, hC.trans ?_⟩ <;> simp [v₀, hsub]
    have hPosHelper : ∀ u : Fin n,
        slitCorner alpha hk_len minusVerts v₀ (v₁, u) = vPlus r₀ ∧
        slitCorner alpha hk_len minusVerts v₁ (u, v₀) = vPlus r₁ := by
      intro u
      have hn0 : (v₁, u) ∉ combLinFanArrows (minusVerts r₀) := by
        rw [← hr₀_ends.2]
        exact hFan_not_last_fst hmv₀_nodup hmv₀_pos u
      have hn1 : (u, v₀) ∉ combLinFanArrows (minusVerts r₁) := by
        rw [← hr₁_ends.2]
        exact hFan_not_first_snd hmv₁_nodup hmv₁_pos u
      refine ⟨?_, ?_⟩
      · rw [show v₀ = alpha[r₀.val]'(by omega) from rfl, hCorner_alpha r₀ (v₁, u)]
        simp only [hn0, ↓reduceIte]
      · rw [show v₁ = alpha[r₁.val]'(by omega) from rfl, hCorner_alpha r₁ (u, v₀)]
        simp only [hn1, ↓reduceIte]
    have hNegHelper : ∀ u : Fin n,
        (u, v₁) ∈ combLinkArrows tris v₀ →
        (v₀, u) ∈ combLinkArrows tris v₁ →
        slitCorner alpha hk_len minusVerts v₀ (u, v₁) = vMinus r₀ ∧
        slitCorner alpha hk_len minusVerts v₁ (v₀, u) = vMinus r₁ := by
      intro u hlk₀ hlk₁
      have hnot_pv₀ : (u, v₁) ∉ combLinFanArrows (plusVerts r₀) := by
        rw [← hr₀_ends.1]
        exact hFan_not_first_snd hpv₀_nodup hpv₀_pos u
      have hnot_pv₁ : (v₀, u) ∉ combLinFanArrows (plusVerts r₁) := by
        rw [← hr₁_ends.1]
        exact hFan_not_last_fst hpv₁_nodup hpv₁_pos u
      have hmv_in₀ : (u, v₁) ∈ combLinFanArrows (minusVerts r₀) := by
        rcases List.mem_append.mp (hPerm₀.mem_iff.mp hlk₀) with hpv | hmv
        · exact absurd hpv hnot_pv₀
        · exact hmv
      have hmv_in₁ : (v₀, u) ∈ combLinFanArrows (minusVerts r₁) := by
        rcases List.mem_append.mp (hPerm₁.mem_iff.mp hlk₁) with hpv | hmv
        · exact absurd hpv hnot_pv₁
        · exact hmv
      refine ⟨?_, ?_⟩
      · rw [show v₀ = alpha[r₀.val]'(by omega) from rfl, hCorner_alpha r₀ (u, v₁)]
        simp only [hmv_in₀, ↓reduceIte]
      · rw [show v₁ = alpha[r₁.val]'(by omega) from rfl, hCorner_alpha r₁ (v₀, u)]
        simp only [hmv_in₁, ↓reduceIte]
    obtain ⟨hL1, hL2, hL3⟩ := hTriLink3 (a, b, c) ht
    dsimp only at hL1 hL2 hL3
    simp only [combTriFinset, liftTri, Finset.mem_insert, Finset.mem_singleton] at hx'₀ hx'₁
    rcases hx'₀ with rfl | rfl | rfl <;> rcases hx'₁ with rfl | rfl | rfl
    · exfalso; exact hv01 (hpi₀.symm.trans hpi₁)
    · rw [hPi_corner] at hpi₀ hpi₁
      subst hpi₀; subst hpi₁
      exact Or.inl (hPosHelper c)
    · rw [hPi_corner] at hpi₀ hpi₁
      subst hpi₀; subst hpi₁
      exact Or.inr (hNegHelper b hL1 hL3)
    · rw [hPi_corner] at hpi₀ hpi₁
      subst hpi₀; subst hpi₁
      exact Or.inr (hNegHelper c hL2 hL1)
    · exfalso; exact hv01 (hpi₀.symm.trans hpi₁)
    · rw [hPi_corner] at hpi₀ hpi₁
      subst hpi₀; subst hpi₁
      exact Or.inl (hPosHelper a)
    · rw [hPi_corner] at hpi₀ hpi₁
      subst hpi₀; subst hpi₁
      exact Or.inl (hPosHelper b)
    · rw [hPi_corner] at hpi₀ hpi₁
      subst hpi₀; subst hpi₁
      exact Or.inr (hNegHelper a hL3 hL2)
    · exfalso; exact hv01 (hpi₀.symm.trans hpi₁)

  
  refine ⟨hConj1, ?_⟩
  intro w₁ hw₁_car w₂ hw₂_car
  constructor
  · 
    intro hEq
    rcases hw₁_car with ⟨t₁_cut, ht₁_cut, hw₁⟩
    rcases hw₂_car with ⟨t₂_cut, ht₂_cut, hw₂⟩
    rw [hTrisCutEq] at ht₁_cut ht₂_cut
    rcases List.mem_map.mp ht₁_cut with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp ht₂_cut with ⟨t₂, ht₂, rfl⟩
    let w : Fin n → ℝ := pushBary π_cut w₁
    have hw_eq2 : pushBary π_cut w₂ = w := hEq.symm
    have hw_simp1 : w ∈ simplexCarrier n (combTriFinset t₁) := hPush_mem_simplex t₁ w₁ hw₁
    have hw_nonneg : ∀ v : Fin n, 0 ≤ w v := hw_simp1.1
    have hw_sum : ∑ v : Fin n, w v = 1 := hw_simp1.2.1

    have hEq_of_same_lifts :
        (∀ v : Fin n, 0 < w v →
          ∀ x'₁ ∈ combTriFinset (liftTri t₁),
          ∀ x'₂ ∈ combTriFinset (liftTri t₂),
          π_cut x'₁ = v → π_cut x'₂ = v → x'₁ = x'₂) →
        w₁ = w₂ := by
      intro hSame
      ext z'
      let v : Fin n := π_cut z'
      rcases lt_or_eq_of_le (hw_nonneg v) with hv_pos | hv_zero
      · obtain ⟨x'₁, hx'₁_mem, hx'₁_pi, _, _⟩ := hPos_lift t₁ ht₁ w₁ hw₁ v hv_pos
        obtain ⟨x'₂, hx'₂_mem, hx'₂_pi, _, _⟩ :=
          hPos_lift t₂ ht₂ w₂ hw₂ v (by rw [hw_eq2]; exact hv_pos)
        have hx12 : x'₁ = x'₂ := hSame v hv_pos x'₁ hx'₁_mem x'₂ hx'₂_mem hx'₁_pi hx'₂_pi
        by_cases hz : z' = x'₁
        · have hz2 : z' = x'₂ := hz.trans hx12
          have h1 : w₁ z' = w v := by
            rw [hz, ← hFiber_tri t₁ ht₁ w₁ hw₁ x'₁ hx'₁_mem, hx'₁_pi]
          have h2 : w₂ z' = w v := by
            rw [hz2, ← hw_eq2, ← hFiber_tri t₂ ht₂ w₂ hw₂ x'₂ hx'₂_mem, hx'₂_pi]
          exact h1.trans h2.symm
        · have hz_not1 : z' ∉ combTriFinset (liftTri t₁) := fun hz_in =>
            hz (hInj_tri t₁ ht₁ z' hz_in x'₁ hx'₁_mem hx'₁_pi.symm)
          have hz_not2 : z' ∉ combTriFinset (liftTri t₂) := fun hz_in =>
            hz ((hInj_tri t₂ ht₂ z' hz_in x'₂ hx'₂_mem hx'₂_pi.symm).trans hx12.symm)
          rw [hw₁.2.2 z' hz_not1, hw₂.2.2 z' hz_not2]
      · have hw1_z : w₁ z' = 0 := by
          by_cases hz1 : z' ∈ combTriFinset (liftTri t₁)
          · rw [← hFiber_tri t₁ ht₁ w₁ hw₁ z' hz1]
            exact hv_zero.symm
          · exact hw₁.2.2 z' hz1
        have hw2_z : w₂ z' = 0 := by
          by_cases hz2 : z' ∈ combTriFinset (liftTri t₂)
          · rw [← hFiber_tri t₂ ht₂ w₂ hw₂ z' hz2, hw_eq2]
            exact hv_zero.symm
          · exact hw₂.2.2 z' hz2
        exact hw1_z.trans hw2_z.symm

    by_cases hUn : ∃ u : Fin n, 0 < w u ∧ u ∉ alpha
    · 
      obtain ⟨u, hu_pos, hu_not⟩ := hUn
      obtain ⟨_, _, _, _, hu_t₁⟩ := hPos_lift t₁ ht₁ w₁ hw₁ u hu_pos
      obtain ⟨_, _, _, _, hu_t₂⟩ :=
        hPos_lift t₂ ht₂ w₂ hw₂ u (by rw [hw_eq2]; exact hu_pos)
      left
      apply hEq_of_same_lifts
      intro v _ x'₁ hx'₁_mem x'₂ hx'₂_mem hx'₁_pi hx'₂_pi
      by_cases hv_alpha : v ∈ alpha
      · obtain ⟨r_nat, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hv_alpha
        let r : Fin (k + 1) := ⟨r_nat, by omega⟩
        have h1 := hUnique_sector t₁ ht₁ r u hu_not hu_t₁ x'₁ hx'₁_mem (hx'₁_pi.trans hr_eq.symm)
        have h2 := hUnique_sector t₂ ht₂ r u hu_not hu_t₂ x'₂ hx'₂_mem (hx'₂_pi.trans hr_eq.symm)
        exact h1.trans h2.symm
      · obtain ⟨arr₁, hx'₁_eq, _, _⟩ := hTri_arrow t₁ ht₁ x'₁ hx'₁_mem
        obtain ⟨arr₂, hx'₂_eq, _, _⟩ := hTri_arrow t₂ ht₂ x'₂ hx'₂_mem
        rw [hx'₁_pi] at hx'₁_eq
        rw [hx'₂_pi] at hx'₂_eq
        rw [hx'₁_eq, hx'₂_eq, hCorner_unsplit v arr₁ hv_alpha, hCorner_unsplit v arr₂ hv_alpha]
    · 
      have hSub : ∀ v : Fin n, 0 < w v → v ∈ alpha := by
        intro v hv_pos
        by_contra hv_not
        exact hUn ⟨v, hv_pos, hv_not⟩
      let I_w : Finset (Fin (k + 1)) :=
        Finset.univ.filter (fun r : Fin (k + 1) =>
          0 < w (alpha[r.val]'(by have := r.isLt; omega)))
      have hIw : I_w.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hEmpty
        have hall0 : ∀ v : Fin n, w v = 0 := by
          intro v
          rcases lt_or_eq_of_le (hw_nonneg v) with hv_pos | hv_zero
          · exfalso
            obtain ⟨r_nat, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp (hSub v hv_pos)
            let r : Fin (k + 1) := ⟨r_nat, by omega⟩
            have hr_mem : r ∈ I_w := by
              simp only [I_w, Finset.mem_filter, Finset.mem_univ, true_and]
              simpa only [r, hr_eq] using hv_pos
            rw [hEmpty] at hr_mem
            simp at hr_mem
          · exact hv_zero.symm
        have hsum0 : ∑ v : Fin n, w v = 0 := Finset.sum_eq_zero fun v _ => hall0 v
        linarith
      let r₀ : Fin (k + 1) := I_w.min' hIw
      let r₁ : Fin (k + 1) := I_w.max' hIw
      have hr₀_mem : r₀ ∈ I_w := Finset.min'_mem I_w hIw
      have hr₁_mem : r₁ ∈ I_w := Finset.max'_mem I_w hIw
      have hr₀_pos : 0 < w (alpha[r₀.val]'(by have := r₀.isLt; omega)) :=
        (Finset.mem_filter.mp hr₀_mem).2
      have hr₁_pos : 0 < w (alpha[r₁.val]'(by have := r₁.isLt; omega)) :=
        (Finset.mem_filter.mp hr₁_mem).2
      obtain ⟨_, _, _, _, hv₀_in_t₁⟩ := hPos_lift t₁ ht₁ w₁ hw₁ _ hr₀_pos
      obtain ⟨_, _, _, _, hv₁_in_t₁⟩ := hPos_lift t₁ ht₁ w₁ hw₁ _ hr₁_pos
      have hr₀_le_r₁ : r₀.val ≤ r₁.val := Finset.min'_le I_w r₁ hr₁_mem
      have hnot_gap2 : ¬ (r₀.val + 2 ≤ r₁.val) := fun hgap =>
        hChordless r₀ r₁ hgap t₁ ht₁ ⟨hv₀_in_t₁, hv₁_in_t₁⟩
      have hr_cases : r₁.val = r₀.val ∨ r₁.val = r₀.val + 1 := by omega
      rcases hr_cases with hr_eq_val | hr_succ_val
      · 
        let v₀ : Fin n := alpha[r₀.val]'(by have := r₀.isLt; omega)
        have hw_other0 : ∀ v : Fin n, v ≠ v₀ → w v = 0 := by
          intro v hv_ne
          rcases lt_or_eq_of_le (hw_nonneg v) with hv_pos | hv_zero
          · exfalso
            obtain ⟨q_nat, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp (hSub v hv_pos)
            let q : Fin (k + 1) := ⟨q_nat, by omega⟩
            have hq_mem : q ∈ I_w := by
              simp only [I_w, Finset.mem_filter, Finset.mem_univ, true_and]
              simpa only [q, hq_eq] using hv_pos
            have hle1 : r₀.val ≤ q.val := Finset.min'_le I_w q hq_mem
            have hle2 : q.val ≤ r₁.val := Finset.le_max' I_w q hq_mem
            have hq_val : q_nat = r₀.val := by
              dsimp only [q] at hle1 hle2
              omega
            apply hv_ne
            rw [← hq_eq]
            simp only [v₀, hq_val]
          · exact hv_zero.symm
        obtain ⟨x'₁, hx'₁_mem, hx'₁_pi, _, _⟩ := hPos_lift t₁ ht₁ w₁ hw₁ v₀ hr₀_pos
        obtain ⟨x'₂, hx'₂_mem, hx'₂_pi, _, _⟩ :=
          hPos_lift t₂ ht₂ w₂ hw₂ v₀ (by rw [hw_eq2]; exact hr₀_pos)
        have hw₁_single : w₁ = (Pi.single x'₁ (1 : ℝ) : Fin n_cut → ℝ) := by
          refine hExpand1 w₁ x'₁ ?_ hw₁.2.1
          intro z' hz'
          by_cases hzin : z' ∈ combTriFinset (liftTri t₁)
          · have hpi_ne : π_cut z' ≠ v₀ := fun hpi =>
              hz' (hInj_tri t₁ ht₁ z' hzin x'₁ hx'₁_mem (hpi.trans hx'₁_pi.symm))
            rw [← hFiber_tri t₁ ht₁ w₁ hw₁ z' hzin]
            exact hw_other0 (π_cut z') hpi_ne
          · exact hw₁.2.2 z' hzin
        have hw₂_single : w₂ = (Pi.single x'₂ (1 : ℝ) : Fin n_cut → ℝ) := by
          refine hExpand1 w₂ x'₂ ?_ hw₂.2.1
          intro z' hz'
          by_cases hzin : z' ∈ combTriFinset (liftTri t₂)
          · have hpi_ne : π_cut z' ≠ v₀ := fun hpi =>
              hz' (hInj_tri t₂ ht₂ z' hzin x'₂ hx'₂_mem (hpi.trans hx'₂_pi.symm))
            rw [← hFiber_tri t₂ ht₂ w₂ hw₂ z' hzin, hw_eq2]
            exact hw_other0 (π_cut z') hpi_ne
          · exact hw₂.2.2 z' hzin
        have hx'₁_fib := (hFiber_alpha r₀ x'₁).mp hx'₁_pi
        have hx'₂_fib := (hFiber_alpha r₀ x'₂).mp hx'₂_pi
        have hRealizeVertex :
            ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
              ((1 - lam) • (Pi.single (bdry_cut[M_in + i.val]'(by
                  have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ) +
               lam • (Pi.single (bdry_cut[M_in + i.val + 1]'(by
                  have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)) =
                (Pi.single (vPlus r₀) (1 : ℝ) : Fin n_cut → ℝ) ∧
              ((1 - lam) • (Pi.single (bdry_cut[(L - i.val) % L]'(by
                  rw [hLen]; exact Nat.mod_lt _ (Nat.add_pos_right _ hk))) (1 : ℝ) : Fin n_cut → ℝ) +
               lam • (Pi.single (bdry_cut[L - 1 - i.val]'(by
                  have hi := i.isLt; dsimp only [L, M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)) =
                (Pi.single (vMinus r₀) (1 : ℝ) : Fin n_cut → ℝ) := by
          by_cases hr₀_lt : r₀.val < k
          · let i : Fin k := ⟨r₀.val, hr₀_lt⟩
            refine ⟨i, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
            · rw [hBdry_R0 i]
              have hr_eq : (⟨i.val, by have := i.isLt; omega⟩ : Fin (k + 1)) = r₀ :=
                Fin.ext rfl
              rw [hr_eq, sub_zero, one_smul, zero_smul, add_zero]
            · rw [hBdry_L0 i]
              have hr_eq : (⟨i.val, by have := i.isLt; omega⟩ : Fin (k + 1)) = r₀ :=
                Fin.ext rfl
              rw [hr_eq, sub_zero, one_smul, zero_smul, add_zero]
          · have hr₀_k : r₀.val = k := by have := r₀.isLt; omega
            let i : Fin k := ⟨k - 1, by omega⟩
            refine ⟨i, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
            · rw [hBdry_R1 i]
              have hr_eq : (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (k + 1)) = r₀ := by
                apply Fin.ext
                dsimp only [i]
                omega
              rw [hr_eq, sub_self, zero_smul, one_smul, zero_add]
            · rw [hBdry_L1 i]
              have hr_eq : (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (k + 1)) = r₀ := by
                apply Fin.ext
                dsimp only [i]
                omega
              rw [hr_eq, sub_self, zero_smul, one_smul, zero_add]
        rcases hx'₁_fib with rfl | rfl <;> rcases hx'₂_fib with rfl | rfl
        · exact Or.inl (hw₁_single.trans hw₂_single.symm)
        · obtain ⟨i, lam, hlam, hwR_eq, hwL_eq⟩ := hRealizeVertex
          exact Or.inr ⟨i, lam, hlam, Or.inr ⟨hw₁_single.trans hwR_eq.symm, hw₂_single.trans hwL_eq.symm⟩⟩
        · obtain ⟨i, lam, hlam, hwR_eq, hwL_eq⟩ := hRealizeVertex
          exact Or.inr ⟨i, lam, hlam, Or.inl ⟨hw₁_single.trans hwL_eq.symm, hw₂_single.trans hwR_eq.symm⟩⟩
        · exact Or.inl (hw₁_single.trans hw₂_single.symm)
      · 
        have hi_lt : r₀.val < k := by have := r₁.isLt; omega
        let i : Fin k := ⟨r₀.val, hi_lt⟩
        let v₀ : Fin n := alpha[i.val]'(by omega)
        let v₁ : Fin n := alpha[i.val + 1]'(by omega)
        have hv01 : v₀ ≠ v₁ := by
          intro hEq_v
          have hidx : i.val = i.val + 1 := (hNodupAlpha.getElem_inj_iff).mp hEq_v
          omega
        have hw_v0_pos : 0 < w v₀ := hr₀_pos
        have hw_v1_pos : 0 < w v₁ := by
          have hv1_eq : v₁ = alpha[r₁.val]'(by have := r₁.isLt; omega) := by
            dsimp only [v₁, i]
            simp only [hr_succ_val]
          rw [hv1_eq]
          exact hr₁_pos
        have hw_other0 : ∀ v : Fin n, v ≠ v₀ → v ≠ v₁ → w v = 0 := by
          intro v hne0 hne1
          rcases lt_or_eq_of_le (hw_nonneg v) with hv_pos | hv_zero
          · exfalso
            obtain ⟨q_nat, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp (hSub v hv_pos)
            let q : Fin (k + 1) := ⟨q_nat, by omega⟩
            have hq_mem : q ∈ I_w := by
              simp only [I_w, Finset.mem_filter, Finset.mem_univ, true_and]
              simpa only [q, hq_eq] using hv_pos
            have hle1 : r₀.val ≤ q.val := Finset.min'_le I_w q hq_mem
            have hle2 : q.val ≤ r₁.val := Finset.le_max' I_w q hq_mem
            have hq_cases : q_nat = i.val ∨ q_nat = i.val + 1 := by
              dsimp only [q, i] at hle1 hle2 ⊢
              omega
            rcases hq_cases with hq0 | hq1
            · apply hne0
              rw [← hq_eq]
              simp only [v₀, hq0]
            · apply hne1
              rw [← hq_eq]
              simp only [v₁, hq1]
          · exact hv_zero.symm
        obtain ⟨_, hw_sum2_raw⟩ := hExpand2 w v₀ v₁ hv01 hw_other0
        have hw_sum2 : w v₀ + w v₁ = 1 := hw_sum2_raw.symm.trans hw_sum
        let lam : ℝ := w v₁
        have hlam : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hw_nonneg v₁, by dsimp [lam]; linarith [hw_nonneg v₀]⟩
        have hw_v0_eq : w v₀ = 1 - lam := by dsimp [lam]; linarith
        let wR : Fin n_cut → ℝ :=
          (1 - lam) • (Pi.single (bdry_cut[M_in + i.val]'(by
            dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ) +
          lam • (Pi.single (bdry_cut[M_in + i.val + 1]'(by
            dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)
        let wL : Fin n_cut → ℝ :=
          (1 - lam) • (Pi.single (bdry_cut[(L - i.val) % L]'(by
            rw [hLen]; exact Nat.mod_lt _ (Nat.add_pos_right _ hk))) (1 : ℝ) : Fin n_cut → ℝ) +
          lam • (Pi.single (bdry_cut[L - 1 - i.val]'(by
            dsimp only [L, M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)
        have hwR_form :
            wR = (1 - lam) • (Pi.single (vPlus ⟨i.val, by omega⟩) (1 : ℝ) : Fin n_cut → ℝ) +
                 lam • (Pi.single (vPlus ⟨i.val + 1, by omega⟩) (1 : ℝ) : Fin n_cut → ℝ) := by
          dsimp only [wR]
          rw [hBdry_R0 i, hBdry_R1 i]
        have hwL_form :
            wL = (1 - lam) • (Pi.single (vMinus ⟨i.val, by omega⟩) (1 : ℝ) : Fin n_cut → ℝ) +
                 lam • (Pi.single (vMinus ⟨i.val + 1, by omega⟩) (1 : ℝ) : Fin n_cut → ℝ) := by
          dsimp only [wL]
          rw [hBdry_L0 i, hBdry_L1 i]
        have hClassify : ∀ (t : CombTri n), t ∈ tris →
            ∀ w' ∈ simplexCarrier n_cut (combTriFinset (liftTri t)),
            pushBary π_cut w' = w → w' = wR ∨ w' = wL := by
          intro t ht w' hw' hw'_push
          obtain ⟨x'₀, hx'₀_mem, hx'₀_pi, hx'₀_val, _⟩ :=
            hPos_lift t ht w' hw' v₀ (by rw [hw'_push]; exact hw_v0_pos)
          obtain ⟨x'₁, hx'₁_mem, hx'₁_pi, hx'₁_val, _⟩ :=
            hPos_lift t ht w' hw' v₁ (by rw [hw'_push]; exact hw_v1_pos)
          rw [hw'_push, hw_v0_eq] at hx'₀_val
          rw [hw'_push] at hx'₁_val
          have hx01 : x'₀ ≠ x'₁ := fun h => hv01 (hx'₀_pi.symm.trans (h ▸ hx'₁_pi))
          have hw'_other0 : ∀ z' : Fin n_cut, z' ≠ x'₀ → z' ≠ x'₁ → w' z' = 0 := by
            intro z' hz0 hz1
            by_cases hzin : z' ∈ combTriFinset (liftTri t)
            · have hpi0 : π_cut z' ≠ v₀ := fun hpi =>
                hz0 (hInj_tri t ht z' hzin x'₀ hx'₀_mem (hpi.trans hx'₀_pi.symm))
              have hpi1 : π_cut z' ≠ v₁ := fun hpi =>
                hz1 (hInj_tri t ht z' hzin x'₁ hx'₁_mem (hpi.trans hx'₁_pi.symm))
              rw [← hFiber_tri t ht w' hw' z' hzin, hw'_push]
              exact hw_other0 (π_cut z') hpi0 hpi1
            · exact hw'.2.2 z' hzin
          obtain ⟨hw'_exp, _⟩ := hExpand2 w' x'₀ x'₁ hx01 hw'_other0
          rw [hx'₀_val] at hw'_exp
          change w' = (1 - lam) • (Pi.single x'₀ (1 : ℝ) : Fin n_cut → ℝ) +
                      w' x'₁ • (Pi.single x'₁ (1 : ℝ) : Fin n_cut → ℝ) at hw'_exp
          rw [hx'₁_val] at hw'_exp
          rcases hCut_edge_sign i t ht x'₀ hx'₀_mem x'₁ hx'₁_mem hx'₀_pi hx'₁_pi with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (hw'_exp.trans hwR_form.symm)
          · exact Or.inr (hw'_exp.trans hwL_form.symm)
        rcases hClassify t₁ ht₁ w₁ hw₁ rfl with hw₁_R | hw₁_L <;>
          rcases hClassify t₂ ht₂ w₂ hw₂ hw_eq2 with hw₂_R | hw₂_L
        · exact Or.inl (hw₁_R.trans hw₂_R.symm)
        · exact Or.inr ⟨i, lam, hlam, Or.inr ⟨hw₁_R, hw₂_L⟩⟩
        · exact Or.inr ⟨i, lam, hlam, Or.inl ⟨hw₁_L, hw₂_R⟩⟩
        · exact Or.inl (hw₁_L.trans hw₂_L.symm)
  · 
    rintro (rfl | ⟨i, lam, _, hcases⟩)
    · rfl
    · dsimp only at hcases
      have hPushRL :
          pushBary π_cut
            ((1 - lam) • (Pi.single (bdry_cut[(L - i.val) % L]'(by
                rw [hLen]; exact Nat.mod_lt _ (Nat.add_pos_right _ hk))) (1 : ℝ) : Fin n_cut → ℝ) +
             lam • (Pi.single (bdry_cut[L - 1 - i.val]'(by
                have hi := i.isLt; dsimp only [L, M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)) =
          pushBary π_cut
            ((1 - lam) • (Pi.single (bdry_cut[M_in + i.val]'(by
                have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ) +
             lam • (Pi.single (bdry_cut[M_in + i.val + 1]'(by
                have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) (1 : ℝ) : Fin n_cut → ℝ)) := by
        rw [hBdry_L0 i, hBdry_L1 i, hBdry_R0 i, hBdry_R1 i,
          hPush_add, hPush_add, hPush_smul, hPush_smul, hPush_smul, hPush_smul,
          hPush_single, hPush_single, hPush_single, hPush_single,
          hPi_vMinus, hPi_vMinus, hPi_vPlus, hPi_vPlus]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hPushRL
      · exact hPushRL.symm


theorem comb_annulus_shortest_seam_slit_to_disk : ∀ (n : ℕ) (tris : List (CombTri n)) (cyc_in cyc_out : List (Fin n))
      (hIn : 0 < cyc_in.length) (hOut : 0 < cyc_out.length),
      IsCombOrientedSurf2 n tris →
      combNegTwoChi n tris = 0 →
      (h3In : 3 ≤ cyc_in.length) → (h3Out : 3 ≤ cyc_out.length) →
      cyc_in.Nodup → cyc_out.Nodup →
      Disjoint ({v : Fin n | v ∈ cyc_in}) ({v : Fin n | v ∈ cyc_out}) →
      (combBdryEdges tris).Perm (cycEdgeList cyc_in ++ cycEdgeList cyc_out) →
      ∃ (n_cut k s_in s_out : ℕ) (tris_cut : List (CombTri n_cut))
        (π_cut : Fin n_cut → Fin n) (bdry_cut : List (Fin n_cut))
        (hk : 1 ≤ k)
        (hLen : bdry_cut.length = cyc_in.length + k + cyc_out.length + k),
        let M_in := cyc_in.length
        let M_out := cyc_out.length
        let L := M_in + k + M_out + k
        IsCombOrientedSurf2 n_cut tris_cut ∧
        combNegTwoChi n_cut tris_cut = -2 ∧
        IsCombBdryCycle tris_cut bdry_cut ∧
        pushBary π_cut '' combCarrier n_cut tris_cut = combCarrier n tris ∧
        (∀ j : ℕ, ∀ hj : j ≤ M_in,
          π_cut (bdry_cut[j]'(by dsimp only [M_in] at *; omega)) =
            cycGet cyc_in hIn ((s_in : ℤ) + (j : ℤ))) ∧
        (∀ j : ℕ, ∀ hj : j ≤ M_out,
          let hRev : 0 < cyc_out.reverse.length :=
            Nat.lt_of_lt_of_eq hOut cyc_out.length_reverse.symm
          π_cut (bdry_cut[M_in + k + M_out - j]'(by dsimp only [M_in, M_out] at *; omega)) =
            cycGet cyc_out.reverse hRev ((s_out : ℤ) + (j : ℤ))) ∧
        (∀ i : ℕ, ∀ hi : i ≤ k,
          π_cut (bdry_cut[(L - i) % L]'(by
            rw [hLen]; exact Nat.mod_lt _ (Nat.add_pos_right _ hk))) =
            π_cut (bdry_cut[M_in + i]'(by dsimp only [M_in, M_out] at *; omega))) ∧
        (∀ w₁ ∈ combCarrier n_cut tris_cut, ∀ w₂ ∈ combCarrier n_cut tris_cut,
          pushBary π_cut w₁ = pushBary π_cut w₂ ↔
            w₁ = w₂ ∨
            ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
              let wR : Fin n_cut → ℝ :=
                (1 - lam) • Pi.single (bdry_cut[M_in + i.val]'(by
                  have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) 1 +
                lam • Pi.single (bdry_cut[M_in + i.val + 1]'(by
                  have hi := i.isLt; dsimp only [M_in, M_out] at *; omega)) 1
              let wL : Fin n_cut → ℝ :=
                (1 - lam) • Pi.single (bdry_cut[(L - i.val) % L]'(by
                  rw [hLen]; exact Nat.mod_lt _ (Nat.add_pos_right _ hk))) 1 +
                lam • Pi.single (bdry_cut[L - 1 - i.val]'(by
                  have hi := i.isLt; dsimp only [L, M_in, M_out] at *; omega)) 1
              (w₁ = wL ∧ w₂ = wR) ∨ (w₁ = wR ∧ w₂ = wL)) :=
by
  intro n tris cyc_in cyc_out hIn hOut hSurf hChi h3In h3Out hNodupIn hNodupOut hDisj hPerm
  obtain ⟨k, s_in, s_out, alpha, hk_len, plusVerts, minusVerts, hData⟩ :=
    exists_shortest_seam_slit_data n tris cyc_in cyc_out hIn hOut
      hSurf h3In h3Out hNodupIn hNodupOut hDisj hPerm
  have hk : 1 ≤ k := hData.1
  let n_cut : ℕ := n + (k + 1)
  let π_cut : Fin n_cut → Fin n := slitPi alpha hk_len
  let tris_cut : List (CombTri n_cut) := slitTris tris alpha hk_len minusVerts
  let bdry_cut : List (Fin n_cut) :=
    slitBdryCut cyc_in cyc_out hIn hOut s_in s_out alpha hk_len
  have hLen : bdry_cut.length = cyc_in.length + k + cyc_out.length + k := by
    dsimp only [bdry_cut, slitBdryCut]
    simp only [List.length_append, List.length_singleton, List.length_map,
      List.length_range, List.length_finRange]
    omega
  have hSurfCut : IsCombOrientedSurf2 n_cut tris_cut :=
    slit_annulus_is_comb_oriented_surf2 n k s_in s_out tris cyc_in cyc_out hIn hOut
      alpha hk_len plusVerts minusVerts hSurf h3In h3Out hNodupIn hNodupOut hPerm hData
  obtain ⟨hChiCut, hBdryCyc, hInMap, hOutMap, hCutPair⟩ :=
    slit_annulus_bdry_cycle_and_euler n k s_in s_out tris cyc_in cyc_out hIn hOut
      alpha hk_len plusVerts minusVerts hSurf hChi h3In h3Out hNodupIn hNodupOut
      hDisj hPerm hData hk hLen
  obtain ⟨hImgPush, hTwinIff⟩ :=
    slit_annulus_push_bary_and_twin_iff n k s_in s_out tris cyc_in cyc_out hIn hOut
      alpha hk_len plusVerts minusVerts hSurf h3In h3Out hData hk hLen
  exact ⟨n_cut, k, s_in, s_out, tris_cut, π_cut, bdry_cut, hk, hLen,
    hSurfCut, hChiCut, hBdryCyc, hImgPush, hInMap, hOutMap, hCutPair, hTwinIff⟩


theorem comb_oriented_disk_three_to_four_subdiv : ∀ (n : ℕ) (tris : List (CombTri n)) (bdry : List (Fin n)),
      IsCombOrientedSurf2 n tris →
      combNegTwoChi n tris = -2 →
      IsCombBdryCycle tris bdry →
      (h3 : bdry.length = 3) →
      ∃ (tris₄ : List (CombTri (n + 1))) (bdry₄ : List (Fin (n + 1)))
        (π : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        (h4 : bdry₄.length = 4),
        IsCombOrientedSurf2 (n + 1) tris₄ ∧
        combNegTwoChi (n + 1) tris₄ = -2 ∧
        IsCombBdryCycle tris₄ bdry₄ ∧
        Set.BijOn π (combCarrier (n + 1) tris₄) (combCarrier n tris) ∧
        π (Pi.single (bdry₄[0]'(by omega)) (1 : ℝ)) =
          Pi.single (bdry[0]'(by omega)) (1 : ℝ) ∧
        π (Pi.single (bdry₄[1]'(by omega)) (1 : ℝ)) =
          (1 / 2 : ℝ) • Pi.single (bdry[0]'(by omega)) (1 : ℝ) +
          (1 / 2 : ℝ) • Pi.single (bdry[1]'(by omega)) (1 : ℝ) ∧
        π (Pi.single (bdry₄[2]'(by omega)) (1 : ℝ)) =
          Pi.single (bdry[1]'(by omega)) (1 : ℝ) ∧
        π (Pi.single (bdry₄[3]'(by omega)) (1 : ℝ)) =
          Pi.single (bdry[2]'(by omega)) (1 : ℝ) :=
by
  intro n tris bdry hSurf hChi
  rcases bdry with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, rest_bdry⟩⟩⟩⟩
  · intro _ h3; simp at h3
  · intro _ h3; simp at h3
  · intro _ h3; simp at h3
  swap
  · intro _ h3; simp at h3
  intro hBdry h3

  
  let linArrows : ∀ {α : Type}, List α → List (α × α) := fun L => L.zip L.tail
  have hLinEq : ∀ {α : Type} (L : List α),
      ((List.finRange (L.length - 1)).map fun i =>
        (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) = linArrows L := by
    intro α L
    apply List.ext_getElem
    · simp [linArrows]
    · intro i hi₁ hi₂
      simp [linArrows]
  have hCycEq : ∀ {α : Type} (u₀ : α) (rest : List α),
      cycEdgeList (u₀ :: rest) = linArrows ((u₀ :: rest) ++ [u₀]) := by
    intro α u₀ rest
    unfold cycEdgeList
    apply List.ext_getElem
    · simp [linArrows]
    · intro i hi₁ hi₂
      simp only [List.length_map, List.length_finRange] at hi₁
      simp only [List.getElem_map, List.getElem_finRange,
        linArrows, List.getElem_zip, List.getElem_tail]
      refine Prod.ext (List.getElem_append_left hi₁).symm ?_
      by_cases hlt : i < rest.length
      · have hmod : (i + 1) % (rest.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp [hmod, List.getElem_append_left hlt]
      · have heq : i + 1 = (u₀ :: rest).length := by
          simp only [List.length_cons] at hi₁ ⊢
          omega
        simp [heq]
  have hLinMap : ∀ {α β : Type} (f : α → β) (L : List α),
      (linArrows L).map (Prod.map f f) = linArrows (L.map f) := by
    intro α β f L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' =>
        change (f a, f b) :: ((b :: rest').zip rest').map (Prod.map f f) =
          (f a, f b) :: ((b :: rest').map f).zip (rest'.map f)
        exact congrArg ((f a, f b) :: ·) ih
  have hLinSplit : ∀ {α : Type} (xs : List α) (a : α) (ys : List α),
      linArrows (xs ++ a :: ys) = linArrows (xs ++ [a]) ++ linArrows (a :: ys) := by
    intro α xs a ys
    induction xs with
    | nil => rfl
    | cons x₀ xs' ih =>
      cases xs' with
      | nil => rfl
      | cons x₁ xs'' =>
        change (x₀, x₁) :: linArrows ((x₁ :: xs'') ++ a :: ys) =
          (x₀, x₁) :: (linArrows ((x₁ :: xs'') ++ [a]) ++ linArrows (a :: ys))
        exact congrArg ((x₀, x₁) :: ·) ih
  have hMemLinSplit : ∀ {α : Type} {L : List α} {a b : α},
      (a, b) ∈ linArrows L → ∃ xs ys : List α, L = xs ++ a :: b :: ys := by
    intro α L a b hmem
    induction L with
    | nil => simp [linArrows] at hmem
    | cons x rest ih =>
      cases rest with
      | nil => simp [linArrows] at hmem
      | cons y rest' =>
        change (a, b) ∈ (x, y) :: linArrows (y :: rest') at hmem
        rcases List.mem_cons.mp hmem with heq | htail
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨[], rest', rfl⟩
        · obtain ⟨xs, ys, hEq⟩ := ih htail
          exact ⟨x :: xs, ys, by simp [hEq]⟩
  have hListSnoc : ∀ {α : Type} (l : List α), l ≠ [] → ∃ init : List α, ∃ z : α, l = init ++ [z] := by
    intro α l hne
    rcases List.eq_nil_or_concat l with rfl | ⟨init, z, rfl⟩
    · exact absurd rfl hne
    · exact ⟨init, z, List.concat_eq_append⟩
  have hPermMiddle : ∀ {α : Type} (xs : List α) (a : α) (ys : List α),
      (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := by
    intro α xs a ys
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs' ih =>
      exact (ih.cons x).trans (List.Perm.swap a x (xs' ++ ys))
  have hPermFlatMap : ∀ {α β : Type} (f : α → List β) {l₁ l₂ : List α},
      l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
    intro α β f l₁ l₂ hp
    induction hp with
    | nil => exact List.Perm.nil
    | cons x _ ih => exact ih.append_left (f x)
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hArrowEdges : ∀ {m : ℕ} {L : List (CombTri m)} {v p q : Fin m},
      (p, q) ∈ combLinkArrows L v →
      (v, p) ∈ combDirEdges L ∧ (p, q) ∈ combDirEdges L ∧ (q, v) ∈ combDirEdges L := by
    intro m L v p q hmem
    unfold combLinkArrows at hmem
    rcases List.mem_filterMap.mp hmem with ⟨t, ht, hopt⟩
    have hSub : ∀ e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)], e ∈ combDirEdges L := by
      intro e he
      exact List.mem_flatMap.mpr ⟨t, ht, he⟩
    split_ifs at hopt with h1 h2 h3
    · simp only [Option.some.injEq] at hopt
      rcases Prod.mk.inj hopt with ⟨rfl, rfl⟩
      subst h1
      exact ⟨hSub _ (by simp), hSub _ (by simp), hSub _ (by simp)⟩
    · simp only [Option.some.injEq] at hopt
      rcases Prod.mk.inj hopt with ⟨rfl, rfl⟩
      subst h2
      exact ⟨hSub _ (by simp), hSub _ (by simp), hSub _ (by simp)⟩
    · simp only [Option.some.injEq] at hopt
      rcases Prod.mk.inj hopt with ⟨rfl, rfl⟩
      subst h3
      exact ⟨hSub _ (by simp), hSub _ (by simp), hSub _ (by simp)⟩

  
  have hNodup012 := hBdry.2.1
  have hb₀₁ : b₀ ≠ b₁ := fun h => by subst h; simp at hNodup012
  have hb₀₂ : b₀ ≠ b₂ := fun h => by subst h; simp at hNodup012
  have hb₁₂ : b₁ ≠ b₂ := fun h => by subst h; simp at hNodup012
  have hCyc3 : cycEdgeList [b₀, b₁, b₂] = [(b₀, b₁), (b₁, b₂), (b₂, b₀)] := by
    rw [hCycEq]; rfl
  have hBdryPerm3 : (combBdryEdges tris).Perm [(b₀, b₁), (b₁, b₂), (b₂, b₀)] := by
    simpa only [hCyc3] using hBdry.2.2
  have hBdryLen3 : (combBdryEdges tris).length = 3 := by
    simpa using hBdryPerm3.length_eq
  have hBdryMem : ∀ e, e ∈ combBdryEdges tris ↔ e = (b₀, b₁) ∨ e = (b₁, b₂) ∨ e = (b₂, b₀) := by
    intro e
    rw [hBdryPerm3.mem_iff]
    simp
  have h01_bdry : (b₀, b₁) ∈ combBdryEdges tris := (hBdryMem (b₀, b₁)).mpr (Or.inl rfl)
  unfold combBdryEdges at h01_bdry
  simp only [List.mem_filter, decide_eq_true_eq] at h01_bdry
  obtain ⟨h01_dir, h10_nodir⟩ := h01_bdry
  have hExTau : ∃ τ₀ ∈ tris, ∃ w : Fin n,
      τ₀ = (b₀, b₁, w) ∨ τ₀ = (w, b₀, b₁) ∨ τ₀ = (b₁, w, b₀) := by
    unfold combDirEdges at h01_dir
    rcases List.mem_flatMap.mp h01_dir with ⟨τ₀, hτ₀, he⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h
    · rcases Prod.mk.inj h with ⟨hA, hB⟩
      exact ⟨τ₀, hτ₀, τ₀.2.2, Or.inl (by cases τ₀; simp_all)⟩
    · rcases Prod.mk.inj h with ⟨hA, hB⟩
      exact ⟨τ₀, hτ₀, τ₀.1, Or.inr (Or.inl (by cases τ₀; simp_all))⟩
    · rcases Prod.mk.inj h with ⟨hA, hB⟩
      exact ⟨τ₀, hτ₀, τ₀.2.1, Or.inr (Or.inr (by cases τ₀; simp_all))⟩
  obtain ⟨τ₀, hτ₀_mem, w, hτ₀_cases⟩ := hExTau
  have hτ₀_dist := hSurf.2.2.2.1 τ₀ hτ₀_mem
  have hw_props : w ≠ b₀ ∧ w ≠ b₁ ∧
      combTriFinset τ₀ = {b₀, b₁, w} ∧
      (∀ e, e ∈ combDirEdges [τ₀] ↔ e = (b₀, b₁) ∨ e = (b₁, w) ∨ e = (w, b₀)) ∧
      combLinkArrows [τ₀] b₀ = [(b₁, w)] ∧
      combLinkArrows [τ₀] b₁ = [(w, b₀)] ∧
      combLinkArrows [τ₀] w = [(b₀, b₁)] ∧
      (∀ v : Fin n, v ≠ b₀ → v ≠ b₁ → v ≠ w → combLinkArrows [τ₀] v = []) := by
    rcases hτ₀_cases with rfl | rfl | rfl
    · obtain ⟨_, h1w, hw0⟩ := hτ₀_dist
      refine ⟨hw0, h1w.symm, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro e; simp [combDirEdges]
      · simp [combLinkArrows]
      · simp [combLinkArrows, hb₀₁.symm]
      · simp [combLinkArrows, hw0, h1w.symm]
      · intro v hv0 hv1 hvw; simp [combLinkArrows, hv0, hv1, hvw]
    · obtain ⟨hw0, _, h1w⟩ := hτ₀_dist
      refine ⟨hw0, h1w.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext x; simp [combTriFinset]; tauto
      · intro e; simp [combDirEdges]; tauto
      · simp [combLinkArrows, hw0.symm]
      · simp [combLinkArrows, h1w, hb₀₁.symm]
      · simp [combLinkArrows]
      · intro v hv0 hv1 hvw; simp [combLinkArrows, hv0, hv1, hvw]
    · obtain ⟨h1w, hw0, _⟩ := hτ₀_dist
      refine ⟨hw0, h1w.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext x; simp [combTriFinset]; tauto
      · intro e; simp [combDirEdges]; tauto
      · simp [combLinkArrows, hb₀₁, hw0.symm]
      · simp [combLinkArrows]
      · simp [combLinkArrows, h1w.symm]
      · intro v hv0 hv1 hvw; simp [combLinkArrows, hv0, hv1, hvw]
  obtain ⟨hw₀, hw₁, hτ₀_set, hτ₀_edges, hτ₀_arr_b₀, hτ₀_arr_b₁, hτ₀_arr_w, hτ₀_arr_other⟩ := hw_props

  let tris_rem : List (CombTri n) := tris.erase τ₀
  have hPermTris : tris.Perm (τ₀ :: tris_rem) := List.perm_cons_erase hτ₀_mem
  have hPermDir : (combDirEdges tris).Perm (combDirEdges [τ₀] ++ combDirEdges tris_rem) := by
    have hp := hPermFlatMap (fun t : CombTri n => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) hPermTris
    simpa only [combDirEdges, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hp
  have hDirSplitNodup : (combDirEdges [τ₀] ++ combDirEdges tris_rem).Nodup :=
    hPermDir.nodup_iff.mp hSurf.2.2.1
  obtain ⟨_, hDirRemNodup, hDirDisj⟩ := List.nodup_append.mp hDirSplitNodup
  have h01_not_rem : (b₀, b₁) ∉ combDirEdges tris_rem :=
    fun hm => hDirDisj (b₀, b₁) ((hτ₀_edges (b₀, b₁)).mpr (Or.inl rfl)) (b₀, b₁) hm rfl
  have h1w_not_rem : (b₁, w) ∉ combDirEdges tris_rem :=
    fun hm => hDirDisj (b₁, w) ((hτ₀_edges (b₁, w)).mpr (Or.inr (Or.inl rfl))) (b₁, w) hm rfl
  have hw0_not_rem : (w, b₀) ∉ combDirEdges tris_rem :=
    fun hm => hDirDisj (w, b₀) ((hτ₀_edges (w, b₀)).mpr (Or.inr (Or.inr rfl))) (w, b₀) hm rfl
  have hRemSubDir : ∀ e ∈ combDirEdges tris_rem, e ∈ combDirEdges tris :=
    fun e he => hPermDir.mem_iff.mpr (List.mem_append_right _ he)

  have hNoOther : ∀ t ∈ tris_rem, ¬ (b₀ ∈ combTriFinset t ∧ b₁ ∈ combTriFinset t) := by
    rintro t ht ⟨hb0t, hb1t⟩
    simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hb0t hb1t
    have hEmit : ∀ e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)], e ∈ combDirEdges tris_rem :=
      fun e he => List.mem_flatMap.mpr ⟨t, ht, he⟩
    rcases hb0t with h0a | h0b | h0c <;> rcases hb1t with h1a | h1b | h1c
    · exact hb₀₁ (h0a.trans h1a.symm)
    · exact h01_not_rem (hEmit (b₀, b₁) (by simp [h0a, h1b]))
    · exact h10_nodir (hRemSubDir (b₁, b₀) (hEmit (b₁, b₀) (by simp [h0a, h1c])))
    · exact h10_nodir (hRemSubDir (b₁, b₀) (hEmit (b₁, b₀) (by simp [h0b, h1a])))
    · exact hb₀₁ (h0b.trans h1b.symm)
    · exact h01_not_rem (hEmit (b₀, b₁) (by simp [h0b, h1c]))
    · exact h01_not_rem (hEmit (b₀, b₁) (by simp [h0c, h1a]))
    · exact h10_nodir (hRemSubDir (b₁, b₀) (hEmit (b₁, b₀) (by simp [h0c, h1b])))
    · exact hb₀₁ (h0c.trans h1c.symm)

  
  let liftTri : CombTri n → CombTri (n + 1) :=
    fun t => (t.1.castSucc, t.2.1.castSucc, t.2.2.castSucc)
  let τ₁ : CombTri (n + 1) := (b₀.castSucc, Fin.last n, w.castSucc)
  let τ₂ : CombTri (n + 1) := (Fin.last n, b₁.castSucc, w.castSucc)
  let tris₄ : List (CombTri (n + 1)) := τ₁ :: τ₂ :: tris_rem.map liftTri
  let bdry₄ : List (Fin (n + 1)) := [b₀.castSucc, Fin.last n, b₁.castSucc, b₂.castSucc]
  let π : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := {
    toFun := fun z j =>
      z j.castSucc +
        (if j = b₀ then (1 / 2 : ℝ) * z (Fin.last n) else 0) +
        (if j = b₁ then (1 / 2 : ℝ) * z (Fin.last n) else 0)
    map_add' := fun x y => by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun r x => by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  }

  have hLiftInj : Function.Injective liftTri := by
    rintro ⟨a₁, b₁', c₁⟩ ⟨a₂, b₂', c₂⟩ hEq
    simp only [liftTri, Prod.mk.injEq, Fin.castSucc_inj] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    rfl

  have hDirMap : ∀ L : List (CombTri n),
      combDirEdges (L.map liftTri) = (combDirEdges L).map (Prod.map Fin.castSucc Fin.castSucc) := by
    intro L
    induction L with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.map_cons, combDirEdges, List.flatMap_cons, List.map_append]
      exact congrArg _ ih

  have hDir4Eq : combDirEdges tris₄ =
      [(b₀.castSucc, Fin.last n), (Fin.last n, w.castSucc), (w.castSucc, b₀.castSucc),
       (Fin.last n, b₁.castSucc), (b₁.castSucc, w.castSucc), (w.castSucc, Fin.last n)] ++
      (combDirEdges tris_rem).map (Prod.map Fin.castSucc Fin.castSucc) := by
    simp only [tris₄, τ₁, τ₂, combDirEdges, List.flatMap_cons, List.cons_append, List.nil_append]
    exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (hDirMap tris_rem))))))

  have hDir4Nodup : (combDirEdges tris₄).Nodup := by
    rw [hDir4Eq, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm,
        hb₀₁, hw₀, hw₀.symm, hw₁, hw₁.symm]
    · refine hDirRemNodup.map ?_
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
      simp only [Prod.map, Prod.mk.injEq, Fin.castSucc_inj] at hEq
      exact Prod.ext hEq.1 hEq.2
    · intro e₁ he₁ e₂ he₂ hEq
      rcases List.mem_map.mp he₂ with ⟨⟨p, q⟩, hpq, rfl⟩
      simp only [Prod.map, List.mem_cons, List.not_mem_nil, or_false] at he₁ hEq
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Fin.castSucc_ne_last q (Prod.mk.inj hEq).2.symm
      · exact Fin.castSucc_ne_last p (Prod.mk.inj hEq).1.symm
      · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        rw [← Fin.castSucc_inj.mp h1, ← Fin.castSucc_inj.mp h2] at hpq
        exact hw0_not_rem hpq
      · exact Fin.castSucc_ne_last p (Prod.mk.inj hEq).1.symm
      · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        rw [← Fin.castSucc_inj.mp h1, ← Fin.castSucc_inj.mp h2] at hpq
        exact h1w_not_rem hpq
      · exact Fin.castSucc_ne_last q (Prod.mk.inj hEq).2.symm

  
  have hDir4Cast : ∀ x y : Fin n,
      (x.castSucc, y.castSucc) ∈ combDirEdges tris₄ ↔
        (x, y) ∈ combDirEdges tris ∧ (x, y) ≠ (b₀, b₁) := by
    intro x y
    rw [hDir4Eq, List.mem_append, List.mem_map]
    have hHead : (x.castSucc, y.castSucc) ∈
        [(b₀.castSucc, Fin.last n), (Fin.last n, w.castSucc), (w.castSucc, b₀.castSucc),
         (Fin.last n, b₁.castSucc), (b₁.castSucc, w.castSucc), (w.castSucc, Fin.last n)] ↔
        (x = w ∧ y = b₀) ∨ (x = b₁ ∧ y = w) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.castSucc_inj,
        Fin.castSucc_ne_last, and_false, false_and]
      tauto
    have hTail : (∃ a ∈ combDirEdges tris_rem, Prod.map Fin.castSucc Fin.castSucc a =
        (x.castSucc, y.castSucc)) ↔ (x, y) ∈ combDirEdges tris_rem := by
      constructor
      · rintro ⟨⟨p, q⟩, hpq, hEq⟩
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        rw [← Fin.castSucc_inj.mp h1, ← Fin.castSucc_inj.mp h2]
        exact hpq
      · intro hxy
        exact ⟨(x, y), hxy, rfl⟩
    rw [hHead, hTail, hPermDir.mem_iff, List.mem_append, hτ₀_edges]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrem)
      · exact ⟨Or.inl (Or.inr (Or.inr rfl)), fun h => hw₀ (Prod.mk.inj h).1⟩
      · exact ⟨Or.inl (Or.inr (Or.inl rfl)), fun h => hb₀₁.symm (Prod.mk.inj h).1⟩
      · exact ⟨Or.inr hrem, fun h => h01_not_rem (h ▸ hrem)⟩
    · rintro ⟨(h01 | h1w | hw0) | hrem, hne⟩
      · exact absurd h01 hne
      · exact Or.inl (Or.inr (Prod.mk.inj h1w))
      · exact Or.inl (Or.inl (Prod.mk.inj hw0))
      · exact Or.inr hrem

  have hDir4ToLast : ∀ x : Fin n,
      (x.castSucc, Fin.last n) ∈ combDirEdges tris₄ ↔ x = b₀ ∨ x = w := by
    intro x
    rw [hDir4Eq, List.mem_append, List.mem_map]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.castSucc_inj,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, and_false, and_true,
      Prod.map, exists_false]
    tauto

  have hDir4FromLast : ∀ y : Fin n,
      (Fin.last n, y.castSucc) ∈ combDirEdges tris₄ ↔ y = w ∨ y = b₁ := by
    intro y
    rw [hDir4Eq, List.mem_append, List.mem_map]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.castSucc_inj,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, and_false, false_and, true_and,
      Prod.map, exists_false]
    tauto

  have hDir4LastLast : (Fin.last n, Fin.last n) ∉ combDirEdges tris₄ := by
    rw [hDir4Eq, List.mem_append, List.mem_map]
    simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Prod.map]

  have hBdry4Mem : ∀ e : Fin (n + 1) × Fin (n + 1),
      e ∈ combBdryEdges tris₄ ↔
        e ∈ [(b₀.castSucc, Fin.last n), (Fin.last n, b₁.castSucc),
             (b₁.castSucc, b₂.castSucc), (b₂.castSucc, b₀.castSucc)] := by
    rintro ⟨u₁, u₂⟩
    unfold combBdryEdges
    simp only [List.mem_filter, decide_eq_true_eq]
    refine Fin.lastCases ?_ (fun x => ?_) u₁
    · refine Fin.lastCases ?_ (fun y => ?_) u₂
      · simp [hDir4LastLast, (Fin.castSucc_ne_last _).symm]
      · rw [hDir4FromLast, hDir4ToLast]
        have hRhs : (Fin.last n, y.castSucc) ∈
            [(b₀.castSucc, Fin.last n), (Fin.last n, b₁.castSucc),
             (b₁.castSucc, b₂.castSucc), (b₂.castSucc, b₀.castSucc)] ↔ y = b₁ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.castSucc_inj,
            Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, false_and, true_and]
          tauto
        rw [hRhs]
        constructor
        · rintro ⟨rfl | rfl, hnot⟩
          · exact absurd (Or.inr rfl) hnot
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, fun h => h.elim hb₀₁.symm hw₁.symm⟩
    · refine Fin.lastCases ?_ (fun y => ?_) u₂
      · rw [hDir4ToLast, hDir4FromLast]
        have hRhs : (x.castSucc, Fin.last n) ∈
            [(b₀.castSucc, Fin.last n), (Fin.last n, b₁.castSucc),
             (b₁.castSucc, b₂.castSucc), (b₂.castSucc, b₀.castSucc)] ↔ x = b₀ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.castSucc_inj,
            Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, and_true, and_false]
        rw [hRhs]
        constructor
        · rintro ⟨rfl | rfl, hnot⟩
          · rfl
          · exact absurd (Or.inl rfl) hnot
        · rintro rfl
          exact ⟨Or.inl rfl, fun h => h.elim hw₀.symm hb₀₁⟩
      · rw [hDir4Cast, hDir4Cast]
        have hRhs : (x.castSucc, y.castSucc) ∈
            [(b₀.castSucc, Fin.last n), (Fin.last n, b₁.castSucc),
             (b₁.castSucc, b₂.castSucc), (b₂.castSucc, b₀.castSucc)] ↔
            (x = b₁ ∧ y = b₂) ∨ (x = b₂ ∧ y = b₀) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.castSucc_inj,
            Fin.castSucc_ne_last, and_false, false_and]
          tauto
        rw [hRhs]
        have hBdryXY : ((x, y) ∈ combDirEdges tris ∧ (y, x) ∉ combDirEdges tris) ↔
            (x, y) = (b₀, b₁) ∨ (x, y) = (b₁, b₂) ∨ (x, y) = (b₂, b₀) := by
          rw [← hBdryMem (x, y)]
          simp [combBdryEdges]
        constructor
        · rintro ⟨⟨hxy, hne01⟩, hnot_yx⟩
          have hyx_not : (y, x) ∉ combDirEdges tris := by
            intro hyx
            apply hnot_yx
            refine ⟨hyx, ?_⟩
            intro hyx01
            rcases Prod.mk.inj hyx01 with ⟨rfl, rfl⟩
            exact h10_nodir hxy
          rcases hBdryXY.mp ⟨hxy, hyx_not⟩ with h01 | h12 | h20
          · exact absurd h01 hne01
          · exact Or.inl (Prod.mk.inj h12)
          · exact Or.inr (Prod.mk.inj h20)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · obtain ⟨h12_dir, h21_nodir⟩ := hBdryXY.mpr (Or.inr (Or.inl rfl))
            exact ⟨⟨h12_dir, fun h => hb₀₁.symm (Prod.mk.inj h).1⟩, fun h => h21_nodir h.1⟩
          · obtain ⟨h20_dir, h02_nodir⟩ := hBdryXY.mpr (Or.inr (Or.inr rfl))
            exact ⟨⟨h20_dir, fun h => hb₀₂.symm (Prod.mk.inj h).1⟩, fun h => h02_nodir h.1⟩

  have hBdry4Nodup : bdry₄.Nodup := by
    simp [bdry₄, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, hb₀₁, hb₀₂, hb₁₂]

  have hCyc4 : cycEdgeList bdry₄ =
      [(b₀.castSucc, Fin.last n), (Fin.last n, b₁.castSucc),
       (b₁.castSucc, b₂.castSucc), (b₂.castSucc, b₀.castSucc)] := by
    dsimp only [bdry₄]
    rw [hCycEq]; rfl

  have hCyc4Nodup : (cycEdgeList bdry₄).Nodup := by
    rw [hCyc4]
    simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, hb₀₁, hb₀₂, hb₁₂]

  have hBdry4EdgesNodup : (combBdryEdges tris₄).Nodup := hDir4Nodup.filter _

  have hBdry4Perm : (combBdryEdges tris₄).Perm (cycEdgeList bdry₄) := by
    rw [List.perm_ext_iff_of_nodup hBdry4EdgesNodup hCyc4Nodup]
    intro e
    rw [hBdry4Mem, hCyc4]

  have hIsBdry4 : IsCombBdryCycle tris₄ bdry₄ :=
    ⟨by simp [bdry₄], hBdry4Nodup, hBdry4Perm⟩

  have hChi4 : combNegTwoChi (n + 1) tris₄ = -2 := by
    have hTrisPos : 1 ≤ tris.length := List.length_pos_of_mem hτ₀_mem
    have hRemLen : tris_rem.length = tris.length - 1 := List.length_erase_of_mem hτ₀_mem
    have hTris4Len : tris₄.length = tris.length + 1 := by
      simp only [tris₄, List.length_cons, List.length_map, hRemLen]
      omega
    have hBdry4Len : (combBdryEdges tris₄).length = 4 := by
      rw [hBdry4Perm.length_eq, hCyc4]
      rfl
    unfold combNegTwoChi at hChi ⊢
    rw [hBdryLen3] at hChi
    rw [hTris4Len, hBdry4Len]
    omega

  
  have hSurf4 : IsCombOrientedSurf2 (n + 1) tris₄ := by
    refine ⟨by simp [tris₄], ?_, hDir4Nodup, ?_, ?_, ?_⟩
    · 
      simp only [tris₄, List.nodup_cons, List.mem_cons, List.mem_map]
      refine ⟨?_, ?_, (hSurf.2.1.erase τ₀).map hLiftInj⟩
      · rintro (hEq | ⟨t, _, hEq⟩)
        · exact Fin.castSucc_ne_last b₁ (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
        · exact Fin.castSucc_ne_last t.2.1 (Prod.mk.inj (Prod.mk.inj hEq).2).1
      · rintro ⟨t, _, hEq⟩
        exact Fin.castSucc_ne_last t.1 (Prod.mk.inj hEq).1
    · 
      intro t' ht'
      simp only [tris₄, List.mem_cons, List.mem_map] at ht'
      rcases ht' with rfl | rfl | ⟨t, ht, rfl⟩
      · exact ⟨Fin.castSucc_ne_last b₀, (Fin.castSucc_ne_last w).symm,
          fun h => hw₀ (Fin.castSucc_inj.mp h)⟩
      · exact ⟨(Fin.castSucc_ne_last b₁).symm, Fin.castSucc_inj.not.mpr hw₁.symm,
          Fin.castSucc_ne_last w⟩
      · obtain ⟨h12, h23, h31⟩ := hSurf.2.2.2.1 t (List.mem_of_mem_erase ht)
        exact ⟨Fin.castSucc_inj.not.mpr h12, Fin.castSucc_inj.not.mpr h23,
          Fin.castSucc_inj.not.mpr h31⟩
    · 
      have hLinkApp : ∀ {m : ℕ} (a b : List (CombTri m)) (u : Fin m),
          combLinkArrows (a ++ b) u = combLinkArrows a u ++ combLinkArrows b u := by
        intro m a b u
        unfold combLinkArrows
        exact List.filterMap_append
      have hLiftArrows : ∀ (L : List (CombTri n)) (v : Fin n),
          combLinkArrows (L.map liftTri) v.castSucc =
            (combLinkArrows L v).map (Prod.map Fin.castSucc Fin.castSucc) := by
        intro L v
        induction L with
        | nil => rfl
        | cons t rest ih =>
          rw [List.map_cons,
            show liftTri t :: rest.map liftTri = [liftTri t] ++ rest.map liftTri from rfl,
            show t :: rest = [t] ++ rest from rfl,
            hLinkApp, hLinkApp, List.map_append, ih]
          refine congrArg (· ++ _) ?_
          unfold combLinkArrows
          simp only [List.filterMap_cons, List.filterMap_nil, liftTri, Fin.castSucc_inj]
          split_ifs <;> rfl
      have hOrigArrowsPerm : ∀ v : Fin n,
          (combLinkArrows tris v).Perm (combLinkArrows [τ₀] v ++ combLinkArrows tris_rem v) := by
        intro v
        have hp := hPermTris.filterMap (fun t : CombTri n =>
          if v = t.1 then some (t.2.1, t.2.2)
          else if v = t.2.1 then some (t.2.2, t.1)
          else if v = t.2.2 then some (t.1, t.2.1)
          else none)
        rw [show τ₀ :: tris_rem = [τ₀] ++ tris_rem from rfl, List.filterMap_append] at hp
        exact hp
      have hCycDef : ∀ {m : ℕ} (us : List (Fin m)),
          ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            cycEdgeList us := fun _ => rfl
      intro u
      refine Fin.lastCases ?_ (fun v => ?_) u
      · 
        refine ⟨⟨τ₁, by simp [tris₄], by simp [τ₁, combTriFinset]⟩, ?_⟩
        have hLastNone : ∀ L : List (CombTri n), combLinkArrows (L.map liftTri) (Fin.last n) = [] := by
          intro L
          induction L with
          | nil => rfl
          | cons t rest ih =>
            unfold combLinkArrows at ih ⊢
            simp [liftTri, (Fin.castSucc_ne_last _).symm]
        have hArrLast : combLinkArrows tris₄ (Fin.last n) =
            [(w.castSucc, b₀.castSucc), (b₁.castSucc, w.castSucc)] := by
          change combLinkArrows ([τ₁, τ₂] ++ tris_rem.map liftTri) (Fin.last n) = _
          unfold combLinkArrows
          rw [List.filterMap_append]
          change (combLinkArrows [τ₁, τ₂] (Fin.last n)) ++
            combLinkArrows (tris_rem.map liftTri) (Fin.last n) = _
          rw [hLastNone]
          simp [combLinkArrows, τ₁, τ₂, (Fin.castSucc_ne_last _).symm]
        refine ⟨[b₁.castSucc, w.castSucc, b₀.castSucc], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · simp [hw₁.symm, hb₀₁.symm, hw₀]
        · simp [(Fin.castSucc_ne_last _).symm]
        · rw [hLinEq, hArrLast]
          exact List.Perm.swap _ _ []
      · 
        rcases Decidable.eq_or_ne v b₀ with hvb0 | hvb0
        · 
          rw [hvb0]
          obtain ⟨_, us, hus_nodup, hv_notin, hFan⟩ := hSurf.2.2.2.2.1 b₀
          refine ⟨⟨τ₁, by simp [tris₄], by simp [τ₁, combTriFinset]⟩, ?_⟩
          have hArr4 : combLinkArrows tris₄ b₀.castSucc =
              (Fin.last n, w.castSucc) ::
                (combLinkArrows tris_rem b₀).map (Prod.map Fin.castSucc Fin.castSucc) := by
            change combLinkArrows ([τ₁, τ₂] ++ tris_rem.map liftTri) b₀.castSucc = _
            unfold combLinkArrows
            rw [List.filterMap_append]
            change combLinkArrows [τ₁, τ₂] b₀.castSucc ++
              combLinkArrows (tris_rem.map liftTri) b₀.castSucc = _
            rw [hLiftArrows]
            simp [combLinkArrows, τ₁, τ₂, Fin.castSucc_ne_last, Fin.castSucc_inj, hb₀₁, hw₀.symm]
          have hPerm0 : ((b₁, w) :: combLinkArrows tris_rem b₀).Perm (combLinkArrows tris b₀) := by
            have hp := (hOrigArrowsPerm b₀).symm
            rwa [hτ₀_arr_b₀, List.singleton_append] at hp
          have hNoInB1 : ∀ z : Fin n, (z, b₁) ∉ combLinkArrows tris b₀ :=
            fun z hz => h10_nodir (hArrowEdges hz).2.2
          rcases hFan with ⟨hlen3, hCyc⟩ | ⟨hlen2, hLin⟩
          · exfalso
            rw [hCycDef] at hCyc
            cases us with
            | nil => simp at hlen3
            | cons u₀ rest =>
              have hMemCyc : (b₁, w) ∈ linArrows ((u₀ :: rest) ++ [u₀]) := by
                rw [← hCycEq]
                exact (hPerm0.trans hCyc).subset List.mem_cons_self
              obtain ⟨xs, ys, hEq⟩ := hMemLinSplit hMemCyc
              by_cases hxs : xs = []
              · subst hxs
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
                obtain ⟨rfl, _⟩ := hEq
                have hRestNe : rest ≠ [] := by
                  intro hr; simp [hr] at hlen3
                obtain ⟨rInit, z, hRestEq⟩ := hListSnoc rest hRestNe
                have hz_mem : (z, u₀) ∈ cycEdgeList (u₀ :: rest) := by
                  rw [hCycEq, hRestEq]
                  have hRewrite : (u₀ :: (rInit ++ [z])) ++ [u₀] = (u₀ :: rInit) ++ z :: [u₀] := by
                    simp
                  rw [hRewrite, hLinSplit]
                  exact List.mem_append_right _ (by simp [linArrows])
                exact hNoInB1 z (hCyc.mem_iff.mpr hz_mem)
              · obtain ⟨xInit, z, rfl⟩ := hListSnoc xs hxs
                have hz_mem : (z, b₁) ∈ cycEdgeList (u₀ :: rest) := by
                  rw [hCycEq, hEq]
                  have hRewrite : (xInit ++ [z]) ++ b₁ :: w :: ys = xInit ++ z :: b₁ :: w :: ys := by
                    simp
                  rw [hRewrite, hLinSplit]
                  exact List.mem_append_right _ (by simp [linArrows])
                exact hNoInB1 z (hCyc.mem_iff.mpr hz_mem)
          · rw [hLinEq] at hLin
            have hMemLin : (b₁, w) ∈ linArrows us :=
              (hPerm0.trans hLin).subset List.mem_cons_self
            obtain ⟨xs, ys, rfl⟩ := hMemLinSplit hMemLin
            have hxs_nil : xs = [] := by
              by_contra hxs
              obtain ⟨xInit, z, rfl⟩ := hListSnoc xs hxs
              have hz_mem : (z, b₁) ∈ linArrows ((xInit ++ [z]) ++ b₁ :: w :: ys) := by
                have hRewrite : (xInit ++ [z]) ++ b₁ :: w :: ys = xInit ++ z :: b₁ :: w :: ys := by
                  simp
                rw [hRewrite, hLinSplit]
                exact List.mem_append_right _ (by simp [linArrows])
              exact hNoInB1 z (hLin.mem_iff.mpr hz_mem)
            subst hxs_nil
            simp only [List.nil_append] at hus_nodup hv_notin hLin ⊢
            have hRemPerm : (combLinkArrows tris_rem b₀).Perm (linArrows (w :: ys)) :=
              List.Perm.cons_inv (hPerm0.trans hLin)
            let us' : List (Fin (n + 1)) := Fin.last n :: (w :: ys).map Fin.castSucc
            refine ⟨us', ?_, ?_, Or.inr ⟨by simp [us'], ?_⟩⟩
            · rw [List.nodup_cons]
              refine ⟨?_, (List.nodup_cons.mp hus_nodup).2.map (Fin.castSucc_injective n)⟩
              simp [(Fin.castSucc_ne_last _).symm]
            · intro hm
              simp only [us', List.mem_cons, List.mem_map, Fin.castSucc_ne_last,
                Fin.castSucc_inj, exists_eq_right, false_or] at hm
              exact hv_notin (List.mem_cons_of_mem _ (List.mem_cons.mpr hm))
            · rw [hLinEq, hArr4]
              change ((Fin.last n, w.castSucc) ::
                (combLinkArrows tris_rem b₀).map (Prod.map Fin.castSucc Fin.castSucc)).Perm
                ((Fin.last n, w.castSucc) :: linArrows ((w :: ys).map Fin.castSucc))
              rw [← hLinMap]
              exact (hRemPerm.map _).cons _
        · rcases Decidable.eq_or_ne v b₁ with hvb1 | hvb1
          · 
            rw [hvb1]
            obtain ⟨_, us, hus_nodup, hv_notin, hFan⟩ := hSurf.2.2.2.2.1 b₁
            refine ⟨⟨τ₂, by simp [tris₄], by simp [τ₂, combTriFinset]⟩, ?_⟩
            have hArr4 : combLinkArrows tris₄ b₁.castSucc =
                (w.castSucc, Fin.last n) ::
                  (combLinkArrows tris_rem b₁).map (Prod.map Fin.castSucc Fin.castSucc) := by
              change combLinkArrows ([τ₁, τ₂] ++ tris_rem.map liftTri) b₁.castSucc = _
              unfold combLinkArrows
              rw [List.filterMap_append]
              change combLinkArrows [τ₁, τ₂] b₁.castSucc ++
                combLinkArrows (tris_rem.map liftTri) b₁.castSucc = _
              rw [hLiftArrows]
              simp [combLinkArrows, τ₁, τ₂, Fin.castSucc_ne_last, Fin.castSucc_inj,
                hb₀₁.symm, hw₁.symm]
            have hPerm1 : ((w, b₀) :: combLinkArrows tris_rem b₁).Perm (combLinkArrows tris b₁) := by
              have hp := (hOrigArrowsPerm b₁).symm
              rwa [hτ₀_arr_b₁, List.singleton_append] at hp
            have hNoOutB0 : ∀ z : Fin n, (b₀, z) ∉ combLinkArrows tris b₁ :=
              fun z hz => h10_nodir (hArrowEdges hz).1
            rcases hFan with ⟨hlen3, hCyc⟩ | ⟨hlen2, hLin⟩
            · exfalso
              rw [hCycDef] at hCyc
              cases us with
              | nil => simp at hlen3
              | cons u₀ rest =>
                have hMemCyc : (w, b₀) ∈ linArrows ((u₀ :: rest) ++ [u₀]) := by
                  rw [← hCycEq]
                  exact (hPerm1.trans hCyc).subset List.mem_cons_self
                obtain ⟨xs, ys, hEq⟩ := hMemLinSplit hMemCyc
                cases ys with
                | cons z ys' =>
                  have hz_mem : (b₀, z) ∈ cycEdgeList (u₀ :: rest) := by
                    rw [hCycEq, hEq, hLinSplit]
                    exact List.mem_append_right _ (List.mem_cons_of_mem _ (by simp))
                  exact hNoOutB0 z (hCyc.mem_iff.mpr hz_mem)
                | nil =>
                  have hu0_eq : [u₀] = [b₀] := by
                    apply List.append_inj_right' (s₁ := u₀ :: rest) (s₂ := xs ++ [w])
                    · simpa using hEq
                    · rfl
                  simp only [List.singleton_inj] at hu0_eq
                  subst hu0_eq
                  cases rest with
                  | nil => simp at hlen3
                  | cons z rest' =>
                    have hz_mem : (u₀, z) ∈ cycEdgeList (u₀ :: z :: rest') := by
                      rw [hCycEq]
                      exact List.mem_cons_self
                    exact hNoOutB0 z (hCyc.mem_iff.mpr hz_mem)
            · rw [hLinEq] at hLin
              have hMemLin : (w, b₀) ∈ linArrows us :=
                (hPerm1.trans hLin).subset List.mem_cons_self
              obtain ⟨xs, ys, rfl⟩ := hMemLinSplit hMemLin
              have hys_nil : ys = [] := by
                cases ys with
                | nil => rfl
                | cons z ys' =>
                  exfalso
                  have hz_mem : (b₀, z) ∈ linArrows (xs ++ w :: b₀ :: z :: ys') := by
                    rw [hLinSplit]
                    exact List.mem_append_right _ (List.mem_cons_of_mem _ (by simp))
                  exact hNoOutB0 z (hLin.mem_iff.mpr hz_mem)
              subst hys_nil
              have hLinUs : linArrows (xs ++ [w, b₀]) = linArrows (xs ++ [w]) ++ [(w, b₀)] := by
                simpa [linArrows] using hLinSplit xs w [b₀]
              have hRemPerm : (combLinkArrows tris_rem b₁).Perm (linArrows (xs ++ [w])) := by
                apply List.Perm.cons_inv (a := (w, b₀))
                exact (hPerm1.trans hLin).trans
                  (hLinUs ▸ (List.perm_append_singleton (w, b₀) (linArrows (xs ++ [w]))))
              let us' : List (Fin (n + 1)) := (xs ++ [w]).map Fin.castSucc ++ [Fin.last n]
              refine ⟨us', ?_, ?_, Or.inr ⟨by simp [us'], ?_⟩⟩
              · rw [List.nodup_append]
                have hSubNodup : (xs ++ [w]).Nodup := by
                  have hEq : xs ++ w :: [b₀] = (xs ++ [w]) ++ [b₀] := by simp
                  exact (List.nodup_append.mp (hEq ▸ hus_nodup)).1
                refine ⟨hSubNodup.map (Fin.castSucc_injective n), List.nodup_singleton _, ?_⟩
                intro a ha b hb hEq
                simp only [List.mem_singleton] at hb
                subst hb
                rcases List.mem_map.mp ha with ⟨x, _, hx⟩
                exact Fin.castSucc_ne_last x (hx.trans hEq)
              · intro hm
                simp only [us', List.mem_append, List.mem_map, List.mem_singleton,
                  Fin.castSucc_inj, exists_eq_right, Fin.castSucc_ne_last, or_false] at hm
                exact hv_notin (by rcases hm with hm | hm <;> simp [hm])
              · rw [hLinEq, hArr4]
                have hUs'Eq : us' = xs.map Fin.castSucc ++ w.castSucc :: [Fin.last n] := by
                  simp [us']
                have hLinUs' : linArrows us' =
                    (linArrows (xs ++ [w])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                      [(w.castSucc, Fin.last n)] := by
                  rw [hUs'Eq, hLinSplit, ← List.map_singleton (f := Fin.castSucc),
                    ← List.map_append, ← hLinMap]
                  rfl
                rw [hLinUs']
                exact ((hRemPerm.map _).cons (w.castSucc, Fin.last n)).trans
                  (List.perm_append_singleton _ _).symm
          · rcases Decidable.eq_or_ne v w with hvw | hvw
            · 
              rw [hvw]
              obtain ⟨_, us, hus_nodup, hv_notin, hFan⟩ := hSurf.2.2.2.2.1 w
              refine ⟨⟨τ₁, by simp [tris₄], by simp [τ₁, combTriFinset]⟩, ?_⟩
              have hArr4 : combLinkArrows tris₄ w.castSucc =
                  (b₀.castSucc, Fin.last n) :: (Fin.last n, b₁.castSucc) ::
                    (combLinkArrows tris_rem w).map (Prod.map Fin.castSucc Fin.castSucc) := by
                change combLinkArrows ([τ₁, τ₂] ++ tris_rem.map liftTri) w.castSucc = _
                unfold combLinkArrows
                rw [List.filterMap_append]
                change combLinkArrows [τ₁, τ₂] w.castSucc ++
                  combLinkArrows (tris_rem.map liftTri) w.castSucc = _
                rw [hLiftArrows]
                simp [combLinkArrows, τ₁, τ₂, Fin.castSucc_ne_last, Fin.castSucc_inj, hw₀, hw₁]
              have hPermW : ((b₀, b₁) :: combLinkArrows tris_rem w).Perm (combLinkArrows tris w) := by
                have hp := (hOrigArrowsPerm w).symm
                rwa [hτ₀_arr_w, List.singleton_append] at hp
              rcases hFan with ⟨hlen3, hCyc⟩ | ⟨hlen2, hLin⟩
              · 
                rw [hCycDef] at hCyc
                cases us with
                | nil => simp at hlen3
                | cons u₀ rest =>
                  have hMemCyc : (b₀, b₁) ∈ linArrows ((u₀ :: rest) ++ [u₀]) := by
                    rw [← hCycEq]
                    exact (hPermW.trans hCyc).subset List.mem_cons_self
                  obtain ⟨xs, ys, hEq⟩ := hMemLinSplit hMemCyc
                  by_cases hys : ys = []
                  · 
                    subst hys
                    have hu0_eq : [u₀] = [b₁] := by
                      apply List.append_inj_right' (s₁ := u₀ :: rest) (s₂ := xs ++ [b₀])
                      · simpa using hEq
                      · rfl
                    simp only [List.singleton_inj] at hu0_eq
                    subst hu0_eq
                    have hUsEq : u₀ :: rest = xs ++ [b₀] := by
                      have hApp0 : (u₀ :: rest) ++ [u₀] = (xs ++ [b₀]) ++ [u₀] := by
                        simpa using hEq
                      have hLen0 : (u₀ :: rest).length = (xs ++ [b₀]).length := by
                        have hL := congrArg List.length hApp0
                        simp only [List.length_append, List.length_cons, List.length_nil] at hL ⊢
                        omega
                      exact (List.append_inj hApp0 hLen0).1
                    have hCycUs : cycEdgeList (u₀ :: rest) =
                        linArrows (xs ++ [b₀]) ++ [(b₀, u₀)] := by
                      rw [hCycEq, hUsEq]
                      simpa [linArrows] using hLinSplit xs b₀ [u₀]
                    have hRemPerm : (combLinkArrows tris_rem w).Perm (linArrows (xs ++ [b₀])) := by
                      apply List.Perm.cons_inv (a := (b₀, u₀))
                      have hp0 := hPermW.trans hCyc
                      rw [hCycUs] at hp0
                      exact hp0.trans (List.perm_append_singleton (b₀, u₀) (linArrows (xs ++ [b₀])))
                    let us' : List (Fin (n + 1)) :=
                      u₀.castSucc :: (rest.map Fin.castSucc ++ [Fin.last n])
                    have hPermNodup : us'.Perm (Fin.last n :: (u₀ :: rest).map Fin.castSucc) := by
                      change ((u₀ :: rest).map Fin.castSucc ++ [Fin.last n]).Perm _
                      exact List.perm_append_singleton _ _
                    refine ⟨us', ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
                    · rw [hPermNodup.nodup_iff, List.nodup_cons]
                      exact ⟨by simp [(Fin.castSucc_ne_last _).symm],
                        hus_nodup.map (Fin.castSucc_injective n)⟩
                    · intro hm
                      have hm' := hPermNodup.mem_iff.mp hm
                      simp only [List.mem_cons, List.mem_map, Fin.castSucc_ne_last,
                        Fin.castSucc_inj, exists_eq_right, false_or] at hm'
                      exact hv_notin (List.mem_cons.mpr hm')
                    · have hlen' := hPermNodup.length_eq
                      simp only [List.length_cons, List.length_map] at hlen' hlen3
                      omega
                    · rw [hCycDef]
                      have hCycUs' : cycEdgeList us' =
                          (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                            [(b₀.castSucc, Fin.last n), (Fin.last n, u₀.castSucc)] := by
                        dsimp only [us']
                        rw [hCycEq]
                        have hAppEq : (u₀.castSucc :: (rest.map Fin.castSucc ++ [Fin.last n])) ++
                            [u₀.castSucc] =
                            xs.map Fin.castSucc ++
                              b₀.castSucc :: Fin.last n :: [u₀.castSucc] := by
                          change ((u₀ :: rest).map Fin.castSucc ++ [Fin.last n]) ++ [u₀.castSucc] = _
                          rw [hUsEq]
                          simp
                        rw [hAppEq, hLinSplit, ← List.map_singleton (f := Fin.castSucc),
                          ← List.map_append, ← hLinMap]
                        rfl
                      rw [hCycUs', hArr4]
                      have hStep1 : ((b₀.castSucc, Fin.last n) :: (Fin.last n, u₀.castSucc) ::
                          (combLinkArrows tris_rem w).map (Prod.map Fin.castSucc Fin.castSucc)).Perm
                          ((b₀.castSucc, Fin.last n) :: (Fin.last n, u₀.castSucc) ::
                            (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc)) :=
                        ((hRemPerm.map _).cons _).cons _
                      refine hStep1.trans ?_
                      exact @List.perm_append_comm _
                        [(b₀.castSucc, Fin.last n), (Fin.last n, u₀.castSucc)] _
                  · 
                    obtain ⟨ys', y_last, rfl⟩ := hListSnoc ys hys
                    have hAppEq0 : (u₀ :: rest) ++ [u₀] = (xs ++ b₀ :: b₁ :: ys') ++ [y_last] := by
                      simpa using hEq
                    have hLenEq : (u₀ :: rest).length = (xs ++ b₀ :: b₁ :: ys').length := by
                      have hL := congrArg List.length hAppEq0
                      simp only [List.length_append, List.length_cons, List.length_nil] at hL ⊢
                      omega
                    obtain ⟨hUsEq, hy_eq⟩ := List.append_inj hAppEq0 hLenEq
                    simp only [List.singleton_inj] at hy_eq
                    subst hy_eq
                    have hCycUs : cycEdgeList (u₀ :: rest) =
                        linArrows (xs ++ [b₀]) ++
                          (b₀, b₁) :: linArrows (b₁ :: (ys' ++ [u₀])) := by
                      rw [hCycEq, hEq, hLinSplit]
                      rfl
                    have hRemPerm : (combLinkArrows tris_rem w).Perm
                        (linArrows (xs ++ [b₀]) ++ linArrows (b₁ :: (ys' ++ [u₀]))) := by
                      apply List.Perm.cons_inv (a := (b₀, b₁))
                      have hp0 := hPermW.trans hCyc
                      rw [hCycUs] at hp0
                      exact hp0.trans (hPermMiddle _ _ _)
                    let us' : List (Fin (n + 1)) :=
                      xs.map Fin.castSucc ++
                        b₀.castSucc :: Fin.last n :: b₁.castSucc :: ys'.map Fin.castSucc
                    have hUs'Cons : ∃ tail' : List (Fin (n + 1)), us' = u₀.castSucc :: tail' := by
                      cases xs with
                      | nil =>
                        simp only [List.nil_append, List.cons.injEq] at hUsEq
                        obtain ⟨rfl, _⟩ := hUsEq
                        exact ⟨Fin.last n :: b₁.castSucc :: ys'.map Fin.castSucc, rfl⟩
                      | cons x₀ xs' =>
                        simp only [List.cons_append, List.cons.injEq] at hUsEq
                        obtain ⟨rfl, _⟩ := hUsEq
                        exact ⟨xs'.map Fin.castSucc ++
                          b₀.castSucc :: Fin.last n :: b₁.castSucc :: ys'.map Fin.castSucc, rfl⟩
                    obtain ⟨tail', hUs'Eq⟩ := hUs'Cons
                    have hPermNodup : us'.Perm (Fin.last n :: (u₀ :: rest).map Fin.castSucc) := by
                      have h1 : us' = (xs.map Fin.castSucc ++ [b₀.castSucc]) ++
                          Fin.last n :: (b₁.castSucc :: ys'.map Fin.castSucc) := by
                        simp [us']
                      rw [h1]
                      refine (hPermMiddle _ _ _).trans ?_
                      have h2 : (xs.map Fin.castSucc ++ [b₀.castSucc]) ++
                          b₁.castSucc :: ys'.map Fin.castSucc =
                          (u₀ :: rest).map Fin.castSucc := by
                        rw [hUsEq]; simp
                      rw [h2]
                    refine ⟨us', ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
                    · rw [hPermNodup.nodup_iff, List.nodup_cons]
                      exact ⟨by simp [(Fin.castSucc_ne_last _).symm],
                        hus_nodup.map (Fin.castSucc_injective n)⟩
                    · intro hm
                      have hm' := hPermNodup.mem_iff.mp hm
                      simp only [List.mem_cons, List.mem_map, Fin.castSucc_ne_last,
                        Fin.castSucc_inj, exists_eq_right, false_or] at hm'
                      exact hv_notin (List.mem_cons.mpr hm')
                    · have hlen' := hPermNodup.length_eq
                      simp only [List.length_cons, List.length_map] at hlen' hlen3
                      omega
                    · rw [hCycDef]
                      have hCycUs' : cycEdgeList us' =
                          (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                            (b₀.castSucc, Fin.last n) :: (Fin.last n, b₁.castSucc) ::
                              (linArrows (b₁ :: (ys' ++ [u₀]))).map
                                (Prod.map Fin.castSucc Fin.castSucc) := by
                        rw [hUs'Eq, hCycEq, ← hUs'Eq]
                        have hApp : us' ++ [u₀.castSucc] =
                            xs.map Fin.castSucc ++ b₀.castSucc :: Fin.last n ::
                              b₁.castSucc :: (ys' ++ [u₀]).map Fin.castSucc := by
                          simp [us']
                        rw [hApp, hLinSplit, ← List.map_singleton (f := Fin.castSucc),
                          ← List.map_append, ← hLinMap]
                        change (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                          (b₀.castSucc, Fin.last n) :: (Fin.last n, b₁.castSucc) ::
                            linArrows ((b₁ :: (ys' ++ [u₀])).map Fin.castSucc) = _
                        rw [← hLinMap]
                      rw [hCycUs', hArr4]
                      have hMapPerm : ((combLinkArrows tris_rem w).map
                          (Prod.map Fin.castSucc Fin.castSucc)).Perm
                          ((linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                            (linArrows (b₁ :: (ys' ++ [u₀]))).map
                              (Prod.map Fin.castSucc Fin.castSucc)) := by
                        simpa only [List.map_append] using
                          hRemPerm.map (Prod.map Fin.castSucc Fin.castSucc)
                      have hStep1 := (hMapPerm.cons (Fin.last n, b₁.castSucc)).cons
                        (b₀.castSucc, Fin.last n)
                      refine hStep1.trans ?_
                      let A := (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc)
                      let B := (linArrows (b₁ :: (ys' ++ [u₀]))).map
                        (Prod.map Fin.castSucc Fin.castSucc)
                      have hpA := (hPermMiddle A (Fin.last n, b₁.castSucc) B).symm.cons
                        (b₀.castSucc, Fin.last n)
                      exact hpA.trans (hPermMiddle A (b₀.castSucc, Fin.last n)
                        ((Fin.last n, b₁.castSucc) :: B)).symm
              · 
                rw [hLinEq] at hLin
                have hMemLin : (b₀, b₁) ∈ linArrows us :=
                  (hPermW.trans hLin).subset List.mem_cons_self
                obtain ⟨xs, ys, rfl⟩ := hMemLinSplit hMemLin
                have hLinUs : linArrows (xs ++ b₀ :: b₁ :: ys) =
                    linArrows (xs ++ [b₀]) ++ (b₀, b₁) :: linArrows (b₁ :: ys) := by
                  rw [hLinSplit]; rfl
                have hRemPerm : (combLinkArrows tris_rem w).Perm
                    (linArrows (xs ++ [b₀]) ++ linArrows (b₁ :: ys)) := by
                  apply List.Perm.cons_inv (a := (b₀, b₁))
                  exact (hPermW.trans hLin).trans (hLinUs ▸ hPermMiddle _ _ _)
                let us' : List (Fin (n + 1)) :=
                  xs.map Fin.castSucc ++
                    b₀.castSucc :: Fin.last n :: b₁.castSucc :: ys.map Fin.castSucc
                have hPermNodup : us'.Perm
                    (Fin.last n :: (xs ++ b₀ :: b₁ :: ys).map Fin.castSucc) := by
                  have h1 : us' = (xs.map Fin.castSucc ++ [b₀.castSucc]) ++
                      Fin.last n :: (b₁.castSucc :: ys.map Fin.castSucc) := by
                    simp [us']
                  rw [h1]
                  refine (hPermMiddle _ _ _).trans ?_
                  simp
                refine ⟨us', ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
                · rw [hPermNodup.nodup_iff, List.nodup_cons]
                  exact ⟨by simp [(Fin.castSucc_ne_last _).symm],
                    hus_nodup.map (Fin.castSucc_injective n)⟩
                · intro hm
                  have hm' := hPermNodup.mem_iff.mp hm
                  simp only [List.mem_cons, List.mem_map, Fin.castSucc_ne_last,
                    Fin.castSucc_inj, exists_eq_right, false_or] at hm'
                  exact hv_notin hm'
                · simp only [us', List.length_append, List.length_cons, List.length_map]
                  omega
                · rw [hLinEq, hArr4]
                  have hLinUs' : linArrows us' =
                      (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                        (b₀.castSucc, Fin.last n) :: (Fin.last n, b₁.castSucc) ::
                          (linArrows (b₁ :: ys)).map (Prod.map Fin.castSucc Fin.castSucc) := by
                    dsimp only [us']
                    rw [hLinSplit, ← List.map_singleton (f := Fin.castSucc),
                      ← List.map_append, ← hLinMap]
                    change (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                      (b₀.castSucc, Fin.last n) :: (Fin.last n, b₁.castSucc) ::
                        linArrows ((b₁ :: ys).map Fin.castSucc) = _
                    rw [← hLinMap]
                  rw [hLinUs']
                  have hMapPerm : ((combLinkArrows tris_rem w).map
                      (Prod.map Fin.castSucc Fin.castSucc)).Perm
                      ((linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc) ++
                        (linArrows (b₁ :: ys)).map (Prod.map Fin.castSucc Fin.castSucc)) := by
                    simpa only [List.map_append] using
                      hRemPerm.map (Prod.map Fin.castSucc Fin.castSucc)
                  have hStep1 := (hMapPerm.cons (Fin.last n, b₁.castSucc)).cons
                    (b₀.castSucc, Fin.last n)
                  refine hStep1.trans ?_
                  let A := (linArrows (xs ++ [b₀])).map (Prod.map Fin.castSucc Fin.castSucc)
                  let B := (linArrows (b₁ :: ys)).map (Prod.map Fin.castSucc Fin.castSucc)
                  have hpA := (hPermMiddle A (Fin.last n, b₁.castSucc) B).symm.cons
                    (b₀.castSucc, Fin.last n)
                  exact hpA.trans (hPermMiddle A (b₀.castSucc, Fin.last n)
                    ((Fin.last n, b₁.castSucc) :: B)).symm
            · 
              obtain ⟨⟨t_v, ht_v, hvt_v⟩, us, hus_nodup, hv_notin, hFan⟩ := hSurf.2.2.2.2.1 v
              have ht_ne : t_v ≠ τ₀ := by
                intro hEq
                rw [hEq, hτ₀_set] at hvt_v
                simp only [Finset.mem_insert, Finset.mem_singleton] at hvt_v
                rcases hvt_v with h | h | h
                · exact hvb0 h
                · exact hvb1 h
                · exact hvw h
              have ht_rem : t_v ∈ tris_rem := (hSurf.2.1.mem_erase_iff).mpr ⟨ht_ne, ht_v⟩
              refine ⟨⟨liftTri t_v,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht_rem)),
                  by
                    simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hvt_v ⊢
                    rcases hvt_v with h | h | h <;> simp [liftTri, h]⟩, ?_⟩
              have hArr4 : combLinkArrows tris₄ v.castSucc =
                  (combLinkArrows tris_rem v).map (Prod.map Fin.castSucc Fin.castSucc) := by
                change combLinkArrows ([τ₁, τ₂] ++ tris_rem.map liftTri) v.castSucc = _
                unfold combLinkArrows
                rw [List.filterMap_append]
                change combLinkArrows [τ₁, τ₂] v.castSucc ++
                  combLinkArrows (tris_rem.map liftTri) v.castSucc = _
                rw [hLiftArrows]
                simp [combLinkArrows, τ₁, τ₂, Fin.castSucc_ne_last, Fin.castSucc_inj,
                  hvb0, hvb1, hvw]
              have hPermV : (combLinkArrows tris_rem v).Perm (combLinkArrows tris v) := by
                have hp := (hOrigArrowsPerm v).symm
                rwa [hτ₀_arr_other v hvb0 hvb1 hvw, List.nil_append] at hp
              refine ⟨us.map Fin.castSucc, hus_nodup.map (Fin.castSucc_injective n),
                by simp [Fin.castSucc_inj, hv_notin], ?_⟩
              rcases hFan with ⟨hlen3, hCyc⟩ | ⟨hlen2, hLin⟩
              · left
                refine ⟨by simp [hlen3], ?_⟩
                rw [hCycDef] at hCyc ⊢
                rw [hArr4]
                cases us with
                | nil => simp at hlen3
                | cons u₀ rest =>
                  have hMapCyc : ((cycEdgeList (u₀ :: rest)).map
                      (Prod.map Fin.castSucc Fin.castSucc)) =
                      cycEdgeList ((u₀ :: rest).map Fin.castSucc) := by
                    rw [hCycEq, List.map_cons, hCycEq, hLinMap]
                    simp
                  rw [← hMapCyc]
                  exact (hPermV.trans hCyc).map (Prod.map Fin.castSucc Fin.castSucc)
              · right
                refine ⟨by simp [hlen2], ?_⟩
                rw [hLinEq, ← hLinMap, hArr4]
                rw [hLinEq] at hLin
                exact (hPermV.trans hLin).map (Prod.map Fin.castSucc Fin.castSucc)
    · 
      let R₄ : Fin (n + 1) → Fin (n + 1) → Prop :=
        fun a b => ∃ t' ∈ tris₄, a ∈ combTriFinset t' ∧ b ∈ combTriFinset t'
      have hR₄_symm : ∀ {a b}, R₄ a b → R₄ b a := by
        rintro a b ⟨t', ht', ha, hb⟩
        exact ⟨t', ht', hb, ha⟩
      have hRT_symm : ∀ {a b}, Relation.ReflTransGen R₄ a b → Relation.ReflTransGen R₄ b a := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih => exact (Relation.ReflTransGen.single (hR₄_symm hbc)).trans ih
      have hTauToLast : ∀ z ∈ combTriFinset τ₀, R₄ z.castSucc (Fin.last n) := by
        intro z hz
        rw [hτ₀_set] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨τ₁, by simp [tris₄], by simp [τ₁, combTriFinset], by simp [τ₁, combTriFinset]⟩
        · exact ⟨τ₂, by simp [tris₄], by simp [τ₂, combTriFinset], by simp [τ₂, combTriFinset]⟩
        · exact ⟨τ₁, by simp [tris₄], by simp [τ₁, combTriFinset], by simp [τ₁, combTriFinset]⟩
      have hLiftPath : ∀ x y : Fin n, Relation.ReflTransGen R₄ x.castSucc y.castSucc := by
        intro x y
        have hOrig := hSurf.2.2.2.2.2 x y
        refine Relation.ReflTransGen.head_induction_on hOrig Relation.ReflTransGen.refl ?_
        rintro a c ⟨t, ht, hat, hct⟩ _ ih
        rcases Decidable.eq_or_ne t τ₀ with rfl | ht_eq
        · have h1 := Relation.ReflTransGen.single (hTauToLast a hat)
          have h2 := Relation.ReflTransGen.single (hR₄_symm (hTauToLast c hct))
          exact (h1.trans h2).trans ih
        · have ht_rem : t ∈ tris_rem := (hSurf.2.1.mem_erase_iff).mpr ⟨ht_eq, ht⟩
          have hStep : R₄ a.castSucc c.castSucc := by
            refine ⟨liftTri t,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht_rem)),
              ?_, ?_⟩
            · simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hat ⊢
              rcases hat with rfl | rfl | rfl <;> simp [liftTri]
            · simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hct ⊢
              rcases hct with rfl | rfl | rfl <;> simp [liftTri]
          exact (Relation.ReflTransGen.single hStep).trans ih
      have hToB0 : ∀ u : Fin (n + 1), Relation.ReflTransGen R₄ u b₀.castSucc := by
        intro u
        refine Fin.lastCases ?_ (fun x => hLiftPath x b₀) u
        exact Relation.ReflTransGen.single
          (hR₄_symm (hTauToLast b₀ (by rw [hτ₀_set]; simp)))
      intro u₁ u₂
      exact (hToB0 u₁).trans (hRT_symm (hToB0 u₂))

  
  let ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun x =>
    let m : ℝ := min (x b₀) (x b₁)
    Fin.snoc
      (fun j : Fin n => x j - (if j = b₀ then m else 0) - (if j = b₁ then m else 0))
      (2 * m)

  have hBij : Set.BijOn π (combCarrier (n + 1) tris₄) (combCarrier n tris) := by
    have hRightInv : Set.RightInvOn ψ π (combCarrier n tris) := by
      intro x _
      ext j
      simp only [π, ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.snoc_last]
      split_ifs <;> ring
    have hMaps_π : Set.MapsTo π (combCarrier (n + 1) tris₄) (combCarrier n tris) := by
      rintro z ⟨t', ht', hz_nonneg, hz_sum, hz_supp⟩
      have hπ_nonneg : ∀ j : Fin n, 0 ≤ π z j := by
        intro j
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 := hz_nonneg j.castSucc
        have h2 := hz_nonneg (Fin.last n)
        split_ifs <;> linarith
      have hπ_sum : ∑ j : Fin n, π z j = 1 := by
        calc ∑ j : Fin n, π z j
            = (∑ j : Fin n, z j.castSucc) +
              (∑ j : Fin n, if j = b₀ then (1 / 2 : ℝ) * z (Fin.last n) else 0) +
              (∑ j : Fin n, if j = b₁ then (1 / 2 : ℝ) * z (Fin.last n) else 0) := by
                simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
          _ = (∑ j : Fin n, z j.castSucc) + (1 / 2 : ℝ) * z (Fin.last n) +
              (1 / 2 : ℝ) * z (Fin.last n) := by
                simp [Finset.sum_ite_eq']
          _ = (∑ j : Fin n, z j.castSucc) + z (Fin.last n) := by ring
          _ = ∑ u : Fin (n + 1), z u := (Fin.sum_univ_castSucc z).symm
          _ = 1 := hz_sum
      simp only [tris₄, List.mem_cons, List.mem_map] at ht'
      rcases ht' with rfl | rfl | ⟨t, ht, rfl⟩
      · refine ⟨τ₀, hτ₀_mem, hπ_nonneg, hπ_sum, ?_⟩
        intro j hj
        rw [hτ₀_set] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        obtain ⟨hj0, hj1, hjw⟩ := hj
        have hz_j : z j.castSucc = 0 := by
          apply hz_supp
          simp [τ₁, combTriFinset, Fin.castSucc_ne_last, hj0, hjw]
        simp [π, hz_j, hj0, hj1]
      · refine ⟨τ₀, hτ₀_mem, hπ_nonneg, hπ_sum, ?_⟩
        intro j hj
        rw [hτ₀_set] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        obtain ⟨hj0, hj1, hjw⟩ := hj
        have hz_j : z j.castSucc = 0 := by
          apply hz_supp
          simp [τ₂, combTriFinset, Fin.castSucc_ne_last, hj1, hjw]
        simp [π, hz_j, hj0, hj1]
      · refine ⟨t, List.mem_of_mem_erase ht, hπ_nonneg, hπ_sum, ?_⟩
        intro j hj
        have hz_last : z (Fin.last n) = 0 := by
          apply hz_supp
          simp [liftTri, combTriFinset, (Fin.castSucc_ne_last _).symm]
        have hz_j : z j.castSucc = 0 := by
          apply hz_supp
          simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
          simp [liftTri, hj]
        simp [π, hz_last, hz_j]
    have hMaps_ψ : Set.MapsTo ψ (combCarrier n tris) (combCarrier (n + 1) tris₄) := by
      rintro x ⟨t, ht, hx_nonneg, hx_sum, hx_supp⟩
      let m : ℝ := min (x b₀) (x b₁)
      have hm_nonneg : 0 ≤ m := le_min (hx_nonneg b₀) (hx_nonneg b₁)
      have hm_le0 : m ≤ x b₀ := min_le_left _ _
      have hm_le1 : m ≤ x b₁ := min_le_right _ _
      have hψ_nonneg : ∀ u : Fin (n + 1), 0 ≤ ψ x u := by
        intro u
        refine Fin.lastCases ?_ (fun j => ?_) u
        · simp only [ψ, Fin.snoc_last]; linarith
        · simp only [ψ, Fin.snoc_castSucc]
          rcases Decidable.eq_or_ne j b₀ with rfl | hj0
          · simp only [↓reduceIte, hb₀₁, sub_zero]; linarith
          · rcases Decidable.eq_or_ne j b₁ with rfl | hj1
            · simp only [hj0, ↓reduceIte, sub_zero]; linarith
            · simp [hj0, hj1, hx_nonneg j]
      have hψ_sum : ∑ u : Fin (n + 1), ψ x u = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [ψ, Fin.snoc_castSucc, Fin.snoc_last]
        calc (∑ i : Fin n,
              (x i - (if i = b₀ then min (x b₀) (x b₁) else 0) -
                (if i = b₁ then min (x b₀) (x b₁) else 0))) +
              2 * min (x b₀) (x b₁)
            = (∑ i : Fin n, x i) -
              (∑ i : Fin n, if i = b₀ then min (x b₀) (x b₁) else 0) -
              (∑ i : Fin n, if i = b₁ then min (x b₀) (x b₁) else 0) +
              2 * min (x b₀) (x b₁) := by
                simp only [Finset.sum_sub_distrib]
          _ = (∑ i : Fin n, x i) - min (x b₀) (x b₁) - min (x b₀) (x b₁) +
              2 * min (x b₀) (x b₁) := by
                simp [Finset.sum_ite_eq']
          _ = ∑ i : Fin n, x i := by ring
          _ = 1 := hx_sum
      rcases Decidable.eq_or_ne t τ₀ with rfl | ht_eq
      · rcases le_total (x b₁) (x b₀) with hle10 | hle01
        · have hm_eq : min (x b₀) (x b₁) = x b₁ := min_eq_right hle10
          refine ⟨τ₁, by simp [tris₄], hψ_nonneg, hψ_sum, ?_⟩
          intro u
          refine Fin.lastCases ?_ (fun j => ?_) u <;> intro hu
          · exfalso; exact hu (by simp [τ₁, combTriFinset])
          · have hj0 : j ≠ b₀ := fun h => hu (by subst h; simp [τ₁, combTriFinset])
            have hjw : j ≠ w := fun h => hu (by subst h; simp [τ₁, combTriFinset])
            simp only [ψ, Fin.snoc_castSucc, hm_eq, hj0, ↓reduceIte, sub_zero]
            rcases Decidable.eq_or_ne j b₁ with rfl | hj1
            · simp
            · have hxj : x j = 0 := by
                apply hx_supp
                rw [hτ₀_set]
                simp [hj0, hj1, hjw]
              simp [hj1, hxj]
        · have hm_eq : min (x b₀) (x b₁) = x b₀ := min_eq_left hle01
          refine ⟨τ₂, by simp [tris₄], hψ_nonneg, hψ_sum, ?_⟩
          intro u
          refine Fin.lastCases ?_ (fun j => ?_) u <;> intro hu
          · exfalso; exact hu (by simp [τ₂, combTriFinset])
          · have hj1 : j ≠ b₁ := fun h => hu (by subst h; simp [τ₂, combTriFinset])
            have hjw : j ≠ w := fun h => hu (by subst h; simp [τ₂, combTriFinset])
            simp only [ψ, Fin.snoc_castSucc, hm_eq, hj1, ↓reduceIte, sub_zero]
            rcases Decidable.eq_or_ne j b₀ with rfl | hj0
            · simp
            · have hxj : x j = 0 := by
                apply hx_supp
                rw [hτ₀_set]
                simp [hj0, hj1, hjw]
              simp [hj0, hxj]
      · have ht_rem : t ∈ tris_rem := (hSurf.2.1.mem_erase_iff).mpr ⟨ht_eq, ht⟩
        have hm_zero : min (x b₀) (x b₁) = 0 := by
          have hNotBoth := hNoOther t ht_rem
          by_cases hb0_in : b₀ ∈ combTriFinset t
          · have hb1_out : b₁ ∉ combTriFinset t := fun hb1_in => hNotBoth ⟨hb0_in, hb1_in⟩
            have hx1 : x b₁ = 0 := hx_supp b₁ hb1_out
            rw [hx1]
            exact min_eq_right (hx_nonneg b₀)
          · have hx0 : x b₀ = 0 := hx_supp b₀ hb0_in
            rw [hx0]
            exact min_eq_left (hx_nonneg b₁)
        refine ⟨liftTri t,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht_rem)),
          hψ_nonneg, hψ_sum, ?_⟩
        intro u
        refine Fin.lastCases ?_ (fun j => ?_) u <;> intro hu
        · simp [ψ, Fin.snoc_last, hm_zero]
        · have hj_out : j ∉ combTriFinset t := by
            intro hj_in
            apply hu
            simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton] at hj_in ⊢
            rcases hj_in with rfl | rfl | rfl <;> simp [liftTri]
          simp [ψ, Fin.snoc_castSucc, hm_zero, hx_supp j hj_out]
    have hLeftInv : Set.LeftInvOn ψ π (combCarrier (n + 1) tris₄) := by
      rintro z ⟨t', ht', hz_nonneg, _, hz_supp⟩
      have hz_zero_or : z b₀.castSucc = 0 ∨ z b₁.castSucc = 0 := by
        simp only [tris₄, List.mem_cons, List.mem_map] at ht'
        rcases ht' with rfl | rfl | ⟨t, ht, rfl⟩
        · right
          apply hz_supp
          simp [τ₁, combTriFinset, Fin.castSucc_ne_last, hb₀₁.symm, hw₁.symm]
        · left
          apply hz_supp
          simp [τ₂, combTriFinset, Fin.castSucc_ne_last, hb₀₁, hw₀.symm]
        · have hNotBoth := hNoOther t ht
          by_cases hb0_in : b₀ ∈ combTriFinset t
          · right
            have hb1_out : b₁ ∉ combTriFinset t := fun hb1_in => hNotBoth ⟨hb0_in, hb1_in⟩
            apply hz_supp
            simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hb1_out ⊢
            simp [liftTri, hb1_out]
          · left
            apply hz_supp
            simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hb0_in ⊢
            simp [liftTri, hb0_in]
      have hMinEq : min (π z b₀) (π z b₁) = (1 / 2 : ℝ) * z (Fin.last n) := by
        have hπ0 : π z b₀ = z b₀.castSucc + (1 / 2 : ℝ) * z (Fin.last n) := by
          simp [π, hb₀₁]
        have hπ1 : π z b₁ = z b₁.castSucc + (1 / 2 : ℝ) * z (Fin.last n) := by
          simp [π, hb₀₁.symm]
        rw [hπ0, hπ1]
        rcases hz_zero_or with hz0 | hz1
        · rw [hz0, zero_add]
          exact min_eq_left (by linarith [hz_nonneg b₁.castSucc])
        · rw [hz1, zero_add]
          exact min_eq_right (by linarith [hz_nonneg b₀.castSucc])
      ext u
      refine Fin.lastCases ?_ (fun j => ?_) u
      · simp only [ψ, Fin.snoc_last, hMinEq]
        ring
      · simp only [ψ, Fin.snoc_castSucc]
        rw [hMinEq]
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> ring
    exact Set.InvOn.bijOn ⟨hLeftInv, hRightInv⟩ hMaps_π hMaps_ψ

  
  refine ⟨tris₄, bdry₄, π, rfl, hSurf4, hChi4, hIsBdry4, hBij, ?_, ?_, ?_, ?_⟩
  · ext j
    simp [bdry₄, π, Pi.single_apply, (Fin.castSucc_ne_last _).symm]
  · ext j
    simp only [bdry₄, List.getElem_cons_zero, List.getElem_cons_succ, π, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.castSucc_ne_last, ↓reduceIte, mul_one, zero_add]
    split_ifs <;> ring
  · ext j
    simp [bdry₄, π, Pi.single_apply, (Fin.castSucc_ne_last _).symm]
  · ext j
    simp [bdry₄, π, Pi.single_apply, (Fin.castSucc_ne_last _).symm]


theorem comb_oriented_disk_to_comb_disk2 : ∀ (N : ℕ) (tris : List (CombTri N)) (bdry : List (Fin N)),
      IsCombOrientedSurf2 N tris →
      combNegTwoChi N tris = -2 →
      IsCombBdryCycle tris bdry →
      IsCombDisk2 N (tris.map combTriFinset) ∧
      IsBdryCycleWalk2 N (tris.map combTriFinset) bdry ∧
      combCarrier N tris = surf2Carrier N (tris.map combTriFinset) :=
by
  intro N tris bdry hSurf hChi hBdry
  rcases hSurf with ⟨hNe, _hNodup_tris, hNodup_dir, hDist_tri, hVertFan, hSkelConn⟩
  rcases hBdry with ⟨hM3, hNodup_bdry, hPerm_bdry⟩
  let fTris : List (Finset (Fin N)) := tris.map combTriFinset
  let triDir : CombTri N → List (Fin N × Fin N) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  
  have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) →
      ∀ {x y : α}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hsym x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hsym _ _ hstep) ih

  
  have hDirLen : ∀ L : List (CombTri N), (L.flatMap triDir).length = 3 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons t rest ih =>
      have h3 : (triDir t).length = 3 := rfl
      rw [List.flatMap_cons, List.length_append, h3, ih, List.length_cons]
      omega

  have hDisjIdx : ∀ (L : List (CombTri N)),
      (L.flatMap triDir).Nodup →
      ∀ {r s : ℕ} (hrs : r < s) (hs : s < L.length) (p : Fin N × Fin N),
        p ∈ triDir (L[r]'(Nat.lt_trans hrs hs)) →
        p ∈ triDir (L[s]'hs) → False := by
    intro L
    induction L with
    | nil =>
      intro _ r s _ hs
      exact absurd hs (Nat.not_lt_zero s)
    | cons t rest ih =>
      intro hnd r s hrs hs p hpr hps
      rw [List.flatMap_cons, List.nodup_append] at hnd
      rcases hnd with ⟨_, hnd_rest, hdisj⟩
      cases s with
      | zero => omega
      | succ s' =>
        have hs' : s' < rest.length := by simp only [List.length_cons] at hs; omega
        cases r with
        | zero =>
          have hp_t : p ∈ triDir t := hpr
          have hp_s : p ∈ triDir (rest[s']'hs') := hps
          have hp_rest : p ∈ rest.flatMap triDir :=
            List.mem_flatMap.mpr ⟨rest[s']'hs', List.getElem_mem hs', hp_s⟩
          exact hdisj p hp_t p hp_rest rfl
        | succ r' =>
          exact ih hnd_rest (by omega) hs' p hpr hps

  have hFlatFilter : ∀ (L : List (CombTri N)),
      (L.flatMap triDir).Nodup →
      ∀ p : Fin N × Fin N,
        (L.filter (fun t => decide (p ∈ triDir t))).length =
          if p ∈ L.flatMap triDir then 1 else 0 := by
    intro L
    induction L with
    | nil =>
      intro _ p
      simp
    | cons t rest ih =>
      intro hnd p
      rw [List.flatMap_cons] at hnd ⊢
      rcases List.nodup_append.mp hnd with ⟨_, hnd_rest, hdisj⟩
      by_cases hp_t : p ∈ triDir t
      · have hp_not_rest : p ∉ rest.flatMap triDir :=
          fun hmem => hdisj p hp_t p hmem rfl
        have hp_all : p ∈ triDir t ++ rest.flatMap triDir := List.mem_append_left _ hp_t
        simp only [List.filter_cons, hp_t, decide_true, ↓reduceIte, List.length_cons,
          ih hnd_rest p, hp_not_rest, hp_all]
      · have hp_iff : p ∈ triDir t ++ rest.flatMap triDir ↔ p ∈ rest.flatMap triDir := by
          simp [hp_t]
        simp only [List.filter_cons, hp_t, decide_false, Bool.false_eq_true, ↓reduceIte,
          ih hnd_rest p, hp_iff]

  
  have hD1 : fTris ≠ [] := mt List.map_eq_nil_iff.mp hNe

  have hD3 : ∀ f ∈ fTris, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
    rcases hDist_tri t ht with ⟨h12, h23, h31⟩
    dsimp only [combTriFinset]
    have hnot : t.1 ∉ ({t.2.1, t.2.2} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h31.symm⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h23]

  have hD2 : fTris.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hEqGet
    by_contra hij
    have hij_val : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    have hi_t : i.val < tris.length := by
      have := i.isLt; simp only [fTris, List.length_map] at this; exact this
    have hj_t : j.val < tris.length := by
      have := j.isLt; simp only [fTris, List.length_map] at this; exact this
    have hEqSet : combTriFinset (tris[i.val]'hi_t) = combTriFinset (tris[j.val]'hj_t) := by
      simpa only [fTris, List.get_eq_getElem, List.getElem_map] using hEqGet
    have ht1_mem : tris[i.val]'hi_t ∈ tris := List.getElem_mem hi_t
    have ht2_mem : tris[j.val]'hj_t ∈ tris := List.getElem_mem hj_t
    have hDist1 := hDist_tri _ ht1_mem
    have hDist2 := hDist_tri _ ht2_mem
    have hSameDirFalse : ∀ p : Fin N × Fin N,
        p ∈ triDir (tris[i.val]'hi_t) → p ∈ triDir (tris[j.val]'hj_t) → False := by
      intro p hp1 hp2
      rcases Nat.lt_or_gt_of_ne hij_val with hlt | hgt
      · exact hDisjIdx tris hNodup_dir hlt hj_t p hp1 hp2
      · exact hDisjIdx tris hNodup_dir hgt hi_t p hp2 hp1
    generalize ht1_eq : tris[i.val]'hi_t = t₁ at hEqSet ht1_mem hDist1 hSameDirFalse
    generalize ht2_eq : tris[j.val]'hj_t = t₂ at hEqSet ht2_mem hDist2 hSameDirFalse
    rcases t₁ with ⟨a, b, c⟩
    rcases t₂ with ⟨x, y, z⟩
    rcases hDist1 with ⟨hab, hbc, hca⟩
    rcases hDist2 with ⟨hxy, hyz, hzx⟩
    have hx_mem : x ∈ ({a, b, c} : Finset (Fin N)) := by
      change x ∈ combTriFinset (a, b, c)
      rw [hEqSet]
      simp [combTriFinset]
    have hy_mem : y ∈ ({a, b, c} : Finset (Fin N)) := by
      change y ∈ combTriFinset (a, b, c)
      rw [hEqSet]
      simp [combTriFinset]
    have hz_mem : z ∈ ({a, b, c} : Finset (Fin N)) := by
      change z ∈ combTriFinset (a, b, c)
      rw [hEqSet]
      simp [combTriFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem hz_mem
    have hPerm6 :
        ((x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b)) ∨
        ((x = a ∧ y = c ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) ∨ (x = b ∧ y = a ∧ z = c)) := by
      rcases hx_mem with rfl | rfl | rfl <;>
        rcases hy_mem with rfl | rfl | rfl <;>
        rcases hz_mem with rfl | rfl | rfl <;>
        tauto
    rcases hPerm6 with hEven | hOdd
    · have hp1 : (a, b) ∈ triDir (a, b, c) := by simp [triDir]
      have hp2 : (a, b) ∈ triDir (x, y, z) := by
        rcases hEven with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [triDir]
      exact hSameDirFalse (a, b) hp1 hp2
    · have hbc_lk : (b, c) ∈ combLinkArrows tris a :=
        List.mem_filterMap.mpr ⟨(a, b, c), ht1_mem, by simp⟩
      have hcb_lk : (c, b) ∈ combLinkArrows tris a := by
        refine List.mem_filterMap.mpr ⟨(x, y, z), ht2_mem, ?_⟩
        have hac : a ≠ c := hca.symm
        rcases hOdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp
        · simp [hac, hab]
        · simp [hab]
      obtain ⟨us, hNodup_us, _, hFan⟩ := (hVertFan a).2
      let d := us.length
      rcases hFan with ⟨hd3, hPerm_cyc⟩ | ⟨_hd2, hPerm_lin⟩
      · have hbc_in := (hPerm_cyc.mem_iff).mp hbc_lk
        have hcb_in := (hPerm_cyc.mem_iff).mp hcb_lk
        rcases List.mem_map.mp hbc_in with ⟨k₁, _, hk₁_eq⟩
        rcases List.mem_map.mp hcb_in with ⟨k₂, _, hk₂_eq⟩
        rcases Prod.mk.inj hk₁_eq with ⟨hk1_fst, hk1_snd⟩
        rcases Prod.mk.inj hk₂_eq with ⟨hk2_fst, hk2_snd⟩
        have hEq1 : k₁.val = (k₂.val + 1) % d :=
          (hNodup_us.getElem_inj_iff).mp (hk1_fst.trans hk2_snd.symm)
        have hEq2 : k₂.val = (k₁.val + 1) % d :=
          (hNodup_us.getElem_inj_iff).mp (hk2_fst.trans hk1_snd.symm)
        have hk1_lt : k₁.val < d := k₁.isLt
        have hk2_lt : k₂.val < d := k₂.isLt
        have hd3' : 3 ≤ d := hd3
        by_cases h1 : k₁.val + 1 < d <;> by_cases h2 : k₂.val + 1 < d
        · rw [Nat.mod_eq_of_lt h2] at hEq1
          rw [Nat.mod_eq_of_lt h1] at hEq2
          omega
        · have hk2_d : k₂.val + 1 = d := by omega
          rw [hk2_d, Nat.mod_self] at hEq1
          rw [Nat.mod_eq_of_lt h1] at hEq2
          omega
        · have hk1_d : k₁.val + 1 = d := by omega
          rw [Nat.mod_eq_of_lt h2] at hEq1
          rw [hk1_d, Nat.mod_self] at hEq2
          omega
        · have hk2_d : k₂.val + 1 = d := by omega
          rw [hk2_d, Nat.mod_self] at hEq1
          omega
      · have hbc_in := (hPerm_lin.mem_iff).mp hbc_lk
        have hcb_in := (hPerm_lin.mem_iff).mp hcb_lk
        rcases List.mem_map.mp hbc_in with ⟨k₁, _, hk₁_eq⟩
        rcases List.mem_map.mp hcb_in with ⟨k₂, _, hk₂_eq⟩
        rcases Prod.mk.inj hk₁_eq with ⟨hk1_fst, hk1_snd⟩
        rcases Prod.mk.inj hk₂_eq with ⟨hk2_fst, hk2_snd⟩
        have hEq1 : k₁.val = k₂.val + 1 :=
          (hNodup_us.getElem_inj_iff).mp (hk1_fst.trans hk2_snd.symm)
        have hEq2 : k₂.val = k₁.val + 1 :=
          (hNodup_us.getElem_inj_iff).mp (hk2_fst.trans hk1_snd.symm)
        omega

  
  have hTriSubIff : ∀ {u v : Fin N} (_huv : u ≠ v) {t : CombTri N}
      (_ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1),
      ({u, v} : Finset (Fin N)) ⊆ combTriFinset t ↔
        ((u, v) ∈ triDir t ∨ (v, u) ∈ triDir t) := by
    intro u v huv t _ht
    rcases t with ⟨a, b, c⟩
    constructor
    · intro hsub
      have hu : u ∈ ({a, b, c} : Finset (Fin N)) := hsub (by simp)
      have hv : v ∈ ({a, b, c} : Finset (Fin N)) := hsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> tauto
    · intro hmem x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto

  have hTriDirExcl : ∀ {u v : Fin N} {t : CombTri N}
      (ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1),
      ¬ ((u, v) ∈ triDir t ∧ (v, u) ∈ triDir t) := by
    intro u v t ht ⟨h1, h2⟩
    rcases t with ⟨a, b, c⟩
    rcases ht with ⟨hab, hbc, hca⟩
    simp only [triDir, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> tauto

  have hFilterOrLen : ∀ (L : List (CombTri N)) (q₁ q₂ : CombTri N → Bool),
      (∀ x ∈ L, ¬ (q₁ x = true ∧ q₂ x = true)) →
      (L.filter (fun x => q₁ x || q₂ x)).length =
        (L.filter q₁).length + (L.filter q₂).length := by
    intro L q₁ q₂
    induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hexcl
      have hx : ¬ (q₁ x = true ∧ q₂ x = true) := hexcl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, ¬ (q₁ y = true ∧ q₂ y = true) :=
        fun y hy => hexcl y (List.mem_cons_of_mem x hy)
      cases h1 : q₁ x <;> cases h2 : q₂ x
      · simp [h1, h2, ih hxs]
      · simp [h1, h2, ih hxs]; omega
      · simp [h1, h2, ih hxs]; omega
      · exfalso; exact hx ⟨h1, h2⟩

  have hMasterMult : ∀ {u v : Fin N}, u ≠ v →
      (fTris.filter (fun f => decide (({u, v} : Finset (Fin N)) ⊆ f))).length =
        (if (u, v) ∈ combDirEdges tris then 1 else 0) +
        (if (v, u) ∈ combDirEdges tris then 1 else 0) := by
    intro u v huv
    have hmap :
        (fTris.filter (fun f => decide (({u, v} : Finset (Fin N)) ⊆ f))).length =
          (tris.filter (fun t => decide (({u, v} : Finset (Fin N)) ⊆ combTriFinset t))).length := by
      dsimp only [fTris]
      rw [List.filter_map, List.length_map]
      rfl
    rw [hmap]
    let q₁ : CombTri N → Bool := fun t => decide ((u, v) ∈ triDir t)
    let q₂ : CombTri N → Bool := fun t => decide ((v, u) ∈ triDir t)
    have hcongr :
        tris.filter (fun t => decide (({u, v} : Finset (Fin N)) ⊆ combTriFinset t)) =
          tris.filter (fun t => q₁ t || q₂ t) := by
      refine List.filter_congr ?_
      intro t ht
      have hiff := hTriSubIff huv (hDist_tri t ht)
      by_cases h1 : (u, v) ∈ triDir t <;> by_cases h2 : (v, u) ∈ triDir t <;>
        simp [q₁, q₂, h1, h2, hiff]
    rw [hcongr, hFilterOrLen tris q₁ q₂ (fun t ht => by
      simp only [q₁, q₂, decide_eq_true_eq]
      exact hTriDirExcl (hDist_tri t ht))]
    dsimp only [q₁, q₂]
    rw [hFlatFilter tris hNodup_dir (u, v), hFlatFilter tris hNodup_dir (v, u)]
    rfl

  have hD4 : ∀ e ∈ surf2Edges N fTris,
      (fTris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (fTris.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he_card, f₀, hf₀, he_sub⟩
    rcases Finset.card_eq_two.mp he_card with ⟨u, v, huv, rfl⟩
    have hpos : 0 < (fTris.filter (fun f => decide (({u, v} : Finset (Fin N)) ⊆ f))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true he_sub⟩)
    rw [hMasterMult huv] at hpos ⊢
    split_ifs at hpos ⊢ <;> omega

  have hDirPairEdge : ∀ {p : Fin N × Fin N}, p ∈ combDirEdges tris →
      p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin N)) ∈ surf2Edges N fTris := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨t, ht, hp_t⟩
    rcases hDist_tri t ht with ⟨h12, h23, h31⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_t
    have hne : p.1 ≠ p.2 := by
      rcases hp_t with rfl | rfl | rfl
      · exact h12
      · exact h23
      · exact h31
    have hsub : ({p.1, p.2} : Finset (Fin N)) ⊆ combTriFinset t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [combTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hp_t with rfl | rfl | rfl <;> tauto
    refine ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
      combTriFinset t, List.mem_map_of_mem ht, hsub⟩⟩

  have hBdryBridge : ∀ e : Finset (Fin N),
      e ∈ surf2BdryEdges N fTris ↔
        ∃ p ∈ combBdryEdges tris, e = ({p.1, p.2} : Finset (Fin N)) := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨he_edge, hlen1⟩
      rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he_edge).2.1 with ⟨u, v, huv, rfl⟩
      rw [hMasterMult huv] at hlen1
      by_cases huv_in : (u, v) ∈ combDirEdges tris
      · have hvu_out : (v, u) ∉ combDirEdges tris := by
          intro hvu_in
          simp only [huv_in, hvu_in, ↓reduceIte] at hlen1
          omega
        exact ⟨(u, v), List.mem_filter.mpr ⟨huv_in, decide_eq_true hvu_out⟩, rfl⟩
      · have hvu_in : (v, u) ∈ combDirEdges tris := by
          by_contra hvu_out
          simp only [huv_in, hvu_out, ↓reduceIte] at hlen1
          omega
        exact ⟨(v, u), List.mem_filter.mpr ⟨hvu_in, decide_eq_true huv_in⟩, Finset.pair_comm u v⟩
    · rintro ⟨⟨u, v⟩, hp_mem, rfl⟩
      rcases List.mem_filter.mp hp_mem with ⟨huv_in, hvu_dec⟩
      have hvu_out : (v, u) ∉ combDirEdges tris := of_decide_eq_true hvu_dec
      obtain ⟨huv, he_edge⟩ := hDirPairEdge huv_in
      refine Finset.mem_filter.mpr ⟨he_edge, ?_⟩
      rw [hMasterMult huv]
      simp [huv_in, hvu_out]

  have hD9 : ((surf2Verts N fTris).card : ℤ) - ((surf2Edges N fTris).card : ℤ) +
      (fTris.length : ℤ) = 1 := by
    have hVertsUniv : surf2Verts N fTris = Finset.univ := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨t, ht, hv⟩ := (hVertFan v).1
      exact ⟨combTriFinset t, List.mem_map_of_mem ht, hv⟩
    have hCardV : (surf2Verts N fTris).card = N := by
      rw [hVertsUniv, Finset.card_univ, Fintype.card_fin]

    let B_set := surf2BdryEdges N fTris
    let E_set := surf2Edges N fTris
    let D_set := (combDirEdges tris).toFinset

    have hNodup_cb : (combBdryEdges tris).Nodup := hNodup_dir.filter _
    have hCardB : B_set.card = (combBdryEdges tris).length := by
      rw [← List.toFinset_card_of_nodup hNodup_cb]
      symm
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
      · intro p hp
        exact (hBdryBridge _).mpr ⟨p, List.mem_toFinset.mp hp, rfl⟩
      · intro p₁ hp₁ p₂ hp₂ hEqPair
        have hp₁_cb := List.mem_toFinset.mp hp₁
        have hp₂_cb := List.mem_toFinset.mp hp₂
        have hp₁_dir : p₁ ∈ combDirEdges tris := (List.mem_filter.mp hp₁_cb).1
        have hp₁_rev : (p₁.2, p₁.1) ∉ combDirEdges tris :=
          of_decide_eq_true (List.mem_filter.mp hp₁_cb).2
        have hp₂_dir : p₂ ∈ combDirEdges tris := (List.mem_filter.mp hp₂_cb).1
        have hp₁_ne : p₁.1 ≠ p₁.2 := (hDirPairEdge hp₁_dir).1
        have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
          rw [← hEqPair]; simp
        have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := by
          rw [← hEqPair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rcases hmem1 with h1a | h1b <;> rcases hmem2 with h2a | h2b
        · exfalso; exact hp₁_ne (h1a.trans h2a.symm)
        · exact Prod.ext h1a h2b
        · exfalso
          have hrev_eq : (p₁.2, p₁.1) = p₂ := Prod.ext h2a h1b
          exact hp₁_rev (hrev_eq ▸ hp₂_dir)
        · exfalso; exact hp₁_ne (h1b.trans h2b.symm)
      · intro e he
        obtain ⟨p, hp, rfl⟩ := (hBdryBridge e).mp he
        exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩

    have hCardD : D_set.card = 3 * tris.length := by
      dsimp only [D_set]
      rw [List.toFinset_card_of_nodup hNodup_dir]
      exact hDirLen tris

    have hFib : D_set.card =
        ∑ e ∈ E_set, (D_set.filter (fun p => ({p.1, p.2} : Finset (Fin N)) = e)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => (hDirPairEdge (List.mem_toFinset.mp hp)).2)

    have hFibMult : ∀ e ∈ E_set,
        (D_set.filter (fun p => ({p.1, p.2} : Finset (Fin N)) = e)).card =
          (fTris.filter (fun f => decide (e ⊆ f))).length := by
      intro e he
      rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1 with ⟨u, v, huv, rfl⟩
      have hFilterEq :
          D_set.filter (fun p => ({p.1, p.2} : Finset (Fin N)) = {u, v}) =
            ({(u, v), (v, u)} : Finset (Fin N × Fin N)).filter (fun p => p ∈ D_set) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hpD, hpair⟩
          have hp_ne : p.1 ≠ p.2 := (hDirPairEdge (List.mem_toFinset.mp hpD)).1
          have h1 : p.1 ∈ ({u, v} : Finset (Fin N)) := by rw [← hpair]; simp
          have h2 : p.2 ∈ ({u, v} : Finset (Fin N)) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          refine ⟨?_, hpD⟩
          rcases h1 with h1u | h1v <;> rcases h2 with h2u | h2v
          · exfalso; exact hp_ne (h1u.trans h2u.symm)
          · exact Or.inl (Prod.ext h1u h2v)
          · exact Or.inr (Prod.ext h1v h2u)
          · exfalso; exact hp_ne (h1v.trans h2v.symm)
        · rintro ⟨rfl | rfl, hpD⟩
          · exact ⟨hpD, rfl⟩
          · exact ⟨hpD, Finset.pair_comm v u⟩
      have hp_pair_ne : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
      rw [hFilterEq, hMasterMult huv, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : (u, v) ∈ combDirEdges tris <;> by_cases h2 : (v, u) ∈ combDirEdges tris
      · have h1D : (u, v) ∈ D_set := List.mem_toFinset.mpr h1
        have h2D : (v, u) ∈ D_set := List.mem_toFinset.mpr h2
        simp only [h1D, h2D, h1, h2, ↓reduceIte]
        exact Finset.card_pair hp_pair_ne
      · have h1D : (u, v) ∈ D_set := List.mem_toFinset.mpr h1
        have h2D : (v, u) ∉ D_set := by simpa [D_set] using h2
        simp only [h1D, h2D, h1, h2, ↓reduceIte]
        rfl
      · have h1D : (u, v) ∉ D_set := by simpa [D_set] using h1
        have h2D : (v, u) ∈ D_set := List.mem_toFinset.mpr h2
        simp only [h1D, h2D, h1, h2, ↓reduceIte]
        rfl
      · have h1D : (u, v) ∉ D_set := by simpa [D_set] using h1
        have h2D : (v, u) ∉ D_set := by simpa [D_set] using h2
        simp only [h1D, h2D, h1, h2, ↓reduceIte]
        rfl

    have hSumEq : D_set.card = ∑ e ∈ E_set, (fTris.filter (fun f => decide (e ⊆ f))).length := by
      rw [hFib]
      exact Finset.sum_congr rfl hFibMult

    have hB_sub : B_set ⊆ E_set := Finset.filter_subset _ _
    have hB_le_E : B_set.card ≤ E_set.card := Finset.card_le_card hB_sub
    have hSumB : ∑ e ∈ B_set, (fTris.filter (fun f => decide (e ⊆ f))).length = B_set.card := by
      have h1 : ∀ e ∈ B_set, (fTris.filter (fun f => decide (e ⊆ f))).length = 1 :=
        fun e he => (Finset.mem_filter.mp he).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hSumInt :
        ∑ e ∈ E_set \ B_set, (fTris.filter (fun f => decide (e ⊆ f))).length =
          2 * (E_set.card - B_set.card) := by
      have h2 : ∀ e ∈ E_set \ B_set, (fTris.filter (fun f => decide (e ⊆ f))).length = 2 := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heE, heNotB⟩
        have hne1 : (fTris.filter (fun f => decide (e ⊆ f))).length ≠ 1 :=
          fun h1 => heNotB (Finset.mem_filter.mpr ⟨heE, h1⟩)
        rcases hD4 e heE with h1 | h2
        · exact absurd h1 hne1
        · exact h2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hB_sub, mul_comm]

    have hDoubleCount : 3 * tris.length = 2 * (E_set.card - B_set.card) + B_set.card := by
      rw [← hCardD, hSumEq, ← Finset.sum_sdiff hB_sub, hSumInt, hSumB]

    have hLenF : fTris.length = tris.length := List.length_map _
    unfold combNegTwoChi at hChi
    rw [hCardV, hLenF]
    rw [← hCardB] at hChi
    dsimp only [E_set, B_set] at hDoubleCount hB_le_E hChi
    omega

  
  have hLkListEq : ∀ (v : Fin N) (L : List (CombTri N)),
      (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (((L.map combTriFinset).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) =
        (combLinkArrows L v).map (fun p => ({p.1, p.2} : Finset (Fin N))) := by
    intro v L
    induction L with
    | nil => intro _; rfl
    | cons t rest ih =>
      intro hL
      have ht := hL t List.mem_cons_self
      have hrest : ∀ s ∈ rest, s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.2.2 ≠ s.1 :=
        fun s hs => hL s (List.mem_cons_of_mem t hs)
      rcases t with ⟨a, b, c⟩
      rcases ht with ⟨hab, hbc, hca⟩
      by_cases hva : v = a
      · subst hva
        have hsdiff : ({v, b, c} : Finset (Fin N)) \ {v} = {b, c} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxv⟩
            · exact absurd rfl hxv
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), hca⟩
        simp [combLinkArrows, combTriFinset, hsdiff, ih hrest]
      · by_cases hvb : v = b
        · subst hvb
          have hsdiff : ({a, v, c} : Finset (Fin N)) \ {v} = {c, a} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hxv⟩
              · exact Or.inr rfl
              · exact absurd rfl hxv
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩
              · exact ⟨Or.inl rfl, hab⟩
          simp [combLinkArrows, combTriFinset, hva, hsdiff, ih hrest]
        · by_cases hvc : v = c
          · subst hvc
            have hsdiff : ({a, b, v} : Finset (Fin N)) \ {v} = {a, b} := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hxv⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd rfl hxv
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hca.symm⟩
                · exact ⟨Or.inr (Or.inl rfl), hbc⟩
            simp [combLinkArrows, combTriFinset, hva, hvb, hsdiff, ih hrest]
          · have hv_notin : v ∉ ({a, b, c} : Finset (Fin N)) := by
              simp [hva, hvb, hvc]
            simp [combLinkArrows, combTriFinset, hva, hvb, hvc, hv_notin, ih hrest]

  have hD5 : ∀ v ∈ surf2Verts N fTris,
      let lkEdges := (fTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges N fTris, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N fTris, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v _hv_mem
    let lkEdges := (fTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    change IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges N fTris, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N fTris, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)

    
    have hLkVertEdge : ∀ u ∈ lkVerts, u ≠ v ∧ ({v, u} : Finset (Fin N)) ∈ surf2Edges N fTris := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hu_s⟩
      rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
      rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hv_dec⟩
      have hv_f : v ∈ f := of_decide_eq_true hv_dec
      rcases Finset.mem_sdiff.mp hu_s with ⟨hu_f, hu_not_v⟩
      have huv : u ≠ v := by simpa using hu_not_v
      have hsub : ({v, u} : Finset (Fin N)) ⊆ f := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact ⟨huv, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_mem, hsub⟩⟩

    have hLkDegMult : ∀ {u : Fin N}, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (fTris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro u huv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congr_arg List.length (List.filter_congr ?_)
      intro f _
      change (decide (u ∈ f \ {v}) && decide (v ∈ f)) = decide (({v, u} : Finset (Fin N)) ⊆ f)
      have hiff : (u ∈ f \ {v} ∧ v ∈ f) ↔ ({v, u} : Finset (Fin N)) ⊆ f := by
        constructor
        · rintro ⟨hu_sdiff, hv_f⟩ x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hv_f
          · exact (Finset.mem_sdiff.mp hu_sdiff).1
        · intro hsub
          refine ⟨Finset.mem_sdiff.mpr ⟨hsub (by simp), by simp [huv]⟩, hsub (by simp)⟩
      by_cases h1 : u ∈ f \ {v} <;> by_cases h2 : v ∈ f
      · have hsub : ({v, u} : Finset (Fin N)) ⊆ f := hiff.mp ⟨h1, h2⟩
        simp [h1, h2, hsub]
      · have hnsub : ¬ (({v, u} : Finset (Fin N)) ⊆ f) := fun hs => h2 (hiff.mpr hs).2
        simp [h1, h2, hnsub]
      · have hnsub : ¬ (({v, u} : Finset (Fin N)) ⊆ f) := fun hs => h1 (hiff.mpr hs).1
        simp [h1, h2, hnsub]
      · have hnsub : ¬ (({v, u} : Finset (Fin N)) ⊆ f) := fun hs => h1 (hiff.mpr hs).1
        simp [h1, h2, hnsub]

    have hBdryAtV : (∃ e ∈ surf2BdryEdges N fTris, v ∈ e) ↔
        (∃ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) := by
      constructor
      · rintro ⟨e, he_bdry, hv_e⟩
        rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
        rcases (Finset.mem_filter.mp he_edge).2 with ⟨he_card, f₀, hf₀, he_sub⟩
        rcases Finset.card_eq_two.mp he_card with ⟨a, b, hab, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_e
        have hex_u : ∃ u : Fin N, u ≠ v ∧ ({a, b} : Finset (Fin N)) = {v, u} := by
          rcases hv_e with rfl | rfl
          · exact ⟨b, hab.symm, rfl⟩
          · exact ⟨a, hab, Finset.pair_comm a v⟩
        rcases hex_u with ⟨u, huv, hPairEq⟩
        rw [hPairEq] at he_sub hlen1
        have hv_f0 : v ∈ f₀ := he_sub (by simp)
        have hu_sdiff : u ∈ f₀ \ {v} :=
          Finset.mem_sdiff.mpr ⟨he_sub (by simp), by simp [huv]⟩
        have hs_mem : f₀ \ {v} ∈ lkEdges :=
          List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀, decide_eq_true hv_f0⟩, rfl⟩
        have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀ \ {v}, hs_mem, hu_sdiff⟩
        exact ⟨u, hu_lk, (hLkDegMult huv).trans hlen1⟩
      · rintro ⟨u, hu_lk, hdeg1⟩
        obtain ⟨huv, he_edge⟩ := hLkVertEdge u hu_lk
        have hmult1 : (fTris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length = 1 :=
          (hLkDegMult huv).symm.trans hdeg1
        exact ⟨{v, u}, Finset.mem_filter.mpr ⟨he_edge, hmult1⟩, by simp⟩

    have hLkPush : lkEdges = (combLinkArrows tris v).map (fun p => ({p.1, p.2} : Finset (Fin N))) :=
      hLkListEq v tris hDist_tri

    let R_lk : Fin N → Fin N → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
    have hSymmLk : ∀ {x y : Fin N}, Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_lk y x :=
      hSymmRTG (fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩)

    obtain ⟨us, hNodup_us, _hv_not, hFan⟩ := (hVertFan v).2
    let d := us.length
    rcases hFan with ⟨hd3, hPerm_cyc⟩ | ⟨hd2, hPerm_lin⟩
    · 
      have hd_pos : 0 < d := by omega
      let modelEdges : List (Finset (Fin N)) :=
        (List.finRange d).map (fun i =>
          ({us[i.val]'i.isLt, us[(i.val + 1) % d]'(Nat.mod_lt _ hd_pos)} : Finset (Fin N)))
      have hPerm_edges : lkEdges.Perm modelEdges := by
        rw [hLkPush]
        exact (hPerm_cyc.map (fun p => ({p.1, p.2} : Finset (Fin N)))).trans (by
          rw [List.map_map])

      have hLkVertsIff : ∀ u : Fin N, u ∈ lkVerts ↔ u ∈ us := by
        intro u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hu_s⟩
          have hs_mod : s ∈ modelEdges := (hPerm_edges.mem_iff).mp hs
          rcases List.mem_map.mp hs_mod with ⟨i, _, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
          rcases hu_s with rfl | rfl <;> exact List.getElem_mem _
        · intro hu_us
          rcases List.mem_iff_getElem.mp hu_us with ⟨k, hk, rfl⟩
          let s₀ : Finset (Fin N) := {us[k]'hk, us[(k + 1) % d]'(Nat.mod_lt _ hd_pos)}
          have hs₀_mod : s₀ ∈ modelEdges :=
            List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
          exact ⟨s₀, (hPerm_edges.mem_iff).mpr hs₀_mod, by simp [s₀]⟩

      have hWalk0 : ∀ (m : ℕ) (hm : m < d),
          Relation.ReflTransGen R_lk (us[0]'hd_pos) (us[m]'hm) := by
        intro m
        induction m with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ m ih =>
          intro hm1
          have hm : m < d := Nat.lt_of_succ_lt hm1
          have hmod : (m + 1) % d = m + 1 := Nat.mod_eq_of_lt hm1
          let s_m : Finset (Fin N) := {us[m]'hm, us[(m + 1) % d]'(Nat.mod_lt _ hd_pos)}
          have hs_mod : s_m ∈ modelEdges :=
            List.mem_map.mpr ⟨⟨m, hm⟩, List.mem_finRange _, rfl⟩
          have hs_lk : s_m ∈ lkEdges := (hPerm_edges.mem_iff).mpr hs_mod
          have h2 : us[m + 1]'hm1 ∈ s_m := by
            dsimp only [s_m]
            simp [hmod]
          exact (ih hm).tail ⟨s_m, hs_lk, by simp [s_m], h2⟩

      have hConn : IsSimpleGraphConn lkVerts lkEdges := by
        refine ⟨⟨us[0]'hd_pos, (hLkVertsIff _).mpr (List.getElem_mem hd_pos)⟩, ?_⟩
        intro u₁ hu₁ u₂ hu₂
        rcases List.mem_iff_getElem.mp ((hLkVertsIff u₁).mp hu₁) with ⟨m₁, hm₁, rfl⟩
        rcases List.mem_iff_getElem.mp ((hLkVertsIff u₂).mp hu₂) with ⟨m₂, hm₂, rfl⟩
        exact (hSymmLk (hWalk0 m₁ hm₁)).trans (hWalk0 m₂ hm₂)

      have hModPred : ∀ (i k : ℕ), i < d → k < d →
          ((i + 1) % d = k ↔ i = (k + d - 1) % d) := by
        intro i k hi hk
        have hd3' : 3 ≤ d := hd3
        by_cases hk0 : k = 0
        · subst hk0
          have hpred : (0 + d - 1) % d = d - 1 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hpred]
          by_cases hi1 : i + 1 < d
          · rw [Nat.mod_eq_of_lt hi1]
            omega
          · have hid : i + 1 = d := by omega
            rw [hid, Nat.mod_self]
            omega
        · have hk_pred : (k + d - 1) % d = k - 1 := by
            have h1 : k + d - 1 = (k - 1) + d := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hk_pred]
          by_cases hi1 : i + 1 < d
          · rw [Nat.mod_eq_of_lt hi1]
            omega
          · have hid : i + 1 = d := by omega
            rw [hid, Nat.mod_self]
            omega

      have hAllDeg2 : ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rw [(hPerm_edges.filter _).length_eq]
        rcases List.mem_iff_getElem.mp ((hLkVertsIff u).mp hu) with ⟨k, hk, rfl⟩
        dsimp only [modelEdges]
        rw [List.filter_map, List.length_map]
        let F_list := (List.finRange d).filter (fun i : Fin d =>
          decide (us[k]'hk ∈ ({us[i.val]'i.isLt, us[(i.val + 1) % d]'(Nat.mod_lt _ hd_pos)} :
            Finset (Fin N))))
        change F_list.length = 2
        have hF_nd : F_list.Nodup := (List.nodup_finRange d).filter _
        rw [← List.toFinset_card_of_nodup hF_nd]
        let i_cur : Fin d := ⟨k, hk⟩
        let i_prev : Fin d := ⟨(k + d - 1) % d, Nat.mod_lt _ hd_pos⟩
        have hSetEq : F_list.toFinset = {i_cur, i_prev} := by
          ext i
          simp only [F_list, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
          rw [hNodup_us.getElem_inj_iff, hNodup_us.getElem_inj_iff]
          constructor
          · rintro (h1 | h2)
            · exact Or.inl (Fin.ext h1.symm)
            · exact Or.inr (Fin.ext ((hModPred i.val k i.isLt hk).mp h2.symm))
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ((hModPred i_prev.val k i_prev.isLt hk).mpr rfl).symm
        have hNeIdx : i_cur ≠ i_prev := by
          intro hEq
          have hval : k = (k + d - 1) % d := congr_arg Fin.val hEq
          have hmod := (hModPred k k hk hk).mpr hval
          have hd3' : 3 ≤ d := hd3
          by_cases hk1 : k + 1 < d
          · rw [Nat.mod_eq_of_lt hk1] at hmod; omega
          · have hkd : k + 1 = d := by omega
            rw [hkd, Nat.mod_self] at hmod; omega
        rw [hSetEq, Finset.card_pair hNeIdx]

      have hNoBdry : ¬ ∃ e ∈ surf2BdryEdges N fTris, v ∈ e := by
        rw [hBdryAtV]
        rintro ⟨u, hu, hdeg1⟩
        have hdeg2 := hAllDeg2 u hu
        omega

      exact ⟨hConn, fun hB => absurd hB hNoBdry, fun _ => hAllDeg2⟩

    · 
      have hd_pos : 0 < d := by omega
      have hd1_pos : 0 < d - 1 := by omega
      let modelEdges : List (Finset (Fin N)) :=
        (List.finRange (d - 1)).map (fun i =>
          ({us[i.val]'(by omega), us[i.val + 1]'(by omega)} : Finset (Fin N)))
      have hPerm_edges : lkEdges.Perm modelEdges := by
        rw [hLkPush]
        exact (hPerm_lin.map (fun p => ({p.1, p.2} : Finset (Fin N)))).trans (by
          rw [List.map_map])

      have hLkVertsIff : ∀ u : Fin N, u ∈ lkVerts ↔ u ∈ us := by
        intro u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hu_s⟩
          have hs_mod : s ∈ modelEdges := (hPerm_edges.mem_iff).mp hs
          rcases List.mem_map.mp hs_mod with ⟨i, _, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
          rcases hu_s with rfl | rfl <;> exact List.getElem_mem _
        · intro hu_us
          rcases List.mem_iff_getElem.mp hu_us with ⟨k, hk, rfl⟩
          by_cases hk0 : k = 0
          · subst hk0
            let s₀ : Finset (Fin N) := {us[0]'hd_pos, us[1]'(by omega)}
            have hs₀_mod : s₀ ∈ modelEdges :=
              List.mem_map.mpr ⟨⟨0, hd1_pos⟩, List.mem_finRange _, rfl⟩
            exact ⟨s₀, (hPerm_edges.mem_iff).mpr hs₀_mod, by simp [s₀]⟩
          · have hkm1 : k - 1 < d - 1 := by omega
            let s_k : Finset (Fin N) := {us[k - 1]'(by omega), us[k - 1 + 1]'(by omega)}
            have hs_mod : s_k ∈ modelEdges :=
              List.mem_map.mpr ⟨⟨k - 1, hkm1⟩, List.mem_finRange _, rfl⟩
            have hmem : us[k]'hk ∈ s_k := by
              have hk_eq : k - 1 + 1 = k := by omega
              dsimp only [s_k]
              simp [hk_eq]
            exact ⟨s_k, (hPerm_edges.mem_iff).mpr hs_mod, hmem⟩

      have hWalk0 : ∀ (m : ℕ) (hm : m < d),
          Relation.ReflTransGen R_lk (us[0]'hd_pos) (us[m]'hm) := by
        intro m
        induction m with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ m ih =>
          intro hm1
          have hm : m < d := Nat.lt_of_succ_lt hm1
          have hm_sub : m < d - 1 := by omega
          let s_m : Finset (Fin N) := {us[m]'hm, us[m + 1]'hm1}
          have hs_mod : s_m ∈ modelEdges :=
            List.mem_map.mpr ⟨⟨m, hm_sub⟩, List.mem_finRange _, rfl⟩
          have hs_lk : s_m ∈ lkEdges := (hPerm_edges.mem_iff).mpr hs_mod
          exact (ih hm).tail ⟨s_m, hs_lk, by simp [s_m], by simp [s_m]⟩

      have hConn : IsSimpleGraphConn lkVerts lkEdges := by
        refine ⟨⟨us[0]'hd_pos, (hLkVertsIff _).mpr (List.getElem_mem hd_pos)⟩, ?_⟩
        intro u₁ hu₁ u₂ hu₂
        rcases List.mem_iff_getElem.mp ((hLkVertsIff u₁).mp hu₁) with ⟨m₁, hm₁, rfl⟩
        rcases List.mem_iff_getElem.mp ((hLkVertsIff u₂).mp hu₂) with ⟨m₂, hm₂, rfl⟩
        exact (hSymmLk (hWalk0 m₁ hm₁)).trans (hWalk0 m₂ hm₂)

      have hLinDegAt : ∀ (k : ℕ) (hk : k < d),
          (lkEdges.filter (fun s => decide ((us[k]'hk) ∈ s))).length =
            if k = 0 ∨ k = d - 1 then 1 else 2 := by
        intro k hk
        rw [(hPerm_edges.filter _).length_eq]
        dsimp only [modelEdges]
        rw [List.filter_map, List.length_map]
        let F_list := (List.finRange (d - 1)).filter (fun i : Fin (d - 1) =>
          decide (us[k]'hk ∈ ({us[i.val]'(by omega), us[i.val + 1]'(by omega)} : Finset (Fin N))))
        change F_list.length = if k = 0 ∨ k = d - 1 then 1 else 2
        have hF_nd : F_list.Nodup := (List.nodup_finRange (d - 1)).filter _
        rw [← List.toFinset_card_of_nodup hF_nd]
        by_cases hk0 : k = 0
        · have hSetEq : F_list.toFinset = {⟨0, hd1_pos⟩} := by
            ext i
            simp only [F_list, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
            rw [hNodup_us.getElem_inj_iff, hNodup_us.getElem_inj_iff]
            constructor
            · rintro (h1 | h2) <;> refine Fin.ext ?_ <;> dsimp only <;> omega
            · rintro rfl; exact Or.inl hk0
          simp [hk0, hSetEq]
        · by_cases hkd : k = d - 1
          · have hSetEq : F_list.toFinset = {⟨d - 2, by omega⟩} := by
              ext i
              have hi_lt : i.val < d - 1 := i.isLt
              simp only [F_list, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
              rw [hNodup_us.getElem_inj_iff, hNodup_us.getElem_inj_iff]
              constructor
              · rintro (h1 | h2) <;> refine Fin.ext ?_ <;> dsimp only <;> omega
              · rintro rfl; right; dsimp only; omega
            simp [hkd, hSetEq]
          · have hk_lt_sub : k < d - 1 := by omega
            let i_cur : Fin (d - 1) := ⟨k, hk_lt_sub⟩
            let i_prev : Fin (d - 1) := ⟨k - 1, by omega⟩
            have hSetEq : F_list.toFinset = {i_cur, i_prev} := by
              ext i
              simp only [F_list, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
              rw [hNodup_us.getElem_inj_iff, hNodup_us.getElem_inj_iff]
              constructor
              · rintro (h1 | h2)
                · exact Or.inl (Fin.ext h1.symm)
                · refine Or.inr (Fin.ext ?_); dsimp only [i_prev]; omega
              · rintro (rfl | rfl)
                · exact Or.inl rfl
                · right; dsimp only [i_prev]; omega
            have hNeIdx : i_cur ≠ i_prev := by
              intro hEq
              have hval : k = k - 1 := congr_arg Fin.val hEq
              omega
            simp [hk0, hkd, hSetEq, Finset.card_pair hNeIdx]

      have hDeg1or2 : ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        rcases List.mem_iff_getElem.mp ((hLkVertsIff u).mp hu) with ⟨k, hk, rfl⟩
        rw [hLinDegAt k hk]
        split_ifs <;> simp

      have hDeg1Set :
          lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
            {us[0]'hd_pos, us[d - 1]'(by omega)} := by
        ext u
        simp only [Finset.mem_filter, hLkVertsIff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu_us, hdeg1⟩
          rcases List.mem_iff_getElem.mp hu_us with ⟨k, hk, rfl⟩
          rw [hLinDegAt k hk] at hdeg1
          by_cases hk_end : k = 0 ∨ k = d - 1
          · rcases hk_end with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp only [hk_end, ↓reduceIte] at hdeg1; omega
        · rintro (rfl | rfl)
          · exact ⟨List.getElem_mem hd_pos, by rw [hLinDegAt 0 hd_pos]; simp⟩
          · exact ⟨List.getElem_mem (by omega), by rw [hLinDegAt (d - 1) (by omega)]; simp⟩

      have hEndNe : us[0]'hd_pos ≠ us[d - 1]'(by omega) := by
        intro hEq
        rw [hNodup_us.getElem_inj_iff] at hEq
        have hd2' : 2 ≤ d := hd2
        omega

      have hDeg1Card :
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
        rw [hDeg1Set, Finset.card_pair hEndNe]

      have hHasBdry : ∃ e ∈ surf2BdryEdges N fTris, v ∈ e := by
        rw [hBdryAtV]
        exact ⟨us[0]'hd_pos, (hLkVertsIff _).mpr (List.getElem_mem hd_pos),
          by rw [hLinDegAt 0 hd_pos]; simp⟩

      exact ⟨hConn, fun _ => ⟨hDeg1Card, hDeg1or2⟩, fun hNoB => absurd hHasBdry hNoB⟩

  
  have hD6 : IsSimpleGraphConn (surf2Verts N fTris) fTris := by
    have hNonemptyV : (surf2Verts N fTris).Nonempty := by
      cases htris : tris with
      | nil => exact absurd htris hNe
      | cons t₀ rest =>
        have ht₀ : t₀ ∈ tris := by rw [htris]; exact List.mem_cons_self
        exact ⟨t₀.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, combTriFinset t₀, List.mem_map_of_mem ht₀, by simp [combTriFinset]⟩⟩
    have hWalkLift : ∀ u v : Fin N,
        Relation.ReflTransGen (fun a b => ∃ c ∈ fTris, a ∈ c ∧ b ∈ c) u v := by
      intro u v
      induction hSkelConn u v with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨t, ht, ha, hb⟩
        exact ih.tail ⟨combTriFinset t, List.mem_map_of_mem ht, ha, hb⟩
    exact ⟨hNonemptyV, fun u _ v _ => hWalkLift u v⟩

  let M := bdry.length
  have hM_pos : 0 < M := by omega

  have hBdryEnum : ∀ e : Finset (Fin N),
      e ∈ surf2BdryEdges N fTris ↔
        ∃ k : Fin M,
          e = ({bdry[k.val]'k.isLt,
                bdry[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) := by
    intro e
    rw [hBdryBridge]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp_cyc : p ∈ cycEdgeList bdry := (hPerm_bdry.mem_iff).mp hp
      rcases List.mem_map.mp hp_cyc with ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      let p : Fin N × Fin N := (bdry[k.val]'k.isLt, bdry[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      have hp_cyc : p ∈ cycEdgeList bdry :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      exact ⟨p, (hPerm_bdry.mem_iff).mpr hp_cyc, rfl⟩

  have hW4 : ∀ k : Fin bdry.length,
      ({bdry[k.val]'k.isLt,
        bdry[(k.val + 1) % bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin N)) ∈ surf2BdryEdges N fTris :=
    fun k => (hBdryEnum _).mpr ⟨k, rfl⟩

  have hD7 : (surf2BdryEdges N fTris).Nonempty :=
    ⟨_, hW4 ⟨0, hM_pos⟩⟩

  have hW3 : ∀ v : Fin N, v ∈ bdry ↔ ∃ e ∈ surf2BdryEdges N fTris, v ∈ e := by
    intro v
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      exact ⟨_, hW4 ⟨k, hk⟩, by simp⟩
    · rintro ⟨e, he, hv_e⟩
      rcases (hBdryEnum e).mp he with ⟨k, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_e
      rcases hv_e with rfl | rfl <;> exact List.getElem_mem _

  let R_B : Fin N → Fin N → Prop := fun a b => ∃ e ∈ surf2BdryEdges N fTris, a ∈ e ∧ b ∈ e
  have hSymmB : ∀ {x y : Fin N}, Relation.ReflTransGen R_B x y → Relation.ReflTransGen R_B y x :=
    hSymmRTG (fun _ _ ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩)

  have hPrefB : ∀ (r : ℕ) (hr : r < M),
      Relation.ReflTransGen R_B (bdry[0]'hM_pos) (bdry[r]'hr) := by
    intro r
    induction r with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ r ih =>
      intro hr1
      have hr : r < M := Nat.lt_of_succ_lt hr1
      have hmod : (r + 1) % M = r + 1 := Nat.mod_eq_of_lt hr1
      have he_mem := hW4 ⟨r, hr⟩
      dsimp only at he_mem
      have h2 : bdry[r + 1]'hr1 ∈
          ({bdry[r]'hr, bdry[(r + 1) % bdry.length]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) := by
        change bdry[r + 1]'hr1 ∈
          ({bdry[r]'hr, bdry[(r + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N))
        simp [hmod]
      exact (ih hr).tail ⟨_, he_mem, by simp, h2⟩

  have hD8 : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N fTris, u ∈ e) →
      ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N fTris, v ∈ e) →
        Relation.ReflTransGen R_B u v := by
    intro u hu v hv
    rcases List.mem_iff_getElem.mp ((hW3 u).mpr hu) with ⟨r₁, hr₁, rfl⟩
    rcases List.mem_iff_getElem.mp ((hW3 v).mpr hv) with ⟨r₂, hr₂, rfl⟩
    exact (hSymmB (hPrefB r₁ hr₁)).trans (hPrefB r₂ hr₂)

  have hDisk : IsCombDisk2 N fTris :=
    ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9⟩

  have hWalk : IsBdryCycleWalk2 N fTris bdry :=
    ⟨hM3, hNodup_bdry, hW3, hW4⟩

  have hCarrier : combCarrier N tris = surf2Carrier N fTris := by
    ext w
    dsimp only [combCarrier, surf2Carrier, fTris]
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨t, ht, hw⟩
      exact ⟨combTriFinset t, ⟨t, ht, rfl⟩, hw⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hw⟩
      exact ⟨t, ht, hw⟩

  exact ⟨hDisk, hWalk, hCarrier⟩

