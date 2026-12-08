import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part37

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem r1_reduced_bijection_and_diff (M M' : CheckerboardLink) (v : R1Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hProps : DiagramCircleAndStateProps)
    (hPort : R1PortPairingSpec M M' v)
    (hCirc : R1CircleAndGenSpec M M' v)
    (hRemChar : R1RemGensChar M M' v)
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z))) :
    let CM := linkComplexOf M
    let C₀ := linkComplexOf M'
    let piv₁ := r1Pivot M M' v
    let C₁ := gaussRedComplex C₀ piv₁
    let C₂ := gaussRedComplex C₁ idlePivot
    let bijGen := r1BijGen M v
    let invGen := r1InvGen M
    (∀ g : LinkLeeGen, CM.gens.contains g = true →
      C₂.gens.contains (bijGen g) = true ∧
      invGen (bijGen g) = g ∧
      C₂.homGr (bijGen g) = CM.homGr g ∧
      C₂.qGr (bijGen g) = CM.qGr g) ∧
    (∀ g' : LinkLeeGen, C₂.gens.contains g' = true →
      CM.gens.contains (invGen g') = true ∧
      bijGen (invGen g') = g') ∧
    (∀ g g' : LinkLeeGen,
      CM.gens.contains g = true → CM.gens.contains g' = true →
      C₂.diff (deltaLeeGen (bijGen g)) (bijGen g') = CM.diff (deltaLeeGen g) g') :=
by
  intro CM C₀ piv₁ C₁ C₂ bijGen invGen
  let n := M.crossings.length
  let pEnt := entryPortOfArc M.crossings (2 * n)
  let pExit := sigmaArcFlat M.crossings pEnt
  let lp := r1LoopPort v n
  let lp2 := r1LoopPort2 v n
  let epExit := r1ExtExitPort v n
  let epEnt := r1ExtEntPort v n
  let surv := r1SurvBit v

  
  rcases hPort with ⟨hLenM', _, hFreeEq, hPosEq, hNegEq, hpEnt_raw, hpExit_raw, _, _, _,
    hlp_lt, hlp_lo, hlp_hi, hlp2_lo, hlp2_hi, hepExit_lo, hepExit_hi, hepEnt_lo, hepEnt_hi,
    _, hExh4, _, _, _, _, _, _, _, _, hSuf⟩
  have hpEnt : pEnt < 4 * n := hpEnt_raw
  have hpExit : pExit < 4 * n := hpExit_raw
  have hn' : 1 ≤ M'.crossings.length := by omega
  have hWF' : IsWellFormedDiagram M'.crossings := by
    rcases hM'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf
  have hSameProps' := (hProps.1 M'.crossings hWF').2
  have same_refl' : ∀ (w : List Bool) {p : ℕ}, p < 4 * (n + 1) →
      sameCircleFlat M'.crossings w p p = true := by
    intro w p hp
    exact (hSameProps' w p (by omega)).1
  have same_symm' : ∀ (w : List Bool) {p q : ℕ}, p < 4 * (n + 1) → q < 4 * (n + 1) →
      sameCircleFlat M'.crossings w p q = sameCircleFlat M'.crossings w q p := by
    intro w p q hp hq
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      exact ((hSameProps' w p (by omega)).2.2.2.1 q h).2
    · intro h
      exact ((hSameProps' w q (by omega)).2.2.2.1 p h).2
  have same_trans' : ∀ (w : List Bool) {p q r : ℕ}, p < 4 * (n + 1) →
      sameCircleFlat M'.crossings w p q = true →
      sameCircleFlat M'.crossings w q r = true →
      sameCircleFlat M'.crossings w p r = true := by
    intro w p q r hp h1 h2
    exact (hSameProps' w p (by omega)).2.2.2.2.1 q r h1 h2

  have hNodupM : CM.gens.Nodup := (hLeeValid M hM).1.1
  have hNodup0 : C₀.gens.Nodup := (hLeeValid M' hM').1.1
  have hLinC₀ : IsLinearGenMap C₀.diff := (hLeeValid M' hM').1.2.1
  have hMemM : ∀ g : LinkLeeGen, CM.gens.contains g = true ↔
      isValidLeeGen M.crossings (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree :=
    (hProps.2.2 M hM hn).2.1
  have hMem0 : ∀ g : LinkLeeGen, C₀.gens.contains g = true ↔
      isValidLeeGen M'.crossings (g.1, g.2.1) = true ∧ g.2.2.length = M'.numFree :=
    (hProps.2.2 M' hM' hn').2.1
  have validLee_lens : ∀ (D : PlanarDiagram) (g₀ : LeeGen),
      isValidLeeGen D g₀ = true → g₀.1.length = D.length ∧ g₀.2.length = 4 * D.length := by
    intro D g₀ hval
    simp only [isValidLeeGen, Bool.and_eq_true, beq_iff_eq] at hval
    exact ⟨hval.1.1, hval.1.2⟩

  have hRemIdle : remGens C₁ idlePivot = remGens C₀ piv₁ := by
    unfold remGens isPivotD idlePivot
    apply List.filter_eq_self.mpr
    intro g _
    simp
  have hC₂_gens : C₂.gens = remGens C₀ piv₁ := hRemIdle

  
  have list_ext_getD : ∀ {α : Type} (d : α) {l₁ l₂ : List α},
      l₁.length = l₂.length →
      (∀ i < l₁.length, l₁.getD i d = l₂.getD i d) →
      l₁ = l₂ := by
    intro α d l₁ l₂ hlen hget
    apply List.ext_getElem hlen
    intro i h₁ h₂
    have h := hget i h₁
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at h
    simpa using h

  have getD_take_lt : ∀ {α : Type} (l : List α) (d : α) {i j : ℕ},
      j < i → (l.take i).getD j d = l.getD j d := by
    intro α l d i j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [hj]

  have getD_set_eq : ∀ {α : Type} (l : List α) (d a : α) {i : ℕ},
      i < l.length → (l.set i a).getD i d = a := by
    intro α l d a i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    simp [hi]

  have getD_setCircleLabelFlat : ∀ (k : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) {p : ℕ},
      p < 4 * k →
      (setCircleLabelFlat k C b f).getD p false =
        if C.contains p then b else f.getD p false := by
    intro k C b f p hp
    unfold setCircleLabelFlat
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    rfl

  have list_len_succ_decomp : ∀ {l : List Bool},
      l.length = n + 1 →
      (l.take n).length = n ∧ l.drop n = [l.getD n false] ∧ l = l.take n ++ [l.getD n false] := by
    intro l hl
    have htake : (l.take n).length = n := by
      rw [List.length_take, hl]
      omega
    have hdrop_len : (l.drop n).length = 1 := by
      rw [List.length_drop, hl]
      omega
    rcases hd : l.drop n with _ | ⟨x, _ | ⟨_, _⟩⟩
    · simp [hd] at hdrop_len
    · have hl_eq : l = l.take n ++ [x] := by
        have htd := List.take_append_drop n l
        rw [hd] at htd
        exact htd.symm
      have hx : l.getD n false = x := by
        conv_lhs => rw [hl_eq]
        rw [List.getD_append_right (l.take n) [x] false n (by omega), htake, Nat.sub_self]
        rfl
      subst hx
      exact ⟨htake, rfl, hl_eq⟩
    · simp [hd] at hdrop_len

  
  have hBijFwd : ∀ g : LinkLeeGen, CM.gens.contains g = true →
      C₂.gens.contains (bijGen g) = true ∧
      invGen (bijGen g) = g ∧
      C₂.homGr (bijGen g) = CM.homGr g ∧
      C₂.qGr (bijGen g) = CM.qGr g := by
    intro g hg
    obtain ⟨hValM, hff⟩ := (hMemM g).mp hg
    obtain ⟨hg1_raw, hg2_raw⟩ := validLee_lens M.crossings (g.1, g.2.1) hValM
    have hg1 : g.1.length = n := hg1_raw
    have hg2 : g.2.1.length = 4 * n := hg2_raw
    let b := g.2.1.getD pExit false
    let fp' := g.2.1 ++ r1Suf v b
    obtain ⟨hfp'_len, hfp'_lp, hfp'_lp2, hfp'_epExit, hfp'_epEnt⟩ := hSuf g.2.1 b hg2
    have hfp'_take : fp'.take (4 * n) = g.2.1 := List.take_left' hg2
    have hfp'_pExit : fp'.getD pExit false = b := by
      dsimp only [fp']
      rw [List.getD_append g.2.1 (r1Suf v b) false pExit (by omega)]
    obtain ⟨_, _, _, _, hReps, _, _, _, _, hValLp, _⟩ := hCirc g.1 hg1
    have hValM' : isValidLeeGen M'.crossings ((bijGen g).1, (bijGen g).2.1) = true := by
      change isValidLeeGen M'.crossings (g.1 ++ [surv], fp') = true
      rw [hValLp fp']
      refine ⟨?_, hfp'_len, ?_, ?_, ?_⟩
      · rw [hfp'_take]; exact hValM
      · rw [hfp'_lp, hfp'_lp2]
      · rw [hfp'_epExit, hfp'_pExit]
      · rw [hfp'_epEnt, hfp'_pExit]
    have hBij_C₀ : C₀.gens.contains (bijGen g) = true := by
      apply (hMem0 (bijGen g)).mpr
      refine ⟨hValM', ?_⟩
      change g.2.2.length = M'.numFree
      omega
    have hBij_rem : (remGens C₀ piv₁).contains (bijGen g) = true := by
      apply (hRemChar (bijGen g)).mpr
      refine ⟨hBij_C₀, ?_, ?_⟩
      · change (g.1 ++ [surv]).drop n = [surv]
        exact List.drop_left' hg1
      · exact hfp'_lp
    have hBij_C₂ : C₂.gens.contains (bijGen g) = true := by
      rw [hC₂_gens]
      exact hBij_rem
    have hLeftInv : invGen (bijGen g) = g := by
      rcases g with ⟨v₀, fp₀, ff₀⟩
      dsimp only [ hg1, hg2 ] at *
      change ((v₀ ++ [surv]).take n, (fp₀ ++ r1Suf v (fp₀.getD pExit false)).take (4 * n), ff₀) =
        (v₀, fp₀, ff₀)
      rw [List.take_left' hg1, List.take_left' hg2]
    have hHomEq : C₂.homGr (bijGen g) = CM.homGr g := by
      change linkLeeHomGrading M' (g.1 ++ [surv]) = linkLeeHomGrading M g.1
      unfold linkLeeHomGrading leeHomGrading
      rw [List.filter_append, List.length_append, hNegEq]
      cases hpos : r1IsPos v <;> simp [surv, r1SurvBit, hpos]
    have hQEq : C₂.qGr (bijGen g) = CM.qGr g := by
      change linkLeeQuantumGrading M' (bijGen g) = linkLeeQuantumGrading M g
      unfold linkLeeQuantumGrading linkLeePGrading
      have hHomEq' : linkLeeHomGrading M' (bijGen g).1 = linkLeeHomGrading M g.1 := hHomEq
      have hPGr : leePGrading M'.crossings ((bijGen g).1, (bijGen g).2.1) =
          leePGrading M.crossings (g.1, g.2.1) + (if surv then (1 : ℤ) else -1) := by
        change leePGrading M'.crossings (g.1 ++ [surv], fp') = _
        unfold leePGrading
        dsimp only
        rw [hReps, List.map_append, List.sum_append]
        have hmap_eq :
            (circleRepsFlat M.crossings g.1).map (fun p => if fp'.getD p false then (1 : ℤ) else -1) =
              (circleRepsFlat M.crossings g.1).map
                (fun p => if g.2.1.getD p false then (1 : ℤ) else -1) := by
          apply List.map_congr_left
          intro p hp_mem
          unfold circleRepsFlat at hp_mem
          have hp_lt : p < 4 * n := List.mem_range.mp (List.mem_filter.mp hp_mem).1
          have hget : fp'.getD p false = g.2.1.getD p false :=
            List.getD_append g.2.1 (r1Suf v b) false p (by omega)
          rw [hget]
        rw [hmap_eq]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hfp'_lp]
      have hff_eq : (bijGen g).2.2 = g.2.2 := rfl
      rw [hPGr, hff_eq, hHomEq', hPosEq, hNegEq]
      cases hpos : r1IsPos v <;> simp [surv, r1SurvBit, hpos] <;> omega
    exact ⟨hBij_C₂, hLeftInv, hHomEq, hQEq⟩

  have hBijBwd : ∀ g' : LinkLeeGen, C₂.gens.contains g' = true →
      CM.gens.contains (invGen g') = true ∧
      bijGen (invGen g') = g' := by
    intro g' hg'
    rw [hC₂_gens] at hg'
    obtain ⟨hg'_C₀, hdrop, hlp_g'⟩ := (hRemChar g').mp hg'
    obtain ⟨hVal_g', hff'⟩ := (hMem0 g').mp hg'_C₀
    obtain ⟨hg'1_raw, hg'2_raw⟩ := validLee_lens M'.crossings (g'.1, g'.2.1) hVal_g'
    dsimp only at hg'1_raw hg'2_raw
    have hg'1 : g'.1.length = n + 1 := by omega
    have hg'2 : g'.2.1.length = 4 * (n + 1) := by omega
    let v₀ := g'.1.take n
    have hv₀ : v₀.length = n := by
      dsimp only [v₀]
      rw [List.length_take, hg'1]
      omega
    have hg'1_eq : g'.1 = v₀ ++ [surv] := by
      have htd := (List.take_append_drop n g'.1).symm
      rw [hdrop] at htd
      exact htd
    obtain ⟨_, _, _, _, _, _, _, _, _, hValLp, _⟩ := hCirc v₀ hv₀
    have hVal_g'_lp : isValidLeeGen M'.crossings (v₀ ++ [surv], g'.2.1) = true := by
      rw [← hg'1_eq]
      exact hVal_g'
    obtain ⟨hVal_base, _, hlp_eq_lp2, hepExit_eq, hepEnt_eq⟩ := (hValLp g'.2.1).mp hVal_g'_lp
    have hInv_CM : CM.gens.contains (invGen g') = true := by
      apply (hMemM (invGen g')).mpr
      refine ⟨hVal_base, ?_⟩
      change g'.2.2.length = M.numFree
      omega
    have hRightInv : bijGen (invGen g') = g' := by
      rcases g' with ⟨v_g', fp_g', ff_g'⟩
      dsimp only at hg'1 hg'2 hg'1_eq hlp_g' hlp_eq_lp2 hepExit_eq hepEnt_eq v₀
      let fp₀ := fp_g'.take (4 * n)
      have hfp₀ : fp₀.length = 4 * n := by
        dsimp only [fp₀]
        rw [List.length_take, hg'2]
        omega
      let b₀ := fp₀.getD pExit false
      have hb₀ : b₀ = fp_g'.getD pExit false := getD_take_lt fp_g' false hpExit
      obtain ⟨hsuf_len, hsuf_lp, hsuf_lp2, hsuf_epExit, hsuf_epEnt⟩ := hSuf fp₀ b₀ hfp₀
      have hfp_eq : fp₀ ++ r1Suf v b₀ = fp_g' := by
        apply list_ext_getD false (by omega)
        intro p hp
        rw [hsuf_len] at hp
        by_cases hp_lt : p < 4 * n
        · rw [List.getD_append fp₀ (r1Suf v b₀) false p (by omega)]
          exact getD_take_lt fp_g' false hp_lt
        · rcases hExh4 p (by omega) hp with rfl | rfl | rfl | rfl
          · rw [hsuf_lp, hlp_g']
          · rw [hsuf_lp2, ← hlp_eq_lp2, hlp_g']
          · rw [hsuf_epExit, hb₀, hepExit_eq]
          · rw [hsuf_epEnt, hb₀, hepEnt_eq]
      change (v₀ ++ [surv], fp₀ ++ r1Suf v b₀, ff_g') = (v_g', fp_g', ff_g')
      rw [← hg'1_eq, hfp_eq]
    exact ⟨hInv_CM, hRightInv⟩

  
  have C₀_diff_zero : C₀.diff 0 = 0 := by
    have h := hLinC₀ 0 0 0 0
    simpa using h

  have C₀_diff_sub : ∀ u w : LinkLeeGen → ℚ, C₀.diff (u - w) = C₀.diff u - C₀.diff w := by
    intro u w
    have hsub : u - w = (1 : ℚ) • u + (-1 : ℚ) • w := by
      funext g
      simp [sub_eq_add_neg]
    rw [hsub, hLinC₀ u w 1 (-1)]
    funext g
    simp [sub_eq_add_neg]

  have inGenList_zero : ∀ gens : List LinkLeeGen, inGenList gens 0 = 0 := by
    intro gens
    funext g
    simp [inGenList]

  have inGenList_delta : ∀ (gens : List LinkLeeGen) (a : LinkLeeGen),
      gens.contains a = true → inGenList gens (deltaLeeGen a) = deltaLeeGen a := by
    intro gens a ha
    funext g
    unfold inGenList deltaLeeGen
    by_cases hga : g = a
    · subst hga; rw [ha]; simp
    · simp [hga]

  have inGenList_idem : ∀ (gens : List LinkLeeGen) (x : LinkLeeGen → ℚ),
      inGenList gens (inGenList gens x) = inGenList gens x := by
    intro gens x
    funext g
    unfold inGenList
    split_ifs <;> rfl

  have gaussH_zero : gaussH C₀ piv₁ 0 = 0 := by
    funext g
    simp [gaussH, inGenList_zero]

  have C₁_diff_zero : C₁.diff 0 = 0 := by
    change gaussG C₀ piv₁ (C₀.diff (gaussF C₀ piv₁ 0)) = 0
    have hf0 : gaussF C₀ piv₁ 0 = 0 := by
      unfold gaussF
      dsimp only
      rw [inGenList_zero, C₀_diff_zero, gaussH_zero, sub_zero]
    rw [hf0, C₀_diff_zero]
    unfold gaussG
    dsimp only
    rw [inGenList_zero, gaussH_zero, C₀_diff_zero, sub_zero, inGenList_zero]

  have gaussH_idle : ∀ x : LinkLeeGen → ℚ, gaussH C₁ idlePivot x = 0 := by
    intro x
    funext g
    simp [gaussH, idlePivot]

  have C₂_diff_expand : ∀ a a' : LinkLeeGen,
      (remGens C₀ piv₁).contains a = true →
      (remGens C₀ piv₁).contains a' = true →
      let b₀ := gaussH C₀ piv₁ (C₀.diff (deltaLeeGen a))
      let b₁ := gaussH C₀ piv₁ (inGenList C₀.gens (C₀.diff (deltaLeeGen a) - C₀.diff b₀))
      C₂.diff (deltaLeeGen a) a' =
        C₀.diff (deltaLeeGen a) a' - C₀.diff b₀ a' - C₀.diff b₁ a' := by
    intro a a' ha ha' b₀ b₁
    have ha_idle : (remGens C₁ idlePivot).contains a = true := by
      rw [hRemIdle]; exact ha
    have ha'_idle : (remGens C₁ idlePivot).contains a' = true := by
      rw [hRemIdle]; exact ha'
    have ha'_C₁ : C₁.gens.contains a' = true := ha'
    have ha'_C₀ : C₀.gens.contains a' = true := ((hRemChar a').mp ha').1
    have hf_idle : gaussF C₁ idlePivot (deltaLeeGen a) = deltaLeeGen a := by
      unfold gaussF
      dsimp only
      rw [inGenList_delta (remGens C₁ idlePivot) a ha_idle, gaussH_idle, sub_zero]
    have hC₂_eq_C₁ : C₂.diff (deltaLeeGen a) a' = C₁.diff (deltaLeeGen a) a' := by
      change gaussG C₁ idlePivot (C₁.diff (gaussF C₁ idlePivot (deltaLeeGen a))) a' = _
      rw [hf_idle]
      unfold gaussG
      rw [gaussH_idle, C₁_diff_zero, sub_zero]
      unfold inGenList
      rw [ha'_idle, ha'_C₁]
      simp
    rw [hC₂_eq_C₁]
    change gaussG C₀ piv₁ (C₀.diff (gaussF C₀ piv₁ (deltaLeeGen a))) a' = _
    have hf_piv₁ : gaussF C₀ piv₁ (deltaLeeGen a) = deltaLeeGen a - b₀ := by
      unfold gaussF
      dsimp only
      rw [inGenList_delta (remGens C₀ piv₁) a ha]
    rw [hf_piv₁, C₀_diff_sub]
    unfold gaussG
    change (if (remGens C₀ piv₁).contains a' then
      (if C₀.gens.contains a' then (C₀.diff (deltaLeeGen a) - C₀.diff b₀) a' else 0) - C₀.diff b₁ a'
      else 0) = _
    rw [ha', ha'_C₀]
    simp only [↓reduceIte, Pi.sub_apply]

  have nodup_sum_delta : ∀ {l : List LinkLeeGen} {x : LinkLeeGen},
      l.Nodup → x ∈ l → ∀ F : LinkLeeGen → ℚ,
      (l.map (fun h => deltaLeeGen x h * F h)).sum = F x := by
    intro l x hnd hx F
    induction l with
    | nil => cases hx
    | cons hd tl ih =>
      obtain ⟨hhd_not_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hx_tl
      · have htail : (tl.map (fun h => deltaLeeGen x h * F h)).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hy
          have hne : u ≠ x := fun heq => hhd_not_mem (heq ▸ hu_mem)
          simp [deltaLeeGen, hne]
        rw [List.map_cons, List.sum_cons, htail, add_zero]
        simp [deltaLeeGen]
      · have hne : hd ≠ x := fun heq => hhd_not_mem (heq ▸ hx_tl)
        rw [List.map_cons, List.sum_cons, ih hnd_tl hx_tl]
        simp [deltaLeeGen, hne]

  have linkLeeDiff_delta : ∀ (L : CheckerboardLink) {x y : LinkLeeGen},
      (allValidLinkLeeGens L).Nodup →
      (allValidLinkLeeGens L).contains x = true →
      (allValidLinkLeeGens L).contains y = true →
      linkLeeDiff L (deltaLeeGen x) y = (linkLeeDiffCoeffInt L x y : ℚ) := by
    intro L x y hnd hx hy
    unfold linkLeeDiff
    simp only [hy, ↓reduceIte]
    exact nodup_sum_delta hnd (List.contains_iff_mem.mp hx)
      (fun h => (linkLeeDiffCoeffInt L h y : ℚ))

  
  have loop_not_in_base_circle : ∀ (w₀ : List Bool), w₀.length = n → ∀ {q₀ : ℕ}, q₀ < 4 * n →
      (circleOfFlat M'.crossings (w₀ ++ [surv]) q₀).contains lp = false ∧
      (circleOfFlat M'.crossings (w₀ ++ [surv]) q₀).contains lp2 = false := by
    intro w₀ hw₀ q₀ hq₀
    let w' := w₀ ++ [surv]
    obtain ⟨hIso, _⟩ := hCirc w₀ hw₀
    have hlp_lp2 : sameCircleFlat M'.crossings w' lp lp2 = true := (hIso lp2).mpr (Or.inr rfl)
    have hlp_q₀_false : sameCircleFlat M'.crossings w' lp q₀ = false := by
      cases h : sameCircleFlat M'.crossings w' lp q₀
      · rfl
      · rcases (hIso q₀).mp h with rfl | rfl <;> omega
    have hq₀_lp : sameCircleFlat M'.crossings w' q₀ lp = false := by
      rw [same_symm' w' (by omega) hlp_hi]
      exact hlp_q₀_false
    have hq₀_lp2 : sameCircleFlat M'.crossings w' q₀ lp2 = false := by
      cases h : sameCircleFlat M'.crossings w' q₀ lp2
      · rfl
      · have hsym : sameCircleFlat M'.crossings w' lp2 q₀ = true := by
          rw [same_symm' w' hlp2_hi (by omega)]
          exact h
        have htr := same_trans' w' hlp_hi hlp_lp2 hsym
        rw [hlp_q₀_false] at htr
        cases htr
    exact ⟨hq₀_lp, hq₀_lp2⟩

  have ne_lp_ite_zero : ∀ {d : LeeGen} {v' f_cand : List Bool} (sgn : ℤ),
      d.2.getD lp false ≠ f_cand.getD lp false →
      (if d == (v', f_cand) then sgn else 0) = 0 := by
    intro d v' f_cand sgn hne
    have hd_ne : d ≠ (v', f_cand) := by
      intro heq
      apply hne
      rw [heq]
    simp [beq_false_of_ne hd_ne]

  have base_edge_preserves_lp : ∀ (h d : LeeGen) (v₀ : List Bool) {r : ℕ},
      v₀.length = n → r < n → h.1 = v₀ ++ [surv] →
      d.2.getD lp false ≠ h.2.getD lp false →
      leeEdgeCoeffInt M'.crossings h d r = 0 := by
    intro h d v₀ r hv₀ hr hh1 hlp_ne
    unfold leeEdgeCoeffInt
    rw [hLenM']
    dsimp only
    cases hbit : h.1.getD r false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hv'_eq : h.1.set r true = (v₀.set r true) ++ [surv] := by
        rw [hh1, List.set_append_left r true (by omega)]
      have hw₀_len : (v₀.set r true).length = n := by rw [List.length_set, hv₀]
      have hc1_lp : (circleOfFlat M'.crossings (h.1.set r true) (4 * r)).contains lp = false := by
        rw [hv'_eq]
        exact (loop_not_in_base_circle (v₀.set r true) hw₀_len (by omega)).1
      have hc2_lp : (circleOfFlat M'.crossings (h.1.set r true) (4 * r + 1)).contains lp = false := by
        rw [hv'_eq]
        exact (loop_not_in_base_circle (v₀.set r true) hw₀_len (by omega)).1
      cases hsc : sameCircleFlat M'.crossings h.1 (4 * r) (4 * r + 2)
      · simp only [Bool.not_false, ↓reduceIte]
        apply ne_lp_ite_zero
        rw [getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc1_lp]
        simpa using hlp_ne
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hb0 : h.2.getD (4 * r) false
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : (if d == (h.1.set r true,
              setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r)) false
                (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r + 1)) false h.2))
              then koszulSignInt h.1 r else 0) = 0 := by
            apply ne_lp_ite_zero
            rw [getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc1_lp,
                getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc2_lp]
            simpa using hlp_ne
          have h2 : (if d == (h.1.set r true,
              setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r)) true
                (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r + 1)) true h.2))
              then koszulSignInt h.1 r else 0) = 0 := by
            apply ne_lp_ite_zero
            rw [getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc1_lp,
                getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc2_lp]
            simpa using hlp_ne
          rw [h1, h2, add_zero]
        · simp only [↓reduceIte]
          have h1 : (if d == (h.1.set r true,
              setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r)) true
                (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r + 1)) false h.2))
              then koszulSignInt h.1 r else 0) = 0 := by
            apply ne_lp_ite_zero
            rw [getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc1_lp,
                getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc2_lp]
            simpa using hlp_ne
          have h2 : (if d == (h.1.set r true,
              setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r)) false
                (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (h.1.set r true) (4 * r + 1)) true h.2))
              then koszulSignInt h.1 r else 0) = 0 := by
            apply ne_lp_ite_zero
            rw [getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc1_lp,
                getD_setCircleLabelFlat (n + 1) _ _ _ hlp_hi, hc2_lp]
            simpa using hlp_ne
          rw [h1, h2, add_zero]
    · simp only [↓reduceIte]

  have ne_v1_edge_zero : ∀ (h d : LeeGen) {r : ℕ},
      d.1 ≠ h.1.set r true →
      leeEdgeCoeffInt M'.crossings h d r = 0 := by
    intro h d r hne
    have hpair_ne : ∀ f_cand : List Bool, (d == (h.1.set r true, f_cand)) = false := by
      intro f_cand
      apply beq_false_of_ne
      intro heq
      apply hne
      exact congrArg Prod.fst heq
    unfold leeEdgeCoeffInt
    dsimp only
    simp only [hpair_ne, Bool.false_eq_true, ↓reduceIte, add_zero]
    split_ifs <;> rfl

  have hC₂_eq_C₀ : ∀ a a' : LinkLeeGen,
      (remGens C₀ piv₁).contains a = true →
      (remGens C₀ piv₁).contains a' = true →
      C₂.diff (deltaLeeGen a) a' = C₀.diff (deltaLeeGen a) a' := by
    intro a a' ha ha'
    rw [C₂_diff_expand a a' ha ha']
    set b₀ := gaussH C₀ piv₁ (C₀.diff (deltaLeeGen a))
    set b₁ := gaussH C₀ piv₁ (inGenList C₀.gens (C₀.diff (deltaLeeGen a) - C₀.diff b₀))
    cases hpos : r1IsPos v
    · 
      have hsurv_true : surv = true := by simp [surv, r1SurvBit, hpos]
      have hsurv_raw : r1SurvBit v = true := hsurv_true
      obtain ⟨ha_C₀, ha_drop, ha_lp⟩ := (hRemChar a).mp ha
      rw [hsurv_raw] at ha_drop ha_lp
      obtain ⟨hVal_a, _⟩ := (hMem0 a).mp ha_C₀
      obtain ⟨ha1_raw, _⟩ := validLee_lens M'.crossings (a.1, a.2.1) hVal_a
      dsimp only at ha1_raw
      have ha1_len : a.1.length = n + 1 := by omega
      obtain ⟨ha_take_len, ha_drop_eq, _⟩ := list_len_succ_decomp ha1_len
      have ha_n : a.1.getD n false = true := by
        rw [ha_drop] at ha_drop_eq
        injection ha_drop_eq with h
        exact h.symm
      have ha1_eq : a.1 = a.1.take n ++ [surv] := by
        have htd := (List.take_append_drop n a.1).symm
        rw [ha_drop, ← hsurv_true] at htd
        exact htd
      have mate_lp_false : ∀ b : LinkLeeGen, piv₁.isB b = true →
          (piv₁.mate b).2.1.getD lp false = false := by
        intro b hb_isB
        have hb_props : b.1.length = n + 1 ∧ b.1.getD n false = false := by
          change ((b.1.length == n + 1) && (!b.1.getD n false) &&
            (if r1IsPos v then b.2.1.getD lp false else true)) = true at hb_isB
          simp only [hpos, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_eq_true,
            beq_iff_eq, Bool.not_eq_true'] at hb_isB
          exact hb_isB
        obtain ⟨hb_take_len, _, hb1_decomp⟩ := list_len_succ_decomp hb_props.1
        rw [hb_props.2] at hb1_decomp
        have hv'_b : b.1.set n true = b.1.take n ++ [surv] := by
          conv_lhs => rw [hb1_decomp]
          rw [List.set_append_right n true (by omega), hb_take_len, Nat.sub_self, hsurv_true]
          rfl
        cases v with
        | posLeft => cases hpos
        | posRight => cases hpos
        | negLeft =>
          have hlp_eq : lp = 4 * n := rfl
          rw [hlp_eq]
          change (setCircleLabelFlat (n + 1)
              (circleOfFlat M'.crossings (b.1.set n true) (4 * n)) false
              (setCircleLabelFlat (n + 1)
                (circleOfFlat M'.crossings (b.1.set n true) (4 * n + 1))
                (b.2.1.getD (4 * n) false) b.2.1)).getD (4 * n) false = false
          rw [getD_setCircleLabelFlat (n + 1) _ _ _ (by omega)]
          have hc1 : (circleOfFlat M'.crossings (b.1.set n true) (4 * n)).contains (4 * n) = true :=
            same_refl' (b.1.set n true) (by omega)
          rw [hc1]
          rfl
        | negRight =>
          have hlp_eq : lp = 4 * n + 1 := rfl
          rw [hlp_eq]
          change (setCircleLabelFlat (n + 1)
              (circleOfFlat M'.crossings (b.1.set n true) (4 * n))
              (b.2.1.getD (4 * n) false)
              (setCircleLabelFlat (n + 1)
                (circleOfFlat M'.crossings (b.1.set n true) (4 * n + 1)) false b.2.1)).getD
              (4 * n + 1) false = false
          obtain ⟨hIso, _⟩ := hCirc (b.1.take n) hb_take_len
          have hc1_false :
              (circleOfFlat M'.crossings (b.1.set n true) (4 * n)).contains (4 * n + 1) = false := by
            change sameCircleFlat M'.crossings (b.1.set n true) (4 * n) (4 * n + 1) = false
            rw [same_symm' (b.1.set n true) (by omega) (by omega), hv'_b]
            cases h : sameCircleFlat M'.crossings (b.1.take n ++ [surv]) (4 * n + 1) (4 * n)
            · rfl
            · have hor := (hIso (4 * n)).mp h
              dsimp only [r1LoopPort, r1LoopPort2] at hor
              omega
          have hc2_true :
              (circleOfFlat M'.crossings (b.1.set n true) (4 * n + 1)).contains (4 * n + 1) = true :=
            same_refl' (b.1.set n true) (by omega)
          rw [getD_setCircleLabelFlat (n + 1) _ _ _ (by omega), hc1_false]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [getD_setCircleLabelFlat (n + 1) _ _ _ (by omega), hc2_true]
          rfl
      have hb₀_zero : b₀ = 0 := by
        funext b
        dsimp only [b₀, gaussH]
        split_ifs with hb_cond
        · obtain ⟨_, hb_isB⟩ := Bool.and_eq_true_iff.mp hb_cond
          unfold inGenList
          split_ifs with hmate_C₀
          · have hdiff_eq : C₀.diff (deltaLeeGen a) (piv₁.mate b) =
                (linkLeeDiffCoeffInt M' a (piv₁.mate b) : ℚ) :=
              linkLeeDiff_delta M' hNodup0 ha_C₀ hmate_C₀
            rw [hdiff_eq]
            have hcoeff_zero : linkLeeDiffCoeffInt M' a (piv₁.mate b) = 0 := by
              unfold linkLeeDiffCoeffInt
              split_ifs with hff_eq
              · unfold leeDiffCoeffInt
                rw [hVal_a]
                simp only [↓reduceIte]
                rw [hLenM', List.range_succ, List.map_append, List.sum_append]
                have hbase_zero : ((List.range n).map (fun r =>
                    leeEdgeCoeffInt M'.crossings (a.1, a.2.1)
                      ((piv₁.mate b).1, (piv₁.mate b).2.1) r)).sum = 0 := by
                  apply List.sum_eq_zero
                  intro y hy
                  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hy
                  have hr : r < n := List.mem_range.mp hr_mem
                  apply base_edge_preserves_lp (a.1, a.2.1) ((piv₁.mate b).1, (piv₁.mate b).2.1)
                    (a.1.take n) ha_take_len hr ha1_eq
                  dsimp only
                  rw [mate_lp_false b hb_isB, ha_lp]
                  decide
                have hn_zero : leeEdgeCoeffInt M'.crossings (a.1, a.2.1)
                    ((piv₁.mate b).1, (piv₁.mate b).2.1) n = 0 := by
                  unfold leeEdgeCoeffInt
                  dsimp only
                  rw [ha_n]
                  rfl
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hbase_zero, hn_zero, add_zero]
              · rfl
            simp [hcoeff_zero]
          · simp
        · rfl
      have hb₁_zero : b₁ = 0 := by
        dsimp only [b₁]
        rw [hb₀_zero, C₀_diff_zero, sub_zero]
        have hidem : gaussH C₀ piv₁ (inGenList C₀.gens (C₀.diff (deltaLeeGen a))) = b₀ := by
          dsimp only [b₀]
          unfold gaussH
          rw [inGenList_idem]
        rw [hidem, hb₀_zero]
      rw [hb₀_zero, hb₁_zero, C₀_diff_zero]
      simp
    · 
      have hsurv_false : surv = false := by simp [surv, r1SurvBit, hpos]
      have hsurv_raw : r1SurvBit v = false := hsurv_false
      obtain ⟨ha'_C₀, ha'_drop, ha'_lp⟩ := (hRemChar a').mp ha'
      rw [hsurv_raw] at ha'_drop ha'_lp
      obtain ⟨hVal_a', _⟩ := (hMem0 a').mp ha'_C₀
      obtain ⟨ha'1_raw, _⟩ := validLee_lens M'.crossings (a'.1, a'.2.1) hVal_a'
      dsimp only at ha'1_raw
      have ha'1_len : a'.1.length = n + 1 := by omega
      obtain ⟨_, ha'_drop_eq, _⟩ := list_len_succ_decomp ha'1_len
      have ha'_n : a'.1.getD n false = false := by
        rw [ha'_drop] at ha'_drop_eq
        injection ha'_drop_eq with h
        exact h.symm
      have hkill_H : ∀ x : LinkLeeGen → ℚ, C₀.diff (gaussH C₀ piv₁ x) a' = 0 := by
        intro x
        change linkLeeDiff M' (gaussH C₀ piv₁ x) a' = 0
        unfold linkLeeDiff
        have ha'_cont : (allValidLinkLeeGens M').contains a' = true := ha'_C₀
        simp only [ha'_cont, ↓reduceIte]
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hy
        unfold gaussH
        split_ifs with hb_cond
        · obtain ⟨_, hb_isB⟩ := Bool.and_eq_true_iff.mp hb_cond
          have hb_props :
              (b.1.length = n + 1 ∧ b.1.getD n false = false) ∧ b.2.1.getD lp false = true := by
            change ((b.1.length == n + 1) && (!b.1.getD n false) &&
              (if r1IsPos v then b.2.1.getD lp false else true)) = true at hb_isB
            simp only [hpos, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
              Bool.not_eq_true'] at hb_isB
            exact hb_isB
          obtain ⟨⟨hb1_len, hb_n⟩, hb_lp⟩ := hb_props
          obtain ⟨hb_take_len, _, hb1_decomp⟩ := list_len_succ_decomp hb1_len
          rw [hb_n, ← hsurv_false] at hb1_decomp
          have hcoeff_zero : linkLeeDiffCoeffInt M' b a' = 0 := by
            unfold linkLeeDiffCoeffInt
            split_ifs with hff_eq
            · unfold leeDiffCoeffInt
              split_ifs with hval_chk
              · rw [hLenM', List.range_succ, List.map_append, List.sum_append]
                have hbase_zero : ((List.range n).map (fun r =>
                    leeEdgeCoeffInt M'.crossings (b.1, b.2.1) (a'.1, a'.2.1) r)).sum = 0 := by
                  apply List.sum_eq_zero
                  intro z hz
                  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hz
                  have hr : r < n := List.mem_range.mp hr_mem
                  apply base_edge_preserves_lp (b.1, b.2.1) (a'.1, a'.2.1)
                    (b.1.take n) hb_take_len hr hb1_decomp
                  dsimp only
                  rw [ha'_lp, hb_lp]
                  decide
                have hn_zero : leeEdgeCoeffInt M'.crossings (b.1, b.2.1) (a'.1, a'.2.1) n = 0 := by
                  apply ne_v1_edge_zero (b.1, b.2.1) (a'.1, a'.2.1)
                  dsimp only
                  intro heq
                  have hget := congrArg (fun l : List Bool => l.getD n false) heq
                  rw [ha'_n, getD_set_eq b.1 false true (by omega)] at hget
                  cases hget
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hbase_zero, hn_zero, add_zero]
              · rfl
            · rfl
          simp [hcoeff_zero]
        · simp
      have hk0 : C₀.diff b₀ a' = 0 := hkill_H (C₀.diff (deltaLeeGen a))
      have hk1 : C₀.diff b₁ a' = 0 :=
        hkill_H (inGenList C₀.gens (C₀.diff (deltaLeeGen a) - C₀.diff b₀))
      rw [hk0, hk1]
      ring

  
  let Rel : List Bool → List Bool → Prop := fun f' f₀ =>
    f'.length = 4 * (n + 1) ∧
    f₀.length = 4 * n ∧
    (∀ p < 4 * n, f'.getD p false = f₀.getD p false) ∧
    f'.getD lp false = surv ∧
    f'.getD lp2 false = surv ∧
    f'.getD epExit false = f₀.getD pExit false ∧
    f'.getD epEnt false = f₀.getD pExit false

  have rel_base : ∀ h : LinkLeeGen, h.2.1.length = 4 * n → Rel (bijGen h).2.1 h.2.1 := by
    intro h hh2
    let b := h.2.1.getD pExit false
    obtain ⟨hs_len, hs_lp, hs_lp2, hs_epExit, hs_epEnt⟩ := hSuf h.2.1 b hh2
    refine ⟨hs_len, hh2, ?_, hs_lp, hs_lp2, hs_epExit, hs_epEnt⟩
    intro p hp
    exact List.getD_append h.2.1 (r1Suf v b) false p (by omega)

  have rel_step : ∀ (w₀ : List Bool), w₀.length = n → ∀ {q₀ : ℕ}, q₀ < 4 * n →
      ∀ (val : Bool) {f' f₀ : List Bool}, Rel f' f₀ →
      Rel (setCircleLabelFlat (n + 1) (circleOfFlat M'.crossings (w₀ ++ [surv]) q₀) val f')
          (setCircleLabelFlat n (circleOfFlat M.crossings w₀ q₀) val f₀) := by
    intro w₀ hw₀ q₀ hq₀ val f' f₀ ⟨hf'_len, hf₀_len, hbase_eq, h_lp, h_lp2, h_epExit, h_epEnt⟩
    let w' := w₀ ++ [surv]
    let c' := circleOfFlat M'.crossings w' q₀
    let c₀ := circleOfFlat M.crossings w₀ q₀
    obtain ⟨_, hEpExit, hEpEnt, hSameBase, _⟩ := hCirc w₀ hw₀
    obtain ⟨hc'_lp, hc'_lp2⟩ := loop_not_in_base_circle w₀ hw₀ hq₀
    have hF₀_pExit : (setCircleLabelFlat n c₀ val f₀).getD pExit false =
        if c₀.contains pExit then val else f₀.getD pExit false :=
      getD_setCircleLabelFlat n c₀ val f₀ hpExit
    refine ⟨by simp [setCircleLabelFlat], by simp [setCircleLabelFlat], ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [getD_setCircleLabelFlat (n + 1) c' val f' (by omega),
          getD_setCircleLabelFlat n c₀ val f₀ hp]
      have hsame : c'.contains p = c₀.contains p := hSameBase q₀ hq₀ p hp
      rw [hsame, hbase_eq p hp]
    · rw [getD_setCircleLabelFlat (n + 1) c' val f' hlp_hi, hc'_lp]
      exact h_lp
    · rw [getD_setCircleLabelFlat (n + 1) c' val f' hlp2_hi, hc'_lp2]
      exact h_lp2
    · rw [getD_setCircleLabelFlat (n + 1) c' val f' hepExit_hi, hF₀_pExit]
      have hsame_ep : c'.contains epExit = c₀.contains pExit := by
        have h1 : sameCircleFlat M'.crossings w' q₀ epExit =
            sameCircleFlat M'.crossings w' q₀ pExit := by
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro hq_ep
            exact same_trans' w' (by omega) hq_ep hEpExit
          · intro hq_p
            have hp_ep : sameCircleFlat M'.crossings w' pExit epExit = true := by
              rw [same_symm' w' (by omega) hepExit_hi]
              exact hEpExit
            exact same_trans' w' (by omega) hq_p hp_ep
        exact h1.trans (hSameBase q₀ hq₀ pExit hpExit)
      rw [hsame_ep, h_epExit]
    · rw [getD_setCircleLabelFlat (n + 1) c' val f' hepEnt_hi, hF₀_pExit]
      have hsame_ep : c'.contains epEnt = c₀.contains pExit := by
        have h1 : sameCircleFlat M'.crossings w' q₀ epEnt =
            sameCircleFlat M'.crossings w' q₀ pExit := by
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro hq_ep
            exact same_trans' w' (by omega) hq_ep hEpEnt
          · intro hq_p
            have hp_ep : sameCircleFlat M'.crossings w' pExit epEnt = true := by
              rw [same_symm' w' (by omega) hepEnt_hi]
              exact hEpEnt
            exact same_trans' w' (by omega) hq_p hp_ep
        exact h1.trans (hSameBase q₀ hq₀ pExit hpExit)
      rw [hsame_ep, h_epEnt]

  have hC₀_eq_CM : ∀ g g' : LinkLeeGen,
      CM.gens.contains g = true → CM.gens.contains g' = true →
      C₀.diff (deltaLeeGen (bijGen g)) (bijGen g') = CM.diff (deltaLeeGen g) g' := by
    intro g g' hg hg'
    obtain ⟨hValM, _⟩ := (hMemM g).mp hg
    obtain ⟨hg1_raw, hg2_raw⟩ := validLee_lens M.crossings (g.1, g.2.1) hValM
    obtain ⟨hValM_g', _⟩ := (hMemM g').mp hg'
    obtain ⟨hg'1_raw, hg'2_raw⟩ := validLee_lens M.crossings (g'.1, g'.2.1) hValM_g'
    have hg1 : g.1.length = n := hg1_raw
    have hg2 : g.2.1.length = 4 * n := hg2_raw
    have hg'1 : g'.1.length = n := hg'1_raw
    have hg'2 : g'.2.1.length = 4 * n := hg'2_raw
    have hBij_g_C₀ : C₀.gens.contains (bijGen g) = true := by
      have hc2 := (hBijFwd g hg).1
      rw [hC₂_gens] at hc2
      exact ((hRemChar (bijGen g)).mp hc2).1
    have hBij_g'_C₀ : C₀.gens.contains (bijGen g') = true := by
      have hc2 := (hBijFwd g' hg').1
      rw [hC₂_gens] at hc2
      exact ((hRemChar (bijGen g')).mp hc2).1
    have hValM'_g : isValidLeeGen M'.crossings ((bijGen g).1, (bijGen g).2.1) = true :=
      ((hMem0 (bijGen g)).mp hBij_g_C₀).1

    have rel_eq : ∀ (w₀ : List Bool) {f' f₀ : List Bool}, Rel f' f₀ →
        (((bijGen g').1, (bijGen g').2.1) == (w₀ ++ [surv], f')) =
          ((g'.1, g'.2.1) == (w₀, f₀)) := by
      intro w₀ f' f₀ hrel
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Prod.mk.injEq]
      have hv_iff : (bijGen g').1 = w₀ ++ [surv] ↔ g'.1 = w₀ :=
        List.append_left_inj [surv]
      have hf_iff : (bijGen g').2.1 = f' ↔ g'.2.1 = f₀ := by
        obtain ⟨hbg'_len, _, hbg'_base, hbg'_lp, hbg'_lp2, hbg'_epExit, hbg'_epEnt⟩ :=
          rel_base g' hg'2
        obtain ⟨hf'_len, hf₀_len, hf'_base, hf'_lp, hf'_lp2, hf'_epExit, hf'_epEnt⟩ := hrel
        constructor
        · intro heq
          apply list_ext_getD false (by omega)
          intro p hp
          rw [hg'2] at hp
          rw [← hbg'_base p hp, heq, hf'_base p hp]
        · intro heq
          subst heq
          apply list_ext_getD false (by omega)
          intro p hp
          rw [hbg'_len] at hp
          by_cases hp_lt : p < 4 * n
          · rw [hbg'_base p hp_lt, hf'_base p hp_lt]
          · rcases hExh4 p (by omega) hp with rfl | rfl | rfl | rfl
            · rw [hbg'_lp, hf'_lp]
            · rw [hbg'_lp2, hf'_lp2]
            · rw [hbg'_epExit, hf'_epExit]
            · rw [hbg'_epEnt, hf'_epEnt]
      exact and_congr hv_iff hf_iff

    change linkLeeDiff M' (deltaLeeGen (bijGen g)) (bijGen g') =
      linkLeeDiff M (deltaLeeGen g) g'
    rw [linkLeeDiff_delta M' hNodup0 hBij_g_C₀ hBij_g'_C₀,
        linkLeeDiff_delta M hNodupM hg hg']
    apply congrArg (Int.cast : ℤ → ℚ)
    unfold linkLeeDiffCoeffInt
    have hff_eq : ((bijGen g).2.2 == (bijGen g').2.2) = (g.2.2 == g'.2.2) := rfl
    rw [hff_eq]
    split_ifs with hff
    · unfold leeDiffCoeffInt
      rw [hValM'_g, hValM]
      simp only [↓reduceIte]
      rw [hLenM', List.range_succ, List.map_append, List.sum_append]
      have hn_zero :
          leeEdgeCoeffInt M'.crossings ((bijGen g).1, (bijGen g).2.1)
            ((bijGen g').1, (bijGen g').2.1) n = 0 := by
        have hbg_n : ((bijGen g).1).getD n false = surv := by
          change (g.1 ++ [surv]).getD n false = surv
          rw [List.getD_append_right g.1 [surv] false n (by omega), hg1, Nat.sub_self]
          rfl
        cases hsurv : surv
        · apply ne_v1_edge_zero ((bijGen g).1, (bijGen g).2.1) ((bijGen g').1, (bijGen g').2.1)
          dsimp only
          intro heq
          have hget := congrArg (fun l : List Bool => l.getD n false) heq
          have hbg'_n : ((bijGen g').1).getD n false = false := by
            change (g'.1 ++ [surv]).getD n false = false
            rw [List.getD_append_right g'.1 [surv] false n (by omega), hg'1, Nat.sub_self, hsurv]
            rfl
          have hbg_len : ((bijGen g).1).length = n + 1 := by
            change (g.1 ++ [surv]).length = n + 1
            rw [List.length_append, hg1]
            rfl
          rw [hbg'_n, getD_set_eq (bijGen g).1 false true (by omega)] at hget
          cases hget
        · unfold leeEdgeCoeffInt
          dsimp only
          rw [hbg_n, hsurv]
          rfl
      have hbase_eq :
          (List.range n).map (fun r =>
            leeEdgeCoeffInt M'.crossings ((bijGen g).1, (bijGen g).2.1)
              ((bijGen g').1, (bijGen g').2.1) r) =
          (List.range n).map (fun r =>
            leeEdgeCoeffInt M.crossings (g.1, g.2.1) (g'.1, g'.2.1) r) := by
        obtain ⟨_, _, _, hSameBase, _⟩ := hCirc g.1 hg1
        have hrel_g : Rel (bijGen g).2.1 g.2.1 := rel_base g hg2
        apply List.map_congr_left
        intro r hr_mem
        have hr : r < n := List.mem_range.mp hr_mem
        unfold leeEdgeCoeffInt
        rw [hLenM']
        dsimp only
        have hbit_eq : ((bijGen g).1).getD r false = g.1.getD r false :=
          List.getD_append g.1 [surv] false r (by omega)
        rw [hbit_eq]
        cases hbit : g.1.getD r false
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsgn_eq : koszulSignInt (bijGen g).1 r = koszulSignInt g.1 r := by
            unfold koszulSignInt
            have htake_eq : ((bijGen g).1).take r = g.1.take r :=
              List.take_append_of_le_length (by omega)
            rw [htake_eq]
          have hv'_eq : ((bijGen g).1).set r true = (g.1.set r true) ++ [surv] :=
            List.set_append_left r true (by omega)
          let w₀ := g.1.set r true
          have hw₀_len : w₀.length = n := by dsimp only [w₀]; rw [List.length_set, hg1]
          have hb0_eq : ((bijGen g).2.1).getD (4 * r) false = g.2.1.getD (4 * r) false :=
            hrel_g.2.2.1 (4 * r) (by omega)
          have hb2_eq : ((bijGen g).2.1).getD (4 * r + 2) false = g.2.1.getD (4 * r + 2) false :=
            hrel_g.2.2.1 (4 * r + 2) (by omega)
          have hsc_eq : sameCircleFlat M'.crossings (bijGen g).1 (4 * r) (4 * r + 2) =
              sameCircleFlat M.crossings g.1 (4 * r) (4 * r + 2) :=
            hSameBase (4 * r) (by omega) (4 * r + 2) (by omega)
          rw [hsgn_eq, hv'_eq, hb0_eq, hb2_eq, hsc_eq]
          cases hsc : sameCircleFlat M.crossings g.1 (4 * r) (4 * r + 2)
          · simp only [Bool.not_false, ↓reduceIte]
            have hrel_out := rel_step w₀ hw₀_len (by omega : 4 * r < 4 * n)
              (g.2.1.getD (4 * r) false == g.2.1.getD (4 * r + 2) false) hrel_g
            rw [rel_eq w₀ hrel_out]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hb0 : g.2.1.getD (4 * r) false
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hrel_out1 := rel_step w₀ hw₀_len (by omega : 4 * r < 4 * n) false
                (rel_step w₀ hw₀_len (by omega : 4 * r + 1 < 4 * n) false hrel_g)
              have hrel_out2 := rel_step w₀ hw₀_len (by omega : 4 * r < 4 * n) true
                (rel_step w₀ hw₀_len (by omega : 4 * r + 1 < 4 * n) true hrel_g)
              rw [rel_eq w₀ hrel_out1, rel_eq w₀ hrel_out2]
            · simp only [↓reduceIte]
              have hrel_out1 := rel_step w₀ hw₀_len (by omega : 4 * r < 4 * n) true
                (rel_step w₀ hw₀_len (by omega : 4 * r + 1 < 4 * n) false hrel_g)
              have hrel_out2 := rel_step w₀ hw₀_len (by omega : 4 * r < 4 * n) false
                (rel_step w₀ hw₀_len (by omega : 4 * r + 1 < 4 * n) true hrel_g)
              rw [rel_eq w₀ hrel_out1, rel_eq w₀ hrel_out2]
        · simp only [↓reduceIte]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hbase_eq, hn_zero, add_zero]
    · rfl

  
  refine ⟨hBijFwd, hBijBwd, ?_⟩
  intro g g' hg hg'
  have hrem_g : (remGens C₀ piv₁).contains (bijGen g) = true := by
    have hc2 := (hBijFwd g hg).1
    rw [hC₂_gens] at hc2
    exact hc2
  have hrem_g' : (remGens C₀ piv₁).contains (bijGen g') = true := by
    have hc2 := (hBijFwd g' hg').1
    rw [hC₂_gens] at hc2
    exact hc2
  exact (hC₂_eq_C₀ (bijGen g) (bijGen g') hrem_g hrem_g').trans (hC₀_eq_CM g g' hg hg')


theorem r1_add_ext_two_step (M M' : CheckerboardLink) (v : R1Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hM'eq : M' = applyR1Add M v)
    (hProps : DiagramCircleAndStateProps)
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv) :
    ExtTwoStepSpec M M' :=
by
  obtain ⟨hPort, hPermOri, hOriUniq⟩ :=
    r1_port_pairing_and_ori_props M M' v hM hM' hn hM'eq hProps
  obtain ⟨hCirc, hStateFwd, hCocBwd⟩ :=
    r1_circles_gens_and_state_transfer M M' v hM hM' hn hProps hPort
  obtain ⟨hPiv₁, hExt₁, hRemChar, hPiv₂, hExt₂⟩ :=
    r1_pivot_valid_and_ext_color M M' v hM hM' hn hProps hPort hCirc hLeeValid hGauss
  obtain ⟨hBijFwd, hBijBwd, hDiffEq⟩ :=
    r1_reduced_bijection_and_diff M M' v hM hM' hn hProps hPort hCirc hRemChar hLeeValid
  have hLenLe : M.crossings.length ≤ M'.crossings.length := by
    have hLenEq : M'.crossings.length = M.crossings.length + 1 := hPort.1
    omega
  exact ⟨hLenLe, hPort.2.1, hPort.2.2.1, hPermOri, hOriUniq,
    r1Pivot M M' v, idlePivot, r1BijGen M v, r1InvGen M,
    hPiv₁, hExt₁, hPiv₂, hExt₂, hBijFwd, hBijBwd, hDiffEq, hStateFwd, hCocBwd⟩


theorem r2_port_involution_and_ori_props (M M' : CheckerboardLink) (v : R2Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hCol : r2ColorsCompatible M v)
    (hM'eq : M' = applyR2Add M v)
    (hProps : DiagramCircleAndStateProps) :
    R2PortPairingSpec M M' v ∧
    (∀ (rootPos : Bool) (σ : List Bool),
      (∀ p < 4 * M.crossings.length,
        portRightCol M' (permissibleOri M' rootPos σ) p =
          portRightCol M (permissibleOri M rootPos σ) p) ∧
      (∀ u < M.numFree,
        freeRightCol M' (permissibleOri M' rootPos σ) u =
          freeRightCol M (permissibleOri M rootPos σ) u)) ∧
    (∀ o₁ o₂ : List Bool × List Bool,
      IsValidLinkOri M' o₁ → IsValidLinkOri M' o₂ →
      (∀ p < 4 * M.crossings.length, portRightCol M' o₁ p = portRightCol M' o₂ p) →
      (∀ u < M'.numFree, freeRightCol M' o₁ u = freeRightCol M' o₂ u) →
      o₁ = o₂) :=
by
  let _ := hCol
  have h_range_map_getD : ∀ {β : Type} (m : ℕ) (f : ℕ → β) (d : β) (q : ℕ),
      q < m → ((List.range m).map f).getD q d = f q := by
    intro β m f d q hq
    have hlen : q < ((List.range m).map f).length := by simp [hq]
    rw [List.getD_eq_getElem _ d hlen]
    simp

  let crossingPort : Crossing → ℕ → ℕ := fun c j =>
    match j with
    | 0 => c.1
    | 1 => c.2.1
    | 2 => c.2.2.1
    | _ => c.2.2.2.1

  have h_flat_len : ∀ D₀ : PlanarDiagram, (diagramAllArcsFlat D₀).length = 4 * D₀.length := by
    intro D₀
    induction D₀ with
    | nil => rfl
    | cons c cs ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil]
        change 4 + (diagramAllArcsFlat cs).length = 4 * (cs.length + 1)
        omega

  have h_flat_getD : ∀ (D₀ : PlanarDiagram) (p : ℕ), p < 4 * D₀.length →
      (diagramAllArcsFlat D₀).getD p 0 =
        crossingPort (D₀.getD (p / 4) (0, 0, 0, 0, true)) (p % 4) := by
    intro D₀
    induction D₀ with
    | nil =>
        intro p hp
        simp at hp
    | cons c cs ih =>
        intro p hp
        simp only [List.length_cons] at hp
        change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat cs).getD p 0 = _
        by_cases hp4 : p < 4
        · rw [List.getD_append]
          · have hdiv : p / 4 = 0 := by omega
            have hmod : p % 4 = p := by omega
            have h0 : 0 < (c :: cs).length := by simp
            rw [hdiv, hmod, List.getD_eq_getElem (c :: cs) (0, 0, 0, 0, true) h0]
            simp only [List.getElem_cons_zero]
            interval_cases p <;> rfl
          · simp [hp4]
        · rw [List.getD_append_right]
          · simp only [List.length_cons, List.length_nil, Nat.zero_add]
            have hp_sub : p - 4 < 4 * cs.length := by omega
            rw [ih (p - 4) hp_sub]
            have hdiv : p / 4 = (p - 4) / 4 + 1 := by omega
            have hmod : p % 4 = (p - 4) % 4 := by omega
            have hk : (p - 4) / 4 < cs.length := by omega
            have hk1 : (p - 4) / 4 + 1 < (c :: cs).length := by simp; omega
            rw [hdiv, hmod, List.getD_eq_getElem (c :: cs) (0, 0, 0, 0, true) hk1,
              List.getD_eq_getElem cs (0, 0, 0, 0, true) hk]
            simp
          · simp; omega

  have h_rep_len : ∀ (D₀ : PlanarDiagram) (aOld aNew : ℕ),
      (replaceArcAtEntry D₀ aOld aNew).length = D₀.length := by
    intro D₀ aOld aNew
    simp [replaceArcAtEntry]

  have h_rep_map_pos : ∀ (D₀ : PlanarDiagram) (aOld aNew : ℕ),
      (replaceArcAtEntry D₀ aOld aNew).map crossingIsPos = D₀.map crossingIsPos := by
    intro D₀ aOld aNew
    apply List.ext_getElem
    · simp [replaceArcAtEntry]
    · intro r h₁ h₂
      simp only [List.length_map] at h₂
      simp only [replaceArcAtEntry, List.getElem_map, List.getElem_range, crossingIsPos]
      rw [List.getD_eq_getElem D₀ (0, 0, 0, 0, true) h₂]

  have h_rep_pos : ∀ (D₀ : PlanarDiagram) (aOld aNew : ℕ),
      numPosCrossings (replaceArcAtEntry D₀ aOld aNew) = numPosCrossings D₀ := by
    intro D₀ aOld aNew
    unfold numPosCrossings
    have h1 : ∀ X : PlanarDiagram,
        (X.filter crossingIsPos).length = ((X.map crossingIsPos).filter id).length := by
      intro X
      rw [List.filter_map]
      simp
    rw [h1, h1, h_rep_map_pos]

  have h_rep_neg : ∀ (D₀ : PlanarDiagram) (aOld aNew : ℕ),
      numNegCrossings (replaceArcAtEntry D₀ aOld aNew) = numNegCrossings D₀ := by
    intro D₀ aOld aNew
    unfold numNegCrossings
    have h1 : ∀ X : PlanarDiagram,
        (X.filter (fun c => !crossingIsPos c)).length =
          ((X.map crossingIsPos).filter (fun b => !b)).length := by
      intro X
      rw [List.filter_map, List.length_map]
      rfl
    rw [h1, h1, h_rep_map_pos]

  have h_rep_ref : ∀ (D₀ : PlanarDiagram) (aOld aNew p : ℕ),
      refPortIn (replaceArcAtEntry D₀ aOld aNew) p = refPortIn D₀ p := by
    intro D₀ aOld aNew p
    unfold refPortIn
    dsimp only
    have hisPos :
        (if h : p / 4 < (replaceArcAtEntry D₀ aOld aNew).length then
          crossingIsPos ((replaceArcAtEntry D₀ aOld aNew)[p / 4]'h)
         else true) =
        (if h : p / 4 < D₀.length then crossingIsPos (D₀[p / 4]'h) else true) := by
      by_cases hr : p / 4 < D₀.length
      · have hr' : p / 4 < (replaceArcAtEntry D₀ aOld aNew).length := by
          rw [h_rep_len]; exact hr
        simp only [hr', hr, ↓reduceDIte]
        have hmap := congrArg (fun L => L.getD (p / 4) false) (h_rep_map_pos D₀ aOld aNew)
        have hlen1 : p / 4 < ((replaceArcAtEntry D₀ aOld aNew).map crossingIsPos).length := by
          simp [hr']
        have hlen2 : p / 4 < (D₀.map crossingIsPos).length := by
          simp [hr]
        rw [List.getD_eq_getElem _ false hlen1, List.getD_eq_getElem _ false hlen2,
          List.getElem_map, List.getElem_map] at hmap
        exact hmap
      · have hr' : ¬ p / 4 < (replaceArcAtEntry D₀ aOld aNew).length := by
          rw [h_rep_len]; exact hr
        simp only [hr', hr, ↓reduceDIte]
    rw [hisPos]

  have h_rep_arc : ∀ (D₀ : PlanarDiagram) (aOld aNew p : ℕ), p < 4 * D₀.length →
      (diagramAllArcsFlat (replaceArcAtEntry D₀ aOld aNew)).getD p 0 =
        if ((diagramAllArcsFlat D₀).getD p 0 == aOld) && refPortIn D₀ p then aNew
        else (diagramAllArcsFlat D₀).getD p 0 := by
    intro D₀ aOld aNew p hp
    have hp' : p < 4 * (replaceArcAtEntry D₀ aOld aNew).length := by
      rw [h_rep_len]; exact hp
    rw [h_flat_getD _ p hp', h_flat_getD D₀ p hp]
    have hr : p / 4 < D₀.length := by omega
    unfold replaceArcAtEntry
    rw [h_range_map_getD D₀.length _ (0, 0, 0, 0, true) (p / 4) hr]
    dsimp only
    have hj : p % 4 < 4 := by omega
    have hdivmod : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
    generalize p % 4 = j at hj hdivmod ⊢
    interval_cases j <;> dsimp only [crossingPort] <;> rw [hdivmod] <;> rfl

  let D := M.crossings
  let D' := M'.crossings
  let n := D.length
  let pEnt1 := entryPortOfArc D (2 * n - 1)
  let pExit1 := sigmaArcFlat D pEnt1
  let pEnt2 := entryPortOfArc D (2 * n)
  let pExit2 := sigmaArcFlat D pEnt2
  let D₁ := replaceArcAtEntry D (2 * n - 1) (2 * n + 2)
  let baseCr := replaceArcAtEntry D₁ (2 * n) (2 * n + 4)
  let crA : R2Variant → Crossing := fun v₀ =>
    match v₀ with
    | R2Variant.antiLeft  => (2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n - 1, true)
    | R2Variant.antiRight => (2 * n, 2 * n + 2, 2 * n + 3, 2 * n + 1, true)
    | R2Variant.coPosNeg  => (2 * n, 2 * n + 1, 2 * n + 3, 2 * n - 1, true)
    | R2Variant.coNegPos  => (2 * n, 2 * n - 1, 2 * n + 3, 2 * n + 1, false)
  let crB : R2Variant → Crossing := fun v₀ =>
    match v₀ with
    | R2Variant.antiLeft  => (2 * n, 2 * n + 1, 2 * n + 3, 2 * n + 2, false)
    | R2Variant.antiRight => (2 * n + 3, 2 * n - 1, 2 * n + 4, 2 * n + 1, false)
    | R2Variant.coPosNeg  => (2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n + 2, false)
    | R2Variant.coNegPos  => (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 1, true)
  let localArcs : R2Variant → List ℕ := fun v₀ =>
    [(crA v₀).1, (crA v₀).2.1, (crA v₀).2.2.1, (crA v₀).2.2.2.1,
     (crB v₀).1, (crB v₀).2.1, (crB v₀).2.2.1, (crB v₀).2.2.2.1]

  have hD'_eq : D' = baseCr ++ [crA v, crB v] := by
    cases v <;> simp [hM'eq, applyR2Add, D, D', n, D₁, baseCr, crA, crB]
  have h_nf_eq : M'.numFree = M.numFree := by
    cases v <;> simp [hM'eq, applyR2Add]
  have h_ns_eq : M'.numSecondComps = M.numSecondComps := by
    cases v <;> simp [hM'eq, applyR2Add]
  have h_frc_eq : M'.freeRightColor = M.freeRightColor := by
    cases v <;> simp [hM'eq, applyR2Add]
  have h_fsc_eq : M'.freeSurfComp = M.freeSurfComp := by
    cases v <;> simp [hM'eq, applyR2Add]
  have h_cc_append : ∃ cbSuf : List Bool, M'.cornerColor = M.cornerColor ++ cbSuf := by
    cases v <;> simp [hM'eq, applyR2Add]
  have h_psc_append : ∃ pscSuf : List ℕ, M'.portSurfComp = M.portSurfComp ++ pscSuf := by
    cases v <;> simp [hM'eq, applyR2Add]

  have hD1_len : D₁.length = n := h_rep_len D _ _
  have hbase_len : baseCr.length = n := (h_rep_len D₁ _ _).trans hD1_len
  have hD'_len : D'.length = n + 2 := by
    rw [hD'_eq, List.length_append, hbase_len]
    rfl

  have h_pos_eq : numPosCrossings D' = numPosCrossings D + 1 := by
    have hb : numPosCrossings baseCr = numPosCrossings D :=
      (h_rep_pos D₁ _ _).trans (h_rep_pos D _ _)
    unfold numPosCrossings at hb ⊢
    rw [hD'_eq, List.filter_append, List.length_append, hb]
    cases v <;> rfl

  have h_neg_eq : numNegCrossings D' = numNegCrossings D + 1 := by
    have hb : numNegCrossings baseCr = numNegCrossings D :=
      (h_rep_neg D₁ _ _).trans (h_rep_neg D _ _)
    unfold numNegCrossings at hb ⊢
    rw [hD'_eq, List.filter_append, List.length_append, hb]
    cases v <;> rfl

  have h_ref_prefix : ∀ p < 4 * n, refPortIn D' p = refPortIn D p := by
    intro p hp
    have href_base : refPortIn baseCr p = refPortIn D p :=
      (h_rep_ref D₁ _ _ p).trans (h_rep_ref D _ _ p)
    rw [← href_base]
    unfold refPortIn
    dsimp only
    have hr_base : p / 4 < baseCr.length := by omega
    have hr_D' : p / 4 < D'.length := by omega
    have hisPos :
        (if h : p / 4 < D'.length then crossingIsPos (D'[p / 4]'h) else true) =
        (if h : p / 4 < baseCr.length then crossingIsPos (baseCr[p / 4]'h) else true) := by
      simp only [hr_D', hr_base, ↓reduceDIte]
      apply congrArg crossingIsPos
      rw [← List.getD_eq_getElem D' (0, 0, 0, 0, true) hr_D',
          ← List.getD_eq_getElem baseCr (0, 0, 0, 0, true) hr_base,
          hD'_eq, List.getD_append]
      exact hr_base
    rw [hisPos]

  have hn_D : 1 ≤ n := hn
  have ⟨hWF_D, hRef_D⟩ :
      IsWellFormedDiagram D ∧
      (∀ p < 4 * n, refPortIn D (sigmaArcFlat D p) = !refPortIn D p) := by
    rcases hM.1 with ⟨h0, _⟩ | hwf
    · change n = 0 at h0
      omega
    · exact hwf

  have hWF_D' : IsWellFormedDiagram D' := by
    rcases hM'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · change D'.length = 0 at h0
      omega
    · exact hwf

  have h_ent1_props := (hProps.2.2 M hM hn).1 (2 * n - 1)
    ⟨by dsimp only [n, D]; omega, by dsimp only [n, D]; omega⟩
  have hpEnt1_lt : pEnt1 < 4 * n := h_ent1_props.1
  have hpEnt1_arc : (diagramAllArcsFlat D).getD pEnt1 0 = 2 * n - 1 := h_ent1_props.2.1
  have hpEnt1_ref : refPortIn D pEnt1 = true := h_ent1_props.2.2

  have h_ent2_props := (hProps.2.2 M hM hn).1 (2 * n)
    ⟨by dsimp only [n, D]; omega, by dsimp only [n, D]; omega⟩
  have hpEnt2_lt : pEnt2 < 4 * n := h_ent2_props.1
  have hpEnt2_arc : (diagramAllArcsFlat D).getD pEnt2 0 = 2 * n := h_ent2_props.2.1
  have hpEnt2_ref : refPortIn D pEnt2 = true := h_ent2_props.2.2

  have h_sigD := (hProps.1 D hWF_D).1
  rcases h_sigD pEnt1 hpEnt1_lt with
    ⟨hpExit1_lt, hpExit1_ne, _, hpExit1_arc_eq, hpExit1_inv, hpEnt1_uniq⟩
  rcases h_sigD pEnt2 hpEnt2_lt with
    ⟨hpExit2_lt, hpExit2_ne, _, hpExit2_arc_eq, hpExit2_inv, hpEnt2_uniq⟩

  have hpExit1_arc : (diagramAllArcsFlat D).getD pExit1 0 = 2 * n - 1 :=
    hpExit1_arc_eq.trans hpEnt1_arc
  have hpExit2_arc : (diagramAllArcsFlat D).getD pExit2 0 = 2 * n :=
    hpExit2_arc_eq.trans hpEnt2_arc

  have hpExit1_ref : refPortIn D pExit1 = false := by
    have h := hRef_D pEnt1 hpEnt1_lt
    change refPortIn D pExit1 = !refPortIn D pEnt1 at h
    rw [hpEnt1_ref] at h
    exact h

  have hpExit2_ref : refPortIn D pExit2 = false := by
    have h := hRef_D pEnt2 hpEnt2_lt
    change refPortIn D pExit2 = !refPortIn D pEnt2 at h
    rw [hpEnt2_ref] at h
    exact h

  have h_disj_12 : ∀ q₁ q₂ : ℕ,
      (diagramAllArcsFlat D).getD q₁ 0 = 2 * n - 1 →
      (diagramAllArcsFlat D).getD q₂ 0 = 2 * n →
      q₁ ≠ q₂ := by
    intro q₁ q₂ h1 h2 heq
    subst heq
    omega

  have h_nodup4 : List.Nodup [pEnt1, pExit1, pEnt2, pExit2] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm hpExit1_ne,
            h_disj_12 pEnt1 pEnt2 hpEnt1_arc hpEnt2_arc,
            h_disj_12 pEnt1 pExit2 hpEnt1_arc hpExit2_arc⟩,
           ⟨h_disj_12 pExit1 pEnt2 hpExit1_arc hpEnt2_arc,
            h_disj_12 pExit1 pExit2 hpExit1_arc hpExit2_arc⟩,
           Ne.symm hpExit2_ne⟩

  have h_other_ne : ∀ p < 4 * n, p ∉ [pEnt1, pExit1, pEnt2, pExit2] →
      (diagramAllArcsFlat D).getD p 0 ≠ 2 * n - 1 ∧
      (diagramAllArcsFlat D).getD p 0 ≠ 2 * n := by
    intro p hp hnotmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
    rcases hnotmem with ⟨hne_e1, hne_x1, hne_e2, hne_x2⟩
    refine ⟨?_, ?_⟩
    · intro harc
      exact hne_x1 ((hpEnt1_uniq p hp hne_e1).mp (harc.trans hpEnt1_arc.symm))
    · intro harc
      exact hne_x2 ((hpEnt2_uniq p hp hne_e2).mp (harc.trans hpEnt2_arc.symm))

  have hD'_arc_prefix : ∀ p < 4 * n,
      (diagramAllArcsFlat D').getD p 0 = (diagramAllArcsFlat baseCr).getD p 0 := by
    intro p hp
    rw [hD'_eq]
    unfold diagramAllArcsFlat
    rw [List.flatMap_append]
    change (diagramAllArcsFlat baseCr ++ localArcs v).getD p 0 =
      (diagramAllArcsFlat baseCr).getD p 0
    rw [List.getD_append]
    rw [h_flat_len, hbase_len]
    exact hp

  have hD'_arc_local : ∀ k < 8,
      (diagramAllArcsFlat D').getD (4 * n + k) 0 = (localArcs v).getD k 0 := by
    intro k hk
    rw [hD'_eq]
    unfold diagramAllArcsFlat
    rw [List.flatMap_append]
    change (diagramAllArcsFlat baseCr ++ localArcs v).getD (4 * n + k) 0 =
      (localArcs v).getD k 0
    rw [List.getD_append_right]
    · rw [h_flat_len, hbase_len]
      have hsub : 4 * n + k - 4 * n = k := by omega
      rw [hsub]
    · rw [h_flat_len, hbase_len]
      omega

  have hD'_pEnt1 : (diagramAllArcsFlat D').getD pEnt1 0 = 2 * n + 2 := by
    rw [hD'_arc_prefix pEnt1 hpEnt1_lt]
    have h1 : (diagramAllArcsFlat D₁).getD pEnt1 0 = 2 * n + 2 := by
      dsimp only [D₁]
      rw [h_rep_arc D (2 * n - 1) (2 * n + 2) pEnt1 hpEnt1_lt, hpEnt1_arc, hpEnt1_ref]
      simp
    dsimp only [baseCr]
    rw [h_rep_arc D₁ (2 * n) (2 * n + 4) pEnt1 (by rw [hD1_len]; exact hpEnt1_lt), h1]
    have hne : (2 * n + 2 == 2 * n) = false := by simp
    simp [hne]

  have hD'_pExit1 : (diagramAllArcsFlat D').getD pExit1 0 = 2 * n - 1 := by
    rw [hD'_arc_prefix pExit1 hpExit1_lt]
    have href1 : refPortIn D₁ pExit1 = false := by
      dsimp only [D₁]; rw [h_rep_ref, hpExit1_ref]
    dsimp only [baseCr]
    rw [h_rep_arc D₁ (2 * n) (2 * n + 4) pExit1 (by rw [hD1_len]; exact hpExit1_lt), href1]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [D₁]
    rw [h_rep_arc D (2 * n - 1) (2 * n + 2) pExit1 hpExit1_lt, hpExit1_ref, hpExit1_arc]
    simp

  have hD'_pEnt2 : (diagramAllArcsFlat D').getD pEnt2 0 = 2 * n + 4 := by
    rw [hD'_arc_prefix pEnt2 hpEnt2_lt]
    have h1 : (diagramAllArcsFlat D₁).getD pEnt2 0 = 2 * n := by
      dsimp only [D₁]
      rw [h_rep_arc D (2 * n - 1) (2 * n + 2) pEnt2 hpEnt2_lt, hpEnt2_arc]
      have hne : (2 * n == 2 * n - 1) = false := by simp; omega
      simp [hne]
    have href2 : refPortIn D₁ pEnt2 = true := by
      dsimp only [D₁]; rw [h_rep_ref, hpEnt2_ref]
    dsimp only [baseCr]
    rw [h_rep_arc D₁ (2 * n) (2 * n + 4) pEnt2 (by rw [hD1_len]; exact hpEnt2_lt), h1, href2]
    simp

  have hD'_pExit2 : (diagramAllArcsFlat D').getD pExit2 0 = 2 * n := by
    rw [hD'_arc_prefix pExit2 hpExit2_lt]
    have href2 : refPortIn D₁ pExit2 = false := by
      dsimp only [D₁]; rw [h_rep_ref, hpExit2_ref]
    dsimp only [baseCr]
    rw [h_rep_arc D₁ (2 * n) (2 * n + 4) pExit2 (by rw [hD1_len]; exact hpExit2_lt), href2]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [D₁]
    rw [h_rep_arc D (2 * n - 1) (2 * n + 2) pExit2 hpExit2_lt, hpExit2_ref, hpExit2_arc]
    simp

  have hD'_other : ∀ p < 4 * n, p ∉ [pEnt1, pExit1, pEnt2, pExit2] →
      (diagramAllArcsFlat D').getD p 0 = (diagramAllArcsFlat D).getD p 0 := by
    intro p hp hnotmem
    obtain ⟨hne1, hne2⟩ := h_other_ne p hp hnotmem
    have hb1 : ((diagramAllArcsFlat D).getD p 0 == 2 * n - 1) = false :=
      beq_false_of_ne hne1
    have hb2 : ((diagramAllArcsFlat D).getD p 0 == 2 * n) = false :=
      beq_false_of_ne hne2
    have h1 : (diagramAllArcsFlat D₁).getD p 0 = (diagramAllArcsFlat D).getD p 0 := by
      dsimp only [D₁]
      rw [h_rep_arc D (2 * n - 1) (2 * n + 2) p hp, hb1]
      simp
    rw [hD'_arc_prefix p hp]
    dsimp only [baseCr]
    rw [h_rep_arc D₁ (2 * n) (2 * n + 4) p (by rw [hD1_len]; exact hp), h1, hb2]
    simp

  have h_sigD' := (hProps.1 D' hWF_D').1
  have h_pair : ∀ x y : ℕ,
      x < 4 * (n + 2) → y < 4 * (n + 2) → x ≠ y →
      (diagramAllArcsFlat D').getD x 0 = (diagramAllArcsFlat D').getD y 0 →
      sigmaArcFlat D' x = y ∧ sigmaArcFlat D' y = x := by
    intro x y hx hy hne harc
    have hx' : x < 4 * D'.length := by rw [hD'_len]; exact hx
    have hy' : y < 4 * D'.length := by rw [hD'_len]; exact hy
    have hxy : y = sigmaArcFlat D' x :=
      ((h_sigD' x hx').2.2.2.2.2 y hy' (Ne.symm hne)).mp harc.symm
    have hyx : x = sigmaArcFlat D' y :=
      ((h_sigD' y hy').2.2.2.2.2 x hx' hne).mp harc
    exact ⟨hxy.symm, hyx.symm⟩

  have h_pair_loc : ∀ k₁ k₂ : ℕ, k₁ < 8 → k₂ < 8 → k₁ ≠ k₂ →
      (localArcs v).getD k₁ 0 = (localArcs v).getD k₂ 0 →
      sigmaArcFlat D' (4 * n + k₁) = 4 * n + k₂ ∧
      sigmaArcFlat D' (4 * n + k₂) = 4 * n + k₁ := by
    intro k₁ k₂ hk₁ hk₂ hne harc
    apply h_pair (4 * n + k₁) (4 * n + k₂) (by omega) (by omega) (by omega)
    rw [hD'_arc_local k₁ hk₁, hD'_arc_local k₂ hk₂, harc]

  have h_pair_ext : ∀ k q : ℕ, k < 8 → q < 4 * n →
      (localArcs v).getD k 0 = (diagramAllArcsFlat D').getD q 0 →
      sigmaArcFlat D' (4 * n + k) = q ∧
      sigmaArcFlat D' q = 4 * n + k := by
    intro k q hk hq harc
    apply h_pair (4 * n + k) q (by omega) (by omega) (by omega)
    rw [hD'_arc_local k hk, harc]

  have h_untouched_sig : ∀ p < 4 * n, p ∉ [pEnt1, pExit1, pEnt2, pExit2] →
      sigmaArcFlat D' p = sigmaArcFlat D p := by
    intro p hp hnotmem
    let q := sigmaArcFlat D p
    rcases h_sigD p hp with ⟨hq_lt, hq_ne, _, hq_arc, hq_inv, _⟩
    have hq_notmem : q ∉ [pEnt1, pExit1, pEnt2, pExit2] := by
      intro hmem
      apply hnotmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with heq | heq | heq | heq
      · have : sigmaArcFlat D q = pExit1 := by rw [heq]
        rw [hq_inv] at this
        exact Or.inr (Or.inl this)
      · have : sigmaArcFlat D q = pEnt1 := by rw [heq, hpExit1_inv]
        rw [hq_inv] at this
        exact Or.inl this
      · have : sigmaArcFlat D q = pExit2 := by rw [heq]
        rw [hq_inv] at this
        exact Or.inr (Or.inr (Or.inr this))
      · have : sigmaArcFlat D q = pEnt2 := by rw [heq, hpExit2_inv]
        rw [hq_inv] at this
        exact Or.inr (Or.inr (Or.inl this))
    refine (h_pair p q (by omega) (by omega) (Ne.symm hq_ne) ?_).1
    rw [hD'_other p hp hnotmem, hD'_other q hq_lt hq_notmem, hq_arc]

  have h_local_sig :
      match v with
      | R2Variant.antiLeft =>
          sigmaArcFlat D' (4 * n) = 4 * n + 6 ∧
          sigmaArcFlat D' (4 * n + 6) = 4 * n ∧
          sigmaArcFlat D' (4 * n + 1) = 4 * n + 5 ∧
          sigmaArcFlat D' (4 * n + 5) = 4 * n + 1 ∧
          sigmaArcFlat D' (4 * n + 2) = pEnt2 ∧
          sigmaArcFlat D' pEnt2 = 4 * n + 2 ∧
          sigmaArcFlat D' (4 * n + 3) = pExit1 ∧
          sigmaArcFlat D' pExit1 = 4 * n + 3 ∧
          sigmaArcFlat D' (4 * n + 4) = pExit2 ∧
          sigmaArcFlat D' pExit2 = 4 * n + 4 ∧
          sigmaArcFlat D' (4 * n + 7) = pEnt1 ∧
          sigmaArcFlat D' pEnt1 = 4 * n + 7
      | R2Variant.antiRight =>
          sigmaArcFlat D' (4 * n) = pExit2 ∧
          sigmaArcFlat D' pExit2 = 4 * n ∧
          sigmaArcFlat D' (4 * n + 1) = pEnt1 ∧
          sigmaArcFlat D' pEnt1 = 4 * n + 1 ∧
          sigmaArcFlat D' (4 * n + 2) = 4 * n + 4 ∧
          sigmaArcFlat D' (4 * n + 4) = 4 * n + 2 ∧
          sigmaArcFlat D' (4 * n + 3) = 4 * n + 7 ∧
          sigmaArcFlat D' (4 * n + 7) = 4 * n + 3 ∧
          sigmaArcFlat D' (4 * n + 5) = pExit1 ∧
          sigmaArcFlat D' pExit1 = 4 * n + 5 ∧
          sigmaArcFlat D' (4 * n + 6) = pEnt2 ∧
          sigmaArcFlat D' pEnt2 = 4 * n + 6
      | R2Variant.coPosNeg =>
          sigmaArcFlat D' (4 * n) = pExit2 ∧
          sigmaArcFlat D' pExit2 = 4 * n ∧
          sigmaArcFlat D' (4 * n + 1) = 4 * n + 5 ∧
          sigmaArcFlat D' (4 * n + 5) = 4 * n + 1 ∧
          sigmaArcFlat D' (4 * n + 2) = 4 * n + 4 ∧
          sigmaArcFlat D' (4 * n + 4) = 4 * n + 2 ∧
          sigmaArcFlat D' (4 * n + 3) = pExit1 ∧
          sigmaArcFlat D' pExit1 = 4 * n + 3 ∧
          sigmaArcFlat D' (4 * n + 6) = pEnt2 ∧
          sigmaArcFlat D' pEnt2 = 4 * n + 6 ∧
          sigmaArcFlat D' (4 * n + 7) = pEnt1 ∧
          sigmaArcFlat D' pEnt1 = 4 * n + 7
      | R2Variant.coNegPos =>
          sigmaArcFlat D' (4 * n) = pExit2 ∧
          sigmaArcFlat D' pExit2 = 4 * n ∧
          sigmaArcFlat D' (4 * n + 1) = pExit1 ∧
          sigmaArcFlat D' pExit1 = 4 * n + 1 ∧
          sigmaArcFlat D' (4 * n + 2) = 4 * n + 4 ∧
          sigmaArcFlat D' (4 * n + 4) = 4 * n + 2 ∧
          sigmaArcFlat D' (4 * n + 3) = 4 * n + 7 ∧
          sigmaArcFlat D' (4 * n + 7) = 4 * n + 3 ∧
          sigmaArcFlat D' (4 * n + 5) = pEnt1 ∧
          sigmaArcFlat D' pEnt1 = 4 * n + 5 ∧
          sigmaArcFlat D' (4 * n + 6) = pEnt2 ∧
          sigmaArcFlat D' pEnt2 = 4 * n + 6 := by
    cases v
    · obtain ⟨h06, h60⟩ := h_pair_loc 0 6 (by decide) (by decide) (by decide) rfl
      obtain ⟨h15, h51⟩ := h_pair_loc 1 5 (by decide) (by decide) (by decide) rfl
      obtain ⟨h2e2, he22⟩ := h_pair_ext 2 pEnt2 (by decide) hpEnt2_lt hD'_pEnt2.symm
      obtain ⟨h3x1, hx13⟩ := h_pair_ext 3 pExit1 (by decide) hpExit1_lt hD'_pExit1.symm
      obtain ⟨h4x2, hx24⟩ := h_pair_ext 4 pExit2 (by decide) hpExit2_lt hD'_pExit2.symm
      obtain ⟨h7e1, he17⟩ := h_pair_ext 7 pEnt1 (by decide) hpEnt1_lt hD'_pEnt1.symm
      exact ⟨h06, h60, h15, h51, h2e2, he22, h3x1, hx13, h4x2, hx24, h7e1, he17⟩
    · obtain ⟨h0x2, hx20⟩ := h_pair_ext 0 pExit2 (by decide) hpExit2_lt hD'_pExit2.symm
      obtain ⟨h1e1, he11⟩ := h_pair_ext 1 pEnt1 (by decide) hpEnt1_lt hD'_pEnt1.symm
      obtain ⟨h24, h42⟩ := h_pair_loc 2 4 (by decide) (by decide) (by decide) rfl
      obtain ⟨h37, h73⟩ := h_pair_loc 3 7 (by decide) (by decide) (by decide) rfl
      obtain ⟨h5x1, hx15⟩ := h_pair_ext 5 pExit1 (by decide) hpExit1_lt hD'_pExit1.symm
      obtain ⟨h6e2, he26⟩ := h_pair_ext 6 pEnt2 (by decide) hpEnt2_lt hD'_pEnt2.symm
      exact ⟨h0x2, hx20, h1e1, he11, h24, h42, h37, h73, h5x1, hx15, h6e2, he26⟩
    · obtain ⟨h0x2, hx20⟩ := h_pair_ext 0 pExit2 (by decide) hpExit2_lt hD'_pExit2.symm
      obtain ⟨h15, h51⟩ := h_pair_loc 1 5 (by decide) (by decide) (by decide) rfl
      obtain ⟨h24, h42⟩ := h_pair_loc 2 4 (by decide) (by decide) (by decide) rfl
      obtain ⟨h3x1, hx13⟩ := h_pair_ext 3 pExit1 (by decide) hpExit1_lt hD'_pExit1.symm
      obtain ⟨h6e2, he26⟩ := h_pair_ext 6 pEnt2 (by decide) hpEnt2_lt hD'_pEnt2.symm
      obtain ⟨h7e1, he17⟩ := h_pair_ext 7 pEnt1 (by decide) hpEnt1_lt hD'_pEnt1.symm
      exact ⟨h0x2, hx20, h15, h51, h24, h42, h3x1, hx13, h6e2, he26, h7e1, he17⟩
    · obtain ⟨h0x2, hx20⟩ := h_pair_ext 0 pExit2 (by decide) hpExit2_lt hD'_pExit2.symm
      obtain ⟨h1x1, hx11⟩ := h_pair_ext 1 pExit1 (by decide) hpExit1_lt hD'_pExit1.symm
      obtain ⟨h24, h42⟩ := h_pair_loc 2 4 (by decide) (by decide) (by decide) rfl
      obtain ⟨h37, h73⟩ := h_pair_loc 3 7 (by decide) (by decide) (by decide) rfl
      obtain ⟨h5e1, he15⟩ := h_pair_ext 5 pEnt1 (by decide) hpEnt1_lt hD'_pEnt1.symm
      obtain ⟨h6e2, he26⟩ := h_pair_ext 6 pEnt2 (by decide) hpEnt2_lt hD'_pEnt2.symm
      exact ⟨h0x2, hx20, h1x1, hx11, h24, h42, h37, h73, h5e1, he15, h6e2, he26⟩

  have h_spec : R2PortPairingSpec M M' v := by
    refine ⟨hD'_len, h_pos_eq, h_neg_eq, h_ns_eq.symm, h_nf_eq.symm,
      hpEnt1_lt, hpExit1_lt, hpEnt2_lt, hpExit2_lt, h_nodup4,
      rfl, hpExit1_inv, rfl, hpExit2_inv, h_untouched_sig, ?_⟩
    cases v <;> exact h_local_sig

  have h_perm_ori :
      ∀ (rootPos : Bool) (σ : List Bool),
        (∀ p < 4 * M.crossings.length,
          portRightCol M' (permissibleOri M' rootPos σ) p =
            portRightCol M (permissibleOri M rootPos σ) p) ∧
        (∀ u < M.numFree,
          freeRightCol M' (permissibleOri M' rootPos σ) u =
            freeRightCol M (permissibleOri M rootPos σ) u) := by
    intro rootPos σ
    have hM_cc_len : M.cornerColor.length = 4 * n := hM.2.1
    have hM_psc_len : M.portSurfComp.length = 4 * n := hM.2.2.2.1
    obtain ⟨cbSuf, h_cc_eq⟩ := h_cc_append
    obtain ⟨pscSuf, h_psc_eq⟩ := h_psc_append
    refine ⟨?_, ?_⟩
    · intro p hp
      change p < 4 * n at hp
      have hp' : p < 4 * M'.crossings.length := by
        change p < 4 * D'.length
        omega
      have h_psc_p : M'.portSurfComp.getD p 0 = M.portSurfComp.getD p 0 := by
        rw [h_psc_eq, List.getD_append]
        rw [hM_psc_len]
        exact hp
      have h_ori_p :
          (permissibleOri M' rootPos σ).1.getD p false =
            (permissibleOri M rootPos σ).1.getD p false := by
        unfold permissibleOri
        dsimp only
        rw [h_range_map_getD (4 * M'.crossings.length) _ false p hp',
            h_range_map_getD (4 * M.crossings.length) _ false p hp]
        change (refPortIn D' p == (rootPos :: σ).getD (M'.portSurfComp.getD p 0) false) =
               (refPortIn D p == (rootPos :: σ).getD (M.portSurfComp.getD p 0) false)
        rw [h_ref_prefix p hp, h_psc_p]
      have h_cc_p : M'.cornerColor.getD p false = M.cornerColor.getD p false := by
        rw [h_cc_eq, List.getD_append]
        rw [hM_cc_len]
        exact hp
      have hp3 : 4 * (p / 4) + (p % 4 + 3) % 4 < 4 * n := by omega
      have h_cc_p3 :
          M'.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false =
            M.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false := by
        rw [h_cc_eq, List.getD_append]
        rw [hM_cc_len]
        exact hp3
      unfold portRightCol
      rw [h_ori_p, h_cc_p, h_cc_p3]
    · intro u _
      unfold freeRightCol permissibleOri
      dsimp only
      rw [h_nf_eq, h_fsc_eq, h_frc_eq]

  have h_ori_uniq :
      ∀ o₁ o₂ : List Bool × List Bool,
        IsValidLinkOri M' o₁ → IsValidLinkOri M' o₂ →
        (∀ p < 4 * M.crossings.length, portRightCol M' o₁ p = portRightCol M' o₂ p) →
        (∀ u < M'.numFree, freeRightCol M' o₁ u = freeRightCol M' o₂ u) →
        o₁ = o₂ := by
    intro o₁ o₂ ho₁ ho₂ hPortEq hFreeEq
    rcases ho₁ with ⟨ho₁_len1, ho₁_len2, ho₁_arc, ho₁_opp⟩
    rcases ho₂ with ⟨ho₂_len1, ho₂_len2, ho₂_arc, ho₂_opp⟩
    have hCB1 := hM'.2.2.2.2.2.1
    have ho_snd : o₁.2 = o₂.2 := by
      apply List.ext_getElem (ho₁_len2.trans ho₂_len2.symm)
      intro u hu₁ hu₂
      have hu : u < M'.numFree := by omega
      have hfu := hFreeEq u hu
      unfold freeRightCol at hfu
      rw [List.getD_eq_getElem o₁.2 false hu₁, List.getD_eq_getElem o₂.2 false hu₂] at hfu
      generalize o₁.2[u]'hu₁ = b₁, o₂.2[u]'hu₂ = b₂, M'.freeRightColor.getD u false = c at hfu
      cases b₁ <;> cases b₂ <;> cases c <;> simp at hfu ⊢
    have h_ext_ori : ∀ p < 4 * n, o₁.1.getD p false = o₂.1.getD p false := by
      intro p hp
      have hr : p / 4 < M'.crossings.length := by
        change p / 4 < D'.length
        omega
      let j₃ := (p % 4 + 3) % 4
      have hj₃ : j₃ < 4 := by omega
      have hcb := hCB1 (p / 4) hr j₃ hj₃
      have hidx : 4 * (p / 4) + (j₃ + 1) % 4 = p := by
        dsimp only [j₃]
        omega
      rw [hidx] at hcb
      have hcb' : M'.cornerColor.getD (4 * (p / 4) + j₃) false = !M'.cornerColor.getD p false := by
        rw [hcb, Bool.not_not]
      have hpeq := hPortEq p hp
      unfold portRightCol at hpeq
      change (if o₁.1.getD p false then M'.cornerColor.getD p false
              else M'.cornerColor.getD (4 * (p / 4) + j₃) false) =
             (if o₂.1.getD p false then M'.cornerColor.getD p false
              else M'.cornerColor.getD (4 * (p / 4) + j₃) false) at hpeq
      rw [hcb'] at hpeq
      generalize o₁.1.getD p false = b₁, o₂.1.getD p false = b₂,
        M'.cornerColor.getD p false = c at hpeq
      cases b₁ <;> cases b₂ <;> cases c <;> simp at hpeq ⊢
    have h_from_ext : ∀ p q : ℕ, q < 4 * n → sigmaArcFlat D' q = p →
        o₁.1.getD p false = o₂.1.getD p false := by
      intro p q hq hσ
      have hq' : q < 4 * M'.crossings.length := by
        change q < 4 * D'.length
        omega
      have h1 := ho₁_arc q hq'
      have h2 := ho₂_arc q hq'
      change o₁.1.getD (sigmaArcFlat D' q) false = !o₁.1.getD q false at h1
      change o₂.1.getD (sigmaArcFlat D' q) false = !o₂.1.getD q false at h2
      rw [hσ] at h1 h2
      rw [h1, h2, h_ext_ori q hq]
    have h_from_opp : ∀ r j src dst : ℕ,
        r < n + 2 → j < 4 → 4 * r + j = src → 4 * r + (j + 2) % 4 = dst →
        o₁.1.getD src false = o₂.1.getD src false →
        o₁.1.getD dst false = o₂.1.getD dst false := by
      intro r j src dst hr hj hsrc hdst heq
      have hr' : r < M'.crossings.length := by
        change r < D'.length
        omega
      have h1 := ho₁_opp r hr' j hj
      have h2 := ho₂_opp r hr' j hj
      rw [hsrc, hdst] at h1 h2
      rw [h1, h2, heq]
    have h_loc_ori : ∀ k < 8, o₁.1.getD (4 * n + k) false = o₂.1.getD (4 * n + k) false := by
      cases v
      · rcases h_local_sig with ⟨_, _, _, _, _, he2, _, hx1, _, hx2, _, he1⟩
        have hk2 := h_from_ext (4 * n + 2) pEnt2 hpEnt2_lt he2
        have hk3 := h_from_ext (4 * n + 3) pExit1 hpExit1_lt hx1
        have hk4 := h_from_ext (4 * n + 4) pExit2 hpExit2_lt hx2
        have hk7 := h_from_ext (4 * n + 7) pEnt1 hpEnt1_lt he1
        have hk0 := h_from_opp n 2 (4 * n + 2) (4 * n + 0)
          (by omega) (by decide) (by omega) (by omega) hk2
        have hk1 := h_from_opp n 3 (4 * n + 3) (4 * n + 1)
          (by omega) (by decide) (by omega) (by omega) hk3
        have hk6 := h_from_opp (n + 1) 0 (4 * n + 4) (4 * n + 6)
          (by omega) (by decide) (by omega) (by omega) hk4
        have hk5 := h_from_opp (n + 1) 3 (4 * n + 7) (4 * n + 5)
          (by omega) (by decide) (by omega) (by omega) hk7
        intro k hk
        interval_cases k
        · exact hk0
        · exact hk1
        · exact hk2
        · exact hk3
        · exact hk4
        · exact hk5
        · exact hk6
        · exact hk7
      · rcases h_local_sig with ⟨_, hx2, _, he1, _, _, _, _, _, hx1, _, he2⟩
        have hk0 := h_from_ext (4 * n + 0) pExit2 hpExit2_lt hx2
        have hk1 := h_from_ext (4 * n + 1) pEnt1 hpEnt1_lt he1
        have hk5 := h_from_ext (4 * n + 5) pExit1 hpExit1_lt hx1
        have hk6 := h_from_ext (4 * n + 6) pEnt2 hpEnt2_lt he2
        have hk2 := h_from_opp n 0 (4 * n + 0) (4 * n + 2)
          (by omega) (by decide) (by omega) (by omega) hk0
        have hk3 := h_from_opp n 1 (4 * n + 1) (4 * n + 3)
          (by omega) (by decide) (by omega) (by omega) hk1
        have hk7 := h_from_opp (n + 1) 1 (4 * n + 5) (4 * n + 7)
          (by omega) (by decide) (by omega) (by omega) hk5
        have hk4 := h_from_opp (n + 1) 2 (4 * n + 6) (4 * n + 4)
          (by omega) (by decide) (by omega) (by omega) hk6
        intro k hk
        interval_cases k
        · exact hk0
        · exact hk1
        · exact hk2
        · exact hk3
        · exact hk4
        · exact hk5
        · exact hk6
        · exact hk7
      · rcases h_local_sig with ⟨_, hx2, _, _, _, _, _, hx1, _, he2, _, he1⟩
        have hk0 := h_from_ext (4 * n + 0) pExit2 hpExit2_lt hx2
        have hk3 := h_from_ext (4 * n + 3) pExit1 hpExit1_lt hx1
        have hk6 := h_from_ext (4 * n + 6) pEnt2 hpEnt2_lt he2
        have hk7 := h_from_ext (4 * n + 7) pEnt1 hpEnt1_lt he1
        have hk2 := h_from_opp n 0 (4 * n + 0) (4 * n + 2)
          (by omega) (by decide) (by omega) (by omega) hk0
        have hk1 := h_from_opp n 3 (4 * n + 3) (4 * n + 1)
          (by omega) (by decide) (by omega) (by omega) hk3
        have hk4 := h_from_opp (n + 1) 2 (4 * n + 6) (4 * n + 4)
          (by omega) (by decide) (by omega) (by omega) hk6
        have hk5 := h_from_opp (n + 1) 3 (4 * n + 7) (4 * n + 5)
          (by omega) (by decide) (by omega) (by omega) hk7
        intro k hk
        interval_cases k
        · exact hk0
        · exact hk1
        · exact hk2
        · exact hk3
        · exact hk4
        · exact hk5
        · exact hk6
        · exact hk7
      · rcases h_local_sig with ⟨_, hx2, _, hx1, _, _, _, _, _, he1, _, he2⟩
        have hk0 := h_from_ext (4 * n + 0) pExit2 hpExit2_lt hx2
        have hk1 := h_from_ext (4 * n + 1) pExit1 hpExit1_lt hx1
        have hk5 := h_from_ext (4 * n + 5) pEnt1 hpEnt1_lt he1
        have hk6 := h_from_ext (4 * n + 6) pEnt2 hpEnt2_lt he2
        have hk2 := h_from_opp n 0 (4 * n + 0) (4 * n + 2)
          (by omega) (by decide) (by omega) (by omega) hk0
        have hk3 := h_from_opp n 1 (4 * n + 1) (4 * n + 3)
          (by omega) (by decide) (by omega) (by omega) hk1
        have hk7 := h_from_opp (n + 1) 1 (4 * n + 5) (4 * n + 7)
          (by omega) (by decide) (by omega) (by omega) hk5
        have hk4 := h_from_opp (n + 1) 2 (4 * n + 6) (4 * n + 4)
          (by omega) (by decide) (by omega) (by omega) hk6
        intro k hk
        interval_cases k
        · exact hk0
        · exact hk1
        · exact hk2
        · exact hk3
        · exact hk4
        · exact hk5
        · exact hk6
        · exact hk7
    have ho_all : ∀ p < 4 * D'.length, o₁.1.getD p false = o₂.1.getD p false := by
      intro p hp
      by_cases hp4n : p < 4 * n
      · exact h_ext_ori p hp4n
      · have hk : p - 4 * n < 8 := by omega
        have hpeq : p = 4 * n + (p - 4 * n) := by omega
        rw [hpeq]
        exact h_loc_ori (p - 4 * n) hk
    have ho_fst : o₁.1 = o₂.1 := by
      apply List.ext_getElem (ho₁_len1.trans ho₂_len1.symm)
      intro p hp₁ hp₂
      have hp : p < 4 * D'.length := by
        change o₁.1.length = 4 * D'.length at ho₁_len1
        omega
      rw [← List.getD_eq_getElem o₁.1 false hp₁, ← List.getD_eq_getElem o₂.1 false hp₂]
      exact ho_all p hp
    exact Prod.ext ho_fst ho_snd

  exact ⟨h_spec, h_perm_ori, h_ori_uniq⟩


theorem r2_four_tail_circle_and_reps_spec (M M' : CheckerboardLink) (v : R2Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hPort : R2PortPairingSpec M M' v)
    (hProps : DiagramCircleAndStateProps) :
    R2BigonCircleSpec M M' v :=
by
  dsimp only [R2PortPairingSpec] at hPort
  dsimp only [R2BigonCircleSpec]
  set D := M.crossings
  set D' := M'.crossings
  set n := D.length
  set pEnt1 := entryPortOfArc D (2 * n - 1)
  set pExit1 := sigmaArcFlat D pEnt1
  set pEnt2 := entryPortOfArc D (2 * n)
  set pExit2 := sigmaArcFlat D pEnt2
  have hDefEx1 : sigmaArcFlat D pEnt1 = pExit1 := rfl
  have hDefEx2 : sigmaArcFlat D pEnt2 = pExit2 := rfl
  rcases hPort with ⟨hLenD', hPosD', hNegD', _hSec, hFreeEq,
    hpEnt1_lt, hpExit1_lt, hpEnt2_lt, hpExit2_lt,
    _hNodup4, hArcD_ent1, hArcD_exit1, hArcD_ent2, hArcD_exit2,
    hArcD'_ext, hArcD'_loc⟩
  have hWF_D : IsWellFormedDiagram D := by
    rcases hM.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · change n = 0 at h0; omega
    · exact hwf
  have hWF_D' : IsWellFormedDiagram D' := by
    rcases hM'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · change D'.length = 0 at h0; omega
    · exact hwf
  obtain ⟨hArcProps_D, hCircProps_D⟩ := hProps.1 D hWF_D
  obtain ⟨hArcProps_D', hCircProps_D'⟩ := hProps.1 D' hWF_D'
  have hArcD'_inv : ∀ p < 4 * (n + 2), sigmaArcFlat D' (sigmaArcFlat D' p) = p := by
    intro p hp
    exact (hArcProps_D' p (by omega)).2.2.2.2.1
  have hArcD'_lt : ∀ p < 4 * (n + 2), sigmaArcFlat D' p < 4 * (n + 2) := by
    intro p hp
    have hlt := (hArcProps_D' p (by omega)).1
    omega
  have hArcD_lt : ∀ p < 4 * n, sigmaArcFlat D p < 4 * n := fun p hp => (hArcProps_D p hp).1
  have hRes_inv : ∀ (w : List Bool) (p : ℕ), sigmaResFlat w (sigmaResFlat w p) = p := by
    intro w p
    let r := p / 4
    have hj_lt : p % 4 < 4 := Nat.mod_lt p (by decide)
    have hp_eq : 4 * r + p % 4 = p := by omega
    rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with hj | hj | hj | hj
    · have hinner : sigmaResFlat w p = 4 * r + (if w.getD r false then 3 else 1) := by
        unfold sigmaResFlat; dsimp only; rw [hj]; split_ifs <;> rfl
      rw [hinner]
      cases hget : w.getD r false <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 1) / 4 = r := by omega
        have hm : (4 * r + 1) % 4 = 1 := by omega
        rw [hd, hm, hget]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 3) / 4 = r := by omega
        have hm : (4 * r + 3) % 4 = 3 := by omega
        rw [hd, hm, hget]; simp only [↓reduceIte]; omega
    · have hinner : sigmaResFlat w p = 4 * r + (if w.getD r false then 2 else 0) := by
        unfold sigmaResFlat; dsimp only; rw [hj]; split_ifs <;> rfl
      rw [hinner]
      cases hget : w.getD r false <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 0) / 4 = r := by omega
        have hm : (4 * r + 0) % 4 = 0 := by omega
        rw [hd, hm, hget]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 2) / 4 = r := by omega
        have hm : (4 * r + 2) % 4 = 2 := by omega
        rw [hd, hm, hget]; simp only [↓reduceIte]; omega
    · have hinner : sigmaResFlat w p = 4 * r + (if w.getD r false then 1 else 3) := by
        unfold sigmaResFlat; dsimp only; rw [hj]; split_ifs <;> rfl
      rw [hinner]
      cases hget : w.getD r false <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 3) / 4 = r := by omega
        have hm : (4 * r + 3) % 4 = 3 := by omega
        rw [hd, hm, hget]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 1) / 4 = r := by omega
        have hm : (4 * r + 1) % 4 = 1 := by omega
        rw [hd, hm, hget]; simp only [↓reduceIte]; omega
    · have hinner : sigmaResFlat w p = 4 * r + (if w.getD r false then 0 else 2) := by
        unfold sigmaResFlat; dsimp only; rw [hj]; split_ifs <;> rfl
      rw [hinner]
      cases hget : w.getD r false <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 2) / 4 = r := by omega
        have hm : (4 * r + 2) % 4 = 2 := by omega
        rw [hd, hm, hget]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · unfold sigmaResFlat; dsimp only
        have hd : (4 * r + 0) / 4 = r := by omega
        have hm : (4 * r + 0) % 4 = 0 := by omega
        rw [hd, hm, hget]; simp only [↓reduceIte]; omega
  have hRes_form : ∀ (w : List Bool) (p : ℕ), ∃ j' < 4, sigmaResFlat w p = 4 * (p / 4) + j' := by
    intro w p
    have hj_lt : p % 4 < 4 := Nat.mod_lt p (by decide)
    rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with hj | hj | hj | hj
    · cases hget : w.getD (p / 4) false
      · refine ⟨1, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
      · refine ⟨3, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
    · cases hget : w.getD (p / 4) false
      · refine ⟨0, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
      · refine ⟨2, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
    · cases hget : w.getD (p / 4) false
      · refine ⟨3, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
      · refine ⟨1, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
    · cases hget : w.getD (p / 4) false
      · refine ⟨2, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
      · refine ⟨0, by decide, ?_⟩; unfold sigmaResFlat; dsimp only; rw [hj, hget]; rfl
  have hRes_lt_any : ∀ (m : ℕ) (w : List Bool) (p : ℕ), p < 4 * m → sigmaResFlat w p < 4 * m := by
    intro m w p hp
    obtain ⟨j', hj', heq⟩ := hRes_form w p
    omega
  have hRes_lt_D : ∀ (w : List Bool) (p : ℕ), p < 4 * n → sigmaResFlat w p < 4 * n :=
    hRes_lt_any n
  have hRes_lt_D' : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 2) → sigmaResFlat w p < 4 * (n + 2) :=
    hRes_lt_any (n + 2)
  have hRes_div4 : ∀ (w : List Bool) (p : ℕ), (sigmaResFlat w p) / 4 = p / 4 := by
    intro w p
    obtain ⟨j', hj', heq⟩ := hRes_form w p
    omega
  have hSC_refl : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 2) → sameCircleFlat D' w p p = true := by
    intro w p hp; exact (hCircProps_D' w p (by omega)).1
  have hSC_arc : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 2) →
      sameCircleFlat D' w p (sigmaArcFlat D' p) = true := by
    intro w p hp; exact (hCircProps_D' w p (by omega)).2.1
  have hSC_res : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 2) →
      sameCircleFlat D' w p (sigmaResFlat w p) = true := by
    intro w p hp; exact (hCircProps_D' w p (by omega)).2.2.1
  have hSC_symm : ∀ (w : List Bool) (p q : ℕ), p < 4 * (n + 2) →
      sameCircleFlat D' w p q = true → q < 4 * (n + 2) ∧ sameCircleFlat D' w q p = true := by
    intro w p q hp hsc
    obtain ⟨hq, hsym⟩ := (hCircProps_D' w p (by omega)).2.2.2.1 q hsc
    exact ⟨by omega, hsym⟩
  have hSC_trans : ∀ (w : List Bool) (p q r : ℕ), p < 4 * (n + 2) →
      sameCircleFlat D' w p q = true → sameCircleFlat D' w q r = true →
      sameCircleFlat D' w p r = true := by
    intro w p q r hp h1 h2
    exact (hCircProps_D' w p (by omega)).2.2.2.2.1 q r h1 h2
  have hSC_ind : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 2) →
      ∀ (P : ℕ → Prop), P p →
      (∀ x < 4 * (n + 2), P x → P (sigmaArcFlat D' x) ∧ P (sigmaResFlat w x)) →
      ∀ q : ℕ, sameCircleFlat D' w p q = true → P q := by
    intro w p hp P h0 hstep q hq
    exact (hCircProps_D' w p (by omega)).2.2.2.2.2 P h0
      (fun x hx hPx => hstep x (by omega) hPx) q hq
  have hValidLee_iff : ∀ (E : PlanarDiagram) (w f : List Bool),
      isValidLeeGen E (w, f) = true ↔
        w.length = E.length ∧ f.length = 4 * E.length ∧
        ∀ p < 4 * E.length,
          f.getD (sigmaArcFlat E p) false = f.getD p false ∧
          f.getD (sigmaResFlat w p) false = f.getD p false := by
    intro E w f
    simp only [isValidLeeGen, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      and_assoc]

  refine ⟨hLenD', hPosD', hNegD', hFreeEq, hpExit1_lt, hpExit2_lt, ?_⟩
  intro v₀ hv₀
  have hv₀_eq : v₀.length = n := hv₀

  have hRes_left : ∀ (ts : List Bool) (p : ℕ), p < 4 * n →
      sigmaResFlat (v₀ ++ ts) p = sigmaResFlat v₀ p := by
    intro ts p hp
    unfold sigmaResFlat
    dsimp only
    have hdiv : p / 4 < v₀.length := by omega
    rw [List.getD_append v₀ ts false (p / 4) hdiv]
  have hRes_right : ∀ (ts : List Bool) (k : ℕ),
      sigmaResFlat (v₀ ++ ts) (4 * n + k) = 4 * n + sigmaResFlat ts k := by
    intro ts k
    unfold sigmaResFlat
    dsimp only
    have hdiv : (4 * n + k) / 4 = n + k / 4 := by omega
    have hmod : (4 * n + k) % 4 = k % 4 := by omega
    have hge : v₀.length ≤ n + k / 4 := by omega
    have hsub : n + k / 4 - v₀.length = k / 4 := by omega
    rw [hdiv, hmod, List.getD_append_right v₀ ts false (n + k / 4) hge, hsub]
    omega
  have hRes_right0 : ∀ (ts : List Bool),
      sigmaResFlat (v₀ ++ ts) (4 * n) = 4 * n + sigmaResFlat ts 0 := by
    intro ts
    simpa using hRes_right ts 0

  have hC21 : ∀ (b₁ b₂ : Bool) (k : ℕ), k < 8 →
      (r2IdSuf v b₁ b₂).getD k false = if 4 * n + k ∈ r2IdS1List n v then b₁ else b₂ := by
    intro b₁ b₂ k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases v <;> simp [r2IdSuf, r2IdS1List] <;> try omega

  set r_split := n + r2SplitOff v
  set r_merge := n + r2MergeOff v
  set lp := 4 * n + r2LpOff v
  set p_em := 4 * n + r2EpMergeOff v
  set C_loop := r2LoopList n v
  set S₁ := r2IdS1List n v
  set S₂ := r2IdS2List n v
  set v_ff := v₀ ++ [false, false]
  set v_lp := v₀ ++ r2LoopBits v
  set v_id := v₀ ++ r2IdBits v
  set v_tt := v₀ ++ [true, true]

  
  have hWit1 : ∃ a₁ a₂ a₃ : ℕ,
      (∀ x : ℕ, x ∈ C_loop ↔ x = lp ∨ x = a₁ ∨ x = a₂ ∨ x = a₃) ∧
      (4 * n ≤ lp ∧ lp < 4 * (n + 2)) ∧
      (4 * n ≤ a₁ ∧ a₁ < 4 * (n + 2) ∧ lp ≤ a₁) ∧
      (4 * n ≤ a₂ ∧ a₂ < 4 * (n + 2) ∧ lp ≤ a₂) ∧
      (4 * n ≤ a₃ ∧ a₃ < 4 * (n + 2) ∧ lp ≤ a₃) ∧
      sigmaResFlat v_lp lp = a₁ ∧
      sigmaArcFlat D' a₁ = a₂ ∧
      sigmaResFlat v_lp a₂ = a₃ ∧
      sigmaArcFlat D' a₃ = lp ∧
      (∀ k < 8, 4 * n + k ∉ C_loop → sigmaArcFlat D' (4 * n + k) < 4 * n) := by
    dsimp only [lp, C_loop, v_lp]
    clear hC21 r_split r_merge lp p_em C_loop S₁ S₂ v_ff v_lp v_id v_tt
    cases v with
    | antiLeft =>
      rcases hArcD'_loc with ⟨hA0, hA6, hA1, hA5, hA2, _, hA3, _, hA4, _, hA7, _⟩
      dsimp only [r2LpOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 1, 4 * n + 5, 4 * n + 6, ?_, by omega, by omega, by omega, by omega,
        ?_, hA1, ?_, hA6, ?_⟩
      · intro x; simp
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · intro k hk hnot
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · rw [hA2]; exact hpEnt2_lt
        · rw [hA3]; exact hpExit1_lt
        · rw [hA4]; exact hpExit2_lt
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · rw [hA7]; exact hpEnt1_lt
    | antiRight =>
      rcases hArcD'_loc with ⟨hA0, _, hA1, _, hA2, hA4, hA3, hA7, hA5, _, hA6, _⟩
      dsimp only [r2LpOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 3, 4 * n + 7, 4 * n + 4, ?_, by omega, by omega, by omega, by omega,
        ?_, hA3, ?_, hA4, ?_⟩
      · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · intro k hk hnot
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using (hA0.symm ▸ hpExit2_lt : sigmaArcFlat D' (4 * n) < 4 * n)
        · rw [hA1]; exact hpEnt1_lt
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · rw [hA5]; exact hpExit1_lt
        · rw [hA6]; exact hpEnt2_lt
        · exfalso; apply hnot; simp
    | coPosNeg =>
      rcases hArcD'_loc with ⟨hA0, _, hA1, hA5, hA2, hA4, hA3, _, hA6, _, hA7, _⟩
      dsimp only [r2LpOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 2, 4 * n + 4, 4 * n + 5, ?_, by omega, by omega, by omega, by omega,
        ?_, hA2, ?_, hA5, ?_⟩
      · intro x; simp
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · intro k hk hnot
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using (hA0.symm ▸ hpExit2_lt : sigmaArcFlat D' (4 * n) < 4 * n)
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · rw [hA3]; exact hpExit1_lt
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · rw [hA6]; exact hpEnt2_lt
        · rw [hA7]; exact hpEnt1_lt
    | coNegPos =>
      rcases hArcD'_loc with ⟨hA0, _, hA1, _, hA2, hA4, hA3, hA7, hA5, _, hA6, _⟩
      dsimp only [r2LpOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 3, 4 * n + 7, 4 * n + 4, ?_, by omega, by omega, by omega, by omega,
        ?_, hA3, ?_, hA4, ?_⟩
      · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · intro k hk hnot
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa using (hA0.symm ▸ hpExit2_lt : sigmaArcFlat D' (4 * n) < 4 * n)
        · rw [hA1]; exact hpExit1_lt
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · exfalso; apply hnot; simp
        · rw [hA5]; exact hpEnt1_lt
        · rw [hA6]; exact hpEnt2_lt
        · exfalso; apply hnot; simp

  obtain ⟨a₁, a₂, a₃, hMemLoop, hLpBnd, ha₁Bnd, ha₂Bnd, ha₃Bnd,
    hLp01, hLp12, hLp23, hLp30, hExtArcK⟩ := hWit1

  have hExtArc : ∀ p : ℕ, 4 * n ≤ p → p < 4 * (n + 2) → p ∉ C_loop → sigmaArcFlat D' p < 4 * n := by
    intro p hge hlt hnot
    have hk : p - 4 * n < 8 := by omega
    have heq : 4 * n + (p - 4 * n) = p := by omega
    rw [← heq] at hnot ⊢
    exact hExtArcK (p - 4 * n) hk hnot

  have hC7 : ∀ p ∈ C_loop, 4 * n ≤ p ∧ p < 4 * (n + 2) := by
    intro p hp
    rcases (hMemLoop p).mp hp with rfl | rfl | rfl | rfl
    · exact hLpBnd
    · exact ⟨ha₁Bnd.1, ha₁Bnd.2.1⟩
    · exact ⟨ha₂Bnd.1, ha₂Bnd.2.1⟩
    · exact ⟨ha₃Bnd.1, ha₃Bnd.2.1⟩

  have hLpMinLoop : ∀ p ∈ C_loop, lp ≤ p := by
    intro p hp
    rcases (hMemLoop p).mp hp with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact ha₁Bnd.2.2
    · exact ha₂Bnd.2.2
    · exact ha₃Bnd.2.2

  have hC8 : lp ∈ C_loop := (hMemLoop lp).mpr (Or.inl rfl)

  have hLp10 : sigmaResFlat v_lp a₁ = lp := by
    rw [← hLp01]; exact hRes_inv v_lp lp
  have hLp21 : sigmaArcFlat D' a₂ = a₁ := by
    rw [← hLp12]; exact hArcD'_inv a₁ ha₁Bnd.2.1
  have hLp32 : sigmaResFlat v_lp a₃ = a₂ := by
    rw [← hLp23]; exact hRes_inv v_lp a₂
  have hLp03 : sigmaArcFlat D' lp = a₃ := by
    rw [← hLp30]; exact hArcD'_inv a₃ ha₃Bnd.2.1

  have hLoopFwd : ∀ x ∈ C_loop, sigmaArcFlat D' x ∈ C_loop ∧ sigmaResFlat v_lp x ∈ C_loop := by
    intro x hx
    rcases (hMemLoop x).mp hx with rfl | rfl | rfl | rfl
    · exact ⟨hLp03 ▸ (hMemLoop a₃).mpr (Or.inr (Or.inr (Or.inr rfl))),
             hLp01 ▸ (hMemLoop a₁).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨hLp12 ▸ (hMemLoop a₂).mpr (Or.inr (Or.inr (Or.inl rfl))),
             hLp10 ▸ hC8⟩
    · exact ⟨hLp21 ▸ (hMemLoop a₁).mpr (Or.inr (Or.inl rfl)),
             hLp23 ▸ (hMemLoop a₃).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
    · exact ⟨hLp30 ▸ hC8,
             hLp32 ▸ (hMemLoop a₂).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩

  have hC10 : ∀ p < 4 * (n + 2),
      (p ∈ C_loop ↔ sigmaArcFlat D' p ∈ C_loop) ∧
      (p ∈ C_loop ↔ sigmaResFlat v_lp p ∈ C_loop) := by
    intro p hp
    refine ⟨⟨fun h => (hLoopFwd p h).1, fun h => ?_⟩,
            ⟨fun h => (hLoopFwd p h).2, fun h => ?_⟩⟩
    · have := (hLoopFwd (sigmaArcFlat D' p) h).1
      rwa [hArcD'_inv p hp] at this
    · have := (hLoopFwd (sigmaResFlat v_lp p) h).2
      rwa [hRes_inv] at this

  have hLpReachLoop : ∀ x ∈ C_loop, sameCircleFlat D' v_lp lp x = true := by
    have h0 : sameCircleFlat D' v_lp lp lp = true := hSC_refl v_lp lp hLpBnd.2
    have h1 : sameCircleFlat D' v_lp lp a₁ = true := hLp01 ▸ hSC_res v_lp lp hLpBnd.2
    have h2 : sameCircleFlat D' v_lp lp a₂ = true :=
      hSC_trans v_lp lp a₁ a₂ hLpBnd.2 h1 (hLp12 ▸ hSC_arc v_lp a₁ ha₁Bnd.2.1)
    have h3 : sameCircleFlat D' v_lp lp a₃ = true :=
      hSC_trans v_lp lp a₂ a₃ hLpBnd.2 h2 (hLp23 ▸ hSC_res v_lp a₂ ha₂Bnd.2.1)
    intro x hx
    rcases (hMemLoop x).mp hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3

  have hLoopChar : ∀ p₀ ∈ C_loop, ∀ q : ℕ, sameCircleFlat D' v_lp p₀ q = true ↔ q ∈ C_loop := by
    intro p₀ hp₀ q
    have hp₀_lt : p₀ < 4 * (n + 2) := (hC7 p₀ hp₀).2
    constructor
    · exact hSC_ind v_lp p₀ hp₀_lt (fun y => y ∈ C_loop) hp₀ (fun x _ hx => hLoopFwd x hx) q
    · intro hq
      have h1 := (hSC_symm v_lp lp p₀ hLpBnd.2 (hLpReachLoop p₀ hp₀)).2
      exact hSC_trans v_lp p₀ lp q hp₀_lt h1 (hLpReachLoop q hq)

  have hC9 : ∀ p < 4 * (n + 2), p ∈ C_loop ↔ sameCircleFlat D' v_lp lp p = true :=
    fun p _ => (hLoopChar lp hC8 p).symm

  
  have hCollapse : ∀ (v_alt : List Bool) (r_x p_ex b₁ b₂ b₃ b₄ : ℕ),
      r_x < n + 2 →
      4 * n ≤ p_ex → p_ex < 4 * (n + 2) → p_ex ∉ C_loop →
      (∀ j < 4, 4 * r_x + j ∈ C_loop ∨ 4 * r_x + j = p_ex ∨ 4 * r_x + j = sigmaResFlat v_lp p_ex) →
      (∀ p < 4 * (n + 2), p / 4 ≠ r_x → sigmaResFlat v_alt p = sigmaResFlat v_lp p) →
      b₁ ∈ C_loop → b₂ ∈ C_loop → b₃ ∈ C_loop → b₄ ∈ C_loop →
      (∀ x ∈ C_loop, x = b₁ ∨ x = b₂ ∨ x = b₃ ∨ x = b₄) →
      sigmaResFlat v_alt p_ex = b₁ →
      sigmaArcFlat D' b₁ = b₂ →
      sigmaResFlat v_alt b₂ = b₃ →
      sigmaArcFlat D' b₃ = b₄ →
      sigmaResFlat v_alt b₄ = sigmaResFlat v_lp p_ex →
      (∀ x : ℕ, (x ∈ C_loop ∨ x = p_ex ∨ x = sigmaResFlat v_lp p_ex) →
        ∀ y : ℕ, (y ∈ C_loop ∨ y = p_ex ∨ y = sigmaResFlat v_lp p_ex) →
          sameCircleFlat D' v_alt x y = true) ∧
      (∀ p < 4 * (n + 2), ∃ q < 4 * n, sameCircleFlat D' v_alt p q = true) ∧
      (∀ x₀ < 4 * (n + 2), x₀ ∉ C_loop →
        ∀ q : ℕ, sameCircleFlat D' v_lp x₀ q = true →
          q ∉ C_loop ∧ sameCircleFlat D' v_alt x₀ q = true) ∧
      (∀ x₀ < 4 * (n + 2), ∀ q : ℕ, sameCircleFlat D' v_alt x₀ q = true →
        sameCircleFlat D' v_lp (if x₀ ∈ C_loop then p_ex else x₀)
          (if q ∈ C_loop then p_ex else q) = true) ∧
      (∀ p < 4 * n, ∀ q < 4 * n, sameCircleFlat D' v_alt p q = sameCircleFlat D' v_lp p q) := by
    intro v_alt r_x p_ex b₁ b₂ b₃ b₄ _hr_x hp_ex_ge hp_ex_lt hp_ex_not hPart4 hResDiff
      hb₁ hb₂ hb₃ hb₄ hLoopSub hS0 hS1 hS2 hS3 hS4
    let q_ex := sigmaResFlat v_lp p_ex
    have hq_ex_lt : q_ex < 4 * (n + 2) := hRes_lt_D' v_lp p_ex hp_ex_lt
    have hb₁_lt : b₁ < 4 * (n + 2) := (hC7 b₁ hb₁).2
    have hb₂_lt : b₂ < 4 * (n + 2) := (hC7 b₂ hb₂).2
    have hb₃_lt : b₃ < 4 * (n + 2) := (hC7 b₃ hb₃).2
    have hb₄_lt : b₄ < 4 * (n + 2) := (hC7 b₄ hb₄).2
    have hc0 : sameCircleFlat D' v_alt p_ex p_ex = true := hSC_refl v_alt p_ex hp_ex_lt
    have hc1 : sameCircleFlat D' v_alt p_ex b₁ = true := hS0 ▸ hSC_res v_alt p_ex hp_ex_lt
    have hc2 : sameCircleFlat D' v_alt p_ex b₂ = true :=
      hSC_trans v_alt p_ex b₁ b₂ hp_ex_lt hc1 (hS1 ▸ hSC_arc v_alt b₁ hb₁_lt)
    have hc3 : sameCircleFlat D' v_alt p_ex b₃ = true :=
      hSC_trans v_alt p_ex b₂ b₃ hp_ex_lt hc2 (hS2 ▸ hSC_res v_alt b₂ hb₂_lt)
    have hc4 : sameCircleFlat D' v_alt p_ex b₄ = true :=
      hSC_trans v_alt p_ex b₃ b₄ hp_ex_lt hc3 (hS3 ▸ hSC_arc v_alt b₃ hb₃_lt)
    have hc5 : sameCircleFlat D' v_alt p_ex q_ex = true :=
      hSC_trans v_alt p_ex b₄ q_ex hp_ex_lt hc4
        (by dsimp only [q_ex]; rw [← hS4]; exact hSC_res v_alt b₄ hb₄_lt)
    have hFromEx : ∀ z : ℕ, (z ∈ C_loop ∨ z = p_ex ∨ z = q_ex) →
        z < 4 * (n + 2) ∧ sameCircleFlat D' v_alt p_ex z = true := by
      intro z hz
      rcases hz with hzl | rfl | rfl
      · rcases hLoopSub z hzl with rfl | rfl | rfl | rfl
        · exact ⟨hb₁_lt, hc1⟩
        · exact ⟨hb₂_lt, hc2⟩
        · exact ⟨hb₃_lt, hc3⟩
        · exact ⟨hb₄_lt, hc4⟩
      · exact ⟨hp_ex_lt, hc0⟩
      · exact ⟨hq_ex_lt, hc5⟩
    have hClique : ∀ x : ℕ, (x ∈ C_loop ∨ x = p_ex ∨ x = q_ex) →
        ∀ y : ℕ, (y ∈ C_loop ∨ y = p_ex ∨ y = q_ex) →
          sameCircleFlat D' v_alt x y = true := by
      intro x hx y hy
      obtain ⟨hx_lt, hpx⟩ := hFromEx x hx
      obtain ⟨_, hpy⟩ := hFromEx y hy
      exact hSC_trans v_alt x p_ex y hx_lt (hSC_symm v_alt p_ex x hp_ex_lt hpx).2 hpy
    have hReach : ∀ p < 4 * (n + 2), ∃ q < 4 * n, sameCircleFlat D' v_alt p q = true := by
      intro p hp
      by_cases hp4 : p < 4 * n
      · exact ⟨p, hp4, hSC_refl v_alt p hp⟩
      · by_cases hpl : p ∈ C_loop
        · refine ⟨sigmaArcFlat D' p_ex, hExtArc p_ex hp_ex_ge hp_ex_lt hp_ex_not, ?_⟩
          exact hSC_trans v_alt p p_ex (sigmaArcFlat D' p_ex) hp
            (hClique p (Or.inl hpl) p_ex (Or.inr (Or.inl rfl)))
            (hSC_arc v_alt p_ex hp_ex_lt)
        · exact ⟨sigmaArcFlat D' p, hExtArc p (by omega) hp hpl, hSC_arc v_alt p hp⟩
    have hFwd : ∀ x₀ < 4 * (n + 2), x₀ ∉ C_loop →
        ∀ q : ℕ, sameCircleFlat D' v_lp x₀ q = true →
          q ∉ C_loop ∧ sameCircleFlat D' v_alt x₀ q = true := by
      intro x₀ hx₀ hx₀_not
      apply hSC_ind v_lp x₀ hx₀ (fun y => y ∉ C_loop ∧ sameCircleFlat D' v_alt x₀ y = true)
        ⟨hx₀_not, hSC_refl v_alt x₀ hx₀⟩
      intro y hy ⟨hy_not, hy_sc⟩
      refine ⟨⟨fun h => hy_not ((hC10 y hy).1.mpr h),
               hSC_trans v_alt x₀ y (sigmaArcFlat D' y) hx₀ hy_sc (hSC_arc v_alt y hy)⟩,
              ⟨fun h => hy_not ((hC10 y hy).2.mpr h), ?_⟩⟩
      by_cases hdiv : y / 4 ≠ r_x
      · rw [← hResDiff y hy hdiv]
        exact hSC_trans v_alt x₀ y (sigmaResFlat v_alt y) hx₀ hy_sc (hSC_res v_alt y hy)
      · push_neg at hdiv
        have hy_eq : 4 * r_x + y % 4 = y := by omega
        have hy_part := hPart4 (y % 4) (by omega)
        rw [hy_eq] at hy_part
        have hy_mem : y ∈ C_loop ∨ y = p_ex ∨ y = q_ex := hy_part
        have hres_mem : sigmaResFlat v_lp y ∈ C_loop ∨ sigmaResFlat v_lp y = p_ex ∨
            sigmaResFlat v_lp y = q_ex := by
          rcases hy_mem with hyl | rfl | rfl
          · exact False.elim (hy_not hyl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl (hRes_inv v_lp p_ex))
        exact hSC_trans v_alt x₀ y (sigmaResFlat v_lp y) hx₀ hy_sc
          (hClique y hy_mem (sigmaResFlat v_lp y) hres_mem)
    have hPairLp : ∀ u w : ℕ, (u = p_ex ∨ u = q_ex) → (w = p_ex ∨ w = q_ex) →
        sameCircleFlat D' v_lp u w = true := by
      have hpq : sameCircleFlat D' v_lp p_ex q_ex = true := hSC_res v_lp p_ex hp_ex_lt
      have hqp : sameCircleFlat D' v_lp q_ex p_ex = true :=
        (hSC_symm v_lp p_ex q_ex hp_ex_lt hpq).2
      intro u w hu hw
      rcases hu with hu1 | hu2 <;> rcases hw with hw1 | hw2
      · rw [hu1, hw1]; exact hSC_refl v_lp p_ex hp_ex_lt
      · rw [hu1, hw2]; exact hpq
      · rw [hu2, hw1]; exact hqp
      · rw [hu2, hw2]; exact hSC_refl v_lp q_ex hq_ex_lt
    have hBwd : ∀ x₀ < 4 * (n + 2), ∀ q : ℕ, sameCircleFlat D' v_alt x₀ q = true →
        sameCircleFlat D' v_lp (if x₀ ∈ C_loop then p_ex else x₀)
          (if q ∈ C_loop then p_ex else q) = true := by
      intro x₀ hx₀
      have hπx₀_lt : (if x₀ ∈ C_loop then p_ex else x₀) < 4 * (n + 2) := by
        split_ifs <;> assumption
      apply hSC_ind v_alt x₀ hx₀
        (fun y => sameCircleFlat D' v_lp (if x₀ ∈ C_loop then p_ex else x₀)
          (if y ∈ C_loop then p_ex else y) = true)
        (hSC_refl v_lp _ hπx₀_lt)
      intro y hy hy_sc
      refine ⟨?_, ?_⟩
      · apply hSC_trans v_lp _ (if y ∈ C_loop then p_ex else y) _ hπx₀_lt hy_sc
        by_cases hyl : y ∈ C_loop
        · have hal : sigmaArcFlat D' y ∈ C_loop := (hC10 y hy).1.mp hyl
          simp only [hyl, hal, ↓reduceIte]
          exact hSC_refl v_lp p_ex hp_ex_lt
        · have hal : sigmaArcFlat D' y ∉ C_loop := fun h => hyl ((hC10 y hy).1.mpr h)
          simp only [hyl, hal, ↓reduceIte]
          exact hSC_arc v_lp y hy
      · apply hSC_trans v_lp _ (if y ∈ C_loop then p_ex else y) _ hπx₀_lt hy_sc
        by_cases hdiv : y / 4 ≠ r_x
        · rw [hResDiff y hy hdiv]
          by_cases hyl : y ∈ C_loop
          · have hrl : sigmaResFlat v_lp y ∈ C_loop := (hC10 y hy).2.mp hyl
            simp only [hyl, hrl, ↓reduceIte]
            exact hSC_refl v_lp p_ex hp_ex_lt
          · have hrl : sigmaResFlat v_lp y ∉ C_loop := fun h => hyl ((hC10 y hy).2.mpr h)
            simp only [hyl, hrl, ↓reduceIte]
            exact hSC_res v_lp y hy
        · push_neg at hdiv
          have hy_eq : 4 * r_x + y % 4 = y := by omega
          have hy_part := hPart4 (y % 4) (by omega)
          rw [hy_eq] at hy_part
          let y' := sigmaResFlat v_alt y
          have hy'_div : y' / 4 = r_x := by rw [hRes_div4]; exact hdiv
          have hy'_eq : 4 * r_x + y' % 4 = y' := by omega
          have hy'_part := hPart4 (y' % 4) (by omega)
          rw [hy'_eq] at hy'_part
          have hπy : (if y ∈ C_loop then p_ex else y) = p_ex ∨
              (if y ∈ C_loop then p_ex else y) = q_ex := by
            by_cases hyl : y ∈ C_loop
            · simp [hyl]
            · simp only [hyl, ↓reduceIte]
              rcases hy_part with h | h | h
              · exact False.elim (hyl h)
              · exact Or.inl h
              · exact Or.inr h
          have hπy' : (if y' ∈ C_loop then p_ex else y') = p_ex ∨
              (if y' ∈ C_loop then p_ex else y') = q_ex := by
            by_cases hyl' : y' ∈ C_loop
            · simp [hyl']
            · simp only [hyl', ↓reduceIte]
              rcases hy'_part with h | h | h
              · exact False.elim (hyl' h)
              · exact Or.inl h
              · exact Or.inr h
          exact hPairLp _ _ hπy hπy'
    have hEq4n : ∀ p < 4 * n, ∀ q < 4 * n,
        sameCircleFlat D' v_alt p q = sameCircleFlat D' v_lp p q := by
      intro p hp q hq
      have hp_not : p ∉ C_loop := fun h => by have := (hC7 p h).1; omega
      have hq_not : q ∉ C_loop := fun h => by have := (hC7 q h).1; omega
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        have hb := hBwd p (by omega) q h
        simpa [hp_not, hq_not] using hb
      · intro h
        exact (hFwd p (by omega) hp_not q h).2
    exact ⟨hClique, hReach, hFwd, hBwd, hEq4n⟩

  
  set p_es := if r2SplitLoopIsC1 v then 4 * r_split + 1 else 4 * r_split
  have hSplitWit : ∃ b₁ b₂ b₃ b₄ : ℕ,
      r_split < n + 2 ∧
      4 * n ≤ p_es ∧ p_es < 4 * (n + 2) ∧ p_es ∉ C_loop ∧
      (if r2SplitLoopIsC1 v then 4 * r_split ∈ C_loop ∧ p_es = 4 * r_split + 1
       else 4 * r_split + 1 ∈ C_loop ∧ p_es = 4 * r_split) ∧
      (∀ j < 4, 4 * r_split + j ∈ C_loop ∨
        4 * r_split + j = p_es ∨ 4 * r_split + j = sigmaResFlat v_lp p_es) ∧
      (∀ k < 8, k / 4 ≠ r2SplitOff v →
        sigmaResFlat [false, false] k = sigmaResFlat (r2LoopBits v) k) ∧
      b₁ ∈ C_loop ∧ b₂ ∈ C_loop ∧ b₃ ∈ C_loop ∧ b₄ ∈ C_loop ∧
      (∀ x ∈ C_loop, x = b₁ ∨ x = b₂ ∨ x = b₃ ∨ x = b₄) ∧
      sigmaResFlat v_ff p_es = b₁ ∧
      sigmaArcFlat D' b₁ = b₂ ∧
      sigmaResFlat v_ff b₂ = b₃ ∧
      sigmaArcFlat D' b₃ = b₄ ∧
      sigmaResFlat v_ff b₄ = sigmaResFlat v_lp p_es := by
    dsimp only [p_es, r_split, C_loop, v_ff, v_lp]
    clear hExtArcK hExtArc hC7 hLpMinLoop hC8 hLp10 hLp21 hLp32 hLp03
      hLoopFwd hC10 hLpReachLoop hLoopChar hC9 hCollapse
      hMemLoop hLpBnd ha₁Bnd ha₂Bnd ha₃Bnd hLp01 hLp12 hLp23 hLp30
      p_es r_split r_merge lp p_em C_loop hC21 S₁ S₂ v_ff v_lp v_id v_tt
    cases v with
    | antiLeft =>
      rcases hArcD'_loc with ⟨hA0, _, _, hA5, _⟩
      dsimp only [r2SplitOff, r2SplitLoopIsC1, r2LoopList, r2LoopBits]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨4 * n + 5, 4 * n + 1, 4 * n, 4 * n + 6,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, trivial⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA5, ?_, hA0, ?_⟩
      · intro j hj
        have hps : sigmaResFlat (v₀ ++ [false, true]) (4 * (n + 1)) = 4 * n + 7 := by
          rw [(by omega : 4 * (n + 1) = 4 * n + 4), hRes_right]; rfl
        rw [hps]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [(by omega : 4 * (n + 1) = 4 * n + 4), hRes_right]; rfl
      · rw [hRes_right]; rfl
      · rw [(by omega : 4 * (n + 1) = 4 * n + 4), hRes_right, hRes_right]; rfl
    | antiRight =>
      rcases hArcD'_loc with ⟨_, _, _, _, _, hA4, hA3, _⟩
      dsimp only [r2SplitOff, r2SplitLoopIsC1, r2LoopList, r2LoopBits]
      simp only [↓reduceIte]
      refine ⟨4 * n + 4, 4 * n + 2, 4 * n + 3, 4 * n + 7,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, trivial⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA4, ?_, hA3, ?_⟩
      · intro j hj
        have hps : sigmaResFlat (v₀ ++ [false, true]) (4 * (n + 1) + 1) = 4 * n + 6 := by
          rw [(by omega : 4 * (n + 1) + 1 = 4 * n + 5), hRes_right]; rfl
        rw [hps]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [(by omega : 4 * (n + 1) + 1 = 4 * n + 5), hRes_right]; rfl
      · rw [hRes_right]; rfl
      · rw [(by omega : 4 * (n + 1) + 1 = 4 * n + 5), hRes_right, hRes_right]; rfl
    | coPosNeg =>
      rcases hArcD'_loc with ⟨_, _, hA1, _, _, hA4, _⟩
      dsimp only [r2SplitOff, r2SplitLoopIsC1, r2LoopList, r2LoopBits]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨4 * n + 1, 4 * n + 5, 4 * n + 4, 4 * n + 2,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        ⟨by simp, trivial⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA1, ?_, hA4, ?_⟩
      · intro j hj
        have hps : sigmaResFlat (v₀ ++ [true, false]) (4 * n) = 4 * n + 3 := by
          rw [hRes_right0]; rfl
        rw [hps]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [hRes_right0]; rfl
      · rw [hRes_right]; rfl
      · rw [hRes_right, hRes_right0]; rfl
    | coNegPos =>
      rcases hArcD'_loc with ⟨_, _, _, _, _, hA4, hA3, _⟩
      dsimp only [r2SplitOff, r2SplitLoopIsC1, r2LoopList, r2LoopBits]
      simp only [↓reduceIte]
      refine ⟨4 * n + 4, 4 * n + 2, 4 * n + 3, 4 * n + 7,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, trivial⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA4, ?_, hA3, ?_⟩
      · intro j hj
        have hps : sigmaResFlat (v₀ ++ [false, true]) (4 * (n + 1) + 1) = 4 * n + 6 := by
          rw [(by omega : 4 * (n + 1) + 1 = 4 * n + 5), hRes_right]; rfl
        rw [hps]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [(by omega : 4 * (n + 1) + 1 = 4 * n + 5), hRes_right]; rfl
      · rw [hRes_right]; rfl
      · rw [(by omega : 4 * (n + 1) + 1 = 4 * n + 5), hRes_right, hRes_right]; rfl

  obtain ⟨bs₁, bs₂, bs₃, bs₄, hr_split_lt, hp_es_ge, hp_es_lt, hp_es_not,
    hSplitBranch, hSplitPart4, hSplitResK, hbs₁, hbs₂, hbs₃, hbs₄, hSplitLoopSub,
    hSp0, hSp1, hSp2, hSp3, hSp4⟩ := hSplitWit

  have hSplitResDiff : ∀ p < 4 * (n + 2), p / 4 ≠ r_split →
      sigmaResFlat v_ff p = sigmaResFlat v_lp p := by
    intro p hp hne
    by_cases hp4 : p < 4 * n
    · rw [hRes_left [false, false] p hp4, hRes_left (r2LoopBits v) p hp4]
    · have hk : p - 4 * n < 8 := by omega
      have heq : 4 * n + (p - 4 * n) = p := by omega
      have hkdiv : (p - 4 * n) / 4 ≠ r2SplitOff v := by omega
      rw [← heq, hRes_right, hRes_right, hSplitResK (p - 4 * n) hk hkdiv]

  obtain ⟨hClique_ff, hC1, hFwd_ff, _hBwd_ff, hEq4n_ff⟩ :=
    hCollapse v_ff r_split p_es bs₁ bs₂ bs₃ bs₄ hr_split_lt hp_es_ge hp_es_lt hp_es_not
      hSplitPart4 hSplitResDiff hbs₁ hbs₂ hbs₃ hbs₄ hSplitLoopSub hSp0 hSp1 hSp2 hSp3 hSp4

  have hC11 : sameCircleFlat D' v_ff (4 * r_split) (4 * r_split + 2) = true := by
    have h0 := hSplitPart4 0 (by omega)
    have h2 := hSplitPart4 2 (by omega)
    simpa using hClique_ff (4 * r_split) (by simpa using h0) (4 * r_split + 2) h2

  have hC12 :
      let c1 := circleOfFlat D' v_lp (4 * r_split)
      let c2 := circleOfFlat D' v_lp (4 * r_split + 1)
      p_es ∉ C_loop ∧
      sigmaResFlat v_lp p_es ∉ C_loop ∧
      (∀ j < 4, 4 * r_split + j ∈ C_loop ∨
        4 * r_split + j = p_es ∨ 4 * r_split + j = sigmaResFlat v_lp p_es) ∧
      (if r2SplitLoopIsC1 v then
         (∀ q : ℕ, c1.contains q = C_loop.contains q) ∧
         (∀ q : ℕ, c2.contains q = true → q ∉ C_loop ∧ sameCircleFlat D' v_ff (4 * r_split) q = true)
       else
         (∀ q : ℕ, c2.contains q = C_loop.contains q) ∧
         (∀ q : ℕ, c1.contains q = true → q ∉ C_loop ∧ sameCircleFlat D' v_ff (4 * r_split) q = true)) := by
    refine ⟨hp_es_not, fun h => hp_es_not ((hC10 p_es hp_es_lt).2.mpr h), hSplitPart4, ?_⟩
    have h4rsp_mem : 4 * r_split ∈ C_loop ∨ 4 * r_split = p_es ∨
        4 * r_split = sigmaResFlat v_lp p_es := by
      simpa using hSplitPart4 0 (by omega)
    have h4rsp_es : sameCircleFlat D' v_ff (4 * r_split) p_es = true :=
      hClique_ff (4 * r_split) h4rsp_mem p_es (Or.inr (Or.inl rfl))
    by_cases hb : r2SplitLoopIsC1 v = true
    · rw [if_pos hb]
      rw [if_pos hb] at hSplitBranch
      rcases hSplitBranch with ⟨h0_in, hpes_eq⟩
      refine ⟨fun q => Bool.eq_iff_iff.mpr ((hLoopChar (4 * r_split) h0_in q).trans
        List.contains_iff_mem.symm), ?_⟩
      intro q hq
      have hpes_q : sameCircleFlat D' v_lp p_es q = true := by rw [hpes_eq]; exact hq
      obtain ⟨hq_not, hff_q⟩ := hFwd_ff p_es hp_es_lt hp_es_not q hpes_q
      exact ⟨hq_not, hSC_trans v_ff (4 * r_split) p_es q (by omega) h4rsp_es hff_q⟩
    · rw [if_neg hb]
      rw [if_neg hb] at hSplitBranch
      rcases hSplitBranch with ⟨h1_in, hpes_eq⟩
      refine ⟨fun q => Bool.eq_iff_iff.mpr ((hLoopChar (4 * r_split + 1) h1_in q).trans
        List.contains_iff_mem.symm), ?_⟩
      intro q hq
      have hpes_q : sameCircleFlat D' v_lp p_es q = true := by rw [hpes_eq]; exact hq
      obtain ⟨hq_not, hff_q⟩ := hFwd_ff p_es hp_es_lt hp_es_not q hpes_q
      rw [hpes_eq] at hff_q
      exact ⟨hq_not, hff_q⟩

  have hC3 : ∀ r ∈ circleRepsFlat D' v_ff, r < 4 * n := by
    intro r hr
    simp only [circleRepsFlat, List.mem_filter, List.mem_range, beq_iff_eq] at hr
    rcases hr with ⟨hr_lt, hfind⟩
    have hr_lt' : r < 4 * (n + 2) := by omega
    obtain ⟨q, hq_lt, hsc_rq⟩ := hC1 r hr_lt'
    have hlen_eq : 4 * D'.length = 4 * n + 8 := by omega
    rw [hlen_eq, List.range_add, List.find?_append] at hfind
    cases hfind1 : List.find? (fun x => sameCircleFlat D' v_ff r x) (List.range (4 * n)) with
    | none =>
      exfalso
      exact (List.find?_eq_none.mp hfind1) q (List.mem_range.mpr hq_lt) hsc_rq
    | some q₀ =>
      rw [hfind1] at hfind
      simp only [Option.some_or, Option.some.injEq] at hfind
      have hq₀_mem := List.mem_of_find?_eq_some hfind1
      rw [List.mem_range] at hq₀_mem
      omega

  have hC5 : circleRepsFlat D' v_lp = circleRepsFlat D' v_ff ++ [lp] := by
    apply (hProps.2.1 D' D' v_ff v_lp (4 * n) hWF_D' hWF_D' (by omega) (by omega)
      (fun p hp q hq => (hEq4n_ff p hp q hq).symm)
      (fun p _ hlt => hC1 p (by omega))).2 lp hLpBnd.1 (by omega)
    · intro q hq
      exact hLpMinLoop q ((hLoopChar lp hC8 q).mp hq)
    · intro p hge hlt hfalse
      have hp_not : p ∉ C_loop := by
        intro hpl
        have htrue := (hC9 p (by omega)).mp hpl
        rw [htrue] at hfalse
        cases hfalse
      exact ⟨sigmaArcFlat D' p, hExtArc p hge (by omega) hp_not, hSC_arc v_lp p (by omega)⟩

  
  have hMergeWit : ∃ b₁ b₂ b₃ b₄ : ℕ,
      r_merge < n + 2 ∧
      4 * n ≤ p_em ∧ p_em < 4 * (n + 2) ∧ p_em ∉ C_loop ∧
      ((4 * r_merge ∈ C_loop ∧ 4 * r_merge + 2 = p_em) ∨
       (4 * r_merge = p_em ∧ 4 * r_merge + 2 ∈ C_loop)) ∧
      (∀ j < 4, 4 * r_merge + j ∈ C_loop ∨
        4 * r_merge + j = p_em ∨ 4 * r_merge + j = sigmaResFlat v_lp p_em) ∧
      (∀ k < 8, k / 4 ≠ r2MergeOff v →
        sigmaResFlat [true, true] k = sigmaResFlat (r2LoopBits v) k) ∧
      b₁ ∈ C_loop ∧ b₂ ∈ C_loop ∧ b₃ ∈ C_loop ∧ b₄ ∈ C_loop ∧
      (∀ x ∈ C_loop, x = b₁ ∨ x = b₂ ∨ x = b₃ ∨ x = b₄) ∧
      sigmaResFlat v_tt p_em = b₁ ∧
      sigmaArcFlat D' b₁ = b₂ ∧
      sigmaResFlat v_tt b₂ = b₃ ∧
      sigmaArcFlat D' b₃ = b₄ ∧
      sigmaResFlat v_tt b₄ = sigmaResFlat v_lp p_em := by
    dsimp only [r_merge, p_em, C_loop, v_lp, v_tt]
    clear hExtArcK hExtArc hC7 hLpMinLoop hC8 hLp10 hLp21 hLp32 hLp03
      hLoopFwd hC10 hLpReachLoop hLoopChar hC9 hCollapse
      hMemLoop hLpBnd ha₁Bnd ha₂Bnd ha₃Bnd hLp01 hLp12 hLp23 hLp30
      hr_split_lt hp_es_ge hp_es_lt hp_es_not hSplitBranch hSplitPart4
      hSplitResK hbs₁ hbs₂ hbs₃ hbs₄ hSplitLoopSub hSp0 hSp1 hSp2 hSp3 hSp4
      hSplitResDiff hClique_ff hC1 hFwd_ff _hBwd_ff hEq4n_ff hC11 hC12 hC3 hC5
      p_es r_split r_merge lp p_em C_loop hC21 S₁ S₂ v_ff v_lp v_id v_tt
    cases v with
    | antiLeft =>
      rcases hArcD'_loc with ⟨_, hA6, hA1, _⟩
      dsimp only [r2MergeOff, r2EpMergeOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 1, 4 * n + 5, 4 * n + 6, 4 * n,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        Or.inl ⟨by simp, rfl⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA1, ?_, hA6, ?_⟩
      · intro j hj
        have hpm : sigmaResFlat (v₀ ++ [false, true]) (4 * n + 2) = 4 * n + 3 := by
          rw [hRes_right]; rfl
        rw [hpm]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · rw [hRes_right0, hRes_right]; rfl
    | antiRight =>
      rcases hArcD'_loc with ⟨_, _, _, _, _, hA4, hA3, _⟩
      dsimp only [r2MergeOff, r2EpMergeOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 3, 4 * n + 7, 4 * n + 4, 4 * n + 2,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        Or.inr ⟨rfl, by simp⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA3, ?_, hA4, ?_⟩
      · intro j hj
        have hpm : sigmaResFlat (v₀ ++ [false, true]) (4 * n + 0) = 4 * n + 1 := by
          rw [hRes_right]; rfl
        rw [hpm]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · rw [hRes_right, hRes_right]; rfl
    | coPosNeg =>
      rcases hArcD'_loc with ⟨_, _, _, hA5, hA2, _⟩
      dsimp only [r2MergeOff, r2EpMergeOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 5, 4 * n + 1, 4 * n + 2, 4 * n + 4,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        Or.inl ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA5, ?_, hA2, ?_⟩
      · intro j hj
        have hpm : sigmaResFlat (v₀ ++ [true, false]) (4 * n + 6) = 4 * n + 7 := by
          rw [hRes_right]; rfl
        rw [hpm]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · rw [hRes_right, hRes_right]; rfl
    | coNegPos =>
      rcases hArcD'_loc with ⟨_, _, _, _, _, hA4, hA3, _⟩
      dsimp only [r2MergeOff, r2EpMergeOff, r2LoopList, r2LoopBits]
      refine ⟨4 * n + 3, 4 * n + 7, 4 * n + 4, 4 * n + 2,
        by omega, by omega, by omega,
        by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        Or.inr ⟨rfl, by simp⟩,
        ?_, by decide,
        by simp, by simp, by simp, by simp,
        ?_, ?_, hA3, ?_, hA4, ?_⟩
      · intro j hj
        have hpm : sigmaResFlat (v₀ ++ [false, true]) (4 * n + 0) = 4 * n + 1 := by
          rw [hRes_right]; rfl
        rw [hpm]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto
      · rw [hRes_right]; rfl
      · rw [hRes_right]; rfl
      · rw [hRes_right, hRes_right]; rfl

  obtain ⟨bm₁, bm₂, bm₃, bm₄, hr_merge_lt, hp_em_ge, hC14, hC15,
    hC17, hC18, hMergeResK, hbm₁, hbm₂, hbm₃, hbm₄, hMergeLoopSub,
    hMg0, hMg1, hMg2, hMg3, hMg4⟩ := hMergeWit

  have hC16 : sigmaResFlat v_lp p_em ∉ C_loop :=
    fun h => hC15 ((hC10 p_em hC14).2.mpr h)

  have hC13 : sameCircleFlat D' v_lp (4 * r_merge) (4 * r_merge + 2) = false := by
    apply Bool.eq_false_iff.mpr
    intro hsc
    rcases hC17 with ⟨h0_in, h2_eq⟩ | ⟨h0_eq, h2_in⟩
    · have := (hLoopChar (4 * r_merge) h0_in (4 * r_merge + 2)).mp hsc
      rw [h2_eq] at this
      exact hC15 this
    · have hsym := (hSC_symm v_lp (4 * r_merge) (4 * r_merge + 2) (by omega) hsc).2
      have := (hLoopChar (4 * r_merge + 2) h2_in (4 * r_merge)).mp hsym
      rw [h0_eq] at this
      exact hC15 this

  have hMergeResDiff : ∀ p < 4 * (n + 2), p / 4 ≠ r_merge →
      sigmaResFlat v_tt p = sigmaResFlat v_lp p := by
    intro p hp hne
    by_cases hp4 : p < 4 * n
    · rw [hRes_left [true, true] p hp4, hRes_left (r2LoopBits v) p hp4]
    · have hk : p - 4 * n < 8 := by omega
      have heq : 4 * n + (p - 4 * n) = p := by omega
      have hkdiv : (p - 4 * n) / 4 ≠ r2MergeOff v := by omega
      rw [← heq, hRes_right, hRes_right, hMergeResK (p - 4 * n) hk hkdiv]

  obtain ⟨hClique_tt, hC2, _hFwd_tt, hBwd_tt, hEq4n_tt⟩ :=
    hCollapse v_tt r_merge p_em bm₁ bm₂ bm₃ bm₄ hr_merge_lt hp_em_ge hC14 hC15
      hC18 hMergeResDiff hbm₁ hbm₂ hbm₃ hbm₄ hMergeLoopSub hMg0 hMg1 hMg2 hMg3 hMg4

  have hC4 : circleRepsFlat D' v_tt = circleRepsFlat D' v_ff := by
    apply (hProps.2.1 D' D' v_ff v_tt (4 * n) hWF_D' hWF_D' (by omega) (by omega)
      (fun p hp q hq => (hEq4n_tt p hp q hq).trans (hEq4n_ff p hp q hq).symm)
      (fun p _ hlt => hC1 p (by omega))).1
    intro p _ hlt
    exact hC2 p (by omega)

  have hC19 :
      let cm := circleOfFlat D' v_tt (4 * r_merge)
      (∀ q ∈ C_loop, cm.contains q = true) ∧
      cm.contains p_em = true ∧
      (∀ j < 4, cm.contains (4 * r_merge + j) = true) ∧
      (∀ q : ℕ, cm.contains q = true → q ∈ C_loop ∨ sameCircleFlat D' v_lp p_em q = true) := by
    have h4rm_mem : 4 * r_merge ∈ C_loop ∨ 4 * r_merge = p_em ∨
        4 * r_merge = sigmaResFlat v_lp p_em := by
      simpa using hC18 0 (by omega)
    have hπ_rm : (if 4 * r_merge ∈ C_loop then p_em else 4 * r_merge) = p_em := by
      rcases hC17 with ⟨h0_in, _⟩ | ⟨h0_eq, _⟩
      · simp [h0_in]
      · simp [h0_eq, hC15]
    refine ⟨fun q hq => hClique_tt (4 * r_merge) h4rm_mem q (Or.inl hq),
            hClique_tt (4 * r_merge) h4rm_mem p_em (Or.inr (Or.inl rfl)),
            fun j hj => hClique_tt (4 * r_merge) h4rm_mem (4 * r_merge + j) (hC18 j hj),
            ?_⟩
    intro q hq
    by_cases hql : q ∈ C_loop
    · exact Or.inl hql
    · right
      have hb := hBwd_tt (4 * r_merge) (by omega) q hq
      rw [hπ_rm, if_neg hql] at hb
      exact hb

  
  have hC20 : ∀ k < 8, (4 * n + k ∈ S₁ ∧ 4 * n + k ∉ S₂) ∨ (4 * n + k ∈ S₂ ∧ 4 * n + k ∉ S₁) := by
    dsimp only [S₁, S₂]
    clear hExtArcK hExtArc hC7 hLpMinLoop hC8 hLp10 hLp21 hLp32 hLp03
      hLoopFwd hC10 hLpReachLoop hLoopChar hC9 hCollapse
      hMemLoop hLpBnd ha₁Bnd ha₂Bnd ha₃Bnd hLp01 hLp12 hLp23 hLp30
      hr_split_lt hp_es_ge hp_es_lt hp_es_not hSplitBranch hSplitPart4
      hSplitResK hbs₁ hbs₂ hbs₃ hbs₄ hSplitLoopSub hSp0 hSp1 hSp2 hSp3 hSp4
      hSplitResDiff hClique_ff hC1 hFwd_ff _hBwd_ff hEq4n_ff hC11 hC12 hC3 hC5
      hr_merge_lt hp_em_ge hC14 hC15 hC17 hC18 hMergeResK hbm₁ hbm₂ hbm₃ hbm₄
      hMergeLoopSub hMg0 hMg1 hMg2 hMg3 hMg4 hC16 hC13 hMergeResDiff hClique_tt hC2 _hFwd_tt
      hBwd_tt hEq4n_tt hC4 hC19
      p_es r_split r_merge lp p_em C_loop hC21 S₁ S₂ v_ff v_lp v_id v_tt
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases v <;> simp [r2IdS1List, r2IdS2List] <;> try omega

  have hStrandProps : ∀ (pExit pEnt : ℕ) (S : List ℕ) (s₀ s₁ s₂ s₃ : ℕ),
      pExit < 4 * n → pEnt < 4 * n →
      (4 * n ≤ s₀ ∧ s₀ < 4 * (n + 2)) →
      (4 * n ≤ s₁ ∧ s₁ < 4 * (n + 2)) →
      (4 * n ≤ s₂ ∧ s₂ < 4 * (n + 2)) →
      (4 * n ≤ s₃ ∧ s₃ < 4 * (n + 2)) →
      (∀ x : ℕ, x ∈ S ↔ x = s₀ ∨ x = s₁ ∨ x = s₂ ∨ x = s₃) →
      sigmaArcFlat D' pExit = s₀ →
      sigmaResFlat v_id s₀ = s₁ →
      sigmaArcFlat D' s₁ = s₂ →
      sigmaResFlat v_id s₂ = s₃ →
      sigmaArcFlat D' s₃ = pEnt →
      (∀ x ∈ S, 4 * n ≤ x ∧ x < 4 * (n + 2)) ∧
      (∀ x ∈ S, sigmaResFlat v_id x ∈ S) ∧
      (∀ x : ℕ, (x = pEnt ∨ x = pExit ∨ x ∈ S) →
        sigmaArcFlat D' x = pEnt ∨ sigmaArcFlat D' x = pExit ∨ sigmaArcFlat D' x ∈ S) ∧
      (∀ x ∈ S, sameCircleFlat D' v_id x pExit = true) ∧
      sameCircleFlat D' v_id pExit pEnt = true ∧
      sameCircleFlat D' v_id pEnt pExit = true ∧
      (∀ f : ℕ → Bool,
        (∀ p < 4 * (n + 2),
          f (sigmaArcFlat D' p) = f p ∧ f (sigmaResFlat v_id p) = f p) →
        (∀ x ∈ S, f x = f pExit) ∧ f pEnt = f pExit) := by
    intro pExit pEnt S s₀ s₁ s₂ s₃ hpEx hpEn hs₀ hs₁ hs₂ hs₃ hMemS
      hE0 hE1 hE2 hE3 hE4
    have hR0 : sigmaArcFlat D' s₀ = pExit := by rw [← hE0]; exact hArcD'_inv pExit (by omega)
    have hR1 : sigmaResFlat v_id s₁ = s₀ := by rw [← hE1]; exact hRes_inv v_id s₀
    have hR2 : sigmaArcFlat D' s₂ = s₁ := by rw [← hE2]; exact hArcD'_inv s₁ hs₁.2
    have hR3 : sigmaResFlat v_id s₃ = s₂ := by rw [← hE3]; exact hRes_inv v_id s₂
    have hR4 : sigmaArcFlat D' pEnt = s₃ := by rw [← hE4]; exact hArcD'_inv s₃ hs₃.2
    have hBnds : ∀ x ∈ S, 4 * n ≤ x ∧ x < 4 * (n + 2) := by
      intro x hx
      rcases (hMemS x).mp hx with rfl | rfl | rfl | rfl <;> assumption
    have hResCl : ∀ x ∈ S, sigmaResFlat v_id x ∈ S := by
      intro x hx
      rcases (hMemS x).mp hx with rfl | rfl | rfl | rfl
      · exact hE1 ▸ (hMemS s₁).mpr (Or.inr (Or.inl rfl))
      · exact hR1 ▸ (hMemS s₀).mpr (Or.inl rfl)
      · exact hE3 ▸ (hMemS s₃).mpr (Or.inr (Or.inr (Or.inr rfl)))
      · exact hR3 ▸ (hMemS s₂).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hArcCl : ∀ x : ℕ, (x = pEnt ∨ x = pExit ∨ x ∈ S) →
        sigmaArcFlat D' x = pEnt ∨ sigmaArcFlat D' x = pExit ∨ sigmaArcFlat D' x ∈ S := by
      intro x hx
      rcases hx with rfl | rfl | hxs
      · exact Or.inr (Or.inr (hR4 ▸ (hMemS s₃).mpr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (hE0 ▸ (hMemS s₀).mpr (Or.inl rfl)))
      · rcases (hMemS x).mp hxs with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl hR0)
        · exact Or.inr (Or.inr (hE2 ▸ (hMemS s₂).mpr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (hR2 ▸ (hMemS s₁).mpr (Or.inr (Or.inl rfl))))
        · exact Or.inl hE4
    have hpEx_lt : pExit < 4 * (n + 2) := by omega
    have hc0 : sameCircleFlat D' v_id pExit s₀ = true := hE0 ▸ hSC_arc v_id pExit hpEx_lt
    have hc1 : sameCircleFlat D' v_id pExit s₁ = true :=
      hSC_trans v_id pExit s₀ s₁ hpEx_lt hc0 (hE1 ▸ hSC_res v_id s₀ hs₀.2)
    have hc2 : sameCircleFlat D' v_id pExit s₂ = true :=
      hSC_trans v_id pExit s₁ s₂ hpEx_lt hc1 (hE2 ▸ hSC_arc v_id s₁ hs₁.2)
    have hc3 : sameCircleFlat D' v_id pExit s₃ = true :=
      hSC_trans v_id pExit s₂ s₃ hpEx_lt hc2 (hE3 ▸ hSC_res v_id s₂ hs₂.2)
    have hc4 : sameCircleFlat D' v_id pExit pEnt = true :=
      hSC_trans v_id pExit s₃ pEnt hpEx_lt hc3 (hE4 ▸ hSC_arc v_id s₃ hs₃.2)
    have hSC_S : ∀ x ∈ S, sameCircleFlat D' v_id x pExit = true := by
      intro x hx
      rcases (hMemS x).mp hx with hx0 | hx1 | hx2 | hx3
      · rw [hx0]; exact (hSC_symm v_id pExit s₀ hpEx_lt hc0).2
      · rw [hx1]; exact (hSC_symm v_id pExit s₁ hpEx_lt hc1).2
      · rw [hx2]; exact (hSC_symm v_id pExit s₂ hpEx_lt hc2).2
      · rw [hx3]; exact (hSC_symm v_id pExit s₃ hpEx_lt hc3).2
    have hConst : ∀ f : ℕ → Bool,
        (∀ p < 4 * (n + 2),
          f (sigmaArcFlat D' p) = f p ∧ f (sigmaResFlat v_id p) = f p) →
        (∀ x ∈ S, f x = f pExit) ∧ f pEnt = f pExit := by
      intro f hf
      have hf0 : f s₀ = f pExit := by rw [← hE0]; exact (hf pExit hpEx_lt).1
      have hf1 : f s₁ = f pExit := by rw [← hE1, (hf s₀ hs₀.2).2, hf0]
      have hf2 : f s₂ = f pExit := by rw [← hE2, (hf s₁ hs₁.2).1, hf1]
      have hf3 : f s₃ = f pExit := by rw [← hE3, (hf s₂ hs₂.2).2, hf2]
      have hf4 : f pEnt = f pExit := by rw [← hE4, (hf s₃ hs₃.2).1, hf3]
      refine ⟨?_, hf4⟩
      intro x hx
      rcases (hMemS x).mp hx with rfl | rfl | rfl | rfl <;> assumption
    exact ⟨hBnds, hResCl, hArcCl, hSC_S, hc4, (hSC_symm v_id pExit pEnt hpEx_lt hc4).2, hConst⟩

  have hIdWit : ∃ s₁₀ s₁₁ s₁₂ s₁₃ s₂₀ s₂₁ s₂₂ s₂₃ : ℕ,
      ((4 * n ≤ s₁₀ ∧ s₁₀ < 4 * (n + 2)) ∧
       (4 * n ≤ s₁₁ ∧ s₁₁ < 4 * (n + 2)) ∧
       (4 * n ≤ s₁₂ ∧ s₁₂ < 4 * (n + 2)) ∧
       (4 * n ≤ s₁₃ ∧ s₁₃ < 4 * (n + 2)) ∧
       (∀ x : ℕ, x ∈ S₁ ↔ x = s₁₀ ∨ x = s₁₁ ∨ x = s₁₂ ∨ x = s₁₃) ∧
       sigmaArcFlat D' pExit1 = s₁₀ ∧
       sigmaResFlat v_id s₁₀ = s₁₁ ∧
       sigmaArcFlat D' s₁₁ = s₁₂ ∧
       sigmaResFlat v_id s₁₂ = s₁₃ ∧
       sigmaArcFlat D' s₁₃ = pEnt1) ∧
      ((4 * n ≤ s₂₀ ∧ s₂₀ < 4 * (n + 2)) ∧
       (4 * n ≤ s₂₁ ∧ s₂₁ < 4 * (n + 2)) ∧
       (4 * n ≤ s₂₂ ∧ s₂₂ < 4 * (n + 2)) ∧
       (4 * n ≤ s₂₃ ∧ s₂₃ < 4 * (n + 2)) ∧
       (∀ x : ℕ, x ∈ S₂ ↔ x = s₂₀ ∨ x = s₂₁ ∨ x = s₂₂ ∨ x = s₂₃) ∧
       sigmaArcFlat D' pExit2 = s₂₀ ∧
       sigmaResFlat v_id s₂₀ = s₂₁ ∧
       sigmaArcFlat D' s₂₁ = s₂₂ ∧
       sigmaResFlat v_id s₂₂ = s₂₃ ∧
       sigmaArcFlat D' s₂₃ = pEnt2) := by
    dsimp only [S₁, S₂, v_id]
    clear hExtArcK hExtArc hC7 hLpMinLoop hC8 hLp10 hLp21 hLp32 hLp03
      hLoopFwd hC10 hLpReachLoop hLoopChar hC9 hCollapse
      hMemLoop hLpBnd ha₁Bnd ha₂Bnd ha₃Bnd hLp01 hLp12 hLp23 hLp30
      hr_split_lt hp_es_ge hp_es_lt hp_es_not hSplitBranch hSplitPart4
      hSplitResK hbs₁ hbs₂ hbs₃ hbs₄ hSplitLoopSub hSp0 hSp1 hSp2 hSp3 hSp4
      hSplitResDiff hClique_ff hC1 hFwd_ff _hBwd_ff hEq4n_ff hC11 hC12 hC3 hC5
      hr_merge_lt hp_em_ge hC14 hC15 hC17 hC18 hMergeResK hbm₁ hbm₂ hbm₃ hbm₄
      hMergeLoopSub hMg0 hMg1 hMg2 hMg3 hMg4 hC16 hC13 hMergeResDiff hClique_tt hC2 _hFwd_tt
      hBwd_tt hEq4n_tt hC4 hC19 hC20 hStrandProps
      p_es r_split r_merge lp p_em C_loop hC21 S₁ S₂ v_ff v_lp v_id v_tt
    cases v with
    | antiLeft =>
      rcases hArcD'_loc with ⟨hA0, _, _, hA5, hA2, _, _, hEx1, _, hEx2, hA7, _⟩
      refine ⟨4 * n + 3, 4 * n, 4 * n + 6, 4 * n + 7,
              4 * n + 4, 4 * n + 5, 4 * n + 1, 4 * n + 2,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx1, ?_, hA0, ?_, hA7⟩,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx2, ?_, hA5, ?_, hA2⟩⟩
      · intro x; simp only [r2IdS1List, List.mem_cons, List.not_mem_nil, or_false]; tauto
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · intro x; simp only [r2IdS2List, List.mem_cons, List.not_mem_nil, or_false]; tauto
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
    | antiRight =>
      rcases hArcD'_loc with ⟨_, hEx2, hA1, _, _, hA4, hA3, _, _, hEx1, hA6, _⟩
      refine ⟨4 * n + 5, 4 * n + 4, 4 * n + 2, 4 * n + 1,
              4 * n, 4 * n + 3, 4 * n + 7, 4 * n + 6,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx1, ?_, hA4, ?_, hA1⟩,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx2, ?_, hA3, ?_, hA6⟩⟩
      · intro x; simp only [r2IdS1List, List.mem_cons, List.not_mem_nil, or_false]; tauto
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · intro x; simp only [r2IdS2List, List.mem_cons, List.not_mem_nil, or_false]; tauto
      · dsimp only [r2IdBits]; rw [hRes_right0]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
    | coPosNeg =>
      rcases hArcD'_loc with ⟨_, hEx2, hA1, _, hA2, _, _, hEx1, hA6, _, hA7, _⟩
      refine ⟨4 * n + 3, 4 * n + 2, 4 * n + 4, 4 * n + 7,
              4 * n, 4 * n + 1, 4 * n + 5, 4 * n + 6,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx1, ?_, hA2, ?_, hA7⟩,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx2, ?_, hA1, ?_, hA6⟩⟩
      · intro x; simp only [r2IdS1List, List.mem_cons, List.not_mem_nil, or_false]; tauto
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · intro x; simp only [r2IdS2List, List.mem_cons, List.not_mem_nil, or_false]
      · dsimp only [r2IdBits]; rw [hRes_right0]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
    | coNegPos =>
      rcases hArcD'_loc with ⟨_, hEx2, _, hEx1, hA2, _, hA3, _, hA5, _, hA6, _⟩
      refine ⟨4 * n + 1, 4 * n + 2, 4 * n + 4, 4 * n + 5,
              4 * n, 4 * n + 3, 4 * n + 7, 4 * n + 6,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx1, ?_, hA2, ?_, hA5⟩,
              ⟨by omega, by omega, by omega, by omega, ?_, hEx2, ?_, hA3, ?_, hA6⟩⟩
      · intro x; simp only [r2IdS1List, List.mem_cons, List.not_mem_nil, or_false]
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl
      · intro x; simp only [r2IdS2List, List.mem_cons, List.not_mem_nil, or_false]; tauto
      · dsimp only [r2IdBits]; rw [hRes_right0]; rfl
      · dsimp only [r2IdBits]; rw [hRes_right]; rfl

  obtain ⟨s₁₀, s₁₁, s₁₂, s₁₃, s₂₀, s₂₁, s₂₂, s₂₃,
    ⟨hs₁₀, hs₁₁, hs₁₂, hs₁₃, hMemS₁, hId1_0, hId1_1, hId1_2, hId1_3, hId1_4⟩,
    ⟨hs₂₀, hs₂₁, hs₂₂, hs₂₃, hMemS₂, hId2_0, hId2_1, hId2_2, hId2_3, hId2_4⟩⟩ := hIdWit

  obtain ⟨hS₁_bnds, hS₁_res, hS₁_arc, hC23, hId_ex1_en1, hId_en1_ex1, hS₁_const⟩ :=
    hStrandProps pExit1 pEnt1 S₁ s₁₀ s₁₁ s₁₂ s₁₃ hpExit1_lt hpEnt1_lt
      hs₁₀ hs₁₁ hs₁₂ hs₁₃ hMemS₁ hId1_0 hId1_1 hId1_2 hId1_3 hId1_4
  obtain ⟨hS₂_bnds, hS₂_res, hS₂_arc, hC24, hId_ex2_en2, hId_en2_ex2, hS₂_const⟩ :=
    hStrandProps pExit2 pEnt2 S₂ s₂₀ s₂₁ s₂₂ s₂₃ hpExit2_lt hpEnt2_lt
      hs₂₀ hs₂₁ hs₂₂ hs₂₃ hMemS₂ hId2_0 hId2_1 hId2_2 hId2_3 hId2_4

  let π_id : ℕ → ℕ := fun p =>
    if p < 4 * n then p else if p ∈ S₁ then pExit1 else pExit2

  have hπ_id_lt : ∀ p : ℕ, π_id p < 4 * n := by
    intro p
    dsimp only [π_id]
    split_ifs with h1 _
    · exact h1
    · exact hpExit1_lt
    · exact hpExit2_lt

  have hS₂_not_S₁ : ∀ x ∈ S₂, x ∉ S₁ := by
    intro x hx
    obtain ⟨hge, hlt⟩ := hS₂_bnds x hx
    have hk : x - 4 * n < 8 := by omega
    have heq : 4 * n + (x - 4 * n) = x := by omega
    have hpart := hC20 (x - 4 * n) hk
    rw [heq] at hpart
    rcases hpart with ⟨_, hnot2⟩ | ⟨_, hnot1⟩
    · exact False.elim (hnot2 hx)
    · exact hnot1

  have hπ_id_res : ∀ p < 4 * (n + 2),
      π_id (sigmaResFlat v_id p) = π_id p ∨
      π_id (sigmaResFlat v_id p) = sigmaResFlat v₀ (π_id p) := by
    intro p hp
    by_cases hp4 : p < 4 * n
    · right
      have hr : sigmaResFlat v_id p = sigmaResFlat v₀ p := hRes_left (r2IdBits v) p hp4
      have hr_lt : sigmaResFlat v₀ p < 4 * n := hRes_lt_D v₀ p hp4
      dsimp only [π_id]
      rw [hr, if_pos hr_lt, if_pos hp4]
    · left
      have hk : p - 4 * n < 8 := by omega
      have heq : 4 * n + (p - 4 * n) = p := by omega
      have hpart := hC20 (p - 4 * n) hk
      rw [heq] at hpart
      rcases hpart with ⟨hp1, _⟩ | ⟨hp2, hp_not1⟩
      · have hr1 : sigmaResFlat v_id p ∈ S₁ := hS₁_res p hp1
        have hr_not4 : ¬ sigmaResFlat v_id p < 4 * n := by
          have := (hS₁_bnds _ hr1).1; omega
        dsimp only [π_id]
        simp [hp4, hp1, hr_not4, hr1]
      · have hr2 : sigmaResFlat v_id p ∈ S₂ := hS₂_res p hp2
        have hr_not1 : sigmaResFlat v_id p ∉ S₁ := hS₂_not_S₁ _ hr2
        have hr_not4 : ¬ sigmaResFlat v_id p < 4 * n := by
          have := (hS₂_bnds _ hr2).1; omega
        dsimp only [π_id]
        simp [hp4, hp_not1, hr_not4, hr_not1]

  have hπ_id_S1 : ∀ x : ℕ, (x = pEnt1 ∨ x = pExit1 ∨ x ∈ S₁) →
      π_id x = pEnt1 ∨ π_id x = pExit1 := by
    intro x hx
    rcases hx with rfl | rfl | hxs
    · left; dsimp only [π_id]; rw [if_pos hpEnt1_lt]
    · right; dsimp only [π_id]; rw [if_pos hpExit1_lt]
    · right
      have hnot4 : ¬ x < 4 * n := by have := (hS₁_bnds x hxs).1; omega
      dsimp only [π_id]; simp [hnot4, hxs]

  have hπ_id_S2 : ∀ x : ℕ, (x = pEnt2 ∨ x = pExit2 ∨ x ∈ S₂) →
      π_id x = pEnt2 ∨ π_id x = pExit2 := by
    intro x hx
    rcases hx with rfl | rfl | hxs
    · left; dsimp only [π_id]; rw [if_pos hpEnt2_lt]
    · right; dsimp only [π_id]; rw [if_pos hpExit2_lt]
    · right
      have hnot4 : ¬ x < 4 * n := by have := (hS₂_bnds x hxs).1; omega
      have hnot1 : x ∉ S₁ := hS₂_not_S₁ x hxs
      dsimp only [π_id]; simp [hnot4, hnot1]

  have hπ_id_arc : ∀ p < 4 * (n + 2),
      π_id (sigmaArcFlat D' p) = π_id p ∨
      π_id (sigmaArcFlat D' p) = sigmaArcFlat D (π_id p) := by
    intro p hp
    by_cases h1 : p = pEnt1 ∨ p = pExit1 ∨ p ∈ S₁
    · have ha1 := hS₁_arc p h1
      rcases hπ_id_S1 p h1 with hp_eq | hp_eq <;>
      rcases hπ_id_S1 (sigmaArcFlat D' p) ha1 with ha_eq | ha_eq <;>
      rw [hp_eq, ha_eq]
      · exact Or.inl rfl
      · exact Or.inr hArcD_ent1.symm
      · exact Or.inr hArcD_exit1.symm
      · exact Or.inl rfl
    · by_cases h2 : p = pEnt2 ∨ p = pExit2 ∨ p ∈ S₂
      · have ha2 := hS₂_arc p h2
        rcases hπ_id_S2 p h2 with hp_eq | hp_eq <;>
        rcases hπ_id_S2 (sigmaArcFlat D' p) ha2 with ha_eq | ha_eq <;>
        rw [hp_eq, ha_eq]
        · exact Or.inl rfl
        · exact Or.inr hArcD_ent2.symm
        · exact Or.inr hArcD_exit2.symm
        · exact Or.inl rfl
      · have hp4 : p < 4 * n := by
          by_contra hge
          have hk : p - 4 * n < 8 := by omega
          have heq : 4 * n + (p - 4 * n) = p := by omega
          have hpart := hC20 (p - 4 * n) hk
          rw [heq] at hpart
          rcases hpart with ⟨hs1, _⟩ | ⟨hs2, _⟩
          · exact h1 (Or.inr (Or.inr hs1))
          · exact h2 (Or.inr (Or.inr hs2))
        have hnot4 : p ∉ [pEnt1, pExit1, pEnt2, pExit2] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl | rfl)
          · exact h1 (Or.inl rfl)
          · exact h1 (Or.inr (Or.inl rfl))
          · exact h2 (Or.inl rfl)
          · exact h2 (Or.inr (Or.inl rfl))
        right
        have ha_eq := hArcD'_ext p hp4 hnot4
        have ha_lt := hArcD_lt p hp4
        dsimp only [π_id]
        rw [ha_eq, if_pos ha_lt, if_pos hp4]

  have hC22 : ∀ p < 4 * n, ∀ q < 4 * n,
      sameCircleFlat D' v_id p q = sameCircleFlat D v₀ p q := by
    intro p hp q hq
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have hInd := hSC_ind v_id p (by omega)
        (fun y => sameCircleFlat D v₀ (π_id p) (π_id y) = true)
        (hCircProps_D v₀ (π_id p) (hπ_id_lt p)).1
        (fun y hy hy_sc => by
          refine ⟨?_, ?_⟩
          · rcases hπ_id_arc y hy with heq | heq
            · rwa [heq]
            · rw [heq]
              exact (hCircProps_D v₀ (π_id p) (hπ_id_lt p)).2.2.2.2.1
                (π_id y) (sigmaArcFlat D (π_id y)) hy_sc
                (hCircProps_D v₀ (π_id y) (hπ_id_lt y)).2.1
          · rcases hπ_id_res y hy with heq | heq
            · rwa [heq]
            · rw [heq]
              exact (hCircProps_D v₀ (π_id p) (hπ_id_lt p)).2.2.2.2.1
                (π_id y) (sigmaResFlat v₀ (π_id y)) hy_sc
                (hCircProps_D v₀ (π_id y) (hπ_id_lt y)).2.2.1)
        q h
      dsimp only [π_id] at hInd
      rwa [if_pos hp, if_pos hq] at hInd
    · intro h
      exact (hCircProps_D v₀ p hp).2.2.2.2.2
        (fun y => sameCircleFlat D' v_id p y = true)
        (hSC_refl v_id p (by omega))
        (fun y hy hy_sc => by
          refine ⟨?_, ?_⟩
          · apply hSC_trans v_id p y (sigmaArcFlat D y) (by omega) hy_sc
            by_cases hmem : y ∈ [pEnt1, pExit1, pEnt2, pExit2]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl
              · rw [hDefEx1]; exact hId_en1_ex1
              · rw [hArcD_exit1]; exact hId_ex1_en1
              · rw [hDefEx2]; exact hId_en2_ex2
              · rw [hArcD_exit2]; exact hId_ex2_en2
            · rw [← hArcD'_ext y hy hmem]
              exact hSC_arc v_id y (by omega)
          · rw [← hRes_left (r2IdBits v) y hy]
            exact hSC_trans v_id p y (sigmaResFlat v_id y) (by omega) hy_sc
              (hSC_res v_id y (by omega)))
        q h

  have hC6 : circleRepsFlat D' v_id = circleRepsFlat D v₀ := by
    apply (hProps.2.1 D D' v₀ v_id (4 * n) hWF_D hWF_D' (le_rfl) (by omega) hC22
      (fun p hge hlt => by change p < 4 * n at hlt; omega)).1
    intro p hge hlt
    have hk : p - 4 * n < 8 := by omega
    have heq : 4 * n + (p - 4 * n) = p := by omega
    have hpart := hC20 (p - 4 * n) hk
    rw [heq] at hpart
    rcases hpart with ⟨hp1, _⟩ | ⟨hp2, _⟩
    · exact ⟨pExit1, hpExit1_lt, hC23 p hp1⟩
    · exact ⟨pExit2, hpExit2_lt, hC24 p hp2⟩

  have hC27 : ∀ cPort' : ℕ → Bool,
      (∀ p < 4 * (n + 2),
        cPort' (sigmaArcFlat D' p) = cPort' p ∧ cPort' (sigmaResFlat v_id p) = cPort' p) →
      ∀ p < 4 * n, cPort' (sigmaArcFlat D p) = cPort' p ∧ cPort' (sigmaResFlat v₀ p) = cPort' p := by
    intro cPort' hc p hp
    have h1 := (hS₁_const cPort' hc).2
    have h2 := (hS₂_const cPort' hc).2
    refine ⟨?_, ?_⟩
    · by_cases hmem : p ∈ [pEnt1, pExit1, pEnt2, pExit2]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · rw [hDefEx1, h1]
        · rw [hArcD_exit1, h1]
        · rw [hDefEx2, h2]
        · rw [hArcD_exit2, h2]
      · rw [← hArcD'_ext p hp hmem]
        exact (hc p (by omega)).1
    · rw [← hRes_left (r2IdBits v) p hp]
      exact (hc p (by omega)).2

  have hC28 : ∀ cPort₀ : ℕ → Bool,
      (∀ p < 4 * n,
        cPort₀ (sigmaArcFlat D p) = cPort₀ p ∧ cPort₀ (sigmaResFlat v₀ p) = cPort₀ p) →
      let cPort' := fun p =>
        if p < 4 * n then cPort₀ p else if p ∈ S₁ then cPort₀ pExit1 else cPort₀ pExit2
      ∀ p < 4 * (n + 2),
        cPort' (sigmaArcFlat D' p) = cPort' p ∧ cPort' (sigmaResFlat v_id p) = cPort' p := by
    intro cPort₀ hc₀ cPort' p hp
    have hcomp : ∀ x : ℕ, cPort' x = cPort₀ (π_id x) := by
      intro x
      dsimp only [cPort', π_id]
      split_ifs <;> rfl
    rw [hcomp (sigmaArcFlat D' p), hcomp (sigmaResFlat v_id p), hcomp p]
    refine ⟨?_, ?_⟩
    · rcases hπ_id_arc p hp with heq | heq
      · rw [heq]
      · rw [heq, (hc₀ (π_id p) (hπ_id_lt p)).1]
    · rcases hπ_id_res p hp with heq | heq
      · rw [heq]
      · rw [heq, (hc₀ (π_id p) (hπ_id_lt p)).2]

  have hIdBitsLen : (r2IdBits v).length = 2 := by cases v <;> rfl
  have hIdSufLen : ∀ b₁ b₂ : Bool, (r2IdSuf v b₁ b₂).length = 8 := by
    intro b₁ b₂; cases v <;> rfl

  have hC25 : ∀ fp₀ : List Bool, isValidLeeGen D (v₀, fp₀) = true →
      isValidLeeGen D'
        (v_id, fp₀ ++ r2IdSuf v (fp₀.getD pExit1 false) (fp₀.getD pExit2 false)) = true := by
    intro fp₀ hval
    rw [hValidLee_iff] at hval ⊢
    rcases hval with ⟨_, hfp₀_len, hfp₀_inv⟩
    change fp₀.length = 4 * n at hfp₀_len
    let b₁ := fp₀.getD pExit1 false
    let b₂ := fp₀.getD pExit2 false
    let suf := r2IdSuf v b₁ b₂
    let fp' := fp₀ ++ suf
    let cPort₀ : ℕ → Bool := fun p => fp₀.getD p false
    let cPort' : ℕ → Bool := fun p =>
      if p < 4 * n then cPort₀ p else if p ∈ S₁ then cPort₀ pExit1 else cPort₀ pExit2
    have hc' := hC28 cPort₀ hfp₀_inv
    have hfp'_eq : ∀ q < 4 * (n + 2), fp'.getD q false = cPort' q := by
      intro q hq
      by_cases hq4 : q < 4 * n
      · dsimp only [fp', cPort', cPort₀]
        rw [List.getD_append fp₀ suf false q (by omega), if_pos hq4]
      · have hk : q - 4 * n < 8 := by omega
        have heq : 4 * n + (q - 4 * n) = q := by omega
        dsimp only [fp', cPort', cPort₀, suf, b₁, b₂]
        rw [List.getD_append_right fp₀ (r2IdSuf v _ _) false q (by omega), if_neg hq4]
        have hsub : q - fp₀.length = q - 4 * n := by omega
        rw [hsub, hC21 _ _ (q - 4 * n) hk, heq]
    refine ⟨?_, ?_, ?_⟩
    · simp [v_id, hv₀_eq, hIdBitsLen, hLenD']
    · simp [fp', suf, hfp₀_len, hIdSufLen, hLenD']; omega
    · intro p hp
      have hp' : p < 4 * (n + 2) := by omega
      rw [hfp'_eq (sigmaArcFlat D' p) (hArcD'_lt p hp'),
          hfp'_eq (sigmaResFlat v_id p) (hRes_lt_D' v_id p hp'),
          hfp'_eq p hp']
      exact hc' p hp'

  have hC26 : ∀ fp' : List Bool, isValidLeeGen D' (v_id, fp') = true →
      isValidLeeGen D (v₀, fp'.take (4 * n)) = true ∧
      fp' = fp'.take (4 * n) ++ r2IdSuf v (fp'.getD pExit1 false) (fp'.getD pExit2 false) := by
    intro fp' hval'
    rw [hValidLee_iff] at hval'
    rcases hval' with ⟨_, hfp'_len, hfp'_inv⟩
    have hfp'_len_eq : fp'.length = 4 * (n + 2) := by omega
    let f : ℕ → Bool := fun p => fp'.getD p false
    have hf_inv : ∀ p < 4 * (n + 2),
        f (sigmaArcFlat D' p) = f p ∧ f (sigmaResFlat v_id p) = f p :=
      fun p hp => hfp'_inv p (by omega)
    have hf_D := hC27 f hf_inv
    have htake_getD : ∀ q < 4 * n, (fp'.take (4 * n)).getD q false = f q := by
      intro q hq
      dsimp only [f]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq]
    refine ⟨?_, ?_⟩
    · rw [hValidLee_iff]
      refine ⟨hv₀_eq, by simp [hfp'_len_eq]; omega, ?_⟩
      intro p hp
      have hp' : p < 4 * n := hp
      rw [htake_getD (sigmaArcFlat D p) (hArcD_lt p hp'),
          htake_getD (sigmaResFlat v₀ p) (hRes_lt_D v₀ p hp'),
          htake_getD p hp']
      exact hf_D p hp'
    · have hdrop_eq : fp'.drop (4 * n) =
          r2IdSuf v (fp'.getD pExit1 false) (fp'.getD pExit2 false) := by
        have hlen_drop : (fp'.drop (4 * n)).length =
            (r2IdSuf v (fp'.getD pExit1 false) (fp'.getD pExit2 false)).length := by
          simp [hfp'_len_eq, hIdSufLen]; omega
        apply List.ext_getElem hlen_drop
        intro k hk1 hk2
        have hk8 : k < 8 := by rw [hIdSufLen] at hk2; exact hk2
        rw [List.getElem_drop, ← List.getD_eq_getElem fp' false (by omega),
            ← List.getD_eq_getElem (r2IdSuf v _ _) false hk2, hC21 _ _ k hk8]
        rcases hC20 k hk8 with ⟨hk_s1, _⟩ | ⟨hk_s2, hk_not_s1⟩
        · rw [if_pos hk_s1]
          exact (hS₁_const f hf_inv).1 (4 * n + k) hk_s1
        · rw [if_neg hk_not_s1]
          exact (hS₂_const f hf_inv).1 (4 * n + k) hk_s2
      rw [← hdrop_eq, List.take_append_drop]

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12,
    hC13, hC14, hC15, hC16, hC17, hC18, hC19, hC20, hC21, hC22, hC23, hC24,
    hC25, hC26, hC27, hC28⟩


theorem r2_two_step_pivots_and_ext_color (M M' : CheckerboardLink) (v : R2Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hProps : DiagramCircleAndStateProps)
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv)
    (hCircle : R2BigonCircleSpec M M' v) :
    let n := M.crossings.length
    let extP := List.range (4 * n)
    let C₀ := linkComplexOf M'
    let piv₁ := r2Piv1 M'.crossings n v
    let C₁ := gaussRedComplex C₀ piv₁
    let piv₂ := r2Piv2 M'.crossings n v
    let C₂ := gaussRedComplex C₁ piv₂
    ValidBlockPivot C₀ piv₁ ∧
    PivotPreservesExtColor M' C₀ extP piv₁ ∧
    ValidBlockPivot C₁ piv₂ ∧
    PivotPreservesExtColor M' C₁ extP piv₂ ∧
    (∀ g : LinkLeeGen,
      C₂.gens.contains g = true ↔ C₀.gens.contains g = true ∧ g.1.drop n = r2IdBits v) ∧
    (∀ g : LinkLeeGen, C₂.gens.contains g = true →
      C₂.diff (deltaLeeGen g) = inGenList C₂.gens (C₀.diff (deltaLeeGen g))) :=
by
  intro n extP C₀ piv₁ C₁ piv₂ C₂
  let D' := M'.crossings
  let r_split := n + r2SplitOff v
  let r_merge := n + r2MergeOff v
  let lp := 4 * n + r2LpOff v
  let p_em := 4 * n + r2EpMergeOff v
  let C_loop := r2LoopList n v

  
  
  
  have hD'_len : D'.length = n + 2 := hCircle.1
  have hWF : IsWellFormedDiagram D' := by
    rcases hM'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · change D'.length = 0 at h0; omega
    · exact hwf
  have hValC₀ : IsValidFilteredComplex C₀ := (hLeeValid M' hM').1
  have hC₀_gens : ∀ g : LinkLeeGen,
      C₀.gens.contains g = true ↔
        isValidLeeGen D' (g.1, g.2.1) = true ∧ g.2.2.length = M'.numFree :=
    (hProps.2.2 M' hM' (by change 1 ≤ D'.length; omega)).2.1

  have h_valid_iff : ∀ (w fp : List Bool),
      isValidLeeGen D' (w, fp) = true ↔
        w.length = n + 2 ∧ fp.length = 4 * (n + 2) ∧
        ∀ p < 4 * (n + 2),
          fp.getD (sigmaArcFlat D' p) false = fp.getD p false ∧
          fp.getD (sigmaResFlat w p) false = fp.getD p false := by
    intro w fp
    unfold isValidLeeGen
    change ((w.length == D'.length) && (fp.length == 4 * D'.length) &&
      (List.range (4 * D'.length)).all _) = true ↔ _
    rw [hD'_len]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, and_assoc]

  have h_arc_lt : ∀ p < 4 * (n + 2), sigmaArcFlat D' p < 4 * (n + 2) := by
    intro p hp
    have h1 := (hProps.1 D' hWF).1 p (by rw [hD'_len]; exact hp)
    rw [hD'_len] at h1
    exact h1.1

  have h_res_bounds : ∀ (w : List Bool) (p : ℕ),
      4 * (p / 4) ≤ sigmaResFlat w p ∧ sigmaResFlat w p < 4 * (p / 4) + 4 := by
    intro w p
    have hm_cases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hm_cases with hm | hm | hm | hm <;>
      (cases hw : w.getD (p / 4) false <;>
        simp only [sigmaResFlat, hm, hw, Bool.false_eq_true, ↓reduceIte] <;> omega)

  have h_res_div : ∀ (w : List Bool) (p : ℕ), (sigmaResFlat w p) / 4 = p / 4 := by
    intro w p
    have hb := h_res_bounds w p
    omega

  have h_res_lt : ∀ (w : List Bool) (p : ℕ), p < 4 * (n + 2) → sigmaResFlat w p < 4 * (n + 2) := by
    intro w p hp
    have hb := h_res_bounds w p
    omega

  have h_res_congr : ∀ (w₁ w₂ : List Bool) (p : ℕ),
      w₁.getD (p / 4) false = w₂.getD (p / 4) false →
      sigmaResFlat w₁ p = sigmaResFlat w₂ p := by
    intro w₁ w₂ p heq
    simp only [sigmaResFlat, heq]

  have h_res_false_0 : ∀ (w : List Bool) (r : ℕ),
      w.getD r false = false → sigmaResFlat w (4 * r) = 4 * r + 1 := by
    intro w r hw
    have hdiv : (4 * r) / 4 = r := by omega
    have hmod : (4 * r) % 4 = 0 := by omega
    simp only [sigmaResFlat, hdiv, hmod, hw, Bool.false_eq_true, ↓reduceIte]

  have h_res_false_2 : ∀ (w : List Bool) (r : ℕ),
      w.getD r false = false → sigmaResFlat w (4 * r + 2) = 4 * r + 3 := by
    intro w r hw
    have hdiv : (4 * r + 2) / 4 = r := by omega
    have hmod : (4 * r + 2) % 4 = 2 := by omega
    simp only [sigmaResFlat, hdiv, hmod, hw, Bool.false_eq_true, ↓reduceIte]

  have h_same_symm : ∀ (w : List Bool) (p q : ℕ), p < 4 * (n + 2) →
      sameCircleFlat D' w p q = true →
      q < 4 * (n + 2) ∧ sameCircleFlat D' w q p = true := by
    intro w p q hp hsc
    have h2 := ((hProps.1 D' hWF).2 w p (by rw [hD'_len]; exact hp)).2.2.2.1 q hsc
    rw [hD'_len] at h2
    exact h2

  have h_circle_const : ∀ (w : List Bool) (φ : ℕ → Bool),
      (∀ x < 4 * (n + 2), φ (sigmaArcFlat D' x) = φ x ∧ φ (sigmaResFlat w x) = φ x) →
      ∀ p < 4 * (n + 2), ∀ q : ℕ, sameCircleFlat D' w p q = true → φ q = φ p := by
    intro w φ hφ p hp q hsc
    have hind := ((hProps.1 D' hWF).2 w p (by rw [hD'_len]; exact hp)).2.2.2.2.2
      (fun x => φ x = φ p) rfl
    apply hind _ q hsc
    intro x hx hpx
    rw [hD'_len] at hx
    exact ⟨(hφ x hx).1.trans hpx, (hφ x hx).2.trans hpx⟩

  have h_fp_const : ∀ (w fp : List Bool), isValidLeeGen D' (w, fp) = true →
      ∀ p < 4 * (n + 2), ∀ q : ℕ, sameCircleFlat D' w p q = true →
        fp.getD q false = fp.getD p false := by
    intro w fp hval p hp q hsc
    exact h_circle_const w (fun x => fp.getD x false) ((h_valid_iff w fp).mp hval).2.2 p hp q hsc

  have h_set_len : ∀ (C : List ℕ) (b : Bool) (f : List Bool),
      (setCircleLabelFlat (n + 2) C b f).length = 4 * (n + 2) := by
    intro C b f
    simp [setCircleLabelFlat]

  have h_set_getD : ∀ (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ), p < 4 * (n + 2) →
      (setCircleLabelFlat (n + 2) C b f).getD p false =
        if C.contains p then b else f.getD p false := by
    intro C b f p hp
    unfold setCircleLabelFlat
    rw [List.getD_eq_getElem _ false (by simp [hp])]
    simp

  have h_bool_list_ext : ∀ (f₁ f₂ : List Bool),
      f₁.length = 4 * (n + 2) → f₂.length = 4 * (n + 2) →
      (∀ p < 4 * (n + 2), f₁.getD p false = f₂.getD p false) → f₁ = f₂ := by
    intro f₁ f₂ h₁ h₂ heq
    apply List.ext_getElem (h₁.trans h₂.symm)
    intro p hp₁ hp₂
    rw [← List.getD_eq_getElem f₁ false hp₁, ← List.getD_eq_getElem f₂ false hp₂]
    exact heq p (h₁ ▸ hp₁)

  have h_split_off_lt : ∀ v' : R2Variant, r2SplitOff v' < 2 := by intro v'; cases v' <;> decide
  have h_merge_off_lt : ∀ v' : R2Variant, r2MergeOff v' < 2 := by intro v'; cases v' <;> decide
  have h_lpoff_lt : ∀ v' : R2Variant, r2LpOff v' < 8 := by intro v'; cases v' <;> decide
  have h_rsplit_lt : r_split < n + 2 := by have := h_split_off_lt v; dsimp [r_split]; omega
  have h_rmerge_lt : r_merge < n + 2 := by have := h_merge_off_lt v; dsimp [r_merge]; omega
  have h_lp_lt : lp < 4 * (n + 2) := by have := h_lpoff_lt v; dsimp [lp]; omega

  have h_tail_cases_gen : ∀ (v' : R2Variant) (t : List Bool), t.length = 2 →
      t = [false, false] ∨ t = r2LoopBits v' ∨ t = r2IdBits v' ∨ t = [true, true] := by
    intro v' t ht
    rcases t with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩
    · simp at ht
    · simp at ht
    · cases v' <;> cases b₁ <;> cases b₂ <;> decide
    · simp at ht
  have h_tail_cases := h_tail_cases_gen v

  have h_lp_bits_len : (r2LoopBits v).length = 2 :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, (r2LoopBits v').length = 2) v
  have h_lp_ne_ff : r2LoopBits v ≠ [false, false] :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, r2LoopBits v' ≠ [false, false]) v
  have h_id_ne_ff : r2IdBits v ≠ [false, false] :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, r2IdBits v' ≠ [false, false]) v
  have h_tt_ne_ff : ([true, true] : List Bool) ≠ [false, false] := by decide
  have h_id_ne_lp : r2IdBits v ≠ r2LoopBits v :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, r2IdBits v' ≠ r2LoopBits v') v
  have h_tt_ne_lp : ([true, true] : List Bool) ≠ r2LoopBits v :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, ([true, true] : List Bool) ≠ r2LoopBits v') v
  have h_tt_ne_id : ([true, true] : List Bool) ≠ r2IdBits v :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, ([true, true] : List Bool) ≠ r2IdBits v') v

  have h_set_ff_split : ([false, false] : List Bool).set (r2SplitOff v) true = r2LoopBits v :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, ([false, false] : List Bool).set (r2SplitOff v') true = r2LoopBits v') v
  have h_set_lp_merge : (r2LoopBits v).set (r2MergeOff v) true = [true, true] :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, (r2LoopBits v').set (r2MergeOff v') true = [true, true]) v
  have h_ff_get_split : ([false, false] : List Bool).getD (r2SplitOff v) false = false :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, ([false, false] : List Bool).getD (r2SplitOff v') false = false) v
  have h_lp_get_split : (r2LoopBits v).getD (r2SplitOff v) false = true :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, (r2LoopBits v').getD (r2SplitOff v') false = true) v
  have h_lp_get_merge : (r2LoopBits v).getD (r2MergeOff v) false = false :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, (r2LoopBits v').getD (r2MergeOff v') false = false) v
  have h_tt_get_merge : ([true, true] : List Bool).getD (r2MergeOff v) false = true :=
    (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, ([true, true] : List Bool).getD (r2MergeOff v') false = true) v

  have h_set_surv_flip_gen : ∀ (v' : R2Variant) (t : List Bool) (k : ℕ),
      (t = r2LoopBits v' ∨ t = r2IdBits v' ∨ t = [true, true]) →
      k < 2 → t.getD k false = false → t.set k true = [true, true] := by
    intro v' t k ht hk hget
    rcases k with _ | ⟨_ | k⟩
    · rcases ht with rfl | rfl | rfl <;> cases v' <;> revert hget <;> decide
    · rcases ht with rfl | rfl | rfl <;> cases v' <;> revert hget <;> decide
    · omega
  have h_set_surv_flip := h_set_surv_flip_gen v

  have h_getD_set_ne : ∀ (w : List Bool) (r s : ℕ) (b : Bool),
      r ≠ s → (w.set r b).getD s false = w.getD s false := by
    intro w r s b hne
    change (w.set r b)[s]?.getD false = w[s]?.getD false
    rw [List.getElem?_set, if_neg hne]

  have h_split_w : ∀ w : List Bool, w.length = n + 2 →
      (w.take n).length = n ∧ (w.drop n).length = 2 ∧ w = w.take n ++ w.drop n := by
    intro w hw
    refine ⟨by simp [hw], by simp [hw], (List.take_append_drop n w).symm⟩

  have h_append_set_right : ∀ (v₀ t : List Bool) (k : ℕ), v₀.length = n →
      (v₀ ++ t).set (n + k) true = v₀ ++ t.set k true := by
    intro v₀ t k hv₀
    rw [List.set_append_right _ _ (by omega)]
    have hsub : n + k - v₀.length = k := by omega
    rw [hsub]

  have h_append_getD_right : ∀ (v₀ t : List Bool) (k : ℕ), v₀.length = n →
      (v₀ ++ t).getD (n + k) false = t.getD k false := by
    intro v₀ t k hv₀
    rw [List.getD_append_right _ _ _ _ (by omega)]
    have hsub : n + k - v₀.length = k := by omega
    rw [hsub]

  have h_hom_step1 : ∀ v₀ : List Bool,
      leeHomGrading D' (v₀ ++ r2LoopBits v) = leeHomGrading D' (v₀ ++ [false, false]) + 1 := by
    intro v₀
    unfold leeHomGrading
    have hcnt : ((r2LoopBits v).filter (fun b => b)).length = 1 :=
      (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, ((r2LoopBits v').filter (fun b => b)).length = 1) v
    have hcnt0 : (([false, false] : List Bool).filter (fun b => b)).length = 0 := by decide
    simp only [List.filter_append, List.length_append, hcnt, hcnt0]
    omega

  have h_hom_step2 : ∀ v₀ : List Bool,
      leeHomGrading D' (v₀ ++ [true, true]) = leeHomGrading D' (v₀ ++ r2LoopBits v) + 1 := by
    intro v₀
    unfold leeHomGrading
    have hcnt : ((r2LoopBits v).filter (fun b => b)).length = 1 :=
      (by intro v'; cases v' <;> decide : ∀ v' : R2Variant, ((r2LoopBits v').filter (fun b => b)).length = 1) v
    have hcnt2 : (([true, true] : List Bool).filter (fun b => b)).length = 2 := by decide
    simp only [List.filter_append, List.length_append, hcnt, hcnt2]
    omega

  have h_koszul_pm1 : ∀ (w : List Bool) (r : ℕ),
      (koszulSignInt w r : ℚ) = 1 ∨ (koszulSignInt w r : ℚ) = -1 := by
    intro w r
    unfold koszulSignInt
    dsimp only
    split_ifs <;> norm_num

  have h_sum_single : ∀ {α β : Type} [AddCommMonoid β] (l : List α) (x₀ : α) (f : α → β),
      l.Nodup → x₀ ∈ l → (∀ x ∈ l, x ≠ x₀ → f x = 0) → (l.map f).sum = f x₀ := by
    intro α β _ l x₀ f hnd hx₀ hzero
    induction l with
    | nil => cases hx₀
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hx₀
      simp only [List.map_cons, List.sum_cons]
      by_cases h : hd = x₀
      · subst h
        have htl : (tl.map f).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨x, hx, rfl⟩
          exact hzero x (List.mem_cons_of_mem _ hx) (fun hxeq => hnd.1 (hxeq ▸ hx))
        rw [htl, add_zero]
      · have hhd : f hd = 0 := hzero hd List.mem_cons_self h
        rw [hhd, zero_add]
        exact ih hnd.2 (hx₀.resolve_left (Ne.symm h))
          (fun x hx hne => hzero x (List.mem_cons_of_mem _ hx) hne)

  have h_sum_filter : ∀ {α : Type} (l : List α) (P : α → Bool) (f : α → ℚ),
      (∀ x ∈ l, P x = false → f x = 0) →
      (l.map f).sum = ((l.filter P).map f).sum := by
    intro α l P f hzero
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      have ihtl := ih (fun x hx => hzero x (List.mem_cons_of_mem _ hx))
      cases hP : P hd
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons, hzero hd List.mem_cons_self hP, zero_add, ihtl]
      · simp only [List.filter_cons, hP, ↓reduceIte, List.map_cons, List.sum_cons, ihtl]

  have h_sum_mul_const : ∀ {α : Type} (c : ℚ) (l : List α) (f : α → ℚ),
      (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro α c l f
    induction l with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]

  have h_inGen_delta : ∀ (gens : List LinkLeeGen) (g : LinkLeeGen),
      gens.contains g = true → inGenList gens (deltaLeeGen g) = deltaLeeGen g := by
    intro gens g hg
    funext x
    unfold inGenList deltaLeeGen
    by_cases hx : x = g
    · subst hx; simp only [hg, ↓reduceIte]
    · simp only [hx, ↓reduceIte, ite_self]

  have h_inGen_sub : ∀ (gens₁ gens₂ : List LinkLeeGen) (x : LinkLeeGen → ℚ),
      (∀ g, gens₁.contains g = true → gens₂.contains g = true) →
      inGenList gens₁ (inGenList gens₂ x) = inGenList gens₁ x := by
    intro gens₁ gens₂ x hsub
    funext g
    unfold inGenList
    cases h1 : gens₁.contains g
    · rfl
    · simp only [hsub g h1, ↓reduceIte]

  have h_lin_zero : ∀ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ),
      IsLinearGenMap Φ → Φ 0 = 0 := by
    intro Φ hlin
    have h := hlin 0 0 0 0
    simp only [zero_smul, add_zero] at h
    exact h

  have h_lin_sub : ∀ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ),
      IsLinearGenMap Φ → ∀ u w : LinkLeeGen → ℚ, Φ (u - w) = Φ u - Φ w := by
    intro Φ hlin u w
    have h := hlin u w 1 (-1)
    simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
    exact h

  have h_diff_single_gen : ∀ b d : LinkLeeGen,
      C₀.gens.contains b = true → C₀.gens.contains d = true →
      C₀.diff (deltaLeeGen b) d = (linkLeeDiffCoeffInt M' b d : ℚ) := by
    intro b d hb hd
    have hd' : (allValidLinkLeeGens M').contains d = true := hd
    change linkLeeDiff M' (deltaLeeGen b) d = _
    unfold linkLeeDiff
    simp only [hd', ↓reduceIte]
    have hsum := h_sum_single (allValidLinkLeeGens M') b
      (fun g => deltaLeeGen b g * (linkLeeDiffCoeffInt M' g d : ℚ))
      hValC₀.1 (List.contains_iff_mem.mp hb)
      (fun g _ hne => by simp [deltaLeeGen, hne])
    rw [hsum]
    simp [deltaLeeGen]

  have h_edge_zero_of_v_ne : ∀ (w fp w' fp' : List Bool) (r : ℕ),
      w' ≠ w.set r true → leeEdgeCoeffInt D' (w, fp) (w', fp') r = 0 := by
    intro w fp w' fp' r hne
    simp only [leeEdgeCoeffInt]
    by_cases hr : w.getD r false = true
    · rw [if_pos hr]
    · rw [if_neg hr]
      by_cases hsc : (!sameCircleFlat D' w (4 * r) (4 * r + 2)) = true
      · rw [if_pos hsc]
        have hneq : ((w', fp') == (w.set r true,
            setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r))
              (fp.getD (4 * r) false == fp.getD (4 * r + 2) false) fp)) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          exact hne (congrArg Prod.fst heq)
        rw [hneq]; rfl
      · rw [if_neg hsc]
        by_cases hb0 : fp.getD (4 * r) false = true
        · rw [if_pos hb0]
          have h1 : ((w', fp') == (w.set r true,
              setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r)) true
                (setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r + 1)) false fp))) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hne (congrArg Prod.fst heq)
          have h2 : ((w', fp') == (w.set r true,
              setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r)) false
                (setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r + 1)) true fp))) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hne (congrArg Prod.fst heq)
          rw [h1, h2]; rfl
        · rw [if_neg hb0]
          have h1 : ((w', fp') == (w.set r true,
              setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r)) false
                (setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r + 1)) false fp))) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hne (congrArg Prod.fst heq)
          have h2 : ((w', fp') == (w.set r true,
              setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r)) true
                (setCircleLabelFlat D'.length (circleOfFlat D' (w.set r true) (4 * r + 1)) true fp))) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hne (congrArg Prod.fst heq)
          rw [h1, h2]; rfl

  have h_isPivotD_iff : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec) (g : LinkLeeGen),
      isPivotD C piv g = true ↔
        ∃ b : LinkLeeGen, C.gens.contains b = true ∧ piv.isB b = true ∧ piv.mate b = g := by
    intro C piv g
    unfold isPivotD
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, ← List.contains_iff_mem]

  have h_remGens_iff : ∀ (C : FilteredChainComplex) (piv : BlockPivotSpec) (g : LinkLeeGen),
      (remGens C piv).contains g = true ↔
        C.gens.contains g = true ∧ piv.isB g = false ∧ ¬ isPivotD C piv g = true := by
    intro C piv g
    unfold remGens
    simp only [List.contains_iff_mem, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true]

  
  
  
  have h_isB1_iff : ∀ b : LinkLeeGen,
      piv₁.isB b = true ↔ b.1.length = n + 2 ∧ b.1.drop n = [false, false] := by
    intro b
    change ((b.1.length == n + 2) && (b.1.drop n == [false, false])) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq]

  have hMate1Eq : ∀ b : LinkLeeGen, C₀.gens.contains b = true → piv₁.isB b = true →
      piv₁.mate b = (b.1.take n ++ r2LoopBits v, setCircleLabelFlat (n + 2) C_loop false b.2.1, b.2.2) := by
    intro b hb hisB
    obtain ⟨hval_b, _⟩ := (hC₀_gens b).mp hb
    obtain ⟨hb1_len, hfp_len, _⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
    obtain ⟨_, hb1_drop⟩ := (h_isB1_iff b).mp hisB
    obtain ⟨hv₀_len, _, hb1_eq⟩ := h_split_w b.1 hb1_len
    rw [hb1_drop] at hb1_eq
    let v₀ := b.1.take n
    let v_ff := v₀ ++ [false, false]
    let v_lp := v₀ ++ r2LoopBits v
    have hv'_eq : b.1.set r_split true = v_lp := by
      rw [hb1_eq, h_append_set_right v₀ [false, false] (r2SplitOff v) hv₀_len, h_set_ff_split]
    rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
      ⟨_, _, _, _, _, _, _, _, _, _, _, hc_split_spec, _⟩
    dsimp only at hc_split_spec
    rcases hc_split_spec with ⟨_, _, _, hc_c1c2⟩
    change (b.1.set r_split true,
      (if r2SplitLoopIsC1 v then
        setCircleLabelFlat (n + 2) (circleOfFlat D' (b.1.set r_split true) (4 * r_split)) false
          (setCircleLabelFlat (n + 2) (circleOfFlat D' (b.1.set r_split true) (4 * r_split + 1))
            (b.2.1.getD (4 * r_split) false) b.2.1)
      else
        setCircleLabelFlat (n + 2) (circleOfFlat D' (b.1.set r_split true) (4 * r_split))
          (b.2.1.getD (4 * r_split) false)
          (setCircleLabelFlat (n + 2) (circleOfFlat D' (b.1.set r_split true) (4 * r_split + 1))
            false b.2.1)), b.2.2) = _
    rw [hv'_eq]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    cases hLoop : r2SplitLoopIsC1 v
    · rw [if_neg (by simp [hLoop])]
      rw [if_neg (by simp [hLoop])] at hc_c1c2
      rcases hc_c1c2 with ⟨hc2_eq, hc1_sub⟩
      apply h_bool_list_ext _ _ (h_set_len _ _ _) (h_set_len _ _ _)
      intro q hq
      rw [h_set_getD _ _ _ q hq, h_set_getD _ _ _ q hq, h_set_getD _ _ _ q hq, hc2_eq q]
      cases hq_loop : C_loop.contains q
      · cases hc1_q : (circleOfFlat D' v_lp (4 * r_split)).contains q
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsc := (hc1_sub q hc1_q).2
          rw [← hb1_eq] at hsc
          exact (h_fp_const b.1 b.2.1 hval_b (4 * r_split) (by omega) q hsc).symm
      · cases hc1_q : (circleOfFlat D' v_lp (4 * r_split)).contains q
        · rfl
        · exfalso
          exact (hc1_sub q hc1_q).1 (List.contains_iff_mem.mp hq_loop)
    · rw [if_pos (by simp [hLoop])]
      rw [if_pos (by simp [hLoop])] at hc_c1c2
      rcases hc_c1c2 with ⟨hc1_eq, hc2_sub⟩
      apply h_bool_list_ext _ _ (h_set_len _ _ _) (h_set_len _ _ _)
      intro q hq
      rw [h_set_getD _ _ _ q hq, h_set_getD _ _ _ q hq, h_set_getD _ _ _ q hq, hc1_eq q]
      cases hq_loop : C_loop.contains q
      · cases hc2_q : (circleOfFlat D' v_lp (4 * r_split + 1)).contains q
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsc := (hc2_sub q hc2_q).2
          rw [← hb1_eq] at hsc
          exact (h_fp_const b.1 b.2.1 hval_b (4 * r_split) (by omega) q hsc).symm
      · rfl

  have hPiv₁ : ValidBlockPivot C₀ piv₁ := by
    have hPiv₁_part1 : ∀ b : LinkLeeGen, C₀.gens.contains b = true → piv₁.isB b = true →
        C₀.gens.contains (piv₁.mate b) = true ∧
        piv₁.isB (piv₁.mate b) = false ∧
        C₀.homGr (piv₁.mate b) = C₀.homGr b + 1 ∧
        C₀.qGr (piv₁.mate b) = C₀.qGr b ∧
        (piv₁.sgn b = 1 ∨ piv₁.sgn b = -1) := by
      intro b hb hisB
      have hmate := hMate1Eq b hb hisB
      obtain ⟨hval_b, hff_len⟩ := (hC₀_gens b).mp hb
      obtain ⟨hb1_len, hfp_len, hfp_inv⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
      obtain ⟨_, hb1_drop⟩ := (h_isB1_iff b).mp hisB
      obtain ⟨hv₀_len, _, hb1_eq⟩ := h_split_w b.1 hb1_len
      rw [hb1_drop] at hb1_eq
      let v₀ := b.1.take n
      let v_ff := v₀ ++ [false, false]
      let v_lp := v₀ ++ r2LoopBits v
      let fout := setCircleLabelFlat (n + 2) C_loop false b.2.1
      rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
        ⟨_, _, hc_reps_ff_lt, _, hc_reps_lp, _,
         hc_loop_bounds, hc_lp_mem, _, hc_loop_closed, hc_split_same, _⟩
      have hb_rspec : ∀ j < 4, b.2.1.getD (4 * r_split + j) false = b.2.1.getD (4 * r_split) false := by
        have hvff_r : b.1.getD r_split false = false := by
          rw [hb1_eq, h_append_getD_right v₀ [false, false] (r2SplitOff v) hv₀_len, h_ff_get_split]
        have h02 : b.2.1.getD (4 * r_split + 2) false = b.2.1.getD (4 * r_split) false := by
          have hsc : sameCircleFlat D' b.1 (4 * r_split) (4 * r_split + 2) = true := by
            rw [hb1_eq]; exact hc_split_same
          exact h_fp_const b.1 b.2.1 hval_b (4 * r_split) (by omega) (4 * r_split + 2) hsc
        have h01 : b.2.1.getD (4 * r_split + 1) false = b.2.1.getD (4 * r_split) false := by
          have h := (hfp_inv (4 * r_split) (by omega)).2
          rw [h_res_false_0 b.1 r_split hvff_r] at h
          exact h
        have h23 : b.2.1.getD (4 * r_split + 3) false = b.2.1.getD (4 * r_split + 2) false := by
          have h := (hfp_inv (4 * r_split + 2) (by omega)).2
          rw [h_res_false_2 b.1 r_split hvff_r] at h
          exact h
        intro j hj
        rcases j with _ | ⟨_ | ⟨_ | ⟨_ | j⟩⟩⟩
        · rfl
        · exact h01
        · exact h02
        · exact h23.trans h02
        · omega
      have hmate_gens : C₀.gens.contains (piv₁.mate b) = true := by
        rw [hmate, hC₀_gens]
        refine ⟨(h_valid_iff v_lp fout).mpr ⟨by simp [v_lp, v₀, hv₀_len, h_lp_bits_len],
          h_set_len _ _ _, ?_⟩, hff_len⟩
        intro p hp
        have ha_lt := h_arc_lt p hp
        have hr_lt := h_res_lt v_lp p hp
        have hcl_a : C_loop.contains (sigmaArcFlat D' p) = C_loop.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hc_loop_closed p hp).1.symm
        have hcl_r : C_loop.contains (sigmaResFlat v_lp p) = C_loop.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hc_loop_closed p hp).2.symm
        constructor
        · rw [h_set_getD _ _ _ _ ha_lt, h_set_getD _ _ _ p hp, hcl_a]
          cases C_loop.contains p
          · exact (hfp_inv p hp).1
          · rfl
        · rw [h_set_getD _ _ _ _ hr_lt, h_set_getD _ _ _ p hp, hcl_r]
          cases C_loop.contains p
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hdiv : p / 4 = r_split
            · have hqdiv : (sigmaResFlat v_lp p) / 4 = r_split := (h_res_div v_lp p).trans hdiv
              have hp_eq : p = 4 * r_split + p % 4 := by omega
              have hq_eq : sigmaResFlat v_lp p = 4 * r_split + (sigmaResFlat v_lp p) % 4 := by omega
              rw [hq_eq, hp_eq, hb_rspec _ (Nat.mod_lt _ (by decide)),
                  hb_rspec _ (Nat.mod_lt _ (by decide))]
            · have hv_eq : v_lp.getD (p / 4) false = b.1.getD (p / 4) false := by
                have hset : v_lp = b.1.set r_split true := by
                  rw [hb1_eq, h_append_set_right v₀ [false, false] (r2SplitOff v) hv₀_len, h_set_ff_split]
                rw [hset, h_getD_set_ne b.1 r_split (p / 4) true (Ne.symm hdiv)]
              rw [h_res_congr v_lp b.1 p hv_eq]
              exact (hfp_inv p hp).2
          · rfl
      have hmate_notB : piv₁.isB (piv₁.mate b) = false := by
        rw [Bool.eq_false_iff]
        intro hB
        obtain ⟨_, hdrop⟩ := (h_isB1_iff (piv₁.mate b)).mp hB
        rw [hmate, List.drop_left' hv₀_len] at hdrop
        exact h_lp_ne_ff hdrop
      have hmate_hom : C₀.homGr (piv₁.mate b) = C₀.homGr b + 1 := by
        change linkLeeHomGrading M' (piv₁.mate b).1 = linkLeeHomGrading M' b.1 + 1
        unfold linkLeeHomGrading
        rw [hmate]
        dsimp only
        conv_rhs => rw [hb1_eq]
        exact h_hom_step1 v₀
      have hmate_q : C₀.qGr (piv₁.mate b) = C₀.qGr b := by
        change linkLeeQuantumGrading M' (piv₁.mate b) = linkLeeQuantumGrading M' b
        unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading leePGrading
        rw [hmate]
        dsimp only
        have hp_eq : ((circleRepsFlat D' v_lp).map (fun p => if fout.getD p false then (1 : ℤ) else -1)).sum =
            ((circleRepsFlat D' b.1).map (fun p => if b.2.1.getD p false then (1 : ℤ) else -1)).sum - 1 := by
          conv_rhs => rw [hb1_eq]
          rw [hc_reps_lp, List.map_append, List.sum_append]
          have hmap_eq : (circleRepsFlat D' v_ff).map (fun p => if fout.getD p false then (1 : ℤ) else -1) =
              (circleRepsFlat D' v_ff).map (fun p => if b.2.1.getD p false then (1 : ℤ) else -1) := by
            apply List.map_congr_left
            intro r hr
            have hr_lt := hc_reps_ff_lt r hr
            have hr_nloop : C_loop.contains r = false := by
              apply Bool.eq_false_iff.mpr
              intro hc
              have := (hc_loop_bounds r (List.contains_iff_mem.mp hc)).1
              omega
            rw [h_set_getD _ _ _ r (by omega), hr_nloop]
            rfl
          have hlp_val : fout.getD lp false = false := by
            rw [h_set_getD _ _ _ lp h_lp_lt, if_pos (List.contains_iff_mem.mpr hc_lp_mem)]
          rw [hmap_eq]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          change _ + (if fout.getD lp false then (1 : ℤ) else -1) = _
          rw [hlp_val]
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [v_ff, v₀]
          omega
        have hhom := h_hom_step1 v₀
        dsimp only [v₀] at hhom
        rw [← hb1_eq] at hhom
        dsimp only [v_lp, v₀] at hp_eq ⊢
        change (((circleRepsFlat D' (b.1.take n ++ r2LoopBits v)).map
            (fun p => if fout.getD p false then (1 : ℤ) else -1)).sum +
            ((b.2.2.map (fun x => if x then (1 : ℤ) else -1)).sum) +
            leeHomGrading D' (b.1.take n ++ r2LoopBits v) +
            (numPosCrossings D' : ℤ) - (numNegCrossings D' : ℤ)) =
          (((circleRepsFlat D' b.1).map (fun p => if b.2.1.getD p false then (1 : ℤ) else -1)).sum +
            ((b.2.2.map (fun x => if x then (1 : ℤ) else -1)).sum) + leeHomGrading D' b.1 +
            (numPosCrossings D' : ℤ) - (numNegCrossings D' : ℤ))
        omega
      exact ⟨hmate_gens, hmate_notB, hmate_hom, hmate_q, h_koszul_pm1 b.1 r_split⟩

    have hPiv₁_inj : ∀ b₁ b₂ : LinkLeeGen,
        C₀.gens.contains b₁ = true → C₀.gens.contains b₂ = true →
        piv₁.isB b₁ = true → piv₁.isB b₂ = true →
        piv₁.mate b₁ = piv₁.mate b₂ → b₁ = b₂ := by
      intro b₁ b₂ hb₁ hb₂ hisB₁ hisB₂ heq
      rw [hMate1Eq b₁ hb₁ hisB₁, hMate1Eq b₂ hb₂ hisB₂] at heq
      obtain ⟨hval₁, _⟩ := (hC₀_gens b₁).mp hb₁
      obtain ⟨hval₂, _⟩ := (hC₀_gens b₂).mp hb₂
      obtain ⟨hb1_len₁, hfp_len₁, _⟩ := (h_valid_iff b₁.1 b₁.2.1).mp hval₁
      obtain ⟨hb1_len₂, hfp_len₂, _⟩ := (h_valid_iff b₂.1 b₂.2.1).mp hval₂
      obtain ⟨_, hdrop₁⟩ := (h_isB1_iff b₁).mp hisB₁
      obtain ⟨_, hdrop₂⟩ := (h_isB1_iff b₂).mp hisB₂
      obtain ⟨hv₀_len₁, _, hb1_eq₁⟩ := h_split_w b₁.1 hb1_len₁
      obtain ⟨hv₀_len₂, _, hb1_eq₂⟩ := h_split_w b₂.1 hb1_len₂
      have hv_eq := congrArg Prod.fst heq
      have hfp_fout_eq := congrArg (fun x => x.2.1) heq
      have hff_eq : b₁.2.2 = b₂.2.2 := congrArg (fun x => x.2.2) heq
      have htake_eq : b₁.1.take n = b₂.1.take n := by
        have h1 := congrArg (List.take n) hv_eq
        rwa [List.take_left' hv₀_len₁, List.take_left' hv₀_len₂] at h1
      have hb1_fst_eq : b₁.1 = b₂.1 := by
        rw [hb1_eq₁, hb1_eq₂, hdrop₁, hdrop₂, htake_eq]
      rcases hCircle.2.2.2.2.2.2 (b₁.1.take n) hv₀_len₁ with
        ⟨hc_ff_ext, _, _, _, _, _, hc_loop_bounds, _⟩
      have hfp_eq : b₁.2.1 = b₂.2.1 := by
        apply h_bool_list_ext _ _ hfp_len₁ hfp_len₂
        intro p hp
        obtain ⟨q, hq_lt, hsc⟩ := hc_ff_ext p hp
        have hb1_vff : b₁.1 = b₁.1.take n ++ [false, false] := by rwa [hdrop₁] at hb1_eq₁
        rw [← hb1_vff] at hsc
        have hq_nloop : C_loop.contains q = false := by
          apply Bool.eq_false_iff.mpr
          intro hc
          have := (hc_loop_bounds q (List.contains_iff_mem.mp hc)).1
          omega
        have hc₁ := h_fp_const b₁.1 b₁.2.1 hval₁ p hp q hsc
        have hc₂ := h_fp_const b₂.1 b₂.2.1 hval₂ p hp q (hb1_fst_eq ▸ hsc)
        have hfout_q := congrArg (fun l => l.getD q false) hfp_fout_eq
        dsimp only at hfout_q
        simp only [h_set_getD _ _ _ q (by omega), hq_nloop, Bool.false_eq_true, ↓reduceIte] at hfout_q
        exact hc₁.symm.trans (hfout_q.trans hc₂)
      exact Prod.ext hb1_fst_eq (Prod.ext hfp_eq hff_eq)

    refine ⟨hPiv₁_part1, hPiv₁_inj, ?_⟩
    intro b₁ b₂ hb₁ hb₂ hisB₁ hisB₂
    have hd₂_gens : C₀.gens.contains (piv₁.mate b₂) = true := (hPiv₁_part1 b₂ hb₂ hisB₂).1
    rw [h_diff_single_gen b₁ (piv₁.mate b₂) hb₁ hd₂_gens]
    unfold linkLeeDiffCoeffInt
    have hd₂_eq := hMate1Eq b₂ hb₂ hisB₂
    have hd₂_ff : (piv₁.mate b₂).2.2 = b₂.2.2 := by rw [hd₂_eq]
    by_cases hff : b₁.2.2 = b₂.2.2
    · have hbeq_ff : (b₁.2.2 == (piv₁.mate b₂).2.2) = true := beq_iff_eq.mpr (hff.trans hd₂_ff.symm)
      rw [ite_cond_eq_true _ _ (eq_true hbeq_ff)]
      obtain ⟨hval₁, _⟩ := (hC₀_gens b₁).mp hb₁
      obtain ⟨hb1_len₁, _, _⟩ := (h_valid_iff b₁.1 b₁.2.1).mp hval₁
      obtain ⟨_, hdrop₁⟩ := (h_isB1_iff b₁).mp hisB₁
      obtain ⟨hv₀_len₁, _, hb1_eq₁⟩ := h_split_w b₁.1 hb1_len₁
      rw [hdrop₁] at hb1_eq₁
      obtain ⟨hval₂, _⟩ := (hC₀_gens b₂).mp hb₂
      obtain ⟨hb1_len₂, _, _⟩ := (h_valid_iff b₂.1 b₂.2.1).mp hval₂
      obtain ⟨hv₀_len₂, _, _⟩ := h_split_w b₂.1 hb1_len₂
      unfold leeDiffCoeffInt
      rw [ite_cond_eq_true _ _ (eq_true hval₁)]
      have hsum_r := h_sum_single (List.range D'.length) r_split
        (fun r => leeEdgeCoeffInt D' (b₁.1, b₁.2.1) ((piv₁.mate b₂).1, (piv₁.mate b₂).2.1) r)
        List.nodup_range
        (List.mem_range.mpr (by rw [hD'_len]; exact h_rsplit_lt))
        (fun r _ hr_ne => by
          apply h_edge_zero_of_v_ne
          intro hv_eq
          have h1 := congrArg (fun l => l.getD r_split false) hv_eq
          rw [h_getD_set_ne b₁.1 r r_split true hr_ne,
              hb1_eq₁, h_append_getD_right _ [false, false] (r2SplitOff v) hv₀_len₁,
              h_ff_get_split] at h1
          have hd₂_get : (piv₁.mate b₂).1.getD r_split false = true := by
            rw [hd₂_eq]
            dsimp only
            rw [h_append_getD_right (b₂.1.take n) (r2LoopBits v) (r2SplitOff v) hv₀_len₂,
                h_lp_get_split]
          rw [hd₂_get] at h1
          exact Bool.noConfusion h1)
      rw [hsum_r]
      let v₀ := b₁.1.take n
      let v_lp := v₀ ++ r2LoopBits v
      have hv₁'_eq : b₁.1.set r_split true = v_lp := by
        rw [hb1_eq₁, h_append_set_right v₀ [false, false] (r2SplitOff v) hv₀_len₁, h_set_ff_split]
      rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len₁ with
        ⟨_, _, _, _, _, _, _, hc_lp_mem, _, _, hc_split_same, hc_split_spec, _⟩
      dsimp only at hc_split_spec
      rcases hc_split_spec with ⟨_, _, _, hc_c1c2⟩
      have hv₁_r : b₁.1.getD r_split false = false := by
        rw [hb1_eq₁, h_append_getD_right v₀ [false, false] (r2SplitOff v) hv₀_len₁, h_ff_get_split]
      have hsc_same : (!sameCircleFlat D' b₁.1 (4 * r_split) (4 * r_split + 2)) = false := by
        rw [hb1_eq₁, hc_split_same]; rfl
      have hd₂_lp_false : (piv₁.mate b₂).2.1.getD lp false = false := by
        rw [hd₂_eq]
        dsimp only
        rw [h_set_getD _ _ _ lp h_lp_lt, if_pos (List.contains_iff_mem.mpr hc_lp_mem)]
      simp only [leeEdgeCoeffInt, hD'_len, hv₁_r, Bool.false_eq_true, ↓reduceIte, hsc_same]
      have h_match_iff : (((piv₁.mate b₂).1, (piv₁.mate b₂).2.1) == ((piv₁.mate b₁).1, (piv₁.mate b₁).2.1)) = decide (b₁ = b₂) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro hpair
          have hmate_eq : piv₁.mate b₂ = piv₁.mate b₁ :=
            Prod.ext (Prod.mk.inj hpair).1
              (Prod.ext (Prod.mk.inj hpair).2 (hd₂_ff.trans hff.symm))
          exact (hPiv₁_inj b₂ b₁ hb₂ hb₁ hisB₂ hisB₁ hmate_eq).symm
        · rintro rfl
          rfl
      have hmate1_raw : ((piv₁.mate b₁).1, (piv₁.mate b₁).2.1) =
          (b₁.1.set r_split true,
           if r2SplitLoopIsC1 v then
             setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)) false
               (setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1))
                 (b₁.2.1.getD (4 * r_split) false) b₁.2.1)
           else
             setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split))
               (b₁.2.1.getD (4 * r_split) false)
               (setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1))
                 false b₁.2.1)) := rfl
      cases hLoop : r2SplitLoopIsC1 v <;> cases hb0 : b₁.2.1.getD (4 * r_split) false
      · 
        rw [if_neg (by simp [hLoop])] at hc_c1c2
        have hc2_lp : (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1)).contains lp = true := by
          rw [hv₁'_eq, hc_c1c2.1 lp, List.contains_iff_mem]
          exact hc_lp_mem
        have h_other_false : (((piv₁.mate b₂).1, (piv₁.mate b₂).2.1) == (b₁.1.set r_split true,
            setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)) true
              (setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1)) true b₁.2.1))) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hlp := congrArg (fun p => p.2.getD lp false) heq
          dsimp only at hlp
          rw [hd₂_lp_false, h_set_getD _ _ _ lp h_lp_lt, h_set_getD _ _ _ lp h_lp_lt, hc2_lp] at hlp
          cases (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)).contains lp <;> simp at hlp
        rw [hmate1_raw, hLoop, hb0] at h_match_iff
        simp only [Bool.false_eq_true, ↓reduceIte] at h_match_iff ⊢
        rw [h_match_iff, h_other_false]
        by_cases hbeq : b₁ = b₂ <;> simp [hbeq, piv₁, r2Piv1, r_split]
      · 
        rw [if_neg (by simp [hLoop])] at hc_c1c2
        have hc2_lp : (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1)).contains lp = true := by
          rw [hv₁'_eq, hc_c1c2.1 lp, List.contains_iff_mem]
          exact hc_lp_mem
        have hc1_lp : (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)).contains lp = false := by
          rw [hv₁'_eq, Bool.eq_false_iff]
          intro hc1
          exact (hc_c1c2.2 lp hc1).1 hc_lp_mem
        have h_other_false : (((piv₁.mate b₂).1, (piv₁.mate b₂).2.1) == (b₁.1.set r_split true,
            setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)) false
              (setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1)) true b₁.2.1))) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hlp := congrArg (fun p => p.2.getD lp false) heq
          dsimp only at hlp
          simp only [hd₂_lp_false, h_set_getD _ _ _ lp h_lp_lt, hc1_lp, hc2_lp,
            Bool.false_eq_true, ↓reduceIte] at hlp
        rw [hmate1_raw, hLoop, hb0] at h_match_iff
        simp only [Bool.false_eq_true, ↓reduceIte] at h_match_iff ⊢
        rw [h_match_iff, h_other_false]
        by_cases hbeq : b₁ = b₂ <;> simp [hbeq, piv₁, r2Piv1, r_split]
      · 
        rw [if_pos (by simp [hLoop])] at hc_c1c2
        have hc1_lp : (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)).contains lp = true := by
          rw [hv₁'_eq, hc_c1c2.1 lp, List.contains_iff_mem]
          exact hc_lp_mem
        have h_other_false : (((piv₁.mate b₂).1, (piv₁.mate b₂).2.1) == (b₁.1.set r_split true,
            setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)) true
              (setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1)) true b₁.2.1))) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hlp := congrArg (fun p => p.2.getD lp false) heq
          dsimp only at hlp
          simp only [hd₂_lp_false, h_set_getD _ _ _ lp h_lp_lt, hc1_lp, ↓reduceIte] at hlp
          exact Bool.noConfusion hlp
        rw [hmate1_raw, hLoop, hb0] at h_match_iff
        simp only [Bool.false_eq_true, ↓reduceIte] at h_match_iff ⊢
        rw [h_match_iff, h_other_false]
        by_cases hbeq : b₁ = b₂ <;> simp [hbeq, piv₁, r2Piv1, r_split]
      · 
        rw [if_pos (by simp [hLoop])] at hc_c1c2
        have hc1_lp : (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)).contains lp = true := by
          rw [hv₁'_eq, hc_c1c2.1 lp, List.contains_iff_mem]
          exact hc_lp_mem
        have h_other_false : (((piv₁.mate b₂).1, (piv₁.mate b₂).2.1) == (b₁.1.set r_split true,
            setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split)) true
              (setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_split true) (4 * r_split + 1)) false b₁.2.1))) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hlp := congrArg (fun p => p.2.getD lp false) heq
          dsimp only at hlp
          simp only [hd₂_lp_false, h_set_getD _ _ _ lp h_lp_lt, hc1_lp, ↓reduceIte] at hlp
          exact Bool.noConfusion hlp
        rw [hmate1_raw, hLoop, hb0] at h_match_iff
        simp only [↓reduceIte] at h_match_iff ⊢
        rw [h_other_false, h_match_iff]
        by_cases hbeq : b₁ = b₂ <;> simp [hbeq, piv₁, r2Piv1, r_split]
    · have hbeq_ff : (b₁.2.2 == (piv₁.mate b₂).2.2) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hff (h.trans hd₂_ff))
      have hne : b₁ ≠ b₂ := fun h => hff (congrArg (fun x => x.2.2) h)
      simp only [hbeq_ff, Bool.false_eq_true, ↓reduceIte, if_neg hne]
      norm_num

  have hD₁Char : ∀ d : LinkLeeGen,
      (C₀.gens.contains d = true ∧ d.1.drop n = r2LoopBits v ∧ d.2.1.getD lp false = false) ↔
      isPivotD C₀ piv₁ d = true := by
    intro d
    rw [h_isPivotD_iff]
    constructor
    · rintro ⟨hd_gens, hd_drop, hd_lp⟩
      obtain ⟨hval_d, hff_len⟩ := (hC₀_gens d).mp hd_gens
      obtain ⟨hd1_len, hfp'_len, hfp'_inv⟩ := (h_valid_iff d.1 d.2.1).mp hval_d
      obtain ⟨hv₀_len, _, hd1_eq⟩ := h_split_w d.1 hd1_len
      rw [hd_drop] at hd1_eq
      let v₀ := d.1.take n
      let v_ff := v₀ ++ [false, false]
      let v_lp := v₀ ++ r2LoopBits v
      rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
        ⟨_, _, _, _, _, _, _, _, hc_loop_iff, hc_loop_closed, _, hc_split_spec, _⟩
      dsimp only at hc_split_spec
      rcases hc_split_spec with ⟨hpes_nloop, hrpes_nloop, hsplit_ports, _⟩
      let p_es := if r2SplitLoopIsC1 v then 4 * r_split + 1 else 4 * r_split
      have hpes_lt : p_es < 4 * (n + 2) := by
        dsimp [p_es]; split_ifs <;> omega
      let b_es := d.2.1.getD p_es false
      let fp := setCircleLabelFlat (n + 2) C_loop b_es d.2.1
      let b : LinkLeeGen := (v_ff, fp, d.2.2)
      have hfp_rsplit : ∀ j < 4, fp.getD (4 * r_split + j) false = b_es := by
        intro j hj
        have hlt : 4 * r_split + j < 4 * (n + 2) := by omega
        rcases hsplit_ports j hj with hmem | heq | heq
        · rw [h_set_getD _ _ _ _ hlt, if_pos (List.contains_iff_mem.mpr hmem)]
        · rw [heq, h_set_getD _ _ _ p_es hpes_lt,
              if_neg (by rw [List.contains_iff_mem]; exact hpes_nloop)]
        · rw [heq, h_set_getD _ _ _ _ (h_res_lt v_lp p_es hpes_lt),
              if_neg (by rw [List.contains_iff_mem]; exact hrpes_nloop)]
          have hinv := (hfp'_inv p_es hpes_lt).2
          rw [hd1_eq] at hinv
          exact hinv
      have hb_gens : C₀.gens.contains b = true := by
        rw [hC₀_gens]
        refine ⟨(h_valid_iff v_ff fp).mpr ⟨by simp [v_ff, v₀, hv₀_len], h_set_len _ _ _, ?_⟩, hff_len⟩
        intro p hp
        have ha_lt := h_arc_lt p hp
        have hr_lt := h_res_lt v_ff p hp
        have hcl_a : C_loop.contains (sigmaArcFlat D' p) = C_loop.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hc_loop_closed p hp).1.symm
        constructor
        · rw [h_set_getD _ _ _ _ ha_lt, h_set_getD _ _ _ p hp, hcl_a]
          cases C_loop.contains p
          · exact (hfp'_inv p hp).1
          · rfl
        · by_cases hdiv : p / 4 = r_split
          · have hqdiv : (sigmaResFlat v_ff p) / 4 = r_split := (h_res_div v_ff p).trans hdiv
            have hp_eq : p = 4 * r_split + p % 4 := by omega
            have hq_eq : sigmaResFlat v_ff p = 4 * r_split + (sigmaResFlat v_ff p) % 4 := by omega
            rw [hq_eq, hp_eq, hfp_rsplit _ (Nat.mod_lt _ (by decide)),
                hfp_rsplit _ (Nat.mod_lt _ (by decide))]
          · have hv_eq : v_ff.getD (p / 4) false = v_lp.getD (p / 4) false := by
              have hset : v_lp = v_ff.set r_split true := by
                rw [h_append_set_right v₀ [false, false] (r2SplitOff v) hv₀_len, h_set_ff_split]
              rw [hset, h_getD_set_ne v_ff r_split (p / 4) true (Ne.symm hdiv)]
            rw [h_res_congr v_ff v_lp p hv_eq]
            have hr_lp_lt := h_res_lt v_lp p hp
            have hcl_r : C_loop.contains (sigmaResFlat v_lp p) = C_loop.contains p := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.contains_iff_mem]
              exact (hc_loop_closed p hp).2.symm
            rw [h_set_getD _ _ _ _ hr_lp_lt, h_set_getD _ _ _ p hp, hcl_r]
            cases C_loop.contains p
            · have hinv := (hfp'_inv p hp).2
              rw [hd1_eq] at hinv
              exact hinv
            · rfl
      have hb_isB : piv₁.isB b = true :=
        (h_isB1_iff b).mpr ⟨by simp [b, v_ff, v₀, hv₀_len], List.drop_left' hv₀_len⟩
      refine ⟨b, hb_gens, hb_isB, ?_⟩
      rw [hMate1Eq b hb_gens hb_isB]
      dsimp only [b]
      rw [List.take_left' hv₀_len]
      refine Prod.ext hd1_eq.symm (Prod.ext ?_ rfl)
      apply h_bool_list_ext _ _ (h_set_len _ _ _) hfp'_len
      intro p hp
      rw [h_set_getD _ _ _ p hp, h_set_getD _ _ _ p hp]
      cases hp_loop : C_loop.contains p
      · rfl
      · simp only [↓reduceIte]
        have hsc : sameCircleFlat D' d.1 lp p = true := by
          rw [hd1_eq]
          exact (hc_loop_iff p hp).mp (List.contains_iff_mem.mp hp_loop)
        exact (h_fp_const d.1 d.2.1 hval_d lp h_lp_lt p hsc).trans hd_lp |>.symm
    · rintro ⟨b, hb_gens, hb_isB, rfl⟩
      have hd_gens := (hPiv₁.1 b hb_gens hb_isB).1
      obtain ⟨hval_b, _⟩ := (hC₀_gens b).mp hb_gens
      obtain ⟨hb1_len, _, _⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
      obtain ⟨hv₀_len, _, _⟩ := h_split_w b.1 hb1_len
      rcases hCircle.2.2.2.2.2.2 (b.1.take n) hv₀_len with ⟨_, _, _, _, _, _, _, hc_lp_mem, _⟩
      rw [hMate1Eq b hb_gens hb_isB] at hd_gens ⊢
      refine ⟨hd_gens, List.drop_left' hv₀_len, ?_⟩
      dsimp only
      rw [h_set_getD _ _ _ lp h_lp_lt, if_pos (List.contains_iff_mem.mpr hc_lp_mem)]

  have hC₁Gens : ∀ g : LinkLeeGen,
      C₁.gens.contains g = true ↔
        C₀.gens.contains g = true ∧
        ((g.1.drop n = r2LoopBits v ∧ g.2.1.getD lp false = true) ∨
         g.1.drop n = r2IdBits v ∨
         g.1.drop n = [true, true]) := by
    intro g
    change (remGens C₀ piv₁).contains g = true ↔ _
    rw [h_remGens_iff, ← hD₁Char]
    constructor
    · rintro ⟨hg₀, hnotB, hnotD⟩
      obtain ⟨hval_g, _⟩ := (hC₀_gens g).mp hg₀
      obtain ⟨hg1_len, _, _⟩ := (h_valid_iff g.1 g.2.1).mp hval_g
      obtain ⟨_, hdrop_len, _⟩ := h_split_w g.1 hg1_len
      refine ⟨hg₀, ?_⟩
      rcases h_tail_cases (g.1.drop n) hdrop_len with hff | hlp | hid | htt
      · exfalso
        have hB : piv₁.isB g = true := (h_isB1_iff g).mpr ⟨hg1_len, hff⟩
        rw [hB] at hnotB; cases hnotB
      · refine Or.inl ⟨hlp, ?_⟩
        cases hget : g.2.1.getD lp false
        · exfalso; exact hnotD ⟨hg₀, hlp, hget⟩
        · rfl
      · exact Or.inr (Or.inl hid)
      · exact Or.inr (Or.inr htt)
    · rintro ⟨hg₀, hcases⟩
      refine ⟨hg₀, ?_, ?_⟩
      · rw [Bool.eq_false_iff]
        intro hB
        obtain ⟨_, hff⟩ := (h_isB1_iff g).mp hB
        rcases hcases with ⟨hlp, _⟩ | hid | htt
        · exact h_lp_ne_ff (hlp.symm.trans hff)
        · exact h_id_ne_ff (hid.symm.trans hff)
        · exact h_tt_ne_ff (htt.symm.trans hff)
      · rintro ⟨_, hlp_d, hlp_false⟩
        rcases hcases with ⟨_, hlp_true⟩ | hid | htt
        · rw [hlp_true] at hlp_false; cases hlp_false
        · exact h_id_ne_lp (hid.symm.trans hlp_d)
        · exact h_tt_ne_lp (htt.symm.trans hlp_d)

  have hC₁Diff : ∀ a : LinkLeeGen → ℚ,
      C₁.diff a = inGenList C₁.gens (C₀.diff (inGenList C₁.gens a)) := by
    intro a
    let a₀ := inGenList C₁.gens a
    have h_diff_vanish_D₁ : ∀ d : LinkLeeGen,
        C₀.gens.contains d = true → d.1.drop n = r2LoopBits v →
        d.2.1.getD lp false = false → C₀.diff a₀ d = 0 := by
      intro d hd_gens hd_drop hd_lp
      change linkLeeDiff M' a₀ d = 0
      unfold linkLeeDiff
      change (if C₀.gens.contains d then _ else _) = 0
      rw [if_pos hd_gens]
      apply List.sum_eq_zero
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨g, _, rfl⟩
      by_cases ha₀g : a₀ g = 0
      · rw [ha₀g, zero_mul]
      · have hg_C₁ : C₁.gens.contains g = true := by
          change (if C₁.gens.contains g then a g else 0) ≠ 0 at ha₀g
          cases hc : C₁.gens.contains g
          · rw [hc] at ha₀g
            simp only [Bool.false_eq_true, ↓reduceIte] at ha₀g
            exact False.elim (ha₀g rfl)
          · rfl
        obtain ⟨hg₀, hg_cases⟩ := (hC₁Gens g).mp hg_C₁
        obtain ⟨hval_g, _⟩ := (hC₀_gens g).mp hg₀
        obtain ⟨hg1_len, _, _⟩ := (h_valid_iff g.1 g.2.1).mp hval_g
        obtain ⟨hv₀_len, hdrop_len, hg1_eq⟩ := h_split_w g.1 hg1_len
        suffices hcoeff : linkLeeDiffCoeffInt M' g d = 0 by
          rw [hcoeff]; simp
        unfold linkLeeDiffCoeffInt
        split_ifs with hff_eq
        · unfold leeDiffCoeffInt
          rw [if_pos hval_g]
          apply List.sum_eq_zero
          intro z hz
          rw [List.mem_map] at hz
          rcases hz with ⟨r, hr_mem, rfl⟩
          rw [List.mem_range, hD'_len] at hr_mem
          by_cases hgr : g.1.getD r false = true
          · simp only [leeEdgeCoeffInt, hgr, ↓reduceIte]
          · have hgr_f : g.1.getD r false = false := Bool.eq_false_iff.mpr hgr
            by_cases hr_lt : r < n
            · rcases hg_cases with ⟨hlp_drop, hglp_true⟩ | hid_drop | htt_drop
              · 
                let u₀ := (g.1.take n).set r true
                have hu₀_len : u₀.length = n := by simp [u₀, hv₀_len]
                have hv'_eq : g.1.set r true = u₀ ++ r2LoopBits v := by
                  rw [hg1_eq, hlp_drop, List.set_append_left _ _ (by omega)]
                rcases hCircle.2.2.2.2.2.2 u₀ hu₀_len with
                  ⟨_, _, _, _, _, _, hc_u_bounds, _, hc_u_iff, _⟩
                have h_not_in_c : ∀ q₀ < 4 * n,
                    (circleOfFlat D' (g.1.set r true) q₀).contains lp = false := by
                  intro q₀ hq₀
                  rw [hv'_eq, Bool.eq_false_iff]
                  intro hsc
                  have hsym := (h_same_symm (u₀ ++ r2LoopBits v) q₀ lp (by omega) hsc).2
                  have hmem := (hc_u_iff q₀ (by omega)).mpr hsym
                  have := (hc_u_bounds q₀ hmem).1
                  omega
                have hc0_lp := h_not_in_c (4 * r) (by omega)
                have hc1_lp := h_not_in_c (4 * r + 1) (by omega)
                simp only [leeEdgeCoeffInt, hgr_f, Bool.false_eq_true, ↓reduceIte]
                rw [show M'.crossings.length = n + 2 from hD'_len]
                by_cases hsc_r : (!sameCircleFlat D' g.1 (4 * r) (4 * r + 2)) = true
                · rw [if_pos hsc_r]
                  have hne : ((d.1, d.2.1) == (g.1.set r true,
                      setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r))
                        (g.2.1.getD (4 * r) false == g.2.1.getD (4 * r + 2) false) g.2.1)) = false := by
                    rw [beq_eq_false_iff_ne]; intro heq
                    have hlp := congrArg (fun p => p.2.getD lp false) heq
                    dsimp only at hlp
                    simp only [hd_lp, h_set_getD _ _ _ lp h_lp_lt, hc0_lp, Bool.false_eq_true, ↓reduceIte, hglp_true] at hlp
                  change (if ((d.1, d.2.1) == (g.1.set r true,
                      setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r))
                        (g.2.1.getD (4 * r) false == g.2.1.getD (4 * r + 2) false) g.2.1)) then _ else 0) = 0
                  rw [hne]; rfl
                · rw [if_neg hsc_r]
                  by_cases hb0_r : g.2.1.getD (4 * r) false = true
                  · rw [if_pos hb0_r]
                    have hne1 : ((d.1, d.2.1) == (g.1.set r true,
                        setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r)) true
                          (setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r + 1)) false g.2.1))) = false := by
                      rw [beq_eq_false_iff_ne]; intro heq
                      have hlp := congrArg (fun p => p.2.getD lp false) heq
                      dsimp only at hlp
                      simp only [hd_lp, h_set_getD _ _ _ lp h_lp_lt, hc0_lp, hc1_lp, Bool.false_eq_true, ↓reduceIte, hglp_true] at hlp
                    have hne2 : ((d.1, d.2.1) == (g.1.set r true,
                        setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r)) false
                          (setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r + 1)) true g.2.1))) = false := by
                      rw [beq_eq_false_iff_ne]; intro heq
                      have hlp := congrArg (fun p => p.2.getD lp false) heq
                      dsimp only at hlp
                      simp only [hd_lp, h_set_getD _ _ _ lp h_lp_lt, hc0_lp, hc1_lp, Bool.false_eq_true, ↓reduceIte, hglp_true] at hlp
                    change (if ((d.1, d.2.1) == _) then _ else 0) + (if ((d.1, d.2.1) == _) then _ else 0) = 0
                    rw [hne1, hne2]; rfl
                  · rw [if_neg hb0_r]
                    have hne1 : ((d.1, d.2.1) == (g.1.set r true,
                        setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r)) false
                          (setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r + 1)) false g.2.1))) = false := by
                      rw [beq_eq_false_iff_ne]; intro heq
                      have hlp := congrArg (fun p => p.2.getD lp false) heq
                      dsimp only at hlp
                      simp only [hd_lp, h_set_getD _ _ _ lp h_lp_lt, hc0_lp, hc1_lp, Bool.false_eq_true, ↓reduceIte, hglp_true] at hlp
                    have hne2 : ((d.1, d.2.1) == (g.1.set r true,
                        setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r)) true
                          (setCircleLabelFlat (n + 2) (circleOfFlat D' (g.1.set r true) (4 * r + 1)) true g.2.1))) = false := by
                      rw [beq_eq_false_iff_ne]; intro heq
                      have hlp := congrArg (fun p => p.2.getD lp false) heq
                      dsimp only at hlp
                      simp only [hd_lp, h_set_getD _ _ _ lp h_lp_lt, hc0_lp, hc1_lp, Bool.false_eq_true, ↓reduceIte, hglp_true] at hlp
                    change (if ((d.1, d.2.1) == _) then _ else 0) + (if ((d.1, d.2.1) == _) then _ else 0) = 0
                    rw [hne1, hne2]; rfl
              · apply h_edge_zero_of_v_ne
                intro hv_eq
                have hdrop := congrArg (List.drop n) hv_eq
                rw [hd_drop, hg1_eq, List.set_append_left _ _ (by omega),
                    List.drop_left' (by simp [hv₀_len]), hid_drop] at hdrop
                exact h_id_ne_lp hdrop.symm
              · apply h_edge_zero_of_v_ne
                intro hv_eq
                have hdrop := congrArg (List.drop n) hv_eq
                rw [hd_drop, hg1_eq, List.set_append_left _ _ (by omega),
                    List.drop_left' (by simp [hv₀_len]), htt_drop] at hdrop
                exact h_tt_ne_lp hdrop.symm
            · 
              apply h_edge_zero_of_v_ne
              intro hv_eq
              have hdrop := congrArg (List.drop n) hv_eq
              have hr_eq : r = n + (r - n) := by omega
              rw [hd_drop, hg1_eq, hr_eq, h_append_set_right _ _ (r - n) hv₀_len,
                  List.drop_left' hv₀_len] at hdrop
              have hget_k : (g.1.drop n).getD (r - n) false = false := by
                have h1 := hgr_f
                rw [hg1_eq, hr_eq, h_append_getD_right _ _ (r - n) hv₀_len] at h1
                exact h1
              have hsurv : g.1.drop n = r2LoopBits v ∨ g.1.drop n = r2IdBits v ∨ g.1.drop n = [true, true] := by
                rcases hg_cases with ⟨hlp, _⟩ | hid | htt
                · exact Or.inl hlp
                · exact Or.inr (Or.inl hid)
                · exact Or.inr (Or.inr htt)
              rw [h_set_surv_flip (g.1.drop n) (r - n) hsurv (by omega) hget_k] at hdrop
              exact h_tt_ne_lp hdrop.symm
        · rfl
    have hH_zero : ∀ x : LinkLeeGen → ℚ,
        (∀ d, C₀.gens.contains d = true → d.1.drop n = r2LoopBits v →
          d.2.1.getD lp false = false → x d = 0) →
        gaussH C₀ piv₁ x = 0 := by
      intro x hx
      funext b
      simp only [gaussH, Pi.zero_apply]
      by_cases hb : (C₀.gens.contains b && piv₁.isB b) = true
      · rw [if_pos hb]
        rw [Bool.and_eq_true] at hb
        obtain ⟨hd_gens, hd_drop, hd_lp⟩ := (hD₁Char (piv₁.mate b)).mpr
          ((h_isPivotD_iff C₀ piv₁ (piv₁.mate b)).mpr ⟨b, hb.1, hb.2, rfl⟩)
        have hval0 : inGenList C₀.gens x (piv₁.mate b) = 0 := by
          unfold inGenList
          rw [if_pos hd_gens]
          exact hx (piv₁.mate b) hd_gens hd_drop hd_lp
        rw [hval0, mul_zero]
      · rw [if_neg hb]
    have hHF : gaussH C₀ piv₁ (C₀.diff a₀) = 0 := hH_zero _ h_diff_vanish_D₁
    have hF_eq : gaussF C₀ piv₁ a = a₀ := by
      change a₀ - gaussH C₀ piv₁ (C₀.diff a₀) = a₀
      rw [hHF, sub_zero]
    change gaussG C₀ piv₁ (C₀.diff (gaussF C₀ piv₁ a)) = inGenList C₁.gens (C₀.diff a₀)
    rw [hF_eq]
    simp only [gaussG]
    have hHG : gaussH C₀ piv₁ (inGenList C₀.gens (C₀.diff a₀)) = 0 := by
      apply hH_zero
      intro d hd_gens hd_drop hd_lp
      unfold inGenList
      rw [if_pos hd_gens]
      exact h_diff_vanish_D₁ d hd_gens hd_drop hd_lp
    rw [hHG, h_lin_zero C₀.diff hValC₀.2.1, sub_zero]
    exact h_inGen_sub C₁.gens C₀.gens (C₀.diff a₀) (fun g hg => ((hC₁Gens g).mp hg).1)

  
  
  
  have hValC₁ : IsValidFilteredComplex C₁ := (hGauss M' C₀ piv₁ hValC₀ hPiv₁).1

  have h_isB2_iff : ∀ b : LinkLeeGen,
      piv₂.isB b = true ↔
        b.1.length = n + 2 ∧ b.1.drop n = r2LoopBits v ∧ b.2.1.getD lp false = true := by
    intro b
    change ((b.1.length == n + 2) && (b.1.drop n == r2LoopBits v) && b.2.1.getD lp false) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

  have hMate2Eq : ∀ b : LinkLeeGen, C₁.gens.contains b = true → piv₂.isB b = true →
      piv₂.mate b = (b.1.take n ++ [true, true],
        setCircleLabelFlat (n + 2) C_loop (b.2.1.getD p_em false) b.2.1, b.2.2) := by
    intro b hb hisB
    have hb₀ : C₀.gens.contains b = true := ((hC₁Gens b).mp hb).1
    obtain ⟨hval_b, _⟩ := (hC₀_gens b).mp hb₀
    obtain ⟨hb1_len, _, _⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
    obtain ⟨_, hb1_drop, _⟩ := (h_isB2_iff b).mp hisB
    obtain ⟨hv₀_len, _, hb1_eq⟩ := h_split_w b.1 hb1_len
    rw [hb1_drop] at hb1_eq
    let v₀ := b.1.take n
    let v_lp := v₀ ++ r2LoopBits v
    let v_tt := v₀ ++ [true, true]
    have hv'_eq : b.1.set r_merge true = v_tt := by
      rw [hb1_eq, h_append_set_right v₀ (r2LoopBits v) (r2MergeOff v) hv₀_len, h_set_lp_merge]
    rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc_pem_lt, _, _, _, _, hc_cm_spec, _⟩
    dsimp only at hc_cm_spec
    rcases hc_cm_spec with ⟨hcm_loop, _, _, hcm_sub⟩
    change (b.1.set r_merge true,
      setCircleLabelFlat (n + 2) (circleOfFlat D' (b.1.set r_merge true) (4 * r_merge))
        (b.2.1.getD p_em false) b.2.1, b.2.2) = _
    rw [hv'_eq]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    apply h_bool_list_ext _ _ (h_set_len _ _ _) (h_set_len _ _ _)
    intro q hq
    rw [h_set_getD _ _ _ q hq, h_set_getD _ _ _ q hq]
    cases hq_loop : C_loop.contains q
    · cases hcm_q : (circleOfFlat D' v_tt (4 * r_merge)).contains q
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hcm_sub q hcm_q with hmem | hsc
        · rw [List.contains_iff_mem.mpr hmem] at hq_loop; cases hq_loop
        · rw [← hb1_eq] at hsc
          exact (h_fp_const b.1 b.2.1 hval_b p_em hc_pem_lt q hsc).symm
    · rw [if_pos (hcm_loop q (List.contains_iff_mem.mp hq_loop)), if_pos rfl]

  have hPiv₂ : ValidBlockPivot C₁ piv₂ := by
    have hPiv₂_part1 : ∀ b : LinkLeeGen, C₁.gens.contains b = true → piv₂.isB b = true →
        C₁.gens.contains (piv₂.mate b) = true ∧
        piv₂.isB (piv₂.mate b) = false ∧
        C₁.homGr (piv₂.mate b) = C₁.homGr b + 1 ∧
        C₁.qGr (piv₂.mate b) = C₁.qGr b ∧
        (piv₂.sgn b = 1 ∨ piv₂.sgn b = -1) := by
      intro b hb hisB
      have hmate := hMate2Eq b hb hisB
      have hb₀ : C₀.gens.contains b = true := ((hC₁Gens b).mp hb).1
      obtain ⟨hval_b, hff_len⟩ := (hC₀_gens b).mp hb₀
      obtain ⟨hb1_len, hfp_len, hfp_inv⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
      obtain ⟨_, hb1_drop, hblp_true⟩ := (h_isB2_iff b).mp hisB
      obtain ⟨hv₀_len, _, hb1_eq⟩ := h_split_w b.1 hb1_len
      rw [hb1_drop] at hb1_eq
      let v₀ := b.1.take n
      let v_ff := v₀ ++ [false, false]
      let v_lp := v₀ ++ r2LoopBits v
      let v_tt := v₀ ++ [true, true]
      let b_ext := b.2.1.getD p_em false
      let fout := setCircleLabelFlat (n + 2) C_loop b_ext b.2.1
      rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
        ⟨_, _, hc_reps_ff_lt, hc_reps_tt, hc_reps_lp, _,
         hc_loop_bounds, _, _, hc_loop_closed, _, _, _, hc_pem_lt,
         hc_pem_not_loop, hc_res_pem_not_loop, _, hc_merge_ports_all, _⟩
      have hfout_rmerge : ∀ j < 4, fout.getD (4 * r_merge + j) false = b_ext := by
        intro j hj
        have hlt : 4 * r_merge + j < 4 * (n + 2) := by omega
        rcases hc_merge_ports_all j hj with hmem | heq | heq
        · rw [h_set_getD _ _ _ _ hlt, if_pos (List.contains_iff_mem.mpr hmem)]
        · rw [heq, h_set_getD _ _ _ p_em hc_pem_lt,
              if_neg (by rw [List.contains_iff_mem]; exact hc_pem_not_loop)]
        · rw [heq, h_set_getD _ _ _ _ (h_res_lt v_lp p_em hc_pem_lt),
              if_neg (by rw [List.contains_iff_mem]; exact hc_res_pem_not_loop)]
          have hinv := (hfp_inv p_em hc_pem_lt).2
          rw [hb1_eq] at hinv
          exact hinv
      have hmate_gens₀ : C₀.gens.contains (piv₂.mate b) = true := by
        rw [hmate, hC₀_gens]
        refine ⟨(h_valid_iff v_tt fout).mpr ⟨by simp [v_tt, v₀, hv₀_len], h_set_len _ _ _, ?_⟩, hff_len⟩
        intro p hp
        have ha_lt := h_arc_lt p hp
        have hr_lt := h_res_lt v_tt p hp
        have hcl_a : C_loop.contains (sigmaArcFlat D' p) = C_loop.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hc_loop_closed p hp).1.symm
        constructor
        · rw [h_set_getD _ _ _ _ ha_lt, h_set_getD _ _ _ p hp, hcl_a]
          cases C_loop.contains p
          · exact (hfp_inv p hp).1
          · rfl
        · by_cases hdiv : p / 4 = r_merge
          · have hqdiv : (sigmaResFlat v_tt p) / 4 = r_merge := (h_res_div v_tt p).trans hdiv
            have hp_eq : p = 4 * r_merge + p % 4 := by omega
            have hq_eq : sigmaResFlat v_tt p = 4 * r_merge + (sigmaResFlat v_tt p) % 4 := by omega
            rw [hq_eq, hp_eq, hfout_rmerge _ (Nat.mod_lt _ (by decide)),
                hfout_rmerge _ (Nat.mod_lt _ (by decide))]
          · have hv_eq : v_tt.getD (p / 4) false = v_lp.getD (p / 4) false := by
              have hset : v_tt = v_lp.set r_merge true := by
                rw [h_append_set_right v₀ (r2LoopBits v) (r2MergeOff v) hv₀_len, h_set_lp_merge]
              rw [hset, h_getD_set_ne v_lp r_merge (p / 4) true (Ne.symm hdiv)]
            rw [h_res_congr v_tt v_lp p hv_eq]
            have hr_lp_lt := h_res_lt v_lp p hp
            have hcl_r : C_loop.contains (sigmaResFlat v_lp p) = C_loop.contains p := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.contains_iff_mem]
              exact (hc_loop_closed p hp).2.symm
            rw [h_set_getD _ _ _ _ hr_lp_lt, h_set_getD _ _ _ p hp, hcl_r]
            cases C_loop.contains p
            · have hinv := (hfp_inv p hp).2
              rw [hb1_eq] at hinv
              exact hinv
            · rfl
      have hmate_gens₁ : C₁.gens.contains (piv₂.mate b) = true := by
        rw [hC₁Gens]
        refine ⟨hmate_gens₀, Or.inr (Or.inr ?_)⟩
        rw [hmate, List.drop_left' hv₀_len]
      have hmate_notB : piv₂.isB (piv₂.mate b) = false := by
        rw [Bool.eq_false_iff]
        intro hB
        obtain ⟨_, hdrop, _⟩ := (h_isB2_iff (piv₂.mate b)).mp hB
        rw [hmate, List.drop_left' hv₀_len] at hdrop
        exact h_tt_ne_lp hdrop
      have hmate_hom : C₁.homGr (piv₂.mate b) = C₁.homGr b + 1 := by
        change linkLeeHomGrading M' (piv₂.mate b).1 = linkLeeHomGrading M' b.1 + 1
        unfold linkLeeHomGrading
        rw [hmate]
        dsimp only
        conv_rhs => rw [hb1_eq]
        exact h_hom_step2 v₀
      have hmate_q : C₁.qGr (piv₂.mate b) = C₁.qGr b := by
        change linkLeeQuantumGrading M' (piv₂.mate b) = linkLeeQuantumGrading M' b
        unfold linkLeeQuantumGrading linkLeePGrading linkLeeHomGrading leePGrading
        rw [hmate]
        dsimp only
        have hp_eq : ((circleRepsFlat D' b.1).map (fun p => if b.2.1.getD p false then (1 : ℤ) else -1)).sum =
            ((circleRepsFlat D' v_tt).map (fun p => if fout.getD p false then (1 : ℤ) else -1)).sum + 1 := by
          conv_lhs => rw [hb1_eq]
          rw [hc_reps_lp, hc_reps_tt, List.map_append, List.sum_append]
          have hmap_eq : (circleRepsFlat D' v_ff).map (fun p => if b.2.1.getD p false then (1 : ℤ) else -1) =
              (circleRepsFlat D' v_ff).map (fun p => if fout.getD p false then (1 : ℤ) else -1) := by
            apply List.map_congr_left
            intro r hr
            have hr_lt := hc_reps_ff_lt r hr
            have hr_nloop : C_loop.contains r = false := by
              apply Bool.eq_false_iff.mpr
              intro hc
              have := (hc_loop_bounds r (List.contains_iff_mem.mp hc)).1
              omega
            rw [h_set_getD _ _ _ r (by omega), hr_nloop]
            rfl
          rw [hmap_eq]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          change _ + (if b.2.1.getD lp false then (1 : ℤ) else -1) = _
          rw [hblp_true]
          simp only [↓reduceIte]
          rfl
        have hhom := h_hom_step2 v₀
        dsimp only [v₀] at hhom
        rw [← hb1_eq] at hhom
        dsimp only [v_tt, v₀] at hp_eq ⊢
        change (((circleRepsFlat D' (b.1.take n ++ [true, true])).map
            (fun p => if fout.getD p false then (1 : ℤ) else -1)).sum +
            ((b.2.2.map (fun x => if x then (1 : ℤ) else -1)).sum) +
            leeHomGrading D' (b.1.take n ++ [true, true]) +
            (numPosCrossings D' : ℤ) - (numNegCrossings D' : ℤ)) =
          (((circleRepsFlat D' b.1).map (fun p => if b.2.1.getD p false then (1 : ℤ) else -1)).sum +
            ((b.2.2.map (fun x => if x then (1 : ℤ) else -1)).sum) + leeHomGrading D' b.1 +
            (numPosCrossings D' : ℤ) - (numNegCrossings D' : ℤ))
        omega
      exact ⟨hmate_gens₁, hmate_notB, hmate_hom, hmate_q, h_koszul_pm1 b.1 r_merge⟩

    have hPiv₂_inj : ∀ b₁ b₂ : LinkLeeGen,
        C₁.gens.contains b₁ = true → C₁.gens.contains b₂ = true →
        piv₂.isB b₁ = true → piv₂.isB b₂ = true →
        piv₂.mate b₁ = piv₂.mate b₂ → b₁ = b₂ := by
      intro b₁ b₂ hb₁ hb₂ hisB₁ hisB₂ heq
      rw [hMate2Eq b₁ hb₁ hisB₁, hMate2Eq b₂ hb₂ hisB₂] at heq
      obtain ⟨hval₁, _⟩ := (hC₀_gens b₁).mp ((hC₁Gens b₁).mp hb₁).1
      obtain ⟨hval₂, _⟩ := (hC₀_gens b₂).mp ((hC₁Gens b₂).mp hb₂).1
      obtain ⟨hb1_len₁, hfp_len₁, _⟩ := (h_valid_iff b₁.1 b₁.2.1).mp hval₁
      obtain ⟨hb1_len₂, hfp_len₂, _⟩ := (h_valid_iff b₂.1 b₂.2.1).mp hval₂
      obtain ⟨_, hdrop₁, hlp₁⟩ := (h_isB2_iff b₁).mp hisB₁
      obtain ⟨_, hdrop₂, hlp₂⟩ := (h_isB2_iff b₂).mp hisB₂
      obtain ⟨hv₀_len₁, _, hb1_eq₁⟩ := h_split_w b₁.1 hb1_len₁
      obtain ⟨hv₀_len₂, _, hb1_eq₂⟩ := h_split_w b₂.1 hb1_len₂
      have hv_eq := congrArg Prod.fst heq
      have hfp_fout_eq := congrArg (fun x => x.2.1) heq
      have hff_eq : b₁.2.2 = b₂.2.2 := congrArg (fun x => x.2.2) heq
      have htake_eq : b₁.1.take n = b₂.1.take n := by
        have h1 := congrArg (List.take n) hv_eq
        rwa [List.take_left' hv₀_len₁, List.take_left' hv₀_len₂] at h1
      have hb1_fst_eq : b₁.1 = b₂.1 := by
        rw [hb1_eq₁, hb1_eq₂, hdrop₁, hdrop₂, htake_eq]
      rcases hCircle.2.2.2.2.2.2 (b₁.1.take n) hv₀_len₁ with
        ⟨_, _, _, _, _, _, _, _, hc_loop_iff, _⟩
      have hfp_eq : b₁.2.1 = b₂.2.1 := by
        apply h_bool_list_ext _ _ hfp_len₁ hfp_len₂
        intro p hp
        cases hp_loop : C_loop.contains p
        · have hfout_p := congrArg (fun l => l.getD p false) hfp_fout_eq
          dsimp only at hfout_p
          simp only [h_set_getD _ _ _ p hp, hp_loop, Bool.false_eq_true, ↓reduceIte] at hfout_p
          exact hfout_p
        · have hb1_vlp : b₁.1 = b₁.1.take n ++ r2LoopBits v := by rwa [hdrop₁] at hb1_eq₁
          have hsc : sameCircleFlat D' b₁.1 lp p = true := by
            rw [hb1_vlp]
            exact (hc_loop_iff p hp).mp (List.contains_iff_mem.mp hp_loop)
          have hc₁ := (h_fp_const b₁.1 b₁.2.1 hval₁ lp h_lp_lt p hsc).trans hlp₁
          have hc₂ := (h_fp_const b₂.1 b₂.2.1 hval₂ lp h_lp_lt p (hb1_fst_eq ▸ hsc)).trans hlp₂
          exact hc₁.trans hc₂.symm
      exact Prod.ext hb1_fst_eq (Prod.ext hfp_eq hff_eq)

    refine ⟨hPiv₂_part1, hPiv₂_inj, ?_⟩
    intro b₁ b₂ hb₁ hb₂ hisB₁ hisB₂
    have hd₂_gens₁ : C₁.gens.contains (piv₂.mate b₂) = true := (hPiv₂_part1 b₂ hb₂ hisB₂).1
    have hb₁_gens₀ : C₀.gens.contains b₁ = true := ((hC₁Gens b₁).mp hb₁).1
    have hb₂_gens₀ : C₀.gens.contains b₂ = true := ((hC₁Gens b₂).mp hb₂).1
    have hd₂_gens₀ : C₀.gens.contains (piv₂.mate b₂) = true := ((hC₁Gens (piv₂.mate b₂)).mp hd₂_gens₁).1
    rw [hC₁Diff, h_inGen_delta C₁.gens b₁ hb₁]
    unfold inGenList
    rw [ite_cond_eq_true _ _ (eq_true hd₂_gens₁), h_diff_single_gen b₁ (piv₂.mate b₂) hb₁_gens₀ hd₂_gens₀]
    unfold linkLeeDiffCoeffInt
    have hd₂_eq := hMate2Eq b₂ hb₂ hisB₂
    have hd₂_ff : (piv₂.mate b₂).2.2 = b₂.2.2 := by rw [hd₂_eq]
    by_cases hff : b₁.2.2 = b₂.2.2
    · have hbeq_ff : (b₁.2.2 == (piv₂.mate b₂).2.2) = true := beq_iff_eq.mpr (hff.trans hd₂_ff.symm)
      rw [ite_cond_eq_true _ _ (eq_true hbeq_ff)]
      obtain ⟨hval₁, _⟩ := (hC₀_gens b₁).mp hb₁_gens₀
      obtain ⟨hb1_len₁, _, _⟩ := (h_valid_iff b₁.1 b₁.2.1).mp hval₁
      obtain ⟨_, hdrop₁, hlp₁⟩ := (h_isB2_iff b₁).mp hisB₁
      obtain ⟨hv₀_len₁, _, hb1_eq₁⟩ := h_split_w b₁.1 hb1_len₁
      rw [hdrop₁] at hb1_eq₁
      obtain ⟨hval₂, _⟩ := (hC₀_gens b₂).mp hb₂_gens₀
      obtain ⟨hb1_len₂, _, _⟩ := (h_valid_iff b₂.1 b₂.2.1).mp hval₂
      obtain ⟨hv₀_len₂, _, _⟩ := h_split_w b₂.1 hb1_len₂
      unfold leeDiffCoeffInt
      rw [ite_cond_eq_true _ _ (eq_true hval₁)]
      have hsum_r := h_sum_single (List.range D'.length) r_merge
        (fun r => leeEdgeCoeffInt D' (b₁.1, b₁.2.1) ((piv₂.mate b₂).1, (piv₂.mate b₂).2.1) r)
        List.nodup_range
        (List.mem_range.mpr (by rw [hD'_len]; exact h_rmerge_lt))
        (fun r _ hr_ne => by
          apply h_edge_zero_of_v_ne
          intro hv_eq
          have h1 := congrArg (fun l => l.getD r_merge false) hv_eq
          rw [h_getD_set_ne b₁.1 r r_merge true hr_ne,
              hb1_eq₁, h_append_getD_right _ (r2LoopBits v) (r2MergeOff v) hv₀_len₁,
              h_lp_get_merge] at h1
          have hd₂_get : (piv₂.mate b₂).1.getD r_merge false = true := by
            rw [hd₂_eq]
            dsimp only
            rw [h_append_getD_right (b₂.1.take n) [true, true] (r2MergeOff v) hv₀_len₂,
                h_tt_get_merge]
          rw [hd₂_get] at h1
          exact Bool.noConfusion h1)
      rw [hsum_r]
      let v₀ := b₁.1.take n
      rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len₁ with
        ⟨_, _, _, _, _, _, _, _, hc_loop_iff, _, _, _, hc_merge_diff, _, _, _, hc_merge_ports02, _⟩
      have hv₁_r : b₁.1.getD r_merge false = false := by
        rw [hb1_eq₁, h_append_getD_right v₀ (r2LoopBits v) (r2MergeOff v) hv₀_len₁, h_lp_get_merge]
      have hsc_diff : (!sameCircleFlat D' b₁.1 (4 * r_merge) (4 * r_merge + 2)) = true := by
        rw [hb1_eq₁, hc_merge_diff]; rfl
      have hb02_eq : (b₁.2.1.getD (4 * r_merge) false == b₁.2.1.getD (4 * r_merge + 2) false) =
          b₁.2.1.getD p_em false := by
        rcases hc_merge_ports02 with ⟨hm0, hm2⟩ | ⟨hm0, hm2⟩
        · have hb0_true : b₁.2.1.getD (4 * r_merge) false = true := by
            have hsc : sameCircleFlat D' b₁.1 lp (4 * r_merge) = true := by
              rw [hb1_eq₁]; exact (hc_loop_iff (4 * r_merge) (by omega)).mp hm0
            exact (h_fp_const b₁.1 b₁.2.1 hval₁ lp h_lp_lt (4 * r_merge) hsc).trans hlp₁
          have hm2' : 4 * r_merge + 2 = p_em := hm2
          rw [hb0_true, hm2']; simp
        · have hb2_true : b₁.2.1.getD (4 * r_merge + 2) false = true := by
            have hsc : sameCircleFlat D' b₁.1 lp (4 * r_merge + 2) = true := by
              rw [hb1_eq₁]; exact (hc_loop_iff (4 * r_merge + 2) (by omega)).mp hm2
            exact (h_fp_const b₁.1 b₁.2.1 hval₁ lp h_lp_lt (4 * r_merge + 2) hsc).trans hlp₁
          have hm0' : 4 * r_merge = p_em := hm0
          rw [hb2_true, hm0']; simp
      simp only [leeEdgeCoeffInt, hD'_len, hv₁_r, Bool.false_eq_true, ↓reduceIte, hsc_diff, hb02_eq]
      have h_match_iff : (((piv₂.mate b₂).1, (piv₂.mate b₂).2.1) == (b₁.1.set r_merge true,
          setCircleLabelFlat (n + 2) (circleOfFlat D' (b₁.1.set r_merge true) (4 * r_merge))
            (b₁.2.1.getD p_em false) b₁.2.1)) = decide (b₁ = b₂) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro hpair
          have hmate_eq : piv₂.mate b₂ = piv₂.mate b₁ :=
            Prod.ext (Prod.mk.inj hpair).1
              (Prod.ext (Prod.mk.inj hpair).2 (hd₂_ff.trans hff.symm))
          exact (hPiv₂_inj b₂ b₁ hb₂ hb₁ hisB₂ hisB₁ hmate_eq).symm
        · rintro rfl
          rfl
      rw [h_match_iff]
      by_cases hbeq : b₁ = b₂ <;> simp [hbeq, piv₂, r2Piv2, r_merge]
    · have hbeq_ff : (b₁.2.2 == (piv₂.mate b₂).2.2) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hff (h.trans hd₂_ff))
      have hne : b₁ ≠ b₂ := fun h => hff (congrArg (fun x => x.2.2) h)
      simp only [hbeq_ff, Bool.false_eq_true, ↓reduceIte, if_neg hne]
      norm_num

  have hD₂Char : ∀ d : LinkLeeGen,
      (C₀.gens.contains d = true ∧ d.1.drop n = [true, true]) ↔
      isPivotD C₁ piv₂ d = true := by
    intro d
    rw [h_isPivotD_iff]
    constructor
    · rintro ⟨hd_gens, hd_drop⟩
      obtain ⟨hval_d, hff_len⟩ := (hC₀_gens d).mp hd_gens
      obtain ⟨hd1_len, hfp'_len, hfp'_inv⟩ := (h_valid_iff d.1 d.2.1).mp hval_d
      obtain ⟨hv₀_len, _, hd1_eq⟩ := h_split_w d.1 hd1_len
      rw [hd_drop] at hd1_eq
      let v₀ := d.1.take n
      let v_lp := v₀ ++ r2LoopBits v
      let v_tt := v₀ ++ [true, true]
      rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
        ⟨_, _, _, _, _, _, _, hc_lp_mem, _, hc_loop_closed, _, _, _, hc_pem_lt,
         hc_pem_not_loop, _, _, _, hc_cm_spec, _⟩
      dsimp only at hc_cm_spec
      rcases hc_cm_spec with ⟨hcm_loop, hcm_pem, hcm_ports, _⟩
      let fp := setCircleLabelFlat (n + 2) C_loop true d.2.1
      let b : LinkLeeGen := (v_lp, fp, d.2.2)
      have hfp'_rmerge : ∀ j < 4, d.2.1.getD (4 * r_merge + j) false = d.2.1.getD (4 * r_merge) false := by
        intro j hj
        have hsc : sameCircleFlat D' d.1 (4 * r_merge) (4 * r_merge + j) = true := by
          rw [hd1_eq]; exact hcm_ports j hj
        exact h_fp_const d.1 d.2.1 hval_d (4 * r_merge) (by omega) (4 * r_merge + j) hsc
      have hb_gens₀ : C₀.gens.contains b = true := by
        rw [hC₀_gens]
        refine ⟨(h_valid_iff v_lp fp).mpr ⟨by simp [v_lp, v₀, hv₀_len, h_lp_bits_len],
          h_set_len _ _ _, ?_⟩, hff_len⟩
        intro p hp
        have ha_lt := h_arc_lt p hp
        have hr_lt := h_res_lt v_lp p hp
        have hcl_a : C_loop.contains (sigmaArcFlat D' p) = C_loop.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hc_loop_closed p hp).1.symm
        have hcl_r : C_loop.contains (sigmaResFlat v_lp p) = C_loop.contains p := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          exact (hc_loop_closed p hp).2.symm
        constructor
        · rw [h_set_getD _ _ _ _ ha_lt, h_set_getD _ _ _ p hp, hcl_a]
          cases C_loop.contains p
          · exact (hfp'_inv p hp).1
          · rfl
        · rw [h_set_getD _ _ _ _ hr_lt, h_set_getD _ _ _ p hp, hcl_r]
          cases C_loop.contains p
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hdiv : p / 4 = r_merge
            · have hqdiv : (sigmaResFlat v_lp p) / 4 = r_merge := (h_res_div v_lp p).trans hdiv
              have hp_eq : p = 4 * r_merge + p % 4 := by omega
              have hq_eq : sigmaResFlat v_lp p = 4 * r_merge + (sigmaResFlat v_lp p) % 4 := by omega
              rw [hq_eq, hp_eq, hfp'_rmerge _ (Nat.mod_lt _ (by decide)),
                  hfp'_rmerge _ (Nat.mod_lt _ (by decide))]
            · have hv_eq : v_lp.getD (p / 4) false = v_tt.getD (p / 4) false := by
                have hset : v_tt = v_lp.set r_merge true := by
                  rw [h_append_set_right v₀ (r2LoopBits v) (r2MergeOff v) hv₀_len, h_set_lp_merge]
                rw [hset, h_getD_set_ne v_lp r_merge (p / 4) true (Ne.symm hdiv)]
              rw [h_res_congr v_lp v_tt p hv_eq]
              have hinv := (hfp'_inv p hp).2
              rw [hd1_eq] at hinv
              exact hinv
          · rfl
      have hfp_lp : fp.getD lp false = true := by
        rw [h_set_getD _ _ _ lp h_lp_lt, if_pos (List.contains_iff_mem.mpr hc_lp_mem)]
      have hb_gens₁ : C₁.gens.contains b = true := by
        rw [hC₁Gens]
        exact ⟨hb_gens₀, Or.inl ⟨List.drop_left' hv₀_len, hfp_lp⟩⟩
      have hb_isB : piv₂.isB b = true :=
        (h_isB2_iff b).mpr ⟨by simp [b, v_lp, v₀, hv₀_len, h_lp_bits_len],
          List.drop_left' hv₀_len, hfp_lp⟩
      refine ⟨b, hb_gens₁, hb_isB, ?_⟩
      rw [hMate2Eq b hb_gens₁ hb_isB]
      dsimp only [b]
      rw [List.take_left' hv₀_len]
      refine Prod.ext hd1_eq.symm (Prod.ext ?_ rfl)
      have hfp_pem : fp.getD p_em false = d.2.1.getD p_em false := by
        rw [h_set_getD _ _ _ p_em hc_pem_lt,
            if_neg (by rw [List.contains_iff_mem]; exact hc_pem_not_loop)]
      have hpem_eq_r : d.2.1.getD p_em false = d.2.1.getD (4 * r_merge) false := by
        have hsc : sameCircleFlat D' d.1 (4 * r_merge) p_em = true := by
          rw [hd1_eq]; exact hcm_pem
        exact h_fp_const d.1 d.2.1 hval_d (4 * r_merge) (by omega) p_em hsc
      apply h_bool_list_ext _ _ (h_set_len _ _ _) hfp'_len
      intro p hp
      rw [hfp_pem, h_set_getD _ _ _ p hp, h_set_getD _ _ _ p hp]
      cases hp_loop : C_loop.contains p
      · rfl
      · simp only [↓reduceIte]
        have hsc : sameCircleFlat D' d.1 (4 * r_merge) p = true := by
          rw [hd1_eq]; exact hcm_loop p (List.contains_iff_mem.mp hp_loop)
        exact hpem_eq_r.trans (h_fp_const d.1 d.2.1 hval_d (4 * r_merge) (by omega) p hsc).symm
    · rintro ⟨b, hb_gens₁, hb_isB, rfl⟩
      have hd_gens₁ := (hPiv₂.1 b hb_gens₁ hb_isB).1
      have hd_gens₀ := ((hC₁Gens (piv₂.mate b)).mp hd_gens₁).1
      obtain ⟨hval_b, _⟩ := (hC₀_gens b).mp ((hC₁Gens b).mp hb_gens₁).1
      obtain ⟨hb1_len, _, _⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
      obtain ⟨hv₀_len, _, _⟩ := h_split_w b.1 hb1_len
      rw [hMate2Eq b hb_gens₁ hb_isB] at hd_gens₀ ⊢
      exact ⟨hd_gens₀, List.drop_left' hv₀_len⟩

  have hC₂Gens : ∀ g : LinkLeeGen,
      C₂.gens.contains g = true ↔ C₀.gens.contains g = true ∧ g.1.drop n = r2IdBits v := by
    intro g
    change (remGens C₁ piv₂).contains g = true ↔ _
    rw [h_remGens_iff, ← hD₂Char, hC₁Gens]
    constructor
    · rintro ⟨⟨hg₀, hcases⟩, hnotB, hnotD⟩
      obtain ⟨hval_g, _⟩ := (hC₀_gens g).mp hg₀
      obtain ⟨hg1_len, _, _⟩ := (h_valid_iff g.1 g.2.1).mp hval_g
      rcases hcases with ⟨hlp, hglp⟩ | hid | htt
      · exfalso
        have hB : piv₂.isB g = true := (h_isB2_iff g).mpr ⟨hg1_len, hlp, hglp⟩
        rw [hB] at hnotB; cases hnotB
      · exact ⟨hg₀, hid⟩
      · exfalso; exact hnotD ⟨hg₀, htt⟩
    · rintro ⟨hg₀, hid⟩
      refine ⟨⟨hg₀, Or.inr (Or.inl hid)⟩, ?_, ?_⟩
      · rw [Bool.eq_false_iff]
        intro hB
        obtain ⟨_, hlp, _⟩ := (h_isB2_iff g).mp hB
        exact h_id_ne_lp (hid.symm.trans hlp)
      · rintro ⟨_, htt⟩
        exact h_tt_ne_id (htt.symm.trans hid)

  have hC₂Diff : ∀ g : LinkLeeGen, C₂.gens.contains g = true →
      C₂.diff (deltaLeeGen g) = inGenList C₂.gens (C₀.diff (deltaLeeGen g)) := by
    have h_B₂_vanish : ∀ (u : LinkLeeGen → ℚ) (g' : LinkLeeGen),
        (∀ b : LinkLeeGen, u b ≠ 0 → C₁.gens.contains b = true ∧ piv₂.isB b = true) →
        C₂.gens.contains g' = true →
        C₁.diff u g' = 0 := by
      intro u g' hu hg'
      obtain ⟨hg'₀, hg'_id⟩ := (hC₂Gens g').mp hg'
      have hg'₁ : C₁.gens.contains g' = true :=
        (hC₁Gens g').mpr ⟨hg'₀, Or.inr (Or.inl hg'_id)⟩
      rw [hC₁Diff]
      have hu_in : inGenList C₁.gens u = u := by
        funext b
        unfold inGenList
        by_cases hub : u b = 0
        · simp [hub]
        · rw [if_pos (hu b hub).1]
      rw [hu_in]
      unfold inGenList
      rw [if_pos hg'₁]
      change linkLeeDiff M' u g' = 0
      unfold linkLeeDiff
      change (if C₀.gens.contains g' then _ else _) = 0
      rw [if_pos hg'₀]
      apply List.sum_eq_zero
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨b, _, rfl⟩
      by_cases hub : u b = 0
      · rw [hub, zero_mul]
      · obtain ⟨hb₁, hisB⟩ := hu b hub
        have hb₀ : C₀.gens.contains b = true := ((hC₁Gens b).mp hb₁).1
        obtain ⟨hval_b, _⟩ := (hC₀_gens b).mp hb₀
        obtain ⟨hb1_len, _, _⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
        obtain ⟨_, hb_drop, _⟩ := (h_isB2_iff b).mp hisB
        obtain ⟨hv₀_len, _, hb1_eq⟩ := h_split_w b.1 hb1_len
        rw [hb_drop] at hb1_eq
        suffices hcoeff : linkLeeDiffCoeffInt M' b g' = 0 by
          rw [hcoeff]; simp
        unfold linkLeeDiffCoeffInt
        split_ifs
        · unfold leeDiffCoeffInt
          rw [if_pos hval_b]
          apply List.sum_eq_zero
          intro z hz
          rw [List.mem_map] at hz
          rcases hz with ⟨r, hr_mem, rfl⟩
          rw [List.mem_range, hD'_len] at hr_mem
          by_cases hbr : b.1.getD r false = true
          · simp only [leeEdgeCoeffInt, hbr, ↓reduceIte]
          · have hbr_f : b.1.getD r false = false := Bool.eq_false_iff.mpr hbr
            apply h_edge_zero_of_v_ne
            intro hv_eq
            have hdrop := congrArg (List.drop n) hv_eq
            by_cases hr_lt : r < n
            · rw [hg'_id, hb1_eq, List.set_append_left _ _ (by omega),
                  List.drop_left' (by simp [hv₀_len])] at hdrop
              exact h_id_ne_lp hdrop
            · have hr_eq : r = n + (r - n) := by omega
              have hget_k : (r2LoopBits v).getD (r - n) false = false := by
                have h1 := hbr_f
                rw [hb1_eq, hr_eq, h_append_getD_right _ (r2LoopBits v) (r - n) hv₀_len] at h1
                exact h1
              rw [hg'_id, hb1_eq, hr_eq, h_append_set_right _ (r2LoopBits v) (r - n) hv₀_len,
                  List.drop_left' hv₀_len,
                  h_set_surv_flip (r2LoopBits v) (r - n) (Or.inl rfl) (by omega) hget_k] at hdrop
              exact h_tt_ne_id hdrop.symm
        · rfl

    have h_gaussH2_supp : ∀ (x : LinkLeeGen → ℚ) (b : LinkLeeGen),
        gaussH C₁ piv₂ x b ≠ 0 → C₁.gens.contains b = true ∧ piv₂.isB b = true := by
      intro x b hne
      simp only [gaussH] at hne
      by_cases hb : (C₁.gens.contains b && piv₂.isB b) = true
      · exact Bool.and_eq_true_iff.mp hb
      · rw [if_neg hb] at hne; exact False.elim (hne rfl)

    intro g hg
    have hg₀ : C₀.gens.contains g = true := ((hC₂Gens g).mp hg).1
    have hg_id : g.1.drop n = r2IdBits v := ((hC₂Gens g).mp hg).2
    have hg₁ : C₁.gens.contains g = true := (hC₁Gens g).mpr ⟨hg₀, Or.inr (Or.inl hg_id)⟩
    change gaussG C₁ piv₂ (C₁.diff (gaussF C₁ piv₂ (deltaLeeGen g))) = _
    have ha₀_eq : inGenList (remGens C₁ piv₂) (deltaLeeGen g) = deltaLeeGen g :=
      h_inGen_delta C₂.gens g hg
    let b_F := gaussH C₁ piv₂ (C₁.diff (deltaLeeGen g))
    have hF_eq : gaussF C₁ piv₂ (deltaLeeGen g) = deltaLeeGen g - b_F := by
      change inGenList (remGens C₁ piv₂) (deltaLeeGen g) -
        gaussH C₁ piv₂ (C₁.diff (inGenList (remGens C₁ piv₂) (deltaLeeGen g))) = _
      rw [ha₀_eq]
    rw [hF_eq]
    let y := C₁.diff (deltaLeeGen g - b_F)
    have hy_in : inGenList C₁.gens y = y := by
      funext x
      unfold inGenList
      by_cases hyx : y x = 0
      · simp [hyx]
      · rw [if_pos (hValC₁.2.2.1 _ x hyx)]
    let b_G := gaussH C₁ piv₂ y
    have hG_eq : gaussG C₁ piv₂ y = inGenList C₂.gens (y - C₁.diff b_G) := by
      simp only [gaussG, hy_in]
      rfl
    rw [hG_eq]
    funext g'
    change (if C₂.gens.contains g' then (y - C₁.diff b_G) g' else 0) =
      (if C₂.gens.contains g' then C₀.diff (deltaLeeGen g) g' else 0)
    cases hg' : C₂.gens.contains g'
    · rfl
    · simp only [↓reduceIte]
      have hy_lin : y = C₁.diff (deltaLeeGen g) - C₁.diff b_F :=
        h_lin_sub C₁.diff hValC₁.2.1 (deltaLeeGen g) b_F
      have hvF : C₁.diff b_F g' = 0 := h_B₂_vanish b_F g' (h_gaussH2_supp _) hg'
      have hvG : C₁.diff b_G g' = 0 := h_B₂_vanish b_G g' (h_gaussH2_supp _) hg'
      have hg'₁ : C₁.gens.contains g' = true :=
        (hC₁Gens g').mpr ⟨((hC₂Gens g').mp hg').1, Or.inr (Or.inl ((hC₂Gens g').mp hg').2)⟩
      have hd₁_eq : C₁.diff (deltaLeeGen g) g' = C₀.diff (deltaLeeGen g) g' := by
        rw [hC₁Diff, h_inGen_delta C₁.gens g hg₁]
        unfold inGenList
        rw [if_pos hg'₁]
      change (y - C₁.diff b_G) g' = C₀.diff (deltaLeeGen g) g'
      rw [hy_lin]
      simp only [Pi.sub_apply, hvF, hvG, sub_zero, hd₁_eq]

  
  
  
  have h_state_not_in : ∀ (w : List Bool) (cP cF : ℕ → Bool) (g : LinkLeeGen),
      (allValidLinkLeeGens M').contains g = false →
      leeStateVec M' w cP cF g = 0 := by
    intro w cP cF g hnot
    unfold leeStateVec
    simp only [hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

  have h_state_ne : ∀ (w : List Bool) (cP cF : ℕ → Bool) (g : LinkLeeGen),
      g.1 ≠ w → leeStateVec M' w cP cF g = 0 := by
    intro w cP cF g hne
    unfold leeStateVec
    have hbeq : (g.1 == w) = false := beq_eq_false_iff_ne.mpr hne
    simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

  have h_state_eq : ∀ (w : List Bool) (cP cF : ℕ → Bool) (g : LinkLeeGen),
      C₀.gens.contains g = true → g.1 = w →
      leeStateVec M' w cP cF g =
        (((circleRepsFlat D' w).map (fun p =>
          if (!cP p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod) *
        (((List.range M'.numFree).map (fun u =>
          if (!cF u) && g.2.2.getD u false then (-1 : ℚ) else 1)).prod) := by
    intro w cP cF g hg hgw
    have hg' : (allValidLinkLeeGens M').contains g = true := hg
    unfold leeStateVec
    simp only [hg', hgw, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rfl

  have h_state_len_guard : ∀ (w : List Bool) (cP cF : ℕ → Bool) (z : LinkLeeGen → ℚ),
      w.length ≠ n + 2 → innerLinkLee M' (leeStateVec M' w cP cF) z = 0 := by
    intro w cP cF z hlen
    unfold innerLinkLee
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨g, hg_mem, rfl⟩
    have hg₀ : C₀.gens.contains g = true := List.contains_iff_mem.mpr hg_mem
    obtain ⟨hval_g, _⟩ := (hC₀_gens g).mp hg₀
    obtain ⟨hg1_len, _, _⟩ := (h_valid_iff g.1 g.2.1).mp hval_g
    have hne : g.1 ≠ w := fun heq => hlen (heq ▸ hg1_len)
    rw [h_state_ne w cP cF g hne, zero_mul]

  have h_inner_zero_left : ∀ z : LinkLeeGen → ℚ, innerLinkLee M' 0 z = 0 := by
    intro z
    unfold innerLinkLee
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨g, _, rfl⟩
    simp

  have h_inner_inGen : ∀ (gens : List LinkLeeGen) (u z : LinkLeeGen → ℚ),
      innerLinkLee M' u (inGenList gens z) = innerLinkLee M' (inGenList gens u) z := by
    intro gens u z
    unfold innerLinkLee inGenList
    apply congrArg List.sum
    apply List.map_congr_left
    intro g _
    cases gens.contains g <;> simp

  have h_inner_sub_smul : ∀ (c : ℚ) (u₁ u₂ z : LinkLeeGen → ℚ),
      innerLinkLee M' (fun g => c * (u₁ g - u₂ g)) z =
        c * (innerLinkLee M' u₁ z - innerLinkLee M' u₂ z) := by
    intro c u₁ u₂ z
    unfold innerLinkLee
    induction (allValidLinkLeeGens M') with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

  have h_inner_add_left : ∀ (u₁ u₂ z : LinkLeeGen → ℚ),
      ((allValidLinkLeeGens M').map (fun g => (u₁ g + u₂ g) * z g)).sum =
        innerLinkLee M' u₁ z + innerLinkLee M' u₂ z := by
    intro u₁ u₂ z
    unfold innerLinkLee
    induction (allValidLinkLeeGens M') with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

  have h_disagree_loop : ∀ (κP κF cP cP' cF : ℕ → Bool),
      (∀ p ∈ C_loop, 4 * n ≤ p ∧ p < 4 * (n + 2)) →
      (∀ p : ℕ, C_loop.contains p = false → cP' p = cP p) →
      ((∃ p ∈ extP, cP p ≠ κP p) ∨ (∃ u < M'.numFree, cF u ≠ κF u)) →
      ((∃ p ∈ extP, cP' p ≠ κP p) ∨ (∃ u < M'.numFree, cF u ≠ κF u)) := by
    intro κP κF cP cP' cF hbounds hagree hdis
    rcases hdis with ⟨p, hp_ext, hp_ne⟩ | hfree
    · refine Or.inl ⟨p, hp_ext, ?_⟩
      have hp_lt : p < 4 * n := List.mem_range.mp hp_ext
      have hp_nloop : C_loop.contains p = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        have := (hbounds p (List.contains_iff_mem.mp hc)).1
        omega
      rw [hagree p hp_nloop]
      exact hp_ne
    · exact Or.inr hfree

  have hExt₁ : PivotPreservesExtColor M' C₀ extP piv₁ := by
    intro κP κF z _ hz
    constructor
    · 
      intro w cPort cFree hcPort hDisagree
      change innerLinkLee M' (leeStateVec M' w cPort cFree) (inGenList C₁.gens z) = 0
      by_cases hw : w.length = n + 2
      · rw [h_inner_inGen C₁.gens (leeStateVec M' w cPort cFree) z]
        obtain ⟨hv₀_len, ht_len, hw_eq⟩ := h_split_w w hw
        let v₀ := w.take n
        let v_ff := v₀ ++ [false, false]
        let v_lp := v₀ ++ r2LoopBits v
        let s := leeStateVec M' w cPort cFree
        rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
          ⟨_, _, hc_reps_ff_lt, _, hc_reps_lp, _, hc_loop_bounds, hc_lp_mem, _, hc_loop_closed, _⟩
        rcases h_tail_cases (w.drop n) ht_len with hff | hlp | hid | htt
        · have hs_zero : inGenList C₁.gens s = 0 := by
            funext g
            unfold inGenList
            cases hg₁ : C₁.gens.contains g
            · rfl
            · simp only [↓reduceIte, Pi.zero_apply]
              apply h_state_ne
              intro hgw
              have hdrop : g.1.drop n = [false, false] := by rw [hgw, hff]
              rcases ((hC₁Gens g).mp hg₁).2 with ⟨hlp_g, _⟩ | hid_g | htt_g
              · exact h_lp_ne_ff (hlp_g.symm.trans hdrop)
              · exact h_id_ne_ff (hid_g.symm.trans hdrop)
              · exact h_tt_ne_ff (htt_g.symm.trans hdrop)
          change innerLinkLee M' (inGenList C₁.gens s) z = 0
          rw [hs_zero]
          exact h_inner_zero_left z
        · 
          have hw_vlp : w = v_lp := by rw [hw_eq, hlp]
          let cPort_b := fun (b_val : Bool) (p : ℕ) => if C_loop.contains p then b_val else cPort p
          have hcPort_b_inv : ∀ b_val : Bool, ∀ p < 4 * M'.crossings.length,
              cPort_b b_val (sigmaArcFlat M'.crossings p) = cPort_b b_val p ∧
              cPort_b b_val (sigmaResFlat w p) = cPort_b b_val p := by
            intro b_val p hp
            have hp' : p < 4 * (n + 2) := by rwa [← hD'_len]
            have hcl_a : C_loop.contains (sigmaArcFlat D' p) = C_loop.contains p := by
              apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem]
              exact (hc_loop_closed p hp').1.symm
            have hcl_r : C_loop.contains (sigmaResFlat w p) = C_loop.contains p := by
              rw [hw_vlp]
              apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem]
              exact (hc_loop_closed p hp').2.symm
            dsimp only [cPort_b]
            change (if C_loop.contains (sigmaArcFlat D' p) then b_val else cPort (sigmaArcFlat D' p)) = _ ∧ _
            rw [hcl_a, hcl_r]
            cases C_loop.contains p
            · exact hcPort p hp
            · exact ⟨rfl, rfl⟩
          have hz_T := hz w (cPort_b true) cFree (hcPort_b_inv true)
            (h_disagree_loop κP κF cPort (cPort_b true) cFree hc_loop_bounds
              (fun p hp => by simp only [cPort_b, hp, Bool.false_eq_true, ↓reduceIte]) hDisagree)
          have hz_F := hz w (cPort_b false) cFree (hcPort_b_inv false)
            (h_disagree_loop κP κF cPort (cPort_b false) cFree hc_loop_bounds
              (fun p hp => by simp only [cPort_b, hp, Bool.false_eq_true, ↓reduceIte]) hDisagree)
          let s_T := leeStateVec M' w (cPort_b true) cFree
          let s_F := leeStateVec M' w (cPort_b false) cFree
          let ε_lp : ℚ := if cPort lp then 1 else -1
          have hs_decomp : inGenList C₁.gens s = fun g => (ε_lp / 2) * (s_T g - s_F g) := by
            funext g
            unfold inGenList
            cases hg₀ : (allValidLinkLeeGens M').contains g
            · have hs0 := h_state_not_in w cPort cFree g hg₀
              have hsT0 := h_state_not_in w (cPort_b true) cFree g hg₀
              have hsF0 := h_state_not_in w (cPort_b false) cFree g hg₀
              dsimp only [s, s_T, s_F]
              rw [hs0, hsT0, hsF0]
              cases C₁.gens.contains g <;> simp
            · by_cases hgw : g.1 = w
              · have hg₀' : C₀.gens.contains g = true := hg₀
                have hs_val := h_state_eq w cPort cFree g hg₀' hgw
                have hsT_val := h_state_eq w (cPort_b true) cFree g hg₀' hgw
                have hsF_val := h_state_eq w (cPort_b false) cFree g hg₀' hgw
                dsimp only [s, s_T, s_F]
                rw [hs_val, hsT_val, hsF_val]
                have hreps_eq : circleRepsFlat D' w = circleRepsFlat D' v_ff ++ [lp] := by
                  rw [hw_vlp, hc_reps_lp]
                rw [hreps_eq, List.map_append, List.prod_append, List.map_append, List.prod_append,
                    List.map_append, List.prod_append]
                have hmap_T : (circleRepsFlat D' v_ff).map (fun p =>
                    if (!(cPort_b true p)) && g.2.1.getD p false then (-1 : ℚ) else 1) =
                    (circleRepsFlat D' v_ff).map (fun p =>
                    if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1) := by
                  apply List.map_congr_left
                  intro r hr
                  have hr_lt := hc_reps_ff_lt r hr
                  have hr_nl : C_loop.contains r = false := by
                    apply Bool.eq_false_iff.mpr; intro hc
                    have := (hc_loop_bounds r (List.contains_iff_mem.mp hc)).1; omega
                  simp only [cPort_b, hr_nl, Bool.false_eq_true, ↓reduceIte]
                have hmap_F : (circleRepsFlat D' v_ff).map (fun p =>
                    if (!(cPort_b false p)) && g.2.1.getD p false then (-1 : ℚ) else 1) =
                    (circleRepsFlat D' v_ff).map (fun p =>
                    if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1) := by
                  apply List.map_congr_left
                  intro r hr
                  have hr_lt := hc_reps_ff_lt r hr
                  have hr_nl : C_loop.contains r = false := by
                    apply Bool.eq_false_iff.mpr; intro hc
                    have := (hc_loop_bounds r (List.contains_iff_mem.mp hc)).1; omega
                  simp only [cPort_b, hr_nl, Bool.false_eq_true, ↓reduceIte]
                rw [hmap_T, hmap_F]
                have hlp_in : C_loop.contains lp = true := List.contains_iff_mem.mpr hc_lp_mem
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                  cPort_b, hlp_in, ↓reduceIte]
                cases hglp : g.2.1.getD lp false
                · have hg₁_f : C₁.gens.contains g = false := by
                    apply Bool.eq_false_iff.mpr
                    intro hg₁
                    rcases ((hC₁Gens g).mp hg₁).2 with ⟨_, ht_lp⟩ | hid_g | htt_g
                    · rw [hglp] at ht_lp; cases ht_lp
                    · rw [hgw, hlp] at hid_g; exact h_id_ne_lp hid_g.symm
                    · rw [hgw, hlp] at htt_g; exact h_tt_ne_lp htt_g.symm
                  rw [hg₁_f]
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
                  ring
                · have hg₁_t : C₁.gens.contains g = true :=
                    (hC₁Gens g).mpr ⟨hg₀', Or.inl ⟨by rw [hgw, hlp], hglp⟩⟩
                  rw [hg₁_t]
                  dsimp only [ε_lp]
                  cases cPort lp <;> simp <;> ring
              · have hs0 := h_state_ne w cPort cFree g hgw
                have hsT0 := h_state_ne w (cPort_b true) cFree g hgw
                have hsF0 := h_state_ne w (cPort_b false) cFree g hgw
                dsimp only [s, s_T, s_F]
                rw [hs0, hsT0, hsF0]
                cases C₁.gens.contains g <;> simp
          change innerLinkLee M' (inGenList C₁.gens s) z = 0
          rw [hs_decomp, h_inner_sub_smul, hz_T, hz_F]
          ring
        · 
          have hs_eq : inGenList C₁.gens s = s := by
            funext g
            unfold inGenList
            cases hg₀ : (allValidLinkLeeGens M').contains g
            · have hs0 := h_state_not_in w cPort cFree g hg₀
              dsimp only [s]; rw [hs0]; simp
            · by_cases hgw : g.1 = w
              · have hg₁ : C₁.gens.contains g = true :=
                  (hC₁Gens g).mpr ⟨hg₀, Or.inr (Or.inl (by rw [hgw, hid]))⟩
                simp only [hg₁, ↓reduceIte]
              · have hs0 := h_state_ne w cPort cFree g hgw
                dsimp only [s]; rw [hs0]; simp
          change innerLinkLee M' (inGenList C₁.gens s) z = 0
          rw [hs_eq]
          exact hz w cPort cFree hcPort hDisagree
        · 
          have hs_eq : inGenList C₁.gens s = s := by
            funext g
            unfold inGenList
            cases hg₀ : (allValidLinkLeeGens M').contains g
            · have hs0 := h_state_not_in w cPort cFree g hg₀
              dsimp only [s]; rw [hs0]; simp
            · by_cases hgw : g.1 = w
              · have hg₁ : C₁.gens.contains g = true :=
                  (hC₁Gens g).mpr ⟨hg₀, Or.inr (Or.inr (by rw [hgw, htt]))⟩
                simp only [hg₁, ↓reduceIte]
              · have hs0 := h_state_ne w cPort cFree g hgw
                dsimp only [s]; rw [hs0]; simp
          change innerLinkLee M' (inGenList C₁.gens s) z = 0
          rw [hs_eq]
          exact hz w cPort cFree hcPort hDisagree
      · exact h_state_len_guard w cPort cFree _ hw

    · 
      intro w cPort cFree hcPort hDisagree
      by_cases hw : w.length = n + 2
      · obtain ⟨hv₀_len, ht_len, hw_eq⟩ := h_split_w w hw
        let v₀ := w.take n
        let v_ff := v₀ ++ [false, false]
        let v_lp := v₀ ++ r2LoopBits v
        let s := leeStateVec M' w cPort cFree
        by_cases ht_ff : w.drop n = [false, false]
        · have hw_vff : w = v_ff := by rw [hw_eq, ht_ff]
          rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
            ⟨_, _, hc_reps_ff_lt, _, hc_reps_lp, _,
             hc_loop_bounds, hc_lp_mem, _, hc_loop_closed, hc_split_same, _⟩
          have hcPort' : ∀ p < 4 * (n + 2),
              cPort (sigmaArcFlat D' p) = cPort p ∧ cPort (sigmaResFlat w p) = cPort p :=
            fun p hp => hcPort p (by rw [hD'_len]; exact hp)
          have hcPort_rsplit : ∀ j < 4, cPort (4 * r_split + j) = cPort (4 * r_split) := by
            have hw_r : w.getD r_split false = false := by
              rw [hw_vff, h_append_getD_right v₀ [false, false] (r2SplitOff v) hv₀_len, h_ff_get_split]
            have h02 : cPort (4 * r_split + 2) = cPort (4 * r_split) := by
              have hsc : sameCircleFlat D' w (4 * r_split) (4 * r_split + 2) = true := by
                rw [hw_vff]; exact hc_split_same
              exact h_circle_const w cPort hcPort' (4 * r_split) (by omega) (4 * r_split + 2) hsc
            have h01 : cPort (4 * r_split + 1) = cPort (4 * r_split) := by
              have h := (hcPort' (4 * r_split) (by omega)).2
              rw [h_res_false_0 w r_split hw_r] at h; exact h
            have h23 : cPort (4 * r_split + 3) = cPort (4 * r_split + 2) := by
              have h := (hcPort' (4 * r_split + 2) (by omega)).2
              rw [h_res_false_2 w r_split hw_r] at h; exact h
            intro j hj
            rcases j with _ | ⟨_ | ⟨_ | ⟨_ | j⟩⟩⟩
            · rfl
            · exact h01
            · exact h02
            · exact h23.trans h02
            · omega
          let cPort_b := fun (b_val : Bool) (p : ℕ) => if C_loop.contains p then b_val else cPort p
          have hcPort_b_inv : ∀ b_val : Bool, ∀ p < 4 * M'.crossings.length,
              cPort_b b_val (sigmaArcFlat M'.crossings p) = cPort_b b_val p ∧
              cPort_b b_val (sigmaResFlat v_lp p) = cPort_b b_val p := by
            intro b_val p hp
            have hp' : p < 4 * (n + 2) := by rwa [← hD'_len]
            have hcl_a : C_loop.contains (sigmaArcFlat D' p) = C_loop.contains p := by
              apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem]
              exact (hc_loop_closed p hp').1.symm
            have hcl_r : C_loop.contains (sigmaResFlat v_lp p) = C_loop.contains p := by
              apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem]
              exact (hc_loop_closed p hp').2.symm
            dsimp only [cPort_b]
            change (if C_loop.contains (sigmaArcFlat D' p) then b_val else cPort (sigmaArcFlat D' p)) = _ ∧ _
            rw [hcl_a, hcl_r]
            constructor
            · cases C_loop.contains p
              · exact (hcPort' p hp').1
              · rfl
            · cases C_loop.contains p
              · simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hdiv : p / 4 = r_split
                · have hqdiv : (sigmaResFlat v_lp p) / 4 = r_split := (h_res_div v_lp p).trans hdiv
                  have hp_eq : p = 4 * r_split + p % 4 := by omega
                  have hq_eq : sigmaResFlat v_lp p = 4 * r_split + (sigmaResFlat v_lp p) % 4 := by omega
                  rw [hq_eq, hp_eq, hcPort_rsplit _ (Nat.mod_lt _ (by decide)),
                      hcPort_rsplit _ (Nat.mod_lt _ (by decide))]
                · have hv_eq : v_lp.getD (p / 4) false = w.getD (p / 4) false := by
                    have hset : v_lp = w.set r_split true := by
                      rw [hw_vff, h_append_set_right v₀ [false, false] (r2SplitOff v) hv₀_len, h_set_ff_split]
                    rw [hset, h_getD_set_ne w r_split (p / 4) true (Ne.symm hdiv)]
                  rw [h_res_congr v_lp w p hv_eq]
                  exact (hcPort' p hp').2
              · rfl
          have hz_T := hz v_lp (cPort_b true) cFree (hcPort_b_inv true)
            (h_disagree_loop κP κF cPort (cPort_b true) cFree hc_loop_bounds
              (fun p hp => by simp only [cPort_b, hp, Bool.false_eq_true, ↓reduceIte]) hDisagree)
          have hz_F := hz v_lp (cPort_b false) cFree (hcPort_b_inv false)
            (h_disagree_loop κP κF cPort (cPort_b false) cFree hc_loop_bounds
              (fun p hp => by simp only [cPort_b, hp, Bool.false_eq_true, ↓reduceIte]) hDisagree)
          let s'_T := leeStateVec M' v_lp (cPort_b true) cFree
          let s'_F := leeStateVec M' v_lp (cPort_b false) cFree
          let B_ff := (allValidLinkLeeGens M').filter (fun b => b.1 == w)
          let D_lp := (allValidLinkLeeGens M').filter (fun d => (d.1 == v_lp) && !d.2.1.getD lp false)
          have hB_isB : ∀ b ∈ B_ff, C₀.gens.contains b = true ∧ b.1 = w ∧ piv₁.isB b = true := by
            intro b hb
            rw [List.mem_filter, beq_iff_eq] at hb
            have hb₀ : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb.1
            exact ⟨hb₀, hb.2, (h_isB1_iff b).mpr ⟨by rw [hb.2, hw], by rw [hb.2, ht_ff]⟩⟩
          have hPerm1 : (B_ff.map piv₁.mate).Perm D_lp := by
            have hB_nd : B_ff.Nodup := hValC₀.1.filter _
            have hD_nd : D_lp.Nodup := hValC₀.1.filter _
            have hmap_nd : (B_ff.map piv₁.mate).Nodup :=
              hB_nd.map_on (fun b₁ hb₁ b₂ hb₂ heq =>
                hPiv₁.2.1 b₁ b₂ (hB_isB b₁ hb₁).1 (hB_isB b₂ hb₂).1
                  (hB_isB b₁ hb₁).2.2 (hB_isB b₂ hb₂).2.2 heq)
            rw [List.perm_ext_iff_of_nodup hmap_nd hD_nd]
            intro d
            rw [List.mem_map, List.mem_filter]
            constructor
            · rintro ⟨b, hb_B, rfl⟩
              obtain ⟨hb₀, hbw, hisB⟩ := hB_isB b hb_B
              have hd₀ : C₀.gens.contains (piv₁.mate b) = true := (hPiv₁.1 b hb₀ hisB).1
              refine ⟨List.contains_iff_mem.mp hd₀, ?_⟩
              rw [hMate1Eq b hb₀ hisB]
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
              refine ⟨by rw [hbw], ?_⟩
              rw [h_set_getD _ _ _ lp h_lp_lt, if_pos (List.contains_iff_mem.mpr hc_lp_mem)]
            · rintro ⟨hd_mem, hd_pred⟩
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hd_pred
              have hd₀ : C₀.gens.contains d = true := List.contains_iff_mem.mpr hd_mem
              have hd_drop : d.1.drop n = r2LoopBits v := by
                rw [hd_pred.1]; exact List.drop_left' hv₀_len
              obtain ⟨b, hb₀, hisB, hmate_d⟩ :=
                (h_isPivotD_iff C₀ piv₁ d).mp ((hD₁Char d).mp ⟨hd₀, hd_drop, hd_pred.2⟩)
              refine ⟨b, ?_, hmate_d⟩
              rw [List.mem_filter, beq_iff_eq]
              refine ⟨List.contains_iff_mem.mp hb₀, ?_⟩
              obtain ⟨hval_b, _⟩ := (hC₀_gens b).mp hb₀
              obtain ⟨hb1_len, _, _⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
              obtain ⟨hbn_len, _, hb1_eq⟩ := h_split_w b.1 hb1_len
              obtain ⟨_, hb_drop⟩ := (h_isB1_iff b).mp hisB
              have hmate_fst := congrArg Prod.fst (hmate_d.symm.trans (hMate1Eq b hb₀ hisB))
              dsimp only at hmate_fst
              rw [hd_pred.1] at hmate_fst
              have htake_eq : b.1.take n = v₀ := by
                have h1 := congrArg (List.take n) hmate_fst
                rw [List.take_left' hv₀_len, List.take_left' hbn_len] at h1
                exact h1.symm
              rw [hb1_eq, hb_drop, htake_eq, hw_vff]
          let σ₁ : ℚ := (koszulSignInt w r_split : ℚ)
          have h_lhs_filter : innerLinkLee M' s (gaussH C₀ piv₁ z) =
              ((B_ff.map (fun b => (σ₁ / 2) * ((s'_T (piv₁.mate b) + s'_F (piv₁.mate b)) * z (piv₁.mate b)))).sum) := by
            unfold innerLinkLee
            rw [h_sum_filter (allValidLinkLeeGens M') (fun b => b.1 == w)
              (fun b => s b * gaussH C₀ piv₁ z b)
              (fun b _ hneq => by
                rw [beq_eq_false_iff_ne] at hneq
                dsimp only [s]; rw [h_state_ne w cPort cFree b hneq, zero_mul])]
            apply congrArg List.sum
            apply List.map_congr_left
            intro b hb_B
            obtain ⟨hb₀, hbw, hisB⟩ := hB_isB b hb_B
            have hd₀ : C₀.gens.contains (piv₁.mate b) = true := (hPiv₁.1 b hb₀ hisB).1
            have hmate_eq := hMate1Eq b hb₀ hisB
            have hH_val : gaussH C₀ piv₁ z b = σ₁ * z (piv₁.mate b) := by
              simp only [gaussH, inGenList, hb₀, hisB, Bool.and_self, ↓reduceIte, hd₀]
              change (koszulSignInt b.1 r_split : ℚ) * z (piv₁.mate b) = _
              rw [hbw]
            have hd_fst : (piv₁.mate b).1 = v_lp := by rw [hmate_eq]; dsimp only; rw [hbw]
            have h_two_sb : 2 * s b = s'_T (piv₁.mate b) + s'_F (piv₁.mate b) := by
              dsimp only [s, s'_T, s'_F]
              rw [h_state_eq w cPort cFree b hb₀ hbw,
                  h_state_eq v_lp (cPort_b true) cFree (piv₁.mate b) hd₀ hd_fst,
                  h_state_eq v_lp (cPort_b false) cFree (piv₁.mate b) hd₀ hd_fst]
              rw [hw_vff, hc_reps_lp, List.map_append, List.prod_append, List.map_append, List.prod_append]
              have hd_ff : (piv₁.mate b).2.2 = b.2.2 := by rw [hmate_eq]
              have hd_lp_f : (piv₁.mate b).2.1.getD lp false = false := by
                rw [hmate_eq]; dsimp only
                rw [h_set_getD _ _ _ lp h_lp_lt, if_pos (List.contains_iff_mem.mpr hc_lp_mem)]
              have hmap_b : ∀ b_val : Bool,
                  (circleRepsFlat D' v_ff).map (fun p =>
                    if (!(cPort_b b_val p)) && (piv₁.mate b).2.1.getD p false then (-1 : ℚ) else 1) =
                  (circleRepsFlat D' v_ff).map (fun p =>
                    if (!cPort p) && b.2.1.getD p false then (-1 : ℚ) else 1) := by
                intro b_val
                apply List.map_congr_left
                intro r hr
                have hr_lt := hc_reps_ff_lt r hr
                have hr_nl : C_loop.contains r = false := by
                  apply Bool.eq_false_iff.mpr; intro hc
                  have := (hc_loop_bounds r (List.contains_iff_mem.mp hc)).1; omega
                have hd_r : (piv₁.mate b).2.1.getD r false = b.2.1.getD r false := by
                  rw [hmate_eq]; dsimp only
                  rw [h_set_getD _ _ _ r (by omega), hr_nl]; rfl
                simp only [cPort_b, hr_nl, hd_r, Bool.false_eq_true, ↓reduceIte]
              rw [hmap_b true, hmap_b false, hd_ff]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                show 4 * M.crossings.length + r2LpOff v = lp from rfl, hd_lp_f,
                Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              ring
            have h_sb_half : s b = (s'_T (piv₁.mate b) + s'_F (piv₁.mate b)) / 2 := by linarith
            rw [hH_val, h_sb_half]
            ring
          have h_rhs_Dlp : ((D_lp.map (fun d => (s'_T d + s'_F d) * z d)).sum) =
              innerLinkLee M' s'_T z + innerLinkLee M' s'_F z := by
            rw [← h_inner_add_left s'_T s'_F z]
            symm
            apply h_sum_filter (allValidLinkLeeGens M')
              (fun d => (d.1 == v_lp) && !d.2.1.getD lp false)
              (fun d => (s'_T d + s'_F d) * z d)
            intro d hd_mem hpred_f
            by_cases hdv : d.1 = v_lp
            · have hdlp_t : d.2.1.getD lp false = true := by
                simp only [hdv, beq_self_eq_true, Bool.true_and, Bool.not_eq_false'] at hpred_f
                exact hpred_f
              have hd₀ : C₀.gens.contains d = true := List.contains_iff_mem.mpr hd_mem
              have hsum_d : s'_T d + s'_F d = 0 := by
                dsimp only [s'_T, s'_F]
                rw [h_state_eq v_lp (cPort_b true) cFree d hd₀ hdv,
                    h_state_eq v_lp (cPort_b false) cFree d hd₀ hdv,
                    hc_reps_lp, List.map_append, List.prod_append, List.map_append, List.prod_append]
                have hmap_eq : (circleRepsFlat D' v_ff).map (fun p =>
                    if (!(cPort_b true p)) && d.2.1.getD p false then (-1 : ℚ) else 1) =
                    (circleRepsFlat D' v_ff).map (fun p =>
                    if (!(cPort_b false p)) && d.2.1.getD p false then (-1 : ℚ) else 1) := by
                  apply List.map_congr_left
                  intro r hr
                  have hr_lt := hc_reps_ff_lt r hr
                  have hr_nl : C_loop.contains r = false := by
                    apply Bool.eq_false_iff.mpr; intro hc
                    have := (hc_loop_bounds r (List.contains_iff_mem.mp hc)).1; omega
                  simp only [cPort_b, hr_nl, Bool.false_eq_true, ↓reduceIte]
                have hlp_in : C_loop.contains lp = true := List.contains_iff_mem.mpr hc_lp_mem
                rw [hmap_eq]
                simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                  cPort_b, show 4 * M.crossings.length + r2LpOff v = lp from rfl,
                  hlp_in, hdlp_t, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
                  Bool.false_eq_true, ↓reduceIte]
                dsimp only [D', v_ff]
                ring
              rw [hsum_d, zero_mul]
            · dsimp only [s'_T, s'_F]
              rw [h_state_ne v_lp (cPort_b true) cFree d hdv,
                  h_state_ne v_lp (cPort_b false) cFree d hdv, add_zero, zero_mul]
          have h_map_comp1 : B_ff.map (fun b => (s'_T (piv₁.mate b) + s'_F (piv₁.mate b)) * z (piv₁.mate b)) =
              (B_ff.map piv₁.mate).map (fun d => (s'_T d + s'_F d) * z d) := by
            rw [List.map_map]; rfl
          rw [h_lhs_filter, h_sum_mul_const (σ₁ / 2) B_ff _, h_map_comp1,
              (hPerm1.map _).sum_eq, h_rhs_Dlp, hz_T, hz_F]
          ring
        · 
          unfold innerLinkLee
          apply List.sum_eq_zero
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨g, _, rfl⟩
          by_cases hgw : g.1 = w
          · have hnotB : piv₁.isB g = false := by
              apply Bool.eq_false_iff.mpr
              intro hB
              exact ht_ff (hgw ▸ ((h_isB1_iff g).mp hB).2)
            simp only [gaussH, hnotB, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
          · rw [h_state_ne w cPort cFree g hgw, zero_mul]
      · exact h_state_len_guard w cPort cFree _ hw

  have hExt₂ : PivotPreservesExtColor M' C₁ extP piv₂ := by
    intro κP κF z _ hz
    constructor
    · 
      intro w cPort cFree hcPort hDisagree
      change innerLinkLee M' (leeStateVec M' w cPort cFree) (inGenList C₂.gens z) = 0
      by_cases hw : w.length = n + 2
      · rw [h_inner_inGen C₂.gens (leeStateVec M' w cPort cFree) z]
        let s := leeStateVec M' w cPort cFree
        by_cases ht_id : w.drop n = r2IdBits v
        · have hs_eq : inGenList C₂.gens s = s := by
            funext g
            unfold inGenList
            cases hg₀ : (allValidLinkLeeGens M').contains g
            · have hs0 := h_state_not_in w cPort cFree g hg₀
              dsimp only [s]; rw [hs0]; simp
            · by_cases hgw : g.1 = w
              · have hg₂ : C₂.gens.contains g = true :=
                  (hC₂Gens g).mpr ⟨hg₀, by rw [hgw, ht_id]⟩
                simp only [hg₂, ↓reduceIte]
              · have hs0 := h_state_ne w cPort cFree g hgw
                dsimp only [s]; rw [hs0]; simp
          change innerLinkLee M' (inGenList C₂.gens s) z = 0
          rw [hs_eq]
          exact hz w cPort cFree hcPort hDisagree
        · have hs_zero : inGenList C₂.gens s = 0 := by
            funext g
            unfold inGenList
            cases hg₂ : C₂.gens.contains g
            · rfl
            · simp only [↓reduceIte, Pi.zero_apply]
              apply h_state_ne
              intro hgw
              exact ht_id (hgw ▸ ((hC₂Gens g).mp hg₂).2)
          change innerLinkLee M' (inGenList C₂.gens s) z = 0
          rw [hs_zero]
          exact h_inner_zero_left z
      · exact h_state_len_guard w cPort cFree _ hw

    · 
      intro w cPort cFree hcPort hDisagree
      by_cases hw : w.length = n + 2
      · obtain ⟨hv₀_len, _, hw_eq⟩ := h_split_w w hw
        let v₀ := w.take n
        let v_ff := v₀ ++ [false, false]
        let v_lp := v₀ ++ r2LoopBits v
        let v_tt := v₀ ++ [true, true]
        let s := leeStateVec M' w cPort cFree
        by_cases ht_lp : w.drop n = r2LoopBits v
        · have hw_vlp : w = v_lp := by rw [hw_eq, ht_lp]
          rcases hCircle.2.2.2.2.2.2 v₀ hv₀_len with
            ⟨_, _, hc_reps_ff_lt, hc_reps_tt, hc_reps_lp, _,
             hc_loop_bounds, _, _, hc_loop_closed, _, _, _, hc_pem_lt,
             hc_pem_not_loop, hc_res_pem_not_loop, _, hc_merge_ports_all, _⟩
          have hcPort' : ∀ p < 4 * (n + 2),
              cPort (sigmaArcFlat D' p) = cPort p ∧ cPort (sigmaResFlat w p) = cPort p :=
            fun p hp => hcPort p (by rw [hD'_len]; exact hp)
          let cPort_ext := fun p : ℕ => if C_loop.contains p then cPort p_em else cPort p
          have hcPort_rmerge : ∀ j < 4, cPort_ext (4 * r_merge + j) = cPort p_em := by
            intro j hj
            rcases hc_merge_ports_all j hj with hmem | heq | heq
            · dsimp only [cPort_ext]
              rw [if_pos (List.contains_iff_mem.mpr hmem)]
            · dsimp only [cPort_ext]
              rw [heq, if_neg (by rw [List.contains_iff_mem]; exact hc_pem_not_loop)]
            · dsimp only [cPort_ext]
              rw [heq, if_neg (by rw [List.contains_iff_mem]; exact hc_res_pem_not_loop)]
              have hinv := (hcPort' p_em hc_pem_lt).2
              rw [hw_vlp] at hinv
              exact hinv
          have hcPort_ext_inv : ∀ p < 4 * M'.crossings.length,
              cPort_ext (sigmaArcFlat M'.crossings p) = cPort_ext p ∧
              cPort_ext (sigmaResFlat v_tt p) = cPort_ext p := by
            intro p hp
            have hp' : p < 4 * (n + 2) := by rwa [← hD'_len]
            have hcl_a : C_loop.contains (sigmaArcFlat D' p) = C_loop.contains p := by
              apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem]
              exact (hc_loop_closed p hp').1.symm
            constructor
            · dsimp only [cPort_ext]
              change (if C_loop.contains (sigmaArcFlat D' p) then cPort p_em else cPort (sigmaArcFlat D' p)) = _
              rw [hcl_a]
              cases C_loop.contains p
              · exact (hcPort' p hp').1
              · rfl
            · by_cases hdiv : p / 4 = r_merge
              · have hqdiv : (sigmaResFlat v_tt p) / 4 = r_merge := (h_res_div v_tt p).trans hdiv
                have hp_eq : p = 4 * r_merge + p % 4 := by omega
                have hq_eq : sigmaResFlat v_tt p = 4 * r_merge + (sigmaResFlat v_tt p) % 4 := by omega
                rw [hq_eq, hp_eq, hcPort_rmerge _ (Nat.mod_lt _ (by decide)),
                    hcPort_rmerge _ (Nat.mod_lt _ (by decide))]
              · have hv_eq : v_tt.getD (p / 4) false = v_lp.getD (p / 4) false := by
                  have hset : v_tt = v_lp.set r_merge true := by
                    rw [h_append_set_right v₀ (r2LoopBits v) (r2MergeOff v) hv₀_len, h_set_lp_merge]
                  rw [hset, h_getD_set_ne v_lp r_merge (p / 4) true (Ne.symm hdiv)]
                rw [h_res_congr v_tt v_lp p hv_eq]
                have hcl_r : C_loop.contains (sigmaResFlat v_lp p) = C_loop.contains p := by
                  apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem]
                  exact (hc_loop_closed p hp').2.symm
                dsimp only [cPort_ext]
                rw [hcl_r]
                cases C_loop.contains p
                · have hinv := (hcPort' p hp').2
                  rw [hw_vlp] at hinv
                  exact hinv
                · rfl
          have hz_ext := hz v_tt cPort_ext cFree hcPort_ext_inv
            (h_disagree_loop κP κF cPort cPort_ext cFree hc_loop_bounds
              (fun p hp => by simp only [cPort_ext, hp, Bool.false_eq_true, ↓reduceIte]) hDisagree)
          let s_ext := leeStateVec M' v_tt cPort_ext cFree
          let B_lp := (allValidLinkLeeGens M').filter (fun b => (b.1 == w) && b.2.1.getD lp false)
          let D_tt := (allValidLinkLeeGens M').filter (fun d => d.1 == v_tt)
          have hB_isB : ∀ b ∈ B_lp,
              C₀.gens.contains b = true ∧ C₁.gens.contains b = true ∧
              b.1 = w ∧ b.2.1.getD lp false = true ∧ piv₂.isB b = true := by
            intro b hb
            rw [List.mem_filter] at hb
            rcases hb with ⟨hb_mem, hb_pred⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hb_pred
            have hb₀ : C₀.gens.contains b = true := List.contains_iff_mem.mpr hb_mem
            have hb₁ : C₁.gens.contains b = true :=
              (hC₁Gens b).mpr ⟨hb₀, Or.inl ⟨by rw [hb_pred.1, ht_lp], hb_pred.2⟩⟩
            have hisB : piv₂.isB b = true :=
              (h_isB2_iff b).mpr ⟨by rw [hb_pred.1, hw], by rw [hb_pred.1, ht_lp], hb_pred.2⟩
            exact ⟨hb₀, hb₁, hb_pred.1, hb_pred.2, hisB⟩
          have hPerm2 : (B_lp.map piv₂.mate).Perm D_tt := by
            have hB_nd : B_lp.Nodup := hValC₀.1.filter _
            have hD_nd : D_tt.Nodup := hValC₀.1.filter _
            have hmap_nd : (B_lp.map piv₂.mate).Nodup :=
              hB_nd.map_on (fun b₁ hb₁ b₂ hb₂ heq =>
                hPiv₂.2.1 b₁ b₂ (hB_isB b₁ hb₁).2.1 (hB_isB b₂ hb₂).2.1
                  (hB_isB b₁ hb₁).2.2.2.2 (hB_isB b₂ hb₂).2.2.2.2 heq)
            rw [List.perm_ext_iff_of_nodup hmap_nd hD_nd]
            intro d
            rw [List.mem_map, List.mem_filter, beq_iff_eq]
            constructor
            · rintro ⟨b, hb_B, rfl⟩
              obtain ⟨_, hb₁, hbw, _, hisB⟩ := hB_isB b hb_B
              have hd₁ : C₁.gens.contains (piv₂.mate b) = true := (hPiv₂.1 b hb₁ hisB).1
              have hd₀ : C₀.gens.contains (piv₂.mate b) = true := ((hC₁Gens _).mp hd₁).1
              refine ⟨List.contains_iff_mem.mp hd₀, ?_⟩
              rw [hMate2Eq b hb₁ hisB]
              dsimp only; rw [hbw]
            · rintro ⟨hd_mem, hd_fst⟩
              have hd₀ : C₀.gens.contains d = true := List.contains_iff_mem.mpr hd_mem
              have hd_drop : d.1.drop n = [true, true] := by
                rw [hd_fst]; exact List.drop_left' hv₀_len
              obtain ⟨b, hb₁, hisB, hmate_d⟩ :=
                (h_isPivotD_iff C₁ piv₂ d).mp ((hD₂Char d).mp ⟨hd₀, hd_drop⟩)
              refine ⟨b, ?_, hmate_d⟩
              rw [List.mem_filter]
              have hb₀ : C₀.gens.contains b = true := ((hC₁Gens b).mp hb₁).1
              obtain ⟨hval_b, _⟩ := (hC₀_gens b).mp hb₀
              obtain ⟨hb1_len, _, _⟩ := (h_valid_iff b.1 b.2.1).mp hval_b
              obtain ⟨hbn_len, _, hb1_eq⟩ := h_split_w b.1 hb1_len
              obtain ⟨_, hb_drop, hblp⟩ := (h_isB2_iff b).mp hisB
              have hmate_fst := congrArg Prod.fst (hmate_d.symm.trans (hMate2Eq b hb₁ hisB))
              dsimp only at hmate_fst
              rw [hd_fst] at hmate_fst
              have htake_eq : b.1.take n = v₀ := by
                have h1 := congrArg (List.take n) hmate_fst
                rw [List.take_left' hv₀_len, List.take_left' hbn_len] at h1
                exact h1.symm
              refine ⟨List.contains_iff_mem.mp hb₀, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq]
              refine ⟨?_, hblp⟩
              rw [hb1_eq, hb_drop, htake_eq, hw_vlp]
          let σ₂ : ℚ := (koszulSignInt w r_merge : ℚ)
          let ε_lp : ℚ := if cPort lp then 1 else -1
          have h_lhs_filter : innerLinkLee M' s (gaussH C₁ piv₂ z) =
              ((B_lp.map (fun b => (σ₂ * ε_lp) * (s_ext (piv₂.mate b) * z (piv₂.mate b)))).sum) := by
            unfold innerLinkLee
            rw [h_sum_filter (allValidLinkLeeGens M') (fun b => (b.1 == w) && b.2.1.getD lp false)
              (fun b => s b * gaussH C₁ piv₂ z b)
              (fun b _ hpred_f => by
                by_cases hbw : b.1 = w
                · have hblp_f : b.2.1.getD lp false = false := by
                    simp only [hbw, beq_self_eq_true, Bool.true_and] at hpred_f
                    exact hpred_f
                  have hnotB : piv₂.isB b = false := by
                    apply Bool.eq_false_iff.mpr; intro hB
                    have h := ((h_isB2_iff b).mp hB).2.2
                    rw [hblp_f] at h; cases h
                  simp only [gaussH, hnotB, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
                · dsimp only [s]; rw [h_state_ne w cPort cFree b hbw, zero_mul])]
            apply congrArg List.sum
            apply List.map_congr_left
            intro b hb_B
            obtain ⟨hb₀, hb₁, hbw, hblp, hisB⟩ := hB_isB b hb_B
            have hd₁ : C₁.gens.contains (piv₂.mate b) = true := (hPiv₂.1 b hb₁ hisB).1
            have hd₀ : C₀.gens.contains (piv₂.mate b) = true := ((hC₁Gens _).mp hd₁).1
            have hmate_eq := hMate2Eq b hb₁ hisB
            have hH_val : gaussH C₁ piv₂ z b = σ₂ * z (piv₂.mate b) := by
              simp only [gaussH, inGenList, hb₁, hisB, Bool.and_self, ↓reduceIte, hd₁]
              change (koszulSignInt b.1 r_merge : ℚ) * z (piv₂.mate b) = _
              rw [hbw]
            have hd_fst : (piv₂.mate b).1 = v_tt := by rw [hmate_eq]; dsimp only; rw [hbw]
            have h_sb : s b = ε_lp * s_ext (piv₂.mate b) := by
              dsimp only [s, s_ext]
              rw [h_state_eq w cPort cFree b hb₀ hbw,
                  h_state_eq v_tt cPort_ext cFree (piv₂.mate b) hd₀ hd_fst,
                  hw_vlp, hc_reps_lp, hc_reps_tt, List.map_append, List.prod_append]
              have hd_ff : (piv₂.mate b).2.2 = b.2.2 := by rw [hmate_eq]
              have hmap_eq : (circleRepsFlat D' v_ff).map (fun p =>
                  if (!cPort p) && b.2.1.getD p false then (-1 : ℚ) else 1) =
                  (circleRepsFlat D' v_ff).map (fun p =>
                  if (!cPort_ext p) && (piv₂.mate b).2.1.getD p false then (-1 : ℚ) else 1) := by
                apply List.map_congr_left
                intro r hr
                have hr_lt := hc_reps_ff_lt r hr
                have hr_nl : C_loop.contains r = false := by
                  apply Bool.eq_false_iff.mpr; intro hc
                  have := (hc_loop_bounds r (List.contains_iff_mem.mp hc)).1; omega
                have hd_r : (piv₂.mate b).2.1.getD r false = b.2.1.getD r false := by
                  rw [hmate_eq]; dsimp only
                  rw [h_set_getD _ _ _ r (by omega), hr_nl]; rfl
                simp only [cPort_ext, hr_nl, hd_r, Bool.false_eq_true, ↓reduceIte]
              rw [hmap_eq, hd_ff]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                ε_lp, show 4 * M.crossings.length + r2LpOff v = lp from rfl, hblp, Bool.and_true]
              dsimp only [D', v_ff]
              cases hcp : cPort lp
              · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]; ring
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring
            rw [hH_val, h_sb]
            ring
          have h_rhs_Dtt : ((D_tt.map (fun d => s_ext d * z d)).sum) = innerLinkLee M' s_ext z := by
            unfold innerLinkLee
            symm
            apply h_sum_filter (allValidLinkLeeGens M') (fun d => d.1 == v_tt)
              (fun d => s_ext d * z d)
            intro d _ hneq
            rw [beq_eq_false_iff_ne] at hneq
            dsimp only [s_ext]
            rw [h_state_ne v_tt cPort_ext cFree d hneq, zero_mul]
          have h_map_comp2 : B_lp.map (fun b => s_ext (piv₂.mate b) * z (piv₂.mate b)) =
              (B_lp.map piv₂.mate).map (fun d => s_ext d * z d) := by
            rw [List.map_map]; rfl
          rw [h_lhs_filter, h_sum_mul_const (σ₂ * ε_lp) B_lp _, h_map_comp2,
              (hPerm2.map _).sum_eq, h_rhs_Dtt, hz_ext, mul_zero]
        · 
          unfold innerLinkLee
          apply List.sum_eq_zero
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨g, _, rfl⟩
          by_cases hgw : g.1 = w
          · have hnotB : piv₂.isB g = false := by
              apply Bool.eq_false_iff.mpr
              intro hB
              exact ht_lp (hgw ▸ ((h_isB2_iff g).mp hB).2.1)
            simp only [gaussH, hnotB, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
          · rw [h_state_ne w cPort cFree g hgw, zero_mul]
      · exact h_state_len_guard w cPort cFree _ hw

  exact ⟨hPiv₁, hExt₁, hPiv₂, hExt₂, hC₂Gens, hC₂Diff⟩


theorem r2_reduced_id_tail_isomorphism (M M' : CheckerboardLink) (v : R2Variant)
    (C₂ : FilteredChainComplex)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hProps : DiagramCircleAndStateProps)
    (hValCM : IsValidFilteredComplex (linkComplexOf M))
    (hValC₀ : IsValidFilteredComplex (linkComplexOf M'))
    (hCircle : R2BigonCircleSpec M M' v)
    (hHomEq : C₂.homGr = (linkComplexOf M').homGr)
    (hQEq : C₂.qGr = (linkComplexOf M').qGr)
    (hC₂Gens : ∀ g : LinkLeeGen,
      C₂.gens.contains g = true ↔
        (linkComplexOf M').gens.contains g = true ∧ g.1.drop M.crossings.length = r2IdBits v)
    (hC₂Diff : ∀ g : LinkLeeGen, C₂.gens.contains g = true →
      C₂.diff (deltaLeeGen g) = inGenList C₂.gens ((linkComplexOf M').diff (deltaLeeGen g))) :
    let CM := linkComplexOf M
    let bijGen := r2BijGen M v
    let invGen := r2InvGen M.crossings.length
    (∀ g : LinkLeeGen, CM.gens.contains g = true →
      C₂.gens.contains (bijGen g) = true ∧
      invGen (bijGen g) = g ∧
      C₂.homGr (bijGen g) = CM.homGr g ∧
      C₂.qGr (bijGen g) = CM.qGr g) ∧
    (∀ g' : LinkLeeGen, C₂.gens.contains g' = true →
      CM.gens.contains (invGen g') = true ∧
      bijGen (invGen g') = g') ∧
    (∀ g g' : LinkLeeGen,
      CM.gens.contains g = true → CM.gens.contains g' = true →
      C₂.diff (deltaLeeGen (bijGen g)) (bijGen g') = CM.diff (deltaLeeGen g) g') ∧
    (∀ (v' : List Bool) (cPort' : ℕ → Bool) (cFree' : ℕ → Bool),
      (∀ p < 4 * M'.crossings.length,
        cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
        cPort' (sigmaResFlat v' p) = cPort' p) →
      (∀ g : LinkLeeGen, CM.gens.contains g = true → (bijGen g).1 ≠ v') ∨
      (∃ (v₀ : List Bool) (cPort₀ : ℕ → Bool) (ε : ℚ),
        (∀ p < 4 * M.crossings.length,
          cPort₀ (sigmaArcFlat M.crossings p) = cPort₀ p ∧
          cPort₀ (sigmaResFlat v₀ p) = cPort₀ p) ∧
        (∀ p < 4 * M.crossings.length, cPort₀ p = cPort' p) ∧
        ∀ g : LinkLeeGen, CM.gens.contains g = true →
          leeStateVec M' v' cPort' cFree' (bijGen g) =
            ε * leeStateVec M v₀ cPort₀ cFree' g)) ∧
    (∀ o₂ : List Bool × List Bool, IsValidLinkOri M o₂ →
      ∃ (v' : List Bool) (cPort' : ℕ → Bool),
        (∀ p < 4 * M'.crossings.length,
          cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
          cPort' (sigmaResFlat v' p) = cPort' p) ∧
        (∀ p < 4 * M.crossings.length, cPort' p = portRightCol M o₂ p) ∧
        ∀ g : LinkLeeGen, CM.gens.contains g = true →
          leeStateVec M' v' cPort' (freeRightCol M o₂) (bijGen g) =
            canonicalCocycle M o₂ g) :=
by
  let extFp : List Bool → List Bool := fun f₀ =>
    f₀ ++ r2IdSuf v
      (f₀.getD (sigmaArcFlat M.crossings
        (entryPortOfArc M.crossings (2 * M.crossings.length - 1))) false)
      (f₀.getD (sigmaArcFlat M.crossings
        (entryPortOfArc M.crossings (2 * M.crossings.length))) false)

  rcases hCircle with ⟨hD'len, hPosEq, hNegEq, hFreeEq, hpEx1, hpEx2, hSpecV₀⟩
  have hn' : 1 ≤ M'.crossings.length := by omega
  have hWFD' : IsWellFormedDiagram M'.crossings := by
    rcases hM'.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
    · omega
    · exact hwf
  have hSymD' : ∀ (w : List Bool) (p q : ℕ),
      p < 4 * M'.crossings.length →
      sameCircleFlat M'.crossings w p q = true →
      sameCircleFlat M'.crossings w q p = true := by
    intro w p q hp hsc
    exact (((hProps.1 M'.crossings hWFD').2 w p hp).2.2.2.1 q hsc).2
  have hTransD' : ∀ (w : List Bool) (p q r : ℕ),
      p < 4 * M'.crossings.length →
      sameCircleFlat M'.crossings w p q = true →
      sameCircleFlat M'.crossings w q r = true →
      sameCircleFlat M'.crossings w p r = true := by
    intro w p q r hp hpq hqr
    exact ((hProps.1 M'.crossings hWFD').2 w p hp).2.2.2.2.1 q r hpq hqr

  have hGensM : ∀ g : LinkLeeGen,
      (linkComplexOf M).gens.contains g = true ↔
        isValidLeeGen M.crossings (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree :=
    (hProps.2.2 M hM hn).2.1
  have hOriColM : ∀ o : List Bool × List Bool, IsValidLinkOri M o →
      ∀ p < 4 * M.crossings.length,
        portRightCol M o (sigmaArcFlat M.crossings p) = portRightCol M o p ∧
        portRightCol M o (sigmaResFlat (oriRes M o) p) = portRightCol M o p :=
    (hProps.2.2 M hM hn).2.2.1
  have hGensM' : ∀ g : LinkLeeGen,
      (linkComplexOf M').gens.contains g = true ↔
        isValidLeeGen M'.crossings (g.1, g.2.1) = true ∧ g.2.2.length = M'.numFree :=
    (hProps.2.2 M' hM' hn').2.1

  have hIdBitsLen : (r2IdBits v).length = 2 := by cases v <;> rfl
  have hIdBitsWt : ((r2IdBits v).filter (fun b => b)).length = 1 := by cases v <;> rfl
  have hIdSufLen : ∀ b₁ b₂ : Bool, (r2IdSuf v b₁ b₂).length = 8 := by
    intro b₁ b₂; cases v <;> rfl

  have hValLengths : ∀ (D₀ : PlanarDiagram) (w f : List Bool),
      isValidLeeGen D₀ (w, f) = true → w.length = D₀.length ∧ f.length = 4 * D₀.length := by
    intro D₀ w f hval
    simp only [isValidLeeGen, Bool.and_eq_true, beq_iff_eq] at hval
    exact ⟨hval.1.1, hval.1.2⟩

  have hRepLt : ∀ (D₀ : PlanarDiagram) (w : List Bool) (p : ℕ),
      p ∈ circleRepsFlat D₀ w → p < 4 * D₀.length := by
    intro D₀ w p hp
    unfold circleRepsFlat at hp
    exact List.mem_range.mp (List.mem_of_mem_filter hp)

  have hGetD_take : ∀ {α : Type} (l : List α) (d : α) (m i : ℕ),
      i < m → i < l.length → (l.take m).getD i d = l.getD i d := by
    intro α l d m i him hil
    have hlen : i < (l.take m).length := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hil, List.getElem_take]

  have hLen_setCircle : ∀ (m : ℕ) (C : List ℕ) (b : Bool) (f : List Bool),
      (setCircleLabelFlat m C b f).length = 4 * m := by
    intro m C b f
    simp [setCircleLabelFlat]

  have hGetD_setCircle : ∀ (m : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ),
      p < 4 * m →
      (setCircleLabelFlat m C b f).getD p false =
        if C.contains p then b else f.getD p false := by
    intro m C b f p hp
    have hlen : p < (setCircleLabelFlat m C b f).length := by
      rw [hLen_setCircle]; exact hp
    rw [List.getD_eq_getElem _ _ hlen]
    simp [setCircleLabelFlat]

  have hExtFp_len : ∀ f₀ : List Bool,
      f₀.length = 4 * M.crossings.length →
      (extFp f₀).length = 4 * (M.crossings.length + 2) := by
    intro f₀ hf₀
    dsimp only [extFp]
    rw [List.length_append, hf₀, hIdSufLen]
    omega

  
  have hConj1 : ∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true →
      C₂.gens.contains (r2BijGen M v g) = true ∧
      r2InvGen M.crossings.length (r2BijGen M v g) = g ∧
      C₂.homGr (r2BijGen M v g) = (linkComplexOf M).homGr g ∧
      C₂.qGr (r2BijGen M v g) = (linkComplexOf M).qGr g := by
    rintro ⟨v₀, fp₀, ff⟩ hg
    obtain ⟨hval₀, hff⟩ := (hGensM (v₀, fp₀, ff)).mp hg
    dsimp only at hval₀ hff
    obtain ⟨hv₀, hfp₀⟩ := hValLengths M.crossings v₀ fp₀ hval₀
    rcases hSpecV₀ v₀ hv₀ with
      ⟨_, _, _, _, _, hRepsEq, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, hValFwd, _, _, _⟩
    have hval' : isValidLeeGen M'.crossings (v₀ ++ r2IdBits v, extFp fp₀) = true :=
      hValFwd fp₀ hval₀
    have hC₀_mem : (linkComplexOf M').gens.contains (r2BijGen M v (v₀, fp₀, ff)) = true := by
      apply (hGensM' (r2BijGen M v (v₀, fp₀, ff))).mpr
      exact ⟨hval', hff.trans hFreeEq⟩
    have hC₂_mem : C₂.gens.contains (r2BijGen M v (v₀, fp₀, ff)) = true := by
      apply (hC₂Gens (r2BijGen M v (v₀, fp₀, ff))).mpr
      refine ⟨hC₀_mem, ?_⟩
      dsimp only [r2BijGen]
      exact List.drop_left' hv₀
    have hInv : r2InvGen M.crossings.length (r2BijGen M v (v₀, fp₀, ff)) = (v₀, fp₀, ff) := by
      dsimp only [r2InvGen, r2BijGen]
      rw [List.take_left' hv₀, List.take_left' hfp₀]
    have hHom : C₂.homGr (r2BijGen M v (v₀, fp₀, ff)) = (linkComplexOf M).homGr (v₀, fp₀, ff) := by
      rw [hHomEq]
      dsimp only [linkComplexOf, linkLeeHomGrading, leeHomGrading, r2BijGen]
      rw [List.filter_append, List.length_append, hIdBitsWt, hNegEq]
      omega
    have hQ : C₂.qGr (r2BijGen M v (v₀, fp₀, ff)) = (linkComplexOf M).qGr (v₀, fp₀, ff) := by
      have hHomM' : linkLeeHomGrading M' (v₀ ++ r2IdBits v) = linkLeeHomGrading M v₀ := by
        dsimp only [linkLeeHomGrading, leeHomGrading]
        rw [List.filter_append, List.length_append, hIdBitsWt, hNegEq]
        omega
      have hP : leePGrading M'.crossings (v₀ ++ r2IdBits v, extFp fp₀) =
          leePGrading M.crossings (v₀, fp₀) := by
        unfold leePGrading
        dsimp only
        rw [hRepsEq]
        apply congrArg List.sum
        apply List.map_congr_left
        intro p hp
        have hp_lt : p < fp₀.length := by rw [hfp₀]; exact hRepLt M.crossings v₀ p hp
        dsimp only [extFp]
        rw [List.getD_append _ _ _ _ hp_lt]
      rw [hQEq]
      dsimp only [linkComplexOf, linkLeeQuantumGrading, linkLeePGrading, r2BijGen]
      change (leePGrading M'.crossings (v₀ ++ r2IdBits v, extFp fp₀) +
          (ff.map (fun b => if b then (1 : ℤ) else -1)).sum) +
          linkLeeHomGrading M' (v₀ ++ r2IdBits v) +
          (numPosCrossings M'.crossings : ℤ) - (numNegCrossings M'.crossings : ℤ) =
        (leePGrading M.crossings (v₀, fp₀) +
          (ff.map (fun b => if b then (1 : ℤ) else -1)).sum) +
          linkLeeHomGrading M v₀ +
          (numPosCrossings M.crossings : ℤ) - (numNegCrossings M.crossings : ℤ)
      rw [hP, hHomM', hPosEq, hNegEq]
      omega
    exact ⟨hC₂_mem, hInv, hHom, hQ⟩

  
  have hConj2 : ∀ g' : LinkLeeGen, C₂.gens.contains g' = true →
      (linkComplexOf M).gens.contains (r2InvGen M.crossings.length g') = true ∧
      r2BijGen M v (r2InvGen M.crossings.length g') = g' := by
    rintro ⟨v', fp', ff⟩ hg'
    obtain ⟨hC₀_mem, hDrop⟩ := (hC₂Gens (v', fp', ff)).mp hg'
    dsimp only at hDrop
    obtain ⟨hval', hff'⟩ := (hGensM' (v', fp', ff)).mp hC₀_mem
    dsimp only at hval' hff'
    obtain ⟨hv'len, hfp'len⟩ := hValLengths M'.crossings v' fp' hval'
    have hv₀ : (v'.take M.crossings.length).length = M.crossings.length := by
      rw [List.length_take, hv'len, hD'len]
      omega
    have hv'eq : v' = v'.take M.crossings.length ++ r2IdBits v := by
      rw [← hDrop]
      exact (List.take_append_drop M.crossings.length v').symm
    rcases hSpecV₀ (v'.take M.crossings.length) hv₀ with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, _, hValBwd, _, _⟩
    rw [hv'eq] at hval'
    obtain ⟨hval₀, hfp'eq⟩ := hValBwd fp' hval'
    have hCM_mem : (linkComplexOf M).gens.contains
        (r2InvGen M.crossings.length (v', fp', ff)) = true := by
      apply (hGensM (r2InvGen M.crossings.length (v', fp', ff))).mpr
      exact ⟨hval₀, hff'.trans hFreeEq.symm⟩
    have hBijInv : r2BijGen M v (r2InvGen M.crossings.length (v', fp', ff)) = (v', fp', ff) := by
      have hp1_lt :
          sigmaArcFlat M.crossings (entryPortOfArc M.crossings (2 * M.crossings.length - 1)) <
            fp'.length := by omega
      have hp2_lt :
          sigmaArcFlat M.crossings (entryPortOfArc M.crossings (2 * M.crossings.length)) <
            fp'.length := by omega
      have hget1 := hGetD_take fp' false (4 * M.crossings.length) _ hpEx1 hp1_lt
      have hget2 := hGetD_take fp' false (4 * M.crossings.length) _ hpEx2 hp2_lt
      dsimp only [r2BijGen, r2InvGen]
      refine Prod.ext hv'eq.symm (Prod.ext ?_ rfl)
      rw [hget1, hget2]
      exact hfp'eq.symm
    exact ⟨hCM_mem, hBijInv⟩

  
  have hSetComm : ∀ (w₀ : List Bool), w₀.length = M.crossings.length →
      ∀ (q₀ : ℕ), q₀ < 4 * M.crossings.length →
      ∀ (b : Bool) (f₀ : List Bool), f₀.length = 4 * M.crossings.length →
      setCircleLabelFlat (M.crossings.length + 2)
        (circleOfFlat M'.crossings (w₀ ++ r2IdBits v) q₀) b (extFp f₀) =
      extFp (setCircleLabelFlat M.crossings.length (circleOfFlat M.crossings w₀ q₀) b f₀) := by
    intro w₀ hw₀ q₀ hq₀ b f₀ hf₀
    rcases hSpecV₀ w₀ hw₀ with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       hPart8, hIdSufGet, hSameBase, hSameS₁, hSameS₂, _, _, _, _⟩
    let c_M := circleOfFlat M.crossings w₀ q₀
    let c_M' := circleOfFlat M'.crossings (w₀ ++ r2IdBits v) q₀
    let f₁ := setCircleLabelFlat M.crossings.length c_M b f₀
    have hf₁_len : f₁.length = 4 * M.crossings.length :=
      hLen_setCircle M.crossings.length c_M b f₀
    have hLHS_len :
        (setCircleLabelFlat (M.crossings.length + 2) c_M' b (extFp f₀)).length =
          4 * (M.crossings.length + 2) :=
      hLen_setCircle (M.crossings.length + 2) c_M' b (extFp f₀)
    have hRHS_len : (extFp f₁).length = 4 * (M.crossings.length + 2) :=
      hExtFp_len f₁ hf₁_len
    have hf₁_get : ∀ q < 4 * M.crossings.length,
        f₁.getD q false = if sameCircleFlat M.crossings w₀ q₀ q then b else f₀.getD q false := by
      intro q hq
      exact hGetD_setCircle M.crossings.length c_M b f₀ q hq
    apply List.ext_getElem (by rw [hLHS_len, hRHS_len])
    intro p hp1 hp2
    rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2]
    have hp_lt : p < 4 * (M.crossings.length + 2) := by rw [← hLHS_len]; exact hp1
    by_cases hp_base : p < 4 * M.crossings.length
    · rw [hGetD_setCircle (M.crossings.length + 2) c_M' b (extFp f₀) p hp_lt]
      have hSame : c_M'.contains p = sameCircleFlat M.crossings w₀ q₀ p :=
        hSameBase q₀ hq₀ p hp_base
      have hGet0 : (extFp f₀).getD p false = f₀.getD p false := by
        dsimp only [extFp]
        exact List.getD_append f₀ _ false p (by omega)
      have hGet1 : (extFp f₁).getD p false = f₁.getD p false := by
        dsimp only [extFp]
        exact List.getD_append f₁ _ false p (by omega)
      rw [hSame, hGet0, hGet1, hf₁_get p hp_base]
    · have hk : p - 4 * M.crossings.length < 8 := by omega
      have hp_eq : p = 4 * M.crossings.length + (p - 4 * M.crossings.length) := by omega
      have hExtGet : ∀ f : List Bool, f.length = 4 * M.crossings.length →
          (extFp f).getD p false =
            if 4 * M.crossings.length + (p - 4 * M.crossings.length) ∈
                r2IdS1List M.crossings.length v then
              f.getD (sigmaArcFlat M.crossings
                (entryPortOfArc M.crossings (2 * M.crossings.length - 1))) false
            else
              f.getD (sigmaArcFlat M.crossings
                (entryPortOfArc M.crossings (2 * M.crossings.length))) false := by
        intro f hf
        dsimp only [extFp]
        rw [List.getD_append_right f _ false p (by omega)]
        have hsub : p - f.length = p - 4 * M.crossings.length := by omega
        rw [hsub]
        exact hIdSufGet _ _ (p - 4 * M.crossings.length) hk
      rw [hGetD_setCircle (M.crossings.length + 2) c_M' b (extFp f₀) p hp_lt,
          hExtGet f₀ hf₀, hExtGet f₁ hf₁_len]
      have hq₀_D' : q₀ < 4 * M'.crossings.length := by omega
      have hp_D' : 4 * M.crossings.length + (p - 4 * M.crossings.length) <
          4 * M'.crossings.length := by omega
      rcases hPart8 (p - 4 * M.crossings.length) hk with ⟨hMem1, _⟩ | ⟨hMem2, hNot1⟩
      · have hLink := hSameS₁ _ hMem1
        have hLinkSym := hSymD' (w₀ ++ r2IdBits v) _ _ hp_D' hLink
        have hSameEq : c_M'.contains p =
            sameCircleFlat M.crossings w₀ q₀
              (sigmaArcFlat M.crossings
                (entryPortOfArc M.crossings (2 * M.crossings.length - 1))) := by
          change sameCircleFlat M'.crossings (w₀ ++ r2IdBits v) q₀ p = _
          rw [hp_eq, ← hSameBase q₀ hq₀ _ hpEx1]
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro h1
            exact hTransD' (w₀ ++ r2IdBits v) q₀ _ _ hq₀_D' h1 hLink
          · intro h2
            exact hTransD' (w₀ ++ r2IdBits v) q₀ _ _ hq₀_D' h2 hLinkSym
        rw [hSameEq, hf₁_get _ hpEx1]
        simp only [hMem1, ↓reduceIte]
      · have hLink := hSameS₂ _ hMem2
        have hLinkSym := hSymD' (w₀ ++ r2IdBits v) _ _ hp_D' hLink
        have hSameEq : c_M'.contains p =
            sameCircleFlat M.crossings w₀ q₀
              (sigmaArcFlat M.crossings
                (entryPortOfArc M.crossings (2 * M.crossings.length))) := by
          change sameCircleFlat M'.crossings (w₀ ++ r2IdBits v) q₀ p = _
          rw [hp_eq, ← hSameBase q₀ hq₀ _ hpEx2]
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro h1
            exact hTransD' (w₀ ++ r2IdBits v) q₀ _ _ hq₀_D' h1 hLink
          · intro h2
            exact hTransD' (w₀ ++ r2IdBits v) q₀ _ _ hq₀_D' h2 hLinkSym
        rw [hSameEq, hf₁_get _ hpEx2]
        simp only [hNot1, ↓reduceIte]

  
  have hConj3 : ∀ g g' : LinkLeeGen,
      (linkComplexOf M).gens.contains g = true →
      (linkComplexOf M).gens.contains g' = true →
      C₂.diff (deltaLeeGen (r2BijGen M v g)) (r2BijGen M v g') =
        (linkComplexOf M).diff (deltaLeeGen g) g' := by
    have hDeltaSum : ∀ (xs : List LinkLeeGen), xs.Nodup → ∀ x ∈ xs, ∀ φ : LinkLeeGen → ℚ,
        (xs.map (fun u => deltaLeeGen x u * φ u)).sum = φ x := by
      intro xs hnd
      induction xs with
      | nil =>
          intro x hx
          cases hx
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnd
          rcases hnd with ⟨hhd_not_mem, htl_nd⟩
          intro x hx φ
          rw [List.mem_cons] at hx
          by_cases hxeq : hd = x
          · subst hxeq
            have htl_zero : (tl.map (fun u => deltaLeeGen hd u * φ u)).sum = 0 := by
              have hmap_zero :
                  tl.map (fun u => deltaLeeGen hd u * φ u) = tl.map (fun _ => (0 : ℚ)) := by
                apply List.map_congr_left
                intro u hu
                have hne : u ≠ hd := fun heq => hhd_not_mem (heq ▸ hu)
                simp [deltaLeeGen, hne]
              rw [hmap_zero]
              induction tl with
              | nil => rfl
              | cons _ _ _ => simp
            rw [List.map_cons, List.sum_cons, htl_zero]
            simp [deltaLeeGen]
          · have hx_tl : x ∈ tl := hx.resolve_left (Ne.symm hxeq)
            rw [List.map_cons, List.sum_cons, ih htl_nd x hx_tl φ]
            simp [deltaLeeGen, hxeq]
    have hEdgeZero : ∀ (g₁ g₂ : LeeGen) (r : ℕ),
        (g₁.1.getD r false = true ∨ g₂.1 ≠ g₁.1.set r true) →
        leeEdgeCoeffInt M'.crossings g₁ g₂ r = 0 := by
      intro g₁ g₂ r hcond
      unfold leeEdgeCoeffInt
      rcases hcond with hTrue | hNe
      · dsimp only
        rw [hTrue]
        rfl
      · have hbeq : ∀ fout : List Bool, (g₂ == (g₁.1.set r true, fout)) = false := by
          intro fout
          rw [beq_eq_false_iff_ne]
          intro heq
          exact hNe (congrArg Prod.fst heq)
        dsimp only
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs <;> rfl
    rintro ⟨v₀, fp₀, ff⟩ ⟨v₀', fp₀', ff'⟩ hg hg'
    have hbg : C₂.gens.contains (r2BijGen M v (v₀, fp₀, ff)) = true := (hConj1 _ hg).1
    have hbg' : C₂.gens.contains (r2BijGen M v (v₀', fp₀', ff')) = true := (hConj1 _ hg').1
    have hbg0 : (linkComplexOf M').gens.contains (r2BijGen M v (v₀, fp₀, ff)) = true :=
      ((hC₂Gens _).mp hbg).1
    have hbg'0 : (linkComplexOf M').gens.contains (r2BijGen M v (v₀', fp₀', ff')) = true :=
      ((hC₂Gens _).mp hbg').1
    rw [hC₂Diff _ hbg]
    dsimp only [inGenList]
    simp only [hbg', ↓reduceIte]
    dsimp only [linkComplexOf, linkLeeDiff]
    have hcont' : (allValidLinkLeeGens M').contains (r2BijGen M v (v₀', fp₀', ff')) = true := hbg'0
    have hcont : (allValidLinkLeeGens M).contains (v₀', fp₀', ff') = true := hg'
    simp only [hcont', hcont, ↓reduceIte]
    rw [hDeltaSum (allValidLinkLeeGens M') hValC₀.1 _ (List.contains_iff_mem.mp hbg0),
        hDeltaSum (allValidLinkLeeGens M) hValCM.1 _ (List.contains_iff_mem.mp hg)]
    apply congrArg (Int.cast : ℤ → ℚ)
    unfold linkLeeDiffCoeffInt
    change (if (ff == ff') = true then
        leeDiffCoeffInt M'.crossings
          (v₀ ++ r2IdBits v, extFp fp₀) (v₀' ++ r2IdBits v, extFp fp₀')
      else 0) =
      (if (ff == ff') = true then
        leeDiffCoeffInt M.crossings (v₀, fp₀) (v₀', fp₀')
      else 0)
    split_ifs with hff_eq
    · obtain ⟨hval₀, _⟩ := (hGensM (v₀, fp₀, ff)).mp hg
      obtain ⟨hval₀', _⟩ := (hGensM (v₀', fp₀', ff')).mp hg'
      dsimp only at hval₀ hval₀'
      obtain ⟨hv₀, hfp₀⟩ := hValLengths M.crossings v₀ fp₀ hval₀
      obtain ⟨hv₀', hfp₀'⟩ := hValLengths M.crossings v₀' fp₀' hval₀'
      rcases hSpecV₀ v₀ hv₀ with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
         _, _, hSameBase_v₀, _, _, hValFwd_v₀, _, _, _⟩
      have hval' : isValidLeeGen M'.crossings (v₀ ++ r2IdBits v, extFp fp₀) = true :=
        hValFwd_v₀ fp₀ hval₀
      unfold leeDiffCoeffInt
      simp only [hval', hval₀, ↓reduceIte]
      have hRange : List.range M'.crossings.length =
          (List.range M.crossings.length ++ [M.crossings.length]) ++ [M.crossings.length + 1] := by
        rw [hD'len, List.range_succ, List.range_succ]
      rw [hRange, List.map_append, List.map_append, List.sum_append, List.sum_append,
          List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton]
      have hTailN :
          leeEdgeCoeffInt M'.crossings
            (v₀ ++ r2IdBits v, extFp fp₀) (v₀' ++ r2IdBits v, extFp fp₀')
            M.crossings.length = 0 := by
        apply hEdgeZero
        dsimp only
        cases v
        · left
          rw [List.getD_append_right _ _ _ _ (by omega), hv₀, Nat.sub_self]
          rfl
        · left
          rw [List.getD_append_right _ _ _ _ (by omega), hv₀, Nat.sub_self]
          rfl
        · right
          intro heq
          rw [List.set_append_right M.crossings.length true (by omega), hv₀, Nat.sub_self] at heq
          have hdrop := congrArg (List.drop M.crossings.length) heq
          rw [List.drop_left' hv₀', List.drop_left' hv₀] at hdrop
          simp [r2IdBits] at hdrop
        · left
          rw [List.getD_append_right _ _ _ _ (by omega), hv₀, Nat.sub_self]
          rfl
      have hTailN1 :
          leeEdgeCoeffInt M'.crossings
            (v₀ ++ r2IdBits v, extFp fp₀) (v₀' ++ r2IdBits v, extFp fp₀')
            (M.crossings.length + 1) = 0 := by
        apply hEdgeZero
        dsimp only
        have hsub1 : M.crossings.length + 1 - v₀.length = 1 := by omega
        cases v
        · right
          intro heq
          rw [List.set_append_right (M.crossings.length + 1) true (by omega), hsub1] at heq
          have hdrop := congrArg (List.drop M.crossings.length) heq
          rw [List.drop_left' hv₀', List.drop_left' hv₀] at hdrop
          simp [r2IdBits] at hdrop
        · right
          intro heq
          rw [List.set_append_right (M.crossings.length + 1) true (by omega), hsub1] at heq
          have hdrop := congrArg (List.drop M.crossings.length) heq
          rw [List.drop_left' hv₀', List.drop_left' hv₀] at hdrop
          simp [r2IdBits] at hdrop
        · left
          rw [List.getD_append_right _ _ _ _ (by omega), hsub1]
          rfl
        · right
          intro heq
          rw [List.set_append_right (M.crossings.length + 1) true (by omega), hsub1] at heq
          have hdrop := congrArg (List.drop M.crossings.length) heq
          rw [List.drop_left' hv₀', List.drop_left' hv₀] at hdrop
          simp [r2IdBits] at hdrop
      rw [hTailN, hTailN1, add_zero, add_zero]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr_mem
      have hr : r < M.crossings.length := List.mem_range.mp hr_mem
      have hBeqExt : ∀ (w₀ f : List Bool), f.length = 4 * M.crossings.length →
          (((v₀' ++ r2IdBits v, extFp fp₀') == (w₀ ++ r2IdBits v, extFp f)) =
            ((v₀', fp₀') == (w₀, f))) := by
        intro w₀ f hf
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, Prod.mk.injEq, List.append_cancel_right_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have htake := congrArg (List.take (4 * M.crossings.length)) h2
          dsimp only [extFp] at htake
          rw [List.take_left' hfp₀', List.take_left' hf] at htake
          exact htake
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      unfold leeEdgeCoeffInt
      dsimp only
      rw [hD'len, List.getD_append v₀ (r2IdBits v) false r (by omega)]
      by_cases hvr : v₀.getD r false = true
      · simp only [hvr, ↓reduceIte]
      · have hvr_f : v₀.getD r false = false := Bool.eq_false_iff.mpr hvr
        simp only [hvr_f, Bool.false_eq_true, ↓reduceIte]
        have hw₀ : (v₀.set r true).length = M.crossings.length := by
          rw [List.length_set, hv₀]
        have hSetV : (v₀ ++ r2IdBits v).set r true = v₀.set r true ++ r2IdBits v :=
          List.set_append_left r true (by omega)
        have hKosz : koszulSignInt (v₀ ++ r2IdBits v) r = koszulSignInt v₀ r := by
          unfold koszulSignInt
          rw [List.take_append_of_le_length (by omega)]
        have hb0_eq : (extFp fp₀).getD (4 * r) false = fp₀.getD (4 * r) false :=
          List.getD_append fp₀ _ false (4 * r) (by omega)
        have hb2_eq : (extFp fp₀).getD (4 * r + 2) false = fp₀.getD (4 * r + 2) false :=
          List.getD_append fp₀ _ false (4 * r + 2) (by omega)
        have hsc_eq : sameCircleFlat M'.crossings (v₀ ++ r2IdBits v) (4 * r) (4 * r + 2) =
            sameCircleFlat M.crossings v₀ (4 * r) (4 * r + 2) :=
          hSameBase_v₀ (4 * r) (by omega) (4 * r + 2) (by omega)
        rw [hSetV, hKosz, hb0_eq, hb2_eq, hsc_eq]
        by_cases hsc : sameCircleFlat M.crossings v₀ (4 * r) (4 * r + 2) = true
        · rw [hsc]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hSplitOut : ∀ β₁ β₂ : Bool,
              setCircleLabelFlat (M.crossings.length + 2)
                (circleOfFlat M'.crossings (v₀.set r true ++ r2IdBits v) (4 * r)) β₁
                (setCircleLabelFlat (M.crossings.length + 2)
                  (circleOfFlat M'.crossings (v₀.set r true ++ r2IdBits v) (4 * r + 1))
                  β₂ (extFp fp₀)) =
              extFp (setCircleLabelFlat M.crossings.length
                (circleOfFlat M.crossings (v₀.set r true) (4 * r)) β₁
                (setCircleLabelFlat M.crossings.length
                  (circleOfFlat M.crossings (v₀.set r true) (4 * r + 1)) β₂ fp₀)) := by
            intro β₁ β₂
            rw [hSetComm (v₀.set r true) hw₀ (4 * r + 1) (by omega) β₂ fp₀ hfp₀,
                hSetComm (v₀.set r true) hw₀ (4 * r) (by omega) β₁ _ (hLen_setCircle _ _ _ _)]
          by_cases hb0 : fp₀.getD (4 * r) false = true
          · simp only [hb0, ↓reduceIte]
            rw [hSplitOut true false, hSplitOut false true,
                hBeqExt (v₀.set r true) _ (hLen_setCircle _ _ _ _),
                hBeqExt (v₀.set r true) _ (hLen_setCircle _ _ _ _)]
          · have hb0_f : fp₀.getD (4 * r) false = false := Bool.eq_false_iff.mpr hb0
            simp only [hb0_f, Bool.false_eq_true, ↓reduceIte]
            rw [hSplitOut false false, hSplitOut true true,
                hBeqExt (v₀.set r true) _ (hLen_setCircle _ _ _ _),
                hBeqExt (v₀.set r true) _ (hLen_setCircle _ _ _ _)]
        · have hsc_f : sameCircleFlat M.crossings v₀ (4 * r) (4 * r + 2) = false :=
            Bool.eq_false_iff.mpr hsc
          rw [hsc_f]
          simp only [Bool.not_false, ↓reduceIte]
          rw [hSetComm (v₀.set r true) hw₀ (4 * r) (by omega) _ fp₀ hfp₀,
              hBeqExt (v₀.set r true) _ (hLen_setCircle _ _ _ _)]
    · rfl

  
  have hStateId : ∀ (v₀ : List Bool), v₀.length = M.crossings.length →
      ∀ (cPort' cPort₀ cFree' : ℕ → Bool),
        (∀ p < 4 * M.crossings.length, cPort₀ p = cPort' p) →
        ∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true →
          leeStateVec M' (v₀ ++ r2IdBits v) cPort' cFree' (r2BijGen M v g) =
            leeStateVec M v₀ cPort₀ cFree' g := by
    intro v₀ hv₀ cPort' cPort₀ cFree' hAgree ⟨w₀, fp₀, ff⟩ hg
    obtain ⟨hval_g, _⟩ := (hGensM (w₀, fp₀, ff)).mp hg
    dsimp only at hval_g
    obtain ⟨_, hfp₀⟩ := hValLengths M.crossings w₀ fp₀ hval_g
    have hbg_C₂ : C₂.gens.contains (r2BijGen M v (w₀, fp₀, ff)) = true := (hConj1 _ hg).1
    have hbg_C₀ : (allValidLinkLeeGens M').contains (r2BijGen M v (w₀, fp₀, ff)) = true :=
      ((hC₂Gens _).mp hbg_C₂).1
    have hg_M : (allValidLinkLeeGens M).contains (w₀, fp₀, ff) = true := hg
    rcases hSpecV₀ v₀ hv₀ with
      ⟨_, _, _, _, _, hRepsEq, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, _, _, _, _⟩
    have hBeqRes :
        (((r2BijGen M v (w₀, fp₀, ff)).1 == (v₀ ++ r2IdBits v)) = (w₀ == v₀)) := by
      dsimp only [r2BijGen]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, List.append_cancel_right_eq]
    unfold leeStateVec
    rw [hbg_C₀, hg_M, Bool.true_and, Bool.true_and, hBeqRes]
    by_cases hw : w₀ = v₀
    · subst hw
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [r2BijGen]
      change (((circleRepsFlat M'.crossings (w₀ ++ r2IdBits v)).map (fun p =>
          if (!cPort' p) && (extFp fp₀).getD p false then (-1 : ℚ) else 1)).prod *
        ((List.range M'.numFree).map (fun u =>
          if (!cFree' u) && ff.getD u false then (-1 : ℚ) else 1)).prod) =
        (((circleRepsFlat M.crossings w₀).map (fun p =>
          if (!cPort₀ p) && fp₀.getD p false then (-1 : ℚ) else 1)).prod *
        ((List.range M.numFree).map (fun u =>
          if (!cFree' u) && ff.getD u false then (-1 : ℚ) else 1)).prod)
      rw [hRepsEq, ← hFreeEq]
      apply congrArg (· * _)
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      have hp_lt : p < 4 * M.crossings.length := hRepLt M.crossings w₀ p hp
      rw [← hAgree p hp_lt]
      dsimp only [extFp]
      rw [List.getD_append fp₀ _ false p (by omega)]
    · have hbeq_f : (w₀ == v₀) = false := beq_eq_false_iff_ne.mpr hw
      simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]

  
  have hConj4 : ∀ (v' : List Bool) (cPort' : ℕ → Bool) (cFree' : ℕ → Bool),
      (∀ p < 4 * M'.crossings.length,
        cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
        cPort' (sigmaResFlat v' p) = cPort' p) →
      (∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true → (r2BijGen M v g).1 ≠ v') ∨
      (∃ (v₀ : List Bool) (cPort₀ : ℕ → Bool) (ε : ℚ),
        (∀ p < 4 * M.crossings.length,
          cPort₀ (sigmaArcFlat M.crossings p) = cPort₀ p ∧
          cPort₀ (sigmaResFlat v₀ p) = cPort₀ p) ∧
        (∀ p < 4 * M.crossings.length, cPort₀ p = cPort' p) ∧
        ∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true →
          leeStateVec M' v' cPort' cFree' (r2BijGen M v g) =
            ε * leeStateVec M v₀ cPort₀ cFree' g) := by
    intro v' cPort' cFree' hcPort'
    by_cases hShape : v'.length = M.crossings.length + 2 ∧ v'.drop M.crossings.length = r2IdBits v
    · right
      rcases hShape with ⟨hv'len, hv'drop⟩
      have hv₀ : (v'.take M.crossings.length).length = M.crossings.length := by
        rw [List.length_take, hv'len]
        omega
      have hv'eq : v' = v'.take M.crossings.length ++ r2IdBits v := by
        rw [← hv'drop]
        exact (List.take_append_drop M.crossings.length v').symm
      rcases hSpecV₀ (v'.take M.crossings.length) hv₀ with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
         _, _, _, _, _, _, _, hColRestr, _⟩
      have hcPort'2 : ∀ p < 4 * (M.crossings.length + 2),
          cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
          cPort' (sigmaResFlat (v'.take M.crossings.length ++ r2IdBits v) p) = cPort' p := by
        intro p hp
        rw [← hv'eq]
        exact hcPort' p (by omega)
      refine ⟨v'.take M.crossings.length, cPort', 1, hColRestr cPort' hcPort'2,
        (fun _ _ => rfl), ?_⟩
      intro g hg
      rw [one_mul]
      have h := hStateId (v'.take M.crossings.length) hv₀ cPort' cPort' cFree'
        (fun _ _ => rfl) g hg
      rwa [← hv'eq] at h
    · left
      intro g hg heq
      apply hShape
      obtain ⟨hval_g, _⟩ := (hGensM g).mp hg
      obtain ⟨hg1_len, _⟩ := hValLengths M.crossings g.1 g.2.1 hval_g
      rw [← heq]
      dsimp only [r2BijGen]
      refine ⟨?_, List.drop_left' hg1_len⟩
      rw [List.length_append, hg1_len, hIdBitsLen]

  
  have hConj5 : ∀ o₂ : List Bool × List Bool, IsValidLinkOri M o₂ →
      ∃ (v' : List Bool) (cPort' : ℕ → Bool),
        (∀ p < 4 * M'.crossings.length,
          cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
          cPort' (sigmaResFlat v' p) = cPort' p) ∧
        (∀ p < 4 * M.crossings.length, cPort' p = portRightCol M o₂ p) ∧
        ∀ g : LinkLeeGen, (linkComplexOf M).gens.contains g = true →
          leeStateVec M' v' cPort' (freeRightCol M o₂) (r2BijGen M v g) =
            canonicalCocycle M o₂ g := by
    intro o₂ ho₂
    have hv₀ : (oriRes M o₂).length = M.crossings.length := by
      unfold oriRes
      rw [List.length_map, List.length_range]
    let cPort' : ℕ → Bool := fun p =>
      if p < 4 * M.crossings.length then portRightCol M o₂ p
      else if p ∈ r2IdS1List M.crossings.length v then
        portRightCol M o₂
          (sigmaArcFlat M.crossings (entryPortOfArc M.crossings (2 * M.crossings.length - 1)))
      else
        portRightCol M o₂
          (sigmaArcFlat M.crossings (entryPortOfArc M.crossings (2 * M.crossings.length)))
    rcases hSpecV₀ (oriRes M o₂) hv₀ with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, _, _, _, hColExt⟩
    have hcPort' : ∀ p < 4 * M'.crossings.length,
        cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
        cPort' (sigmaResFlat (oriRes M o₂ ++ r2IdBits v) p) = cPort' p := by
      intro p hp
      exact hColExt (portRightCol M o₂) (hOriColM o₂ ho₂) p (by omega)
    refine ⟨oriRes M o₂ ++ r2IdBits v, cPort', hcPort',
      (fun p hp => by simp [cPort', hp]), ?_⟩
    intro g hg
    exact hStateId (oriRes M o₂) hv₀ cPort' (portRightCol M o₂) (freeRightCol M o₂)
      (fun p hp => by simp [cPort', hp]) g hg

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5⟩


theorem r2_add_ext_two_step (M M' : CheckerboardLink) (v : R2Variant)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hCol : r2ColorsCompatible M v)
    (hM'eq : M' = applyR2Add M v)
    (hProps : DiagramCircleAndStateProps)
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv) :
    ExtTwoStepSpec M M' :=
by
  obtain ⟨hPort, hPermOri, hOriUniq⟩ :=
    r2_port_involution_and_ori_props M M' v hM hM' hn hCol hM'eq hProps
  have hCircle : R2BigonCircleSpec M M' v :=
    r2_four_tail_circle_and_reps_spec M M' v hM hM' hn hPort hProps
  obtain ⟨hPiv₁, hExt₁, hPiv₂, hExt₂, hC₂Gens, hC₂Diff⟩ :=
    r2_two_step_pivots_and_ext_color M M' v hM hM' hn hProps hLeeValid hGauss hCircle
  let n := M.crossings.length
  let C₀ := linkComplexOf M'
  let piv₁ := r2Piv1 M'.crossings n v
  let C₁ := gaussRedComplex C₀ piv₁
  let piv₂ := r2Piv2 M'.crossings n v
  let C₂ := gaussRedComplex C₁ piv₂
  obtain ⟨hBijFwd, hBijBwd, hDiffEq, hStateFwd, hCocBwd⟩ :=
    r2_reduced_id_tail_isomorphism M M' v C₂ hM hM' hn hProps
      (hLeeValid M hM).1 (hLeeValid M' hM').1 hCircle rfl rfl hC₂Gens hC₂Diff
  have hLenLe : M.crossings.length ≤ M'.crossings.length := by
    have hLenEq : M'.crossings.length = M.crossings.length + 2 := hPort.1
    omega
  exact ⟨hLenLe, hPort.2.2.2.1, hPort.2.2.2.2.1, hPermOri, hOriUniq,
    piv₁, piv₂, r2BijGen M v, r2InvGen n,
    hPiv₁, hExt₁, hPiv₂, hExt₂, hBijFwd, hBijBwd, hDiffEq, hStateFwd, hCocBwd⟩


theorem r1_and_r2_ext_homotopy (M M' : CheckerboardLink)
    (hM : IsValidCheckerboardLink M)
    (hM' : IsValidCheckerboardLink M')
    (hn : 1 ≤ M.crossings.length)
    (hAdd :
      (∃ v : R1Variant, M' = applyR1Add M v) ∨
      (∃ v : R2Variant, r2ColorsCompatible M v ∧ M' = applyR2Add M v))
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv) :
    ValidExtHomotopyEquiv M M' ∧ ValidExtHomotopyEquiv M' M :=
by
  have hProps : DiagramCircleAndStateProps := diagram_circle_and_state_props
  rcases hAdd with ⟨v, hM'eq⟩ | ⟨v, hCol, hM'eq⟩
  · exact ext_two_step_to_homotopy_equiv M M' hM hM' hn hProps hLeeValid hGauss
      (r1_add_ext_two_step M M' v hM hM' hn hM'eq hProps hLeeValid hGauss)
  · exact ext_two_step_to_homotopy_equiv M M' hM hM' hn hProps hLeeValid hGauss
      (r2_add_ext_two_step M M' v hM hM' hn hCol hM'eq hProps hLeeValid hGauss)

