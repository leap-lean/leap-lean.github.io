import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02
import Submission.Shared.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_double_locus_involution_and_arc_pairing : ∀ {n : ℕ} (F₀ : R3 → (Fin n → ℝ)) (r_loc : ℝ)
      (rawCirs rawArcs : List (List (ℝ × ℝ))),
      0 < r_loc →
      ContinuousOn F₀ (closedCube3 1) →
      (∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
        F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0) →
        (max (|p.1|) (|p.2|) = 1 ↔ max (|q.1|) (|q.2|) = 1)) →
      (∀ p ∈ diskSingSet F₀, ∀ q ∈ closedSquare2 1, q ≠ p →
        F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0) →
        2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖) →
      (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
        F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₂ 0) →
        F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₃ 0) →
        (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃)) →
      (∀ C ∈ rawCirs,
        IsSimplePoly2D C ∧ C.Nodup ∧
        polyEdgeSet2D C ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1}) →
      (∀ A ∈ rawArcs, IsProperSimpleArc2D A) →
      List.Pairwise Disjoint ((rawCirs.map polyEdgeSet2D) ++ (rawArcs.map polyArcSet2D)) →
      diskSingSet F₀ = (⋃ C ∈ rawCirs, polyEdgeSet2D C) ∪ (⋃ A ∈ rawArcs, polyArcSet2D A) →
      (∀ C₀ ∈ rawCirs,
        IsCompact (polyEdgeSet2D C₀) →
        IsCompact (diskSingSet F₀ \ polyEdgeSet2D C₀) →
        ∀ ι_C : ℝ × ℝ → ℝ × ℝ,
          ContinuousOn ι_C (polyEdgeSet2D C₀) →
          Set.MapsTo ι_C (polyEdgeSet2D C₀) (polyEdgeSet2D C₀) →
          (∀ p ∈ polyEdgeSet2D C₀,
            ι_C (ι_C p) = p ∧ ι_C p ≠ p ∧ F₀ (mkCubePt p 0) = F₀ (mkCubePt (ι_C p) 0)) →
          False) →
      ∃ cirPairs₀ arcPairs₀ : List (List (ℝ × ℝ) × List (ℝ × ℝ)),
        let allCurves : List (Set (ℝ × ℝ)) :=
          (cirPairs₀.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
          (arcPairs₀.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))
        (∀ P ∈ cirPairs₀,
          IsSimplePoly2D P.1 ∧ P.1.Nodup ∧
          polyEdgeSet2D P.1 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
          IsSimplePoly2D P.2 ∧ P.2.Nodup ∧
          polyEdgeSet2D P.2 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
          (∀ p ∈ polyEdgeSet2D P.1, ∃ q ∈ polyEdgeSet2D P.2, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0)) ∧
          (∀ q ∈ polyEdgeSet2D P.2, ∃ p ∈ polyEdgeSet2D P.1, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0))) ∧
        (∀ P ∈ arcPairs₀,
          IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
          (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0)) ∧
          (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0))) ∧
        List.Pairwise Disjoint allCurves ∧
        diskSingSet F₀ = ⋃ S ∈ allCurves, S :=
by
  classical
  intro n F₀ r_loc rawCirs rawArcs
    hr_pos hCont_F₀ hBdry hSep hNoTriple hRawCirs hRawArcs hRawDisj hSingEq hNoSelfCir

  have hMk0 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 0 = p.1 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMk1 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 1 = p.2 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMk2 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 2 = 0 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hCont_mk : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hMkCube : ∀ {p : ℝ × ℝ}, p ∈ closedSquare2 1 → mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |(mkCubePt p 0) 0| ≤ 1; rw [hMk0]; exact hp.1
    · change |(mkCubePt p 0) 1| ≤ 1; rw [hMk1]; exact hp.2
    · change |(mkCubePt p 0) 2| ≤ 1; rw [hMk2]; norm_num
  let f₀ : ℝ × ℝ → (Fin n → ℝ) := fun p => F₀ (mkCubePt p 0)
  have hCont_f₀ : ContinuousOn f₀ (closedSquare2 1) :=
    hCont_F₀.comp hCont_mk.continuousOn (fun _ hp => hMkCube hp)
  have hNormMk_le : ∀ p q : ℝ × ℝ, ‖mkCubePt p 0 - mkCubePt q 0‖ ≤ 2 * dist p q := by
    intro p q
    have hd_nn : 0 ≤ dist p q := dist_nonneg
    have hd1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hsq1 : (p.1 - q.1) ^ 2 ≤ (dist p q) ^ 2 := by
      have : |p.1 - q.1| ^ 2 ≤ (dist p q) ^ 2 := by
        nlinarith [abs_nonneg (p.1 - q.1)]
      simpa [sq_abs] using this
    have hsq2 : (p.2 - q.2) ^ 2 ≤ (dist p q) ^ 2 := by
      have : |p.2 - q.2| ^ 2 ≤ (dist p q) ^ 2 := by
        nlinarith [abs_nonneg (p.2 - q.2)]
      simpa [sq_abs] using this
    have hnorm_sq : ‖mkCubePt p 0 - mkCubePt q 0‖ ^ 2 =
        ∑ i : Fin 3, ‖(mkCubePt p 0 - mkCubePt q 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt p 0 - mkCubePt q 0)
    rw [Fin.sum_univ_three] at hnorm_sq
    have hc0 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 0‖ ^ 2 = (p.1 - q.1) ^ 2 := by
      change |(mkCubePt p 0) 0 - (mkCubePt q 0) 0| ^ 2 = _
      rw [hMk0, hMk0, sq_abs]
    have hc1 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 1‖ ^ 2 = (p.2 - q.2) ^ 2 := by
      change |(mkCubePt p 0) 1 - (mkCubePt q 0) 1| ^ 2 = _
      rw [hMk1, hMk1, sq_abs]
    have hc2 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 2‖ ^ 2 = 0 := by
      change |(mkCubePt p 0) 2 - (mkCubePt q 0) 2| ^ 2 = 0
      rw [hMk2, hMk2]; norm_num
    have hnorm_nn : 0 ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ := norm_nonneg _
    nlinarith

  have hPartnerUniq : ∀ p ∈ closedSquare2 1, ∀ q₁ ∈ closedSquare2 1, ∀ q₂ ∈ closedSquare2 1,
      q₁ ≠ p → q₂ ≠ p → f₀ p = f₀ q₁ → f₀ p = f₀ q₂ → q₁ = q₂ := by
    intro p hp q₁ hq₁ q₂ hq₂ hne₁ hne₂ heq₁ heq₂
    rcases hNoTriple p hp q₁ hq₁ q₂ hq₂ heq₁ heq₂ with rfl | rfl | heq
    · exact absurd rfl hne₁
    · exact absurd rfl hne₂
    · exact heq

  let ι : ℝ × ℝ → ℝ × ℝ := fun p =>
    if hp : p ∈ diskSingSet F₀ then Classical.choose hp.2 else p

  have hι_spec : ∀ p (hp : p ∈ diskSingSet F₀),
      ι p ∈ closedSquare2 1 ∧ ι p ≠ p ∧ f₀ p = f₀ (ι p) := by
    intro p hp
    have hspec := Classical.choose_spec hp.2
    have hdef : ι p = Classical.choose hp.2 := by
      dsimp only [ι]
      split_ifs
      rfl
    rw [hdef]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩

  have hMaps_ι : Set.MapsTo ι (diskSingSet F₀) (diskSingSet F₀) := by
    intro p hp
    obtain ⟨hq_sq, hq_ne, hq_eq⟩ := hι_spec p hp
    exact ⟨hq_sq, p, hp.1, hq_ne.symm, hq_eq.symm⟩

  have hProps_ι : ∀ p ∈ diskSingSet F₀,
      ι (ι p) = p ∧ ι p ≠ p ∧ f₀ p = f₀ (ι p) ∧
      (max (|(ι p).1|) (|(ι p).2|) = 1 ↔ max (|p.1|) (|p.2|) = 1) := by
    intro p hp
    obtain ⟨hq_sq, hq_ne, hq_eq⟩ := hι_spec p hp
    have hq_sing : ι p ∈ diskSingSet F₀ := hMaps_ι hp
    obtain ⟨hqq_sq, hqq_ne, hqq_eq⟩ := hι_spec (ι p) hq_sing
    have hinv : ι (ι p) = p :=
      hPartnerUniq (ι p) hq_sq (ι (ι p)) hqq_sq p hp.1 hqq_ne hq_ne.symm hqq_eq hq_eq.symm
    exact ⟨hinv, hq_ne, hq_eq, (hBdry p hp.1 (ι p) hq_sq hq_eq).symm⟩

  have hCompact_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨p₁, p₂⟩
      change (|p₁| ≤ 1 ∧ |p₂| ≤ 1) ↔ (p₁, p₂) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
      simp only [Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc

  have hCont_ι : ContinuousOn ι (diskSingSet F₀) := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let q₀ : ℝ × ℝ := ι p₀
    obtain ⟨hq₀_sq, hq₀_ne, hq₀_eq⟩ := hι_spec p₀ hp₀
    let K_bad : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧
        ε ≤ dist q q₀ ∧ r_loc ≤ ‖mkCubePt q 0 - mkCubePt p₀ 0‖}
    have hClosed_sq : IsClosed (closedSquare2 1) := hCompact_sq.isClosed
    have hClosed_Kbad : IsClosed K_bad :=
      hClosed_sq.inter ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le continuous_const ((hCont_mk.sub continuous_const).norm)))
    have hCompact_Kbad : IsCompact K_bad :=
      IsCompact.of_isClosed_subset hCompact_sq hClosed_Kbad (fun _ hq => hq.1)
    let g : ℝ × ℝ → ℝ := fun q => ‖f₀ q - f₀ p₀‖
    have hCont_g : ContinuousOn g K_bad :=
      ((hCont_f₀.mono (fun _ hq => hq.1)).sub continuousOn_const).norm
    have hg_pos : ∀ q ∈ K_bad, 0 < g q := by
      intro q hq
      rcases lt_or_eq_of_le (norm_nonneg (f₀ q - f₀ p₀)) with hpos | hzero
      · exact hpos
      · exfalso
        have hfq : f₀ q = f₀ p₀ := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
        rcases hNoTriple p₀ hp₀.1 q₀ hq₀_sq q hq.1 hq₀_eq hfq.symm with heq | heq | heq
        · exact hq₀_ne heq.symm
        · have h0 : ‖mkCubePt q 0 - mkCubePt p₀ 0‖ = 0 := by rw [← heq, sub_self, norm_zero]
          linarith [hq.2.2]
        · have h0 : dist q q₀ = 0 := by rw [heq, dist_self]
          linarith [hq.2.1]
    have hPartner_far : ∀ p' ∈ diskSingSet F₀, dist p' p₀ < r_loc / 4 →
        ι p' ∈ closedSquare2 1 ∧ r_loc ≤ ‖mkCubePt (ι p') 0 - mkCubePt p₀ 0‖ := by
      intro p' hp' hdist
      obtain ⟨hq'_sq, hq'_ne, hq'_eq⟩ := hι_spec p' hp'
      have hsep' : 2 * r_loc ≤ ‖mkCubePt p' 0 - mkCubePt (ι p') 0‖ :=
        hSep p' hp' (ι p') hq'_sq hq'_ne hq'_eq
      have hclose' : ‖mkCubePt p' 0 - mkCubePt p₀ 0‖ ≤ 2 * dist p' p₀ := hNormMk_le p' p₀
      have htri : ‖mkCubePt p' 0 - mkCubePt (ι p') 0‖ ≤
          ‖mkCubePt p' 0 - mkCubePt p₀ 0‖ + ‖mkCubePt (ι p') 0 - mkCubePt p₀ 0‖ := by
        calc ‖mkCubePt p' 0 - mkCubePt (ι p') 0‖
            ≤ ‖mkCubePt p' 0 - mkCubePt p₀ 0‖ + ‖mkCubePt p₀ 0 - mkCubePt (ι p') 0‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖mkCubePt p' 0 - mkCubePt p₀ 0‖ + ‖mkCubePt (ι p') 0 - mkCubePt p₀ 0‖ := by
              rw [norm_sub_rev (mkCubePt p₀ 0)]
      exact ⟨hq'_sq, by linarith⟩
    by_cases hKne : K_bad.Nonempty
    · obtain ⟨q_min, hq_min, hMin⟩ := hCompact_Kbad.exists_isMinOn hKne hCont_g
      have hMin' : ∀ q ∈ K_bad, g q_min ≤ g q := isMinOn_iff.mp hMin
      have hκ_pos : 0 < g q_min := hg_pos q_min hq_min
      obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ :=
        Metric.continuousWithinAt_iff.mp (hCont_f₀ p₀ hp₀.1) (g q_min) hκ_pos
      refine ⟨min δ₁ (r_loc / 4), lt_min hδ₁_pos (by linarith), ?_⟩
      intro p' hp' hdist
      have hd1 : dist p' p₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hd2 : dist p' p₀ < r_loc / 4 := lt_of_lt_of_le hdist (min_le_right _ _)
      obtain ⟨hq'_sq, hq'_far⟩ := hPartner_far p' hp' hd2
      have hq'_eq : f₀ p' = f₀ (ι p') := (hι_spec p' hp').2.2
      have hg_lt : g (ι p') < g q_min := by
        dsimp [g]
        rw [← hq'_eq, ← dist_eq_norm]
        exact hδ₁_cont hp'.1 hd1
      by_contra hge
      have hge' : ε ≤ dist (ι p') q₀ := not_lt.mp hge
      have hmem : ι p' ∈ K_bad := ⟨hq'_sq, hge', hq'_far⟩
      linarith [hMin' (ι p') hmem]
    · refine ⟨r_loc / 4, by linarith, ?_⟩
      intro p' hp' hdist
      obtain ⟨hq'_sq, hq'_far⟩ := hPartner_far p' hp' hdist
      by_contra hge
      have hmem : ι p' ∈ K_bad := ⟨hq'_sq, not_lt.mp hge, hq'_far⟩
      exact hKne ⟨ι p', hmem⟩

  have hSegCompact : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image ℝ a b]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  let chainPre : (ℕ → ℝ × ℝ) → ℕ → Set (ℝ × ℝ) :=
    fun v => Nat.rec (segment ℝ (v 0) (v 1))
      (fun m acc => acc ∪ segment ℝ (v (m + 1)) (v (m + 2)))

  have hChainRightMem : ∀ (v : ℕ → ℝ × ℝ) (m : ℕ), v (m + 1) ∈ chainPre v m := by
    intro v m
    cases m with
    | zero => exact right_mem_segment ℝ (v 0) (v 1)
    | succ m' => exact Or.inr (right_mem_segment ℝ (v (m' + 1)) (v (m' + 2)))

  have hChainPreconn : ∀ (v : ℕ → ℝ × ℝ) (m : ℕ), IsPreconnected (chainPre v m) := by
    intro v m
    induction m with
    | zero => exact (convex_segment (v 0) (v 1)).isPreconnected
    | succ m ih =>
      exact ih.union (v (m + 1)) (hChainRightMem v m)
        (left_mem_segment ℝ (v (m + 1)) (v (m + 2)))
        (convex_segment (v (m + 1)) (v (m + 2))).isPreconnected

  have hChainMem : ∀ (v : ℕ → ℝ × ℝ) (m : ℕ) (x : ℝ × ℝ),
      x ∈ chainPre v m ↔ ∃ j ≤ m, x ∈ segment ℝ (v j) (v (j + 1)) := by
    intro v m x
    induction m with
    | zero =>
      constructor
      · intro hx; exact ⟨0, le_rfl, hx⟩
      · rintro ⟨j, hj, hx⟩
        rcases j with _ | j
        · exact hx
        · omega
    | succ m ih =>
      change x ∈ chainPre v m ∪ segment ℝ (v (m + 1)) (v (m + 2)) ↔ _
      rw [Set.mem_union, ih]
      constructor
      · rintro (⟨j, hj, hx⟩ | hx)
        · exact ⟨j, by omega, hx⟩
        · exact ⟨m + 1, le_rfl, hx⟩
      · rintro ⟨j, hj, hx⟩
        rcases lt_or_eq_of_le hj with hlt | rfl
        · exact Or.inl ⟨j, by omega, hx⟩
        · exact Or.inr hx

  have hCirTop : ∀ C : List (ℝ × ℝ), IsSimplePoly2D C →
      (polyEdgeSet2D C).Nonempty ∧ IsCompact (polyEdgeSet2D C) ∧ IsPreconnected (polyEdgeSet2D C) := by
    intro C hSimple
    have hLen3 : 3 ≤ C.length := hSimple.1
    have hPos : 0 < C.length := by omega
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨C[0]'hPos, Set.mem_iUnion.mpr ⟨⟨0, hPos⟩, ?_⟩⟩
      exact left_mem_segment ℝ _ _
    · exact isCompact_iUnion (fun i : Fin C.length => hSegCompact _ _)
    · let vC : ℕ → ℝ × ℝ := fun j => C[j % C.length]'(Nat.mod_lt j hPos)
      have hEq : polyEdgeSet2D C = chainPre vC (C.length - 1) := by
        ext x
        rw [polyEdgeSet2D, Set.mem_iUnion, hChainMem]
        constructor
        · rintro ⟨i, hx⟩
          refine ⟨i.val, by omega, ?_⟩
          have hget : vC i.val = C[i.val]'i.isLt := by
            dsimp [vC]
            congr 1
            exact Nat.mod_eq_of_lt i.isLt
          rw [hget]
          exact hx
        · rintro ⟨j, hj, hx⟩
          have hj_lt : j < C.length := by omega
          refine ⟨⟨j, hj_lt⟩, ?_⟩
          have hget : vC j = C[j]'hj_lt := by
            dsimp [vC]
            congr 1
            exact Nat.mod_eq_of_lt hj_lt
          rw [← hget]
          exact hx
      rw [hEq]
      exact hChainPreconn vC (C.length - 1)

  have hSegInj : ∀ {x y : ℝ × ℝ} {a b : ℝ},
      x ≠ y → (1 - a) • x + a • y = (1 - b) • x + b • y → a = b := by
    intro x y a b hne hEq
    have hsub : (a - b) • (y - x) = 0 := by
      calc (a - b) • (y - x)
          = ((1 - a) • x + a • y) - ((1 - b) • x + b • y) := by ext <;> simp <;> ring
        _ = 0 := sub_eq_zero.mpr hEq
    rcases smul_eq_zero.mp hsub with hab | hyx
    · linarith
    · exact absurd (sub_eq_zero.mp hyx).symm hne

  have hArcTop : ∀ A : List (ℝ × ℝ), IsProperSimpleArc2D A →
      (polyArcSet2D A).Nonempty ∧ IsCompact (polyArcSet2D A) ∧ IsPreconnected (polyArcSet2D A) ∧
      (∃ p ∈ polyArcSet2D A, max (|p.1|) (|p.2|) = 1) ∧
      (∀ ι_A : ℝ × ℝ → ℝ × ℝ,
        ContinuousOn ι_A (polyArcSet2D A) →
        Set.MapsTo ι_A (polyArcSet2D A) (polyArcSet2D A) →
        ∃ p ∈ polyArcSet2D A, ι_A p = p) := by
    intro A hArc
    obtain ⟨hLen2, hNodup, hAdj, hNonAdj, _, hEndBdry⟩ := hArc
    let M : ℕ := A.length - 1
    have hM_pos : 0 < M := by dsimp [M]; omega
    have hA_pos : 0 < A.length := by omega
    have h0_mem : A[0]'hA_pos ∈ polyArcSet2D A := by
      refine Set.mem_iUnion.mpr ⟨⟨0, hM_pos⟩, ?_⟩
      exact left_mem_segment ℝ _ _
    have h0_bdry : max (|(A[0]'hA_pos).1|) (|(A[0]'hA_pos).2|) = 1 :=
      (hEndBdry (A[0]'hA_pos) h0_mem).mpr ⟨hA_pos, Or.inl rfl⟩
    let vA : ℕ → ℝ × ℝ := fun k => A.getD k (0, 0)
    have hvA_eq : ∀ (k : ℕ) (hk : k < A.length), vA k = A[k]'hk := by
      intro k hk; simp [vA, hk]
    have hPreconn_A : IsPreconnected (polyArcSet2D A) := by
      have hEq : polyArcSet2D A = chainPre vA (M - 1) := by
        ext x
        rw [polyArcSet2D, Set.mem_iUnion, hChainMem]
        constructor
        · rintro ⟨i, hx⟩
          have hi_lt : i.val < M := i.isLt
          refine ⟨i.val, by omega, ?_⟩
          rw [hvA_eq i.val (by omega), hvA_eq (i.val + 1) (by omega)]
          exact hx
        · rintro ⟨j, hj, hx⟩
          have hj_lt : j < M := by omega
          refine ⟨⟨j, hj_lt⟩, ?_⟩
          rw [← hvA_eq j (by omega), ← hvA_eq (j + 1) (by omega)]
          exact hx
      rw [hEq]
      exact hChainPreconn vA (M - 1)
    refine ⟨⟨A[0]'hA_pos, h0_mem⟩,
      isCompact_iUnion (fun i : Fin (A.length - 1) => hSegCompact _ _),
      hPreconn_A,
      ⟨A[0]'hA_pos, h0_mem, h0_bdry⟩, ?_⟩
    intro ι_A hCont_ιA hMaps_ιA
    let kOf : ℝ → ℕ := fun t => min (Int.floor t).toNat (M - 1)
    let αA : ℝ → ℝ × ℝ := fun t =>
      let k := kOf t
      (1 - (t - (k : ℝ))) • vA k + (t - (k : ℝ)) • vA (k + 1)
    have hkOf_lt : ∀ t : ℝ, kOf t < M :=
      fun t => Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    have hkOf_mono : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → kOf t₁ ≤ kOf t₂ := by
      intro t₁ t₂ hle
      have hfl : Int.floor t₁ ≤ Int.floor t₂ := Int.floor_mono hle
      have htn : (Int.floor t₁).toNat ≤ (Int.floor t₂).toNat := Int.toNat_le_toNat hfl
      dsimp [kOf]
      omega
    have hAgree : ∀ (j : ℕ), j < M → ∀ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
        αA t = (1 - (t - (j : ℝ))) • vA j + (t - (j : ℝ)) • vA (j + 1) := by
      intro j hj t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hfl : Int.floor t = (j : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1, by exact_mod_cast hlt⟩
        have htn : (Int.floor t).toNat = j := by rw [hfl]; exact Int.toNat_natCast j
        have hk_eq : kOf t = j := by dsimp [kOf]; rw [htn]; exact Nat.min_eq_left (by omega)
        dsimp [αA]; rw [hk_eq]
      · have hfl : Int.floor ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℤ) := by
          exact_mod_cast Int.floor_intCast ((j + 1 : ℕ) : ℤ)
        have htn : (Int.floor ((j : ℝ) + 1)).toNat = j + 1 := by
          rw [hfl]; exact Int.toNat_natCast (j + 1)
        by_cases hj1 : j + 1 < M
        · have hk_eq : kOf ((j : ℝ) + 1) = j + 1 := by
            dsimp [kOf]; rw [htn]; exact Nat.min_eq_left (by omega)
          dsimp [αA]; rw [hk_eq]
          push_cast
          ext <;> simp
        · have hj_eq : j = M - 1 := by omega
          have hk_eq : kOf ((j : ℝ) + 1) = j := by
            dsimp [kOf]; rw [htn, hj_eq]; exact Nat.min_eq_right (by omega)
          dsimp [αA]; rw [hk_eq]
    have hCont_αA : ContinuousOn αA (Set.Icc (0 : ℝ) (M : ℝ)) := by
      have hInd : ∀ r : ℕ, r ≤ M → ContinuousOn αA (Set.Icc (0 : ℝ) (r : ℝ)) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hEq0 : Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ) = {0} := by simp
          rw [hEq0]
          exact continuousOn_singleton αA 0
        | succ r ih =>
          intro hr
          have hSplit : Set.Icc (0 : ℝ) ((r + 1 : ℕ) : ℝ) =
              Set.Icc (0 : ℝ) (r : ℝ) ∪ Set.Icc (r : ℝ) ((r : ℝ) + 1) := by
            ext t
            simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
            constructor
            · intro ht
              rcases le_total t (r : ℝ) with hle | hge
              · exact Or.inl ⟨ht.1, hle⟩
              · exact Or.inr ⟨hge, ht.2⟩
            · rintro (ht | ht)
              · exact ⟨ht.1, by linarith⟩
              · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) r], ht.2⟩
          rw [hSplit]
          refine ContinuousOn.union_of_isClosed (ih (by omega)) ?_ isClosed_Icc isClosed_Icc
          have hCont_aff : Continuous (fun t : ℝ =>
              (1 - (t - (r : ℝ))) • vA r + (t - (r : ℝ)) • vA (r + 1)) :=
            (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
              ((continuous_id.sub continuous_const).smul continuous_const))
          exact hCont_aff.continuousOn.congr (fun t ht => hAgree r (by omega) t ht)
      exact hInd M le_rfl
    have hkOf_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (M : ℝ),
        (kOf t : ℝ) ≤ t ∧ t ≤ (kOf t : ℝ) + 1 := by
      intro t ht
      have hfl_nn : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht.1
      have htn_eq : ((Int.floor t).toNat : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nn
      have htn_real : ((Int.floor t).toNat : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast htn_eq
      have hlo : (kOf t : ℝ) ≤ t := by
        have hmin_le : (kOf t : ℝ) ≤ ((Int.floor t).toNat : ℝ) := by
          exact_mod_cast Nat.min_le_left (Int.floor t).toNat (M - 1)
        linarith [Int.floor_le t]
      have hhi : t ≤ (kOf t : ℝ) + 1 := by
        rcases le_or_gt (Int.floor t).toNat (M - 1) with hle | hgt
        · have hk_eq : kOf t = (Int.floor t).toNat := Nat.min_eq_left hle
          rw [hk_eq, htn_real]
          linarith [Int.lt_floor_add_one t]
        · have hk_eq : kOf t = M - 1 := Nat.min_eq_right (le_of_lt hgt)
          have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
            exact_mod_cast (show (M - 1) + 1 = M by omega)
          rw [hk_eq, hM1]
          exact ht.2
      exact ⟨hlo, hhi⟩
    have hαA_seg : ∀ t ∈ Set.Icc (0 : ℝ) (M : ℝ),
        αA t ∈ segment ℝ (A[kOf t]'(by have := hkOf_lt t; omega))
          (A[kOf t + 1]'(by have := hkOf_lt t; omega)) := by
      intro t ht
      obtain ⟨hlo, hhi⟩ := hkOf_bounds t ht
      refine ⟨1 - (t - (kOf t : ℝ)), t - (kOf t : ℝ), by linarith, by linarith, by ring, ?_⟩
      dsimp [αA]
      rw [hvA_eq (kOf t) (by have := hkOf_lt t; omega),
          hvA_eq (kOf t + 1) (by have := hkOf_lt t; omega)]
    have hRange : αA '' Set.Icc (0 : ℝ) (M : ℝ) = polyArcSet2D A := by
      ext p
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact Set.mem_iUnion.mpr ⟨⟨kOf t, hkOf_lt t⟩, hαA_seg t ht⟩
      · intro hp
        rw [polyArcSet2D, Set.mem_iUnion] at hp
        rcases hp with ⟨i, hi_seg⟩
        rcases hi_seg with ⟨a, b, ha, hb, hab, rfl⟩
        let t : ℝ := (i.val : ℝ) + b
        have ha_eq : a = 1 - b := by linarith
        have ht_sub : t ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1) := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
        have hiM : (i.val : ℝ) + 1 ≤ (M : ℝ) := by
          exact_mod_cast (show i.val + 1 ≤ M from i.isLt)
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val, ht_sub.1], by linarith [ht_sub.2]⟩
        refine ⟨t, ht_Icc, ?_⟩
        rw [hAgree i.val i.isLt t ht_sub,
            hvA_eq i.val (by have := i.isLt; omega),
            hvA_eq (i.val + 1) (by have := i.isLt; omega)]
        have htb : t - (i.val : ℝ) = b := by dsimp [t]; ring
        rw [htb, ← ha_eq]
    have hInjLe : ∀ t₁ ∈ Set.Icc (0 : ℝ) (M : ℝ), ∀ t₂ ∈ Set.Icc (0 : ℝ) (M : ℝ),
        t₁ ≤ t₂ → αA t₁ = αA t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hle hEq
      let j₁ := kOf t₁
      let j₂ := kOf t₂
      have hj_le : j₁ ≤ j₂ := hkOf_mono hle
      have hj₁_lt : j₁ < M := hkOf_lt t₁
      have hj₂_lt : j₂ < M := hkOf_lt t₂
      have hseg₁ : αA t₁ ∈ segment ℝ (A[j₁]'(by omega)) (A[j₁ + 1]'(by omega)) := hαA_seg t₁ ht₁
      have hseg₂ : αA t₁ ∈ segment ℝ (A[j₂]'(by omega)) (A[j₂ + 1]'(by omega)) := by
        rw [hEq]; exact hαA_seg t₂ ht₂
      by_cases h0 : j₁ = j₂
      · have hne_v : A[j₁]'(by omega) ≠ A[j₁ + 1]'(by omega) := by
          intro hv
          have := (List.Nodup.getElem_inj_iff hNodup).mp hv
          omega
        have hf₁ : αA t₁ = (1 - (t₁ - (j₁ : ℝ))) • A[j₁]'(by omega) +
            (t₁ - (j₁ : ℝ)) • A[j₁ + 1]'(by omega) := by
          dsimp [αA, j₁]
          rw [hvA_eq (kOf t₁) (by omega), hvA_eq (kOf t₁ + 1) (by omega)]
        have hf₂ : αA t₂ = (1 - (t₂ - (j₁ : ℝ))) • A[j₁]'(by omega) +
            (t₂ - (j₁ : ℝ)) • A[j₁ + 1]'(by omega) := by
          have ht₂_sub : t₂ ∈ Set.Icc (j₁ : ℝ) ((j₁ : ℝ) + 1) := by
            have hb₂ := hkOf_bounds t₂ ht₂
            change (j₂ : ℝ) ≤ t₂ ∧ t₂ ≤ (j₂ : ℝ) + 1 at hb₂
            rwa [← h0] at hb₂
          rw [hAgree j₁ hj₁_lt t₂ ht₂_sub, hvA_eq j₁ (by omega), hvA_eq (j₁ + 1) (by omega)]
        rw [hf₁, hf₂] at hEq
        have hu_eq := hSegInj hne_v hEq
        linarith
      · by_cases h1 : j₂ = j₁ + 1
        · have hj₁_lt2 : j₁ < A.length - 2 := by omega
          have hSegEq : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ + 1 < A.length) (hk₂ : k₂ + 1 < A.length),
              k₁ = k₂ →
              segment ℝ (A[k₁]'(by omega)) (A[k₁ + 1]'hk₁) =
                segment ℝ (A[k₂]'(by omega)) (A[k₂ + 1]'hk₂) := by
            rintro k _ _ _ rfl; rfl
          have hp_mem : αA t₁ ∈
              segment ℝ (A[j₁]'(by omega)) (A[j₁ + 1]'(by omega)) ∩
              segment ℝ (A[j₁ + 1]'(by omega)) (A[j₁ + 2]'(by omega)) :=
            ⟨hseg₁, hSegEq j₂ (j₁ + 1) (by omega) (by omega) h1 ▸ hseg₂⟩
          have hp_eq : αA t₁ = A[j₁ + 1]'(by omega) :=
            Set.mem_singleton_iff.mp (hAdj ⟨j₁, hj₁_lt2⟩ hp_mem)
          have hne_1 : A[j₁]'(by omega) ≠ A[j₁ + 1]'(by omega) := by
            intro hv; have := (List.Nodup.getElem_inj_iff hNodup).mp hv; omega
          have hne_2 : A[j₁ + 1]'(by omega) ≠ A[j₁ + 2]'(by omega) := by
            intro hv; have := (List.Nodup.getElem_inj_iff hNodup).mp hv; omega
          have hf₁ : (1 - (t₁ - (j₁ : ℝ))) • A[j₁]'(by omega) +
              (t₁ - (j₁ : ℝ)) • A[j₁ + 1]'(by omega) =
              (1 - (1 : ℝ)) • A[j₁]'(by omega) + (1 : ℝ) • A[j₁ + 1]'(by omega) := by
            calc (1 - (t₁ - (j₁ : ℝ))) • A[j₁]'(by omega) + (t₁ - (j₁ : ℝ)) • A[j₁ + 1]'(by omega)
                = αA t₁ := by
                  dsimp [αA, j₁]; rw [hvA_eq (kOf t₁) (by omega), hvA_eq (kOf t₁ + 1) (by omega)]
              _ = A[j₁ + 1]'(by omega) := hp_eq
              _ = (1 - (1 : ℝ)) • A[j₁]'(by omega) + (1 : ℝ) • A[j₁ + 1]'(by omega) := by simp
          have hu₁ : t₁ - (j₁ : ℝ) = 1 := hSegInj hne_1 hf₁
          have hf₂ : (1 - (t₂ - ((j₁ + 1 : ℕ) : ℝ))) • A[j₁ + 1]'(by omega) +
              (t₂ - ((j₁ + 1 : ℕ) : ℝ)) • A[j₁ + 2]'(by omega) =
              (1 - (0 : ℝ)) • A[j₁ + 1]'(by omega) + (0 : ℝ) • A[j₁ + 2]'(by omega) := by
            have ht₂_sub : t₂ ∈ Set.Icc ((j₁ + 1 : ℕ) : ℝ) (((j₁ + 1 : ℕ) : ℝ) + 1) := by
              have hb₂ := hkOf_bounds t₂ ht₂
              change (j₂ : ℝ) ≤ t₂ ∧ t₂ ≤ (j₂ : ℝ) + 1 at hb₂
              rwa [h1] at hb₂
            calc (1 - (t₂ - ((j₁ + 1 : ℕ) : ℝ))) • A[j₁ + 1]'(by omega) +
                  (t₂ - ((j₁ + 1 : ℕ) : ℝ)) • A[j₁ + 2]'(by omega)
                = αA t₂ := by
                  rw [hAgree (j₁ + 1) (by omega) t₂ ht₂_sub,
                      hvA_eq (j₁ + 1) (by omega), hvA_eq (j₁ + 2) (by omega)]
              _ = A[j₁ + 1]'(by omega) := by rw [← hEq, hp_eq]
              _ = (1 - (0 : ℝ)) • A[j₁ + 1]'(by omega) + (0 : ℝ) • A[j₁ + 2]'(by omega) := by simp
          have hu₂ : t₂ - ((j₁ + 1 : ℕ) : ℝ) = 0 := hSegInj hne_2 hf₂
          push_cast at hu₂
          linarith
        · exfalso
          have hdisj := hNonAdj ⟨j₁, hj₁_lt⟩ ⟨j₂, hj₂_lt⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          exact Set.disjoint_left.mp hdisj hseg₁ hseg₂
    have hInj_αA : Set.InjOn αA (Set.Icc (0 : ℝ) (M : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      rcases le_total t₁ t₂ with hle | hge
      · exact hInjLe t₁ ht₁ t₂ ht₂ hle hEq
      · exact (hInjLe t₂ ht₂ t₁ ht₁ hge hEq.symm).symm
    let X_Icc := ↥(Set.Icc (0 : ℝ) (M : ℝ))
    let Y_Arc := ↥(polyArcSet2D A)
    have _ : CompactSpace X_Icc := isCompact_iff_compactSpace.mp isCompact_Icc
    let α_sub : X_Icc → Y_Arc := fun x => ⟨αA x.1, hRange ▸ Set.mem_image_of_mem αA x.2⟩
    have hCont_αsub : Continuous α_sub :=
      (continuousOn_iff_continuous_domRestrict.mp hCont_αA).subtype_mk _
    have hBij_αsub : Function.Bijective α_sub := by
      refine ⟨?_, ?_⟩
      · intro x₁ x₂ h
        exact Subtype.ext (hInj_αA x₁.2 x₂.2 (congrArg Subtype.val h))
      · rintro ⟨y, hy⟩
        rw [← hRange] at hy
        rcases hy with ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    let equivA : X_Icc ≃ Y_Arc := Equiv.ofBijective α_sub hBij_αsub
    have hCont_equivA : Continuous equivA := by
      simpa [equivA] using hCont_αsub
    let eA : X_Icc ≃ₜ Y_Arc := hCont_equivA.homeoOfEquivCompactToT2
    let ι_sub : Y_Arc → Y_Arc := fun y => ⟨ι_A y.1, hMaps_ιA y.2⟩
    have hCont_ιsub : Continuous ι_sub :=
      (continuousOn_iff_continuous_domRestrict.mp hCont_ιA).subtype_mk _
    let g_sub : X_Icc → X_Icc := fun x => eA.symm (ι_sub (eA x))
    have hCont_gsub : Continuous g_sub :=
      eA.symm.continuous.comp (hCont_ιsub.comp eA.continuous)
    let clampIcc : ℝ → X_Icc := fun t =>
      ⟨max 0 (min t (M : ℝ)),
       ⟨le_max_left _ _, max_le (Nat.cast_nonneg M) (min_le_right _ _)⟩⟩
    have hCont_clamp : Continuous clampIcc :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    let f_real : ℝ → ℝ := fun t => (g_sub (clampIcc t)).1
    have hCont_freal : Continuous f_real :=
      continuous_subtype_val.comp (hCont_gsub.comp hCont_clamp)
    have hMaps_freal : Set.MapsTo f_real (Set.Icc (0 : ℝ) (M : ℝ)) (Set.Icc (0 : ℝ) (M : ℝ)) :=
      fun t _ => (g_sub (clampIcc t)).2
    obtain ⟨t_star, ht_star, hFix⟩ :=
      exists_mem_Icc_isFixedPt_of_mapsTo hCont_freal.continuousOn (Nat.cast_nonneg M) hMaps_freal
    have hClamp_id : clampIcc t_star = ⟨t_star, ht_star⟩ := by
      apply Subtype.ext
      dsimp [clampIcc]
      rw [min_eq_left ht_star.2, max_eq_right ht_star.1]
    have hgsub_fix : g_sub ⟨t_star, ht_star⟩ = ⟨t_star, ht_star⟩ := by
      apply Subtype.ext
      have hf_eq : f_real t_star = t_star := hFix
      dsimp [f_real] at hf_eq
      rwa [hClamp_id] at hf_eq
    let y_star : Y_Arc := eA ⟨t_star, ht_star⟩
    refine ⟨y_star.1, y_star.2, ?_⟩
    have heA_eq : ι_sub y_star = y_star := by
      calc ι_sub y_star = eA (eA.symm (ι_sub y_star)) := (eA.apply_symm_apply _).symm
        _ = eA (g_sub ⟨t_star, ht_star⟩) := rfl
        _ = y_star := by rw [hgsub_fix]
    exact congrArg Subtype.val heA_eq

  let sets : List (Set (ℝ × ℝ)) := (rawCirs.map polyEdgeSet2D) ++ (rawArcs.map polyArcSet2D)

  have hUnionEq : (⋃ S ∈ sets, S) = diskSingSet F₀ := by
    rw [hSingEq]
    ext p
    simp only [sets, Set.mem_iUnion, Set.mem_union, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨S, (⟨C, hC, rfl⟩ | ⟨A, hA, rfl⟩), hp⟩
      · exact Or.inl ⟨C, hC, hp⟩
      · exact Or.inr ⟨A, hA, hp⟩
    · rintro (⟨C, hC, hp⟩ | ⟨A, hA, hp⟩)
      · exact ⟨polyEdgeSet2D C, Or.inl ⟨C, hC, rfl⟩, hp⟩
      · exact ⟨polyArcSet2D A, Or.inr ⟨A, hA, rfl⟩, hp⟩

  have hSetsProps : ∀ S ∈ sets,
      S.Nonempty ∧ IsCompact S ∧ IsPreconnected S ∧ S ⊆ diskSingSet F₀ := by
    intro S hS
    have hSub : S ⊆ diskSingSet F₀ := by
      intro p hp
      rw [← hUnionEq]
      exact Set.mem_biUnion hS hp
    rw [List.mem_append, List.mem_map, List.mem_map] at hS
    rcases hS with ⟨C, hC, rfl⟩ | ⟨A, hA, rfl⟩
    · obtain ⟨hNe, hComp, hPre⟩ := hCirTop C (hRawCirs C hC).1
      exact ⟨hNe, hComp, hPre, hSub⟩
    · obtain ⟨hNe, hComp, hPre, _, _⟩ := hArcTop A (hRawArcs A hA)
      exact ⟨hNe, hComp, hPre, hSub⟩

  have hDisjIdx : ∀ m₁ m₂ : Fin sets.length, m₁ ≠ m₂ →
      Disjoint (sets[m₁.val]'m₁.isLt) (sets[m₂.val]'m₂.isLt) := by
    intro m₁ m₂ hne
    have hpw := List.pairwise_iff_getElem.mp hRawDisj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw m₁.val m₂.val m₁.isLt m₂.isLt hlt
    · exact (hpw m₂.val m₁.val m₂.isLt m₁.isLt hgt).symm

  have hCompDiff : ∀ k : Fin sets.length,
      IsCompact (diskSingSet F₀ \ (sets[k.val]'k.isLt)) := by
    intro k
    have hDiffEq : diskSingSet F₀ \ (sets[k.val]'k.isLt) =
        ⋃ m ∈ (Finset.univ.erase k), sets[m.val]'m.isLt := by
      ext p
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hp_sing, hp_not⟩
        rw [← hUnionEq, Set.mem_iUnion] at hp_sing
        rcases hp_sing with ⟨S, hpS⟩
        rw [Set.mem_iUnion] at hpS
        rcases hpS with ⟨hS_mem, hp_in⟩
        rw [List.mem_iff_getElem] at hS_mem
        rcases hS_mem with ⟨m, hm_lt, rfl⟩
        refine ⟨⟨m, hm_lt⟩, ?_, hp_in⟩
        intro heq
        apply hp_not
        have hm_eq : m = k.val := congrArg Fin.val heq
        subst hm_eq
        exact hp_in
      · rintro ⟨m, hne, hpm⟩
        refine ⟨(hSetsProps _ (List.getElem_mem _)).2.2.2 hpm, ?_⟩
        exact Set.disjoint_left.mp (hDisjIdx m k hne) hpm
    rw [hDiffEq]
    exact (Finset.univ.erase k).isCompact_biUnion
      (fun m _ => (hSetsProps _ (List.getElem_mem _)).2.1)

  have hExistsCompImg : ∀ k : Fin sets.length,
      ∃ k' : Fin sets.length, ι '' (sets[k.val]'k.isLt) ⊆ sets[k'.val]'k'.isLt := by
    intro k
    obtain ⟨hNe_k, _, hPre_k, hSub_k⟩ := hSetsProps (sets[k.val]'k.isLt) (List.getElem_mem _)
    obtain ⟨x₀, hx₀⟩ := hNe_k
    have hιx₀_sing : ι x₀ ∈ diskSingSet F₀ := hMaps_ι (hSub_k hx₀)
    have hιx₀_union : ι x₀ ∈ ⋃ S ∈ sets, S := hUnionEq.symm ▸ hιx₀_sing
    rw [Set.mem_iUnion] at hιx₀_union
    rcases hιx₀_union with ⟨S', hS'⟩
    rw [Set.mem_iUnion] at hS'
    rcases hS' with ⟨hS'_mem, hιx₀_in⟩
    rw [List.mem_iff_getElem] at hS'_mem
    rcases hS'_mem with ⟨m', hm'_lt, rfl⟩
    let k' : Fin sets.length := ⟨m', hm'_lt⟩
    refine ⟨k', ?_⟩
    let T : Set (ℝ × ℝ) := ι '' (sets[k.val]'k.isLt)
    let U₁ : Set (ℝ × ℝ) := sets[k'.val]'k'.isLt
    let U₂ : Set (ℝ × ℝ) := diskSingSet F₀ \ U₁
    have hPre_T : IsPreconnected T := hPre_k.image ι (hCont_ι.mono hSub_k)
    have hCl_U₁ : IsClosed U₁ := (hSetsProps U₁ (List.getElem_mem _)).2.1.isClosed
    have hCl_U₂ : IsClosed U₂ := (hCompDiff k').isClosed
    have hSub_U : T ⊆ U₁ ∪ U₂ := by
      rintro _ ⟨x, hx, rfl⟩
      have hy : ι x ∈ diskSingSet F₀ := hMaps_ι (hSub_k hx)
      by_cases hy1 : ι x ∈ U₁
      · exact Or.inl hy1
      · exact Or.inr ⟨hy, hy1⟩
    have hInterEmpty : T ∩ (U₁ ∩ U₂) = ∅ := by
      ext y; simp [U₂]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_T U₁ U₂ hCl_U₁ hCl_U₂
        hSub_U hInterEmpty with hT1 | hT2
    · exact hT1
    · exfalso
      have hmem2 : ι x₀ ∈ U₂ := hT2 (Set.mem_image_of_mem ι hx₀)
      exact hmem2.2 hιx₀_in

  choose π hπ_sub using hExistsCompImg

  have hπ_inv : ∀ k : Fin sets.length, π (π k) = k := by
    intro k
    obtain ⟨x₀, hx₀⟩ := (hSetsProps (sets[k.val]'k.isLt) (List.getElem_mem _)).1
    have hx₀_sing : x₀ ∈ diskSingSet F₀ :=
      (hSetsProps (sets[k.val]'k.isLt) (List.getElem_mem _)).2.2.2 hx₀
    have h1 : ι x₀ ∈ sets[(π k).val]'(π k).isLt := hπ_sub k (Set.mem_image_of_mem ι hx₀)
    have h2 : ι (ι x₀) ∈ sets[(π (π k)).val]'(π (π k)).isLt :=
      hπ_sub (π k) (Set.mem_image_of_mem ι h1)
    rw [(hProps_ι x₀ hx₀_sing).1] at h2
    by_contra hne
    exact Set.disjoint_left.mp (hDisjIdx (π (π k)) k hne) h2 hx₀

  have hπ_img : ∀ k : Fin sets.length,
      ι '' (sets[k.val]'k.isLt) = sets[(π k).val]'(π k).isLt := by
    intro k
    refine Set.Subset.antisymm (hπ_sub k) ?_
    intro y hy
    have hy_sing : y ∈ diskSingSet F₀ :=
      (hSetsProps (sets[(π k).val]'(π k).isLt) (List.getElem_mem _)).2.2.2 hy
    have hιy_mem : ι y ∈ sets[(π (π k)).val]'(π (π k)).isLt :=
      hπ_sub (π k) (Set.mem_image_of_mem ι hy)
    have hιy_k : ι y ∈ sets[k.val]'k.isLt := by
      have heq : (π (π k)).val = k.val := congrArg Fin.val (hπ_inv k)
      simpa [heq] using hιy_mem
    exact ⟨ι y, hιy_k, (hProps_ι y hy_sing).1⟩

  have hSetsLen : sets.length = rawCirs.length + rawArcs.length := by
    simp [sets]

  let kCir : Fin rawCirs.length → Fin sets.length :=
    fun i => ⟨i.val, by rw [hSetsLen]; omega⟩
  let kArc : Fin rawArcs.length → Fin sets.length :=
    fun j => ⟨rawCirs.length + j.val, by rw [hSetsLen]; omega⟩

  have hkCir_set : ∀ i : Fin rawCirs.length,
      sets[(kCir i).val]'(kCir i).isLt = polyEdgeSet2D (rawCirs[i.val]'i.isLt) := by
    intro i
    dsimp [sets, kCir]
    rw [List.getElem_append_left (by simp [i.isLt]), List.getElem_map]

  have hkArc_set : ∀ j : Fin rawArcs.length,
      sets[(kArc j).val]'(kArc j).isLt = polyArcSet2D (rawArcs[j.val]'j.isLt) := by
    intro j
    dsimp [sets, kArc]
    rw [List.getElem_append_right (by simp), List.getElem_map]
    congr 2
    simp

  have hCirSort : ∀ i : Fin rawCirs.length, (π (kCir i)).val < rawCirs.length := by
    intro i
    by_contra hge
    have hge' : rawCirs.length ≤ (π (kCir i)).val := not_lt.mp hge
    have hlt_arc : (π (kCir i)).val - rawCirs.length < rawArcs.length := by
      have hlt_s := Nat.lt_of_lt_of_eq (π (kCir i)).isLt hSetsLen
      omega
    let j : Fin rawArcs.length := ⟨(π (kCir i)).val - rawCirs.length, hlt_arc⟩
    have hπ_eq : π (kCir i) = kArc j := by
      ext; dsimp [kArc, j]; omega
    have hImgEq : ι '' polyEdgeSet2D (rawCirs[i.val]'i.isLt) =
        polyArcSet2D (rawArcs[j.val]'j.isLt) := by
      calc ι '' polyEdgeSet2D (rawCirs[i.val]'i.isLt)
          = ι '' (sets[(kCir i).val]'(kCir i).isLt) := by rw [hkCir_set]
        _ = sets[(π (kCir i)).val]'(π (kCir i)).isLt := hπ_img (kCir i)
        _ = sets[(kArc j).val]'(kArc j).isLt := by simp [hπ_eq]
        _ = polyArcSet2D (rawArcs[j.val]'j.isLt) := hkArc_set j
    obtain ⟨q, hq_arc, hq_bdry⟩ := (hArcTop _ (hRawArcs _ (List.getElem_mem _))).2.2.2.1
    rw [← hImgEq] at hq_arc
    rcases hq_arc with ⟨p, hp_cir, rfl⟩
    have hp_sing : p ∈ diskSingSet F₀ := by
      rw [hSingEq]
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem _, hp_cir⟩)
    have hp_bdry : max (|p.1|) (|p.2|) = 1 := ((hProps_ι p hp_sing).2.2.2).mp hq_bdry
    have hp_in : |p.1| < 1 ∧ |p.2| < 1 :=
      (hRawCirs _ (List.getElem_mem _)).2.2 hp_cir
    have hp_lt : max (|p.1|) (|p.2|) < 1 := max_lt hp_in.1 hp_in.2
    linarith

  have hArcSort : ∀ j : Fin rawArcs.length, rawCirs.length ≤ (π (kArc j)).val := by
    intro j
    by_contra hlt
    have hlt' : (π (kArc j)).val < rawCirs.length := not_le.mp hlt
    let i : Fin rawCirs.length := ⟨(π (kArc j)).val, hlt'⟩
    have hπ_eq : π (kArc j) = kCir i := by ext; rfl
    have hinv_eq : kArc j = π (kCir i) := by
      calc kArc j = π (π (kArc j)) := (hπ_inv (kArc j)).symm
        _ = π (kCir i) := by rw [hπ_eq]
    have h1 : (kArc j).val = rawCirs.length + j.val := rfl
    have h2 : (π (kCir i)).val < rawCirs.length := hCirSort i
    rw [← hinv_eq, h1] at h2
    omega

  let π_cir : Fin rawCirs.length → Fin rawCirs.length :=
    fun i => ⟨(π (kCir i)).val, hCirSort i⟩
  let π_arc : Fin rawArcs.length → Fin rawArcs.length :=
    fun j => ⟨(π (kArc j)).val - rawCirs.length, by
      have hlt_s := Nat.lt_of_lt_of_eq (π (kArc j)).isLt hSetsLen
      have hge_s := hArcSort j
      omega⟩

  have hkCir_π : ∀ i : Fin rawCirs.length, kCir (π_cir i) = π (kCir i) := by
    intro i; ext; rfl
  have hkArc_π : ∀ j : Fin rawArcs.length, kArc (π_arc j) = π (kArc j) := by
    intro j
    apply Fin.ext
    change rawCirs.length + ((π (kArc j)).val - rawCirs.length) = (π (kArc j)).val
    have := hArcSort j
    omega

  have hπ_cir_inv : ∀ i : Fin rawCirs.length, π_cir (π_cir i) = i := by
    intro i
    have h := hπ_inv (kCir i)
    rw [← hkCir_π i, ← hkCir_π (π_cir i)] at h
    have hv : (kCir (π_cir (π_cir i))).val = (kCir i).val := congrArg Fin.val h
    exact Fin.ext hv

  have hπ_arc_inv : ∀ j : Fin rawArcs.length, π_arc (π_arc j) = j := by
    intro j
    have h := hπ_inv (kArc j)
    rw [← hkArc_π j, ← hkArc_π (π_arc j)] at h
    have hv : rawCirs.length + (π_arc (π_arc j)).val = rawCirs.length + j.val :=
      congrArg Fin.val h
    exact Fin.ext (by omega)

  have hπ_cir_img : ∀ i : Fin rawCirs.length,
      ι '' polyEdgeSet2D (rawCirs[i.val]'i.isLt) =
        polyEdgeSet2D (rawCirs[(π_cir i).val]'(π_cir i).isLt) := by
    intro i
    calc ι '' polyEdgeSet2D (rawCirs[i.val]'i.isLt)
        = ι '' (sets[(kCir i).val]'(kCir i).isLt) := by rw [hkCir_set]
      _ = sets[(π (kCir i)).val]'(π (kCir i)).isLt := hπ_img (kCir i)
      _ = sets[(kCir (π_cir i)).val]'(kCir (π_cir i)).isLt := by simp [hkCir_π]
      _ = polyEdgeSet2D (rawCirs[(π_cir i).val]'(π_cir i).isLt) := hkCir_set (π_cir i)

  have hπ_arc_img : ∀ j : Fin rawArcs.length,
      ι '' polyArcSet2D (rawArcs[j.val]'j.isLt) =
        polyArcSet2D (rawArcs[(π_arc j).val]'(π_arc j).isLt) := by
    intro j
    calc ι '' polyArcSet2D (rawArcs[j.val]'j.isLt)
        = ι '' (sets[(kArc j).val]'(kArc j).isLt) := by rw [hkArc_set]
      _ = sets[(π (kArc j)).val]'(π (kArc j)).isLt := hπ_img (kArc j)
      _ = sets[(kArc (π_arc j)).val]'(kArc (π_arc j)).isLt := by simp [hkArc_π]
      _ = polyArcSet2D (rawArcs[(π_arc j).val]'(π_arc j).isLt) := hkArc_set (π_arc j)

  have hπ_cir_fpf : ∀ i : Fin rawCirs.length, π_cir i ≠ i := by
    intro i heq
    let C₀ := rawCirs[i.val]'i.isLt
    have hC₀_mem : C₀ ∈ rawCirs := List.getElem_mem _
    have hSub_C₀ : polyEdgeSet2D C₀ ⊆ diskSingSet F₀ := by
      intro p hp
      rw [hSingEq]
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨C₀, hC₀_mem, hp⟩)
    have hMaps_C₀ : Set.MapsTo ι (polyEdgeSet2D C₀) (polyEdgeSet2D C₀) := by
      intro p hp
      have himg : ι p ∈ ι '' polyEdgeSet2D C₀ := Set.mem_image_of_mem ι hp
      rw [hπ_cir_img i] at himg
      simpa [C₀, heq] using himg
    have hComp_C₀ : IsCompact (polyEdgeSet2D C₀) :=
      (hCirTop C₀ (hRawCirs C₀ hC₀_mem).1).2.1
    have hCompDiff_C₀ : IsCompact (diskSingSet F₀ \ polyEdgeSet2D C₀) := by
      have h := hCompDiff (kCir i)
      rwa [hkCir_set i] at h
    exact hNoSelfCir C₀ hC₀_mem hComp_C₀ hCompDiff_C₀ ι (hCont_ι.mono hSub_C₀) hMaps_C₀
      (fun p hp =>
        let hp_s := hSub_C₀ hp
        ⟨(hProps_ι p hp_s).1, (hProps_ι p hp_s).2.1, (hProps_ι p hp_s).2.2.1⟩)

  have hπ_arc_fpf : ∀ j : Fin rawArcs.length, π_arc j ≠ j := by
    intro j heq
    let A₀ := rawArcs[j.val]'j.isLt
    have hA₀_mem : A₀ ∈ rawArcs := List.getElem_mem _
    have hSub_A₀ : polyArcSet2D A₀ ⊆ diskSingSet F₀ := by
      intro p hp
      rw [hSingEq]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨A₀, hA₀_mem, hp⟩)
    have hMaps_A₀ : Set.MapsTo ι (polyArcSet2D A₀) (polyArcSet2D A₀) := by
      intro p hp
      have himg : ι p ∈ ι '' polyArcSet2D A₀ := Set.mem_image_of_mem ι hp
      rw [hπ_arc_img j] at himg
      simpa [A₀, heq] using himg
    obtain ⟨p, hp_A₀, hp_fix⟩ :=
      (hArcTop A₀ (hRawArcs A₀ hA₀_mem)).2.2.2.2 ι (hCont_ι.mono hSub_A₀) hMaps_A₀
    exact (hProps_ι p (hSub_A₀ hp_A₀)).2.1 hp_fix

  have hPairPerm : ∀ {α β : Type} (xs : List α) (f : α → β)
      (σ : Fin xs.length → Fin xs.length),
      (∀ i : Fin xs.length, σ (σ i) = i ∧ σ i ≠ i) →
      ∃ pairs : List (α × α),
        (∀ P ∈ pairs, ∃ i : Fin xs.length,
          P.1 = xs[i.val]'i.isLt ∧ P.2 = xs[(σ i).val]'(σ i).isLt) ∧
        List.Perm (pairs.flatMap (fun P => [f P.1, f P.2])) (xs.map f) := by
    intro α β xs f σ hσ
    let m := xs.length
    let pairIdx : List (Fin m) := (List.finRange m).filter (fun i => decide (i < σ i))
    let pairs : List (α × α) := pairIdx.map (fun i => (xs[i.val]'i.isLt, xs[(σ i).val]'(σ i).isLt))
    refine ⟨pairs, ?_, ?_⟩
    · intro P hP
      rcases List.mem_map.mp hP with ⟨i, _, rfl⟩
      exact ⟨i, rfl, rfl⟩
    · let flatIdx : List (Fin m) := pairIdx.flatMap (fun i => [i, σ i])
      have hPairNodup : pairIdx.Nodup := (List.nodup_finRange m).filter _
      have hPairLt : ∀ i ∈ pairIdx, i < σ i := by
        intro i hi
        simpa [pairIdx] using (List.mem_filter.mp hi).2
      have hFlatNodup : flatIdx.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro i _
          simp [(hσ i).2.symm]
        · refine hPairNodup.pairwise_of_forall_ne ?_
          intro i₁ hi₁ i₂ hi₂ hne
          have hlt₁ : i₁ < σ i₁ := hPairLt i₁ hi₁
          have hlt₂ : i₂ < σ i₂ := hPairLt i₂ hi₂
          change List.Disjoint [i₁, σ i₁] [i₂, σ i₂]
          rw [List.disjoint_left]
          intro x hx₁ hx₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with heq | heq
          · exact hne heq
          · have hσ_eq : σ x = i₂ := by rw [heq, (hσ i₂).1]
            rw [← heq, ← hσ_eq] at hlt₂
            exact lt_asymm hlt₁ hlt₂
          · subst heq
            have hσ_eq : i₁ = σ (σ i₁) := ((hσ i₁).1).symm
            exact lt_asymm hlt₂ (by rwa [← hσ_eq])
          · have h_eq : i₁ = i₂ := by
              calc i₁ = σ (σ i₁) := ((hσ i₁).1).symm
                _ = σ (σ i₂) := by rw [heq]
                _ = i₂ := (hσ i₂).1
            exact hne h_eq
      have hFlatMem : ∀ k : Fin m, k ∈ flatIdx ↔ k ∈ List.finRange m := by
        intro k
        simp only [List.mem_finRange, iff_true]
        rw [List.mem_flatMap]
        rcases lt_trichotomy k (σ k) with hlt | heq | hgt
        · refine ⟨k, ?_, by simp⟩
          rw [List.mem_filter]
          exact ⟨List.mem_finRange k, decide_eq_true hlt⟩
        · exact absurd heq.symm (hσ k).2
        · refine ⟨σ k, ?_, by simp [(hσ k).1]⟩
          rw [List.mem_filter]
          refine ⟨List.mem_finRange (σ k), decide_eq_true ?_⟩
          rwa [(hσ k).1]
      have hPermIdx : flatIdx.Perm (List.finRange m) :=
        (List.perm_ext_iff_of_nodup hFlatNodup (List.nodup_finRange m)).mpr hFlatMem
      let g : Fin m → β := fun k => f (xs[k.val]'k.isLt)
      have hMapL : flatIdx.map g = pairs.flatMap (fun P => [f P.1, f P.2]) := by
        dsimp [flatIdx, pairs, g]
        rw [List.map_flatMap, List.flatMap_map]
        rfl
      have hMapR : (List.finRange m).map g = xs.map f := by
        apply List.ext_getElem
        · simp [m]
        · intro k hk₁ hk₂
          simp [g]
      rw [← hMapL, ← hMapR]
      exact hPermIdx.map g

  obtain ⟨cirPairs₀, hCirPairs_mem, hPerm_cir⟩ :=
    hPairPerm rawCirs polyEdgeSet2D π_cir (fun i => ⟨hπ_cir_inv i, hπ_cir_fpf i⟩)
  obtain ⟨arcPairs₀, hArcPairs_mem, hPerm_arc⟩ :=
    hPairPerm rawArcs polyArcSet2D π_arc (fun j => ⟨hπ_arc_inv j, hπ_arc_fpf j⟩)

  refine ⟨cirPairs₀, arcPairs₀, ?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨i, hP1, hP2⟩ := hCirPairs_mem P hP
    rw [hP1, hP2]
    obtain ⟨hS1, hN1, hIn1⟩ := hRawCirs _ (List.getElem_mem _)
    obtain ⟨hS2, hN2, hIn2⟩ := hRawCirs _ (List.getElem_mem _)
    refine ⟨hS1, hN1, hIn1, hS2, hN2, hIn2, ?_, ?_⟩
    · intro p hp
      have hp_sing : p ∈ diskSingSet F₀ := by
        rw [hSingEq]
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem _, hp⟩)
      have hq_mem : ι p ∈ polyEdgeSet2D (rawCirs[(π_cir i).val]'(π_cir i).isLt) := by
        rw [← hπ_cir_img i]
        exact Set.mem_image_of_mem ι hp
      exact ⟨ι p, hq_mem, (hProps_ι p hp_sing).2.2.1⟩
    · intro q hq
      have hq_sing : q ∈ diskSingSet F₀ := by
        rw [hSingEq]
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem _, hq⟩)
      have hp_mem : ι q ∈ polyEdgeSet2D (rawCirs[i.val]'i.isLt) := by
        have h1 : ι q ∈ polyEdgeSet2D (rawCirs[(π_cir (π_cir i)).val]'(π_cir (π_cir i)).isLt) := by
          rw [← hπ_cir_img (π_cir i)]
          exact Set.mem_image_of_mem ι hq
        have heq : (π_cir (π_cir i)).val = i.val := congrArg Fin.val (hπ_cir_inv i)
        simpa [heq] using h1
      exact ⟨ι q, hp_mem, ((hProps_ι q hq_sing).2.2.1).symm⟩
  · intro P hP
    obtain ⟨j, hP1, hP2⟩ := hArcPairs_mem P hP
    rw [hP1, hP2]
    refine ⟨hRawArcs _ (List.getElem_mem _), hRawArcs _ (List.getElem_mem _), ?_, ?_⟩
    · intro p hp
      have hp_sing : p ∈ diskSingSet F₀ := by
        rw [hSingEq]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem _, hp⟩)
      have hq_mem : ι p ∈ polyArcSet2D (rawArcs[(π_arc j).val]'(π_arc j).isLt) := by
        rw [← hπ_arc_img j]
        exact Set.mem_image_of_mem ι hp
      exact ⟨ι p, hq_mem, (hProps_ι p hp_sing).2.2.1⟩
    · intro q hq
      have hq_sing : q ∈ diskSingSet F₀ := by
        rw [hSingEq]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem _, hq⟩)
      have hp_mem : ι q ∈ polyArcSet2D (rawArcs[j.val]'j.isLt) := by
        have h1 : ι q ∈ polyArcSet2D (rawArcs[(π_arc (π_arc j)).val]'(π_arc (π_arc j)).isLt) := by
          rw [← hπ_arc_img (π_arc j)]
          exact Set.mem_image_of_mem ι hq
        have heq : (π_arc (π_arc j)).val = j.val := congrArg Fin.val (hπ_arc_inv j)
        simpa [heq] using h1
      exact ⟨ι q, hp_mem, ((hProps_ι q hq_sing).2.2.1).symm⟩
  · have hPermAll := hPerm_cir.append hPerm_arc
    exact (hPermAll.pairwise_iff (fun {_ _} h => h.symm)).mpr hRawDisj
  · have hPermAll := hPerm_cir.append hPerm_arc
    rw [← hUnionEq]
    ext p
    simp only [Set.mem_iUnion, exists_prop]
    exact exists_congr (fun S => and_congr_left (fun _ => hPermAll.symm.mem_iff))


theorem zh_bicollar_star_jacobian_sign_constancy : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F₀ : R3 → (Fin V.n → ℝ))
      (cells_F₀ : List PolyCell3)
      (r_loc : ℝ),
      0 < r_loc →
      IsValidZHLoopMan3 M_carr M_bdry V →
      ContinuousOn F₀ (closedCube3 1) →
      Set.MapsTo F₀ (closedCube3 1) V.carrier →
      IsPolyCellPartition (closedCube3 1) cells_F₀ →
      (∀ H ∈ cells_F₀,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F₀ A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) →
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F₀ x₁ = F₀ x₂ → x₁ = x₂) →
      ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧
        ∀ H ∈ cells_F₀,
          ∀ (A : R3 →ᵃ[ℝ] (Fin V.n → ℝ))
            (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
            Set.EqOn F₀ A (polyCellSet H) →
            t ∈ V.tets →
            F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t) →
            ∀ v ∈ tetFinset t,
              0 < σ₀ * det3Vec
                (V.starGeom v (A.linear (BraidClosure.mkR3 1 0 0)))
                (V.starGeom v (A.linear (BraidClosure.mkR3 0 1 0)))
                (V.starGeom v (A.linear (BraidClosure.mkR3 0 0 1))) :=
by
  classical
  intro N_base M_carr M_bdry V F₀ cells_F₀ r_loc hr_pos hValid_V _hCont_F₀ _hMaps_F₀
    hPart_F₀ hAff_F₀ hInj_loc

  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let det3L : (R3 →ₗ[ℝ] R3) → ℝ := fun L => det3Vec (L e₀) (L e₁) (L e₂)

  have hDecompR3 : ∀ x : R3, x = (x 0) • e₀ + (x 1) • e₁ + (x 2) • e₂ := by
    intro x
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]

  have hLinApply : ∀ (L : R3 →ₗ[ℝ] R3) (x : R3),
      L x = (x 0) • L e₀ + (x 1) • L e₁ + (x 2) • L e₂ := by
    intro L x
    conv_lhs => rw [hDecompR3 x]
    simp only [map_add, map_smul]

  have hDetComp : ∀ (L₁ L₂ : R3 →ₗ[ℝ] R3), det3L (L₁.comp L₂) = det3L L₁ * det3L L₂ := by
    intro L₁ L₂
    dsimp only [det3L, LinearMap.comp_apply]
    rw [hLinApply L₁ (L₂ e₀), hLinApply L₁ (L₂ e₁), hLinApply L₁ (L₂ e₂)]
    dsimp only [det3Vec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetEq : ∀ L : R3 →ₗ[ℝ] R3, LinearMap.det L = det3L L := by
    intro L
    let b : Module.Basis (Fin 3) ℝ R3 :=
      Module.Basis.ofEquivFun (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ))
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_three]
    have hb0 : b 0 = e₀ := by
      ext i; fin_cases i <;> simp [b, e₀, BraidClosure.mkR3, Module.Basis.ofEquivFun]
    have hb1 : b 1 = e₁ := by
      ext i; fin_cases i <;> simp [b, e₁, BraidClosure.mkR3, Module.Basis.ofEquivFun]
    have hb2 : b 2 = e₂ := by
      ext i; fin_cases i <;> simp [b, e₂, BraidClosure.mkR3, Module.Basis.ofEquivFun]
    have hrepr : ∀ (u : R3) (i : Fin 3), b.repr u i = u i := fun _ _ => rfl
    simp only [LinearMap.toMatrix_apply, hb0, hb1, hb2, hrepr, det3L, det3Vec]
    ring

  have hInjToBijDet : ∀ L : R3 →ₗ[ℝ] R3,
      Function.Injective L → Function.Surjective L ∧ det3L L ≠ 0 := by
    intro L hInj
    have hSurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hInj
    have hUnit : IsUnit L := (LinearMap.isUnit_iff_ker_eq_bot L).mpr (LinearMap.ker_eq_bot.mpr hInj)
    have hDetUnit : IsUnit (LinearMap.det L) := (LinearMap.isUnit_iff_isUnit_det L).mp hUnit
    rw [hDetEq L] at hDetUnit
    exact ⟨hSurj, hDetUnit.ne_zero⟩

  have hCramerInv : ∀ L : R3 →ₗ[ℝ] R3, det3L L ≠ 0 →
      ∃ L_inv : R3 →ₗ[ℝ] R3, (∀ y : R3, L (L_inv y) = y) ∧ (∀ x : R3, L_inv (L x) = x) := by
    intro L hD
    let c₀ := L e₀
    let c₁ := L e₁
    let c₂ := L e₂
    let D := det3L L
    let adj : R3 →ₗ[ℝ] R3 :=
      { toFun := fun y =>
          BraidClosure.mkR3 (det3Vec y c₁ c₂) (det3Vec c₀ y c₂) (det3Vec c₀ c₁ y)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, det3Vec] <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, det3Vec] <;> ring }
    have hL_adj : ∀ y : R3, L (adj y) = D • y := by
      intro y
      rw [hLinApply L (adj y)]
      ext i
      fin_cases i <;> simp [adj, BraidClosure.mkR3, D, det3L, c₀, c₁, c₂, det3Vec] <;> ring
    have hadj_L : ∀ x : R3, adj (L x) = D • x := by
      intro x
      rw [hLinApply L x]
      ext i
      fin_cases i <;> simp [adj, BraidClosure.mkR3, D, det3L, c₀, c₁, c₂, det3Vec] <;> ring
    refine ⟨D⁻¹ • adj, ?_, ?_⟩
    · intro y
      rw [LinearMap.smul_apply, map_smul, hL_adj y, smul_smul, inv_mul_cancel₀ hD, one_smul]
    · intro x
      rw [LinearMap.smul_apply, hadj_L x, smul_smul, inv_mul_cancel₀ hD, one_smul]

  have hAffAdd : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (A : R3 →ᵃ[ℝ] E) (x v : R3), A (x + v) = A x + A.linear v := by
    intro E _ _ A x v
    have h := A.map_vadd x v
    change A (v + x) = A.linear v + A x at h
    rw [add_comm x v, h, add_comm]

  have hBallStep : ∀ (x₀ : R3) (r₀ : ℝ), 0 < r₀ → ∀ u : R3,
      let η : ℝ := r₀ / (2 * (‖u‖ + 1))
      0 < η ∧ x₀ + η • u ∈ Metric.ball x₀ r₀ := by
    intro x₀ r₀ hr₀ u
    dsimp only
    set η : ℝ := r₀ / (2 * (‖u‖ + 1))
    have hden : 0 < 2 * (‖u‖ + 1) := by linarith [norm_nonneg u]
    have hη : 0 < η := div_pos hr₀ hden
    refine ⟨hη, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hη)]
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg u]

  let starLin : Fin V.n → ((Fin V.n → ℝ) →ₗ[ℝ] R3) := fun v =>
    { toFun := V.starGeom v
      map_add' := fun x y => by
        simp only [ZHLoopMan3.starGeom, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [ZHLoopMan3.starGeom, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }

  have hTetSum : ∀ {M : Type} [AddCommMonoid M]
      (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n), t ∈ V.tets →
      ∀ f : Fin V.n → M,
        ∑ i ∈ tetFinset t, f i = f t.1 + (f t.2.1 + (f t.2.2.1 + f t.2.2.2)) := by
    intro M _ t ht f
    have hcard : (tetFinset t).card = 4 := hValid_V.2.2.1 t ht
    dsimp only [tetFinset] at hcard ⊢
    have h0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin V.n)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hcard
      have hle : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin V.n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
      omega
    rw [Finset.card_insert_of_notMem h0] at hcard
    have hcard3 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin V.n)).card = 3 := by omega
    have h1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin V.n)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hcard3
      have hle : ({t.2.2.1, t.2.2.2} : Finset (Fin V.n)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    rw [Finset.card_insert_of_notMem h1] at hcard3
    have hcard2 : ({t.2.2.1, t.2.2.2} : Finset (Fin V.n)).card = 2 := by omega
    have h2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin V.n)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hcard2
      simp at hcard2
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]

  
  have hS1_cell_sign : ∀ (S : Set R3) (x₀ : R3) (r₀ : ℝ),
      0 < r₀ →
      Metric.ball x₀ r₀ ⊆ S →
      Set.InjOn F₀ (Metric.ball x₀ r₀) →
      (∃ A₀ : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F₀ A₀ S) →
      (∃ t₀ ∈ V.tets, F₀ '' S ⊆ simplexCarrier V.n (tetFinset t₀)) →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ (A : R3 →ᵃ[ℝ] (Fin V.n → ℝ))
          (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
          Set.EqOn F₀ A S →
          t ∈ V.tets →
          F₀ '' S ⊆ simplexCarrier V.n (tetFinset t) →
          ∀ v ∈ tetFinset t,
            0 < σ * det3L ((starLin v).comp A.linear) := by
    intro S x₀ r₀ hr₀ hBallS hInjBall ⟨A₀, hEq₀⟩ ⟨t₀, ht₀, hImg₀⟩
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r₀ := Metric.mem_ball_self hr₀
    have hx₀_S : x₀ ∈ S := hBallS hx₀_ball
    let B_of : (R3 →ᵃ[ℝ] (Fin V.n → ℝ)) → (Fin V.n × Fin V.n × Fin V.n × Fin V.n) →
        (R3 →ₗ[ℝ] R3) := fun A t =>
      { toFun := fun u =>
          BraidClosure.mkR3 (A.linear u t.2.1) (A.linear u t.2.2.1) (A.linear u t.2.2.2)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3]
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] }
    let S_of : (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → Fin V.n → (R3 →ₗ[ℝ] R3) := fun t v =>
      { toFun := fun y =>
          (y 0) • (V.starPos v t.2.1 - V.starPos v t.1) +
          (y 1) • (V.starPos v t.2.2.1 - V.starPos v t.1) +
          (y 2) • (V.starPos v t.2.2.2 - V.starPos v t.1)
        map_add' := fun x y => by
          simp only [PiLp.add_apply, add_smul]; abel
        map_smul' := fun r x => by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
    have hPairProps : ∀ (A : R3 →ᵃ[ℝ] (Fin V.n → ℝ))
        (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
        Set.EqOn F₀ A S →
        t ∈ V.tets →
        F₀ '' S ⊆ simplexCarrier V.n (tetFinset t) →
        A.linear = A₀.linear ∧
        (∀ v : Fin V.n, (starLin v).comp A.linear = (S_of t v).comp (B_of A t)) ∧
        (∀ v ∈ tetFinset t, 0 < det3L (S_of t v)) ∧
        det3L (B_of A t) ≠ 0 ∧
        tetFinset t = Finset.univ.filter (fun i : Fin V.n => 0 < F₀ x₀ i) := by
      intro A t hEq ht hImg
      have hLinEq : A.linear = A₀.linear := by
        ext u i
        obtain ⟨hη, hy_ball⟩ := hBallStep x₀ r₀ hr₀ u
        set η : ℝ := r₀ / (2 * (‖u‖ + 1))
        have hy_S : x₀ + η • u ∈ S := hBallS hy_ball
        have hAy : A (x₀ + η • u) = A₀ (x₀ + η • u) :=
          (hEq hy_S).symm.trans (hEq₀ hy_S)
        have hAx₀ : A x₀ = A₀ x₀ := (hEq hx₀_S).symm.trans (hEq₀ hx₀_S)
        rw [hAffAdd A x₀ (η • u), hAffAdd A₀ x₀ (η • u), hAx₀] at hAy
        have hlin_smul : A.linear (η • u) = A₀.linear (η • u) := add_left_cancel hAy
        rw [map_smul, map_smul] at hlin_smul
        have hlin_u : A.linear u = A₀.linear u :=
          smul_right_injective _ (ne_of_gt hη) hlin_smul
        exact congrFun hlin_u i
      have hSimp_S : ∀ x ∈ S, A x ∈ simplexCarrier V.n (tetFinset t) := by
        intro x hx
        rw [← hEq hx]
        exact hImg ⟨x, hx, rfl⟩
      have hSupp_lin : ∀ (u : R3) (i : Fin V.n), i ∉ tetFinset t → A.linear u i = 0 := by
        intro u i hi
        obtain ⟨hη, hy_ball⟩ := hBallStep x₀ r₀ hr₀ u
        set η : ℝ := r₀ / (2 * (‖u‖ + 1))
        have hy_S : x₀ + η • u ∈ S := hBallS hy_ball
        have h0y : A (x₀ + η • u) i = 0 := (hSimp_S _ hy_S).2.2 i hi
        have h0x : A x₀ i = 0 := (hSimp_S _ hx₀_S).2.2 i hi
        rw [hAffAdd A x₀ (η • u), map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0x, zero_add] at h0y
        exact (mul_eq_zero.mp h0y).resolve_left (ne_of_gt hη)
      have hSum_lin : ∀ u : R3, ∑ i : Fin V.n, A.linear u i = 0 := by
        intro u
        obtain ⟨hη, hy_ball⟩ := hBallStep x₀ r₀ hr₀ u
        set η : ℝ := r₀ / (2 * (‖u‖ + 1))
        have hy_S : x₀ + η • u ∈ S := hBallS hy_ball
        have h1y : ∑ i : Fin V.n, A (x₀ + η • u) i = 1 := (hSimp_S _ hy_S).2.1
        have h1x : ∑ i : Fin V.n, A x₀ i = 1 := (hSimp_S _ hx₀_S).2.1
        have hdiff : ∑ i : Fin V.n, (A (x₀ + η • u) i - A x₀ i) = 0 := by
          rw [Finset.sum_sub_distrib, h1y, h1x, sub_self]
        have hterm : ∀ i : Fin V.n, A (x₀ + η • u) i - A x₀ i = η * A.linear u i := by
          intro i
          rw [hAffAdd A x₀ (η • u), map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
        simp only [hterm, ← Finset.mul_sum] at hdiff
        exact (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hη)
      have hU0_lin : ∀ u : R3,
          A.linear u t.1 = -(A.linear u t.2.1 + A.linear u t.2.2.1 + A.linear u t.2.2.2) := by
        intro u
        have hsum0 := hSum_lin u
        have hsub : ∑ i : Fin V.n, A.linear u i = ∑ i ∈ tetFinset t, A.linear u i := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hSupp_lin u i hi)
        rw [hsub, hTetSum t ht (fun i => A.linear u i)] at hsum0
        linarith
      have hFact : ∀ v : Fin V.n, (starLin v).comp A.linear = (S_of t v).comp (B_of A t) := by
        intro v
        apply LinearMap.ext
        intro u
        change ∑ j : Fin V.n, (A.linear u j) • V.starPos v j =
          ((B_of A t u) 0) • (V.starPos v t.2.1 - V.starPos v t.1) +
          ((B_of A t u) 1) • (V.starPos v t.2.2.1 - V.starPos v t.1) +
          ((B_of A t u) 2) • (V.starPos v t.2.2.2 - V.starPos v t.1)
        have hsub_v : ∑ j : Fin V.n, (A.linear u j) • V.starPos v j =
            ∑ j ∈ tetFinset t, (A.linear u j) • V.starPos v j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
          rw [hSupp_lin u j hj, zero_smul]
        rw [hsub_v, hTetSum t ht (fun j => (A.linear u j) • V.starPos v j), hU0_lin u]
        have hb0 : (B_of A t u) 0 = A.linear u t.2.1 := rfl
        have hb1 : (B_of A t u) 1 = A.linear u t.2.2.1 := rfl
        have hb2 : (B_of A t u) 2 = A.linear u t.2.2.2 := rfl
        rw [hb0, hb1, hb2]
        module
      have hDetS_pos : ∀ v ∈ tetFinset t, 0 < det3L (S_of t v) := by
        intro v hv
        have he0 : S_of t v e₀ = V.starPos v t.2.1 - V.starPos v t.1 := by
          dsimp only [S_of, LinearMap.coe_mk, AddHom.coe_mk]
          have h0 : e₀ 0 = 1 := rfl
          have h1 : e₀ 1 = 0 := rfl
          have h2 : e₀ 2 = 0 := rfl
          rw [h0, h1, h2, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        have he1 : S_of t v e₁ = V.starPos v t.2.2.1 - V.starPos v t.1 := by
          dsimp only [S_of, LinearMap.coe_mk, AddHom.coe_mk]
          have h0 : e₁ 0 = 0 := rfl
          have h1 : e₁ 1 = 1 := rfl
          have h2 : e₁ 2 = 0 := rfl
          rw [h0, h1, h2, zero_smul, one_smul, zero_smul, zero_add, add_zero]
        have he2 : S_of t v e₂ = V.starPos v t.2.2.2 - V.starPos v t.1 := by
          dsimp only [S_of, LinearMap.coe_mk, AddHom.coe_mk]
          have h0 : e₂ 0 = 0 := rfl
          have h1 : e₂ 1 = 0 := rfl
          have h2 : e₂ 2 = 1 := rfl
          rw [h0, h1, h2, zero_smul, zero_smul, one_smul, zero_add, zero_add]
        dsimp only [det3L]
        rw [he0, he1, he2]
        exact (hValid_V.2.2.2.2.2.1 v).1 t ht hv
      have hu₀_mem : t.1 ∈ tetFinset t := by simp [tetFinset]
      have hInj_L : Function.Injective ((starLin t.1).comp A.linear) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro u hu
        change starLin t.1 (A.linear u) = 0 at hu
        obtain ⟨hη, hy_ball⟩ := hBallStep x₀ r₀ hr₀ u
        set η : ℝ := r₀ / (2 * (‖u‖ + 1))
        have hy_S : x₀ + η • u ∈ S := hBallS hy_ball
        have hFy_star : F₀ (x₀ + η • u) ∈ V.closedStar t.1 :=
          ⟨t, ht, hu₀_mem, hImg ⟨_, hy_S, rfl⟩⟩
        have hFx₀_star : F₀ x₀ ∈ V.closedStar t.1 :=
          ⟨t, ht, hu₀_mem, hImg ⟨_, hx₀_S, rfl⟩⟩
        have hGeomEq : V.starGeom t.1 (F₀ (x₀ + η • u)) = V.starGeom t.1 (F₀ x₀) := by
          rw [hEq hy_S, hEq hx₀_S, hAffAdd A x₀ (η • u), map_smul]
          change starLin t.1 (A x₀ + η • A.linear u) = starLin t.1 (A x₀)
          rw [map_add, map_smul, hu, smul_zero, add_zero]
        have hFeq : F₀ (x₀ + η • u) = F₀ x₀ :=
          (hValid_V.2.2.2.2.2.1 t.1).2 hFy_star hFx₀_star hGeomEq
        have hxeq : x₀ + η • u = x₀ := hInjBall hy_ball hx₀_ball hFeq
        have hsmul0 : η • u = 0 := by
          calc η • u = (x₀ + η • u) - x₀ := (add_sub_cancel_left _ _).symm
            _ = x₀ - x₀ := by rw [hxeq]
            _ = 0 := sub_self x₀
        exact smul_right_injective _ (ne_of_gt hη) (hsmul0.trans (smul_zero η).symm)
      have hInj_B : Function.Injective (B_of A t) := by
        intro u₁ u₂ hBu
        apply hInj_L
        rw [hFact t.1, LinearMap.comp_apply, LinearMap.comp_apply, hBu]
      obtain ⟨hSurj_B, hDetB_ne⟩ := hInjToBijDet (B_of A t) hInj_B
      have hFx₀_simp : F₀ x₀ ∈ simplexCarrier V.n (tetFinset t) := hImg ⟨x₀, hx₀_S, rfl⟩
      have hPos_of_neg_dir : ∀ k : Fin V.n, (∃ u : R3, A.linear u k < 0) → 0 < F₀ x₀ k := by
        intro k ⟨u, hu_neg⟩
        have hnn : 0 ≤ F₀ x₀ k := hFx₀_simp.1 k
        rcases lt_or_eq_of_le hnn with hpos | hzero
        · exact hpos
        · exfalso
          obtain ⟨hη, hy_ball⟩ := hBallStep x₀ r₀ hr₀ u
          set η : ℝ := r₀ / (2 * (‖u‖ + 1))
          have hy_S : x₀ + η • u ∈ S := hBallS hy_ball
          have hFy_nn : 0 ≤ F₀ (x₀ + η • u) k := (hImg ⟨_, hy_S, rfl⟩).1 k
          have hFy_val : F₀ (x₀ + η • u) k = F₀ x₀ k + η * A.linear u k := by
            rw [hEq hy_S, hEq hx₀_S, hAffAdd A x₀ (η • u), map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hFy_val, ← hzero, zero_add] at hFy_nn
          nlinarith
      have hPos_u1 : 0 < F₀ x₀ t.2.1 := by
        obtain ⟨u, hu⟩ := hSurj_B (BraidClosure.mkR3 (-1) 0 0)
        refine hPos_of_neg_dir t.2.1 ⟨u, ?_⟩
        have h0 : (B_of A t u) 0 = -1 := by rw [hu]; rfl
        change (B_of A t u) 0 < 0
        linarith
      have hPos_u2 : 0 < F₀ x₀ t.2.2.1 := by
        obtain ⟨u, hu⟩ := hSurj_B (BraidClosure.mkR3 0 (-1) 0)
        refine hPos_of_neg_dir t.2.2.1 ⟨u, ?_⟩
        have h1 : (B_of A t u) 1 = -1 := by rw [hu]; rfl
        change (B_of A t u) 1 < 0
        linarith
      have hPos_u3 : 0 < F₀ x₀ t.2.2.2 := by
        obtain ⟨u, hu⟩ := hSurj_B (BraidClosure.mkR3 0 0 (-1))
        refine hPos_of_neg_dir t.2.2.2 ⟨u, ?_⟩
        have h2 : (B_of A t u) 2 = -1 := by rw [hu]; rfl
        change (B_of A t u) 2 < 0
        linarith
      have hPos_u0 : 0 < F₀ x₀ t.1 := by
        obtain ⟨u, hu⟩ := hSurj_B (BraidClosure.mkR3 1 1 1)
        refine hPos_of_neg_dir t.1 ⟨u, ?_⟩
        have h0 : A.linear u t.2.1 = 1 := by change (B_of A t u) 0 = 1; rw [hu]; rfl
        have h1 : A.linear u t.2.2.1 = 1 := by change (B_of A t u) 1 = 1; rw [hu]; rfl
        have h2 : A.linear u t.2.2.2 = 1 := by change (B_of A t u) 2 = 1; rw [hu]; rfl
        rw [hU0_lin u, h0, h1, h2]
        norm_num
      have hTetEq : tetFinset t = Finset.univ.filter (fun i : Fin V.n => 0 < F₀ x₀ i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          dsimp only [tetFinset] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · exact hPos_u0
          · exact hPos_u1
          · exact hPos_u2
          · exact hPos_u3
        · intro hpos
          by_contra hni
          have h0 := hFx₀_simp.2.2 i hni
          linarith
      exact ⟨hLinEq, hFact, hDetS_pos, hDetB_ne, hTetEq⟩

    obtain ⟨_, _, _, hDetB₀_ne, hTetEq₀⟩ := hPairProps A₀ t₀ hEq₀ ht₀ hImg₀
    let d₀ : ℝ := det3L (B_of A₀ t₀)
    let σ : ℝ := if 0 < d₀ then 1 else -1
    have hσ_pm : σ = 1 ∨ σ = -1 := by
      dsimp only [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hσ_d₀ : 0 < σ * d₀ := by
      dsimp only [σ]
      split_ifs with hpos
      · linarith
      · have hlt : d₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDetB₀_ne
        linarith
    refine ⟨σ, hσ_pm, ?_⟩
    intro A t hEq ht hImg v hv
    obtain ⟨hLinEq, hFact, hDetS_pos, _, hTetEq⟩ := hPairProps A t hEq ht hImg
    have ht_eq : t = t₀ :=
      List.inj_on_of_nodup_map hValid_V.2.1 ht ht₀ (hTetEq.trans hTetEq₀.symm)
    have hB_eq : B_of A t = B_of A₀ t₀ := by
      subst ht_eq
      ext u i
      dsimp only [B_of, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hLinEq]
    rw [hFact v, hDetComp, hB_eq]
    have hS_pos : 0 < det3L (S_of t v) := hDetS_pos v hv
    calc 0 < det3L (S_of t v) * (σ * d₀) := mul_pos hS_pos hσ_d₀
      _ = σ * (det3L (S_of t v) * det3L (B_of A₀ t₀)) := by dsimp only [d₀]; ring

  
  have hS2_crease : ∀ (z₀ : R3) (ρ : ℝ) (ν : R3) (G : R3 → R3) (A_neg A_pos : R3 →ᵃ[ℝ] R3),
      0 < ρ →
      ν ≠ 0 →
      Set.InjOn G (Metric.ball z₀ ρ) →
      Set.EqOn G A_neg {x : R3 | x ∈ Metric.ball z₀ ρ ∧ inner ℝ ν (x - z₀) ≤ 0} →
      Set.EqOn G A_pos {x : R3 | x ∈ Metric.ball z₀ ρ ∧ 0 ≤ inner ℝ ν (x - z₀)} →
      det3L A_neg.linear ≠ 0 →
      0 < det3L A_neg.linear * det3L A_pos.linear := by
    intro z₀ ρ ν G A_neg A_pos hρ hν hInjG hEqNeg hEqPos hDetNeg
    obtain ⟨L_inv, hLinv_right, hLinv_left⟩ := hCramerInv A_neg.linear hDetNeg
    let M : R3 →ₗ[ℝ] R3 := L_inv.comp A_pos.linear
    have hApos_eq : A_pos.linear = A_neg.linear.comp M := by
      apply LinearMap.ext
      intro u
      dsimp only [M, LinearMap.comp_apply]
      exact (hLinv_right (A_pos.linear u)).symm
    have hz₀_ball : z₀ ∈ Metric.ball z₀ ρ := Metric.mem_ball_self hρ
    have hz₀_in0 : inner ℝ ν (z₀ - z₀) = 0 := by rw [sub_self, inner_zero_right]
    have hAz₀ : A_neg z₀ = A_pos z₀ := by
      have h1 : G z₀ = A_neg z₀ := hEqNeg ⟨hz₀_ball, le_of_eq hz₀_in0⟩
      have h2 : G z₀ = A_pos z₀ := hEqPos ⟨hz₀_ball, le_of_eq hz₀_in0.symm⟩
      exact h1.symm.trans h2
    have hM_ker : ∀ w : R3, inner ℝ ν w = 0 → M w = w := by
      intro w hw
      obtain ⟨hη, hx_ball⟩ := hBallStep z₀ ρ hρ w
      set η : ℝ := ρ / (2 * (‖w‖ + 1))
      have hx_in : inner ℝ ν ((z₀ + η • w) - z₀) = 0 := by
        rw [add_sub_cancel_left, inner_smul_right, hw, mul_zero]
      have h1 : G (z₀ + η • w) = A_neg (z₀ + η • w) :=
        hEqNeg ⟨hx_ball, le_of_eq hx_in⟩
      have h2 : G (z₀ + η • w) = A_pos (z₀ + η • w) :=
        hEqPos ⟨hx_ball, le_of_eq hx_in.symm⟩
      have hAeq : A_neg (z₀ + η • w) = A_pos (z₀ + η • w) := h1.symm.trans h2
      rw [hAffAdd A_neg z₀ (η • w), hAffAdd A_pos z₀ (η • w), hAz₀] at hAeq
      have hsmul : A_neg.linear (η • w) = A_pos.linear (η • w) := add_left_cancel hAeq
      rw [map_smul, map_smul] at hsmul
      have hlin : A_neg.linear w = A_pos.linear w :=
        smul_right_injective _ (ne_of_gt hη) hsmul
      dsimp only [M, LinearMap.comp_apply]
      rw [← hlin, hLinv_left w]
    set s_ν : ℝ := ‖ν‖ ^ 2
    have hs_pos : 0 < s_ν := sq_pos_of_pos (norm_pos_iff.mpr hν)
    have hs_ne : s_ν ≠ 0 := ne_of_gt hs_pos
    have hν_self : inner ℝ ν ν = s_ν := real_inner_self_eq_norm_sq ν
    have hInner_pos : 0 < inner ℝ ν (M ν) := by
      by_contra hle
      push Not at hle
      let B_den : ℝ := 2 * (‖ν‖ + ‖M ν‖ + 1)
      have hB_pos : 0 < B_den := by
        dsimp only [B_den]; linarith [norm_nonneg ν, norm_nonneg (M ν)]
      let η : ℝ := ρ / B_den
      have hη_pos : 0 < η := div_pos hρ hB_pos
      let x_pos : R3 := z₀ + η • ν
      let x_neg : R3 := z₀ + η • M ν
      have hx_pos_ball : x_pos ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, show x_pos - z₀ = η • ν from add_sub_cancel_left _ _,
            norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hB_pos]
        dsimp only [B_den]
        nlinarith [norm_nonneg ν, norm_nonneg (M ν)]
      have hx_neg_ball : x_neg ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm, show x_neg - z₀ = η • M ν from add_sub_cancel_left _ _,
            norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hB_pos]
        dsimp only [B_den]
        nlinarith [norm_nonneg ν, norm_nonneg (M ν)]
      have hx_pos_side : 0 ≤ inner ℝ ν (x_pos - z₀) := by
        rw [show x_pos - z₀ = η • ν from add_sub_cancel_left _ _, inner_smul_right, hν_self]
        exact mul_nonneg (le_of_lt hη_pos) (le_of_lt hs_pos)
      have hx_neg_side : inner ℝ ν (x_neg - z₀) ≤ 0 := by
        rw [show x_neg - z₀ = η • M ν from add_sub_cancel_left _ _, inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hη_pos) hle
      have hG_eq : G x_neg = G x_pos := by
        rw [hEqNeg ⟨hx_neg_ball, hx_neg_side⟩, hEqPos ⟨hx_pos_ball, hx_pos_side⟩]
        dsimp only [x_neg, x_pos]
        rw [hAffAdd A_neg z₀ (η • M ν), hAffAdd A_pos z₀ (η • ν), hAz₀, map_smul, map_smul]
        congr 2
        dsimp only [M, LinearMap.comp_apply]
        exact hLinv_right (A_pos.linear ν)
      have hx_eq : x_neg = x_pos := hInjG hx_neg_ball hx_pos_ball hG_eq
      have hsmul_eq : η • M ν = η • ν := add_left_cancel hx_eq
      have hMν_eq : M ν = ν := smul_right_injective _ (ne_of_gt hη_pos) hsmul_eq
      rw [hMν_eq, hν_self] at hle
      linarith
    have hM_formula : ∀ u : R3, M u = u + (inner ℝ ν u / s_ν) • (M ν - ν) := by
      intro u
      let c : ℝ := inner ℝ ν u / s_ν
      have hw_ker : inner ℝ ν (u - c • ν) = 0 := by
        rw [inner_sub_right, inner_smul_right, hν_self]
        dsimp only [c]
        rw [div_mul_cancel₀ _ hs_ne, sub_self]
      have hMw : M (u - c • ν) = u - c • ν := hM_ker (u - c • ν) hw_ker
      rw [map_sub, map_smul] at hMw
      calc M u = (M u - c • M ν) + c • M ν := by abel
        _ = (u - c • ν) + c • M ν := by rw [hMw]
        _ = u + c • (M ν - ν) := by module
    have hDetM_eq : s_ν * det3L M = inner ℝ ν (M ν) := by
      dsimp only [det3L]
      rw [hM_formula e₀, hM_formula e₁, hM_formula e₂]
      have hnsq : s_ν = (ν 0) ^ 2 + (ν 1) ^ 2 + (ν 2) ^ 2 := by
        dsimp only [s_ν]
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs, add_assoc]
      have hin : ∀ u : R3, inner ℝ ν u = u 0 * ν 0 + u 1 * ν 1 + u 2 * ν 2 := by
        intro u
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change u 0 * ν 0 + u 1 * ν 1 + u 2 * ν 2 = u 0 * ν 0 + u 1 * ν 1 + u 2 * ν 2
        rfl
      rw [hin e₀, hin e₁, hin e₂, hin (M ν)]
      dsimp only [det3Vec, e₀, e₁, e₂, BraidClosure.mkR3]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      change s_ν * (((if (0 : ℕ) = 0 then (1 : ℝ) else 0) + ((if (0 : ℕ) = 0 then 1 else 0) * ν 0 + (if (1 : ℕ) = 0 then 1 else 0) * ν 1 + (if (2 : ℕ) = 0 then 1 else 0) * ν 2) / s_ν * ((M ν) 0 - ν 0)) *
        (((if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 1 else 0) + ((if (0 : ℕ) = 0 then 0 else 1) * ν 0 + (if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 1 else 0) * ν 1 + (if (2 : ℕ) = 0 then 0 else if (2 : ℕ) = 1 then 1 else 0) * ν 2) / s_ν * ((M ν) 1 - ν 1)) *
         ((if (2 : ℕ) = 0 then 0 else if (2 : ℕ) = 1 then 0 else 1) + ((if (0 : ℕ) = 0 then 0 else 0) * ν 0 + (if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 0 else 1) * ν 1 + (if (2 : ℕ) = 0 then 0 else if (2 : ℕ) = 1 then 0 else 1) * ν 2) / s_ν * ((M ν) 2 - ν 2)) -
         ((if (2 : ℕ) = 0 then 0 else if (2 : ℕ) = 1 then 1 else 0) + ((if (0 : ℕ) = 0 then 0 else 1) * ν 0 + (if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 1 else 0) * ν 1 + (if (2 : ℕ) = 0 then 0 else if (2 : ℕ) = 1 then 1 else 0) * ν 2) / s_ν * ((M ν) 2 - ν 2)) *
         ((if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 0 else 1) + ((if (0 : ℕ) = 0 then 0 else 0) * ν 0 + (if (1 : ℕ) = 0 then 0 else if (1 : ℕ) = 1 then 0 else 1) * ν 1 + (if (2 : ℕ) = 0 then 0 else if (2 : ℕ) = 1 then 0 else 1) * ν 2) / s_ν * ((M ν) 1 - ν 1))) -
        _ + _) = _
      norm_num
      field_simp [hs_ne]
      rw [hnsq]
      ring
    have hDetM_pos : 0 < det3L M := by
      have hmul : 0 < s_ν * det3L M := by rwa [hDetM_eq]
      nlinarith
    rw [hApos_eq, hDetComp]
    calc 0 < (det3L A_neg.linear) ^ 2 * det3L M :=
          mul_pos (sq_pos_of_ne_zero hDetNeg) hDetM_pos
      _ = det3L A_neg.linear * (det3L A_neg.linear * det3L M) := by ring

  
  have hAvoidPlanes : ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      ∀ U : Set R3, IsOpen U → U.Nonempty →
      ∃ x ∈ U, ∀ p ∈ L, inner ℝ p.1 x ≠ p.2 := by
    have hOpenAvoid : ∀ L : List (R3 × ℝ), IsOpen {x : R3 | ∀ q ∈ L, inner ℝ q.1 x ≠ q.2} := by
      intro L
      induction L with
      | nil =>
        have hEq : {x : R3 | ∀ q ∈ ([] : List (R3 × ℝ)), inner ℝ q.1 x ≠ q.2} = Set.univ := by
          ext x; simp
        rw [hEq]
        exact isOpen_univ
      | cons q qs ih =>
        have hEq : {x : R3 | ∀ r ∈ q :: qs, inner ℝ r.1 x ≠ r.2} =
            {x : R3 | inner ℝ q.1 x ≠ q.2} ∩ {x : R3 | ∀ r ∈ qs, inner ℝ r.1 x ≠ r.2} := by
          ext x; simp [List.mem_cons, forall_eq_or_imp]
        rw [hEq]
        exact (isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const).inter ih
    intro L
    induction L with
    | nil =>
      intro _ U _ ⟨x, hx⟩
      exact ⟨x, hx, by simp⟩
    | cons p ps ih =>
      intro hL U hOpenU hNeU
      obtain ⟨x', hx'U, hx'ps⟩ :=
        ih (fun q hq => hL q (List.mem_cons_of_mem p hq)) U hOpenU hNeU
      by_cases hp : inner ℝ p.1 x' = p.2
      · let U' : Set R3 := U ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x ≠ q.2}
        have hOpenU' : IsOpen U' := hOpenU.inter (hOpenAvoid ps)
        have hx'U' : x' ∈ U' := ⟨hx'U, hx'ps⟩
        obtain ⟨ε, hε, hBallU'⟩ := Metric.isOpen_iff.mp hOpenU' x' hx'U'
        have hp1_ne : p.1 ≠ 0 := hL p List.mem_cons_self
        have hp1_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1_ne
        let t_step : ℝ := ε / (2 * ‖p.1‖)
        have ht_pos : 0 < t_step := div_pos hε (by linarith)
        let x'' : R3 := x' + t_step • p.1
        have hx''_ball : x'' ∈ Metric.ball x' ε := by
          rw [Metric.mem_ball, dist_eq_norm, show x'' - x' = t_step • p.1 from add_sub_cancel_left _ _,
              norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp only [t_step]
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hp1_pos)]
          linarith
        obtain ⟨hx''U, hx''ps⟩ := hBallU' hx''_ball
        have hx''p : inner ℝ p.1 x'' ≠ p.2 := by
          dsimp only [x'']
          rw [inner_add_right, hp, inner_smul_right, real_inner_self_eq_norm_sq]
          have hpos_prod : 0 < t_step * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hp1_pos)
          linarith
        refine ⟨x'', hx''U, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · exact hx''p
        · exact hx''ps q hq_ps
      · refine ⟨x', hx'U, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · exact hp
        · exact hx'ps q hq_ps

  have hNormBasis : ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 := by
    have h0 : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [e₀, BraidClosure.mkR3]
    have h1 : ‖e₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
    have h2 : ‖e₂‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [e₂, BraidClosure.mkR3]
    exact ⟨by nlinarith [norm_nonneg e₀], by nlinarith [norm_nonneg e₁], by nlinarith [norm_nonneg e₂]⟩

  have hCellIntInOpen : ∀ C ∈ cells_F₀, interior (polyCellSet C) ⊆ openCube3 1 := by
    intro C hC x hx i
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hSubCube : polyCellSet C ⊆ closedCube3 1 := by
      intro y hy; rw [hPart_F₀.2.2]; exact ⟨C, hC, hy⟩
    let u_i : R3 := if i.val = 0 then e₀ else if i.val = 1 then e₁ else e₂
    have hu_norm : ‖u_i‖ = 1 := by
      fin_cases i <;> [exact hNormBasis.1; exact hNormBasis.2.1; exact hNormBasis.2.2]
    have hu_coord : u_i i = 1 := by
      fin_cases i <;> rfl
    have hpos_in : x + (ε / 2) • u_i ∈ closedCube3 1 := by
      apply hSubCube (interior_subset (hBall ?_))
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm,
          Real.norm_of_nonneg (by linarith), mul_one]
      linarith
    have hneg_in : x - (ε / 2) • u_i ∈ closedCube3 1 := by
      apply hSubCube (interior_subset (hBall ?_))
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm,
          Real.norm_of_nonneg (by linarith), mul_one]
      linarith
    have hp_le : |(x + (ε / 2) • u_i) i| ≤ 1 := hpos_in i
    have hm_le : |(x - (ε / 2) • u_i) i| ≤ 1 := hneg_in i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hu_coord, smul_eq_mul, mul_one] at hp_le hm_le
    rw [abs_le] at hp_le hm_le
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

  have hCellDisjEq : ∀ {C₁ C₂ : PolyCell3}, C₁ ∈ cells_F₀ → C₂ ∈ cells_F₀ →
      ∀ y : R3, y ∈ interior (polyCellSet C₁) → y ∈ interior (polyCellSet C₂) → C₁ = C₂ := by
    intro C₁ C₂ hC₁ hC₂ y hy₁ hy₂
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC₂
    by_cases hij : (⟨i, hi⟩ : Fin cells_F₀.length) = ⟨j, hj⟩
    · have hval : i = j := Fin.mk.inj hij
      subst hval
      rfl
    · exfalso
      exact Set.disjoint_left.mp (hPart_F₀.2.1 ⟨i, hi⟩ ⟨j, hj⟩ hij) hy₁ hy₂

  have hS3_constancy : ∀ (P : PolyCell3 → Prop),
      (∀ C_neg ∈ cells_F₀, ∀ C_pos ∈ cells_F₀, ∀ z ∈ openCube3 1, ∀ ρ : ℝ,
        0 < ρ → ρ < r_loc / 2 → Metric.ball z ρ ⊆ openCube3 1 →
        ∀ ν : R3, ν ≠ 0 →
        {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) ≤ 0} ⊆ polyCellSet C_neg →
        {x : R3 | x ∈ Metric.ball z ρ ∧ 0 ≤ inner ℝ ν (x - z)} ⊆ polyCellSet C_pos →
        (P C_neg ↔ P C_pos)) →
      ∀ H₀ ∈ cells_F₀, P H₀ → ∀ H ∈ cells_F₀, P H := by
    intro P hCrease H₀ hH₀ hPH₀ H hH
    let planes_nz : List (R3 × ℝ) :=
      cells_F₀.flatten.filter (fun p => decide (p.1 ≠ 0))
    have hplanes_nz_ne : ∀ p ∈ planes_nz, p.1 ≠ 0 := by
      intro p hp
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hp).2
    have hmem_planes_nz : ∀ C ∈ cells_F₀, ∀ q ∈ C, q.1 ≠ 0 → q ∈ planes_nz := by
      intro C hC q hq hq_ne
      exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨C, hC, hq⟩, decide_eq_true_eq.mpr hq_ne⟩

    obtain ⟨p₀, hp₀_int, hp₀_avoid⟩ :=
      hAvoidPlanes planes_nz hplanes_nz_ne (interior (polyCellSet H₀))
        isOpen_interior (hPart_F₀.1 H₀ hH₀)

    let α_p : R3 × ℝ → ℝ := fun q => inner ℝ q.1 p₀ - q.2
    have hα_ne : ∀ q ∈ planes_nz, α_p q ≠ 0 :=
      fun q hq => sub_ne_zero.mpr (hp₀_avoid q hq)
    let m_vec : (R3 × ℝ) → (R3 × ℝ) → R3 :=
      fun p q => (α_p q) • p.1 - (α_p p) • q.1
    let pairPlanes : List (R3 × ℝ) :=
      (planes_nz.flatMap (fun p =>
        planes_nz.map (fun q => (m_vec p q, inner ℝ (m_vec p q) p₀)))).filter
        (fun r => decide (r.1 ≠ 0))
    have hAllAvoid_ne : ∀ r ∈ planes_nz ++ pairPlanes, r.1 ≠ 0 := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hplanes_nz_ne r h1
      · simpa only [decide_eq_true_eq] using (List.mem_filter.mp h2).2

    obtain ⟨p₁, hp₁_int, hp₁_avoid⟩ :=
      hAvoidPlanes (planes_nz ++ pairPlanes) hAllAvoid_ne (interior (polyCellSet H))
        isOpen_interior (hPart_F₀.1 H hH)
    have hp₁_pair : ∀ p ∈ planes_nz, ∀ q ∈ planes_nz,
        m_vec p q ≠ 0 → inner ℝ (m_vec p q) (p₁ - p₀) ≠ 0 := by
      intro p hp q hq hm_ne
      have hmem_pair : (m_vec p q, inner ℝ (m_vec p q) p₀) ∈ pairPlanes := by
        refine List.mem_filter.mpr ⟨?_, decide_eq_true_eq.mpr hm_ne⟩
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
      have hne := hp₁_avoid _ (List.mem_append_right _ hmem_pair)
      dsimp only at hne
      rw [inner_sub_right]
      exact sub_ne_zero.mpr hne

    let γ : ℝ → R3 := fun t => p₀ + t • (p₁ - p₀)
    have hCont_γ : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hp₀_open : p₀ ∈ openCube3 1 := hCellIntInOpen H₀ hH₀ hp₀_int
    have hp₁_open : p₁ ∈ openCube3 1 := hCellIntInOpen H hH hp₁_int
    have hγ_open : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ openCube3 1 := by
      intro t ⟨ht0, ht1⟩ i
      have hconv : γ t = (1 - t) • p₀ + t • p₁ := by dsimp only [γ]; module
      rw [hconv]
      change |(1 - t) * p₀ i + t * p₁ i| < 1
      have h0i : |p₀ i| < 1 := hp₀_open i
      have h1i : |p₁ i| < 1 := hp₁_open i
      have h1mt : 0 ≤ 1 - t := by linarith
      calc |(1 - t) * p₀ i + t * p₁ i|
          ≤ |(1 - t) * p₀ i| + |t * p₁ i| := abs_add_le _ _
        _ = (1 - t) * |p₀ i| + t * |p₁ i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mt, abs_of_nonneg ht0]
        _ < (1 - t) * 1 + t * 1 := by
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · linarith
            · have hle0 : (1 - t) * |p₀ i| ≤ (1 - t) * 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt h0i) h1mt
              have hlt1 : t * |p₁ i| < t * 1 :=
                mul_lt_mul_of_pos_left h1i ht_pos
              linarith
        _ = 1 := by ring

    let O_of : (PolyCell3 → Prop) → Set ℝ := fun Q =>
      {t : ℝ | ∃ δ > 0, ∀ s : ℝ, |s - t| < δ → s ≠ t →
        ∃ C ∈ cells_F₀, γ s ∈ interior (polyCellSet C) ∧ Q C}

    have hOpen_O : ∀ Q : PolyCell3 → Prop, IsOpen (O_of Q) := by
      intro Q
      rw [Metric.isOpen_iff]
      rintro t ⟨δ, hδ, ht⟩
      refine ⟨δ, hδ, ?_⟩
      intro t' ht'
      rw [Metric.mem_ball, Real.dist_eq] at ht'
      by_cases heq : t' = t
      · subst heq
        exact ⟨δ, hδ, ht⟩
      · have hdist_pos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr heq)
        let δ' : ℝ := min (δ - |t' - t|) (|t' - t|)
        have hδ'_pos : 0 < δ' := lt_min (by linarith) hdist_pos
        refine ⟨δ', hδ'_pos, ?_⟩
        intro s hs _
        have hs1 : |s - t'| < δ - |t' - t| := lt_of_lt_of_le hs (min_le_left _ _)
        have hs2 : |s - t'| < |t' - t| := lt_of_lt_of_le hs (min_le_right _ _)
        have hst_lt : |s - t| < δ := by
          calc |s - t| = |(s - t') + (t' - t)| := by ring_nf
            _ ≤ |s - t'| + |t' - t| := abs_add_le _ _
            _ < δ := by linarith
        have hs_ne_t : s ≠ t := by
          intro hst
          subst hst
          rw [abs_sub_comm] at hs2
          linarith
        exact ht s hst_lt hs_ne_t

    have hDisj_O : Disjoint (O_of P) (O_of (fun C => ¬ P C)) := by
      rw [Set.disjoint_left]
      rintro t ⟨δ₁, hδ₁, h1⟩ ⟨δ₂, hδ₂, h2⟩
      let δ_m : ℝ := min δ₁ δ₂ / 2
      have hδm_pos : 0 < δ_m := div_pos (lt_min hδ₁ hδ₂) two_pos
      let s : ℝ := t + δ_m
      have hs_ne : s ≠ t := by dsimp only [s]; linarith
      have hs_dist : |s - t| = δ_m := by
        dsimp only [s]
        rw [add_sub_cancel_left, abs_of_pos hδm_pos]
      have hs_lt1 : |s - t| < δ₁ := by
        rw [hs_dist]; dsimp only [δ_m]; linarith [min_le_left δ₁ δ₂]
      have hs_lt2 : |s - t| < δ₂ := by
        rw [hs_dist]; dsimp only [δ_m]; linarith [min_le_right δ₁ δ₂]
      obtain ⟨C₁, hC₁, hs₁, hPC₁⟩ := h1 s hs_lt1 hs_ne
      obtain ⟨C₂, hC₂, hs₂, hnPC₂⟩ := h2 s hs_lt2 hs_ne
      have hC_eq : C₁ = C₂ := hCellDisjEq hC₁ hC₂ (γ s) hs₁ hs₂
      rw [hC_eq] at hPC₁
      exact hnPC₂ hPC₁

    have h0_mem_O : (0 : ℝ) ∈ O_of P := by
      have hOpen0 : IsOpen (γ ⁻¹' interior (polyCellSet H₀)) :=
        isOpen_interior.preimage hCont_γ
      have h0_in : (0 : ℝ) ∈ γ ⁻¹' interior (polyCellSet H₀) := by
        change γ 0 ∈ interior (polyCellSet H₀)
        simpa [γ] using hp₀_int
      obtain ⟨δ₀, hδ₀, hBall0⟩ := Metric.isOpen_iff.mp hOpen0 0 h0_in
      refine ⟨δ₀, hδ₀, ?_⟩
      intro s hs _
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hs
      exact ⟨H₀, hH₀, hBall0 hs_ball, hPH₀⟩

    have hCover_O : Set.Icc (0 : ℝ) 1 ⊆ O_of P ∪ O_of (fun C => ¬ P C) := by
      intro t ht
      let z : R3 := γ t
      have hz_open : z ∈ openCube3 1 := hγ_open t ht
      have hz_closed : z ∈ closedCube3 1 := fun i => le_of_lt (hz_open i)
      let d_cube : ℝ := min (1 - |z 0|) (min (1 - |z 1|) (1 - |z 2|))
      have hd_cube_pos : 0 < d_cube :=
        lt_min (by linarith [hz_open 0])
          (lt_min (by linarith [hz_open 1]) (by linarith [hz_open 2]))
      let planes_away : List (R3 × ℝ) :=
        planes_nz.filter (fun q => decide (inner ℝ q.1 z ≠ q.2))
      let ρ_init : ℝ := min d_cube (r_loc / 3)
      have hρ_init_pos : 0 < ρ_init := lt_min hd_cube_pos (by linarith)
      let ρ : ℝ := planes_away.foldr
        (fun q acc => min (|inner ℝ q.1 z - q.2| / ‖q.1‖) acc) ρ_init
      have hρ_props : 0 < ρ ∧ ρ ≤ ρ_init ∧
          ∀ q ∈ planes_away, ρ ≤ |inner ℝ q.1 z - q.2| / ‖q.1‖ := by
        have hFold : ∀ L : List (R3 × ℝ),
            (∀ q ∈ L, q ∈ planes_away) →
            0 < L.foldr (fun q acc => min (|inner ℝ q.1 z - q.2| / ‖q.1‖) acc) ρ_init ∧
            L.foldr (fun q acc => min (|inner ℝ q.1 z - q.2| / ‖q.1‖) acc) ρ_init ≤ ρ_init ∧
            ∀ q ∈ L, L.foldr (fun q acc => min (|inner ℝ q.1 z - q.2| / ‖q.1‖) acc) ρ_init ≤
              |inner ℝ q.1 z - q.2| / ‖q.1‖ := by
          intro L
          induction L with
          | nil =>
            intro _
            exact ⟨hρ_init_pos, le_rfl, by simp⟩
          | cons q qs ih =>
            intro hSub
            have hq_mem : q ∈ planes_away := hSub q List.mem_cons_self
            have hq_nz : q.1 ≠ 0 := hplanes_nz_ne q (List.mem_filter.mp hq_mem).1
            have hq_away : inner ℝ q.1 z ≠ q.2 := by
              simpa only [decide_eq_true_eq] using (List.mem_filter.mp hq_mem).2
            have hgap_pos : 0 < |inner ℝ q.1 z - q.2| / ‖q.1‖ :=
              div_pos (abs_pos.mpr (sub_ne_zero.mpr hq_away)) (norm_pos_iff.mpr hq_nz)
            obtain ⟨ih1, ih2, ih3⟩ := ih (fun r hr => hSub r (List.mem_cons_of_mem q hr))
            refine ⟨lt_min hgap_pos ih1, le_trans (min_le_right _ _) ih2, ?_⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr_qs
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih3 r hr_qs)
        exact hFold planes_away (fun _ h => h)
      obtain ⟨hρ_pos, hρ_le_init, hρ_away_le⟩ := hρ_props
      have hρ_lt_half : ρ < r_loc / 2 := by
        have h1 : ρ ≤ r_loc / 3 := le_trans hρ_le_init (min_le_right _ _)
        linarith
      have hBall_in_open : Metric.ball z ρ ⊆ openCube3 1 := by
        intro x hx i
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hcoord : |x i - z i| ≤ ‖x - z‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) i
        have hρ_dc : ρ ≤ d_cube := le_trans hρ_le_init (min_le_left _ _)
        have hdc_i : d_cube ≤ 1 - |z i| := by
          fin_cases i
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        have htri : |x i| ≤ |z i| + |x i - z i| := by
          calc |x i| = |z i + (x i - z i)| := by ring_nf
            _ ≤ |z i| + |x i - z i| := abs_add_le _ _
        linarith
      have hAwaySign : ∀ q ∈ planes_away, ∀ w₀ ∈ Metric.ball z ρ, ∀ x ∈ Metric.ball z ρ,
          inner ℝ q.1 w₀ ≤ q.2 → inner ℝ q.1 x ≤ q.2 := by
        intro q hq w₀ hw₀ x hx hw₀_le
        have hq_nz : q.1 ≠ 0 := hplanes_nz_ne q (List.mem_filter.mp hq).1
        have hq_norm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_nz
        have hq_away : inner ℝ q.1 z ≠ q.2 := by
          simpa only [decide_eq_true_eq] using (List.mem_filter.mp hq).2
        have hgap : ‖q.1‖ * ρ ≤ |inner ℝ q.1 z - q.2| := by
          have hdiv := hρ_away_le q hq
          have := (le_div_iff₀ hq_norm_pos).mp hdiv
          linarith
        have hCS : ∀ y ∈ Metric.ball z ρ, |inner ℝ q.1 y - inner ℝ q.1 z| < ‖q.1‖ * ρ := by
          intro y hy
          rw [Metric.mem_ball, dist_eq_norm] at hy
          rw [← inner_sub_right]
          exact lt_of_le_of_lt (abs_real_inner_le_norm q.1 (y - z))
            (mul_lt_mul_of_pos_left hy hq_norm_pos)
        have hCS_w := hCS w₀ hw₀
        have hCS_x := hCS x hx
        rcases lt_or_gt_of_ne hq_away with hz_lt | hz_gt
        · rw [abs_of_neg (sub_neg.mpr hz_lt)] at hgap
          have hx_diff : inner ℝ q.1 x - inner ℝ q.1 z < ‖q.1‖ * ρ := (abs_lt.mp hCS_x).2
          linarith
        · exfalso
          rw [abs_of_pos (sub_pos.mpr hz_gt)] at hgap
          have hw_diff : -(‖q.1‖ * ρ) < inner ℝ q.1 w₀ - inner ℝ q.1 z := (abs_lt.mp hCS_w).1
          linarith

      by_cases hHit : ∃ p_star ∈ planes_nz, inner ℝ p_star.1 z = p_star.2
      · 
        obtain ⟨p_star, hp_star, hp_star_hit⟩ := hHit
        have hp_star_ne : p_star.1 ≠ 0 := hplanes_nz_ne p_star hp_star
        have hα_pstar : α_p p_star ≠ 0 := hα_ne p_star hp_star
        have hγ_line : ∀ (q : R3 × ℝ) (s : ℝ),
            inner ℝ q.1 (γ s) - q.2 = α_p q + s * inner ℝ q.1 (p₁ - p₀) := by
          intro q s
          dsimp only [γ, α_p]
          rw [inner_add_right, inner_smul_right]
          ring
        have hp_star_eq0 : α_p p_star + t * inner ℝ p_star.1 (p₁ - p₀) = 0 := by
          have := hγ_line p_star t
          change inner ℝ p_star.1 z - p_star.2 = _ at this
          rw [hp_star_hit, sub_self] at this
          exact this.symm
        have ht_ne0 : t ≠ 0 := by
          intro ht0
          rw [ht0, zero_mul, add_zero] at hp_star_eq0
          exact hα_pstar hp_star_eq0
        have hdir_ne0 : inner ℝ p_star.1 (p₁ - p₀) ≠ 0 := by
          intro hd0
          rw [hd0, mul_zero, add_zero] at hp_star_eq0
          exact hα_pstar hp_star_eq0
        let ν : R3 := if 0 < inner ℝ p_star.1 (p₁ - p₀) then p_star.1 else -p_star.1
        let sgn_star : ℝ := if 0 < inner ℝ p_star.1 (p₁ - p₀) then 1 else -1
        have hν_ne : ν ≠ 0 := by
          dsimp only [ν]
          split_ifs
          · exact hp_star_ne
          · exact neg_ne_zero.mpr hp_star_ne
        let κ : ℝ := inner ℝ ν (p₁ - p₀)
        have hκ_pos : 0 < κ := by
          dsimp only [κ, ν]
          split_ifs with hpos
          · exact hpos
          · rw [inner_neg_left]
            have hlt : inner ℝ p_star.1 (p₁ - p₀) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdir_ne0
            linarith
        have hp_star_sgn : p_star.1 = sgn_star • ν := by
          dsimp only [sgn_star, ν]
          split_ifs <;> simp
        have hCoincide : ∀ q ∈ planes_nz, inner ℝ q.1 z = q.2 →
            ∃ c_q : ℝ, ∀ y : R3, inner ℝ q.1 y - q.2 = c_q * inner ℝ ν (y - z) := by
          intro q hq hq_hit
          have hq_eq0 : α_p q + t * inner ℝ q.1 (p₁ - p₀) = 0 := by
            have := hγ_line q t
            change inner ℝ q.1 z - q.2 = _ at this
            rw [hq_hit, sub_self] at this
            exact this.symm
          have hm_dot0 : inner ℝ (m_vec p_star q) (p₁ - p₀) = 0 := by
            have ht1 : t * inner ℝ p_star.1 (p₁ - p₀) = - α_p p_star := by linarith [hp_star_eq0]
            have ht2 : t * inner ℝ q.1 (p₁ - p₀) = - α_p q := by linarith [hq_eq0]
            have htm : t * inner ℝ (m_vec p_star q) (p₁ - p₀) = 0 := by
              calc t * inner ℝ (m_vec p_star q) (p₁ - p₀)
                  = α_p q * (t * inner ℝ p_star.1 (p₁ - p₀)) -
                    α_p p_star * (t * inner ℝ q.1 (p₁ - p₀)) := by
                      dsimp only [m_vec]
                      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
                      ring
                _ = α_p q * (- α_p p_star) - α_p p_star * (- α_p q) := by rw [ht1, ht2]
                _ = 0 := by ring
            exact (mul_eq_zero.mp htm).resolve_left ht_ne0
          have hm_zero : m_vec p_star q = 0 := by
            by_contra hm_ne
            exact hp₁_pair p_star hp_star q hq hm_ne hm_dot0
          have hcol : (α_p p_star) • q.1 = (α_p q) • p_star.1 := by
            dsimp only [m_vec] at hm_zero
            exact (sub_eq_zero.mp hm_zero).symm
          let c_q : ℝ := (α_p q / α_p p_star) * sgn_star
          have hq1_eq : q.1 = c_q • ν := by
            apply smul_right_injective R3 hα_pstar
            dsimp only
            rw [hcol, hp_star_sgn]
            dsimp only [c_q]
            rw [smul_smul, smul_smul, ← mul_assoc, mul_div_cancel₀ _ hα_pstar]
          refine ⟨c_q, fun y => ?_⟩
          rw [← hq_hit, ← inner_sub_right, hq1_eq, real_inner_smul_left]
        let δ : ℝ := ρ / (2 * (‖p₁ - p₀‖ + 1))
        have hden_δ : 0 < 2 * (‖p₁ - p₀‖ + 1) := by linarith [norm_nonneg (p₁ - p₀)]
        have hδ_pos : 0 < δ := div_pos hρ_pos hden_δ
        have hγ_ball : ∀ s : ℝ, |s - t| ≤ δ → γ s ∈ Metric.ball z ρ := by
          intro s hs
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff_γ : γ s - z = (s - t) • (p₁ - p₀) := by dsimp only [γ, z]; module
          rw [hdiff_γ, norm_smul, Real.norm_eq_abs]
          have hle1 : |s - t| * ‖p₁ - p₀‖ ≤ δ * ‖p₁ - p₀‖ :=
            mul_le_mul_of_nonneg_right hs (norm_nonneg _)
          have hlt2 : δ * ‖p₁ - p₀‖ < ρ := by
            dsimp only [δ]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden_δ]
            nlinarith [norm_nonneg (p₁ - p₀)]
          linarith
        let z_neg : R3 := γ (t - δ)
        let z_pos : R3 := γ (t + δ)
        have hz_neg_ball : z_neg ∈ Metric.ball z ρ :=
          hγ_ball (t - δ) (by rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ_pos])
        have hz_pos_ball : z_pos ∈ Metric.ball z ρ :=
          hγ_ball (t + δ) (by rw [add_sub_cancel_left, abs_of_pos hδ_pos])
        have hz_neg_cube : z_neg ∈ closedCube3 1 := fun i => le_of_lt (hBall_in_open hz_neg_ball i)
        have hz_pos_cube : z_pos ∈ closedCube3 1 := fun i => le_of_lt (hBall_in_open hz_pos_ball i)
        rw [hPart_F₀.2.2] at hz_neg_cube hz_pos_cube
        obtain ⟨C_neg, hC_neg, hz_neg_mem⟩ := hz_neg_cube
        obtain ⟨C_pos, hC_pos, hz_pos_mem⟩ := hz_pos_cube
        have hSub_neg : {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) ≤ 0} ⊆
            polyCellSet C_neg := by
          rintro x ⟨hx_ball, hx_le⟩ q hq
          by_cases hq0 : q.1 = 0
          · have h0_le : inner ℝ q.1 z_neg ≤ q.2 := hz_neg_mem q hq
            rw [hq0, inner_zero_left] at h0_le ⊢
            exact h0_le
          · have hq_nz : q ∈ planes_nz := hmem_planes_nz C_neg hC_neg q hq hq0
            by_cases hqz : inner ℝ q.1 z = q.2
            · obtain ⟨c_q, hc_q⟩ := hCoincide q hq_nz hqz
              have hzn_le : inner ℝ q.1 z_neg - q.2 ≤ 0 := sub_nonpos.mpr (hz_neg_mem q hq)
              have hzn_diff : z_neg - z = (-δ) • (p₁ - p₀) := by dsimp only [z_neg, γ, z]; module
              rw [hc_q z_neg, hzn_diff, inner_smul_right] at hzn_le
              change c_q * (-δ * κ) ≤ 0 at hzn_le
              have hc_nn : 0 ≤ c_q := by
                have hδκ : 0 < δ * κ := mul_pos hδ_pos hκ_pos
                nlinarith
              have hx_le' : c_q * inner ℝ ν (x - z) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hc_nn hx_le
              linarith [hc_q x]
            · have hq_away : q ∈ planes_away :=
                List.mem_filter.mpr ⟨hq_nz, decide_eq_true_eq.mpr hqz⟩
              exact hAwaySign q hq_away z_neg hz_neg_ball x hx_ball (hz_neg_mem q hq)
        have hSub_pos : {x : R3 | x ∈ Metric.ball z ρ ∧ 0 ≤ inner ℝ ν (x - z)} ⊆
            polyCellSet C_pos := by
          rintro x ⟨hx_ball, hx_ge⟩ q hq
          by_cases hq0 : q.1 = 0
          · have h0_le : inner ℝ q.1 z_pos ≤ q.2 := hz_pos_mem q hq
            rw [hq0, inner_zero_left] at h0_le ⊢
            exact h0_le
          · have hq_nz : q ∈ planes_nz := hmem_planes_nz C_pos hC_pos q hq hq0
            by_cases hqz : inner ℝ q.1 z = q.2
            · obtain ⟨c_q, hc_q⟩ := hCoincide q hq_nz hqz
              have hzp_le : inner ℝ q.1 z_pos - q.2 ≤ 0 := sub_nonpos.mpr (hz_pos_mem q hq)
              have hzp_diff : z_pos - z = δ • (p₁ - p₀) := by dsimp only [z_pos, γ, z]; module
              rw [hc_q z_pos, hzp_diff, inner_smul_right] at hzp_le
              change c_q * (δ * κ) ≤ 0 at hzp_le
              have hc_np : c_q ≤ 0 := by
                have hδκ : 0 < δ * κ := mul_pos hδ_pos hκ_pos
                nlinarith
              have hx_le' : c_q * inner ℝ ν (x - z) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hc_np hx_ge
              linarith [hc_q x]
            · have hq_away : q ∈ planes_away :=
                List.mem_filter.mpr ⟨hq_nz, decide_eq_true_eq.mpr hqz⟩
              exact hAwaySign q hq_away z_pos hz_pos_ball x hx_ball (hz_pos_mem q hq)
        have hPIff : P C_neg ↔ P C_pos :=
          hCrease C_neg hC_neg C_pos hC_pos z hz_open ρ hρ_pos hρ_lt_half hBall_in_open
            ν hν_ne hSub_neg hSub_pos
        have hCont_lin : Continuous (fun x : R3 => inner ℝ ν (x - z)) :=
          continuous_const.inner (continuous_id.sub continuous_const)
        have hOpenHalf_neg : IsOpen {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) < 0} :=
          Metric.isOpen_ball.inter (isOpen_lt hCont_lin continuous_const)
        have hOpenHalf_pos : IsOpen {x : R3 | x ∈ Metric.ball z ρ ∧ 0 < inner ℝ ν (x - z)} :=
          Metric.isOpen_ball.inter (isOpen_lt continuous_const hCont_lin)
        have hInt_neg : {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) < 0} ⊆
            interior (polyCellSet C_neg) :=
          interior_maximal
            (fun x hx => hSub_neg ⟨hx.1, le_of_lt hx.2⟩) hOpenHalf_neg
        have hInt_pos : {x : R3 | x ∈ Metric.ball z ρ ∧ 0 < inner ℝ ν (x - z)} ⊆
            interior (polyCellSet C_pos) :=
          interior_maximal
            (fun x hx => hSub_pos ⟨hx.1, le_of_lt hx.2⟩) hOpenHalf_pos
        by_cases hPC : P C_neg
        · left
          refine ⟨δ, hδ_pos, ?_⟩
          intro s hs hs_ne
          have hs_ball : γ s ∈ Metric.ball z ρ := hγ_ball s (le_of_lt hs)
          have hγ_diff : γ s - z = (s - t) • (p₁ - p₀) := by dsimp only [γ, z]; module
          rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
          · refine ⟨C_neg, hC_neg, hInt_neg ⟨hs_ball, ?_⟩, hPC⟩
            rw [hγ_diff, inner_smul_right]
            exact mul_neg_of_neg_of_pos (sub_neg.mpr hslt) hκ_pos
          · refine ⟨C_pos, hC_pos, hInt_pos ⟨hs_ball, ?_⟩, hPIff.mp hPC⟩
            rw [hγ_diff, inner_smul_right]
            exact mul_pos (sub_pos.mpr hsgt) hκ_pos
        · right
          refine ⟨δ, hδ_pos, ?_⟩
          intro s hs hs_ne
          have hs_ball : γ s ∈ Metric.ball z ρ := hγ_ball s (le_of_lt hs)
          have hγ_diff : γ s - z = (s - t) • (p₁ - p₀) := by dsimp only [γ, z]; module
          rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
          · refine ⟨C_neg, hC_neg, hInt_neg ⟨hs_ball, ?_⟩, hPC⟩
            rw [hγ_diff, inner_smul_right]
            exact mul_neg_of_neg_of_pos (sub_neg.mpr hslt) hκ_pos
          · refine ⟨C_pos, hC_pos, hInt_pos ⟨hs_ball, ?_⟩, fun hp => hPC (hPIff.mpr hp)⟩
            rw [hγ_diff, inner_smul_right]
            exact mul_pos (sub_pos.mpr hsgt) hκ_pos
      · 
        push Not at hHit
        rw [hPart_F₀.2.2] at hz_closed
        obtain ⟨C_z, hC_z, hz_mem⟩ := hz_closed
        have hBall_sub_Cz : Metric.ball z ρ ⊆ polyCellSet C_z := by
          intro x hx q hq
          by_cases hq0 : q.1 = 0
          · have h0_le : inner ℝ q.1 z ≤ q.2 := hz_mem q hq
            rw [hq0, inner_zero_left] at h0_le ⊢
            exact h0_le
          · have hq_nz : q ∈ planes_nz := hmem_planes_nz C_z hC_z q hq hq0
            have hq_away : q ∈ planes_away :=
              List.mem_filter.mpr ⟨hq_nz, decide_eq_true_eq.mpr (hHit q hq_nz)⟩
            exact hAwaySign q hq_away z (Metric.mem_ball_self hρ_pos) x hx (hz_mem q hq)
        have hBall_int_Cz : Metric.ball z ρ ⊆ interior (polyCellSet C_z) :=
          interior_maximal hBall_sub_Cz Metric.isOpen_ball
        let δ : ℝ := ρ / (‖p₁ - p₀‖ + 1)
        have hden_δ : 0 < ‖p₁ - p₀‖ + 1 := by linarith [norm_nonneg (p₁ - p₀)]
        have hδ_pos : 0 < δ := div_pos hρ_pos hden_δ
        have hγ_int : ∀ s : ℝ, |s - t| < δ → γ s ∈ interior (polyCellSet C_z) := by
          intro s hs
          apply hBall_int_Cz
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff_γ : γ s - z = (s - t) • (p₁ - p₀) := by dsimp only [γ, z]; module
          rw [hdiff_γ, norm_smul, Real.norm_eq_abs]
          have hlt1 : |s - t| * ‖p₁ - p₀‖ ≤ |s - t| * (‖p₁ - p₀‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          have hlt2 : |s - t| * (‖p₁ - p₀‖ + 1) < ρ := (lt_div_iff₀ hden_δ).mp hs
          linarith
        by_cases hPC : P C_z
        · left
          exact ⟨δ, hδ_pos, fun s hs _ => ⟨C_z, hC_z, hγ_int s hs, hPC⟩⟩
        · right
          exact ⟨δ, hδ_pos, fun s hs _ => ⟨C_z, hC_z, hγ_int s hs, hPC⟩⟩

    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ O_of P :=
      isPreconnected_Icc.subset_left_of_subset_union
        (hOpen_O P) (hOpen_O (fun C => ¬ P C)) hDisj_O hCover_O
        ⟨0, ⟨le_rfl, zero_le_one⟩, h0_mem_O⟩
    obtain ⟨δ₁, hδ₁, h1_O⟩ := hIcc_sub ⟨zero_le_one, le_rfl⟩
    have hOpen1 : IsOpen (γ ⁻¹' interior (polyCellSet H)) :=
      isOpen_interior.preimage hCont_γ
    have h1_in : (1 : ℝ) ∈ γ ⁻¹' interior (polyCellSet H) := by
      change γ 1 ∈ interior (polyCellSet H)
      have hγ1 : γ 1 = p₁ := by dsimp only [γ]; module
      rwa [hγ1]
    obtain ⟨δ₂, hδ₂, hBall1⟩ := Metric.isOpen_iff.mp hOpen1 1 h1_in
    let δ_e : ℝ := min δ₁ δ₂ / 2
    have hδe_pos : 0 < δ_e := div_pos (lt_min hδ₁ hδ₂) two_pos
    let s_end : ℝ := 1 - δ_e
    have hs_end_ne : s_end ≠ 1 := by dsimp only [s_end]; linarith
    have hs_end_dist : |s_end - 1| = δ_e := by
      rw [show s_end - 1 = -δ_e by dsimp only [s_end]; ring, abs_neg, abs_of_pos hδe_pos]
    have hs_lt1 : |s_end - 1| < δ₁ := by
      rw [hs_end_dist]; dsimp only [δ_e]; linarith [min_le_left δ₁ δ₂]
    have hs_ball1 : s_end ∈ Metric.ball (1 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, hs_end_dist]
      dsimp only [δ_e]; linarith [min_le_right δ₁ δ₂]
    obtain ⟨C_end, hC_end, hs_Cend, hPC_end⟩ := h1_O s_end hs_lt1 hs_end_ne
    have hH_eq : H = C_end := hCellDisjEq hH hC_end (γ s_end) (hBall1 hs_ball1) hs_Cend
    rwa [hH_eq]

  
  let HasCellSign : PolyCell3 → ℝ → Prop := fun H σ =>
    ∀ (A : R3 →ᵃ[ℝ] (Fin V.n → ℝ))
      (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      Set.EqOn F₀ A (polyCellSet H) →
      t ∈ V.tets →
      F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t) →
      ∀ v ∈ tetFinset t,
        0 < σ * det3L ((starLin v).comp A.linear)

  have hEachCellSign : ∀ H ∈ cells_F₀, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ HasCellSign H σ := by
    intro H hH
    have hSubCube : polyCellSet H ⊆ closedCube3 1 := by
      intro x hx; rw [hPart_F₀.2.2]; exact ⟨H, hH, hx⟩
    obtain ⟨x₀, hx₀⟩ := hPart_F₀.1 H hH
    obtain ⟨ε_H, hε_H, hBall_H⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let r₀ : ℝ := min (ε_H / 2) (r_loc / 3)
    have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
    have hBall_sub_H : Metric.ball x₀ r₀ ⊆ polyCellSet H := by
      intro x hx
      apply interior_subset (hBall_H ?_)
      rw [Metric.mem_ball] at hx ⊢
      have hle : r₀ ≤ ε_H / 2 := min_le_left _ _
      linarith
    have hInj_r₀ : Set.InjOn F₀ (Metric.ball x₀ r₀) := by
      intro x₁ hx₁ x₂ hx₂ hFeq
      have hx₁_c : x₁ ∈ closedCube3 1 := hSubCube (hBall_sub_H hx₁)
      have hx₂_c : x₂ ∈ closedCube3 1 := hSubCube (hBall_sub_H hx₂)
      have hdist : ‖x₁ - x₂‖ < r_loc := by
        rw [← dist_eq_norm]
        have hd1 : dist x₁ x₀ < r₀ := Metric.mem_ball.mp hx₁
        have hd2 : dist x₂ x₀ < r₀ := Metric.mem_ball.mp hx₂
        have hr_le : r₀ ≤ r_loc / 3 := min_le_right _ _
        have htri : dist x₁ x₂ ≤ dist x₁ x₀ + dist x₀ x₂ := dist_triangle x₁ x₀ x₂
        rw [dist_comm x₀ x₂] at htri
        linarith
      exact hInj_loc x₁ hx₁_c x₂ hx₂_c hdist hFeq
    exact hS1_cell_sign (polyCellSet H) x₀ r₀ hr₀_pos hBall_sub_H hInj_r₀
      (hAff_F₀ H hH).1 (hAff_F₀ H hH).2

  have hSignUnique : ∀ C ∈ cells_F₀, ∀ σ₁ σ₂ : ℝ,
      (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
      HasCellSign C σ₁ → HasCellSign C σ₂ → σ₁ = σ₂ := by
    intro C hC σ₁ σ₂ hσ₁ hσ₂ hS₁ hS₂
    obtain ⟨⟨A_C, hEq_C⟩, ⟨t_C, ht_C, hImg_C⟩⟩ := hAff_F₀ C hC
    have hv_mem : t_C.1 ∈ tetFinset t_C := by simp [tetFinset]
    have h1 := hS₁ A_C t_C hEq_C ht_C hImg_C t_C.1 hv_mem
    have h2 := hS₂ A_C t_C hEq_C ht_C hImg_C t_C.1 hv_mem
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> linarith

  have h0_cube : (0 : R3) ∈ closedCube3 1 := fun i => by simp
  rw [hPart_F₀.2.2] at h0_cube
  obtain ⟨H₀, hH₀, _⟩ := h0_cube
  obtain ⟨σ₀, hσ₀, hSign₀⟩ := hEachCellSign H₀ hH₀

  have hAllCells : ∀ H ∈ cells_F₀, HasCellSign H σ₀ := by
    refine hS3_constancy (fun C => HasCellSign C σ₀) ?_ H₀ hH₀ hSign₀
    intro C_neg hC_neg C_pos hC_pos z _hz ρ hρ_pos hρ_lt hBall_open ν hν_ne hSub_neg hSub_pos
    obtain ⟨σ_neg, hσ_neg, hSign_neg⟩ := hEachCellSign C_neg hC_neg
    obtain ⟨σ_pos, hσ_pos, hSign_pos⟩ := hEachCellSign C_pos hC_pos
    obtain ⟨⟨A_neg, hEq_neg⟩, ⟨t_neg, ht_neg, hImg_neg⟩⟩ := hAff_F₀ C_neg hC_neg
    obtain ⟨⟨A_pos, hEq_pos⟩, ⟨t_pos, ht_pos, hImg_pos⟩⟩ := hAff_F₀ C_pos hC_pos
    have hz_ball : z ∈ Metric.ball z ρ := Metric.mem_ball_self hρ_pos
    have hz_in0 : inner ℝ ν (z - z) = 0 := by rw [sub_self, inner_zero_right]
    have hz_Cneg : z ∈ polyCellSet C_neg := hSub_neg ⟨hz_ball, le_of_eq hz_in0⟩
    have hz_Cpos : z ∈ polyCellSet C_pos := hSub_pos ⟨hz_ball, le_of_eq hz_in0.symm⟩
    have hFz_neg : F₀ z ∈ simplexCarrier V.n (tetFinset t_neg) := hImg_neg ⟨z, hz_Cneg, rfl⟩
    have hFz_pos : F₀ z ∈ simplexCarrier V.n (tetFinset t_pos) := hImg_pos ⟨z, hz_Cpos, rfl⟩
    have hEx_v : ∃ v_star : Fin V.n, 0 < F₀ z v_star := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ i : Fin V.n, F₀ z i = 0 :=
        fun i => le_antisymm (hno i) (hFz_neg.1 i)
      have hsum1 : ∑ i : Fin V.n, F₀ z i = 1 := hFz_neg.2.1
      simp only [hall0, Finset.sum_const_zero] at hsum1
      norm_num at hsum1
    obtain ⟨v_star, _hv_star_pos⟩ := hEx_v
    have hv_in_neg : v_star ∈ tetFinset t_neg := by
      by_contra hni
      have := hFz_neg.2.2 v_star hni
      linarith
    have hv_in_pos : v_star ∈ tetFinset t_pos := by
      by_contra hni
      have := hFz_pos.2.2 v_star hni
      linarith
    let G : R3 → R3 := fun x => V.starGeom v_star (F₀ x)
    let B_aff_neg : R3 →ᵃ[ℝ] R3 := (starLin v_star).toAffineMap.comp A_neg
    let B_aff_pos : R3 →ᵃ[ℝ] R3 := (starLin v_star).toAffineMap.comp A_pos
    have hEqG_neg : Set.EqOn G B_aff_neg
        {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) ≤ 0} := by
      intro x hx
      change V.starGeom v_star (F₀ x) = V.starGeom v_star (A_neg x)
      rw [hEq_neg (hSub_neg hx)]
    have hEqG_pos : Set.EqOn G B_aff_pos
        {x : R3 | x ∈ Metric.ball z ρ ∧ 0 ≤ inner ℝ ν (x - z)} := by
      intro x hx
      change V.starGeom v_star (F₀ x) = V.starGeom v_star (A_pos x)
      rw [hEq_pos (hSub_pos hx)]
    have hBall_in_star : ∀ x ∈ Metric.ball z ρ, F₀ x ∈ V.closedStar v_star := by
      intro x hx
      rcases le_total (inner ℝ ν (x - z)) 0 with hle | hge
      · exact ⟨t_neg, ht_neg, hv_in_neg, hImg_neg ⟨x, hSub_neg ⟨hx, hle⟩, rfl⟩⟩
      · exact ⟨t_pos, ht_pos, hv_in_pos, hImg_pos ⟨x, hSub_pos ⟨hx, hge⟩, rfl⟩⟩
    have hInjG : Set.InjOn G (Metric.ball z ρ) := by
      intro x₁ hx₁ x₂ hx₂ hGeq
      have hFeq : F₀ x₁ = F₀ x₂ :=
        (hValid_V.2.2.2.2.2.1 v_star).2 (hBall_in_star x₁ hx₁) (hBall_in_star x₂ hx₂) hGeq
      have hx₁_c : x₁ ∈ closedCube3 1 := fun i => le_of_lt (hBall_open hx₁ i)
      have hx₂_c : x₂ ∈ closedCube3 1 := fun i => le_of_lt (hBall_open hx₂ i)
      have hdist : ‖x₁ - x₂‖ < r_loc := by
        rw [← dist_eq_norm]
        have hd1 : dist x₁ z < ρ := Metric.mem_ball.mp hx₁
        have hd2 : dist x₂ z < ρ := Metric.mem_ball.mp hx₂
        have htri : dist x₁ x₂ ≤ dist x₁ z + dist z x₂ := dist_triangle x₁ z x₂
        rw [dist_comm z x₂] at htri
        linarith
      exact hInj_loc x₁ hx₁_c x₂ hx₂_c hdist hFeq
    have hd_neg_pos : 0 < σ_neg * det3L B_aff_neg.linear :=
      hSign_neg A_neg t_neg hEq_neg ht_neg hImg_neg v_star hv_in_neg
    have hd_pos_pos : 0 < σ_pos * det3L B_aff_pos.linear :=
      hSign_pos A_pos t_pos hEq_pos ht_pos hImg_pos v_star hv_in_pos
    have hd_neg_ne : det3L B_aff_neg.linear ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hd_neg_pos
      exact lt_irrefl 0 hd_neg_pos
    have hd_prod_pos : 0 < det3L B_aff_neg.linear * det3L B_aff_pos.linear :=
      hS2_crease z ρ ν G B_aff_neg B_aff_pos hρ_pos hν_ne hInjG hEqG_neg hEqG_pos hd_neg_ne
    have hσ_eq : σ_neg = σ_pos := by
      rcases hσ_neg with rfl | rfl <;> rcases hσ_pos with rfl | rfl <;> nlinarith
    constructor
    · intro hCneg_σ₀
      have h1 : σ₀ = σ_neg := hSignUnique C_neg hC_neg σ₀ σ_neg hσ₀ hσ_neg hCneg_σ₀ hSign_neg
      rw [h1, hσ_eq]
      exact hSign_pos
    · intro hCpos_σ₀
      have h2 : σ₀ = σ_pos := hSignUnique C_pos hC_pos σ₀ σ_pos hσ₀ hσ_pos hCpos_σ₀ hSign_pos
      rw [h2, ← hσ_eq]
      exact hSign_neg

  refine ⟨σ₀, hσ₀, ?_⟩
  intro H hH A t hEq ht hImg v hv
  exact hAllCells H hH A t hEq ht hImg v hv


theorem parabola_inward_rays_and_circle_involution_lift : WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (C₀ : List (ℝ × ℝ)) (P_good : ℝ × ℝ → Prop) (ι_C : ℝ × ℝ → ℝ × ℝ),
      IsSimplePoly2D C₀ →
      C₀.Nodup →
      polyEdgeSet2D C₀ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      (∀ i : Fin C₀.length,
        ∃ S_bad : Finset ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad →
          P_good ((1 - α) • (C₀[i.val]'i.isLt) +
            α • (C₀[(i.val + 1) % C₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) →
      ContinuousOn ι_C (polyEdgeSet2D C₀) →
      Set.MapsTo ι_C (polyEdgeSet2D C₀) (polyEdgeSet2D C₀) →
      (∀ p ∈ polyEdgeSet2D C₀, ι_C (ι_C p) = p ∧ ι_C p ≠ p) →
      let L : ℝ := (C₀.length : ℝ)
      ∃ (γ_Q : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (q_in : ℝ → ℝ → ℝ × ℝ)
        (τ₀ : ℝ) (d₀ d₁ w₀ w₁ : ℝ × ℝ) (ε_edge lam_lin : ℝ),
        Continuous γ_Q ∧
        (∀ τ : ℝ, γ_Q τ ∈ polyEdgeSet2D C₀ ∧ γ_Q (τ + L) = γ_Q τ) ∧
        Continuous h ∧
        StrictMono h ∧
        (∀ τ : ℝ, h (h τ) = τ + L ∧ γ_Q (h τ) = ι_C (γ_Q τ)) ∧
        τ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        h τ₀ ∈ Set.Ioo (0 : ℝ) (2 * L) ∧
        P_good (γ_Q τ₀) ∧
        P_good (γ_Q (h τ₀)) ∧
        0 < det2D d₀ w₀ ∧
        0 < det2D d₁ w₁ ∧
        0 < ε_edge ∧
        (∀ ε ∈ Set.Ioo (0 : ℝ) ε_edge,
          γ_Q (τ₀ + ε) = γ_Q τ₀ + ε • d₀ ∧
          γ_Q (h τ₀ + ε) = γ_Q (h τ₀) + ε • d₁) ∧
        (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
          Continuous (q_in lam) ∧
          ∀ s : ℝ, q_in lam s ∈ closedSquare2 1 \ polyEdgeSet2D C₀ ∧ q_in lam (s + L) = q_in lam s) ∧
        (∀ δ : ℝ, 0 < δ →
          ∃ lam₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioc (0 : ℝ) lam₀, ∀ s : ℝ,
            dist (q_in lam s) (γ_Q s) < δ) ∧
        lam_lin ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ lam ∈ Set.Ioc (0 : ℝ) lam_lin,
          q_in lam τ₀ = γ_Q τ₀ + lam • w₀ ∧
          q_in lam (h τ₀) = γ_Q (h τ₀) + lam • w₁) :=
by
  classical
  have h1 : ∀ (hWind : WindingEngineSpec) (hMeisters : MeistersParabolaProp)
      (C₀ : List (ℝ × ℝ)) (P_good : ℝ × ℝ → Prop),
      IsSimplePoly2D C₀ → C₀.Nodup →
      polyEdgeSet2D C₀ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      (∀ i : Fin C₀.length,
        ∃ S_bad : Finset ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad →
          P_good ((1 - α) • (C₀[i.val]'i.isLt) +
            α • (C₀[(i.val + 1) % C₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) →
      ∃ (Q : List (ℝ × ℝ))
        (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ_par : ℝ × ℝ → ℝ × ℝ),
        Q.length = C₀.length ∧
        IsSimplePoly2D Q ∧
        Q.Nodup ∧
        polyEdgeSet2D Q = polyEdgeSet2D C₀ ∧
        (∀ q ∈ Q, |q.1| < 1 ∧ |q.2| < 1) ∧
        (∀ i : Fin Q.length,
          ∃ S_bad : Finset ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad →
            P_good ((1 - α) • (Q[i.val]'i.isLt) +
              α • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∧
        ParabolaHomeoData Q tris uTris Φ_par := by
    intro hWind hMeisters C₀ P_good hSimple₀ hNodup₀ hSubSq₀ hPgood₀
    let M : ℕ := C₀.length
    have hM3 : 3 ≤ M := hSimple₀.1
    have hM0 : 0 < M := by omega
    have hVertSq₀ : ∀ q ∈ C₀, |q.1| < 1 ∧ |q.2| < 1 := by
      intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      apply hSubSq₀
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩
    obtain ⟨ε₀, tris₀, hTri₀, hImp₀⟩ := hMeisters C₀ hSimple₀
    rcases hTri₀.1 with hε1 | hεm1
    · obtain ⟨uTris, Φ_par, hPar⟩ := hImp₀ hε1
      exact ⟨C₀, tris₀, uTris, Φ_par, rfl, hSimple₀, hNodup₀, rfl, hVertSq₀, hPgood₀, hPar⟩
    · let Q : List (ℝ × ℝ) := C₀.reverse
      have hQ_len : Q.length = M := List.length_reverse
      have hQ_nodup : Q.Nodup := List.nodup_reverse.mpr hNodup₀
      have hQ_vert : ∀ q ∈ Q, |q.1| < 1 ∧ |q.2| < 1 :=
        fun q hq => hVertSq₀ q (List.mem_reverse.mp hq)
      let j : ℕ → ℕ := fun i => (2 * M - 2 - i) % M
      have hj_lt : ∀ i : ℕ, j i < M := fun i => Nat.mod_lt _ hM0
      have hj_val : ∀ i < M, (i < M - 1 → j i = M - 2 - i) ∧ (i = M - 1 → j i = M - 1) := by
        intro i hi
        constructor
        · intro hlt
          dsimp only [j]
          have h1 : 2 * M - 2 - i = (M - 2 - i) + M := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · intro heq
          dsimp only [j]
          have h1 : 2 * M - 2 - i = M - 1 := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hj_inv : ∀ i < M, j (j i) = i := by
        intro i hi
        by_cases hlt : i < M - 1
        · have hji : j i = M - 2 - i := (hj_val i hi).1 hlt
          rw [hji, (hj_val (M - 2 - i) (by omega)).1 (by omega)]
          omega
        · have heq : i = M - 1 := by omega
          have hji : j i = M - 1 := (hj_val i hi).2 heq
          rw [hji, (hj_val (M - 1) (by omega)).2 rfl]
          omega
      have hj_plus1 : ∀ i < M, (j i + 1) % M = M - 1 - i := by
        intro i hi
        by_cases hlt : i < M - 1
        · rw [(hj_val i hi).1 hlt]
          have h1 : M - 2 - i + 1 = M - 1 - i := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        · have heq : i = M - 1 := by omega
          rw [(hj_val i hi).2 heq]
          have h1 : M - 1 + 1 = M := by omega
          rw [h1, Nat.mod_self]
          omega
      have hj_next : ∀ i < M, M - 1 - ((i + 1) % M) = j i := by
        intro i hi
        by_cases hlt : i < M - 1
        · rw [Nat.mod_eq_of_lt (by omega), (hj_val i hi).1 hlt]
          omega
        · have heq : i = M - 1 := by omega
          have h1 : i + 1 = M := by omega
          rw [h1, Nat.mod_self, (hj_val i hi).2 heq]
          omega
      have hj_shift : ∀ i < M, (j ((i + 1) % M) + 1) % M = j i :=
        fun i hi => (hj_plus1 ((i + 1) % M) (Nat.mod_lt _ hM0)).trans (hj_next i hi)
      have hmod_succ_inj : ∀ a < M, ∀ b < M, (a + 1) % M = (b + 1) % M → a = b := by
        intro a ha b hb heq
        by_cases ha1 : a + 1 < M <;> by_cases hb1 : b + 1 < M
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
        · have hbM : b + 1 = M := by omega
          rw [Nat.mod_eq_of_lt ha1, hbM, Nat.mod_self] at heq; omega
        · have haM : a + 1 = M := by omega
          rw [haM, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
        · omega
      have hQ_get0 : ∀ (i : ℕ) (hiQ : i < Q.length),
          Q[i]'hiQ = C₀[(j i + 1) % M]'(Nat.mod_lt _ hM0) := by
        intro i hiQ
        have hi : i < M := by omega
        dsimp only [Q]
        rw [List.getElem_reverse]
        have hidx : C₀.length - 1 - i = (j i + 1) % M := (hj_plus1 i hi).symm
        simp only [hidx]
      have hQ_get1 : ∀ (i : ℕ) (hi : i < M),
          Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = C₀[j i]'(hj_lt i) := by
        intro i hi
        dsimp only [Q]
        rw [List.getElem_reverse]
        have hidx : C₀.length - 1 - (i + 1) % C₀.reverse.length = j i := by
          simpa only [List.length_reverse] using hj_next i hi
        simp only [hidx]
      have hSegQ : ∀ (i : ℕ) (hiQ : i < Q.length),
          segment ℝ (Q[i]'hiQ) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
            segment ℝ (C₀[j i]'(hj_lt i)) (C₀[(j i + 1) % M]'(Nat.mod_lt _ hM0)) := by
        intro i hiQ
        have hi : i < M := by omega
        rw [hQ_get0 i hiQ, hQ_get1 i hi, segment_symm]
      have hEdgeEq : polyEdgeSet2D Q = polyEdgeSet2D C₀ := by
        ext p
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hp⟩
          rw [hSegQ i.val i.isLt] at hp
          exact ⟨⟨j i.val, hj_lt i.val⟩, hp⟩
        · rintro ⟨r, hp⟩
          have hr : r.val < M := r.isLt
          have hkQ : j r.val < Q.length := by rw [hQ_len]; exact hj_lt r.val
          refine ⟨⟨j r.val, hkQ⟩, ?_⟩
          rw [hSegQ (j r.val) hkQ]
          have hjj : j (j r.val) = r.val := hj_inv r.val hr
          simpa only [hjj] using hp
      have hSimpleQ : IsSimplePoly2D Q := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro i hEq
          have hi : i.val < M := by omega
          rw [hQ_get0 i.val i.isLt, hQ_get1 i.val hi] at hEq
          exact hSimple₀.2.1 ⟨j i.val, hj_lt i.val⟩ hEq.symm
        · intro i
          let iv : ℕ := i.val
          have hi : iv < M := by dsimp [iv]; omega
          let i' : ℕ := (iv + 1) % M
          have hi' : i' < M := Nat.mod_lt _ hM0
          have hi'Q : i' < Q.length := by omega
          let r : ℕ := j i'
          have hr : r < M := hj_lt i'
          have hr1 : (r + 1) % M = j iv := hj_shift iv hi
          have hr2 : (r + 2) % M = (j iv + 1) % M := by
            calc (r + 2) % M = ((r + 1) + 1) % M := by ring_nf
              _ = ((r + 1) % M + 1) % M := by rw [Nat.mod_add_mod]
              _ = (j iv + 1) % M := by rw [hr1]
          have hi2_eq : (iv + 2) % Q.length = (i' + 1) % Q.length := by
            rw [hQ_len]
            dsimp only [i']
            rw [Nat.mod_add_mod]
          have hseg1 : segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
              segment ℝ (C₀[(r + 1) % M]'(Nat.mod_lt _ hM0))
                (C₀[(r + 2) % M]'(Nat.mod_lt _ hM0)) := by
            rw [hSegQ i.val i.isLt]
            dsimp only [iv] at hr1 hr2
            simp only [hr1, hr2]
          have hseg2 : segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
              (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (by omega))) =
              segment ℝ (C₀[r]'hr) (C₀[(r + 1) % M]'(Nat.mod_lt _ hM0)) := by
            have hidx1 : (iv + 1) % Q.length = i' := by rw [hQ_len]
            have hcongr : segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
                (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (by omega))) =
                segment ℝ (Q[i']'hi'Q) (Q[(i' + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
              dsimp only [iv] at hidx1 hi2_eq
              simp only [hidx1, hi2_eq]
            rw [hcongr, hSegQ i' hi'Q]
          rw [hseg1, hseg2, Set.inter_comm]
          intro x hx
          have hx' := hSimple₀.2.2.1 ⟨r, hr⟩ hx
          rw [Set.mem_singleton_iff] at hx' ⊢
          rw [hx', hQ_get1 i.val hi]
          dsimp only [M, iv] at hr1
          simp only [hr1]
        · intro i₁ i₂ hne hne12 hne21
          let iv₁ : ℕ := i₁.val
          let iv₂ : ℕ := i₂.val
          have hi₁ : iv₁ < M := by dsimp [iv₁]; omega
          have hi₂ : iv₂ < M := by dsimp [iv₂]; omega
          have hne12_M : (iv₁ + 1) % M ≠ iv₂ := by
            rw [← hQ_len]; exact hne12
          have hne21_M : (iv₂ + 1) % M ≠ iv₁ := by
            rw [← hQ_len]; exact hne21
          rw [hSegQ i₁.val i₁.isLt, hSegQ i₂.val i₂.isLt]
          refine hSimple₀.2.2.2 ⟨j iv₁, hj_lt iv₁⟩ ⟨j iv₂, hj_lt iv₂⟩ ?_ ?_ ?_
          · intro hEq
            dsimp only at hEq
            have := congr_arg j hEq
            rw [hj_inv iv₁ hi₁, hj_inv iv₂ hi₂] at this
            exact hne this
          · intro hEq
            dsimp only [M] at hj_shift hmod_succ_inj hj_inv hi₁ hi₂ hM0 ⊢
            dsimp only at hEq
            rw [← hj_shift iv₂ hi₂] at hEq
            have h1 := hmod_succ_inj (j iv₁) (hj_lt iv₁)
              (j ((iv₂ + 1) % C₀.length)) (hj_lt _) hEq
            have h2 := congr_arg j h1
            rw [hj_inv iv₁ hi₁, hj_inv ((iv₂ + 1) % C₀.length) (Nat.mod_lt _ hM0)] at h2
            exact hne21_M h2.symm
          · intro hEq
            dsimp only [M] at hj_shift hmod_succ_inj hj_inv hi₁ hi₂ hM0 ⊢
            dsimp only at hEq
            rw [← hj_shift iv₁ hi₁] at hEq
            have h1 := hmod_succ_inj (j iv₂) (hj_lt iv₂)
              (j ((iv₁ + 1) % C₀.length)) (hj_lt _) hEq
            have h2 := congr_arg j h1
            rw [hj_inv iv₂ hi₂, hj_inv ((iv₁ + 1) % C₀.length) (Nat.mod_lt _ hM0)] at h2
            exact hne12_M h2.symm
      have hPgoodQ : ∀ i : Fin Q.length,
          ∃ S_bad : Finset ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad →
            P_good ((1 - α) • (Q[i.val]'i.isLt) +
              α • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
        intro i
        have hi : i.val < M := by omega
        obtain ⟨S₀, hS₀⟩ := hPgood₀ ⟨j i.val, hj_lt i.val⟩
        refine ⟨S₀.image (fun β : ℝ => 1 - β), fun α hα hnot => ?_⟩
        let β : ℝ := 1 - α
        have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hβ_not : β ∉ S₀ := by
          intro hmem
          apply hnot
          exact Finset.mem_image.mpr ⟨β, hmem, by dsimp [β]; ring⟩
        have hpt := hS₀ β hβ_mem hβ_not
        have hEqPt : (1 - α) • (Q[i.val]'i.isLt) +
            α • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            (1 - β) • (C₀[j i.val]'(hj_lt i.val)) +
              β • (C₀[(j i.val + 1) % M]'(Nat.mod_lt _ hM0)) := by
          rw [hQ_get0 i.val i.isLt, hQ_get1 i.val hi]
          have h1β : 1 - β = α := by dsimp [β]; ring
          rw [h1β, add_comm]
        rwa [hEqPt]
      have hwRay_flip : ∀ x : ℝ × ℝ, wRay Q x = -wRay C₀ x := by
        intro x
        dsimp only [wRay]
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        let e : Fin Q.length ≃ Fin C₀.length := {
          toFun := fun i => ⟨j i.val, hj_lt i.val⟩
          invFun := fun r => ⟨j r.val, by rw [hQ_len]; exact hj_lt r.val⟩
          left_inv := fun i => Fin.ext (hj_inv i.val (by omega))
          right_inv := fun r => Fin.ext (hj_inv r.val r.isLt)
        }
        have hterm : ∀ i : Fin Q.length,
            edgeCrossInt (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x =
            -edgeCrossInt (C₀[(e i).val]'(e i).isLt)
              (C₀[((e i).val + 1) % C₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e i).isLt))) x := by
          intro i
          have hi : i.val < M := by omega
          rw [hQ_get0 i.val i.isLt, hQ_get1 i.val hi]
          exact hWind.1 _ _ x
        simp_rw [hterm, Finset.sum_neg_distrib]
        congr 1
        exact Equiv.sum_comp e (fun r =>
          edgeCrossInt (C₀[r.val]'r.isLt)
            (C₀[(r.val + 1) % C₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) x)
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 C₀ hSimple₀ ⟨0, hM0⟩
      obtain ⟨hOutP, hOutM, hDiff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
      have hwP := (hTri₀.2.2.2.2.1 _ hOutP).2
      have hwM := (hTri₀.2.2.2.2.1 _ hOutM).2
      rw [hεm1] at hwP hwM
      rcases hwM with hwM0 | hwM_eq
      · exfalso; rw [hwM0] at hDiff; rcases hwP with h1 | h1 <;> omega
      · have hx_notQ := fun h => hOutM (hEdgeEq ▸ h)
        obtain ⟨ε_Q, tris, hTriQ, hImpQ⟩ := hMeisters Q hSimpleQ
        have hεQ_cases := hTriQ.1
        have hwQ_or := (hTriQ.2.2.2.2.1 _ hx_notQ).2
        rw [hwRay_flip, hwM_eq] at hwQ_or
        have hεQ_eq1 : ε_Q = 1 := by omega
        obtain ⟨uTris, Φ_par, hPar⟩ := hImpQ hεQ_eq1
        exact ⟨Q, tris, uTris, Φ_par, hQ_len, hSimpleQ, hQ_nodup, hEdgeEq, hQ_vert, hPgoodQ, hPar⟩

  have h2 : ∀ (Q : List (ℝ × ℝ)) (hSimple : IsSimplePoly2D Q),
      let L : ℝ := (Q.length : ℝ)
      ∃ γ_Q : ℝ → ℝ × ℝ,
        IsCompact (polyEdgeSet2D Q) ∧
        Continuous γ_Q ∧
        (∀ τ : ℝ, γ_Q τ ∈ polyEdgeSet2D Q ∧ γ_Q (τ + L) = γ_Q τ) ∧
        polyEdgeSet2D Q ⊆ γ_Q '' Set.Ico (0 : ℝ) L ∧
        Set.InjOn γ_Q (Set.Ico (0 : ℝ) L) ∧
        (∀ (m : ℕ), ∀ α ∈ Set.Icc (0 : ℝ) 1,
          γ_Q ((m : ℝ) + α) =
            (1 - α) • (Q[m % Q.length]'(Nat.mod_lt _ (by have := hSimple.1; omega))) +
              α • (Q[(m % Q.length + 1) % Q.length]'(Nat.mod_lt _ (by have := hSimple.1; omega)))) := by
    intro Q hSimple
    let M : ℕ := Q.length
    have hM3 : 3 ≤ M := hSimple.1
    have hM0 : 0 < M := by omega
    have hMZ0 : (0 : ℤ) < (M : ℤ) := by omega
    let L : ℝ := (M : ℝ)
    have hCompact : IsCompact (polyEdgeSet2D Q) := by
      refine isCompact_iUnion fun i : Fin Q.length => ?_
      rw [segment_eq_image]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hk_lt : ∀ n : ℤ, (n % (M : ℤ)).toNat < M := by
      intro n
      have h0 : 0 ≤ n % (M : ℤ) := Int.emod_nonneg n (by omega)
      have h1 : n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos n hMZ0
      omega
    let γ_Q : ℝ → ℝ × ℝ := fun τ =>
      let n : ℤ := Int.floor τ
      let α : ℝ := τ - (n : ℝ)
      let k : ℕ := (n % (M : ℤ)).toNat
      (1 - α) • (Q[k]'(hk_lt n)) + α • (Q[(k + 1) % M]'(Nat.mod_lt _ hM0))
    have hIntIcc : ∀ (n : ℤ), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let k : ℕ := (n % (M : ℤ)).toNat
        γ_Q ((n : ℝ) + α) =
          (1 - α) • (Q[k]'(hk_lt n)) + α • (Q[(k + 1) % M]'(Nat.mod_lt _ hM0)) := by
      intro n α hα
      rcases lt_or_eq_of_le hα.2 with hlt | rfl
      · have hfl : Int.floor ((n : ℝ) + α) = n := by
          rw [Int.floor_eq_iff]
          exact ⟨by linarith [hα.1], by linarith⟩
        dsimp only [γ_Q]
        simp only [hfl, add_sub_cancel_left]
      · have hfl : Int.floor ((n : ℝ) + 1) = n + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by linarith⟩
        dsimp only [γ_Q]
        have hsub : (n : ℝ) + 1 - ((Int.floor ((n : ℝ) + 1) : ℤ) : ℝ) = 0 := by
          rw [hfl]; push_cast; ring
        have hk_int : (((n % (M : ℤ)).toNat : ℕ) : ℤ) = n % (M : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
        have hnext_idx : ((Int.floor ((n : ℝ) + 1) % (M : ℤ)).toNat) =
            ((n % (M : ℤ)).toNat + 1) % M := by
          rw [hfl]
          have hmodZ : (n + 1) % (M : ℤ) = ((((n % (M : ℤ)).toNat + 1) % M : ℕ) : ℤ) := by
            rw [Int.add_emod, ← hk_int]
            have h1M : (1 : ℤ) % (M : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
            rw [h1M]
            exact_mod_cast (rfl : ((n % (M : ℤ)).toNat + 1) % M = ((n % (M : ℤ)).toNat + 1) % M)
          rw [hmodZ, Int.toNat_natCast]
        simp only [hsub, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, hnext_idx]
    have hNatIcc : ∀ (m : ℕ), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ_Q ((m : ℝ) + α) =
          (1 - α) • (Q[m % M]'(Nat.mod_lt _ hM0)) +
            α • (Q[(m % M + 1) % M]'(Nat.mod_lt _ hM0)) := by
      intro m α hα
      have h := hIntIcc (m : ℤ) α hα
      have hm_idx : (((m : ℤ) % (M : ℤ)).toNat) = m % M := by
        have h1 : (m : ℤ) % (M : ℤ) = ((m % M : ℕ) : ℤ) := by exact_mod_cast rfl
        rw [h1, Int.toNat_natCast]
      simpa only [Int.cast_natCast, hm_idx] using h
    have hCont : Continuous γ_Q := by
      rw [continuous_iff_continuousAt]
      intro τ₀
      let n₀ : ℤ := Int.floor τ₀
      let I₁ : Set ℝ := Set.Icc ((n₀ - 1 : ℤ) : ℝ) (n₀ : ℝ)
      let I₂ : Set ℝ := Set.Icc (n₀ : ℝ) ((n₀ + 1 : ℤ) : ℝ)
      have hCont₁ : ContinuousOn γ_Q I₁ := by
        let k₁ := ((n₀ - 1) % (M : ℤ)).toNat
        let f₁ : ℝ → ℝ × ℝ := fun τ =>
          (1 - (τ - ((n₀ - 1 : ℤ) : ℝ))) • (Q[k₁]'(hk_lt (n₀ - 1))) +
            (τ - ((n₀ - 1 : ℤ) : ℝ)) • (Q[(k₁ + 1) % M]'(Nat.mod_lt _ hM0))
        have hf₁ : ContinuousOn f₁ I₁ :=
          (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn
        refine hf₁.congr fun τ hτ => ?_
        have hα : τ - ((n₀ - 1 : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hτ with ⟨h1, h2⟩
          push_cast at h1 ⊢
          exact ⟨by linarith, by linarith⟩
        have heq : τ = ((n₀ - 1 : ℤ) : ℝ) + (τ - ((n₀ - 1 : ℤ) : ℝ)) := by ring
        conv_lhs => rw [heq]
        exact hIntIcc (n₀ - 1) (τ - ((n₀ - 1 : ℤ) : ℝ)) hα
      have hCont₂ : ContinuousOn γ_Q I₂ := by
        let k₂ := (n₀ % (M : ℤ)).toNat
        let f₂ : ℝ → ℝ × ℝ := fun τ =>
          (1 - (τ - (n₀ : ℝ))) • (Q[k₂]'(hk_lt n₀)) +
            (τ - (n₀ : ℝ)) • (Q[(k₂ + 1) % M]'(Nat.mod_lt _ hM0))
        have hf₂ : ContinuousOn f₂ I₂ :=
          (((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn
        refine hf₂.congr fun τ hτ => ?_
        have hα : τ - (n₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hτ with ⟨h1, h2⟩
          push_cast at h2
          exact ⟨by linarith, by linarith⟩
        have heq : τ = (n₀ : ℝ) + (τ - (n₀ : ℝ)) := by ring
        conv_lhs => rw [heq]
        exact hIntIcc n₀ (τ - (n₀ : ℝ)) hα
      have hContU : ContinuousOn γ_Q (I₁ ∪ I₂) :=
        hCont₁.union_of_isClosed hCont₂ isClosed_Icc isClosed_Icc
      have hUnion : I₁ ∪ I₂ = Set.Icc ((n₀ - 1 : ℤ) : ℝ) ((n₀ + 1 : ℤ) : ℝ) :=
        Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)
      rw [hUnion] at hContU
      refine hContU.continuousAt (Icc_mem_nhds ?_ ?_)
      · have := Int.floor_le τ₀; push_cast; linarith
      · have := Int.lt_floor_add_one τ₀; push_cast; linarith
    have hProps : ∀ τ : ℝ, γ_Q τ ∈ polyEdgeSet2D Q ∧ γ_Q (τ + L) = γ_Q τ := by
      intro τ
      constructor
      · let n := Int.floor τ
        let α := τ - (n : ℝ)
        let k := (n % (M : ℤ)).toNat
        have hα0 : 0 ≤ α := by dsimp only [α, n]; linarith [Int.floor_le τ]
        have hα1 : α < 1 := by dsimp only [α, n]; linarith [Int.lt_floor_add_one τ]
        refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt n⟩, ?_⟩
        rw [segment_eq_image]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
      · dsimp only [γ_Q, L]
        have hfl : Int.floor (τ + (M : ℝ)) = Int.floor τ + (M : ℤ) := Int.floor_add_natCast τ M
        have hsub : τ + (M : ℝ) - ((Int.floor (τ + (M : ℝ)) : ℤ) : ℝ) =
            τ - (Int.floor τ : ℝ) := by
          rw [hfl]; push_cast; ring
        have hmod : (Int.floor (τ + (M : ℝ)) % (M : ℤ)).toNat =
            (Int.floor τ % (M : ℤ)).toNat := by
          rw [hfl, Int.add_emod_right]
        simp only [hsub, hmod]
    have hSurj : polyEdgeSet2D Q ⊆ γ_Q '' Set.Ico (0 : ℝ) L := by
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi_seg⟩
      rw [segment_eq_image] at hi_seg
      rcases hi_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rcases lt_or_eq_of_le hθ1 with hlt | rfl
      · refine ⟨(i.val : ℝ) + θ, ⟨add_nonneg (Nat.cast_nonneg _) hθ0, ?_⟩, ?_⟩
        · have hi_lt : (i.val : ℝ) + 1 ≤ L := by
            dsimp only [L, M]
            exact_mod_cast Nat.succ_le_of_lt i.isLt
          linarith
        · have h := hNatIcc i.val θ ⟨hθ0, le_of_lt hlt⟩
          have himod : i.val % M = i.val := Nat.mod_eq_of_lt i.isLt
          simpa only [himod] using h
      · let j : ℕ := (i.val + 1) % M
        have hj : j < M := Nat.mod_lt _ hM0
        refine ⟨(j : ℝ), ⟨Nat.cast_nonneg _, by dsimp only [L]; exact_mod_cast hj⟩, ?_⟩
        have h := hNatIcc j 0 ⟨le_rfl, zero_le_one⟩
        have hjmod : j % M = j := Nat.mod_eq_of_lt hj
        simp only [add_zero, sub_zero, one_smul, zero_smul, sub_self, zero_add, hjmod] at h ⊢
        exact h
    have hInj : Set.InjOn γ_Q (Set.Ico (0 : ℝ) L) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      let k₁ : ℕ := (Int.floor s₁).toNat
      let k₂ : ℕ := (Int.floor s₂).toNat
      have hfl₁_0 : 0 ≤ Int.floor s₁ := Int.floor_nonneg.mpr hs₁.1
      have hfl₂_0 : 0 ≤ Int.floor s₂ := Int.floor_nonneg.mpr hs₂.1
      have hfl₁_lt : Int.floor s₁ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs₁.2)
      have hfl₂_lt : Int.floor s₂ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs₂.2)
      have hk₁_Z : (k₁ : ℤ) = Int.floor s₁ := Int.toNat_of_nonneg hfl₁_0
      have hk₂_Z : (k₂ : ℤ) = Int.floor s₂ := Int.toNat_of_nonneg hfl₂_0
      have hk₁_lt : k₁ < M := by omega
      have hk₂_lt : k₂ < M := by omega
      let α₁ : ℝ := s₁ - (k₁ : ℝ)
      let α₂ : ℝ := s₂ - (k₂ : ℝ)
      have hα₁_0 : 0 ≤ α₁ := by
        dsimp only [α₁]; have : (k₁ : ℝ) = (Int.floor s₁ : ℝ) := by exact_mod_cast hk₁_Z
        linarith [Int.floor_le s₁]
      have hα₁_1 : α₁ < 1 := by
        dsimp only [α₁]; have : (k₁ : ℝ) = (Int.floor s₁ : ℝ) := by exact_mod_cast hk₁_Z
        linarith [Int.lt_floor_add_one s₁]
      have hα₂_0 : 0 ≤ α₂ := by
        dsimp only [α₂]; have : (k₂ : ℝ) = (Int.floor s₂ : ℝ) := by exact_mod_cast hk₂_Z
        linarith [Int.floor_le s₂]
      have hα₂_1 : α₂ < 1 := by
        dsimp only [α₂]; have : (k₂ : ℝ) = (Int.floor s₂ : ℝ) := by exact_mod_cast hk₂_Z
        linarith [Int.lt_floor_add_one s₂]
      have hs₁_eq : s₁ = (k₁ : ℝ) + α₁ := by dsimp only [α₁]; ring
      have hs₂_eq : s₂ = (k₂ : ℝ) + α₂ := by dsimp only [α₂]; ring
      have hγ₁ : γ_Q s₁ =
          (1 - α₁) • (Q[k₁]'hk₁_lt) + α₁ • (Q[(k₁ + 1) % M]'(Nat.mod_lt _ hM0)) := by
        conv_lhs => rw [hs₁_eq]
        have h := hNatIcc k₁ α₁ ⟨hα₁_0, le_of_lt hα₁_1⟩
        simpa only [Nat.mod_eq_of_lt hk₁_lt] using h
      have hγ₂ : γ_Q s₂ =
          (1 - α₂) • (Q[k₂]'hk₂_lt) + α₂ • (Q[(k₂ + 1) % M]'(Nat.mod_lt _ hM0)) := by
        conv_lhs => rw [hs₂_eq]
        have h := hNatIcc k₂ α₂ ⟨hα₂_0, le_of_lt hα₂_1⟩
        simpa only [Nat.mod_eq_of_lt hk₂_lt] using h
      by_cases hk_eq : k₁ = k₂
      · simp only [hk_eq] at hγ₁ hs₁_eq
        rw [hγ₁, hγ₂] at hEq
        have hdiff : (α₁ - α₂) • ((Q[(k₂ + 1) % M]'(Nat.mod_lt _ hM0)) - (Q[k₂]'hk₂_lt)) = 0 := by
          ext
          · have h1 := congr_arg Prod.fst hEq; dsimp at h1 ⊢; linarith
          · have h2 := congr_arg Prod.snd hEq; dsimp at h2 ⊢; linarith
        rcases smul_eq_zero.mp hdiff with hα_zero | hv_zero
        · rw [hs₁_eq, hs₂_eq]; linarith
        · exfalso
          exact hSimple.2.1 ⟨k₂, hk₂_lt⟩ (sub_eq_zero.mp hv_zero).symm
      · exfalso
        have hmem₁ : γ_Q s₁ ∈ segment ℝ (Q[k₁]'hk₁_lt) (Q[(k₁ + 1) % M]'(Nat.mod_lt _ hM0)) := by
          rw [hγ₁, segment_eq_image]
          exact ⟨α₁, ⟨hα₁_0, le_of_lt hα₁_1⟩, rfl⟩
        have hmem₂ : γ_Q s₁ ∈ segment ℝ (Q[k₂]'hk₂_lt) (Q[(k₂ + 1) % M]'(Nat.mod_lt _ hM0)) := by
          rw [hEq, hγ₂, segment_eq_image]
          exact ⟨α₂, ⟨hα₂_0, le_of_lt hα₂_1⟩, rfl⟩
        by_cases h12 : (k₁ + 1) % M = k₂
        · have hk2_next : (k₂ + 1) % M = (k₁ + 2) % M := by
            rw [← h12, Nat.mod_add_mod]
          have hmem₂' : γ_Q s₁ ∈ segment ℝ (Q[(k₁ + 1) % M]'(Nat.mod_lt _ hM0))
              (Q[(k₁ + 2) % M]'(Nat.mod_lt _ hM0)) := by
            simpa only [h12, hk2_next] using hmem₂
          have hsing := hSimple.2.2.1 ⟨k₁, hk₁_lt⟩ ⟨hmem₁, hmem₂'⟩
          rw [Set.mem_singleton_iff, hγ₁] at hsing
          have hdiff : (1 - α₁) • ((Q[k₁]'hk₁_lt) - (Q[(k₁ + 1) % M]'(Nat.mod_lt _ hM0))) = 0 := by
            ext
            · have h1 := congr_arg Prod.fst hsing; dsimp at h1 ⊢; linarith
            · have h2 := congr_arg Prod.snd hsing; dsimp at h2 ⊢; linarith
          rcases smul_eq_zero.mp hdiff with h1α | hv
          · linarith
          · exact hSimple.2.1 ⟨k₁, hk₁_lt⟩ (sub_eq_zero.mp hv)
        · by_cases h21 : (k₂ + 1) % M = k₁
          · have hk1_next : (k₁ + 1) % M = (k₂ + 2) % M := by
              rw [← h21, Nat.mod_add_mod]
            have hmem₁' : γ_Q s₁ ∈ segment ℝ (Q[(k₂ + 1) % M]'(Nat.mod_lt _ hM0))
                (Q[(k₂ + 2) % M]'(Nat.mod_lt _ hM0)) := by
              simpa only [h21, hk1_next] using hmem₁
            have hsing := hSimple.2.2.1 ⟨k₂, hk₂_lt⟩ ⟨hmem₂, hmem₁'⟩
            rw [Set.mem_singleton_iff, hEq, hγ₂] at hsing
            have hdiff : (1 - α₂) • ((Q[k₂]'hk₂_lt) - (Q[(k₂ + 1) % M]'(Nat.mod_lt _ hM0))) = 0 := by
              ext
              · have h1 := congr_arg Prod.fst hsing; dsimp at h1 ⊢; linarith
              · have h2 := congr_arg Prod.snd hsing; dsimp at h2 ⊢; linarith
            rcases smul_eq_zero.mp hdiff with h1α | hv
            · linarith
            · exact hSimple.2.1 ⟨k₂, hk₂_lt⟩ (sub_eq_zero.mp hv)
          · exact Set.disjoint_left.mp
              (hSimple.2.2.2 ⟨k₁, hk₁_lt⟩ ⟨k₂, hk₂_lt⟩ hk_eq h12 h21) hmem₁ hmem₂
    exact ⟨γ_Q, hCompact, hCont, hProps, hSurj, hInj, hNatIcc⟩

  have h3 : ∀ (L : ℝ) (E : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (ι_C : ℝ × ℝ → ℝ × ℝ),
      0 < L → IsCompact E → Continuous γ →
      (∀ τ : ℝ, γ τ ∈ E ∧ γ (τ + L) = γ τ) →
      E ⊆ γ '' Set.Ico (0 : ℝ) L →
      Set.InjOn γ (Set.Ico (0 : ℝ) L) →
      ContinuousOn ι_C E → Set.MapsTo ι_C E E →
      (∀ p ∈ E, ι_C (ι_C p) = p ∧ ι_C p ≠ p) →
      ∃ h : ℝ → ℝ,
        Continuous h ∧ StrictMono h ∧ h 0 ∈ Set.Ioo (0 : ℝ) L ∧
        (∀ τ : ℝ, h (τ + L) = h τ + L) ∧
        (∀ τ : ℝ, h (h τ) = τ + L ∧ γ (h τ) = ι_C (γ τ)) := by
    intro L E γ ι_C hL hCompE hCont_γ hγ hSurj_γ hInj_γ hCont_ι hMaps_ι hProps_ι
    have : Fact (0 < L) := ⟨hL⟩
    have : CompactSpace ↥E := isCompact_iff_compactSpace.mp hCompE
    have hγ_nat : ∀ (τ : ℝ) (n : ℕ), γ (τ + (n : ℝ) * L) = γ τ := by
      intro τ n
      induction n with
      | zero => simp
      | succ n ih =>
        have heq : τ + ((n + 1 : ℕ) : ℝ) * L = (τ + (n : ℝ) * L) + L := by push_cast; ring
        rw [heq, (hγ _).2, ih]
    have hγ_int : ∀ (τ : ℝ) (z : ℤ), γ (τ + (z : ℝ) * L) = γ τ := by
      intro τ z
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · exact_mod_cast hγ_nat τ n
      · have h1 := hγ_nat (τ + (-(n : ℤ) : ℝ) * L) n
        have heq : (τ + (-(n : ℤ) : ℝ) * L) + (n : ℝ) * L = τ := by push_cast; ring
        rw [heq] at h1
        push_cast at h1 ⊢
        exact h1.symm
    let q_L : ℝ → AddCircle L := QuotientAddGroup.mk
    have hCont_q : Continuous q_L := continuous_quotient_mk'
    have hc : IsCoveringMap q_L := AddCircle.isCoveringMap_coe L
    let γ_sub : ℝ → ↥E := fun τ => ⟨γ τ, (hγ τ).1⟩
    have hCont_γsub : Continuous γ_sub := hCont_γ.subtype_mk _
    have hEnd_γsub : γ_sub 0 = γ_sub L := by
      apply Subtype.ext
      simpa only [zero_add] using ((hγ 0).2).symm
    let φ : AddCircle L → ↥E := AddCircle.liftIco L 0 γ_sub
    have hCont_φ : Continuous φ := AddCircle.liftIco_zero_continuous hEnd_γsub hCont_γsub.continuousOn
    have hφ_apply : ∀ τ : ℝ, φ (q_L τ) = γ_sub τ := by
      intro τ
      obtain ⟨x, hx, hx_eq⟩ := AddCircle.eq_coe_Ico (q_L τ)
      have hx' : x ∈ Set.Ico (0 : ℝ) L := by simpa using hx
      have h1 : φ (x : AddCircle L) = γ_sub x := AddCircle.liftIco_zero_coe_apply hx'
      have hzero : ((τ - x : ℝ) : AddCircle L) = 0 := by
        rw [QuotientAddGroup.mk_sub]
        change q_L τ - (x : AddCircle L) = 0
        rw [hx_eq, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hzero
      rcases hzero with ⟨z, hz⟩
      have hτx : τ = x + (z : ℝ) * L := by
        have : z • L = (z : ℝ) * L := zsmul_eq_mul L z
        linarith
      have hγ_eq : γ_sub τ = γ_sub x := Subtype.ext (by
        change γ τ = γ x
        rw [hτx, hγ_int x z])
      rw [← hx_eq, h1, hγ_eq]
    have hInj_φ : Function.Injective φ := by
      intro z₁ z₂ hEq
      obtain ⟨x₁, hx₁, rfl⟩ := AddCircle.eq_coe_Ico z₁
      obtain ⟨x₂, hx₂, rfl⟩ := AddCircle.eq_coe_Ico z₂
      have hx₁' : x₁ ∈ Set.Ico (0 : ℝ) L := by simpa using hx₁
      have hx₂' : x₂ ∈ Set.Ico (0 : ℝ) L := by simpa using hx₂
      have h1 : γ_sub x₁ = γ_sub x₂ := by
        calc γ_sub x₁ = φ (q_L x₁) := (hφ_apply x₁).symm
          _ = φ (q_L x₂) := hEq
          _ = γ_sub x₂ := hφ_apply x₂
      have h2 : γ x₁ = γ x₂ := congr_arg Subtype.val h1
      rw [hInj_γ hx₁' hx₂' h2]
    have hSurj_φ : Function.Surjective φ := by
      rintro ⟨p, hp⟩
      rcases hSurj_γ hp with ⟨x, _, rfl⟩
      exact ⟨q_L x, hφ_apply x⟩
    let e_bij : AddCircle L ≃ ↥E := Equiv.ofBijective φ ⟨hInj_φ, hSurj_φ⟩
    have hCont_ebij : Continuous e_bij := hCont_φ
    let e_E : AddCircle L ≃ₜ ↥E := hCont_ebij.homeoOfEquivCompactToT2
    have he_apply : ∀ τ : ℝ, e_E (q_L τ) = γ_sub τ := hφ_apply
    let ι_sub : ↥E → ↥E := fun x => ⟨ι_C x.1, hMaps_ι x.2⟩
    have hCont_ιsub : Continuous ι_sub :=
      (continuousOn_iff_continuous_domRestrict.mp hCont_ι).subtype_mk (fun x => hMaps_ι x.2)
    let ι_bar : AddCircle L → AddCircle L := fun z => e_E.symm (ι_sub (e_E z))
    have hCont_ιbar : Continuous ι_bar :=
      e_E.symm.continuous.comp (hCont_ιsub.comp e_E.continuous)
    have hInv_ιbar : ∀ z : AddCircle L, ι_bar (ι_bar z) = z := by
      intro z
      dsimp only [ι_bar]
      rw [e_E.apply_symm_apply]
      have h : ι_sub (ι_sub (e_E z)) = e_E z := by
        apply Subtype.ext
        exact (hProps_ι (e_E z).1 (e_E z).2).1
      rw [h, e_E.symm_apply_apply]
    have hFree_ιbar : ∀ z : AddCircle L, ι_bar z ≠ z := by
      intro z hEq
      have h1 : ι_sub (e_E z) = e_E z := by
        calc ι_sub (e_E z) = e_E (e_E.symm (ι_sub (e_E z))) := (e_E.apply_symm_apply _).symm
          _ = e_E z := congr_arg e_E hEq
      exact (hProps_ι (e_E z).1 (e_E z).2).2 (congr_arg Subtype.val h1)
    obtain ⟨y₀, hy₀_Ico, hy₀_eq⟩ := AddCircle.eq_coe_Ico (ι_bar 0)
    have hy₀_Ico' : y₀ ∈ Set.Ico (0 : ℝ) L := by simpa using hy₀_Ico
    have hy₀_ne0 : y₀ ≠ 0 := by
      intro h0
      subst h0
      have hq0 : ((0 : ℝ) : AddCircle L) = 0 := QuotientAddGroup.mk_zero _
      rw [hq0] at hy₀_eq
      exact hFree_ιbar 0 hy₀_eq.symm
    have hy₀_Ioo : y₀ ∈ Set.Ioo (0 : ℝ) L :=
      ⟨lt_of_le_of_ne hy₀_Ico'.1 hy₀_ne0.symm, hy₀_Ico'.2⟩
    let H_map : C(↥unitInterval × ℝ, AddCircle L) :=
      ⟨fun p => ι_bar (q_L ((p.1 : ℝ) * p.2)),
        hCont_ιbar.comp (hCont_q.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))⟩
    let f₀_map : C(ℝ, ℝ) := ContinuousMap.const ℝ y₀
    have hBase : ∀ x : ℝ, H_map (0, x) = q_L (f₀_map x) := by
      intro x
      change ι_bar (q_L ((0 : ℝ) * x)) = q_L y₀
      rw [zero_mul]
      have hq0 : q_L 0 = 0 := QuotientAddGroup.mk_zero _
      rw [hq0]
      exact hy₀_eq.symm
    let H_lift := hc.liftHomotopy H_map f₀_map hBase
    let h : ℝ → ℝ := fun τ => H_lift (1, τ)
    have hCont_h : Continuous h :=
      H_lift.continuous.comp (continuous_const.prodMk continuous_id)
    have hh_lifts : ∀ τ : ℝ, q_L (h τ) = ι_bar (q_L τ) := by
      intro τ
      have h1 : q_L (H_lift (1, τ)) = H_map (1, τ) :=
        congr_fun (hc.liftHomotopy_lifts H_map f₀_map hBase) (1, τ)
      change q_L (H_lift (1, τ)) = ι_bar (q_L τ)
      rw [h1]
      change ι_bar (q_L ((1 : ℝ) * τ)) = ι_bar (q_L τ)
      rw [one_mul]
    have hh_curve : ∀ τ : ℝ, γ (h τ) = ι_C (γ τ) := by
      intro τ
      have h1 := congr_arg e_E (hh_lifts τ)
      rw [he_apply (h τ)] at h1
      dsimp only [ι_bar] at h1
      rw [e_E.apply_symm_apply, he_apply τ] at h1
      exact congr_arg Subtype.val h1
    have hh0_eq : h 0 = y₀ := by
      let g₁ : ↥unitInterval → ℝ := fun s => H_lift (s, 0)
      let g₂ : ↥unitInterval → ℝ := fun _ => y₀
      have hg₁_cont : Continuous g₁ :=
        H_lift.continuous.comp (continuous_id.prodMk continuous_const)
      have hg₂_cont : Continuous g₂ := continuous_const
      have hcomp_eq : q_L ∘ g₁ = q_L ∘ g₂ := by
        funext s
        have h1 : q_L (H_lift (s, 0)) = H_map (s, 0) :=
          congr_fun (hc.liftHomotopy_lifts H_map f₀_map hBase) (s, 0)
        change q_L (H_lift (s, 0)) = q_L y₀
        rw [h1]
        change ι_bar (q_L ((s : ℝ) * 0)) = q_L y₀
        rw [mul_zero]
        have hq0 : q_L 0 = 0 := QuotientAddGroup.mk_zero _
        rw [hq0]
        exact hy₀_eq.symm
      have hg_zero : g₁ 0 = g₂ 0 := hc.liftHomotopy_zero H_map f₀_map hBase 0
      have hg_all := hc.eq_of_comp_eq hg₁_cont hg₂_cont hcomp_eq 0 hg_zero
      exact congr_fun hg_all 1
    have hh0_mem : h 0 ∈ Set.Ioo (0 : ℝ) L := by rwa [hh0_eq]
    have hDeck1 : ∃ d : ℤ, ∀ τ : ℝ, h (τ + L) = h τ + (d : ℝ) * L := by
      let δ₁ : ℝ → ℝ := fun τ => h (τ + L) - h τ
      have hCont_δ₁ : Continuous δ₁ :=
        (hCont_h.comp (continuous_id.add continuous_const)).sub hCont_h
      have hq_δ₁ : ∀ τ : ℝ, q_L (δ₁ τ) = 0 := by
        intro τ
        dsimp only [δ₁, q_L]
        rw [QuotientAddGroup.mk_sub]
        change q_L (h (τ + L)) - q_L (h τ) = 0
        rw [hh_lifts (τ + L), hh_lifts τ]
        have hper : q_L (τ + L) = q_L τ := AddCircle.coe_add_period L τ
        rw [hper, sub_self]
      have hcomp : q_L ∘ δ₁ = q_L ∘ (fun _ : ℝ => δ₁ 0) := by
        funext τ; simp [hq_δ₁]
      have hconst := hc.eq_of_comp_eq hCont_δ₁ continuous_const hcomp 0 rfl
      have h0_zero : ((δ₁ 0 : ℝ) : AddCircle L) = 0 := hq_δ₁ 0
      rw [AddCircle.coe_eq_zero_iff] at h0_zero
      rcases h0_zero with ⟨d, hd⟩
      refine ⟨d, fun τ => ?_⟩
      have hτ := congr_fun hconst τ
      dsimp only [δ₁] at hτ hd
      have hmul : d • L = (d : ℝ) * L := zsmul_eq_mul L d
      linarith
    have hDeck2 : ∃ m₀ : ℤ, ∀ τ : ℝ, h (h τ) = τ + (m₀ : ℝ) * L := by
      let δ₂ : ℝ → ℝ := fun τ => h (h τ) - τ
      have hCont_δ₂ : Continuous δ₂ := (hCont_h.comp hCont_h).sub continuous_id
      have hq_δ₂ : ∀ τ : ℝ, q_L (δ₂ τ) = 0 := by
        intro τ
        dsimp only [δ₂, q_L]
        rw [QuotientAddGroup.mk_sub]
        change q_L (h (h τ)) - q_L τ = 0
        rw [hh_lifts (h τ), hh_lifts τ, hInv_ιbar, sub_self]
      have hcomp : q_L ∘ δ₂ = q_L ∘ (fun _ : ℝ => δ₂ 0) := by
        funext τ; simp [hq_δ₂]
      have hconst := hc.eq_of_comp_eq hCont_δ₂ continuous_const hcomp 0 rfl
      have h0_zero : ((δ₂ 0 : ℝ) : AddCircle L) = 0 := hq_δ₂ 0
      rw [AddCircle.coe_eq_zero_iff] at h0_zero
      rcases h0_zero with ⟨m₀, hm₀⟩
      refine ⟨m₀, fun τ => ?_⟩
      have hτ := congr_fun hconst τ
      dsimp only [δ₂] at hτ hm₀
      have hmul : m₀ • L = (m₀ : ℝ) * L := zsmul_eq_mul L m₀
      linarith
    obtain ⟨d, hd⟩ := hDeck1
    obtain ⟨m₀, hm₀⟩ := hDeck2
    have hInj_h : Function.Injective h := by
      intro a b hab
      have h1 := hm₀ a
      have h2 := hm₀ b
      rw [hab] at h1
      linarith
    have hd_nat : ∀ (τ : ℝ) (n : ℕ), h (τ + (n : ℝ) * L) = h τ + (n : ℝ) * ((d : ℝ) * L) := by
      intro τ n
      induction n with
      | zero => simp
      | succ n ih =>
        have heq : τ + ((n + 1 : ℕ) : ℝ) * L = (τ + (n : ℝ) * L) + L := by push_cast; ring
        rw [heq, hd, ih]; push_cast; ring
    have hd_int : ∀ (τ : ℝ) (k : ℤ), h (τ + (k : ℝ) * L) = h τ + (k : ℝ) * ((d : ℝ) * L) := by
      intro τ k
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · exact_mod_cast hd_nat τ n
      · have h1 := hd_nat (τ + (-(n : ℤ) : ℝ) * L) n
        have heq : (τ + (-(n : ℤ) : ℝ) * L) + (n : ℝ) * L = τ := by push_cast; ring
        rw [heq] at h1
        push_cast at h1 ⊢
        linarith
    have hd_sq : (d : ℝ) ^ 2 = 1 := by
      have h1 : h (h (0 + L)) = (0 + L) + (m₀ : ℝ) * L := hm₀ (0 + L)
      have h2 : h (h (0 + L)) = h (h 0 + (d : ℝ) * L) := by rw [hd 0]
      rw [hd_int (h 0) d, hm₀ 0] at h2
      have hEqL : (0 + L) + (m₀ : ℝ) * L = (0 + (m₀ : ℝ) * L) + (d : ℝ) * ((d : ℝ) * L) :=
        h1.symm.trans h2
      nlinarith
    have hd_eq1 : d = 1 := by
      have hd_or : (d : ℝ) = 1 ∨ (d : ℝ) = -1 := sq_eq_one_iff.mp hd_sq
      rcases hd_or with hpos | hneg
      · exact_mod_cast hpos
      · exfalso
        let g : ℝ → ℝ := fun τ => h τ - τ
        have hCont_g : ContinuousOn g (Set.Icc 0 L) :=
          (hCont_h.sub continuous_id).continuousOn
        have hg0 : 0 < g 0 := by dsimp [g]; linarith [hh0_mem.1]
        have hgL : g L < 0 := by
          dsimp [g]
          have hL_val := hd 0
          rw [zero_add, hneg] at hL_val
          linarith [hh0_mem.2, hL]
        have h0_mem : (0 : ℝ) ∈ Set.Icc (g L) (g 0) := ⟨le_of_lt hgL, le_of_lt hg0⟩
        obtain ⟨τ_star, _, hτ_star⟩ := intermediate_value_Icc' (le_of_lt hL) hCont_g h0_mem
        have hfix : h τ_star = τ_star := by dsimp [g] at hτ_star; linarith
        have hfix_q : ι_bar (q_L τ_star) = q_L τ_star := by
          rw [← hh_lifts τ_star, hfix]
        exact hFree_ιbar (q_L τ_star) hfix_q
    have hd1 : ∀ τ : ℝ, h (τ + L) = h τ + L := by
      intro τ; simpa [hd_eq1] using hd τ
    have hMono : StrictMono h := by
      intro a b hab
      by_contra hnot
      have hle : h b ≤ h a := le_of_not_gt hnot
      let ψ : ℝ → ℝ := fun t => h ((1 - t) * L + t * b) - h (t * a)
      have hCont_ψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
        ((hCont_h.comp
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const))).sub
          (hCont_h.comp (continuous_id.mul continuous_const))).continuousOn
      have hψ0 : 0 < ψ 0 := by
        dsimp only [ψ]
        have h1 : (1 - (0 : ℝ)) * L + 0 * b = 0 + L := by ring
        have h2 : (0 : ℝ) * a = 0 := by ring
        rw [h1, h2, hd1 0]
        linarith
      have hψ1 : ψ 1 ≤ 0 := by
        dsimp only [ψ]
        have h1 : (1 - (1 : ℝ)) * L + 1 * b = b := by ring
        have h2 : (1 : ℝ) * a = a := by ring
        rw [h1, h2]
        linarith
      obtain ⟨t, ht, ht_eq⟩ :=
        intermediate_value_Icc' (zero_le_one' ℝ) hCont_ψ ⟨hψ1, le_of_lt hψ0⟩
      have harg_eq : (1 - t) * L + t * b = t * a :=
        hInj_h (sub_eq_zero.mp ht_eq)
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · have hpos1 : 0 < t * (b - a) := mul_pos ht_pos (by linarith)
        have hnn2 : 0 ≤ (1 - t) * L := mul_nonneg ht1 (le_of_lt hL)
        linarith
    have hm₀_eq1 : m₀ = 1 := by
      have h_lo : h 0 < h (h 0) := hMono hh0_mem.1
      have h_hi : h (h 0) < h L := hMono hh0_mem.2
      have hhL : h L = h 0 + L := by simpa using hd1 0
      have hhh0 : h (h 0) = (m₀ : ℝ) * L := by simpa using hm₀ 0
      have hm_gt0 : (0 : ℝ) < (m₀ : ℝ) := by nlinarith [hh0_mem.1]
      have hm_lt2 : (m₀ : ℝ) < 2 := by nlinarith [hh0_mem.2]
      have hm_Z0 : 0 < m₀ := by exact_mod_cast hm_gt0
      have hm_Z2 : m₀ < 2 := by exact_mod_cast hm_lt2
      omega
    refine ⟨h, hCont_h, hMono, hh0_mem, hd1, fun τ => ⟨?_, hh_curve τ⟩⟩
    simpa [hm₀_eq1] using hm₀ τ

  have h4 : ∀ (Q : List (ℝ × ℝ)) (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ_par : ℝ × ℝ → ℝ × ℝ) (γ_Q : ℝ → ℝ × ℝ) (hSimple : IsSimplePoly2D Q),
      (∀ q ∈ Q, |q.1| < 1 ∧ |q.2| < 1) →
      ParabolaHomeoData Q tris uTris Φ_par →
      (∀ τ : ℝ, γ_Q (τ + (Q.length : ℝ)) = γ_Q τ) →
      (∀ (m : ℕ), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ_Q ((m : ℝ) + α) =
          (1 - α) • (Q[m % Q.length]'(Nat.mod_lt _ (by have := hSimple.1; omega))) +
            α • (Q[(m % Q.length + 1) % Q.length]'(Nat.mod_lt _ (by have := hSimple.1; omega)))) →
      let L : ℝ := (Q.length : ℝ)
      ∃ (q_in : ℝ → ℝ → ℝ × ℝ) (S_tri : Fin Q.length → Finset ℝ),
        (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
          Continuous (q_in lam) ∧
          ∀ s : ℝ, q_in lam s ∈ closedSquare2 1 \ polyEdgeSet2D Q ∧
            q_in lam (s + L) = q_in lam s) ∧
        (∀ δ : ℝ, 0 < δ →
          ∃ lam₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioc (0 : ℝ) lam₀, ∀ s : ℝ,
            dist (q_in lam s) (γ_Q s) < δ) ∧
        (∀ (m : ℕ), ∀ α ∈ Set.Ioo (0 : ℝ) 1,
          α ∉ S_tri ⟨m % Q.length, Nat.mod_lt _ (by have := hSimple.1; omega)⟩ →
          ∃ (d w : ℝ × ℝ) (lam_τ : ℝ),
            lam_τ ∈ Set.Ioo (0 : ℝ) 1 ∧
            0 < det2D d w ∧
            (∀ ε ∈ Set.Ioo (0 : ℝ) (1 - α),
              γ_Q (((m : ℝ) + α) + ε) = γ_Q ((m : ℝ) + α) + ε • d) ∧
            (∀ lam ∈ Set.Ioc (0 : ℝ) lam_τ,
              q_in lam ((m : ℝ) + α) = γ_Q ((m : ℝ) + α) + lam • w)) := by
    intro Q tris uTris Φ_par γ_Q hSimple hVertSq hPar hγ_per hγ_edge
    let M : ℕ := Q.length
    have hM3 : 3 ≤ M := hSimple.1
    have hM0 : 0 < M := by omega
    have hMZ0 : (0 : ℤ) < (M : ℤ) := by omega
    let L : ℝ := (M : ℝ)
    have hL_pos : 0 < L := by dsimp only [L]; exact_mod_cast hM0
    rcases hPar with ⟨huLen, huUnion, hTrisV, huDet, hBij, hImgEdge, hAff, hBdryAff⟩
    let c : ℕ → ℝ × ℝ := fun m => ((m : ℝ), (m : ℝ) ^ 2)
    let C : List (ℝ × ℝ) := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    have hC_len : C.length = M := List.length_ofFn
    have hC_get : ∀ (m : ℕ) (hm : m < C.length), C[m]'hm = c m := by
      intro m hm; simp [C, parabolaPoly, c]
    have hC_mem : ∀ p : ℝ × ℝ, p ∈ C ↔ ∃ m : Fin M, p = c m.val := by
      intro p; simp [C, parabolaPoly, c, eq_comm]
    have hc_convC : ∀ m < M, c m ∈ convC := fun m hm =>
      subset_convexHull ℝ {p | p ∈ C} ((hC_mem (c m)).mpr ⟨⟨m, hm⟩, rfl⟩)
    have hConv_convC : Convex ℝ convC := convex_convexHull ℝ _
    let f_edge : Fin M → ℝ × ℝ → ℝ := fun i p =>
      det2D (c ((i.val + 1) % M) - c i.val) (p - c i.val)
    have hf_sum : ∀ (i : Fin M) {ι : Type} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ × ℝ),
        ∑ x ∈ S, w x = 1 →
        f_edge i (∑ x ∈ S, w x • g x) = ∑ x ∈ S, w x * f_edge i (g x) := by
      intro i ι S w g hw
      let d_p := c ((i.val + 1) % M) - c i.val
      let L_lin : (ℝ × ℝ) →ₗ[ℝ] ℝ := {
        toFun := fun p => det2D d_p p
        map_add' := fun p q => by dsimp [det2D]; ring
        map_smul' := fun r p => by dsimp [det2D]; ring
      }
      have hf_eq : ∀ p : ℝ × ℝ, f_edge i p = L_lin p - L_lin (c i.val) := by
        intro p
        change det2D d_p (p - c i.val) = det2D d_p p - det2D d_p (c i.val)
        dsimp [det2D]; ring
      rw [hf_eq, map_sum]
      have h1 : L_lin (c i.val) = ∑ x ∈ S, w x * L_lin (c i.val) := by
        rw [← Finset.sum_mul, hw, one_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_eq_mul, hf_eq]
      ring
    have hf_sum_id : ∀ (i : Fin M) (S : Finset (ℝ × ℝ)) (w : (ℝ × ℝ) → ℝ),
        ∑ y ∈ S, w y = 1 →
        f_edge i (∑ y ∈ S, w y • y) = ∑ y ∈ S, w y * f_edge i y :=
      fun i S w hw => hf_sum i S w (fun y => y) hw
    have hf_comb2 : ∀ (i : Fin M) (a b : ℝ) (x y : ℝ × ℝ),
        a + b = 1 → f_edge i (a • x + b • y) = a * f_edge i x + b * f_edge i y := by
      intro i a b x y hab
      have hb : b = 1 - a := by linarith
      subst hb
      dsimp [f_edge, det2D]
      ring
    have hf_vert : ∀ i : Fin M,
        f_edge i (c i.val) = 0 ∧
        f_edge i (c ((i.val + 1) % M)) = 0 ∧
        (∀ m : Fin M, 0 ≤ f_edge i (c m.val)) ∧
        (∀ m : Fin M, f_edge i (c m.val) = 0 → m.val = i.val ∨ m.val = (i.val + 1) % M) ∧
        (∃ m₀ : Fin M, 0 < f_edge i (c m₀.val)) := by
      intro i
      refine ⟨by dsimp [f_edge, det2D]; ring, by dsimp [f_edge, det2D]; ring, ?_, ?_, ?_⟩
      · intro m
        by_cases hlt : i.val + 1 < M
        · have hmod : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt hlt
          have hval : f_edge i (c m.val) =
              ((m.val : ℝ) - (i.val : ℝ)) * ((m.val : ℝ) - (i.val : ℝ) - 1) := by
            dsimp [f_edge, det2D, c]; rw [hmod]; push_cast; ring
          rw [hval]
          by_cases hm : m.val ≤ i.val
          · have hle : (m.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hm
            nlinarith
          · have hge : (i.val : ℝ) + 1 ≤ (m.val : ℝ) := by
              exact_mod_cast (show i.val + 1 ≤ m.val by omega)
            nlinarith
        · have hi_eq : i.val + 1 = M := by omega
          have hmod : (i.val + 1) % M = 0 := by rw [hi_eq, Nat.mod_self]
          have hval : f_edge i (c m.val) =
              (i.val : ℝ) * (m.val : ℝ) * ((i.val : ℝ) - (m.val : ℝ)) := by
            dsimp [f_edge, det2D, c]; rw [hmod]; push_cast; ring
          rw [hval]
          have hm_le : (m.val : ℝ) ≤ (i.val : ℝ) := by
            exact_mod_cast (show m.val ≤ i.val by omega)
          have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
          have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
          exact mul_nonneg (mul_nonneg hi_nn hm_nn) (by linarith)
      · intro m hzero
        by_cases hlt : i.val + 1 < M
        · have hmod : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt hlt
          have hval : f_edge i (c m.val) =
              ((m.val : ℝ) - (i.val : ℝ)) * ((m.val : ℝ) - (i.val : ℝ) - 1) := by
            dsimp [f_edge, det2D, c]; rw [hmod]; push_cast; ring
          rw [hval] at hzero
          rcases mul_eq_zero.mp hzero with h1 | h2
          · left; exact_mod_cast (show (m.val : ℝ) = (i.val : ℝ) by linarith)
          · right; rw [hmod]
            exact_mod_cast (show (m.val : ℝ) = ((i.val + 1 : ℕ) : ℝ) by push_cast; linarith)
        · have hi_eq : i.val + 1 = M := by omega
          have hmod : (i.val + 1) % M = 0 := by rw [hi_eq, Nat.mod_self]
          have hval : f_edge i (c m.val) =
              (i.val : ℝ) * (m.val : ℝ) * ((i.val : ℝ) - (m.val : ℝ)) := by
            dsimp [f_edge, det2D, c]; rw [hmod]; push_cast; ring
          rw [hval] at hzero
          have hi_ge2 : (2 : ℝ) ≤ (i.val : ℝ) := by
            exact_mod_cast (show 2 ≤ i.val by omega)
          rcases mul_eq_zero.mp hzero with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · linarith
            · right; rw [hmod]; exact_mod_cast h2
          · left; exact_mod_cast (show (m.val : ℝ) = (i.val : ℝ) by linarith)
      · by_cases hlt : i.val + 1 < M
        · have hmod : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt hlt
          by_cases hi0 : i.val = 0
          · refine ⟨⟨2, by omega⟩, ?_⟩
            dsimp [f_edge, det2D, c]; rw [hmod, hi0]; norm_num
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have hval : f_edge i (c 0) = (i.val : ℝ) * ((i.val : ℝ) + 1) := by
              dsimp [f_edge, det2D, c]; rw [hmod]; push_cast; ring
            rw [hval]
            have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by
              exact_mod_cast (show 1 ≤ i.val by omega)
            nlinarith
        · have hi_eq : i.val + 1 = M := by omega
          have hmod : (i.val + 1) % M = 0 := by rw [hi_eq, Nat.mod_self]
          refine ⟨⟨1, by omega⟩, ?_⟩
          have hval : f_edge i (c 1) = (i.val : ℝ) * ((i.val : ℝ) - 1) := by
            dsimp [f_edge, det2D, c]; rw [hmod]; push_cast; ring
          rw [hval]
          have hi2 : (2 : ℝ) ≤ (i.val : ℝ) := by
            exact_mod_cast (show 2 ≤ i.val by omega)
          nlinarith
    have hFinHull_rep : ∀ (S : Finset (ℝ × ℝ)) (z : ℝ × ℝ),
        z ∈ convexHull ℝ (S : Set (ℝ × ℝ)) →
        ∃ w : (ℝ × ℝ) → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = 1 ∧ z = ∑ y ∈ S, w y • y := by
      intro S z hz
      rw [Finset.convexHull_eq] at hz
      rcases hz with ⟨w, hw0, hw1, hwz⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwz
      exact ⟨w, hw0, hw1, by simpa using hwz.symm⟩
    have hf_convC_nonneg : ∀ (i : Fin M), ∀ z ∈ convC, 0 ≤ f_edge i z := by
      intro i z hz
      have hSetEq : {p : ℝ × ℝ | p ∈ C} = ((C.toFinset : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        ext p; simp
      have hz' : z ∈ convexHull ℝ ((C.toFinset : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        rwa [← hSetEq]
      obtain ⟨w, hw0, hw1, rfl⟩ := hFinHull_rep C.toFinset z hz'
      rw [hf_sum_id i C.toFinset w hw1]
      refine Finset.sum_nonneg fun y hy => mul_nonneg (hw0 y hy) ?_
      rcases (hC_mem y).mp (List.mem_toFinset.mp hy) with ⟨m, rfl⟩
      exact (hf_vert i).2.2.1 m
    have hf_convC_zero : ∀ (i : Fin M), ∀ z ∈ convC,
        f_edge i z = 0 → z ∈ segment ℝ (c i.val) (c ((i.val + 1) % M)) := by
      intro i z hz hf0
      have hSetEq : {p : ℝ × ℝ | p ∈ C} = ((C.toFinset : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        ext p; simp
      have hz' : z ∈ convexHull ℝ ((C.toFinset : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        rwa [← hSetEq]
      obtain ⟨w, hw0, hw1, rfl⟩ := hFinHull_rep C.toFinset z hz'
      rw [hf_sum_id i C.toFinset w hw1] at hf0
      have hterm_nn : ∀ y ∈ C.toFinset, 0 ≤ w y * f_edge i y := by
        intro y hy
        rcases (hC_mem y).mp (List.mem_toFinset.mp hy) with ⟨m, rfl⟩
        exact mul_nonneg (hw0 _ hy) ((hf_vert i).2.2.1 m)
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hf0
      let S' := C.toFinset.filter (fun y => w y ≠ 0)
      have hsum1 : ∑ y ∈ S', w y = 1 := by
        rw [← hw1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
        rw [Finset.mem_filter, not_and_or] at hnot
        rcases hnot with h1 | h2
        · exact absurd hy h1
        · exact not_not.mp h2
      have hsum_pt : ∑ y ∈ C.toFinset, w y • y = ∑ y ∈ S', w y • y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
        rw [Finset.mem_filter, not_and_or] at hnot
        rcases hnot with h1 | h2
        · exact absurd hy h1
        · rw [not_not.mp h2, zero_smul]
      rw [hsum_pt]
      refine (convex_segment (c i.val) (c ((i.val + 1) % M))).sum_mem
        (fun y hy => hw0 y (Finset.mem_of_mem_filter y hy)) hsum1 fun y hy => ?_
      have hyC : y ∈ C.toFinset := Finset.mem_of_mem_filter y hy
      have hwy : w y ≠ 0 := (Finset.mem_filter.mp hy).2
      have hfy : f_edge i y = 0 := by
        rcases mul_eq_zero.mp (hterm_zero y hyC) with hwz | hfz
        · exact absurd hwz hwy
        · exact hfz
      rcases (hC_mem y).mp (List.mem_toFinset.mp hyC) with ⟨m, rfl⟩
      rcases (hf_vert i).2.2.2.1 m hfy with hm_i | hm_j
      · rw [hm_i]; exact left_mem_segment ℝ _ _
      · rw [hm_j]; exact right_mem_segment ℝ _ _
    let b_par : ℝ × ℝ := ∑ m : Fin M, (1 / L) • c m.val
    have hinvL_pos : 0 < (1 / L : ℝ) := one_div_pos.mpr hL_pos
    have hinvL_nn : 0 ≤ (1 / L : ℝ) := le_of_lt hinvL_pos
    have hsum_invL : ∑ _m : Fin M, (1 / L : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hL_pos)
    have hb_convC : b_par ∈ convC :=
      hConv_convC.sum_mem (fun _ _ => hinvL_nn) hsum_invL (fun m _ => hc_convC m.val m.isLt)
    have hb_pos : ∀ i : Fin M, 0 < f_edge i b_par := by
      intro i
      dsimp only [b_par]
      rw [hf_sum i Finset.univ (fun _ => 1 / L) (fun m : Fin M => c m.val) hsum_invL]
      obtain ⟨m₀, hm₀⟩ := (hf_vert i).2.2.2.2
      exact Finset.sum_pos'
        (fun m _ => mul_nonneg hinvL_nn ((hf_vert i).2.2.1 m))
        ⟨m₀, Finset.mem_univ m₀, mul_pos hinvL_pos hm₀⟩
    have hComp_tri : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D u) := by
      intro u
      dsimp only [triHull2D]
      exact Set.Finite.isCompact_convexHull ℝ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)).toFinite
    have hListUnionClosedCont :
        ∀ (L_u : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          (∀ u ∈ L_u, ContinuousOn Φ_par (triHull2D u)) →
          IsClosed (⋃ u ∈ L_u, triHull2D u) ∧ ContinuousOn Φ_par (⋃ u ∈ L_u, triHull2D u) := by
      intro L_u hCont_u
      induction L_u with
      | nil => simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
          isClosed_empty, continuousOn_empty, and_self]
      | cons u₀ us ih =>
        obtain ⟨hCl_us, hCont_us⟩ := ih (fun u hu => hCont_u u (List.mem_cons_of_mem u₀ hu))
        have hCl_u0 : IsClosed (triHull2D u₀) := (hComp_tri u₀).isClosed
        have hCont_u0 : ContinuousOn Φ_par (triHull2D u₀) := hCont_u u₀ List.mem_cons_self
        have hEqU : (⋃ u ∈ u₀ :: us, triHull2D u) = triHull2D u₀ ∪ (⋃ u ∈ us, triHull2D u) := by
          ext p; simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, Set.mem_union]
        rw [hEqU]
        exact ⟨hCl_u0.union hCl_us, hCont_u0.union_of_isClosed hCont_us hCl_u0 hCl_us⟩
    have hCont_uTris : ∀ u ∈ uTris, ContinuousOn Φ_par (triHull2D u) := by
      intro u hu
      rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
      have hk_t : k < tris.length := by omega
      obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hEqAff⟩ := hAff ⟨k, hk_t⟩ hk
      let f_aff : ℝ × ℝ → ℝ × ℝ := fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
      have hf_aff_cont : Continuous f_aff :=
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
          continuous_const).prodMk
          (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
            continuous_const)
      exact hf_aff_cont.continuousOn.congr (fun p hp => hEqAff p hp)
    have hContOn_Φ : ContinuousOn Φ_par convC := by
      dsimp only [convC, C, M]
      rw [← huUnion]
      exact (hListUnionClosedCont uTris hCont_uTris).2
    have hComp_convC : IsCompact convC := by
      have hFin : {p : ℝ × ℝ | p ∈ C}.Finite := by
        have hEq : {p : ℝ × ℝ | p ∈ C} = ((C.toFinset : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
          ext p; simp
        rw [hEq]; exact Finset.finite_toSet _
      dsimp only [convC]
      exact Set.Finite.isCompact_convexHull ℝ hFin
    have hk_lt : ∀ n : ℤ, (n % (M : ℤ)).toNat < M := by
      intro n
      have h0 : 0 ≤ n % (M : ℤ) := Int.emod_nonneg n (by omega)
      have h1 : n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos n hMZ0
      omega
    let γ_par : ℝ → ℝ × ℝ := fun s =>
      let n : ℤ := Int.floor s
      let θ : ℝ := s - (n : ℝ)
      let k : ℕ := (n % (M : ℤ)).toNat
      (1 - θ) • c k + θ • c ((k + 1) % M)
    have hParIntIcc : ∀ (n : ℤ), ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        let k : ℕ := (n % (M : ℤ)).toNat
        γ_par ((n : ℝ) + θ) = (1 - θ) • c k + θ • c ((k + 1) % M) := by
      intro n θ hθ
      rcases lt_or_eq_of_le hθ.2 with hlt | rfl
      · have hfl : Int.floor ((n : ℝ) + θ) = n := by
          rw [Int.floor_eq_iff]; exact ⟨by linarith [hθ.1], by linarith⟩
        dsimp only [γ_par]; simp only [hfl, add_sub_cancel_left]
      · have hfl : Int.floor ((n : ℝ) + 1) = n + 1 := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        dsimp only [γ_par]
        have hsub : (n : ℝ) + 1 - ((Int.floor ((n : ℝ) + 1) : ℤ) : ℝ) = 0 := by
          rw [hfl]; push_cast; ring
        have hk_int : (((n % (M : ℤ)).toNat : ℕ) : ℤ) = n % (M : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
        have hnext_idx : ((Int.floor ((n : ℝ) + 1) % (M : ℤ)).toNat) =
            ((n % (M : ℤ)).toNat + 1) % M := by
          rw [hfl]
          have hmodZ : (n + 1) % (M : ℤ) = ((((n % (M : ℤ)).toNat + 1) % M : ℕ) : ℤ) := by
            rw [Int.add_emod, ← hk_int]
            have h1M : (1 : ℤ) % (M : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
            rw [h1M]
            exact_mod_cast (rfl : ((n % (M : ℤ)).toNat + 1) % M = ((n % (M : ℤ)).toNat + 1) % M)
          rw [hmodZ, Int.toNat_natCast]
        simp only [hsub, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, hnext_idx]
    have hCont_γpar : Continuous γ_par := by
      rw [continuous_iff_continuousAt]
      intro s₀
      let n₀ : ℤ := Int.floor s₀
      let I₁ : Set ℝ := Set.Icc ((n₀ - 1 : ℤ) : ℝ) (n₀ : ℝ)
      let I₂ : Set ℝ := Set.Icc (n₀ : ℝ) ((n₀ + 1 : ℤ) : ℝ)
      have hCont₁ : ContinuousOn γ_par I₁ := by
        let k₁ := ((n₀ - 1) % (M : ℤ)).toNat
        let f₁ : ℝ → ℝ × ℝ := fun s =>
          (1 - (s - ((n₀ - 1 : ℤ) : ℝ))) • c k₁ + (s - ((n₀ - 1 : ℤ) : ℝ)) • c ((k₁ + 1) % M)
        have hf₁_cont : Continuous f₁ :=
          ((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)
        refine hf₁_cont.continuousOn.congr fun s hs => ?_
        have hθ : s - ((n₀ - 1 : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hs with ⟨h1, h2⟩; push_cast at h1 ⊢; exact ⟨by linarith, by linarith⟩
        have heq : s = ((n₀ - 1 : ℤ) : ℝ) + (s - ((n₀ - 1 : ℤ) : ℝ)) := by ring
        conv_lhs => rw [heq]
        exact hParIntIcc (n₀ - 1) (s - ((n₀ - 1 : ℤ) : ℝ)) hθ
      have hCont₂ : ContinuousOn γ_par I₂ := by
        let k₂ := (n₀ % (M : ℤ)).toNat
        let f₂ : ℝ → ℝ × ℝ := fun s =>
          (1 - (s - (n₀ : ℝ))) • c k₂ + (s - (n₀ : ℝ)) • c ((k₂ + 1) % M)
        have hf₂_cont : Continuous f₂ :=
          ((continuous_const.sub (continuous_id.sub continuous_const)).smul continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)
        refine hf₂_cont.continuousOn.congr fun s hs => ?_
        have hθ : s - (n₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hs with ⟨h1, h2⟩; push_cast at h2; exact ⟨by linarith, by linarith⟩
        have heq : s = (n₀ : ℝ) + (s - (n₀ : ℝ)) := by ring
        conv_lhs => rw [heq]
        exact hParIntIcc n₀ (s - (n₀ : ℝ)) hθ
      have hContU := hCont₁.union_of_isClosed hCont₂ isClosed_Icc isClosed_Icc
      rw [Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)] at hContU
      refine hContU.continuousAt (Icc_mem_nhds ?_ ?_)
      · have := Int.floor_le s₀; push_cast; linarith
      · have := Int.lt_floor_add_one s₀; push_cast; linarith
    have hγpar_per : ∀ s : ℝ, γ_par (s + L) = γ_par s := by
      intro s
      dsimp only [γ_par, L]
      have hfl : Int.floor (s + (M : ℝ)) = Int.floor s + (M : ℤ) := Int.floor_add_natCast s M
      have hsub : s + (M : ℝ) - ((Int.floor (s + (M : ℝ)) : ℤ) : ℝ) = s - (Int.floor s : ℝ) := by
        rw [hfl]; push_cast; ring
      have hmod : (Int.floor (s + (M : ℝ)) % (M : ℤ)).toNat = (Int.floor s % (M : ℤ)).toNat := by
        rw [hfl, Int.add_emod_right]
      simp only [hsub, hmod]
    have hγpar_convC : ∀ s : ℝ, γ_par s ∈ convC := by
      intro s
      let n := Int.floor s
      let θ := s - (n : ℝ)
      let k := (n % (M : ℤ)).toNat
      have hθ0 : 0 ≤ θ := by dsimp only [θ, n]; linarith [Int.floor_le s]
      have hθ1 : θ ≤ 1 := by dsimp only [θ, n]; linarith [Int.lt_floor_add_one s]
      exact hConv_convC (hc_convC k (hk_lt n)) (hc_convC ((k + 1) % M) (Nat.mod_lt _ hM0))
        (by linarith) hθ0 (by ring)
    have hγQ_nat : ∀ (s : ℝ) (n : ℕ), γ_Q (s + (n : ℝ) * L) = γ_Q s := by
      intro s n
      induction n with
      | zero => simp
      | succ n ih =>
        have heq : s + ((n + 1 : ℕ) : ℝ) * L = (s + (n : ℝ) * L) + L := by push_cast; ring
        rw [heq, hγ_per, ih]
    have hγQ_int : ∀ (s : ℝ) (z : ℤ), γ_Q (s + (z : ℝ) * L) = γ_Q s := by
      intro s z
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · exact_mod_cast hγQ_nat s n
      · have h1 := hγQ_nat (s + (-(n : ℤ) : ℝ) * L) n
        have heq : (s + (-(n : ℤ) : ℝ) * L) + (n : ℝ) * L = s := by push_cast; ring
        rw [heq] at h1
        push_cast at h1 ⊢
        exact h1.symm
    have hΦ_γpar : ∀ s : ℝ, Φ_par (γ_par s) = γ_Q s := by
      intro s
      let n : ℤ := Int.floor s
      let θ : ℝ := s - (n : ℝ)
      let k : ℕ := (n % (M : ℤ)).toNat
      have hk : k < M := hk_lt n
      have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp only [θ, n]; linarith [Int.floor_le s],
         by dsimp only [θ, n]; linarith [Int.lt_floor_add_one s]⟩
      have h1 := hBdryAff ⟨k, hk⟩ θ hθ_Icc
      have hk_Z : (k : ℤ) = n % (M : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
      have hn_div : n = (k : ℤ) + (n / (M : ℤ)) * (M : ℤ) := by
        rw [Int.emod_def] at hk_Z
        linarith
      have hs_eq : s = ((k : ℝ) + θ) + ((n / (M : ℤ) : ℤ) : ℝ) * L := by
        have hn_R : (n : ℝ) = (k : ℝ) + ((n / (M : ℤ) : ℤ) : ℝ) * L := by
          dsimp only [L]; exact_mod_cast hn_div
        dsimp only [θ]; linarith
      have hγQ_s : γ_Q s = (1 - θ) • (Q[k]'hk) + θ • (Q[(k + 1) % M]'(Nat.mod_lt _ hM0)) := by
        conv_lhs => rw [hs_eq]
        rw [hγQ_int ((k : ℝ) + θ) (n / (M : ℤ))]
        have hedge := hγ_edge k θ hθ_Icc
        dsimp only [M] at hk ⊢
        simpa only [Nat.mod_eq_of_lt hk] using hedge
      rw [hγQ_s]
      exact h1
    let u_ray : ℝ → ℝ → ℝ × ℝ := fun lam s => (1 - lam) • γ_par s + lam • b_par
    let q_in : ℝ → ℝ → ℝ × ℝ := fun lam s => Φ_par (u_ray lam s)
    have hu_convC : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ, u_ray lam s ∈ convC := by
      intro lam hlam s
      exact hConv_convC (hγpar_convC s) hb_convC (by linarith [hlam.2]) hlam.1 (by ring)
    have hConv_sq : Convex ℝ (closedSquare2 1) := by
      intro x hx y hy a b ha hb hab
      constructor
      · calc |(a • x + b • y).1| = |a * x.1 + b * y.1| := rfl
          _ ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
          _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
              (mul_le_mul_of_nonneg_left hy.1 hb)
          _ = 1 := by linarith
      · calc |(a • x + b • y).2| = |a * x.2 + b * y.2| := rfl
          _ ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
          _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
              (mul_le_mul_of_nonneg_left hy.2 hb)
          _ = 1 := by linarith
    have hD_sub_sq : D ⊆ closedSquare2 1 := by
      intro p hp
      simp only [D, Set.mem_iUnion] at hp
      rcases hp with ⟨t, ht, hpt⟩
      obtain ⟨h1, h2, h3, _⟩ := hTrisV t ht
      refine convexHull_min ?_ hConv_sq hpt
      rintro v (rfl | rfl | rfl)
      · exact ⟨le_of_lt (hVertSq _ h1).1, le_of_lt (hVertSq _ h1).2⟩
      · exact ⟨le_of_lt (hVertSq _ h2).1, le_of_lt (hVertSq _ h2).2⟩
      · exact ⟨le_of_lt (hVertSq _ h3).1, le_of_lt (hVertSq _ h3).2⟩
    have hEdgeC_sub_convC : polyEdgeSet2D C ⊆ convC := by
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi_seg⟩
      let iv : ℕ := i.val
      have hi : iv < M := by dsimp [iv]; rw [← hC_len]; exact i.isLt
      have hj : (iv + 1) % C.length < M := by
        rw [hC_len]; exact Nat.mod_lt _ hM0
      rw [hC_get i.val i.isLt, hC_get ((i.val + 1) % C.length) (Nat.mod_lt _ (by omega))] at hi_seg
      exact hConv_convC.segment_subset (hc_convC iv hi) (hc_convC _ hj) hi_seg
    have hqin_global : ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
        Continuous (q_in lam) ∧
        ∀ s : ℝ, q_in lam s ∈ closedSquare2 1 \ polyEdgeSet2D Q ∧
          q_in lam (s + L) = q_in lam s := by
      intro lam hlam
      have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hlam.1, hlam.2⟩
      refine ⟨?_, fun s => ⟨⟨?_, ?_⟩, ?_⟩⟩
      · have hCont_uray : Continuous (u_ray lam) := by
          change Continuous (fun s : ℝ => (1 - lam) • γ_par s + lam • b_par)
          exact ((continuous_const : Continuous (fun _ : ℝ => (1 - lam))).smul hCont_γpar).add
            (continuous_const : Continuous (fun _ : ℝ => lam • b_par))
        exact hContOn_Φ.comp_continuous hCont_uray (hu_convC lam hlam_Icc)
      · exact hD_sub_sq (hBij.mapsTo (hu_convC lam hlam_Icc s))
      · intro hmemQ
        rw [← hImgEdge] at hmemQ
        rcases hmemQ with ⟨z, hz_edge, hz_eq⟩
        have hu_eq_z : u_ray lam s = z :=
          hBij.injOn (hu_convC lam hlam_Icc s) (hEdgeC_sub_convC hz_edge) hz_eq.symm
        rcases Set.mem_iUnion.mp hz_edge with ⟨iC, hi_seg⟩
        let ivC : ℕ := iC.val
        have hi : ivC < M := by dsimp [ivC]; rw [← hC_len]; exact iC.isLt
        let i : Fin M := ⟨ivC, hi⟩
        have hjC_eq : (iC.val + 1) % (parabolaPoly Q.length).length = (ivC + 1) % M := by
          change (ivC + 1) % C.length = (ivC + 1) % M
          rw [hC_len]
        rw [hC_get iC.val iC.isLt,
            hC_get ((iC.val + 1) % (parabolaPoly Q.length).length) (Nat.mod_lt _ (by omega)),
            hjC_eq] at hi_seg
        rw [segment_eq_image] at hi_seg
        rcases hi_seg with ⟨θ, _, hθ_eq⟩
        have hfz_zero : f_edge i z = 0 := by
          rw [← hθ_eq, hf_comb2 i (1 - θ) θ _ _ (by ring),
              (hf_vert i).1, (hf_vert i).2.1]
          ring
        have hfu_pos : 0 < f_edge i (u_ray lam s) := by
          dsimp only [u_ray]
          rw [hf_comb2 i (1 - lam) lam _ _ (by ring)]
          have h1 : 0 ≤ (1 - lam) * f_edge i (γ_par s) :=
            mul_nonneg (by linarith [hlam.2]) (hf_convC_nonneg i _ (hγpar_convC s))
          have h2 : 0 < lam * f_edge i b_par := mul_pos hlam.1 (hb_pos i)
          linarith
        rw [hu_eq_z, hfz_zero] at hfu_pos
        exact lt_irrefl 0 hfu_pos
      · dsimp only [q_in, u_ray]
        rw [hγpar_per s]
    have hUnif : ∀ δ : ℝ, 0 < δ →
        ∃ lam₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioc (0 : ℝ) lam₀, ∀ s : ℝ,
          dist (q_in lam s) (γ_Q s) < δ := by
      have hUC : UniformContinuousOn Φ_par convC :=
        hComp_convC.uniformContinuousOn_of_continuous hContOn_Φ
      obtain ⟨p_max, _, hp_max⟩ :=
        hComp_convC.exists_isMaxOn ⟨b_par, hb_convC⟩
          (continuous_const.sub continuous_id).norm.continuousOn
      have hp_max' : ∀ p ∈ convC, ‖b_par - p‖ ≤ ‖b_par - p_max‖ := isMaxOn_iff.mp hp_max
      let R_par : ℝ := ‖b_par - p_max‖
      have hR_nn : 0 ≤ R_par := norm_nonneg _
      intro δ hδ
      obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hUC δ hδ
      let lam₀ : ℝ := min (1 / 2) (η / (2 * (R_par + 1)))
      have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (div_pos hη_pos (by linarith))
      have hlam₀_lt1 : lam₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨lam₀, ⟨hlam₀_pos, hlam₀_lt1⟩, fun lam hlam s => ?_⟩
      have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hlam.1, le_trans hlam.2 (le_of_lt hlam₀_lt1)⟩
      rw [← hΦ_γpar s]
      refine hη (u_ray lam s) (hu_convC lam hlam_Icc s) (γ_par s) (hγpar_convC s) ?_
      have hdist_eq : dist (u_ray lam s) (γ_par s) = lam * ‖b_par - γ_par s‖ := by
        rw [dist_eq_norm]
        have hsub : u_ray lam s - γ_par s = lam • (b_par - γ_par s) := by
          dsimp only [u_ray]; ext <;> dsimp <;> ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hlam.1)]
      rw [hdist_eq]
      have hle1 : lam * ‖b_par - γ_par s‖ ≤ lam₀ * R_par :=
        mul_le_mul hlam.2 (hp_max' _ (hγpar_convC s)) (norm_nonneg _) (le_of_lt hlam₀_pos)
      have hle2 : lam₀ ≤ η / (2 * (R_par + 1)) := min_le_right _ _
      have hlt_η : (η / (2 * (R_par + 1))) * R_par < η := by
        have hden_pos : 0 < 2 * (R_par + 1) := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith
      calc lam * ‖b_par - γ_par s‖ ≤ lam₀ * R_par := hle1
        _ ≤ (η / (2 * (R_par + 1))) * R_par := mul_le_mul_of_nonneg_right hle2 hR_nn
        _ < η := hlt_η
    let V_uTris : Finset (ℝ × ℝ) :=
      uTris.toFinset.biUnion (fun u => ({u.1, u.2.1, u.2.2} : Finset (ℝ × ℝ)))
    let S_tri : Fin M → Finset ℝ := fun i =>
      let j : ℕ := (i.val + 1) % M
      V_uTris.image (fun v => (v.1 - (i.val : ℝ)) / ((j : ℝ) - (i.val : ℝ)))
    refine ⟨q_in, S_tri, hqin_global, hUnif, ?_⟩
    intro m α hα hnot_Stri
    let i : Fin M := ⟨m % M, Nat.mod_lt _ hM0⟩
    let j : ℕ := (i.val + 1) % M
    have hj_lt : j < M := Nat.mod_lt _ hM0
    have hij_ne : j ≠ i.val := by
      by_cases hlt : i.val + 1 < M
      · dsimp [j]; rw [Nat.mod_eq_of_lt hlt]; omega
      · have hi_eq : i.val + 1 = M := by omega
        dsimp [j]; rw [hi_eq, Nat.mod_self]; omega
    have hij_sub_ne : (j : ℝ) - (i.val : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hij_ne)
    let τ : ℝ := (m : ℝ) + α
    let p₀ : ℝ × ℝ := (1 - α) • c i.val + α • c j
    have hγpar_τ : γ_par τ = p₀ := by
      have h := hParIntIcc (m : ℤ) α ⟨le_of_lt hα.1, le_of_lt hα.2⟩
      have hm_idx : (((m : ℤ) % (M : ℤ)).toNat) = i.val := by
        have h1 : (m : ℤ) % (M : ℤ) = (i.val : ℤ) := by simp [i]
        rw [h1, Int.toNat_natCast]
      simpa only [Int.cast_natCast, hm_idx] using h
    have hp₀_not_V : p₀ ∉ V_uTris := by
      intro hmem
      apply hnot_Stri
      dsimp only [S_tri]
      refine Finset.mem_image.mpr ⟨p₀, hmem, ?_⟩
      have hp₀_1 : p₀.1 - (i.val : ℝ) = α * ((j : ℝ) - (i.val : ℝ)) := by
        dsimp [p₀, c]; ring
      rw [hp₀_1, mul_div_cancel_right₀ α hij_sub_ne]
    let d : ℝ × ℝ := (Q[j]'hj_lt) - (Q[i.val]'i.isLt)
    have hγQ_fwd : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 - α), γ_Q (τ + ε) = γ_Q τ + ε • d := by
      intro ε hε
      have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
      have hαε_Icc : α + ε ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hα.1, hε.1], by linarith [hε.2]⟩
      have h1 := hγ_edge m α hα_Icc
      have h2 := hγ_edge m (α + ε) hαε_Icc
      have hτ_add : τ + ε = (m : ℝ) + (α + ε) := by dsimp [τ]; ring
      rw [hτ_add, h2]; dsimp only [τ]; rw [h1]
      dsimp only [d, i, j]
      ext <;> dsimp <;> ring
    let uTris_miss := uTris.filter (fun u => decide (p₀ ∉ triHull2D u))
    let K_miss : Set (ℝ × ℝ) := ⋃ u ∈ uTris_miss, triHull2D u
    have hCl_miss : IsClosed K_miss :=
      (hListUnionClosedCont uTris_miss
        (fun u hu => hCont_uTris u (List.mem_of_mem_filter hu))).1
    have hp₀_not_miss : p₀ ∉ K_miss := by
      intro hmem
      simp only [K_miss, Set.mem_iUnion] at hmem
      rcases hmem with ⟨u, hu_f, hp_in⟩
      have hdec := (List.mem_filter.mp hu_f).2
      simp only [decide_eq_true_eq] at hdec
      exact hdec hp_in
    have hu0_eq : u_ray 0 τ = p₀ := by
      dsimp only [u_ray]; rw [hγpar_τ]; simp only [sub_zero, one_smul, zero_smul, add_zero]
    have hCont_rayτ : Continuous (fun lam : ℝ => u_ray lam τ) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hNhds : (fun lam : ℝ => u_ray lam τ) ⁻¹' K_missᶜ ∈ nhds (0 : ℝ) := by
      refine hCont_rayτ.continuousAt.preimage_mem_nhds (hCl_miss.isOpen_compl.mem_nhds ?_)
      rw [Set.mem_compl_iff, hu0_eq]
      exact hp₀_not_miss
    obtain ⟨r₀, hr₀_pos, hBall_r₀⟩ := Metric.mem_nhds_iff.mp hNhds
    let lam_τ : ℝ := min (1 / 2) (r₀ / 2)
    have hlam_τ_pos : 0 < lam_τ := lt_min (by norm_num) (by linarith)
    have hlam_τ_lt1 : lam_τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hInBall : lam_τ ∈ Metric.ball (0 : ℝ) r₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam_τ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hu_not_miss : u_ray lam_τ τ ∉ K_miss := hBall_r₀ hInBall
    have hu_in_union : u_ray lam_τ τ ∈ ⋃ u ∈ uTris, triHull2D u := by
      rw [huUnion]
      exact hu_convC lam_τ ⟨le_of_lt hlam_τ_pos, le_of_lt hlam_τ_lt1⟩ τ
    simp only [Set.mem_iUnion] at hu_in_union
    rcases hu_in_union with ⟨u_k, hu_k_mem, hu_k_ray⟩
    have hp₀_in_uk : p₀ ∈ triHull2D u_k := by
      by_contra hnot
      apply hu_not_miss
      simp only [K_miss, Set.mem_iUnion]
      exact ⟨u_k, List.mem_filter.mpr ⟨hu_k_mem, decide_eq_true hnot⟩, hu_k_ray⟩
    have hray_in_uk : ∀ lam ∈ Set.Ioc (0 : ℝ) lam_τ, u_ray lam τ ∈ triHull2D u_k := by
      intro lam hlam
      let θ : ℝ := lam / lam_τ
      have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hlam.1) (le_of_lt hlam_τ_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hlam_τ_pos).mpr hlam.2
      have hmul : θ * lam_τ = lam := div_mul_cancel₀ lam (ne_of_gt hlam_τ_pos)
      have hcomb : (1 - θ) • p₀ + θ • u_ray lam_τ τ = u_ray lam τ := by
        dsimp only [u_ray]
        rw [hγpar_τ]
        ext
        · dsimp; calc (1 - θ) * p₀.1 + θ * ((1 - lam_τ) * p₀.1 + lam_τ * b_par.1)
              = (1 - θ * lam_τ) * p₀.1 + (θ * lam_τ) * b_par.1 := by ring
            _ = (1 - lam) * p₀.1 + lam * b_par.1 := by rw [hmul]
        · dsimp; calc (1 - θ) * p₀.2 + θ * ((1 - lam_τ) * p₀.2 + lam_τ * b_par.2)
              = (1 - θ * lam_τ) * p₀.2 + (θ * lam_τ) * b_par.2 := by ring
            _ = (1 - lam) * p₀.2 + lam * b_par.2 := by rw [hmul]
      rw [← hcomb]
      exact (convex_convexHull ℝ _) hp₀_in_uk hu_k_ray (by linarith) hθ0 (by ring)
    rcases List.mem_iff_getElem.mp hu_k_mem with ⟨k_idx, hk_u, rfl⟩
    let u_k := uTris[k_idx]'hk_u
    have hk_t : k_idx < tris.length := by omega
    obtain ⟨_, m00, m01, m10, m11, b0, b1, hDet_pos, hEqAff⟩ := hAff ⟨k_idx, hk_t⟩ hk_u
    let L_k : ℝ × ℝ → ℝ × ℝ := fun v => (m00 * v.1 + m01 * v.2, m10 * v.1 + m11 * v.2)
    let w : ℝ × ℝ := L_k (b_par - p₀)
    have hqin_lin : ∀ lam ∈ Set.Ioc (0 : ℝ) lam_τ, q_in lam τ = γ_Q τ + lam • w := by
      intro lam hlam
      have h1 := hEqAff (u_ray lam τ) (hray_in_uk lam hlam)
      have h2 := hEqAff p₀ hp₀_in_uk
      have hγQ_p0 : γ_Q τ = Φ_par p₀ := by rw [← hΦ_γpar τ, hγpar_τ]
      dsimp only [q_in, w, L_k]
      rw [h1, hγQ_p0, h2]
      dsimp only [u_ray]
      rw [hγpar_τ]
      ext <;> dsimp <;> ring
    let s_u : Finset (ℝ × ℝ) := {u_k.1, u_k.2.1, u_k.2.2}
    have hs_u_set : ({u_k.1, u_k.2.1, u_k.2.2} : Set (ℝ × ℝ)) = (s_u : Set (ℝ × ℝ)) := by
      ext x; simp [s_u]
    have hs_u_V : ∀ y ∈ s_u, y ∈ V_uTris := by
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨u_k, List.mem_toFinset.mpr hu_k_mem, hy⟩
    have hs_u_convC : ∀ y ∈ s_u, y ∈ convC := by
      intro y hy
      dsimp only [convC, C, M]
      rw [← huUnion]
      refine Set.mem_iUnion₂.mpr ⟨u_k, hu_k_mem, subset_convexHull ℝ _ ?_⟩
      rwa [hs_u_set]
    have hp₀_hull_su : p₀ ∈ convexHull ℝ (s_u : Set (ℝ × ℝ)) := by
      dsimp only [triHull2D] at hp₀_in_uk
      rwa [← hs_u_set]
    obtain ⟨ν, hν0, hν1, hp₀_sum⟩ := hFinHull_rep s_u p₀ hp₀_hull_su
    have hfp₀_zero : f_edge i p₀ = 0 := by
      dsimp only [p₀]
      rw [hf_comb2 i (1 - α) α _ _ (by ring), (hf_vert i).1, (hf_vert i).2.1]
      ring
    have hν_sum_f : ∑ y ∈ s_u, ν y * f_edge i y = 0 := by
      rw [← hf_sum_id i s_u ν hν1, ← hp₀_sum, hfp₀_zero]
    have hν_term_nn : ∀ y ∈ s_u, 0 ≤ ν y * f_edge i y :=
      fun y hy => mul_nonneg (hν0 y hy) (hf_convC_nonneg i y (hs_u_convC y hy))
    have hν_term_zero := (Finset.sum_eq_zero_iff_of_nonneg hν_term_nn).mp hν_sum_f
    obtain ⟨a₁, ha₁_mem, hν_a₁⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hν1]; exact one_ne_zero)
    have hex_a₂ : ∃ a₂ ∈ s_u, a₂ ≠ a₁ ∧ ν a₂ ≠ 0 := by
      by_contra hall
      have hall' : ∀ y ∈ s_u, y ≠ a₁ → ν y = 0 :=
        fun y hy hne => Classical.byContradiction fun hnz => hall ⟨y, hy, hne, hnz⟩
      have hν_a₁_eq1 : ν a₁ = 1 := by
        rw [← hν1]
        exact (Finset.sum_eq_single a₁ (fun y hy hne => hall' y hy hne)
          (fun hnot => absurd ha₁_mem hnot)).symm
      have hp₀_eq_a₁ : p₀ = a₁ := by
        rw [hp₀_sum, Finset.sum_eq_single a₁
          (fun y hy hne => by rw [hall' y hy hne, zero_smul])
          (fun hnot => absurd ha₁_mem hnot), hν_a₁_eq1, one_smul]
      exact hp₀_not_V (hp₀_eq_a₁ ▸ hs_u_V a₁ ha₁_mem)
    obtain ⟨a₂, ha₂_mem, ha₂_ne, hν_a₂⟩ := hex_a₂
    have ha₁_seg : a₁ ∈ segment ℝ (c i.val) (c j) := by
      refine hf_convC_zero i a₁ (hs_u_convC a₁ ha₁_mem) ?_
      rcases mul_eq_zero.mp (hν_term_zero a₁ ha₁_mem) with h1 | h2
      · exact absurd h1 hν_a₁
      · exact h2
    have ha₂_seg : a₂ ∈ segment ℝ (c i.val) (c j) := by
      refine hf_convC_zero i a₂ (hs_u_convC a₂ ha₂_mem) ?_
      rcases mul_eq_zero.mp (hν_term_zero a₂ ha₂_mem) with h1 | h2
      · exact absurd h1 hν_a₂
      · exact h2
    rw [segment_eq_image] at ha₁_seg ha₂_seg
    rcases ha₁_seg with ⟨β₁, hβ₁_Icc, ha₁_eq⟩
    rcases ha₂_seg with ⟨β₂, hβ₂_Icc, ha₂_eq⟩
    have hβ_ne : β₂ - β₁ ≠ 0 := by
      intro hsub
      have hβ_eq : β₁ = β₂ := by linarith
      apply ha₂_ne
      rw [← ha₁_eq, ← ha₂_eq, hβ_eq]
    have ha₁_uk : a₁ ∈ triHull2D u_k := subset_convexHull ℝ _ (by rw [hs_u_set]; exact ha₁_mem)
    have ha₂_uk : a₂ ∈ triHull2D u_k := subset_convexHull ℝ _ (by rw [hs_u_set]; exact ha₂_mem)
    have hΦ_a₁_aff := hEqAff a₁ ha₁_uk
    have hΦ_a₂_aff := hEqAff a₂ ha₂_uk
    have hΦ_a₁_bdry : Φ_par a₁ = (1 - β₁) • (Q[i.val]'i.isLt) + β₁ • (Q[j]'hj_lt) := by
      rw [← ha₁_eq]
      exact hBdryAff i β₁ hβ₁_Icc
    have hΦ_a₂_bdry : Φ_par a₂ = (1 - β₂) • (Q[i.val]'i.isLt) + β₂ • (Q[j]'hj_lt) := by
      rw [← ha₂_eq]
      exact hBdryAff i β₂ hβ₂_Icc
    have hLk_smul : (β₂ - β₁) • L_k (c j - c i.val) = (β₂ - β₁) • d := by
      have hdiff_aff : Φ_par a₂ - Φ_par a₁ = (β₂ - β₁) • L_k (c j - c i.val) := by
        rw [hΦ_a₂_aff, hΦ_a₁_aff, ← ha₁_eq, ← ha₂_eq]
        dsimp only [L_k]
        ext <;> dsimp <;> ring
      have hdiff_bdry : Φ_par a₂ - Φ_par a₁ = (β₂ - β₁) • d := by
        rw [hΦ_a₂_bdry, hΦ_a₁_bdry]
        dsimp only [d]
        ext <;> dsimp <;> ring
      exact hdiff_aff.symm.trans hdiff_bdry
    have hd_eq_Lk : d = L_k (c j - c i.val) :=
      (smul_right_injective (ℝ × ℝ) hβ_ne hLk_smul).symm
    have hDet_dw_pos : 0 < det2D d w := by
      have hDet_id : det2D d w = (m00 * m11 - m01 * m10) * f_edge i b_par := by
        rw [hd_eq_Lk]
        dsimp only [w, L_k, p₀, f_edge, det2D, j]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hDet_id]
      exact mul_pos hDet_pos (hb_pos i)
    exact ⟨d, w, lam_τ, ⟨hlam_τ_pos, hlam_τ_lt1⟩, hDet_dw_pos, hγQ_fwd, hqin_lin⟩

  intro hWind hMeisters C₀ P_good ι_C hSimple₀ hNodup₀ hSubSq₀ hPgood₀ hCont_ι hMaps_ι hProps_ι L
  obtain ⟨Q, tris, uTris, Φ_par, hQ_len, hSimpleQ, _, hEdgeEq, hVertSqQ, hPgoodQ, hPar⟩ :=
    h1 hWind hMeisters C₀ P_good hSimple₀ hNodup₀ hSubSq₀ hPgood₀
  let M_Q : ℕ := Q.length
  have hMQ3 : 3 ≤ M_Q := hSimpleQ.1
  have hMQ0 : 0 < M_Q := by omega
  have hLQ : (Q.length : ℝ) = L := by dsimp only [L]; exact_mod_cast hQ_len
  have hL_ge3 : (3 : ℝ) ≤ L := by rw [← hLQ]; exact_mod_cast hMQ3
  have hL_pos : 0 < L := by linarith
  obtain ⟨γ_Q, hCompQ, hCont_γ, hγ_propsQ, hSurjQ, hInjQ, hγ_edgeQ⟩ := h2 Q hSimpleQ
  have hComp₀ : IsCompact (polyEdgeSet2D C₀) := hEdgeEq ▸ hCompQ
  have hγ_props₀ : ∀ τ : ℝ, γ_Q τ ∈ polyEdgeSet2D C₀ ∧ γ_Q (τ + L) = γ_Q τ := by
    intro τ
    refine ⟨hEdgeEq ▸ (hγ_propsQ τ).1, ?_⟩
    rw [← hLQ]
    exact (hγ_propsQ τ).2
  have hSurj₀ : polyEdgeSet2D C₀ ⊆ γ_Q '' Set.Ico (0 : ℝ) L := by
    rw [← hEdgeEq, ← hLQ]; exact hSurjQ
  have hInj₀ : Set.InjOn γ_Q (Set.Ico (0 : ℝ) L) := by
    rw [← hLQ]; exact hInjQ
  obtain ⟨h, hCont_h, hMono_h, hh0_mem, hh_per, hh_inv_curve⟩ :=
    h3 L (polyEdgeSet2D C₀) γ_Q ι_C hL_pos hComp₀ hCont_γ hγ_props₀ hSurj₀ hInj₀
      hCont_ι hMaps_ι hProps_ι
  obtain ⟨q_in, S_tri, hqin_Q, hqin_unif, hqin_ray⟩ :=
    h4 Q tris uTris Φ_par γ_Q hSimpleQ hVertSqQ hPar (fun τ => (hγ_propsQ τ).2) hγ_edgeQ
  have hqin_₀ : ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      Continuous (q_in lam) ∧
      ∀ s : ℝ, q_in lam s ∈ closedSquare2 1 \ polyEdgeSet2D C₀ ∧
        q_in lam (s + L) = q_in lam s := by
    intro lam hlam
    obtain ⟨hc_lam, hs_lam⟩ := hqin_Q lam hlam
    refine ⟨hc_lam, fun s => ?_⟩
    obtain ⟨hmem_s, hper_s⟩ := hs_lam s
    rw [hEdgeEq] at hmem_s
    rw [hLQ] at hper_s
    exact ⟨hmem_s, hper_s⟩

  let S_bad : Fin Q.length → Finset ℝ := fun i => Classical.choose (hPgoodQ i)
  have hS_bad : ∀ (i : Fin Q.length), ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad i →
      P_good ((1 - α) • (Q[i.val]'i.isLt) +
        α • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
    fun i => Classical.choose_spec (hPgoodQ i)

  let B₁ : Finset ℝ :=
    (Finset.range (2 * M_Q + 1)).image (fun m : ℕ => (m : ℝ)) ∪
    (Finset.range (2 * M_Q)).biUnion (fun m : ℕ =>
      (S_bad ⟨m % Q.length, Nat.mod_lt _ hMQ0⟩ ∪
       S_tri ⟨m % Q.length, Nat.mod_lt _ hMQ0⟩).image (fun α : ℝ => (m : ℝ) + α))
  let B_all : Set ℝ :=
    ((S_bad ⟨0, hMQ0⟩ ∪ S_tri ⟨0, hMQ0⟩ : Finset ℝ) : Set ℝ) ∪ h ⁻¹' (B₁ : Set ℝ)
  have hFin_Ball : B_all.Finite :=
    (Finset.finite_toSet _).union ((Finset.finite_toSet B₁).preimage hMono_h.injective.injOn)
  obtain ⟨τ₀, hτ₀_Ioo, hτ₀_not_Ball⟩ := ((Set.Ioo_infinite zero_lt_one).sdiff hFin_Ball).nonempty
  have hτ₀_not_bad0 : τ₀ ∉ S_bad ⟨0, hMQ0⟩ :=
    fun hm => hτ₀_not_Ball (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hm)))
  have hτ₀_not_tri0 : τ₀ ∉ S_tri ⟨0, hMQ0⟩ :=
    fun hm => hτ₀_not_Ball (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hm)))
  have hhτ₀_not_B₁ : h τ₀ ∉ B₁ :=
    fun hm => hτ₀_not_Ball (Or.inr hm)

  have hhτ₀_Ioo : h τ₀ ∈ Set.Ioo (0 : ℝ) (2 * L) := by
    have hlo : 0 < h τ₀ := lt_trans hh0_mem.1 (hMono_h hτ₀_Ioo.1)
    have hhi1 : h τ₀ < h L := hMono_h (by linarith [hτ₀_Ioo.2, hL_ge3])
    have hhL : h L = h 0 + L := by simpa only [zero_add] using hh_per 0
    exact ⟨hlo, by linarith [hh0_mem.2]⟩

  let n₁ : ℤ := Int.floor (h τ₀)
  have hn₁_0 : 0 ≤ n₁ := Int.floor_nonneg.mpr (le_of_lt hhτ₀_Ioo.1)
  have hn₁_lt : n₁ < (2 * M_Q : ℤ) := by
    refine Int.floor_lt.mpr ?_
    have h2L : 2 * L = ((2 * M_Q : ℕ) : ℝ) := by
      rw [← hLQ]; dsimp only [M_Q]; push_cast; ring
    exact_mod_cast (h2L ▸ hhτ₀_Ioo.2)
  let m₁ : ℕ := n₁.toNat
  have hm₁_Z : (m₁ : ℤ) = n₁ := Int.toNat_of_nonneg hn₁_0
  have hm₁_lt : m₁ < 2 * M_Q := by omega
  let α₁ : ℝ := h τ₀ - (m₁ : ℝ)
  have hhτ₀_eq : h τ₀ = (m₁ : ℝ) + α₁ := by dsimp only [α₁]; ring
  have hα₁_0 : 0 ≤ α₁ := by
    dsimp only [α₁]
    have : (m₁ : ℝ) = (n₁ : ℝ) := by exact_mod_cast hm₁_Z
    linarith [Int.floor_le (h τ₀)]
  have hα₁_lt1 : α₁ < 1 := by
    dsimp only [α₁]
    have : (m₁ : ℝ) = (n₁ : ℝ) := by exact_mod_cast hm₁_Z
    linarith [Int.lt_floor_add_one (h τ₀)]
  have hα₁_ne0 : α₁ ≠ 0 := by
    intro h0
    apply hhτ₀_not_B₁
    have hh_int : h τ₀ = (m₁ : ℝ) := by rw [hhτ₀_eq, h0, add_zero]
    rw [hh_int]
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨m₁, Finset.mem_range.mpr (by omega), rfl⟩)
  have hα₁_Ioo : α₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hα₁_0 hα₁_ne0.symm, hα₁_lt1⟩
  have hα₁_not_bad : α₁ ∉ S_bad ⟨m₁ % Q.length, Nat.mod_lt _ hMQ0⟩ := by
    intro hmem
    apply hhτ₀_not_B₁
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m₁, Finset.mem_range.mpr hm₁_lt, ?_⟩)
    exact Finset.mem_image.mpr ⟨α₁, Finset.mem_union_left _ hmem, hhτ₀_eq.symm⟩
  have hα₁_not_tri : α₁ ∉ S_tri ⟨m₁ % Q.length, Nat.mod_lt _ hMQ0⟩ := by
    intro hmem
    apply hhτ₀_not_B₁
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m₁, Finset.mem_range.mpr hm₁_lt, ?_⟩)
    exact Finset.mem_image.mpr ⟨α₁, Finset.mem_union_right _ hmem, hhτ₀_eq.symm⟩

  have hGood0 : P_good (γ_Q τ₀) := by
    have h0_eq : τ₀ = ((0 : ℕ) : ℝ) + τ₀ := by simp
    have hγ0 : γ_Q τ₀ =
        (1 - τ₀) • (Q[0]'hMQ0) + τ₀ • (Q[(0 + 1) % Q.length]'(Nat.mod_lt _ hMQ0)) := by
      conv_lhs => rw [h0_eq]
      have h := hγ_edgeQ 0 τ₀ ⟨le_of_lt hτ₀_Ioo.1, le_of_lt hτ₀_Ioo.2⟩
      simpa only [Nat.zero_mod] using h
    rw [hγ0]
    exact hS_bad ⟨0, hMQ0⟩ τ₀ hτ₀_Ioo hτ₀_not_bad0
  have hGood1 : P_good (γ_Q (h τ₀)) := by
    have hγ1 : γ_Q (h τ₀) =
        (1 - α₁) • (Q[m₁ % Q.length]'(Nat.mod_lt _ hMQ0)) +
          α₁ • (Q[(m₁ % Q.length + 1) % Q.length]'(Nat.mod_lt _ hMQ0)) := by
      rw [hhτ₀_eq]
      exact hγ_edgeQ m₁ α₁ ⟨le_of_lt hα₁_Ioo.1, le_of_lt hα₁_Ioo.2⟩
    rw [hγ1]
    exact hS_bad ⟨m₁ % Q.length, Nat.mod_lt _ hMQ0⟩ α₁ hα₁_Ioo hα₁_not_bad

  have h0_mod_tri : τ₀ ∉ S_tri ⟨0 % Q.length, Nat.mod_lt _ hMQ0⟩ := by
    simpa only [Nat.zero_mod] using hτ₀_not_tri0
  obtain ⟨d₀, w₀, lam_τ₀, hlam₀_Ioo, hDet₀, hFwd₀, hLin₀⟩ :=
    hqin_ray 0 τ₀ hτ₀_Ioo h0_mod_tri
  obtain ⟨d₁, w₁, lam_τ₁, hlam₁_Ioo, hDet₁, hFwd₁, hLin₁⟩ :=
    hqin_ray m₁ α₁ hα₁_Ioo hα₁_not_tri

  let ε_edge : ℝ := min (1 - τ₀) (1 - α₁)
  have hε_pos : 0 < ε_edge := lt_min (by linarith [hτ₀_Ioo.2]) (by linarith [hα₁_Ioo.2])
  let lam_lin : ℝ := min lam_τ₀ lam_τ₁
  have hlam_lin_Ioo : lam_lin ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hlam₀_Ioo.1 hlam₁_Ioo.1, lt_of_le_of_lt (min_le_left _ _) hlam₀_Ioo.2⟩

  refine ⟨γ_Q, h, q_in, τ₀, d₀, d₁, w₀, w₁, ε_edge, lam_lin,
    hCont_γ, hγ_props₀, hCont_h, hMono_h, hh_inv_curve,
    hτ₀_Ioo, hhτ₀_Ioo, hGood0, hGood1, hDet₀, hDet₁, hε_pos, ?_, hqin_₀, hqin_unif,
    hlam_lin_Ioo, ?_⟩
  · intro ε hε
    constructor
    · have hε₀ : ε ∈ Set.Ioo (0 : ℝ) (1 - τ₀) :=
        ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      simpa only [Nat.cast_zero, zero_add] using hFwd₀ ε hε₀
    · have hε₁ : ε ∈ Set.Ioo (0 : ℝ) (1 - α₁) :=
        ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
      rw [hhτ₀_eq]
      exact hFwd₁ ε hε₁
  · intro lam hlam
    constructor
    · have hlam₀ : lam ∈ Set.Ioc (0 : ℝ) lam_τ₀ :=
        ⟨hlam.1, le_trans hlam.2 (min_le_left _ _)⟩
      simpa only [Nat.cast_zero, zero_add] using hLin₀ lam hlam₀
    · have hlam₁ : lam ∈ Set.Ioc (0 : ℝ) lam_τ₁ :=
        ⟨hlam.1, le_trans hlam.2 (min_le_right _ _)⟩
      rw [hhτ₀_eq]
      exact hLin₁ lam hlam₁


theorem zh_self_paired_circle_star_det_obstruction : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F₀ : R3 → (Fin V.n → ℝ))
      (cells_F₀ : List PolyCell3)
      (r_loc σ₀ L : ℝ)
      (C₀ : List (ℝ × ℝ))
      (γ_Q : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (q_in : ℝ → ℝ → ℝ × ℝ)
      (τ₀ : ℝ) (d₀ d₁ w₀ w₁ : ℝ × ℝ) (ε_edge lam_lin : ℝ),
      0 < r_loc →
      1 ≤ L →
      (σ₀ = 1 ∨ σ₀ = -1) →
      IsValidZHLoopMan3 M_carr M_bdry V →
      ContinuousOn F₀ (closedCube3 1) →
      Set.MapsTo F₀ (closedCube3 1) V.carrier →
      (∀ H ∈ cells_F₀,
        polyCellSet H ⊆ closedCube3 1 ∧
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F₀ A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) →
      (∀ H ∈ cells_F₀,
        ∀ (A : R3 →ᵃ[ℝ] (Fin V.n → ℝ))
          (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
          Set.EqOn F₀ A (polyCellSet H) →
          t ∈ V.tets →
          F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t) →
          ∀ v ∈ tetFinset t,
            0 < σ₀ * det3Vec
              (V.starGeom v (A.linear (BraidClosure.mkR3 1 0 0)))
              (V.starGeom v (A.linear (BraidClosure.mkR3 0 1 0)))
              (V.starGeom v (A.linear (BraidClosure.mkR3 0 0 1)))) →
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F₀ x₁ = F₀ x₂ → x₁ = x₂) →
      (∀ p ∈ diskSingSet F₀, ∀ q ∈ closedSquare2 1, q ≠ p →
        F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0) →
        2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
        ∀ r₁ : ℝ, 0 < r₁ →
          ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
            |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
            ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F₀ (mkCubePt q' s) = F₀ x₁) →
      polyEdgeSet2D C₀ ⊆ diskSingSet F₀ →
      IsCompact (polyEdgeSet2D C₀) →
      IsCompact (diskSingSet F₀ \ polyEdgeSet2D C₀) →
      Continuous γ_Q →
      (∀ τ : ℝ, γ_Q τ ∈ polyEdgeSet2D C₀ ∧ γ_Q (τ + L) = γ_Q τ) →
      Continuous h →
      StrictMono h →
      (∀ τ : ℝ,
        h (h τ) = τ + L ∧
        γ_Q (h τ) ≠ γ_Q τ ∧
        F₀ (mkCubePt (γ_Q τ) 0) = F₀ (mkCubePt (γ_Q (h τ)) 0)) →
      τ₀ ∈ Set.Ioo (0 : ℝ) 1 →
      h τ₀ ∈ Set.Ioo (0 : ℝ) (2 * L) →
      (∃ H₁ ∈ cells_F₀, mkCubePt (γ_Q τ₀) 0 ∈ interior (polyCellSet H₁)) →
      (∃ H₂ ∈ cells_F₀, mkCubePt (γ_Q (h τ₀)) 0 ∈ interior (polyCellSet H₂)) →
      0 < det2D d₀ w₀ →
      0 < det2D d₁ w₁ →
      0 < ε_edge →
      (∀ ε ∈ Set.Ioo (0 : ℝ) ε_edge,
        γ_Q (τ₀ + ε) = γ_Q τ₀ + ε • d₀ ∧
        γ_Q (h τ₀ + ε) = γ_Q (h τ₀) + ε • d₁) →
      (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
        Continuous (q_in lam) ∧
        ∀ s : ℝ, q_in lam s ∈ closedSquare2 1 \ polyEdgeSet2D C₀ ∧ q_in lam (s + L) = q_in lam s) →
      (∀ δ : ℝ, 0 < δ →
        ∃ lam₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioc (0 : ℝ) lam₀, ∀ s : ℝ,
          dist (q_in lam s) (γ_Q s) < δ) →
      lam_lin ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ lam ∈ Set.Ioc (0 : ℝ) lam_lin,
        q_in lam τ₀ = γ_Q τ₀ + lam • w₀ ∧
        q_in lam (h τ₀) = γ_Q (h τ₀) + lam • w₁) →
      False :=
by
  intro N_base M_carr M_bdry V F₀ cells_F₀ r_loc σ₀ L C₀ γ_Q h q_in τ₀ d₀ d₁ w₀ w₁ ε_edge lam_lin
    hr_pos hL_ge1 _hσ₀ hValid_V hCont_F₀ _hMaps_F₀ hCell_sub hJac hInj_loc hSheet_loc
    hSubSing hCompC₀ hCompOther hCont_γ hγ_props hCont_h hMono_h hh_full
    hτ₀_mem hhτ₀_mem hGood0 hGood1 hDet0 hDet1 hε_pos hγ_lin
    hqin_props hqin_unif hlam_mem hqin_lin
  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMk2 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 2 = 0 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_add : ∀ p q : ℝ × ℝ, mkCubePt (p + q) 0 = mkCubePt p 0 + mkCubePt q 0 := by
    intro p q; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  have hMk_smul : ∀ (c : ℝ) (p : ℝ × ℝ), mkCubePt (c • p) 0 = c • mkCubePt p 0 := by
    intro c p; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  have hMk_of_z0 : ∀ x : R3, x 2 = 0 → mkCubePt (x 0, x 1) 0 = x := by
    intro x hx2; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3, hx2]
  have hMkCube : ∀ {p : ℝ × ℝ}, p ∈ closedSquare2 1 → mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · simp [mkCubePt, BraidClosure.mkR3, hp.1]
    · simp [mkCubePt, BraidClosure.mkR3, hp.2]
    · simp [mkCubePt, BraidClosure.mkR3]
  have hCont_mk : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
    change Continuous (fun p : ℝ × ℝ => WithLp.toLp 2 (fun i : Fin 3 =>
      if i.val = 0 then p.1 else if i.val = 1 then p.2 else (0 : ℝ)))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd
    · simpa using continuous_const
  have hNorm_mk_le : ∀ p q : ℝ × ℝ, ‖mkCubePt p 0 - mkCubePt q 0‖ ≤ 2 * dist p q := by
    intro p q
    have hd1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hd0 : 0 ≤ dist p q := dist_nonneg
    have hnsq : ‖mkCubePt p 0 - mkCubePt q 0‖ ^ 2 =
        ∑ i : Fin 3, ‖(mkCubePt p 0 - mkCubePt q 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt p 0 - mkCubePt q 0)
    rw [Fin.sum_univ_three] at hnsq
    have h0 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 0‖ ^ 2 = |p.1 - q.1| ^ 2 := by
      simp [mkCubePt, BraidClosure.mkR3, Real.norm_eq_abs]
    have h1 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 1‖ ^ 2 = |p.2 - q.2| ^ 2 := by
      simp [mkCubePt, BraidClosure.mkR3, Real.norm_eq_abs]
    have h2 : ‖(mkCubePt p 0 - mkCubePt q 0).ofLp 2‖ ^ 2 = 0 := by
      simp [mkCubePt, BraidClosure.mkR3]
    rw [h0, h1, h2] at hnsq
    have hs1 : |p.1 - q.1| ^ 2 ≤ dist p q ^ 2 := by nlinarith [abs_nonneg (p.1 - q.1)]
    have hs2 : |p.2 - q.2| ^ 2 ≤ dist p q ^ 2 := by nlinarith [abs_nonneg (p.2 - q.2)]
    nlinarith [norm_nonneg (mkCubePt p 0 - mkCubePt q 0)]
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
      nlinarith [abs_nonneg (x i)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    nlinarith [norm_nonneg x]
  have hAff_add : ∀ (A : R3 →ᵃ[ℝ] (Fin V.n → ℝ)) (p v : R3), A (p + v) = A p + A.linear v := by
    intro A p v
    rw [add_comm p v, ← vadd_eq_add, A.map_vadd, vadd_eq_add, add_comm]
  have hScale_lt : ∀ {c R : ℝ} (v : R3), 0 ≤ c → 0 < R → c ≤ R / (2 * (‖v‖ + 1)) → ‖c • v‖ < R := by
    intro c R v hc0 hR hc_le
    have hden : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    have hmul : c * (2 * (‖v‖ + 1)) ≤ R := (le_div_iff₀ hden).mp hc_le
    rw [norm_smul, Real.norm_of_nonneg hc0]
    nlinarith [norm_nonneg v, mul_nonneg hc0 (norm_nonneg v)]
  let linDet : (R3 →ₗ[ℝ] R3) → ℝ := fun M => det3Vec (M e₀) (M e₁) (M e₂)
  let adjSol : (R3 →ₗ[ℝ] R3) → R3 → R3 := fun M y =>
    BraidClosure.mkR3
      (det3Vec y (M e₁) (M e₂))
      (det3Vec (M e₀) y (M e₂))
      (det3Vec (M e₀) (M e₁) y)
  let cramerSol : (R3 →ₗ[ℝ] R3) → R3 → R3 := fun M y => (linDet M)⁻¹ • adjSol M y
  have hDecomp : ∀ u : R3, u = u 0 • e₀ + u 1 • e₁ + u 2 • e₂ := by
    intro u; ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
  have hL_expand : ∀ (M : R3 →ₗ[ℝ] R3) (u : R3), M u = u 0 • M e₀ + u 1 • M e₁ + u 2 • M e₂ := by
    intro M u; conv_lhs => rw [hDecomp u]; simp only [map_add, map_smul]
  have hDet3_lin : ∀ (M : R3 →ₗ[ℝ] R3) (u v w : R3),
      det3Vec (M u) (M v) (M w) = linDet M * det3Vec u v w := by
    intro M u v w
    rw [hL_expand M u, hL_expand M v, hL_expand M w]
    dsimp only [linDet, det3Vec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hDet3_mk : ∀ (d w : ℝ × ℝ) (z : R3),
      det3Vec (mkCubePt d 0) (mkCubePt w 0) z = det2D d w * z 2 := by
    intro d w z
    dsimp only [det3Vec, det2D, mkCubePt, BraidClosure.mkR3]
    simp
    ring
  have hDet3_smul_left : ∀ (c : ℝ) (u v w : R3), det3Vec (c • u) v w = c * det3Vec u v w := by
    intro c u v w
    dsimp only [det3Vec]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hDet3_swap23 : ∀ u v w : R3, det3Vec u w v = - det3Vec u v w := by
    intro u v w
    dsimp only [det3Vec]
    ring
  have hCramer : ∀ (M : R3 →ₗ[ℝ] R3) (y : R3), linDet M ≠ 0 → M (cramerSol M y) = y := by
    intro M y hD
    have hAdj : M (adjSol M y) = (linDet M) • y := by
      rw [hL_expand M (adjSol M y)]
      ext i
      fin_cases i <;> simp [adjSol, BraidClosure.mkR3, linDet, det3Vec] <;> ring
    dsimp only [cramerSol]
    rw [map_smul, hAdj, inv_smul_smul₀ hD]
  
  let K_other : Set (ℝ × ℝ) := diskSingSet F₀ \ polyEdgeSet2D C₀
  have hd_other_ex : ∃ d_other : ℝ, 0 < d_other ∧
      ∀ p ∈ polyEdgeSet2D C₀, ∀ y : ℝ × ℝ,
        y ∉ polyEdgeSet2D C₀ → dist y p < d_other → y ∉ diskSingSet F₀ := by
    by_cases hOther : K_other.Nonempty
    · have hC₀_ne : (polyEdgeSet2D C₀).Nonempty := ⟨γ_Q 0, (hγ_props 0).1⟩
      obtain ⟨⟨p_m, q_m⟩, ⟨hp_m, hq_m⟩, hMin⟩ :=
        (hCompC₀.prod hCompOther).exists_isMinOn (hC₀_ne.prod hOther) continuous_dist.continuousOn
      have hMin' : ∀ pq ∈ polyEdgeSet2D C₀ ×ˢ K_other, dist p_m q_m ≤ dist pq.1 pq.2 :=
        isMinOn_iff.mp hMin
      have hpq_ne : p_m ≠ q_m := by
        intro hEq
        exact hq_m.2 (hEq ▸ hp_m)
      refine ⟨dist p_m q_m, dist_pos.mpr hpq_ne, ?_⟩
      intro p hp y hy_not_C hdist hy_sing
      have hle : dist p_m q_m ≤ dist p y := hMin' (p, y) ⟨hp, ⟨hy_sing, hy_not_C⟩⟩
      rw [dist_comm p y] at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hOther
      refine ⟨1, zero_lt_one, ?_⟩
      intro _ _ y hy_not_C _ hy_sing
      have hy_mem : y ∈ K_other := ⟨hy_sing, hy_not_C⟩
      rw [hOther] at hy_mem
      exact hy_mem
  obtain ⟨d_other, hd_other_pos, hd_other_spec⟩ := hd_other_ex
  
  have hSep_2r : ∀ τ : ℝ, 2 * r_loc ≤ ‖mkCubePt (γ_Q τ) 0 - mkCubePt (γ_Q (h τ)) 0‖ := by
    intro τ
    have hp_sing : γ_Q τ ∈ diskSingSet F₀ := hSubSing (hγ_props τ).1
    have hq_sq : γ_Q (h τ) ∈ closedSquare2 1 := (hSubSing (hγ_props (h τ)).1).1
    exact (hSheet_loc (γ_Q τ) hp_sing (γ_Q (h τ)) hq_sq (hh_full τ).2.1 (hh_full τ).2.2).1
  have hRaw_ex : ∀ τ : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ q' ∈ closedSquare2 1, ‖mkCubePt q' 0 - mkCubePt (γ_Q (h τ)) 0‖ < δ →
        ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt (γ_Q τ) 0‖ < r_loc / 6 ∧
          F₀ x₁ = F₀ (mkCubePt q' 0) := by
    intro τ
    have hp_sing : γ_Q τ ∈ diskSingSet F₀ := hSubSing (hγ_props τ).1
    have hq_sq : γ_Q (h τ) ∈ closedSquare2 1 := (hSubSing (hγ_props (h τ)).1).1
    obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
      (hSheet_loc (γ_Q τ) hp_sing (γ_Q (h τ)) hq_sq (hh_full τ).2.1 (hh_full τ).2.2).2
        (r_loc / 6) (by linarith)
    refine ⟨δ, hδ_pos, ?_⟩
    intro q' hq' hnorm
    obtain ⟨x₁, hx₁_cube, hx₁_dist, hx₁_eq⟩ :=
      hδ_spec q' hq' 0 (by norm_num) hnorm
    exact ⟨x₁, hx₁_cube, hx₁_dist, hx₁_eq.symm⟩
  choose δ_raw hδ_raw_pos hδ_raw_spec using hRaw_ex
  let U_cov : ℝ → Set ℝ := fun τ =>
    {t : ℝ | ‖mkCubePt (γ_Q t) 0 - mkCubePt (γ_Q τ) 0‖ < r_loc / 6 ∧
             ‖mkCubePt (γ_Q (h t)) 0 - mkCubePt (γ_Q (h τ)) 0‖ < δ_raw τ / 2}
  have hOpen_U : ∀ τ : ℝ, IsOpen (U_cov τ) := by
    intro τ
    exact (isOpen_lt (((hCont_mk.comp hCont_γ).sub continuous_const).norm) continuous_const).inter
      (isOpen_lt (((hCont_mk.comp (hCont_γ.comp hCont_h)).sub continuous_const).norm) continuous_const)
  have hSelf_U : ∀ τ : ℝ, τ ∈ U_cov τ := by
    intro τ
    dsimp only [U_cov]
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero]
    exact ⟨by linarith, by linarith [hδ_raw_pos τ]⟩
  obtain ⟨S_cov, hS_cov⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * L))).elim_finite_subcover U_cov hOpen_U
      (fun t _ => Set.mem_iUnion.mpr ⟨t, hSelf_U t⟩)
  let δStar : ℝ := S_cov.toList.foldr (fun τ acc => min (δ_raw τ / 2) acc) r_loc
  have hFold_props : ∀ L_s : List ℝ,
      let v := L_s.foldr (fun τ acc => min (δ_raw τ / 2) acc) r_loc
      0 < v ∧ v ≤ r_loc ∧ ∀ τ ∈ L_s, v ≤ δ_raw τ / 2 := by
    intro L_s
    induction L_s with
    | nil =>
      refine ⟨hr_pos, le_rfl, ?_⟩
      intro _ hmem; cases hmem
    | cons a tl ih =>
      rcases ih with ⟨ih_pos, ih_le, ih_mem⟩
      dsimp only [List.foldr_cons]
      refine ⟨lt_min (by linarith [hδ_raw_pos a]) ih_pos,
        le_trans (min_le_right _ _) ih_le, ?_⟩
      intro τ hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih_mem τ htl)
  obtain ⟨hδStar_pos, hδStar_le_r, hδStar_mem⟩ := hFold_props S_cov.toList
  have hUnif_lift : ∀ t ∈ Set.Icc (0 : ℝ) (2 * L), ∀ q' ∈ closedSquare2 1,
      ‖mkCubePt q' 0 - mkCubePt (γ_Q (h t)) 0‖ < δStar →
      ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt (γ_Q t) 0‖ < r_loc / 3 ∧
        F₀ x₁ = F₀ (mkCubePt q' 0) := by
    intro t ht q' hq' hnorm_q
    obtain ⟨τ, hτ_S, ht_U⟩ := Set.mem_iUnion₂.mp (hS_cov ht)
    have hδ_le : δStar ≤ δ_raw τ / 2 := hδStar_mem τ (Finset.mem_toList.mpr hτ_S)
    have hnorm_τ : ‖mkCubePt q' 0 - mkCubePt (γ_Q (h τ)) 0‖ < δ_raw τ := by
      have htri : ‖mkCubePt q' 0 - mkCubePt (γ_Q (h τ)) 0‖ ≤
          ‖mkCubePt q' 0 - mkCubePt (γ_Q (h t)) 0‖ +
          ‖mkCubePt (γ_Q (h t)) 0 - mkCubePt (γ_Q (h τ)) 0‖ := by
        calc ‖mkCubePt q' 0 - mkCubePt (γ_Q (h τ)) 0‖
            = ‖(mkCubePt q' 0 - mkCubePt (γ_Q (h t)) 0) +
                (mkCubePt (γ_Q (h t)) 0 - mkCubePt (γ_Q (h τ)) 0)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      linarith [ht_U.2]
    obtain ⟨x₁, hx₁_cube, hx₁_dist, hx₁_eq⟩ := hδ_raw_spec τ q' hq' hnorm_τ
    refine ⟨x₁, hx₁_cube, ?_, hx₁_eq⟩
    have htri2 : ‖x₁ - mkCubePt (γ_Q t) 0‖ ≤
        ‖x₁ - mkCubePt (γ_Q τ) 0‖ + ‖mkCubePt (γ_Q τ) 0 - mkCubePt (γ_Q t) 0‖ := by
      calc ‖x₁ - mkCubePt (γ_Q t) 0‖
          = ‖(x₁ - mkCubePt (γ_Q τ) 0) + (mkCubePt (γ_Q τ) 0 - mkCubePt (γ_Q t) 0)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev (mkCubePt (γ_Q τ) 0) (mkCubePt (γ_Q t) 0)] at htri2
    linarith [ht_U.1]
  
  let τ₁ : ℝ := h τ₀
  let pStar : ℝ × ℝ := γ_Q τ₀
  let qStar : ℝ × ℝ := γ_Q τ₁
  obtain ⟨H₁, hH₁_mem, hpStar_int⟩ := hGood0
  obtain ⟨H₂, hH₂_mem, hqStar_int⟩ := hGood1
  obtain ⟨r_H₁, hr_H₁_pos, hBall_H₁_int⟩ := Metric.isOpen_iff.mp isOpen_interior _ hpStar_int
  obtain ⟨r_H₂, hr_H₂_pos, hBall_H₂_int⟩ := Metric.isOpen_iff.mp isOpen_interior _ hqStar_int
  have hBall_H₁ : Metric.ball (mkCubePt pStar 0) r_H₁ ⊆ polyCellSet H₁ :=
    hBall_H₁_int.trans interior_subset
  have hBall_H₂ : Metric.ball (mkCubePt qStar 0) r_H₂ ⊆ polyCellSet H₂ :=
    hBall_H₂_int.trans interior_subset
  have hpStar_H₁ : mkCubePt pStar 0 ∈ polyCellSet H₁ := interior_subset hpStar_int
  have hqStar_H₂ : mkCubePt qStar 0 ∈ polyCellSet H₂ := interior_subset hqStar_int
  obtain ⟨hSub_H₁, ⟨A₁, hEq_A₁⟩, ⟨t₁, ht₁_mem, hSimp_H₁⟩⟩ := hCell_sub H₁ hH₁_mem
  obtain ⟨hSub_H₂, ⟨A₂, hEq_A₂⟩, ⟨t₂, ht₂_mem, hSimp_H₂⟩⟩ := hCell_sub H₂ hH₂_mem
  let yStar : Fin V.n → ℝ := F₀ (mkCubePt pStar 0)
  have hyStar_eq : yStar = F₀ (mkCubePt qStar 0) := (hh_full τ₀).2.2
  have hy₁ : yStar ∈ simplexCarrier V.n (tetFinset t₁) :=
    hSimp_H₁ ⟨mkCubePt pStar 0, hpStar_H₁, rfl⟩
  have hy₂ : yStar ∈ simplexCarrier V.n (tetFinset t₂) := by
    rw [hyStar_eq]
    exact hSimp_H₂ ⟨mkCubePt qStar 0, hqStar_H₂, rfl⟩
  have hv_ex : ∃ vStar : Fin V.n, 0 < yStar vStar := by
    by_contra hAll
    have hZero : ∀ i : Fin V.n, yStar i = 0 :=
      fun i => le_antisymm (not_lt.mp fun hp => hAll ⟨i, hp⟩) (hy₁.1 i)
    have hSum0 : ∑ i : Fin V.n, yStar i = 0 :=
      Finset.sum_eq_zero fun i _ => hZero i
    linarith [hy₁.2.1]
  obtain ⟨vStar, hvStar_pos⟩ := hv_ex
  have hvStar_t₁ : vStar ∈ tetFinset t₁ := by
    by_contra hni
    linarith [hy₁.2.2 vStar hni]
  have hvStar_t₂ : vStar ∈ tetFinset t₂ := by
    by_contra hni
    linarith [hy₂.2.2 vStar hni]
  have hH₁_star : ∀ {x : R3}, x ∈ polyCellSet H₁ → F₀ x ∈ V.closedStar vStar :=
    fun hx => ⟨t₁, ht₁_mem, hvStar_t₁, hSimp_H₁ ⟨_, hx, rfl⟩⟩
  have hH₂_star : ∀ {x : R3}, x ∈ polyCellSet H₂ → F₀ x ∈ V.closedStar vStar :=
    fun hx => ⟨t₂, ht₂_mem, hvStar_t₂, hSimp_H₂ ⟨_, hx, rfl⟩⟩
  have hInj_star : Set.InjOn (V.starGeom vStar) (V.closedStar vStar) :=
    (hValid_V.2.2.2.2.2.1 vStar).2
  let starLin : (Fin V.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := V.starGeom vStar
    map_add' := fun u₁ u₂ => by
      dsimp only [ZHLoopMan3.starGeom]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r u => by
      dsimp only [ZHLoopMan3.starGeom]
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  }
  let L₁ : R3 →ₗ[ℝ] R3 := starLin.comp A₁.linear
  let L₂ : R3 →ₗ[ℝ] R3 := starLin.comp A₂.linear
  have hDet_L₁ : 0 < σ₀ * linDet L₁ :=
    hJac H₁ hH₁_mem A₁ t₁ hEq_A₁ ht₁_mem hSimp_H₁ vStar hvStar_t₁
  have hDet_L₂ : 0 < σ₀ * linDet L₂ :=
    hJac H₂ hH₂_mem A₂ t₂ hEq_A₂ ht₂_mem hSimp_H₂ vStar hvStar_t₂
  have hDet_L₁_ne : linDet L₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDet_L₁; linarith
  have hDet_L₂_ne : linDet L₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDet_L₂; linarith
  let z_vec : R3 := cramerSol L₁ (L₂ (mkCubePt w₁ 0))
  let z'_vec : R3 := cramerSol L₂ (L₁ (mkCubePt w₀ 0))
  have hLz : L₁ z_vec = L₂ (mkCubePt w₁ 0) := hCramer L₁ _ hDet_L₁_ne
  have hLz' : L₂ z'_vec = L₁ (mkCubePt w₀ 0) := hCramer L₂ _ hDet_L₂_ne
  
  let ε_lim₁ : ℝ := min (ε_edge / 2) (r_H₁ / (2 * (‖mkCubePt d₀ 0‖ + 1)))
  let δ_lim₂ : ℝ := min (ε_edge / 2) (r_H₂ / (2 * (‖mkCubePt d₁ 0‖ + 1)))
  have hε_lim₁_pos : 0 < ε_lim₁ :=
    lt_min (by linarith) (div_pos hr_H₁_pos (by linarith [norm_nonneg (mkCubePt d₀ 0)]))
  have hδ_lim₂_pos : 0 < δ_lim₂ :=
    lt_min (by linarith) (div_pos hr_H₂_pos (by linarith [norm_nonneg (mkCubePt d₁ 0)]))
  obtain ⟨δ_h, hδ_h_pos, hδ_h_spec⟩ :=
    Metric.continuousAt_iff.mp (hCont_h.continuousAt (x := τ₀)) δ_lim₂ hδ_lim₂_pos
  let ε₀ : ℝ := min (ε_lim₁ / 2) (δ_h / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hε₀_lt_lim : ε₀ < ε_lim₁ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) ε_edge :=
    ⟨hε₀_pos, lt_of_lt_of_le hε₀_lt_lim (le_trans (min_le_left _ _) (by linarith))⟩
  let Δ₀ : ℝ := h (τ₀ + ε₀) - h τ₀
  have hΔ₀_pos : 0 < Δ₀ := by
    dsimp only [Δ₀]
    linarith [hMono_h (show τ₀ < τ₀ + ε₀ by linarith)]
  have hΔ₀_lt_lim : Δ₀ < δ_lim₂ := by
    have hdist_in : dist (τ₀ + ε₀) τ₀ < δ_h := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hdist_out : dist (h (τ₀ + ε₀)) (h τ₀) < δ_lim₂ := hδ_h_spec hdist_in
    rwa [Real.dist_eq, abs_of_pos hΔ₀_pos] at hdist_out
  have hΔ₀_mem : Δ₀ ∈ Set.Ioo (0 : ℝ) ε_edge :=
    ⟨hΔ₀_pos, lt_of_lt_of_le hΔ₀_lt_lim (le_trans (min_le_left _ _) (by linarith))⟩
  have hPt_ε₀_H₁ : mkCubePt pStar 0 + ε₀ • mkCubePt d₀ 0 ∈ polyCellSet H₁ := by
    apply hBall_H₁
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hScale_lt (mkCubePt d₀ 0) (le_of_lt hε₀_pos) hr_H₁_pos
      (le_trans (le_of_lt hε₀_lt_lim) (min_le_right _ _))
  have hPt_Δ₀_H₂ : mkCubePt qStar 0 + Δ₀ • mkCubePt d₁ 0 ∈ polyCellSet H₂ := by
    apply hBall_H₂
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hScale_lt (mkCubePt d₁ 0) (le_of_lt hΔ₀_pos) hr_H₂_pos
      (le_trans (le_of_lt hΔ₀_lt_lim) (min_le_right _ _))
  have hF_ε₀_eq : A₁ (mkCubePt pStar 0) + ε₀ • A₁.linear (mkCubePt d₀ 0) =
      A₂ (mkCubePt qStar 0) + Δ₀ • A₂.linear (mkCubePt d₁ 0) := by
    have hγ0 : mkCubePt (γ_Q (τ₀ + ε₀)) 0 = mkCubePt pStar 0 + ε₀ • mkCubePt d₀ 0 := by
      rw [(hγ_lin ε₀ hε₀_mem).1, hMk_add, hMk_smul]
    have hh_add : h (τ₀ + ε₀) = τ₁ + Δ₀ := by dsimp only [τ₁, Δ₀]; ring
    have hγ1 : mkCubePt (γ_Q (h (τ₀ + ε₀))) 0 = mkCubePt qStar 0 + Δ₀ • mkCubePt d₁ 0 := by
      rw [hh_add, (hγ_lin Δ₀ hΔ₀_mem).2, hMk_add, hMk_smul]
    have hFeq : F₀ (mkCubePt pStar 0 + ε₀ • mkCubePt d₀ 0) =
        F₀ (mkCubePt qStar 0 + Δ₀ • mkCubePt d₁ 0) := by
      rw [← hγ0, ← hγ1]
      exact (hh_full (τ₀ + ε₀)).2.2
    rw [hEq_A₁ hPt_ε₀_H₁, hEq_A₂ hPt_Δ₀_H₂, hAff_add, hAff_add, map_smul, map_smul] at hFeq
    exact hFeq
  have hBase_A : A₁ (mkCubePt pStar 0) = A₂ (mkCubePt qStar 0) := by
    rw [← hEq_A₁ hpStar_H₁, ← hEq_A₂ hqStar_H₂]
    exact hyStar_eq
  rw [hBase_A] at hF_ε₀_eq
  have hLin_smul_eq : ε₀ • L₁ (mkCubePt d₀ 0) = Δ₀ • L₂ (mkCubePt d₁ 0) := by
    have hA_lin := add_left_cancel hF_ε₀_eq
    have hS := congrArg starLin hA_lin
    simpa only [map_smul, L₁, L₂, LinearMap.comp_apply] using hS
  let κ : ℝ := Δ₀ / ε₀
  have hκ_pos : 0 < κ := div_pos hΔ₀_pos hε₀_pos
  have hTan_align : L₁ (mkCubePt d₀ 0) = κ • L₂ (mkCubePt d₁ 0) := by
    have hS := congrArg (ε₀⁻¹ • ·) hLin_smul_eq
    rw [inv_smul_smul₀ (ne_of_gt hε₀_pos), smul_smul] at hS
    have hmul : ε₀⁻¹ * Δ₀ = κ := by dsimp only [κ]; ring
    rwa [hmul] at hS
  
  obtain ⟨lam_u, hlam_u_mem, hlam_u_spec⟩ :=
    hqin_unif (min d_other (δStar / 4)) (lt_min hd_other_pos (by linarith))
  let r₁_min : ℝ := min r_H₁ (r_loc / 2)
  let r₂_min : ℝ := min r_H₂ (r_loc / 2)
  have hr₁_min_pos : 0 < r₁_min := lt_min hr_H₁_pos (by linarith)
  have hr₂_min_pos : 0 < r₂_min := lt_min hr_H₂_pos (by linarith)
  let b_z : ℝ := r₁_min / (2 * (‖z_vec‖ + 1))
  let b_w₁ : ℝ := r_H₂ / (2 * (‖mkCubePt w₁ 0‖ + 1))
  let b_z' : ℝ := r₂_min / (2 * (‖z'_vec‖ + 1))
  let b_w₀ : ℝ := r_H₁ / (2 * (‖mkCubePt w₀ 0‖ + 1))
  let lam_rad : ℝ := min b_z (min b_w₁ (min b_z' b_w₀))
  have hlam_rad_pos : 0 < lam_rad :=
    lt_min (div_pos hr₁_min_pos (by linarith [norm_nonneg z_vec]))
      (lt_min (div_pos hr_H₂_pos (by linarith [norm_nonneg (mkCubePt w₁ 0)]))
        (lt_min (div_pos hr₂_min_pos (by linarith [norm_nonneg z'_vec]))
          (div_pos hr_H₁_pos (by linarith [norm_nonneg (mkCubePt w₀ 0)]))))
  let lamStar : ℝ := min (min lam_u lam_lin) lam_rad
  have hlamStar_pos : 0 < lamStar :=
    lt_min (lt_min hlam_u_mem.1 hlam_mem.1) hlam_rad_pos
  have hlamStar_le_u : lamStar ≤ lam_u :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hlamStar_le_lin : lamStar ≤ lam_lin :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hlamStar_le_rad : lamStar ≤ lam_rad := min_le_right _ _
  have hlamStar_Ioc1 : lamStar ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hlamStar_pos, le_of_lt (lt_of_le_of_lt hlamStar_le_lin hlam_mem.2)⟩
  have hlamStar_u : lamStar ∈ Set.Ioc (0 : ℝ) lam_u := ⟨hlamStar_pos, hlamStar_le_u⟩
  have hlamStar_lin : lamStar ∈ Set.Ioc (0 : ℝ) lam_lin := ⟨hlamStar_pos, hlamStar_le_lin⟩
  let I_2L : Set ℝ := Set.Icc (0 : ℝ) (2 * L)
  let Q_in : ℝ → ℝ × ℝ := fun t => q_in lamStar (h t)
  have hCont_Qin : Continuous Q_in := (hqin_props lamStar hlamStar_Ioc1).1.comp hCont_h
  have hQin_sq : ∀ t : ℝ, Q_in t ∈ closedSquare2 1 :=
    fun t => ((hqin_props lamStar hlamStar_Ioc1).2 (h t)).1.1
  have hQin_not_C : ∀ t : ℝ, Q_in t ∉ polyEdgeSet2D C₀ :=
    fun t => ((hqin_props lamStar hlamStar_Ioc1).2 (h t)).1.2
  have hQin_dist : ∀ t : ℝ, dist (Q_in t) (γ_Q (h t)) < min d_other (δStar / 4) :=
    fun t => hlam_u_spec lamStar hlamStar_u (h t)
  have hQin_not_sing : ∀ t : ℝ, Q_in t ∉ diskSingSet F₀ :=
    fun t => hd_other_spec (γ_Q (h t)) (hγ_props (h t)).1 (Q_in t) (hQin_not_C t)
      (lt_of_lt_of_le (hQin_dist t) (min_le_left _ _))
  have hQin_norm : ∀ t : ℝ, ‖mkCubePt (Q_in t) 0 - mkCubePt (γ_Q (h t)) 0‖ < δStar := by
    intro t
    have h1 : ‖mkCubePt (Q_in t) 0 - mkCubePt (γ_Q (h t)) 0‖ ≤ 2 * dist (Q_in t) (γ_Q (h t)) :=
      hNorm_mk_le _ _
    have h2 : dist (Q_in t) (γ_Q (h t)) < δStar / 4 :=
      lt_of_lt_of_le (hQin_dist t) (min_le_right _ _)
    linarith
  have hEx_X₁ : ∀ t ∈ I_2L, ∃ x₁ ∈ closedCube3 1,
      ‖x₁ - mkCubePt (γ_Q t) 0‖ < r_loc / 3 ∧ F₀ x₁ = F₀ (mkCubePt (Q_in t) 0) :=
    fun t ht => hUnif_lift t ht (Q_in t) (hQin_sq t) (hQin_norm t)
  let X₁ : ℝ → R3 := fun t =>
    @dite R3 (t ∈ I_2L) (Classical.propDecidable _)
      (fun ht => Classical.choose (hEx_X₁ t ht)) (fun _ => 0)
  have hX₁_spec : ∀ {t : ℝ}, t ∈ I_2L →
      X₁ t ∈ closedCube3 1 ∧ ‖X₁ t - mkCubePt (γ_Q t) 0‖ < r_loc / 3 ∧
      F₀ (X₁ t) = F₀ (mkCubePt (Q_in t) 0) := by
    intro t ht
    simp only [X₁, ht, ↓reduceDIte]
    exact Classical.choose_spec (hEx_X₁ t ht)
  have hX₁_uniq : ∀ {t : ℝ} (ht : t ∈ I_2L) {x : R3},
      x ∈ closedCube3 1 → ‖x - mkCubePt (γ_Q t) 0‖ ≤ r_loc / 2 →
      F₀ x = F₀ (mkCubePt (Q_in t) 0) → x = X₁ t := by
    intro t ht x hx_cube hx_dist hx_eq
    obtain ⟨hX_cube, hX_dist, hX_eq⟩ := hX₁_spec ht
    have hnorm_lt : ‖x - X₁ t‖ < r_loc := by
      have htri : ‖x - X₁ t‖ ≤ ‖x - mkCubePt (γ_Q t) 0‖ + ‖mkCubePt (γ_Q t) 0 - X₁ t‖ := by
        calc ‖x - X₁ t‖ = ‖(x - mkCubePt (γ_Q t) 0) + (mkCubePt (γ_Q t) 0 - X₁ t)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev (mkCubePt (γ_Q t) 0) (X₁ t)] at htri
      linarith
    exact hInj_loc x hx_cube (X₁ t) hX_cube hnorm_lt (hx_eq.trans hX_eq.symm)
  have hCont_X₁ : ContinuousOn X₁ I_2L := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε_pos
    let K_cube : Set R3 :=
      {x : R3 | x ∈ closedCube3 1 ∧ ε ≤ ‖x - X₁ t₀‖ ∧ ‖x - mkCubePt (γ_Q t₀) 0‖ ≤ r_loc / 2}
    have hClosed_Kcube : IsClosed K_cube :=
      hClosedCube1.inter
        ((isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)).inter
          (isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const))
    have hCompact_Kcube : IsCompact K_cube :=
      IsCompact.of_isClosed_subset hCompactCube1 hClosed_Kcube (fun _ hx => hx.1)
    obtain ⟨hX₀_cube, hX₀_dist, hX₀_eq⟩ := hX₁_spec ht₀
    have hK_pos : ∀ x ∈ K_cube, 0 < ‖F₀ x - F₀ (X₁ t₀)‖ := by
      intro x hx
      rw [norm_sub_pos_iff]
      intro hF_same
      have hlt_r : ‖x - X₁ t₀‖ < r_loc := by
        have htri : ‖x - X₁ t₀‖ ≤
            ‖x - mkCubePt (γ_Q t₀) 0‖ + ‖mkCubePt (γ_Q t₀) 0 - X₁ t₀‖ := by
          calc ‖x - X₁ t₀‖
              = ‖(x - mkCubePt (γ_Q t₀) 0) + (mkCubePt (γ_Q t₀) 0 - X₁ t₀)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        rw [norm_sub_rev (mkCubePt (γ_Q t₀) 0) (X₁ t₀)] at htri
        linarith [hx.2.2]
      have hx_eq : x = X₁ t₀ := hInj_loc x hx.1 (X₁ t₀) hX₀_cube hlt_r hF_same
      have h0 : ‖x - X₁ t₀‖ = 0 := by rw [hx_eq, sub_self, norm_zero]
      linarith [hx.2.1]
    obtain ⟨η₁, hη₁_pos, hη₁_spec⟩ :=
      Metric.continuousAt_iff.mp ((hCont_mk.comp hCont_γ).continuousAt (x := t₀))
        (r_loc / 6) (by linarith)
    have hX_in_half : ∀ t ∈ I_2L, dist t t₀ < η₁ →
        ‖X₁ t - mkCubePt (γ_Q t₀) 0‖ ≤ r_loc / 2 := by
      intro t ht hdt
      have hγ_close : ‖mkCubePt (γ_Q t) 0 - mkCubePt (γ_Q t₀) 0‖ < r_loc / 6 := by
        simpa only [dist_eq_norm, Function.comp_apply] using hη₁_spec hdt
      have htri : ‖X₁ t - mkCubePt (γ_Q t₀) 0‖ ≤
          ‖X₁ t - mkCubePt (γ_Q t) 0‖ + ‖mkCubePt (γ_Q t) 0 - mkCubePt (γ_Q t₀) 0‖ := by
        calc ‖X₁ t - mkCubePt (γ_Q t₀) 0‖
            = ‖(X₁ t - mkCubePt (γ_Q t) 0) + (mkCubePt (γ_Q t) 0 - mkCubePt (γ_Q t₀) 0)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      linarith [(hX₁_spec ht).2.1]
    by_cases hK_ne : K_cube.Nonempty
    · have hCont_Fdiff : ContinuousOn (fun x : R3 => ‖F₀ x - F₀ (X₁ t₀)‖) K_cube :=
        ((hCont_F₀.mono (fun _ hx => hx.1)).sub continuousOn_const).norm
      obtain ⟨x_m, hx_m, hMin_K⟩ := hCompact_Kcube.exists_isMinOn hK_ne hCont_Fdiff
      let κ_m : ℝ := ‖F₀ x_m - F₀ (X₁ t₀)‖
      have hκ_m_pos : 0 < κ_m := hK_pos x_m hx_m
      have hMin_K' : ∀ x ∈ K_cube, κ_m ≤ ‖F₀ x - F₀ (X₁ t₀)‖ := isMinOn_iff.mp hMin_K
      let φ : ℝ → (Fin V.n → ℝ) := fun t => F₀ (mkCubePt (Q_in t) 0)
      have hCont_φ : Continuous φ :=
        hCont_F₀.comp_continuous (hCont_mk.comp hCont_Qin) (fun t => hMkCube (hQin_sq t))
      obtain ⟨η₂, hη₂_pos, hη₂_spec⟩ :=
        Metric.continuousAt_iff.mp (hCont_φ.continuousAt (x := t₀)) κ_m hκ_m_pos
      refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, ?_⟩
      intro t ht hdt
      rw [dist_eq_norm]
      by_contra hge
      have hge' : ε ≤ ‖X₁ t - X₁ t₀‖ := not_lt.mp hge
      have hXt_K : X₁ t ∈ K_cube :=
        ⟨(hX₁_spec ht).1, hge', hX_in_half t ht (lt_of_lt_of_le hdt (min_le_left _ _))⟩
      have hle_κ : κ_m ≤ ‖F₀ (X₁ t) - F₀ (X₁ t₀)‖ := hMin_K' (X₁ t) hXt_K
      have hlt_κ : ‖F₀ (X₁ t) - F₀ (X₁ t₀)‖ < κ_m := by
        rw [(hX₁_spec ht).2.2, hX₀_eq]
        simpa only [φ, dist_eq_norm] using hη₂_spec (lt_of_lt_of_le hdt (min_le_right _ _))
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine ⟨η₁, hη₁_pos, ?_⟩
      intro t ht hdt
      rw [dist_eq_norm]
      by_contra hge
      have hXt_K : X₁ t ∈ K_cube := ⟨(hX₁_spec ht).1, not_lt.mp hge, hX_in_half t ht hdt⟩
      rw [hK_ne] at hXt_K
      exact hXt_K
  have hX₁_z_ne : ∀ t ∈ I_2L, (X₁ t) 2 ≠ 0 := by
    intro t ht hz0
    obtain ⟨hXt_cube, hXt_dist, hXt_eq⟩ := hX₁_spec ht
    let p_x : ℝ × ℝ := ((X₁ t) 0, (X₁ t) 1)
    have hp_x_sq : p_x ∈ closedSquare2 1 := ⟨hXt_cube 0, hXt_cube 1⟩
    have hmk_px : mkCubePt p_x 0 = X₁ t := hMk_of_z0 (X₁ t) hz0
    have hF_px : F₀ (mkCubePt (Q_in t) 0) = F₀ (mkCubePt p_x 0) := by
      rw [hmk_px, hXt_eq]
    have hpx_eq : p_x = Q_in t := by
      by_contra hne
      exact hQin_not_sing t ⟨hQin_sq t, p_x, hp_x_sq, hne, hF_px⟩
    have hXt_mk : X₁ t = mkCubePt (Q_in t) 0 := by
      rw [← hmk_px, hpx_eq]
    have hsep : 2 * r_loc ≤ ‖mkCubePt (γ_Q t) 0 - mkCubePt (γ_Q (h t)) 0‖ := hSep_2r t
    have htri : ‖mkCubePt (γ_Q t) 0 - mkCubePt (γ_Q (h t)) 0‖ ≤
        ‖mkCubePt (γ_Q t) 0 - X₁ t‖ + ‖mkCubePt (Q_in t) 0 - mkCubePt (γ_Q (h t)) 0‖ := by
      calc ‖mkCubePt (γ_Q t) 0 - mkCubePt (γ_Q (h t)) 0‖
          = ‖(mkCubePt (γ_Q t) 0 - X₁ t) + (X₁ t - mkCubePt (γ_Q (h t)) 0)‖ := by abel_nf
        _ ≤ ‖mkCubePt (γ_Q t) 0 - X₁ t‖ + ‖X₁ t - mkCubePt (γ_Q (h t)) 0‖ := norm_add_le _ _
        _ = ‖mkCubePt (γ_Q t) 0 - X₁ t‖ + ‖mkCubePt (Q_in t) 0 - mkCubePt (γ_Q (h t)) 0‖ := by
            rw [hXt_mk]
    rw [norm_sub_rev (mkCubePt (γ_Q t) 0) (X₁ t)] at htri
    linarith [hQin_norm t, hδStar_le_r]
  have h0_I2L : (0 : ℝ) ∈ I_2L := ⟨le_rfl, by linarith⟩
  let σ_z : ℝ := if 0 < (X₁ 0) 2 then 1 else -1
  have hσ_z_ne : σ_z ≠ 0 := by
    dsimp only [σ_z]; split_ifs <;> norm_num
  have hfz0_pos : 0 < σ_z * (X₁ 0) 2 := by
    dsimp only [σ_z]
    split_ifs with hpos
    · linarith
    · have hlt : (X₁ 0) 2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hX₁_z_ne 0 h0_I2L)
      linarith
  let f_z : ℝ → ℝ := fun s => σ_z * (X₁ s) 2
  have hCont_fz : ContinuousOn f_z I_2L :=
    continuousOn_const.mul ((hCont_coord 2).comp_continuousOn hCont_X₁)
  have hfz_nz : ∀ s ∈ I_2L, f_z s ≠ 0 :=
    fun s hs => mul_ne_zero hσ_z_ne (hX₁_z_ne s hs)
  have hSign_z : ∀ t ∈ I_2L, 0 < σ_z * (X₁ t) 2 := by
    intro t ht
    change 0 < f_z t
    by_contra hnot
    have hlt : f_z t < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hfz_nz t ht)
    obtain ⟨s, hs_mem, hfs⟩ :=
      intermediate_value_Icc' ht.1 (hCont_fz.mono (Set.Icc_subset_Icc_right ht.2))
        ⟨le_of_lt hlt, le_of_lt hfz0_pos⟩
    exact hfz_nz s ⟨hs_mem.1, le_trans hs_mem.2 ht.2⟩ hfs
  
  have hτ₀_I2L : τ₀ ∈ I_2L := ⟨le_of_lt hτ₀_mem.1, by linarith [hτ₀_mem.2]⟩
  have hτ₁_I2L : τ₁ ∈ I_2L := ⟨le_of_lt hhτ₀_mem.1, le_of_lt hhτ₀_mem.2⟩
  have hQin_τ₀ : Q_in τ₀ = qStar + lamStar • w₁ := (hqin_lin lamStar hlamStar_lin).2
  have hQin_τ₁ : Q_in τ₁ = pStar + lamStar • w₀ := by
    dsimp only [Q_in, τ₁]
    rw [(hh_full τ₀).1, ((hqin_props lamStar hlamStar_Ioc1).2 τ₀).2,
      (hqin_lin lamStar hlamStar_lin).1]
  
  let x_cand₀ : R3 := mkCubePt pStar 0 + lamStar • z_vec
  have hz_scale : ‖lamStar • z_vec‖ < r₁_min :=
    hScale_lt z_vec (le_of_lt hlamStar_pos) hr₁_min_pos
      (le_trans hlamStar_le_rad (min_le_left _ _))
  have hx_cand₀_H₁ : x_cand₀ ∈ polyCellSet H₁ := by
    apply hBall_H₁
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hz_scale (min_le_left _ _)
  have hQin_τ₀_H₂ : mkCubePt (Q_in τ₀) 0 ∈ polyCellSet H₂ := by
    rw [hQin_τ₀, hMk_add, hMk_smul]
    apply hBall_H₂
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hScale_lt (mkCubePt w₁ 0) (le_of_lt hlamStar_pos) hr_H₂_pos
      (le_trans hlamStar_le_rad (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hF_cand₀ : F₀ x_cand₀ = F₀ (mkCubePt (Q_in τ₀) 0) := by
    apply hInj_star (hH₁_star hx_cand₀_H₁) (hH₂_star hQin_τ₀_H₂)
    change starLin (F₀ x_cand₀) = starLin (F₀ (mkCubePt (Q_in τ₀) 0))
    have hLhs : starLin (F₀ x_cand₀) = starLin yStar + lamStar • L₁ z_vec := by
      dsimp only [x_cand₀]
      rw [hEq_A₁ hx_cand₀_H₁, hAff_add, map_smul, map_add, map_smul, ← hEq_A₁ hpStar_H₁]
      rfl
    have hRhs : starLin (F₀ (mkCubePt (Q_in τ₀) 0)) =
        starLin yStar + lamStar • L₂ (mkCubePt w₁ 0) := by
      have hmk : mkCubePt (Q_in τ₀) 0 = mkCubePt qStar 0 + lamStar • mkCubePt w₁ 0 := by
        rw [hQin_τ₀, hMk_add, hMk_smul]
      rw [hEq_A₂ hQin_τ₀_H₂, hmk, hAff_add, map_smul, map_add, map_smul,
        ← hEq_A₂ hqStar_H₂, ← hyStar_eq]
      rfl
    rw [hLhs, hRhs, hLz]
  have hX₁_τ₀ : X₁ τ₀ = x_cand₀ := by
    symm
    refine hX₁_uniq hτ₀_I2L (hSub_H₁ hx_cand₀_H₁) ?_ hF_cand₀
    dsimp only [x_cand₀, pStar]
    rw [add_sub_cancel_left]
    exact le_of_lt (lt_of_lt_of_le hz_scale (min_le_right _ _))
  have hz_pos : 0 < σ_z * z_vec 2 := by
    have h1 : 0 < σ_z * (X₁ τ₀) 2 := hSign_z τ₀ hτ₀_I2L
    have h2 : (X₁ τ₀) 2 = lamStar * z_vec 2 := by
      rw [hX₁_τ₀]
      dsimp only [x_cand₀]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2, zero_add]
    rw [h2] at h1
    nlinarith
  
  let x_cand₁ : R3 := mkCubePt qStar 0 + lamStar • z'_vec
  have hz'_scale : ‖lamStar • z'_vec‖ < r₂_min :=
    hScale_lt z'_vec (le_of_lt hlamStar_pos) hr₂_min_pos
      (le_trans hlamStar_le_rad
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hx_cand₁_H₂ : x_cand₁ ∈ polyCellSet H₂ := by
    apply hBall_H₂
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hz'_scale (min_le_left _ _)
  have hQin_τ₁_H₁ : mkCubePt (Q_in τ₁) 0 ∈ polyCellSet H₁ := by
    rw [hQin_τ₁, hMk_add, hMk_smul]
    apply hBall_H₁
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hScale_lt (mkCubePt w₀ 0) (le_of_lt hlamStar_pos) hr_H₁_pos
      (le_trans hlamStar_le_rad
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hF_cand₁ : F₀ x_cand₁ = F₀ (mkCubePt (Q_in τ₁) 0) := by
    apply hInj_star (hH₂_star hx_cand₁_H₂) (hH₁_star hQin_τ₁_H₁)
    change starLin (F₀ x_cand₁) = starLin (F₀ (mkCubePt (Q_in τ₁) 0))
    have hLhs : starLin (F₀ x_cand₁) = starLin yStar + lamStar • L₂ z'_vec := by
      dsimp only [x_cand₁]
      rw [hEq_A₂ hx_cand₁_H₂, hAff_add, map_smul, map_add, map_smul,
        ← hEq_A₂ hqStar_H₂, ← hyStar_eq]
      rfl
    have hRhs : starLin (F₀ (mkCubePt (Q_in τ₁) 0)) =
        starLin yStar + lamStar • L₁ (mkCubePt w₀ 0) := by
      have hmk : mkCubePt (Q_in τ₁) 0 = mkCubePt pStar 0 + lamStar • mkCubePt w₀ 0 := by
        rw [hQin_τ₁, hMk_add, hMk_smul]
      rw [hEq_A₁ hQin_τ₁_H₁, hmk, hAff_add, map_smul, map_add, map_smul, ← hEq_A₁ hpStar_H₁]
      rfl
    rw [hLhs, hRhs, hLz']
  have hX₁_τ₁ : X₁ τ₁ = x_cand₁ := by
    symm
    refine hX₁_uniq hτ₁_I2L (hSub_H₂ hx_cand₁_H₂) ?_ hF_cand₁
    dsimp only [x_cand₁, qStar]
    rw [add_sub_cancel_left]
    exact le_of_lt (lt_of_lt_of_le hz'_scale (min_le_right _ _))
  have hz'_pos : 0 < σ_z * z'_vec 2 := by
    have h1 : 0 < σ_z * (X₁ τ₁) 2 := hSign_z τ₁ hτ₁_I2L
    have h2 : (X₁ τ₁) 2 = lamStar * z'_vec 2 := by
      rw [hX₁_τ₁]
      dsimp only [x_cand₁]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2, zero_add]
    rw [h2] at h1
    nlinarith
  
  let T_vec : R3 := L₁ (mkCubePt d₀ 0)
  let N₁ : R3 := L₁ (mkCubePt w₀ 0)
  let N₂ : R3 := L₂ (mkCubePt w₁ 0)
  have hCross1 : det3Vec T_vec N₁ N₂ = linDet L₁ * (det2D d₀ w₀ * z_vec 2) := by
    dsimp only [T_vec, N₁, N₂]
    rw [← hLz, hDet3_lin, hDet3_mk]
  have hCross2 : det3Vec T_vec N₂ N₁ = κ * (linDet L₂ * (det2D d₁ w₁ * z'_vec 2)) := by
    dsimp only [T_vec, N₁, N₂]
    rw [hTan_align, ← hLz', hDet3_smul_left, hDet3_lin, hDet3_mk]
  have hPos1 : 0 < σ₀ * σ_z * det3Vec T_vec N₁ N₂ := by
    have hEq1 : σ₀ * σ_z * det3Vec T_vec N₁ N₂ =
        (σ₀ * linDet L₁) * det2D d₀ w₀ * (σ_z * z_vec 2) := by
      rw [hCross1]; ring
    rw [hEq1]
    exact mul_pos (mul_pos hDet_L₁ hDet0) hz_pos
  have hPos2 : 0 < σ₀ * σ_z * det3Vec T_vec N₂ N₁ := by
    have hEq2 : σ₀ * σ_z * det3Vec T_vec N₂ N₁ =
        κ * (σ₀ * linDet L₂) * det2D d₁ w₁ * (σ_z * z'_vec 2) := by
      rw [hCross2]; ring
    rw [hEq2]
    exact mul_pos (mul_pos (mul_pos hκ_pos hDet_L₂) hDet1) hz'_pos
  have hAnti : det3Vec T_vec N₂ N₁ = - det3Vec T_vec N₁ N₂ := hDet3_swap23 T_vec N₁ N₂
  have hSum0 : σ₀ * σ_z * det3Vec T_vec N₁ N₂ + σ₀ * σ_z * det3Vec T_vec N₂ N₁ = 0 := by
    rw [hAnti]; ring
  linarith


theorem zh_double_locus_star_partner_pairing : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F₀ : R3 → (Fin V.n → ℝ))
      (cells_F₀ : List PolyCell3)
      (rawCirs rawArcs : List (List (ℝ × ℝ))),
      IsValidZHLoopMan3 M_carr M_bdry V →
      ContinuousOn F₀ (closedCube3 1) →
      Set.MapsTo F₀ (closedCube3 1) V.carrier →
      IsPolyCellPartition (closedCube3 1) cells_F₀ →
      (∀ H ∈ cells_F₀,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F₀ A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) →
      (∀ x ∈ closedCube3 1, F₀ x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      (∃ r_loc : ℝ, 0 < r_loc ∧
        (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F₀ x₁ = F₀ x₂ → x₁ = x₂) ∧
        (∀ p ∈ diskSingSet F₀, ∀ q ∈ closedSquare2 1, q ≠ p →
          F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0) →
          2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
          ∀ r₁ : ℝ, 0 < r₁ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
              |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
              ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F₀ (mkCubePt q' s) = F₀ x₁)) →
      (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
        F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₂ 0) →
        F₀ (mkCubePt p₁ 0) = F₀ (mkCubePt p₃ 0) →
        (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃)) →
      (∀ C ∈ rawCirs,
        IsSimplePoly2D C ∧ C.Nodup ∧
        polyEdgeSet2D C ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1}) →
      (∀ A ∈ rawArcs, IsProperSimpleArc2D A) →
      List.Pairwise Disjoint ((rawCirs.map polyEdgeSet2D) ++ (rawArcs.map polyArcSet2D)) →
      diskSingSet F₀ = (⋃ C ∈ rawCirs, polyEdgeSet2D C) ∪ (⋃ A ∈ rawArcs, polyArcSet2D A) →
      (∀ C ∈ rawCirs, ∀ i : Fin C.length,
        ∃ S_bad : Finset ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1, α ∉ S_bad →
          ∃ H ∈ cells_F₀,
            mkCubePt ((1 - α) • (C[i.val]'i.isLt) +
              α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) 0 ∈
              interior (polyCellSet H)) →
      ∃ cirPairs₀ arcPairs₀ : List (List (ℝ × ℝ) × List (ℝ × ℝ)),
        let allCurves : List (Set (ℝ × ℝ)) :=
          (cirPairs₀.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
          (arcPairs₀.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))
        (∀ P ∈ cirPairs₀,
          IsSimplePoly2D P.1 ∧ P.1.Nodup ∧
          polyEdgeSet2D P.1 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
          IsSimplePoly2D P.2 ∧ P.2.Nodup ∧
          polyEdgeSet2D P.2 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
          (∀ p ∈ polyEdgeSet2D P.1, ∃ q ∈ polyEdgeSet2D P.2, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0)) ∧
          (∀ q ∈ polyEdgeSet2D P.2, ∃ p ∈ polyEdgeSet2D P.1, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0))) ∧
        (∀ P ∈ arcPairs₀,
          IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
          (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0)) ∧
          (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1, F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0))) ∧
        List.Pairwise Disjoint allCurves ∧
        diskSingSet F₀ = ⋃ S ∈ allCurves, S :=
by
  intro N_base M_carr M_bdry V F₀ cells_F₀ rawCirs rawArcs
    hValid_V hCont_F₀ hMaps_F₀ hPart_F₀ hAff_F₀ hProp_F₀
    hLoc_F₀ hNoTriple_F₀ hRawCirs hRawArcs hRawDisj hSingEq_F₀ hCirInt_F₀
  obtain ⟨r_loc, hr_pos, hInj_loc, hSheet_loc⟩ := hLoc_F₀
  have hMk0 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 0 = p.1 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMk1 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 1 = p.2 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMk2 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 2 = 0 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMkCube : ∀ {p : ℝ × ℝ}, p ∈ closedSquare2 1 → mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |(mkCubePt p 0) 0| ≤ 1; rw [hMk0]; exact hp.1
    · change |(mkCubePt p 0) 1| ≤ 1; rw [hMk1]; exact hp.2
    · change |(mkCubePt p 0) 2| ≤ 1; rw [hMk2]; norm_num
  have hBdry_eq : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      F₀ (mkCubePt p 0) = F₀ (mkCubePt q 0) →
      (max (|p.1|) (|p.2|) = 1 ↔ max (|q.1|) (|q.2|) = 1) := by
    intro p hp q hq hEq
    have hp_iff := hProp_F₀ (mkCubePt p 0) (hMkCube hp)
    have hq_iff := hProp_F₀ (mkCubePt q 0) (hMkCube hq)
    rw [hMk0 p, hMk1 p] at hp_iff
    rw [hMk0 q, hMk1 q] at hq_iff
    rw [← hp_iff, hEq, hq_iff]
  have hCell_sub : ∀ H ∈ cells_F₀,
      polyCellSet H ⊆ closedCube3 1 ∧
      (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F₀ A (polyCellSet H)) ∧
      (∃ t ∈ V.tets, F₀ '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t)) := by
    intro H hH
    refine ⟨?_, hAff_F₀ H hH⟩
    intro x hx
    rw [hPart_F₀.2.2]
    exact ⟨H, hH, hx⟩
  obtain ⟨σ₀, hσ₀, hJac⟩ :=
    zh_bicollar_star_jacobian_sign_constancy N_base M_carr M_bdry V F₀ cells_F₀ r_loc
      hr_pos hValid_V hCont_F₀ hMaps_F₀ hPart_F₀ hAff_F₀ hInj_loc
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters : MeistersParabolaProp :=
    fun Q hS => meisters_polygon_triangulation_and_parabola_homeo hWind Q hS
  exact zh_double_locus_involution_and_arc_pairing F₀ r_loc rawCirs rawArcs
    hr_pos hCont_F₀ hBdry_eq
    (fun p hp q hq hqp hEq => (hSheet_loc p hp q hq hqp hEq).1)
    hNoTriple_F₀ hRawCirs hRawArcs hRawDisj hSingEq_F₀
    (fun C₀ hC₀ hCompC₀ hCompOther ι_C hCont_ι hMaps_ι hProps_ι => by
      obtain ⟨hSimple, hNodup, hInSq⟩ := hRawCirs C₀ hC₀
      have hL_ge1 : (1 : ℝ) ≤ (C₀.length : ℝ) := by
        have h3 : 3 ≤ C₀.length := hSimple.1
        exact_mod_cast (show 1 ≤ C₀.length by omega)
      have hSubSing : polyEdgeSet2D C₀ ⊆ diskSingSet F₀ := by
        intro p hp
        rw [hSingEq_F₀]
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨C₀, hC₀, hp⟩)
      obtain ⟨γ_Q, h, q_in, τ₀, d₀, d₁, w₀, w₁, ε_edge, lam_lin,
        hCont_γ, hγ_props, hCont_h, hMono_h, hh_props,
        hτ₀_mem, hhτ₀_mem, hGood0, hGood1, hDet0, hDet1,
        hε_pos, hγ_lin, hqin_props, hqin_unif, hlam_mem, hqin_lin⟩ :=
        parabola_inward_rays_and_circle_involution_lift hWind hMeisters C₀
          (fun p => ∃ H ∈ cells_F₀, mkCubePt p 0 ∈ interior (polyCellSet H))
          ι_C hSimple hNodup hInSq (hCirInt_F₀ C₀ hC₀) hCont_ι hMaps_ι
          (fun p hp => ⟨(hProps_ι p hp).1, (hProps_ι p hp).2.1⟩)
      have hh_full : ∀ τ : ℝ,
          h (h τ) = τ + (C₀.length : ℝ) ∧
          γ_Q (h τ) ≠ γ_Q τ ∧
          F₀ (mkCubePt (γ_Q τ) 0) = F₀ (mkCubePt (γ_Q (h τ)) 0) := by
        intro τ
        have hγ_mem : γ_Q τ ∈ polyEdgeSet2D C₀ := (hγ_props τ).1
        obtain ⟨_, hne_ι, hEq_ι⟩ := hProps_ι (γ_Q τ) hγ_mem
        obtain ⟨hh_eq, hγh_eq⟩ := hh_props τ
        rw [← hγh_eq] at hne_ι hEq_ι
        exact ⟨hh_eq, hne_ι, hEq_ι⟩
      exact zh_self_paired_circle_star_det_obstruction
        N_base M_carr M_bdry V F₀ cells_F₀ r_loc σ₀ (C₀.length : ℝ) C₀
        γ_Q h q_in τ₀ d₀ d₁ w₀ w₁ ε_edge lam_lin
        hr_pos hL_ge1 hσ₀ hValid_V hCont_F₀ hMaps_F₀ hCell_sub hJac
        hInj_loc hSheet_loc hSubSing hCompC₀ hCompOther
        hCont_γ hγ_props hCont_h hMono_h hh_full
        hτ₀_mem hhτ₀_mem hGood0 hGood1 hDet0 hDet1
        hε_pos hγ_lin hqin_props hqin_unif hlam_mem hqin_lin)


theorem innermost_circle_selection_and_curve_filter : ∀ (M O_B : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ))
      (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      ImmersedDiskBicollar M O_B V F cirPairs arcPairs →
      cirPairs ≠ [] →
      ∃ (C₁ C₂ : List (ℝ × ℝ))
        (cirPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
        (d_sep : ℝ),
        cirPairs'.length < cirPairs.length ∧
        IsSimplePoly2D C₁ ∧ C₁.Nodup ∧
        IsSimplePoly2D C₂ ∧ C₂.Nodup ∧
        jordanDisk2D C₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
        jordanDisk2D C₂ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
        IsCompact (jordanDisk2D C₁) ∧
        IsCompact (jordanDisk2D C₂) ∧
        IsOpen (jordanInt2D C₁) ∧
        IsOpen (jordanInt2D C₂) ∧
        (jordanInt2D C₁).Nonempty ∧
        (jordanInt2D C₂).Nonempty ∧
        (∀ p ∈ polyEdgeSet2D C₁, ∃ q ∈ polyEdgeSet2D C₂, F (mkCubePt p 0) = F (mkCubePt q 0)) ∧
        (∀ q ∈ polyEdgeSet2D C₂, ∃ p ∈ polyEdgeSet2D C₁, F (mkCubePt p 0) = F (mkCubePt q 0)) ∧
        Disjoint (polyEdgeSet2D C₁) (polyEdgeSet2D C₂) ∧
        Disjoint (jordanInt2D C₁) (diskSingSet F) ∧
        Set.InjOn (fun p => F (mkCubePt p 0)) (jordanDisk2D C₁) ∧
        Set.InjOn (fun q => F (mkCubePt q 0)) (polyEdgeSet2D C₂) ∧
        (jordanDisk2D C₁ ⊆ jordanInt2D C₂ ∨ Disjoint (jordanDisk2D C₁) (jordanDisk2D C₂)) ∧
        0 < d_sep ∧
        (∀ q₂ ∈ jordanDisk2D C₂, |q₂.1| ≤ 1 - 2 * d_sep ∧ |q₂.2| ≤ 1 - 2 * d_sep) ∧
        (∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂,
          (∃ q₂ ∈ jordanDisk2D C₂, ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < 2 * d_sep) →
          q ∉ diskSingSet F) ∧
        (∀ P ∈ cirPairs', P ∈ cirPairs) ∧
        (let allCurves' : List (Set (ℝ × ℝ)) :=
          (cirPairs'.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
          (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))
         List.Pairwise Disjoint allCurves' ∧
         (∀ S ∈ allCurves', ∀ p ∈ S, ∀ q₂ ∈ jordanDisk2D C₂,
           2 * d_sep ≤ ‖mkCubePt p 0 - mkCubePt q₂ 0‖) ∧
         (∀ p ∈ closedSquare2 1 \ jordanDisk2D C₂,
           ∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂,
           p ≠ q → F (mkCubePt p 0) = F (mkCubePt q 0) →
           p ∈ ⋃ S ∈ allCurves', S) ∧
         (∀ q ∈ closedSquare2 1 \ polyEdgeSet2D C₂,
           ∀ p₁ ∈ jordanDisk2D C₁,
           F (mkCubePt q 0) = F (mkCubePt p₁ 0) → q = p₁)) :=
by
  classical
  intro M O_B V F cirPairs arcPairs hImm hCirNe
  rcases hImm with ⟨_, _, _, _, _, _, _, hNoTriple, hCurvesSpec⟩
  let allCurves : List (Set (ℝ × ℝ)) :=
    (cirPairs.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
    (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))
  rcases hCurvesSpec with ⟨hCir, hArc, hPW, hSingEq⟩

  have hOpenSubClosedSq : {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ⊆ closedSquare2 1 :=
    fun _ hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩

  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha _ rfl
    rfl

  have hCompSeg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image ℝ a b]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hCompTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D t) := by
    rintro ⟨a, b, c⟩
    have hsmul1 : ∀ (r : ℝ) (x : ℝ × ℝ), (r • x).1 = r * x.1 := fun _ _ => rfl
    have hsmul2 : ∀ (r : ℝ) (x : ℝ × ℝ), (r • x).2 = r * x.2 := fun _ _ => rfl
    let Δ₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1 - p.2) • a + p.1 • b + p.2 • c
    have hClosedΔ : IsClosed Δ₂ :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hSubΔ : Δ₂ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      fun p ⟨h1, h2, h12⟩ => ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
    have hCompΔ : IsCompact Δ₂ :=
      IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hClosedΔ hSubΔ
    have hContψ : Continuous ψ :=
      ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
        (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
    have hCompImg : IsCompact (ψ '' Δ₂) := hCompΔ.image hContψ
    have hConvImg : Convex ℝ (ψ '' Δ₂) := by
      rintro _ ⟨p, ⟨hp1, hp2, hp12⟩, rfl⟩ _ ⟨q, ⟨hq1, hq2, hq12⟩, rfl⟩ α β hα hβ hαβ
      refine ⟨α • p + β • q, ?_, ?_⟩
      · refine ⟨add_nonneg (mul_nonneg hα hp1) (mul_nonneg hβ hq1),
          add_nonneg (mul_nonneg hα hp2) (mul_nonneg hβ hq2), ?_⟩
        simp only [Prod.fst_add, Prod.snd_add, hsmul1, hsmul2]
        calc α * p.1 + β * q.1 + (α * p.2 + β * q.2)
            = α * (p.1 + p.2) + β * (q.1 + q.2) := by ring
          _ ≤ α * 1 + β * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hp12 hα) (mul_le_mul_of_nonneg_left hq12 hβ)
          _ = 1 := by linarith
      · have hα_eq : α = 1 - β := by linarith
        ext <;> simp only [ψ, Prod.fst_add, Prod.snd_add, hsmul1, hsmul2, hα_eq] <;> ring
    have hEqHull : triHull2D (a, b, c) = ψ '' Δ₂ := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ hConvImg
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨(0, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by ext <;> simp [ψ]⟩
        · exact ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by ext <;> simp [ψ]⟩
        · exact ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, by ext <;> simp [ψ]⟩
      · rintro _ ⟨p, ⟨hp1, hp2, hp12⟩, rfl⟩
        unfold triHull2D
        let S₀ : Set (ℝ × ℝ) := {a, b, c}
        have haS : a ∈ convexHull ℝ S₀ := subset_convexHull ℝ S₀ (by simp [S₀])
        have hbS : b ∈ convexHull ℝ S₀ := subset_convexHull ℝ S₀ (by simp [S₀])
        have hcS : c ∈ convexHull ℝ S₀ := subset_convexHull ℝ S₀ (by simp [S₀])
        by_cases hs0 : p.1 + p.2 = 0
        · have hp1_0 : p.1 = 0 := by linarith
          have hp2_0 : p.2 = 0 := by linarith
          have hψa : ψ p = a := by ext <;> simp [ψ, hp1_0, hp2_0]
          rw [hψa]
          exact haS
        · have hs_pos : 0 < p.1 + p.2 := lt_of_le_of_ne (add_nonneg hp1 hp2) (Ne.symm hs0)
          let s : ℝ := p.1 + p.2
          have hbc : (p.1 / s) • b + (p.2 / s) • c ∈ convexHull ℝ S₀ :=
            (convex_convexHull ℝ S₀) hbS hcS (div_nonneg hp1 (le_of_lt hs_pos))
              (div_nonneg hp2 (le_of_lt hs_pos)) (by dsimp [s]; rw [← add_div, div_self hs0])
          have habc : (1 - s) • a + s • ((p.1 / s) • b + (p.2 / s) • c) ∈ convexHull ℝ S₀ :=
            (convex_convexHull ℝ S₀) haS hbc (by dsimp [s]; linarith) (le_of_lt hs_pos) (by ring)
          have hmul1 : s * (p.1 / s) = p.1 := mul_div_cancel₀ p.1 hs0
          have hmul2 : s * (p.2 / s) = p.2 := mul_div_cancel₀ p.2 hs0
          have hψ_eq : (1 - s) • a + s • ((p.1 / s) • b + (p.2 / s) • c) = ψ p := by
            apply Prod.ext
            · simp only [ψ, Prod.fst_add, hsmul1]
              calc (1 - s) * a.1 + s * (p.1 / s * b.1 + p.2 / s * c.1)
                  = (1 - s) * a.1 + (s * (p.1 / s)) * b.1 + (s * (p.2 / s)) * c.1 := by ring
                _ = (1 - p.1 - p.2) * a.1 + p.1 * b.1 + p.2 * c.1 := by
                    rw [hmul1, hmul2]; dsimp [s]; ring
            · simp only [ψ, Prod.snd_add, hsmul2]
              calc (1 - s) * a.2 + s * (p.1 / s * b.2 + p.2 / s * c.2)
                  = (1 - s) * a.2 + (s * (p.1 / s)) * b.2 + (s * (p.2 / s)) * c.2 := by ring
                _ = (1 - p.1 - p.2) * a.2 + p.1 * b.2 + p.2 * c.2 := by
                    rw [hmul1, hmul2]; dsimp [s]; ring
          rwa [← hψ_eq]
    rw [hEqHull]
    exact hCompImg

  have hVertMemEdge : ∀ (Q : List (ℝ × ℝ)) (v : ℝ × ℝ), v ∈ Q → v ∈ polyEdgeSet2D Q := by
    intro Q v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩

  have hEdgeNe : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q → (polyEdgeSet2D Q).Nonempty := by
    intro Q hQ
    have h0 : 0 < Q.length := by linarith [hQ.1]
    exact ⟨Q[0]'h0, hVertMemEdge Q _ (List.getElem_mem h0)⟩

  have hCompEdge : ∀ Q : List (ℝ × ℝ), IsCompact (polyEdgeSet2D Q) :=
    fun Q => isCompact_iUnion fun _ => hCompSeg _ _

  have hCompArc : ∀ A : List (ℝ × ℝ), IsCompact (polyArcSet2D A) :=
    fun A => isCompact_iUnion fun _ => hCompSeg _ _

  have hCompListUnion : ∀ (α : Type) (L : List α) (f : α → Set (ℝ × ℝ)),
      (∀ x ∈ L, IsCompact (f x)) → IsCompact (⋃ x ∈ L, f x) := by
    intro α L f hComp
    induction L with
    | nil =>
      have hEmpty : (⋃ x ∈ ([] : List α), f x) = ∅ := by ext y; simp
      rw [hEmpty]
      exact isCompact_empty
    | cons hd tl ih =>
      have hCons : (⋃ x ∈ (hd :: tl), f x) = f hd ∪ ⋃ x ∈ tl, f x := by ext y; simp
      rw [hCons]
      exact (hComp hd List.mem_cons_self).union
        (ih fun x hx => hComp x (List.mem_cons_of_mem _ hx))

  have hChainPreconn : ∀ (M_len : ℕ) (seg : ℕ → Set (ℝ × ℝ)),
      1 ≤ M_len →
      (∀ i < M_len, IsPreconnected (seg i)) →
      (∀ k, k + 1 < M_len → (seg k ∩ seg (k + 1)).Nonempty) →
      IsPreconnected (⋃ i : Fin M_len, seg i.val) := by
    intro M_len seg hM hSegP hAdj
    let chainU : ℕ → Set (ℝ × ℝ) := fun k =>
      Nat.rec (seg 0) (fun j acc => acc ∪ seg (j + 1)) k
    have hSubChain : ∀ k i, i ≤ k → seg i ⊆ chainU k := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0
        exact Set.Subset.rfl
      | succ k ih =>
        intro i hi
        rcases Nat.of_le_succ hi with hik | rfl
        · exact (ih i hik).trans Set.subset_union_left
        · exact Set.subset_union_right
    have hChainSub : ∀ k, k < M_len → chainU k ⊆ ⋃ i : Fin M_len, seg i.val := by
      intro k
      induction k with
      | zero =>
        intro hk x hx
        exact Set.mem_iUnion.mpr ⟨⟨0, hk⟩, hx⟩
      | succ k ih =>
        intro hk x hx
        rcases hx with hxL | hxR
        · exact ih (Nat.lt_of_succ_lt hk) hxL
        · exact Set.mem_iUnion.mpr ⟨⟨k + 1, hk⟩, hxR⟩
    have hEqChain : (⋃ i : Fin M_len, seg i.val) = chainU (M_len - 1) := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        exact hSubChain (M_len - 1) i.val (by omega) hxi
      · exact hChainSub (M_len - 1) (by omega)
    have hPreChain : ∀ k, k < M_len → IsPreconnected (chainU k) := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact hSegP 0 hk
      | succ k ih =>
        intro hk
        obtain ⟨x, hx0, hx1⟩ := hAdj k hk
        exact (ih (Nat.lt_of_succ_lt hk)).union x
          (hSubChain k k (le_refl k) hx0) hx1 (hSegP (k + 1) hk)
    rw [hEqChain]
    exact hPreChain (M_len - 1) (by omega)

  have hPreconnEdge : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q → IsPreconnected (polyEdgeSet2D Q) := by
    intro Q hQ
    have hM : 1 ≤ Q.length := by linarith [hQ.1]
    have hPos : 0 < Q.length := by linarith [hQ.1]
    let seg : ℕ → Set (ℝ × ℝ) := fun i =>
      if hi : i < Q.length then
        segment ℝ (Q[i]'hi) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ hPos))
      else ∅
    have hEq : polyEdgeSet2D Q = ⋃ i : Fin Q.length, seg i.val := by
      ext x
      simp only [polyEdgeSet2D, seg, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        exact ⟨i, by simp only [i.isLt, ↓reduceDIte]; exact hx⟩
      · rintro ⟨i, hx⟩
        simp only [i.isLt, ↓reduceDIte] at hx
        exact ⟨i, hx⟩
    rw [hEq]
    refine hChainPreconn Q.length seg hM ?_ ?_
    · intro i hi
      simp only [seg, hi, ↓reduceDIte]
      exact (convex_segment _ _).isPreconnected
    · intro k hk
      have hk0 : k < Q.length := Nat.lt_of_succ_lt hk
      simp only [seg, hk0, hk, ↓reduceDIte]
      refine ⟨Q[k + 1]'hk, ?_, left_mem_segment ℝ _ _⟩
      have hpt : Q[(k + 1) % Q.length]'(Nat.mod_lt _ hPos) = Q[k + 1]'hk :=
        hGetEq Q ((k + 1) % Q.length) (k + 1) (Nat.mod_lt _ hPos) hk (Nat.mod_eq_of_lt hk)
      rw [← hpt]
      exact right_mem_segment ℝ _ _

  have hPreconnArc : ∀ A : List (ℝ × ℝ), IsProperSimpleArc2D A → IsPreconnected (polyArcSet2D A) := by
    intro A hA
    have h2 : 2 ≤ A.length := hA.1
    have hM : 1 ≤ A.length - 1 := by omega
    let seg : ℕ → Set (ℝ × ℝ) := fun i =>
      if hi : i < A.length - 1 then
        segment ℝ (A[i]'(by omega)) (A[i + 1]'(by omega))
      else ∅
    have hEq : polyArcSet2D A = ⋃ i : Fin (A.length - 1), seg i.val := by
      ext x
      simp only [polyArcSet2D, seg, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        exact ⟨i, by simp only [i.isLt, ↓reduceDIte]; exact hx⟩
      · rintro ⟨i, hx⟩
        simp only [i.isLt, ↓reduceDIte] at hx
        exact ⟨i, hx⟩
    rw [hEq]
    refine hChainPreconn (A.length - 1) seg hM ?_ ?_
    · intro i hi
      simp only [seg, hi, ↓reduceDIte]
      exact (convex_segment _ _).isPreconnected
    · intro k hk
      have hk0 : k < A.length - 1 := Nat.lt_of_succ_lt hk
      simp only [seg, hk0, hk, ↓reduceDIte]
      exact ⟨A[k + 1]'(by omega), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

  have hPolyDiskProps : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      IsCompact (jordanDisk2D Q) ∧
      IsPreconnected (jordanDisk2D Q) ∧
      (polyEdgeSet2D Q ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
        jordanDisk2D Q ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1}) := by
    intro Q hQ
    obtain ⟨ε, tris, ⟨hε, hTriVerts, _, hEdgeSub, hOff, _⟩, _⟩ :=
      meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle Q hQ
    have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> omega
    have hDiskEq : jordanDisk2D Q = ⋃ t ∈ tris, triHull2D t := by
      ext x
      constructor
      · rintro (hxE | ⟨hxNotE, hwx⟩)
        · exact hEdgeSub hxE
        · rcases (hOff x hxNotE).2 with hw0 | hwε
          · exact absurd hw0 hwx
          · exact (hOff x hxNotE).1.mpr hwε
      · intro hxD
        by_cases hxE : x ∈ polyEdgeSet2D Q
        · exact Or.inl hxE
        · exact Or.inr ⟨hxE, by rw [(hOff x hxE).1.mp hxD]; exact hε_ne⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hDiskEq]
      exact hCompListUnion _ tris triHull2D (fun t _ => hCompTri t)
    · have hDiskUnion : jordanDisk2D Q = polyEdgeSet2D Q ∪ ⋃ t ∈ tris, triHull2D t := by
        rw [hDiskEq, Set.union_eq_right.mpr hEdgeSub]
      rw [hDiskUnion]
      have hAttach : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          (∀ t ∈ L, t ∈ tris) →
          IsPreconnected (polyEdgeSet2D Q ∪ ⋃ t ∈ L, triHull2D t) := by
        intro L hSubL
        induction L with
        | nil =>
          have hEmpty : (⋃ t ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D t) = ∅ := by
            ext y; simp
          rw [hEmpty, Set.union_empty]
          exact hPreconnEdge Q hQ
        | cons hd tl ih =>
          have hCons : polyEdgeSet2D Q ∪ (⋃ t ∈ (hd :: tl), triHull2D t) =
              (polyEdgeSet2D Q ∪ ⋃ t ∈ tl, triHull2D t) ∪ triHull2D hd := by
            ext y; simp [or_left_comm, or_comm]
          rw [hCons]
          have hhd_mem : hd ∈ tris := hSubL hd List.mem_cons_self
          have hv_Q : hd.1 ∈ Q := (hTriVerts hd hhd_mem).1
          have hv_L : hd.1 ∈ polyEdgeSet2D Q ∪ ⋃ t ∈ tl, triHull2D t :=
            Or.inl (hVertMemEdge Q hd.1 hv_Q)
          have hv_R : hd.1 ∈ triHull2D hd :=
            subset_convexHull ℝ ({hd.1, hd.2.1, hd.2.2} : Set (ℝ × ℝ)) (by simp)
          exact (ih fun t ht => hSubL t (List.mem_cons_of_mem _ ht)).union hd.1 hv_L hv_R
            (convex_convexHull ℝ _).isPreconnected
      exact hAttach tris (fun _ ht => ht)
    · intro hEdgeInSq
      have hOpenSqEq : {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} =
          Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
        ext p
        simp [Set.mem_prod, Set.mem_Ioo, abs_lt]
      have hConvSq : Convex ℝ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
        rw [hOpenSqEq]
        exact (convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)
      rw [hDiskEq]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, hxt⟩
      obtain ⟨hv1, hv2, hv3, _⟩ := hTriVerts t ht
      have hVertsIn : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact hEdgeInSq (hVertMemEdge Q t.1 hv1)
        · exact hEdgeInSq (hVertMemEdge Q t.2.1 hv2)
        · exact hEdgeInSq (hVertMemEdge Q t.2.2 hv3)
      exact convexHull_min hVertsIn hConvSq hxt

  have hOpenInt : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q → IsOpen (jordanInt2D Q) := by
    intro Q hQ
    rw [Metric.isOpen_iff]
    rintro p ⟨hpNotE, hwp⟩
    have hOpenCompl : IsOpen ((polyEdgeSet2D Q)ᶜ) := (hCompEdge Q).isClosed.isOpen_compl
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpenCompl p hpNotE
    refine ⟨r, hr, fun q hq => ?_⟩
    have hDisjBall : Disjoint (Metric.ball p r) (polyEdgeSet2D Q) :=
      Set.disjoint_left.mpr fun x hx hxE => hBall hx hxE
    have hwEq : wRay Q p = wRay Q q :=
      w_ray_engine_and_triangle.2.2.1 Q hQ.1 (Metric.ball p r)
        (convex_ball p r).isPreconnected hDisjBall p (Metric.mem_ball_self hr) q hq
    exact ⟨fun hqE => hBall hq hqE, fun hwq => hwp (hwEq.trans hwq)⟩

  have hNonemptyInt : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q → (jordanInt2D Q).Nonempty := by
    intro Q hQ
    have h0 : 0 < Q.length := by linarith [hQ.1]
    obtain ⟨δ₀, hδ₀, hJump⟩ := w_ray_engine_and_triangle.2.2.2.1 Q hQ ⟨0, h0⟩
    obtain ⟨hp_not, hm_not, hdiff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
    have hNeZeroOfSub : ∀ {z₁ z₂ : ℤ}, z₁ - z₂ = 1 → z₁ ≠ 0 ∨ z₂ ≠ 0 := by
      intro z₁ z₂ h; omega
    rcases hNeZeroOfSub hdiff with hnz | hnz
    · exact ⟨_, hp_not, hnz⟩
    · exact ⟨_, hm_not, hnz⟩

  have hOffDichot : ∀ (Q : List (ℝ × ℝ)) (S : Set (ℝ × ℝ)),
      IsSimplePoly2D Q → S.Nonempty → IsPreconnected S → Disjoint S (polyEdgeSet2D Q) →
      S ⊆ jordanInt2D Q ∨ Disjoint S (jordanDisk2D Q) := by
    rintro Q S hQ ⟨x₀, hx₀⟩ hPre hDisj
    by_cases hw0 : wRay Q x₀ = 0
    · right
      rw [Set.disjoint_left]
      rintro x hx (hxE | ⟨_, hwx⟩)
      · exact Set.disjoint_left.mp hDisj hx hxE
      · exact hwx ((w_ray_engine_and_triangle.2.2.1 Q hQ.1 S hPre hDisj x₀ hx₀ x hx).symm.trans hw0)
    · left
      intro x hx
      exact ⟨Set.disjoint_left.mp hDisj hx,
        fun hwx => hw0 ((w_ray_engine_and_triangle.2.2.1 Q hQ.1 S hPre hDisj x₀ hx₀ x hx).trans hwx)⟩

  have hEdgeDichot : ∀ (Q Q' : List (ℝ × ℝ)),
      IsSimplePoly2D Q → IsSimplePoly2D Q' → Disjoint (polyEdgeSet2D Q) (polyEdgeSet2D Q') →
      polyEdgeSet2D Q' ⊆ jordanInt2D Q ∨ Disjoint (polyEdgeSet2D Q') (jordanDisk2D Q) :=
    fun Q Q' hQ hQ' hDisj =>
      hOffDichot Q (polyEdgeSet2D Q') hQ (hEdgeNe Q' hQ') (hPreconnEdge Q' hQ') hDisj.symm

  have hNoMutualNest : ∀ (Q Q' : List (ℝ × ℝ)),
      IsSimplePoly2D Q → IsSimplePoly2D Q' →
      polyEdgeSet2D Q' ⊆ jordanInt2D Q →
      polyEdgeSet2D Q ⊆ jordanInt2D Q' → False := by
    intro Q Q' hQ hQ' hQ'inQ hQinQ'
    let K : Set (ℝ × ℝ) := jordanDisk2D Q ∪ jordanDisk2D Q'
    let U : Set (ℝ × ℝ) := jordanInt2D Q ∪ jordanInt2D Q'
    have hCompK : IsCompact K := (hPolyDiskProps Q hQ).1.union (hPolyDiskProps Q' hQ').1
    have hNeK : K.Nonempty :=
      (hEdgeNe Q hQ).mono (Set.subset_union_left.trans Set.subset_union_left)
    have hOpenU : IsOpen U := (hOpenInt Q hQ).union (hOpenInt Q' hQ')
    have hKU : K ⊆ U := by
      rintro x ((hxE | hxI) | (hxE' | hxI'))
      · exact Or.inr (hQinQ' hxE)
      · exact Or.inl hxI
      · exact Or.inl (hQ'inQ hxE')
      · exact Or.inr hxI'
    have hUK : U ⊆ K :=
      Set.union_subset_union Set.subset_union_right Set.subset_union_right
    obtain ⟨p_max, hp_max, hMax⟩ := hCompK.exists_isMaxOn hNeK continuous_fst.continuousOn
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpenU p_max (hKU hp_max)
    let q : ℝ × ℝ := (p_max.1 + r / 2, p_max.2)
    have hq_ball : q ∈ Metric.ball p_max r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [q, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (by linarith)]
      exact max_lt (by linarith) hr
    have hq_K : q ∈ K := hUK (hBall hq_ball)
    have hle : q.1 ≤ p_max.1 := isMaxOn_iff.mp hMax q hq_K
    dsimp only [q] at hle
    linarith

  have hNestTrans : ∀ (Q Q' : List (ℝ × ℝ)),
      IsSimplePoly2D Q → IsSimplePoly2D Q' → Disjoint (polyEdgeSet2D Q) (polyEdgeSet2D Q') →
      polyEdgeSet2D Q' ⊆ jordanInt2D Q → jordanDisk2D Q' ⊆ jordanInt2D Q := by
    intro Q Q' hQ hQ' hDisj hNest
    have hNotRev : ¬ (polyEdgeSet2D Q ⊆ jordanInt2D Q') :=
      fun hRev => hNoMutualNest Q Q' hQ hQ' hNest hRev
    have hDisjQ : Disjoint (polyEdgeSet2D Q) (jordanDisk2D Q') := by
      rcases hEdgeDichot Q' Q hQ' hQ hDisj.symm with hRev | hD
      · exact absurd hRev hNotRev
      · exact hD
    obtain ⟨x₀, hx₀⟩ := hEdgeNe Q' hQ'
    have hDiskNe : (jordanDisk2D Q').Nonempty := ⟨x₀, Or.inl hx₀⟩
    rcases hOffDichot Q (jordanDisk2D Q') hQ hDiskNe (hPolyDiskProps Q' hQ').2.1 hDisjQ.symm with
      hSub | hDisjDisks
    · exact hSub
    · exfalso
      exact Set.disjoint_left.mp hDisjDisks (Or.inl hx₀) (Or.inr (hNest hx₀))

  have hNonNestDichot : ∀ (Q Q' : List (ℝ × ℝ)),
      IsSimplePoly2D Q → IsSimplePoly2D Q' → Disjoint (polyEdgeSet2D Q) (polyEdgeSet2D Q') →
      ¬ (polyEdgeSet2D Q' ⊆ jordanInt2D Q) →
      (jordanDisk2D Q ⊆ jordanInt2D Q' ∨ Disjoint (jordanDisk2D Q) (jordanDisk2D Q')) := by
    intro Q Q' hQ hQ' hDisj hNotNest
    have hDisjQ' : Disjoint (polyEdgeSet2D Q') (jordanDisk2D Q) := by
      rcases hEdgeDichot Q Q' hQ hQ' hDisj with hNest | hD
      · exact absurd hNest hNotNest
      · exact hD
    have hDiskNe : (jordanDisk2D Q).Nonempty := (hEdgeNe Q hQ).mono Set.subset_union_left
    exact hOffDichot Q' (jordanDisk2D Q) hQ' hDiskNe (hPolyDiskProps Q hQ).2.1 hDisjQ'.symm

  have hArcDisjDisk : ∀ (A Q : List (ℝ × ℝ)),
      IsProperSimpleArc2D A → IsSimplePoly2D Q →
      polyEdgeSet2D Q ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      Disjoint (polyArcSet2D A) (polyEdgeSet2D Q) →
      Disjoint (polyArcSet2D A) (jordanDisk2D Q) := by
    intro A Q hA hQ hSubQ hDisj
    have h2 : 2 ≤ A.length := hA.1
    let a₀ : ℝ × ℝ := A[0]'(by omega)
    have ha₀ : a₀ ∈ polyArcSet2D A :=
      Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, left_mem_segment ℝ _ _⟩
    have hMax1 : max (|a₀.1|) (|a₀.2|) = 1 :=
      (hA.2.2.2.2.2 a₀ ha₀).mpr ⟨by omega, Or.inl rfl⟩
    rcases hOffDichot Q (polyArcSet2D A) hQ ⟨a₀, ha₀⟩ (hPreconnArc A hA) hDisj with hIn | hD
    · exfalso
      have ha₀_sq : a₀ ∈ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
        (hPolyDiskProps Q hQ).2.2 hSubQ (Or.inr (hIn ha₀))
      have hlt : max (|a₀.1|) (|a₀.2|) < 1 := max_lt ha₀_sq.1 ha₀_sq.2
      linarith
    · exact hD

  have hPW_append : ∀ (A B : List (Set (ℝ × ℝ))),
      List.Pairwise Disjoint (A ++ B) →
      List.Pairwise Disjoint A ∧ List.Pairwise Disjoint B ∧ (∀ a ∈ A, ∀ b ∈ B, Disjoint a b) := by
    intro A B hPWA
    induction A with
    | nil =>
      exact ⟨List.Pairwise.nil, hPWA, fun _ ha => by cases ha⟩
    | cons hd tl ih =>
      rw [List.cons_append, List.pairwise_cons] at hPWA
      obtain ⟨hA, hB, hCross⟩ := ih hPWA.2
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx => hPWA.1 x (List.mem_append_left _ hx), hA⟩, hB, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | hatl
      · exact hPWA.1 b (List.mem_append_right _ hb)
      · exact hCross a hatl b hb

  have hPW_eq_or_disj : ∀ (L : List (Set (ℝ × ℝ))),
      List.Pairwise Disjoint L → ∀ A ∈ L, ∀ B ∈ L, A = B ∨ Disjoint A B := by
    intro L hPWL
    induction L with
    | nil => intro A hA; cases hA
    | cons hd tl ih =>
      rw [List.pairwise_cons] at hPWL
      intro A hA B hB
      rcases List.mem_cons.mp hA with rfl | hAtl <;> rcases List.mem_cons.mp hB with rfl | hBtl
      · exact Or.inl rfl
      · exact Or.inr (hPWL.1 _ hBtl)
      · exact Or.inr (hPWL.1 _ hAtl).symm
      · exact ih hPWL.2 _ hAtl _ hBtl

  obtain ⟨hPW_cir, _, hPW_cross⟩ := hPW_append _ _ hPW

  let pairComp : (List (ℝ × ℝ) × List (ℝ × ℝ)) → Bool → List (ℝ × ℝ) :=
    fun P b => if b then P.2 else P.1

  have hIdxDisjGen : ∀ (L : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      List.Pairwise Disjoint (L.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) →
      ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < L.length) (hk₂ : k₂ < L.length) (b₁ b₂ : Bool),
        (k₁, b₁) ≠ (k₂, b₂) →
        Disjoint (polyEdgeSet2D (pairComp (L[k₁]'hk₁) b₁))
                 (polyEdgeSet2D (pairComp (L[k₂]'hk₂) b₂)) := by
    intro L
    induction L with
    | nil =>
      intro _ k₁ _ hk₁
      cases hk₁
    | cons hd tl ih =>
      intro hPWL k₁ k₂ hk₁ hk₂ b₁ b₂ hne
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        List.pairwise_cons] at hPWL
      have hPW2 := List.pairwise_cons.mp hPWL.2
      have hMemTl : ∀ (k : ℕ) (hk : k < tl.length) (b : Bool),
          polyEdgeSet2D (pairComp (tl[k]'hk) b) ∈
            tl.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2]) := by
        intro k hk b
        refine List.mem_flatMap.mpr ⟨tl[k]'hk, List.getElem_mem hk, ?_⟩
        cases b <;> simp [pairComp]
      cases k₁ with
      | zero =>
        cases k₂ with
        | zero =>
          simp only [List.getElem_cons_zero]
          cases b₁ <;> cases b₂
          · exact absurd rfl hne
          · exact hPWL.1 _ List.mem_cons_self
          · exact (hPWL.1 _ List.mem_cons_self).symm
          · exact absurd rfl hne
        | succ k₂' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hk₂' : k₂' < tl.length := Nat.lt_of_succ_lt_succ hk₂
          cases b₁
          · exact hPWL.1 _ (List.mem_cons_of_mem _ (hMemTl k₂' hk₂' b₂))
          · exact hPW2.1 _ (hMemTl k₂' hk₂' b₂)
      | succ k₁' =>
        cases k₂ with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hk₁' : k₁' < tl.length := Nat.lt_of_succ_lt_succ hk₁
          cases b₂
          · exact (hPWL.1 _ (List.mem_cons_of_mem _ (hMemTl k₁' hk₁' b₁))).symm
          · exact (hPW2.1 _ (hMemTl k₁' hk₁' b₁)).symm
        | succ k₂' =>
          simp only [List.getElem_cons_succ]
          exact ih hPW2.2 k₁' k₂' (Nat.lt_of_succ_lt_succ hk₁) (Nat.lt_of_succ_lt_succ hk₂)
            b₁ b₂ (fun h => hne (by injection h with hk hb; subst hk hb; rfl))

  let Idx : Type := Fin cirPairs.length × Bool
  let cirAt : Idx → List (ℝ × ℝ) := fun u => pairComp (cirPairs[u.1.val]'u.1.isLt) u.2

  have hIdxDisj : ∀ u v : Idx, u ≠ v →
      Disjoint (polyEdgeSet2D (cirAt u)) (polyEdgeSet2D (cirAt v)) := by
    intro u v huv
    refine hIdxDisjGen cirPairs hPW_cir u.1.val v.1.val u.1.isLt v.1.isLt u.2 v.2 ?_
    intro hEq
    apply huv
    injection hEq with hk hb
    exact Prod.ext (Fin.ext hk) hb

  have hCirAtProps : ∀ u : Idx,
      IsSimplePoly2D (cirAt u) ∧ (cirAt u).Nodup ∧
      polyEdgeSet2D (cirAt u) ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} := by
    intro u
    have hP := hCir _ (List.getElem_mem u.1.isLt)
    rcases u with ⟨k, b⟩
    cases b
    · exact ⟨hP.1, hP.2.1, hP.2.2.1⟩
    · exact ⟨hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩

  let nestSet : Idx → Finset Idx :=
    fun u => Finset.univ.filter (fun v => polyEdgeSet2D (cirAt v) ⊆ jordanInt2D (cirAt u))

  have hIrrefl : ∀ w : Idx, w ∉ nestSet w := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨x, hx⟩ := hEdgeNe (cirAt w) (hCirAtProps w).1
    exact (hw.2 hx).1 hx

  have hLenPos : 0 < cirPairs.length := List.length_pos_of_ne_nil hCirNe
  have hUnivNe : (Finset.univ : Finset Idx).Nonempty :=
    ⟨(⟨0, hLenPos⟩, false), Finset.mem_univ _⟩

  obtain ⟨u_min, _, hMinCard⟩ :=
    Finset.exists_min_image (Finset.univ : Finset Idx) (fun u => (nestSet u).card) hUnivNe

  have hEmptyMin : ∀ v : Idx, ¬ (polyEdgeSet2D (cirAt v) ⊆ jordanInt2D (cirAt u_min)) := by
    intro v hvNest
    have hv_mem : v ∈ nestSet u_min := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvNest⟩
    have hv_ne : u_min ≠ v := fun hEq => hIrrefl v (hEq ▸ hv_mem)
    have hDisjUV : Disjoint (polyEdgeSet2D (cirAt u_min)) (polyEdgeSet2D (cirAt v)) :=
      hIdxDisj u_min v hv_ne
    have hDiskSub : jordanDisk2D (cirAt v) ⊆ jordanInt2D (cirAt u_min) :=
      hNestTrans (cirAt u_min) (cirAt v) (hCirAtProps u_min).1 (hCirAtProps v).1 hDisjUV hvNest
    have hSubFin : nestSet v ⊆ nestSet u_min := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ w, hw.2.trans (Set.subset_union_right.trans hDiskSub)⟩
    have hNeFin : nestSet v ≠ nestSet u_min := fun hEq => hIrrefl v (hEq.symm ▸ hv_mem)
    have hSSub : nestSet v ⊂ nestSet u_min := lt_of_le_of_ne hSubFin hNeFin
    have hCardLt : (nestSet v).card < (nestSet u_min).card := Finset.card_lt_card hSSub
    have hCardLe : (nestSet u_min).card ≤ (nestSet v).card := hMinCard v (Finset.mem_univ v)
    omega

  let k_min : Fin cirPairs.length := u_min.1
  let b_min : Bool := u_min.2
  let P_star : List (ℝ × ℝ) × List (ℝ × ℝ) := cirPairs[k_min.val]'k_min.isLt
  have hP_star_mem : P_star ∈ cirPairs := List.getElem_mem k_min.isLt
  let u₂ : Idx := (k_min, !b_min)
  let C₁ : List (ℝ × ℝ) := cirAt u_min
  let C₂ : List (ℝ × ℝ) := cirAt u₂

  have hu_ne_u2 : u_min ≠ u₂ := by
    intro hEq
    have hb : b_min = !b_min := congrArg Prod.snd hEq
    cases b_min <;> simp at hb

  have hSimp_C1 : IsSimplePoly2D C₁ := (hCirAtProps u_min).1
  have hNodup_C1 : C₁.Nodup := (hCirAtProps u_min).2.1
  have hEdgeSq_C1 : polyEdgeSet2D C₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
    (hCirAtProps u_min).2.2
  have hSimp_C2 : IsSimplePoly2D C₂ := (hCirAtProps u₂).1
  have hNodup_C2 : C₂.Nodup := (hCirAtProps u₂).2.1
  have hEdgeSq_C2 : polyEdgeSet2D C₂ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
    (hCirAtProps u₂).2.2

  have hCompDisk_C1 : IsCompact (jordanDisk2D C₁) := (hPolyDiskProps C₁ hSimp_C1).1
  have hDiskSq_C1 : jordanDisk2D C₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
    (hPolyDiskProps C₁ hSimp_C1).2.2 hEdgeSq_C1
  have hCompDisk_C2 : IsCompact (jordanDisk2D C₂) := (hPolyDiskProps C₂ hSimp_C2).1
  have hDiskSq_C2 : jordanDisk2D C₂ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
    (hPolyDiskProps C₂ hSimp_C2).2.2 hEdgeSq_C2

  have hOpenInt_C1 : IsOpen (jordanInt2D C₁) := hOpenInt C₁ hSimp_C1
  have hOpenInt_C2 : IsOpen (jordanInt2D C₂) := hOpenInt C₂ hSimp_C2
  have hNeInt_C1 : (jordanInt2D C₁).Nonempty := hNonemptyInt C₁ hSimp_C1
  have hNeInt_C2 : (jordanInt2D C₂).Nonempty := hNonemptyInt C₂ hSimp_C2

  have hC1_in_Pstar : C₁ = P_star.1 ∨ C₁ = P_star.2 := by
    dsimp only [C₁, cirAt, pairComp, P_star, k_min]
    cases u_min.2
    · exact Or.inl rfl
    · exact Or.inr rfl

  have hC2_in_Pstar : C₂ = P_star.1 ∨ C₂ = P_star.2 := by
    dsimp only [C₂, u₂, cirAt, pairComp, P_star, b_min]
    cases u_min.2
    · exact Or.inr rfl
    · exact Or.inl rfl

  have hMatch12 : ∀ p ∈ polyEdgeSet2D C₁,
      ∃ q ∈ polyEdgeSet2D C₂, F (mkCubePt p 0) = F (mkCubePt q 0) := by
    have hP := hCir P_star hP_star_mem
    dsimp only [C₁, C₂, u₂, cirAt, pairComp, P_star, k_min, b_min]
    cases u_min.2
    · exact hP.2.2.2.2.2.2.1
    · intro p hp
      obtain ⟨q, hq, heq⟩ := hP.2.2.2.2.2.2.2 p hp
      exact ⟨q, hq, heq.symm⟩

  have hMatch21 : ∀ q ∈ polyEdgeSet2D C₂,
      ∃ p ∈ polyEdgeSet2D C₁, F (mkCubePt p 0) = F (mkCubePt q 0) := by
    have hP := hCir P_star hP_star_mem
    dsimp only [C₁, C₂, u₂, cirAt, pairComp, P_star, k_min, b_min]
    cases u_min.2
    · exact hP.2.2.2.2.2.2.2
    · intro q hq
      obtain ⟨p, hp, heq⟩ := hP.2.2.2.2.2.2.1 q hq
      exact ⟨p, hp, heq.symm⟩

  have hDisj_C1_C2 : Disjoint (polyEdgeSet2D C₁) (polyEdgeSet2D C₂) :=
    hIdxDisj u_min u₂ hu_ne_u2

  have hC1_C2_dichot :
      jordanDisk2D C₁ ⊆ jordanInt2D C₂ ∨ Disjoint (jordanDisk2D C₁) (jordanDisk2D C₂) :=
    hNonNestDichot C₁ C₂ hSimp_C1 hSimp_C2 hDisj_C1_C2 (hEmptyMin u₂)

  have hDisj_DiskC1_EdgeC2 : Disjoint (jordanDisk2D C₁) (polyEdgeSet2D C₂) := by
    rcases hC1_C2_dichot with hSub | hDisjD
    · exact Set.disjoint_left.mpr fun x hx1 hx2 => (hSub hx1).1 hx2
    · exact Set.disjoint_left.mpr fun x hx1 hx2 => Set.disjoint_left.mp hDisjD hx1 (Or.inl hx2)

  have hC1_mem_cir : polyEdgeSet2D C₁ ∈
      cirPairs.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2]) := by
    refine List.mem_flatMap.mpr ⟨P_star, hP_star_mem, ?_⟩
    rcases hC1_in_Pstar with h1 | h2
    · simp [h1]
    · simp [h2]

  have hDisj_IntC1_Sing : Disjoint (jordanInt2D C₁) (diskSingSet F) := by
    rw [hSingEq, Set.disjoint_left]
    intro p hpInt hpUnion
    rcases Set.mem_iUnion₂.mp hpUnion with ⟨S, hS, hpS⟩
    rcases List.mem_append.mp hS with hSCir | hSArc
    · rcases List.mem_flatMap.mp hSCir with ⟨P, hP, hSP⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      have hFromIdx : ∃ v : Idx, S = polyEdgeSet2D (cirAt v) := by
        rcases hSP with rfl | rfl
        · exact ⟨(⟨k, hk⟩, false), rfl⟩
        · exact ⟨(⟨k, hk⟩, true), rfl⟩
      obtain ⟨v, rfl⟩ := hFromIdx
      by_cases hv : v = u_min
      · subst hv
        exact hpInt.1 hpS
      · have hDisjV : Disjoint (polyEdgeSet2D (cirAt v)) (jordanDisk2D C₁) := by
          rcases hEdgeDichot C₁ (cirAt v) hSimp_C1 (hCirAtProps v).1
              (hIdxDisj u_min v (Ne.symm hv)) with hNest | hD
          · exact absurd hNest (hEmptyMin v)
          · exact hD
        exact Set.disjoint_left.mp hDisjV hpS (Or.inr hpInt)
    · rcases List.mem_flatMap.mp hSArc with ⟨P, hP, hSP⟩
      have hDisjE : Disjoint S (polyEdgeSet2D C₁) :=
        (hPW_cross _ hC1_mem_cir S hSArc).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      rcases hSP with rfl | rfl
      · exact Set.disjoint_left.mp
          (hArcDisjDisk P.1 C₁ (hArc P hP).1 hSimp_C1 hEdgeSq_C1 hDisjE) hpS (Or.inr hpInt)
      · exact Set.disjoint_left.mp
          (hArcDisjDisk P.2 C₁ (hArc P hP).2.1 hSimp_C1 hEdgeSq_C1 hDisjE) hpS (Or.inr hpInt)

  have hGlobalUniq : ∀ q ∈ closedSquare2 1 \ polyEdgeSet2D C₂,
      ∀ p₁ ∈ jordanDisk2D C₁, F (mkCubePt q 0) = F (mkCubePt p₁ 0) → q = p₁ := by
    intro q hq p₁ hp₁ hFeq
    by_contra hne
    have hp₁_sq : p₁ ∈ closedSquare2 1 := hOpenSubClosedSq (hDiskSq_C1 hp₁)
    have hp₁_sing : p₁ ∈ diskSingSet F := ⟨hp₁_sq, q, hq.1, hne, hFeq.symm⟩
    rcases hp₁ with hp₁_edge | hp₁_int
    · obtain ⟨q₂, hq₂_edge, hFeq2⟩ := hMatch12 p₁ hp₁_edge
      have hq₂_sq : q₂ ∈ closedSquare2 1 := hOpenSubClosedSq (hEdgeSq_C2 hq₂_edge)
      rcases hNoTriple p₁ hp₁_sq q hq.1 q₂ hq₂_sq hFeq.symm hFeq2 with h1 | h2 | h3
      · exact hne h1.symm
      · exact Set.disjoint_left.mp hDisj_C1_C2 hp₁_edge (h2 ▸ hq₂_edge)
      · exact hq.2 (h3 ▸ hq₂_edge)
    · exact Set.disjoint_left.mp hDisj_IntC1_Sing hp₁_int hp₁_sing

  have hInj_C1 : Set.InjOn (fun p => F (mkCubePt p 0)) (jordanDisk2D C₁) := by
    intro p₁ hp₁ p₂ hp₂ hFeq
    have hp₂_mem : p₂ ∈ closedSquare2 1 \ polyEdgeSet2D C₂ :=
      ⟨hOpenSubClosedSq (hDiskSq_C1 hp₂), Set.disjoint_left.mp hDisj_DiskC1_EdgeC2 hp₂⟩
    exact (hGlobalUniq p₂ hp₂_mem p₁ hp₁ hFeq.symm).symm

  have hInj_C2 : Set.InjOn (fun q => F (mkCubePt q 0)) (polyEdgeSet2D C₂) := by
    intro q₁ hq₁ q₂ hq₂ hFeq
    obtain ⟨p₁, hp₁, hFeq1⟩ := hMatch21 q₁ hq₁
    have hp₁_sq : p₁ ∈ closedSquare2 1 := hOpenSubClosedSq (hEdgeSq_C1 hp₁)
    have hq₁_sq : q₁ ∈ closedSquare2 1 := hOpenSubClosedSq (hEdgeSq_C2 hq₁)
    have hq₂_sq : q₂ ∈ closedSquare2 1 := hOpenSubClosedSq (hEdgeSq_C2 hq₂)
    rcases hNoTriple p₁ hp₁_sq q₁ hq₁_sq q₂ hq₂_sq hFeq1 (hFeq1.trans hFeq) with h1 | h2 | h3
    · exact absurd (h1 ▸ hq₁) (Set.disjoint_left.mp hDisj_C1_C2 hp₁)
    · exact absurd (h2 ▸ hq₂) (Set.disjoint_left.mp hDisj_C1_C2 hp₁)
    · exact h3

  let keepPred : (List (ℝ × ℝ) × List (ℝ × ℝ)) → Bool := fun P =>
    decide (Disjoint (polyEdgeSet2D P.1) (jordanDisk2D C₂) ∧
            Disjoint (polyEdgeSet2D P.2) (jordanDisk2D C₂))
  let cirPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ)) := cirPairs.filter keepPred

  have hSub_cirPairs' : ∀ P ∈ cirPairs', P ∈ cirPairs :=
    fun _ hP => (List.mem_filter.mp hP).1

  have hLen_lt : cirPairs'.length < cirPairs.length := by
    rw [List.length_filter_lt_length_iff_exists]
    refine ⟨P_star, hP_star_mem, ?_⟩
    simp only [keepPred, decide_eq_true_eq]
    rintro ⟨hD1, hD2⟩
    obtain ⟨q₀, hq₀⟩ := hEdgeNe C₂ hSimp_C2
    have hNotDisj : ¬ Disjoint (polyEdgeSet2D C₂) (jordanDisk2D C₂) :=
      fun hD => Set.disjoint_left.mp hD hq₀ (Or.inl hq₀)
    rcases hC2_in_Pstar with hEq1 | hEq2
    · exact hNotDisj (hEq1 ▸ hD1)
    · exact hNotDisj (hEq2 ▸ hD2)

  let allCurves' : List (Set (ℝ × ℝ)) :=
    (cirPairs'.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
    (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))

  have hSub_all' : allCurves'.Sublist allCurves :=
    List.Sublist.append
      (List.Sublist.flatMap List.filter_sublist _)
      (List.Sublist.refl _)

  have hPW_all' : List.Pairwise Disjoint allCurves' :=
    List.Pairwise.sublist hSub_all' hPW

  have hC2_mem_cir : polyEdgeSet2D C₂ ∈
      cirPairs.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2]) := by
    refine List.mem_flatMap.mpr ⟨P_star, hP_star_mem, ?_⟩
    rcases hC2_in_Pstar with h1 | h2
    · simp [h1]
    · simp [h2]

  have hC2_mem_all : polyEdgeSet2D C₂ ∈ allCurves :=
    List.mem_append_left _ hC2_mem_cir

  have hArcCurveDisjC2 : ∀ S ∈ arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]),
      IsCompact S ∧ Disjoint S (jordanDisk2D C₂) := by
    intro S hSArc
    have hDisjE : Disjoint S (polyEdgeSet2D C₂) :=
      (hPW_cross _ hC2_mem_cir S hSArc).symm
    rcases List.mem_flatMap.mp hSArc with ⟨P, hP, hSP⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
    rcases hSP with rfl | rfl
    · exact ⟨hCompArc P.1, hArcDisjDisk P.1 C₂ (hArc P hP).1 hSimp_C2 hEdgeSq_C2 hDisjE⟩
    · exact ⟨hCompArc P.2, hArcDisjDisk P.2 C₂ (hArc P hP).2.1 hSimp_C2 hEdgeSq_C2 hDisjE⟩

  have hAllDichot : ∀ S ∈ allCurves,
      IsCompact S ∧ (S ⊆ jordanDisk2D C₂ ∨ Disjoint S (jordanDisk2D C₂)) := by
    intro S hS
    rcases List.mem_append.mp hS with hSCir | hSArc
    · rcases List.mem_flatMap.mp hSCir with ⟨P, hP, hSP⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      have hPolyCase : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q → polyEdgeSet2D Q ∈ allCurves →
          polyEdgeSet2D Q ⊆ jordanDisk2D C₂ ∨ Disjoint (polyEdgeSet2D Q) (jordanDisk2D C₂) := by
        intro Q hQ hQMem
        rcases hPW_eq_or_disj allCurves hPW _ hC2_mem_all _ hQMem with hEq | hDisjE
        · exact Or.inl (hEq ▸ Set.subset_union_left)
        · rcases hEdgeDichot C₂ Q hSimp_C2 hQ hDisjE with hSubI | hDisjD
          · exact Or.inl (hSubI.trans Set.subset_union_right)
          · exact Or.inr hDisjD
      rcases hSP with rfl | rfl
      · exact ⟨hCompEdge P.1, hPolyCase P.1 (hCir P hP).1 hS⟩
      · exact ⟨hCompEdge P.2, hPolyCase P.2 (hCir P hP).2.2.2.1 hS⟩
    · obtain ⟨hCompS, hDisjS⟩ := hArcCurveDisjC2 S hSArc
      exact ⟨hCompS, Or.inr hDisjS⟩

  have hPairDisjCir : ∀ P ∈ cirPairs, Disjoint (polyEdgeSet2D P.1) (polyEdgeSet2D P.2) := by
    intro P hP
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    exact hIdxDisj (⟨k, hk⟩, false) (⟨k, hk⟩, true) (fun h => by injection h with _ hb; cases hb)

  have hExtSingMem : ∀ p ∈ closedSquare2 1 \ jordanDisk2D C₂,
      ∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂,
      p ≠ q → F (mkCubePt p 0) = F (mkCubePt q 0) →
      p ∈ ⋃ S ∈ allCurves', S := by
    intro p hp q hq hpq hFeq
    have hp_sing : p ∈ diskSingSet F := ⟨hp.1, q, hq.1, hpq.symm, hFeq⟩
    rw [hSingEq] at hp_sing
    rcases Set.mem_iUnion₂.mp hp_sing with ⟨S, hS, hpS⟩
    rcases List.mem_append.mp hS with hSCir | hSArc
    · rcases List.mem_flatMap.mp hSCir with ⟨P, hP, hSP⟩
      obtain ⟨_, _, hSubP1, _, _, hSubP2, hMP12, hMP21⟩ := hCir P hP
      have hDisjP12 : Disjoint (polyEdgeSet2D P.1) (polyEdgeSet2D P.2) := hPairDisjCir P hP
      have hMemP1 : polyEdgeSet2D P.1 ∈ allCurves :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_self⟩)
      have hMemP2 : polyEdgeSet2D P.2 ∈ allCurves :=
        List.mem_append_left _
          (List.mem_flatMap.mpr ⟨P, hP, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      rcases hSP with rfl | rfl
      · have hD1 : Disjoint (polyEdgeSet2D P.1) (jordanDisk2D C₂) := by
          rcases (hAllDichot _ hMemP1).2 with hSub1 | hD
          · exact absurd (hSub1 hpS) hp.2
          · exact hD
        have hD2 : Disjoint (polyEdgeSet2D P.2) (jordanDisk2D C₂) := by
          rcases (hAllDichot _ hMemP2).2 with hSub2 | hD
          · exfalso
            obtain ⟨q', hq', hFeq'⟩ := hMP12 p hpS
            have hq'_sq : q' ∈ closedSquare2 1 := hOpenSubClosedSq (hSubP2 hq')
            rcases hNoTriple p hp.1 q hq.1 q' hq'_sq hFeq hFeq' with h1 | h2 | h3
            · exact hpq h1
            · exact Set.disjoint_left.mp hDisjP12 hpS (h2 ▸ hq')
            · exact hq.2 (h3 ▸ hSub2 hq')
          · exact hD
        have hP_in' : P ∈ cirPairs' :=
          List.mem_filter.mpr ⟨hP, by simp [keepPred, hD1, hD2]⟩
        exact Set.mem_iUnion₂.mpr
          ⟨polyEdgeSet2D P.1,
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨P, hP_in', List.mem_cons_self⟩),
            hpS⟩
      · have hD2 : Disjoint (polyEdgeSet2D P.2) (jordanDisk2D C₂) := by
          rcases (hAllDichot _ hMemP2).2 with hSub2 | hD
          · exact absurd (hSub2 hpS) hp.2
          · exact hD
        have hD1 : Disjoint (polyEdgeSet2D P.1) (jordanDisk2D C₂) := by
          rcases (hAllDichot _ hMemP1).2 with hSub1 | hD
          · exfalso
            obtain ⟨q', hq', hFeq'⟩ := hMP21 p hpS
            have hq'_sq : q' ∈ closedSquare2 1 := hOpenSubClosedSq (hSubP1 hq')
            rcases hNoTriple p hp.1 q hq.1 q' hq'_sq hFeq hFeq'.symm with h1 | h2 | h3
            · exact hpq h1
            · exact Set.disjoint_left.mp hDisjP12 (h2 ▸ hq') hpS
            · exact hq.2 (h3 ▸ hSub1 hq')
          · exact hD
        have hP_in' : P ∈ cirPairs' :=
          List.mem_filter.mpr ⟨hP, by simp [keepPred, hD1, hD2]⟩
        exact Set.mem_iUnion₂.mpr
          ⟨polyEdgeSet2D P.2,
            List.mem_append_left _
              (List.mem_flatMap.mpr ⟨P, hP_in', List.mem_cons_of_mem _ List.mem_cons_self⟩),
            hpS⟩
    · exact Set.mem_iUnion₂.mpr ⟨S, List.mem_append_right _ hSArc, hpS⟩

  let extCurves : List (Set (ℝ × ℝ)) :=
    allCurves.filter (fun S => decide (Disjoint S (jordanDisk2D C₂)))
  let K_sing_ext : Set (ℝ × ℝ) := ⋃ S ∈ extCurves, S

  have hComp_Kext : IsCompact K_sing_ext := by
    dsimp only [K_sing_ext]
    exact hCompListUnion _ extCurves (fun S => S)
      (fun S hS => (hAllDichot S (List.mem_filter.mp hS).1).1)

  have hDisj_Kext : Disjoint K_sing_ext (jordanDisk2D C₂) := by
    rw [Set.disjoint_left]
    intro p hpK hpC2
    rcases Set.mem_iUnion₂.mp hpK with ⟨S, hS, hpS⟩
    have hDS : Disjoint S (jordanDisk2D C₂) := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hS).2
    exact Set.disjoint_left.mp hDS hpS hpC2

  have hAll'_sub_Kext : ∀ S ∈ allCurves', S ⊆ K_sing_ext := by
    intro S hS' p hpS
    have hS_all : S ∈ allCurves := hSub_all'.subset hS'
    have hDisjS : Disjoint S (jordanDisk2D C₂) := by
      rcases List.mem_append.mp hS' with hSCir' | hSArc
      · rcases List.mem_flatMap.mp hSCir' with ⟨P, hP', hSP⟩
        have hKeep : Disjoint (polyEdgeSet2D P.1) (jordanDisk2D C₂) ∧
            Disjoint (polyEdgeSet2D P.2) (jordanDisk2D C₂) := by
          simpa only [keepPred, decide_eq_true_eq] using (List.mem_filter.mp hP').2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
        rcases hSP with rfl | rfl
        · exact hKeep.1
        · exact hKeep.2
      · exact (hArcCurveDisjC2 S hSArc).2
    exact Set.mem_iUnion₂.mpr ⟨S, List.mem_filter.mpr ⟨hS_all, by simp [hDisjS]⟩, hpS⟩

  have hExtSing_in_Kext :
      ∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂, q ∈ diskSingSet F → q ∈ K_sing_ext := by
    intro q hq hqSing
    rw [hSingEq] at hqSing
    rcases Set.mem_iUnion₂.mp hqSing with ⟨S, hS, hqS⟩
    rcases (hAllDichot S hS).2 with hSub | hDisjS
    · exact absurd (hSub hqS) hq.2
    · exact Set.mem_iUnion₂.mpr ⟨S, List.mem_filter.mpr ⟨hS, by simp [hDisjS]⟩, hqS⟩

  have hNeDisk_C2 : (jordanDisk2D C₂).Nonempty :=
    (hEdgeNe C₂ hSimp_C2).mono Set.subset_union_left
  let g_sup : ℝ × ℝ → ℝ := fun q => max (|q.1|) (|q.2|)
  have hCont_g : Continuous g_sup := (continuous_fst.abs).max (continuous_snd.abs)
  obtain ⟨q_max, hq_max, hMax_g⟩ :=
    hCompDisk_C2.exists_isMaxOn hNeDisk_C2 hCont_g.continuousOn
  have hg_lt_1 : g_sup q_max < 1 := max_lt (hDiskSq_C2 hq_max).1 (hDiskSq_C2 hq_max).2
  let d_bdry : ℝ := (1 - g_sup q_max) / 4
  have hd_bdry_pos : 0 < d_bdry := by
    dsimp only [d_bdry]
    linarith

  have hCont_mk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
    unfold mkCubePt BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  have hInj_mk0 : ∀ p q : ℝ × ℝ, mkCubePt p 0 = mkCubePt q 0 → p = q := by
    intro p q hEq
    have h0 : (mkCubePt p 0).ofLp 0 = (mkCubePt q 0).ofLp 0 := congrArg (fun v => v.ofLp 0) hEq
    have h1 : (mkCubePt p 0).ofLp 1 = (mkCubePt q 0).ofLp 1 := congrArg (fun v => v.ofLp 1) hEq
    dsimp [mkCubePt, BraidClosure.mkR3] at h0 h1
    exact Prod.ext h0 h1

  have hExists_dsep : ∃ d_sep : ℝ,
      0 < d_sep ∧ d_sep ≤ d_bdry ∧
      (∀ p ∈ K_sing_ext, ∀ q₂ ∈ jordanDisk2D C₂,
        2 * d_sep ≤ ‖mkCubePt p 0 - mkCubePt q₂ 0‖) := by
    by_cases hK_ne : K_sing_ext.Nonempty
    · let distFn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => ‖mkCubePt x.1 0 - mkCubePt x.2 0‖
      have hCont_dist : Continuous distFn :=
        ((hCont_mk0.comp continuous_fst).sub (hCont_mk0.comp continuous_snd)).norm
      obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin⟩ :=
        (hComp_Kext.prod hCompDisk_C2).exists_isMinOn
          (hK_ne.prod hNeDisk_C2) hCont_dist.continuousOn
      have hpq₀_ne : p₀ ≠ q₀ := fun hEq => Set.disjoint_left.mp hDisj_Kext hp₀ (hEq ▸ hq₀)
      have hmk_ne : mkCubePt p₀ 0 ≠ mkCubePt q₀ 0 := fun hEq => hpq₀_ne (hInj_mk0 p₀ q₀ hEq)
      have hm₀_pos : 0 < distFn (p₀, q₀) := norm_sub_pos_iff.mpr hmk_ne
      refine ⟨min d_bdry (distFn (p₀, q₀) / 4),
        lt_min hd_bdry_pos (by linarith), min_le_left _ _, ?_⟩
      intro p hp q₂ hq₂
      have hle : distFn (p₀, q₀) ≤ distFn (p, q₂) := isMinOn_iff.mp hMin (p, q₂) ⟨hp, hq₂⟩
      have hmin2 : min d_bdry (distFn (p₀, q₀) / 4) ≤ distFn (p₀, q₀) / 4 := min_le_right _ _
      dsimp only [distFn] at hle hm₀_pos hmin2
      linarith
    · refine ⟨d_bdry, hd_bdry_pos, le_rfl, ?_⟩
      intro p hp
      exact absurd ⟨p, hp⟩ hK_ne

  obtain ⟨d_sep, hd_sep_pos, hd_sep_le_bdry, hSep_Kext⟩ := hExists_dsep

  have hBdryMargin : ∀ q₂ ∈ jordanDisk2D C₂,
      |q₂.1| ≤ 1 - 2 * d_sep ∧ |q₂.2| ≤ 1 - 2 * d_sep := by
    intro q₂ hq₂
    have hle_max : g_sup q₂ ≤ g_sup q_max := isMaxOn_iff.mp hMax_g q₂ hq₂
    have h1 : |q₂.1| ≤ g_sup q_max := le_trans (le_max_left _ _) hle_max
    have h2 : |q₂.2| ≤ g_sup q_max := le_trans (le_max_right _ _) hle_max
    dsimp only [d_bdry] at hd_sep_le_bdry
    exact ⟨by linarith, by linarith⟩

  have hCollarClean : ∀ q ∈ closedSquare2 1 \ jordanDisk2D C₂,
      (∃ q₂ ∈ jordanDisk2D C₂, ‖mkCubePt q 0 - mkCubePt q₂ 0‖ < 2 * d_sep) →
      q ∉ diskSingSet F := by
    rintro q hq ⟨q₂, hq₂, hlt⟩ hqSing
    have hge := hSep_Kext q (hExtSing_in_Kext q hq hqSing) q₂ hq₂
    linarith

  have hSep_all' : ∀ S ∈ allCurves', ∀ p ∈ S, ∀ q₂ ∈ jordanDisk2D C₂,
      2 * d_sep ≤ ‖mkCubePt p 0 - mkCubePt q₂ 0‖ :=
    fun S hS p hp q₂ hq₂ => hSep_Kext p (hAll'_sub_Kext S hS hp) q₂ hq₂

  exact ⟨C₁, C₂, cirPairs', d_sep,
    hLen_lt,
    hSimp_C1, hNodup_C1,
    hSimp_C2, hNodup_C2,
    hDiskSq_C1, hDiskSq_C2,
    hCompDisk_C1, hCompDisk_C2,
    hOpenInt_C1, hOpenInt_C2,
    hNeInt_C1, hNeInt_C2,
    hMatch12, hMatch21,
    hDisj_C1_C2, hDisj_IntC1_Sing,
    hInj_C1, hInj_C2,
    hC1_C2_dichot,
    hd_sep_pos, hBdryMargin, hCollarClean,
    hSub_cirPairs',
    hPW_all', hSep_all', hExtSingMem, hGlobalUniq⟩

