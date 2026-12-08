import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem deck_chamber_refinement_and_local_germs : ∀ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (planes_til : List (R3 × ℝ)),
      IsValidDeckInvolutionData d₀ D_til Θ deckPieces →
      ∃ (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
        (deckPlanes richPlanes : List (R3 × ℝ)),
        IsCleanDeckChamberSystem d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes :=
by
  classical
  intro d₀ D_til Θ deckPieces planes_til hDeck
  rcases hDeck with ⟨hd₀_pos, hd₀_lt, _, hD_sub, hD_eq, hDeckPieces, _, hMaps_Θ,
    hInv_Θ, hRim_Θ, hOpen_Θ⟩

  
  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  have hNormSq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at h
    have h0 : ‖u.ofLp 0‖ ^ 2 = u 0 ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    have h1 : ‖u.ofLp 1‖ ^ 2 = u 1 ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    have h2 : ‖u.ofLp 2‖ ^ 2 = u 2 ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    linarith

  have hCoordLeNorm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

  have hMkR3 : ∀ a b c : ℝ,
      (BraidClosure.mkR3 a b c) 0 = a ∧
      (BraidClosure.mkR3 a b c) 1 = b ∧
      (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c
    refine ⟨?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3]

  have hCubePlanesProp : ∀ p ∈ pullbackCubePlanes 1, p.1 ≠ 0 ∧ p.2 = 1 := by
    intro p hp
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun h0 => ?_, rfl⟩
      have hc := congrArg (fun u : R3 => u 0) h0
      simp [BraidClosure.mkR3] at hc
    · refine ⟨fun h0 => ?_, rfl⟩
      have hc := congrArg (fun u : R3 => u 0) h0
      simp [BraidClosure.mkR3] at hc
    · refine ⟨fun h0 => ?_, rfl⟩
      have hc := congrArg (fun u : R3 => u 1) h0
      simp [BraidClosure.mkR3] at hc
    · refine ⟨fun h0 => ?_, rfl⟩
      have hc := congrArg (fun u : R3 => u 1) h0
      simp [BraidClosure.mkR3] at hc
    · refine ⟨fun h0 => ?_, rfl⟩
      have hc := congrArg (fun u : R3 => u 2) h0
      simp [BraidClosure.mkR3] at hc
    · refine ⟨fun h0 => ?_, rfl⟩
      have hc := congrArg (fun u : R3 => u 2) h0
      simp [BraidClosure.mkR3] at hc

  have hCubeClosedIff : ∀ x : R3,
      (∀ p ∈ pullbackCubePlanes 1, inner ℝ p.1 x ≤ p.2) ↔ x ∈ closedCube3 1 := by
    intro x
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInner]
    have hm1 := hMkR3 1 0 0
    have hm2 := hMkR3 (-1) 0 0
    have hm3 := hMkR3 0 1 0
    have hm4 := hMkR3 0 (-1) 0
    have hm5 := hMkR3 0 0 1
    have hm6 := hMkR3 0 0 (-1)
    rw [hm1.1, hm1.2.1, hm1.2.2, hm2.1, hm2.2.1, hm2.2.2,
        hm3.1, hm3.2.1, hm3.2.2, hm4.1, hm4.2.1, hm4.2.2,
        hm5.1, hm5.2.1, hm5.2.2, hm6.1, hm6.2.1, hm6.2.2]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hx
      have h0 := abs_le.mp (hx 0)
      have h1 := abs_le.mp (hx 1)
      have h2 := abs_le.mp (hx 2)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hCubeOpenIff : ∀ x : R3,
      (∀ p ∈ pullbackCubePlanes 1, inner ℝ p.1 x < p.2) ↔ x ∈ openCube3 1 := by
    intro x
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInner]
    have hm1 := hMkR3 1 0 0
    have hm2 := hMkR3 (-1) 0 0
    have hm3 := hMkR3 0 1 0
    have hm4 := hMkR3 0 (-1) 0
    have hm5 := hMkR3 0 0 1
    have hm6 := hMkR3 0 0 (-1)
    rw [hm1.1, hm1.2.1, hm1.2.2, hm2.1, hm2.2.1, hm2.2.2,
        hm3.1, hm3.2.1, hm3.2.2, hm4.1, hm4.2.1, hm4.2.2,
        hm5.1, hm5.2.1, hm5.2.2, hm6.1, hm6.2.1, hm6.2.2]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| < 1; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · change |x 1| < 1; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · change |x 2| < 1; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro hx
      have h0 := abs_lt.mp (hx 0)
      have h1 := abs_lt.mp (hx 1)
      have h2 := abs_lt.mp (hx 2)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hOpenSubClosed : openCube3 1 ⊆ closedCube3 1 :=
    fun _ hx i => le_of_lt (hx i)

  have hBallSubOpenCube : ∀ y : R3, y ∈ openCube3 1 →
      ∃ r_c : ℝ, 0 < r_c ∧ Metric.ball y r_c ⊆ openCube3 1 := by
    intro y hy
    let r_c : ℝ := min (1 - |y 0|) (min (1 - |y 1|) (1 - |y 2|))
    have hy0 : |y 0| < 1 := hy 0
    have hy1 : |y 1| < 1 := hy 1
    have hy2 : |y 2| < 1 := hy 2
    have hr_c : 0 < r_c := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    refine ⟨r_c, hr_c, ?_⟩
    intro x hx i
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hle0 : r_c ≤ 1 - |y 0| := min_le_left _ _
    have hle1 : r_c ≤ 1 - |y 1| := le_trans (min_le_right _ _) (min_le_left _ _)
    have hle2 : r_c ≤ 1 - |y 2| := le_trans (min_le_right _ _) (min_le_right _ _)
    fin_cases i
    · change |x 0| < 1
      have hdiff : |x 0 - y 0| ≤ ‖x - y‖ := hCoordLeNorm (x - y) 0
      have htri : |x 0| ≤ |x 0 - y 0| + |y 0| := by
        simpa only [sub_add_cancel] using abs_add_le (x 0 - y 0) (y 0)
      linarith
    · change |x 1| < 1
      have hdiff : |x 1 - y 1| ≤ ‖x - y‖ := hCoordLeNorm (x - y) 1
      have htri : |x 1| ≤ |x 1 - y 1| + |y 1| := by
        simpa only [sub_add_cancel] using abs_add_le (x 1 - y 1) (y 1)
      linarith
    · change |x 2| < 1
      have hdiff : |x 2 - y 2| ≤ ‖x - y‖ := hCoordLeNorm (x - y) 2
      have htri : |x 2| ≤ |x 2 - y 2| + |y 2| := by
        simpa only [sub_add_cancel] using abs_add_le (x 2 - y 2) (y 2)
      linarith

  
  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p rest ih =>
      have hEq : polyCellSet (p :: rest) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hPolyStrictOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H
    induction H with
    | nil =>
      have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
        ext x; simp
      rw [hEq]; exact isOpen_univ
    | cons p rest ih =>
      have hEq : {x : R3 | ∀ q ∈ p :: rest, inner ℝ q.1 x < q.2} =
          {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ rest, inner ℝ q.1 x < q.2} := by
        ext x; simp
      rw [hEq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  have hPolyIntEq : ∀ H : PolyCell3, (∀ p ∈ H, p.1 ≠ 0) →
      interior (polyCellSet H) = {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H hNz
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx p hp
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr (hNz p hp)
      have hp_ne : ‖p.1‖ ≠ 0 := ne_of_gt hp_pos
      let s : ℝ := ε / (2 * ‖p.1‖)
      have hs_pos : 0 < s := div_pos hε (by linarith)
      let z : R3 := x + s • p.1
      have hz_ball : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, show z - x = s • p.1 by dsimp [z]; abel,
          norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        have hcalc : s * ‖p.1‖ = ε / 2 := by
          dsimp [s]; field_simp [hp_ne]
        linarith
      have hz_cell : z ∈ polyCellSet H := hBall hz_ball
      have hle : inner ℝ p.1 z ≤ p.2 := hz_cell p hp
      have hiz : inner ℝ p.1 z = inner ℝ p.1 x + (ε / 2) * ‖p.1‖ := by
        dsimp [z]
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
        dsimp [s]
        field_simp [hp_ne]
      have hprod_pos : 0 < (ε / 2) * ‖p.1‖ := mul_pos (by linarith) hp_pos
      linarith
    · exact interior_maximal (fun x hx p hp => le_of_lt (hx p hp)) (hPolyStrictOpen H)

  have hPolySegInt : ∀ H : PolyCell3, (∀ p ∈ H, p.1 ≠ 0) →
      ∀ x ∈ polyCellSet H, ∀ u ∈ interior (polyCellSet H), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 - t) • x + t • u ∈ interior (polyCellSet H) := by
    intro H hNz x hx u hu t ht
    rw [hPolyIntEq H hNz] at hu ⊢
    intro p hp
    have hx_p : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hu_p : inner ℝ p.1 u < p.2 := hu p hp
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith only [ht.2]
    have h1 : (1 - t) * inner ℝ p.1 x ≤ (1 - t) * p.2 :=
      mul_le_mul_of_nonneg_left hx_p (le_of_lt ht1)
    have h2 : t * inner ℝ p.1 u < t * p.2 :=
      mul_lt_mul_of_pos_left hu_p ht0
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linarith only [h1, h2]

  
  have hBallAvoid : ∀ L : List (R3 × ℝ), (∀ h ∈ L, h.1 ≠ 0) →
      ∀ (c : R3) (r : ℝ), 0 < r → ∃ z ∈ Metric.ball c r, ∀ h ∈ L, inner ℝ h.1 z ≠ h.2 := by
    intro L
    induction L with
    | nil =>
      intro _ c r hr
      exact ⟨c, Metric.mem_ball_self hr, by simp⟩
    | cons h rest ih =>
      intro hNz c r hr
      have hh_nz : h.1 ≠ 0 := hNz h List.mem_cons_self
      have hh_pos : 0 < ‖h.1‖ := norm_pos_iff.mpr hh_nz
      have hh_ne : ‖h.1‖ ≠ 0 := ne_of_gt hh_pos
      have hRest_nz : ∀ q ∈ rest, q.1 ≠ 0 := fun q hq => hNz q (List.mem_cons_of_mem h hq)
      let c' : R3 := if inner ℝ h.1 c = h.2 then c + (r / (2 * ‖h.1‖)) • h.1 else c
      have hc'_dist : dist c' c ≤ r / 2 := by
        dsimp only [c']
        split_ifs with heq
        · rw [dist_eq_norm, show c + (r / (2 * ‖h.1‖)) • h.1 - c = (r / (2 * ‖h.1‖)) • h.1 by abel,
            norm_smul, Real.norm_of_nonneg (le_of_lt (div_pos hr (by linarith)))]
          have hcalc : (r / (2 * ‖h.1‖)) * ‖h.1‖ = r / 2 := by field_simp [hh_ne]
          linarith
        · rw [dist_self]; linarith
      have hc'_ne : inner ℝ h.1 c' ≠ h.2 := by
        dsimp only [c']
        split_ifs with heq
        · rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
          have hcalc : (r / (2 * ‖h.1‖)) * ‖h.1‖ ^ 2 = (r / 2) * ‖h.1‖ := by
            field_simp [hh_ne]
          have hpos : 0 < (r / 2) * ‖h.1‖ := mul_pos (by linarith) hh_pos
          linarith
        · exact heq
      have hgap_pos : 0 < |inner ℝ h.1 c' - h.2| := abs_pos.mpr (sub_ne_zero.mpr hc'_ne)
      let r' : ℝ := min (r / 4) (|inner ℝ h.1 c' - h.2| / (2 * ‖h.1‖))
      have hr'_pos : 0 < r' := lt_min (by linarith) (div_pos hgap_pos (by linarith))
      obtain ⟨z, hz_ball, hz_avoid⟩ := ih hRest_nz c' r' hr'_pos
      have hz_dist' : dist z c' < r' := Metric.mem_ball.mp hz_ball
      have hr'_le1 : r' ≤ r / 4 := min_le_left _ _
      have hr'_le2 : r' ≤ |inner ℝ h.1 c' - h.2| / (2 * ‖h.1‖) := min_le_right _ _
      refine ⟨z, Metric.mem_ball.mpr ?_, ?_⟩
      · calc dist z c ≤ dist z c' + dist c' c := dist_triangle z c' c
          _ < r / 4 + r / 2 := by linarith
          _ < r := by linarith
      · intro q hq
        rcases List.mem_cons.mp hq with hq_eq | hq_rest
        · rw [hq_eq]
          intro hz_eq
          have hcs : |inner ℝ h.1 (z - c')| ≤ ‖h.1‖ * ‖z - c'‖ := abs_real_inner_le_norm h.1 (z - c')
          rw [inner_sub_right, hz_eq] at hcs
          have hnorm_lt : ‖z - c'‖ < |inner ℝ h.1 c' - h.2| / (2 * ‖h.1‖) := by
            rw [← dist_eq_norm]; linarith
          have hmul_lt : ‖h.1‖ * ‖z - c'‖ < |inner ℝ h.1 c' - h.2| / 2 := by
            calc ‖h.1‖ * ‖z - c'‖
                < ‖h.1‖ * (|inner ℝ h.1 c' - h.2| / (2 * ‖h.1‖)) :=
                  mul_lt_mul_of_pos_left hnorm_lt hh_pos
              _ = |inner ℝ h.1 c' - h.2| / 2 := by field_simp [hh_ne]
          have habs_symm : |h.2 - inner ℝ h.1 c'| = |inner ℝ h.1 c' - h.2| := abs_sub_comm _ _
          linarith
        · exact hz_avoid q hq_rest

  
  have hCoplanar : ∀ h₀ h : R3 × ℝ,
      h₀.1 ≠ 0 → h.1 ≠ 0 → IsCoplanarPlanePair h₀ h →
      ∃ lam : ℝ, lam ≠ 0 ∧ h.1 = lam • h₀.1 ∧ h.2 = lam * h₀.2 := by
    intro h₀ h hh₀ hh ⟨hcross, hsmul⟩
    let u := h₀.1
    let v := h.1
    have hc0 : (crossR3 u v) 0 = 0 := by rw [hcross]; rfl
    have hc1 : (crossR3 u v) 1 = 0 := by rw [hcross]; rfl
    have hc2 : (crossR3 u v) 2 = 0 := by rw [hcross]; rfl
    simp only [crossR3, BraidClosure.mkR3] at hc0 hc1 hc2
    change u 1 * v 2 - u 2 * v 1 = 0 at hc0
    change u 2 * v 0 - u 0 * v 2 = 0 at hc1
    change u 0 * v 1 - u 1 * v 0 = 0 at hc2
    have hS_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh₀)
    have hS_ne : ‖u‖ ^ 2 ≠ 0 := ne_of_gt hS_pos
    let lam : ℝ := inner ℝ u v / (‖u‖ ^ 2)
    have hv_eq : v = lam • u := by
      ext i
      have hNS := hNormSq u
      have hIN := hInner u v
      fin_cases i
      · change v 0 = lam * u 0
        dsimp only [lam]
        rw [div_mul_eq_mul_div, eq_div_iff hS_ne, hNS, hIN]
        linear_combination u 2 * hc1 - u 1 * hc2
      · change v 1 = lam * u 1
        dsimp only [lam]
        rw [div_mul_eq_mul_div, eq_div_iff hS_ne, hNS, hIN]
        linear_combination -u 2 * hc0 + u 0 * hc2
      · change v 2 = lam * u 2
        dsimp only [lam]
        rw [div_mul_eq_mul_div, eq_div_iff hS_ne, hNS, hIN]
        linear_combination u 1 * hc0 - u 0 * hc1
    have hlam_ne : lam ≠ 0 := by
      intro h0
      apply hh
      change v = 0
      rw [hv_eq, h0, zero_smul]
    have hc_eq : h.2 = lam * h₀.2 := by
      have hsub : (h₀.2 * lam - h.2) • u = 0 := by
        rw [sub_smul, mul_smul]
        change h₀.2 • (lam • u) - h.2 • u = 0
        rw [← hv_eq]
        exact sub_eq_zero.mpr hsmul
      rcases smul_eq_zero.mp hsub with hscal | hu0
      · linarith
      · exact absurd hu0 hh₀
    exact ⟨lam, hlam_ne, hv_eq, hc_eq⟩

  obtain ⟨affInv3, hAffInv⟩ : ∃ affInv3 : (R3 →ᵃ[ℝ] R3) → (R3 →ᵃ[ℝ] R3),
      ∀ M : R3 →ᵃ[ℝ] R3, Function.Bijective M →
        (∀ x : R3, affInv3 M (M x) = x) ∧
        (∀ y : R3, M (affInv3 M y) = y) ∧
        Function.Bijective (affInv3 M) := by
    refine ⟨fun M =>
      if hBij : Function.Bijective M then
        (AffineEquiv.ofBijective hBij).symm.toAffineMap
      else
        AffineMap.id ℝ R3, ?_⟩
    intro M hBij
    have hL : ∀ x : R3,
        (if hB : Function.Bijective M then (AffineEquiv.ofBijective hB).symm.toAffineMap
         else AffineMap.id ℝ R3) (M x) = x := by
      intro x
      simp only [hBij, ↓reduceDIte]
      exact (AffineEquiv.ofBijective hBij).symm_apply_apply x
    have hR : ∀ y : R3,
        M ((if hB : Function.Bijective M then (AffineEquiv.ofBijective hB).symm.toAffineMap
            else AffineMap.id ℝ R3) y) = y := by
      intro y
      simp only [hBij, ↓reduceDIte]
      exact (AffineEquiv.ofBijective hBij).apply_symm_apply y
    exact ⟨hL, hR, Function.LeftInverse.injective hR, fun x => ⟨M x, hL x⟩⟩

  have hPullEval : ∀ (A : R3 →ᵃ[ℝ] R3) (b : R3 × ℝ) (x : R3),
      inner ℝ (pullbackPlane3 A b).1 x - (pullbackPlane3 A b).2 =
      inner ℝ b.1 (A x) - b.2 := by
    intro A b x
    dsimp only [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left]
    have hlin : A.linear x = A x - A 0 := by
      simpa only [vsub_eq_sub, sub_zero] using A.linear_apply_vsub x 0
    rw [hlin, inner_sub_right]
    ring

  have hPullNz : ∀ (A : R3 →ᵃ[ℝ] R3) (b : R3 × ℝ),
      Function.Bijective A → b.1 ≠ 0 → (pullbackPlane3 A b).1 ≠ 0 := by
    intro A b hBij hb hzero
    obtain ⟨_, hRA, _⟩ := hAffInv A hBij
    let v : R3 := affInv3 A (b.1 + A 0)
    have hAv : A v = b.1 + A 0 := hRA (b.1 + A 0)
    have hlin_v : A.linear v = b.1 := by
      have h1 : A.linear v = A v - A 0 := by
        simpa only [vsub_eq_sub, sub_zero] using A.linear_apply_vsub v 0
      rw [h1, hAv, add_sub_cancel_right]
    have hinner0 : inner ℝ (pullbackPlane3 A b).1 v = 0 := by
      rw [hzero, inner_zero_left]
    dsimp only [pullbackPlane3] at hinner0
    rw [LinearMap.adjoint_inner_left, hlin_v] at hinner0
    exact hb (inner_self_eq_zero.mp hinner0)

  
  have hBoolLists : ∀ k : ℕ,
      (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [allBoolLists], ?_⟩
      intro bs
      simp only [allBoolLists, List.mem_singleton, List.length_eq_zero_iff]
    | succ k ih =>
      rcases ih with ⟨hNodup, hMem⟩
      have hInjF : Function.Injective (fun bs : List Bool => false :: bs) :=
        fun _ _ h => List.cons.inj h |>.2
      have hInjT : Function.Injective (fun bs : List Bool => true :: bs) :=
        fun _ _ h => List.cons.inj h |>.2
      refine ⟨?_, ?_⟩
      · simp only [allBoolLists]
        refine List.nodup_append.mpr ⟨hNodup.map hInjF, hNodup.map hInjT, ?_⟩
        intro xsF hxsF xsT hxsT hEq
        rcases List.mem_map.mp hxsF with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hxsT with ⟨_, _, rfl⟩
        cases hEq
      · intro bs
        simp only [allBoolLists, List.mem_append, List.mem_map]
        constructor
        · rintro (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩)
          · simp [(hMem xs).mp hxs]
          · simp [(hMem xs).mp hxs]
        · intro hlen
          cases bs with
          | nil => simp at hlen
          | cons b xs =>
            have hxs_len : xs.length = k := by simpa using hlen
            have hxs_mem : xs ∈ allBoolLists k := (hMem xs).mpr hxs_len
            cases b
            · exact Or.inl ⟨xs, hxs_mem, rfl⟩
            · exact Or.inr ⟨xs, hxs_mem, rfl⟩

  let allDeckPlanes : List (R3 × ℝ) :=
    (deckPieces.flatMap Prod.fst).filter (fun h => decide (h.1 ≠ 0))
  let deckPlanes : List (R3 × ℝ) := pullbackCubePlanes 1 ++ allDeckPlanes

  have hAllDeckNz : ∀ h ∈ allDeckPlanes, h.1 ≠ 0 := by
    intro h hh
    exact of_decide_eq_true (List.mem_filter.mp hh).2

  have hC7 : ∀ h ∈ pullbackCubePlanes 1, h ∈ deckPlanes :=
    fun h hh => List.mem_append_left _ hh

  have hDeckNz : ∀ h ∈ deckPlanes, h.1 ≠ 0 := by
    intro h hh
    rcases List.mem_append.mp hh with hc | hd
    · exact (hCubePlanesProp h hc).1
    · exact hAllDeckNz h hd

  let mkChamber : List Bool → Option (PolyCell3 × (R3 →ᵃ[ℝ] R3)) := fun σ =>
    let Q := pullbackSignChamber 1 allDeckPlanes σ
    if decide ((interior (polyCellSet Q)).Nonempty) then
      match deckPieces.find? (fun P => decide (polyCellSet Q ⊆ polyCellSet P.1)) with
      | some P => some (Q, P.2)
      | none => none
    else none

  let cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)) :=
    (allBoolLists allDeckPlanes.length).filterMap mkChamber

  have hSignChamberProps : ∀ σ : List Bool, σ.length = allDeckPlanes.length →
      let Q := pullbackSignChamber 1 allDeckPlanes σ
      (∀ q ∈ Q, q.1 ≠ 0 ∧ (q ∈ deckPlanes ∨ (-q.1, -q.2) ∈ deckPlanes)) ∧
      (∀ p ∈ pullbackCubePlanes 1, p ∈ Q) ∧
      (∀ h ∈ deckPlanes, h ∈ Q ∨ (-h.1, -h.2) ∈ Q) := by
    intro σ hlen
    dsimp only
    let Z := List.zipWith (fun (p : R3 × ℝ) (b : Bool) => if b then p else (-p.1, -p.2))
      allDeckPlanes σ
    have hZ_len : Z.length = allDeckPlanes.length := by
      dsimp only [Z]
      rw [List.length_zipWith, hlen, min_self]
    refine ⟨?_, fun p hp => List.mem_append_left _ hp, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hc | hz
      · exact ⟨(hCubePlanesProp q hc).1, Or.inl (List.mem_append_left _ hc)⟩
      · rcases List.mem_iff_getElem.mp hz with ⟨r, hrZ, hZr⟩
        have hrA : r < allDeckPlanes.length := hZ_len ▸ hrZ
        have hrσ : r < σ.length := hlen.symm ▸ hrA
        have hget : Z[r]'hrZ =
            (if σ[r]'hrσ then allDeckPlanes[r]'hrA
             else (-(allDeckPlanes[r]'hrA).1, -(allDeckPlanes[r]'hrA).2)) := by
          dsimp only [Z]
          exact List.getElem_zipWith
        rw [hget] at hZr
        have hp_mem : allDeckPlanes[r]'hrA ∈ deckPlanes :=
          List.mem_append_right _ (List.getElem_mem hrA)
        have hp_nz : (allDeckPlanes[r]'hrA).1 ≠ 0 := hDeckNz _ hp_mem
        cases hb : σ[r]'hrσ
        · rw [hb] at hZr
          simp only [Bool.false_eq_true, ↓reduceIte] at hZr
          rw [← hZr]
          refine ⟨neg_ne_zero.mpr hp_nz, Or.inr ?_⟩
          simpa only [neg_neg, Prod.mk.eta] using hp_mem
        · rw [hb] at hZr
          simp only [↓reduceIte] at hZr
          rw [← hZr]
          exact ⟨hp_nz, Or.inl hp_mem⟩
    · intro h hh
      rcases List.mem_append.mp hh with hc | hd
      · exact Or.inl (List.mem_append_left _ hc)
      · rcases List.mem_iff_getElem.mp hd with ⟨r, hrA, rfl⟩
        have hrZ : r < Z.length := hZ_len.symm ▸ hrA
        have hrσ : r < σ.length := hlen.symm ▸ hrA
        have hZ_mem : Z[r]'hrZ ∈ pullbackSignChamber 1 allDeckPlanes σ :=
          List.mem_append_right _ (List.getElem_mem hrZ)
        have hget : Z[r]'hrZ =
            (if σ[r]'hrσ then allDeckPlanes[r]'hrA
             else (-(allDeckPlanes[r]'hrA).1, -(allDeckPlanes[r]'hrA).2)) := by
          dsimp only [Z]
          exact List.getElem_zipWith
        rw [hget] at hZ_mem
        cases hb : σ[r]'hrσ
        · rw [hb] at hZ_mem
          simp only [Bool.false_eq_true, ↓reduceIte] at hZ_mem
          exact Or.inr hZ_mem
        · rw [hb] at hZ_mem
          simp only [↓reduceIte] at hZ_mem
          exact Or.inl hZ_mem

  have hMkChamberSome : ∀ (σ : List Bool) (P : PolyCell3 × (R3 →ᵃ[ℝ] R3)),
      mkChamber σ = some P →
      P.1 = pullbackSignChamber 1 allDeckPlanes σ ∧
      (interior (polyCellSet P.1)).Nonempty ∧
      polyCellSet P.1 ⊆ D_til ∧
      Function.Bijective P.2 ∧
      Set.EqOn Θ P.2 (polyCellSet P.1) := by
    intro σ P hmk
    dsimp only [mkChamber] at hmk
    split_ifs at hmk with hIntDec
    have hInt : (interior (polyCellSet (pullbackSignChamber 1 allDeckPlanes σ))).Nonempty :=
      of_decide_eq_true hIntDec
    cases hFind : deckPieces.find?
        (fun P₀ => decide (polyCellSet (pullbackSignChamber 1 allDeckPlanes σ) ⊆ polyCellSet P₀.1)) with
    | none => rw [hFind] at hmk; simp at hmk
    | some P₀ =>
      rw [hFind] at hmk
      simp only [Option.some.injEq] at hmk
      have hP₀_mem : P₀ ∈ deckPieces := List.mem_of_find?_eq_some hFind
      have hSubDec := List.find?_some hFind
      have hSubP₀ : polyCellSet (pullbackSignChamber 1 allDeckPlanes σ) ⊆ polyCellSet P₀.1 :=
        of_decide_eq_true hSubDec
      have hP₀_props := hDeckPieces P₀ hP₀_mem
      rw [← hmk]
      refine ⟨rfl, hInt, ?_, hP₀_props.2.1, hP₀_props.2.2.mono hSubP₀⟩
      intro x hx
      rw [hD_eq]
      exact ⟨P₀, hP₀_mem, hSubP₀ hx⟩

  have hCleanCore : ∀ P ∈ cleanPieces,
      (interior (polyCellSet P.1)).Nonempty ∧
      (∀ q ∈ P.1, q.1 ≠ 0 ∧ (q ∈ deckPlanes ∨ (-q.1, -q.2) ∈ deckPlanes)) ∧
      (∀ p ∈ pullbackCubePlanes 1, p ∈ P.1) ∧
      (∀ h ∈ deckPlanes, h ∈ P.1 ∨ (-h.1, -h.2) ∈ P.1) ∧
      polyCellSet P.1 ⊆ D_til ∧
      Function.Bijective P.2 ∧
      Set.EqOn Θ P.2 (polyCellSet P.1) := by
    intro P hP
    rcases List.mem_filterMap.mp hP with ⟨σ, hσ_mem, hmk⟩
    have hσ_len : σ.length = allDeckPlanes.length :=
      ((hBoolLists allDeckPlanes.length).2 σ).mp hσ_mem
    obtain ⟨hP1, hInt, hSubD, hBij, hEqΘ⟩ := hMkChamberSome σ P hmk
    obtain ⟨hQ_planes, hQ_cube, hQ_sign⟩ := hSignChamberProps σ hσ_len
    rw [← hP1] at hQ_planes hQ_cube hQ_sign
    exact ⟨hInt, hQ_planes, hQ_cube, hQ_sign, hSubD, hBij, hEqΘ⟩

  let planes_til_nz : List (R3 × ℝ) := planes_til.filter (fun p => decide (p.1 ≠ 0))
  let basePlanes : List (R3 × ℝ) := deckPlanes ++ planes_til_nz
  let richPlanes : List (R3 × ℝ) :=
    basePlanes ++ cleanPieces.flatMap (fun P =>
      basePlanes.flatMap (fun b => [pullbackPlane3 P.2 b, pullbackPlane3 (affInv3 P.2) b]))

  have hBaseNz : ∀ b ∈ basePlanes, b.1 ≠ 0 := by
    intro b hb
    rcases List.mem_append.mp hb with hd | hp
    · exact hDeckNz b hd
    · exact of_decide_eq_true (List.mem_filter.mp hp).2

  have hC8 : ∀ h ∈ deckPlanes, h.1 ≠ 0 ∧ h ∈ richPlanes :=
    fun h hh => ⟨hDeckNz h hh, List.mem_append_left _ (List.mem_append_left _ hh)⟩

  have hC9 : ∀ p ∈ planes_til, p.1 ≠ 0 → p ∈ richPlanes := by
    intro p hp hp_nz
    have hp_filt : p ∈ planes_til_nz := List.mem_filter.mpr ⟨hp, decide_eq_true hp_nz⟩
    exact List.mem_append_left _ (List.mem_append_right _ hp_filt)

  have hC10 : ∀ h ∈ richPlanes, h.1 ≠ 0 := by
    intro h hh
    rcases List.mem_append.mp hh with hb | hflat
    · exact hBaseNz h hb
    · rcases List.mem_flatMap.mp hflat with ⟨P, hP, hflat2⟩
      have hBijP : Function.Bijective P.2 := (hCleanCore P hP).2.2.2.2.2.1
      have hBijInv : Function.Bijective (affInv3 P.2) := (hAffInv P.2 hBijP).2.2
      rcases List.mem_flatMap.mp hflat2 with ⟨b, hb, hpair⟩
      have hb_nz : b.1 ≠ 0 := hBaseNz b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · exact hPullNz P.2 b hBijP hb_nz
      · exact hPullNz (affInv3 P.2) b hBijInv hb_nz

  have hBasePullPush : ∀ P ∈ cleanPieces, ∀ b ∈ basePlanes,
      pullbackPlane3 P.2 b ∈ richPlanes ∧
      ∃ b_push ∈ richPlanes, ∀ y : R3,
        inner ℝ b_push.1 y = b_push.2 ↔ ∃ x : R3, P.2 x = y ∧ inner ℝ b.1 x = b.2 := by
    intro P hP b hb
    have hBijP : Function.Bijective P.2 := (hCleanCore P hP).2.2.2.2.2.1
    obtain ⟨hLP, hRP, _⟩ := hAffInv P.2 hBijP
    have hMemPull : pullbackPlane3 P.2 b ∈ richPlanes := by
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨P, hP, ?_⟩)
      exact List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_self⟩
    have hMemPush : pullbackPlane3 (affInv3 P.2) b ∈ richPlanes := by
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨P, hP, ?_⟩)
      exact List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_of_mem _ List.mem_cons_self⟩
    refine ⟨hMemPull, pullbackPlane3 (affInv3 P.2) b, hMemPush, ?_⟩
    intro y
    have heval := hPullEval (affInv3 P.2) b y
    constructor
    · intro hEq
      refine ⟨affInv3 P.2 y, hRP y, ?_⟩
      linarith
    · rintro ⟨x, rfl, hx⟩
      rw [hLP x] at heval
      linarith

  have hC11 : ∀ P ∈ cleanPieces,
      (interior (polyCellSet P.1)).Nonempty ∧
      (∀ h ∈ P.1, h.1 ≠ 0 ∧ (h ∈ deckPlanes ∨ (-h.1, -h.2) ∈ deckPlanes)) ∧
      polyCellSet P.1 ⊆ D_til ∧
      Function.Bijective P.2 ∧
      Set.EqOn Θ P.2 (polyCellSet P.1) ∧
      (∀ h ∈ deckPlanes, pullbackPlane3 P.2 h ∈ richPlanes ∧
        ∃ h_push ∈ richPlanes, ∀ y : R3,
          inner ℝ h_push.1 y = h_push.2 ↔ ∃ x : R3, P.2 x = y ∧ inner ℝ h.1 x = h.2) ∧
      (∀ p ∈ planes_til, p.1 ≠ 0 → pullbackPlane3 P.2 p ∈ richPlanes ∧
        ∃ p_push ∈ richPlanes, ∀ y : R3,
          inner ℝ p_push.1 y = p_push.2 ↔ ∃ x : R3, P.2 x = y ∧ inner ℝ p.1 x = p.2) := by
    intro P hP
    obtain ⟨hInt, hPlanes, _, _, hSubD, hBij, hEqΘ⟩ := hCleanCore P hP
    refine ⟨hInt, hPlanes, hSubD, hBij, hEqΘ, ?_, ?_⟩
    · intro h hh
      exact hBasePullPush P hP h (List.mem_append_left _ hh)
    · intro p hp hp_nz
      exact hBasePullPush P hP p
        (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, decide_eq_true hp_nz⟩))

  
  have hDisjSignChambers : ∀ σ₁ σ₂ : List Bool,
      σ₁.length = allDeckPlanes.length →
      σ₂.length = allDeckPlanes.length →
      σ₁ ≠ σ₂ →
      Disjoint (interior (polyCellSet (pullbackSignChamber 1 allDeckPlanes σ₁)))
               (interior (polyCellSet (pullbackSignChamber 1 allDeckPlanes σ₂))) := by
    intro σ₁ σ₂ hlen₁ hlen₂ hne
    have hDiffIdx : ∃ (r : ℕ) (hr₁ : r < σ₁.length) (hr₂ : r < σ₂.length),
        σ₁[r]'hr₁ ≠ σ₂[r]'hr₂ := by
      by_contra hAllEq
      have hEqAll : ∀ (r : ℕ) (hr₁ : r < σ₁.length) (hr₂ : r < σ₂.length),
          σ₁[r]'hr₁ = σ₂[r]'hr₂ :=
        fun r hr₁ hr₂ => Classical.byContradiction fun hne' => hAllEq ⟨r, hr₁, hr₂, hne'⟩
      exact hne (List.ext_getElem (hlen₁.trans hlen₂.symm) hEqAll)
    obtain ⟨r, hr₁, hr₂, hr_ne⟩ := hDiffIdx
    have hrA : r < allDeckPlanes.length := hlen₁ ▸ hr₁
    let Q₁ := pullbackSignChamber 1 allDeckPlanes σ₁
    let Q₂ := pullbackSignChamber 1 allDeckPlanes σ₂
    have hNz₁ : ∀ q ∈ Q₁, q.1 ≠ 0 := fun q hq => ((hSignChamberProps σ₁ hlen₁).1 q hq).1
    have hNz₂ : ∀ q ∈ Q₂, q.1 ≠ 0 := fun q hq => ((hSignChamberProps σ₂ hlen₂).1 q hq).1
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [hPolyIntEq Q₁ hNz₁] at hx₁
    rw [hPolyIntEq Q₂ hNz₂] at hx₂
    let Z₁ := List.zipWith (fun (p : R3 × ℝ) (b : Bool) => if b then p else (-p.1, -p.2))
      allDeckPlanes σ₁
    let Z₂ := List.zipWith (fun (p : R3 × ℝ) (b : Bool) => if b then p else (-p.1, -p.2))
      allDeckPlanes σ₂
    have hrZ₁ : r < Z₁.length := by dsimp [Z₁]; rw [List.length_zipWith, hlen₁, min_self]; exact hrA
    have hrZ₂ : r < Z₂.length := by dsimp [Z₂]; rw [List.length_zipWith, hlen₂, min_self]; exact hrA
    have hmem₁ : Z₁[r]'hrZ₁ ∈ Q₁ := List.mem_append_right _ (List.getElem_mem hrZ₁)
    have hmem₂ : Z₂[r]'hrZ₂ ∈ Q₂ := List.mem_append_right _ (List.getElem_mem hrZ₂)
    have h1 := hx₁ (Z₁[r]'hrZ₁) hmem₁
    have h2 := hx₂ (Z₂[r]'hrZ₂) hmem₂
    have hg₁ : Z₁[r]'hrZ₁ = (if σ₁[r]'hr₁ then allDeckPlanes[r]'hrA
        else (-(allDeckPlanes[r]'hrA).1, -(allDeckPlanes[r]'hrA).2)) := List.getElem_zipWith
    have hg₂ : Z₂[r]'hrZ₂ = (if σ₂[r]'hr₂ then allDeckPlanes[r]'hrA
        else (-(allDeckPlanes[r]'hrA).1, -(allDeckPlanes[r]'hrA).2)) := List.getElem_zipWith
    rw [hg₁] at h1
    rw [hg₂] at h2
    cases hb₁ : σ₁[r]'hr₁ <;> cases hb₂ : σ₂[r]'hr₂
    · exact hr_ne (hb₁.trans hb₂.symm)
    · rw [hb₁] at h1; rw [hb₂] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, inner_neg_left] at h1 h2
      linarith
    · rw [hb₁] at h1; rw [hb₂] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, inner_neg_left] at h1 h2
      linarith
    · exact hr_ne (hb₁.trans hb₂.symm)

  have hPairwiseClean : List.Pairwise
      (fun P₁ P₂ : PolyCell3 × (R3 →ᵃ[ℝ] R3) =>
        Disjoint (interior (polyCellSet P₁.1)) (interior (polyCellSet P₂.1)))
      cleanPieces := by
    let R_σ : List Bool → List Bool → Prop := fun σ₁ σ₂ =>
      σ₁ ∈ allBoolLists allDeckPlanes.length ∧
      σ₂ ∈ allBoolLists allDeckPlanes.length ∧
      σ₁ ≠ σ₂
    have hPW_bool : List.Pairwise R_σ (allBoolLists allDeckPlanes.length) := by
      have hPW_ne := List.nodup_iff_pairwise_ne.mp (hBoolLists allDeckPlanes.length).1
      rw [List.pairwise_iff_getElem] at hPW_ne ⊢
      intro i j hi hj hij
      exact ⟨List.getElem_mem hi, List.getElem_mem hj, hPW_ne i j hi hj hij⟩
    refine List.Pairwise.filterMap mkChamber ?_ hPW_bool
    intro σ₁ σ₂ ⟨hσ₁, hσ₂, hne⟩ P₁ hmk₁ P₂ hmk₂
    have hlen₁ : σ₁.length = allDeckPlanes.length := ((hBoolLists _).2 σ₁).mp hσ₁
    have hlen₂ : σ₂.length = allDeckPlanes.length := ((hBoolLists _).2 σ₂).mp hσ₂
    rw [(hMkChamberSome σ₁ P₁ hmk₁).1, (hMkChamberSome σ₂ P₂ hmk₂).1]
    exact hDisjSignChambers σ₁ σ₂ hlen₁ hlen₂ hne

  have hC12 : ∀ i j : Fin cleanPieces.length, i ≠ j →
      Disjoint (interior (polyCellSet cleanPieces[i].1))
               (interior (polyCellSet cleanPieces[j].1)) := by
    intro i j hij
    rw [List.pairwise_iff_getElem] at hPairwiseClean
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hPairwiseClean i.val j.val i.isLt j.isLt hlt
    · exact absurd (Fin.ext heq) hij
    · exact (hPairwiseClean j.val i.val j.isLt i.isLt hgt).symm

  
  have hGenericRetain : ∀ z : R3,
      z ∈ D_til → z ∈ openCube3 1 → (∀ h ∈ allDeckPlanes, inner ℝ h.1 z ≠ h.2) →
      ∃ P ∈ cleanPieces, z ∈ polyCellSet P.1 := by
    intro z hz_D hz_open hz_avoid
    let σ_z : List Bool := allDeckPlanes.map (fun h => decide (inner ℝ h.1 z < h.2))
    have hσz_len : σ_z.length = allDeckPlanes.length := List.length_map _
    have hσz_mem : σ_z ∈ allBoolLists allDeckPlanes.length :=
      ((hBoolLists allDeckPlanes.length).2 σ_z).mpr hσz_len
    let Q_z := pullbackSignChamber 1 allDeckPlanes σ_z
    have hNz_Qz : ∀ q ∈ Q_z, q.1 ≠ 0 :=
      fun q hq => ((hSignChamberProps σ_z hσz_len).1 q hq).1
    have hz_int : z ∈ interior (polyCellSet Q_z) := by
      rw [hPolyIntEq Q_z hNz_Qz]
      intro q hq
      rcases List.mem_append.mp hq with hc | hz_zip
      · exact (hCubeOpenIff z).mpr hz_open q hc
      · rcases List.mem_iff_getElem.mp hz_zip with ⟨r, hrZ, hZr⟩
        have hrA : r < allDeckPlanes.length := by
          rw [List.length_zipWith, hσz_len, min_self] at hrZ; exact hrZ
        have hrσ : r < σ_z.length := hσz_len.symm ▸ hrA
        have hg : (List.zipWith (fun (p : R3 × ℝ) (b : Bool) => if b then p else (-p.1, -p.2))
            allDeckPlanes σ_z)[r]'hrZ =
            (if σ_z[r]'hrσ then allDeckPlanes[r]'hrA
             else (-(allDeckPlanes[r]'hrA).1, -(allDeckPlanes[r]'hrA).2)) :=
          List.getElem_zipWith
        rw [hg] at hZr
        have hσ_r : σ_z[r]'hrσ = decide (inner ℝ (allDeckPlanes[r]'hrA).1 z < (allDeckPlanes[r]'hrA).2) :=
          List.getElem_map _
        rw [hσ_r] at hZr
        by_cases hlt : inner ℝ (allDeckPlanes[r]'hrA).1 z < (allDeckPlanes[r]'hrA).2
        · rw [decide_eq_true hlt] at hZr
          simp only [↓reduceIte] at hZr
          rw [← hZr]; exact hlt
        · rw [decide_eq_false hlt] at hZr
          simp only [Bool.false_eq_true, ↓reduceIte] at hZr
          rw [← hZr]
          simp only [inner_neg_left]
          have hne_r : inner ℝ (allDeckPlanes[r]'hrA).1 z ≠ (allDeckPlanes[r]'hrA).2 :=
            hz_avoid _ (List.getElem_mem hrA)
          have hgt : (allDeckPlanes[r]'hrA).2 < inner ℝ (allDeckPlanes[r]'hrA).1 z :=
            lt_of_le_of_ne (not_lt.mp hlt) hne_r.symm
          linarith
    have hIntNe : (interior (polyCellSet Q_z)).Nonempty := ⟨z, hz_int⟩
    have hz_D_set : z ∈ {x : R3 | ∃ P ∈ deckPieces, x ∈ polyCellSet P.1} := hD_eq ▸ hz_D
    obtain ⟨P₀, hP₀_mem, hz_P₀⟩ := hz_D_set
    have hSub_P₀ : polyCellSet Q_z ⊆ polyCellSet P₀.1 := by
      intro w hw g hg
      by_cases hg0 : g.1 = 0
      · have hz_g : inner ℝ g.1 z ≤ g.2 := hz_P₀ g hg
        rw [hg0, inner_zero_left] at hz_g ⊢
        exact hz_g
      · have hg_all : g ∈ allDeckPlanes :=
          List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨P₀, hP₀_mem, hg⟩, decide_eq_true hg0⟩
        rcases List.mem_iff_getElem.mp hg_all with ⟨r, hrA, hgr⟩
        have hz_le : inner ℝ g.1 z ≤ g.2 := hz_P₀ g hg
        have hz_ne : inner ℝ g.1 z ≠ g.2 := hz_avoid g hg_all
        have hz_lt : inner ℝ g.1 z < g.2 := lt_of_le_of_ne hz_le hz_ne
        have hrσ : r < σ_z.length := hσz_len.symm ▸ hrA
        have hσ_true : σ_z[r]'hrσ = true := by
          rw [List.getElem_map, hgr]
          exact decide_eq_true hz_lt
        let Z := List.zipWith (fun (p : R3 × ℝ) (b : Bool) => if b then p else (-p.1, -p.2))
          allDeckPlanes σ_z
        have hrZ : r < Z.length := by dsimp [Z]; rw [List.length_zipWith, hσz_len, min_self]; exact hrA
        have hg_in_Qz : g ∈ Q_z := by
          have hmemZ : Z[r]'hrZ ∈ Q_z := List.mem_append_right _ (List.getElem_mem hrZ)
          have hget : Z[r]'hrZ =
              (if σ_z[r]'hrσ then allDeckPlanes[r]'hrA
               else (-(allDeckPlanes[r]'hrA).1, -(allDeckPlanes[r]'hrA).2)) :=
            List.getElem_zipWith
          rw [hget] at hmemZ
          simp only [hσ_true, ↓reduceIte, hgr] at hmemZ
          exact hmemZ
        exact hw g hg_in_Qz
    have hFindSome : (deckPieces.find? (fun P => decide (polyCellSet Q_z ⊆ polyCellSet P.1))).isSome = true :=
      List.find?_isSome.mpr ⟨P₀, hP₀_mem, decide_eq_true hSub_P₀⟩
    obtain ⟨P_pick, hFindEq⟩ := Option.isSome_iff_exists.mp hFindSome
    have hmk_eq : mkChamber σ_z = some (Q_z, P_pick.2) := by
      change (if decide ((interior (polyCellSet Q_z)).Nonempty) then
        match deckPieces.find? (fun P => decide (polyCellSet Q_z ⊆ polyCellSet P.1)) with
        | some P => some (Q_z, P.2)
        | none => none
      else none) = some (Q_z, P_pick.2)
      simp only [decide_eq_true hIntNe, ↓reduceIte, hFindEq]
    refine ⟨(Q_z, P_pick.2), List.mem_filterMap.mpr ⟨σ_z, hσz_mem, hmk_eq⟩, interior_subset hz_int⟩

  have hUnionClosed : ∀ L : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)),
      IsClosed {w : R3 | ∃ P ∈ L, w ∈ polyCellSet P.1} := by
    intro L
    induction L with
    | nil =>
      have hEq : {w : R3 | ∃ P ∈ ([] : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))), w ∈ polyCellSet P.1} = ∅ := by
        ext w; simp
      rw [hEq]; exact isClosed_empty
    | cons P rest ih =>
      have hEq : {w : R3 | ∃ Q ∈ P :: rest, w ∈ polyCellSet Q.1} =
          polyCellSet P.1 ∪ {w : R3 | ∃ Q ∈ rest, w ∈ polyCellSet Q.1} := by
        ext w; simp [or_and_right, exists_or]
      rw [hEq]
      exact (hPolyClosed P.1).union ih

  have hC13 : ∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedCube3 1, ‖x - y₁‖ < δ →
        (∃ P ∈ cleanPieces, x ∈ polyCellSet P.1) ∧ |Θ x 2| < 1 := by
    intro y₁ hy₁ hy₁_z hΘy₁_z
    let y₂ : R3 := Θ y₁
    have hy₂_D : y₂ ∈ D_til := hMaps_Θ hy₁
    have hΘy₂ : Θ y₂ = y₁ := (hInv_Θ y₁ hy₁).1
    have hy₂_z : |y₂ 2| < 1 := hΘy₁_z
    have hΘy₂_z : |Θ y₂ 2| < 1 := by rw [hΘy₂]; exact hy₁_z
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hOpen_Θ y₂ hy₂_D hy₂_z hΘy₂_z (1 - |y₂ 2|) (by linarith)
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hx_cube hx_dist
    have hx_dist' : ‖x - Θ y₂‖ < δ := by rwa [hΘy₂]
    obtain ⟨_, hΘx_close⟩ := hδ_ball x hx_cube hx_dist'
    have hΘx_z : |Θ x 2| < 1 := by
      have hcoord : |(Θ x - y₂) 2| ≤ ‖Θ x - y₂‖ := hCoordLeNorm (Θ x - y₂) 2
      have hsub : (Θ x - y₂) 2 = Θ x 2 - y₂ 2 := rfl
      rw [hsub] at hcoord
      have htri : |Θ x 2| ≤ |Θ x 2 - y₂ 2| + |y₂ 2| := by
        have := abs_add_le (Θ x 2 - y₂ 2) (y₂ 2)
        simpa only [sub_add_cancel] using this
      linarith
    let S_clean : Set R3 := {w : R3 | ∃ P ∈ cleanPieces, w ∈ polyCellSet P.1}
    have hClosed_S : IsClosed S_clean := hUnionClosed cleanPieces
    have hx_clos : x ∈ closure S_clean := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r_ε : ℝ := min ε (δ - ‖x - y₁‖)
      have hr_ε : 0 < r_ε := lt_min hε (by linarith)
      have hr_ε_le1 : r_ε ≤ ε := min_le_left _ _
      have hr_ε_le2 : r_ε ≤ δ - ‖x - y₁‖ := min_le_right _ _
      have hden_pos : 0 < 2 * (‖x‖ + 1) := by linarith [norm_nonneg x]
      let t : ℝ := min (1 / 2) (r_ε / (2 * (‖x‖ + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_ε hden_pos)
      have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
      have ht_le2 : t ≤ r_ε / (2 * (‖x‖ + 1)) := min_le_right _ _
      have h1t_pos : 0 < 1 - t := by linarith
      let x_t : R3 := (1 - t) • x
      have hxt_open : x_t ∈ openCube3 1 := by
        intro i
        have hxi : |x i| ≤ 1 := hx_cube i
        have hxti : x_t i = (1 - t) * x i := rfl
        rw [hxti, abs_mul, abs_of_pos h1t_pos]
        calc (1 - t) * |x i| ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hxi (le_of_lt h1t_pos)
          _ < 1 := by linarith
      have hxt_dist : ‖x_t - x‖ < r_ε / 2 := by
        have hsub : x_t - x = (-t) • x := by dsimp [x_t]; ext i; change (1 - t) * x i - x i = -t * x i; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        have h1 : t * ‖x‖ ≤ (r_ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ht_le2 (norm_nonneg x)
        have h2 : (r_ε / (2 * (‖x‖ + 1))) * ‖x‖ < (r_ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hr_ε hden_pos)
        have h3 : (r_ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) = r_ε / 2 := by
          have hne : ‖x‖ + 1 ≠ 0 := by linarith [norm_nonneg x]
          field_simp [hne]
        linarith
      obtain ⟨r_c, hr_c_pos, hr_c_sub⟩ := hBallSubOpenCube x_t hxt_open
      let ρ : ℝ := min (r_ε / 2) r_c
      have hρ_pos : 0 < ρ := lt_min (by linarith) hr_c_pos
      obtain ⟨z, hz_ball, hz_avoid⟩ := hBallAvoid allDeckPlanes hAllDeckNz x_t ρ hρ_pos
      have hz_dist_xt : ‖z - x_t‖ < ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hz_ball
      have hρ_le1 : ρ ≤ r_ε / 2 := min_le_left _ _
      have hρ_le2 : ρ ≤ r_c := min_le_right _ _
      have hz_open : z ∈ openCube3 1 :=
        hr_c_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) hρ_le2))
      have hz_cube : z ∈ closedCube3 1 := hOpenSubClosed hz_open
      have hz_dist_x : ‖z - x‖ < r_ε := by
        calc ‖z - x‖ = ‖(z - x_t) + (x_t - x)‖ := by congr 1; abel
          _ ≤ ‖z - x_t‖ + ‖x_t - x‖ := norm_add_le _ _
          _ < r_ε / 2 + r_ε / 2 := by linarith
          _ = r_ε := by ring
      have hz_dist_y₁ : ‖z - Θ y₂‖ < δ := by
        rw [hΘy₂]
        calc ‖z - y₁‖ = ‖(z - x) + (x - y₁)‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖x - y₁‖ := norm_add_le _ _
          _ < r_ε + ‖x - y₁‖ := by linarith
          _ ≤ δ := by linarith
      have hz_D : z ∈ D_til := (hδ_ball z hz_cube hz_dist_y₁).1
      refine ⟨z, hGenericRetain z hz_D hz_open hz_avoid, ?_⟩
      rw [dist_comm, dist_eq_norm]
      linarith
    rw [hClosed_S.closure_eq] at hx_clos
    exact ⟨hx_clos, hΘx_z⟩

  
  have hBundledChambers : ∃ (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (deckPlanes richPlanes : List (R3 × ℝ)),
      (∀ h ∈ pullbackCubePlanes 1, h ∈ deckPlanes) ∧
      (∀ h ∈ deckPlanes, h.1 ≠ 0) ∧
      (∀ h ∈ deckPlanes, h.1 ≠ 0 ∧ h ∈ richPlanes) ∧
      (∀ p ∈ planes_til, p.1 ≠ 0 → p ∈ richPlanes) ∧
      (∀ h ∈ richPlanes, h.1 ≠ 0) ∧
      (∀ P ∈ cleanPieces,
        (interior (polyCellSet P.1)).Nonempty ∧
        (∀ q ∈ P.1, q.1 ≠ 0 ∧ (q ∈ deckPlanes ∨ (-q.1, -q.2) ∈ deckPlanes)) ∧
        (∀ p ∈ pullbackCubePlanes 1, p ∈ P.1) ∧
        (∀ h ∈ deckPlanes, h ∈ P.1 ∨ (-h.1, -h.2) ∈ P.1) ∧
        polyCellSet P.1 ⊆ D_til ∧
        Function.Bijective P.2 ∧
        Set.EqOn Θ P.2 (polyCellSet P.1)) ∧
      (∀ P ∈ cleanPieces,
        (interior (polyCellSet P.1)).Nonempty ∧
        (∀ h ∈ P.1, h.1 ≠ 0 ∧ (h ∈ deckPlanes ∨ (-h.1, -h.2) ∈ deckPlanes)) ∧
        polyCellSet P.1 ⊆ D_til ∧
        Function.Bijective P.2 ∧
        Set.EqOn Θ P.2 (polyCellSet P.1) ∧
        (∀ h ∈ deckPlanes, pullbackPlane3 P.2 h ∈ richPlanes ∧
          ∃ h_push ∈ richPlanes, ∀ y : R3,
            inner ℝ h_push.1 y = h_push.2 ↔ ∃ x : R3, P.2 x = y ∧ inner ℝ h.1 x = h.2) ∧
        (∀ p ∈ planes_til, p.1 ≠ 0 → pullbackPlane3 P.2 p ∈ richPlanes ∧
          ∃ p_push ∈ richPlanes, ∀ y : R3,
            inner ℝ p_push.1 y = p_push.2 ↔ ∃ x : R3, P.2 x = y ∧ inner ℝ p.1 x = p.2)) ∧
      (∀ i j : Fin cleanPieces.length, i ≠ j →
        Disjoint (interior (polyCellSet cleanPieces[i].1))
                 (interior (polyCellSet cleanPieces[j].1))) ∧
      (∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedCube3 1, ‖x - y₁‖ < δ →
          (∃ P ∈ cleanPieces, x ∈ polyCellSet P.1) ∧ |Θ x 2| < 1) :=
    ⟨cleanPieces, deckPlanes, richPlanes,
      hC7, hDeckNz, hC8, hC9, hC10, hCleanCore, hC11, hC12, hC13⟩
  clear hC7 hDeckNz hC8 hC9 hC10 hCleanCore hBasePullPush hC11
    hDisjSignChambers hPairwiseClean hC12 hGenericRetain hC13
    hSignChamberProps hMkChamberSome hAllDeckNz hBaseNz
    richPlanes basePlanes planes_til_nz cleanPieces mkChamber deckPlanes allDeckPlanes
  obtain ⟨cleanPieces, deckPlanes, richPlanes,
    hC7, hDeckNz, hC8, hC9, hC10, hCleanCore, hC11, hC12, hC13⟩ := hBundledChambers

  
  have hNonIncSlack : ∀ (y₁ : R3) (r_init : ℝ), 0 < r_init →
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ r_init ∧
        ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ ≠ h.2 →
          ∀ x ∈ Metric.ball y₁ r₀,
            (inner ℝ h.1 x < h.2 ↔ inner ℝ h.1 y₁ < h.2) ∧
            (h.2 < inner ℝ h.1 x ↔ h.2 < inner ℝ h.1 y₁) := by
    intro y₁ r_init hr_init
    have hAux : ∀ L : List (R3 × ℝ), (∀ h ∈ L, h.1 ≠ 0) →
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ r_init ∧
          ∀ h ∈ L, inner ℝ h.1 y₁ ≠ h.2 →
            ∀ x ∈ Metric.ball y₁ r₀,
              (inner ℝ h.1 x < h.2 ↔ inner ℝ h.1 y₁ < h.2) ∧
              (h.2 < inner ℝ h.1 x ↔ h.2 < inner ℝ h.1 y₁) := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨r_init, hr_init, le_rfl, by simp⟩
      | cons h rest ih =>
        intro hNz
        obtain ⟨r_rest, hr_rest_pos, hr_rest_le, hRestProp⟩ :=
          ih (fun q hq => hNz q (List.mem_cons_of_mem h hq))
        by_cases hne : inner ℝ h.1 y₁ = h.2
        · refine ⟨r_rest, hr_rest_pos, hr_rest_le, ?_⟩
          intro q hq hq_ne
          rcases List.mem_cons.mp hq with rfl | hq_rest
          · exact absurd hne hq_ne
          · exact hRestProp q hq_rest hq_ne
        · have hh_pos : 0 < ‖h.1‖ := norm_pos_iff.mpr (hNz h List.mem_cons_self)
          have hh_ne : ‖h.1‖ ≠ 0 := ne_of_gt hh_pos
          have hgap : 0 < |inner ℝ h.1 y₁ - h.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
          let r_h : ℝ := |inner ℝ h.1 y₁ - h.2| / (2 * ‖h.1‖)
          have hr_h_pos : 0 < r_h := div_pos hgap (by linarith)
          let r₀ : ℝ := min r_rest r_h
          refine ⟨r₀, lt_min hr_rest_pos hr_h_pos, le_trans (min_le_left _ _) hr_rest_le, ?_⟩
          intro q hq hq_ne x hx
          have hx_rest : x ∈ Metric.ball y₁ r_rest :=
            Metric.ball_subset_ball (min_le_left _ _) hx
          rcases List.mem_cons.mp hq with rfl | hq_rest
          · have hx_rh : ‖x - y₁‖ < r_h := by
              rw [← dist_eq_norm]
              exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
            have hcs : |inner ℝ q.1 x - inner ℝ q.1 y₁| ≤ ‖q.1‖ * ‖x - y₁‖ := by
              rw [← inner_sub_right]
              exact abs_real_inner_le_norm q.1 (x - y₁)
            have hmul : ‖q.1‖ * ‖x - y₁‖ < |inner ℝ q.1 y₁ - q.2| / 2 := by
              calc ‖q.1‖ * ‖x - y₁‖
                  < ‖q.1‖ * (|inner ℝ q.1 y₁ - q.2| / (2 * ‖q.1‖)) :=
                    mul_lt_mul_of_pos_left hx_rh hh_pos
                _ = |inner ℝ q.1 y₁ - q.2| / 2 := by field_simp [hh_ne]
            have hdiff_lt : |inner ℝ q.1 x - inner ℝ q.1 y₁| < |inner ℝ q.1 y₁ - q.2| / 2 :=
              lt_of_le_of_lt hcs hmul
            rcases abs_lt.mp hdiff_lt with ⟨hd_lo, hd_hi⟩
            rcases lt_or_gt_of_ne hne with hy_lt | hy_gt
            · rw [abs_of_neg (sub_neg.mpr hy_lt)] at hd_lo hd_hi
              exact ⟨⟨fun _ => hy_lt, fun _ => by linarith only [hy_lt, hd_hi]⟩,
                ⟨fun hx_gt => by linarith only [hx_gt, hy_lt, hd_hi],
                 fun hy_gt' => by linarith only [hy_lt, hy_gt']⟩⟩
            · rw [abs_of_pos (sub_pos.mpr hy_gt)] at hd_lo hd_hi
              exact ⟨⟨fun hx_lt => by linarith only [hx_lt, hy_gt, hd_lo],
                 fun hy_lt' => by linarith only [hy_gt, hy_lt']⟩,
                ⟨fun _ => hy_gt, fun _ => by linarith only [hy_gt, hd_lo]⟩⟩
          · exact hRestProp q hq_rest hq_ne x hx_rest
    exact hAux deckPlanes hDeckNz

  have hHalfBallSub : ∀ (y₁ : R3) (r₀ : ℝ), 0 < r₀ →
      (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ ≠ h.2 →
        ∀ x ∈ Metric.ball y₁ r₀,
          (inner ℝ h.1 x < h.2 ↔ inner ℝ h.1 y₁ < h.2) ∧
          (h.2 < inner ℝ h.1 x ↔ h.2 < inner ℝ h.1 y₁)) →
      ∀ (n₀ : R3) (c₀ : ℝ), inner ℝ n₀ y₁ = c₀ →
      (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 →
        ∃ lam : ℝ, lam ≠ 0 ∧ h.1 = lam • n₀ ∧ h.2 = lam * c₀) →
      ∀ P ∈ cleanPieces, ∀ x_test ∈ Metric.ball y₁ r₀,
        x_test ∈ polyCellSet P.1 → inner ℝ n₀ x_test < c₀ →
        ({x ∈ Metric.ball y₁ r₀ | inner ℝ n₀ x ≤ c₀} ⊆ polyCellSet P.1) ∧
        ({x ∈ Metric.ball y₁ r₀ | inner ℝ n₀ x < c₀} ⊆ interior (polyCellSet P.1)) := by
    intro y₁ r₀ hr₀ hSlack n₀ c₀ hy₁_eq hIncCopl P hP x_test hx_test_ball hx_test_cell hx_test_lt
    have hP_planes := (hCleanCore P hP).2.1
    have hNzP : ∀ q ∈ P.1, q.1 ≠ 0 := fun q hq => (hP_planes q hq).1
    have hPointwise : ∀ q ∈ P.1, ∀ x ∈ Metric.ball y₁ r₀,
        (inner ℝ n₀ x ≤ c₀ → inner ℝ q.1 x ≤ q.2) ∧
        (inner ℝ n₀ x < c₀ → inner ℝ q.1 x < q.2) := by
      intro q hq x hx_ball
      have hq_sign : ∃ (h : R3 × ℝ) (ε_q : ℝ),
          h ∈ deckPlanes ∧ (ε_q = 1 ∨ ε_q = -1) ∧ q.1 = ε_q • h.1 ∧ q.2 = ε_q * h.2 := by
        rcases (hP_planes q hq).2 with hq_in | hq_neg
        · exact ⟨q, 1, hq_in, Or.inl rfl, (one_smul ℝ q.1).symm, (one_mul q.2).symm⟩
        · refine ⟨(-q.1, -q.2), -1, hq_neg, Or.inr rfl, ?_, by ring⟩
          ext i; simp
      obtain ⟨h, ε_q, hh_mem, hε_cases, hq1, hq2⟩ := hq_sign
      have hEval : ∀ w : R3, inner ℝ q.1 w - q.2 = ε_q * (inner ℝ h.1 w - h.2) := by
        intro w
        rw [hq1, hq2, real_inner_smul_left]
        ring
      have hTestLe : inner ℝ q.1 x_test - q.2 ≤ 0 := sub_nonpos.mpr (hx_test_cell q hq)
      rw [hEval x_test] at hTestLe
      by_cases hInc : inner ℝ h.1 y₁ = h.2
      · obtain ⟨lam, hlam_ne, hh1, hh2⟩ := hIncCopl h hh_mem hInc
        let μ : ℝ := ε_q * lam
        have hμ_ne : μ ≠ 0 := by
          rcases hε_cases with rfl | rfl <;> simp [μ, hlam_ne]
        have hEvalN : ∀ w : R3, ε_q * (inner ℝ h.1 w - h.2) = μ * (inner ℝ n₀ w - c₀) := by
          intro w
          rw [hh1, hh2, real_inner_smul_left]
          dsimp [μ]; ring
        rw [hEvalN x_test] at hTestLe
        have hμ_pos : 0 < μ := by
          rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
          · exfalso
            have hpos_prod := mul_pos_of_neg_of_neg hμ_neg (sub_neg.mpr hx_test_lt)
            linarith only [hpos_prod, hTestLe]
          · exact hμ_pos
        refine ⟨fun hx_le => ?_, fun hx_lt => ?_⟩
        · have hle0 : inner ℝ q.1 x - q.2 ≤ 0 := by
            rw [hEval x, hEvalN x]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hμ_pos) (sub_nonpos.mpr hx_le)
          exact sub_nonpos.mp hle0
        · have hlt0 : inner ℝ q.1 x - q.2 < 0 := by
            rw [hEval x, hEvalN x]
            exact mul_neg_of_pos_of_neg hμ_pos (sub_neg.mpr hx_lt)
          exact sub_neg.mp hlt0
      · have hSl_test := hSlack h hh_mem hInc x_test hx_test_ball
        have hSl_x := hSlack h hh_mem hInc x hx_ball
        have hStrict : inner ℝ q.1 x < q.2 := by
          have : inner ℝ q.1 x - q.2 < 0 := by
            rw [hEval x]
            rcases lt_or_gt_of_ne hInc with hy_lt | hy_gt
            · have ht_lt : inner ℝ h.1 x_test < h.2 := hSl_test.1.mpr hy_lt
              have hx_lt' : inner ℝ h.1 x < h.2 := hSl_x.1.mpr hy_lt
              rcases hε_cases with rfl | rfl <;> linarith
            · have ht_gt : h.2 < inner ℝ h.1 x_test := hSl_test.2.mpr hy_gt
              have hx_gt' : h.2 < inner ℝ h.1 x := hSl_x.2.mpr hy_gt
              rcases hε_cases with rfl | rfl <;> linarith
          linarith
        exact ⟨fun _ => le_of_lt hStrict, fun _ => hStrict⟩
    refine ⟨?_, ?_⟩
    · rintro x ⟨hx_ball, hx_le⟩ q hq
      exact (hPointwise q hq x hx_ball).1 hx_le
    · rintro x ⟨hx_ball, hx_lt⟩
      rw [hPolyIntEq P.1 hNzP]
      intro q hq
      exact (hPointwise q hq x hx_ball).2 hx_lt

  
  have hCoverFin : ∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedCube3 1, ‖x - y₁‖ < δ →
        ∃ i : Fin cleanPieces.length, x ∈ polyCellSet cleanPieces[i].1 := by
    intro y₁ hy₁ hy₁_z hΘy₁_z
    obtain ⟨δ, hδ_pos, hδ⟩ := hC13 y₁ hy₁ hy₁_z hΘy₁_z
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hx hdist
    obtain ⟨⟨P, hP, hxP⟩, _⟩ := hδ x hx hdist
    rcases List.mem_iff_getElem.mp hP with ⟨n, hn, hEq⟩
    exact ⟨⟨n, hn⟩, hEq.symm ▸ hxP⟩

  
  have hC14 : ∀ y₁ ∈ D_til ∩ openCube3 1, |Θ y₁ 2| < 1 →
      (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ ≠ h.2) →
      ∃! i : Fin cleanPieces.length, y₁ ∈ polyCellSet cleanPieces[i].1 := by
    rintro y₁ ⟨hy₁_D, hy₁_open⟩ hΘy₁_z hAvoid
    obtain ⟨δ, hδ_pos, hδ_fin⟩ := hCoverFin y₁ hy₁_D (hy₁_open 2) hΘy₁_z
    obtain ⟨i₀, hi₀⟩ := hδ_fin y₁ (hOpenSubClosed hy₁_open) (by rw [sub_self, norm_zero]; exact hδ_pos)
    have hInInt : ∀ j : Fin cleanPieces.length,
        y₁ ∈ polyCellSet cleanPieces[j].1 → y₁ ∈ interior (polyCellSet cleanPieces[j].1) := by
      intro j hj
      have hCoreJ := hCleanCore cleanPieces[j] (List.getElem_mem j.isLt)
      rw [hPolyIntEq cleanPieces[j].1 (fun q hq => (hCoreJ.2.1 q hq).1)]
      intro q hq
      have hle : inner ℝ q.1 y₁ ≤ q.2 := hj q hq
      have hne : inner ℝ q.1 y₁ ≠ q.2 := by
        rcases (hCoreJ.2.1 q hq).2 with hq_in | hq_neg
        · exact hAvoid q hq_in
        · intro heq
          apply hAvoid (-q.1, -q.2) hq_neg
          simp only [inner_neg_left, heq]
      exact lt_of_le_of_ne hle hne
    refine ⟨i₀, hi₀, ?_⟩
    intro j hj
    by_contra hij
    exact Set.disjoint_left.mp (hC12 j i₀ hij) (hInInt j hj) (hInInt i₀ hi₀)

  
  have hC15 : ∀ y₁ ∈ D_til ∩ openCube3 1, |Θ y₁ 2| < 1 →
      ∀ h₀ ∈ deckPlanes, inner ℝ h₀.1 y₁ = h₀.2 →
      (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 → IsCoplanarPlanePair h₀ h) →
      ∃ (r : ℝ) (i_pos i_neg : Fin cleanPieces.length),
        0 < r ∧ i_pos ≠ i_neg ∧
        Metric.ball y₁ r ⊆ openCube3 1 ∧
        {x ∈ Metric.ball y₁ r | inner ℝ h₀.1 x ≤ h₀.2} ⊆ polyCellSet cleanPieces[i_pos].1 ∧
        {x ∈ Metric.ball y₁ r | h₀.2 ≤ inner ℝ h₀.1 x} ⊆ polyCellSet cleanPieces[i_neg].1 ∧
        (∀ j : Fin cleanPieces.length, (Metric.ball y₁ r ∩ polyCellSet cleanPieces[j].1).Nonempty →
          j = i_pos ∨ j = i_neg) ∧
        (∀ z ∈ Metric.ball y₁ r, inner ℝ h₀.1 z < h₀.2 →
          ∀ w : R3, cleanPieces[i_neg].2 w = cleanPieces[i_pos].2 z → inner ℝ h₀.1 w < h₀.2) := by
    rintro y₁ ⟨hy₁_D, hy₁_open⟩ hΘy₁_z h₀ hh₀_mem hh₀_eq hIncCopl
    obtain ⟨δ₀, hδ₀_pos, hδ₀_fin⟩ := hCoverFin y₁ hy₁_D (hy₁_open 2) hΘy₁_z
    obtain ⟨r_c, hr_c_pos, hr_c_sub⟩ := hBallSubOpenCube y₁ hy₁_open
    obtain ⟨r₀, hr₀_pos, hr₀_le_min, hSlack₀⟩ :=
      hNonIncSlack y₁ (min δ₀ r_c) (lt_min hδ₀_pos hr_c_pos)
    have hr₀_le_δ : r₀ ≤ δ₀ := le_trans hr₀_le_min (min_le_left _ _)
    have hr₀_le_rc : r₀ ≤ r_c := le_trans hr₀_le_min (min_le_right _ _)
    have hBall₀_open : Metric.ball y₁ r₀ ⊆ openCube3 1 :=
      Set.Subset.trans (Metric.ball_subset_ball hr₀_le_rc) hr_c_sub
    have hh₀_nz : h₀.1 ≠ 0 := hDeckNz h₀ hh₀_mem
    have hh₀_pos : 0 < ‖h₀.1‖ := norm_pos_iff.mpr hh₀_nz
    have hh₀_ne : ‖h₀.1‖ ≠ 0 := ne_of_gt hh₀_pos
    let step : ℝ := r₀ / (2 * ‖h₀.1‖)
    have hstep_pos : 0 < step := div_pos hr₀_pos (by linarith)
    let x_pos : R3 := y₁ - step • h₀.1
    let x_neg : R3 := y₁ + step • h₀.1
    have hx_pos_ball : x_pos ∈ Metric.ball y₁ r₀ := by
      have hsub : x_pos - y₁ = -(step • h₀.1) := by dsimp [x_pos]; abel
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, norm_smul,
        Real.norm_of_nonneg (le_of_lt hstep_pos)]
      have hcalc : step * ‖h₀.1‖ = r₀ / 2 := by dsimp [step]; field_simp [hh₀_ne]
      linarith only [hr₀_pos, hcalc]
    have hx_neg_ball : x_neg ∈ Metric.ball y₁ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, show x_neg - y₁ = step • h₀.1 by dsimp [x_neg]; abel,
        norm_smul, Real.norm_of_nonneg (le_of_lt hstep_pos)]
      have hcalc : step * ‖h₀.1‖ = r₀ / 2 := by dsimp [step]; field_simp [hh₀_ne]
      linarith
    have hx_pos_lt : inner ℝ h₀.1 x_pos < h₀.2 := by
      dsimp [x_pos]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hh₀_eq]
      have hcalc : step * ‖h₀.1‖ ^ 2 = (r₀ / 2) * ‖h₀.1‖ := by dsimp [step]; field_simp [hh₀_ne]
      have hp : 0 < (r₀ / 2) * ‖h₀.1‖ := mul_pos (by linarith) hh₀_pos
      linarith
    have hx_neg_gt : h₀.2 < inner ℝ h₀.1 x_neg := by
      dsimp [x_neg]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hh₀_eq]
      have hcalc : step * ‖h₀.1‖ ^ 2 = (r₀ / 2) * ‖h₀.1‖ := by dsimp [step]; field_simp [hh₀_ne]
      have hp : 0 < (r₀ / 2) * ‖h₀.1‖ := mul_pos (by linarith) hh₀_pos
      linarith
    obtain ⟨i_pos, hi_pos_mem⟩ := hδ₀_fin x_pos (hOpenSubClosed (hBall₀_open hx_pos_ball))
      (lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_eq_norm] using hx_pos_ball) hr₀_le_δ)
    obtain ⟨i_neg, hi_neg_mem⟩ := hδ₀_fin x_neg (hOpenSubClosed (hBall₀_open hx_neg_ball))
      (lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_eq_norm] using hx_neg_ball) hr₀_le_δ)
    have hCoplPos : ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 →
        ∃ lam : ℝ, lam ≠ 0 ∧ h.1 = lam • h₀.1 ∧ h.2 = lam * h₀.2 :=
      fun h hh hEq => hCoplanar h₀ h hh₀_nz (hDeckNz h hh) (hIncCopl h hh hEq)
    have hCoplNeg : ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 →
        ∃ lam : ℝ, lam ≠ 0 ∧ h.1 = lam • (-h₀.1) ∧ h.2 = lam * (-h₀.2) := by
      intro h hh hEq
      obtain ⟨lam, hlam_ne, hh1, hh2⟩ := hCoplPos h hh hEq
      refine ⟨-lam, neg_ne_zero.mpr hlam_ne, ?_, by linarith⟩
      rw [hh1, neg_smul_neg]
    obtain ⟨hSubPos₀, hIntPos₀⟩ := hHalfBallSub y₁ r₀ hr₀_pos hSlack₀ h₀.1 h₀.2 hh₀_eq hCoplPos
      cleanPieces[i_pos] (List.getElem_mem i_pos.isLt) x_pos hx_pos_ball hi_pos_mem hx_pos_lt
    obtain ⟨hSubNeg₀', hIntNeg₀'⟩ := hHalfBallSub y₁ r₀ hr₀_pos hSlack₀ (-h₀.1) (-h₀.2)
      (by rw [inner_neg_left, hh₀_eq]) hCoplNeg
      cleanPieces[i_neg] (List.getElem_mem i_neg.isLt) x_neg hx_neg_ball hi_neg_mem
      (by rw [inner_neg_left]; linarith)
    have hSubNeg₀ : {x ∈ Metric.ball y₁ r₀ | h₀.2 ≤ inner ℝ h₀.1 x} ⊆ polyCellSet cleanPieces[i_neg].1 := by
      rintro x ⟨hx_b, hx_ge⟩
      exact hSubNeg₀' ⟨hx_b, by rw [inner_neg_left]; linarith⟩
    have hIntNeg₀ : {x ∈ Metric.ball y₁ r₀ | h₀.2 < inner ℝ h₀.1 x} ⊆
        interior (polyCellSet cleanPieces[i_neg].1) := by
      rintro x ⟨hx_b, hx_gt⟩
      exact hIntNeg₀' ⟨hx_b, by rw [inner_neg_left]; linarith⟩
    have hi_ne : i_pos ≠ i_neg := by
      intro hEqIdx
      have hSign := (hCleanCore cleanPieces[i_pos] (List.getElem_mem i_pos.isLt)).2.2.2.1 h₀ hh₀_mem
      have hx_neg_in_pos : x_neg ∈ polyCellSet cleanPieces[i_pos].1 := hEqIdx ▸ hi_neg_mem
      rcases hSign with hh_in | hh_neg
      · have := hx_neg_in_pos h₀ hh_in; linarith
      · have h1 := hi_pos_mem (-h₀.1, -h₀.2) hh_neg
        simp only [inner_neg_left] at h1; linarith
    have hTwoOwners₀ : ∀ j : Fin cleanPieces.length,
        (Metric.ball y₁ r₀ ∩ polyCellSet cleanPieces[j].1).Nonempty → j = i_pos ∨ j = i_neg := by
      rintro j ⟨x, hx_ball, hx_cell⟩
      have hCoreJ := hCleanCore cleanPieces[j] (List.getElem_mem j.isLt)
      obtain ⟨u_j, hu_j⟩ := hCoreJ.1
      have hNzJ : ∀ q ∈ cleanPieces[j].1, q.1 ≠ 0 := fun q hq => (hCoreJ.2.1 q hq).1
      have hx_dist : ‖x - y₁‖ < r₀ := by rwa [Metric.mem_ball, dist_eq_norm] at hx_ball
      have hden_pos : 0 < 2 * (‖u_j - x‖ + 1) := by linarith [norm_nonneg (u_j - x)]
      let t : ℝ := min (1 / 2) ((r₀ - ‖x - y₁‖) / (2 * (‖u_j - x‖ + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hden_pos)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht_le2 : t ≤ (r₀ - ‖x - y₁‖) / (2 * (‖u_j - x‖ + 1)) := min_le_right _ _
      let z_t : R3 := (1 - t) • x + t • u_j
      have hzt_intJ : z_t ∈ interior (polyCellSet cleanPieces[j].1) :=
        hPolySegInt cleanPieces[j].1 hNzJ x hx_cell u_j hu_j t ⟨ht_pos, ht_lt1⟩
      have hzt_ball : z_t ∈ Metric.ball y₁ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hstep_z : ‖z_t - x‖ < (r₀ - ‖x - y₁‖) / 2 := by
          have hsub : z_t - x = t • (u_j - x) := by
            dsimp [z_t]; ext k; change (1 - t) * x k + t * u_j k - x k = t * (u_j k - x k); ring
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have h1 : t * ‖u_j - x‖ ≤ ((r₀ - ‖x - y₁‖) / (2 * (‖u_j - x‖ + 1))) * ‖u_j - x‖ :=
            mul_le_mul_of_nonneg_right ht_le2 (norm_nonneg _)
          have h2 : ((r₀ - ‖x - y₁‖) / (2 * (‖u_j - x‖ + 1))) * ‖u_j - x‖ <
              ((r₀ - ‖x - y₁‖) / (2 * (‖u_j - x‖ + 1))) * (‖u_j - x‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos (by linarith) hden_pos)
          have h3 : ((r₀ - ‖x - y₁‖) / (2 * (‖u_j - x‖ + 1))) * (‖u_j - x‖ + 1) =
              (r₀ - ‖x - y₁‖) / 2 := by
            have hne : ‖u_j - x‖ + 1 ≠ 0 := by linarith [norm_nonneg (u_j - x)]
            field_simp [hne]
          linarith
        calc ‖z_t - y₁‖ = ‖(z_t - x) + (x - y₁)‖ := by congr 1; abel
          _ ≤ ‖z_t - x‖ + ‖x - y₁‖ := norm_add_le _ _
          _ < r₀ := by linarith
      have hzt_intJ_strict := (Set.ext_iff.mp (hPolyIntEq cleanPieces[j].1 hNzJ) z_t).mp hzt_intJ
      rcases hCoreJ.2.2.2.1 h₀ hh₀_mem with hh_in | hh_neg
      · have hlt_zt : inner ℝ h₀.1 z_t < h₀.2 := hzt_intJ_strict h₀ hh_in
        have hzt_pos : z_t ∈ interior (polyCellSet cleanPieces[i_pos].1) :=
          hIntPos₀ ⟨hzt_ball, hlt_zt⟩
        left
        by_contra hne_pos
        exact Set.disjoint_left.mp (hC12 j i_pos hne_pos) hzt_intJ hzt_pos
      · have hgt_zt : h₀.2 < inner ℝ h₀.1 z_t := by
          have := hzt_intJ_strict (-h₀.1, -h₀.2) hh_neg
          simp only [inner_neg_left] at this; linarith
        have hzt_neg : z_t ∈ interior (polyCellSet cleanPieces[i_neg].1) :=
          hIntNeg₀ ⟨hzt_ball, hgt_zt⟩
        right
        by_contra hne_neg
        exact Set.disjoint_left.mp (hC12 j i_neg hne_neg) hzt_intJ hzt_neg
    
    have hCorePos := hCleanCore cleanPieces[i_pos] (List.getElem_mem i_pos.isLt)
    have hCoreNeg := hCleanCore cleanPieces[i_neg] (List.getElem_mem i_neg.isLt)
    let M_pos := cleanPieces[i_pos].2
    let M_neg := cleanPieces[i_neg].2
    obtain ⟨hL_neg, _, _⟩ := hAffInv M_neg hCoreNeg.2.2.2.2.2.1
    let Φ : R3 →ᵃ[ℝ] R3 := (affInv3 M_neg).comp M_pos
    have hy₁_pos : y₁ ∈ polyCellSet cleanPieces[i_pos].1 :=
      hSubPos₀ ⟨Metric.mem_ball_self hr₀_pos, le_of_eq hh₀_eq⟩
    have hy₁_neg : y₁ ∈ polyCellSet cleanPieces[i_neg].1 :=
      hSubNeg₀ ⟨Metric.mem_ball_self hr₀_pos, le_of_eq hh₀_eq.symm⟩
    have hΦ_y₁ : Φ y₁ = y₁ := by
      change affInv3 M_neg (M_pos y₁) = y₁
      have h1 : M_pos y₁ = Θ y₁ := (hCorePos.2.2.2.2.2.2 hy₁_pos).symm
      have h2 : Θ y₁ = M_neg y₁ := hCoreNeg.2.2.2.2.2.2 hy₁_neg
      rw [h1, h2, hL_neg y₁]
    have hContΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
    obtain ⟨δ_Φ, hδ_Φ_pos, hδ_Φ⟩ :=
      Metric.continuousAt_iff.mp hContΦ.continuousAt r₀ hr₀_pos
    let r : ℝ := min r₀ δ_Φ
    have hr_pos : 0 < r := lt_min hr₀_pos hδ_Φ_pos
    have hr_le₀ : r ≤ r₀ := min_le_left _ _
    have hr_leΦ : r ≤ δ_Φ := min_le_right _ _
    refine ⟨r, i_pos, i_neg, hr_pos, hi_ne,
      Set.Subset.trans (Metric.ball_subset_ball hr_le₀) hBall₀_open,
      fun x hx => hSubPos₀ ⟨Metric.ball_subset_ball hr_le₀ hx.1, hx.2⟩,
      fun x hx => hSubNeg₀ ⟨Metric.ball_subset_ball hr_le₀ hx.1, hx.2⟩,
      fun j ⟨x, hx_b, hx_c⟩ => hTwoOwners₀ j ⟨x, Metric.ball_subset_ball hr_le₀ hx_b, hx_c⟩,
      ?_⟩
    intro z hz_ball hz_lt w hw_eq
    have hw_Φ : w = Φ z := by
      calc w = affInv3 M_neg (M_neg w) := (hL_neg w).symm
        _ = affInv3 M_neg (M_pos z) := by rw [hw_eq]
        _ = Φ z := rfl
    have hw_ball₀ : w ∈ Metric.ball y₁ r₀ := by
      rw [hw_Φ, Metric.mem_ball, ← hΦ_y₁]
      exact hδ_Φ (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) hr_leΦ)
    by_contra hw_not_lt
    have hw_ge : h₀.2 ≤ inner ℝ h₀.1 w := not_lt.mp hw_not_lt
    have hw_cell : w ∈ polyCellSet cleanPieces[i_neg].1 := hSubNeg₀ ⟨hw_ball₀, hw_ge⟩
    have hz_cell : z ∈ polyCellSet cleanPieces[i_pos].1 :=
      hSubPos₀ ⟨Metric.ball_subset_ball hr_le₀ hz_ball, le_of_lt hz_lt⟩
    have hw_D : w ∈ D_til := hCoreNeg.2.2.2.2.1 hw_cell
    have hz_D : z ∈ D_til := hCorePos.2.2.2.2.1 hz_cell
    have hΘw : Θ w = M_neg w := hCoreNeg.2.2.2.2.2.2 hw_cell
    have hΘz : Θ z = M_pos z := hCorePos.2.2.2.2.2.2 hz_cell
    have hΘ_eq : Θ w = Θ z := by rw [hΘw, hw_eq, ← hΘz]
    have hw_eq_z : w = z := by
      calc w = Θ (Θ w) := ((hInv_Θ w hw_D).1).symm
        _ = Θ (Θ z) := by rw [hΘ_eq]
        _ = z := (hInv_Θ z hz_D).1
    rw [hw_eq_z] at hw_ge
    linarith

  
  have hC16 : ∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 →
      ∀ h_wall ∈ pullbackCubePlanes 1,
        (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 y₁ = 1 ∧ |y₁ 0| ≠ |y₁ 1|) →
        (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 → IsCoplanarPlanePair h_wall h) →
        (∃! i : Fin cleanPieces.length, y₁ ∈ polyCellSet cleanPieces[i].1) ∧
        (∀ i : Fin cleanPieces.length, y₁ ∈ polyCellSet cleanPieces[i].1 →
          ∃ r : ℝ, 0 < r ∧ Metric.ball y₁ r ∩ closedCube3 1 ⊆ polyCellSet cleanPieces[i].1) := by
    intro y₁ hy₁_D hy₁_z hΘy₁_z h_wall hh_wall_cube ⟨_, hy₁_wall1, _⟩ hIncCopl
    have hy₁_cube : y₁ ∈ closedCube3 1 := hD_sub hy₁_D
    have hh_wall_prop := hCubePlanesProp h_wall hh_wall_cube
    have hh_wall_nz : h_wall.1 ≠ 0 := hh_wall_prop.1
    have hh_wall_c : h_wall.2 = 1 := hh_wall_prop.2
    have hy₁_wall_eq : inner ℝ h_wall.1 y₁ = h_wall.2 := hy₁_wall1.trans hh_wall_c.symm
    obtain ⟨δ₀, hδ₀_pos, hδ₀_fin⟩ := hCoverFin y₁ hy₁_D hy₁_z hΘy₁_z
    obtain ⟨r, hr_pos, hr_le_δ, hSlack⟩ := hNonIncSlack y₁ δ₀ hδ₀_pos
    have hden_pos : 0 < 2 * (‖y₁‖ + 1) := by linarith [norm_nonneg y₁]
    let t₀ : ℝ := min (1 / 2) (r / (2 * (‖y₁‖ + 1)))
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hr_pos hden_pos)
    have ht₀_le1 : t₀ ≤ 1 / 2 := min_le_left _ _
    have ht₀_le2 : t₀ ≤ r / (2 * (‖y₁‖ + 1)) := min_le_right _ _
    have h1t₀_pos : 0 < 1 - t₀ := by linarith
    let x_in : R3 := (1 - t₀) • y₁
    have hx_in_open : x_in ∈ openCube3 1 := by
      intro k
      have hyk : |y₁ k| ≤ 1 := hy₁_cube k
      have hxk : x_in k = (1 - t₀) * y₁ k := rfl
      rw [hxk, abs_mul, abs_of_pos h1t₀_pos]
      calc (1 - t₀) * |y₁ k| ≤ (1 - t₀) * 1 := mul_le_mul_of_nonneg_left hyk (le_of_lt h1t₀_pos)
        _ < 1 := by linarith
    have hx_in_ball : x_in ∈ Metric.ball y₁ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x_in - y₁ = (-t₀) • y₁ := by
        dsimp [x_in]; ext k; change (1 - t₀) * y₁ k - y₁ k = -t₀ * y₁ k; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht₀_pos]
      have h1 : t₀ * ‖y₁‖ ≤ (r / (2 * (‖y₁‖ + 1))) * ‖y₁‖ :=
        mul_le_mul_of_nonneg_right ht₀_le2 (norm_nonneg y₁)
      have h2 : (r / (2 * (‖y₁‖ + 1))) * ‖y₁‖ < (r / (2 * (‖y₁‖ + 1))) * (‖y₁‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hr_pos hden_pos)
      have h3 : (r / (2 * (‖y₁‖ + 1))) * (‖y₁‖ + 1) = r / 2 := by
        have hne : ‖y₁‖ + 1 ≠ 0 := by linarith [norm_nonneg y₁]
        field_simp [hne]
      linarith
    have hx_in_lt : inner ℝ h_wall.1 x_in < h_wall.2 :=
      (hCubeOpenIff x_in).mpr hx_in_open h_wall hh_wall_cube
    obtain ⟨i_wall, hi_wall_mem⟩ := hδ₀_fin x_in (hOpenSubClosed hx_in_open)
      (lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_eq_norm] using hx_in_ball) hr_le_δ)
    have hCoplWall : ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 →
        ∃ lam : ℝ, lam ≠ 0 ∧ h.1 = lam • h_wall.1 ∧ h.2 = lam * h_wall.2 :=
      fun h hh hEq => hCoplanar h_wall h hh_wall_nz (hDeckNz h hh) (hIncCopl h hh hEq)
    obtain ⟨hSubWall, hIntWall⟩ := hHalfBallSub y₁ r hr_pos hSlack h_wall.1 h_wall.2 hy₁_wall_eq
      hCoplWall cleanPieces[i_wall] (List.getElem_mem i_wall.isLt) x_in hx_in_ball hi_wall_mem hx_in_lt
    have hRelBallSub : Metric.ball y₁ r ∩ closedCube3 1 ⊆ polyCellSet cleanPieces[i_wall].1 :=
      fun x ⟨hx_b, hx_c⟩ => hSubWall ⟨hx_b, (hCubeClosedIff x).mpr hx_c h_wall hh_wall_cube⟩
    have hRelOpenSub : Metric.ball y₁ r ∩ openCube3 1 ⊆ interior (polyCellSet cleanPieces[i_wall].1) :=
      fun x ⟨hx_b, hx_o⟩ => hIntWall ⟨hx_b, (hCubeOpenIff x).mpr hx_o h_wall hh_wall_cube⟩
    have hy₁_in_wall : y₁ ∈ polyCellSet cleanPieces[i_wall].1 :=
      hRelBallSub ⟨Metric.mem_ball_self hr_pos, hy₁_cube⟩
    have hUniq : ∀ j : Fin cleanPieces.length,
        y₁ ∈ polyCellSet cleanPieces[j].1 → j = i_wall := by
      intro j hj
      have hCoreJ := hCleanCore cleanPieces[j] (List.getElem_mem j.isLt)
      obtain ⟨u_j, hu_j⟩ := hCoreJ.1
      have hNzJ : ∀ q ∈ cleanPieces[j].1, q.1 ≠ 0 := fun q hq => (hCoreJ.2.1 q hq).1
      have hu_j_strict := (Set.ext_iff.mp (hPolyIntEq cleanPieces[j].1 hNzJ) u_j).mp hu_j
      have hu_j_open : u_j ∈ openCube3 1 :=
        (hCubeOpenIff u_j).mp (fun p hp => hu_j_strict p (hCoreJ.2.2.1 p hp))
      have hden_u : 0 < 2 * (‖u_j - y₁‖ + 1) := by linarith [norm_nonneg (u_j - y₁)]
      let t : ℝ := min (1 / 2) (r / (2 * (‖u_j - y₁‖ + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos hden_u)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht_le2 : t ≤ r / (2 * (‖u_j - y₁‖ + 1)) := min_le_right _ _
      have h1t_pos : 0 < 1 - t := by linarith
      let z_t : R3 := (1 - t) • y₁ + t • u_j
      have hzt_intJ : z_t ∈ interior (polyCellSet cleanPieces[j].1) :=
        hPolySegInt cleanPieces[j].1 hNzJ y₁ hj u_j hu_j t ⟨ht_pos, ht_lt1⟩
      have hzt_ball : z_t ∈ Metric.ball y₁ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z_t - y₁ = t • (u_j - y₁) := by
          dsimp [z_t]; ext k; change (1 - t) * y₁ k + t * u_j k - y₁ k = t * (u_j k - y₁ k); ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have h1 : t * ‖u_j - y₁‖ ≤ (r / (2 * (‖u_j - y₁‖ + 1))) * ‖u_j - y₁‖ :=
          mul_le_mul_of_nonneg_right ht_le2 (norm_nonneg _)
        have h2 : (r / (2 * (‖u_j - y₁‖ + 1))) * ‖u_j - y₁‖ <
            (r / (2 * (‖u_j - y₁‖ + 1))) * (‖u_j - y₁‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hr_pos hden_u)
        have h3 : (r / (2 * (‖u_j - y₁‖ + 1))) * (‖u_j - y₁‖ + 1) = r / 2 := by
          have hne : ‖u_j - y₁‖ + 1 ≠ 0 := by linarith [norm_nonneg (u_j - y₁)]
          field_simp [hne]
        linarith
      have hzt_open : z_t ∈ openCube3 1 := by
        intro k
        have hyk : |y₁ k| ≤ 1 := hy₁_cube k
        have huk : |u_j k| < 1 := hu_j_open k
        have hzk : z_t k = (1 - t) * y₁ k + t * u_j k := rfl
        rw [hzk]
        have htri : |(1 - t) * y₁ k + t * u_j k| ≤ |(1 - t) * y₁ k| + |t * u_j k| :=
          abs_add_le _ _
        rw [abs_mul, abs_mul, abs_of_pos h1t_pos, abs_of_pos ht_pos] at htri
        have hm1 : (1 - t) * |y₁ k| ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left hyk (le_of_lt h1t_pos)
        have hm2 : t * |u_j k| < t * 1 :=
          mul_lt_mul_of_pos_left huk ht_pos
        linarith only [htri, hm1, hm2]
      have hzt_intWall : z_t ∈ interior (polyCellSet cleanPieces[i_wall].1) :=
        hRelOpenSub ⟨hzt_ball, hzt_open⟩
      by_contra hij
      exact Set.disjoint_left.mp (hC12 j i_wall hij) hzt_intJ hzt_intWall
    refine ⟨⟨i_wall, hy₁_in_wall, hUniq⟩, ?_⟩
    intro i hi
    rw [hUniq i hi]
    exact ⟨r, hr_pos, hRelBallSub⟩

  exact ⟨cleanPieces, deckPlanes, richPlanes,
    hd₀_pos, hd₀_lt, hD_sub, hMaps_Θ, hInv_Θ, hRim_Θ,
    hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15, hC16⟩


theorem moment_curve_avoidance_and_cofactor_toolkit : IsMomentCurveAvoidEngine ∧
    MCAlgebraicToolkit ∧
    (∀ (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))) (richPlanes : List (R3 × ℝ)),
      (∀ P ∈ cleanPieces, Function.Bijective P.2) →
      (∀ h ∈ richPlanes, h.1 ≠ 0) →
      ∃ (allMaps : List (R3 →ᵃ[ℝ] R3)) (extPlanes₁ extPlanes₂ : List (R3 × ℝ)),
        IsEnlargedMapPlaneSystem cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂) :=
by
  
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hCross0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := fun _ _ => rfl
  have hCross1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := fun _ _ => rfl
  have hCross2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := fun _ _ => rfl
  have hNzCoord : ∀ u : R3, u ≠ 0 ↔ (u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0) := by
    intro u
    constructor
    · intro hu
      by_contra hAll
      push Not at hAll
      apply hu
      ext i
      fin_cases i
      · exact hAll.1
      · exact hAll.2.1
      · exact hAll.2.2
    · rintro (h0 | h1 | h2) rfl
      · exact h0 rfl
      · exact h1 rfl
      · exact h2 rfl
  have hInnerSelfPos : ∀ u : R3, u ≠ 0 → 0 < inner ℝ u u := by
    intro u hu
    rw [hInnerEq]
    by_contra hle
    have h0 : u 0 = 0 := by nlinarith
    have h1 : u 1 = 0 := by nlinarith
    have h2 : u 2 = 0 := by nlinarith
    rcases (hNzCoord u).mp hu with hc0 | hc1 | hc2
    · exact hc0 h0
    · exact hc1 h1
    · exact hc2 h2
  have hPullChar : ∀ (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) (x v : R3),
      inner ℝ (pullbackPlane3 M h).1 v = inner ℝ h.1 (M.linear v) ∧
      (inner ℝ (pullbackPlane3 M h).1 x = (pullbackPlane3 M h).2 ↔ inner ℝ h.1 (M x) = h.2) := by
    intro M h x v
    have hLin : ∀ u : R3, inner ℝ (pullbackPlane3 M h).1 u = inner ℝ h.1 (M.linear u) :=
      fun u => LinearMap.adjoint_inner_left M.linear u h.1
    refine ⟨hLin v, ?_⟩
    have hMx : M.linear x = M x - M 0 := by
      simpa only [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub M x 0
    rw [hLin x, hMx, inner_sub_right]
    dsimp only [pullbackPlane3]
    constructor <;> intro hEq <;> linarith

  
  have hEngine : IsMomentCurveAvoidEngine := by
    have hQuadFin : ∀ a₀ a₁ a₂ : ℝ, (a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) →
        ({t : ℝ | a₀ + a₁ * t + a₂ * t ^ 2 = 0}).Finite := by
      intro a₀ a₁ a₂ hNz
      let Z : Set ℝ := {t : ℝ | a₀ + a₁ * t + a₂ * t ^ 2 = 0}
      change Z.Finite
      by_cases hZ0 : Z.Nonempty
      · obtain ⟨t₁, ht₁⟩ := hZ0
        have ht₁_eq : a₀ + a₁ * t₁ + a₂ * t₁ ^ 2 = 0 := ht₁
        by_cases hSub1 : Z ⊆ {t₁}
        · exact (Set.finite_singleton t₁).subset hSub1
        · obtain ⟨t₂, ht₂, ht₂_ne_mem⟩ := Set.not_subset.mp hSub1
          have ht₂_eq : a₀ + a₁ * t₂ + a₂ * t₂ ^ 2 = 0 := ht₂
          have ht₂_ne : t₂ ≠ t₁ := Set.mem_singleton_iff.not.mp ht₂_ne_mem
          have hsub_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht₂_ne
          have ha₂_ne : a₂ ≠ 0 := by
            intro ha₂
            have hlin : a₁ * (t₂ - t₁) = 0 := by
              calc a₁ * (t₂ - t₁)
                  = (a₀ + a₁ * t₂ + a₂ * t₂ ^ 2) - (a₀ + a₁ * t₁ + a₂ * t₁ ^ 2) -
                      a₂ * (t₂ ^ 2 - t₁ ^ 2) := by ring
                _ = 0 - 0 - 0 * (t₂ ^ 2 - t₁ ^ 2) := by rw [ht₂_eq, ht₁_eq, ha₂]
                _ = 0 := by ring
            have ha₁ : a₁ = 0 := (mul_eq_zero.mp hlin).resolve_right hsub_ne
            have ha₀ : a₀ = 0 := by
              have h := ht₁_eq
              rw [ha₁, ha₂] at h
              linarith
            rcases hNz with hc0 | hc1 | hc2
            · exact hc0 ha₀
            · exact hc1 ha₁
            · exact hc2 ha₂
          refine ((Set.finite_singleton t₁).union (Set.finite_singleton t₂)).subset ?_
          intro t ht
          have ht_eq : a₀ + a₁ * t + a₂ * t ^ 2 = 0 := ht
          have hLag : (a₂ * (t₂ - t₁)) * ((t - t₁) * (t - t₂)) = 0 := by
            calc (a₂ * (t₂ - t₁)) * ((t - t₁) * (t - t₂))
                = (t₂ - t₁) * ((a₀ + a₁ * t + a₂ * t ^ 2) - (a₀ + a₁ * t₁ + a₂ * t₁ ^ 2)) -
                  (t - t₁) * ((a₀ + a₁ * t₂ + a₂ * t₂ ^ 2) - (a₀ + a₁ * t₁ + a₂ * t₁ ^ 2)) := by ring
              _ = (t₂ - t₁) * (0 - 0) - (t - t₁) * (0 - 0) := by rw [ht_eq, ht₁_eq, ht₂_eq]
              _ = 0 := by ring
          have hprod : (t - t₁) * (t - t₂) = 0 :=
            (mul_eq_zero.mp hLag).resolve_left (mul_ne_zero ha₂_ne hsub_ne)
          rcases mul_eq_zero.mp hprod with h1 | h2
          · exact Or.inl (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h1))
          · exact Or.inr (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h2))
      · rw [Set.not_nonempty_iff_eq_empty.mp hZ0]
        exact Set.finite_empty
    have hListUnionFin : ∀ {α : Type} (L : List α) (F : α → Set ℝ),
        (∀ a ∈ L, (F a).Finite) → (⋃ a ∈ L, F a).Finite := by
      intro α L F hF
      induction L with
      | nil =>
        refine Set.finite_empty.subset ?_
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, _⟩
        cases ha
      | cons hd tl ih =>
        refine ((hF hd List.mem_cons_self).union
          (ih (fun a ha => hF a (List.mem_cons_of_mem hd ha)))).subset ?_
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
        rcases List.mem_cons.mp ha with rfl | htl
        · exact Or.inl hxa
        · exact Or.inr (Set.mem_biUnion htl hxa)
    have hRayChoose : ∀ (x₀ v : R3) (ρ : ℝ) (planes : List (R3 × ℝ))
        (active : R3 × ℝ → Prop),
        0 < ρ →
        (∀ k : Fin 3, |v k| ≤ 1) →
        (∀ p ∈ planes, active p → inner ℝ p.1 v ≠ 0) →
        ∃ s : ℝ,
          (∀ k : Fin 3, |(x₀ + s • v) k - x₀ k| < ρ) ∧
          (∀ p ∈ planes, active p → inner ℝ p.1 (x₀ + s • v) ≠ p.2) := by
      intro x₀ v ρ planes active hρ hv hActNz
      let BadS : R3 × ℝ → Set ℝ := fun p =>
        {s : ℝ | active p ∧ inner ℝ p.1 (x₀ + s • v) = p.2}
      have hBadFin : (⋃ p ∈ planes, BadS p).Finite := by
        refine hListUnionFin planes BadS ?_
        intro p hp
        refine (Set.finite_singleton ((p.2 - inner ℝ p.1 x₀) / inner ℝ p.1 v)).subset ?_
        rintro s ⟨hact, hEq⟩
        have hnz : inner ℝ p.1 v ≠ 0 := hActNz p hp hact
        rw [inner_add_right, inner_smul_right] at hEq
        have hs_mul : s * inner ℝ p.1 v = p.2 - inner ℝ p.1 x₀ := by linarith
        exact Set.mem_singleton_iff.mpr ((eq_div_iff hnz).mpr hs_mul)
      obtain ⟨s, hs_mem, hs_notMem⟩ :=
        (Set.Ioo_infinite (by linarith : -(ρ / 2) < ρ / 2)).exists_notMem_finite hBadFin
      have hs_abs : |s| < ρ / 2 := abs_lt.mpr ⟨hs_mem.1, hs_mem.2⟩
      refine ⟨s, ?_, ?_⟩
      · intro k
        have hsub : (x₀ + s • v) k - x₀ k = s * v k := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hsub, abs_mul]
        have hle : |s| * |v k| ≤ |s| := mul_le_of_le_one_right (abs_nonneg s) (hv k)
        linarith
      · intro p hp hact hEq
        exact hs_notMem (Set.mem_biUnion hp ⟨hact, hEq⟩)
    refine ⟨?_, ?_, ?_⟩
    · 
      intro x₀ ρ planes hρ
      let v₁ : R3 := BraidClosure.mkR3 0 0 1
      have hv₁_norm : ∀ k : Fin 3, |v₁ k| ≤ 1 := by
        intro k
        fin_cases k <;> norm_num [v₁, BraidClosure.mkR3]
      have hv₁_nz : ∀ p ∈ planes, p.1 2 ≠ 0 → inner ℝ p.1 v₁ ≠ 0 := by
        intro p _ hp2
        rw [hInnerEq]
        simpa [v₁, BraidClosure.mkR3] using hp2
      obtain ⟨s, hs_dist, hs_avoid⟩ :=
        hRayChoose x₀ v₁ ρ planes (fun p => p.1 2 ≠ 0) hρ hv₁_norm hv₁_nz
      refine ⟨x₀ + s • v₁, ?_, ?_, hs_dist, hs_avoid⟩
      · simp [v₁, BraidClosure.mkR3]
      · simp [v₁, BraidClosure.mkR3]
    · 
      intro x₀ pinAx ρ planes hρ
      let active : R3 × ℝ → Prop := fun p => ∃ j : Fin 3, j ≠ pinAx ∧ p.1 j ≠ 0
      let v₂ : ℝ → R3 := fun t =>
        if pinAx.val = 0 then BraidClosure.mkR3 0 1 t
        else if pinAx.val = 1 then BraidClosure.mkR3 1 0 t
        else BraidClosure.mkR3 1 t 0
      let BadT : R3 × ℝ → Set ℝ := fun p => {t : ℝ | active p ∧ inner ℝ p.1 (v₂ t) = 0}
      have hBadTFin : (⋃ p ∈ planes, BadT p).Finite := by
        refine hListUnionFin planes BadT ?_
        intro p _
        by_cases hact : active p
        · rcases hact with ⟨j, hj_ne, hj_nz⟩
          fin_cases pinAx <;> fin_cases j
          · exact absurd rfl hj_ne
          · refine (hQuadFin (p.1 1) (p.1 2) 0 (Or.inl hj_nz)).subset ?_
            rintro t ⟨_, ht⟩
            change p.1 1 + p.1 2 * t + 0 * t ^ 2 = 0
            rw [hInnerEq] at ht
            have hv2_eq : v₂ t = BraidClosure.mkR3 0 1 t := rfl
            rw [hv2_eq] at ht
            change p.1 0 * 0 + p.1 1 * 1 + p.1 2 * t = 0 at ht
            linarith
          · refine (hQuadFin (p.1 1) (p.1 2) 0 (Or.inr (Or.inl hj_nz))).subset ?_
            rintro t ⟨_, ht⟩
            change p.1 1 + p.1 2 * t + 0 * t ^ 2 = 0
            rw [hInnerEq] at ht
            have hv2_eq : v₂ t = BraidClosure.mkR3 0 1 t := rfl
            rw [hv2_eq] at ht
            change p.1 0 * 0 + p.1 1 * 1 + p.1 2 * t = 0 at ht
            linarith
          · refine (hQuadFin (p.1 0) (p.1 2) 0 (Or.inl hj_nz)).subset ?_
            rintro t ⟨_, ht⟩
            change p.1 0 + p.1 2 * t + 0 * t ^ 2 = 0
            rw [hInnerEq] at ht
            have hv2_eq : v₂ t = BraidClosure.mkR3 1 0 t := rfl
            rw [hv2_eq] at ht
            change p.1 0 * 1 + p.1 1 * 0 + p.1 2 * t = 0 at ht
            linarith
          · exact absurd rfl hj_ne
          · refine (hQuadFin (p.1 0) (p.1 2) 0 (Or.inr (Or.inl hj_nz))).subset ?_
            rintro t ⟨_, ht⟩
            change p.1 0 + p.1 2 * t + 0 * t ^ 2 = 0
            rw [hInnerEq] at ht
            have hv2_eq : v₂ t = BraidClosure.mkR3 1 0 t := rfl
            rw [hv2_eq] at ht
            change p.1 0 * 1 + p.1 1 * 0 + p.1 2 * t = 0 at ht
            linarith
          · refine (hQuadFin (p.1 0) (p.1 1) 0 (Or.inl hj_nz)).subset ?_
            rintro t ⟨_, ht⟩
            change p.1 0 + p.1 1 * t + 0 * t ^ 2 = 0
            rw [hInnerEq] at ht
            have hv2_eq : v₂ t = BraidClosure.mkR3 1 t 0 := rfl
            rw [hv2_eq] at ht
            change p.1 0 * 1 + p.1 1 * t + p.1 2 * 0 = 0 at ht
            linarith
          · refine (hQuadFin (p.1 0) (p.1 1) 0 (Or.inr (Or.inl hj_nz))).subset ?_
            rintro t ⟨_, ht⟩
            change p.1 0 + p.1 1 * t + 0 * t ^ 2 = 0
            rw [hInnerEq] at ht
            have hv2_eq : v₂ t = BraidClosure.mkR3 1 t 0 := rfl
            rw [hv2_eq] at ht
            change p.1 0 * 1 + p.1 1 * t + p.1 2 * 0 = 0 at ht
            linarith
          · exact absurd rfl hj_ne
        · refine Set.finite_empty.subset ?_
          rintro t ⟨ha, _⟩
          exact hact ha
      obtain ⟨tStar, ht_mem, ht_notMem⟩ :=
        (Set.Ioo_infinite zero_lt_one).exists_notMem_finite hBadTFin
      have hv₂_pin : (v₂ tStar) pinAx = 0 := by
        fin_cases pinAx <;> rfl
      have hv₂_norm : ∀ k : Fin 3, |(v₂ tStar) k| ≤ 1 := by
        intro k
        have ht_abs : |tStar| ≤ 1 := abs_le.mpr ⟨by linarith [ht_mem.1], le_of_lt ht_mem.2⟩
        fin_cases pinAx <;> fin_cases k <;> simp [v₂, BraidClosure.mkR3, ht_abs]
      have hv₂_nz : ∀ p ∈ planes, active p → inner ℝ p.1 (v₂ tStar) ≠ 0 := by
        intro p hp hact h0
        exact ht_notMem (Set.mem_biUnion hp ⟨hact, h0⟩)
      obtain ⟨s, hs_dist, hs_avoid⟩ :=
        hRayChoose x₀ (v₂ tStar) ρ planes active hρ hv₂_norm hv₂_nz
      refine ⟨x₀ + s • v₂ tStar, ?_, hs_dist, hs_avoid⟩
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv₂_pin]
    · 
      intro x₀ ρ planes hρ
      let v₃ : ℝ → R3 := fun t => BraidClosure.mkR3 1 t (t ^ 2)
      let BadT : R3 × ℝ → Set ℝ := fun p => {t : ℝ | p.1 ≠ 0 ∧ inner ℝ p.1 (v₃ t) = 0}
      have hBadTFin : (⋃ p ∈ planes, BadT p).Finite := by
        refine hListUnionFin planes BadT ?_
        intro p _
        by_cases hp0 : p.1 = 0
        · refine Set.finite_empty.subset ?_
          rintro t ⟨hne, _⟩
          exact hne hp0
        · refine (hQuadFin (p.1 0) (p.1 1) (p.1 2) ((hNzCoord p.1).mp hp0)).subset ?_
          rintro t ⟨_, ht⟩
          change p.1 0 + p.1 1 * t + p.1 2 * t ^ 2 = 0
          rw [hInnerEq] at ht
          change p.1 0 * 1 + p.1 1 * t + p.1 2 * t ^ 2 = 0 at ht
          linarith
      obtain ⟨tStar, ht_mem, ht_notMem⟩ :=
        (Set.Ioo_infinite zero_lt_one).exists_notMem_finite hBadTFin
      have hv₃_norm : ∀ k : Fin 3, |(v₃ tStar) k| ≤ 1 := by
        intro k
        have ht0 : 0 < tStar := ht_mem.1
        have ht1 : tStar < 1 := ht_mem.2
        have ht_abs : |tStar| ≤ 1 := abs_le.mpr ⟨by linarith, le_of_lt ht1⟩
        have ht2_abs : |tStar ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        fin_cases k
        · norm_num [v₃, BraidClosure.mkR3]
        · exact ht_abs
        · exact ht2_abs
      have hv₃_nz : ∀ p ∈ planes, p.1 ≠ 0 → inner ℝ p.1 (v₃ tStar) ≠ 0 := by
        intro p hp hnz h0
        exact ht_notMem (Set.mem_biUnion hp ⟨hnz, h0⟩)
      obtain ⟨s, hs_dist, hs_avoid⟩ :=
        hRayChoose x₀ (v₃ tStar) ρ planes (fun p => p.1 ≠ 0) hρ hv₃_norm hv₃_nz
      exact ⟨x₀ + s • v₃ tStar, hs_dist, hs_avoid⟩

  
  have hAlg : MCAlgebraicToolkit := by
    refine ⟨hPullChar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      intro h₁ h₂ hn₁ hn₂
      let n₁ := h₁.1
      let c₁ := h₁.2
      let n₂ := h₂.1
      let c₂ := h₂.2
      have hN₁_pos : 0 < inner ℝ n₁ n₁ := hInnerSelfPos n₁ hn₁
      have hN₁_ne : inner ℝ n₁ n₁ ≠ 0 := ne_of_gt hN₁_pos
      constructor
      · rintro ⟨hc, hs⟩
        have hBacCab : crossR3 n₁ (crossR3 n₁ n₂) =
            (inner ℝ n₁ n₂) • n₁ - (inner ℝ n₁ n₁) • n₂ := by
          ext i
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              hCross0, hCross1, hCross2, hInnerEq,
              PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
            ring
        have hZeroCross : crossR3 n₁ (0 : R3) = 0 := by
          ext i
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              hCross0, hCross1, hCross2, PiLp.zero_apply, mul_zero, sub_self]
        rw [hc, hZeroCross] at hBacCab
        have hPropVec : (inner ℝ n₁ n₁) • n₂ = (inner ℝ n₁ n₂) • n₁ :=
          (sub_eq_zero.mp hBacCab.symm).symm
        let lam : ℝ := inner ℝ n₁ n₂ / inner ℝ n₁ n₁
        have hn₂_eq : n₂ = lam • n₁ := by
          calc n₂ = (inner ℝ n₁ n₁)⁻¹ • ((inner ℝ n₁ n₁) • n₂) :=
              (inv_smul_smul₀ hN₁_ne n₂).symm
            _ = (inner ℝ n₁ n₁)⁻¹ • ((inner ℝ n₁ n₂) • n₁) := by rw [hPropVec]
            _ = lam • n₁ := by
              dsimp only [lam]
              rw [smul_smul, div_eq_mul_inv, mul_comm]
        have hlam_ne : lam ≠ 0 := by
          intro hlam0
          apply hn₂
          change n₂ = 0
          rw [hn₂_eq, hlam0, zero_smul]
        have hc₂_eq : c₂ = lam * c₁ := by
          have hs' : (c₁ * lam - c₂) • n₁ = 0 := by
            calc (c₁ * lam - c₂) • n₁ = (c₁ * lam) • n₁ - c₂ • n₁ := sub_smul _ _ _
              _ = c₁ • (lam • n₁) - c₂ • n₁ := by rw [← smul_smul]
              _ = c₁ • n₂ - c₂ • n₁ := by rw [← hn₂_eq]
              _ = 0 := sub_eq_zero.mpr hs
          have hsub0 : c₁ * lam - c₂ = 0 := (smul_eq_zero.mp hs').resolve_right hn₁
          linarith
        ext x
        simp only [Set.mem_ofPred_eq]
        change inner ℝ n₁ x = c₁ ↔ inner ℝ n₂ x = c₂
        have hInLam : inner ℝ n₂ x = lam * inner ℝ n₁ x := by
          rw [hn₂_eq, hInnerEq, hInnerEq]
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hInLam, hc₂_eq]
        exact (mul_right_inj' hlam_ne).symm
      · intro hSetEq
        have hIff : ∀ x : R3, inner ℝ n₁ x = c₁ ↔ inner ℝ n₂ x = c₂ :=
          fun x => by simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hSetEq x
        let x₀ : R3 := (c₁ / inner ℝ n₁ n₁) • n₁
        have hx₀_n₁ : inner ℝ n₁ x₀ = c₁ := by
          dsimp only [x₀]
          rw [inner_smul_right]
          exact div_mul_cancel₀ c₁ hN₁_ne
        have hx₀_n₂ : inner ℝ n₂ x₀ = c₂ := (hIff x₀).mp hx₀_n₁
        let v : R3 := (inner ℝ n₁ n₁) • n₂ - (inner ℝ n₁ n₂) • n₁
        have hv_n₁ : inner ℝ n₁ v = 0 := by
          dsimp only [v]
          rw [inner_sub_right, inner_smul_right, inner_smul_right]
          ring
        have hx₀v_n₁ : inner ℝ n₁ (x₀ + v) = c₁ := by
          rw [inner_add_right, hx₀_n₁, hv_n₁, add_zero]
        have hx₀v_n₂ : inner ℝ n₂ (x₀ + v) = c₂ := (hIff (x₀ + v)).mp hx₀v_n₁
        have hv_n₂ : inner ℝ n₂ v = 0 := by
          rw [inner_add_right, hx₀_n₂] at hx₀v_n₂
          linarith
        have hv_self : inner ℝ v v = 0 := by
          have hexp : inner ℝ v v =
              inner ℝ n₁ n₁ * inner ℝ n₂ v - inner ℝ n₁ n₂ * inner ℝ n₁ v := by
            dsimp only [v]
            simp only [hInnerEq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hexp, hv_n₂, hv_n₁]
          ring
        have hv_zero : v = 0 := by
          by_contra hv_ne
          exact (ne_of_gt (hInnerSelfPos v hv_ne)) hv_self
        have hPropVec : (inner ℝ n₁ n₁) • n₂ = (inner ℝ n₁ n₂) • n₁ :=
          sub_eq_zero.mp hv_zero
        let lam : ℝ := inner ℝ n₁ n₂ / inner ℝ n₁ n₁
        have hn₂_eq : n₂ = lam • n₁ := by
          calc n₂ = (inner ℝ n₁ n₁)⁻¹ • ((inner ℝ n₁ n₁) • n₂) :=
              (inv_smul_smul₀ hN₁_ne n₂).symm
            _ = (inner ℝ n₁ n₁)⁻¹ • ((inner ℝ n₁ n₂) • n₁) := by rw [hPropVec]
            _ = lam • n₁ := by
              dsimp only [lam]
              rw [smul_smul, div_eq_mul_inv, mul_comm]
        have hc₂_eq : c₂ = lam * c₁ := by
          have hInLam : inner ℝ n₂ x₀ = lam * inner ℝ n₁ x₀ := by
            rw [hn₂_eq, hInnerEq, hInnerEq]
            simp only [PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hx₀_n₂, hx₀_n₁] at hInLam
          exact hInLam
        refine ⟨?_, ?_⟩
        · change crossR3 n₁ n₂ = 0
          rw [hn₂_eq]
          ext i
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              hCross0, hCross1, hCross2, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul] <;>
            ring
        · change c₁ • n₂ = c₂ • n₁
          rw [hn₂_eq, hc₂_eq, smul_smul, mul_comm]
    · 
      intro p₀ d h t hnd hEq
      rw [inner_add_right, inner_smul_right] at hEq
      have ht_mul : t * inner ℝ h.1 d = h.2 - inner ℝ h.1 p₀ := by linarith
      have ht_eq : t = (h.2 - inner ℝ h.1 p₀) / inner ℝ h.1 d :=
        (eq_div_iff hnd).mpr ht_mul
      rw [ht_eq]
      rfl
    · 
      intro h₁ h₂ hd_ne
      let n₁ := h₁.1
      let n₂ := h₂.1
      let d := crossR3 n₁ n₂
      let D := inner ℝ d d
      have hD_pos : 0 < D := hInnerSelfPos d hd_ne
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hId1 : inner ℝ n₁ (crossR3 n₂ d) = D := by
        dsimp only [d, D]
        simp only [hInnerEq, hCross0, hCross1, hCross2]
        ring
      have hId2 : inner ℝ n₁ (crossR3 d n₁) = 0 := by
        dsimp only [d]
        simp only [hInnerEq, hCross0, hCross1, hCross2]
        ring
      have hId3 : inner ℝ n₂ (crossR3 n₂ d) = 0 := by
        dsimp only [d]
        simp only [hInnerEq, hCross0, hCross1, hCross2]
        ring
      have hId4 : inner ℝ n₂ (crossR3 d n₁) = D := by
        dsimp only [d, D]
        simp only [hInnerEq, hCross0, hCross1, hCross2]
        ring
      have hId5 : inner ℝ n₁ d = 0 := by
        dsimp only [d]
        simp only [hInnerEq, hCross0, hCross1, hCross2]
        ring
      have hId6 : inner ℝ n₂ d = 0 := by
        dsimp only [d]
        simp only [hInnerEq, hCross0, hCross1, hCross2]
        ring
      have hp₀_1 : inner ℝ n₁ (mcPlaneInterPt h₁ h₂) = h₁.2 := by
        change inner ℝ n₁ ((h₁.2 / D) • crossR3 n₂ d + (h₂.2 / D) • crossR3 d n₁) = h₁.2
        rw [inner_add_right, inner_smul_right, inner_smul_right, hId1, hId2, mul_zero, add_zero]
        exact div_mul_cancel₀ h₁.2 hD_ne
      have hp₀_2 : inner ℝ n₂ (mcPlaneInterPt h₁ h₂) = h₂.2 := by
        change inner ℝ n₂ ((h₁.2 / D) • crossR3 n₂ d + (h₂.2 / D) • crossR3 d n₁) = h₂.2
        rw [inner_add_right, inner_smul_right, inner_smul_right, hId3, hId4, mul_zero, zero_add]
        exact div_mul_cancel₀ h₂.2 hD_ne
      refine ⟨hp₀_1, hp₀_2, ?_⟩
      intro x
      constructor
      · rintro ⟨hx₁, hx₂⟩
        let w : R3 := x - mcPlaneInterPt h₁ h₂
        have hw₁ : inner ℝ n₁ w = 0 := by
          dsimp only [w]
          rw [inner_sub_right, hx₁, hp₀_1, sub_self]
        have hw₂ : inner ℝ n₂ w = 0 := by
          dsimp only [w]
          rw [inner_sub_right, hx₂, hp₀_2, sub_self]
        have hDual : D • w =
            (inner ℝ n₁ w) • crossR3 n₂ d + (inner ℝ n₂ w) • crossR3 d n₁ +
              (inner ℝ d w) • d := by
          ext i
          dsimp only [d, D]
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              hInnerEq, hCross0, hCross1, hCross2,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
            ring
        rw [hw₁, hw₂, zero_smul, zero_smul, add_zero, zero_add] at hDual
        let t : ℝ := inner ℝ d w / D
        have hw_eq : w = t • d := by
          calc w = D⁻¹ • (D • w) := (inv_smul_smul₀ hD_ne w).symm
            _ = D⁻¹ • ((inner ℝ d w) • d) := by rw [hDual]
            _ = t • d := by
              dsimp only [t]
              rw [smul_smul, div_eq_mul_inv, mul_comm]
        refine ⟨t, ?_⟩
        rw [← hw_eq]
        dsimp only [w]
        abel
      · rintro ⟨t, rfl⟩
        refine ⟨?_, ?_⟩
        · change inner ℝ n₁ (mcPlaneInterPt h₁ h₂ + t • d) = h₁.2
          rw [inner_add_right, inner_smul_right, hp₀_1, hId5, mul_zero, add_zero]
        · change inner ℝ n₂ (mcPlaneInterPt h₁ h₂ + t • d) = h₂.2
          rw [inner_add_right, inner_smul_right, hp₀_2, hId6, mul_zero, add_zero]
    · 
      rintro p₁ d₁ p₂ d₂ x hnc_ne ⟨s, rfl⟩ ⟨t, ht⟩
      let nc := crossR3 d₁ d₂
      let D := inner ℝ nc nc
      have hD_ne : D ≠ 0 := ne_of_gt (hInnerSelfPos nc hnc_ne)
      have hdiff : p₂ - p₁ = s • d₁ - t • d₂ := by
        ext i
        have hi := congrArg (fun v : R3 => v i) ht
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      have hcross : crossR3 (p₂ - p₁) d₂ = s • nc := by
        rw [hdiff]
        ext i
        dsimp only [nc]
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            hCross0, hCross1, hCross2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
          ring
      have hIn : inner ℝ (crossR3 (p₂ - p₁) d₂) nc = s * D := by
        rw [hcross, hInnerEq]
        dsimp only [D]
        rw [hInnerEq]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      have hs_eq : s = inner ℝ (crossR3 (p₂ - p₁) d₂) nc / D :=
        (eq_div_iff hD_ne).mpr hIn.symm
      dsimp only [mcLineLineHit]
      rw [← hs_eq]
    · 
      intro Q d X hd_ne hAvoid hc0
      have hCyc : ∀ w : R3, inner ℝ (crossR3 d w) X = inner ℝ (crossR3 d w) Q := by
        intro w
        have hsub : inner ℝ (crossR3 d w) (X - Q) = inner ℝ w (crossR3 (X - Q) d) := by
          simp only [hInnerEq, hCross0, hCross1, hCross2, PiLp.sub_apply]
          ring
        rw [hc0, inner_zero_right, inner_sub_right] at hsub
        linarith
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      let e₁ : R3 := BraidClosure.mkR3 0 1 0
      by_cases hc_e0 : crossR3 d e₀ = 0
      · by_cases hc_e1 : crossR3 d e₁ = 0
        · have hd1 : d 1 = 0 := by
            have h := congrArg (fun v : R3 => v 2) hc_e0
            rw [hCross2] at h
            change d 0 * 0 - d 1 * 1 = 0 at h
            linarith
          have hd2 : d 2 = 0 := by
            have h := congrArg (fun v : R3 => v 1) hc_e0
            rw [hCross1] at h
            change d 2 * 1 - d 0 * 0 = 0 at h
            linarith
          have hd0 : d 0 = 0 := by
            have h := congrArg (fun v : R3 => v 2) hc_e1
            rw [hCross2] at h
            change d 0 * 1 - d 1 * 0 = 0 at h
            linarith
          rcases (hNzCoord d).mp hd_ne with h0 | h1 | h2
          · exact h0 hd0
          · exact h1 hd1
          · exact h2 hd2
        · have hMem : (crossR3 d e₁, inner ℝ (crossR3 d e₁) Q) ∈ mcAvoidDirPlanes3 Q d := by
            simp [mcAvoidDirPlanes3, e₁]
          exact hAvoid _ hMem hc_e1 (hCyc e₁)
      · have hMem : (crossR3 d e₀, inner ℝ (crossR3 d e₀) Q) ∈ mcAvoidDirPlanes3 Q d := by
          simp [mcAvoidDirPlanes3, e₀]
        exact hAvoid _ hMem hc_e0 (hCyc e₀)
    · 
      intro Q pL dL X _ hnQL_ne hAvoid s t hEq
      let nQL := crossR3 dL (Q - pL)
      have hMem : (nQL, inner ℝ nQL Q) ∈ mcAvoidLineFromPtPlanes3 Q pL dL :=
        List.mem_cons_self
      have hXQ_ne : inner ℝ nQL X ≠ inner ℝ nQL Q := hAvoid _ hMem hnQL_ne
      have hOrth1 : inner ℝ nQL dL = 0 := by
        dsimp only [nQL]
        simp only [hInnerEq, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hOrth2 : inner ℝ nQL (Q - pL) = 0 := by
        dsimp only [nQL]
        simp only [hInnerEq, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hInEq := congrArg (inner ℝ nQL) hEq
      rw [inner_add_right, inner_smul_right, inner_sub_right,
          inner_add_right, inner_smul_right, hOrth1, mul_zero, add_zero] at hInEq
      rw [inner_sub_right] at hOrth2
      have hs_mul : s * (inner ℝ nQL X - inner ℝ nQL Q) = 0 := by linarith
      have hs0 : s = 0 :=
        (mul_eq_zero.mp hs_mul).resolve_right (sub_ne_zero.mpr hXQ_ne)
      rw [hs0, zero_smul, add_zero] at hEq
      have hQpL : Q - pL = t • dL := by
        rw [hEq, add_sub_cancel_left]
      have hnQL_zero : nQL = 0 := by
        dsimp only [nQL]
        rw [hQpL]
        ext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            hCross0, hCross1, hCross2, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul] <;>
          ring
      exact hnQL_ne hnQL_zero
    · 
      intro M M_inv hLeft hRight
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      let e₁ : R3 := BraidClosure.mkR3 0 1 0
      let e₂ : R3 := BraidClosure.mkR3 0 0 1
      have hBasis : ∀ v : R3, v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
        intro v
        ext i
        fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
      have hDetLin : ∀ (T : R3 →ₗ[ℝ] R3) (u v w : R3),
          det3Vec (T u) (T v) (T w) = det3Vec (T e₀) (T e₁) (T e₂) * det3Vec u v w := by
        intro T u v w
        have hTu : T u = u 0 • T e₀ + u 1 • T e₁ + u 2 • T e₂ := by
          conv_lhs => rw [hBasis u]
          simp only [map_add, map_smul]
        have hTv : T v = v 0 • T e₀ + v 1 • T e₁ + v 2 • T e₂ := by
          conv_lhs => rw [hBasis v]
          simp only [map_add, map_smul]
        have hTw : T w = w 0 • T e₀ + w 1 • T e₁ + w 2 • T e₂ := by
          conv_lhs => rw [hBasis w]
          simp only [map_add, map_smul]
        rw [hTu, hTv, hTw]
        unfold det3Vec
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hDetCross : ∀ u v w : R3, det3Vec u v w = inner ℝ (crossR3 u v) w := by
        intro u v w
        rw [hInnerEq, hCross0, hCross1, hCross2]
        unfold det3Vec
        ring
      have hDetSwap : ∀ u v w : R3, det3Vec u v w = - det3Vec v u w := by
        intro u v w
        unfold det3Vec
        ring
      have hDetSmul12 : ∀ (c₁ c₂ : ℝ) (u v w : R3),
          det3Vec (c₁ • u) (c₂ • v) w = c₁ * c₂ * det3Vec u v w := by
        intro c₁ c₂ u v w
        unfold det3Vec
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      have hDetAdj : ∀ T : R3 →ₗ[ℝ] R3,
          det3Vec (LinearMap.adjoint T e₀) (LinearMap.adjoint T e₁) (LinearMap.adjoint T e₂) =
            det3Vec (T e₀) (T e₁) (T e₂) := by
        intro T
        have h00 : (LinearMap.adjoint T e₀) 0 = (T e₀) 0 := by
          calc (LinearMap.adjoint T e₀) 0
              = inner ℝ e₀ (LinearMap.adjoint T e₀) := by simp [hInnerEq, e₀, BraidClosure.mkR3]
            _ = inner ℝ (T e₀) e₀ := LinearMap.adjoint_inner_right T e₀ e₀
            _ = (T e₀) 0 := by simp [hInnerEq, e₀, BraidClosure.mkR3]
        have h01 : (LinearMap.adjoint T e₀) 1 = (T e₁) 0 := by
          calc (LinearMap.adjoint T e₀) 1
              = inner ℝ e₁ (LinearMap.adjoint T e₀) := by simp [hInnerEq, e₁, BraidClosure.mkR3]
            _ = inner ℝ (T e₁) e₀ := LinearMap.adjoint_inner_right T e₁ e₀
            _ = (T e₁) 0 := by simp [hInnerEq, e₀, BraidClosure.mkR3]
        have h02 : (LinearMap.adjoint T e₀) 2 = (T e₂) 0 := by
          calc (LinearMap.adjoint T e₀) 2
              = inner ℝ e₂ (LinearMap.adjoint T e₀) := by simp [hInnerEq, e₂, BraidClosure.mkR3]
            _ = inner ℝ (T e₂) e₀ := LinearMap.adjoint_inner_right T e₂ e₀
            _ = (T e₂) 0 := by simp [hInnerEq, e₀, BraidClosure.mkR3]
        have h10 : (LinearMap.adjoint T e₁) 0 = (T e₀) 1 := by
          calc (LinearMap.adjoint T e₁) 0
              = inner ℝ e₀ (LinearMap.adjoint T e₁) := by simp [hInnerEq, e₀, BraidClosure.mkR3]
            _ = inner ℝ (T e₀) e₁ := LinearMap.adjoint_inner_right T e₀ e₁
            _ = (T e₀) 1 := by simp [hInnerEq, e₁, BraidClosure.mkR3]
        have h11 : (LinearMap.adjoint T e₁) 1 = (T e₁) 1 := by
          calc (LinearMap.adjoint T e₁) 1
              = inner ℝ e₁ (LinearMap.adjoint T e₁) := by simp [hInnerEq, e₁, BraidClosure.mkR3]
            _ = inner ℝ (T e₁) e₁ := LinearMap.adjoint_inner_right T e₁ e₁
            _ = (T e₁) 1 := by simp [hInnerEq, e₁, BraidClosure.mkR3]
        have h12 : (LinearMap.adjoint T e₁) 2 = (T e₂) 1 := by
          calc (LinearMap.adjoint T e₁) 2
              = inner ℝ e₂ (LinearMap.adjoint T e₁) := by simp [hInnerEq, e₂, BraidClosure.mkR3]
            _ = inner ℝ (T e₂) e₁ := LinearMap.adjoint_inner_right T e₂ e₁
            _ = (T e₂) 1 := by simp [hInnerEq, e₁, BraidClosure.mkR3]
        have h20 : (LinearMap.adjoint T e₂) 0 = (T e₀) 2 := by
          calc (LinearMap.adjoint T e₂) 0
              = inner ℝ e₀ (LinearMap.adjoint T e₂) := by simp [hInnerEq, e₀, BraidClosure.mkR3]
            _ = inner ℝ (T e₀) e₂ := LinearMap.adjoint_inner_right T e₀ e₂
            _ = (T e₀) 2 := by simp [hInnerEq, e₂, BraidClosure.mkR3]
        have h21 : (LinearMap.adjoint T e₂) 1 = (T e₁) 2 := by
          calc (LinearMap.adjoint T e₂) 1
              = inner ℝ e₁ (LinearMap.adjoint T e₂) := by simp [hInnerEq, e₁, BraidClosure.mkR3]
            _ = inner ℝ (T e₁) e₂ := LinearMap.adjoint_inner_right T e₁ e₂
            _ = (T e₁) 2 := by simp [hInnerEq, e₂, BraidClosure.mkR3]
        have h22 : (LinearMap.adjoint T e₂) 2 = (T e₂) 2 := by
          calc (LinearMap.adjoint T e₂) 2
              = inner ℝ e₂ (LinearMap.adjoint T e₂) := by simp [hInnerEq, e₂, BraidClosure.mkR3]
            _ = inner ℝ (T e₂) e₂ := LinearMap.adjoint_inner_right T e₂ e₂
            _ = (T e₂) 2 := by simp [hInnerEq, e₂, BraidClosure.mkR3]
        unfold det3Vec
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        ring
      have hVecCof : ∀ (T T_inv : R3 →ₗ[ℝ] R3),
          (∀ w : R3, T (T_inv w) = w) →
          ∀ p q : R3,
            crossR3 (T p) (T q) =
              det3Vec (T e₀) (T e₁) (T e₂) • LinearMap.adjoint T_inv (crossR3 p q) := by
        intro T T_inv hTR p q
        apply ext_inner_right ℝ
        intro w
        calc inner ℝ (crossR3 (T p) (T q)) w
            = det3Vec (T p) (T q) w := (hDetCross (T p) (T q) w).symm
          _ = det3Vec (T p) (T q) (T (T_inv w)) := by rw [hTR w]
          _ = det3Vec (T e₀) (T e₁) (T e₂) * det3Vec p q (T_inv w) := hDetLin T p q (T_inv w)
          _ = det3Vec (T e₀) (T e₁) (T e₂) * inner ℝ (crossR3 p q) (T_inv w) := by
              rw [hDetCross p q (T_inv w)]
          _ = det3Vec (T e₀) (T e₁) (T e₂) * inner ℝ (LinearMap.adjoint T_inv (crossR3 p q)) w := by
              rw [LinearMap.adjoint_inner_left T_inv w (crossR3 p q)]
          _ = inner ℝ (det3Vec (T e₀) (T e₁) (T e₂) • LinearMap.adjoint T_inv (crossR3 p q)) w := by
              rw [hInnerEq, hInnerEq]
              simp only [PiLp.smul_apply, smul_eq_mul]
              ring
      have hAffSub : ∀ (N : R3 →ᵃ[ℝ] R3) (P Q : R3), N P - N Q = N.linear (P - Q) :=
        fun N P Q => by simpa only [vsub_eq_sub] using (AffineMap.linear_apply_vsub N P Q).symm
      let L := M.linear
      let L_inv := M_inv.linear
      have hLinLeft : ∀ v : R3, L_inv (L v) = v := by
        intro v
        have h1 : L v = M v - M 0 := by
          dsimp only [L]
          rw [hAffSub M v 0, sub_zero]
        calc L_inv (L v) = L_inv (M v - M 0) := by rw [h1]
          _ = M_inv (M v) - M_inv (M 0) := (hAffSub M_inv (M v) (M 0)).symm
          _ = v - 0 := by rw [hLeft v, hLeft 0]
          _ = v := sub_zero v
      have hLinRight : ∀ w : R3, L (L_inv w) = w := by
        intro w
        have h1 : L_inv w = M_inv w - M_inv 0 := by
          dsimp only [L_inv]
          rw [hAffSub M_inv w 0, sub_zero]
        calc L (L_inv w) = L (M_inv w - M_inv 0) := by rw [h1]
          _ = M (M_inv w) - M (M_inv 0) := (hAffSub M (M_inv w) (M_inv 0)).symm
          _ = w - 0 := by rw [hRight w, hRight 0]
          _ = w := sub_zero w
      have hAdjCancel : ∀ d : R3,
          LinearMap.adjoint L (LinearMap.adjoint L_inv d) = d := by
        intro d
        apply ext_inner_right ℝ
        intro v
        rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, hLinLeft v]
      let c_det : ℝ := det3Vec (L e₀) (L e₁) (L e₂)
      let c_inv : ℝ := det3Vec (L_inv e₀) (L_inv e₁) (L_inv e₂)
      have hDetStd : det3Vec e₀ e₁ e₂ = 1 := by
        norm_num [det3Vec, e₀, e₁, e₂, BraidClosure.mkR3]
      have hProdOne : c_det * c_inv = 1 := by
        have h1 : det3Vec (L_inv (L e₀)) (L_inv (L e₁)) (L_inv (L e₂)) = c_inv * c_det :=
          hDetLin L_inv (L e₀) (L e₁) (L e₂)
        rw [hLinLeft e₀, hLinLeft e₁, hLinLeft e₂, hDetStd] at h1
        linarith
      have hc_ne : c_det ≠ 0 := by
        intro hc0
        rw [hc0, zero_mul] at hProdOne
        norm_num at hProdOne
      refine ⟨c_det, hc_ne, ?_, ?_⟩
      · intro A B C y
        have hy : y - M A = L (M_inv y - A) := by
          calc y - M A = M (M_inv y) - M A := by rw [hRight y]
            _ = L (M_inv y - A) := hAffSub M (M_inv y) A
        rw [hAffSub M B A, hAffSub M C A, hy,
            ← hDetCross, ← hDetCross, hDetLin L (B - A) (C - A) (M_inv y - A)]
      · intro A₁ B₁ C₁ A₂ B₂ C₂ n_h
        let n₁ := crossR3 (B₁ - A₁) (C₁ - A₁)
        let n₂ := crossR3 (B₂ - A₂) (C₂ - A₂)
        let n₂' := crossR3 (M B₂ - M A₂) (M C₂ - M A₂)
        let n₁'' := crossR3 (M_inv B₁ - M_inv A₁) (M_inv C₁ - M_inv A₁)
        have hn₂'_adj : LinearMap.adjoint L n₂' = c_det • n₂ := by
          have hn₂'_eq : n₂' = c_det • LinearMap.adjoint L_inv n₂ := by
            dsimp only [n₂', n₂, c_det]
            rw [hAffSub M B₂ A₂, hAffSub M C₂ A₂]
            exact hVecCof L L_inv hLinRight (B₂ - A₂) (C₂ - A₂)
          rw [hn₂'_eq, map_smul, hAdjCancel n₂]
        have hn₁''_scale : LinearMap.adjoint L n₁ = c_det • n₁'' := by
          have hn₁''_eq : n₁'' = c_inv • LinearMap.adjoint L n₁ := by
            dsimp only [n₁'', n₁, c_inv]
            rw [hAffSub M_inv B₁ A₁, hAffSub M_inv C₁ A₁]
            exact hVecCof L_inv L hLinLeft (B₁ - A₁) (C₁ - A₁)
          rw [hn₁''_eq, smul_smul, hProdOne, one_smul]
        have hScaled : c_det * det3Vec n₁ n₂' n_h =
            c_det * (- c_det * det3Vec n₂ n₁'' (LinearMap.adjoint L n_h)) := by
          calc c_det * det3Vec n₁ n₂' n_h
              = det3Vec (LinearMap.adjoint L e₀) (LinearMap.adjoint L e₁)
                  (LinearMap.adjoint L e₂) * det3Vec n₁ n₂' n_h := by
                rw [hDetAdj L]
            _ = det3Vec (LinearMap.adjoint L n₁) (LinearMap.adjoint L n₂')
                  (LinearMap.adjoint L n_h) :=
                (hDetLin (LinearMap.adjoint L) n₁ n₂' n_h).symm
            _ = det3Vec (c_det • n₁'') (c_det • n₂) (LinearMap.adjoint L n_h) := by
                rw [hn₁''_scale, hn₂'_adj]
            _ = c_det * c_det * det3Vec n₁'' n₂ (LinearMap.adjoint L n_h) :=
                hDetSmul12 c_det c_det n₁'' n₂ (LinearMap.adjoint L n_h)
            _ = c_det * (- c_det * det3Vec n₂ n₁'' (LinearMap.adjoint L n_h)) := by
                rw [hDetSwap n₁'' n₂ (LinearMap.adjoint L n_h)]
                ring
        exact mul_left_cancel₀ hc_ne hScaled

  
  refine ⟨hEngine, hAlg, ?_⟩
  intro cleanPieces richPlanes hBij hNz
  have hLinBij : ∀ (M : R3 →ᵃ[ℝ] R3), Function.Bijective M → Function.Bijective M.linear := by
    intro M hM
    have hLinEq : ∀ x : R3, M.linear x = M x - M 0 := fun x => by
      simpa only [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub M x 0
    refine ⟨?_, ?_⟩
    · intro u v huv
      rw [hLinEq u, hLinEq v] at huv
      exact hM.1 (sub_left_inj.mp huv)
    · intro w
      obtain ⟨x, hx⟩ := hM.2 (w + M 0)
      exact ⟨x, by rw [hLinEq x, hx, add_sub_cancel_right]⟩
  let invAffMap : (M : R3 →ᵃ[ℝ] R3) → Function.Bijective M → (R3 →ᵃ[ℝ] R3) :=
    fun M hM =>
      let e := LinearEquiv.ofBijective M.linear (hLinBij M hM)
      e.symm.toLinearMap.toAffineMap - AffineMap.const ℝ R3 (e.symm (M 0))
  have hInvAffProps : ∀ (M : R3 →ᵃ[ℝ] R3) (hM : Function.Bijective M),
      (∀ x : R3, invAffMap M hM (M x) = x) ∧
      (∀ y : R3, M (invAffMap M hM y) = y) ∧
      Function.Bijective (invAffMap M hM) := by
    intro M hM
    let e := LinearEquiv.ofBijective M.linear (hLinBij M hM)
    have hLinEq : ∀ x : R3, M.linear x = M x - M 0 := fun x => by
      simpa only [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub M x 0
    have hL : ∀ x : R3, invAffMap M hM (M x) = x := by
      intro x
      change e.symm (M x) - e.symm (M 0) = x
      rw [← map_sub, ← hLinEq x]
      exact e.symm_apply_apply x
    have hR : ∀ y : R3, M (invAffMap M hM y) = y := by
      intro y
      have hMy : ∀ z : R3, M z = M.linear z + M 0 := fun z => by
        rw [hLinEq z, sub_add_cancel]
      rw [hMy (invAffMap M hM y)]
      change e (e.symm y - e.symm (M 0)) + M 0 = y
      rw [← map_sub, e.apply_symm_apply, sub_add_cancel]
    exact ⟨hL, hR, Function.LeftInverse.injective hR, Function.RightInverse.surjective hL⟩
  have hPullNz : ∀ (M : R3 →ᵃ[ℝ] R3), Function.Bijective M →
      ∀ h : R3 × ℝ, h.1 ≠ 0 → (pullbackPlane3 M h).1 ≠ 0 := by
    intro M hM h hh h0
    obtain ⟨v, hv⟩ := (hLinBij M hM).2 h.1
    have hIn : inner ℝ (pullbackPlane3 M h).1 v = inner ℝ h.1 h.1 := by
      rw [(hPullChar M h 0 v).1, hv]
    rw [h0, inner_zero_left] at hIn
    exact (ne_of_gt (hInnerSelfPos h.1 hh)) hIn.symm
  have hCubeNz : ∀ h ∈ pullbackCubePlanes 1, h.1 ≠ 0 := by
    intro h hh
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h0
    · have hc := congrArg (fun v : R3 => v 0) h0; norm_num [BraidClosure.mkR3] at hc
    · have hc := congrArg (fun v : R3 => v 0) h0; norm_num [BraidClosure.mkR3] at hc
    · have hc := congrArg (fun v : R3 => v 1) h0; norm_num [BraidClosure.mkR3] at hc
    · have hc := congrArg (fun v : R3 => v 1) h0; norm_num [BraidClosure.mkR3] at hc
    · have hc := congrArg (fun v : R3 => v 2) h0; norm_num [BraidClosure.mkR3] at hc
    · have hc := congrArg (fun v : R3 => v 2) h0; norm_num [BraidClosure.mkR3] at hc
  let allMaps : List (R3 →ᵃ[ℝ] R3) :=
    AffineMap.id ℝ R3 ::
      cleanPieces.attach.flatMap (fun ⟨P, hP⟩ => [P.2, invAffMap P.2 (hBij P hP)])
  let seedPlanes : List (R3 × ℝ) := richPlanes ++ pullbackCubePlanes 1
  let extPlanes₁ : List (R3 × ℝ) :=
    seedPlanes ++ allMaps.flatMap (fun M => seedPlanes.map (pullbackPlane3 M))
  let extPlanes₂ : List (R3 × ℝ) :=
    extPlanes₁ ++ allMaps.flatMap (fun M => extPlanes₁.map (pullbackPlane3 M))
  have hAllMapsProps : ∀ M ∈ allMaps,
      Function.Bijective M ∧
      ∃ M_inv ∈ allMaps, (∀ x : R3, M_inv (M x) = x) ∧ (∀ y : R3, M (M_inv y) = y) := by
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hTail
    · refine ⟨Function.bijective_id, AffineMap.id ℝ R3, List.mem_cons_self, ?_, ?_⟩
      · intro x; rfl
      · intro y; rfl
    · obtain ⟨⟨P, hP⟩, _, hPair⟩ := List.mem_flatMap.mp hTail
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hPair
      have hProps := hInvAffProps P.2 (hBij P hP)
      rcases hPair with rfl | rfl
      · refine ⟨hBij P hP, invAffMap P.2 (hBij P hP), ?_, hProps.1, hProps.2.1⟩
        exact List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, by simp⟩)
      · refine ⟨hProps.2.2, P.2, ?_, hProps.2.1, hProps.1⟩
        exact List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, by simp⟩)
  have hSeedNz : ∀ h ∈ seedPlanes, h.1 ≠ 0 := by
    intro h hh
    rcases List.mem_append.mp hh with h1 | h2
    · exact hNz h h1
    · exact hCubeNz h h2
  have hExt₁Nz : ∀ h ∈ extPlanes₁, h.1 ≠ 0 := by
    intro h hh
    rcases List.mem_append.mp hh with hSeed | hPull
    · exact hSeedNz h hSeed
    · obtain ⟨M, hM, hMap⟩ := List.mem_flatMap.mp hPull
      obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hMap
      exact hPullNz M (hAllMapsProps M hM).1 h₀ (hSeedNz h₀ hh₀)
  have hExt₂Nz : ∀ h ∈ extPlanes₂, h.1 ≠ 0 := by
    intro h hh
    rcases List.mem_append.mp hh with hExt₁ | hPull
    · exact hExt₁Nz h hExt₁
    · obtain ⟨M, hM, hMap⟩ := List.mem_flatMap.mp hPull
      obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hMap
      exact hPullNz M (hAllMapsProps M hM).1 h₀ (hExt₁Nz h₀ hh₀)
  refine ⟨allMaps, extPlanes₁, extPlanes₂,
    List.mem_cons_self, ?_, hAllMapsProps, ?_, ?_, ?_, hExt₂Nz, ?_, ?_, ?_⟩
  · intro P hP
    exact List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, by simp⟩)
  · intro h hh
    exact List.mem_append_left _ (List.mem_append_left _ hh)
  · intro h hh
    exact List.mem_append_left _ (List.mem_append_right _ hh)
  · intro h hh
    exact List.mem_append_left _ hh
  · intro M hM h hh
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨M, hM, List.mem_map_of_mem (List.mem_append_left _ hh)⟩)
  · intro M hM h hh
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨M, hM, List.mem_map_of_mem (List.mem_append_right _ hh)⟩)
  · intro M hM h hh
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨M, hM, List.mem_map_of_mem hh⟩)


theorem crossed_grid_one_skeleton_perturbation : ∀ (m : ℕ) (ρ_gp : ℝ) (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (richPlanes : List (R3 × ℝ)) (allMaps : List (R3 →ᵃ[ℝ] R3))
      (extPlanes₁ extPlanes₂ : List (R3 × ℝ)),
      2 ≤ m →
      0 < ρ_gp →
      ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      IsMomentCurveAvoidEngine →
      MCAlgebraicToolkit →
      IsEnlargedMapPlaneSystem cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂ →
      ∃ gv : GridVert m → R3, IsGrid1SkeletonGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv :=
by
  have hGridLem : ∀ (m : ℕ) (ρ_gp : ℝ),
      2 ≤ m → 0 < ρ_gp → ρ_gp ≤ (1 / (m : ℝ)) / 16 → MCGridRankWallFacts m ρ_gp := by
    intro m ρ_gp hm hρ_pos hρ_le
    have hm_pos_nat : 0 < m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have h1m_pos : (0 : ℝ) < 1 / (m : ℝ) := div_pos zero_lt_one hm_pos
    have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
      ring
    let N : ℕ := (2 * m + 1) * (2 * m + 1)
    have hBaseLt : ∀ u : GridVert m, mcVertBaseIdx m u < N := by
      intro u
      have hx : u.1.val ≤ 2 * m := Nat.le_of_lt_succ u.1.isLt
      have hy : u.2.val < 2 * m + 1 := u.2.isLt
      dsimp only [mcVertBaseIdx, N]
      nlinarith
    have hBaseInj : Function.Injective (mcVertBaseIdx m) := by
      intro u v hEq
      dsimp only [mcVertBaseIdx] at hEq
      have hx : u.1.val = v.1.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (u.1.val + 1) * (2 * m + 1) ≤ v.1.val * (2 * m + 1) :=
            Nat.mul_le_mul_right (2 * m + 1) hlt
          nlinarith [u.2.isLt, v.2.isLt]
        · have hle : (v.1.val + 1) * (2 * m + 1) ≤ u.1.val * (2 * m + 1) :=
            Nat.mul_le_mul_right (2 * m + 1) hgt
          nlinarith [u.2.isLt, v.2.isLt]
      have hy : u.2.val = v.2.val := by rw [hx] at hEq; omega
      exact Prod.ext (Fin.ext hx) (Fin.ext hy)
    have hCornerBool : ∀ u : GridVert m, mcIsGridCornerBool m u = true ↔
        ((u.1.val = 0 ∨ u.1.val = 2 * m) ∧ (u.2.val = 0 ∨ u.2.val = 2 * m)) := by
      intro u
      simp only [mcIsGridCornerBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have hBdryBool : ∀ u : GridVert m, mcIsGridBdryBool m u = true ↔ isGridBdryVert m u := by
      intro u
      simp only [mcIsGridBdryBool, isGridBdryVert, Bool.or_eq_true, beq_iff_eq]
      tauto
    have hStageProps : ∀ u : GridVert m,
        (mcVertStage m u = 0 ∨ mcVertStage m u = 1 ∨ mcVertStage m u = 2) ∧
        (mcVertStage m u = 0 ↔ ((u.1.val = 0 ∨ u.1.val = 2 * m) ∧ (u.2.val = 0 ∨ u.2.val = 2 * m))) ∧
        (mcVertStage m u = 2 ↔ ¬ isGridBdryVert m u) ∧
        (mcVertStage m u < 2 ↔ isGridBdryVert m u) := by
      intro u
      have hc := hCornerBool u
      have hb := hBdryBool u
      dsimp only [mcVertStage]
      by_cases h1 : mcIsGridCornerBool m u = true
      · have hb_true : mcIsGridBdryBool m u = true := by
          rw [hb]; rcases (hc.mp h1) with ⟨h1x | h1x, _⟩
          · exact Or.inl h1x
          · exact Or.inr (Or.inl h1x)
        simp only [h1, ↓reduceIte, hc.mp h1, hb.mp hb_true]
        decide
      · have h1f : mcIsGridCornerBool m u = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : mcIsGridBdryBool m u = true
        · have hs_eq : (if mcIsGridCornerBool m u = true then 0
              else if mcIsGridBdryBool m u = true then 1 else 2) = 1 := by
            rw [h1f, h2]; rfl
          rw [hs_eq]
          have hnc : ¬ ((u.1.val = 0 ∨ u.1.val = 2 * m) ∧ (u.2.val = 0 ∨ u.2.val = 2 * m)) :=
            fun h => h1 (hc.mpr h)
          have hbd : isGridBdryVert m u := hb.mp h2
          refine ⟨Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
          · constructor <;> [omega; exact fun h => absurd h hnc]
          · constructor <;> [omega; exact fun h => absurd hbd h]
          · constructor <;> [exact fun _ => hbd; exact fun _ => by omega]
        · have h2f : mcIsGridBdryBool m u = false := Bool.eq_false_iff.mpr h2
          have hs_eq : (if mcIsGridCornerBool m u = true then 0
              else if mcIsGridBdryBool m u = true then 1 else 2) = 2 := by
            rw [h1f, h2f]; rfl
          rw [hs_eq]
          have hnc : ¬ ((u.1.val = 0 ∨ u.1.val = 2 * m) ∧ (u.2.val = 0 ∨ u.2.val = 2 * m)) :=
            fun h => h1 (hc.mpr h)
          have hnbd : ¬ isGridBdryVert m u := fun h => h2 (hb.mpr h)
          refine ⟨Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
          · constructor <;> [omega; exact fun h => absurd h hnc]
          · constructor <;> [exact fun _ => hnbd; exact fun _ => rfl]
          · constructor <;> [omega; exact fun h => absurd h hnbd]
    have hNoCornerAdj : ∀ u v : GridVert m,
        mcVertStage m u = 0 → mcVertStage m v = 0 → ¬ mcIsAdjGridVert m u v := by
      intro u v hu0 hv0 hadj
      have hcu := (hStageProps u).2.1.mp hu0
      have hcv := (hStageProps v).2.1.mp hv0
      rcases hadj with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases hcu.1 with hx1 | hx1 <;> rcases hcv.1 with hx2 | hx2 <;> omega
      · rcases hcu.2 with hy1 | hy1 <;> rcases hcv.2 with hy2 | hy2 <;> omega
    have hAdjSymm : ∀ u v : GridVert m, mcIsAdjGridVert m u v → mcIsAdjGridVert m v u := by
      rintro u v (⟨h2, h1⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h2.symm, h1.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
    have hAdjNe : ∀ u v : GridVert m, mcIsAdjGridVert m u v → u ≠ v := by
      rintro u v (⟨_, h1⟩ | ⟨_, h2⟩) hEq
      · have := congrArg (fun w : GridVert m => w.1.val) hEq; omega
      · have := congrArg (fun w : GridVert m => w.2.val) hEq; omega
    have hSqAdj : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        let sv := sqSideVerts m τ.1 τ.2
        mcIsAdjGridVert m sv.1 sv.2 ∧ mcIsAdjGridVert m sv.2 sv.1 ∧ sv.1 ≠ sv.2 := by
      rintro ⟨c, q⟩
      have hadj : mcIsAdjGridVert m (sqSideVerts m c q).1 (sqSideVerts m c q).2 := by
        fin_cases q <;> simp [sqSideVerts, mcIsAdjGridVert]
      exact ⟨hadj, hAdjSymm _ _ hadj, hAdjNe _ _ hadj⟩
    have hNomBdry : ∀ u : GridVert m,
        (u.1.val = 0 → (mkCubePt (gridVertNom2D m u) 0) 0 = -1) ∧
        (u.1.val = 2 * m → (mkCubePt (gridVertNom2D m u) 0) 0 = 1) ∧
        (u.2.val = 0 → (mkCubePt (gridVertNom2D m u) 0) 1 = -1) ∧
        (u.2.val = 2 * m → (mkCubePt (gridVertNom2D m u) 0) 1 = 1) := by
      intro u
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0
        change -1 + (u.1.val : ℝ) / (m : ℝ) = -1
        rw [h0]; simp
      · intro h2m
        change -1 + (u.1.val : ℝ) / (m : ℝ) = 1
        rw [h2m]; push_cast; field_simp [hm_ne]; ring
      · intro h0
        change -1 + (u.2.val : ℝ) / (m : ℝ) = -1
        rw [h0]; simp
      · intro h2m
        change -1 + (u.2.val : ℝ) / (m : ℝ) = 1
        rw [h2m]; push_cast; field_simp [hm_ne]; ring
    have hNomValid : ∀ u : GridVert m,
        IsValidGridVertPt m ρ_gp u (mkCubePt (gridVertNom2D m u) 0) := by
      intro u
      refine ⟨fun k => by rw [sub_self, abs_zero]; exact hρ_pos,
        (hNomBdry u).1, (hNomBdry u).2.1, (hNomBdry u).2.2.1, (hNomBdry u).2.2.2⟩
    have hIntCoordBound : ∀ (idx : ℕ), 0 < idx → idx < 2 * m →
        ∀ val : ℝ, |val - (-1 + (idx : ℝ) / (m : ℝ))| < ρ_gp → |val| < 1 := by
      intro idx hlo hhi val hdist
      have hidx1 : (1 : ℝ) ≤ (idx : ℝ) := by exact_mod_cast hlo
      have hidx2 : (idx : ℝ) ≤ 2 * (m : ℝ) - 1 := by
        have hle_nat : idx + 1 ≤ 2 * m := hhi
        have hle_real : ((idx + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hle_nat
        push_cast at hle_real
        linarith
      have hdiv_lo : 1 / (m : ℝ) ≤ (idx : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hidx1 (le_of_lt hm_pos)
      have hdiv_hi : (idx : ℝ) / (m : ℝ) ≤ 2 - 1 / (m : ℝ) := by
        have h1 : (idx : ℝ) / (m : ℝ) ≤ (2 * (m : ℝ) - 1) / (m : ℝ) :=
          div_le_div_of_nonneg_right hidx2 (le_of_lt hm_pos)
        have h2 : (2 * (m : ℝ) - 1) / (m : ℝ) = 2 - 1 / (m : ℝ) := by
          field_simp [hm_ne]
        linarith
      rcases abs_lt.mp hdist with ⟨hd_lo, hd_hi⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hValidPtBounds : ∀ (u : GridVert m) (p : R3), IsValidGridVertPt m ρ_gp u p →
        |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧
        (0 < u.1.val → u.1.val < 2 * m → |p 0| < 1) ∧
        (0 < u.2.val → u.2.val < 2 * m → |p 1| < 1) := by
      intro u p hp
      have hi0 : 0 < u.1.val → u.1.val < 2 * m → |p 0| < 1 :=
        fun h1 h2 => hIntCoordBound u.1.val h1 h2 (p 0) (hp.1 0)
      have hi1 : 0 < u.2.val → u.2.val < 2 * m → |p 1| < 1 :=
        fun h1 h2 => hIntCoordBound u.2.val h1 h2 (p 1) (hp.1 1)
      have hb0 : |p 0| ≤ 1 := by
        by_cases hx0 : u.1.val = 0
        · rw [hp.2.1 hx0]; norm_num
        · by_cases hx2m : u.1.val = 2 * m
          · rw [hp.2.2.1 hx2m]; norm_num
          · exact le_of_lt (hi0 (by omega) (by have := u.1.isLt; omega))
      have hb1 : |p 1| ≤ 1 := by
        by_cases hy0 : u.2.val = 0
        · rw [hp.2.2.2.1 hy0]; norm_num
        · by_cases hy2m : u.2.val = 2 * m
          · rw [hp.2.2.2.2 hy2m]; norm_num
          · exact le_of_lt (hi1 (by omega) (by have := u.2.isLt; omega))
      exact ⟨hb0, hb1, hi0, hi1⟩
    have hWallLeOne : ∀ (u : GridVert m) (p : R3), IsValidGridVertPt m ρ_gp u p →
        ∀ h_wall ∈ pullbackCubePlanes 1, h_wall.1 2 = 0 → inner ℝ h_wall.1 p ≤ 1 := by
      intro u p hp h_wall hmem hz0
      obtain ⟨hb0, hb1, _, _⟩ := hValidPtBounds u p hp
      rcases abs_le.mp hb0 with ⟨hp0_lo, hp0_hi⟩
      rcases abs_le.mp hb1 with ⟨hp1_lo, hp1_hi⟩
      simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hInner]; change 1 * p 0 + 0 * p 1 + 0 * p 2 ≤ 1; linarith
      · rw [hInner]; change (-1) * p 0 + 0 * p 1 + 0 * p 2 ≤ 1; linarith
      · rw [hInner]; change 0 * p 0 + 1 * p 1 + 0 * p 2 ≤ 1; linarith
      · rw [hInner]; change 0 * p 0 + (-1) * p 1 + 0 * p 2 ≤ 1; linarith
      · exfalso; have : (1 : ℝ) = 0 := hz0; norm_num at this
      · exfalso; have : (-1 : ℝ) = 0 := hz0; norm_num at this
    have hStage1Cases : ∀ u : GridVert m, mcVertStage m u = 1 →
        ((u.1.val = 0 ∨ u.1.val = 2 * m) ∧ 0 < u.2.val ∧ u.2.val < 2 * m) ∨
        (0 < u.1.val ∧ u.1.val < 2 * m ∧ (u.2.val = 0 ∨ u.2.val = 2 * m)) := by
      intro u hu1
      have hbd : isGridBdryVert m u := (hStageProps u).2.2.2.mp (by omega)
      have hnc : ¬ ((u.1.val = 0 ∨ u.1.val = 2 * m) ∧ (u.2.val = 0 ∨ u.2.val = 2 * m)) :=
        fun hc => by have := (hStageProps u).2.1.mpr hc; omega
      have hxlt := u.1.isLt
      have hylt := u.2.isLt
      unfold isGridBdryVert at hbd
      rcases hbd with hx | hx | hy | hy
      · exact Or.inl ⟨Or.inl hx, by omega, by omega⟩
      · exact Or.inl ⟨Or.inr hx, by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega, Or.inl hy⟩
      · exact Or.inr ⟨by omega, by omega, Or.inr hy⟩
    have hStage1WallUnique : ∀ (u : GridVert m) (p : R3),
        mcVertStage m u = 1 → IsValidGridVertPt m ρ_gp u p →
        ∀ h_wall ∈ pullbackCubePlanes 1, h_wall.1 2 = 0 → inner ℝ h_wall.1 p = 1 →
        h_wall = mcOpenSideWall m u := by
      intro u p hu1 hp h_wall hmem hz0 hin1
      obtain ⟨_, _, hi0, hi1⟩ := hValidPtBounds u p hp
      simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hStage1Cases u hu1 with ⟨hx, hy_lo, hy_hi⟩ | ⟨hx_lo, hx_hi, hy⟩
      · have hp1_lt : |p 1| < 1 := hi1 hy_lo hy_hi
        rcases abs_lt.mp hp1_lt with ⟨hp1_gt, hp1_lt'⟩
        rcases hx with hx0 | hx2m
        · have hp0 : p 0 = -1 := hp.2.1 hx0
          have hWallEq : mcOpenSideWall m u = (BraidClosure.mkR3 (-1) 0 0, 1) := by
            simp [mcOpenSideWall, mcOpenSidePinAx, mcOpenSideSign, mcWallPlane3, hx0]
          rw [hWallEq]
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso; rw [hInner] at hin1; change 1 * p 0 + 0 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · rfl
          · exfalso; rw [hInner] at hin1; change 0 * p 0 + 1 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; rw [hInner] at hin1; change 0 * p 0 + (-1) * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; have : (1 : ℝ) = 0 := hz0; norm_num at this
          · exfalso; have : (-1 : ℝ) = 0 := hz0; norm_num at this
        · have hp0 : p 0 = 1 := hp.2.2.1 hx2m
          have hx2m_ne0 : 2 * m ≠ 0 := by omega
          have hWallEq : mcOpenSideWall m u = (BraidClosure.mkR3 1 0 0, 1) := by
            simp [mcOpenSideWall, mcOpenSidePinAx, mcOpenSideSign, mcWallPlane3, hx2m, hx2m_ne0]
          rw [hWallEq]
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exfalso; rw [hInner] at hin1; change (-1) * p 0 + 0 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; rw [hInner] at hin1; change 0 * p 0 + 1 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; rw [hInner] at hin1; change 0 * p 0 + (-1) * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; have : (1 : ℝ) = 0 := hz0; norm_num at this
          · exfalso; have : (-1 : ℝ) = 0 := hz0; norm_num at this
      · have hp0_lt : |p 0| < 1 := hi0 hx_lo hx_hi
        rcases abs_lt.mp hp0_lt with ⟨hp0_gt, hp0_lt'⟩
        have hx_ne0 : u.1.val ≠ 0 := by omega
        have hx_ne2m : u.1.val ≠ 2 * m := by omega
        have hne10 : (1 : Fin 3) ≠ 0 := by decide
        rcases hy with hy0 | hy2m
        · have hp1 : p 1 = -1 := hp.2.2.2.1 hy0
          have hWallEq : mcOpenSideWall m u = (BraidClosure.mkR3 0 (-1) 0, 1) := by
            simp [mcOpenSideWall, mcOpenSidePinAx, mcOpenSideSign, mcWallPlane3,
              hx_ne0, hx_ne2m, hy0, hne10]
          rw [hWallEq]
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso; rw [hInner] at hin1; change 1 * p 0 + 0 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; rw [hInner] at hin1; change (-1) * p 0 + 0 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; rw [hInner] at hin1; change 0 * p 0 + 1 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · rfl
          · exfalso; have : (1 : ℝ) = 0 := hz0; norm_num at this
          · exfalso; have : (-1 : ℝ) = 0 := hz0; norm_num at this
        · have hp1 : p 1 = 1 := hp.2.2.2.2 hy2m
          have hy2m_ne0 : 2 * m ≠ 0 := by omega
          have hWallEq : mcOpenSideWall m u = (BraidClosure.mkR3 0 1 0, 1) := by
            simp [mcOpenSideWall, mcOpenSidePinAx, mcOpenSideSign, mcWallPlane3,
              hx_ne0, hx_ne2m, hy2m, hy2m_ne0, hne10]
          rw [hWallEq]
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso; rw [hInner] at hin1; change 1 * p 0 + 0 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; rw [hInner] at hin1; change (-1) * p 0 + 0 * p 1 + 0 * p 2 = 1 at hin1; linarith
          · rfl
          · exfalso; rw [hInner] at hin1; change 0 * p 0 + (-1) * p 1 + 0 * p 2 = 1 at hin1; linarith
          · exfalso; have : (1 : ℝ) = 0 := hz0; norm_num at this
          · exfalso; have : (-1 : ℝ) = 0 := hz0; norm_num at this
    refine ⟨?_, ?_, ?_, ?_, hStageProps, ?_, ?_, hSqAdj, hNoCornerAdj, ?_, hNomBdry,
      ?_, ?_, ?_, hWallLeOne, hStage1WallUnique, ?_⟩
    · rintro ⟨ix, iy⟩
      simp only [mcAllGridVerts, List.mem_flatMap, List.mem_map]
      exact ⟨ix, List.mem_finRange ix, iy, List.mem_finRange iy, rfl⟩
    · rintro ⟨⟨ix, iy⟩, q⟩
      simp only [allCrossTriIndices, List.mem_flatMap, List.mem_map]
      exact ⟨ix, List.mem_finRange ix, iy, List.mem_finRange iy, q, List.mem_finRange q, rfl⟩
    · intro u v hEq
      have hbu := hBaseLt u
      have hbv := hBaseLt v
      have hEq' : mcVertStage m u * N + mcVertBaseIdx m u = mcVertStage m v * N + mcVertBaseIdx m v := hEq
      have hs : mcVertStage m u = mcVertStage m v := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (mcVertStage m u + 1) * N ≤ mcVertStage m v * N :=
            Nat.mul_le_mul_right N hlt
          have hxp : (mcVertStage m u + 1) * N = mcVertStage m u * N + N := Nat.succ_mul _ _
          omega
        · have hle : (mcVertStage m v + 1) * N ≤ mcVertStage m u * N :=
            Nat.mul_le_mul_right N hgt
          have hxp : (mcVertStage m v + 1) * N = mcVertStage m v * N + N := Nat.succ_mul _ _
          omega
      have hb : mcVertBaseIdx m u = mcVertBaseIdx m v := by
        rw [hs] at hEq'; omega
      exact hBaseInj hb
    · intro u
      have hbu := hBaseLt u
      change mcVertStage m u * N + mcVertBaseIdx m u < 3 * N
      rcases (hStageProps u).1 with h0 | h1 | h2 <;> [rw [h0]; rw [h1]; rw [h2]] <;> omega
    · intro u v hu0 hlt
      have hbu := hBaseLt u
      have hbv := hBaseLt v
      have hlt' : mcVertStage m v * N + mcVertBaseIdx m v < mcVertStage m u * N + mcVertBaseIdx m u := hlt
      rw [hu0, zero_mul, zero_add] at hlt'
      rcases (hStageProps v).1 with hv0 | hv1 | hv2
      · exact hv0
      · rw [hv1, one_mul] at hlt'; omega
      · rw [hv2] at hlt'; omega
    · intro u v hu1 hlt
      have hbu := hBaseLt u
      have hbv := hBaseLt v
      have hlt' : mcVertStage m v * N + mcVertBaseIdx m v < mcVertStage m u * N + mcVertBaseIdx m u := hlt
      rw [hu1, one_mul] at hlt'
      rcases (hStageProps v).1 with hv0 | hv1 | hv2
      · omega
      · omega
      · rw [hv2] at hlt'; omega
    · intro τ
      dsimp only
      let sv := sqSideVerts m τ.1 τ.2
      have hadj : mcIsAdjGridVert m sv.1 sv.2 := (hSqAdj τ).1
      have hIff : isBdryCrossTri m τ ↔ (mcVertStage m sv.1 < 2 ∧ mcVertStage m sv.2 < 2) := by
        rw [(hStageProps sv.1).2.2.2, (hStageProps sv.2).2.2.2]
        constructor
        · intro hbdry
          unfold isBdryCrossTri at hbdry
          unfold isGridBdryVert
          rcases hbdry with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inl h1, Or.inl h2⟩
          · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inl h2)⟩
          · exact ⟨Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inr (Or.inl h2))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr h1)), Or.inr (Or.inr (Or.inr h2))⟩
        · rintro ⟨hb1, hb2⟩
          unfold isGridBdryVert at hb1 hb2
          unfold isBdryCrossTri
          rcases hadj with ⟨heq2, hstep1⟩ | ⟨heq1, hstep2⟩
          · have hy_eq : sv.1.2.val = sv.2.2.val := congrArg Fin.val heq2
            by_cases hy0 : sv.1.2.val = 0
            · exact Or.inr (Or.inr (Or.inl ⟨hy0, hy_eq.symm.trans hy0⟩))
            · by_cases hy2m : sv.1.2.val = 2 * m
              · exact Or.inr (Or.inr (Or.inr ⟨hy2m, hy_eq.symm.trans hy2m⟩))
              · exfalso
                have hx1 : sv.1.1.val = 0 ∨ sv.1.1.val = 2 * m := by omega
                have hx2 : sv.2.1.val = 0 ∨ sv.2.1.val = 2 * m := by omega
                omega
          · have hx_eq : sv.1.1.val = sv.2.1.val := congrArg Fin.val heq1
            by_cases hx0 : sv.1.1.val = 0
            · exact Or.inl ⟨hx0, hx_eq.symm.trans hx0⟩
            · by_cases hx2m : sv.1.1.val = 2 * m
              · exact Or.inr (Or.inl ⟨hx2m, hx_eq.symm.trans hx2m⟩)
              · exfalso
                have hy1 : sv.1.2.val = 0 ∨ sv.1.2.val = 2 * m := by omega
                have hy2 : sv.2.2.val = 0 ∨ sv.2.2.val = 2 * m := by omega
                omega
      refine ⟨hIff, fun hbdry => ?_⟩
      obtain ⟨hs1, hs2⟩ := hIff.mp hbdry
      by_contra hnone
      have hne1_1 : mcVertStage m sv.1 ≠ 1 := fun h => hnone (Or.inl h)
      have hne1_2 : mcVertStage m sv.2 ≠ 1 := fun h => hnone (Or.inr h)
      have h01 : mcVertStage m sv.1 = 0 := by omega
      have h02 : mcVertStage m sv.2 = 0 := by omega
      exact hNoCornerAdj sv.1 sv.2 h01 h02 hadj
    · intro u hne1 h_wall hmem ⟨hz0, hin1, hne_abs⟩
      rcases (hStageProps u).1 with hu0 | hu1 | hu2
      · obtain ⟨hx, hy⟩ := (hStageProps u).2.1.mp hu0
        have hnx : |(gridVertNom2D m u).1| = 1 := by
          rcases hx with hx0 | hx2m
          · have : (gridVertNom2D m u).1 = -1 := (hNomBdry u).1 hx0
            rw [this]; norm_num
          · have : (gridVertNom2D m u).1 = 1 := (hNomBdry u).2.1 hx2m
            rw [this]; norm_num
        have hny : |(gridVertNom2D m u).2| = 1 := by
          rcases hy with hy0 | hy2m
          · have : (gridVertNom2D m u).2 = -1 := (hNomBdry u).2.2.1 hy0
            rw [this]; norm_num
          · have : (gridVertNom2D m u).2 = 1 := (hNomBdry u).2.2.2 hy2m
            rw [this]; norm_num
        exact hne_abs (hnx.trans hny.symm)
      · exact hne1 hu1
      · have hnbd : ¬ isGridBdryVert m u := (hStageProps u).2.2.1.mp hu2
        unfold isGridBdryVert at hnbd
        have hxlt := u.1.isLt
        have hylt := u.2.isLt
        obtain ⟨_, _, hi0, hi1⟩ := hValidPtBounds u _ (hNomValid u)
        have hp0 : |(mkCubePt (gridVertNom2D m u) 0) 0| < 1 := hi0 (by omega) (by omega)
        have hp1 : |(mkCubePt (gridVertNom2D m u) 0) 1| < 1 := hi1 (by omega) (by omega)
        rcases abs_lt.mp hp0 with ⟨_, _⟩
        rcases abs_lt.mp hp1 with ⟨_, _⟩
        simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hmem
        let x₀ := mkCubePt (gridVertNom2D m u) 0
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hInner] at hin1; change 1 * x₀ 0 + 0 * x₀ 1 + 0 * x₀ 2 = 1 at hin1; linarith
        · rw [hInner] at hin1; change (-1) * x₀ 0 + 0 * x₀ 1 + 0 * x₀ 2 = 1 at hin1; linarith
        · rw [hInner] at hin1; change 0 * x₀ 0 + 1 * x₀ 1 + 0 * x₀ 2 = 1 at hin1; linarith
        · rw [hInner] at hin1; change 0 * x₀ 0 + (-1) * x₀ 1 + 0 * x₀ 2 = 1 at hin1; linarith
        · have : (1 : ℝ) = 0 := hz0; norm_num at this
        · have : (-1 : ℝ) = 0 := hz0; norm_num at this
    · intro u hu1
      have hUniqNom := hStage1WallUnique u _ hu1 (hNomValid u)
      obtain ⟨_, _, hi0, hi1⟩ := hValidPtBounds u _ (hNomValid u)
      have h2m_ne0 : 2 * m ≠ 0 := by omega
      have hne10 : (1 : Fin 3) ≠ 0 := by decide
      rcases hStage1Cases u hu1 with ⟨hx, hy_lo, hy_hi⟩ | ⟨hx_lo, hx_hi, hy⟩
      · have hny_lt : |(gridVertNom2D m u).2| < 1 := hi1 hy_lo hy_hi
        have hy_ne0 : u.2.val ≠ 0 := by omega
        have hy_ne2m : u.2.val ≠ 2 * m := by omega
        rcases hx with hx0 | hx2m
        · have hnx : (gridVertNom2D m u).1 = -1 := (hNomBdry u).1 hx0
          have hPin : mcOpenSidePinAx m u = 0 := by simp [mcOpenSidePinAx, hx0]
          have hSgn : mcOpenSideSign m u = -1 := by simp [mcOpenSideSign, hx0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 (-1) 0 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3]
          refine ⟨Or.inl hPin, Or.inl hSgn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hUniqNom⟩
          · rw [hPin, hSgn]; exact hnx
          · rw [hWall]; simp [pullbackCubePlanes]
          · rw [hWall]; intro h0
            have : (-1 : ℝ) = 0 := congrArg (fun v : R3 => v 0) h0
            norm_num at this
          · rw [hWall]; rfl
          · rw [hWall, hInner]
            change (-1) * (gridVertNom2D m u).1 + 0 * (gridVertNom2D m u).2 + 0 * 0 = 1
            rw [hnx]; ring
          · rw [hnx]; intro hEq; rw [abs_neg, abs_one] at hEq; linarith
          · intro p hpPin
            rw [hPin, hSgn] at hpPin
            exact ⟨fun _ => hpPin, fun h => absurd (hx0.symm.trans h) h2m_ne0.symm,
              fun h => absurd h hy_ne0, fun h => absurd h hy_ne2m⟩
        · have hnx : (gridVertNom2D m u).1 = 1 := (hNomBdry u).2.1 hx2m
          have hPin : mcOpenSidePinAx m u = 0 := by simp [mcOpenSidePinAx, hx2m]
          have hSgn : mcOpenSideSign m u = 1 := by simp [mcOpenSideSign, hx2m, h2m_ne0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 1 0 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3]
          refine ⟨Or.inl hPin, Or.inr hSgn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hUniqNom⟩
          · rw [hPin, hSgn]; exact hnx
          · rw [hWall]; simp [pullbackCubePlanes]
          · rw [hWall]; intro h0
            have : (1 : ℝ) = 0 := congrArg (fun v : R3 => v 0) h0
            norm_num at this
          · rw [hWall]; rfl
          · rw [hWall, hInner]
            change 1 * (gridVertNom2D m u).1 + 0 * (gridVertNom2D m u).2 + 0 * 0 = 1
            rw [hnx]; ring
          · rw [hnx]; intro hEq; rw [abs_one] at hEq; linarith
          · intro p hpPin
            rw [hPin, hSgn] at hpPin
            exact ⟨fun h => absurd (hx2m.symm.trans h) h2m_ne0, fun _ => hpPin,
              fun h => absurd h hy_ne0, fun h => absurd h hy_ne2m⟩
      · have hnx_lt : |(gridVertNom2D m u).1| < 1 := hi0 hx_lo hx_hi
        have hx_ne0 : u.1.val ≠ 0 := by omega
        have hx_ne2m : u.1.val ≠ 2 * m := by omega
        rcases hy with hy0 | hy2m
        · have hny : (gridVertNom2D m u).2 = -1 := (hNomBdry u).2.2.1 hy0
          have hPin : mcOpenSidePinAx m u = 1 := by simp [mcOpenSidePinAx, hx_ne0, hx_ne2m]
          have hSgn : mcOpenSideSign m u = -1 := by simp [mcOpenSideSign, hx_ne0, hx_ne2m, hy0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 0 (-1) 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3, hne10]
          refine ⟨Or.inr hPin, Or.inl hSgn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hUniqNom⟩
          · rw [hPin, hSgn]; exact hny
          · rw [hWall]; simp [pullbackCubePlanes]
          · rw [hWall]; intro h0
            have : (-1 : ℝ) = 0 := congrArg (fun v : R3 => v 1) h0
            norm_num at this
          · rw [hWall]; rfl
          · rw [hWall, hInner]
            change 0 * (gridVertNom2D m u).1 + (-1) * (gridVertNom2D m u).2 + 0 * 0 = 1
            rw [hny]; ring
          · rw [hny]; intro hEq; rw [abs_neg, abs_one] at hEq; linarith
          · intro p hpPin
            rw [hPin, hSgn] at hpPin
            exact ⟨fun h => absurd h hx_ne0, fun h => absurd h hx_ne2m,
              fun _ => hpPin, fun h => absurd (hy0.symm.trans h) h2m_ne0.symm⟩
        · have hny : (gridVertNom2D m u).2 = 1 := (hNomBdry u).2.2.2 hy2m
          have hPin : mcOpenSidePinAx m u = 1 := by simp [mcOpenSidePinAx, hx_ne0, hx_ne2m]
          have hSgn : mcOpenSideSign m u = 1 := by
            simp [mcOpenSideSign, hx_ne0, hx_ne2m, hy2m, h2m_ne0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 0 1 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3, hne10]
          refine ⟨Or.inr hPin, Or.inr hSgn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hUniqNom⟩
          · rw [hPin, hSgn]; exact hny
          · rw [hWall]; simp [pullbackCubePlanes]
          · rw [hWall]; intro h0
            have : (1 : ℝ) = 0 := congrArg (fun v : R3 => v 1) h0
            norm_num at this
          · rw [hWall]; rfl
          · rw [hWall, hInner]
            change 0 * (gridVertNom2D m u).1 + 1 * (gridVertNom2D m u).2 + 0 * 0 = 1
            rw [hny]; ring
          · rw [hny]; intro hEq; rw [abs_one] at hEq; linarith
          · intro p hpPin
            rw [hPin, hSgn] at hpPin
            exact ⟨fun h => absurd h hx_ne0, fun h => absurd h hx_ne2m,
              fun h => absurd (hy2m.symm.trans h) h2m_ne0, fun _ => hpPin⟩
    · intro u v p_u p_v hadj hpu hpv hSub0
      have hEq : p_v = p_u := sub_eq_zero.mp hSub0
      have hStepNe : ∀ (a b : ℕ) (pa pb : ℝ),
          (a + 1 = b ∨ b + 1 = a) →
          |pa - (-1 + (a : ℝ) / (m : ℝ))| < ρ_gp →
          |pb - (-1 + (b : ℝ) / (m : ℝ))| < ρ_gp →
          pa ≠ pb := by
        intro a b pa pb hstep hda hdb heq
        rcases abs_lt.mp hda with ⟨hda_lo, hda_hi⟩
        rcases abs_lt.mp hdb with ⟨hdb_lo, hdb_hi⟩
        rcases hstep with rfl | rfl
        · have hdiff : (-1 + ((a + 1 : ℕ) : ℝ) / (m : ℝ)) - (-1 + (a : ℝ) / (m : ℝ)) =
              1 / (m : ℝ) := by
            push_cast; field_simp [hm_ne]; ring
          linarith
        · have hdiff : (-1 + ((b + 1 : ℕ) : ℝ) / (m : ℝ)) - (-1 + (b : ℝ) / (m : ℝ)) =
              1 / (m : ℝ) := by
            push_cast; field_simp [hm_ne]; ring
          linarith
      rcases hadj with ⟨_, hstep1⟩ | ⟨_, hstep2⟩
      · exact hStepNe u.1.val v.1.val (p_u 0) (p_v 0) hstep1 (hpu.1 0) (hpv.1 0)
          (congrArg (fun w : R3 => w 0) hEq.symm)
      · exact hStepNe u.2.val v.2.val (p_u 1) (p_v 1) hstep2 (hpu.1 1) (hpv.1 1)
          (congrArg (fun w : R3 => w 1) hEq.symm)
    · intro u a p_a hu1 ha_lt2 hadj hpa
      have ha_bdry : isGridBdryVert m a := (hStageProps a).2.2.2.mp ha_lt2
      unfold isGridBdryVert at ha_bdry
      have h2m_ne0 : 2 * m ≠ 0 := by omega
      have hne10 : (1 : Fin 3) ≠ 0 := by decide
      rcases hStage1Cases u hu1 with ⟨hx, hy_lo, hy_hi⟩ | ⟨hx_lo, hx_hi, hy⟩
      · have ha_same_x : a.1.val = u.1.val := by
          rcases hadj with ⟨heq2, hstep1⟩ | ⟨heq1, _⟩
          · exfalso
            have hay : a.2.val = u.2.val := congrArg Fin.val heq2
            rcases hx with hx0 | hx2m <;> omega
          · exact congrArg Fin.val heq1
        rcases hx with hx0 | hx2m
        · have hax0 : a.1.val = 0 := ha_same_x.trans hx0
          have hpa0 : p_a 0 = -1 := hpa.2.1 hax0
          have hPin : mcOpenSidePinAx m u = 0 := by simp [mcOpenSidePinAx, hx0]
          have hSgn : mcOpenSideSign m u = -1 := by simp [mcOpenSideSign, hx0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 (-1) 0 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3]
          rw [hPin, hSgn, hWall, hInner]
          refine ⟨hpa0, ?_⟩
          change (-1) * p_a 0 + 0 * p_a 1 + 0 * p_a 2 = 1; linarith
        · have hax2m : a.1.val = 2 * m := ha_same_x.trans hx2m
          have hpa0 : p_a 0 = 1 := hpa.2.2.1 hax2m
          have hPin : mcOpenSidePinAx m u = 0 := by simp [mcOpenSidePinAx, hx2m]
          have hSgn : mcOpenSideSign m u = 1 := by simp [mcOpenSideSign, hx2m, h2m_ne0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 1 0 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3]
          rw [hPin, hSgn, hWall, hInner]
          refine ⟨hpa0, ?_⟩
          change 1 * p_a 0 + 0 * p_a 1 + 0 * p_a 2 = 1; linarith
      · have ha_same_y : a.2.val = u.2.val := by
          rcases hadj with ⟨heq2, _⟩ | ⟨heq1, hstep2⟩
          · exact congrArg Fin.val heq2
          · exfalso
            have hax : a.1.val = u.1.val := congrArg Fin.val heq1
            rcases hy with hy0 | hy2m <;> omega
        have hx_ne0 : u.1.val ≠ 0 := by omega
        have hx_ne2m : u.1.val ≠ 2 * m := by omega
        rcases hy with hy0 | hy2m
        · have hay0 : a.2.val = 0 := ha_same_y.trans hy0
          have hpa1 : p_a 1 = -1 := hpa.2.2.2.1 hay0
          have hPin : mcOpenSidePinAx m u = 1 := by simp [mcOpenSidePinAx, hx_ne0, hx_ne2m]
          have hSgn : mcOpenSideSign m u = -1 := by simp [mcOpenSideSign, hx_ne0, hx_ne2m, hy0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 0 (-1) 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3, hne10]
          rw [hPin, hSgn, hWall, hInner]
          refine ⟨hpa1, ?_⟩
          change 0 * p_a 0 + (-1) * p_a 1 + 0 * p_a 2 = 1; linarith
        · have hay2m : a.2.val = 2 * m := ha_same_y.trans hy2m
          have hpa1 : p_a 1 = 1 := hpa.2.2.2.2 hay2m
          have hPin : mcOpenSidePinAx m u = 1 := by simp [mcOpenSidePinAx, hx_ne0, hx_ne2m]
          have hSgn : mcOpenSideSign m u = 1 := by
            simp [mcOpenSideSign, hx_ne0, hx_ne2m, hy2m, h2m_ne0]
          have hWall : mcOpenSideWall m u = (BraidClosure.mkR3 0 1 0, 1) := by
            simp [mcOpenSideWall, hPin, hSgn, mcWallPlane3, hne10]
          rw [hPin, hSgn, hWall, hInner]
          refine ⟨hpa1, ?_⟩
          change 0 * p_a 0 + 1 * p_a 1 + 0 * p_a 2 = 1; linarith
  have hGadLem : MCAlgebraicToolkit → MCAffineWallGadgets := by
    intro hAlg
    rcases hAlg with ⟨hPullChar, hCopIff, hLinePlaneHit, _, _, _, _, _⟩
    have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
      ring
    have hAffLine : ∀ (f : R3 →ᵃ[ℝ] R3) (A B : R3) (s : ℝ),
        f (A + s • (B - A)) = f A + s • (f B - f A) := by
      intro f A B s
      have h1 : f.linear ((A + s • (B - A)) - A) = f (A + s • (B - A)) - f A := by
        simpa only [vsub_eq_sub] using f.linear_apply_vsub (A + s • (B - A)) A
      have h2 : f.linear (B - A) = f B - f A := by
        simpa only [vsub_eq_sub] using f.linear_apply_vsub B A
      rw [add_sub_cancel_left, LinearMap.map_smul, h2] at h1
      exact eq_add_of_sub_eq' h1.symm
    have hCollin : ∀ u v : R3, v ≠ 0 → (crossR3 u v = 0 ↔ ∃ s : ℝ, u = s • v) := by
      intro u v hv
      constructor
      · intro hcr
        have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
          have := congrArg (fun w : R3 => w 0) hcr
          simpa [crossR3, BraidClosure.mkR3] using this
        have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by
          have := congrArg (fun w : R3 => w 1) hcr
          simpa [crossR3, BraidClosure.mkR3] using this
        have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
          have := congrArg (fun w : R3 => w 2) hcr
          simpa [crossR3, BraidClosure.mkR3] using this
        let D : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
        have hD_pos : 0 < D := by
          by_contra hle
          have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          apply hv
          ext i; fin_cases i <;> assumption
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        let num : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
        refine ⟨num / D, ?_⟩
        have eq0 : D * u 0 = num * v 0 := by
          have hid : D * u 0 - num * v 0 = v 1 * (u 0 * v 1 - u 1 * v 0) - v 2 * (u 2 * v 0 - u 0 * v 2) := by
            dsimp only [D, num]; ring
          rw [hc2, hc1] at hid; linarith
        have eq1 : D * u 1 = num * v 1 := by
          have hid : D * u 1 - num * v 1 = v 2 * (u 1 * v 2 - u 2 * v 1) - v 0 * (u 0 * v 1 - u 1 * v 0) := by
            dsimp only [D, num]; ring
          rw [hc0, hc2] at hid; linarith
        have eq2 : D * u 2 = num * v 2 := by
          have hid : D * u 2 - num * v 2 = v 0 * (u 2 * v 0 - u 0 * v 2) - v 1 * (u 1 * v 2 - u 2 * v 1) := by
            dsimp only [D, num]; ring
          rw [hc1, hc0] at hid; linarith
        ext i; fin_cases i
        · change u 0 = (num / D) * v 0
          rw [div_mul_eq_mul_div, eq_div_iff hD_ne, mul_comm]; exact eq0
        · change u 1 = (num / D) * v 1
          rw [div_mul_eq_mul_div, eq_div_iff hD_ne, mul_comm]; exact eq1
        · change u 2 = (num / D) * v 2
          rw [div_mul_eq_mul_div, eq_div_iff hD_ne, mul_comm]; exact eq2
      · rintro ⟨s, rfl⟩
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Z X
      have h2 : (mcAvoidPtPlane3 Z).1 2 = 1 := rfl
      have h2_ne : (mcAvoidPtPlane3 Z).1 2 ≠ 0 := by rw [h2]; norm_num
      refine ⟨?_, h2_ne, ?_, ?_⟩
      · intro h0
        exact h2_ne (by rw [h0]; rfl)
      · rintro pinAx (rfl | rfl)
        · exact ⟨2, by decide, h2_ne⟩
        · exact ⟨2, by decide, h2_ne⟩
      · intro hIn hEq
        apply hIn
        rw [hEq, hInner]
        change 0 * Z 0 + 0 * Z 1 + 1 * Z 2 = Z 2
        ring
    · intro A B W V
      have hcr1 : crossR3 (W - B) (A - B) = crossR3 (B - A) (W - A) := by
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
      have hcr2 : crossR3 (W - A) (B - A) = - crossR3 (B - A) (W - A) := by
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
      have hcr3 : crossR3 (A - B) V = - crossR3 (B - A) V := by
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
      have hcr4 : crossR3 V (A - B) = - crossR3 V (B - A) := by
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
      refine ⟨by rw [hcr1], by rw [hcr2, neg_ne_zero], by rw [hcr3, neg_ne_zero],
        by rw [hcr4, neg_ne_zero], ?_, ?_⟩
      · intro x
        constructor
        · rintro ⟨s, rfl⟩
          refine ⟨1 - s, ?_⟩
          ext i; fin_cases i <;> simp <;> ring
        · rintro ⟨s, rfl⟩
          refine ⟨1 - s, ?_⟩
          ext i; fin_cases i <;> simp <;> ring
      · intro hBA
        rw [hCollin (W - A) (B - A) hBA]
        constructor
        · rintro ⟨s, hs⟩
          exact ⟨s, eq_add_of_sub_eq' hs⟩
        · rintro ⟨s, rfl⟩
          exact ⟨s, add_sub_cancel_left A (s • (B - A))⟩
    · intro M M_inv hLeft hRight
      have hDiffNz : ∀ (f g : R3 →ᵃ[ℝ] R3), (∀ x : R3, g (f x) = x) →
          ∀ A B : R3, B - A ≠ 0 → f B - f A ≠ 0 := by
        intro f g hgf A B hBA h0
        apply hBA
        have hEq : f B = f A := sub_eq_zero.mp h0
        have hBA_eq : B = A := by rw [← hgf B, hEq, hgf A]
        exact sub_eq_zero.mpr hBA_eq
      have hColTrans : ∀ (f g : R3 →ᵃ[ℝ] R3),
          (∀ x : R3, g (f x) = x) → (∀ y : R3, f (g y) = y) →
          ∀ X A B : R3, B - A ≠ 0 →
            (crossR3 (f X - A) (B - A) = 0 ↔ crossR3 (X - g A) (g B - g A) = 0) := by
        intro f g hgf hfg X A B hBA
        have hgBA : g B - g A ≠ 0 := hDiffNz g f hfg A B hBA
        rw [hCollin (f X - A) (B - A) hBA, hCollin (X - g A) (g B - g A) hgBA]
        constructor
        · rintro ⟨s, hs⟩
          have hfX : f X = A + s • (B - A) := eq_add_of_sub_eq' hs
          have hX : X = g A + s • (g B - g A) := by
            calc X = g (f X) := (hgf X).symm
              _ = g (A + s • (B - A)) := by rw [hfX]
              _ = g A + s • (g B - g A) := hAffLine g A B s
          exact ⟨s, by rw [hX, add_sub_cancel_left]⟩
        · rintro ⟨s, hs⟩
          have hX : X = g A + s • (g B - g A) := eq_add_of_sub_eq' hs
          have hfX : f X = A + s • (B - A) := by
            calc f X = f (g A + s • (g B - g A)) := by rw [hX]
              _ = f (g A) + s • (f (g B) - f (g A)) := hAffLine f (g A) (g B) s
              _ = A + s • (B - A) := by rw [hfg A, hfg B]
          exact ⟨s, by rw [hfX, add_sub_cancel_left]⟩
      refine ⟨hDiffNz M M_inv hLeft, ?_, ?_, ?_, ?_⟩
      · intro X A B hBA
        exact not_congr (hColTrans M M_inv hLeft hRight X A B hBA)
      · intro u₁ v₁ u₂ v₂ hd₁ hd₂
        have hLin : ∀ (f : R3 →ᵃ[ℝ] R3) (A B : R3), f.linear (B - A) = f B - f A := by
          intro f A B
          simpa only [vsub_eq_sub] using f.linear_apply_vsub B A
        have hMd₂ : M v₂ - M u₂ ≠ 0 := hDiffNz M M_inv hLeft u₂ v₂ hd₂
        have hMinv₁ : M_inv v₁ - M_inv u₁ ≠ 0 := hDiffNz M_inv M hRight u₁ v₁ hd₁
        have hSwapCr : ∀ a b : R3, crossR3 a b = 0 ↔ crossR3 b a = 0 := by
          intro a b
          have hneg : crossR3 a b = - crossR3 b a := by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
          rw [hneg, neg_eq_zero]
        refine not_congr ?_
        constructor
        · intro hcr
          obtain ⟨s, hs⟩ := (hCollin (v₁ - u₁) (M v₂ - M u₂) hMd₂).mp hcr
          have hRel : M_inv v₁ - M_inv u₁ = s • (v₂ - u₂) := by
            calc M_inv v₁ - M_inv u₁ = M_inv.linear (v₁ - u₁) := (hLin M_inv u₁ v₁).symm
              _ = M_inv.linear (s • (M v₂ - M u₂)) := by rw [hs]
              _ = s • M_inv.linear (M.linear (v₂ - u₂)) := by rw [LinearMap.map_smul, ← hLin M u₂ v₂]
              _ = s • (v₂ - u₂) := by
                  rw [hLin M u₂ v₂, hLin M_inv (M u₂) (M v₂), hLeft v₂, hLeft u₂]
          rw [hSwapCr]
          exact (hCollin (M_inv v₁ - M_inv u₁) (v₂ - u₂) hd₂).mpr ⟨s, hRel⟩
        · intro hcr
          obtain ⟨s, hs⟩ := (hCollin (v₂ - u₂) (M_inv v₁ - M_inv u₁) hMinv₁).mp hcr
          have hRel : M v₂ - M u₂ = s • (v₁ - u₁) := by
            calc M v₂ - M u₂ = M.linear (v₂ - u₂) := (hLin M u₂ v₂).symm
              _ = M.linear (s • (M_inv v₁ - M_inv u₁)) := by rw [hs]
              _ = s • M.linear (M_inv.linear (v₁ - u₁)) := by
                  rw [LinearMap.map_smul, ← hLin M_inv u₁ v₁]
              _ = s • (v₁ - u₁) := by
                  rw [hLin M_inv u₁ v₁, hLin M (M_inv u₁) (M_inv v₁), hRight v₁, hRight u₁]
          rw [hSwapCr]
          exact (hCollin (M v₂ - M u₂) (v₁ - u₁) hd₁).mpr ⟨s, hRel⟩
      · intro u₁ v₁ u₂ v₂
        constructor
        · intro hSkew s t hEq
          have hApp : M (u₂ + s • (v₂ - u₂)) = M (M_inv u₁ + t • (M_inv v₁ - M_inv u₁)) :=
            congrArg M hEq
          rw [hAffLine M u₂ v₂ s, hAffLine M (M_inv u₁) (M_inv v₁) t,
            hRight u₁, hRight v₁] at hApp
          exact hSkew t s hApp.symm
        · intro hSkew s t hEq
          have hApp : M_inv (u₁ + s • (v₁ - u₁)) = M_inv (M u₂ + t • (M v₂ - M u₂)) :=
            congrArg M_inv hEq
          rw [hAffLine M_inv u₁ v₁ s, hAffLine M_inv (M u₂) (M v₂) t,
            hLeft u₂, hLeft v₂] at hApp
          exact hSkew t s hApp.symm
      · intro h₁ h₂ hh₁ hh₂ hp₁ hp₂
        rw [hCopIff (pullbackPlane3 M h₁) (pullbackPlane3 M h₂) hp₁ hp₂,
            hCopIff h₁ h₂ hh₁ hh₂]
        constructor
        · intro hSetEq
          ext y
          simp only [Set.mem_ofPred_eq]
          have hc1 := (hPullChar M h₁ (M_inv y) 0).2
          have hc2 := (hPullChar M h₂ (M_inv y) 0).2
          rw [hRight y] at hc1 hc2
          have hMemIff : (M_inv y ∈ {x : R3 | inner ℝ (pullbackPlane3 M h₁).1 x = (pullbackPlane3 M h₁).2}) ↔
              (M_inv y ∈ {x : R3 | inner ℝ (pullbackPlane3 M h₂).1 x = (pullbackPlane3 M h₂).2}) := by
            rw [hSetEq]
          simp only [Set.mem_ofPred_eq] at hMemIff
          exact hc1.symm.trans (hMemIff.trans hc2)
        · intro hSetEq
          ext x
          simp only [Set.mem_ofPred_eq]
          have hc1 := (hPullChar M h₁ x 0).2
          have hc2 := (hPullChar M h₂ x 0).2
          have hMemIff : (M x ∈ {y : R3 | inner ℝ h₁.1 y = h₁.2}) ↔
              (M x ∈ {y : R3 | inner ℝ h₂.1 y = h₂.2}) := by
            rw [hSetEq]
          simp only [Set.mem_ofPred_eq] at hMemIff
          exact hc1.trans (hMemIff.trans hc2.symm)
    · intro pinAx ε X hPin hε hXpin
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hWallInX : inner ℝ (mcWallPlane3 pinAx ε).1 X = 1 := by
        rw [hInner]
        rcases hPin with rfl | rfl
        · simp only [mcWallPlane3, ↓reduceIte]
          change ε * X 0 + 0 * X 1 + 0 * X 2 = 1
          rw [hXpin]; linarith
        · have hne : (1 : Fin 3) ≠ 0 := by decide
          simp only [mcWallPlane3, hne, ↓reduceIte]
          change 0 * X 0 + ε * X 1 + 0 * X 2 = 1
          rw [hXpin]; linarith
      have hDirGadget : ∀ Q d : R3, Q pinAx = ε → X ≠ Q → d ≠ 0 →
          ((∃ j : Fin 3, j ≠ pinAx ∧ (mcWallAvoidDirPlane3 (mcWallPlane3 pinAx ε) Q d).1 j ≠ 0) →
            inner ℝ (mcWallAvoidDirPlane3 (mcWallPlane3 pinAx ε) Q d).1 X ≠
              (mcWallAvoidDirPlane3 (mcWallPlane3 pinAx ε) Q d).2) →
          crossR3 (X - Q) d ≠ 0 := by
        intro Q d hQpin hXQ hd hAvoid hCr0
        obtain ⟨s, hs⟩ := (hCollin (X - Q) d hd).mp hCr0
        by_cases hd_pin : d pinAx = 0
        · have hExJ : ∃ j : Fin 3, j ≠ pinAx ∧
              (mcWallAvoidDirPlane3 (mcWallPlane3 pinAx ε) Q d).1 j ≠ 0 := by
            rcases hPin with rfl | rfl
            · by_cases hd1 : d 1 = 0
              · have hd2 : d 2 ≠ 0 := by
                  intro hd2; apply hd
                  ext i; fin_cases i <;> assumption
                refine ⟨1, by decide, ?_⟩
                intro h0
                have h0' : 0 * d 0 - ε * d 2 = 0 := h0
                exact mul_ne_zero hε_ne hd2 (by linarith)
              · refine ⟨2, by decide, ?_⟩
                intro h0
                have h0' : ε * d 1 - 0 * d 0 = 0 := h0
                exact mul_ne_zero hε_ne hd1 (by linarith)
            · have hne10 : (1 : Fin 3) ≠ 0 := by decide
              by_cases hd0 : d 0 = 0
              · have hd2 : d 2 ≠ 0 := by
                  intro hd2; apply hd
                  ext i; fin_cases i <;> assumption
                refine ⟨0, by decide, ?_⟩
                intro h0
                have h0' : ε * d 2 - 0 * d 1 = 0 := by
                  simpa [mcWallAvoidDirPlane3, mcWallPlane3, hne10, crossR3, BraidClosure.mkR3] using h0
                exact mul_ne_zero hε_ne hd2 (by linarith)
              · refine ⟨2, by decide, ?_⟩
                intro h0
                have h0' : 0 * d 1 - ε * d 0 = 0 := by
                  simpa [mcWallAvoidDirPlane3, mcWallPlane3, hne10, crossR3, BraidClosure.mkR3] using h0
                exact mul_ne_zero hε_ne hd0 (by linarith)
          have hNeIn := hAvoid hExJ
          apply hNeIn
          dsimp only [mcWallAvoidDirPlane3]
          have hX_eq : X = Q + s • d := eq_add_of_sub_eq' hs
          rw [hX_eq, inner_add_right, inner_smul_right]
          let w := (mcWallPlane3 pinAx ε).1
          have hOrth : inner ℝ (crossR3 w d) d = 0 := by
            rw [hInner]
            have c0 : (crossR3 w d) 0 = w 1 * d 2 - w 2 * d 1 := rfl
            have c1 : (crossR3 w d) 1 = w 2 * d 0 - w 0 * d 2 := rfl
            have c2 : (crossR3 w d) 2 = w 0 * d 1 - w 1 * d 0 := rfl
            rw [c0, c1, c2]; ring
          change inner ℝ (crossR3 w d) Q + s * inner ℝ (crossR3 w d) d = inner ℝ (crossR3 w d) Q
          rw [hOrth]; ring
        · have hPinSub : (X - Q) pinAx = s * d pinAx := by
            have := congrArg (fun v : R3 => v pinAx) hs
            simpa using this
          have hPinZero : (X - Q) pinAx = 0 := by
            change X pinAx - Q pinAx = 0
            rw [hXpin, hQpin, sub_self]
          rw [hPinZero] at hPinSub
          have hs0 : s = 0 := (mul_eq_zero.mp hPinSub.symm).resolve_right hd_pin
          rw [hs0, zero_smul] at hs
          exact hXQ (sub_eq_zero.mp hs)
      refine ⟨?_, hDirGadget, ?_⟩
      · intro h hNotCop hAvoid
        by_cases hEx : ∃ j : Fin 3, j ≠ pinAx ∧ h.1 j ≠ 0
        · exact hAvoid hEx
        · have hEx' : ∀ j : Fin 3, j ≠ pinAx → h.1 j = 0 :=
            fun j hj => by_contra fun hnz => hEx ⟨j, hj, hnz⟩
          intro hInEq
          apply hNotCop
          rcases hPin with rfl | rfl
          · have h10 : h.1 1 = 0 := hEx' 1 (by decide)
            have h20 : h.1 2 = 0 := hEx' 2 (by decide)
            have hh2 : h.2 = h.1 0 * ε := by
              rw [← hInEq, hInner, h10, h20, hXpin]; ring
            refine ⟨?_, ?_⟩
            · ext i; fin_cases i <;>
                simp [mcWallPlane3, crossR3, BraidClosure.mkR3, h10, h20]
            · ext i; fin_cases i <;>
                simp [mcWallPlane3, BraidClosure.mkR3, h10, h20, hh2]
              rcases hε with rfl | rfl <;> ring
          · have hne10 : (1 : Fin 3) ≠ 0 := by decide
            have h00 : h.1 0 = 0 := hEx' 0 (by decide)
            have h20 : h.1 2 = 0 := hEx' 2 (by decide)
            have hh2 : h.2 = h.1 1 * ε := by
              rw [← hInEq, hInner, h00, h20, hXpin]; ring
            refine ⟨?_, ?_⟩
            · ext i; fin_cases i <;>
                simp [mcWallPlane3, hne10, crossR3, BraidClosure.mkR3, h00, h20]
            · ext i; fin_cases i <;>
                simp [mcWallPlane3, hne10, BraidClosure.mkR3, h00, h20, hh2]
              rcases hε with rfl | rfl <;> ring
      · intro P₀ d hd hAvoid hCr0
        obtain ⟨t, ht⟩ := (hCollin (X - P₀) d hd).mp hCr0
        have hX_eq : X = P₀ + t • d := eq_add_of_sub_eq' ht
        let h_wall := mcWallPlane3 pinAx ε
        by_cases hInD : inner ℝ h_wall.1 d = 0
        · have hd_pin : d pinAx = 0 := by
            rw [hInner] at hInD
            rcases hPin with rfl | rfl
            · have hInD' : ε * d 0 + 0 * d 1 + 0 * d 2 = 0 := hInD
              exact (mul_eq_zero.mp (show ε * d 0 = 0 by linarith)).resolve_left hε_ne
            · have hne10 : (1 : Fin 3) ≠ 0 := by decide
              have hInD' : 0 * d 0 + ε * d 1 + 0 * d 2 = 0 := by
                simpa [h_wall, mcWallPlane3, hne10, BraidClosure.mkR3] using hInD
              exact (mul_eq_zero.mp (show ε * d 1 = 0 by linarith)).resolve_left hε_ne
          have hExJ : ∃ j : Fin 3, j ≠ pinAx ∧ (mcWallAvoidDirPlane3 h_wall P₀ d).1 j ≠ 0 := by
            rcases hPin with rfl | rfl
            · by_cases hd1 : d 1 = 0
              · have hd2 : d 2 ≠ 0 := by
                  intro hd2; apply hd
                  ext i; fin_cases i <;> assumption
                refine ⟨1, by decide, ?_⟩
                intro h0
                have h0' : 0 * d 0 - ε * d 2 = 0 := h0
                exact mul_ne_zero hε_ne hd2 (by linarith)
              · refine ⟨2, by decide, ?_⟩
                intro h0
                have h0' : ε * d 1 - 0 * d 0 = 0 := h0
                exact mul_ne_zero hε_ne hd1 (by linarith)
            · have hne10 : (1 : Fin 3) ≠ 0 := by decide
              by_cases hd0 : d 0 = 0
              · have hd2 : d 2 ≠ 0 := by
                  intro hd2; apply hd
                  ext i; fin_cases i <;> assumption
                refine ⟨0, by decide, ?_⟩
                intro h0
                have h0' : ε * d 2 - 0 * d 1 = 0 := by
                  simpa [h_wall, mcWallAvoidDirPlane3, mcWallPlane3, hne10, crossR3,
                    BraidClosure.mkR3] using h0
                exact mul_ne_zero hε_ne hd2 (by linarith)
              · refine ⟨2, by decide, ?_⟩
                intro h0
                have h0' : 0 * d 1 - ε * d 0 = 0 := by
                  simpa [h_wall, mcWallAvoidDirPlane3, mcWallPlane3, hne10, crossR3,
                    BraidClosure.mkR3] using h0
                exact mul_ne_zero hε_ne hd0 (by linarith)
          have hMem1 : mcWallAvoidDirPlane3 h_wall P₀ d ∈ mcWallAvoidLinePlanes3 h_wall P₀ d :=
            List.mem_cons_self
          have hNeIn := hAvoid _ hMem1 hExJ
          apply hNeIn
          dsimp only [mcWallAvoidDirPlane3]
          rw [hX_eq, inner_add_right, inner_smul_right]
          have hOrth : inner ℝ (crossR3 h_wall.1 d) d = 0 := by
            rw [hInner]
            have c0 : (crossR3 h_wall.1 d) 0 = h_wall.1 1 * d 2 - h_wall.1 2 * d 1 := rfl
            have c1 : (crossR3 h_wall.1 d) 1 = h_wall.1 2 * d 0 - h_wall.1 0 * d 2 := rfl
            have c2 : (crossR3 h_wall.1 d) 2 = h_wall.1 0 * d 1 - h_wall.1 1 * d 0 := rfl
            rw [c0, c1, c2]; ring
          rw [hOrth]; ring
        · have hHit : P₀ + t • d = mcLinePlaneHit P₀ d h_wall := by
            refine hLinePlaneHit P₀ d h_wall t hInD ?_
            rw [← hX_eq]
            exact hWallInX
          have hXHit : X = mcLinePlaneHit P₀ d h_wall := hX_eq.trans hHit
          let Z := mcLinePlaneHit P₀ d h_wall
          have hMem2 : mcAvoidPtPlane3 Z ∈ mcWallAvoidLinePlanes3 h_wall P₀ d :=
            List.mem_cons_of_mem _ List.mem_cons_self
          have hEx2 : ∃ j : Fin 3, j ≠ pinAx ∧ (mcAvoidPtPlane3 Z).1 j ≠ 0 := by
            have h2_ne : (mcAvoidPtPlane3 Z).1 2 ≠ 0 := by
              change (1 : ℝ) ≠ 0; norm_num
            rcases hPin with rfl | rfl
            · exact ⟨2, by decide, h2_ne⟩
            · exact ⟨2, by decide, h2_ne⟩
          have hNeIn := hAvoid _ hMem2 hEx2
          apply hNeIn
          rw [hXHit, hInner]
          change 0 * Z 0 + 0 * Z 1 + 1 * Z 2 = Z 2
          ring
  have hS4 : ∀ (m : ℕ) (ρ_gp : ℝ) (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (richPlanes : List (R3 × ℝ)) (allMaps : List (R3 →ᵃ[ℝ] R3))
      (extPlanes₁ extPlanes₂ : List (R3 × ℝ)) (r : ℕ) (u₀ : GridVert m)
      (gv : GridVert m → R3),
      2 ≤ m → 0 < ρ_gp → ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      IsMomentCurveAvoidEngine → MCAlgebraicToolkit →
      IsEnlargedMapPlaneSystem cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂ →
      MCGridRankWallFacts m ρ_gp → MCAffineWallGadgets →
      mcVertRank m u₀ = r → mcVertStage m u₀ = 2 →
      IsPartialGrid1SkeletonGP m ρ_gp allMaps extPlanes₁ extPlanes₂ r gv →
      ∃ gv' : GridVert m → R3,
        IsPartialGrid1SkeletonGP m ρ_gp allMaps extPlanes₁ extPlanes₂ (r + 1) gv' := by
    intro m ρ_gp cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂ r u₀ gv
      hm hρ_pos hρ_le hAvoid hAlg hSys hGrid hGad hr hs2 hPart
    classical
    rcases hGrid with ⟨hAllVerts, hAllTris, hRankInj, _, hStageProps, _, _, hSqAdj, _,
      hBdryTri, _, hStageNe1Wall, _, hAdjPtNe, _, _, _⟩
    rcases hGad with ⟨hPtGad, hCrGad, hAffGad, _⟩
    rcases hAlg with ⟨_, _, _, _, _, hAvoidDir, hAvoidLine, _⟩
    rcases hSys with ⟨_, _, hMapInv, _, _, _, hExt₂Nz, _, _, _⟩
    rcases hPart with ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩
    let x₀ := mkCubePt (gridVertNom2D m u₀) 0
    let prevVerts := (mcAllGridVerts m).filter (fun v => decide (mcVertRank m v < r))
    let prevTris := (allCrossTriIndices m).filter (fun τ =>
      let sv := sqSideVerts m τ.1 τ.2
      decide (mcVertRank m sv.1 < r ∧ mcVertRank m sv.2 < r))
    let prevNbrs := prevVerts.filter (fun a => decide (mcIsAdjGridVert m a u₀))
    let avoid₁ : List (R3 × ℝ) := extPlanes₂
    let avoid₂ : List (R3 × ℝ) :=
      prevVerts.flatMap (fun v => allMaps.map (fun N => mcAvoidPtPlane3 (N (gv v))))
    let avoid₃ : List (R3 × ℝ) :=
      prevTris.flatMap (fun τ =>
        let sv := sqSideVerts m τ.1 τ.2
        allMaps.flatMap (fun N =>
          mcAvoidDirPlanes3 (N (gv sv.1)) (N (gv sv.2) - N (gv sv.1))))
    let avoid₄ : List (R3 × ℝ) :=
      prevNbrs.flatMap (fun a =>
        let Qa := gv a
        (extPlanes₂.map (fun h => (h.1, inner ℝ h.1 Qa))) ++
        (prevVerts.flatMap (fun v =>
          allMaps.flatMap (fun N => mcAvoidDirPlanes3 Qa (N (gv v) - Qa)))) ++
        (prevTris.flatMap (fun τ =>
          let sv := sqSideVerts m τ.1 τ.2
          allMaps.flatMap (fun N =>
            mcAvoidLineFromPtPlanes3 Qa (N (gv sv.1)) (N (gv sv.2) - N (gv sv.1))))))
    let avoid := avoid₁ ++ avoid₂ ++ avoid₃ ++ avoid₄
    have in_av1 : ∀ {p}, p ∈ avoid₁ → p ∈ avoid :=
      fun hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
    have in_av2 : ∀ {p}, p ∈ avoid₂ → p ∈ avoid :=
      fun hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
    have in_av3 : ∀ {p}, p ∈ avoid₃ → p ∈ avoid :=
      fun hp => List.mem_append_left _ (List.mem_append_right _ hp)
    have in_av4 : ∀ {p}, p ∈ avoid₄ → p ∈ avoid :=
      fun hp => List.mem_append_right _ hp
    obtain ⟨pt, hptBox, hptAvoid⟩ := hAvoid.2.2 x₀ ρ_gp avoid hρ_pos
    let gv' : GridVert m → R3 := fun u => if u = u₀ then pt else gv u
    have hgv'_u₀ : gv' u₀ = pt := by simp only [gv', ↓reduceIte]
    have hgv'_old : ∀ v : GridVert m, mcVertRank m v < r → gv' v = gv v := by
      intro v hv
      have hne : v ≠ u₀ := fun hEq => by rw [hEq] at hv; exact Nat.ne_of_lt hv hr
      simp only [gv', hne, ↓reduceIte]
    have hLtSplit : ∀ u : GridVert m, mcVertRank m u < r + 1 ↔ (mcVertRank m u < r ∨ u₀ = u) := by
      intro u
      constructor
      · intro hlt
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_r | heq_r
        · exact Or.inl hlt_r
        · exact Or.inr (hRankInj (hr.trans heq_r.symm))
      · rintro (hlt_r | rfl)
        · exact Nat.lt_succ_of_lt hlt_r
        · omega
    have hu₀_not_bdry : ¬ isGridBdryVert m u₀ := (hStageProps u₀).2.2.1.mp hs2
    have hValid_gv' : ∀ u : GridVert m, mcVertRank m u < r + 1 → IsValidGridVertPt m ρ_gp u (gv' u) := by
      intro u hu
      rcases (hLtSplit u).mp hu with hlt | rfl
      · rw [hgv'_old u hlt]; exact hP1 u hlt
      · rw [hgv'_u₀]
        refine ⟨hptBox, ?_, ?_, ?_, ?_⟩
        · intro h; exact absurd (Or.inl h) hu₀_not_bdry
        · intro h; exact absurd (Or.inr (Or.inl h)) hu₀_not_bdry
        · intro h; exact absurd (Or.inr (Or.inr (Or.inl h))) hu₀_not_bdry
        · intro h; exact absurd (Or.inr (Or.inr (Or.inr h))) hu₀_not_bdry
    have hEdgeSplit : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        let sv := sqSideVerts m τ.1 τ.2
        mcVertRank m sv.1 < r + 1 → mcVertRank m sv.2 < r + 1 →
        (τ ∈ prevTris ∧ mcVertRank m sv.1 < r ∧ mcVertRank m sv.2 < r) ∨
        (sv.1 = u₀ ∧ sv.2 ∈ prevNbrs ∧ mcVertRank m sv.2 < r) ∨
        (sv.2 = u₀ ∧ sv.1 ∈ prevNbrs ∧ mcVertRank m sv.1 < r) := by
      intro τ; dsimp only; intro h1 h2
      let sv := sqSideVerts m τ.1 τ.2
      obtain ⟨hadj12, hadj21, hne12⟩ := hSqAdj τ
      rcases (hLtSplit sv.1).mp h1 with h1_lt | h1_eq
      · rcases (hLtSplit sv.2).mp h2 with h2_lt | h2_eq
        · refine Or.inl ⟨?_, h1_lt, h2_lt⟩
          simp only [prevTris, List.mem_filter, decide_eq_true_eq]
          exact ⟨hAllTris τ, h1_lt, h2_lt⟩
        · refine Or.inr (Or.inr ⟨h2_eq.symm, ?_, h1_lt⟩)
          simp only [prevNbrs, prevVerts, List.mem_filter, decide_eq_true_eq]
          exact ⟨⟨hAllVerts sv.1, h1_lt⟩, h2_eq ▸ hadj12⟩
      · rcases (hLtSplit sv.2).mp h2 with h2_lt | h2_eq
        · refine Or.inr (Or.inl ⟨h1_eq.symm, ?_, h2_lt⟩)
          simp only [prevNbrs, prevVerts, List.mem_filter, decide_eq_true_eq]
          exact ⟨⟨hAllVerts sv.2, h2_lt⟩, h1_eq ▸ hadj21⟩
        · exact absurd (h1_eq.symm.trans h2_eq) hne12
    refine ⟨gv', hValid_gv', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hnbd h hh
      rcases (hLtSplit u).mp hu with hlt | rfl
      · rw [hgv'_old u hlt]; exact hP2 u hlt hnbd h hh
      · rw [hgv'_u₀]; exact hptAvoid h (in_av1 hh) (hExt₂Nz h hh)
    · intro u hu h_wall hmem hw_prop h hh hncop
      rcases (hLtSplit u).mp hu with hlt | rfl
      · rw [hgv'_old u hlt]; exact hP3 u hlt h_wall hmem hw_prop h hh hncop
      · exact absurd hw_prop (hStageNe1Wall u₀ (by omega) h_wall hmem)
    · intro u hu hx hy h hh hnz2
      rcases (hLtSplit u).mp hu with hlt | rfl
      · rw [hgv'_old u hlt]; exact hP4 u hlt hx hy h hh hnz2
      · exfalso
        rcases hx with hx0 | hx2m
        · exact hu₀_not_bdry (Or.inl hx0)
        · exact hu₀_not_bdry (Or.inr (Or.inl hx2m))
    · intro τ; dsimp only; intro h1 h2
      let sv := sqSideVerts m τ.1 τ.2
      have hNe0 : gv' sv.2 - gv' sv.1 ≠ 0 :=
        hAdjPtNe sv.1 sv.2 (gv' sv.1) (gv' sv.2) (hSqAdj τ).1
          (hValid_gv' sv.1 h1) (hValid_gv' sv.2 h2)
      refine ⟨hNe0, fun hNB h hh => ?_⟩
      have hNbrInNe : ∀ a ∈ prevNbrs, inner ℝ h.1 pt ≠ inner ℝ h.1 (gv a) := by
        intro a ha_mem
        have hp_mem : (h.1, inner ℝ h.1 (gv a)) ∈ avoid := by
          apply in_av4
          rw [List.mem_flatMap]
          refine ⟨a, ha_mem, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
          exact List.mem_map.mpr ⟨h, hh, rfl⟩
        exact hptAvoid _ hp_mem (hExt₂Nz h hh)
      rcases hEdgeSplit τ h1 h2 with ⟨_, h1_lt, h2_lt⟩ | ⟨h1_eq, ha_mem, h2_lt⟩ | ⟨h2_eq, ha_mem, h1_lt⟩
      · change inner ℝ h.1 (gv' sv.2 - gv' sv.1) ≠ 0
        rw [hgv'_old sv.1 h1_lt, hgv'_old sv.2 h2_lt]
        exact (hP5 τ h1_lt h2_lt).2 hNB h hh
      · change inner ℝ h.1 (gv' sv.2 - gv' sv.1) ≠ 0
        rw [h1_eq, hgv'_u₀, hgv'_old sv.2 h2_lt, inner_sub_right]
        exact sub_ne_zero.mpr (hNbrInNe sv.2 ha_mem).symm
      · change inner ℝ h.1 (gv' sv.2 - gv' sv.1) ≠ 0
        rw [h2_eq, hgv'_u₀, hgv'_old sv.1 h1_lt, inner_sub_right]
        exact sub_ne_zero.mpr (hNbrInNe sv.1 ha_mem)
    · intro M hM
      refine ⟨?_, ?_⟩
      · intro u v hu hv huv
        rcases (hLtSplit u).mp hu with hu_lt | rfl
        · rcases (hLtSplit v).mp hv with hv_lt | rfl
          · rw [hgv'_old u hu_lt, hgv'_old v hv_lt]
            exact (hP6 M hM).1 u v hu_lt hv_lt huv
          · rw [hgv'_old u hu_lt, hgv'_u₀]
            obtain ⟨M_inv, hMinv_mem, hLeft, _⟩ := (hMapInv M hM).2
            intro hEq
            have hptEq : pt = M_inv (gv u) := by
              calc pt = M_inv (M pt) := (hLeft pt).symm
                _ = M_inv (gv u) := by rw [← hEq]
            have hu_mem : u ∈ prevVerts := by
              simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
              exact ⟨hAllVerts u, hu_lt⟩
            have hp_mem : mcAvoidPtPlane3 (M_inv (gv u)) ∈ avoid := by
              apply in_av2
              rw [List.mem_flatMap]
              exact ⟨u, hu_mem, List.mem_map.mpr ⟨M_inv, hMinv_mem, rfl⟩⟩
            exact (hPtGad (M_inv (gv u)) pt).2.2.2
              (hptAvoid _ hp_mem (hPtGad (M_inv (gv u)) pt).1) hptEq
        · rcases (hLtSplit v).mp hv with hv_lt | rfl
          · rw [hgv'_u₀, hgv'_old v hv_lt]
            have hv_mem : v ∈ prevVerts := by
              simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
              exact ⟨hAllVerts v, hv_lt⟩
            have hp_mem : mcAvoidPtPlane3 (M (gv v)) ∈ avoid := by
              apply in_av2
              rw [List.mem_flatMap]
              exact ⟨v, hv_mem, List.mem_map.mpr ⟨M, hM, rfl⟩⟩
            exact (hPtGad (M (gv v)) pt).2.2.2
              (hptAvoid _ hp_mem (hPtGad (M (gv v)) pt).1)
          · exact absurd rfl huv
      · intro w τ; dsimp only; intro hw h1 h2 hw_not
        let sv := sqSideVerts m τ.1 τ.2
        rcases hEdgeSplit τ h1 h2 with ⟨hτ_mem, h1_lt, h2_lt⟩ | ⟨h1_eq, ha_mem, h2_lt⟩ | ⟨h2_eq, ha_mem, h1_lt⟩
        · rcases (hLtSplit w).mp hw with hw_lt | rfl
          · change crossR3 (M (gv' w) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
            rw [hgv'_old w hw_lt, hgv'_old sv.1 h1_lt, hgv'_old sv.2 h2_lt]
            exact (hP6 M hM).2 w τ hw_lt h1_lt h2_lt hw_not
          · change crossR3 (M (gv' u₀) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
            rw [hgv'_u₀, hgv'_old sv.1 h1_lt, hgv'_old sv.2 h2_lt]
            obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
            have hd : gv sv.2 - gv sv.1 ≠ 0 := (hP5 τ h1_lt h2_lt).1
            have hd_inv : M_inv (gv sv.2) - M_inv (gv sv.1) ≠ 0 :=
              (hAffGad M_inv M hRight hLeft).1 (gv sv.1) (gv sv.2) hd
            have hCr_inv : crossR3 (pt - M_inv (gv sv.1)) (M_inv (gv sv.2) - M_inv (gv sv.1)) ≠ 0 := by
              refine hAvoidDir (M_inv (gv sv.1)) (M_inv (gv sv.2) - M_inv (gv sv.1)) pt hd_inv ?_
              intro p hp hpnz
              refine hptAvoid p (in_av3 ?_) hpnz
              rw [List.mem_flatMap]
              exact ⟨τ, hτ_mem, List.mem_flatMap.mpr ⟨M_inv, hMinv_mem, hp⟩⟩
            exact ((hAffGad M M_inv hLeft hRight).2.1 pt (gv sv.1) (gv sv.2) hd).mpr hCr_inv
        · have hw_ne_u₀ : u₀ ≠ w := fun hEq => hw_not (Or.inl (hEq.symm.trans h1_eq.symm))
          have hw_lt : mcVertRank m w < r := ((hLtSplit w).mp hw).resolve_right hw_ne_u₀
          have hw_ne_a : w ≠ sv.2 := fun hEq => hw_not (Or.inr hEq)
          have hd_wa : M (gv w) - gv sv.2 ≠ 0 :=
            sub_ne_zero.mpr ((hP6 M hM).1 sv.2 w h2_lt hw_lt hw_ne_a.symm).symm
          have hw_mem : w ∈ prevVerts := by
            simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
            exact ⟨hAllVerts w, hw_lt⟩
          have hCr_raw : crossR3 (pt - gv sv.2) (M (gv w) - gv sv.2) ≠ 0 := by
            refine hAvoidDir (gv sv.2) (M (gv w) - gv sv.2) pt hd_wa ?_
            intro p hp hpnz
            refine hptAvoid p (in_av4 ?_) hpnz
            rw [List.mem_flatMap]
            refine ⟨sv.2, ha_mem, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
            rw [List.mem_flatMap]
            exact ⟨w, hw_mem, List.mem_flatMap.mpr ⟨M, hM, hp⟩⟩
          change crossR3 (M (gv' w) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
          rw [hgv'_old w hw_lt, h1_eq, hgv'_u₀, hgv'_old sv.2 h2_lt]
          have h1' : crossR3 (M (gv w) - gv sv.2) (pt - gv sv.2) ≠ 0 :=
            (hCrGad (gv sv.2) pt (M (gv w)) 0).2.1.mpr hCr_raw
          have h2' : crossR3 (gv sv.2 - pt) (M (gv w) - pt) ≠ 0 :=
            (hCrGad pt (gv sv.2) (M (gv w)) 0).1.mp h1'
          exact (hCrGad pt (gv sv.2) (M (gv w)) 0).2.1.mpr h2'
        · have hw_ne_u₀ : u₀ ≠ w := fun hEq => hw_not (Or.inr (hEq.symm.trans h2_eq.symm))
          have hw_lt : mcVertRank m w < r := ((hLtSplit w).mp hw).resolve_right hw_ne_u₀
          have hw_ne_a : w ≠ sv.1 := fun hEq => hw_not (Or.inl hEq)
          have hd_wa : M (gv w) - gv sv.1 ≠ 0 :=
            sub_ne_zero.mpr ((hP6 M hM).1 sv.1 w h1_lt hw_lt hw_ne_a.symm).symm
          have hw_mem : w ∈ prevVerts := by
            simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
            exact ⟨hAllVerts w, hw_lt⟩
          have hCr_raw : crossR3 (pt - gv sv.1) (M (gv w) - gv sv.1) ≠ 0 := by
            refine hAvoidDir (gv sv.1) (M (gv w) - gv sv.1) pt hd_wa ?_
            intro p hp hpnz
            refine hptAvoid p (in_av4 ?_) hpnz
            rw [List.mem_flatMap]
            refine ⟨sv.1, ha_mem, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
            rw [List.mem_flatMap]
            exact ⟨w, hw_mem, List.mem_flatMap.mpr ⟨M, hM, hp⟩⟩
          change crossR3 (M (gv' w) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
          rw [hgv'_old w hw_lt, h2_eq, hgv'_u₀, hgv'_old sv.1 h1_lt]
          exact (hCrGad (gv sv.1) pt (M (gv w)) 0).2.1.mpr hCr_raw
    · have hNewOld : ∀ (τ_new τ_old : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
          (N : R3 →ᵃ[ℝ] R3),
          N ∈ allMaps →
          let sv_n := sqSideVerts m τ_new.1 τ_new.2
          let sv_o := sqSideVerts m τ_old.1 τ_old.2
          ((sv_n.1 = u₀ ∧ sv_n.2 ∈ prevNbrs ∧ mcVertRank m sv_n.2 < r) ∨
           (sv_n.2 = u₀ ∧ sv_n.1 ∈ prevNbrs ∧ mcVertRank m sv_n.1 < r)) →
          τ_old ∈ prevTris →
          mcVertRank m sv_o.1 < r → mcVertRank m sv_o.2 < r →
          Disjoint ({sv_n.1, sv_n.2} : Set (GridVert m)) {sv_o.1, sv_o.2} →
          ¬ isBdryCrossTri m τ_new ∧
          crossR3 (gv' sv_n.2 - gv' sv_n.1) (N (gv sv_o.2) - N (gv sv_o.1)) ≠ 0 ∧
          (∀ s t : ℝ,
            gv' sv_n.1 + s • (gv' sv_n.2 - gv' sv_n.1) ≠
            N (gv sv_o.1) + t • (N (gv sv_o.2) - N (gv sv_o.1))) := by
        intro τ_new τ_old N hN; dsimp only; intro hNewCases hτo_mem ho1_lt ho2_lt hDisj
        let sv_n := sqSideVerts m τ_new.1 τ_new.2
        let sv_o := sqSideVerts m τ_old.1 τ_old.2
        obtain ⟨N_inv, hNinv_mem, hNLeft, hNRight⟩ := (hMapInv N hN).2
        let pL := N (gv sv_o.1)
        let dL := N (gv sv_o.2) - N (gv sv_o.1)
        have hd_o : gv sv_o.2 - gv sv_o.1 ≠ 0 := (hP5 τ_old ho1_lt ho2_lt).1
        have hdL : dL ≠ 0 := (hAffGad N N_inv hNLeft hNRight).1 (gv sv_o.1) (gv sv_o.2) hd_o
        have hCoreNbr : ∀ a : GridVert m, a ∈ prevNbrs → mcVertRank m a < r →
            a ∉ ({sv_o.1, sv_o.2} : Set (GridVert m)) →
            crossR3 (pt - gv a) dL ≠ 0 ∧
            (∀ s t : ℝ, gv a + s • (pt - gv a) ≠ pL + t • dL) := by
          intro a ha_mem ha_lt ha_not
          have hSubAvoid : ∀ p ∈ mcAvoidLineFromPtPlanes3 (gv a) pL dL,
              p.1 ≠ 0 → inner ℝ p.1 pt ≠ p.2 := by
            intro p hp hpnz
            refine hptAvoid p (in_av4 ?_) hpnz
            rw [List.mem_flatMap]
            refine ⟨a, ha_mem, List.mem_append_right _ ?_⟩
            rw [List.mem_flatMap]
            exact ⟨τ_old, hτo_mem, List.mem_flatMap.mpr ⟨N, hN, hp⟩⟩
          have hCrDir : crossR3 (pt - gv a) dL ≠ 0 :=
            hAvoidDir (gv a) dL pt hdL (fun p hp hpnz =>
              hSubAvoid p (List.mem_cons_of_mem _ hp) hpnz)
          have hCrInv : crossR3 (N_inv (gv a) - gv sv_o.1) (gv sv_o.2 - gv sv_o.1) ≠ 0 :=
            (hP6 N_inv hNinv_mem).2 a τ_old ha_lt ho1_lt ho2_lt ha_not
          have hCrFwd : crossR3 (gv a - pL) dL ≠ 0 :=
            ((hAffGad N_inv N hNRight hNLeft).2.1 (gv a) (gv sv_o.1) (gv sv_o.2) hd_o).mp hCrInv
          have hCrLine : crossR3 dL (gv a - pL) ≠ 0 :=
            (hCrGad (N (gv sv_o.1)) (N (gv sv_o.2)) (gv a) 0).2.1.mp hCrFwd
          exact ⟨hCrDir, hAvoidLine (gv a) pL dL pt hdL hCrLine hSubAvoid⟩
        rcases hNewCases with ⟨hn1_eq, ha_mem, hn2_lt⟩ | ⟨hn2_eq, ha_mem, hn1_lt⟩
        · have hNB : ¬ isBdryCrossTri m τ_new := by
            intro hB
            have hlt2 := ((hBdryTri τ_new).1.mp hB).1
            rw [hn1_eq, hs2] at hlt2; omega
          have ha_not : sv_n.2 ∉ ({sv_o.1, sv_o.2} : Set (GridVert m)) :=
            Set.disjoint_left.mp hDisj (Or.inr rfl)
          obtain ⟨hCrDir, hSkew⟩ := hCoreNbr sv_n.2 ha_mem hn2_lt ha_not
          refine ⟨hNB, ?_, ?_⟩
          · rw [hn1_eq, hgv'_u₀, hgv'_old sv_n.2 hn2_lt]
            exact (hCrGad (gv sv_n.2) pt 0 dL).2.2.1.mpr hCrDir
          · intro s t hEq
            rw [hn1_eq, hgv'_u₀, hgv'_old sv_n.2 hn2_lt] at hEq
            obtain ⟨s', hs'⟩ := ((hCrGad (gv sv_n.2) pt 0 0).2.2.2.2.1 (pL + t • dL)).mp ⟨s, hEq.symm⟩
            exact hSkew s' t hs'.symm
        · have hNB : ¬ isBdryCrossTri m τ_new := by
            intro hB
            have hlt2 := ((hBdryTri τ_new).1.mp hB).2
            rw [hn2_eq, hs2] at hlt2; omega
          have ha_not : sv_n.1 ∉ ({sv_o.1, sv_o.2} : Set (GridVert m)) :=
            Set.disjoint_left.mp hDisj (Or.inl rfl)
          obtain ⟨hCrDir, hSkew⟩ := hCoreNbr sv_n.1 ha_mem hn1_lt ha_not
          refine ⟨hNB, ?_, ?_⟩
          · rw [hn2_eq, hgv'_u₀, hgv'_old sv_n.1 hn1_lt]
            exact hCrDir
          · intro s t
            rw [hn2_eq, hgv'_u₀, hgv'_old sv_n.1 hn1_lt]
            exact hSkew s t
      intro τ₁ τ₂; dsimp only; intro h1a h1b h2a h2b hDisj M hM
      let sv₁ := sqSideVerts m τ₁.1 τ₁.2
      let sv₂ := sqSideVerts m τ₂.1 τ₂.2
      rcases hEdgeSplit τ₁ h1a h1b with ⟨hτ1_mem, h1a_lt, h1b_lt⟩ | hNew1 | hNew1
      · rcases hEdgeSplit τ₂ h2a h2b with ⟨_, h2a_lt, h2b_lt⟩ | hNew2 | hNew2
        · change crossR3 (gv' sv₁.2 - gv' sv₁.1) (M (gv' sv₂.2) - M (gv' sv₂.1)) ≠ 0 ∧ _
          rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt,
              hgv'_old sv₂.1 h2a_lt, hgv'_old sv₂.2 h2b_lt]
          exact hP7 τ₁ τ₂ h1a_lt h1b_lt h2a_lt h2b_lt hDisj M hM
        · obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
          obtain ⟨hNB2, hCrRev, hSkewRev⟩ :=
            hNewOld τ₂ τ₁ M_inv hMinv_mem (Or.inl hNew2) hτ1_mem h1a_lt h1b_lt hDisj.symm
          have hd₁ : gv' sv₁.2 - gv' sv₁.1 ≠ 0 := by
            rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]; exact (hP5 τ₁ h1a_lt h1b_lt).1
          have hd₂ : gv' sv₂.2 - gv' sv₂.1 ≠ 0 :=
            hAdjPtNe sv₂.1 sv₂.2 (gv' sv₂.1) (gv' sv₂.2) (hSqAdj τ₂).1
              (hValid_gv' sv₂.1 h2a) (hValid_gv' sv₂.2 h2b)
          have hCrRev' : crossR3 (gv' sv₂.2 - gv' sv₂.1) (M_inv (gv' sv₁.2) - M_inv (gv' sv₁.1)) ≠ 0 := by
            rwa [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          have hSkewRev' : ∀ s t : ℝ,
              gv' sv₂.1 + s • (gv' sv₂.2 - gv' sv₂.1) ≠
              M_inv (gv' sv₁.1) + t • (M_inv (gv' sv₁.2) - M_inv (gv' sv₁.1)) := by
            rwa [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          refine ⟨((hAffGad M M_inv hLeft hRight).2.2.1 _ _ _ _ hd₁ hd₂).mpr hCrRev',
            fun _ => ((hAffGad M M_inv hLeft hRight).2.2.2.1 _ _ _ _).mpr hSkewRev',
            fun _ hb₂ => absurd hb₂ hNB2⟩
        · obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
          obtain ⟨hNB2, hCrRev, hSkewRev⟩ :=
            hNewOld τ₂ τ₁ M_inv hMinv_mem (Or.inr hNew2) hτ1_mem h1a_lt h1b_lt hDisj.symm
          have hd₁ : gv' sv₁.2 - gv' sv₁.1 ≠ 0 := by
            rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]; exact (hP5 τ₁ h1a_lt h1b_lt).1
          have hd₂ : gv' sv₂.2 - gv' sv₂.1 ≠ 0 :=
            hAdjPtNe sv₂.1 sv₂.2 (gv' sv₂.1) (gv' sv₂.2) (hSqAdj τ₂).1
              (hValid_gv' sv₂.1 h2a) (hValid_gv' sv₂.2 h2b)
          have hCrRev' : crossR3 (gv' sv₂.2 - gv' sv₂.1) (M_inv (gv' sv₁.2) - M_inv (gv' sv₁.1)) ≠ 0 := by
            rwa [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          have hSkewRev' : ∀ s t : ℝ,
              gv' sv₂.1 + s • (gv' sv₂.2 - gv' sv₂.1) ≠
              M_inv (gv' sv₁.1) + t • (M_inv (gv' sv₁.2) - M_inv (gv' sv₁.1)) := by
            rwa [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          refine ⟨((hAffGad M M_inv hLeft hRight).2.2.1 _ _ _ _ hd₁ hd₂).mpr hCrRev',
            fun _ => ((hAffGad M M_inv hLeft hRight).2.2.2.1 _ _ _ _).mpr hSkewRev',
            fun _ hb₂ => absurd hb₂ hNB2⟩
      · rcases hEdgeSplit τ₂ h2a h2b with ⟨hτ2_mem, h2a_lt, h2b_lt⟩ | ⟨h2_eq, _, _⟩ | ⟨h2_eq, _, _⟩
        · obtain ⟨hNB1, hCr, hSkew⟩ :=
            hNewOld τ₁ τ₂ M hM (Or.inl hNew1) hτ2_mem h2a_lt h2b_lt hDisj
          change crossR3 (gv' sv₁.2 - gv' sv₁.1) (M (gv' sv₂.2) - M (gv' sv₂.1)) ≠ 0 ∧ _
          rw [hgv'_old sv₂.1 h2a_lt, hgv'_old sv₂.2 h2b_lt]
          exact ⟨hCr, fun _ => hSkew, fun hb₁ => absurd hb₁ hNB1⟩
        · exfalso
          exact Set.disjoint_left.mp hDisj (Or.inl hNew1.1.symm) (Or.inl h2_eq.symm)
        · exfalso
          exact Set.disjoint_left.mp hDisj (Or.inl hNew1.1.symm) (Or.inr h2_eq.symm)
      · rcases hEdgeSplit τ₂ h2a h2b with ⟨hτ2_mem, h2a_lt, h2b_lt⟩ | ⟨h2_eq, _, _⟩ | ⟨h2_eq, _, _⟩
        · obtain ⟨hNB1, hCr, hSkew⟩ :=
            hNewOld τ₁ τ₂ M hM (Or.inr hNew1) hτ2_mem h2a_lt h2b_lt hDisj
          change crossR3 (gv' sv₁.2 - gv' sv₁.1) (M (gv' sv₂.2) - M (gv' sv₂.1)) ≠ 0 ∧ _
          rw [hgv'_old sv₂.1 h2a_lt, hgv'_old sv₂.2 h2b_lt]
          exact ⟨hCr, fun _ => hSkew, fun hb₁ => absurd hb₁ hNB1⟩
        · exfalso
          exact Set.disjoint_left.mp hDisj (Or.inr hNew1.1.symm) (Or.inl h2_eq.symm)
        · exfalso
          exact Set.disjoint_left.mp hDisj (Or.inr hNew1.1.symm) (Or.inr h2_eq.symm)
  have hS3 : ∀ (m : ℕ) (ρ_gp : ℝ) (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (richPlanes : List (R3 × ℝ)) (allMaps : List (R3 →ᵃ[ℝ] R3))
      (extPlanes₁ extPlanes₂ : List (R3 × ℝ)) (r : ℕ) (u₀ : GridVert m)
      (gv : GridVert m → R3),
      2 ≤ m → 0 < ρ_gp → ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      IsMomentCurveAvoidEngine → MCAlgebraicToolkit →
      IsEnlargedMapPlaneSystem cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂ →
      MCGridRankWallFacts m ρ_gp → MCAffineWallGadgets →
      mcVertRank m u₀ = r → mcVertStage m u₀ = 1 →
      IsPartialGrid1SkeletonGP m ρ_gp allMaps extPlanes₁ extPlanes₂ r gv →
      ∃ gv' : GridVert m → R3,
        IsPartialGrid1SkeletonGP m ρ_gp allMaps extPlanes₁ extPlanes₂ (r + 1) gv' := by
    intro m ρ_gp cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂ r u₀ gv
      hm hρ_pos hρ_le hAvoid hAlg hSys hGrid hGad hr hs1 hPart
    classical
    rcases hGrid with ⟨hAllVerts, hAllTris, hRankInj, _, hStageProps, _, hStage1Mono, hSqAdj, _,
      hBdryTri, _, _, hStage1Wall, hAdjPtNe, _, hStage1PtUniq, hNbrPin⟩
    rcases hGad with ⟨hPtGad, hCrGad, hAffGad, hWallGad⟩
    rcases hAlg with ⟨hPullChar, hCopIff, hLinePlaneHit, _, _, _, _, _⟩
    rcases hSys with ⟨_, _, hMapInv, _, hCubeIn₁, hExt₁In₂, hExt₂Nz, _, hPullCube₁, hPullExt₁₂⟩
    rcases hPart with ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩
    let x₀ := mkCubePt (gridVertNom2D m u₀) 0
    let pinAx := mcOpenSidePinAx m u₀
    let ε := mcOpenSideSign m u₀
    let h_wall₀ := mcOpenSideWall m u₀
    obtain ⟨hPinCases, hεCases, hx₀_pin, hWall₀_cube, hWall₀_nz, hWall₀_z0,
      hWall₀_in, hWall₀_abs, hPinImpl, hWall₀_uniqNom⟩ := hStage1Wall u₀ hs1
    let prevVerts := (mcAllGridVerts m).filter (fun v => decide (mcVertRank m v < r))
    let prevTris := (allCrossTriIndices m).filter (fun τ =>
      let sv := sqSideVerts m τ.1 τ.2
      decide (mcVertRank m sv.1 < r ∧ mcVertRank m sv.2 < r))
    let prevNbrs := prevVerts.filter (fun a => decide (mcIsAdjGridVert m a u₀))
    let avoid₁ : List (R3 × ℝ) := extPlanes₂
    let avoid₂ : List (R3 × ℝ) :=
      prevVerts.flatMap (fun v => allMaps.map (fun N => mcAvoidPtPlane3 (N (gv v))))
    let avoid₃ : List (R3 × ℝ) :=
      prevTris.flatMap (fun τ =>
        let sv := sqSideVerts m τ.1 τ.2
        allMaps.flatMap (fun N =>
          mcWallAvoidLinePlanes3 h_wall₀ (N (gv sv.1)) (N (gv sv.2) - N (gv sv.1))))
    let avoid₄ : List (R3 × ℝ) :=
      prevNbrs.flatMap (fun a =>
        let Qa := gv a
        [mcAvoidPtPlane3 Qa] ++
        (prevVerts.flatMap (fun v =>
          allMaps.map (fun N => mcWallAvoidDirPlane3 h_wall₀ Qa (N (gv v) - Qa)))) ++
        (prevTris.flatMap (fun τ =>
          let sv := sqSideVerts m τ.1 τ.2
          let Pa := gv sv.1
          let Pb := gv sv.2
          allMaps.flatMap (fun N =>
            let duN := N Pb - N Pa
            [mcWallAvoidDirPlane3 h_wall₀ Qa duN] ++
            extPlanes₂.flatMap (fun g =>
              let Z_fwd := mcLinePlaneHit (N Pa) duN g
              let Z_bwd := N (mcLinePlaneHit Pa (Pb - Pa) g)
              [mcWallAvoidDirPlane3 h_wall₀ Qa (Z_fwd - Qa),
               mcWallAvoidDirPlane3 h_wall₀ Qa (Z_bwd - Qa)])))))
    let avoid := avoid₁ ++ avoid₂ ++ avoid₃ ++ avoid₄
    have in_av1 : ∀ {p}, p ∈ avoid₁ → p ∈ avoid :=
      fun hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
    have in_av2 : ∀ {p}, p ∈ avoid₂ → p ∈ avoid :=
      fun hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
    have in_av3 : ∀ {p}, p ∈ avoid₃ → p ∈ avoid :=
      fun hp => List.mem_append_left _ (List.mem_append_right _ hp)
    have in_av4 : ∀ {p}, p ∈ avoid₄ → p ∈ avoid :=
      fun hp => List.mem_append_right _ hp
    obtain ⟨pt, hpt_pin_raw, hptBox, hptAvoid⟩ := hAvoid.2.1 x₀ pinAx ρ_gp avoid hρ_pos
    have hpt_pin : pt pinAx = ε := hpt_pin_raw.trans hx₀_pin
    obtain ⟨hWallPlaneGad, hWallDirGad, hWallLineGad⟩ :=
      hWallGad pinAx ε pt hPinCases hεCases hpt_pin
    let gv' : GridVert m → R3 := fun u => if u = u₀ then pt else gv u
    have hgv'_u₀ : gv' u₀ = pt := by simp only [gv', ↓reduceIte]
    have hgv'_old : ∀ v : GridVert m, mcVertRank m v < r → gv' v = gv v := by
      intro v hv
      have hne : v ≠ u₀ := fun hEq => by rw [hEq] at hv; exact Nat.ne_of_lt hv hr
      simp only [gv', hne, ↓reduceIte]
    have hLtSplit : ∀ u : GridVert m, mcVertRank m u < r + 1 ↔ (mcVertRank m u < r ∨ u₀ = u) := by
      intro u
      constructor
      · intro hlt
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_r | heq_r
        · exact Or.inl hlt_r
        · exact Or.inr (hRankInj (hr.trans heq_r.symm))
      · rintro (hlt_r | rfl)
        · exact Nat.lt_succ_of_lt hlt_r
        · omega
    have hAllLt2 : ∀ u : GridVert m, mcVertRank m u < r + 1 → mcVertStage m u < 2 := by
      intro u hu
      rcases (hLtSplit u).mp hu with hlt | rfl
      · exact hStage1Mono u₀ u hs1 (hr.symm ▸ hlt)
      · omega
    have hAllBdryTri : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        mcVertRank m (sqSideVerts m τ.1 τ.2).1 < r + 1 →
        mcVertRank m (sqSideVerts m τ.1 τ.2).2 < r + 1 →
        isBdryCrossTri m τ :=
      fun τ h1 h2 => (hBdryTri τ).1.mpr ⟨hAllLt2 _ h1, hAllLt2 _ h2⟩
    have hValid_gv' : ∀ u : GridVert m, mcVertRank m u < r + 1 → IsValidGridVertPt m ρ_gp u (gv' u) := by
      intro u hu
      rcases (hLtSplit u).mp hu with hlt | rfl
      · rw [hgv'_old u hlt]; exact hP1 u hlt
      · rw [hgv'_u₀]
        obtain ⟨hp00, hp2m0, hp01, hp2m1⟩ := hPinImpl pt hpt_pin
        exact ⟨hptBox, hp00, hp2m0, hp01, hp2m1⟩
    have hEdgeSplit : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        let sv := sqSideVerts m τ.1 τ.2
        mcVertRank m sv.1 < r + 1 → mcVertRank m sv.2 < r + 1 →
        (τ ∈ prevTris ∧ mcVertRank m sv.1 < r ∧ mcVertRank m sv.2 < r) ∨
        (sv.1 = u₀ ∧ sv.2 ∈ prevNbrs ∧ mcVertRank m sv.2 < r) ∨
        (sv.2 = u₀ ∧ sv.1 ∈ prevNbrs ∧ mcVertRank m sv.1 < r) := by
      intro τ; dsimp only; intro h1 h2
      let sv := sqSideVerts m τ.1 τ.2
      obtain ⟨hadj12, hadj21, hne12⟩ := hSqAdj τ
      rcases (hLtSplit sv.1).mp h1 with h1_lt | h1_eq
      · rcases (hLtSplit sv.2).mp h2 with h2_lt | h2_eq
        · refine Or.inl ⟨?_, h1_lt, h2_lt⟩
          simp only [prevTris, List.mem_filter, decide_eq_true_eq]
          exact ⟨hAllTris τ, h1_lt, h2_lt⟩
        · refine Or.inr (Or.inr ⟨h2_eq.symm, ?_, h1_lt⟩)
          simp only [prevNbrs, prevVerts, List.mem_filter, decide_eq_true_eq]
          exact ⟨⟨hAllVerts sv.1, h1_lt⟩, h2_eq ▸ hadj12⟩
      · rcases (hLtSplit sv.2).mp h2 with h2_lt | h2_eq
        · refine Or.inr (Or.inl ⟨h1_eq.symm, ?_, h2_lt⟩)
          simp only [prevNbrs, prevVerts, List.mem_filter, decide_eq_true_eq]
          exact ⟨⟨hAllVerts sv.2, h2_lt⟩, h1_eq ▸ hadj21⟩
        · exact absurd (h1_eq.symm.trans h2_eq) hne12
    have hNbrProps : ∀ a : GridVert m, a ∈ prevNbrs →
        mcVertRank m a < r ∧ (gv a) pinAx = ε ∧ inner ℝ h_wall₀.1 (gv a) = 1 ∧ pt ≠ gv a := by
      intro a ha_mem
      have ha_filt : (a ∈ mcAllGridVerts m ∧ mcVertRank m a < r) ∧ mcIsAdjGridVert m a u₀ := by
        simpa only [prevNbrs, prevVerts, List.mem_filter, decide_eq_true_eq] using ha_mem
      have ha_lt : mcVertRank m a < r := ha_filt.1.2
      have ha_s_lt2 : mcVertStage m a < 2 := hStage1Mono u₀ a hs1 (hr.symm ▸ ha_lt)
      obtain ⟨ha_pin, ha_in1⟩ := hNbrPin u₀ a (gv a) hs1 ha_s_lt2 ha_filt.2 (hP1 a ha_lt)
      have hpt_ne : pt ≠ gv a := by
        have hp_mem : mcAvoidPtPlane3 (gv a) ∈ avoid := by
          apply in_av4
          rw [List.mem_flatMap]
          exact ⟨a, ha_mem, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)⟩
        exact (hPtGad (gv a) pt).2.2.2
          (hptAvoid _ hp_mem ((hPtGad (gv a) pt).2.2.1 pinAx hPinCases))
      exact ⟨ha_lt, ha_pin, ha_in1, hpt_ne⟩
    have hAffLine : ∀ (f : R3 →ᵃ[ℝ] R3) (A B : R3) (s : ℝ),
        f (A + s • (B - A)) = f A + s • (f B - f A) := by
      intro f A B s
      have h1 : f.linear ((A + s • (B - A)) - A) = f (A + s • (B - A)) - f A := by
        simpa only [vsub_eq_sub] using f.linear_apply_vsub (A + s • (B - A)) A
      have h2 : f.linear (B - A) = f B - f A := by
        simpa only [vsub_eq_sub] using f.linear_apply_vsub B A
      rw [add_sub_cancel_left, LinearMap.map_smul, h2] at h1
      exact eq_add_of_sub_eq' h1.symm
    refine ⟨gv', hValid_gv', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hnbd
      exact absurd ((hStageProps u).2.2.2.mp (hAllLt2 u hu)) hnbd
    · intro u hu h_wall hmem hw_prop h hh hncop
      rcases (hLtSplit u).mp hu with hlt | rfl
      · rw [hgv'_old u hlt]; exact hP3 u hlt h_wall hmem hw_prop h hh hncop
      · rw [hgv'_u₀]
        have hw_eq : h_wall = h_wall₀ := hWall₀_uniqNom h_wall hmem hw_prop.1 hw_prop.2.1
        rw [hw_eq] at hncop
        exact hWallPlaneGad h hncop (hptAvoid h (in_av1 hh))
    · intro u hu hx hy h hh hnz2
      rcases (hLtSplit u).mp hu with hlt | rfl
      · rw [hgv'_old u hlt]; exact hP4 u hlt hx hy h hh hnz2
      · exfalso
        have hs0 := (hStageProps u₀).2.1.mpr ⟨hx, hy⟩
        omega
    · intro τ; dsimp only; intro h1 h2
      refine ⟨hAdjPtNe _ _ _ _ (hSqAdj τ).1 (hValid_gv' _ h1) (hValid_gv' _ h2),
        fun hNB => absurd (hAllBdryTri τ h1 h2) hNB⟩
    · intro M hM
      refine ⟨?_, ?_⟩
      · intro u v hu hv huv
        rcases (hLtSplit u).mp hu with hu_lt | rfl
        · rcases (hLtSplit v).mp hv with hv_lt | rfl
          · rw [hgv'_old u hu_lt, hgv'_old v hv_lt]
            exact (hP6 M hM).1 u v hu_lt hv_lt huv
          · rw [hgv'_old u hu_lt, hgv'_u₀]
            obtain ⟨M_inv, hMinv_mem, hLeft, _⟩ := (hMapInv M hM).2
            intro hEq
            have hptEq : pt = M_inv (gv u) := by
              calc pt = M_inv (M pt) := (hLeft pt).symm
                _ = M_inv (gv u) := by rw [← hEq]
            have hu_mem : u ∈ prevVerts := by
              simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
              exact ⟨hAllVerts u, hu_lt⟩
            have hp_mem : mcAvoidPtPlane3 (M_inv (gv u)) ∈ avoid := by
              apply in_av2
              rw [List.mem_flatMap]
              exact ⟨u, hu_mem, List.mem_map.mpr ⟨M_inv, hMinv_mem, rfl⟩⟩
            exact (hPtGad (M_inv (gv u)) pt).2.2.2
              (hptAvoid _ hp_mem ((hPtGad (M_inv (gv u)) pt).2.2.1 pinAx hPinCases)) hptEq
        · rcases (hLtSplit v).mp hv with hv_lt | rfl
          · rw [hgv'_u₀, hgv'_old v hv_lt]
            have hv_mem : v ∈ prevVerts := by
              simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
              exact ⟨hAllVerts v, hv_lt⟩
            have hp_mem : mcAvoidPtPlane3 (M (gv v)) ∈ avoid := by
              apply in_av2
              rw [List.mem_flatMap]
              exact ⟨v, hv_mem, List.mem_map.mpr ⟨M, hM, rfl⟩⟩
            exact (hPtGad (M (gv v)) pt).2.2.2
              (hptAvoid _ hp_mem ((hPtGad (M (gv v)) pt).2.2.1 pinAx hPinCases))
          · exact absurd rfl huv
      · intro w τ; dsimp only; intro hw h1 h2 hw_not
        let sv := sqSideVerts m τ.1 τ.2
        rcases hEdgeSplit τ h1 h2 with ⟨hτ_mem, h1_lt, h2_lt⟩ | ⟨h1_eq, ha_mem, h2_lt⟩ | ⟨h2_eq, ha_mem, h1_lt⟩
        · rcases (hLtSplit w).mp hw with hw_lt | rfl
          · change crossR3 (M (gv' w) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
            rw [hgv'_old w hw_lt, hgv'_old sv.1 h1_lt, hgv'_old sv.2 h2_lt]
            exact (hP6 M hM).2 w τ hw_lt h1_lt h2_lt hw_not
          · change crossR3 (M (gv' u₀) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
            rw [hgv'_u₀, hgv'_old sv.1 h1_lt, hgv'_old sv.2 h2_lt]
            obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
            have hd : gv sv.2 - gv sv.1 ≠ 0 := (hP5 τ h1_lt h2_lt).1
            have hd_inv : M_inv (gv sv.2) - M_inv (gv sv.1) ≠ 0 :=
              (hAffGad M_inv M hRight hLeft).1 (gv sv.1) (gv sv.2) hd
            have hCr_inv : crossR3 (pt - M_inv (gv sv.1)) (M_inv (gv sv.2) - M_inv (gv sv.1)) ≠ 0 := by
              refine hWallLineGad (M_inv (gv sv.1)) (M_inv (gv sv.2) - M_inv (gv sv.1)) hd_inv ?_
              intro p hp hExJ
              refine hptAvoid p (in_av3 ?_) hExJ
              rw [List.mem_flatMap]
              exact ⟨τ, hτ_mem, List.mem_flatMap.mpr ⟨M_inv, hMinv_mem, hp⟩⟩
            exact ((hAffGad M M_inv hLeft hRight).2.1 pt (gv sv.1) (gv sv.2) hd).mpr hCr_inv
        · obtain ⟨_, ha_pin, _, hpt_ne⟩ := hNbrProps sv.2 ha_mem
          have hw_ne_u₀ : u₀ ≠ w := fun hEq => hw_not (Or.inl (hEq.symm.trans h1_eq.symm))
          have hw_lt : mcVertRank m w < r := ((hLtSplit w).mp hw).resolve_right hw_ne_u₀
          have hw_ne_a : w ≠ sv.2 := fun hEq => hw_not (Or.inr hEq)
          have hd_wa : M (gv w) - gv sv.2 ≠ 0 :=
            sub_ne_zero.mpr ((hP6 M hM).1 sv.2 w h2_lt hw_lt hw_ne_a.symm).symm
          have hw_mem : w ∈ prevVerts := by
            simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
            exact ⟨hAllVerts w, hw_lt⟩
          have hCr_raw : crossR3 (pt - gv sv.2) (M (gv w) - gv sv.2) ≠ 0 := by
            refine hWallDirGad (gv sv.2) (M (gv w) - gv sv.2) ha_pin hpt_ne hd_wa ?_
            intro hExJ
            refine hptAvoid _ (in_av4 ?_) hExJ
            rw [List.mem_flatMap]
            refine ⟨sv.2, ha_mem, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
            rw [List.mem_flatMap]
            exact ⟨w, hw_mem, List.mem_map.mpr ⟨M, hM, rfl⟩⟩
          change crossR3 (M (gv' w) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
          rw [hgv'_old w hw_lt, h1_eq, hgv'_u₀, hgv'_old sv.2 h2_lt]
          have h1' : crossR3 (M (gv w) - gv sv.2) (pt - gv sv.2) ≠ 0 :=
            (hCrGad (gv sv.2) pt (M (gv w)) 0).2.1.mpr hCr_raw
          have h2' : crossR3 (gv sv.2 - pt) (M (gv w) - pt) ≠ 0 :=
            (hCrGad pt (gv sv.2) (M (gv w)) 0).1.mp h1'
          exact (hCrGad pt (gv sv.2) (M (gv w)) 0).2.1.mpr h2'
        · obtain ⟨_, ha_pin, _, hpt_ne⟩ := hNbrProps sv.1 ha_mem
          have hw_ne_u₀ : u₀ ≠ w := fun hEq => hw_not (Or.inr (hEq.symm.trans h2_eq.symm))
          have hw_lt : mcVertRank m w < r := ((hLtSplit w).mp hw).resolve_right hw_ne_u₀
          have hw_ne_a : w ≠ sv.1 := fun hEq => hw_not (Or.inl hEq)
          have hd_wa : M (gv w) - gv sv.1 ≠ 0 :=
            sub_ne_zero.mpr ((hP6 M hM).1 sv.1 w h1_lt hw_lt hw_ne_a.symm).symm
          have hw_mem : w ∈ prevVerts := by
            simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
            exact ⟨hAllVerts w, hw_lt⟩
          have hCr_raw : crossR3 (pt - gv sv.1) (M (gv w) - gv sv.1) ≠ 0 := by
            refine hWallDirGad (gv sv.1) (M (gv w) - gv sv.1) ha_pin hpt_ne hd_wa ?_
            intro hExJ
            refine hptAvoid _ (in_av4 ?_) hExJ
            rw [List.mem_flatMap]
            refine ⟨sv.1, ha_mem, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
            rw [List.mem_flatMap]
            exact ⟨w, hw_mem, List.mem_map.mpr ⟨M, hM, rfl⟩⟩
          change crossR3 (M (gv' w) - gv' sv.1) (gv' sv.2 - gv' sv.1) ≠ 0
          rw [hgv'_old w hw_lt, h2_eq, hgv'_u₀, hgv'_old sv.1 h1_lt]
          exact (hCrGad (gv sv.1) pt (M (gv w)) 0).2.1.mpr hCr_raw
    · have hNonParNewOld : ∀ (τ_new τ_old : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
          (N : R3 →ᵃ[ℝ] R3),
          N ∈ allMaps →
          let sv_n := sqSideVerts m τ_new.1 τ_new.2
          let sv_o := sqSideVerts m τ_old.1 τ_old.2
          ((sv_n.1 = u₀ ∧ sv_n.2 ∈ prevNbrs ∧ mcVertRank m sv_n.2 < r) ∨
           (sv_n.2 = u₀ ∧ sv_n.1 ∈ prevNbrs ∧ mcVertRank m sv_n.1 < r)) →
          τ_old ∈ prevTris →
          mcVertRank m sv_o.1 < r → mcVertRank m sv_o.2 < r →
          crossR3 (gv' sv_n.2 - gv' sv_n.1) (N (gv sv_o.2) - N (gv sv_o.1)) ≠ 0 := by
        intro τ_new τ_old N hN; dsimp only; intro hNewCases hτo_mem ho1_lt ho2_lt
        let sv_n := sqSideVerts m τ_new.1 τ_new.2
        let sv_o := sqSideVerts m τ_old.1 τ_old.2
        obtain ⟨N_inv, _, hNLeft, hNRight⟩ := (hMapInv N hN).2
        let dL := N (gv sv_o.2) - N (gv sv_o.1)
        have hdL : dL ≠ 0 :=
          (hAffGad N N_inv hNLeft hNRight).1 (gv sv_o.1) (gv sv_o.2) (hP5 τ_old ho1_lt ho2_lt).1
        have hCoreDir : ∀ a ∈ prevNbrs, crossR3 (pt - gv a) dL ≠ 0 := by
          intro a ha_mem
          obtain ⟨_, ha_pin, _, hpt_ne⟩ := hNbrProps a ha_mem
          refine hWallDirGad (gv a) dL ha_pin hpt_ne hdL ?_
          intro hExJ
          refine hptAvoid _ (in_av4 ?_) hExJ
          rw [List.mem_flatMap]
          refine ⟨a, ha_mem, List.mem_append_right _ ?_⟩
          rw [List.mem_flatMap]
          exact ⟨τ_old, hτo_mem, List.mem_flatMap.mpr ⟨N, hN, List.mem_append_left _ List.mem_cons_self⟩⟩
        rcases hNewCases with ⟨hn1_eq, ha_mem, hn2_lt⟩ | ⟨hn2_eq, ha_mem, hn1_lt⟩
        · rw [hn1_eq, hgv'_u₀, hgv'_old sv_n.2 hn2_lt]
          exact (hCrGad (gv sv_n.2) pt 0 dL).2.2.1.mpr (hCoreDir sv_n.2 ha_mem)
        · rw [hn2_eq, hgv'_u₀, hgv'_old sv_n.1 hn1_lt]
          exact hCoreDir sv_n.1 ha_mem
      have hLineDiffNz : ∀ (A B : R3) (t : ℝ) (g : R3 × ℝ),
          inner ℝ g.1 (A + t • (B - A)) = g.2 →
          (inner ℝ g.1 A ≠ g.2 ∨ inner ℝ g.1 B ≠ g.2) →
          inner ℝ g.1 (B - A) ≠ 0 := by
        intro A B t g hInLine hEndNe hDiff0
        have hInA : inner ℝ g.1 A = g.2 := by
          rw [inner_add_right, inner_smul_right, hDiff0] at hInLine
          linarith
        have hInB : inner ℝ g.1 B = g.2 := by
          rw [inner_sub_right] at hDiff0
          linarith
        rcases hEndNe with hA | hB
        · exact hA hInA
        · exact hB hInB
      have hCutP1 : ∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (M : R3 →ᵃ[ℝ] R3),
          M ∈ allMaps →
          let sv₁ := sqSideVerts m τ₁.1 τ₁.2
          let sv₂ := sqSideVerts m τ₂.1 τ₂.2
          ((sv₁.1 = u₀ ∧ sv₁.2 ∈ prevNbrs ∧ mcVertRank m sv₁.2 < r) ∨
           (sv₁.2 = u₀ ∧ sv₁.1 ∈ prevNbrs ∧ mcVertRank m sv₁.1 < r)) →
          τ₂ ∈ prevTris →
          mcVertRank m sv₂.1 < r → mcVertRank m sv₂.2 < r →
          Disjoint ({sv₁.1, sv₁.2} : Set (GridVert m)) {sv₂.1, sv₂.2} →
          isBdryCrossTri m τ₁ → isBdryCrossTri m τ₂ →
          ∀ s t : ℝ,
            let x := gv' sv₁.1 + s • (gv' sv₁.2 - gv' sv₁.1)
            x = M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1)) →
            ∀ h_wall ∈ pullbackCubePlanes 1,
              (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 (gv' sv₁.1) = 1 ∧ inner ℝ h_wall.1 (gv' sv₁.2) = 1) →
              ∀ h ∈ extPlanes₁, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 x ≠ h.2 := by
        intro τ₁ τ₂ M hM; dsimp only; intro hNew1 hτ2_mem h2a_lt h2b_lt hDisj _ hb₂ s t hx_eq h_wall hwall hw_prop
          h hh hncop hInHx
        let sv₁ := sqSideVerts m τ₁.1 τ₁.2
        let sv₂ := sqSideVerts m τ₂.1 τ₂.2
        let x := gv' sv₁.1 + s • (gv' sv₁.2 - gv' sv₁.1)
        have hpt_on_wall : inner ℝ h_wall.1 pt = 1 := by
          rcases hNew1 with ⟨h1_eq, _, _⟩ | ⟨h2_eq, _, _⟩
          · have := hw_prop.2.1; rwa [h1_eq, hgv'_u₀] at this
          · have := hw_prop.2.2; rwa [h2_eq, hgv'_u₀] at this
        have hwall_eq : h_wall = h_wall₀ :=
          hStage1PtUniq u₀ pt hs1 (hgv'_u₀ ▸ hValid_gv' u₀ (by rw [hr]; omega))
            h_wall hwall hw_prop.1 hpt_on_wall
        have hInWall₀_x : inner ℝ h_wall₀.1 x = h_wall₀.2 := by
          have hx_in1 : inner ℝ h_wall.1 x = 1 := by
            dsimp only [x]
            rw [inner_add_right, inner_smul_right, inner_sub_right, hw_prop.2.1, hw_prop.2.2]
            ring
          rw [hwall_eq] at hx_in1
          exact hx_in1
        have hExStage1_2 : ∃ w₂ : GridVert m,
            (w₂ = sv₂.1 ∨ w₂ = sv₂.2) ∧ mcVertStage m w₂ = 1 ∧ mcVertRank m w₂ < r := by
          rcases (hBdryTri τ₂).2 hb₂ with hs_a | hs_b
          · exact ⟨sv₂.1, Or.inl rfl, hs_a, h2a_lt⟩
          · exact ⟨sv₂.2, Or.inr rfl, hs_b, h2b_lt⟩
        obtain ⟨w₂, hw₂_end, hw₂_s1, hw₂_lt⟩ := hExStage1_2
        let h_wall₂ := mcOpenSideWall m w₂
        obtain ⟨_, _, _, hw₂_cube, hw₂_nz, hw₂_z0, hw₂_in, hw₂_abs, _, _⟩ := hStage1Wall w₂ hw₂_s1
        let hw₀' := pullbackPlane3 M h_wall₀
        let h' := pullbackPlane3 M h
        have hWall₀_in₁ : h_wall₀ ∈ extPlanes₁ := hCubeIn₁ h_wall₀ hWall₀_cube
        have hWall₀_in₂ : h_wall₀ ∈ extPlanes₂ := hExt₁In₂ h_wall₀ hWall₀_in₁
        have hh_in₂ : h ∈ extPlanes₂ := hExt₁In₂ h hh
        have hhw₀'_in₂ : hw₀' ∈ extPlanes₂ := hExt₁In₂ hw₀' (hPullCube₁ M hM h_wall₀ hWall₀_cube)
        have hh'_in₂ : h' ∈ extPlanes₂ := hPullExt₁₂ M hM h hh
        obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
        have hExHitFwd : ∃ g ∈ extPlanes₂,
            x = mcLinePlaneHit (M (gv sv₂.1)) (M (gv sv₂.2) - M (gv sv₂.1)) g := by
          by_cases hCopW : IsCoplanarPlanePair h_wall₂ hw₀'
          · have hNotCopH' : ¬ IsCoplanarPlanePair h_wall₂ h' := by
              intro hCopH'
              have hhw₀'_nz : hw₀'.1 ≠ 0 := hExt₂Nz hw₀' hhw₀'_in₂
              have hh'_nz : h'.1 ≠ 0 := hExt₂Nz h' hh'_in₂
              have hh_nz : h.1 ≠ 0 := hExt₂Nz h hh_in₂
              have hSet1 := (hCopIff h_wall₂ hw₀' hw₂_nz hhw₀'_nz).mp hCopW
              have hSet2 := (hCopIff h_wall₂ h' hw₂_nz hh'_nz).mp hCopH'
              have hCopPull : IsCoplanarPlanePair hw₀' h' :=
                (hCopIff hw₀' h' hhw₀'_nz hh'_nz).mpr (hSet1.symm.trans hSet2)
              have hCopOrig : IsCoplanarPlanePair h_wall₀ h :=
                ((hAffGad M M_inv hLeft hRight).2.2.2.2 h_wall₀ h
                  hWall₀_nz hh_nz hhw₀'_nz hh'_nz).mp hCopPull
              exact hncop (hwall_eq ▸ hCopOrig)
            have hNePull := hP3 w₂ hw₂_lt h_wall₂ hw₂_cube ⟨hw₂_z0, hw₂_in, hw₂_abs⟩
              h' hh'_in₂ hNotCopH'
            have hNeMw₂ : inner ℝ h.1 (M (gv w₂)) ≠ h.2 :=
              mt (hPullChar M h (gv w₂) 0).2.mpr hNePull
            have hEndNe : inner ℝ h.1 (M (gv sv₂.1)) ≠ h.2 ∨ inner ℝ h.1 (M (gv sv₂.2)) ≠ h.2 := by
              rcases hw₂_end with rfl | rfl
              · exact Or.inl hNeMw₂
              · exact Or.inr hNeMw₂
            have hx_in : inner ℝ h.1 (M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1))) = h.2 :=
              hx_eq ▸ hInHx
            have hDiffNz := hLineDiffNz (M (gv sv₂.1)) (M (gv sv₂.2)) t h hx_in hEndNe
            exact ⟨h, hh_in₂, hx_eq.trans (hLinePlaneHit _ _ h t hDiffNz hx_in)⟩
          · have hNePull := hP3 w₂ hw₂_lt h_wall₂ hw₂_cube ⟨hw₂_z0, hw₂_in, hw₂_abs⟩
              hw₀' hhw₀'_in₂ hCopW
            have hNeMw₂ : inner ℝ h_wall₀.1 (M (gv w₂)) ≠ h_wall₀.2 :=
              mt (hPullChar M h_wall₀ (gv w₂) 0).2.mpr hNePull
            have hEndNe : inner ℝ h_wall₀.1 (M (gv sv₂.1)) ≠ h_wall₀.2 ∨
                inner ℝ h_wall₀.1 (M (gv sv₂.2)) ≠ h_wall₀.2 := by
              rcases hw₂_end with rfl | rfl
              · exact Or.inl hNeMw₂
              · exact Or.inr hNeMw₂
            have hx_in : inner ℝ h_wall₀.1 (M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1))) =
                h_wall₀.2 := hx_eq ▸ hInWall₀_x
            have hDiffNz := hLineDiffNz (M (gv sv₂.1)) (M (gv sv₂.2)) t h_wall₀ hx_in hEndNe
            exact ⟨h_wall₀, hWall₀_in₂, hx_eq.trans (hLinePlaneHit _ _ h_wall₀ t hDiffNz hx_in)⟩
        obtain ⟨g, hg_in₂, hx_hit⟩ := hExHitFwd
        let Z_fwd := mcLinePlaneHit (M (gv sv₂.1)) (M (gv sv₂.2) - M (gv sv₂.1)) g
        have hx_Z : x = Z_fwd := hx_hit
        have hKillNbr : ∀ a₁ : GridVert m, a₁ ∈ prevNbrs →
            a₁ ∉ ({sv₂.1, sv₂.2} : Set (GridVert m)) →
            (∃ s' : ℝ, x = gv a₁ + s' • (pt - gv a₁)) → False := by
          intro a₁ ha₁_mem ha₁_not ⟨s', hs'⟩
          obtain ⟨ha₁_lt, ha₁_pin, _, hpt_ne⟩ := hNbrProps a₁ ha₁_mem
          have hd_Z : Z_fwd - gv a₁ ≠ 0 := by
            intro hSub0
            have hZa : gv a₁ = M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1)) :=
              (sub_eq_zero.mp hSub0).symm.trans (hx_Z.symm.trans hx_eq)
            have hMinv_a₁ : M_inv (gv a₁) = gv sv₂.1 + t • (gv sv₂.2 - gv sv₂.1) := by
              calc M_inv (gv a₁) = M_inv (M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1))) := by rw [hZa]
                _ = M_inv (M (gv sv₂.1)) + t • (M_inv (M (gv sv₂.2)) - M_inv (M (gv sv₂.1))) :=
                    hAffLine M_inv _ _ t
                _ = gv sv₂.1 + t • (gv sv₂.2 - gv sv₂.1) := by rw [hLeft, hLeft]
            have hd₂ : gv sv₂.2 - gv sv₂.1 ≠ 0 := (hP5 τ₂ h2a_lt h2b_lt).1
            have hCr0 : crossR3 (M_inv (gv a₁) - gv sv₂.1) (gv sv₂.2 - gv sv₂.1) = 0 :=
              ((hCrGad (gv sv₂.1) (gv sv₂.2) (M_inv (gv a₁)) 0).2.2.2.2.2 hd₂).mpr ⟨t, hMinv_a₁⟩
            exact (hP6 M_inv hMinv_mem).2 a₁ τ₂ ha₁_lt h2a_lt h2b_lt ha₁_not hCr0
          have hCrNe : crossR3 (pt - gv a₁) (Z_fwd - gv a₁) ≠ 0 := by
            refine hWallDirGad (gv a₁) (Z_fwd - gv a₁) ha₁_pin hpt_ne hd_Z ?_
            intro hExJ
            refine hptAvoid _ (in_av4 ?_) hExJ
            rw [List.mem_flatMap]
            refine ⟨a₁, ha₁_mem, List.mem_append_right _ ?_⟩
            rw [List.mem_flatMap]
            refine ⟨τ₂, hτ2_mem, List.mem_flatMap.mpr ⟨M, hM, List.mem_append_right _ ?_⟩⟩
            rw [List.mem_flatMap]
            exact ⟨g, hg_in₂, List.mem_cons_self⟩
          have hd_pt : pt - gv a₁ ≠ 0 := sub_ne_zero.mpr hpt_ne
          have hCr0 : crossR3 (Z_fwd - gv a₁) (pt - gv a₁) = 0 :=
            ((hCrGad (gv a₁) pt Z_fwd 0).2.2.2.2.2 hd_pt).mpr ⟨s', hx_Z.symm.trans hs'⟩
          exact (hCrGad (gv a₁) pt Z_fwd 0).2.1.mpr hCrNe hCr0
        rcases hNew1 with ⟨h1_eq, ha₁_mem, h2_lt⟩ | ⟨h2_eq, ha₁_mem, h1_lt⟩
        · have hx_line : x = pt + s • (gv sv₁.2 - pt) := by
            dsimp only [x]; rw [h1_eq, hgv'_u₀, hgv'_old sv₁.2 h2_lt]
          obtain ⟨s', hs'⟩ := ((hCrGad (gv sv₁.2) pt 0 0).2.2.2.2.1 x).mp ⟨s, hx_line⟩
          exact hKillNbr sv₁.2 ha₁_mem (Set.disjoint_left.mp hDisj (Or.inr rfl)) ⟨s', hs'⟩
        · have hx_line : x = gv sv₁.1 + s • (pt - gv sv₁.1) := by
            dsimp only [x]; rw [h2_eq, hgv'_u₀, hgv'_old sv₁.1 h1_lt]
          exact hKillNbr sv₁.1 ha₁_mem (Set.disjoint_left.mp hDisj (Or.inl rfl)) ⟨s, hx_line⟩
      have hCutP2 : ∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (M : R3 →ᵃ[ℝ] R3),
          M ∈ allMaps →
          let sv₁ := sqSideVerts m τ₁.1 τ₁.2
          let sv₂ := sqSideVerts m τ₂.1 τ₂.2
          τ₁ ∈ prevTris →
          mcVertRank m sv₁.1 < r → mcVertRank m sv₁.2 < r →
          ((sv₂.1 = u₀ ∧ sv₂.2 ∈ prevNbrs ∧ mcVertRank m sv₂.2 < r) ∨
           (sv₂.2 = u₀ ∧ sv₂.1 ∈ prevNbrs ∧ mcVertRank m sv₂.1 < r)) →
          Disjoint ({sv₁.1, sv₁.2} : Set (GridVert m)) {sv₂.1, sv₂.2} →
          isBdryCrossTri m τ₁ → isBdryCrossTri m τ₂ →
          ∀ s t : ℝ,
            let x := gv sv₁.1 + s • (gv sv₁.2 - gv sv₁.1)
            x = M (gv' sv₂.1) + t • (M (gv' sv₂.2) - M (gv' sv₂.1)) →
            ∀ h_wall ∈ pullbackCubePlanes 1,
              (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 (gv sv₁.1) = 1 ∧ inner ℝ h_wall.1 (gv sv₁.2) = 1) →
              ∀ h ∈ extPlanes₁, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 x ≠ h.2 := by
        intro τ₁ τ₂ M hM; dsimp only; intro hτ1_mem h1a_lt h1b_lt hNew2 hDisj hb₁ _ s t hx_eq h_wall hwall hw_prop
          h hh hncop hInHx
        let sv₁ := sqSideVerts m τ₁.1 τ₁.2
        let sv₂ := sqSideVerts m τ₂.1 τ₂.2
        let x := gv sv₁.1 + s • (gv sv₁.2 - gv sv₁.1)
        have hExStage1_1 : ∃ w₁ : GridVert m,
            (w₁ = sv₁.1 ∨ w₁ = sv₁.2) ∧ mcVertStage m w₁ = 1 ∧ mcVertRank m w₁ < r ∧
            inner ℝ h_wall.1 (gv w₁) = 1 := by
          rcases (hBdryTri τ₁).2 hb₁ with hs_a | hs_b
          · exact ⟨sv₁.1, Or.inl rfl, hs_a, h1a_lt, hw_prop.2.1⟩
          · exact ⟨sv₁.2, Or.inr rfl, hs_b, h1b_lt, hw_prop.2.2⟩
        obtain ⟨w₁, hw₁_end, hw₁_s1, hw₁_lt, hw₁_in1⟩ := hExStage1_1
        have hwall_eq : h_wall = mcOpenSideWall m w₁ :=
          hStage1PtUniq w₁ (gv w₁) hw₁_s1 (hP1 w₁ hw₁_lt) h_wall hwall hw_prop.1 hw₁_in1
        obtain ⟨_, _, _, hw₁_cube, _, hw₁_z0, hw₁_nomIn, hw₁_abs, _, _⟩ := hStage1Wall w₁ hw₁_s1
        have hh_in₂ : h ∈ extPlanes₂ := hExt₁In₂ h hh
        have hNeW₁ : inner ℝ h.1 (gv w₁) ≠ h.2 :=
          hP3 w₁ hw₁_lt (mcOpenSideWall m w₁) hw₁_cube ⟨hw₁_z0, hw₁_nomIn, hw₁_abs⟩
            h hh_in₂ (hwall_eq ▸ hncop)
        have hEndNe : inner ℝ h.1 (gv sv₁.1) ≠ h.2 ∨ inner ℝ h.1 (gv sv₁.2) ≠ h.2 := by
          rcases hw₁_end with rfl | rfl
          · exact Or.inl hNeW₁
          · exact Or.inr hNeW₁
        have hDiffNz := hLineDiffNz (gv sv₁.1) (gv sv₁.2) s h hInHx hEndNe
        have hx_hit : x = mcLinePlaneHit (gv sv₁.1) (gv sv₁.2 - gv sv₁.1) h :=
          hLinePlaneHit (gv sv₁.1) (gv sv₁.2 - gv sv₁.1) h s hDiffNz hInHx
        obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
        let Z_bwd := M_inv (mcLinePlaneHit (gv sv₁.1) (gv sv₁.2 - gv sv₁.1) h)
        have hMinv_x : M_inv x = gv' sv₂.1 + t • (gv' sv₂.2 - gv' sv₂.1) := by
          calc M_inv x = M_inv (M (gv' sv₂.1) + t • (M (gv' sv₂.2) - M (gv' sv₂.1))) := congrArg M_inv hx_eq
            _ = M_inv (M (gv' sv₂.1)) + t • (M_inv (M (gv' sv₂.2)) - M_inv (M (gv' sv₂.1))) :=
                hAffLine M_inv _ _ t
            _ = gv' sv₂.1 + t • (gv' sv₂.2 - gv' sv₂.1) := by rw [hLeft, hLeft]
        have hZ_line : Z_bwd = gv' sv₂.1 + t • (gv' sv₂.2 - gv' sv₂.1) := by
          dsimp only [Z_bwd]; rw [← hx_hit, hMinv_x]
        have hKillNbr2 : ∀ a₂ : GridVert m, a₂ ∈ prevNbrs →
            a₂ ∉ ({sv₁.1, sv₁.2} : Set (GridVert m)) →
            (∃ t' : ℝ, Z_bwd = gv a₂ + t' • (pt - gv a₂)) → False := by
          intro a₂ ha₂_mem ha₂_not ⟨t', ht'⟩
          obtain ⟨ha₂_lt, ha₂_pin, _, hpt_ne⟩ := hNbrProps a₂ ha₂_mem
          have hd_Z : Z_bwd - gv a₂ ≠ 0 := by
            intro hSub0
            have hZa : Z_bwd = gv a₂ := sub_eq_zero.mp hSub0
            have hMa₂ : M (gv a₂) = x := by
              calc M (gv a₂) = M Z_bwd := by rw [← hZa]
                _ = M (M_inv x) := by dsimp only [Z_bwd]; rw [← hx_hit]
                _ = x := hRight x
            have hd₁ : gv sv₁.2 - gv sv₁.1 ≠ 0 := (hP5 τ₁ h1a_lt h1b_lt).1
            have hCr0 : crossR3 (M (gv a₂) - gv sv₁.1) (gv sv₁.2 - gv sv₁.1) = 0 :=
              ((hCrGad (gv sv₁.1) (gv sv₁.2) (M (gv a₂)) 0).2.2.2.2.2 hd₁).mpr ⟨s, hMa₂⟩
            exact (hP6 M hM).2 a₂ τ₁ ha₂_lt h1a_lt h1b_lt ha₂_not hCr0
          have hCrNe : crossR3 (pt - gv a₂) (Z_bwd - gv a₂) ≠ 0 := by
            refine hWallDirGad (gv a₂) (Z_bwd - gv a₂) ha₂_pin hpt_ne hd_Z ?_
            intro hExJ
            refine hptAvoid _ (in_av4 ?_) hExJ
            rw [List.mem_flatMap]
            refine ⟨a₂, ha₂_mem, List.mem_append_right _ ?_⟩
            rw [List.mem_flatMap]
            refine ⟨τ₁, hτ1_mem, List.mem_flatMap.mpr ⟨M_inv, hMinv_mem, List.mem_append_right _ ?_⟩⟩
            rw [List.mem_flatMap]
            exact ⟨h, hh_in₂, List.mem_cons_of_mem _ List.mem_cons_self⟩
          have hd_pt : pt - gv a₂ ≠ 0 := sub_ne_zero.mpr hpt_ne
          have hCr0 : crossR3 (Z_bwd - gv a₂) (pt - gv a₂) = 0 :=
            ((hCrGad (gv a₂) pt Z_bwd 0).2.2.2.2.2 hd_pt).mpr ⟨t', ht'⟩
          exact (hCrGad (gv a₂) pt Z_bwd 0).2.1.mpr hCrNe hCr0
        rcases hNew2 with ⟨h1_eq, ha₂_mem, h2_lt⟩ | ⟨h2_eq, ha₂_mem, h1_lt⟩
        · rw [h1_eq, hgv'_u₀, hgv'_old sv₂.2 h2_lt] at hZ_line
          obtain ⟨t', ht'⟩ := ((hCrGad (gv sv₂.2) pt 0 0).2.2.2.2.1 Z_bwd).mp ⟨t, hZ_line⟩
          exact hKillNbr2 sv₂.2 ha₂_mem (Set.disjoint_right.mp hDisj (Or.inr rfl)) ⟨t', ht'⟩
        · rw [h2_eq, hgv'_u₀, hgv'_old sv₂.1 h1_lt] at hZ_line
          exact hKillNbr2 sv₂.1 ha₂_mem (Set.disjoint_right.mp hDisj (Or.inl rfl)) ⟨t, hZ_line⟩
      intro τ₁ τ₂; dsimp only; intro h1a h1b h2a h2b hDisj M hM
      let sv₁ := sqSideVerts m τ₁.1 τ₁.2
      let sv₂ := sqSideVerts m τ₂.1 τ₂.2
      have h7b_vac : (¬ isBdryCrossTri m τ₁ ∨ ¬ isBdryCrossTri m τ₂) →
          ∀ s t : ℝ,
            gv' sv₁.1 + s • (gv' sv₁.2 - gv' sv₁.1) ≠
            M (gv' sv₂.1) + t • (M (gv' sv₂.2) - M (gv' sv₂.1)) := by
        rintro (hNB1 | hNB2)
        · exact False.elim (hNB1 (hAllBdryTri τ₁ h1a h1b))
        · exact False.elim (hNB2 (hAllBdryTri τ₂ h2a h2b))
      rcases hEdgeSplit τ₁ h1a h1b with ⟨hτ1_mem, h1a_lt, h1b_lt⟩ | hNew1 | hNew1
      · rcases hEdgeSplit τ₂ h2a h2b with ⟨_, h2a_lt, h2b_lt⟩ | hNew2 | hNew2
        · change crossR3 (gv' sv₁.2 - gv' sv₁.1) (M (gv' sv₂.2) - M (gv' sv₂.1)) ≠ 0 ∧ _
          rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt,
              hgv'_old sv₂.1 h2a_lt, hgv'_old sv₂.2 h2b_lt]
          exact hP7 τ₁ τ₂ h1a_lt h1b_lt h2a_lt h2b_lt hDisj M hM
        · obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
          have hCrRev := hNonParNewOld τ₂ τ₁ M_inv hMinv_mem (Or.inl hNew2) hτ1_mem h1a_lt h1b_lt
          have hd₁ : gv' sv₁.2 - gv' sv₁.1 ≠ 0 := by
            rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]; exact (hP5 τ₁ h1a_lt h1b_lt).1
          have hd₂ : gv' sv₂.2 - gv' sv₂.1 ≠ 0 :=
            hAdjPtNe sv₂.1 sv₂.2 (gv' sv₂.1) (gv' sv₂.2) (hSqAdj τ₂).1
              (hValid_gv' sv₂.1 h2a) (hValid_gv' sv₂.2 h2b)
          have hCrRev' : crossR3 (gv' sv₂.2 - gv' sv₂.1) (M_inv (gv' sv₁.2) - M_inv (gv' sv₁.1)) ≠ 0 := by
            rwa [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          refine ⟨((hAffGad M M_inv hLeft hRight).2.2.1 _ _ _ _ hd₁ hd₂).mpr hCrRev', h7b_vac, ?_⟩
          intro hb₁ hb₂ s t
          rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          exact hCutP2 τ₁ τ₂ M hM hτ1_mem h1a_lt h1b_lt (Or.inl hNew2) hDisj hb₁ hb₂ s t
        · obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM).2
          have hCrRev := hNonParNewOld τ₂ τ₁ M_inv hMinv_mem (Or.inr hNew2) hτ1_mem h1a_lt h1b_lt
          have hd₁ : gv' sv₁.2 - gv' sv₁.1 ≠ 0 := by
            rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]; exact (hP5 τ₁ h1a_lt h1b_lt).1
          have hd₂ : gv' sv₂.2 - gv' sv₂.1 ≠ 0 :=
            hAdjPtNe sv₂.1 sv₂.2 (gv' sv₂.1) (gv' sv₂.2) (hSqAdj τ₂).1
              (hValid_gv' sv₂.1 h2a) (hValid_gv' sv₂.2 h2b)
          have hCrRev' : crossR3 (gv' sv₂.2 - gv' sv₂.1) (M_inv (gv' sv₁.2) - M_inv (gv' sv₁.1)) ≠ 0 := by
            rwa [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          refine ⟨((hAffGad M M_inv hLeft hRight).2.2.1 _ _ _ _ hd₁ hd₂).mpr hCrRev', h7b_vac, ?_⟩
          intro hb₁ hb₂ s t
          rw [hgv'_old sv₁.1 h1a_lt, hgv'_old sv₁.2 h1b_lt]
          exact hCutP2 τ₁ τ₂ M hM hτ1_mem h1a_lt h1b_lt (Or.inr hNew2) hDisj hb₁ hb₂ s t
      · rcases hEdgeSplit τ₂ h2a h2b with ⟨hτ2_mem, h2a_lt, h2b_lt⟩ | ⟨h2_eq, _, _⟩ | ⟨h2_eq, _, _⟩
        · have hCr := hNonParNewOld τ₁ τ₂ M hM (Or.inl hNew1) hτ2_mem h2a_lt h2b_lt
          change crossR3 (gv' sv₁.2 - gv' sv₁.1) (M (gv' sv₂.2) - M (gv' sv₂.1)) ≠ 0 ∧ _
          rw [hgv'_old sv₂.1 h2a_lt, hgv'_old sv₂.2 h2b_lt]
          exact ⟨hCr, by
            rintro (hNB1 | hNB2)
            · exact False.elim (hNB1 (hAllBdryTri τ₁ h1a h1b))
            · exact False.elim (hNB2 (hAllBdryTri τ₂ h2a h2b)),
            hCutP1 τ₁ τ₂ M hM (Or.inl hNew1) hτ2_mem h2a_lt h2b_lt hDisj⟩
        · exact False.elim (Set.disjoint_left.mp hDisj (Or.inl hNew1.1.symm) (Or.inl h2_eq.symm))
        · exact False.elim (Set.disjoint_left.mp hDisj (Or.inl hNew1.1.symm) (Or.inr h2_eq.symm))
      · rcases hEdgeSplit τ₂ h2a h2b with ⟨hτ2_mem, h2a_lt, h2b_lt⟩ | ⟨h2_eq, _, _⟩ | ⟨h2_eq, _, _⟩
        · have hCr := hNonParNewOld τ₁ τ₂ M hM (Or.inr hNew1) hτ2_mem h2a_lt h2b_lt
          change crossR3 (gv' sv₁.2 - gv' sv₁.1) (M (gv' sv₂.2) - M (gv' sv₂.1)) ≠ 0 ∧ _
          rw [hgv'_old sv₂.1 h2a_lt, hgv'_old sv₂.2 h2b_lt]
          exact ⟨hCr, by
            rintro (hNB1 | hNB2)
            · exact False.elim (hNB1 (hAllBdryTri τ₁ h1a h1b))
            · exact False.elim (hNB2 (hAllBdryTri τ₂ h2a h2b)),
            hCutP1 τ₁ τ₂ M hM (Or.inr hNew1) hτ2_mem h2a_lt h2b_lt hDisj⟩
        · exact False.elim (Set.disjoint_left.mp hDisj (Or.inr hNew1.1.symm) (Or.inl h2_eq.symm))
        · exact False.elim (Set.disjoint_left.mp hDisj (Or.inr hNew1.1.symm) (Or.inr h2_eq.symm))
  intro m ρ_gp cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂
    hm hρ_pos hρ_le hAvoid hAlg hSys
  have hGrid : MCGridRankWallFacts m ρ_gp := hGridLem m ρ_gp hm hρ_pos hρ_le
  have hGad : MCAffineWallGadgets := hGadLem hAlg
  have hAllVerts := hGrid.1
  have hRankInj := hGrid.2.2.1
  have hRankLt := hGrid.2.2.2.1
  have hStageProps := hGrid.2.2.2.2.1
  have hStage0Mono := hGrid.2.2.2.2.2.1
  have hSqAdj := hGrid.2.2.2.2.2.2.2.1
  have hNoCornerAdj := hGrid.2.2.2.2.2.2.2.2.1
  have hNomBdry := hGrid.2.2.2.2.2.2.2.2.2.2.1
  have hStageNe1Wall := hGrid.2.2.2.2.2.2.2.2.2.2.2.1
  have hWallLeOne := hGrid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPtGad := hGad.1
  have hCrGad := hGad.2.1
  have hMapInv := hSys.2.2.1
  have hInd : ∀ r : ℕ, ∃ gv : GridVert m → R3,
      IsPartialGrid1SkeletonGP m ρ_gp allMaps extPlanes₁ extPlanes₂ r gv := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; exact absurd hu (Nat.not_lt_zero _)
      · intro u hu; exact absurd hu (Nat.not_lt_zero _)
      · intro u hu; exact absurd hu (Nat.not_lt_zero _)
      · intro u hu; exact absurd hu (Nat.not_lt_zero _)
      · intro τ; dsimp only; intro h1 _; exact absurd h1 (Nat.not_lt_zero _)
      · intro M _; exact ⟨fun _ _ h1 => absurd h1 (Nat.not_lt_zero _),
          fun _ _ => by dsimp only; intro h1; exact absurd h1 (Nat.not_lt_zero _)⟩
      · intro _ _; dsimp only; intro h1; exact absurd h1 (Nat.not_lt_zero _)
    | succ r ih =>
      obtain ⟨gv, hPart⟩ := ih
      by_cases hEx : ∃ u₀ : GridVert m, mcVertRank m u₀ = r
      · obtain ⟨u₀, hr⟩ := hEx
        rcases (hStageProps u₀).1 with hs0 | hs1 | hs2
        · let x₀ := mkCubePt (gridVertNom2D m u₀) 0
          let prevVerts := (mcAllGridVerts m).filter (fun v => decide (mcVertRank m v < r))
          let avoid := extPlanes₂ ++
            prevVerts.flatMap (fun v => allMaps.map (fun N => mcAvoidPtPlane3 (N (gv v))))
          obtain ⟨pt, hpt0, hpt1, hptBox, hptAvoid⟩ := hAvoid.1 x₀ ρ_gp avoid hρ_pos
          let gv' : GridVert m → R3 := fun u => if u = u₀ then pt else gv u
          have hgv'_u₀ : gv' u₀ = pt := by simp only [gv', ↓reduceIte]
          have hgv'_old : ∀ v : GridVert m, mcVertRank m v < r → gv' v = gv v := by
            intro v hv
            have hne : v ≠ u₀ := fun hEq => by rw [hEq] at hv; exact Nat.ne_of_lt hv hr
            simp only [gv', hne, ↓reduceIte]
          have hLtSplit : ∀ u : GridVert m, mcVertRank m u < r + 1 ↔ (mcVertRank m u < r ∨ u₀ = u) := by
            intro u
            constructor
            · intro hlt
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_r | heq_r
              · exact Or.inl hlt_r
              · exact Or.inr (hRankInj (hr.trans heq_r.symm))
            · rintro (hlt_r | rfl)
              · exact Nat.lt_succ_of_lt hlt_r
              · omega
          have hAllStage0 : ∀ u : GridVert m, mcVertRank m u < r + 1 → mcVertStage m u = 0 := by
            intro u hu
            rcases (hLtSplit u).mp hu with hlt | rfl
            · exact hStage0Mono u₀ u hs0 (hr.symm ▸ hlt)
            · exact hs0
          have hNoEdge : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
              mcVertRank m (sqSideVerts m τ.1 τ.2).1 < r + 1 →
              mcVertRank m (sqSideVerts m τ.1 τ.2).2 < r + 1 → False := by
            intro τ h1 h2
            exact hNoCornerAdj _ _ (hAllStage0 _ h1) (hAllStage0 _ h2) (hSqAdj τ).1
          refine ⟨gv', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro u hu
            rcases (hLtSplit u).mp hu with hlt | rfl
            · rw [hgv'_old u hlt]; exact hPart.1 u hlt
            · rw [hgv'_u₀]
              exact ⟨hptBox,
                fun h => hpt0.trans ((hNomBdry u₀).1 h),
                fun h => hpt0.trans ((hNomBdry u₀).2.1 h),
                fun h => hpt1.trans ((hNomBdry u₀).2.2.1 h),
                fun h => hpt1.trans ((hNomBdry u₀).2.2.2 h)⟩
          · intro u hu hnbd
            have hs_u : mcVertStage m u = 0 := hAllStage0 u hu
            exact absurd ((hStageProps u).2.2.2.mp (by omega)) hnbd
          · intro u hu h_wall hmem hw_prop
            have hs_u : mcVertStage m u = 0 := hAllStage0 u hu
            exact absurd hw_prop (hStageNe1Wall u (by omega) h_wall hmem)
          · intro u hu hx hy h hh hnz2
            rcases (hLtSplit u).mp hu with hlt | rfl
            · rw [hgv'_old u hlt]; exact hPart.2.2.2.1 u hlt hx hy h hh hnz2
            · rw [hgv'_u₀]
              exact hptAvoid h (List.mem_append_left _ hh) hnz2
          · intro τ; dsimp only; intro h1 h2
            exact False.elim (hNoEdge τ h1 h2)
          · intro M hM
            refine ⟨?_, fun _ τ => by dsimp only; intro _ h1 h2; exact False.elim (hNoEdge τ h1 h2)⟩
            intro u v hu hv huv
            rcases (hLtSplit u).mp hu with hu_lt | rfl
            · rcases (hLtSplit v).mp hv with hv_lt | rfl
              · rw [hgv'_old u hu_lt, hgv'_old v hv_lt]
                exact (hPart.2.2.2.2.2.1 M hM).1 u v hu_lt hv_lt huv
              · rw [hgv'_old u hu_lt, hgv'_u₀]
                obtain ⟨M_inv, hMinv_mem, hLeft, _⟩ := (hMapInv M hM).2
                intro hEq
                have hptEq : pt = M_inv (gv u) := by
                  calc pt = M_inv (M pt) := (hLeft pt).symm
                    _ = M_inv (gv u) := by rw [← hEq]
                have hu_mem : u ∈ prevVerts := by
                  simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
                  exact ⟨hAllVerts u, hu_lt⟩
                have hp_mem : mcAvoidPtPlane3 (M_inv (gv u)) ∈ avoid := by
                  refine List.mem_append_right _ ?_
                  rw [List.mem_flatMap]
                  exact ⟨u, hu_mem, List.mem_map.mpr ⟨M_inv, hMinv_mem, rfl⟩⟩
                have hInNe := hptAvoid _ hp_mem (hPtGad (M_inv (gv u)) pt).2.1
                exact (hPtGad (M_inv (gv u)) pt).2.2.2 hInNe hptEq
            · rcases (hLtSplit v).mp hv with hv_lt | rfl
              · rw [hgv'_u₀, hgv'_old v hv_lt]
                have hv_mem : v ∈ prevVerts := by
                  simp only [prevVerts, List.mem_filter, decide_eq_true_eq]
                  exact ⟨hAllVerts v, hv_lt⟩
                have hp_mem : mcAvoidPtPlane3 (M (gv v)) ∈ avoid := by
                  refine List.mem_append_right _ ?_
                  rw [List.mem_flatMap]
                  exact ⟨v, hv_mem, List.mem_map.mpr ⟨M, hM, rfl⟩⟩
                have hInNe := hptAvoid _ hp_mem (hPtGad (M (gv v)) pt).2.1
                exact (hPtGad (M (gv v)) pt).2.2.2 hInNe
              · exact absurd rfl huv
          · intro τ₁ _; dsimp only; intro h1 h2
            exact False.elim (hNoEdge τ₁ h1 h2)
        · exact hS3 m ρ_gp cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂
            r u₀ gv hm hρ_pos hρ_le hAvoid hAlg hSys hGrid hGad hr hs1 hPart
        · exact hS4 m ρ_gp cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂
            r u₀ gv hm hρ_pos hρ_le hAvoid hAlg hSys hGrid hGad hr hs2 hPart
      · refine ⟨gv, ?_⟩
        have hLtR : ∀ u : GridVert m, mcVertRank m u < r + 1 → mcVertRank m u < r := by
          intro u hu
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
          · exact hlt
          · exact False.elim (hEx ⟨u, heq⟩)
        exact ⟨fun u hu => hPart.1 u (hLtR u hu),
          fun u hu => hPart.2.1 u (hLtR u hu),
          fun u hu => hPart.2.2.1 u (hLtR u hu),
          fun u hu => hPart.2.2.2.1 u (hLtR u hu),
          fun τ => by dsimp only; exact fun h1 h2 => hPart.2.2.2.2.1 τ (hLtR _ h1) (hLtR _ h2),
          fun M hM => ⟨fun u v hu hv => (hPart.2.2.2.2.2.1 M hM).1 u v (hLtR u hu) (hLtR v hv),
            fun w τ => by dsimp only; exact fun hw h1 h2 =>
              (hPart.2.2.2.2.2.1 M hM).2 w τ (hLtR w hw) (hLtR _ h1) (hLtR _ h2)⟩,
          fun τ₁ τ₂ => by dsimp only; exact fun h1 h2 h3 h4 =>
            hPart.2.2.2.2.2.2 τ₁ τ₂ (hLtR _ h1) (hLtR _ h2) (hLtR _ h3) (hLtR _ h4)⟩
  let R : ℕ := 3 * ((2 * m + 1) * (2 * m + 1))
  obtain ⟨gv, hFull⟩ := hInd R
  refine ⟨gv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; exact hFull.1 u (hRankLt u)
  · intro u; exact hFull.2.1 u (hRankLt u)
  · intro u; exact hFull.2.2.1 u (hRankLt u)
  · intro u; exact hFull.2.2.2.1 u (hRankLt u)
  · intro τ; exact hFull.2.2.2.2.1 τ (hRankLt _) (hRankLt _)
  · intro M hM
    exact ⟨fun u v => (hFull.2.2.2.2.2.1 M hM).1 u v (hRankLt u) (hRankLt v),
      fun w τ => (hFull.2.2.2.2.2.1 M hM).2 w τ (hRankLt w) (hRankLt _) (hRankLt _)⟩
  · intro τ₁ τ₂; dsimp only; intro hDisj M hM
    let sv₁ := sqSideVerts m τ₁.1 τ₁.2
    let sv₂ := sqSideVerts m τ₂.1 τ₂.2
    have hP7 := hFull.2.2.2.2.2.2 τ₁ τ₂ (hRankLt _) (hRankLt _) (hRankLt _) (hRankLt _) hDisj M hM
    refine ⟨hP7.1, hP7.2.1, hP7.2.2, ?_⟩
    intro hb₁ hb₂ x ⟨hx₁, hx₂⟩
    refine ⟨hP7.1, ?_⟩
    intro h_wall hwall ⟨hwz0, hwx1⟩ h hh hncop
    rw [segment_eq_image] at hx₁ hx₂
    rcases hx₁ with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
    rcases hx₂ with ⟨t, _, ht_eq⟩
    dsimp only at hθ_eq ht_eq
    have hx_line₁ : x = gv sv₁.1 + θ • (gv sv₁.2 - gv sv₁.1) := by
      rw [← hθ_eq, sub_smul, one_smul, smul_sub]; abel
    have hx_line₂ : x = M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1)) := by
      rw [← ht_eq, sub_smul, one_smul, smul_sub]; abel
    obtain ⟨M_inv, hMinv_mem, hLeft, _⟩ := (hMapInv M hM).2
    have hMinv_line : M_inv x = gv sv₂.1 + t • (gv sv₂.2 - gv sv₂.1) := by
      have h1 : M_inv.linear ((M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1))) - M (gv sv₂.1)) =
          M_inv x - M_inv (M (gv sv₂.1)) := by
        rw [← hx_line₂]
        simpa only [vsub_eq_sub] using M_inv.linear_apply_vsub x (M (gv sv₂.1))
      have h2 : M_inv.linear (M (gv sv₂.2) - M (gv sv₂.1)) =
          M_inv (M (gv sv₂.2)) - M_inv (M (gv sv₂.1)) := by
        simpa only [vsub_eq_sub] using M_inv.linear_apply_vsub (M (gv sv₂.2)) (M (gv sv₂.1))
      rw [add_sub_cancel_left, LinearMap.map_smul, h2, hLeft (gv sv₂.2), hLeft (gv sv₂.1)] at h1
      exact eq_add_of_sub_eq' h1.symm
    have hd₂ : gv sv₂.2 - gv sv₂.1 ≠ 0 := (hFull.2.2.2.2.1 τ₂ (hRankLt _) (hRankLt _)).1
    have hCrMinvX : crossR3 (M_inv x - gv sv₂.1) (gv sv₂.2 - gv sv₂.1) = 0 :=
      ((hCrGad (gv sv₂.1) (gv sv₂.2) (M_inv x) 0).2.2.2.2.2 hd₂).mpr ⟨t, hMinv_line⟩
    have hθ_ne0 : θ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hx_line₁
      rw [hx_line₁] at hCrMinvX
      have hNotMem : sv₁.1 ∉ ({sv₂.1, sv₂.2} : Set (GridVert m)) :=
        Set.disjoint_left.mp hDisj (Or.inl rfl)
      exact (hFull.2.2.2.2.2.1 M_inv hMinv_mem).2 sv₁.1 τ₂
        (hRankLt _) (hRankLt _) (hRankLt _) hNotMem hCrMinvX
    have hθ_ne1 : θ ≠ 1 := by
      intro h1
      rw [h1, one_smul, add_sub_cancel] at hx_line₁
      rw [hx_line₁] at hCrMinvX
      have hNotMem : sv₁.2 ∉ ({sv₂.1, sv₂.2} : Set (GridVert m)) :=
        Set.disjoint_left.mp hDisj (Or.inr rfl)
      exact (hFull.2.2.2.2.2.1 M_inv hMinv_mem).2 sv₁.2 τ₂
        (hRankLt _) (hRankLt _) (hRankLt _) hNotMem hCrMinvX
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 hθ_ne0.symm
    have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ1 hθ_ne1
    have hw_le1 : inner ℝ h_wall.1 (gv sv₁.1) ≤ 1 :=
      hWallLeOne sv₁.1 (gv sv₁.1) (hFull.1 sv₁.1 (hRankLt _)) h_wall hwall hwz0
    have hw_le2 : inner ℝ h_wall.1 (gv sv₁.2) ≤ 1 :=
      hWallLeOne sv₁.2 (gv sv₁.2) (hFull.1 sv₁.2 (hRankLt _)) h_wall hwall hwz0
    have hw_comb : (1 - θ) * inner ℝ h_wall.1 (gv sv₁.1) + θ * inner ℝ h_wall.1 (gv sv₁.2) = 1 := by
      calc (1 - θ) * inner ℝ h_wall.1 (gv sv₁.1) + θ * inner ℝ h_wall.1 (gv sv₁.2)
          = inner ℝ h_wall.1 ((1 - θ) • gv sv₁.1 + θ • gv sv₁.2) := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = inner ℝ h_wall.1 x := by rw [hθ_eq]
        _ = 1 := hwx1
    have hw_eq1 : inner ℝ h_wall.1 (gv sv₁.1) = 1 := by nlinarith
    have hw_eq2 : inner ℝ h_wall.1 (gv sv₁.2) = 1 := by nlinarith
    rw [hx_line₁]
    exact hP7.2.2 hb₁ hb₂ θ t (hx_line₁.symm.trans hx_line₂)
      h_wall hwall ⟨hwz0, hw_eq1, hw_eq2⟩ h hh hncop


theorem square_center_sequential_perturbation : ∀ (m : ℕ) (ρ_gp : ℝ) (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (richPlanes : List (R3 × ℝ)) (allMaps : List (R3 →ᵃ[ℝ] R3))
      (extPlanes₁ extPlanes₂ : List (R3 × ℝ)) (gv : GridVert m → R3),
      2 ≤ m →
      0 < ρ_gp →
      ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      IsMomentCurveAvoidEngine →
      MCAlgebraicToolkit →
      IsEnlargedMapPlaneSystem cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂ →
      IsGrid1SkeletonGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv →
      ∃ cv : Fin (2 * m) × Fin (2 * m) → R3,
        IsOrderedSquareCenterGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv cv :=
by
  intro m ρ_gp cleanPieces richPlanes allMaps extPlanes₁ extPlanes₂ gv
    hm hρ_pos hρ_le hAvoid hAlg hSys hSkel
  
  have mkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have mkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have mkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have crossR3_0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := fun _ _ => rfl
  have crossR3_1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := fun _ _ => rfl
  have crossR3_2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := fun _ _ => rfl
  have r3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact h0
    · exact h1
    · exact h2
    · omega
  have inner_r3_eq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]
    ring
  have crossR3_symm_neg : ∀ u v : R3, crossR3 u v = - crossR3 v u := by
    intro u v
    refine r3_ext ?_ ?_ ?_ <;> simp only [crossR3_0, crossR3_1, crossR3_2, PiLp.neg_apply] <;> ring
  have crossR3_eq_zero_symm : ∀ {u v : R3}, crossR3 u v = 0 → crossR3 v u = 0 := by
    intro u v h
    rw [crossR3_symm_neg, h, neg_zero]
  have crossR3_ne_symm : ∀ {u v : R3}, crossR3 u v ≠ 0 → crossR3 v u ≠ 0 := by
    intro u v h h0
    exact h (crossR3_eq_zero_symm h0)
  have crossR3_sub_swap : ∀ A B C : R3,
      crossR3 (B - A) (C - A) = - crossR3 (A - B) (C - B) := by
    intro A B C
    refine r3_ext ?_ ?_ ?_ <;>
      simp only [crossR3_0, crossR3_1, crossR3_2, PiLp.sub_apply, PiLp.neg_apply] <;> ring
  have crossR3_zero_left : ∀ v : R3, crossR3 0 v = 0 := by
    intro v
    refine r3_ext ?_ ?_ ?_ <;> simp only [crossR3_0, crossR3_1, crossR3_2, PiLp.zero_apply] <;> ring
  have crossR3_zero_right : ∀ u : R3, crossR3 u 0 = 0 := by
    intro u
    refine r3_ext ?_ ?_ ?_ <;> simp only [crossR3_0, crossR3_1, crossR3_2, PiLp.zero_apply] <;> ring
  have crossR3_orth_left : ∀ u v : R3, inner ℝ (crossR3 u v) u = 0 := by
    intro u v
    simp only [inner_r3_eq, crossR3_0, crossR3_1, crossR3_2]
    ring
  have collinear_of_cross_eq_zero : ∀ {u w : R3},
      u ≠ 0 → crossR3 w u = 0 → w = (inner ℝ w u / inner ℝ u u) • u := by
    intro u w hu hc
    have hD_ne : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr hu
    have hc0 : w 1 * u 2 - w 2 * u 1 = 0 := by
      simpa only [crossR3_0, PiLp.zero_apply] using congr_arg (fun z : R3 => z 0) hc
    have hc1 : w 2 * u 0 - w 0 * u 2 = 0 := by
      simpa only [crossR3_1, PiLp.zero_apply] using congr_arg (fun z : R3 => z 1) hc
    have hc2 : w 0 * u 1 - w 1 * u 0 = 0 := by
      simpa only [crossR3_2, PiLp.zero_apply] using congr_arg (fun z : R3 => z 2) hc
    refine r3_ext ?_ ?_ ?_ <;>
      (rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD_ne,
           inner_r3_eq w u, inner_r3_eq u u])
    · linear_combination u 1 * hc2 - u 2 * hc1
    · linear_combination u 2 * hc0 - u 0 * hc2
    · linear_combination u 0 * hc1 - u 1 * hc0
  have cross_ne_zero_of_inner_orth_ne : ∀ {n u g : R3},
      n ≠ 0 → inner ℝ n u = 0 → inner ℝ g u ≠ 0 → crossR3 n g ≠ 0 := by
    intro n u g hn horth hne hc
    have hg := collinear_of_cross_eq_zero hn (crossR3_eq_zero_symm hc)
    apply hne
    rw [hg, inner_smul_left, horth]
    simp
  have inner_tri_normal_sub : ∀ Q_c Qa Qb w : R3,
      inner ℝ (crossR3 (Qa - Q_c) (Qb - Q_c)) (w - Q_c) =
        inner ℝ (crossR3 (Qb - Qa) (w - Qa)) Qa - inner ℝ (crossR3 (Qb - Qa) (w - Qa)) Q_c := by
    intro Q_c Qa Qb w
    simp only [inner_r3_eq, crossR3_0, crossR3_1, crossR3_2, PiLp.sub_apply]
    ring
  have inner_tri_normal_dir : ∀ Q_c Qa Qb d : R3,
      inner ℝ (crossR3 (Qa - Q_c) (Qb - Q_c)) d =
        inner ℝ (crossR3 d (Qb - Qa)) Q_c - inner ℝ (crossR3 d (Qb - Qa)) Qa := by
    intro Q_c Qa Qb d
    simp only [inner_r3_eq, crossR3_0, crossR3_1, crossR3_2, PiLp.sub_apply]
    ring
  have det3Vec_eq_inner_ntr : ∀ Q_c1 Qa1 Qb1 n₂' nh : R3,
      det3Vec (crossR3 (Qa1 - Q_c1) (Qb1 - Q_c1)) n₂' nh =
        inner ℝ (crossR3 (crossR3 n₂' nh) (Qb1 - Qa1)) Q_c1 -
          inner ℝ (crossR3 (crossR3 n₂' nh) (Qb1 - Qa1)) Qa1 := by
    intro Q_c1 Qa1 Qb1 n₂' nh
    simp only [det3Vec, inner_r3_eq, crossR3_0, crossR3_1, crossR3_2, PiLp.sub_apply]
    ring
  have double_cross_self : ∀ a b u : R3,
      crossR3 (crossR3 (crossR3 a b) u) a = (- inner ℝ a u) • crossR3 a b := by
    intro a b u
    refine r3_ext ?_ ?_ ?_ <;>
      simp only [crossR3_0, crossR3_1, crossR3_2, inner_r3_eq, PiLp.smul_apply, smul_eq_mul] <;>
      ring
  have affine_map_add_smul : ∀ (M : R3 →ᵃ[ℝ] R3) (A d : R3) (t : ℝ),
      M (A + t • d) = M A + t • M.linear d := by
    intro M A d t
    have h := M.linear_apply_vsub (A + t • d) A
    simp only [vsub_eq_sub, add_sub_cancel_left, LinearMap.map_smul] at h
    rw [h]; abel
  have affine_map_line : ∀ (M : R3 →ᵃ[ℝ] R3) (A B : R3) (t : ℝ),
      M (A + t • (B - A)) = M A + t • (M B - M A) := by
    intro M A B t
    have hB : M.linear (B - A) = M B - M A := by
      simpa only [vsub_eq_sub] using M.linear_apply_vsub B A
    rw [affine_map_add_smul, hB]
  have mem_seg_line : ∀ {A B x : R3}, x ∈ segment ℝ A B → ∃ θ : ℝ, x = A + θ • (B - A) := by
    intro A B x hx
    rw [segment_eq_image'] at hx
    rcases hx with ⟨θ, _, rfl⟩
    exact ⟨θ, rfl⟩
  have mem_seg_rev_line : ∀ {A B x : R3}, x ∈ segment ℝ A B → ∃ θ : ℝ, x = B + θ • (A - B) := by
    intro A B x hx
    rw [segment_symm] at hx
    exact mem_seg_line hx
  have crossR3_comb_eq_zero : ∀ {u d : R3},
      crossR3 d u = 0 → ∀ s α : ℝ, crossR3 (s • u + α • d) u = 0 := by
    intro u d hd s α
    have hd0 : d 1 * u 2 - d 2 * u 1 = 0 := by
      simpa only [crossR3_0, PiLp.zero_apply] using congr_arg (fun z : R3 => z 0) hd
    have hd1 : d 2 * u 0 - d 0 * u 2 = 0 := by
      simpa only [crossR3_1, PiLp.zero_apply] using congr_arg (fun z : R3 => z 1) hd
    have hd2 : d 0 * u 1 - d 1 * u 0 = 0 := by
      simpa only [crossR3_2, PiLp.zero_apply] using congr_arg (fun z : R3 => z 2) hd
    refine r3_ext ?_ ?_ ?_ <;>
      simp only [crossR3_0, crossR3_1, crossR3_2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.zero_apply]
    · linear_combination α * hd0
    · linear_combination α * hd1
    · linear_combination α * hd2
  
  have hStatic : SCGridStaticProps m ρ_gp allMaps extPlanes₁ gv := by
    have hm_pos_nat : 0 < m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hExt₁In₂ := hSys.2.2.2.2.2.1
    have hExt₂Nz := hSys.2.2.2.2.2.2.1
    have hPullExt₁ := hSys.2.2.2.2.2.2.2.2.2
    have hPullChar := hAlg.1
    have hCopIff := hAlg.2.1
    have hPlaneInterPt := hAlg.2.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · intro c q Q_c hBox
      dsimp only
      let h : ℝ := 1 / (m : ℝ)
      have hh_pos : 0 < h := by dsimp [h]; positivity
      have hAreaEst : ∀ (u0 u1 v0 v1 da0 da1 db0 db1 : ℝ),
          |u0| = h / 2 → |u1| = h / 2 → |v0| = h / 2 → |v1| = h / 2 →
          u0 * v1 - u1 * v0 = h ^ 2 / 2 →
          |da0| ≤ h / 8 → |da1| ≤ h / 8 → |db0| ≤ h / 8 → |db1| ≤ h / 8 →
          0 < (u0 + da0) * (v1 + db1) - (u1 + da1) * (v0 + db0) := by
        intro u0 u1 v0 v1 da0 da1 db0 db1 hu0 hu1 hv0 hv1 hdet hda0 hda1 hdb0 hdb1
        have hp1 : |u0 * db1| ≤ h ^ 2 / 16 := by
          rw [abs_mul, hu0]; nlinarith [abs_nonneg db1]
        have hp2 : |da0 * v1| ≤ h ^ 2 / 16 := by
          rw [abs_mul, hv1]; nlinarith [abs_nonneg da0]
        have hp3 : |u1 * db0| ≤ h ^ 2 / 16 := by
          rw [abs_mul, hu1]; nlinarith [abs_nonneg db0]
        have hp4 : |da1 * v0| ≤ h ^ 2 / 16 := by
          rw [abs_mul, hv0]; nlinarith [abs_nonneg da1]
        have hp5 : |da0 * db1| ≤ h ^ 2 / 64 := by
          rw [abs_mul]; nlinarith [abs_nonneg da0, abs_nonneg db1]
        have hp6 : |da1 * db0| ≤ h ^ 2 / 64 := by
          rw [abs_mul]; nlinarith [abs_nonneg da1, abs_nonneg db0]
        have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
        have hexp : (u0 + da0) * (v1 + db1) - (u1 + da1) * (v0 + db0) =
            (u0 * v1 - u1 * v0) + u0 * db1 + da0 * v1 - u1 * db0 - da1 * v0 +
              da0 * db1 - da1 * db0 := by ring
        rw [hexp, hdet]
        linarith [(abs_le.mp hp1).1, (abs_le.mp hp2).1, (abs_le.mp hp3).2,
          (abs_le.mp hp4).2, (abs_le.mp hp5).1, (abs_le.mp hp6).2]
      let sv := sqSideVerts m c q
      let Qa := gv sv.1
      let Qb := gv sv.2
      let Pc := mkCubePt (sqCenterNom2D m c) 0
      let Pa := mkCubePt (gridVertNom2D m sv.1) 0
      let Pb := mkCubePt (gridVertNom2D m sv.2) 0
      let da0 := (Qa 0 - Pa 0) - (Q_c 0 - Pc 0)
      let da1 := (Qa 1 - Pa 1) - (Q_c 1 - Pc 1)
      let db0 := (Qb 0 - Pb 0) - (Q_c 0 - Pc 0)
      let db1 := (Qb 1 - Pb 1) - (Q_c 1 - Pc 1)
      have hda0 : |da0| ≤ h / 8 := by
        have h1 := (hSkel.1 sv.1).1 0
        have h2 := hBox 0
        have h3 := abs_sub (Qa 0 - Pa 0) (Q_c 0 - Pc 0)
        dsimp only [da0, Qa, Pa, Pc, h] at *
        linarith
      have hda1 : |da1| ≤ h / 8 := by
        have h1 := (hSkel.1 sv.1).1 1
        have h2 := hBox 1
        have h3 := abs_sub (Qa 1 - Pa 1) (Q_c 1 - Pc 1)
        dsimp only [da1, Qa, Pa, Pc, h] at *
        linarith
      have hdb0 : |db0| ≤ h / 8 := by
        have h1 := (hSkel.1 sv.2).1 0
        have h2 := hBox 0
        have h3 := abs_sub (Qb 0 - Pb 0) (Q_c 0 - Pc 0)
        dsimp only [db0, Qb, Pb, Pc, h] at *
        linarith
      have hdb1 : |db1| ≤ h / 8 := by
        have h1 := (hSkel.1 sv.2).1 1
        have h2 := hBox 1
        have h3 := abs_sub (Qb 1 - Pb 1) (Q_c 1 - Pc 1)
        dsimp only [db1, Qb, Pb, Pc, h] at *
        linarith
      have hc2_eq : (crossR3 (Qa - Q_c) (Qb - Q_c)) 2 =
          ((Pa 0 - Pc 0) + da0) * ((Pb 1 - Pc 1) + db1) -
          ((Pa 1 - Pc 1) + da1) * ((Pb 0 - Pc 0) + db0) := by
        dsimp only [da0, da1, db0, db1]
        simp only [crossR3_2, PiLp.sub_apply]
        ring
      have habs_pos : |h / 2| = h / 2 := abs_of_pos (by linarith)
      have habs_neg : |-(h / 2)| = h / 2 := by rw [abs_neg, habs_pos]
      have hc2_pos : 0 < (crossR3 (Qa - Q_c) (Qb - Q_c)) 2 := by
        rw [hc2_eq]
        apply hAreaEst (Pa 0 - Pc 0) (Pa 1 - Pc 1) (Pb 0 - Pc 0) (Pb 1 - Pc 1)
          da0 da1 db0 db1 _ _ _ _ _ hda0 hda1 hdb0 hdb1
        all_goals
          dsimp only [Pa, Pb, Pc, sv, mkCubePt]
          simp only [mkR3_0, mkR3_1]
          rcases q with ⟨_ | _ | _ | _ | qn, hq⟩
          all_goals try omega
          all_goals dsimp only [sqSideVerts, gridVertNom2D, sqCenterNom2D, h]
          all_goals simp only [Nat.cast_add, Nat.cast_one]
          all_goals
            first
            | (rw [show (-1 + (c.1.val : ℝ) / (m : ℝ)) - (-1 + ((c.1.val : ℝ) + 1 / 2) / (m : ℝ)) =
                  -(1 / (m : ℝ) / 2) by ring]; exact habs_neg)
            | (rw [show (-1 + ((c.1.val : ℝ) + 1) / (m : ℝ)) - (-1 + ((c.1.val : ℝ) + 1 / 2) / (m : ℝ)) =
                  1 / (m : ℝ) / 2 by ring]; exact habs_pos)
            | (rw [show (-1 + (c.2.val : ℝ) / (m : ℝ)) - (-1 + ((c.2.val : ℝ) + 1 / 2) / (m : ℝ)) =
                  -(1 / (m : ℝ) / 2) by ring]; exact habs_neg)
            | (rw [show (-1 + ((c.2.val : ℝ) + 1) / (m : ℝ)) - (-1 + ((c.2.val : ℝ) + 1 / 2) / (m : ℝ)) =
                  1 / (m : ℝ) / 2 by ring]; exact habs_pos)
            | ring
      intro hzero
      rw [hzero] at hc2_pos
      simp at hc2_pos
    · dsimp only
      rintro τ₁ τ₂ hDisj M hM h₁ hh₁ h₂ hh₂ hdL x s t hx₁_eq hx₂_eq ⟨hx₁, hx₂⟩
      have hPair := hSkel.2.2.2.2.2.2 τ₁ τ₂ hDisj M hM
      by_cases hb₁ : isBdryCrossTri m τ₁
      · by_cases hb₂ : isBdryCrossTri m τ₂
        · let sv₁ := sqSideVerts m τ₁.1 τ₁.2
          have hWallEx : ∃ h_wall ∈ pullbackCubePlanes 1,
              h_wall.1 ≠ 0 ∧ h_wall.1 2 = 0 ∧
              inner ℝ h_wall.1 (gv sv₁.1) = 1 ∧ inner ℝ h_wall.1 (gv sv₁.2) = 1 := by
            rcases hb₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · refine ⟨(BraidClosure.mkR3 (-1) 0 0, 1), by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 0) hz; simp [mkR3_0] at this
              · rw [inner_r3_eq, (hSkel.1 sv₁.1).2.1 ha]; simp [mkR3_0, mkR3_1, mkR3_2]
              · rw [inner_r3_eq, (hSkel.1 sv₁.2).2.1 hb]; simp [mkR3_0, mkR3_1, mkR3_2]
            · refine ⟨(BraidClosure.mkR3 1 0 0, 1), by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 0) hz; simp [mkR3_0] at this
              · rw [inner_r3_eq, (hSkel.1 sv₁.1).2.2.1 ha]; simp [mkR3_0, mkR3_1, mkR3_2]
              · rw [inner_r3_eq, (hSkel.1 sv₁.2).2.2.1 hb]; simp [mkR3_0, mkR3_1, mkR3_2]
            · refine ⟨(BraidClosure.mkR3 0 (-1) 0, 1), by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 1) hz; simp [mkR3_1] at this
              · rw [inner_r3_eq, (hSkel.1 sv₁.1).2.2.2.1 ha]; simp [mkR3_0, mkR3_1, mkR3_2]
              · rw [inner_r3_eq, (hSkel.1 sv₁.2).2.2.2.1 hb]; simp [mkR3_0, mkR3_1, mkR3_2]
            · refine ⟨(BraidClosure.mkR3 0 1 0, 1), by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 1) hz; simp [mkR3_1] at this
              · rw [inner_r3_eq, (hSkel.1 sv₁.1).2.2.2.2 ha]; simp [mkR3_0, mkR3_1, mkR3_2]
              · rw [inner_r3_eq, (hSkel.1 sv₁.2).2.2.2.2 hb]; simp [mkR3_0, mkR3_1, mkR3_2]
          obtain ⟨h_wall, hw_mem, hw_nz, hw2, hw_a, hw_b⟩ := hWallEx
          have hh₁_nz : h₁.1 ≠ 0 := hExt₂Nz h₁ (hExt₁In₂ h₁ hh₁)
          have hh₂_nz : h₂.1 ≠ 0 := hExt₂Nz h₂ (hExt₁In₂ h₂ hh₂)
          have hNotBothCop : ¬ IsCoplanarPlanePair h_wall h₁ ∨ ¬ IsCoplanarPlanePair h_wall h₂ := by
            by_contra hnb
            push Not at hnb
            have heq1 := (hCopIff h_wall h₁ hw_nz hh₁_nz).mp hnb.1
            have heq2 := (hCopIff h_wall h₂ hw_nz hh₂_nz).mp hnb.2
            have hcop12 := (hCopIff h₁ h₂ hh₁_nz hh₂_nz).mpr (heq1.symm.trans heq2)
            exact hdL hcop12.1
          have hCut7c := hPair.2.2.1 hb₁ hb₂ s t (hx₁_eq.symm.trans hx₂_eq) h_wall hw_mem ⟨hw2, hw_a, hw_b⟩
          rcases hNotBothCop with hnc1 | hnc2
          · exact hCut7c h₁ hh₁ hnc1 (hx₁_eq ▸ hx₁)
          · exact hCut7c h₂ hh₂ hnc2 (hx₁_eq ▸ hx₂)
        · exact hPair.2.1 (Or.inr hb₂) s t (hx₁_eq.symm.trans hx₂_eq)
      · exact hPair.2.1 (Or.inl hb₁) s t (hx₁_eq.symm.trans hx₂_eq)
    · intro τ M h₁ h₂ hM hh₁ hh₂ hdL
      dsimp only
      by_contra hBoth
      push Not at hBoth
      rcases hBoth with ⟨hc0, hc1⟩
      let sv := sqSideVerts m τ.1 τ.2
      let u_g := gv sv.2 - gv sv.1
      let d_L := crossR3 h₁.1 h₂.1
      let p₀ := mcPlaneInterPt h₁ h₂
      let p₁ := p₀ + d_L
      have hu_g : u_g ≠ 0 := (hSkel.2.2.2.2.1 τ).1
      obtain ⟨M_inv, hMinv_mem, hLeft, _hRight⟩ := (hSys.2.2.1 M hM).2
      have ha0_eq : M p₀ - gv sv.1 = (inner ℝ (M p₀ - gv sv.1) u_g / inner ℝ u_g u_g) • u_g :=
        collinear_of_cross_eq_zero hu_g hc0
      have ha1_eq : M p₁ - gv sv.1 = (inner ℝ (M p₁ - gv sv.1) u_g / inner ℝ u_g u_g) • u_g :=
        collinear_of_cross_eq_zero hu_g hc1
      let a₀ := inner ℝ (M p₀ - gv sv.1) u_g / inner ℝ u_g u_g
      let a₁ := inner ℝ (M p₁ - gv sv.1) u_g / inner ℝ u_g u_g
      have hMp0 : M p₀ = gv sv.1 + a₀ • u_g := by
        change M p₀ = gv sv.1 + (inner ℝ (M p₀ - gv sv.1) u_g / inner ℝ u_g u_g) • u_g
        rw [← ha0_eq]; abel
      have hMp1 : M p₁ = gv sv.1 + a₁ • u_g := by
        change M p₁ = gv sv.1 + (inner ℝ (M p₁ - gv sv.1) u_g / inner ℝ u_g u_g) • u_g
        rw [← ha1_eq]; abel
      have hda_ne : a₁ - a₀ ≠ 0 := by
        intro hsub
        have ha_eq : a₁ = a₀ := sub_eq_zero.mp hsub
        have hMeq : M p₁ = M p₀ := by rw [hMp1, hMp0, ha_eq]
        have hp_eq : p₁ = p₀ := by rw [← hLeft p₁, hMeq, hLeft p₀]
        have hd_zero : d_L = 0 := by
          have : p₀ + d_L = p₀ := hp_eq
          simpa using this
        exact hdL hd_zero
      have hMdL : M.linear d_L = (a₁ - a₀) • u_g := by
        have hlin : M.linear (p₁ - p₀) = M p₁ - M p₀ := by
          simpa only [vsub_eq_sub] using M.linear_apply_vsub p₁ p₀
        have hp10 : p₁ - p₀ = d_L := add_sub_cancel_left p₀ d_L
        rw [hp10] at hlin
        rw [hlin, hMp1, hMp0, sub_smul]
        abel
      have hgv1_M : M (p₀ + (-a₀ / (a₁ - a₀)) • d_L) = gv sv.1 := by
        rw [affine_map_add_smul, hMdL, smul_smul, div_mul_cancel₀ _ hda_ne, hMp0, neg_smul]
        abel
      have hgv2_M : M (p₀ + ((1 - a₀) / (a₁ - a₀)) • d_L) = gv sv.2 := by
        rw [affine_map_add_smul, hMdL, smul_smul, div_mul_cancel₀ _ hda_ne, hMp0]
        dsimp only [u_g]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hMinv1 : M_inv (gv sv.1) = p₀ + (-a₀ / (a₁ - a₀)) • d_L := by
        rw [← hgv1_M, hLeft]
      have hMinv2 : M_inv (gv sv.2) = p₀ + ((1 - a₀) / (a₁ - a₀)) • d_L := by
        rw [← hgv2_M, hLeft]
      have hIn1 := ((hPlaneInterPt h₁ h₂ hdL).2.2 (M_inv (gv sv.1))).mpr ⟨_, hMinv1⟩
      have hIn2 := ((hPlaneInterPt h₁ h₂ hdL).2.2 (M_inv (gv sv.2))).mpr ⟨_, hMinv2⟩
      let h₁'' := pullbackPlane3 M_inv h₁
      let h₂'' := pullbackPlane3 M_inv h₂
      have hh₁''_mem : h₁'' ∈ extPlanes₂ := hPullExt₁ M_inv hMinv_mem h₁ hh₁
      have hh₂''_mem : h₂'' ∈ extPlanes₂ := hPullExt₁ M_inv hMinv_mem h₂ hh₂
      have hg1_h1 : inner ℝ h₁''.1 (gv sv.1) = h₁''.2 := (hPullChar M_inv h₁ (gv sv.1) 0).2.mpr hIn1.1
      have hg2_h1 : inner ℝ h₁''.1 (gv sv.2) = h₁''.2 := (hPullChar M_inv h₁ (gv sv.2) 0).2.mpr hIn2.1
      have hg1_h2 : inner ℝ h₂''.1 (gv sv.1) = h₂''.2 := (hPullChar M_inv h₂ (gv sv.1) 0).2.mpr hIn1.2
      have hg2_h2 : inner ℝ h₂''.1 (gv sv.2) = h₂''.2 := (hPullChar M_inv h₂ (gv sv.2) 0).2.mpr hIn2.2
      by_cases hb : isBdryCrossTri m τ
      · have hAbsInt : ∀ k : ℕ, 0 < k → k < 2 * m → |-1 + (k : ℝ) / (m : ℝ)| < 1 := by
          intro k hk0 hk2
          have hk0_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
          have hk2_r : (k : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hk2
          have hdiv0 : 0 < (k : ℝ) / (m : ℝ) := div_pos hk0_r hm_pos
          have hdiv2 : (k : ℝ) / (m : ℝ) < 2 := (div_lt_iff₀ hm_pos).mpr (by linarith)
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hNomZero : (-1 : ℝ) + ((0 : ℕ) : ℝ) / (m : ℝ) = -1 := by simp
        have hNom2m : (-1 : ℝ) + ((2 * m : ℕ) : ℝ) / (m : ℝ) = 1 := by
          push_cast; field_simp [hm_ne]; ring
        have hOpenEx : ∃ (u_open : GridVert m) (h_wall : R3 × ℝ),
            (u_open = sv.1 ∨ u_open = sv.2) ∧
            h_wall ∈ pullbackCubePlanes 1 ∧
            h_wall.1 ≠ 0 ∧
            h_wall.1 2 = 0 ∧
            inner ℝ h_wall.1 (mkCubePt (gridVertNom2D m u_open) 0) = 1 ∧
            |(gridVertNom2D m u_open).1| ≠ |(gridVertNom2D m u_open).2| := by
          rcases τ with ⟨c, ⟨_ | _ | _ | _ | qn, hq⟩⟩
          · have hsv_eq : sv =
                ((⟨c.1.val, Nat.lt_succ_of_lt c.1.isLt⟩, ⟨c.2.val, Nat.lt_succ_of_lt c.2.isLt⟩),
                 (⟨c.1.val + 1, Nat.succ_lt_succ c.1.isLt⟩, ⟨c.2.val, Nat.lt_succ_of_lt c.2.isLt⟩)) := rfl
            have hb' : isBdryCrossTri m (c, ⟨0, hq⟩) := hb
            change (c.1.val = 0 ∧ c.1.val + 1 = 0) ∨ (c.1.val = 2 * m ∧ c.1.val + 1 = 2 * m) ∨
              (c.2.val = 0 ∧ c.2.val = 0) ∨ (c.2.val = 2 * m ∧ c.2.val = 2 * m) at hb'
            have hc1_lt : c.1.val < 2 * m := c.1.isLt
            have hc2_lt : c.2.val < 2 * m := c.2.isLt
            have hcy : c.2.val = 0 := by omega
            by_cases hcx : c.1.val = 0
            · refine ⟨sv.2, (BraidClosure.mkR3 0 (-1) 0, 1), Or.inr rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 1) hz; simp [mkR3_1] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcy, hNomZero]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcx, hcy, hNomZero, abs_neg, abs_one]
                exact ne_of_lt (hAbsInt 1 (by omega) (by omega))
            · refine ⟨sv.1, (BraidClosure.mkR3 0 (-1) 0, 1), Or.inl rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 1) hz; simp [mkR3_1] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcy, hNomZero]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcy, hNomZero, abs_neg, abs_one]
                exact ne_of_lt (hAbsInt c.1.val (by omega) hc1_lt)
          · have hsv_eq : sv =
                ((⟨c.1.val + 1, Nat.succ_lt_succ c.1.isLt⟩, ⟨c.2.val, Nat.lt_succ_of_lt c.2.isLt⟩),
                 (⟨c.1.val + 1, Nat.succ_lt_succ c.1.isLt⟩, ⟨c.2.val + 1, Nat.succ_lt_succ c.2.isLt⟩)) := rfl
            have hb' : isBdryCrossTri m (c, ⟨1, hq⟩) := hb
            change (c.1.val + 1 = 0 ∧ c.1.val + 1 = 0) ∨ (c.1.val + 1 = 2 * m ∧ c.1.val + 1 = 2 * m) ∨
              (c.2.val = 0 ∧ c.2.val + 1 = 0) ∨ (c.2.val = 2 * m ∧ c.2.val + 1 = 2 * m) at hb'
            have hc1_lt : c.1.val < 2 * m := c.1.isLt
            have hc2_lt : c.2.val < 2 * m := c.2.isLt
            have hcx : c.1.val + 1 = 2 * m := by omega
            by_cases hcy : c.2.val = 0
            · refine ⟨sv.2, (BraidClosure.mkR3 1 0 0, 1), Or.inr rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 0) hz; simp [mkR3_0] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcx, hNom2m]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcx, hcy, hNom2m, abs_one]
                exact ne_of_gt (hAbsInt 1 (by omega) (by omega))
            · refine ⟨sv.1, (BraidClosure.mkR3 1 0 0, 1), Or.inl rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 0) hz; simp [mkR3_0] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcx, hNom2m]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcx, hNom2m, abs_one]
                exact ne_of_gt (hAbsInt c.2.val (by omega) hc2_lt)
          · have hsv_eq : sv =
                ((⟨c.1.val + 1, Nat.succ_lt_succ c.1.isLt⟩, ⟨c.2.val + 1, Nat.succ_lt_succ c.2.isLt⟩),
                 (⟨c.1.val, Nat.lt_succ_of_lt c.1.isLt⟩, ⟨c.2.val + 1, Nat.succ_lt_succ c.2.isLt⟩)) := rfl
            have hb' : isBdryCrossTri m (c, ⟨2, hq⟩) := hb
            change (c.1.val + 1 = 0 ∧ c.1.val = 0) ∨ (c.1.val + 1 = 2 * m ∧ c.1.val = 2 * m) ∨
              (c.2.val + 1 = 0 ∧ c.2.val + 1 = 0) ∨ (c.2.val + 1 = 2 * m ∧ c.2.val + 1 = 2 * m) at hb'
            have hc1_lt : c.1.val < 2 * m := c.1.isLt
            have hc2_lt : c.2.val < 2 * m := c.2.isLt
            have hcy : c.2.val + 1 = 2 * m := by omega
            by_cases hcx : c.1.val = 0
            · refine ⟨sv.1, (BraidClosure.mkR3 0 1 0, 1), Or.inl rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 1) hz; simp [mkR3_1] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcy, hNom2m]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcx, hcy, hNom2m, abs_one]
                exact ne_of_lt (hAbsInt 1 (by omega) (by omega))
            · refine ⟨sv.2, (BraidClosure.mkR3 0 1 0, 1), Or.inr rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 1) hz; simp [mkR3_1] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcy, hNom2m]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcy, hNom2m, abs_one]
                exact ne_of_lt (hAbsInt c.1.val (by omega) hc1_lt)
          · have hsv_eq : sv =
                ((⟨c.1.val, Nat.lt_succ_of_lt c.1.isLt⟩, ⟨c.2.val + 1, Nat.succ_lt_succ c.2.isLt⟩),
                 (⟨c.1.val, Nat.lt_succ_of_lt c.1.isLt⟩, ⟨c.2.val, Nat.lt_succ_of_lt c.2.isLt⟩)) := rfl
            have hb' : isBdryCrossTri m (c, ⟨3, hq⟩) := hb
            change (c.1.val = 0 ∧ c.1.val = 0) ∨ (c.1.val = 2 * m ∧ c.1.val = 2 * m) ∨
              (c.2.val + 1 = 0 ∧ c.2.val = 0) ∨ (c.2.val + 1 = 2 * m ∧ c.2.val = 2 * m) at hb'
            have hc1_lt : c.1.val < 2 * m := c.1.isLt
            have hc2_lt : c.2.val < 2 * m := c.2.isLt
            have hcx : c.1.val = 0 := by omega
            by_cases hcy : c.2.val = 0
            · refine ⟨sv.1, (BraidClosure.mkR3 (-1) 0 0, 1), Or.inl rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 0) hz; simp [mkR3_0] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcx, hNomZero]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcx, hcy, hNomZero, abs_neg, abs_one]
                exact ne_of_gt (hAbsInt 1 (by omega) (by omega))
            · refine ⟨sv.2, (BraidClosure.mkR3 (-1) 0 0, 1), Or.inr rfl, by simp [pullbackCubePlanes], ?_, rfl, ?_, ?_⟩
              · intro hz; have := congr_arg (fun v : R3 => v 0) hz; simp [mkR3_0] at this
              · rw [hsv_eq]; dsimp only [gridVertNom2D, mkCubePt]
                rw [inner_r3_eq, mkR3_0, mkR3_1, mkR3_2, mkR3_0, mkR3_1, mkR3_2, hcx, hNomZero]
                ring
              · rw [hsv_eq]; dsimp only [gridVertNom2D]
                rw [hcx, hNomZero, abs_neg, abs_one]
                exact ne_of_gt (hAbsInt c.2.val (by omega) hc2_lt)
          · omega
        obtain ⟨u_open, h_wall, hu_mem, hw_mem, hw_nz, hw2, hw_in, hw_abs⟩ := hOpenEx
        have hu_h1 : inner ℝ h₁''.1 (gv u_open) = h₁''.2 := by
          rcases hu_mem with rfl | rfl <;> assumption
        have hu_h2 : inner ℝ h₂''.1 (gv u_open) = h₂''.2 := by
          rcases hu_mem with rfl | rfl <;> assumption
        have hcop1 : IsCoplanarPlanePair h_wall h₁'' := by
          by_contra hnc
          exact hSkel.2.2.1 u_open h_wall hw_mem ⟨hw2, hw_in, hw_abs⟩ h₁'' hh₁''_mem hnc hu_h1
        have hcop2 : IsCoplanarPlanePair h_wall h₂'' := by
          by_contra hnc
          exact hSkel.2.2.1 u_open h_wall hw_mem ⟨hw2, hw_in, hw_abs⟩ h₂'' hh₂''_mem hnc hu_h2
        have hh₁''_nz : h₁''.1 ≠ 0 := hExt₂Nz h₁'' hh₁''_mem
        have hh₂''_nz : h₂''.1 ≠ 0 := hExt₂Nz h₂'' hh₂''_mem
        have heq1 := (hCopIff h_wall h₁'' hw_nz hh₁''_nz).mp hcop1
        have heq2 := (hCopIff h_wall h₂'' hw_nz hh₂''_nz).mp hcop2
        have heq12'' : {x : R3 | inner ℝ h₁''.1 x = h₁''.2} = {x : R3 | inner ℝ h₂''.1 x = h₂''.2} :=
          heq1.symm.trans heq2
        have heq12 : {y : R3 | inner ℝ h₁.1 y = h₁.2} = {y : R3 | inner ℝ h₂.1 y = h₂.2} := by
          ext y
          simp only [Set.mem_ofPred_eq]
          have hc_y1 := (hPullChar M_inv h₁ (M y) 0).2
          have hc_y2 := (hPullChar M_inv h₂ (M y) 0).2
          rw [hLeft y] at hc_y1 hc_y2
          have hmem : (M y ∈ {x : R3 | inner ℝ h₁''.1 x = h₁''.2}) ↔
              (M y ∈ {x : R3 | inner ℝ h₂''.1 x = h₂''.2}) := by rw [heq12'']
          simp only [Set.mem_ofPred_eq] at hmem
          exact hc_y1.symm.trans (hmem.trans hc_y2)
        have hh₁_nz : h₁.1 ≠ 0 := hExt₂Nz h₁ (hExt₁In₂ h₁ hh₁)
        have hh₂_nz : h₂.1 ≠ 0 := hExt₂Nz h₂ (hExt₁In₂ h₂ hh₂)
        exact hdL ((hCopIff h₁ h₂ hh₁_nz hh₂_nz).mpr heq12).1
      · have hdiff0 : inner ℝ h₁''.1 (gv sv.2 - gv sv.1) = 0 := by
          rw [inner_sub_right, hg2_h1, hg1_h1, sub_self]
        exact (hSkel.2.2.2.2.1 τ).2 hb h₁'' hh₁''_mem hdiff0
  
  have hS3 : ∀ (c : Fin (2 * m) × Fin (2 * m)) (Q_c : R3),
      (∀ k : Fin 3, |Q_c k - (mkCubePt (sqCenterNom2D m c) 0) k| < ρ_gp) →
      (∀ p ∈ scspLocalSqAvoidPlanes m allMaps extPlanes₁ extPlanes₂ gv c,
        p.1 ≠ 0 → inner ℝ p.1 Q_c ≠ p.2) →
      IsSingleSquareLocalGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv c Q_c := by
    intro c Q_c hBox hAv
    have hMapInv := hSys.2.2.1
    have hExt₂Nz := hSys.2.2.2.2.2.2.1
    have hAvoidDir := hAlg.2.2.2.2.2.1
    have hAvoidLine := hAlg.2.2.2.2.2.2.1
    have hCofactor := hAlg.2.2.2.2.2.2.2
    have hMemVerts : ∀ v : GridVert m, v ∈ scspAllGridVerts m := by
      rintro ⟨ix, iy⟩
      dsimp only [scspAllGridVerts]
      rw [List.mem_flatMap]
      exact ⟨ix, List.mem_finRange ix, List.mem_map.mpr ⟨iy, List.mem_finRange iy, rfl⟩⟩
    have hMemTris : ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4, τ' ∈ allCrossTriIndices m := by
      rintro ⟨⟨ix, iy⟩, q'⟩
      dsimp only [allCrossTriIndices]
      rw [List.mem_flatMap]
      refine ⟨ix, List.mem_finRange ix, ?_⟩
      rw [List.mem_flatMap]
      exact ⟨iy, List.mem_finRange iy, List.mem_map.mpr ⟨q', List.mem_finRange q', rfl⟩⟩
    have hGridDiffNe : ∀ (τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (M' : R3 →ᵃ[ℝ] R3),
        M' ∈ allMaps →
        let sv' := sqSideVerts m τ'.1 τ'.2
        M' (gv sv'.2) - M' (gv sv'.1) ≠ 0 := by
      intro τ' M' hM'
      dsimp only
      intro hsub
      have hinj := (hMapInv M' hM').1.1
      have heq : gv (sqSideVerts m τ'.1 τ'.2).2 = gv (sqSideVerts m τ'.1 τ'.2).1 :=
        hinj (sub_eq_zero.mp hsub)
      exact (hSkel.2.2.2.2.1 τ').1 (sub_eq_zero.mpr heq)
    refine ⟨⟨hBox, ?_⟩, ?_, ?_⟩
    · intro h hh
      refine hAv h ?_ (hExt₂Nz h hh)
      dsimp only [scspLocalSqAvoidPlanes]
      simp only [List.mem_append, or_assoc]
      exact Or.inl hh
    · intro τ' M' hM'
      dsimp only
      let sv' := sqSideVerts m τ'.1 τ'.2
      refine hAvoidDir (M' (gv sv'.1)) (M' (gv sv'.2) - M' (gv sv'.1)) Q_c
        (hGridDiffNe τ' M' hM') ?_
      intro p hp hp_nz
      refine hAv p ?_ hp_nz
      dsimp only [scspLocalSqAvoidPlanes]
      simp only [List.mem_append, or_assoc]
      refine Or.inr (Or.inl ?_)
      rw [List.mem_flatMap]
      refine ⟨τ', hMemTris τ', ?_⟩
      rw [List.mem_flatMap]
      exact ⟨M', hM', hp⟩
    · intro q
      dsimp only
      let sv := sqSideVerts m c q
      let Qa := gv sv.1
      let Qb := gv sv.2
      let ur := Qb - Qa
      let n_Δ := crossR3 (Qa - Q_c) (Qb - Q_c)
      have hn_Δ : n_Δ ≠ 0 := hStatic.1 c q Q_c hBox
      have hur_ne : ur ≠ 0 := (hSkel.2.2.2.2.1 (c, q)).1
      have hInQuad : ∀ p : R3 × ℝ,
          (let staticPts := scspStaticAvoidPts m allMaps extPlanes₁ gv
           let b1Planes : List (R3 × ℝ) :=
             extPlanes₂.flatMap fun g => [(g.1, inner ℝ g.1 Qa), (g.1, inner ℝ g.1 Qb)]
           let b2Planes : List (R3 × ℝ) :=
             (allCrossTriIndices m).flatMap fun τ' =>
               let sv' := sqSideVerts m τ'.1 τ'.2
               allMaps.map fun M' =>
                 let ng := crossR3 (M' (gv sv'.2) - M' (gv sv'.1)) ur
                 (ng, inner ℝ ng Qa)
           let b3Planes : List (R3 × ℝ) :=
             staticPts.map fun w =>
               let nw := crossR3 ur (w - Qa)
               (nw, inner ℝ nw Qa)
           let b4Planes : List (R3 × ℝ) :=
             ([Qa, Qb] : List R3).flatMap fun Qv =>
               ((scspAllGridVerts m).flatMap fun w =>
                 allMaps.flatMap fun M' =>
                   mcAvoidDirPlanes3 Qv (M' (gv w) - Qv)) ++
               ((allCrossTriIndices m).flatMap fun τ' =>
                 let sv' := sqSideVerts m τ'.1 τ'.2
                 allMaps.flatMap fun M' =>
                   mcAvoidLineFromPtPlanes3 Qv (M' (gv sv'.1)) (M' (gv sv'.2) - M' (gv sv'.1)))
           p ∈ b1Planes ∨ p ∈ b2Planes ∨ p ∈ b3Planes ∨ p ∈ b4Planes) →
          p ∈ scspLocalSqAvoidPlanes m allMaps extPlanes₁ extPlanes₂ gv c := by
        intro p hp
        dsimp only [scspLocalSqAvoidPlanes]
        simp only [List.mem_append, or_assoc]
        refine Or.inr (Or.inr ?_)
        rw [List.mem_flatMap]
        refine ⟨q, List.mem_finRange q, ?_⟩
        simp only [List.mem_append, or_assoc]
        exact hp
      have hB3Rule : ∀ w ∈ scspStaticAvoidPts m allMaps extPlanes₁ gv,
          crossR3 ur (w - Qa) ≠ 0 → inner ℝ n_Δ (w - Q_c) ≠ 0 := by
        intro w hw hnw hzero
        let nw := crossR3 ur (w - Qa)
        have hmem : (nw, inner ℝ nw Qa) ∈ scspLocalSqAvoidPlanes m allMaps extPlanes₁ extPlanes₂ gv c := by
          refine hInQuad (nw, inner ℝ nw Qa) (Or.inr (Or.inr (Or.inl ?_)))
          exact List.mem_map.mpr ⟨w, hw, rfl⟩
        have hne := hAv (nw, inner ℝ nw Qa) hmem hnw
        dsimp only at hne
        have hid := inner_tri_normal_sub Q_c Qa Qb w
        change inner ℝ n_Δ (w - Q_c) = inner ℝ nw Qa - inner ℝ nw Q_c at hid
        rw [hzero] at hid
        exact hne (sub_eq_zero.mp hid.symm).symm
      have hMemStatic : ∀ (M' : R3 →ᵃ[ℝ] R3) (z : R3), M' ∈ allMaps →
          (z ∈ (scspAllGridVerts m).map gv ∨
           z ∈ (allCrossTriIndices m).flatMap (fun τ' =>
             let sv' := sqSideVerts m τ'.1 τ'.2
             extPlanes₁.map (fun h => mcLinePlaneHit (gv sv'.1) (gv sv'.2 - gv sv'.1) h)) ∨
           z ∈ (allCrossTriIndices m).flatMap (fun τ' =>
             let sv' := sqSideVerts m τ'.1 τ'.2
             extPlanes₁.flatMap (fun h₁ =>
               extPlanes₁.map (fun h₂ =>
                 mcLineLineHit (gv sv'.1) (gv sv'.2 - gv sv'.1)
                   (mcPlaneInterPt h₁ h₂) (crossR3 h₁.1 h₂.1)))) ∨
           z ∈ extPlanes₁.flatMap (fun h₁ =>
             extPlanes₁.flatMap (fun h₂ =>
               let p₀ := mcPlaneInterPt h₁ h₂
               [p₀, p₀ + crossR3 h₁.1 h₂.1]))) →
          M' z ∈ scspStaticAvoidPts m allMaps extPlanes₁ gv := by
        intro M' z hM' hz
        dsimp only [scspStaticAvoidPts]
        rw [List.mem_flatMap]
        refine ⟨M', hM', List.mem_map.mpr ⟨z, ?_, rfl⟩⟩
        simp only [List.mem_append, or_assoc]
        exact hz
      refine ⟨⟨hn_Δ, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h hh
        have hh_nz : h.1 ≠ 0 := hExt₂Nz h hh
        have hQa_ne : inner ℝ h.1 (Qa - Q_c) ≠ 0 := by
          intro h0
          have hmem : (h.1, inner ℝ h.1 Qa) ∈
              scspLocalSqAvoidPlanes m allMaps extPlanes₁ extPlanes₂ gv c := by
            refine hInQuad _ (Or.inl ?_)
            rw [List.mem_flatMap]
            exact ⟨h, hh, by simp⟩
          apply hAv (h.1, inner ℝ h.1 Qa) hmem hh_nz
          dsimp only
          rw [inner_sub_right] at h0
          linarith
        have hQb_ne : inner ℝ h.1 (Qb - Q_c) ≠ 0 := by
          intro h0
          have hmem : (h.1, inner ℝ h.1 Qb) ∈
              scspLocalSqAvoidPlanes m allMaps extPlanes₁ extPlanes₂ gv c := by
            refine hInQuad _ (Or.inl ?_)
            rw [List.mem_flatMap]
            exact ⟨h, hh, by simp⟩
          apply hAv (h.1, inner ℝ h.1 Qb) hmem hh_nz
          dsimp only
          rw [inner_sub_right] at h0
          linarith
        have horth : inner ℝ n_Δ (Qa - Q_c) = 0 := crossR3_orth_left (Qa - Q_c) (Qb - Q_c)
        exact ⟨cross_ne_zero_of_inner_orth_ne hn_Δ horth hQa_ne, hQa_ne, hQb_ne⟩
      · intro τ' hDisj M' hM'
        let sv' := sqSideVerts m τ'.1 τ'.2
        let ng := crossR3 (M' (gv sv'.2) - M' (gv sv'.1)) ur
        have hng_ne : ng ≠ 0 :=
          crossR3_ne_symm (hSkel.2.2.2.2.2.2 (c, q) τ' hDisj M' hM').1
        have hmem : (ng, inner ℝ ng Qa) ∈
            scspLocalSqAvoidPlanes m allMaps extPlanes₁ extPlanes₂ gv c := by
          refine hInQuad _ (Or.inr (Or.inl ?_))
          rw [List.mem_flatMap]
          exact ⟨τ', hMemTris τ', List.mem_map.mpr ⟨M', hM', rfl⟩⟩
        have hne := hAv (ng, inner ℝ ng Qa) hmem hng_ne
        dsimp only at hne
        intro h0
        have hid := inner_tri_normal_dir Q_c Qa Qb (M' (gv sv'.2) - M' (gv sv'.1))
        change inner ℝ n_Δ (M' (gv sv'.2) - M' (gv sv'.1)) = inner ℝ ng Q_c - inner ℝ ng Qa at hid
        rw [h0] at hid
        exact hne (sub_eq_zero.mp hid.symm)
      · intro M' hM' v hv
        refine hB3Rule (M' (gv v)) ?_
          (crossR3_ne_symm ((hSkel.2.2.2.2.2.1 M' hM').2 v (c, q) hv))
        exact hMemStatic M' (gv v) hM' (Or.inl (List.mem_map.mpr ⟨v, hMemVerts v, rfl⟩))
      · intro τ' hnb hDisj M' hM' h hh
        let sv' := sqSideVerts m τ'.1 τ'.2
        let z₀ := mcLinePlaneHit (gv sv'.1) (gv sv'.2 - gv sv'.1) h
        have hz₀_mem : M' z₀ ∈ scspStaticAvoidPts m allMaps extPlanes₁ gv := by
          refine hMemStatic M' z₀ hM' (Or.inr (Or.inl ?_))
          rw [List.mem_flatMap]
          exact ⟨τ', hMemTris τ', List.mem_map.mpr ⟨h, hh, rfl⟩⟩
        refine hB3Rule (M' z₀) hz₀_mem ?_
        intro hnw0
        have hcol := collinear_of_cross_eq_zero hur_ne (crossR3_eq_zero_symm hnw0)
        let s₀ := inner ℝ (M' z₀ - Qa) ur / inner ℝ ur ur
        have hMz₀_1 : Qa + s₀ • ur = M' z₀ := by
          change Qa + (inner ℝ (M' z₀ - Qa) ur / inner ℝ ur ur) • ur = M' z₀
          rw [← hcol]; abel
        let t₀ := (h.2 - inner ℝ h.1 (gv sv'.1)) / inner ℝ h.1 (gv sv'.2 - gv sv'.1)
        have hMz₀_2 : M' z₀ = M' (gv sv'.1) + t₀ • (M' (gv sv'.2) - M' (gv sv'.1)) :=
          affine_map_line M' (gv sv'.1) (gv sv'.2) t₀
        exact (hSkel.2.2.2.2.2.2 (c, q) τ' hDisj M' hM').2.1 (Or.inr hnb) s₀ t₀
          (hMz₀_1.trans hMz₀_2)
      · intro τ' M' hM' h₁ hh₁ h₂ hh₂ hnw
        let sv' := sqSideVerts m τ'.1 τ'.2
        let z₀ := mcLineLineHit (gv sv'.1) (gv sv'.2 - gv sv'.1)
          (mcPlaneInterPt h₁ h₂) (crossR3 h₁.1 h₂.1)
        refine hB3Rule (M' z₀) ?_ hnw
        refine hMemStatic M' z₀ hM' (Or.inr (Or.inr (Or.inl ?_)))
        rw [List.mem_flatMap]
        refine ⟨τ', hMemTris τ', ?_⟩
        rw [List.mem_flatMap]
        exact ⟨h₁, hh₁, List.mem_map.mpr ⟨h₂, hh₂, rfl⟩⟩
      · intro M' hM' h₁ hh₁ h₂ hh₂ hdL
        let p₀ := mcPlaneInterPt h₁ h₂
        let p₁ := p₀ + crossR3 h₁.1 h₂.1
        have hp₀_mem : M' p₀ ∈ scspStaticAvoidPts m allMaps extPlanes₁ gv := by
          refine hMemStatic M' p₀ hM' (Or.inr (Or.inr (Or.inr ?_)))
          rw [List.mem_flatMap]
          refine ⟨h₁, hh₁, ?_⟩
          rw [List.mem_flatMap]
          exact ⟨h₂, hh₂, by simp [p₀]⟩
        have hp₁_mem : M' p₁ ∈ scspStaticAvoidPts m allMaps extPlanes₁ gv := by
          refine hMemStatic M' p₁ hM' (Or.inr (Or.inr (Or.inr ?_)))
          rw [List.mem_flatMap]
          refine ⟨h₁, hh₁, ?_⟩
          rw [List.mem_flatMap]
          exact ⟨h₂, hh₂, by simp [p₀, p₁]⟩
        rcases hStatic.2.2 (c, q) M' h₁ h₂ hM' hh₁ hh₂ hdL with hc0 | hc1
        · exact Or.inl (hB3Rule (M' p₀) hp₀_mem (crossR3_ne_symm hc0))
        · exact Or.inr (hB3Rule (M' p₁) hp₁_mem (crossR3_ne_symm hc1))
      · intro Qv hQv M' hM' w hw
        have hQv_list : Qv ∈ ([Qa, Qb] : List R3) := by
          dsimp only [Qa, Qb, sv]
          rcases hQv with rfl | rfl <;> simp
        have hMw_ne : M' (gv w) - Qv ≠ 0 := by
          intro h0
          have heq : Qv = M' (gv w) := (sub_eq_zero.mp h0).symm
          rcases hQv with rfl | rfl
          · have hvw : sv.1 ≠ w := fun h => hw (h ▸ Set.mem_insert sv.1 {sv.2})
            exact (hSkel.2.2.2.2.2.1 M' hM').1 sv.1 w hvw heq
          · have hvw : sv.2 ≠ w := fun h => hw (h ▸ Set.mem_insert_of_mem sv.1 rfl)
            exact (hSkel.2.2.2.2.2.1 M' hM').1 sv.2 w hvw heq
        refine hAvoidDir Qv (M' (gv w) - Qv) Q_c hMw_ne ?_
        intro p hp hp_nz
        refine hAv p ?_ hp_nz
        refine hInQuad p (Or.inr (Or.inr (Or.inr ?_)))
        rw [List.mem_flatMap]
        refine ⟨Qv, hQv_list, ?_⟩
        rw [List.mem_append]
        refine Or.inl ?_
        rw [List.mem_flatMap]
        refine ⟨w, hMemVerts w, ?_⟩
        rw [List.mem_flatMap]
        exact ⟨M', hM', hp⟩
      · intro Qv hQv τ' hDisj M' hM'
        let sv' := sqSideVerts m τ'.1 τ'.2
        let pL := M' (gv sv'.1)
        let dL := M' (gv sv'.2) - M' (gv sv'.1)
        have hdL_ne : dL ≠ 0 := hGridDiffNe τ' M' hM'
        have hQv_list : Qv ∈ ([Qa, Qb] : List R3) := by
          dsimp only [Qa, Qb, sv]
          rcases hQv with rfl | rfl <;> simp
        have hCrossQv : crossR3 dL (Qv - pL) ≠ 0 := by
          obtain ⟨M'_inv, hM'inv_mem, hLeft', hRight'⟩ := (hMapInv M' hM').2
          obtain ⟨c_det', hc'_ne, hCof_aff', _⟩ := hCofactor M' M'_inv hLeft' hRight'
          have hv_not : ∃ v : GridVert m, Qv = gv v ∧ v ∉ ({sv'.1, sv'.2} : Set (GridVert m)) := by
            rcases hQv with rfl | rfl
            · exact ⟨sv.1, rfl, Set.disjoint_left.mp hDisj (Set.mem_insert sv.1 {sv.2})⟩
            · exact ⟨sv.2, rfl, Set.disjoint_left.mp hDisj (Set.mem_insert_of_mem sv.1 rfl)⟩
          obtain ⟨v, hQv_eq, hv_disj⟩ := hv_not
          have hw0_ne : crossR3 (gv sv'.2 - gv sv'.1) (M'_inv Qv - gv sv'.1) ≠ 0 := by
            rw [hQv_eq]
            exact crossR3_ne_symm ((hSkel.2.2.2.2.2.1 M'_inv hM'inv_mem).2 v τ' hv_disj)
          let w₀ := crossR3 (gv sv'.2 - gv sv'.1) (M'_inv Qv - gv sv'.1)
          have hRel := hCof_aff' (gv sv'.1) (gv sv'.2) (M'_inv Qv) (M' (gv sv'.1 + w₀))
          rw [hRight' Qv, hLeft' (gv sv'.1 + w₀), add_sub_cancel_left] at hRel
          have hRHS_ne : c_det' * inner ℝ w₀ w₀ ≠ 0 :=
            mul_ne_zero hc'_ne (inner_self_ne_zero.mpr hw0_ne)
          intro hc0
          change inner ℝ (crossR3 dL (Qv - pL)) (M' (gv sv'.1 + w₀) - pL) =
            c_det' * inner ℝ w₀ w₀ at hRel
          rw [hc0, inner_zero_left] at hRel
          exact hRHS_ne hRel.symm
        refine hAvoidLine Qv pL dL Q_c hdL_ne hCrossQv ?_
        intro p hp hp_nz
        refine hAv p ?_ hp_nz
        refine hInQuad p (Or.inr (Or.inr (Or.inr ?_)))
        rw [List.mem_flatMap]
        refine ⟨Qv, hQv_list, ?_⟩
        rw [List.mem_append]
        refine Or.inr ?_
        rw [List.mem_flatMap]
        refine ⟨τ', hMemTris τ', ?_⟩
        rw [List.mem_flatMap]
        exact ⟨M', hM', hp⟩
  
  have hS4 : ∀ (c₁ c₂ : Fin (2 * m) × Fin (2 * m)) (Q_c1 Q_c2 : R3),
      IsSingleSquareLocalGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv c₁ Q_c1 →
      IsSingleSquareLocalGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv c₂ Q_c2 →
      (∀ p ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2,
        p.1 ≠ 0 → inner ℝ p.1 Q_c1 ≠ p.2) →
      ∀ (q₁ q₂ : Fin 4), DisjointCrossTri m (c₁, q₁) (c₂, q₂) →
      ∀ M ∈ allMaps, IsForwardPairTriGP m extPlanes₁ gv (c₁, q₁) (c₂, q₂) Q_c1 Q_c2 M := by
    intro c₁ c₂ Q_c1 Q_c2 hLoc₁ hLoc₂ hAvPair q₁ q₂ hDisj M hM
    let τ₁ : (Fin (2 * m) × Fin (2 * m)) × Fin 4 := (c₁, q₁)
    let τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4 := (c₂, q₂)
    let sv₁ := sqSideVerts m c₁ q₁
    let sv₂ := sqSideVerts m c₂ q₂
    have hDisj_sv : Disjoint ({sv₁.1, sv₁.2} : Set (GridVert m)) {sv₂.1, sv₂.2} := hDisj.2
    let Qa1 := gv sv₁.1
    let Qb1 := gv sv₁.2
    let u₁ := Qb1 - Qa1
    let Qa2 := gv sv₂.1
    let Qb2 := gv sv₂.2
    let u₂ := Qb2 - Qa2
    let MQc2 := M Q_c2
    let MQa2 := M Qa2
    let MQb2 := M Qb2
    let n₁ := crossR3 (Qa1 - Q_c1) (Qb1 - Q_c1)
    let n₂ := crossR3 (Qa2 - Q_c2) (Qb2 - Q_c2)
    let n₂' := crossR3 (MQa2 - MQc2) (MQb2 - MQc2)
    let d₂' := inner ℝ n₂' MQc2
    let aff₁ : Set R3 := {y : R3 | inner ℝ n₁ (y - Q_c1) = 0}
    let aff₂' : Set R3 := {y : R3 | inner ℝ n₂' (y - MQc2) = 0}
    have hu₁_ne : u₁ ≠ 0 := (hSkel.2.2.2.2.1 τ₁).1
    have hu₂_ne : u₂ ≠ 0 := (hSkel.2.2.2.2.1 τ₂).1
    obtain ⟨⟨hn₁_ne, _⟩, _, _, hB3b₁, _, _, _, _⟩ := hLoc₁.2.2 q₁
    obtain ⟨⟨hn₂_ne, hB1₂_pl⟩, hB2₂, hB3a₂, hB3b₂, hB3c₂, hB3d₂, hB4b₂, hB4c₂⟩ := hLoc₂.2.2 q₂
    have hPullChar := hAlg.1
    have hLinePlaneHit := hAlg.2.2.1
    have hPlaneInterPt := hAlg.2.2.2.1
    have hLineLineHit := hAlg.2.2.2.2.1
    have hAvoidLine := hAlg.2.2.2.2.2.2.1
    have hCofactor := hAlg.2.2.2.2.2.2.2
    have hIdMem := hSys.1
    have hExt₁In₂ := hSys.2.2.2.2.2.1
    have hExt₂Nz := hSys.2.2.2.2.2.2.1
    have hPullExt₁ := hSys.2.2.2.2.2.2.2.2.2
    obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hSys.2.2.1 M hM).2
    obtain ⟨c_det, hc_ne, hCof_aff, _⟩ := hCofactor M M_inv hLeft hRight
    have hAff₂Iff : ∀ y : R3, y ∈ aff₂' ↔ inner ℝ n₂ (M_inv y - Q_c2) = 0 := by
      intro y
      change inner ℝ n₂' (y - MQc2) = 0 ↔ inner ℝ n₂ (M_inv y - Q_c2) = 0
      rw [hCof_aff Q_c2 Qa2 Qb2 y, mul_eq_zero]
      exact ⟨fun h => h.resolve_left hc_ne, fun h => Or.inr h⟩
    have hPushCross : ∀ A B C : R3,
        crossR3 (B - A) (C - A) ≠ 0 → crossR3 (M B - M A) (M C - M A) ≠ 0 := by
      intro A B C hw_ne hc0
      let w := crossR3 (B - A) (C - A)
      have hRel := hCof_aff A B C (M (A + w))
      rw [hc0, inner_zero_left, hLeft (A + w), add_sub_cancel_left] at hRel
      exact mul_ne_zero hc_ne (inner_self_ne_zero.mpr hw_ne) hRel.symm
    have hn₂'_ne : n₂' ≠ 0 := hPushCross Q_c2 Qa2 Qb2 hn₂_ne
    have hInPair : ∀ p : R3 × ℝ,
        (let p_aff : List (R3 × ℝ) := [(n₂', d₂'), (n₂', inner ℝ n₂' Qa1)]
         let p_verts : List (R3 × ℝ) :=
           ([MQc2, MQa2, MQb2] : List R3).map fun V =>
             let nv := crossR3 u₁ (V - Qa1)
             (nv, inner ℝ nv Qa1)
         let p_edges : List (R3 × ℝ) :=
           ([Qa1, Qb1] : List R3).flatMap fun Qv =>
             ([(MQc2, MQa2), (MQc2, MQb2), (MQa2, MQb2)] : List (R3 × R3)).flatMap fun e =>
               mcAvoidLineFromPtPlanes3 Qv e.1 (e.2 - e.1)
         let p_cut1 : List (R3 × ℝ) :=
           extPlanes₁.flatMap fun h =>
             let d_ih := crossR3 n₂' h.1
             let p_ih := mcPlaneInterPt (n₂', d₂') h
             ([Qa1, Qb1] : List R3).flatMap fun Qv =>
               mcAvoidLineFromPtPlanes3 Qv p_ih d_ih
         let p_cut2 : List (R3 × ℝ) :=
           ([(Q_c2, Qa2), (Q_c2, Qb2)] : List (R3 × R3)).flatMap fun e =>
             extPlanes₁.map fun h =>
               let y₀ := mcLinePlaneHit e.1 (e.2 - e.1) h
               let ny := crossR3 u₁ (M y₀ - Qa1)
               (ny, inner ℝ ny Qa1)
         let p_arr : List (R3 × ℝ) :=
           extPlanes₁.flatMap fun h₁ =>
             extPlanes₁.map fun h₂ =>
               let z_L := mcLinePlaneHit (mcPlaneInterPt h₁ h₂) (crossR3 h₁.1 h₂.1) (n₂', d₂')
               let nz := crossR3 u₁ (z_L - Qa1)
               (nz, inner ℝ nz Qa1)
         let p_det : List (R3 × ℝ) :=
           extPlanes₁.map fun h =>
             let n_tr := crossR3 (crossR3 n₂' h.1) u₁
             (n_tr, inner ℝ n_tr Qa1)
         p ∈ p_aff ∨ p ∈ p_verts ∨ p ∈ p_edges ∨ p ∈ p_cut1 ∨ p ∈ p_cut2 ∨ p ∈ p_arr ∨ p ∈ p_det) →
        p ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2 := by
      intro p hp
      dsimp only [scspPairSqAvoidPlanes]
      rw [List.mem_flatMap]
      refine ⟨q₁, List.mem_finRange q₁, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨q₂, List.mem_finRange q₂, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨M, hM, ?_⟩
      simp only [List.mem_append, or_assoc]
      exact hp
    have hConj2 : ∀ v₁ ∈ ({Q_c1, Qa1, Qb1} : Set R3), v₁ ∉ aff₂' := by
      intro v₁ hv₁ hv_in
      rcases hv₁ with rfl | rfl | rfl
      · have hmem : (n₂', d₂') ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2 :=
          hInPair _ (Or.inl (by simp))
        apply hAvPair (n₂', d₂') hmem hn₂'_ne
        dsimp only [aff₂'] at hv_in
        rw [Set.mem_ofPred_eq, inner_sub_right] at hv_in
        linarith
      · have hsv : sv₁.1 ∉ ({sv₂.1, sv₂.2} : Set (GridVert m)) :=
          Set.disjoint_left.mp hDisj_sv (Set.mem_insert sv₁.1 {sv₁.2})
        exact hB3a₂ M_inv hMinv_mem sv₁.1 hsv ((hAff₂Iff Qa1).mp hv_in)
      · have hsv : sv₁.2 ∉ ({sv₂.1, sv₂.2} : Set (GridVert m)) :=
          Set.disjoint_left.mp hDisj_sv (Set.mem_insert_of_mem sv₁.1 rfl)
        exact hB3a₂ M_inv hMinv_mem sv₁.2 hsv ((hAff₂Iff Qb1).mp hv_in)
    have hConj1 : crossR3 n₁ n₂' ≠ 0 := by
      have hmem : (n₂', inner ℝ n₂' Qa1) ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2 :=
        hInPair _ (Or.inl (by simp))
      have hne := hAvPair (n₂', inner ℝ n₂' Qa1) hmem hn₂'_ne
      dsimp only at hne
      have hQa_ne : inner ℝ n₂' (Qa1 - Q_c1) ≠ 0 := by
        rw [inner_sub_right]
        exact sub_ne_zero.mpr hne.symm
      exact cross_ne_zero_of_inner_orth_ne hn₁_ne (crossR3_orth_left (Qa1 - Q_c1) (Qb1 - Q_c1)) hQa_ne
    have hConj3 : ∀ V ∈ ({MQc2, MQa2, MQb2} : Set R3), V ∉ aff₁ := by
      intro V hV hV_in
      have hV_list : V ∈ ([MQc2, MQa2, MQb2] : List R3) := by
        rcases hV with rfl | rfl | rfl <;> simp
      let nv := crossR3 u₁ (V - Qa1)
      have hnv_ne : nv ≠ 0 := by
        rcases hV with rfl | rfl | rfl
        · have hc := hLoc₂.2.1 τ₁ M_inv hMinv_mem
          have hp := hPushCross (M_inv Qa1) Q_c2 (M_inv Qb1) hc
          rw [hRight Qa1, hRight Qb1] at hp
          exact crossR3_ne_symm hp
        · have hsv : sv₂.1 ∉ ({sv₁.1, sv₁.2} : Set (GridVert m)) :=
            Set.disjoint_right.mp hDisj_sv (Set.mem_insert sv₂.1 {sv₂.2})
          exact crossR3_ne_symm ((hSkel.2.2.2.2.2.1 M hM).2 sv₂.1 τ₁ hsv)
        · have hsv : sv₂.2 ∉ ({sv₁.1, sv₁.2} : Set (GridVert m)) :=
            Set.disjoint_right.mp hDisj_sv (Set.mem_insert_of_mem sv₂.1 rfl)
          exact crossR3_ne_symm ((hSkel.2.2.2.2.2.1 M hM).2 sv₂.2 τ₁ hsv)
      have hmem : (nv, inner ℝ nv Qa1) ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2 :=
        hInPair _ (Or.inr (Or.inl (List.mem_map.mpr ⟨V, hV_list, rfl⟩)))
      have hne := hAvPair (nv, inner ℝ nv Qa1) hmem hnv_ne
      dsimp only at hne
      dsimp only [aff₁] at hV_in
      rw [Set.mem_ofPred_eq] at hV_in
      have hid := inner_tri_normal_sub Q_c1 Qa1 Qb1 V
      change inner ℝ n₁ (V - Q_c1) = inner ℝ nv Qa1 - inner ℝ nv Q_c1 at hid
      rw [hV_in] at hid
      exact hne (sub_eq_zero.mp hid.symm).symm
    have hRadEdgeSkew : ∀ Qv ∈ ({Qa1, Qb1} : Set R3),
        ∀ e ∈ ([(MQc2, MQa2), (MQc2, MQb2), (MQa2, MQb2)] : List (R3 × R3)),
          Disjoint (segment ℝ Q_c1 Qv) (segment ℝ e.1 e.2) := by
      intro Qv hQv e he
      have hQv_list : Qv ∈ ([Qa1, Qb1] : List R3) := by
        rcases hQv with rfl | rfl <;> simp
      have hv₁_ex : ∃ w₁ : GridVert m, Qv = gv w₁ ∧ w₁ ∉ ({sv₂.1, sv₂.2} : Set (GridVert m)) := by
        rcases hQv with rfl | rfl
        · exact ⟨sv₁.1, rfl, Set.disjoint_left.mp hDisj_sv (Set.mem_insert sv₁.1 {sv₁.2})⟩
        · exact ⟨sv₁.2, rfl, Set.disjoint_left.mp hDisj_sv (Set.mem_insert_of_mem sv₁.1 rfl)⟩
      obtain ⟨w₁, hQv_eq, hw₁_not⟩ := hv₁_ex
      have he_dir_ne : e.2 - e.1 ≠ 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · intro h0
          dsimp only [MQc2, MQa2] at h0
          have heq : Qa2 = Q_c2 := by rw [← hLeft Qa2, ← hLeft Q_c2, sub_eq_zero.mp h0]
          have hn₂_ne' : crossR3 (Qa2 - Q_c2) (Qb2 - Q_c2) ≠ 0 := hn₂_ne
          rw [heq, sub_self, crossR3_zero_left] at hn₂_ne'
          exact hn₂_ne' rfl
        · intro h0
          dsimp only [MQc2, MQb2] at h0
          have heq : Qb2 = Q_c2 := by rw [← hLeft Qb2, ← hLeft Q_c2, sub_eq_zero.mp h0]
          have hn₂_ne' : crossR3 (Qa2 - Q_c2) (Qb2 - Q_c2) ≠ 0 := hn₂_ne
          rw [heq, sub_self, crossR3_zero_right] at hn₂_ne'
          exact hn₂_ne' rfl
        · intro h0
          dsimp only [MQa2, MQb2] at h0
          have heq : Qb2 = Qa2 := by rw [← hLeft Qb2, ← hLeft Qa2, sub_eq_zero.mp h0]
          exact hu₂_ne (sub_eq_zero.mpr heq)
      have he_cross_ne : crossR3 (e.2 - e.1) (Qv - e.1) ≠ 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · have hc := hB4b₂ Qa2 (Set.mem_insert Qa2 {Qb2}) M_inv hMinv_mem w₁ hw₁_not
          rw [← hQv_eq] at hc
          have hc' : crossR3 (Qa2 - Q_c2) (M_inv Qv - Q_c2) ≠ 0 := by
            rw [crossR3_sub_swap]
            exact neg_ne_zero.mpr hc
          have hp := hPushCross Q_c2 Qa2 (M_inv Qv) hc'
          rwa [hRight Qv] at hp
        · have hc := hB4b₂ Qb2 (Set.mem_insert_of_mem Qa2 rfl) M_inv hMinv_mem w₁ hw₁_not
          rw [← hQv_eq] at hc
          have hc' : crossR3 (Qb2 - Q_c2) (M_inv Qv - Q_c2) ≠ 0 := by
            rw [crossR3_sub_swap]
            exact neg_ne_zero.mpr hc
          have hp := hPushCross Q_c2 Qb2 (M_inv Qv) hc'
          rwa [hRight Qv] at hp
        · have hc := crossR3_ne_symm ((hSkel.2.2.2.2.2.1 M_inv hMinv_mem).2 w₁ τ₂ hw₁_not)
          rw [← hQv_eq] at hc
          have hp := hPushCross Qa2 Qb2 (M_inv Qv) hc
          rwa [hRight Qv] at hp
      have hSkew := hAvoidLine Qv e.1 (e.2 - e.1) Q_c1 he_dir_ne he_cross_ne (by
        intro p hp hp_nz
        refine hAvPair p (hInPair p (Or.inr (Or.inr (Or.inl ?_)))) hp_nz
        rw [List.mem_flatMap]
        refine ⟨Qv, hQv_list, ?_⟩
        rw [List.mem_flatMap]
        exact ⟨e, he, hp⟩)
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨s, hs⟩ := mem_seg_rev_line hx₁
      obtain ⟨t, ht⟩ := mem_seg_line hx₂
      exact hSkew s t (hs.symm.trans ht)
    have hConj4 : ∀ e₁ ∈ ([segment ℝ Q_c1 Qa1, segment ℝ Q_c1 Qb1] : List (Set R3)),
        ∀ e₂ ∈ ([segment ℝ MQc2 MQa2, segment ℝ MQc2 MQb2, segment ℝ MQa2 MQb2] : List (Set R3)),
          Disjoint e₁ e₂ := by
      intro e₁ he₁ e₂ he₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
      · exact hRadEdgeSkew Qa1 (Set.mem_insert Qa1 {Qb1}) (MQc2, MQa2) (by simp)
      · exact hRadEdgeSkew Qa1 (Set.mem_insert Qa1 {Qb1}) (MQc2, MQb2) (by simp)
      · exact hRadEdgeSkew Qa1 (Set.mem_insert Qa1 {Qb1}) (MQa2, MQb2) (by simp)
      · exact hRadEdgeSkew Qb1 (Set.mem_insert_of_mem Qa1 rfl) (MQc2, MQa2) (by simp)
      · exact hRadEdgeSkew Qb1 (Set.mem_insert_of_mem Qa1 rfl) (MQc2, MQb2) (by simp)
      · exact hRadEdgeSkew Qb1 (Set.mem_insert_of_mem Qa1 rfl) (MQa2, MQb2) (by simp)
    have hConj5 : ∀ e₁ ∈ ([segment ℝ Q_c1 Qa1, segment ℝ Q_c1 Qb1, segment ℝ Qa1 Qb1] : List (Set R3)),
        ∀ e₂ ∈ ([segment ℝ MQc2 MQa2, segment ℝ MQc2 MQb2] : List (Set R3)),
          Disjoint e₁ e₂ := by
      intro e₁ he₁ e₂ he₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl
      · rcases he₂ with rfl | rfl
        · exact hConj4 _ (by simp) _ (by simp)
        · exact hConj4 _ (by simp) _ (by simp)
      · rcases he₂ with rfl | rfl
        · exact hConj4 _ (by simp) _ (by simp)
        · exact hConj4 _ (by simp) _ (by simp)
      · have hGridVsRad : ∀ Qv2 ∈ ({Qa2, Qb2} : Set R3),
            Disjoint (segment ℝ Qa1 Qb1) (segment ℝ MQc2 (M Qv2)) := by
          intro Qv2 hQv2
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨t, ht⟩ := mem_seg_line hx₁
          obtain ⟨s, hs⟩ := mem_seg_rev_line hx₂
          have hs' : x = M (Qv2 + s • (Q_c2 - Qv2)) := by
            rw [affine_map_line]; exact hs
          have hMinv_x1 : M_inv x = M_inv Qa1 + t • (M_inv Qb1 - M_inv Qa1) := by
            rw [ht, affine_map_line]
          have hMinv_x2 : M_inv x = Qv2 + s • (Q_c2 - Qv2) := by
            rw [hs', hLeft]
          exact hB4c₂ Qv2 hQv2 τ₁ hDisj_sv.symm M_inv hMinv_mem s t (hMinv_x2.symm.trans hMinv_x1)
        rcases he₂ with rfl | rfl
        · exact hGridVsRad Qa2 (Set.mem_insert Qa2 {Qb2})
        · exact hGridVsRad Qb2 (Set.mem_insert_of_mem Qa2 rfl)
    have hd_ih_ne : ∀ h ∈ extPlanes₁, crossR3 n₂' h.1 ≠ 0 := by
      intro h hh
      let h' := pullbackPlane3 M h
      have hh' : h' ∈ extPlanes₂ := hPullExt₁ M hM h hh
      have hQa2_ne : inner ℝ h'.1 (Qa2 - Q_c2) ≠ 0 := (hB1₂_pl h' hh').2.1
      have hPull_eq := (hPullChar M h Q_c2 (Qa2 - Q_c2)).1
      have hLin_eq : M.linear (Qa2 - Q_c2) = MQa2 - MQc2 := by
        simpa only [vsub_eq_sub] using M.linear_apply_vsub Qa2 Q_c2
      rw [hLin_eq] at hPull_eq
      have hMQa2_ne : inner ℝ h.1 (MQa2 - MQc2) ≠ 0 := hPull_eq ▸ hQa2_ne
      exact cross_ne_zero_of_inner_orth_ne hn₂'_ne (crossR3_orth_left (MQa2 - MQc2) (MQb2 - MQc2))
        hMQa2_ne
    have hConj6 : ∀ e₁ ∈ ([segment ℝ Q_c1 Qa1, segment ℝ Q_c1 Qb1] ++
          if isBdryCrossTri m τ₁ then [] else [segment ℝ Qa1 Qb1]),
        ∀ h ∈ extPlanes₁, ∀ x ∈ e₁, inner ℝ h.1 x = h.2 → x ∉ aff₂' := by
      intro e₁ he₁ h hh x hx hhx hx_aff₂
      rw [List.mem_append] at he₁
      rcases he₁ with he_rad | he_grid
      · have hRadCut : ∀ Qv ∈ ({Qa1, Qb1} : Set R3), x ∈ segment ℝ Q_c1 Qv → False := by
          intro Qv hQv hx_seg
          have hQv_list : Qv ∈ ([Qa1, Qb1] : List R3) := by
            rcases hQv with rfl | rfl <;> simp
          let d_ih := crossR3 n₂' h.1
          let p_ih := mcPlaneInterPt (n₂', d₂') h
          have hd_ne : crossR3 (n₂', d₂').1 h.1 ≠ 0 := hd_ih_ne h hh
          have hx_n₂' : inner ℝ n₂' x = d₂' := by
            dsimp only [aff₂'] at hx_aff₂
            rw [Set.mem_ofPred_eq, inner_sub_right] at hx_aff₂
            linarith
          have hCrossQv : crossR3 d_ih (Qv - p_ih) ≠ 0 := by
            intro hc0
            have hcol := collinear_of_cross_eq_zero hd_ne (crossR3_eq_zero_symm hc0)
            have hQv_line : ∃ μ : ℝ, Qv = p_ih + μ • d_ih :=
              ⟨inner ℝ (Qv - p_ih) d_ih / inner ℝ d_ih d_ih, by rw [← hcol]; abel⟩
            have hQv_in := ((hPlaneInterPt (n₂', d₂') h hd_ne).2.2 Qv).mpr hQv_line
            have hQv_aff : Qv ∈ aff₂' := by
              dsimp only [aff₂']
              rw [Set.mem_ofPred_eq, inner_sub_right]
              linarith [hQv_in.1]
            have hQv_tri : Qv ∈ ({Q_c1, Qa1, Qb1} : Set R3) := by
              rcases hQv with rfl | rfl
              · exact Set.mem_insert_of_mem Q_c1 (Set.mem_insert Qa1 {Qb1})
              · exact Set.mem_insert_of_mem Q_c1 (Set.mem_insert_of_mem Qa1 rfl)
            exact hConj2 Qv hQv_tri hQv_aff
          obtain ⟨t, ht⟩ := ((hPlaneInterPt (n₂', d₂') h hd_ne).2.2 x).mp ⟨hx_n₂', hhx⟩
          obtain ⟨s, hs⟩ := mem_seg_rev_line hx_seg
          have hSkew := hAvoidLine Qv p_ih d_ih Q_c1 hd_ne hCrossQv (by
            intro p hp hp_nz
            refine hAvPair p (hInPair p (Or.inr (Or.inr (Or.inr (Or.inl ?_))))) hp_nz
            rw [List.mem_flatMap]
            refine ⟨h, hh, ?_⟩
            rw [List.mem_flatMap]
            exact ⟨Qv, hQv_list, hp⟩)
          exact hSkew s t (hs.symm.trans ht)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_rad
        rcases he_rad with rfl | rfl
        · exact hRadCut Qa1 (Set.mem_insert Qa1 {Qb1}) hx
        · exact hRadCut Qb1 (Set.mem_insert_of_mem Qa1 rfl) hx
      · split_ifs at he_grid with hb₁
        · simp at he_grid
        · simp only [List.mem_singleton] at he_grid
          rw [he_grid] at hx
          obtain ⟨s, hs⟩ := mem_seg_line hx
          have hu₁_h : inner ℝ h.1 u₁ ≠ 0 :=
            (hSkel.2.2.2.2.1 τ₁).2 hb₁ h (hExt₁In₂ h hh)
          have hx_hit : x = mcLinePlaneHit Qa1 u₁ h := by
            rw [hs]
            exact hLinePlaneHit Qa1 u₁ h s hu₁_h (hs ▸ hhx)
          have hnot := hB3b₂ τ₁ hb₁ hDisj_sv.symm M_inv hMinv_mem h hh
          rw [← hx_hit] at hnot
          exact hnot ((hAff₂Iff x).mp hx_aff₂)
    have hConj7 : ∀ e₂ ∈ ([segment ℝ Q_c2 Qa2, segment ℝ Q_c2 Qb2] ++
          if isBdryCrossTri m τ₂ then [] else [segment ℝ Qa2 Qb2]),
        ∀ h ∈ extPlanes₁, ∀ y ∈ e₂, inner ℝ h.1 y = h.2 → M y ∉ aff₁ := by
      intro e₂ he₂ h hh y hy hhy hMy_aff₁
      have hh₂ : h ∈ extPlanes₂ := hExt₁In₂ h hh
      rw [List.mem_append] at he₂
      rcases he₂ with he_rad | he_grid
      · have hRadCut₂ : ∀ Qv2 ∈ ({Qa2, Qb2} : Set R3),
            (Q_c2, Qv2) ∈ ([(Q_c2, Qa2), (Q_c2, Qb2)] : List (R3 × R3)) →
            y ∈ segment ℝ Q_c2 Qv2 → False := by
          intro Qv2 hQv2 he_pair hy_seg
          have hQv2_h : inner ℝ h.1 (Qv2 - Q_c2) ≠ 0 := by
            rcases hQv2 with rfl | rfl
            · exact (hB1₂_pl h hh₂).2.1
            · exact (hB1₂_pl h hh₂).2.2
          obtain ⟨s, hs⟩ := mem_seg_line hy_seg
          have hy_hit : y = mcLinePlaneHit Q_c2 (Qv2 - Q_c2) h := by
            rw [hs]
            exact hLinePlaneHit Q_c2 (Qv2 - Q_c2) h s hQv2_h (hs ▸ hhy)
          let y₀ := mcLinePlaneHit Q_c2 (Qv2 - Q_c2) h
          let s₀ := (h.2 - inner ℝ h.1 Q_c2) / inner ℝ h.1 (Qv2 - Q_c2)
          have hy₀_rev : y₀ = Qv2 + (1 - s₀) • (Q_c2 - Qv2) := by
            dsimp only [y₀, mcLinePlaneHit, s₀]
            ext i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          let ny := crossR3 u₁ (M y₀ - Qa1)
          have hny_ne : ny ≠ 0 := by
            intro hc0
            have hc0' : crossR3 (M y₀ - Qa1) u₁ = 0 := crossR3_eq_zero_symm hc0
            have hcol := collinear_of_cross_eq_zero hu₁_ne hc0'
            let t := inner ℝ (M y₀ - Qa1) u₁ / inner ℝ u₁ u₁
            have hMy₀ : M y₀ = Qa1 + t • u₁ := by
              change M y₀ = Qa1 + (inner ℝ (M y₀ - Qa1) u₁ / inner ℝ u₁ u₁) • u₁
              rw [← hcol]; abel
            have hy₀_M : y₀ = M_inv Qa1 + t • (M_inv Qb1 - M_inv Qa1) := by
              have := congr_arg M_inv hMy₀
              rwa [hLeft, affine_map_line] at this
            exact hB4c₂ Qv2 hQv2 τ₁ hDisj_sv.symm M_inv hMinv_mem (1 - s₀) t
              (hy₀_rev.symm.trans hy₀_M)
          have hmem : (ny, inner ℝ ny Qa1) ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2 := by
            refine hInPair _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
            rw [List.mem_flatMap]
            exact ⟨(Q_c2, Qv2), he_pair, List.mem_map.mpr ⟨h, hh, rfl⟩⟩
          have hne := hAvPair (ny, inner ℝ ny Qa1) hmem hny_ne
          dsimp only at hne
          dsimp only [aff₁] at hMy_aff₁
          rw [Set.mem_ofPred_eq, hy_hit] at hMy_aff₁
          have hid := inner_tri_normal_sub Q_c1 Qa1 Qb1 (M y₀)
          change inner ℝ n₁ (M y₀ - Q_c1) = inner ℝ ny Qa1 - inner ℝ ny Q_c1 at hid
          rw [hMy_aff₁] at hid
          exact hne (sub_eq_zero.mp hid.symm).symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_rad
        rcases he_rad with rfl | rfl
        · exact hRadCut₂ Qa2 (Set.mem_insert Qa2 {Qb2}) (by simp) hy
        · exact hRadCut₂ Qb2 (Set.mem_insert_of_mem Qa2 rfl) (by simp) hy
      · split_ifs at he_grid with hb₂
        · simp at he_grid
        · simp only [List.mem_singleton] at he_grid
          rw [he_grid] at hy
          obtain ⟨s, hs⟩ := mem_seg_line hy
          have hu₂_h : inner ℝ h.1 u₂ ≠ 0 := (hSkel.2.2.2.2.1 τ₂).2 hb₂ h hh₂
          have hy_hit : y = mcLinePlaneHit Qa2 u₂ h := by
            rw [hs]
            exact hLinePlaneHit Qa2 u₂ h s hu₂_h (hs ▸ hhy)
          have hnot := hB3b₁ τ₂ hb₂ hDisj_sv M hM h hh
          rw [← hy_hit] at hnot
          exact hnot hMy_aff₁
    have hConj8 : ∀ h₁ ∈ extPlanes₁, ∀ h₂ ∈ extPlanes₁, ¬ IsCoplanarPlanePair h₁ h₂ →
        ∀ x ∈ aff₁ ∩ aff₂', ¬ (inner ℝ h₁.1 x = h₁.2 ∧ inner ℝ h₂.1 x = h₂.2) := by
      intro h₁ hh₁ h₂ hh₂ hncop x ⟨hx_aff₁, hx_aff₂⟩ ⟨hx₁, hx₂⟩
      have hh₁_nz : h₁.1 ≠ 0 := hExt₂Nz h₁ (hExt₁In₂ h₁ hh₁)
      let d_L := crossR3 h₁.1 h₂.1
      by_cases hd_L : d_L = 0
      · have hc' : crossR3 h₂.1 h₁.1 = 0 := crossR3_eq_zero_symm hd_L
        have hh₂_col := collinear_of_cross_eq_zero hh₁_nz hc'
        let lam := inner ℝ h₂.1 h₁.1 / inner ℝ h₁.1 h₁.1
        have hh₂_lam : h₂.1 = lam • h₁.1 := hh₂_col
        have hh₂_rhs : h₂.2 = lam * h₁.2 := by
          rw [← hx₂, ← hx₁, hh₂_lam, inner_smul_left]
          simp
        have hcop : IsCoplanarPlanePair h₁ h₂ := by
          refine ⟨hd_L, ?_⟩
          rw [hh₂_lam, hh₂_rhs, smul_smul, mul_comm]
        exact hncop hcop
      · let p₀ := mcPlaneInterPt h₁ h₂
        obtain ⟨t, ht⟩ := ((hPlaneInterPt h₁ h₂ hd_L).2.2 x).mp ⟨hx₁, hx₂⟩
        have hx_n₂' : inner ℝ n₂' x = d₂' := by
          dsimp only [aff₂'] at hx_aff₂
          rw [Set.mem_ofPred_eq, inner_sub_right] at hx_aff₂
          linarith
        have hn₂'_dL : inner ℝ n₂' d_L ≠ 0 := by
          intro h0
          have hp₀_aff₂ : p₀ ∈ aff₂' := by
            dsimp only [aff₂']
            rw [Set.mem_ofPred_eq]
            have hsub : x - MQc2 = (p₀ - MQc2) + t • d_L := by rw [ht]; abel
            have h1 : inner ℝ n₂' (x - MQc2) = 0 := hx_aff₂
            rw [hsub, inner_add_right, inner_smul_right, h0, mul_zero, add_zero] at h1
            exact h1
          have hp₁_aff₂ : p₀ + d_L ∈ aff₂' := by
            dsimp only [aff₂']
            rw [Set.mem_ofPred_eq]
            have hsub : (p₀ + d_L) - MQc2 = (p₀ - MQc2) + d_L := by abel
            have h1 : inner ℝ n₂' (p₀ - MQc2) = 0 := hp₀_aff₂
            rw [hsub, inner_add_right, h1, h0, add_zero]
          rcases hB3d₂ M_inv hMinv_mem h₁ hh₁ h₂ hh₂ hd_L with hn0 | hn1
          · exact hn0 ((hAff₂Iff p₀).mp hp₀_aff₂)
          · exact hn1 ((hAff₂Iff (p₀ + d_L)).mp hp₁_aff₂)
        have hx_zL : x = mcLinePlaneHit p₀ d_L (n₂', d₂') := by
          rw [ht]
          exact hLinePlaneHit p₀ d_L (n₂', d₂') t hn₂'_dL (ht ▸ hx_n₂')
        let z_L := mcLinePlaneHit p₀ d_L (n₂', d₂')
        let nz := crossR3 u₁ (z_L - Qa1)
        have hnz_ne : nz ≠ 0 := by
          intro hnz0
          have hnz0' : crossR3 (x - Qa1) u₁ = 0 := by
            rw [hx_zL]
            exact crossR3_eq_zero_symm hnz0
          have hcol_x := collinear_of_cross_eq_zero hu₁_ne hnz0'
          let s := inner ℝ (x - Qa1) u₁ / inner ℝ u₁ u₁
          have hx_u₁ : x = Qa1 + s • u₁ := by
            change x = Qa1 + (inner ℝ (x - Qa1) u₁ / inner ℝ u₁ u₁) • u₁
            rw [← hcol_x]; abel
          have hu₁_dL : crossR3 u₁ d_L ≠ 0 := by
            intro hc_ud
            have hc_du : crossR3 d_L u₁ = 0 := crossR3_eq_zero_symm hc_ud
            have hp₀_eq : p₀ = Qa1 + s • u₁ - t • d_L := eq_sub_of_add_eq (hx_u₁.symm.trans ht).symm
            have hp₀_sub : p₀ - Qa1 = s • u₁ + (-t) • d_L := by
              rw [hp₀_eq, neg_smul]; abel
            have hp₁_sub : (p₀ + d_L) - Qa1 = s • u₁ + (1 - t) • d_L := by
              rw [hp₀_eq, sub_smul, one_smul]; abel
            have hc0 : crossR3 ((AffineMap.id ℝ R3) p₀ - Qa1) u₁ = 0 := by
              change crossR3 (p₀ - Qa1) u₁ = 0
              rw [hp₀_sub]
              exact crossR3_comb_eq_zero hc_du s (-t)
            have hc1 : crossR3 ((AffineMap.id ℝ R3) (p₀ + d_L) - Qa1) u₁ = 0 := by
              change crossR3 ((p₀ + d_L) - Qa1) u₁ = 0
              rw [hp₁_sub]
              exact crossR3_comb_eq_zero hc_du s (1 - t)
            rcases hStatic.2.2 τ₁ (AffineMap.id ℝ R3) h₁ h₂ hIdMem hh₁ hh₂ hd_L with hn0 | hn1
            · exact hn0 hc0
            · exact hn1 hc1
          have hx_z₀ : x = mcLineLineHit Qa1 u₁ p₀ d_L :=
            hLineLineHit Qa1 u₁ p₀ d_L x hu₁_dL ⟨s, hx_u₁⟩ ⟨t, ht⟩
          let z₀ := mcLineLineHit Qa1 u₁ p₀ d_L
          by_cases hc_u₂ : crossR3 u₂ (M_inv z₀ - Qa2) = 0
          · have hc_u₂' : crossR3 (M_inv x - Qa2) u₂ = 0 := by
              rw [hx_z₀]
              exact crossR3_eq_zero_symm hc_u₂
            have hcol_u₂ := collinear_of_cross_eq_zero hu₂_ne hc_u₂'
            let r := inner ℝ (M_inv x - Qa2) u₂ / inner ℝ u₂ u₂
            have hMinv_x : M_inv x = Qa2 + r • u₂ := by
              change M_inv x = Qa2 + (inner ℝ (M_inv x - Qa2) u₂ / inner ℝ u₂ u₂) • u₂
              rw [← hcol_u₂]; abel
            have hx_M : x = MQa2 + r • (MQb2 - MQa2) := by
              have := congr_arg M hMinv_x
              rwa [hRight, affine_map_line] at this
            exact hStatic.2.1 τ₁ τ₂ hDisj_sv M hM h₁ hh₁ h₂ hh₂ hd_L x s r hx_u₁ hx_M ⟨hx₁, hx₂⟩
          · have hnot := hB3c₂ τ₁ M_inv hMinv_mem h₁ hh₁ h₂ hh₂ hc_u₂
            rw [← hx_z₀] at hnot
            exact hnot ((hAff₂Iff x).mp hx_aff₂)
        have hmem : (nz, inner ℝ nz Qa1) ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2 := by
          refine hInPair _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
          rw [List.mem_flatMap]
          exact ⟨h₁, hh₁, List.mem_map.mpr ⟨h₂, hh₂, rfl⟩⟩
        have hne := hAvPair (nz, inner ℝ nz Qa1) hmem hnz_ne
        dsimp only at hne
        dsimp only [aff₁] at hx_aff₁
        rw [Set.mem_ofPred_eq, hx_zL] at hx_aff₁
        have hid := inner_tri_normal_sub Q_c1 Qa1 Qb1 z_L
        change inner ℝ n₁ (z_L - Q_c1) = inner ℝ nz Qa1 - inner ℝ nz Q_c1 at hid
        rw [hx_aff₁] at hid
        exact hne (sub_eq_zero.mp hid.symm).symm
    have hConj9 : ∀ h ∈ extPlanes₁, det3Vec n₁ n₂' h.1 ≠ 0 := by
      intro h hh
      let d_cr := crossR3 n₂' h.1
      have hd_cr_ne : d_cr ≠ 0 := hd_ih_ne h hh
      let n_tr := crossR3 d_cr u₁
      have hn₂_u₁ : inner ℝ n₂ (M_inv Qb1 - M_inv Qa1) ≠ 0 :=
        hB2₂ τ₁ hDisj_sv.symm M_inv hMinv_mem
      have hn₂'_u₁ : inner ℝ n₂' u₁ ≠ 0 := by
        have hRel := hCof_aff Q_c2 Qa2 Qb2 (MQc2 + u₁)
        rw [add_sub_cancel_left] at hRel
        have hLin : M_inv (MQc2 + u₁) - Q_c2 = M_inv Qb1 - M_inv Qa1 := by
          have h1 : M_inv (MQc2 + u₁) - M_inv MQc2 = M_inv.linear u₁ := by
            simpa only [vsub_eq_sub, add_sub_cancel_left] using
              (M_inv.linear_apply_vsub (MQc2 + u₁) MQc2).symm
          have h2 : M_inv.linear (Qb1 - Qa1) = M_inv Qb1 - M_inv Qa1 := by
            simpa only [vsub_eq_sub] using M_inv.linear_apply_vsub Qb1 Qa1
          dsimp only [MQc2, u₁] at h1 ⊢
          rw [hLeft Q_c2] at h1
          exact h1.trans h2
        rw [hLin] at hRel
        change inner ℝ n₂' u₁ = c_det * inner ℝ n₂ (M_inv Qb1 - M_inv Qa1) at hRel
        rw [hRel]
        exact mul_ne_zero hc_ne hn₂_u₁
      have hn_tr_ne : n_tr ≠ 0 := by
        intro h0
        have hcr : crossR3 n_tr n₂' = (- inner ℝ n₂' u₁) • d_cr :=
          double_cross_self n₂' h.1 u₁
        rw [h0, crossR3_zero_left] at hcr
        exact smul_ne_zero (neg_ne_zero.mpr hn₂'_u₁) hd_cr_ne hcr.symm
      have hmem : (n_tr, inner ℝ n_tr Qa1) ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c₁ c₂ Q_c2 := by
        refine hInPair _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
        exact List.mem_map.mpr ⟨h, hh, rfl⟩
      have hne := hAvPair (n_tr, inner ℝ n_tr Qa1) hmem hn_tr_ne
      dsimp only at hne
      intro hdet0
      have hid := det3Vec_eq_inner_ntr Q_c1 Qa1 Qb1 n₂' h.1
      change det3Vec n₁ n₂' h.1 = inner ℝ n_tr Q_c1 - inner ℝ n_tr Qa1 at hid
      rw [hdet0] at hid
      exact hne (sub_eq_zero.mp hid.symm)
    exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7, hConj8, hConj9⟩
  
  have h2m_pos : 0 < 2 * m := by omega
  have hSqLt : ∀ c : Fin (2 * m) × Fin (2 * m), mcSqLinIdx m c < 4 * m * m := by
    intro c
    dsimp only [mcSqLinIdx]
    have hx : c.1.val + 1 ≤ 2 * m := c.1.isLt
    have hy : c.2.val < 2 * m := c.2.isLt
    have hmul : (c.1.val + 1) * (2 * m) ≤ (2 * m) * (2 * m) := Nat.mul_le_mul_right (2 * m) hx
    nlinarith
  have hSqInj : ∀ c₁ c₂ : Fin (2 * m) × Fin (2 * m),
      mcSqLinIdx m c₁ = mcSqLinIdx m c₂ → c₁ = c₂ := by
    intro c₁ c₂ hEq
    dsimp only [mcSqLinIdx] at hEq
    have hc₁y : c₁.2.val < 2 * m := c₁.2.isLt
    have hc₂y : c₂.2.val < 2 * m := c₂.2.isLt
    have hx_eq : c₁.1.val = c₂.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (c₁.1.val + 1) * (2 * m) ≤ c₂.1.val * (2 * m) :=
          Nat.mul_le_mul_right (2 * m) hlt
        nlinarith
      · have hle : (c₂.1.val + 1) * (2 * m) ≤ c₁.1.val * (2 * m) :=
          Nat.mul_le_mul_right (2 * m) hgt
        nlinarith
    have hy_eq : c₁.2.val = c₂.2.val := by rw [hx_eq] at hEq; omega
    exact Prod.ext (Fin.ext hx_eq) (Fin.ext hy_eq)
  let sqOfIdx : (r : ℕ) → r < 4 * m * m → Fin (2 * m) × Fin (2 * m) :=
    fun r hr =>
      (⟨r / (2 * m), Nat.div_lt_of_lt_mul (by nlinarith)⟩,
       ⟨r % (2 * m), Nat.mod_lt r h2m_pos⟩)
  have hSqOfIdx : ∀ (r : ℕ) (hr : r < 4 * m * m), mcSqLinIdx m (sqOfIdx r hr) = r := by
    intro r hr
    dsimp only [mcSqLinIdx, sqOfIdx]
    exact Nat.div_add_mod' r (2 * m)
  let allSquares : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange (2 * m)).flatMap fun ix =>
      (List.finRange (2 * m)).map fun iy => (ix, iy)
  have hMemAllSq : ∀ c : Fin (2 * m) × Fin (2 * m), c ∈ allSquares := by
    rintro ⟨ix, iy⟩
    dsimp only [allSquares]
    rw [List.mem_flatMap]
    exact ⟨ix, List.mem_finRange ix, List.mem_map.mpr ⟨iy, List.mem_finRange iy, rfl⟩⟩
  have hInd : ∀ r : ℕ, r ≤ 4 * m * m →
      ∃ cv : Fin (2 * m) × Fin (2 * m) → R3,
        (∀ c, mcSqLinIdx m c < r →
          IsSingleSquareLocalGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv c (cv c)) ∧
        (∀ τ₁ τ₂, DisjointCrossTri m τ₁ τ₂ →
          mcSqLinIdx m τ₂.1 < mcSqLinIdx m τ₁.1 →
          mcSqLinIdx m τ₁.1 < r →
          ∀ M ∈ allMaps,
            IsForwardPairTriGP m extPlanes₁ gv τ₁ τ₂ (cv τ₁.1) (cv τ₂.1) M) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro c hc; omega
      · intro τ₁ τ₂ _ _ hc; omega
    | succ r ih =>
      intro hr1
      have hr_lt : r < 4 * m * m := hr1
      obtain ⟨cv_r, hIH_loc, hIH_pair⟩ := ih (Nat.le_of_succ_le hr1)
      let c_r := sqOfIdx r hr_lt
      have hc_r_idx : mcSqLinIdx m c_r = r := hSqOfIdx r hr_lt
      let prevSquares := allSquares.filter (fun c₂ => decide (mcSqLinIdx m c₂ < r))
      let avoid_r := scspLocalSqAvoidPlanes m allMaps extPlanes₁ extPlanes₂ gv c_r ++
        prevSquares.flatMap (fun c₂ =>
          scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c_r c₂ (cv_r c₂))
      obtain ⟨Q_r, hBox_r, hAv_r⟩ :=
        hAvoid.2.2 (mkCubePt (sqCenterNom2D m c_r) 0) ρ_gp avoid_r hρ_pos
      let cv' : Fin (2 * m) × Fin (2 * m) → R3 := fun c => if c = c_r then Q_r else cv_r c
      have hcv'_lt : ∀ c, mcSqLinIdx m c < r → cv' c = cv_r c := by
        intro c hc
        have hne : c ≠ c_r := by
          intro heq; rw [heq, hc_r_idx] at hc; omega
        dsimp only [cv']
        simp only [hne, ↓reduceIte]
      have hcv'_cr : cv' c_r = Q_r := by
        dsimp only [cv']; simp
      have hLoc_cr : IsSingleSquareLocalGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv c_r Q_r := by
        refine hS3 c_r Q_r hBox_r ?_
        intro p hp hp_nz
        exact hAv_r p (List.mem_append_left _ hp) hp_nz
      have hLoc_next : ∀ c, mcSqLinIdx m c < r + 1 →
          IsSingleSquareLocalGP m ρ_gp allMaps extPlanes₁ extPlanes₂ gv c (cv' c) := by
        intro c hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
        · rw [hcv'_lt c hlt]
          exact hIH_loc c hlt
        · have hc_eq : c = c_r := hSqInj c c_r (heq.trans hc_r_idx.symm)
          rw [hc_eq, hcv'_cr]
          exact hLoc_cr
      refine ⟨cv', hLoc_next, ?_⟩
      intro τ₁ τ₂ hDisj h21 h1r M hM
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1r with h1_lt | h1_eq
      · have h2_lt : mcSqLinIdx m τ₂.1 < r := Nat.lt_trans h21 h1_lt
        rw [hcv'_lt τ₁.1 h1_lt, hcv'_lt τ₂.1 h2_lt]
        exact hIH_pair τ₁ τ₂ hDisj h21 h1_lt M hM
      · have hτ1_eq : τ₁.1 = c_r := hSqInj τ₁.1 c_r (h1_eq.trans hc_r_idx.symm)
        have h2_lt : mcSqLinIdx m τ₂.1 < r := h1_eq ▸ h21
        have hτ2_prev : τ₂.1 ∈ prevSquares := by
          dsimp only [prevSquares]
          rw [List.mem_filter]
          exact ⟨hMemAllSq τ₂.1, decide_eq_true h2_lt⟩
        have hAv_pair : ∀ p ∈ scspPairSqAvoidPlanes m allMaps extPlanes₁ gv c_r τ₂.1 (cv_r τ₂.1),
            p.1 ≠ 0 → inner ℝ p.1 Q_r ≠ p.2 := by
          intro p hp hp_nz
          refine hAv_r p (List.mem_append_right _ ?_) hp_nz
          rw [List.mem_flatMap]
          exact ⟨τ₂.1, hτ2_prev, hp⟩
        rw [hτ1_eq, hcv'_cr, hcv'_lt τ₂.1 h2_lt]
        have hDisj' : DisjointCrossTri m (c_r, τ₁.2) (τ₂.1, τ₂.2) := by
          have hη1 : (c_r, τ₁.2) = τ₁ := by rw [← hτ1_eq, Prod.mk.eta]
          rw [hη1, Prod.mk.eta]
          exact hDisj
        have hFwd := hS4 c_r τ₂.1 Q_r (cv_r τ₂.1) hLoc_cr (hIH_loc τ₂.1 h2_lt) hAv_pair
          τ₁.2 τ₂.2 hDisj' M hM
        have hη1 : (c_r, τ₁.2) = τ₁ := by rw [← hτ1_eq, Prod.mk.eta]
        rw [hη1, Prod.mk.eta] at hFwd
        exact hFwd
  obtain ⟨cv, hLocAll, hPairAll⟩ := hInd (4 * m * m) le_rfl
  refine ⟨cv, ?_, ?_, ?_⟩
  · intro c
    exact (hLocAll c (hSqLt c)).1
  · intro τ
    exact ((hLocAll τ.1 (hSqLt τ.1)).2.2 τ.2).1
  · intro τ₁ τ₂ hDisj hLt M hM
    exact hPairAll τ₁ τ₂ hDisj hLt (hSqLt τ₁.1) M hM

