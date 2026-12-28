import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part01
import Submission.Shared.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rounded_polygon_is_knot (P : PLKnot) (ε : ℝ)
    (hSimple : P.IsSimple) (hValid : ValidRoundingRadius P.vertices ε) :
    (∃ K_ε : Knot, K_ε.curve = smoothCornerRound P.vertices ε) ∧
    (∀ k : ℤ, ∀ t : ℝ,
      |(P.vertices.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
      ‖smoothCornerRound P.vertices ε t - plCurve P.vertices (k : ℝ)‖ ≤
        (1 / 2) * max ‖plCurve P.vertices (k : ℝ) - plCurve P.vertices ((k : ℝ) - 1)‖
                      ‖plCurve P.vertices ((k : ℝ) + 1) - plCurve P.vertices (k : ℝ)‖) ∧
    (∀ k : ℤ, ∀ t : ℝ,
      |(P.vertices.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        deriv (smoothCornerRound P.vertices ε) t =
          ((P.vertices.length : ℝ) / (2 * Real.pi)) •
            ((1 - θ) • (plCurve P.vertices (k : ℝ) - plCurve P.vertices ((k : ℝ) - 1)) +
             θ • (plCurve P.vertices ((k : ℝ) + 1) - plCurve P.vertices (k : ℝ)))) :=
by
  rcases hValid with ⟨hn, hε_pos, hε_le, hDisjTri, hDisjSeg⟩
  set V : List R3 := P.vertices
  set n : ℕ := V.length
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_real_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real_pos
  have hn_int_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt h2pi_pos
  have hε_ne : ε ≠ 0 := ne_of_gt hε_pos

  
  
  
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2

  have hSymmIcc : ∀ x : ℝ, symmStep x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩

  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    rw [sub_sub_cancel]
    ring

  have hSymmHalf : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith

  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (contDiff_const.mul
      (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have hψ_cont : Continuous ψ := hψ_smooth.continuous

  have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    exact (intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable (-1) w)
      (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hψ_cont.continuousAt).const_add 1

  have hUnitDiff : Differentiable ℝ smoothAbsUnit :=
    fun w => (hUnitDeriv w).differentiableAt

  have hUnitDerivEq : deriv smoothAbsUnit = ψ :=
    funext fun w => (hUnitDeriv w).deriv

  have hUnitSmooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    induction m with
    | zero =>
        rw [Nat.cast_zero]
        exact contDiff_zero.mpr hUnitDiff.continuous
    | succ m _ =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨hUnitDiff, ?_, ?_⟩
        · intro hm
          exact False.elim (WithTop.coe_ne_top hm)
        · rw [hUnitDerivEq]
          exact hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)

  have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let fEven : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hfDeriv : ∀ w : ℝ, HasDerivAt fEven 0 w := by
      intro w
      have hd1 : HasDerivAt (fun x => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
        (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
      have hd2 : HasDerivAt fEven (ψ (-w) * (-1) - ψ w) w := hd1.sub (hUnitDeriv w)
      have hval : ψ (-w) * (-1) - ψ w = 0 := by
        dsimp only [ψ]
        have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
        rw [harg, hSymmRefl]
        ring
      rwa [hval] at hd2
    have hfConst := is_const_of_deriv_eq_zero
      (fun w => (hfDeriv w).differentiableAt)
      (fun w => (hfDeriv w).deriv)
    intro w
    have hw0 : fEven w = fEven 0 := hfConst w 0
    dsimp only [fEven] at hw0
    rw [neg_zero, sub_self] at hw0
    linarith

  have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]

  have hUnitOne : smoothAbsUnit 1 = 1 := by
    have h := hUnitEven 1
    rw [hUnitNegOne] at h
    exact h.symm

  have hUnitOuterAndLower :
      (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
      (∀ w : ℝ, w ≤ smoothAbsUnit w) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hgDeriv : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
    have hgDiff : Differentiable ℝ g := fun w => (hgDeriv w).differentiableAt
    have hgMono : Monotone g := by
      apply monotone_of_hasDerivAt_nonneg hgDeriv
      intro w
      change 0 ≤ 1 - ψ w
      dsimp only [ψ]
      have hle1 : symmStep ((w + 1) / 2) ≤ 1 := (hSymmIcc ((w + 1) / 2)).2
      linarith
    have hgAnti : AntitoneOn g (Set.Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1) hgDiff.continuous.continuousOn
        hgDiff.differentiableOn
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hgDeriv x).deriv]
      dsimp only [ψ]
      rw [hSymmOne ((x + 1) / 2) (by linarith)]
      linarith
    have hg1 : g 1 = 0 := by
      dsimp only [g]
      rw [hUnitOne, sub_self]
    refine ⟨?_, ?_⟩
    · intro w hw
      have hle : g w ≤ g 1 := hgAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have hge : g 1 ≤ g w := hgMono hw
      have hgw : g w = 0 := by linarith
      dsimp only [g] at hgw
      linarith
    · intro w
      rcases le_total w 1 with hw | hw
      · have hle : g w ≤ g 1 := hgMono hw
        dsimp only [g] at hle
        linarith
      · have hle : g w ≤ g 1 := hgAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
        dsimp only [g] at hle
        linarith

  have hUnitUpper : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hMonoNonneg : MonotoneOn smoothAbsUnit (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hUnitDiff.continuous.continuousOn
        hUnitDiff.differentiableOn
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [hUnitDerivEq]
      dsimp only [ψ]
      have hhalf : 1 / 2 ≤ symmStep ((x + 1) / 2) :=
        hSymmHalf ((x + 1) / 2) (by linarith)
      linarith
    intro w hw
    have hAbsEq : smoothAbsUnit |w| = smoothAbsUnit w := by
      rcases abs_choice w with h | h <;> rw [h]
      exact hUnitEven w
    rw [← hAbsEq, ← hUnitOne]
    exact hMonoNonneg (Set.mem_Ici.mpr (abs_nonneg w)) (Set.mem_Ici.mpr (by norm_num)) hw

  have hAbsVal : ∀ u : ℝ, smoothAbs ε u = ε * smoothAbsUnit (u / ε) := by
    intro u
    unfold smoothAbs
    simp only [not_le.mpr hε_pos, ↓reduceIte]

  have hAbsEqFun : smoothAbs ε = fun u => ε * smoothAbsUnit (u / ε) :=
    funext hAbsVal

  have hAbsSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε) := by
    rw [hAbsEqFun]
    exact contDiff_const.mul (hUnitSmooth.comp (contDiff_id.div_const ε))

  have hAbsDeriv : ∀ u : ℝ,
      HasDerivAt (smoothAbs ε) (2 * symmStep ((u + ε) / (2 * ε)) - 1) u := by
    intro u
    rw [hAbsEqFun]
    have hd := (((hUnitDeriv (u / ε)).comp u ((hasDerivAt_id u).div_const ε)).const_mul ε :
      HasDerivAt (fun y => ε * (smoothAbsUnit ∘ fun x => x / ε) y)
        (ε * (ψ (u / ε) * (1 / ε))) u)
    have hval : ε * (ψ (u / ε) * (1 / ε)) = 2 * symmStep ((u + ε) / (2 * ε)) - 1 := by
      dsimp only [ψ]
      have harg : (u / ε + 1) / 2 = (u + ε) / (2 * ε) := by field_simp
      rw [harg]
      field_simp
    rw [hval] at hd
    exact hd

  have hAbsNeg : ∀ u : ℝ, u ≤ -ε → smoothAbs ε u = -u := by
    intro u hu
    rw [hAbsVal u]
    have hw : 1 ≤ -(u / ε) := by
      rw [← neg_div, le_div_iff₀ hε_pos]
      linarith
    rw [← hUnitEven (u / ε), hUnitOuterAndLower.1 (-(u / ε)) hw]
    field_simp

  have hAbsPos : ∀ u : ℝ, ε ≤ u → smoothAbs ε u = u := by
    intro u hu
    rw [hAbsVal u]
    have hw : 1 ≤ u / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    rw [hUnitOuterAndLower.1 (u / ε) hw]
    field_simp

  have hAbsLower : ∀ u : ℝ, |u| ≤ smoothAbs ε u := by
    intro u
    rw [hAbsVal u]
    have h1 : u / ε ≤ smoothAbsUnit (u / ε) := hUnitOuterAndLower.2 (u / ε)
    have h2 : -(u / ε) ≤ smoothAbsUnit (u / ε) := by
      have := hUnitOuterAndLower.2 (-(u / ε))
      rwa [hUnitEven] at this
    have habs : |u / ε| ≤ smoothAbsUnit (u / ε) := abs_le.mpr ⟨by linarith, h1⟩
    rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos] at habs
    linarith

  have hAbsUpper : ∀ u : ℝ, |u| ≤ ε → smoothAbs ε u ≤ ε := by
    intro u hu
    rw [hAbsVal u]
    have hw : |u / ε| ≤ 1 := by
      rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
      linarith
    have hle1 : smoothAbsUnit (u / ε) ≤ 1 := hUnitUpper (u / ε) hw
    nlinarith

  
  
  
  let localCorner : ℤ → ℝ → R3 := fun k t =>
    let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
    let u : ℝ := s - (k : ℝ)
    let v_prev : R3 := plCurve V ((k : ℝ) - 1)
    let v_curr : R3 := plCurve V (k : ℝ)
    let v_next : R3 := plCurve V ((k : ℝ) + 1)
    let d_in : R3 := v_curr - v_prev
    let d_out : R3 := v_next - v_curr
    v_curr + (u / 2) • (d_in + d_out) + (smoothAbs ε u / 2) • (d_out - d_in)

  have hPlEval : ∀ t : ℝ,
      let s : ℝ := t - (n : ℝ) * Int.floor (t / (n : ℝ))
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      plCurve V t =
        (1 - α) • V[k % n]'(Nat.mod_lt _ hn_pos) +
          α • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro t
    unfold plCurve
    simp only [show V.length = n from rfl, hn_ne, ↓reduceDIte]

  have hPlPer : ∀ x : ℝ, ∀ m : ℤ, plCurve V (x + (m : ℝ) * (n : ℝ)) = plCurve V x := by
    intro x m
    rw [hPlEval (x + (m : ℝ) * (n : ℝ)), hPlEval x]
    have hdiv : (x + (m : ℝ) * (n : ℝ)) / (n : ℝ) = x / (n : ℝ) + (m : ℤ) := by
      field_simp
    have hs : (x + (m : ℝ) * (n : ℝ)) -
        (n : ℝ) * (Int.floor ((x + (m : ℝ) * (n : ℝ)) / (n : ℝ)) : ℝ) =
        x - (n : ℝ) * (Int.floor (x / (n : ℝ)) : ℝ) := by
      rw [hdiv, Int.floor_add_intCast]
      push_cast
      ring
    exact congrArg (fun s : ℝ =>
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      (1 - α) • V[k % n]'(Nat.mod_lt _ hn_pos) +
        α • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) hs

  have hPlEdge : ∀ (r : ℕ) (hr : r < n) (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((r : ℝ) + α) =
        (1 - α) • V[r]'hr + α • V[(r + 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro r hr α hα0 hα1
    rw [hPlEval ((r : ℝ) + α)]
    have hr_lt : (r : ℝ) + α < (n : ℝ) := by
      have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hr
      linarith
    have hr_nonneg : 0 ≤ (r : ℝ) + α := by positivity
    have hfl_div : Int.floor (((r : ℝ) + α) / (n : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_zero]
        exact div_nonneg hr_nonneg (le_of_lt hn_real_pos)
      · simp only [Int.cast_zero, zero_add]
        exact (div_lt_one hn_real_pos).mpr hr_lt
    have hs_eq : ((r : ℝ) + α) - (n : ℝ) * (Int.floor (((r : ℝ) + α) / (n : ℝ)) : ℝ) =
        (r : ℝ) + α := by
      rw [hfl_div]
      ring
    have hstep1 := congrArg (fun s : ℝ =>
      let k : ℕ := (Int.floor s).toNat
      let α' : ℝ := s - (k : ℝ)
      (1 - α') • V[k % n]'(Nat.mod_lt _ hn_pos) +
        α' • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) hs_eq
    dsimp only at hstep1 ⊢
    rw [hstep1]
    have hfl_s : (Int.floor ((r : ℝ) + α)).toNat = r := by
      have hfl : Int.floor ((r : ℝ) + α) = (r : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨by linarith, by linarith⟩
      rw [hfl, Int.toNat_natCast]
    have hstep2 := congrArg (fun k : ℕ =>
      let α' : ℝ := (r : ℝ) + α - (k : ℝ)
      (1 - α') • V[k % n]'(Nat.mod_lt _ hn_pos) +
        α' • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) hfl_s
    dsimp only at hstep2
    rw [hstep2]
    have hsub : (r : ℝ) + α - (r : ℝ) = α := by ring
    have hmod : r % n = r := Nat.mod_eq_of_lt hr
    simp only [hsub, hmod]

  have hPlNat : ∀ (r : ℕ) (hr : r < n), plCurve V (r : ℝ) = V[r]'hr := by
    intro r hr
    have h := hPlEdge r hr 0 le_rfl zero_lt_one
    simpa using h

  have hPlNatSucc : ∀ (r : ℕ) (hr : r < n),
      plCurve V ((r : ℝ) + 1) = V[(r + 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro r hr
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hr1 | hr1
    · have h1 : (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, hPlNat (r + 1) hr1]
      have hm : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt hr1
      simp only [hm]
    · have hr1' : r + 1 = n := hr1
      have h1 : (r : ℝ) + 1 = (0 : ℝ) + ((1 : ℤ) : ℝ) * (n : ℝ) := by
        have hcast : ((r + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hr1'
        push_cast at hcast ⊢
        linarith
      have h0 : plCurve V (0 : ℝ) = V[0]'hn_pos := by simpa using hPlNat 0 hn_pos
      rw [h1, hPlPer 0 1, h0]
      simp only [hr1', Nat.mod_self]

  have hPlNatPred : ∀ (r : ℕ) (hr : r < n),
      plCurve V ((r : ℝ) - 1) = V[(r + n - 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have h1 : ((0 : ℕ) : ℝ) - 1 =
          ((n - 1 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) * (n : ℝ) := by
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          simpa using (Nat.cast_sub (show 1 ≤ n by omega) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
        rw [hn1]
        push_cast
        ring
      rw [h1, hPlPer ((n - 1 : ℕ) : ℝ) (-1), hPlNat (n - 1) (by omega)]
      have hm : (0 + n - 1) % n = n - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hm]
    · have h1 : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
        simpa using
          ((Nat.cast_sub (show 1 ≤ r by omega) : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ)).symm)
      rw [h1, hPlNat (r - 1) (by omega)]
      have hm : (r + n - 1) % n = r - 1 := by
        have heq : r + n - 1 = (r - 1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hm]

  have hPlInt : ∀ m : ℤ,
      let idx : ℕ := (m % (n : ℤ)).toNat
      have hidx : idx < n := by
        have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_int_pos
        have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (ne_of_gt hn_int_pos)
        omega
      plCurve V (m : ℝ) = V[idx]'hidx ∧
      plCurve V ((m : ℝ) + 1) = V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos) ∧
      plCurve V ((m : ℝ) - 1) = V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro m
    let idx : ℕ := (m % (n : ℤ)).toNat
    have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (ne_of_gt hn_int_pos)
    have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_int_pos
    have hidx : idx < n := by omega
    have hdiv := Int.ediv_mul_add_emod m (n : ℤ)
    have hm_eq : (m : ℝ) = (idx : ℝ) + ((m / (n : ℤ) : ℤ) : ℝ) * (n : ℝ) := by
      have hidx_cast : (idx : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv' : m = (idx : ℤ) + (m / (n : ℤ)) * (n : ℤ) := by
        have hmul : (m / (n : ℤ)) * (n : ℤ) = (n : ℤ) * (m / (n : ℤ)) := mul_comm _ _
        linarith
      exact_mod_cast hdiv'
    refine ⟨?_, ?_, ?_⟩
    · rw [hm_eq, hPlPer (idx : ℝ) (m / (n : ℤ)), hPlNat idx hidx]
    · have hm1 : (m : ℝ) + 1 = ((idx : ℝ) + 1) + ((m / (n : ℤ) : ℤ) : ℝ) * (n : ℝ) := by
        linarith
      rw [hm1, hPlPer ((idx : ℝ) + 1) (m / (n : ℤ)), hPlNatSucc idx hidx]
    · have hm_1 : (m : ℝ) - 1 = ((idx : ℝ) - 1) + ((m / (n : ℤ) : ℤ) : ℝ) * (n : ℝ) := by
        linarith
      rw [hm_1, hPlPer ((idx : ℝ) - 1) (m / (n : ℤ)), hPlNatPred idx hidx]

  have hSCR_eq_local : ∀ t : ℝ,
      smoothCornerRound V ε t =
        localCorner (Int.floor ((n : ℝ) * t / (2 * Real.pi) + 1 / 2)) t := by
    intro t
    unfold smoothCornerRound
    simp only [show V.length = n from rfl, hn_ne, ↓reduceDIte]
    dsimp only [localCorner]
    set k_fl : ℤ := Int.floor ((n : ℝ) * t / (2 * Real.pi) + 1 / 2)
    obtain ⟨h0, h1, h_1⟩ := hPlInt k_fl
    set idx : ℕ := (k_fl % (n : ℤ)).toNat
    have hidx : idx < n := by
      have hlt : k_fl % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k_fl hn_int_pos
      have hnn : 0 ≤ k_fl % (n : ℤ) := Int.emod_nonneg k_fl (ne_of_gt hn_int_pos)
      omega
    have hcurr : V[idx % n]'(Nat.mod_lt _ hn_pos) = V[idx]'hidx :=
      congrArg (fun p : Fin n => V[p.val]'p.isLt)
        (@Fin.ext n ⟨idx % n, Nat.mod_lt _ hn_pos⟩ ⟨idx, hidx⟩ (Nat.mod_eq_of_lt hidx))
    rw [h0, h1, h_1, hcurr]

  have hPer : ∀ t : ℝ, smoothCornerRound V ε (t + 2 * Real.pi) = smoothCornerRound V ε t := by
    intro t
    rw [hSCR_eq_local (t + 2 * Real.pi), hSCR_eq_local t]
    have hs : (n : ℝ) * (t + 2 * Real.pi) / (2 * Real.pi) =
        (n : ℝ) * t / (2 * Real.pi) + (n : ℝ) := by
      field_simp
    have hfl : Int.floor ((n : ℝ) * (t + 2 * Real.pi) / (2 * Real.pi) + 1 / 2) =
        Int.floor ((n : ℝ) * t / (2 * Real.pi) + 1 / 2) + (n : ℤ) := by
      rw [hs, show (n : ℝ) * t / (2 * Real.pi) + (n : ℝ) + 1 / 2 =
        ((n : ℝ) * t / (2 * Real.pi) + 1 / 2) + ((n : ℤ) : ℝ) by push_cast; ring]
      exact Int.floor_add_intCast _ (n : ℤ)
    rw [hfl]
    dsimp only [localCorner]
    rw [hs]
    let k_fl : ℤ := Int.floor ((n : ℝ) * t / (2 * Real.pi) + 1 / 2)
    have hu : (n : ℝ) * t / (2 * Real.pi) + (n : ℝ) - ((k_fl + (n : ℤ) : ℤ) : ℝ) =
        (n : ℝ) * t / (2 * Real.pi) - (k_fl : ℝ) := by push_cast; ring
    have hv0 : plCurve V (((k_fl + (n : ℤ) : ℤ) : ℝ)) = plCurve V (k_fl : ℝ) := by
      rw [show (((k_fl + (n : ℤ) : ℤ) : ℝ)) = (k_fl : ℝ) + ((1 : ℤ) : ℝ) * (n : ℝ) by
        push_cast; ring]
      exact hPlPer (k_fl : ℝ) 1
    have hv1 : plCurve V (((k_fl + (n : ℤ) : ℤ) : ℝ) + 1) = plCurve V ((k_fl : ℝ) + 1) := by
      rw [show (((k_fl + (n : ℤ) : ℤ) : ℝ) + 1) = ((k_fl : ℝ) + 1) + ((1 : ℤ) : ℝ) * (n : ℝ) by
        push_cast; ring]
      exact hPlPer ((k_fl : ℝ) + 1) 1
    have hv_1 : plCurve V (((k_fl + (n : ℤ) : ℤ) : ℝ) - 1) = plCurve V ((k_fl : ℝ) - 1) := by
      rw [show (((k_fl + (n : ℤ) : ℤ) : ℝ) - 1) = ((k_fl : ℝ) - 1) + ((1 : ℤ) : ℝ) * (n : ℝ) by
        push_cast; ring]
      exact hPlPer ((k_fl : ℝ) - 1) 1
    rw [hu, hv0, hv1, hv_1]

  have hWideEq : ∀ (k : ℤ) (t : ℝ),
      (k : ℝ) - 1 + ε ≤ (n : ℝ) * t / (2 * Real.pi) →
      (n : ℝ) * t / (2 * Real.pi) ≤ (k : ℝ) + 1 - ε →
      smoothCornerRound V ε t = localCorner k t := by
    intro k t hlo hhi
    rw [hSCR_eq_local t]
    set s : ℝ := (n : ℝ) * t / (2 * Real.pi)
    set m : ℤ := Int.floor (s + 1 / 2)
    have hm_le : (m : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hm_gt : s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hm_lo : ((k - 1 : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hm_hi : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    have hm_lo_z : k - 1 < m + 1 := Int.cast_lt.mp hm_lo
    have hm_hi_z : m < k + 2 := Int.cast_lt.mp hm_hi
    have hm_cases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
    rcases hm_cases with hmk | hmk | hmk
    · rw [hmk]
      dsimp only [localCorner]
      have hm_gt' : s + 1 / 2 < ((k - 1 : ℤ) : ℝ) + 1 := by rw [← hmk]; exact hm_gt
      have hu_m : ε ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
      have hu_k : s - (k : ℝ) ≤ -ε := by push_cast at hm_gt'; linarith
      rw [hAbsPos _ hu_m, hAbsNeg _ hu_k]
      have hc1 : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
      have hc0 : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
      rw [hc1, hc0]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [hmk]
    · rw [hmk]
      dsimp only [localCorner]
      have hm_le' : ((k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 := by rw [← hmk]; exact hm_le
      have hu_m : s - ((k + 1 : ℤ) : ℝ) ≤ -ε := by push_cast; linarith
      have hu_k : ε ≤ s - (k : ℝ) := by push_cast at hm_le'; linarith
      rw [hAbsNeg _ hu_m, hAbsPos _ hu_k]
      have hc_1 : ((k + 1 : ℤ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      have hc0 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hc_1, hc0]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hEdgeEq : ∀ (j : Fin n) (t : ℝ),
      (j.val : ℝ) + ε ≤ (n : ℝ) * t / (2 * Real.pi) →
      (n : ℝ) * t / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - ε →
      smoothCornerRound V ε t = plCurve V ((n : ℝ) * t / (2 * Real.pi)) := by
    intro j t hlo hhi
    set s : ℝ := (n : ℝ) * t / (2 * Real.pi)
    rw [hWideEq (j.val : ℤ) t (by push_cast; linarith) (by push_cast; linarith)]
    dsimp only [localCorner]
    simp only [Int.cast_natCast]
    have hu : ε ≤ s - (j.val : ℝ) := by linarith
    rw [hAbsPos _ hu, hPlNat j.val j.isLt, hPlNatSucc j.val j.isLt]
    have hs_eq : s = (j.val : ℝ) + (s - (j.val : ℝ)) := by ring
    conv_rhs => rw [hs_eq]
    rw [hPlEdge j.val j.isLt (s - (j.val : ℝ)) (by linarith) (by linarith)]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  
  
  
  have hEdgeNeZero : ∀ (m : ℕ) (hm : m < n),
      V[(m + 1) % n]'(Nat.mod_lt _ hn_pos) ≠ V[m]'hm := by
    intro m hm heq
    have hs1_mem : (m : ℝ) ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      refine ⟨Nat.cast_nonneg m, ?_⟩
      exact_mod_cast hm
    have hs2_mem : (m : ℝ) + 1 / 2 ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm
      exact ⟨by positivity, by linarith⟩
    have hval1 : plCurve V (m : ℝ) = V[m]'hm := hPlNat m hm
    have hval2 : plCurve V ((m : ℝ) + 1 / 2) = V[m]'hm := by
      rw [hPlEdge m hm (1 / 2) (by norm_num) (by norm_num), heq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have heq_st := hSimple (m : ℝ) ((m : ℝ) + 1 / 2) hs1_mem hs2_mem (hval1.trans hval2.symm)
    linarith

  have hBisector : ∀ k : ℤ, ∃ b : R3,
      0 < inner ℝ b (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)) ∧
      0 < inner ℝ b (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)) := by
    intro k
    obtain ⟨hk0, hk1, hk_1⟩ := hPlInt k
    set r : ℕ := (k % (n : ℤ)).toNat
    have hr : r < n := by
      have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_int_pos
      have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_int_pos)
      omega
    set p : ℕ := (r + n - 1) % n
    have hp : p < n := Nat.mod_lt _ hn_pos
    have hp_succ : (p + 1) % n = r := by
      dsimp only [p]
      rw [Nat.mod_add_mod]
      have hsum : r + n - 1 + 1 = r + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hp_ne_r : p ≠ r := by
      dsimp only [p]
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have heq : r + n - 1 = (r - 1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    set d_in : R3 := plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)
    set d_out : R3 := plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)
    have hd_in_eq : d_in = V[r]'hr - V[p]'hp := by
      dsimp only [d_in]
      rw [hk0, hk_1]
    have hd_out_eq : d_out = V[(r + 1) % n]'(Nat.mod_lt _ hn_pos) - V[r]'hr := by
      dsimp only [d_out]
      rw [hk1, hk0]
    have hd_in_ne : d_in ≠ 0 := by
      rw [hd_in_eq, sub_ne_zero]
      have hne := hEdgeNeZero p hp
      simpa only [hp_succ] using hne
    have hd_out_ne : d_out ≠ 0 := by
      rw [hd_out_eq, sub_ne_zero]
      exact hEdgeNeZero r hr
    have hNoFold : ∀ c : ℝ, 0 < c → d_out ≠ (-c) • d_in := by
      intro c hc hfold
      let δ : ℝ := min (1 / 2) (1 / (2 * c))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hcδ_pos : 0 < c * δ := mul_pos hc hδ_pos
      have hcδ_le_half : c * δ ≤ 1 / 2 := by
        have hle : δ ≤ 1 / (2 * c) := min_le_right _ _
        have hmul : c * δ ≤ c * (1 / (2 * c)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hc)
        have hval : c * (1 / (2 * c)) = 1 / 2 := by field_simp
        linarith
      let s1 : ℝ := (p : ℝ) + (1 - c * δ)
      let s2 : ℝ := (r : ℝ) + δ
      have hs1_mem : s1 ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
        have hp1 : (p : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hp
        exact ⟨by dsimp [s1]; linarith, by dsimp [s1]; linarith⟩
      have hs2_mem : s2 ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
        have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hr
        exact ⟨by dsimp [s2]; positivity, by dsimp [s2]; linarith⟩
      have hpl1 : plCurve V s1 = V[r]'hr - (c * δ) • d_in := by
        dsimp only [s1]
        rw [hPlEdge p hp (1 - c * δ) (by linarith) (by linarith), hd_in_eq]
        simp only [hp_succ]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hpl2 : plCurve V s2 = V[r]'hr + δ • d_out := by
        dsimp only [s2]
        rw [hPlEdge r hr δ (le_of_lt hδ_pos) (by linarith), hd_out_eq]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hpl_eq : plCurve V s1 = plCurve V s2 := by
        rw [hpl1, hpl2, hfold, smul_smul]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hs_eq : s1 = s2 := hSimple s1 s2 hs1_mem hs2_mem hpl_eq
      have hfl1 : Int.floor s1 = (p : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨by dsimp [s1]; linarith, by dsimp [s1]; linarith⟩
      have hfl2 : Int.floor s2 = (r : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨by dsimp [s2]; linarith, by dsimp [s2]; linarith⟩
      rw [hs_eq, hfl2] at hfl1
      exact hp_ne_r (Int.ofNat.inj hfl1.symm)
    have hnin_pos : 0 < ‖d_in‖ := norm_pos_iff.mpr hd_in_ne
    have hnout_pos : 0 < ‖d_out‖ := norm_pos_iff.mpr hd_out_ne
    let u_in : R3 := ‖d_in‖⁻¹ • d_in
    let u_out : R3 := ‖d_out‖⁻¹ • d_out
    let b : R3 := u_in + u_out
    have hu_in_norm : ‖u_in‖ = 1 := by
      dsimp only [u_in]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnin_pos)]
    have hu_out_norm : ‖u_out‖ = 1 := by
      dsimp only [u_out]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnout_pos)]
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hu_eq : u_out = -u_in := eq_neg_of_add_eq_zero_right hb0
      have hd_eq : d_out = (-(‖d_out‖ / ‖d_in‖)) • d_in := by
        calc d_out = ‖d_out‖ • u_out := by
              dsimp only [u_out]
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnout_pos), one_smul]
          _ = ‖d_out‖ • (-u_in) := by rw [hu_eq]
          _ = (-(‖d_out‖ / ‖d_in‖)) • d_in := by
              dsimp only [u_in]
              rw [smul_neg, smul_smul, neg_smul]
              congr 1
      exact hNoFold (‖d_out‖ / ‖d_in‖) (div_pos hnout_pos hnin_pos) hd_eq
    have hb_norm_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
    have h1_plus_inner : 0 < 1 + inner ℝ u_in u_out := by
      have hsq : ‖b‖ ^ 2 = 2 * (1 + inner ℝ u_in u_out) := by
        dsimp only [b]
        rw [norm_add_sq_real, hu_in_norm, hu_out_norm]
        ring
      linarith
    refine ⟨b, ?_, ?_⟩
    · have hd_in_u : d_in = ‖d_in‖ • u_in := by
        dsimp only [u_in]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnin_pos), one_smul]
      rw [hd_in_u, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq,
          hu_in_norm, real_inner_comm u_in u_out]
      have : 1 ^ 2 + inner ℝ u_in u_out = 1 + inner ℝ u_in u_out := by ring
      rw [this]
      exact mul_pos hnin_pos h1_plus_inner
    · have hd_out_u : d_out = ‖d_out‖ • u_out := by
        dsimp only [u_out]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnout_pos), one_smul]
      rw [hd_out_u, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq,
          hu_out_norm]
      have : inner ℝ u_in u_out + 1 ^ 2 = 1 + inner ℝ u_in u_out := by ring
      rw [this]
      exact mul_pos hnout_pos h1_plus_inner

  have hPlMinusEps : ∀ r : Fin n,
      plCurve V ((r.val : ℝ) - ε) =
        V[r.val]'r.isLt - ε • (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1)) := by
    intro r
    rw [hPlNat r.val r.isLt, hPlNatPred r.val r.isLt]
    let p : ℕ := (r.val + n - 1) % n
    have hp : p < n := Nat.mod_lt _ hn_pos
    have hp_succ : (p + 1) % n = r.val := by
      dsimp only [p]
      rw [Nat.mod_add_mod]
      have hsum : r.val + n - 1 + 1 = r.val + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hshift : ∃ q : ℤ, (r.val : ℝ) - ε = (p : ℝ) + (1 - ε) + (q : ℝ) * (n : ℝ) := by
      rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
      · refine ⟨-1, ?_⟩
        have hp0 : p = n - 1 := by
          dsimp only [p]
          rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          simpa using (Nat.cast_sub (show 1 ≤ n by omega) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
        rw [hr0, hp0, hn1]
        push_cast
        ring
      · refine ⟨0, ?_⟩
        have hp1 : p = r.val - 1 := by
          dsimp only [p]
          have heq : r.val + n - 1 = (r.val - 1) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hr1 : ((r.val - 1 : ℕ) : ℝ) = (r.val : ℝ) - 1 := by
          simpa using
            (Nat.cast_sub (show 1 ≤ r.val by omega) :
              ((r.val - 1 : ℕ) : ℝ) = (r.val : ℝ) - (1 : ℕ))
        rw [hp1, hr1]
        push_cast
        ring
    obtain ⟨q, hq⟩ := hshift
    rw [hq, hPlPer ((p : ℝ) + (1 - ε)) q, hPlEdge p hp (1 - ε) (by linarith) (by linarith)]
    simp only [hp_succ]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hPlPlusEps : ∀ r : Fin n,
      plCurve V ((r.val : ℝ) + ε) =
        V[r.val]'r.isLt + ε • (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ)) := by
    intro r
    rw [hPlNat r.val r.isLt, hPlNatSucc r.val r.isLt,
        hPlEdge r.val r.isLt ε (le_of_lt hε_pos) (by linarith)]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hMemTri : ∀ (r : Fin n) (u g : ℝ), |u| ≤ g → g ≤ ε →
      plCurve V (r.val : ℝ) +
        (u / 2) • ((plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1)) +
                   (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ))) +
        (g / 2) • ((plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ)) -
                   (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1))) ∈
      cornerTri V ε r := by
    intro r u g hug hgε
    unfold cornerTri
    obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hug
    have hw0_nn : 0 ≤ (g - u) / (2 * ε) := div_nonneg (by linarith) (by positivity)
    have hw1_nn : 0 ≤ 1 - g / ε := sub_nonneg.mpr ((div_le_one hε_pos).mpr hgε)
    have hw2_nn : 0 ≤ (g + u) / (2 * ε) := div_nonneg (by linarith) (by positivity)
    have hw0_mul : ((g - u) / (2 * ε)) * ε = (g - u) / 2 := by field_simp
    have hw2_mul : ((g + u) / (2 * ε)) * ε = (g + u) / 2 := by field_simp
    have hw_sum : (g - u) / (2 * ε) + (1 - g / ε) + (g + u) / (2 * ε) = 1 := by
      field_simp
      ring
    set w0 : ℝ := (g - u) / (2 * ε)
    set w1 : ℝ := 1 - g / ε
    set w2 : ℝ := (g + u) / (2 * ε)
    let w : Fin 3 → ℝ := fun idx =>
      if idx.val = 0 then w0
      else if idx.val = 1 then w1
      else w2
    let z : Fin 3 → R3 := fun idx =>
      if idx.val = 0 then plCurve V ((r.val : ℝ) - ε)
      else if idx.val = 1 then V[r.val]'r.isLt
      else plCurve V ((r.val : ℝ) + ε)
    apply mem_convexHull_of_exists_fintype w z
    · intro idx
      fin_cases idx
      · exact hw0_nn
      · exact hw1_nn
      · exact hw2_nn
    · rw [Fin.sum_univ_three]
      exact hw_sum
    · intro idx
      fin_cases idx <;> simp [z]
    · rw [Fin.sum_univ_three]
      change w0 • plCurve V ((r.val : ℝ) - ε) + w1 • V[r.val]'r.isLt +
          w2 • plCurve V ((r.val : ℝ) + ε) = _
      have hMinus := hPlMinusEps r
      have hPlus := hPlPlusEps r
      set d_in_r : R3 := plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1)
      set d_out_r : R3 := plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ)
      rw [hMinus, hPlus, hPlNat r.val r.isLt]
      clear_value w0 w1 w2 d_in_r d_out_r
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        (V[r.val]'r.isLt).ofLp i * hw_sum -
        d_in_r.ofLp i * hw0_mul +
        d_out_r.ofLp i * hw2_mul

  have hMemSeg : ∀ (j : Fin n) (s : ℝ),
      (j.val : ℝ) + ε ≤ s → s ≤ (j.val : ℝ) + 1 - ε →
      plCurve V s ∈ truncSeg V ε j := by
    intro j s hlo hhi
    unfold truncSeg
    rw [segment_eq_image]
    have hdenom_pos : 0 < 1 - 2 * ε := by linarith
    have hdenom_ne : 1 - 2 * ε ≠ 0 := ne_of_gt hdenom_pos
    set τ : ℝ := (s - ((j.val : ℝ) + ε)) / (1 - 2 * ε)
    have hτ_mul : τ * (1 - 2 * ε) = s - ((j.val : ℝ) + ε) := div_mul_cancel₀ _ hdenom_ne
    refine ⟨τ, ⟨div_nonneg (by linarith) (le_of_lt hdenom_pos),
      (div_le_one hdenom_pos).mpr (by linarith)⟩, ?_⟩
    dsimp only
    rw [hPlEdge j.val j.isLt ε (le_of_lt hε_pos) (by linarith),
        show (j.val : ℝ) + 1 - ε = (j.val : ℝ) + (1 - ε) by ring,
        hPlEdge j.val j.isLt (1 - ε) (by linarith) (by linarith)]
    have hs_eq : s = (j.val : ℝ) + (s - (j.val : ℝ)) := by ring
    conv_rhs => rw [hs_eq]
    rw [hPlEdge j.val j.isLt (s - (j.val : ℝ)) (by linarith) (by linarith)]
    clear_value τ
    have hc1 : (1 - τ) * (1 - ε) + τ * ε = 1 - (s - (j.val : ℝ)) := by
      linear_combination -hτ_mul
    have hc2 : (1 - τ) * ε + τ * (1 - ε) = s - (j.val : ℝ) := by
      linear_combination hτ_mul
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      (V[j.val]'j.isLt).ofLp i * hc1 +
      (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)).ofLp i * hc2

  
  
  
  have hConvPos : ∀ {θ a b_val : ℝ}, 0 ≤ θ → θ ≤ 1 → 0 < a → 0 < b_val →
      0 < (1 - θ) * a + θ * b_val := by
    intro θ a b_val hθ0 hθ1 ha hb_val
    have hm_pos : 0 < min a b_val := lt_min ha hb_val
    have h1 : 0 ≤ (1 - θ) * (a - min a b_val) :=
      mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr (min_le_left a b_val))
    have h2 : 0 ≤ θ * (b_val - min a b_val) :=
      mul_nonneg hθ0 (sub_nonneg.mpr (min_le_right a b_val))
    linarith

  have hLocalSmooth : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (localCorner k) := by
    intro k
    have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (n : ℝ) * t / (2 * Real.pi) - (k : ℝ)) :=
      ((contDiff_const.mul contDiff_id).div_const (2 * Real.pi)).sub contDiff_const
    exact (contDiff_const.add
      ((hu_smooth.div_const 2).smul contDiff_const)).add
      (((hAbsSmooth.comp hu_smooth).div_const 2).smul contDiff_const)

  have hLocalDeriv : ∀ (k : ℤ) (t : ℝ),
      let u : ℝ := (n : ℝ) * t / (2 * Real.pi) - (k : ℝ)
      let θ : ℝ := symmStep ((u + ε) / (2 * ε))
      HasDerivAt (localCorner k)
        (((n : ℝ) / (2 * Real.pi)) •
          ((1 - θ) • (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)) +
           θ • (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)))) t := by
    intro k t
    let u : ℝ := (n : ℝ) * t / (2 * Real.pi) - (k : ℝ)
    let θ : ℝ := symmStep ((u + ε) / (2 * ε))
    let d_in : R3 := plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)
    let d_out : R3 := plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)
    have hu_d : HasDerivAt (fun x : ℝ => (n : ℝ) * x / (2 * Real.pi) - (k : ℝ))
        ((n : ℝ) / (2 * Real.pi)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x / (2 * Real.pi))
          ((n : ℝ) * 1 / (2 * Real.pi)) t :=
        ((hasDerivAt_id t).const_mul (n : ℝ)).div_const (2 * Real.pi)
      have h2 := h1.sub_const (k : ℝ)
      rwa [mul_one] at h2
    have hd_u2 : HasDerivAt (fun x : ℝ => ((n : ℝ) * x / (2 * Real.pi) - (k : ℝ)) / 2)
        (((n : ℝ) / (2 * Real.pi)) / 2) t := hu_d.div_const 2
    have hd_abs2 : HasDerivAt
        (fun x : ℝ => smoothAbs ε ((n : ℝ) * x / (2 * Real.pi) - (k : ℝ)) / 2)
        (((2 * θ - 1) * ((n : ℝ) / (2 * Real.pi))) / 2) t :=
      (((hAbsDeriv u).comp t hu_d :
        HasDerivAt (smoothAbs ε ∘ fun x : ℝ => (n : ℝ) * x / (2 * Real.pi) - (k : ℝ))
          ((2 * θ - 1) * ((n : ℝ) / (2 * Real.pi))) t)).div_const 2
    have hd_tot : HasDerivAt (localCorner k)
        (0 + (((n : ℝ) / (2 * Real.pi)) / 2) • (d_in + d_out) +
          (((2 * θ - 1) * ((n : ℝ) / (2 * Real.pi))) / 2) • (d_out - d_in)) t :=
      ((hasDerivAt_const t (plCurve V (k : ℝ))).add
        (hd_u2.smul_const (d_in + d_out))).add
        (hd_abs2.smul_const (d_out - d_in))
    have hvec_eq :
        (0 : R3) + (((n : ℝ) / (2 * Real.pi)) / 2) • (d_in + d_out) +
          (((2 * θ - 1) * ((n : ℝ) / (2 * Real.pi))) / 2) • (d_out - d_in) =
        ((n : ℝ) / (2 * Real.pi)) • ((1 - θ) • d_in + θ • d_out) := by
      ext i
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [hvec_eq] at hd_tot

  have hLocalInj : ∀ k : ℤ, Function.Injective (localCorner k) := by
    intro k
    obtain ⟨b, hb_in, hb_out⟩ := hBisector k
    let fDeriv : ℝ → ℝ := fun t =>
      let u : ℝ := (n : ℝ) * t / (2 * Real.pi) - (k : ℝ)
      let θ : ℝ := symmStep ((u + ε) / (2 * ε))
      inner ℝ b (((n : ℝ) / (2 * Real.pi)) •
        ((1 - θ) • (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)) +
         θ • (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)))) +
      inner ℝ (0 : R3) (localCorner k t)
    have hfDerivAt : ∀ t : ℝ,
        HasDerivAt (fun t : ℝ => inner ℝ b (localCorner k t)) (fDeriv t) t :=
      fun t => (hasDerivAt_const t b).inner ℝ (hLocalDeriv k t)
    have hfDerivPos : ∀ t : ℝ, 0 < fDeriv t := by
      intro t
      dsimp only [fDeriv]
      let u : ℝ := (n : ℝ) * t / (2 * Real.pi) - (k : ℝ)
      let θ : ℝ := symmStep ((u + ε) / (2 * ε))
      obtain ⟨hθ0, hθ1⟩ := hSymmIcc ((u + ε) / (2 * ε))
      rw [inner_zero_left, add_zero, inner_smul_right, inner_add_right,
          inner_smul_right, inner_smul_right]
      exact mul_pos (div_pos hn_real_pos h2pi_pos) (hConvPos hθ0 hθ1 hb_in hb_out)
    have hStrict : StrictMono (fun t : ℝ => inner ℝ b (localCorner k t)) :=
      strictMono_of_hasDerivAt_pos hfDerivAt hfDerivPos
    intro t1 t2 heq
    exact hStrict.injective (congrArg (inner ℝ b) heq)

  have hEvEq : ∀ (k : ℤ) (t : ℝ),
      (k : ℝ) - 1 + ε < (n : ℝ) * t / (2 * Real.pi) →
      (n : ℝ) * t / (2 * Real.pi) < (k : ℝ) + 1 - ε →
      smoothCornerRound V ε =ᶠ[nhds t] localCorner k := by
    intro k t hlo hhi
    have hcont_s : Continuous (fun x : ℝ => (n : ℝ) * x / (2 * Real.pi)) :=
      (continuous_const.mul continuous_id).div_const (2 * Real.pi)
    have hOpen : IsOpen {x : ℝ |
        (k : ℝ) - 1 + ε < (n : ℝ) * x / (2 * Real.pi) ∧
        (n : ℝ) * x / (2 * Real.pi) < (k : ℝ) + 1 - ε} :=
      (isOpen_lt continuous_const hcont_s).inter (isOpen_lt hcont_s continuous_const)
    exact Filter.eventuallyEq_of_mem (hOpen.mem_nhds ⟨hlo, hhi⟩)
      (fun x hx => hWideEq k x (le_of_lt hx.1) (le_of_lt hx.2))

  have hVel : ∀ k : ℤ, ∀ t : ℝ,
      |(n : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        deriv (smoothCornerRound V ε) t =
          ((n : ℝ) / (2 * Real.pi)) •
            ((1 - θ) • (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)) +
             θ • (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ))) := by
    intro k t habs
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    have hev := hEvEq k t (by linarith) (by linarith)
    let u : ℝ := (n : ℝ) * t / (2 * Real.pi) - (k : ℝ)
    refine ⟨symmStep ((u + ε) / (2 * ε)), hSymmIcc ((u + ε) / (2 * ε)), ?_⟩
    exact ((hLocalDeriv k t).congr_of_eventuallyEq hev).deriv

  have hProx : ∀ k : ℤ, ∀ t : ℝ,
      |(n : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
      ‖smoothCornerRound V ε t - plCurve V (k : ℝ)‖ ≤
        (1 / 2) * max ‖plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)‖
                      ‖plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)‖ := by
    intro k t habs
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    rw [hWideEq k t (by linarith) (by linarith)]
    dsimp only [localCorner]
    let u : ℝ := (n : ℝ) * t / (2 * Real.pi) - (k : ℝ)
    let g : ℝ := smoothAbs ε u
    let d_in : R3 := plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)
    let d_out : R3 := plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)
    let M : ℝ := max ‖d_in‖ ‖d_out‖
    have hug : |u| ≤ g := hAbsLower u
    obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hug
    have hg_half : g ≤ 1 / 2 := by
      rcases le_or_gt |u| ε with huε | huε
      · have := hAbsUpper u huε
        linarith
      · rcases lt_trichotomy u 0 with huneg | hu0 | hupos
        · have hu_neg_eps : u ≤ -ε := by
            rw [abs_of_neg huneg] at huε
            linarith
          have hg_eq : g = -u := hAbsNeg u hu_neg_eps
          linarith
        · rw [hu0, abs_zero] at huε
          linarith
        · have hu_pos_eps : ε ≤ u := by
            rw [abs_of_pos hupos] at huε
            linarith
          have hg_eq : g = u := hAbsPos u hu_pos_eps
          linarith
    have hvec :
        plCurve V (k : ℝ) + (u / 2) • (d_in + d_out) + (g / 2) • (d_out - d_in) -
          plCurve V (k : ℝ) =
        ((g - u) / 2) • (-d_in) + ((g + u) / 2) • d_out := by
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hvec]
    have hc1_nn : 0 ≤ (g - u) / 2 := by linarith
    have hc2_nn : 0 ≤ (g + u) / 2 := by linarith
    have hM_in : ‖d_in‖ ≤ M := le_max_left _ _
    have hM_out : ‖d_out‖ ≤ M := le_max_right _ _
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg d_in) hM_in
    calc ‖((g - u) / 2) • (-d_in) + ((g + u) / 2) • d_out‖
        ≤ ‖((g - u) / 2) • (-d_in)‖ + ‖((g + u) / 2) • d_out‖ := norm_add_le _ _
      _ = ((g - u) / 2) * ‖d_in‖ + ((g + u) / 2) * ‖d_out‖ := by
            rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hc1_nn, abs_of_nonneg hc2_nn]
      _ ≤ ((g - u) / 2) * M + ((g + u) / 2) * M := by nlinarith
      _ = g * M := by ring
      _ ≤ (1 / 2) * M := by nlinarith

  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound V ε) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    let k : ℤ := Int.floor ((n : ℝ) * t / (2 * Real.pi) + 1 / 2)
    have hfl1 : (k : ℝ) ≤ (n : ℝ) * t / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hfl2 : (n : ℝ) * t / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hev := hEvEq k t (by linarith) (by linarith)
    exact (hLocalSmooth k).contDiffAt.congr_of_eventuallyEq hev

  have hImm : ∀ t : ℝ, deriv (smoothCornerRound V ε) t ≠ 0 := by
    intro t
    let k : ℤ := Int.floor ((n : ℝ) * t / (2 * Real.pi) + 1 / 2)
    have hfl1 : (k : ℝ) ≤ (n : ℝ) * t / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hfl2 : (n : ℝ) * t / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have habs : |(n : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hderiv⟩ := hVel k t habs
    obtain ⟨b, hb_in, hb_out⟩ := hBisector k
    intro hzero
    have hpos : 0 < inner ℝ b (deriv (smoothCornerRound V ε) t) := by
      rw [hderiv, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
      exact mul_pos (div_pos hn_real_pos h2pi_pos) (hConvPos hθ0 hθ1 hb_in hb_out)
    rw [hzero, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos

  have hInjOn : Set.InjOn (smoothCornerRound V ε) (Set.Ico 0 (2 * Real.pi)) := by
    set γ : ℝ → R3 := smoothCornerRound V ε
    have hPerInt : ∀ (t : ℝ) (m : ℤ), γ (t + (m : ℝ) * (2 * Real.pi)) = γ t := by
      intro t m
      induction m using Int.induction_on with
      | zero => simp
      | succ i ih =>
          rw [show t + ((i + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring]
          exact (hPer _).trans ih
      | pred i ih =>
          have hstep : γ (t + ((- (i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) =
              γ ((t + ((- (i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi) :=
            (hPer _).symm
          rw [hstep, show (t + ((- (i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
            t + ((- (i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact ih
    have hShiftUniq : ∀ {t1 t2 : ℝ} {m1 m2 : ℤ},
        t1 ∈ Set.Ico 0 (2 * Real.pi) →
        t2 ∈ Set.Ico 0 (2 * Real.pi) →
        t1 + (m1 : ℝ) * (2 * Real.pi) = t2 + (m2 : ℝ) * (2 * Real.pi) →
        t1 = t2 := by
      intro t1 t2 m1 m2 ht1 ht2 heq
      obtain ⟨ht1_0, ht1_2pi⟩ := ht1
      obtain ⟨ht2_0, ht2_2pi⟩ := ht2
      have hdiff : ((m1 - m2 : ℤ) : ℝ) * (2 * Real.pi) = t2 - t1 := by
        push_cast
        linarith
      have hlt1 : ((m1 - m2 : ℤ) : ℝ) < (1 : ℤ) := by
        simp only [Int.cast_one]
        nlinarith
      have hgt1 : ((-1 : ℤ) : ℝ) < ((m1 - m2 : ℤ) : ℝ) := by
        simp only [Int.cast_neg, Int.cast_one]
        nlinarith
      have hm_lt : m1 - m2 < 1 := Int.cast_lt.mp hlt1
      have hm_gt : -1 < m1 - m2 := Int.cast_lt.mp hgt1
      have hm_eq : m1 = m2 := by omega
      subst hm_eq
      linarith
    let I_win : Fin n → Set ℝ := fun r =>
      {t : ℝ | (r.val : ℝ) - 1 + ε ≤ (n : ℝ) * t / (2 * Real.pi) ∧
               (n : ℝ) * t / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - ε}
    have hWinInj : ∀ (r : Fin n) {ta tb : ℝ},
        ta ∈ I_win r → tb ∈ I_win r → γ ta = γ tb → ta = tb := by
      intro r ta tb hta htb heq
      have h1 : localCorner (r.val : ℤ) ta = γ ta :=
        (hWideEq (r.val : ℤ) ta (by simpa using hta.1) (by simpa using hta.2)).symm
      have h2 : localCorner (r.val : ℤ) tb = γ tb :=
        (hWideEq (r.val : ℤ) tb (by simpa using htb.1) (by simpa using htb.2)).symm
      exact hLocalInj (r.val : ℤ) (h1.trans (heq.trans h2.symm))
    have hClassify : ∀ {t : ℝ}, t ∈ Set.Ico 0 (2 * Real.pi) →
        (∃ (r : Fin n) (m : ℤ), γ t ∈ cornerTri V ε r ∧
          t + (m : ℝ) * (2 * Real.pi) ∈ I_win r) ∨
        (∃ j : Fin n,
          (j.val : ℝ) + ε ≤ (n : ℝ) * t / (2 * Real.pi) ∧
          (n : ℝ) * t / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - ε ∧
          γ t = plCurve V ((n : ℝ) * t / (2 * Real.pi)) ∧
          γ t ∈ truncSeg V ε j) := by
      intro t ⟨ht0, ht2pi⟩
      let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
      have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (le_of_lt hn_real_pos) ht0) (le_of_lt h2pi_pos)
      have hsn : s < (n : ℝ) := by
        dsimp only [s]
        rw [div_lt_iff₀ h2pi_pos]
        nlinarith
      let k : ℤ := Int.floor (s + 1 / 2)
      rcases le_or_gt |s - (k : ℝ)| ε with hC | hE
      · left
        have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_int_pos)
        have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_int_pos
        let r : Fin n := ⟨(k % (n : ℤ)).toNat, by omega⟩
        let m : ℤ := -(k / (n : ℤ))
        have hdiv := Int.ediv_mul_add_emod k (n : ℤ)
        have hr_cast : (r.val : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hnn
        have hk_shift : (k : ℝ) + (m : ℝ) * (n : ℝ) = (r.val : ℝ) := by
          have hmul : m * (n : ℤ) = -((n : ℤ) * (k / (n : ℤ))) := by
            dsimp only [m]
            ring
          have hz : k + m * (n : ℤ) = (r.val : ℤ) := by linarith
          exact_mod_cast hz
        let t_sh : ℝ := t + (m : ℝ) * (2 * Real.pi)
        have hs_sh : (n : ℝ) * t_sh / (2 * Real.pi) = (r.val : ℝ) + (s - (k : ℝ)) := by
          dsimp only [t_sh, s]
          have h1 : (n : ℝ) * (t + (m : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
              (n : ℝ) * t / (2 * Real.pi) + (m : ℝ) * (n : ℝ) := by
            field_simp
          rw [h1]
          linarith
        obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hC
        have ht_win : t_sh ∈ I_win r := by
          change (r.val : ℝ) - 1 + ε ≤ (n : ℝ) * t_sh / (2 * Real.pi) ∧
                 (n : ℝ) * t_sh / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - ε
          rw [hs_sh]
          exact ⟨by linarith, by linarith⟩
        have hγ_eq : γ t = localCorner (r.val : ℤ) t_sh := by
          rw [← hPerInt t m]
          exact hWideEq (r.val : ℤ) t_sh (by simpa using ht_win.1) (by simpa using ht_win.2)
        have hmem_tri : γ t ∈ cornerTri V ε r := by
          rw [hγ_eq]
          dsimp only [localCorner]
          simp only [Int.cast_natCast]
          let u_sh : ℝ := (n : ℝ) * t_sh / (2 * Real.pi) - (r.val : ℝ)
          have hu_sh_eq : u_sh = s - (k : ℝ) := by dsimp [u_sh]; linarith
          have hu_sh_abs : |u_sh| ≤ ε := by rw [hu_sh_eq]; exact hC
          exact hMemTri r u_sh (smoothAbs ε u_sh) (hAbsLower u_sh) (hAbsUpper u_sh hu_sh_abs)
        exact ⟨r, m, hmem_tri, ht_win⟩
      · right
        let j_z : ℤ := Int.floor s
        have hj_nn : 0 ≤ j_z := Int.floor_nonneg.mpr hs0
        have hj_lt : j_z < (n : ℤ) := Int.floor_lt.mpr hsn
        let j : Fin n := ⟨j_z.toNat, by omega⟩
        have hj_cast : (j.val : ℝ) = (j_z : ℝ) := by
          have hz : (j.val : ℤ) = j_z := Int.toNat_of_nonneg hj_nn
          exact_mod_cast hz
        have hs_ge_j : (j.val : ℝ) ≤ s := by
          rw [hj_cast]
          exact Int.floor_le s
        have hs_lt_j1 : s < (j.val : ℝ) + 1 := by
          rw [hj_cast]
          exact Int.lt_floor_add_one s
        have hs_lo : (j.val : ℝ) + ε ≤ s := by
          by_contra hlt_eps
          rw [not_le] at hlt_eps
          have hk_eq_j : k = (j.val : ℤ) := by
            dsimp only [k]
            rw [Int.floor_eq_iff, Int.cast_natCast]
            exact ⟨by linarith, by linarith⟩
          have habs_lt : |s - (k : ℝ)| < ε := by
            rw [hk_eq_j, Int.cast_natCast, abs_of_nonneg (by linarith)]
            linarith
          linarith
        have hs_hi : s ≤ (j.val : ℝ) + 1 - ε := by
          by_contra hgt_eps
          rw [not_le] at hgt_eps
          have hk_eq_j1 : k = (j.val : ℤ) + 1 := by
            dsimp only [k]
            rw [Int.floor_eq_iff]
            exact ⟨by push_cast; linarith, by push_cast; linarith⟩
          have habs_lt : |s - (k : ℝ)| < ε := by
            rw [hk_eq_j1]
            push_cast
            rw [abs_of_neg (by linarith)]
            linarith
          linarith
        have hγ_edge : γ t = plCurve V s := hEdgeEq j t hs_lo hs_hi
        exact ⟨j, hs_lo, hs_hi, hγ_edge, hγ_edge.symm ▸ hMemSeg j s hs_lo hs_hi⟩
    have hIncidentShift : ∀ (r j : Fin n) {t : ℝ},
        (j.val : ℝ) + ε ≤ (n : ℝ) * t / (2 * Real.pi) →
        (n : ℝ) * t / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - ε →
        (j.val = r.val ∨ (j.val + 1) % n = r.val) →
        ∃ m : ℤ, t + (m : ℝ) * (2 * Real.pi) ∈ I_win r := by
      intro r j t hlo hhi hinc
      rcases hinc with hjr | hj1r
      · refine ⟨0, ?_⟩
        change (r.val : ℝ) - 1 + ε ≤ (n : ℝ) * (t + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ∧
               (n : ℝ) * (t + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - ε
        simp only [Int.cast_zero, zero_mul, add_zero, ← hjr]
        exact ⟨by linarith, by linarith⟩
      · rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hj1_lt | hj1_eq
        · refine ⟨0, ?_⟩
          have hr_eq : r.val = j.val + 1 := by
            rw [← hj1r, Nat.mod_eq_of_lt hj1_lt]
          change (r.val : ℝ) - 1 + ε ≤ (n : ℝ) * (t + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ∧
                 (n : ℝ) * (t + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - ε
          simp only [Int.cast_zero, zero_mul, add_zero, hr_eq, Nat.cast_add, Nat.cast_one]
          exact ⟨by linarith, by linarith⟩
        · refine ⟨-1, ?_⟩
          have hj1_eq' : j.val + 1 = n := hj1_eq
          have hr_zero : r.val = 0 := by
            rw [← hj1r, hj1_eq', Nat.mod_self]
          have hj_eq : (j.val : ℝ) = (n : ℝ) - 1 := by
            have hcast : ((j.val + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hj1_eq'
            push_cast at hcast
            linarith
          have hs_m1 : (n : ℝ) * (t + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
              (n : ℝ) * t / (2 * Real.pi) - (n : ℝ) := by
            push_cast
            field_simp
            ring
          change (r.val : ℝ) - 1 + ε ≤ (n : ℝ) * (t + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ∧
                 (n : ℝ) * (t + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - ε
          rw [hs_m1, hr_zero, Nat.cast_zero]
          exact ⟨by linarith, by linarith⟩
    have hCE : ∀ {tc te : ℝ} (r : Fin n) (mc : ℤ) (j : Fin n),
        tc ∈ Set.Ico 0 (2 * Real.pi) →
        te ∈ Set.Ico 0 (2 * Real.pi) →
        γ tc ∈ cornerTri V ε r →
        tc + (mc : ℝ) * (2 * Real.pi) ∈ I_win r →
        (j.val : ℝ) + ε ≤ (n : ℝ) * te / (2 * Real.pi) →
        (n : ℝ) * te / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - ε →
        γ te ∈ truncSeg V ε j →
        γ tc = γ te →
        tc = te := by
      intro tc te r mc j htc hte htri htc_win hte_lo hte_hi hseg heq
      by_cases hnoninc : j.val ≠ r.val ∧ (j.val + 1) % n ≠ r.val
      · exfalso
        exact Set.disjoint_left.mp (hDisjSeg r j hnoninc.1 hnoninc.2) htri (heq ▸ hseg)
      · have hinc : j.val = r.val ∨ (j.val + 1) % n = r.val := by
          rcases eq_or_ne j.val r.val with h1 | h1
          · exact Or.inl h1
          · rcases eq_or_ne ((j.val + 1) % n) r.val with h2 | h2
            · exact Or.inr h2
            · exact False.elim (hnoninc ⟨h1, h2⟩)
        obtain ⟨me, hte_win⟩ := hIncidentShift r j hte_lo hte_hi hinc
        have hγ_sh : γ (tc + (mc : ℝ) * (2 * Real.pi)) = γ (te + (me : ℝ) * (2 * Real.pi)) := by
          rw [hPerInt tc mc, hPerInt te me, heq]
        exact hShiftUniq htc hte (hWinInj r htc_win hte_win hγ_sh)
    intro t1 ht1 t2 ht2 heq
    rcases hClassify ht1 with ⟨r1, m1, htri1, hwin1⟩ | ⟨j1, hlo1, hhi1, hpl1, hseg1⟩ <;>
      rcases hClassify ht2 with ⟨r2, m2, htri2, hwin2⟩ | ⟨j2, hlo2, hhi2, hpl2, hseg2⟩
    · rcases eq_or_ne r1 r2 with rfl | hne
      · have hγ_sh : γ (t1 + (m1 : ℝ) * (2 * Real.pi)) = γ (t2 + (m2 : ℝ) * (2 * Real.pi)) := by
          rw [hPerInt t1 m1, hPerInt t2 m2, heq]
        exact hShiftUniq ht1 ht2 (hWinInj r1 hwin1 hwin2 hγ_sh)
      · exfalso
        exact Set.disjoint_left.mp (hDisjTri r1 r2 hne) htri1 (heq ▸ htri2)
    · exact hCE r1 m1 j2 ht1 ht2 htri1 hwin1 hlo2 hhi2 hseg2 heq
    · exact (hCE r2 m2 j1 ht2 ht1 htri2 hwin2 hlo1 hhi1 hseg1 heq.symm).symm
    · have hs1_mem : (n : ℝ) * t1 / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
        refine ⟨div_nonneg (mul_nonneg (le_of_lt hn_real_pos) ht1.1) (le_of_lt h2pi_pos), ?_⟩
        rw [div_lt_iff₀ h2pi_pos]
        nlinarith [ht1.2]
      have hs2_mem : (n : ℝ) * t2 / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
        refine ⟨div_nonneg (mul_nonneg (le_of_lt hn_real_pos) ht2.1) (le_of_lt h2pi_pos), ?_⟩
        rw [div_lt_iff₀ h2pi_pos]
        nlinarith [ht2.2]
      have hpl_eq : plCurve V ((n : ℝ) * t1 / (2 * Real.pi)) =
          plCurve V ((n : ℝ) * t2 / (2 * Real.pi)) :=
        hpl1.symm.trans (heq.trans hpl2)
      have hs_eq := hSimple _ _ hs1_mem hs2_mem hpl_eq
      have hmul_eq : (n : ℝ) * t1 = (n : ℝ) * t2 := by
        have hmul := congrArg (fun x => x * (2 * Real.pi)) hs_eq
        rwa [div_mul_cancel₀ _ h2pi_ne, div_mul_cancel₀ _ h2pi_ne] at hmul
      exact mul_left_cancel₀ hn_real_ne hmul_eq

  refine ⟨⟨{ curve := smoothCornerRound V ε
             smooth := hSmooth
             periodic := hPer
             injOn := hInjOn
             immersion := hImm }, rfl⟩, hProx, hVel⟩


theorem inscribed_polygon_valid_and_sections (K : Knot) (r₀ : ℝ)
    (Φ : OpenPartialHomeomorph R3 R3) (δ_sec : ℝ)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hΦ_src : Φ.source = solidTorus r₀)
    (hΦ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source)
    (hΦ_symm_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target)
    (hΦ_core : ∀ θ : ℝ, Φ (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = K.curve θ)
    (hδ_pos : 0 < δ_sec) :
    ∃ P : PLKnot,
      P.IsSimple ∧
      ValidRoundingRadius P.vertices (1 / 4 : ℝ) ∧
      (∃ ξ_PL : ℝ → ℝ × ℝ,
        Continuous ξ_PL ∧
        (∀ θ : ℝ, ξ_PL (θ + 2 * Real.pi) = ξ_PL θ) ∧
        (∀ θ : ℝ, |(ξ_PL θ).1| ≤ δ_sec ∧ |(ξ_PL θ).2| ≤ δ_sec) ∧
        P.image = Φ '' torusSectionSet ξ_PL) ∧
      (∀ γ : ℝ → R3,
        ContDiff ℝ (⊤ : ℕ∞) γ →
        (∀ t : ℝ, γ (t + 2 * Real.pi) = γ t) →
        (∀ k : ℤ, ∀ t : ℝ,
          |(P.vertices.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
          ‖γ t - plCurve P.vertices (k : ℝ)‖ ≤
            (1 / 2) * max ‖plCurve P.vertices (k : ℝ) - plCurve P.vertices ((k : ℝ) - 1)‖
                          ‖plCurve P.vertices ((k : ℝ) + 1) - plCurve P.vertices (k : ℝ)‖) →
        (∀ k : ℤ, ∀ t : ℝ,
          |(P.vertices.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
          ∃ θ ∈ Set.Icc (0 : ℝ) 1,
            deriv γ t =
              ((P.vertices.length : ℝ) / (2 * Real.pi)) •
                ((1 - θ) • (plCurve P.vertices (k : ℝ) - plCurve P.vertices ((k : ℝ) - 1)) +
                 θ • (plCurve P.vertices ((k : ℝ) + 1) - plCurve P.vertices (k : ℝ)))) →
        ∃ ξ_sm : ℝ → ℝ × ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ξ_sm ∧
          (∀ θ : ℝ, ξ_sm (θ + 2 * Real.pi) = ξ_sm θ) ∧
          (∀ θ : ℝ, |(ξ_sm θ).1| ≤ δ_sec ∧ |(ξ_sm θ).2| ≤ δ_sec) ∧
          Set.range γ = Φ '' torusSectionSet ξ_sm) :=
by
  have hr3_norm_sq : ∀ w : R3, ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hr3_coord_le_norm : ∀ (w : R3) (j : Fin 3), |w j| ≤ ‖w‖ := by
    intro w j
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
  have hPerInt : ∀ {E : Type} (f : ℝ → E) (T : ℝ), (∀ t, f (t + T) = f t) →
      ∀ (q : ℤ) (t : ℝ), f (t + (q : ℝ) * T) = f t := by
    intro E f T hf q
    induction q using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      push_cast at ih ⊢
      rw [show t + ((n : ℝ) + 1) * T = (t + (n : ℝ) * T) + T by ring, hf, ih]
    | pred n ih =>
      intro t
      push_cast at ih ⊢
      have h1 := hf (t + (-(n : ℝ) - 1) * T)
      rw [show (t + (-(n : ℝ) - 1) * T) + T = t + -(n : ℝ) * T by ring] at h1
      rw [← h1, ih]
  have hDerivPerInt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℝ → E) (T : ℝ), (∀ (q : ℤ) (t : ℝ), f (t + (q : ℝ) * T) = f t) →
      ∀ (q : ℤ) (t : ℝ), deriv f (t + (q : ℝ) * T) = deriv f t := by
    intro E _ _ f T hf q t
    rw [← deriv_comp_add_const f ((q : ℝ) * T) t]
    congr 1
    funext s
    exact hf q s
  have hK_per : ∀ (q : ℤ) (θ : ℝ), K.curve (θ + (q : ℝ) * (2 * Real.pi)) = K.curve θ :=
    hPerInt K.curve (2 * Real.pi) K.periodic
  have hPlEq : ∀ (N : ℕ), 0 < N → ∀ (m : ℤ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
      plCurve (inscribedVertices K N) ((m : ℝ) + τ) =
        (1 - τ) • K.curve (2 * Real.pi * (m : ℝ) / (N : ℝ)) +
        τ • K.curve (2 * Real.pi * ((m : ℝ) + 1) / (N : ℝ)) := by
    intro N hN m τ hτ0 hτ1
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hAux : ∀ (m₀ : ℤ) (τ₀ : ℝ), 0 ≤ τ₀ → τ₀ < 1 →
        plCurve (inscribedVertices K N) ((m₀ : ℝ) + τ₀) =
          (1 - τ₀) • K.curve (2 * Real.pi * (m₀ : ℝ) / (N : ℝ)) +
          τ₀ • K.curve (2 * Real.pi * ((m₀ : ℝ) + 1) / (N : ℝ)) := by
      intro m₀ τ₀ h0 h1
      have hlen : (inscribedVertices K N).length = N := List.length_ofFn
      have hlen_ne : (inscribedVertices K N).length ≠ 0 := by omega
      unfold plCurve
      rw [dif_neg hlen_ne]
      let q : ℤ := m₀ / (N : ℤ)
      let r : ℤ := m₀ % (N : ℤ)
      have hqr : (N : ℤ) * q + r = m₀ := Int.mul_ediv_add_emod m₀ (N : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg m₀ (by omega)
      have hrN : r < (N : ℤ) := Int.emod_lt_of_pos m₀ (by omega)
      let rN : ℕ := r.toNat
      have hrN_cast : (rN : ℤ) = r := Int.toNat_of_nonneg hr0
      have hrN_lt : rN < N := by omega
      have hm_real : (m₀ : ℝ) = (N : ℝ) * (q : ℝ) + (rN : ℝ) := by
        have : (m₀ : ℤ) = (N : ℤ) * q + (rN : ℤ) := by omega
        exact_mod_cast this
      have hrN_ub : (rN : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : rN + 1 ≤ N)
      have hrN_lb : (0 : ℝ) ≤ (rN : ℝ) := Nat.cast_nonneg rN
      have hfloor1 : Int.floor (((m₀ : ℝ) + τ₀) / ((inscribedVertices K N).length : ℝ)) = q := by
        rw [hlen, Int.floor_eq_iff, le_div_iff₀ hN_real, div_lt_iff₀ hN_real]
        exact ⟨by nlinarith, by nlinarith⟩
      have hs_eq : ((m₀ : ℝ) + τ₀) - ((inscribedVertices K N).length : ℝ) *
          (Int.floor (((m₀ : ℝ) + τ₀) / ((inscribedVertices K N).length : ℝ)) : ℝ) =
          (rN : ℝ) + τ₀ := by
        rw [hfloor1, hlen]
        linarith
      have hfloor2 : Int.floor ((rN : ℝ) + τ₀) = (rN : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hk_eq : (Int.floor ((rN : ℝ) + τ₀)).toNat = rN := by
        rw [hfloor2]
        exact Int.toNat_natCast rN
      dsimp only
      simp only [hs_eq, hk_eq]
      have hα_eq : (rN : ℝ) + τ₀ - (rN : ℝ) = τ₀ := by ring
      rw [hα_eq]
      congr 1
      · congr 1
        have hget1 : (inscribedVertices K N)[rN % (inscribedVertices K N).length]'
            (Nat.mod_lt _ (Nat.pos_of_ne_zero hlen_ne)) =
            K.curve (2 * Real.pi * (rN : ℝ) / (N : ℝ)) := by
          simp [inscribedVertices, Nat.mod_eq_of_lt hrN_lt]
        rw [hget1]
        have hang1 : 2 * Real.pi * (m₀ : ℝ) / (N : ℝ) =
            2 * Real.pi * (rN : ℝ) / (N : ℝ) + (q : ℝ) * (2 * Real.pi) := by
          rw [hm_real]; field_simp; ring
        rw [hang1, hK_per]
      · congr 1
        rcases lt_or_eq_of_le (by omega : rN + 1 ≤ N) with hlt | heq
        · have hget2 : (inscribedVertices K N)[(rN + 1) % (inscribedVertices K N).length]'
              (Nat.mod_lt _ (Nat.pos_of_ne_zero hlen_ne)) =
              K.curve (2 * Real.pi * ((rN + 1 : ℕ) : ℝ) / (N : ℝ)) := by
            simp [inscribedVertices, Nat.mod_eq_of_lt hlt]
          rw [hget2]
          have hang2 : 2 * Real.pi * ((m₀ : ℝ) + 1) / (N : ℝ) =
              2 * Real.pi * ((rN + 1 : ℕ) : ℝ) / (N : ℝ) + (q : ℝ) * (2 * Real.pi) := by
            push_cast; rw [hm_real]; field_simp; ring
          rw [hang2, hK_per]
        · have hget2 : (inscribedVertices K N)[(rN + 1) % (inscribedVertices K N).length]'
              (Nat.mod_lt _ (Nat.pos_of_ne_zero hlen_ne)) =
              K.curve (2 * Real.pi * (0 : ℝ) / (N : ℝ)) := by
            simp [inscribedVertices, heq, Nat.mod_self]
          rw [hget2]
          have hrN_eq_N : (rN : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heq
          have hang2 : 2 * Real.pi * ((m₀ : ℝ) + 1) / (N : ℝ) =
              2 * Real.pi * (0 : ℝ) / (N : ℝ) + ((q + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; rw [hm_real, ← hrN_eq_N]; field_simp; ring
          rw [hang2, hK_per]
    rcases lt_or_eq_of_le hτ1 with hlt | rfl
    · exact hAux m τ hτ0 hlt
    · have hcast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) + 0 := by push_cast; ring
      rw [hcast, hAux (m + 1) 0 le_rfl zero_lt_one]
      push_cast
      simp
  have hPlCP : ∀ (N : ℕ), 0 < N →
      Continuous (plCurve (inscribedVertices K N)) ∧
      ∀ (q : ℤ) (x : ℝ), plCurve (inscribedVertices K N) (x + (q : ℝ) * (N : ℝ)) =
        plCurve (inscribedVertices K N) x := by
    intro N hN
    have hPer1 : ∀ x : ℝ,
        plCurve (inscribedVertices K N) (x + (N : ℝ)) = plCurve (inscribedVertices K N) x := by
      intro x
      let m : ℤ := Int.floor x
      let τ : ℝ := x - (m : ℝ)
      have hτ0 : 0 ≤ τ := sub_nonneg.mpr (Int.floor_le x)
      have hτ1 : τ ≤ 1 := by linarith [Int.lt_floor_add_one x]
      have hx1 : x = (m : ℝ) + τ := by simp [τ]
      have hx2 : x + (N : ℝ) = ((m + (N : ℤ) : ℤ) : ℝ) + τ := by push_cast; simp [τ]; ring
      rw [hx2, hPlEq N hN (m + N) τ hτ0 hτ1, hx1, hPlEq N hN m τ hτ0 hτ1]
      push_cast
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have ha1 : 2 * Real.pi * ((m : ℝ) + (N : ℝ)) / (N : ℝ) =
          2 * Real.pi * (m : ℝ) / (N : ℝ) + (1 : ℤ) * (2 * Real.pi) := by
        push_cast; field_simp
      have ha2 : 2 * Real.pi * ((m : ℝ) + (N : ℝ) + 1) / (N : ℝ) =
          2 * Real.pi * ((m : ℝ) + 1) / (N : ℝ) + (1 : ℤ) * (2 * Real.pi) := by
        push_cast; field_simp; ring
      rw [ha1, ha2, hK_per, hK_per]
    refine ⟨continuous_iff_continuousAt.mpr fun x₀ => ?_, hPerInt _ (N : ℝ) hPer1⟩
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · let mL : ℤ := if x₀ = (Int.floor x₀ : ℝ) then Int.floor x₀ - 1 else Int.floor x₀
      have hmL_lt : (mL : ℝ) < x₀ := by
        dsimp only [mL]
        split_ifs with h
        · push_cast; linarith
        · exact lt_of_le_of_ne (Int.floor_le x₀) (Ne.symm h)
      have hmL_ge : x₀ ≤ (mL : ℝ) + 1 := by
        dsimp only [mL]
        split_ifs with h
        · push_cast; linarith
        · exact le_of_lt (Int.lt_floor_add_one x₀)
      let fL : ℝ → R3 := fun x =>
        (1 - (x - (mL : ℝ))) • K.curve (2 * Real.pi * (mL : ℝ) / (N : ℝ)) +
        (x - (mL : ℝ)) • K.curve (2 * Real.pi * ((mL : ℝ) + 1) / (N : ℝ))
      have hfL_cont : Continuous fL := by fun_prop
      refine (hfL_cont.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioc_mem_nhdsLE hmL_lt] with x hx
        have h1 : x = (mL : ℝ) + (x - (mL : ℝ)) := by ring
        nth_rw 1 [h1]
        exact hPlEq N hN mL (x - mL) (by linarith [hx.1]) (by linarith [hx.2])
      · have h1 : x₀ = (mL : ℝ) + (x₀ - (mL : ℝ)) := by ring
        nth_rw 1 [h1]
        exact hPlEq N hN mL (x₀ - mL) (by linarith) (by linarith)
    · let mR : ℤ := Int.floor x₀
      have hmR_le : (mR : ℝ) ≤ x₀ := Int.floor_le x₀
      have hmR_lt : x₀ < (mR : ℝ) + 1 := Int.lt_floor_add_one x₀
      let fR : ℝ → R3 := fun x =>
        (1 - (x - (mR : ℝ))) • K.curve (2 * Real.pi * (mR : ℝ) / (N : ℝ)) +
        (x - (mR : ℝ)) • K.curve (2 * Real.pi * ((mR : ℝ) + 1) / (N : ℝ))
      have hfR_cont : Continuous fR := by fun_prop
      refine (hfR_cont.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ico_mem_nhdsGE hmR_lt] with x hx
        have h1 : x = (mR : ℝ) + (x - (mR : ℝ)) := by ring
        nth_rw 1 [h1]
        exact hPlEq N hN mR (x - mR) (by linarith [hx.1]) (by linarith [hx.2])
      · have h1 : x₀ = (mR : ℝ) + (x₀ - (mR : ℝ)) := by ring
        nth_rw 1 [h1]
        exact hPlEq N hN mR (x₀ - mR) (by linarith) (by linarith)
  have hPart0A : ∃ (v_min v_max C₂ m_ch : ℝ),
      0 < v_min ∧ 1 ≤ v_max ∧ 1 ≤ C₂ ∧ 0 < m_ch ∧
      (∀ a b : ℝ, ‖K.curve a - K.curve b‖ ≤ v_max * |a - b|) ∧
      (∀ θ θ₀ : ℝ, ‖K.curve θ - K.curve θ₀ - (θ - θ₀) • deriv K.curve θ₀‖ ≤
        C₂ * (θ - θ₀) ^ 2) ∧
      (∀ a h τ : ℝ, 0 ≤ h → 0 ≤ τ → τ ≤ 1 →
        ‖(1 - τ) • K.curve a + τ • K.curve (a + h) - K.curve (a + τ * h)‖ ≤
          (1 / 4) * C₂ * h ^ 2) ∧
      (∀ N : ℕ, 6 ≤ N →
        C₂ * (2 * Real.pi / (N : ℝ)) ≤ (1 / 8) * v_min →
        4 * v_max * (2 * Real.pi / (N : ℝ)) ≤ m_ch →
        IsSimplePoly (inscribedVertices K N) ∧
        ValidRoundingRadius (inscribedVertices K N) (1 / 4 : ℝ)) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hK'_per := hDerivPerInt K.curve (2 * Real.pi) hK_per
    have hK''_per := hDerivPerInt (deriv K.curve) (2 * Real.pi) hK'_per
    have hCD2 : ContDiff ℝ 2 K.curve := K.smooth.of_le (by decide)
    have hCD1_K' : ContDiff ℝ 1 (deriv K.curve) :=
      (K.smooth.of_le (by decide : (1 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
    have hK_diff : Differentiable ℝ K.curve := hCD2.differentiable (by decide)
    have hK'_diff : Differentiable ℝ (deriv K.curve) := hCD1_K'.differentiable (by decide)
    have hK'_cont : Continuous (deriv K.curve) := hCD1_K'.continuous
    have hK''_cont : Continuous (deriv (deriv K.curve)) := hCD1_K'.continuous_deriv le_rfl
    have hMod : ∀ θ : ℝ, ∃ q : ℤ, θ - (q : ℝ) * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
      intro θ
      refine ⟨Int.floor (θ / (2 * Real.pi)), ?_, ?_⟩
      · have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
        linarith
      · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        linarith
    have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, h2pi.le⟩
    obtain ⟨θ_min, _, hMin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
      (continuous_norm.comp hK'_cont).continuousOn
    rw [isMinOn_iff] at hMin
    let v_min : ℝ := ‖deriv K.curve θ_min‖
    have hv_min_pos : 0 < v_min := norm_pos_iff.mpr (K.immersion θ_min)
    have hv_min_le : ∀ θ : ℝ, v_min ≤ ‖deriv K.curve θ‖ := by
      intro θ
      obtain ⟨q, hq⟩ := hMod θ
      have heq : deriv K.curve θ = deriv K.curve (θ - (q : ℝ) * (2 * Real.pi)) := by
        have h1 := hK'_per q (θ - (q : ℝ) * (2 * Real.pi))
        rw [sub_add_cancel] at h1
        exact h1
      rw [heq]
      exact hMin _ hq
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hK'_cont.continuousOn
    let v_max : ℝ := max 1 M₁
    have hv_max_ge1 : 1 ≤ v_max := le_max_left 1 M₁
    have hv_max_le : ∀ θ : ℝ, ‖deriv K.curve θ‖ ≤ v_max := by
      intro θ
      obtain ⟨q, hq⟩ := hMod θ
      have heq : deriv K.curve θ = deriv K.curve (θ - (q : ℝ) * (2 * Real.pi)) := by
        have h1 := hK'_per q (θ - (q : ℝ) * (2 * Real.pi))
        rw [sub_add_cancel] at h1
        exact h1
      rw [heq]
      exact le_trans (hM₁ _ hq) (le_max_right 1 M₁)
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hK''_cont.continuousOn
    let C₂ : ℝ := max 1 M₂
    have hC₂_ge1 : 1 ≤ C₂ := le_max_left 1 M₂
    have hC₂_le : ∀ θ : ℝ, ‖deriv (deriv K.curve) θ‖ ≤ C₂ := by
      intro θ
      obtain ⟨q, hq⟩ := hMod θ
      have heq : deriv (deriv K.curve) θ =
          deriv (deriv K.curve) (θ - (q : ℝ) * (2 * Real.pi)) := by
        have h1 := hK''_per q (θ - (q : ℝ) * (2 * Real.pi))
        rw [sub_add_cancel] at h1
        exact h1
      rw [heq]
      exact le_trans (hM₂ _ hq) (le_max_right 1 M₂)
    have hK_lip : ∀ a b : ℝ, ‖K.curve a - K.curve b‖ ≤ v_max * |a - b| := by
      intro a b
      simpa [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hK_diff x)
          (fun x _ => hv_max_le x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
    have hK'_lip : ∀ a b : ℝ, ‖deriv K.curve a - deriv K.curve b‖ ≤ C₂ * |a - b| := by
      intro a b
      simpa [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hK'_diff x)
          (fun x _ => hC₂_le x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
    have hK_taylor : ∀ θ θ₀ : ℝ,
        ‖K.curve θ - K.curve θ₀ - (θ - θ₀) • deriv K.curve θ₀‖ ≤ C₂ * (θ - θ₀) ^ 2 := by
      intro θ θ₀
      let g : ℝ → R3 := fun ξ => K.curve ξ - (ξ - θ₀) • deriv K.curve θ₀
      have hg_hd : ∀ ξ : ℝ, HasDerivAt g (deriv K.curve ξ - deriv K.curve θ₀) ξ := by
        intro ξ
        have hlin : HasDerivAt (fun s => (s - θ₀) • deriv K.curve θ₀) ((1 : ℝ) • deriv K.curve θ₀) ξ :=
          ((hasDerivAt_id ξ).sub_const θ₀).smul_const (deriv K.curve θ₀)
        rw [one_smul] at hlin
        exact (hK_diff ξ).hasDerivAt.sub hlin
      have hg_bound : ∀ ξ ∈ Set.uIcc θ₀ θ, ‖deriv g ξ‖ ≤ C₂ * |θ - θ₀| := by
        intro ξ hξ
        rw [(hg_hd ξ).deriv]
        have hsub : |ξ - θ₀| ≤ |θ - θ₀| := by
          rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [abs_le]; constructor <;> linarith [le_abs_self (θ - θ₀), neg_abs_le (θ - θ₀)])
        exact le_trans (hK'_lip ξ θ₀) (mul_le_mul_of_nonneg_left hsub (by linarith))
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun ξ _ => (hg_hd ξ).differentiableAt) hg_bound (convex_uIcc θ₀ θ)
        Set.left_mem_uIcc Set.right_mem_uIcc
      have hg0 : g θ₀ = K.curve θ₀ := by simp [g]
      rw [hg0] at hmvt
      dsimp only [g] at hmvt
      rw [sub_right_comm, Real.norm_eq_abs] at hmvt
      nlinarith [sq_abs (θ - θ₀)]
    have hK_interp : ∀ a h τ : ℝ, 0 ≤ h → 0 ≤ τ → τ ≤ 1 →
        ‖(1 - τ) • K.curve a + τ • K.curve (a + h) - K.curve (a + τ * h)‖ ≤
          (1 / 4) * C₂ * h ^ 2 := by
      intro a h τ hh hτ0 hτ1
      let θ₀ : ℝ := a + τ * h
      let eA : R3 := K.curve a - K.curve θ₀ - (a - θ₀) • deriv K.curve θ₀
      let eB : R3 := K.curve (a + h) - K.curve θ₀ - (a + h - θ₀) • deriv K.curve θ₀
      have hid : (1 - τ) • K.curve a + τ • K.curve (a + h) - K.curve θ₀ =
          (1 - τ) • eA + τ • eB := by
        simp only [eA, eB, θ₀]
        module
      rw [hid]
      have h1 : ‖eA‖ ≤ C₂ * (-τ * h) ^ 2 := by
        simpa [eA, θ₀, show a - (a + τ * h) = -τ * h by ring] using hK_taylor a θ₀
      have h2 : ‖eB‖ ≤ C₂ * ((1 - τ) * h) ^ 2 := by
        simpa [eB, θ₀, show a + h - (a + τ * h) = (1 - τ) * h by ring] using hK_taylor (a + h) θ₀
      calc ‖(1 - τ) • eA + τ • eB‖
        _ ≤ ‖(1 - τ) • eA‖ + ‖τ • eB‖ := norm_add_le _ _
        _ = (1 - τ) * ‖eA‖ + τ * ‖eB‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hτ0]
        _ ≤ (1 - τ) * (C₂ * (-τ * h) ^ 2) + τ * (C₂ * ((1 - τ) * h) ^ 2) := by gcongr
        _ = τ * (1 - τ) * C₂ * h ^ 2 := by ring
        _ ≤ (1 / 4) * C₂ * h ^ 2 := by
          have hq : τ * (1 - τ) ≤ 1 / 4 := by nlinarith [sq_nonneg (τ - 1 / 2)]
          have hCh : 0 ≤ C₂ * h ^ 2 := by positivity
          nlinarith
    let δ_ch : ℝ := min 1 (v_min / (8 * C₂))
    have hδ_ch_pos : 0 < δ_ch := lt_min zero_lt_one (by positivity)
    have hδ_ch_le1 : δ_ch ≤ 1 := min_le_left _ _
    let S_far : Set (ℝ × ℝ) :=
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) ∩
        {p : ℝ × ℝ | δ_ch ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ 2 * Real.pi - δ_ch}
    have hS_comp : IsCompact S_far := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      exact (isClosed_le continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd))).inter
        (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const)
    have hS_ne : S_far.Nonempty := by
      refine ⟨(0, Real.pi), ⟨⟨le_rfl, h2pi.le⟩, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩⟩, ?_⟩
      simp only [Set.mem_setOf_eq, zero_sub, abs_neg, abs_of_pos Real.pi_pos]
      have hpi3 := Real.pi_gt_three
      exact ⟨by linarith, by linarith⟩
    obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hS_comp.exists_isMinOn hS_ne
      (continuous_norm.comp (K.smooth.continuous.comp continuous_fst |>.sub
        (K.smooth.continuous.comp continuous_snd))).continuousOn
    rw [isMinOn_iff] at hp_min_le
    let m_ch : ℝ := ‖K.curve p_min.1 - K.curve p_min.2‖
    have hm_ch_pos : 0 < m_ch := by
      rcases hp_min_mem with ⟨⟨⟨ha0, ha2pi⟩, ⟨hb0, hb2pi⟩⟩, hlo, hhi⟩
      rw [norm_sub_pos_iff]
      intro heq
      let a' : ℝ := if p_min.1 = 2 * Real.pi then 0 else p_min.1
      let b' : ℝ := if p_min.2 = 2 * Real.pi then 0 else p_min.2
      have ha'_mem : a' ∈ Set.Ico 0 (2 * Real.pi) := by
        dsimp only [a']
        split_ifs with h
        · exact ⟨le_rfl, h2pi⟩
        · exact ⟨ha0, lt_of_le_of_ne ha2pi h⟩
      have hb'_mem : b' ∈ Set.Ico 0 (2 * Real.pi) := by
        dsimp only [b']
        split_ifs with h
        · exact ⟨le_rfl, h2pi⟩
        · exact ⟨hb0, lt_of_le_of_ne hb2pi h⟩
      have ha'_val : K.curve a' = K.curve p_min.1 := by
        dsimp only [a']
        split_ifs with h
        · rw [h, ← zero_add (2 * Real.pi), K.periodic 0]
        · rfl
      have hb'_val : K.curve b' = K.curve p_min.2 := by
        dsimp only [b']
        split_ifs with h
        · rw [h, ← zero_add (2 * Real.pi), K.periodic 0]
        · rfl
      have hab'_eq : a' = b' := K.injOn ha'_mem hb'_mem (by rw [ha'_val, hb'_val, heq])
      dsimp only [a', b'] at hab'_eq
      split_ifs at hab'_eq with ha_end hb_end hb_end
      · rw [ha_end, hb_end, sub_self, abs_zero] at hlo; linarith
      · rw [ha_end, ← hab'_eq, sub_zero, abs_of_pos h2pi] at hhi; linarith
      · rw [hb_end, hab'_eq, zero_sub, abs_neg, abs_of_pos h2pi] at hhi; linarith
      · rw [hab'_eq, sub_self, abs_zero] at hlo; linarith
    have hChordLemma : ∀ (α β c : ℝ),
        α ∈ Set.Icc 0 (2 * Real.pi) → β ∈ Set.Icc 0 (2 * Real.pi) →
        0 < c → c ≤ |β - α| → |β - α| ≤ 2 * Real.pi - c →
        m_ch ≤ ‖K.curve β - K.curve α‖ ∨
          ((7 / 8) * ‖deriv K.curve α‖ * c ≤ ‖K.curve β - K.curve α‖ ∧
            ‖deriv K.curve β‖ ≤ (9 / 8) * ‖deriv K.curve α‖) := by
      intro α β c hα hβ hc hlo hhi
      by_cases hfar : δ_ch ≤ |β - α| ∧ |β - α| ≤ 2 * Real.pi - δ_ch
      · left
        have hmem : (β, α) ∈ S_far := ⟨⟨hβ, hα⟩, hfar.1, hfar.2⟩
        exact hp_min_le (β, α) hmem
      · right
        have hNear : ∃ β' : ℝ, K.curve β' = K.curve β ∧ deriv K.curve β' = deriv K.curve β ∧
            c ≤ |β' - α| ∧ |β' - α| ≤ δ_ch := by
          by_cases h1 : |β - α| < δ_ch
          · exact ⟨β, rfl, rfl, hlo, h1.le⟩
          · have h2 : 2 * Real.pi - δ_ch < |β - α| := by
              push_neg at hfar h1
              exact hfar h1
            rcases le_or_gt 0 (β - α) with hpos | hneg
            · rw [abs_of_nonneg hpos] at h2 hhi
              refine ⟨β - 2 * Real.pi, ?_, ?_, ?_, ?_⟩
              · have h1 := hK_per (-1) β
                push_cast at h1
                rwa [show β + -1 * (2 * Real.pi) = β - 2 * Real.pi by ring] at h1
              · have h1 := hK'_per (-1) β
                push_cast at h1
                rwa [show β + -1 * (2 * Real.pi) = β - 2 * Real.pi by ring] at h1
              · rw [abs_of_nonpos (by linarith)]; linarith
              · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_neg hneg] at h2 hhi
              refine ⟨β + 2 * Real.pi, K.periodic β, ?_, ?_, ?_⟩
              · have h1 := hK'_per 1 β; push_cast at h1; rw [one_mul] at h1; exact h1
              · rw [abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; linarith
        obtain ⟨β', hKβ', hK'β', hc_le, hle_δ⟩ := hNear
        have hLα : v_min ≤ ‖deriv K.curve α‖ := hv_min_le α
        have hC2δ : C₂ * |β' - α| ≤ (1 / 8) * ‖deriv K.curve α‖ := by
          have hδ_bound : δ_ch ≤ v_min / (8 * C₂) := min_le_right _ _
          have h1 : C₂ * δ_ch ≤ (1 / 8) * v_min := by
            have := (le_div_iff₀ (by positivity : 0 < 8 * C₂)).mp hδ_bound
            linarith
          nlinarith [hC₂_ge1]
        have htay := hK_taylor β' α
        have hrev := norm_sub_norm_le ((β' - α) • deriv K.curve α) (K.curve β' - K.curve α)
        rw [norm_sub_rev ((β' - α) • deriv K.curve α) (K.curve β' - K.curve α),
            norm_smul, Real.norm_eq_abs, hKβ'] at hrev
        rw [hKβ', ← sq_abs (β' - α)] at htay
        constructor
        · nlinarith [abs_nonneg (β' - α)]
        · have hdlip := hK'_lip β' α
          rw [hK'β'] at hdlip
          have hdn : ‖deriv K.curve β‖ - ‖deriv K.curve α‖ ≤ ‖deriv K.curve β - deriv K.curve α‖ :=
            norm_sub_norm_le _ _
          linarith
    refine ⟨v_min, v_max, C₂, m_ch, hv_min_pos, hv_max_ge1, hC₂_ge1, hm_ch_pos,
      hK_lip, hK_taylor, hK_interp, ?_⟩
    intro N hN6 hC2h h4vh
    let V := inscribedVertices K N
    have hN_pos : 0 < N := by omega
    have hlen : V.length = N := List.length_ofFn
    let h : ℝ := 2 * Real.pi / (N : ℝ)
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hh_pos : 0 < h := div_pos h2pi hN_real
    have hNh : (N : ℝ) * h = 2 * Real.pi := mul_div_cancel₀ _ hN_real.ne'
    have hpl_eq : ∀ (m : ℤ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
        plCurve V ((m : ℝ) + τ) =
          (1 - τ) • K.curve ((m : ℝ) * h) + τ • K.curve (((m : ℝ) + 1) * h) := by
      intro m τ h0 h1
      convert hPlEq N hN_pos m τ h0 h1 using 3 <;> (simp only [h]; ring)
    have hEdgeEst : ∀ m : ℤ,
        ‖K.curve ((m : ℝ) * h) - K.curve (((m : ℝ) - 1) * h) - h • deriv K.curve ((m : ℝ) * h)‖ ≤
          (1 / 8) * ‖deriv K.curve ((m : ℝ) * h)‖ * h ∧
        ‖K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h) - h • deriv K.curve ((m : ℝ) * h)‖ ≤
          (1 / 8) * ‖deriv K.curve ((m : ℝ) * h)‖ * h := by
      intro m
      have hLm : v_min ≤ ‖deriv K.curve ((m : ℝ) * h)‖ := hv_min_le _
      have hCh2 : C₂ * h ^ 2 ≤ (1 / 8) * ‖deriv K.curve ((m : ℝ) * h)‖ * h := by nlinarith
      constructor
      · have ht := hK_taylor (((m : ℝ) - 1) * h) ((m : ℝ) * h)
        have hid : ‖K.curve ((m : ℝ) * h) - K.curve (((m : ℝ) - 1) * h) -
            h • deriv K.curve ((m : ℝ) * h)‖ =
            ‖K.curve (((m : ℝ) - 1) * h) - K.curve ((m : ℝ) * h) -
              (((m : ℝ) - 1) * h - (m : ℝ) * h) • deriv K.curve ((m : ℝ) * h)‖ := by
          rw [← norm_neg]
          congr 1
          module
        rw [hid]
        refine le_trans ht ?_
        rw [show (((m : ℝ) - 1) * h - (m : ℝ) * h) ^ 2 = h ^ 2 by ring]
        exact hCh2
      · have ht := hK_taylor (((m : ℝ) + 1) * h) ((m : ℝ) * h)
        have hid : (((m : ℝ) + 1) * h - (m : ℝ) * h) = h := by ring
        rw [hid] at ht
        exact le_trans ht hCh2
    have hAdjNoCol : ∀ (m : ℤ) (α β : ℝ), 0 ≤ α → α < 1 → 0 ≤ β → β < 1 →
        (1 - α) • K.curve (((m : ℝ) - 1) * h) + α • K.curve ((m : ℝ) * h) =
          (1 - β) • K.curve ((m : ℝ) * h) + β • K.curve (((m : ℝ) + 1) * h) → False := by
      intro m α β hα0 hα1 hβ0 hβ1 heq
      obtain ⟨he_in, he_out⟩ := hEdgeEst m
      let v := deriv K.curve ((m : ℝ) * h)
      let e1 := K.curve ((m : ℝ) * h) - K.curve (((m : ℝ) - 1) * h) - h • v
      let e2 := K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h) - h • v
      have hvec : ((1 - α + β) * h) • v = -((1 - α) • e1 + β • e2) := by
        have hsub : (1 - β) • K.curve ((m : ℝ) * h) + β • K.curve (((m : ℝ) + 1) * h) -
            ((1 - α) • K.curve (((m : ℝ) - 1) * h) + α • K.curve ((m : ℝ) * h)) = 0 :=
          sub_eq_zero.mpr heq.symm
        calc ((1 - α + β) * h) • v
          _ = (1 - β) • K.curve ((m : ℝ) * h) + β • K.curve (((m : ℝ) + 1) * h) -
              ((1 - α) • K.curve (((m : ℝ) - 1) * h) + α • K.curve ((m : ℝ) * h)) -
              ((1 - α) • e1 + β • e2) := by
            simp only [e1, e2]; module
          _ = -((1 - α) • e1 + β • e2) := by rw [hsub, zero_sub]
      have hnorm_lhs : ‖((1 - α + β) * h) • v‖ = (1 - α + β) * h * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnorm_rhs : ‖-((1 - α) • e1 + β • e2)‖ ≤ (1 / 8) * ((1 - α + β) * h * ‖v‖) := by
        rw [norm_neg]
        calc ‖(1 - α) • e1 + β • e2‖
          _ ≤ ‖(1 - α) • e1‖ + ‖β • e2‖ := norm_add_le _ _
          _ = (1 - α) * ‖e1‖ + β * ‖e2‖ := by
            rw [norm_smul (1 - α), norm_smul β, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hβ0]
          _ ≤ (1 - α) * ((1 / 8) * ‖v‖ * h) + β * ((1 / 8) * ‖v‖ * h) := by gcongr
          _ = (1 / 8) * ((1 - α + β) * h * ‖v‖) := by ring
      rw [hvec] at hnorm_lhs
      have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hv_min_pos (hv_min_le _)
      have hprod_pos : 0 < (1 - α + β) * h * ‖v‖ := by positivity
      linarith
    constructor
    · refine ⟨by rw [hlen]; omega, ?_⟩
      intro s hs t ht hst
      rw [hlen] at hs ht
      let i : ℤ := Int.floor s
      let j : ℤ := Int.floor t
      let α : ℝ := s - (i : ℝ)
      let β : ℝ := t - (j : ℝ)
      have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le s)
      have hα1 : α < 1 := by linarith [Int.lt_floor_add_one s]
      have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le t)
      have hβ1 : β < 1 := by linarith [Int.lt_floor_add_one t]
      have hi0 : 0 ≤ i := Int.floor_nonneg.mpr hs.1
      have hiN : i < (N : ℤ) := by
        have : (i : ℝ) < (N : ℝ) := lt_of_le_of_lt (Int.floor_le s) hs.2
        exact_mod_cast this
      have hj0 : 0 ≤ j := Int.floor_nonneg.mpr ht.1
      have hjN : j < (N : ℤ) := by
        have : (j : ℝ) < (N : ℝ) := lt_of_le_of_lt (Int.floor_le t) ht.2
        exact_mod_cast this
      have hs_eq : plCurve V s = (1 - α) • K.curve ((i : ℝ) * h) + α • K.curve (((i : ℝ) + 1) * h) := by
        have : s = (i : ℝ) + α := by simp [α]
        nth_rw 1 [this]
        exact hpl_eq i α hα0 hα1.le
      have ht_eq : plCurve V t = (1 - β) • K.curve ((j : ℝ) * h) + β • K.curve (((j : ℝ) + 1) * h) := by
        have : t = (j : ℝ) + β := by simp [β]
        nth_rw 1 [this]
        exact hpl_eq j β hβ0 hβ1.le
      by_cases hij : i = j
      · rw [hs_eq, ht_eq, hij] at hst
        have hdiff0 : (β - α) • (K.curve (((j : ℝ) + 1) * h) - K.curve ((j : ℝ) * h)) = 0 := by
          have hsub : (1 - β) • K.curve ((j : ℝ) * h) + β • K.curve (((j : ℝ) + 1) * h) -
              ((1 - α) • K.curve ((j : ℝ) * h) + α • K.curve (((j : ℝ) + 1) * h)) = 0 :=
            sub_eq_zero.mpr hst.symm
          calc (β - α) • (K.curve (((j : ℝ) + 1) * h) - K.curve ((j : ℝ) * h))
            _ = (1 - β) • K.curve ((j : ℝ) * h) + β • K.curve (((j : ℝ) + 1) * h) -
                ((1 - α) • K.curve ((j : ℝ) * h) + α • K.curve (((j : ℝ) + 1) * h)) := by module
            _ = 0 := hsub
        obtain ⟨_, he_out⟩ := hEdgeEst j
        have hout_ne : K.curve (((j : ℝ) + 1) * h) - K.curve ((j : ℝ) * h) ≠ 0 := by
          intro h0
          rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hh_pos.le] at he_out
          have : 0 < ‖deriv K.curve ((j : ℝ) * h)‖ := lt_of_lt_of_le hv_min_pos (hv_min_le _)
          nlinarith
        rcases smul_eq_zero.mp hdiff0 with hβα | hfalse
        · simp only [α, β, hij] at hβα; linarith
        · exact False.elim (hout_ne hfalse)
      · by_cases hadj1 : j = i + 1 ∨ (i = (N : ℤ) - 1 ∧ j = 0)
        · exfalso
          let m : ℤ := i + 1
          have hKj : K.curve ((j : ℝ) * h) = K.curve ((m : ℝ) * h) ∧
              K.curve (((j : ℝ) + 1) * h) = K.curve (((m : ℝ) + 1) * h) := by
            rcases hadj1 with hj_eq | ⟨hi_end, hj0_eq⟩
            · rw [hj_eq]; exact ⟨rfl, rfl⟩
            · have hmN : (m : ℝ) = (N : ℝ) := by
                have : m = (N : ℤ) := by omega
                exact_mod_cast this
              rw [hj0_eq, hmN]
              push_cast
              constructor
              · rw [zero_mul, hNh, ← zero_add (2 * Real.pi), K.periodic 0]
              · rw [zero_add, one_mul, show ((N : ℝ) + 1) * h = h + (N : ℝ) * h by ring, hNh,
                  K.periodic h]
          rw [hs_eq, ht_eq, hKj.1, hKj.2] at hst
          have him : (i : ℝ) = (m : ℝ) - 1 := by simp [m]
          rw [him, show ((m : ℝ) - 1 + 1) * h = (m : ℝ) * h by ring] at hst
          exact hAdjNoCol m α β hα0 hα1 hβ0 hβ1 hst
        · by_cases hadj2 : i = j + 1 ∨ (j = (N : ℤ) - 1 ∧ i = 0)
          · exfalso
            let m : ℤ := j + 1
            have hKi : K.curve ((i : ℝ) * h) = K.curve ((m : ℝ) * h) ∧
                K.curve (((i : ℝ) + 1) * h) = K.curve (((m : ℝ) + 1) * h) := by
              rcases hadj2 with hi_eq | ⟨hj_end, hi0_eq⟩
              · rw [hi_eq]; exact ⟨rfl, rfl⟩
              · have hmN : (m : ℝ) = (N : ℝ) := by
                  have : m = (N : ℤ) := by omega
                  exact_mod_cast this
                rw [hi0_eq, hmN]
                push_cast
                constructor
                · rw [zero_mul, hNh, ← zero_add (2 * Real.pi), K.periodic 0]
                · rw [zero_add, one_mul, show ((N : ℝ) + 1) * h = h + (N : ℝ) * h by ring, hNh,
                    K.periodic h]
            rw [hs_eq, ht_eq, hKi.1, hKi.2] at hst
            have hjm : (j : ℝ) = (m : ℝ) - 1 := by simp [m]
            rw [hjm, show ((m : ℝ) - 1 + 1) * h = (m : ℝ) * h by ring] at hst
            exact hAdjNoCol m β α hβ0 hβ1 hα0 hα1 hst.symm
          · exfalso
            have hdiff_bounds : 1 ≤ |t - s| ∧ |t - s| ≤ (N : ℝ) - 1 := by
              have hij_sep : (i + 2 ≤ j ∧ j + 2 ≤ i + (N : ℤ)) ∨
                  (j + 2 ≤ i ∧ i + 2 ≤ j + (N : ℤ)) := by omega
              have hts : t - s = ((j : ℝ) - (i : ℝ)) + (β - α) := by simp [α, β]; ring
              rcases hij_sep with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h1' : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h1
                have h2' : (j : ℝ) + 2 ≤ (i : ℝ) + (N : ℝ) := by exact_mod_cast h2
                rw [abs_of_pos (by linarith)]
                exact ⟨by linarith, by linarith⟩
              · have h1' : (j : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast h1
                have h2' : (i : ℝ) + 2 ≤ (j : ℝ) + (N : ℝ) := by exact_mod_cast h2
                rw [abs_of_neg (by linarith)]
                exact ⟨by linarith, by linarith⟩
            have hsh_mem : s * h ∈ Set.Icc 0 (2 * Real.pi) :=
              ⟨mul_nonneg hs.1 hh_pos.le, by nlinarith [hs.2]⟩
            have hth_mem : t * h ∈ Set.Icc 0 (2 * Real.pi) :=
              ⟨mul_nonneg ht.1 hh_pos.le, by nlinarith [ht.2]⟩
            have hsep1 : h ≤ |t * h - s * h| := by
              rw [show t * h - s * h = (t - s) * h by ring, abs_mul, abs_of_pos hh_pos]
              nlinarith [hdiff_bounds.1]
            have hsep2 : |t * h - s * h| ≤ 2 * Real.pi - h := by
              rw [show t * h - s * h = (t - s) * h by ring, abs_mul, abs_of_pos hh_pos]
              nlinarith [hdiff_bounds.2]
            have hK_lb : (7 / 8) * v_min * h ≤ ‖K.curve (t * h) - K.curve (s * h)‖ := by
              rcases hChordLemma (s * h) (t * h) h hsh_mem hth_mem hh_pos hsep1 hsep2 with hm | ⟨hl, _⟩
              · have : v_min ≤ v_max := le_trans (hv_min_le 0) (hv_max_le 0)
                nlinarith
              · nlinarith [hv_min_le (s * h)]
            have herr_s : ‖plCurve V s - K.curve (s * h)‖ ≤ (1 / 4) * C₂ * h ^ 2 := by
              rw [hs_eq, show ((i : ℝ) + 1) * h = (i : ℝ) * h + h by ring,
                  show s * h = (i : ℝ) * h + α * h by simp [α]; ring]
              exact hK_interp ((i : ℝ) * h) h α hh_pos.le hα0 hα1.le
            have herr_t : ‖plCurve V t - K.curve (t * h)‖ ≤ (1 / 4) * C₂ * h ^ 2 := by
              rw [ht_eq, show ((j : ℝ) + 1) * h = (j : ℝ) * h + h by ring,
                  show t * h = (j : ℝ) * h + β * h by simp [β]; ring]
              exact hK_interp ((j : ℝ) * h) h β hh_pos.le hβ0 hβ1.le
            have hK_ub : ‖K.curve (t * h) - K.curve (s * h)‖ ≤ (1 / 2) * C₂ * h ^ 2 := by
              have hid : K.curve (t * h) - K.curve (s * h) =
                  (plCurve V s - K.curve (s * h)) - (plCurve V t - K.curve (t * h)) := by
                rw [hst]; abel
              rw [hid]
              linarith [norm_sub_le (plCurve V s - K.curve (s * h)) (plCurve V t - K.curve (t * h))]
            nlinarith
    · have hTriBall : ∀ (k : Fin V.length) (x : R3),
          x ∈ cornerTri V (1 / 4) k →
          ‖x - K.curve ((k.val : ℝ) * h)‖ ≤ (9 / 32) * ‖deriv K.curve ((k.val : ℝ) * h)‖ * h := by
        intro k x hx
        let center := K.curve ((k.val : ℝ) * h)
        let rad := (9 / 32) * ‖deriv K.curve ((k.val : ℝ) * h)‖ * h
        suffices hmem : x ∈ Metric.closedBall center rad by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
        refine convexHull_min ?_ (convex_closedBall center rad) hx
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rw [Metric.mem_closedBall, dist_eq_norm]
        obtain ⟨he_in, he_out⟩ := hEdgeEst (k.val : ℤ)
        have hLk_pos : 0 ≤ ‖deriv K.curve ((k.val : ℝ) * h)‖ := norm_nonneg _
        rcases hy with rfl | rfl | rfl
        · have h1 : ((k.val : ℝ) - 1 / 4) = (((k.val : ℤ) - 1 : ℤ) : ℝ) + (3 / 4 : ℝ) := by
            push_cast; ring
          rw [h1, hpl_eq ((k.val : ℤ) - 1) (3 / 4) (by norm_num) (by norm_num)]
          push_cast
          rw [show ((k.val : ℝ) - 1 + 1) * h = (k.val : ℝ) * h by ring]
          have hid : (1 - (3 / 4 : ℝ)) • K.curve (((k.val : ℝ) - 1) * h) +
              (3 / 4 : ℝ) • K.curve ((k.val : ℝ) * h) - center =
              (-1 / 4 : ℝ) • (K.curve ((k.val : ℝ) * h) - K.curve (((k.val : ℝ) - 1) * h)) := by
            simp only [center]; module
          rw [hid, norm_smul, Real.norm_eq_abs, show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num]
          have hdin : ‖K.curve ((k.val : ℝ) * h) - K.curve (((k.val : ℝ) - 1) * h)‖ ≤
              (9 / 8) * ‖deriv K.curve ((k.val : ℝ) * h)‖ * h := by
            have hn := norm_sub_norm_le (K.curve ((k.val : ℝ) * h) - K.curve (((k.val : ℝ) - 1) * h))
              (h • deriv K.curve ((k.val : ℝ) * h))
            rw [norm_smul, Real.norm_of_nonneg hh_pos.le] at hn
            push_cast at he_in
            nlinarith
          dsimp only [rad]; linarith
        · have hget : V[k.val]'k.isLt = center := by
            simp [V, inscribedVertices, center, h]
            ring_nf
          rw [hget, sub_self, norm_zero]
          dsimp only [rad]; positivity
        · have h1 : ((k.val : ℝ) + 1 / 4) = ((k.val : ℤ) : ℝ) + (1 / 4 : ℝ) := by push_cast; rfl
          rw [h1, hpl_eq (k.val : ℤ) (1 / 4) (by norm_num) (by norm_num)]
          push_cast
          have hid : (1 - (1 / 4 : ℝ)) • K.curve ((k.val : ℝ) * h) +
              (1 / 4 : ℝ) • K.curve (((k.val : ℝ) + 1) * h) - center =
              (1 / 4 : ℝ) • (K.curve (((k.val : ℝ) + 1) * h) - K.curve ((k.val : ℝ) * h)) := by
            simp only [center]; module
          rw [hid, norm_smul, Real.norm_of_nonneg (by norm_num)]
          have hdout : ‖K.curve (((k.val : ℝ) + 1) * h) - K.curve ((k.val : ℝ) * h)‖ ≤
              (9 / 8) * ‖deriv K.curve ((k.val : ℝ) * h)‖ * h := by
            have hn := norm_sub_norm_le (K.curve (((k.val : ℝ) + 1) * h) - K.curve ((k.val : ℝ) * h))
              (h • deriv K.curve ((k.val : ℝ) * h))
            rw [norm_smul, Real.norm_of_nonneg hh_pos.le] at hn
            push_cast at he_out
            nlinarith
          dsimp only [rad]; linarith
      refine ⟨by rw [hlen]; omega, by norm_num, le_rfl, ?_, ?_⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        have hiN : i.val < N := by simpa [inscribedVertices] using i.isLt
        have hjN : j.val < N := by simpa [inscribedVertices] using j.isLt
        have hij_val : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
        have hbi := hTriBall i x hxi
        have hbj := hTriBall j x hxj
        have hub : ‖K.curve ((j.val : ℝ) * h) - K.curve ((i.val : ℝ) * h)‖ ≤
            (9 / 32) * (‖deriv K.curve ((i.val : ℝ) * h)‖ + ‖deriv K.curve ((j.val : ℝ) * h)‖) * h := by
          calc ‖K.curve ((j.val : ℝ) * h) - K.curve ((i.val : ℝ) * h)‖
            _ = ‖(x - K.curve ((i.val : ℝ) * h)) - (x - K.curve ((j.val : ℝ) * h))‖ := by
              congr 1; abel
            _ ≤ ‖x - K.curve ((i.val : ℝ) * h)‖ + ‖x - K.curve ((j.val : ℝ) * h)‖ :=
              norm_sub_le _ _
            _ ≤ (9 / 32) * (‖deriv K.curve ((i.val : ℝ) * h)‖ +
                ‖deriv K.curve ((j.val : ℝ) * h)‖) * h := by linarith
        have hi_mem : (i.val : ℝ) * h ∈ Set.Icc 0 (2 * Real.pi) := by
          refine ⟨by positivity, ?_⟩
          have : (i.val : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hiN.le) hh_pos.le
          linarith [hNh]
        have hj_mem : (j.val : ℝ) * h ∈ Set.Icc 0 (2 * Real.pi) := by
          refine ⟨by positivity, ?_⟩
          have : (j.val : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hjN.le) hh_pos.le
          linarith [hNh]
        have hij_bounds : 1 ≤ |(j.val : ℝ) - (i.val : ℝ)| ∧
            |(j.val : ℝ) - (i.val : ℝ)| ≤ (N : ℝ) - 1 := by
          rcases lt_or_gt_of_ne hij_val with hlt | hgt
          · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ j.val)
            have h2 : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ N)
            have h0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
            rw [abs_of_pos (by linarith)]
            exact ⟨by linarith, by linarith⟩
          · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ i.val)
            have h2 : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ N)
            have h0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
            rw [abs_of_neg (by linarith)]
            exact ⟨by linarith, by linarith⟩
        have hsep1 : h ≤ |(j.val : ℝ) * h - (i.val : ℝ) * h| := by
          rw [show (j.val : ℝ) * h - (i.val : ℝ) * h = ((j.val : ℝ) - (i.val : ℝ)) * h by ring,
              abs_mul, abs_of_pos hh_pos]
          nlinarith [hij_bounds.1]
        have hsep2 : |(j.val : ℝ) * h - (i.val : ℝ) * h| ≤ 2 * Real.pi - h := by
          rw [show (j.val : ℝ) * h - (i.val : ℝ) * h = ((j.val : ℝ) - (i.val : ℝ)) * h by ring,
              abs_mul, abs_of_pos hh_pos]
          nlinarith [hij_bounds.2]
        rcases hChordLemma ((i.val : ℝ) * h) ((j.val : ℝ) * h) h hi_mem hj_mem hh_pos hsep1 hsep2 with
          hm | ⟨hl, hLj⟩
        · have hLi_ub := hv_max_le ((i.val : ℝ) * h)
          have hLj_ub := hv_max_le ((j.val : ℝ) * h)
          nlinarith
        · have hLi_pos : 0 < ‖deriv K.curve ((i.val : ℝ) * h)‖ :=
            lt_of_lt_of_le hv_min_pos (hv_min_le _)
          nlinarith
      · intro k j hjk hj1k
        rw [Set.disjoint_left]
        intro x hxk hxj
        have hj1k' : (j.val + 1) % N ≠ k.val := by simpa [inscribedVertices] using hj1k
        have hkN : k.val < N := by simpa [inscribedVertices] using k.isLt
        have hjN : j.val < N := by simpa [inscribedVertices] using j.isLt
        have hbk := hTriBall k x hxk
        unfold truncSeg at hxj
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxj
        let τ : ℝ := (1 / 4) * a + (3 / 4) * b
        have hτ_lo : 1 / 4 ≤ τ := by dsimp only [τ]; linarith
        have hτ_hi : τ ≤ 3 / 4 := by dsimp only [τ]; linarith
        have hp1 : plCurve V ((j.val : ℝ) + 1 / 4) =
            (3 / 4 : ℝ) • K.curve ((j.val : ℝ) * h) +
            (1 / 4 : ℝ) • K.curve (((j.val : ℝ) + 1) * h) := by
          have := hpl_eq (j.val : ℤ) (1 / 4) (by norm_num) (by norm_num)
          push_cast at this
          norm_num at this
          exact this
        have hp2 : plCurve V ((j.val : ℝ) + 1 - 1 / 4) =
            (1 / 4 : ℝ) • K.curve ((j.val : ℝ) * h) +
            (3 / 4 : ℝ) • K.curve (((j.val : ℝ) + 1) * h) := by
          have harg : (j.val : ℝ) + 1 - 1 / 4 = ((j.val : ℤ) : ℝ) + (3 / 4 : ℝ) := by
            push_cast; ring
          rw [harg, hpl_eq (j.val : ℤ) (3 / 4) (by norm_num) (by norm_num)]
          push_cast; norm_num
        have hx_eq : a • plCurve V ((j.val : ℝ) + 1 / 4) +
            b • plCurve V ((j.val : ℝ) + 1 - 1 / 4) =
            (1 - τ) • K.curve ((j.val : ℝ) * h) + τ • K.curve (((j.val : ℝ) + 1) * h) := by
          rw [hp1, hp2]
          have hb_eq : b = 1 - a := by linarith
          simp only [τ, hb_eq]
          module
        let θx : ℝ := ((j.val : ℝ) + τ) * h
        have hx_err : ‖(a • plCurve V ((j.val : ℝ) + 1 / 4) +
            b • plCurve V ((j.val : ℝ) + 1 - 1 / 4)) - K.curve θx‖ ≤ (1 / 4) * C₂ * h ^ 2 := by
          rw [hx_eq, show ((j.val : ℝ) + 1) * h = (j.val : ℝ) * h + h by ring,
              show θx = (j.val : ℝ) * h + τ * h by simp [θx]; ring]
          exact hK_interp ((j.val : ℝ) * h) h τ hh_pos.le (by linarith) (by linarith)
        have hsep_idx : 1 ≤ |((j.val : ℝ) + τ) - (k.val : ℝ)| ∧
            |((j.val : ℝ) + τ) - (k.val : ℝ)| ≤ (N : ℝ) - 1 := by
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hj1_lt : j.val + 1 < N := by omega
            have hj1_ne : j.val + 1 ≠ k.val := by
              rwa [Nat.mod_eq_of_lt hj1_lt] at hj1k'
            have h2 : (j.val : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast (by omega : j.val + 2 ≤ k.val)
            have h3 : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ N)
            have h0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
            rw [abs_of_neg (by linarith)]
            exact ⟨by linarith, by linarith⟩
          · have hnot_wrap : ¬ (j.val = N - 1 ∧ k.val = 0) := by
              rintro ⟨hj_end, hk0⟩
              apply hj1k'
              rw [hk0, show j.val + 1 = N by omega, Nat.mod_self]
            have h1 : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ j.val)
            have h2 : (j.val : ℝ) + 2 ≤ (k.val : ℝ) + (N : ℝ) := by
              exact_mod_cast (by omega : j.val + 2 ≤ k.val + N)
            rw [abs_of_pos (by linarith)]
            exact ⟨by linarith, by linarith⟩
        have hk_mem : (k.val : ℝ) * h ∈ Set.Icc 0 (2 * Real.pi) := by
          refine ⟨by positivity, ?_⟩
          have : (k.val : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkN.le) hh_pos.le
          linarith [hNh]
        have hθx_mem : θx ∈ Set.Icc 0 (2 * Real.pi) := by
          dsimp only [θx]
          have hj_ub : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ N)
          have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
          have hsum_ub : ((j.val : ℝ) + τ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
          exact ⟨mul_nonneg (by linarith) hh_pos.le, by linarith [hNh]⟩
        have hsep1 : h ≤ |θx - (k.val : ℝ) * h| := by
          dsimp only [θx]
          rw [show ((j.val : ℝ) + τ) * h - (k.val : ℝ) * h =
              (((j.val : ℝ) + τ) - (k.val : ℝ)) * h by ring, abs_mul, abs_of_pos hh_pos]
          nlinarith [hsep_idx.1]
        have hsep2 : |θx - (k.val : ℝ) * h| ≤ 2 * Real.pi - h := by
          dsimp only [θx]
          rw [show ((j.val : ℝ) + τ) * h - (k.val : ℝ) * h =
              (((j.val : ℝ) + τ) - (k.val : ℝ)) * h by ring, abs_mul, abs_of_pos hh_pos]
          nlinarith [hsep_idx.2]
        have hLk := hv_min_le ((k.val : ℝ) * h)
        have hLk_pos : 0 < ‖deriv K.curve ((k.val : ℝ) * h)‖ := lt_of_lt_of_le hv_min_pos hLk
        have hK_lb : (7 / 8) * ‖deriv K.curve ((k.val : ℝ) * h)‖ * h ≤
            ‖K.curve θx - K.curve ((k.val : ℝ) * h)‖ := by
          rcases hChordLemma ((k.val : ℝ) * h) θx h hk_mem hθx_mem hh_pos hsep1 hsep2 with
            hm | ⟨hl, _⟩
          · have := hv_max_le ((k.val : ℝ) * h); nlinarith
          · exact hl
        have hK_ub : ‖K.curve θx - K.curve ((k.val : ℝ) * h)‖ ≤
            (9 / 32) * ‖deriv K.curve ((k.val : ℝ) * h)‖ * h + (1 / 4) * C₂ * h ^ 2 := by
          let pt := a • plCurve V ((j.val : ℝ) + 1 / 4) + b • plCurve V ((j.val : ℝ) + 1 - 1 / 4)
          calc ‖K.curve θx - K.curve ((k.val : ℝ) * h)‖
            _ = ‖(pt - K.curve ((k.val : ℝ) * h)) - (pt - K.curve θx)‖ := by congr 1; abel
            _ ≤ ‖pt - K.curve ((k.val : ℝ) * h)‖ + ‖pt - K.curve θx‖ := norm_sub_le _ _
            _ ≤ (9 / 32) * ‖deriv K.curve ((k.val : ℝ) * h)‖ * h + (1 / 4) * C₂ * h ^ 2 :=
              add_le_add hbk hx_err
        nlinarith
  obtain ⟨v_min, v_max, C₂, m_ch, hv_min_pos, hv_max1, hC₂1, hm_ch_pos,
    hK_lip, hK_taylor, hK_interp, hPolyValid⟩ := hPart0A
  let δ_pull : ℝ := min (1 / 8) δ_sec
  have hδ_pull : 0 < δ_pull := lt_min (by norm_num) hδ_pos
  have hPartB : ∃ h_pull : ℝ, 0 < h_pull ∧ ∀ N : ℕ, 6 ≤ N →
      (2 * Real.pi / (N : ℝ)) ≤ h_pull →
      let V := inscribedVertices K N
      let c_PL : ℝ → R3 := fun t => plCurve V ((N : ℝ) * t / (2 * Real.pi))
      (Continuous (fun t => Φ.symm (c_PL t)) ∧
        (∀ t : ℝ, c_PL t ∈ Φ.target) ∧
        (∀ t : ℝ, Φ.symm (c_PL (t + 2 * Real.pi)) = Φ.symm (c_PL t)) ∧
        (∀ t : ℝ, ‖Φ.symm (c_PL t) - inscribedCoreCirclePt t‖ ≤ δ_pull) ∧
        (∀ (m : ℤ) (t : ℝ),
          t ∈ Set.Ioo (2 * Real.pi * (m : ℝ) / (N : ℝ)) (2 * Real.pi * ((m : ℝ) + 1) / (N : ℝ)) →
          DifferentiableAt ℝ (fun s => Φ.symm (c_PL s)) t ∧
            ‖deriv (fun s => Φ.symm (c_PL s)) t - inscribedCoreTangentVec t‖ ≤ 1 / 4) ∧
        plCurve V '' Set.Ico (0 : ℝ) (V.length : ℝ) = Set.range c_PL) ∧
      (∀ γ : ℝ → R3,
        ContDiff ℝ (⊤ : ℕ∞) γ →
        (∀ t : ℝ, γ (t + 2 * Real.pi) = γ t) →
        (∀ k : ℤ, ∀ t : ℝ,
          |(V.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
          ‖γ t - plCurve V (k : ℝ)‖ ≤
            (1 / 2) * max ‖plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)‖
                          ‖plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)‖) →
        (∀ k : ℤ, ∀ t : ℝ,
          |(V.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
          ∃ θ ∈ Set.Icc (0 : ℝ) 1,
            deriv γ t =
              ((V.length : ℝ) / (2 * Real.pi)) •
                ((1 - θ) • (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)) +
                 θ • (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)))) →
        ContDiff ℝ (⊤ : ℕ∞) (fun t => Φ.symm (γ t)) ∧
          (∀ t : ℝ, γ t ∈ Φ.target) ∧
          (∀ t : ℝ, Φ.symm (γ (t + 2 * Real.pi)) = Φ.symm (γ t)) ∧
          (∀ t : ℝ, ‖Φ.symm (γ t) - inscribedCoreCirclePt t‖ ≤ δ_pull) ∧
          (∀ t : ℝ, ‖deriv (fun s => Φ.symm (γ s)) t - inscribedCoreTangentVec t‖ ≤ 1 / 4)) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hK_diff : Differentiable ℝ K.curve := K.smooth.differentiable (by decide)
    let e0 : R3 := BraidClosure.mkR3 1 0 0
    let e1 : R3 := BraidClosure.mkR3 0 1 0
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [hr3_norm_sq]; simp [e0, BraidClosure.mkR3]
      nlinarith [norm_nonneg e0]
    have he1_norm : ‖e1‖ = 1 := by
      have hsq : ‖e1‖ ^ 2 = 1 := by rw [hr3_norm_sq]; simp [e1, BraidClosure.mkR3]
      nlinarith [norm_nonneg e1]
    have hCore_lin : ∀ θ : ℝ, inscribedCoreCirclePt θ = Real.cos θ • e0 + Real.sin θ • e1 := by
      intro θ; ext j; fin_cases j <;> simp [inscribedCoreCirclePt, e0, e1, BraidClosure.mkR3]
    have hTan_lin : ∀ θ : ℝ, inscribedCoreTangentVec θ = (-Real.sin θ) • e0 + Real.cos θ • e1 := by
      intro θ; ext j; fin_cases j <;> simp [inscribedCoreTangentVec, e0, e1, BraidClosure.mkR3]
    have hCore_hd : ∀ θ : ℝ, HasDerivAt inscribedCoreCirclePt (inscribedCoreTangentVec θ) θ := by
      intro θ
      rw [show inscribedCoreCirclePt = fun s => Real.cos s • e0 + Real.sin s • e1 from funext hCore_lin,
          hTan_lin θ]
      exact ((Real.hasDerivAt_cos θ).smul_const e0).add ((Real.hasDerivAt_sin θ).smul_const e1)
    have hTan_lip : ∀ a b : ℝ, ‖inscribedCoreTangentVec a - inscribedCoreTangentVec b‖ ≤ 2 * |a - b| := by
      intro a b
      have hid : inscribedCoreTangentVec a - inscribedCoreTangentVec b =
          (Real.sin b - Real.sin a) • e0 + (Real.cos a - Real.cos b) • e1 := by
        rw [hTan_lin a, hTan_lin b]; module
      rw [hid]
      calc ‖(Real.sin b - Real.sin a) • e0 + (Real.cos a - Real.cos b) • e1‖
        _ ≤ ‖(Real.sin b - Real.sin a) • e0‖ + ‖(Real.cos a - Real.cos b) • e1‖ := norm_add_le _ _
        _ = |Real.sin b - Real.sin a| + |Real.cos a - Real.cos b| := by
          rw [norm_smul, norm_smul, he0_norm, he1_norm, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |b - a| + |a - b| :=
          add_le_add (Real.abs_sin_sub_sin_le b a) (Real.abs_cos_sub_cos_le a b)
        _ = 2 * |a - b| := by rw [abs_sub_comm b a]; ring
    have hCore_mem : ∀ θ : ℝ, inscribedCoreCirclePt θ ∈ Φ.source := by
      intro θ
      rw [hΦ_src]
      unfold solidTorus torusRho
      have hc0 : (inscribedCoreCirclePt θ) 0 = Real.cos θ := rfl
      have hc1 : (inscribedCoreCirclePt θ) 1 = Real.sin θ := by
        simp [inscribedCoreCirclePt, BraidClosure.mkR3]
      have hc2 : (inscribedCoreCirclePt θ) 2 = 0 := by
        simp [inscribedCoreCirclePt, BraidClosure.mkR3]
      simp only [Set.mem_setOf_eq, hc0, hc1, hc2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      exact ⟨by norm_num, by nlinarith⟩
    have hK_target : ∀ θ : ℝ, K.curve θ ∈ Φ.target := by
      intro θ
      rw [← hΦ_core θ]
      exact Φ.map_source (hCore_mem θ)
    have hF_core : ∀ θ : ℝ, Φ.symm (K.curve θ) = inscribedCoreCirclePt θ := by
      intro θ
      have h1 := Φ.left_inv (hCore_mem θ)
      unfold inscribedCoreCirclePt at h1
      rwa [hΦ_core θ] at h1
    have hF_diffOn : DifferentiableOn ℝ Φ.symm Φ.target :=
      hΦ_symm_diff.differentiableOn (by decide)
    have hF_diffAt : ∀ p ∈ Φ.target, DifferentiableAt ℝ Φ.symm p :=
      fun p hp => (hF_diffOn p hp).differentiableAt (Φ.open_target.mem_nhds hp)
    have hF_chain : ∀ θ : ℝ,
        (fderiv ℝ Φ.symm (K.curve θ)) (deriv K.curve θ) = inscribedCoreTangentVec θ := by
      intro θ
      have hd1 := (hF_diffAt (K.curve θ) (hK_target θ)).hasFDerivAt.comp_hasDerivAt θ
        (hK_diff θ).hasDerivAt
      have hd2 : HasDerivAt (fun s => Φ.symm (K.curve s)) (inscribedCoreTangentVec θ) θ := by
        rw [show (fun s => Φ.symm (K.curve s)) = inscribedCoreCirclePt from funext hF_core]
        exact hCore_hd θ
      exact hd1.unique hd2
    let SK : Set R3 := K.curve '' Set.Icc 0 (2 * Real.pi)
    have hSK_comp : IsCompact SK := isCompact_Icc.image K.smooth.continuous
    have hSK_sub : SK ⊆ Φ.target := by
      rintro _ ⟨θ, _, rfl⟩
      exact hK_target θ
    obtain ⟨δ₁, hδ₁_pos, hW₁_sub⟩ :=
      hSK_comp.exists_cthickening_subset_open Φ.open_target hSK_sub
    let W₁ : Set R3 := Metric.cthickening δ₁ SK
    have hW₁_comp : IsCompact W₁ := hSK_comp.cthickening
    have hK_mem_SK : ∀ θ : ℝ, K.curve θ ∈ SK := by
      intro θ
      let q : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ₀ : ℝ := θ - (q : ℝ) * (2 * Real.pi)
      have hθ₀ : θ₀ ∈ Set.Icc 0 (2 * Real.pi) := by
        refine ⟨?_, ?_⟩
        · have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
          dsimp only [θ₀]; linarith
        · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          dsimp only [θ₀]; linarith
      refine ⟨θ₀, hθ₀, ?_⟩
      have h1 := hK_per q θ₀
      dsimp only [θ₀] at h1
      rw [sub_add_cancel] at h1
      exact h1.symm
    have hBall_sub : ∀ θ : ℝ, Metric.closedBall (K.curve θ) δ₁ ⊆ W₁ :=
      fun θ => Metric.closedBall_subset_cthickening (hK_mem_SK θ) δ₁
    have hFd_contOn : ContinuousOn (fderiv ℝ Φ.symm) W₁ :=
      (hΦ_symm_diff.continuousOn_fderiv_of_isOpen Φ.open_target (by decide)).mono hW₁_sub
    obtain ⟨M₀, hM₀⟩ := hW₁_comp.exists_bound_of_continuousOn hFd_contOn
    let M_F : ℝ := max 1 M₀
    have hMF_ge1 : 1 ≤ M_F := le_max_left 1 M₀
    have hMF_le : ∀ p ∈ W₁, ‖fderiv ℝ Φ.symm p‖ ≤ M_F :=
      fun p hp => le_trans (hM₀ p hp) (le_max_right 1 M₀)
    have hF_ball_lip : ∀ (θ : ℝ) (p : R3), ‖p - K.curve θ‖ ≤ δ₁ →
        p ∈ W₁ ∧ ‖Φ.symm p - inscribedCoreCirclePt θ‖ ≤ M_F * ‖p - K.curve θ‖ := by
      intro θ p hp
      have hp_ball : p ∈ Metric.closedBall (K.curve θ) δ₁ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp
      have hkc_ball : K.curve θ ∈ Metric.closedBall (K.curve θ) δ₁ :=
        Metric.mem_closedBall_self hδ₁_pos.le
      have hp_W1 : p ∈ W₁ := hBall_sub θ hp_ball
      refine ⟨hp_W1, ?_⟩
      rw [← hF_core θ]
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => hF_diffAt x (hW₁_sub (hBall_sub θ hx)))
        (fun x hx => hMF_le x (hBall_sub θ hx))
        (convex_closedBall _ _) hkc_ball hp_ball
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      (Metric.uniformContinuousOn_iff_le.mp
        (hW₁_comp.uniformContinuousOn_of_continuous hFd_contOn))
        (1 / (16 * v_max)) (by positivity)
    let ρ_star : ℝ := min δ₁ (min δ₂ (δ_pull / M_F))
    have hρ_pos : 0 < ρ_star := lt_min hδ₁_pos (lt_min hδ₂_pos (by positivity))
    have hρ_le_δ₁ : ρ_star ≤ δ₁ := min_le_left _ _
    have hρ_le_δ₂ : ρ_star ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hMF_ρ : M_F * ρ_star ≤ δ_pull := by
      have h1 : ρ_star ≤ δ_pull / M_F := le_trans (min_le_right _ _) (min_le_right _ _)
      have := (le_div_iff₀ (by positivity : 0 < M_F)).mp h1
      linarith
    let h_pull : ℝ :=
      min (ρ_star / (2 * v_max))
        (min (1 / (16 * M_F * C₂)) (min (v_max / (8 * C₂)) (1 / 16)))
    have hh_pull_pos : 0 < h_pull :=
      lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
    refine ⟨h_pull, hh_pull_pos, ?_⟩
    intro N hN6 hh_le
    have hN_pos : 0 < N := by omega
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let h : ℝ := 2 * Real.pi / (N : ℝ)
    have hh_pos : 0 < h := div_pos h2pi hN_real
    have h2vh_le : 2 * v_max * h ≤ ρ_star := by
      have h1 : h ≤ ρ_star / (2 * v_max) := le_trans hh_le (min_le_left _ _)
      have := (le_div_iff₀ (by positivity : 0 < 2 * v_max)).mp h1
      linarith
    have hMFC2h_le : M_F * (C₂ * h) ≤ 1 / 16 := by
      have h1 : h ≤ 1 / (16 * M_F * C₂) :=
        le_trans hh_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have := (le_div_iff₀ (by positivity : 0 < 16 * M_F * C₂)).mp h1
      linarith
    have hC2h_le : C₂ * h ≤ (1 / 8) * v_max := by
      have h1 : h ≤ v_max / (8 * C₂) :=
        le_trans hh_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have := (le_div_iff₀ (by positivity : 0 < 8 * C₂)).mp h1
      linarith
    have hh_le16 : h ≤ 1 / 16 :=
      le_trans hh_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hDeriv3Term : ∀ (p v : R3) (θ_a t : ℝ),
        p ∈ W₁ → ‖p - K.curve θ_a‖ ≤ δ₂ → ‖v‖ ≤ v_max →
        ‖v - deriv K.curve θ_a‖ ≤ C₂ * h → |t - θ_a| ≤ h →
        ‖(fderiv ℝ Φ.symm p) v - inscribedCoreTangentVec t‖ ≤ 1 / 4 := by
      intro p v θ_a t hpW hpk hv_norm hv_err ht_err
      have hka_W1 : K.curve θ_a ∈ W₁ :=
        hBall_sub θ_a (Metric.mem_closedBall_self hδ₁_pos.le)
      have huc_est : ‖fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)‖ ≤ 1 / (16 * v_max) := by
        simpa [dist_eq_norm] using hδ₂ p hpW (K.curve θ_a) hka_W1 (by simpa [dist_eq_norm] using hpk)
      have hid : (fderiv ℝ Φ.symm p) v - inscribedCoreTangentVec t =
          (fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)) v +
            (fderiv ℝ Φ.symm (K.curve θ_a)) (v - deriv K.curve θ_a) +
            (inscribedCoreTangentVec θ_a - inscribedCoreTangentVec t) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub, hF_chain θ_a]
        abel
      rw [hid]
      have ht1 : ‖(fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)) v‖ ≤ 1 / 16 := by
        calc ‖(fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)) v‖
          _ ≤ ‖fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / (16 * v_max)) * v_max :=
            mul_le_mul huc_est hv_norm (norm_nonneg _) (by positivity)
          _ = 1 / 16 := by field_simp
      have ht2 : ‖(fderiv ℝ Φ.symm (K.curve θ_a)) (v - deriv K.curve θ_a)‖ ≤ 1 / 16 := by
        calc ‖(fderiv ℝ Φ.symm (K.curve θ_a)) (v - deriv K.curve θ_a)‖
          _ ≤ ‖fderiv ℝ Φ.symm (K.curve θ_a)‖ * ‖v - deriv K.curve θ_a‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_F * (C₂ * h) :=
            mul_le_mul (hMF_le _ hka_W1) hv_err (norm_nonneg _) (by positivity)
          _ ≤ 1 / 16 := hMFC2h_le
      have ht3 : ‖inscribedCoreTangentVec θ_a - inscribedCoreTangentVec t‖ ≤ 1 / 8 := by
        calc ‖inscribedCoreTangentVec θ_a - inscribedCoreTangentVec t‖
          _ ≤ 2 * |θ_a - t| := hTan_lip θ_a t
          _ = 2 * |t - θ_a| := by rw [abs_sub_comm]
          _ ≤ 2 * h := by linarith
          _ ≤ 1 / 8 := by linarith
      calc ‖(fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)) v +
              (fderiv ℝ Φ.symm (K.curve θ_a)) (v - deriv K.curve θ_a) +
              (inscribedCoreTangentVec θ_a - inscribedCoreTangentVec t)‖
        _ ≤ ‖(fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)) v +
              (fderiv ℝ Φ.symm (K.curve θ_a)) (v - deriv K.curve θ_a)‖ +
            ‖inscribedCoreTangentVec θ_a - inscribedCoreTangentVec t‖ := norm_add_le _ _
        _ ≤ ‖(fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)) v‖ +
            ‖(fderiv ℝ Φ.symm (K.curve θ_a)) (v - deriv K.curve θ_a)‖ +
            ‖inscribedCoreTangentVec θ_a - inscribedCoreTangentVec t‖ := by
          linarith [norm_add_le ((fderiv ℝ Φ.symm p - fderiv ℝ Φ.symm (K.curve θ_a)) v)
            ((fderiv ℝ Φ.symm (K.curve θ_a)) (v - deriv K.curve θ_a))]
        _ ≤ 1 / 4 := by linarith
    let V := inscribedVertices K N
    have hlen : V.length = N := List.length_ofFn
    let c_PL : ℝ → R3 := fun t => plCurve V ((N : ℝ) * t / (2 * Real.pi))
    obtain ⟨hpl_cont, hpl_per⟩ := hPlCP N hN_pos
    have hcPL_cont : Continuous c_PL :=
      hpl_cont.comp ((continuous_const.mul continuous_id).div_const _)
    have hcPL_per : ∀ t : ℝ, c_PL (t + 2 * Real.pi) = c_PL t := by
      intro t
      dsimp only [c_PL]
      have harg : (N : ℝ) * (t + 2 * Real.pi) / (2 * Real.pi) =
          (N : ℝ) * t / (2 * Real.pi) + (1 : ℤ) * (N : ℝ) := by
        push_cast; field_simp
      rw [harg]
      exact hpl_per 1 _
    have hcPL_est : ∀ t : ℝ, c_PL t ∈ W₁ ∧ c_PL t ∈ Φ.target ∧
        ‖Φ.symm (c_PL t) - inscribedCoreCirclePt t‖ ≤ δ_pull := by
      intro t
      let s : ℝ := (N : ℝ) * t / (2 * Real.pi)
      let m : ℤ := Int.floor s
      let τ : ℝ := s - (m : ℝ)
      have hτ0 : 0 ≤ τ := sub_nonneg.mpr (Int.floor_le s)
      have hτ1 : τ ≤ 1 := by linarith [Int.lt_floor_add_one s]
      have ht_eq : t = (m : ℝ) * h + τ * h := by
        dsimp only [τ, s, h]
        field_simp
        ring
      have hc_eq : c_PL t = (1 - τ) • K.curve ((m : ℝ) * h) + τ • K.curve (((m : ℝ) + 1) * h) := by
        dsimp only [c_PL]
        change plCurve V s = _
        rw [show s = (m : ℝ) + τ by simp [τ], hPlEq N hN_pos m τ hτ0 hτ1]
        congr 2 <;> (simp only [h]; ring)
      have herr : ‖c_PL t - K.curve t‖ ≤ ρ_star := by
        have h1 : ‖c_PL t - K.curve t‖ ≤ (1 / 4) * C₂ * h ^ 2 := by
          rw [hc_eq, show ((m : ℝ) + 1) * h = (m : ℝ) * h + h by ring, ht_eq]
          exact hK_interp ((m : ℝ) * h) h τ hh_pos.le hτ0 hτ1
        nlinarith
      obtain ⟨hw1, hpull⟩ := hF_ball_lip t (c_PL t) (le_trans herr hρ_le_δ₁)
      refine ⟨hw1, hW₁_sub hw1, le_trans hpull ?_⟩
      nlinarith
    constructor
    · refine ⟨?_, fun t => (hcPL_est t).2.1, fun t => congrArg Φ.symm (hcPL_per t),
          fun t => (hcPL_est t).2.2, ?_, ?_⟩
      · exact hΦ_symm_diff.continuousOn.comp_continuous hcPL_cont (fun t => (hcPL_est t).2.1)
      · intro m t ht
        have ht_lo : (m : ℝ) * h < t := by
          convert ht.1 using 1; simp only [h]; ring
        have ht_hi : t < ((m : ℝ) + 1) * h := by
          convert ht.2 using 1; simp only [h]; ring
        let v_PL : R3 := (1 / h) • (K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h))
        let f_aff : ℝ → R3 := fun s =>
          K.curve ((m : ℝ) * h) + ((s - (m : ℝ) * h) / h) •
            (K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h))
        have hf_hd : HasDerivAt f_aff v_PL t := by
          have hlin : HasDerivAt (fun s => (s - (m : ℝ) * h) / h) (1 / h) t := by
            simpa using ((hasDerivAt_id t).sub_const ((m : ℝ) * h)).div_const h
          exact (hlin.smul_const (K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h))).const_add
            (K.curve ((m : ℝ) * h))
        have hcPL_ev : c_PL =ᶠ[nhds t] f_aff := by
          filter_upwards [Ioo_mem_nhds ht_lo ht_hi] with s hs
          let τs : ℝ := (s - (m : ℝ) * h) / h
          have hτs0 : 0 ≤ τs := div_nonneg (by linarith [hs.1]) hh_pos.le
          have hτs1 : τs ≤ 1 := (div_le_one hh_pos).mpr (by linarith [hs.2])
          have hs_arg : (N : ℝ) * s / (2 * Real.pi) = (m : ℝ) + τs := by
            dsimp only [τs, h]; field_simp; ring
          dsimp only [c_PL, f_aff]
          rw [hs_arg, hPlEq N hN_pos m τs hτs0 hτs1]
          have ha1 : 2 * Real.pi * (m : ℝ) / (N : ℝ) = (m : ℝ) * h := by simp only [h]; ring
          have ha2 : 2 * Real.pi * ((m : ℝ) + 1) / (N : ℝ) = ((m : ℝ) + 1) * h := by
            simp only [h]; ring
          rw [ha1, ha2]
          dsimp only [τs]
          module
        have hcPL_hd : HasDerivAt c_PL v_PL t := hf_hd.congr_of_eventuallyEq hcPL_ev
        have huPL_hd : HasDerivAt (fun s => Φ.symm (c_PL s))
            ((fderiv ℝ Φ.symm (c_PL t)) v_PL) t :=
          (hF_diffAt (c_PL t) (hcPL_est t).2.1).hasFDerivAt.comp_hasDerivAt t hcPL_hd
        refine ⟨huPL_hd.differentiableAt, ?_⟩
        rw [huPL_hd.deriv]
        have hc_anchor : ‖c_PL t - K.curve ((m : ℝ) * h)‖ ≤ δ₂ := by
          rw [Filter.EventuallyEq.eq_of_nhds hcPL_ev]
          dsimp only [f_aff]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
            (div_nonneg (by linarith) hh_pos.le)]
          have h1 : (t - (m : ℝ) * h) / h ≤ 1 := (div_le_one hh_pos).mpr (by linarith)
          have h2 : ‖K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h)‖ ≤ v_max * h := by
            simpa [show ((m : ℝ) + 1) * h - (m : ℝ) * h = h by ring, abs_of_pos hh_pos] using
              hK_lip (((m : ℝ) + 1) * h) ((m : ℝ) * h)
          have h3 : (t - (m : ℝ) * h) / h * ‖K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h)‖ ≤
              1 * (v_max * h) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          exact le_trans h3 (le_trans (by linarith) hρ_le_δ₂)
        have hv_norm : ‖v_PL‖ ≤ v_max := by
          dsimp only [v_PL]
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have h2 : ‖K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h)‖ ≤ v_max * h := by
            simpa [show ((m : ℝ) + 1) * h - (m : ℝ) * h = h by ring, abs_of_pos hh_pos] using
              hK_lip (((m : ℝ) + 1) * h) ((m : ℝ) * h)
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / h)
          rwa [show 1 / h * (v_max * h) = v_max by field_simp] at this
        have hv_err : ‖v_PL - deriv K.curve ((m : ℝ) * h)‖ ≤ C₂ * h := by
          have htay := hK_taylor (((m : ℝ) + 1) * h) ((m : ℝ) * h)
          rw [show ((m : ℝ) + 1) * h - (m : ℝ) * h = h by ring] at htay
          have hid : v_PL - deriv K.curve ((m : ℝ) * h) =
              (1 / h) • (K.curve (((m : ℝ) + 1) * h) - K.curve ((m : ℝ) * h) -
                h • deriv K.curve ((m : ℝ) * h)) := by
            dsimp only [v_PL]
            rw [smul_sub (1 / h) (_ - _) _, smul_smul, one_div_mul_cancel hh_pos.ne', one_smul]
          rw [hid, norm_smul, Real.norm_of_nonneg (by positivity)]
          have := mul_le_mul_of_nonneg_left htay (by positivity : 0 ≤ 1 / h)
          rwa [show 1 / h * (C₂ * h ^ 2) = C₂ * h by field_simp] at this
        have ht_err : |t - (m : ℝ) * h| ≤ h := by
          rw [abs_of_pos (by linarith)]
          linarith
        exact hDeriv3Term (c_PL t) v_PL ((m : ℝ) * h) t (hcPL_est t).1
          hc_anchor hv_norm hv_err ht_err
      · ext y
        constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨2 * Real.pi * s / (N : ℝ), ?_⟩
          dsimp only [c_PL]
          congr 1
          field_simp
        · rintro ⟨t, rfl⟩
          let x : ℝ := (N : ℝ) * t / (2 * Real.pi)
          let q : ℤ := Int.floor (x / (N : ℝ))
          let s : ℝ := x - (q : ℝ) * (N : ℝ)
          have hs0 : 0 ≤ s := by
            have := (le_div_iff₀ hN_real).mp (Int.floor_le (x / (N : ℝ)))
            dsimp only [s]; linarith
          have hsN : s < (V.length : ℝ) := by
            rw [hlen]
            have := (div_lt_iff₀ hN_real).mp (Int.lt_floor_add_one (x / (N : ℝ)))
            dsimp only [s]; linarith
          refine ⟨s, ⟨hs0, hsN⟩, ?_⟩
          dsimp only [c_PL]
          change plCurve V s = plCurve V x
          have h1 := hpl_per q s
          dsimp only [s] at h1
          rw [sub_add_cancel] at h1
          exact h1.symm
    · intro γ hγ_sm hγ_per hγ_prox hγ_vel
      have hpl_int : ∀ m : ℤ, plCurve V (m : ℝ) = K.curve ((m : ℝ) * h) := by
        intro m
        have := hPlEq N hN_pos m 0 le_rfl zero_le_one
        rw [add_zero, sub_zero, one_smul, zero_smul, add_zero] at this
        convert this using 2
        simp only [h]; ring
      have hγ_est : ∀ t : ℝ,
          let k : ℤ := Int.floor ((N : ℝ) * t / (2 * Real.pi) + 1 / 2)
          |(V.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 ∧
          |t - (k : ℝ) * h| ≤ (1 / 2) * h ∧
          ‖γ t - K.curve ((k : ℝ) * h)‖ ≤ (1 / 2) * v_max * h ∧
          γ t ∈ W₁ ∧ γ t ∈ Φ.target ∧ ‖Φ.symm (γ t) - inscribedCoreCirclePt t‖ ≤ δ_pull := by
        intro t
        let k : ℤ := Int.floor ((N : ℝ) * t / (2 * Real.pi) + 1 / 2)
        have hk1 : (k : ℝ) ≤ (N : ℝ) * t / (2 * Real.pi) + 1 / 2 := Int.floor_le _
        have hk2 : (N : ℝ) * t / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hk_abs : |(V.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 := by
          rw [hlen, abs_le]
          exact ⟨by linarith, by linarith⟩
        have ht_kh : |t - (k : ℝ) * h| ≤ (1 / 2) * h := by
          have hdiff : t - (k : ℝ) * h = ((V.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)) * h := by
            rw [hlen]; dsimp only [h]; field_simp
          rw [hdiff, abs_mul, abs_of_pos hh_pos]
          exact mul_le_mul_of_nonneg_right hk_abs hh_pos.le
        have hdin : ‖plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)‖ ≤ v_max * h := by
          have hkm1 : ((k : ℝ) - 1) = (((k - 1 : ℤ) : ℝ)) := by push_cast; rfl
          rw [hpl_int k, hkm1, hpl_int (k - 1)]
          push_cast
          simpa [show (k : ℝ) * h - ((k : ℝ) - 1) * h = h by ring, abs_of_pos hh_pos] using
            hK_lip ((k : ℝ) * h) (((k : ℝ) - 1) * h)
        have hdout : ‖plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)‖ ≤ v_max * h := by
          have hkp1 : ((k : ℝ) + 1) = (((k + 1 : ℤ) : ℝ)) := by push_cast; rfl
          rw [hpl_int k, hkp1, hpl_int (k + 1)]
          push_cast
          simpa [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, abs_of_pos hh_pos] using
            hK_lip (((k : ℝ) + 1) * h) ((k : ℝ) * h)
        have hprox_k : ‖γ t - K.curve ((k : ℝ) * h)‖ ≤ (1 / 2) * v_max * h := by
          rw [← hpl_int k]
          have hmax : max ‖plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)‖
              ‖plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)‖ ≤ v_max * h :=
            max_le hdin hdout
          linarith [hγ_prox k t hk_abs]
        have hprox_t : ‖γ t - K.curve t‖ ≤ ρ_star := by
          have hKt : ‖K.curve ((k : ℝ) * h) - K.curve t‖ ≤ (1 / 2) * v_max * h := by
            have := hK_lip ((k : ℝ) * h) t
            rw [abs_sub_comm] at this
            nlinarith
          have htot : ‖γ t - K.curve t‖ ≤ v_max * h := by
            calc ‖γ t - K.curve t‖
              _ = ‖(γ t - K.curve ((k : ℝ) * h)) + (K.curve ((k : ℝ) * h) - K.curve t)‖ := by
                congr 1; abel
              _ ≤ ‖γ t - K.curve ((k : ℝ) * h)‖ + ‖K.curve ((k : ℝ) * h) - K.curve t‖ :=
                norm_add_le _ _
              _ ≤ v_max * h := by linarith
          nlinarith
        obtain ⟨hw1, hpull⟩ := hF_ball_lip t (γ t) (le_trans hprox_t hρ_le_δ₁)
        exact ⟨hk_abs, ht_kh, hprox_k, hw1, hW₁_sub hw1, le_trans hpull (by nlinarith)⟩
      refine ⟨hΦ_symm_diff.comp_contDiff hγ_sm (fun t => (hγ_est t).2.2.2.2.1),
        fun t => (hγ_est t).2.2.2.2.1,
        fun t => by rw [hγ_per t],
        fun t => (hγ_est t).2.2.2.2.2, ?_⟩
      intro t
      obtain ⟨hk_abs, ht_kh, hprox_k, hw1, h_targ, _⟩ := hγ_est t
      let k : ℤ := Int.floor ((N : ℝ) * t / (2 * Real.pi) + 1 / 2)
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hvel⟩ := hγ_vel k t hk_abs
      have hγ_hd : HasDerivAt (fun s => Φ.symm (γ s))
          ((fderiv ℝ Φ.symm (γ t)) (deriv γ t)) t :=
        (hF_diffAt (γ t) h_targ).hasFDerivAt.comp_hasDerivAt t
          ((hγ_sm.differentiable (by decide)) t).hasDerivAt
      rw [hγ_hd.deriv]
      let v_in : R3 := (1 / h) • (K.curve ((k : ℝ) * h) - K.curve (((k : ℝ) - 1) * h))
      let v_out : R3 := (1 / h) • (K.curve (((k : ℝ) + 1) * h) - K.curve ((k : ℝ) * h))
      have hvel_rw : deriv γ t = (1 - θ) • v_in + θ • v_out := by
        rw [hvel, hlen, show (N : ℝ) / (2 * Real.pi) = 1 / h by dsimp only [h]; field_simp,
            hpl_int k,
            show ((k : ℝ) - 1) = (((k - 1 : ℤ) : ℝ)) by push_cast; rfl, hpl_int (k - 1),
            show ((k : ℝ) + 1) = (((k + 1 : ℤ) : ℝ)) by push_cast; rfl, hpl_int (k + 1)]
        push_cast
        dsimp only [v_in, v_out]
        module
      have hvin_norm : ‖v_in‖ ≤ v_max := by
        dsimp only [v_in]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h2 : ‖K.curve ((k : ℝ) * h) - K.curve (((k : ℝ) - 1) * h)‖ ≤ v_max * h := by
          simpa [show (k : ℝ) * h - ((k : ℝ) - 1) * h = h by ring, abs_of_pos hh_pos] using
            hK_lip ((k : ℝ) * h) (((k : ℝ) - 1) * h)
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / h)
        rwa [show 1 / h * (v_max * h) = v_max by field_simp] at this
      have hvout_norm : ‖v_out‖ ≤ v_max := by
        dsimp only [v_out]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h2 : ‖K.curve (((k : ℝ) + 1) * h) - K.curve ((k : ℝ) * h)‖ ≤ v_max * h := by
          simpa [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, abs_of_pos hh_pos] using
            hK_lip (((k : ℝ) + 1) * h) ((k : ℝ) * h)
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / h)
        rwa [show 1 / h * (v_max * h) = v_max by field_simp] at this
      have hv_norm : ‖deriv γ t‖ ≤ v_max := by
        rw [hvel_rw]
        calc ‖(1 - θ) • v_in + θ • v_out‖
          _ ≤ ‖(1 - θ) • v_in‖ + ‖θ • v_out‖ := norm_add_le _ _
          _ = (1 - θ) * ‖v_in‖ + θ * ‖v_out‖ := by
            rw [norm_smul (1 - θ), norm_smul θ, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hθ0]
          _ ≤ (1 - θ) * v_max + θ * v_max := by gcongr
          _ = v_max := by ring
      have hvin_err : ‖v_in - deriv K.curve ((k : ℝ) * h)‖ ≤ C₂ * h := by
        have htay := hK_taylor (((k : ℝ) - 1) * h) ((k : ℝ) * h)
        have hid1 : ‖K.curve ((k : ℝ) * h) - K.curve (((k : ℝ) - 1) * h) -
            h • deriv K.curve ((k : ℝ) * h)‖ ≤ C₂ * h ^ 2 := by
          have hneg : ‖K.curve ((k : ℝ) * h) - K.curve (((k : ℝ) - 1) * h) -
              h • deriv K.curve ((k : ℝ) * h)‖ =
              ‖K.curve (((k : ℝ) - 1) * h) - K.curve ((k : ℝ) * h) -
                (((k : ℝ) - 1) * h - (k : ℝ) * h) • deriv K.curve ((k : ℝ) * h)‖ := by
            rw [← norm_neg]; congr 1; module
          rw [hneg]
          refine le_trans htay ?_
          rw [show (((k : ℝ) - 1) * h - (k : ℝ) * h) ^ 2 = h ^ 2 by ring]
        have hid2 : v_in - deriv K.curve ((k : ℝ) * h) =
            (1 / h) • (K.curve ((k : ℝ) * h) - K.curve (((k : ℝ) - 1) * h) -
              h • deriv K.curve ((k : ℝ) * h)) := by
          dsimp only [v_in]
          rw [smul_sub (1 / h) (_ - _) _, smul_smul, one_div_mul_cancel hh_pos.ne', one_smul]
        rw [hid2, norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left hid1 (by positivity : 0 ≤ 1 / h)
        rwa [show 1 / h * (C₂ * h ^ 2) = C₂ * h by field_simp] at this
      have hvout_err : ‖v_out - deriv K.curve ((k : ℝ) * h)‖ ≤ C₂ * h := by
        have htay := hK_taylor (((k : ℝ) + 1) * h) ((k : ℝ) * h)
        rw [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring] at htay
        have hid2 : v_out - deriv K.curve ((k : ℝ) * h) =
            (1 / h) • (K.curve (((k : ℝ) + 1) * h) - K.curve ((k : ℝ) * h) -
              h • deriv K.curve ((k : ℝ) * h)) := by
          dsimp only [v_out]
          rw [smul_sub (1 / h) (_ - _) _, smul_smul, one_div_mul_cancel hh_pos.ne', one_smul]
        rw [hid2, norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left htay (by positivity : 0 ≤ 1 / h)
        rwa [show 1 / h * (C₂ * h ^ 2) = C₂ * h by field_simp] at this
      have hv_err : ‖deriv γ t - deriv K.curve ((k : ℝ) * h)‖ ≤ C₂ * h := by
        have hid : deriv γ t - deriv K.curve ((k : ℝ) * h) =
            (1 - θ) • (v_in - deriv K.curve ((k : ℝ) * h)) +
            θ • (v_out - deriv K.curve ((k : ℝ) * h)) := by
          rw [hvel_rw]; module
        rw [hid]
        calc ‖(1 - θ) • (v_in - deriv K.curve ((k : ℝ) * h)) +
                θ • (v_out - deriv K.curve ((k : ℝ) * h))‖
          _ ≤ ‖(1 - θ) • (v_in - deriv K.curve ((k : ℝ) * h))‖ +
              ‖θ • (v_out - deriv K.curve ((k : ℝ) * h))‖ := norm_add_le _ _
          _ = (1 - θ) * ‖v_in - deriv K.curve ((k : ℝ) * h)‖ +
              θ * ‖v_out - deriv K.curve ((k : ℝ) * h)‖ := by
            rw [norm_smul (1 - θ), norm_smul θ, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hθ0]
          _ ≤ (1 - θ) * (C₂ * h) + θ * (C₂ * h) := by gcongr
          _ = C₂ * h := by ring
      exact hDeriv3Term (γ t) (deriv γ t) ((k : ℝ) * h) t hw1
        (le_trans hprox_k (le_trans (by linarith) hρ_le_δ₂)) hv_norm hv_err (by linarith)
  have hLiftedProps : ∀ (u : ℝ → R3),
      (∀ t : ℝ, u (t + 2 * Real.pi) = u t) →
      (∀ t : ℝ, ‖u t - inscribedCoreCirclePt t‖ ≤ δ_pull) →
      (∀ t : ℝ, 7 / 8 ≤ u t 0 * Real.cos t + u t 1 * Real.sin t) ∧
      (∀ t : ℝ, 7 / 8 ≤ torusRho (u t)) ∧
      (∀ t : ℝ, |torusRho (u t) - 1| ≤ δ_sec ∧ |u t 2| ≤ δ_sec) ∧
      (∀ t : ℝ, inscribedLiftedAngle u (t + 2 * Real.pi) = inscribedLiftedAngle u t + 2 * Real.pi) ∧
      (∀ t : ℝ, torusRho (u t) * Real.cos (inscribedLiftedAngle u t) = u t 0 ∧
                torusRho (u t) * Real.sin (inscribedLiftedAngle u t) = u t 1) ∧
      (∀ t : ℝ, DifferentiableAt ℝ u t → ‖deriv u t - inscribedCoreTangentVec t‖ ≤ 1 / 4 →
        HasDerivAt (inscribedLiftedAngle u)
          ((u t 0 * deriv u t 1 - u t 1 * deriv u t 0) / (u t 0 ^ 2 + u t 1 ^ 2)) t ∧
        0 < (u t 0 * deriv u t 1 - u t 1 * deriv u t 0) / (u t 0 ^ 2 + u t 1 ^ 2)) := by
    intro u hu_per hu_prox
    have he_sq : ∀ t : ℝ,
        (u t 0 - Real.cos t) ^ 2 + (u t 1 - Real.sin t) ^ 2 + (u t 2) ^ 2 ≤ δ_pull ^ 2 := by
      intro t
      have h1 := hu_prox t
      have h2 : 0 ≤ ‖u t - inscribedCoreCirclePt t‖ := norm_nonneg _
      have hsq : ‖u t - inscribedCoreCirclePt t‖ ^ 2 ≤ δ_pull ^ 2 := by nlinarith
      rw [hr3_norm_sq] at hsq
      have hc0 : (u t - inscribedCoreCirclePt t) 0 = u t 0 - Real.cos t := rfl
      have hc1 : (u t - inscribedCoreCirclePt t) 1 = u t 1 - Real.sin t := by
        simp [inscribedCoreCirclePt, BraidClosure.mkR3]
      have hc2 : (u t - inscribedCoreCirclePt t) 2 = u t 2 := by
        simp [inscribedCoreCirclePt, BraidClosure.mkR3]
      rw [hc0, hc1, hc2] at hsq
      exact hsq
    have hA : ∀ t : ℝ, 7 / 8 ≤ u t 0 * Real.cos t + u t 1 * Real.sin t := by
      intro t
      set e0 := u t 0 - Real.cos t
      set e1 := u t 1 - Real.sin t
      have hmin : δ_pull ≤ 1 / 8 := min_le_left _ _
      have h_esq : e0 ^ 2 + e1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        have := he_sq t
        nlinarith [sq_nonneg (u t 2), hδ_pull.le]
      have htrig := Real.cos_sq_add_sin_sq t
      have h_cs : (e0 * Real.cos t + e1 * Real.sin t) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        have hid : (e0 * Real.cos t + e1 * Real.sin t) ^ 2 +
            (-e0 * Real.sin t + e1 * Real.cos t) ^ 2 =
            (e0 ^ 2 + e1 ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        nlinarith [sq_nonneg (-e0 * Real.sin t + e1 * Real.cos t)]
      have h_aeq : u t 0 * Real.cos t + u t 1 * Real.sin t =
          (Real.cos t ^ 2 + Real.sin t ^ 2) + (e0 * Real.cos t + e1 * Real.sin t) := by
        simp only [e0, e1]; ring
      nlinarith
    have hAB_sq : ∀ t : ℝ,
        (u t 0 * Real.cos t + u t 1 * Real.sin t) ^ 2 +
          (-u t 0 * Real.sin t + u t 1 * Real.cos t) ^ 2 =
          u t 0 ^ 2 + u t 1 ^ 2 := by
      intro t
      calc (u t 0 * Real.cos t + u t 1 * Real.sin t) ^ 2 +
            (-u t 0 * Real.sin t + u t 1 * Real.cos t) ^ 2
        _ = (u t 0 ^ 2 + u t 1 ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = u t 0 ^ 2 + u t 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hRho_ge : ∀ t : ℝ, u t 0 * Real.cos t + u t 1 * Real.sin t ≤ torusRho (u t) := by
      intro t
      unfold torusRho
      have hA_pos : 0 ≤ u t 0 * Real.cos t + u t 1 * Real.sin t := by linarith [hA t]
      rw [← Real.sqrt_sq hA_pos]
      apply Real.sqrt_le_sqrt
      nlinarith [hAB_sq t, sq_nonneg (-u t 0 * Real.sin t + u t 1 * Real.cos t)]
    have hRho_lb : ∀ t : ℝ, 7 / 8 ≤ torusRho (u t) := fun t => le_trans (hA t) (hRho_ge t)
    have hBounds : ∀ t : ℝ, |torusRho (u t) - 1| ≤ δ_sec ∧ |u t 2| ≤ δ_sec := by
      intro t
      have hmin : δ_pull ≤ δ_sec := min_le_right _ _
      constructor
      · have hrho_sq : torusRho (u t) ^ 2 = u t 0 ^ 2 + u t 1 ^ 2 := by
          unfold torusRho
          exact Real.sq_sqrt (by positivity)
        have h1 : (torusRho (u t) - 1) ^ 2 ≤ δ_sec ^ 2 := by
          have := he_sq t
          have := hRho_ge t
          have := Real.cos_sq_add_sin_sq t
          nlinarith [sq_nonneg (u t 2), hδ_pull.le]
        exact abs_le.mpr (abs_le_of_sq_le_sq' h1 hδ_pos.le)
      · have h2 : |u t 2| = |(u t - inscribedCoreCirclePt t) 2| := by
          simp [inscribedCoreCirclePt, BraidClosure.mkR3]
        rw [h2]
        exact le_trans (hr3_coord_le_norm _ 2) (le_trans (hu_prox t) hmin)
    have hPer : ∀ t : ℝ, inscribedLiftedAngle u (t + 2 * Real.pi) =
        inscribedLiftedAngle u t + 2 * Real.pi := by
      intro t
      unfold inscribedLiftedAngle
      rw [hu_per t, Real.cos_add_two_pi, Real.sin_add_two_pi]
      ring
    have hTrig : ∀ t : ℝ, torusRho (u t) * Real.cos (inscribedLiftedAngle u t) = u t 0 ∧
        torusRho (u t) * Real.sin (inscribedLiftedAngle u t) = u t 1 := by
      intro t
      set A := u t 0 * Real.cos t + u t 1 * Real.sin t
      set B := -u t 0 * Real.sin t + u t 1 * Real.cos t
      have hA_pos : 0 < A := by linarith [hA t]
      have hRho_pos : 0 < torusRho (u t) := by linarith [hRho_lb t]
      have h_sqrt : Real.sqrt (1 + (B / A) ^ 2) = torusRho (u t) / A := by
        have h1 : 1 + (B / A) ^ 2 = (torusRho (u t) / A) ^ 2 := by
          have hrho_sq : torusRho (u t) ^ 2 = A ^ 2 + B ^ 2 := by
            unfold torusRho
            rw [Real.sq_sqrt (by positivity), ← hAB_sq t]
          field_simp
          linarith
        rw [h1, Real.sqrt_sq (by positivity)]
      have hcos : Real.cos (Real.arctan (B / A)) = A / torusRho (u t) := by
        rw [Real.cos_arctan, h_sqrt, one_div_div]
      have hsin : Real.sin (Real.arctan (B / A)) = B / torusRho (u t) := by
        rw [Real.sin_arctan, h_sqrt, div_div_div_cancel_right₀ hA_pos.ne']
      have htrig := Real.cos_sq_add_sin_sq t
      constructor
      · unfold inscribedLiftedAngle
        change torusRho (u t) * Real.cos (t + Real.arctan (B / A)) = u t 0
        rw [Real.cos_add, hcos, hsin]
        field_simp
        simp only [A, B]
        linear_combination (u t 0) * htrig
      · unfold inscribedLiftedAngle
        change torusRho (u t) * Real.sin (t + Real.arctan (B / A)) = u t 1
        rw [Real.sin_add, hcos, hsin]
        field_simp
        simp only [A, B]
        linear_combination (u t 1) * htrig
    have hDeriv : ∀ t : ℝ, DifferentiableAt ℝ u t → ‖deriv u t - inscribedCoreTangentVec t‖ ≤ 1 / 4 →
        HasDerivAt (inscribedLiftedAngle u)
          ((u t 0 * deriv u t 1 - u t 1 * deriv u t 0) / (u t 0 ^ 2 + u t 1 ^ 2)) t ∧
        0 < (u t 0 * deriv u t 1 - u t 1 * deriv u t 0) / (u t 0 ^ 2 + u t 1 ^ 2) := by
      intro t hdiff hd_bound
      have hx : HasDerivAt (fun s => u s 0) (deriv u t 0) t :=
        (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
      have hy : HasDerivAt (fun s => u s 1) (deriv u t 1) t :=
        (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
      let A : ℝ → ℝ := fun s => u s 0 * Real.cos s + u s 1 * Real.sin s
      let B : ℝ → ℝ := fun s => -u s 0 * Real.sin s + u s 1 * Real.cos s
      let A' : ℝ := deriv u t 0 * Real.cos t + u t 0 * (-Real.sin t) +
                (deriv u t 1 * Real.sin t + u t 1 * Real.cos t)
      let B' : ℝ := -deriv u t 0 * Real.sin t + (-u t 0) * Real.cos t +
                (deriv u t 1 * Real.cos t + u t 1 * (-Real.sin t))
      have hAd : HasDerivAt A A' t :=
        (hx.mul (Real.hasDerivAt_cos t)).add (hy.mul (Real.hasDerivAt_sin t))
      have hBd : HasDerivAt B B' t :=
        ((hx.neg).mul (Real.hasDerivAt_sin t)).add (hy.mul (Real.hasDerivAt_cos t))
      have hAt_pos : 0 < A t := by dsimp only [A]; linarith [hA t]
      have hxy_pos : 0 < u t 0 ^ 2 + u t 1 ^ 2 := by
        have := hAB_sq t
        dsimp only [A] at hAt_pos
        nlinarith [sq_nonneg (B t)]
      have hDiv : HasDerivAt (fun s => B s / A s) ((B' * A t - B t * A') / A t ^ 2) t :=
        hBd.div hAd hAt_pos.ne'
      have hTot : HasDerivAt (inscribedLiftedAngle u)
          (1 + (1 / (1 + (B t / A t) ^ 2)) * ((B' * A t - B t * A') / A t ^ 2)) t :=
        (hasDerivAt_id t).add hDiv.arctan
      have hAlg : 1 + (1 / (1 + (B t / A t) ^ 2)) * ((B' * A t - B t * A') / A t ^ 2) =
          (u t 0 * deriv u t 1 - u t 1 * deriv u t 0) / (u t 0 ^ 2 + u t 1 ^ 2) := by
        have h1 : A t ^ 2 + B t ^ 2 = u t 0 ^ 2 + u t 1 ^ 2 := hAB_sq t
        have hAt_ne : A t ≠ 0 := hAt_pos.ne'
        have hxy_ne : u t 0 ^ 2 + u t 1 ^ 2 ≠ 0 := hxy_pos.ne'
        have hdenom : 1 + (B t / A t) ^ 2 = (u t 0 ^ 2 + u t 1 ^ 2) / A t ^ 2 := by
          field_simp
          linarith
        rw [hdenom, one_div_div]
        have hnum : (u t 0 ^ 2 + u t 1 ^ 2) + (B' * A t - B t * A') =
            u t 0 * deriv u t 1 - u t 1 * deriv u t 0 := by
          have htrig := Real.cos_sq_add_sin_sq t
          dsimp only [A, B, A', B']
          linear_combination (u t 0 * deriv u t 1 - u t 1 * deriv u t 0 -
            (u t 0 ^ 2 + u t 1 ^ 2)) * htrig
        field_simp
        linarith
      rw [hAlg] at hTot
      refine ⟨hTot, ?_⟩
      have he0 : |u t 0 - Real.cos t| ≤ 1 / 8 := by
        have h0 : |(u t - inscribedCoreCirclePt t) 0| ≤ 1 / 8 :=
          le_trans (hr3_coord_le_norm (u t - inscribedCoreCirclePt t) 0)
            (le_trans (hu_prox t) (min_le_left _ _))
        simpa [inscribedCoreCirclePt, BraidClosure.mkR3] using h0
      have he1 : |u t 1 - Real.sin t| ≤ 1 / 8 := by
        have h1 : |(u t - inscribedCoreCirclePt t) 1| ≤ 1 / 8 :=
          le_trans (hr3_coord_le_norm _ 1) (le_trans (hu_prox t) (min_le_left _ _))
        simpa [inscribedCoreCirclePt, BraidClosure.mkR3] using h1
      have hη0 : |deriv u t 0 + Real.sin t| ≤ 1 / 4 := by
        have h0 : |(deriv u t - inscribedCoreTangentVec t) 0| ≤ 1 / 4 :=
          le_trans (hr3_coord_le_norm _ 0) hd_bound
        simpa [inscribedCoreTangentVec, BraidClosure.mkR3, sub_neg_eq_add] using h0
      have hη1 : |deriv u t 1 - Real.cos t| ≤ 1 / 4 := by
        have h1 : |(deriv u t - inscribedCoreTangentVec t) 1| ≤ 1 / 4 :=
          le_trans (hr3_coord_le_norm _ 1) hd_bound
        simpa [inscribedCoreTangentVec, BraidClosure.mkR3] using h1
      have hnum_pos : 0 < u t 0 * deriv u t 1 - u t 1 * deriv u t 0 := by
        set e0 := u t 0 - Real.cos t
        set e1 := u t 1 - Real.sin t
        set η0 := deriv u t 0 + Real.sin t
        set η1 := deriv u t 1 - Real.cos t
        have hid : u t 0 * deriv u t 1 - u t 1 * deriv u t 0 =
            (Real.cos t ^ 2 + Real.sin t ^ 2) + e0 * Real.cos t + e1 * Real.sin t +
              η1 * Real.cos t - η0 * Real.sin t + e0 * η1 - e1 * η0 := by
          simp only [e0, e1, η0, η1]; ring
        rw [hid, Real.cos_sq_add_sin_sq]
        rcases abs_le.mp he0 with ⟨he0L, he0U⟩
        rcases abs_le.mp he1 with ⟨he1L, he1U⟩
        rcases abs_le.mp hη0 with ⟨hη0L, hη0U⟩
        rcases abs_le.mp hη1 with ⟨hη1L, hη1U⟩
        rcases abs_le.mp (Real.abs_cos_le_one t) with ⟨hcL, hcU⟩
        rcases abs_le.mp (Real.abs_sin_le_one t) with ⟨hsL, hsU⟩
        have hp1 : -1 / 8 ≤ e0 * Real.cos t := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ e0 + 1 / 8) (by linarith : 0 ≤ Real.cos t + 1),
                     mul_nonneg (by linarith : 0 ≤ 1 / 8 - e0) (by linarith : 0 ≤ 1 - Real.cos t)]
        have hp2 : -1 / 8 ≤ e1 * Real.sin t := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ e1 + 1 / 8) (by linarith : 0 ≤ Real.sin t + 1),
                     mul_nonneg (by linarith : 0 ≤ 1 / 8 - e1) (by linarith : 0 ≤ 1 - Real.sin t)]
        have hp3 : -1 / 4 ≤ η1 * Real.cos t := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ η1 + 1 / 4) (by linarith : 0 ≤ Real.cos t + 1),
                     mul_nonneg (by linarith : 0 ≤ 1 / 4 - η1) (by linarith : 0 ≤ 1 - Real.cos t)]
        have hp4 : η0 * Real.sin t ≤ 1 / 4 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ η0 + 1 / 4) (by linarith : 0 ≤ 1 - Real.sin t),
                     mul_nonneg (by linarith : 0 ≤ 1 / 4 - η0) (by linarith : 0 ≤ Real.sin t + 1)]
        have hp5 : -1 / 32 ≤ e0 * η1 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ e0 + 1 / 8) (by linarith : 0 ≤ η1 + 1 / 4),
                     mul_nonneg (by linarith : 0 ≤ 1 / 8 - e0) (by linarith : 0 ≤ 1 / 4 - η1)]
        have hp6 : e1 * η0 ≤ 1 / 32 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ e1 + 1 / 8) (by linarith : 0 ≤ 1 / 4 - η0),
                     mul_nonneg (by linarith : 0 ≤ 1 / 8 - e1) (by linarith : 0 ≤ η0 + 1 / 4)]
        linarith
      exact div_pos hnum_pos hxy_pos
    exact ⟨hA, hRho_lb, hBounds, hPer, hTrig, hDeriv⟩
  have hSurjTwoPi : ∀ (f : ℝ → ℝ), Continuous f →
      (∀ t : ℝ, f (t + 2 * Real.pi) = f t + 2 * Real.pi) → Function.Surjective f := by
    intro f hf_cont hf_per
    have hf_int : ∀ q : ℤ, f ((q : ℝ) * (2 * Real.pi)) = f 0 + (q : ℝ) * (2 * Real.pi) := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        push_cast at ih ⊢
        rw [show ((n : ℝ) + 1) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi by ring,
          hf_per, ih]
        ring
      | pred n ih =>
        push_cast at ih ⊢
        have hstep := hf_per (((-(n : ℝ) - 1) * (2 * Real.pi)))
        rw [show (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -(n : ℝ) * (2 * Real.pi) by ring] at hstep
        linarith
    intro y
    have h2pi : 0 < 2 * Real.pi := by positivity
    let q : ℤ := Int.floor ((y - f 0) / (2 * Real.pi))
    have hq1 : (q : ℝ) ≤ (y - f 0) / (2 * Real.pi) := Int.floor_le _
    have hq2 : (y - f 0) / (2 * Real.pi) ≤ ((q + 1 : ℤ) : ℝ) := by
      push_cast
      exact le_of_lt (Int.lt_floor_add_one _)
    have ha_le_b : (q : ℝ) * (2 * Real.pi) ≤ ((q + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; nlinarith
    have hy_mem : y ∈ Set.Icc (f ((q : ℝ) * (2 * Real.pi)))
        (f (((q + 1 : ℤ) : ℝ) * (2 * Real.pi))) := by
      rw [hf_int q, hf_int (q + 1)]
      rw [le_div_iff₀ h2pi] at hq1
      rw [div_le_iff₀ h2pi] at hq2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x, _, hfx⟩ := intermediate_value_Icc ha_le_b hf_cont.continuousOn hy_mem
    exact ⟨x, hfx⟩
  obtain ⟨h_pull, hh_pull_pos, hPull⟩ := hPartB
  let h_thresh : ℝ := min h_pull (min (v_min / (8 * C₂)) (m_ch / (4 * v_max)))
  have hh_thresh_pos : 0 < h_thresh :=
    lt_min hh_pull_pos (lt_min (by positivity) (by positivity))
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / h_thresh)
  let N : ℕ := max 6 M
  have hN6 : 6 ≤ N := le_max_left 6 M
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hh_le_thresh : 2 * Real.pi / (N : ℝ) ≤ h_thresh := by
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 6 M
    have hlt : 2 * Real.pi / h_thresh < (N : ℝ) := lt_of_lt_of_le hM hMN
    rw [div_lt_iff₀ hh_thresh_pos] at hlt
    rw [div_le_iff₀ hN_real]
    linarith
  have hh_le_pull : 2 * Real.pi / (N : ℝ) ≤ h_pull :=
    le_trans hh_le_thresh (min_le_left _ _)
  have hC2h : C₂ * (2 * Real.pi / (N : ℝ)) ≤ (1 / 8) * v_min := by
    have h1 : 2 * Real.pi / (N : ℝ) ≤ v_min / (8 * C₂) :=
      le_trans hh_le_thresh (le_trans (min_le_right _ _) (min_le_left _ _))
    have := (le_div_iff₀ (by positivity : 0 < 8 * C₂)).mp h1
    linarith
  have h4vh : 4 * v_max * (2 * Real.pi / (N : ℝ)) ≤ m_ch := by
    have h1 : 2 * Real.pi / (N : ℝ) ≤ m_ch / (4 * v_max) :=
      le_trans hh_le_thresh (le_trans (min_le_right _ _) (min_le_right _ _))
    have := (le_div_iff₀ (by positivity : 0 < 4 * v_max)).mp h1
    linarith
  obtain ⟨hSimpPoly, hValid⟩ := hPolyValid N hN6 hC2h h4vh
  obtain ⟨hPL_pull, hSm_pull⟩ := hPull N hN6 hh_le_pull
  let P : PLKnot := ⟨inscribedVertices K N, hSimpPoly.1⟩
  refine ⟨P, ?_, hValid, ?_, ?_⟩
  · intro s t hs ht hst
    exact hSimpPoly.2 s hs t ht hst
  · obtain ⟨huPL_cont, hcPL_targ, huPL_per, huPL_prox, huPL_diff, hImg_eq⟩ := hPL_pull
    let c_PL : ℝ → R3 := fun t => plCurve P.vertices ((N : ℝ) * t / (2 * Real.pi))
    let u_PL : ℝ → R3 := fun t => Φ.symm (c_PL t)
    obtain ⟨hA, _, hBounds, hPer, hTrig, hDeriv⟩ := hLiftedProps u_PL huPL_per huPL_prox
    have hx_cont : Continuous (fun t => u_PL t 0) := (inscribedProjR3 0).continuous.comp huPL_cont
    have hy_cont : Continuous (fun t => u_PL t 1) := (inscribedProjR3 1).continuous.comp huPL_cont
    have hz_cont : Continuous (fun t => u_PL t 2) := (inscribedProjR3 2).continuous.comp huPL_cont
    have hθ_cont : Continuous (inscribedLiftedAngle u_PL) := by
      unfold inscribedLiftedAngle
      refine continuous_id.add (Real.continuous_arctan.comp ?_)
      exact (((hx_cont.neg.mul Real.continuous_sin).add (hy_cont.mul Real.continuous_cos)).div
        ((hx_cont.mul Real.continuous_cos).add (hy_cont.mul Real.continuous_sin))
        (fun t => by linarith [hA t]))
    let h : ℝ := 2 * Real.pi / (N : ℝ)
    have hh_pos : 0 < h := div_pos (by positivity) hN_real
    have hMonoPiece : ∀ m : ℤ,
        StrictMonoOn (inscribedLiftedAngle u_PL) (Set.Icc ((m : ℝ) * h) (((m : ℝ) + 1) * h)) := by
      intro m
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hθ_cont.continuousOn ?_
      rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Set.Ioo (2 * Real.pi * (m : ℝ) / (N : ℝ))
          (2 * Real.pi * ((m : ℝ) + 1) / (N : ℝ)) := by
        convert ht using 2 <;> simp only [h] <;> ring
      obtain ⟨hd1, hd2⟩ := huPL_diff m t ht'
      obtain ⟨hHd, hPos⟩ := hDeriv t hd1 hd2
      rw [hHd.deriv]
      exact hPos
    have hGridMono : ∀ (m : ℤ) (d : ℕ),
        inscribedLiftedAngle u_PL ((m : ℝ) * h) ≤
          inscribedLiftedAngle u_PL (((m : ℝ) + (d : ℝ)) * h) := by
      intro m d
      induction d with
      | zero => simp
      | succ d ih =>
        push_cast
        have hstep : inscribedLiftedAngle u_PL (((m + d : ℤ) : ℝ) * h) <
            inscribedLiftedAngle u_PL ((((m + d : ℤ) : ℝ) + 1) * h) :=
          hMonoPiece (m + d) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        push_cast at hstep
        rw [show ((m : ℝ) + ((d : ℝ) + 1)) * h = ((m : ℝ) + (d : ℝ) + 1) * h by ring]
        linarith
    have hStrictMono : StrictMono (inscribedLiftedAngle u_PL) := by
      intro a b hab
      let ma : ℤ := Int.floor (a / h)
      let mb : ℤ := Int.floor (b / h)
      have hma1 : (ma : ℝ) * h ≤ a := by
        have := Int.floor_le (a / h)
        rwa [le_div_iff₀ hh_pos] at this
      have hma2 : a < ((ma : ℝ) + 1) * h := by
        have := Int.lt_floor_add_one (a / h)
        rwa [div_lt_iff₀ hh_pos] at this
      have hmb1 : (mb : ℝ) * h ≤ b := by
        have := Int.floor_le (b / h)
        rwa [le_div_iff₀ hh_pos] at this
      have hmb2 : b < ((mb : ℝ) + 1) * h := by
        have := Int.lt_floor_add_one (b / h)
        rwa [div_lt_iff₀ hh_pos] at this
      have hm_le : ma ≤ mb := Int.floor_mono (div_le_div_of_nonneg_right hab.le hh_pos.le)
      rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
      · have h1 : inscribedLiftedAngle u_PL a < inscribedLiftedAngle u_PL (((ma : ℝ) + 1) * h) :=
          hMonoPiece ma ⟨hma1, hma2.le⟩ ⟨by linarith, le_rfl⟩ hma2
        let d : ℕ := (mb - (ma + 1)).toNat
        have hd_eq : ((ma + 1 : ℤ) : ℝ) + (d : ℝ) = (mb : ℝ) := by
          have hd_nonneg : 0 ≤ mb - (ma + 1) := by omega
          have : (d : ℤ) = mb - (ma + 1) := Int.toNat_of_nonneg hd_nonneg
          exact_mod_cast (by omega : (ma + 1) + (d : ℤ) = mb)
        have h2 : inscribedLiftedAngle u_PL (((ma : ℝ) + 1) * h) ≤
            inscribedLiftedAngle u_PL ((mb : ℝ) * h) := by
          have hg := hGridMono (ma + 1) d
          push_cast at hg hd_eq
          rwa [hd_eq] at hg
        have h3 : inscribedLiftedAngle u_PL ((mb : ℝ) * h) ≤ inscribedLiftedAngle u_PL b :=
          (hMonoPiece mb).monotoneOn ⟨le_rfl, by linarith⟩ ⟨hmb1, hmb2.le⟩ hmb1
        linarith
      · rw [← hm_eq] at hmb1 hmb2
        exact hMonoPiece ma ⟨hma1, hma2.le⟩ ⟨hmb1, hmb2.le⟩ hab
    have hSurj : Function.Surjective (inscribedLiftedAngle u_PL) :=
      hSurjTwoPi (inscribedLiftedAngle u_PL) hθ_cont hPer
    let e := (StrictMono.orderIsoOfSurjective (inscribedLiftedAngle u_PL) hStrictMono hSurj).toHomeomorph
    let σ : ℝ → ℝ := e.symm
    have hσ_cont : Continuous σ := e.continuous_symm
    have hσ_right : ∀ θ : ℝ, inscribedLiftedAngle u_PL (σ θ) = θ := e.apply_symm_apply
    have hσ_per : ∀ θ : ℝ, σ (θ + 2 * Real.pi) = σ θ + 2 * Real.pi := by
      intro θ
      apply hStrictMono.injective
      rw [hσ_right, hPer, hσ_right]
    let ξ_PL : ℝ → ℝ × ℝ := fun θ => (torusRho (u_PL (σ θ)) - 1, u_PL (σ θ) 2)
    refine ⟨ξ_PL, ?_, ?_, fun θ => hBounds (σ θ), ?_⟩
    · refine Continuous.prodMk ?_ (hz_cont.comp hσ_cont)
      exact ((Real.continuous_sqrt.comp ((hx_cont.pow 2).add (hy_cont.pow 2))).comp hσ_cont).sub
        continuous_const
    · intro θ
      dsimp only [ξ_PL]
      rw [hσ_per, show u_PL (σ θ + 2 * Real.pi) = u_PL (σ θ) from huPL_per (σ θ)]
    · have hPt : ∀ θ : ℝ, torusSectionPoint ξ_PL θ = u_PL (σ θ) := by
        intro θ
        obtain ⟨hcos, hsin⟩ := hTrig (σ θ)
        rw [hσ_right] at hcos hsin
        ext j
        fin_cases j
        · simp [torusSectionPoint, ξ_PL, BraidClosure.mkR3, hcos]
        · simp [torusSectionPoint, ξ_PL, BraidClosure.mkR3, hsin]
        · simp [torusSectionPoint, ξ_PL, BraidClosure.mkR3]
      have hSecRange : torusSectionSet ξ_PL = Set.range u_PL := by
        unfold torusSectionSet
        rw [show torusSectionPoint ξ_PL = u_PL ∘ σ from funext hPt]
        exact e.symm.surjective.range_comp u_PL
      unfold PLKnot.image
      rw [hImg_eq, hSecRange, ← Set.range_comp']
      congr 1
      funext t
      exact (Φ.right_inv (hcPL_targ t)).symm
  · intro γ hγ_sm hγ_per hγ_prox hγ_vel
    obtain ⟨huSm_sm, hγ_targ, huSm_per, huSm_prox, huSm_deriv⟩ :=
      hSm_pull γ hγ_sm hγ_per hγ_prox hγ_vel
    let u_sm : ℝ → R3 := fun t => Φ.symm (γ t)
    obtain ⟨hA, hRho_lb, hBounds, hPer, hTrig, hDeriv⟩ := hLiftedProps u_sm huSm_per huSm_prox
    have hx_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => u_sm t 0) := (inscribedProjR3 0).contDiff.comp huSm_sm
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => u_sm t 1) := (inscribedProjR3 1).contDiff.comp huSm_sm
    have hz_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => u_sm t 2) := (inscribedProjR3 2).contDiff.comp huSm_sm
    have hθ_sm : ContDiff ℝ (⊤ : ℕ∞) (inscribedLiftedAngle u_sm) := by
      unfold inscribedLiftedAngle
      refine contDiff_id.add (Real.contDiff_arctan.comp ?_)
      exact (((hx_sm.neg.mul Real.contDiff_sin).add (hy_sm.mul Real.contDiff_cos)).div
        ((hx_sm.mul Real.contDiff_cos).add (hy_sm.mul Real.contDiff_sin))
        (fun t => by linarith [hA t]))
    have hu_diff : Differentiable ℝ u_sm := huSm_sm.differentiable (by decide)
    let θ' : ℝ → ℝ := fun t =>
      (u_sm t 0 * deriv u_sm t 1 - u_sm t 1 * deriv u_sm t 0) / (u_sm t 0 ^ 2 + u_sm t 1 ^ 2)
    have hθ_hd : ∀ t : ℝ, HasDerivAt (inscribedLiftedAngle u_sm) (θ' t) t :=
      fun t => (hDeriv t (hu_diff t) (huSm_deriv t)).1
    have hθ_pos : ∀ t : ℝ, 0 < θ' t :=
      fun t => (hDeriv t (hu_diff t) (huSm_deriv t)).2
    have hStrictMono : StrictMono (inscribedLiftedAngle u_sm) :=
      strictMono_of_hasDerivAt_pos hθ_hd hθ_pos
    have hSurj : Function.Surjective (inscribedLiftedAngle u_sm) :=
      hSurjTwoPi (inscribedLiftedAngle u_sm) hθ_sm.continuous hPer
    let e := (StrictMono.orderIsoOfSurjective (inscribedLiftedAngle u_sm) hStrictMono hSurj).toHomeomorph
    let σ : ℝ → ℝ := e.symm
    have hσ_sm : ContDiff ℝ (⊤ : ℕ∞) σ :=
      e.contDiff_symm_deriv (fun t => (hθ_pos t).ne') hθ_hd hθ_sm
    have hσ_right : ∀ θ : ℝ, inscribedLiftedAngle u_sm (σ θ) = θ := e.apply_symm_apply
    have hσ_per : ∀ θ : ℝ, σ (θ + 2 * Real.pi) = σ θ + 2 * Real.pi := by
      intro θ
      apply hStrictMono.injective
      rw [hσ_right, hPer, hσ_right]
    have hRho_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => torusRho (u_sm t)) := by
      rw [contDiff_iff_contDiffAt]
      intro t
      unfold torusRho
      have hsq_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s => u_sm s 0 ^ 2 + u_sm s 1 ^ 2) :=
        (hx_sm.pow 2).add (hy_sm.pow 2)
      have hsq_pos : u_sm t 0 ^ 2 + u_sm t 1 ^ 2 ≠ 0 := by
        have : 0 < torusRho (u_sm t) := by linarith [hRho_lb t]
        unfold torusRho at this
        intro h0
        rw [h0, Real.sqrt_zero] at this
        exact lt_irrefl 0 this
      exact (hsq_sm.contDiffAt).sqrt hsq_pos
    let ξ_sm : ℝ → ℝ × ℝ := fun θ => (torusRho (u_sm (σ θ)) - 1, u_sm (σ θ) 2)
    refine ⟨ξ_sm, ((hRho_sm.comp hσ_sm).sub contDiff_const).prodMk (hz_sm.comp hσ_sm),
      ?_, fun θ => hBounds (σ θ), ?_⟩
    · intro θ
      dsimp only [ξ_sm]
      rw [hσ_per, show u_sm (σ θ + 2 * Real.pi) = u_sm (σ θ) from huSm_per (σ θ)]
    · have hPt : ∀ θ : ℝ, torusSectionPoint ξ_sm θ = u_sm (σ θ) := by
        intro θ
        obtain ⟨hcos, hsin⟩ := hTrig (σ θ)
        rw [hσ_right] at hcos hsin
        ext j
        fin_cases j
        · simp [torusSectionPoint, ξ_sm, BraidClosure.mkR3, hcos]
        · simp [torusSectionPoint, ξ_sm, BraidClosure.mkR3, hsin]
        · simp [torusSectionPoint, ξ_sm, BraidClosure.mkR3]
      have hSecRange : torusSectionSet ξ_sm = Set.range u_sm := by
        unfold torusSectionSet
        rw [show torusSectionPoint ξ_sm = u_sm ∘ σ from funext hPt]
        exact e.symm.surjective.range_comp u_sm
      rw [hSecRange, ← Set.range_comp']
      congr 1
      funext t
      exact (Φ.right_inv (hγ_targ t)).symm


theorem smooth_knot_isotopic_to_rounded_polygon (K : Knot) :
    ∃ P : PLKnot, ∃ ε : ℝ, ∃ K_ε : Knot,
      P.IsSimple ∧
      ValidRoundingRadius P.vertices ε ∧
      K_ε.curve = smoothCornerRound P.vertices ε ∧
      SmoothlyAmbIsotopicSet (Set.range K.curve) (Set.range K_ε.curve) ∧
      Set.UnorientedTopAmbIsotopic (Set.range K.curve) P.image :=
by
  obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
    knot_solid_torus_tubular_nhd K
  have hCore_eq : Φ '' stdUnitCircle = Set.range K.curve := by
    unfold stdUnitCircle
    rw [← Set.range_comp']
    congr 1
    funext θ
    exact hΦ_core θ
  obtain ⟨δ_sec, hδ_pos, hSmoothIso, hTopIso⟩ :=
    solid_torus_section_isotopies r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff
  obtain ⟨P, hSimple, hValid, ⟨ξ_PL, hξPL_cont, hξPL_per, hξPL_bound, hP_img⟩, hGammaSec⟩ :=
    inscribed_polygon_valid_and_sections K r₀ Φ δ_sec hr₀_pos hr₀_le hΦ_src hΦ_diff
      hΦ_symm_diff hΦ_core hδ_pos
  obtain ⟨⟨K_ε, hK_ε_curve⟩, hProx, hVel⟩ :=
    rounded_polygon_is_knot P (1 / 4 : ℝ) hSimple hValid
  have hProx' : ∀ k : ℤ, ∀ t : ℝ,
      |(P.vertices.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
      ‖K_ε.curve t - plCurve P.vertices (k : ℝ)‖ ≤
        (1 / 2) * max ‖plCurve P.vertices (k : ℝ) - plCurve P.vertices ((k : ℝ) - 1)‖
                      ‖plCurve P.vertices ((k : ℝ) + 1) - plCurve P.vertices (k : ℝ)‖ := by
    rw [hK_ε_curve]
    exact hProx
  have hVel' : ∀ k : ℤ, ∀ t : ℝ,
      |(P.vertices.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        deriv K_ε.curve t =
          ((P.vertices.length : ℝ) / (2 * Real.pi)) •
            ((1 - θ) • (plCurve P.vertices (k : ℝ) - plCurve P.vertices ((k : ℝ) - 1)) +
             θ • (plCurve P.vertices ((k : ℝ) + 1) - plCurve P.vertices (k : ℝ))) := by
    rw [hK_ε_curve]
    exact hVel
  obtain ⟨ξ_sm, hξsm_smooth, hξsm_per, hξsm_bound, hKε_img⟩ :=
    hGammaSec K_ε.curve K_ε.smooth K_ε.periodic hProx' hVel'
  have hSmooth : SmoothlyAmbIsotopicSet (Set.range K.curve) (Set.range K_ε.curve) := by
    rw [← hCore_eq, hKε_img]
    exact hSmoothIso ξ_sm hξsm_smooth hξsm_per hξsm_bound
  have hTop : Set.UnorientedTopAmbIsotopic (Set.range K.curve) P.image := by
    rw [← hCore_eq, hP_img]
    exact hTopIso ξ_PL hξPL_cont hξPL_per hξPL_bound
  exact ⟨P, (1 / 4 : ℝ), K_ε, hSimple, hValid, hK_ε_curve, hSmooth, hTop⟩


theorem planar_conway_simple_and_2d_clearance (hPlanarQ4 : planarConwayKnot.vertices = planarConwayQ4.map q4ToR3) :
    planarConwayKnot.IsSimple ∧
    ValidPlanar2DClearance planarConwayKnot.vertices (1 / 16 : ℝ) :=
by
  have hQlen : planarConwayQ4.length = 78 := by decide
  have hVlen : planarConwayKnot.vertices.length = 78 := by
    rw [hPlanarQ4, List.length_map, hQlen]
  have hVne : planarConwayKnot.vertices.length ≠ 0 := by omega
  have hVget : ∀ (idx : ℕ) (hidx : idx < planarConwayKnot.vertices.length),
      planarConwayKnot.vertices[idx]'hidx = q4ToR3 (planarConwayQ4.getD idx (0, 0, 0)) := by
    intro idx hidx
    have hidxQ : idx < planarConwayQ4.length := by omega
    rw [List.getD_eq_getElem planarConwayQ4 (0, 0, 0) hidxQ]
    revert hidx
    rw [hPlanarQ4]
    intro hidx
    exact List.getElem_map q4ToR3
  have hLin : ∀ (a b : ℝ) (u v : R3) (c : Fin 3),
      (a • u + b • v) c = a * u c + b * v c := by
    intro a b u v c
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hR3_ext : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    apply PiLp.ext
    intro c
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
  have hq4_0 : ∀ q : ℤ × ℤ × ℤ, (q4ToR3 q) 0 = (q.1 : ℝ) / 4 := fun _ => rfl
  have hq4_1 : ∀ q : ℤ × ℤ × ℤ, (q4ToR3 q) 1 = (q.2.1 : ℝ) / 4 := fun _ => rfl
  have hq4_2 : ∀ q : ℤ × ℤ × ℤ, (q4ToR3 q) 2 = (q.2.2 : ℝ) / 4 := fun _ => rfl
  have hPlAt : ∀ (i : ℕ) (α : ℝ), i < 78 → 0 ≤ α → α < 1 →
      plCurve planarConwayKnot.vertices ((i : ℝ) + α) =
        (1 - α) • q4ToR3 (planarConwayQ4.getD i (0, 0, 0)) +
          α • q4ToR3 (planarConwayQ4.getD ((i + 1) % 78) (0, 0, 0)) := by
    intro i α hi hα0 hα1
    have hiR0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hiR77 : (i : ℝ) ≤ 77 := by exact_mod_cast (by omega : i ≤ 77)
    have hfl1 : Int.floor (((i : ℝ) + α) / (planarConwayKnot.vertices.length : ℝ)) = 0 := by
      rw [hVlen]; push_cast
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hs : ((i : ℝ) + α) - (planarConwayKnot.vertices.length : ℝ) *
        (Int.floor (((i : ℝ) + α) / (planarConwayKnot.vertices.length : ℝ)) : ℝ) = (i : ℝ) + α := by
      rw [hfl1]; ring
    have hfl2 : Int.floor ((i : ℝ) + α) = (i : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    unfold plCurve
    simp only [hVne, ↓reduceDIte]
    rw [hVget, hVget, hs, hfl2, Int.toNat_natCast, add_sub_cancel_left, hVlen, Nat.mod_eq_of_lt hi]
  have hPlNeg0 : plCurve planarConwayKnot.vertices (((0 : ℕ) : ℝ) - 1 / 16) =
      (1 - (15 / 16 : ℝ)) • q4ToR3 (planarConwayQ4.getD 77 (0, 0, 0)) +
        (15 / 16 : ℝ) • q4ToR3 (planarConwayQ4.getD 0 (0, 0, 0)) := by
    have hfl1 : Int.floor ((((0 : ℕ) : ℝ) - 1 / 16) / (planarConwayKnot.vertices.length : ℝ)) = -1 := by
      rw [hVlen]; push_cast
      rw [Int.floor_eq_iff]; norm_num
    have hs : (((0 : ℕ) : ℝ) - 1 / 16) - (planarConwayKnot.vertices.length : ℝ) *
        (Int.floor ((((0 : ℕ) : ℝ) - 1 / 16) / (planarConwayKnot.vertices.length : ℝ)) : ℝ) = 1247 / 16 := by
      rw [hfl1, hVlen]; norm_num
    have hfl2 : Int.floor (1247 / 16 : ℝ) = 77 := by
      rw [Int.floor_eq_iff]; norm_num
    have hto : (77 : ℤ).toNat = 77 := rfl
    have hm1 : 77 % 78 = 77 := rfl
    have hm2 : (77 + 1) % 78 = 0 := rfl
    have hsub : (1247 / 16 : ℝ) - ((77 : ℕ) : ℝ) = 15 / 16 := by norm_num
    unfold plCurve
    simp only [hVne, ↓reduceDIte]
    rw [hVget, hVget, hs, hfl2, hVlen, hto, hm1, hm2, hsub]
  have hPlIco : ∀ s ∈ Set.Ico (0 : ℝ) (planarConwayKnot.vertices.length : ℝ),
      ∃ i : ℕ, ∃ α : ℝ, i < 78 ∧ 0 ≤ α ∧ α < 1 ∧ s = (i : ℝ) + α ∧
        plCurve planarConwayKnot.vertices s =
          (1 - α) • q4ToR3 (planarConwayQ4.getD i (0, 0, 0)) +
            α • q4ToR3 (planarConwayQ4.getD ((i + 1) % 78) (0, 0, 0)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs78 : s < 78 := by have := hs.2; rw [hVlen] at this; exact_mod_cast this
    let m : ℤ := Int.floor s
    let i : ℕ := m.toNat
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hs0
    have hm78 : m < 78 := Int.floor_lt.mpr (by push_cast; linarith)
    have him : (i : ℤ) = m := Int.toNat_of_nonneg hm0
    have hi78 : i < 78 := by omega
    have hiR : (i : ℝ) = (m : ℝ) := by exact_mod_cast him
    let α : ℝ := s - (i : ℝ)
    have hα0 : 0 ≤ α := by
      have := Int.floor_le s
      dsimp only [α]; linarith
    have hα1 : α < 1 := by
      have := Int.lt_floor_add_one s
      dsimp only [α]; linarith
    have hs_eq : s = (i : ℝ) + α := by dsimp only [α]; ring
    refine ⟨i, α, hi78, hα0, hα1, hs_eq, ?_⟩
    rw [hs_eq]
    exact hPlAt i α hi78 hα0 hα1
  
  let covecs4 : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]
  let covecs8 : List (ℤ × ℤ) :=
    [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)]
  let covecs12 : List (ℤ × ℤ) :=
    [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1),
     (1, 2), (-1, -2), (1, -2), (-1, 2)]
  have hLocal : (List.range 78).all (fun k =>
      let p := planarConwayQ4.getD k (0, 0, 0)
      let q := planarConwayQ4.getD ((k + 1) % 78) (0, 0, 0)
      let r := planarConwayQ4.getD ((k + 2) % 78) (0, 0, 0)
      let dx1 := q.1 - p.1
      let dy1 := q.2.1 - p.2.1
      let dx2 := r.1 - q.1
      let dy2 := r.2.1 - q.2.1
      decide (0 < dx1 * dx1 + dy1 * dy1) &&
      (decide (dx1 * dy2 - dy1 * dx2 ≠ 0) || decide (0 < dx1 * dx2 + dy1 * dy2))) = true := by
    decide
  let fEdge : ℕ → ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := fun i =>
    (i, planarConwayQ4.getD i (0, 0, 0), planarConwayQ4.getD ((i + 1) % 78) (0, 0, 0))
  let edges := (List.range 78).map fEdge
  have hNonAdj : edges.all (fun e1 => edges.all (fun e2 =>
      if decide (e1.1 < e2.1 ∧ (e1.1 + 1) % 78 ≠ e2.1 ∧ (e2.1 + 1) % 78 ≠ e1.1) then
        covecs12.any (fun L =>
          decide (max (L.1 * e1.2.1.1 + L.2 * e1.2.1.2.1) (L.1 * e1.2.2.1 + L.2 * e1.2.2.2.1) <
                  min (L.1 * e2.2.1.1 + L.2 * e2.2.1.2.1) (L.1 * e2.2.2.1 + L.2 * e2.2.2.2.1))) ||
        decide (e1.2.1.2.2 = 0 ∧ e1.2.2.2.2 = 0 ∧ e2.2.1.2.2 = 4 ∧ e2.2.2.2.2 = 4) ||
        decide (e1.2.1.2.2 = 4 ∧ e1.2.2.2.2 = 4 ∧ e2.2.1.2.2 = 0 ∧ e2.2.2.2.2 = 0)
      else true)) = true := by
    decide
  
  have hAdjContra : ∀ (A B C : ℤ × ℤ × ℤ) (γ δ : ℝ),
      0 < (B.1 - A.1) * (B.1 - A.1) + (B.2.1 - A.2.1) * (B.2.1 - A.2.1) →
      ((B.1 - A.1) * (C.2.1 - B.2.1) - (B.2.1 - A.2.1) * (C.1 - B.1) ≠ 0 ∨
       0 < (B.1 - A.1) * (C.1 - B.1) + (B.2.1 - A.2.1) * (C.2.1 - B.2.1)) →
      γ < 1 → 0 ≤ δ →
      (1 - γ) * (A.1 : ℝ) + γ * (B.1 : ℝ) = (1 - δ) * (B.1 : ℝ) + δ * (C.1 : ℝ) →
      (1 - γ) * (A.2.1 : ℝ) + γ * (B.2.1 : ℝ) = (1 - δ) * (B.2.1 : ℝ) + δ * (C.2.1 : ℝ) →
      False := by
    intro A B C γ δ hlen2 hturn hγ1 hδ0 hx hy
    let dx1 : ℝ := (B.1 : ℝ) - (A.1 : ℝ)
    let dy1 : ℝ := (B.2.1 : ℝ) - (A.2.1 : ℝ)
    let dx2 : ℝ := (C.1 : ℝ) - (B.1 : ℝ)
    let dy2 : ℝ := (C.2.1 : ℝ) - (B.2.1 : ℝ)
    have hlenR : 0 < dx1 * dx1 + dy1 * dy1 := by
      dsimp only [dx1, dy1]
      exact_mod_cast hlen2
    have hx' : (1 - γ) * dx1 + δ * dx2 = 0 := by dsimp only [dx1, dx2]; linarith
    have hy' : (1 - γ) * dy1 + δ * dy2 = 0 := by dsimp only [dy1, dy2]; linarith
    by_cases hδz : δ = 0
    · subst hδz
      have hsq : (1 - γ) ^ 2 * (dx1 * dx1 + dy1 * dy1) = 0 := by
        have hx0 : (1 - γ) * dx1 = 0 := by linarith
        have hy0 : (1 - γ) * dy1 = 0 := by linarith
        calc (1 - γ) ^ 2 * (dx1 * dx1 + dy1 * dy1)
            = ((1 - γ) * dx1) * ((1 - γ) * dx1) + ((1 - γ) * dy1) * ((1 - γ) * dy1) := by ring
          _ = 0 := by rw [hx0, hy0]; ring
      have h1γ : 0 < (1 - γ) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
      have hcross0 : dx1 * dy2 - dy1 * dx2 = 0 := by
        have hprod : ((1 - γ) * δ) * (dx1 * dy2 - dy1 * dx2) = 0 := by
          calc ((1 - γ) * δ) * (dx1 * dy2 - dy1 * dx2)
              = ((1 - γ) * dx1 + δ * dx2) * (δ * dy2) -
                ((1 - γ) * dy1 + δ * dy2) * (δ * dx2) := by ring
            _ = 0 := by rw [hx', hy']; ring
        have hpos : 0 < (1 - γ) * δ := mul_pos (by linarith) hδpos
        nlinarith
      rcases hturn with hcrossZ | hdotZ
      · apply hcrossZ
        have hcrossCast :
            (((B.1 - A.1) * (C.2.1 - B.2.1) - (B.2.1 - A.2.1) * (C.1 - B.1) : ℤ) : ℝ) = 0 := by
          push_cast
          simpa only [dx1, dy1, dx2, dy2] using hcross0
        exact_mod_cast hcrossCast
      · have hdotR : 0 < dx1 * dx2 + dy1 * dy2 := by
          dsimp only [dx1, dy1, dx2, dy2]
          exact_mod_cast hdotZ
        have hsum : δ * (dx1 * dx2 + dy1 * dy2) + (1 - γ) * (dx1 * dx1 + dy1 * dy1) = 0 := by
          calc δ * (dx1 * dx2 + dy1 * dy2) + (1 - γ) * (dx1 * dx1 + dy1 * dy1)
              = dx1 * ((1 - γ) * dx1 + δ * dx2) + dy1 * ((1 - γ) * dy1 + δ * dy2) := by ring
            _ = 0 := by rw [hx', hy']; ring
        have hp1 : 0 < δ * (dx1 * dx2 + dy1 * dy2) := mul_pos hδpos hdotR
        have hp2 : 0 < (1 - γ) * (dx1 * dx1 + dy1 * dy1) := mul_pos (by linarith) hlenR
        linarith
  
  have hSimpleLe : ∀ (i j : ℕ) (α β : ℝ),
      i < 78 → j < 78 → i ≤ j →
      0 ≤ α → α < 1 → 0 ≤ β → β < 1 →
      (1 - α) • q4ToR3 (planarConwayQ4.getD i (0, 0, 0)) +
          α • q4ToR3 (planarConwayQ4.getD ((i + 1) % 78) (0, 0, 0)) =
        (1 - β) • q4ToR3 (planarConwayQ4.getD j (0, 0, 0)) +
          β • q4ToR3 (planarConwayQ4.getD ((j + 1) % 78) (0, 0, 0)) →
      i = j ∧ α = β := by
    intro i j α β hi hj hle hα0 hα1 hβ0 hβ1 hEq
    let Pi := planarConwayQ4.getD i (0, 0, 0)
    let Qi := planarConwayQ4.getD ((i + 1) % 78) (0, 0, 0)
    let Pj := planarConwayQ4.getD j (0, 0, 0)
    let Qj := planarConwayQ4.getD ((j + 1) % 78) (0, 0, 0)
    have hx : (1 - α) * (Pi.1 : ℝ) + α * (Qi.1 : ℝ) =
        (1 - β) * (Pj.1 : ℝ) + β * (Qj.1 : ℝ) := by
      have h0 := congrArg (fun v : R3 => v 0) hEq
      simp only [hLin, hq4_0] at h0
      dsimp only [Pi, Qi, Pj, Qj]; linarith
    have hy : (1 - α) * (Pi.2.1 : ℝ) + α * (Qi.2.1 : ℝ) =
        (1 - β) * (Pj.2.1 : ℝ) + β * (Qj.2.1 : ℝ) := by
      have h1 := congrArg (fun v : R3 => v 1) hEq
      simp only [hLin, hq4_1] at h1
      dsimp only [Pi, Qi, Pj, Qj]; linarith
    have hz : (1 - α) * (Pi.2.2 : ℝ) + α * (Qi.2.2 : ℝ) =
        (1 - β) * (Pj.2.2 : ℝ) + β * (Qj.2.2 : ℝ) := by
      have h2 := congrArg (fun v : R3 => v 2) hEq
      simp only [hLin, hq4_2] at h2
      dsimp only [Pi, Qi, Pj, Qj]; linarith
    by_cases hij_eq : i = j
    · subst hij_eq
      refine ⟨rfl, ?_⟩
      have hloc_i := (List.all_eq_true.mp hLocal) i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hloc_i
      have hlenR : 0 < ((Qi.1 : ℝ) - (Pi.1 : ℝ)) * ((Qi.1 : ℝ) - (Pi.1 : ℝ)) +
          ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) := by
        dsimp only [Pi, Qi]
        exact_mod_cast hloc_i.1
      have hdx : (α - β) * ((Qi.1 : ℝ) - (Pi.1 : ℝ)) = 0 := by dsimp only [Pi, Qi, Pj, Qj] at hx ⊢; linarith
      have hdy : (α - β) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) = 0 := by dsimp only [Pi, Qi, Pj, Qj] at hy ⊢; linarith
      have hsq : (α - β) ^ 2 * (((Qi.1 : ℝ) - (Pi.1 : ℝ)) * ((Qi.1 : ℝ) - (Pi.1 : ℝ)) +
          ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ))) = 0 := by
        calc (α - β) ^ 2 * (((Qi.1 : ℝ) - (Pi.1 : ℝ)) * ((Qi.1 : ℝ) - (Pi.1 : ℝ)) +
              ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ)))
            = ((α - β) * ((Qi.1 : ℝ) - (Pi.1 : ℝ))) * ((α - β) * ((Qi.1 : ℝ) - (Pi.1 : ℝ))) +
              ((α - β) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ))) * ((α - β) * ((Qi.2.1 : ℝ) - (Pi.2.1 : ℝ))) := by ring
          _ = 0 := by rw [hdx, hdy]; ring
      have hab0 : (α - β) ^ 2 ≤ 0 := by nlinarith
      have hab_sq : (α - β) ^ 2 = 0 := le_antisymm hab0 (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hab_sq]
    · exfalso
      have hij_lt : i < j := lt_of_le_of_ne hle hij_eq
      by_cases hj_succ : j = i + 1
      · subst hj_succ
        have hloc_i := (List.all_eq_true.mp hLocal) i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hloc_i
        have hm1 : (i + 1) % 78 = i + 1 := Nat.mod_eq_of_lt hj
        have hQi : Qi = Pj := by dsimp only [Qi, Pj]; rw [hm1]
        rw [← hQi] at hx hy
        exact hAdjContra Pi Qi Qj α β hloc_i.1 hloc_i.2 hα1 hβ0 hx hy
      · by_cases hwrap : i = 0 ∧ j = 77
        · rcases hwrap with ⟨rfl, rfl⟩
          have h77 : 77 < 78 := by decide
          have hloc_77 := (List.all_eq_true.mp hLocal) 77 (List.mem_range.mpr h77)
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hloc_77
          exact hAdjContra Pj Qj Qi β α hloc_77.1 hloc_77.2 hβ1 hα0 hx.symm hy.symm
        · have hmod1 : (i + 1) % 78 ≠ j := by omega
          have hmod2 : (j + 1) % 78 ≠ i := by omega
          have he1 : fEdge i ∈ edges := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
          have he2 : fEdge j ∈ edges := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
          have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp hNonAdj) (fEdge i) he1)) (fEdge j) he2
          dsimp only [fEdge] at hpair
          have hcond : decide (i < j ∧ (i + 1) % 78 ≠ j ∧ (j + 1) % 78 ≠ i) = true :=
            decide_eq_true ⟨hij_lt, hmod1, hmod2⟩
          simp only [hcond, ↓reduceIte] at hpair
          simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hpair
          rcases hpair with (⟨L, _, hL⟩ | ⟨hz1, hz2, hz3, hz4⟩) | ⟨hz1, hz2, hz3, hz4⟩
          · let m : ℤ := max (L.1 * Pi.1 + L.2 * Pi.2.1) (L.1 * Qi.1 + L.2 * Qi.2.1)
            have hu1Z : L.1 * Pi.1 + L.2 * Pi.2.1 ≤ m := le_max_left _ _
            have hu2Z : L.1 * Qi.1 + L.2 * Qi.2.1 ≤ m := le_max_right _ _
            have hL' : m < min (L.1 * Pj.1 + L.2 * Pj.2.1) (L.1 * Qj.1 + L.2 * Qj.2.1) := hL
            have hv1Z : m + 1 ≤ L.1 * Pj.1 + L.2 * Pj.2.1 := by omega
            have hv2Z : m + 1 ≤ L.1 * Qj.1 + L.2 * Qj.2.1 := by omega
            have hu1 : (L.1 : ℝ) * (Pi.1 : ℝ) + (L.2 : ℝ) * (Pi.2.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu1Z
            have hu2 : (L.1 : ℝ) * (Qi.1 : ℝ) + (L.2 : ℝ) * (Qi.2.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu2Z
            have hv1 : (m : ℝ) + 1 ≤ (L.1 : ℝ) * (Pj.1 : ℝ) + (L.2 : ℝ) * (Pj.2.1 : ℝ) := by exact_mod_cast hv1Z
            have hv2 : (m : ℝ) + 1 ≤ (L.1 : ℝ) * (Qj.1 : ℝ) + (L.2 : ℝ) * (Qj.2.1 : ℝ) := by exact_mod_cast hv2Z
            have heqL :
                (1 - α) * ((L.1 : ℝ) * (Pi.1 : ℝ) + (L.2 : ℝ) * (Pi.2.1 : ℝ)) +
                  α * ((L.1 : ℝ) * (Qi.1 : ℝ) + (L.2 : ℝ) * (Qi.2.1 : ℝ)) =
                (1 - β) * ((L.1 : ℝ) * (Pj.1 : ℝ) + (L.2 : ℝ) * (Pj.2.1 : ℝ)) +
                  β * ((L.1 : ℝ) * (Qj.1 : ℝ) + (L.2 : ℝ) * (Qj.2.1 : ℝ)) := by
              calc (1 - α) * ((L.1 : ℝ) * (Pi.1 : ℝ) + (L.2 : ℝ) * (Pi.2.1 : ℝ)) +
                    α * ((L.1 : ℝ) * (Qi.1 : ℝ) + (L.2 : ℝ) * (Qi.2.1 : ℝ))
                  = (L.1 : ℝ) * ((1 - α) * (Pi.1 : ℝ) + α * (Qi.1 : ℝ)) +
                    (L.2 : ℝ) * ((1 - α) * (Pi.2.1 : ℝ) + α * (Qi.2.1 : ℝ)) := by ring
                _ = (L.1 : ℝ) * ((1 - β) * (Pj.1 : ℝ) + β * (Qj.1 : ℝ)) +
                    (L.2 : ℝ) * ((1 - β) * (Pj.2.1 : ℝ) + β * (Qj.2.1 : ℝ)) := by rw [hx, hy]
                _ = (1 - β) * ((L.1 : ℝ) * (Pj.1 : ℝ) + (L.2 : ℝ) * (Pj.2.1 : ℝ)) +
                    β * ((L.1 : ℝ) * (Qj.1 : ℝ) + (L.2 : ℝ) * (Qj.2.1 : ℝ)) := by ring
            have h1 : (1 - α) * ((L.1 : ℝ) * (Pi.1 : ℝ) + (L.2 : ℝ) * (Pi.2.1 : ℝ)) ≤ (1 - α) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hu1 (by linarith)
            have h2 : α * ((L.1 : ℝ) * (Qi.1 : ℝ) + (L.2 : ℝ) * (Qi.2.1 : ℝ)) ≤ α * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hu2 hα0
            have hlhs : (1 - α) * ((L.1 : ℝ) * (Pi.1 : ℝ) + (L.2 : ℝ) * (Pi.2.1 : ℝ)) +
                α * ((L.1 : ℝ) * (Qi.1 : ℝ) + (L.2 : ℝ) * (Qi.2.1 : ℝ)) ≤ (m : ℝ) :=
              calc (1 - α) * ((L.1 : ℝ) * (Pi.1 : ℝ) + (L.2 : ℝ) * (Pi.2.1 : ℝ)) +
                    α * ((L.1 : ℝ) * (Qi.1 : ℝ) + (L.2 : ℝ) * (Qi.2.1 : ℝ))
                  ≤ (1 - α) * (m : ℝ) + α * (m : ℝ) := add_le_add h1 h2
                _ = (m : ℝ) := by ring
            have h3 : (1 - β) * ((m : ℝ) + 1) ≤ (1 - β) * ((L.1 : ℝ) * (Pj.1 : ℝ) + (L.2 : ℝ) * (Pj.2.1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hv1 (by linarith)
            have h4 : β * ((m : ℝ) + 1) ≤ β * ((L.1 : ℝ) * (Qj.1 : ℝ) + (L.2 : ℝ) * (Qj.2.1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hv2 hβ0
            have hrhs : (m : ℝ) + 1 ≤
                (1 - β) * ((L.1 : ℝ) * (Pj.1 : ℝ) + (L.2 : ℝ) * (Pj.2.1 : ℝ)) +
                β * ((L.1 : ℝ) * (Qj.1 : ℝ) + (L.2 : ℝ) * (Qj.2.1 : ℝ)) :=
              calc (m : ℝ) + 1 = (1 - β) * ((m : ℝ) + 1) + β * ((m : ℝ) + 1) := by ring
                _ ≤ (1 - β) * ((L.1 : ℝ) * (Pj.1 : ℝ) + (L.2 : ℝ) * (Pj.2.1 : ℝ)) +
                    β * ((L.1 : ℝ) * (Qj.1 : ℝ) + (L.2 : ℝ) * (Qj.2.1 : ℝ)) := add_le_add h3 h4
            linarith
          · have hz' : (1 - α) * ((0 : ℤ) : ℝ) + α * ((0 : ℤ) : ℝ) =
                (1 - β) * ((4 : ℤ) : ℝ) + β * ((4 : ℤ) : ℝ) := by
              dsimp only [Pi, Qi, Pj, Qj] at hz
              rw [hz1, hz2, hz3, hz4] at hz
              exact hz
            push_cast at hz'
            linarith
          · have hz' : (1 - α) * ((4 : ℤ) : ℝ) + α * ((4 : ℤ) : ℝ) =
                (1 - β) * ((0 : ℤ) : ℝ) + β * ((0 : ℤ) : ℝ) := by
              dsimp only [Pi, Qi, Pj, Qj] at hz
              rw [hz1, hz2, hz3, hz4] at hz
              exact hz
            push_cast at hz'
            linarith
  have hIsSimple : planarConwayKnot.IsSimple := by
    intro s t hs ht hEq
    obtain ⟨i, α, hi, hα0, hα1, hs_eq, hps⟩ := hPlIco s hs
    obtain ⟨j, β, hj, hβ0, hβ1, ht_eq, hpt⟩ := hPlIco t ht
    rw [hps, hpt] at hEq
    rcases Nat.le_total i j with hle | hle
    · obtain ⟨rfl, rfl⟩ := hSimpleLe i j α β hi hj hle hα0 hα1 hβ0 hβ1 hEq
      rw [hs_eq, ht_eq]
    · obtain ⟨rfl, rfl⟩ := hSimpleLe j i β α hj hi hle hβ0 hβ1 hα0 hα1 hEq.symm
      rw [hs_eq, ht_eq]
  
  let q64ToR3 : ℤ × ℤ × ℤ → R3 := fun q =>
    BraidClosure.mkR3 ((q.1 : ℝ) / 64) ((q.2.1 : ℝ) / 64) ((q.2.2 : ℝ) / 64)
  have hq64_0 : ∀ q : ℤ × ℤ × ℤ, (q64ToR3 q) 0 = (q.1 : ℝ) / 64 := fun _ => rfl
  have hq64_1 : ∀ q : ℤ × ℤ × ℤ, (q64ToR3 q) 1 = (q.2.1 : ℝ) / 64 := fun _ => rfl
  have hq64_2 : ∀ q : ℤ × ℤ × ℤ, (q64ToR3 q) 2 = (q.2.2 : ℝ) / 64 := fun _ => rfl
  let cornerIn : ℕ → ℤ × ℤ × ℤ := fun k =>
    let a := planarConwayQ4.getD k (0, 0, 0)
    let b := planarConwayQ4.getD ((k + 77) % 78) (0, 0, 0)
    (15 * a.1 + b.1, 15 * a.2.1 + b.2.1, 15 * a.2.2 + b.2.2)
  let cornerMid : ℕ → ℤ × ℤ × ℤ := fun k =>
    let a := planarConwayQ4.getD k (0, 0, 0)
    (16 * a.1, 16 * a.2.1, 16 * a.2.2)
  let cornerOut : ℕ → ℤ × ℤ × ℤ := fun k =>
    let a := planarConwayQ4.getD k (0, 0, 0)
    let b := planarConwayQ4.getD ((k + 1) % 78) (0, 0, 0)
    (15 * a.1 + b.1, 15 * a.2.1 + b.2.1, 15 * a.2.2 + b.2.2)
  let truncEnd : ℕ → ℤ × ℤ × ℤ := fun k =>
    let a := planarConwayQ4.getD k (0, 0, 0)
    let b := planarConwayQ4.getD ((k + 1) % 78) (0, 0, 0)
    (a.1 + 15 * b.1, a.2.1 + 15 * b.2.1, a.2.2 + 15 * b.2.2)
  let cornerHull : ℕ → Set R3 := fun k =>
    convexHull ℝ ({q64ToR3 (cornerIn k), q64ToR3 (cornerMid k), q64ToR3 (cornerOut k)} : Set R3)
  let truncHull : ℕ → Set R3 := fun j =>
    convexHull ℝ ({q64ToR3 (cornerOut j), q64ToR3 (truncEnd j)} : Set R3)
  have hCornerEq : ∀ k : Fin planarConwayKnot.vertices.length,
      cornerTri planarConwayKnot.vertices (1 / 16 : ℝ) k = cornerHull k.val := by
    intro k
    have hk78 : k.val < 78 := by have := k.isLt; omega
    have hpIn : plCurve planarConwayKnot.vertices ((k.val : ℝ) - 1 / 16) =
        q64ToR3 (cornerIn k.val) := by
      by_cases hkz : k.val = 0
      · rw [hkz, hPlNeg0]
        apply hR3_ext
        · rw [hLin, hq4_0, hq4_0, hq64_0]; dsimp only [cornerIn]; norm_num; ring
        · rw [hLin, hq4_1, hq4_1, hq64_1]; dsimp only [cornerIn]; norm_num; ring
        · rw [hLin, hq4_2, hq4_2, hq64_2]; dsimp only [cornerIn]; norm_num; ring
      · have hk1 : 1 ≤ k.val := by omega
        let r : ℕ := k.val - 1
        have hr78 : r < 78 := by omega
        have ht_eq : (k.val : ℝ) - 1 / 16 = (r : ℝ) + 15 / 16 := by
          have hkr : k.val = r + 1 := by omega
          rw [hkr]; push_cast; ring
        have hrmod1 : r = (k.val + 77) % 78 := by omega
        have hrmod2 : (r + 1) % 78 = k.val := by omega
        rw [ht_eq, hPlAt r (15 / 16) hr78 (by norm_num) (by norm_num), hrmod2, hrmod1]
        apply hR3_ext
        · rw [hLin, hq4_0, hq4_0, hq64_0]; dsimp only [cornerIn]; push_cast; ring
        · rw [hLin, hq4_1, hq4_1, hq64_1]; dsimp only [cornerIn]; push_cast; ring
        · rw [hLin, hq4_2, hq4_2, hq64_2]; dsimp only [cornerIn]; push_cast; ring
    have hpMid : planarConwayKnot.vertices[k.val]'k.isLt = q64ToR3 (cornerMid k.val) := by
      rw [hVget]
      apply hR3_ext
      · rw [hq4_0, hq64_0]; dsimp only [cornerMid]; push_cast; ring
      · rw [hq4_1, hq64_1]; dsimp only [cornerMid]; push_cast; ring
      · rw [hq4_2, hq64_2]; dsimp only [cornerMid]; push_cast; ring
    have hpOut : plCurve planarConwayKnot.vertices ((k.val : ℝ) + 1 / 16) =
        q64ToR3 (cornerOut k.val) := by
      rw [hPlAt k.val (1 / 16) hk78 (by norm_num) (by norm_num)]
      apply hR3_ext
      · rw [hLin, hq4_0, hq4_0, hq64_0]; dsimp only [cornerOut]; push_cast; ring
      · rw [hLin, hq4_1, hq4_1, hq64_1]; dsimp only [cornerOut]; push_cast; ring
      · rw [hLin, hq4_2, hq4_2, hq64_2]; dsimp only [cornerOut]; push_cast; ring
    unfold cornerTri
    rw [hpIn, hpMid, hpOut]
  have hTruncSub : ∀ j : Fin planarConwayKnot.vertices.length,
      truncSeg planarConwayKnot.vertices (1 / 16 : ℝ) j ⊆ truncHull j.val := by
    intro j
    have hj78 : j.val < 78 := by have := j.isLt; omega
    have hpOut : plCurve planarConwayKnot.vertices ((j.val : ℝ) + 1 / 16) =
        q64ToR3 (cornerOut j.val) := by
      rw [hPlAt j.val (1 / 16) hj78 (by norm_num) (by norm_num)]
      apply hR3_ext
      · rw [hLin, hq4_0, hq4_0, hq64_0]; dsimp only [cornerOut]; push_cast; ring
      · rw [hLin, hq4_1, hq4_1, hq64_1]; dsimp only [cornerOut]; push_cast; ring
      · rw [hLin, hq4_2, hq4_2, hq64_2]; dsimp only [cornerOut]; push_cast; ring
    have hpEnd : plCurve planarConwayKnot.vertices ((j.val : ℝ) + 1 - 1 / 16) =
        q64ToR3 (truncEnd j.val) := by
      have ht_eq : (j.val : ℝ) + 1 - 1 / 16 = (j.val : ℝ) + 15 / 16 := by ring
      rw [ht_eq, hPlAt j.val (15 / 16) hj78 (by norm_num) (by norm_num)]
      apply hR3_ext
      · rw [hLin, hq4_0, hq4_0, hq64_0]; dsimp only [truncEnd]; push_cast; ring
      · rw [hLin, hq4_1, hq4_1, hq64_1]; dsimp only [truncEnd]; push_cast; ring
      · rw [hLin, hq4_2, hq4_2, hq64_2]; dsimp only [truncEnd]; push_cast; ring
    unfold truncSeg
    rw [hpOut, hpEnd]
    exact segment_subset_convexHull (by simp) (by simp)
  have hHalfSep : ∀ (S₁ S₂ : Set R3) (L : ℤ × ℤ) (m : ℤ),
      (∀ x ∈ S₁, (L.1 : ℝ) * x 0 + (L.2 : ℝ) * x 1 ≤ (m : ℝ) / 64) →
      (∀ y ∈ S₂, ((m + 1 : ℤ) : ℝ) / 64 ≤ (L.1 : ℝ) * y 0 + (L.2 : ℝ) * y 1) →
      Disjoint (projXY '' convexHull ℝ S₁) (projXY '' convexHull ℝ S₂) := by
    intro S₁ S₂ L m hS₁ hS₂
    have hConv₁ : Convex ℝ {p : R3 | (L.1 : ℝ) * p 0 + (L.2 : ℝ) * p 1 ≤ (m : ℝ) / 64} := by
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      change (L.1 : ℝ) * (a • x + b • y) 0 + (L.2 : ℝ) * (a • x + b • y) 1 ≤ (m : ℝ) / 64
      rw [hLin a b x y 0, hLin a b x y 1]
      have hax : a * ((L.1 : ℝ) * x 0 + (L.2 : ℝ) * x 1) ≤ a * ((m : ℝ) / 64) :=
        mul_le_mul_of_nonneg_left hx ha.le
      have hby : b * ((L.1 : ℝ) * y 0 + (L.2 : ℝ) * y 1) ≤ b * ((m : ℝ) / 64) :=
        mul_le_mul_of_nonneg_left hy hb.le
      calc (L.1 : ℝ) * (a * x 0 + b * y 0) + (L.2 : ℝ) * (a * x 1 + b * y 1)
          = a * ((L.1 : ℝ) * x 0 + (L.2 : ℝ) * x 1) + b * ((L.1 : ℝ) * y 0 + (L.2 : ℝ) * y 1) := by ring
        _ ≤ a * ((m : ℝ) / 64) + b * ((m : ℝ) / 64) := add_le_add hax hby
        _ = (a + b) * ((m : ℝ) / 64) := by ring
        _ = (m : ℝ) / 64 := by rw [hab, one_mul]
    have hConv₂ : Convex ℝ {p : R3 | ((m + 1 : ℤ) : ℝ) / 64 ≤ (L.1 : ℝ) * p 0 + (L.2 : ℝ) * p 1} := by
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      change ((m + 1 : ℤ) : ℝ) / 64 ≤ (L.1 : ℝ) * (a • x + b • y) 0 + (L.2 : ℝ) * (a • x + b • y) 1
      rw [hLin a b x y 0, hLin a b x y 1]
      have hax : a * (((m + 1 : ℤ) : ℝ) / 64) ≤ a * ((L.1 : ℝ) * x 0 + (L.2 : ℝ) * x 1) :=
        mul_le_mul_of_nonneg_left hx ha.le
      have hby : b * (((m + 1 : ℤ) : ℝ) / 64) ≤ b * ((L.1 : ℝ) * y 0 + (L.2 : ℝ) * y 1) :=
        mul_le_mul_of_nonneg_left hy hb.le
      calc ((m + 1 : ℤ) : ℝ) / 64
          = (a + b) * (((m + 1 : ℤ) : ℝ) / 64) := by rw [hab, one_mul]
        _ = a * (((m + 1 : ℤ) : ℝ) / 64) + b * (((m + 1 : ℤ) : ℝ) / 64) := by ring
        _ ≤ a * ((L.1 : ℝ) * x 0 + (L.2 : ℝ) * x 1) + b * ((L.1 : ℝ) * y 0 + (L.2 : ℝ) * y 1) :=
            add_le_add hax hby
        _ = (L.1 : ℝ) * (a * x 0 + b * y 0) + (L.2 : ℝ) * (a * x 1 + b * y 1) := by ring
    have hSub₁ := convexHull_min hS₁ hConv₁
    have hSub₂ := convexHull_min hS₂ hConv₂
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hx' : (L.1 : ℝ) * x 0 + (L.2 : ℝ) * x 1 ≤ (m : ℝ) / 64 := hSub₁ hx
    have hy' : ((m + 1 : ℤ) : ℝ) / 64 ≤ (L.1 : ℝ) * y 0 + (L.2 : ℝ) * y 1 := hSub₂ hy
    dsimp only [projXY] at hxy
    rw [(Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2] at hy'
    push_cast at hy'
    linarith
  have hQ64DotLe : ∀ (L : ℤ × ℤ) (q : ℤ × ℤ × ℤ) (m : ℤ),
      L.1 * q.1 + L.2 * q.2.1 ≤ m →
      (L.1 : ℝ) * (q64ToR3 q) 0 + (L.2 : ℝ) * (q64ToR3 q) 1 ≤ (m : ℝ) / 64 := by
    intro L q m hle
    have hR : (((L.1 * q.1 + L.2 * q.2.1 : ℤ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hle
    push_cast at hR
    rw [hq64_0, hq64_1]
    linarith
  have hQ64DotGe : ∀ (L : ℤ × ℤ) (q : ℤ × ℤ × ℤ) (m : ℤ),
      m < L.1 * q.1 + L.2 * q.2.1 →
      ((m + 1 : ℤ) : ℝ) / 64 ≤ (L.1 : ℝ) * (q64ToR3 q) 0 + (L.2 : ℝ) * (q64ToR3 q) 1 := by
    intro L q m hlt
    have hle : m + 1 ≤ L.1 * q.1 + L.2 * q.2.1 := by omega
    have hR : ((m + 1 : ℤ) : ℝ) ≤ (((L.1 * q.1 + L.2 * q.2.1 : ℤ) : ℝ)) := by exact_mod_cast hle
    push_cast at hR ⊢
    rw [hq64_0, hq64_1]
    linarith
  let fCorner : ℕ → ℕ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) := fun k =>
    (k,
     ((cornerIn k).1, (cornerIn k).2.1),
     ((cornerMid k).1, (cornerMid k).2.1),
     ((cornerOut k).1, (cornerOut k).2.1))
  let fTrunc : ℕ → ℕ × (ℤ × ℤ) × (ℤ × ℤ) := fun j =>
    (j,
     ((cornerOut j).1, (cornerOut j).2.1),
     ((truncEnd j).1, (truncEnd j).2.1))
  let corners := (List.range 78).map fCorner
  let truncs := (List.range 78).map fTrunc
  have hCC : corners.all (fun c1 => corners.all (fun c2 =>
      if decide (c1.1 < c2.1) then
        covecs4.any (fun L =>
          let m := max (L.1 * c1.2.1.1 + L.2 * c1.2.1.2)
                       (max (L.1 * c1.2.2.1.1 + L.2 * c1.2.2.1.2)
                            (L.1 * c1.2.2.2.1 + L.2 * c1.2.2.2.2))
          decide (m < L.1 * c2.2.1.1 + L.2 * c2.2.1.2 ∧
                  m < L.1 * c2.2.2.1.1 + L.2 * c2.2.2.1.2 ∧
                  m < L.1 * c2.2.2.2.1 + L.2 * c2.2.2.2.2))
      else true)) = true := by
    decide
  have hCT : corners.all (fun c => truncs.all (fun s =>
      if decide (s.1 ≠ c.1 ∧ (s.1 + 1) % 78 ≠ c.1) then
        covecs8.any (fun L =>
          let m := max (L.1 * c.2.1.1 + L.2 * c.2.1.2)
                       (max (L.1 * c.2.2.1.1 + L.2 * c.2.2.1.2)
                            (L.1 * c.2.2.2.1 + L.2 * c.2.2.2.2))
          decide (m < L.1 * s.2.1.1 + L.2 * s.2.1.2 ∧
                  m < L.1 * s.2.2.1 + L.2 * s.2.2.2))
      else true)) = true := by
    decide
  have hCC_lt : ∀ i j : ℕ, i < 78 → j < 78 → i < j →
      Disjoint (projXY '' cornerHull i) (projXY '' cornerHull j) := by
    intro i j hi hj hij
    have hc1 : fCorner i ∈ corners := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hc2 : fCorner j ∈ corners := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp hCC) (fCorner i) hc1)) (fCorner j) hc2
    dsimp only [fCorner] at hpair
    have hcond : decide (i < j) = true := decide_eq_true hij
    simp only [hcond, ↓reduceIte] at hpair
    simp only [List.any_eq_true, decide_eq_true_eq] at hpair
    obtain ⟨L, _, hL1, hL2, hL3⟩ := hpair
    let m : ℤ := max (L.1 * (cornerIn i).1 + L.2 * (cornerIn i).2.1)
                     (max (L.1 * (cornerMid i).1 + L.2 * (cornerMid i).2.1)
                          (L.1 * (cornerOut i).1 + L.2 * (cornerOut i).2.1))
    apply hHalfSep _ _ L m
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hQ64DotLe L (cornerIn i) m (le_max_left _ _)
      · exact hQ64DotLe L (cornerMid i) m (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact hQ64DotLe L (cornerOut i) m (le_trans (le_max_right _ _) (le_max_right _ _))
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hQ64DotGe L (cornerIn j) m hL1
      · exact hQ64DotGe L (cornerMid j) m hL2
      · exact hQ64DotGe L (cornerOut j) m hL3
  refine ⟨hIsSimple, ?_, ?_⟩
  · intro i j hij
    have hi78 : i.val < 78 := by have := i.isLt; omega
    have hj78 : j.val < 78 := by have := j.isLt; omega
    rw [hCornerEq i, hCornerEq j]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hCC_lt i.val j.val hi78 hj78 hlt
    · exact (hCC_lt j.val i.val hj78 hi78 hgt).symm
  · intro k j hjk hj1k
    have hk78 : k.val < 78 := by have := k.isLt; omega
    have hj78 : j.val < 78 := by have := j.isLt; omega
    have hj1k' : (j.val + 1) % 78 ≠ k.val := by rw [← hVlen]; exact hj1k
    rw [hCornerEq k]
    apply Disjoint.mono_right (Set.image_mono (hTruncSub j))
    have hc : fCorner k.val ∈ corners := List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk78, rfl⟩
    have hs : fTrunc j.val ∈ truncs := List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj78, rfl⟩
    have hpair := (List.all_eq_true.mp ((List.all_eq_true.mp hCT) (fCorner k.val) hc)) (fTrunc j.val) hs
    dsimp only [fCorner, fTrunc] at hpair
    have hcond : decide (j.val ≠ k.val ∧ (j.val + 1) % 78 ≠ k.val) = true :=
      decide_eq_true ⟨hjk, hj1k'⟩
    simp only [hcond, ↓reduceIte] at hpair
    simp only [List.any_eq_true, decide_eq_true_eq] at hpair
    obtain ⟨L, _, hL1, hL2⟩ := hpair
    let m : ℤ := max (L.1 * (cornerIn k.val).1 + L.2 * (cornerIn k.val).2.1)
                     (max (L.1 * (cornerMid k.val).1 + L.2 * (cornerMid k.val).2.1)
                          (L.1 * (cornerOut k.val).1 + L.2 * (cornerOut k.val).2.1))
    apply hHalfSep _ _ L m
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hQ64DotLe L (cornerIn k.val) m (le_max_left _ _)
      · exact hQ64DotLe L (cornerMid k.val) m (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact hQ64DotLe L (cornerOut k.val) m (le_trans (le_max_right _ _) (le_max_right _ _))
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hQ64DotGe L (cornerOut j.val) m hL1
      · exact hQ64DotGe L (truncEnd j.val) m hL2


theorem planar_conway_top_isotopic_to_conway (hConwayQ4 : conwayKnot.vertices = conwayQ4.map q4ToR3)
    (hPlanarQ4 : planarConwayKnot.vertices = planarConwayQ4.map q4ToR3) :
    Set.UnorientedTopAmbIsotopic planarConwayKnot.image conwayKnot.image :=
by
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have mkR3_self : ∀ p : R3, BraidClosure.mkR3 (p 0) (p 1) (p 2) = p := by
    intro p; ext i; fin_cases i <;> rfl
  have mkR3_eq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have mkR3_eq_self : ∀ (p : R3) (x y z : ℝ),
      x = p 0 → y = p 1 → z = p 2 → BraidClosure.mkR3 x y z = p := by
    intro p x y z hx hy hz
    rw [hx, hy, hz, mkR3_self]
  have hInterp : ∀ (u v : R3) (α : ℝ) (i : Fin 3),
      ((1 - α) • u + α • v) i = (1 - α) * u i + α * v i := by
    intro u v α i
    simp [PiLp.add_apply, PiLp.smul_apply]
  have continuous_mkR3 : ∀ (fx fy fz : ℝ × R3 → ℝ),
      Continuous fx → Continuous fy → Continuous fz →
      Continuous (fun q : ℝ × R3 => BraidClosure.mkR3 (fx q) (fy q) (fz q)) := by
    intro fx fy fz hx hy hz
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> assumption
  have cT : Continuous (fun q : ℝ × R3 => q.1) := continuous_fst
  have cX : Continuous (fun q : ℝ × R3 => q.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd
  have cY : Continuous (fun q : ℝ × R3 => q.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
  have cZ : Continuous (fun q : ℝ × R3 => q.2 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd

  let topComp : TopAmbientIsotopy → TopAmbientIsotopy → TopAmbientIsotopy :=
    fun Φ₁ Φ₂ => {
      H := fun t x => Φ₂.H t (Φ₁.H t x)
      Hinv := fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)
      continuous := by
        rw [show (Function.uncurry fun t x => Φ₂.H t (Φ₁.H t x)) =
          ((Function.uncurry Φ₂.H) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₁.H p)) from rfl]
        exact Φ₂.continuous.comp (continuous_fst.prodMk Φ₁.continuous)
      continuous_inv := by
        rw [show (Function.uncurry fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)) =
          ((Function.uncurry Φ₁.Hinv) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₂.Hinv p)) from rfl]
        exact Φ₁.continuous_inv.comp (continuous_fst.prodMk Φ₂.continuous_inv)
      inv_left := fun t x => by rw [Φ₂.inv_left, Φ₁.inv_left]
      inv_right := fun t z => by rw [Φ₁.inv_right, Φ₂.inv_right]
      start := by funext x; simp [Φ₁.start, Φ₂.start]
    }
  let topSymm : TopAmbientIsotopy → TopAmbientIsotopy :=
    fun Φ => {
      H := Φ.Hinv
      Hinv := Φ.H
      continuous := Φ.continuous_inv
      continuous_inv := Φ.continuous
      inv_left := Φ.inv_right
      inv_right := Φ.inv_left
      start := by
        funext x
        calc Φ.Hinv 0 x = Φ.Hinv 0 (Φ.H 0 x) := by rw [Φ.start]; rfl
          _ = x := Φ.inv_left 0 x
    }

  let monoInvPair : (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
    fun f g => Monotone f ∧ Monotone g ∧ (∀ u, g (f u) = u) ∧ (∀ v, f (g v) = v)
  have monoInv_symm : ∀ {f g : ℝ → ℝ}, monoInvPair f g → monoInvPair g f := by
    rintro f g ⟨hf, hg, hgf, hfg⟩
    exact ⟨hg, hf, hfg, hgf⟩
  have monoInv_affine : ∀ (a b : ℝ), 0 < a →
      monoInvPair (fun u => a * u + b) (fun v => (v - b) / a) := by
    intro a b ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u₁ u₂ hu
      have hmul : a * u₁ ≤ a * u₂ := mul_le_mul_of_nonneg_left hu (le_of_lt ha)
      linarith
    · intro v₁ v₂ hv
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ha)
    · intro u; field_simp; ring
    · intro v; field_simp; ring
  have monoInv_min : ∀ {f₁ g₁ f₂ g₂ : ℝ → ℝ},
      monoInvPair f₁ g₁ → monoInvPair f₂ g₂ →
      monoInvPair (fun u => min (f₁ u) (f₂ u)) (fun v => max (g₁ v) (g₂ v)) := by
    rintro f₁ g₁ f₂ g₂ ⟨hf₁, hg₁, hgf₁, hfg₁⟩ ⟨hf₂, hg₂, hgf₂, hfg₂⟩
    refine ⟨hf₁.min hf₂, hg₁.max hg₂, ?_, ?_⟩
    · intro u
      dsimp only
      rcases le_total (f₁ u) (f₂ u) with h | h
      · rw [min_eq_left h, hgf₁ u]
        exact max_eq_left (by calc g₂ (f₁ u) ≤ g₂ (f₂ u) := hg₂ h
          _ = u := hgf₂ u)
      · rw [min_eq_right h, hgf₂ u]
        exact max_eq_right (by calc g₁ (f₂ u) ≤ g₁ (f₁ u) := hg₁ h
          _ = u := hgf₁ u)
    · intro v
      dsimp only
      rcases le_total (g₁ v) (g₂ v) with h | h
      · rw [max_eq_right h, hfg₂ v]
        exact min_eq_right (by calc v = f₁ (g₁ v) := (hfg₁ v).symm
          _ ≤ f₁ (g₂ v) := hf₁ h)
      · rw [max_eq_left h, hfg₁ v]
        exact min_eq_left (by calc v = f₂ (g₂ v) := (hfg₂ v).symm
          _ ≤ f₂ (g₁ v) := hf₂ h)
  have monoInv_max : ∀ {f₁ g₁ f₂ g₂ : ℝ → ℝ},
      monoInvPair f₁ g₁ → monoInvPair f₂ g₂ →
      monoInvPair (fun u => max (f₁ u) (f₂ u)) (fun v => min (g₁ v) (g₂ v)) :=
    fun h₁ h₂ => monoInv_symm (monoInv_min (monoInv_symm h₁) (monoInv_symm h₂))

  
  let Φ₀ : TopAmbientIsotopy := {
    H := fun t p => BraidClosure.mkR3 (p 0)
      (p 1 * Real.cos (Real.pi / 2 * t) - p 2 * Real.sin (Real.pi / 2 * t))
      (p 1 * Real.sin (Real.pi / 2 * t) + p 2 * Real.cos (Real.pi / 2 * t))
    Hinv := fun t p => BraidClosure.mkR3 (p 0)
      (p 1 * Real.cos (Real.pi / 2 * t) + p 2 * Real.sin (Real.pi / 2 * t))
      (-(p 1) * Real.sin (Real.pi / 2 * t) + p 2 * Real.cos (Real.pi / 2 * t))
    continuous := by
      have cAng : Continuous (fun q : ℝ × R3 => Real.pi / 2 * q.1) := continuous_const.mul cT
      exact continuous_mkR3 _ _ _ cX
        ((cY.mul (Real.continuous_cos.comp cAng)).sub (cZ.mul (Real.continuous_sin.comp cAng)))
        ((cY.mul (Real.continuous_sin.comp cAng)).add (cZ.mul (Real.continuous_cos.comp cAng)))
    continuous_inv := by
      have cAng : Continuous (fun q : ℝ × R3 => Real.pi / 2 * q.1) := continuous_const.mul cT
      exact continuous_mkR3 _ _ _ cX
        ((cY.mul (Real.continuous_cos.comp cAng)).add (cZ.mul (Real.continuous_sin.comp cAng)))
        (((cY.neg).mul (Real.continuous_sin.comp cAng)).add (cZ.mul (Real.continuous_cos.comp cAng)))
    inv_left := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self p
      · rfl
      · calc (p 1 * Real.cos (Real.pi / 2 * t) - p 2 * Real.sin (Real.pi / 2 * t)) *
              Real.cos (Real.pi / 2 * t) +
            (p 1 * Real.sin (Real.pi / 2 * t) + p 2 * Real.cos (Real.pi / 2 * t)) *
              Real.sin (Real.pi / 2 * t)
            = p 1 * (Real.cos (Real.pi / 2 * t) ^ 2 + Real.sin (Real.pi / 2 * t) ^ 2) := by ring
          _ = p 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      · calc -((p 1 * Real.cos (Real.pi / 2 * t) - p 2 * Real.sin (Real.pi / 2 * t))) *
              Real.sin (Real.pi / 2 * t) +
            (p 1 * Real.sin (Real.pi / 2 * t) + p 2 * Real.cos (Real.pi / 2 * t)) *
              Real.cos (Real.pi / 2 * t)
            = p 2 * (Real.cos (Real.pi / 2 * t) ^ 2 + Real.sin (Real.pi / 2 * t) ^ 2) := by ring
          _ = p 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    inv_right := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self p
      · rfl
      · calc (p 1 * Real.cos (Real.pi / 2 * t) + p 2 * Real.sin (Real.pi / 2 * t)) *
              Real.cos (Real.pi / 2 * t) -
            (-(p 1) * Real.sin (Real.pi / 2 * t) + p 2 * Real.cos (Real.pi / 2 * t)) *
              Real.sin (Real.pi / 2 * t)
            = p 1 * (Real.cos (Real.pi / 2 * t) ^ 2 + Real.sin (Real.pi / 2 * t) ^ 2) := by ring
          _ = p 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      · calc (p 1 * Real.cos (Real.pi / 2 * t) + p 2 * Real.sin (Real.pi / 2 * t)) *
              Real.sin (Real.pi / 2 * t) +
            (-(p 1) * Real.sin (Real.pi / 2 * t) + p 2 * Real.cos (Real.pi / 2 * t)) *
              Real.cos (Real.pi / 2 * t)
            = p 2 * (Real.cos (Real.pi / 2 * t) ^ 2 + Real.sin (Real.pi / 2 * t) ^ 2) := by ring
          _ = p 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    start := by
      funext p
      dsimp only [id_eq]
      rw [mul_zero, Real.cos_zero, Real.sin_zero]
      apply mkR3_eq_self p <;> ring
  }
  have hΦ₀_one : ∀ p : R3, Φ₀.H 1 p = BraidClosure.mkR3 (p 0) (-(p 2)) (p 1) := by
    intro p
    dsimp only [Φ₀]
    rw [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply mkR3_eq <;> ring

  
  let τc : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hτc_nonneg : ∀ t : ℝ, 0 ≤ τc t := fun t => le_max_left 0 _
  have hτc_zero : τc 0 = 0 := by dsimp only [τc]; norm_num
  have hτc_one : τc 1 = 1 := by dsimp only [τc]; norm_num
  have cτ : Continuous (fun q : ℝ × R3 => τc q.1) :=
    continuous_const.max (continuous_const.min cT)

  
  let c₁ : ℝ → ℝ := fun x => max 0 (min 3 (4 - x))
  have hc₁_nonneg : ∀ x : ℝ, 0 ≤ c₁ x := fun x => le_max_left 0 _
  let m1A : ℝ → ℝ → ℝ := fun t x => 100 * τc t * c₁ x
  have hm1A_nonneg : ∀ t x : ℝ, 0 ≤ m1A t x := fun t x =>
    mul_nonneg (mul_nonneg (by norm_num) (hτc_nonneg t)) (hc₁_nonneg x)
  let m1Z : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x y z =>
    let A := m1A t x
    min (1 * z + A)
      (max (1 * z + 0)
        (max ((1 + A / 100) * z + (-4 * A * y / 100))
          (max ((1 + A / 100) * z + (-A * (44 - 4 * y) / 100))
            ((1 + A / 50) * z + (-A)))))
  let m1Zinv : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x y w =>
    let A := m1A t x
    max ((w - A) / 1)
      (min ((w - 0) / 1)
        (min ((w - (-4 * A * y / 100)) / (1 + A / 100))
          (min ((w - (-A * (44 - 4 * y) / 100)) / (1 + A / 100))
            ((w - (-A)) / (1 + A / 50)))))
  have hm1_pair : ∀ t x y : ℝ, monoInvPair (m1Z t x y) (m1Zinv t x y) := by
    intro t x y
    have hA : 0 ≤ m1A t x := hm1A_nonneg t x
    exact monoInv_min
      (monoInv_affine 1 (m1A t x) (by norm_num))
      (monoInv_max
        (monoInv_affine 1 0 (by norm_num))
        (monoInv_max
          (monoInv_affine (1 + m1A t x / 100) (-4 * m1A t x * y / 100) (by linarith))
          (monoInv_max
            (monoInv_affine (1 + m1A t x / 100) (-m1A t x * (44 - 4 * y) / 100) (by linarith))
            (monoInv_affine (1 + m1A t x / 50) (-m1A t x) (by linarith)))))
  let Φ₁ : TopAmbientIsotopy := {
    H := fun t p => BraidClosure.mkR3 (p 0) (p 1) (m1Z t (p 0) (p 1) (p 2))
    Hinv := fun t p => BraidClosure.mkR3 (p 0) (p 1) (m1Zinv t (p 0) (p 1) (p 2))
    continuous := by
      have cc₁ : Continuous (fun q : ℝ × R3 => c₁ (q.2 0)) :=
        continuous_const.max (continuous_const.min (continuous_const.sub cX))
      have cA : Continuous (fun q : ℝ × R3 => m1A q.1 (q.2 0)) :=
        (continuous_const.mul cτ).mul cc₁
      have cL0 : Continuous (fun q : ℝ × R3 => 1 * q.2 2 + m1A q.1 (q.2 0)) :=
        (continuous_const.mul cZ).add cA
      have cL1 : Continuous (fun q : ℝ × R3 => 1 * q.2 2 + 0) :=
        (continuous_const.mul cZ).add continuous_const
      have cS100 : Continuous (fun q : ℝ × R3 => 1 + m1A q.1 (q.2 0) / 100) :=
        continuous_const.add (cA.div_const 100)
      have cS50 : Continuous (fun q : ℝ × R3 => 1 + m1A q.1 (q.2 0) / 50) :=
        continuous_const.add (cA.div_const 50)
      have cL2 : Continuous (fun q : ℝ × R3 =>
          (1 + m1A q.1 (q.2 0) / 100) * q.2 2 + (-4 * m1A q.1 (q.2 0) * q.2 1 / 100)) :=
        (cS100.mul cZ).add (((continuous_const.mul cA).mul cY).div_const 100)
      have cL3 : Continuous (fun q : ℝ × R3 =>
          (1 + m1A q.1 (q.2 0) / 100) * q.2 2 + (-m1A q.1 (q.2 0) * (44 - 4 * q.2 1) / 100)) :=
        (cS100.mul cZ).add (((cA.neg).mul (continuous_const.sub (continuous_const.mul cY))).div_const 100)
      have cL4 : Continuous (fun q : ℝ × R3 =>
          (1 + m1A q.1 (q.2 0) / 50) * q.2 2 + (-m1A q.1 (q.2 0))) :=
        (cS50.mul cZ).add cA.neg
      exact continuous_mkR3 _ _ _ cX cY (cL0.min (cL1.max (cL2.max (cL3.max cL4))))
    continuous_inv := by
      have cc₁ : Continuous (fun q : ℝ × R3 => c₁ (q.2 0)) :=
        continuous_const.max (continuous_const.min (continuous_const.sub cX))
      have cA : Continuous (fun q : ℝ × R3 => m1A q.1 (q.2 0)) :=
        (continuous_const.mul cτ).mul cc₁
      have cS100 : Continuous (fun q : ℝ × R3 => 1 + m1A q.1 (q.2 0) / 100) :=
        continuous_const.add (cA.div_const 100)
      have cS50 : Continuous (fun q : ℝ × R3 => 1 + m1A q.1 (q.2 0) / 50) :=
        continuous_const.add (cA.div_const 50)
      have hS100 : ∀ q : ℝ × R3, 1 + m1A q.1 (q.2 0) / 100 ≠ 0 := by
        intro q; have := hm1A_nonneg q.1 (q.2 0); linarith
      have hS50 : ∀ q : ℝ × R3, 1 + m1A q.1 (q.2 0) / 50 ≠ 0 := by
        intro q; have := hm1A_nonneg q.1 (q.2 0); linarith
      have cG0 : Continuous (fun q : ℝ × R3 => (q.2 2 - m1A q.1 (q.2 0)) / 1) :=
        (cZ.sub cA).div_const 1
      have cG1 : Continuous (fun q : ℝ × R3 => (q.2 2 - 0) / 1) :=
        (cZ.sub continuous_const).div_const 1
      have cG2 : Continuous (fun q : ℝ × R3 =>
          (q.2 2 - (-4 * m1A q.1 (q.2 0) * q.2 1 / 100)) / (1 + m1A q.1 (q.2 0) / 100)) :=
        (cZ.sub (((continuous_const.mul cA).mul cY).div_const 100)).div cS100 hS100
      have cG3 : Continuous (fun q : ℝ × R3 =>
          (q.2 2 - (-m1A q.1 (q.2 0) * (44 - 4 * q.2 1) / 100)) / (1 + m1A q.1 (q.2 0) / 100)) :=
        (cZ.sub (((cA.neg).mul (continuous_const.sub (continuous_const.mul cY))).div_const 100)).div
          cS100 hS100
      have cG4 : Continuous (fun q : ℝ × R3 =>
          (q.2 2 - (-m1A q.1 (q.2 0))) / (1 + m1A q.1 (q.2 0) / 50)) :=
        (cZ.sub cA.neg).div cS50 hS50
      exact continuous_mkR3 _ _ _ cX cY (cG0.max (cG1.min (cG2.min (cG3.min cG4))))
    inv_left := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2, (hm1_pair t (p 0) (p 1)).2.2.1 (p 2), mkR3_self]
    inv_right := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2, (hm1_pair t (p 0) (p 1)).2.2.2 (p 2), mkR3_self]
    start := by
      funext p
      dsimp only [id_eq, m1Z, m1A]
      have hA0 : 100 * τc 0 * c₁ (p 0) = 0 := by rw [hτc_zero]; ring
      rw [hA0]
      have hcoll :
          min (1 * p 2 + 0)
            (max (1 * p 2 + 0)
              (max ((1 + (0 : ℝ) / 100) * p 2 + (-4 * 0 * p 1 / 100))
                (max ((1 + (0 : ℝ) / 100) * p 2 + (-(0 : ℝ) * (44 - 4 * p 1) / 100))
                  ((1 + (0 : ℝ) / 50) * p 2 + (-(0 : ℝ)))))) = p 2 := by
        have e1 : 1 * p 2 + 0 = p 2 := by ring
        have e2 : (1 + (0 : ℝ) / 100) * p 2 + (-4 * 0 * p 1 / 100) = p 2 := by ring
        have e3 : (1 + (0 : ℝ) / 100) * p 2 + (-(0 : ℝ) * (44 - 4 * p 1) / 100) = p 2 := by ring
        have e4 : (1 + (0 : ℝ) / 50) * p 2 + (-(0 : ℝ)) = p 2 := by ring
        rw [e1, e2, e3, e4, max_self, max_self, max_self, min_self]
      rw [hcoll, mkR3_self]
  }

  
  let m2η : ℝ → ℝ → ℝ := fun y z =>
    max 0 (max (z - 4 * y) (max (z - 4 * (11 - y)) (min z (2 * (z - 50)))))
  let Φ₂ : TopAmbientIsotopy := {
    H := fun t p => BraidClosure.mkR3 (p 0 + (2 / 100) * t * m2η (p 1) (p 2)) (p 1) (p 2)
    Hinv := fun t p => BraidClosure.mkR3 (p 0 - (2 / 100) * t * m2η (p 1) (p 2)) (p 1) (p 2)
    continuous := by
      have cη : Continuous (fun q : ℝ × R3 => m2η (q.2 1) (q.2 2)) :=
        continuous_const.max
          ((cZ.sub (continuous_const.mul cY)).max
            ((cZ.sub (continuous_const.mul (continuous_const.sub cY))).max
              (cZ.min (continuous_const.mul (cZ.sub continuous_const)))))
      exact continuous_mkR3 _ _ _ (cX.add (((continuous_const.mul cT).mul cη))) cY cZ
    continuous_inv := by
      have cη : Continuous (fun q : ℝ × R3 => m2η (q.2 1) (q.2 2)) :=
        continuous_const.max
          ((cZ.sub (continuous_const.mul cY)).max
            ((cZ.sub (continuous_const.mul (continuous_const.sub cY))).max
              (cZ.min (continuous_const.mul (cZ.sub continuous_const)))))
      exact continuous_mkR3 _ _ _ (cX.sub (((continuous_const.mul cT).mul cη))) cY cZ
    inv_left := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self p <;> ring
    inv_right := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self p <;> ring
    start := by
      funext p
      dsimp only [id_eq]
      apply mkR3_eq_self p <;> ring
  }

  
  let m3b : ℝ → ℝ := fun z => max 0 (11 / 2 - max 0 z / 4)
  let m3m : ℝ → ℝ → ℝ := fun t z => τc t * max 22 z / 550
  have hm3m_nonneg : ∀ t z : ℝ, 0 ≤ m3m t z := fun t z =>
    div_nonneg
      (mul_nonneg (hτc_nonneg t) (le_trans (by norm_num : (0 : ℝ) ≤ 22) (le_max_left 22 z)))
      (by norm_num)
  let m3Y : ℝ → ℝ → ℝ → ℝ := fun t z y =>
    let b := m3b z
    let m := m3m t z
    min ((1 + m) * y + m * (b - 11 / 2))
      (max (1 * y + 0) ((1 + m) * y + (-m * (b + 11 / 2))))
  let m3Yinv : ℝ → ℝ → ℝ → ℝ := fun t z w =>
    let b := m3b z
    let m := m3m t z
    max ((w - m * (b - 11 / 2)) / (1 + m))
      (min ((w - 0) / 1) ((w - (-m * (b + 11 / 2))) / (1 + m)))
  have hm3_pair : ∀ t z : ℝ, monoInvPair (m3Y t z) (m3Yinv t z) := by
    intro t z
    have hm : 0 ≤ m3m t z := hm3m_nonneg t z
    exact monoInv_min
      (monoInv_affine (1 + m3m t z) (m3m t z * (m3b z - 11 / 2)) (by linarith))
      (monoInv_max
        (monoInv_affine 1 0 (by norm_num))
        (monoInv_affine (1 + m3m t z) (-m3m t z * (m3b z + 11 / 2)) (by linarith)))
  let Φ₃ : TopAmbientIsotopy := {
    H := fun t p => BraidClosure.mkR3 (p 0) (m3Y t (p 2) (p 1)) (p 2)
    Hinv := fun t p => BraidClosure.mkR3 (p 0) (m3Yinv t (p 2) (p 1)) (p 2)
    continuous := by
      have cb : Continuous (fun q : ℝ × R3 => m3b (q.2 2)) :=
        continuous_const.max (continuous_const.sub ((continuous_const.max cZ).div_const 4))
      have cm : Continuous (fun q : ℝ × R3 => m3m q.1 (q.2 2)) :=
        (cτ.mul (continuous_const.max cZ)).div_const 550
      have cS : Continuous (fun q : ℝ × R3 => 1 + m3m q.1 (q.2 2)) :=
        continuous_const.add cm
      have cMlo : Continuous (fun q : ℝ × R3 =>
          (1 + m3m q.1 (q.2 2)) * q.2 1 + m3m q.1 (q.2 2) * (m3b (q.2 2) - 11 / 2)) :=
        (cS.mul cY).add (cm.mul (cb.sub continuous_const))
      have cMmid : Continuous (fun q : ℝ × R3 => 1 * q.2 1 + 0) :=
        (continuous_const.mul cY).add continuous_const
      have cMhi : Continuous (fun q : ℝ × R3 =>
          (1 + m3m q.1 (q.2 2)) * q.2 1 + (-m3m q.1 (q.2 2) * (m3b (q.2 2) + 11 / 2))) :=
        (cS.mul cY).add ((cm.neg).mul (cb.add continuous_const))
      exact continuous_mkR3 _ _ _ cX (cMlo.min (cMmid.max cMhi)) cZ
    continuous_inv := by
      have cb : Continuous (fun q : ℝ × R3 => m3b (q.2 2)) :=
        continuous_const.max (continuous_const.sub ((continuous_const.max cZ).div_const 4))
      have cm : Continuous (fun q : ℝ × R3 => m3m q.1 (q.2 2)) :=
        (cτ.mul (continuous_const.max cZ)).div_const 550
      have cS : Continuous (fun q : ℝ × R3 => 1 + m3m q.1 (q.2 2)) :=
        continuous_const.add cm
      have hS : ∀ q : ℝ × R3, 1 + m3m q.1 (q.2 2) ≠ 0 := by
        intro q; have := hm3m_nonneg q.1 (q.2 2); linarith
      have cGlo : Continuous (fun q : ℝ × R3 =>
          (q.2 1 - m3m q.1 (q.2 2) * (m3b (q.2 2) - 11 / 2)) / (1 + m3m q.1 (q.2 2))) :=
        (cY.sub (cm.mul (cb.sub continuous_const))).div cS hS
      have cGmid : Continuous (fun q : ℝ × R3 => (q.2 1 - 0) / 1) :=
        (cY.sub continuous_const).div_const 1
      have cGhi : Continuous (fun q : ℝ × R3 =>
          (q.2 1 - (-m3m q.1 (q.2 2) * (m3b (q.2 2) + 11 / 2))) / (1 + m3m q.1 (q.2 2))) :=
        (cY.sub ((cm.neg).mul (cb.add continuous_const))).div cS hS
      exact continuous_mkR3 _ _ _ cX (cGlo.max (cGmid.min cGhi)) cZ
    inv_left := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2, (hm3_pair t (p 2)).2.2.1 (p 1), mkR3_self]
    inv_right := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2, (hm3_pair t (p 2)).2.2.2 (p 1), mkR3_self]
    start := by
      funext p
      dsimp only [id_eq, m3Y, m3m]
      have hm0 : τc 0 * max 22 (p 2) / 550 = 0 := by rw [hτc_zero]; ring
      rw [hm0]
      have hcoll :
          min ((1 + (0 : ℝ)) * p 1 + (0 : ℝ) * (m3b (p 2) - 11 / 2))
            (max (1 * p 1 + 0) ((1 + (0 : ℝ)) * p 1 + (-(0 : ℝ) * (m3b (p 2) + 11 / 2)))) =
          p 1 := by
        have e1 : (1 + (0 : ℝ)) * p 1 + (0 : ℝ) * (m3b (p 2) - 11 / 2) = p 1 := by ring
        have e2 : 1 * p 1 + 0 = p 1 := by ring
        have e3 : (1 + (0 : ℝ)) * p 1 + (-(0 : ℝ) * (m3b (p 2) + 11 / 2)) = p 1 := by ring
        rw [e1, e2, e3, max_self, min_self]
      rw [hcoll, mkR3_self]
  }

  
  let m4ζ : ℝ → ℝ → ℝ := fun x y =>
    100 * max 0 (max (y - 11) (max (-y) (x - 5)))
  let Φ₄ : TopAmbientIsotopy := {
    H := fun t p => BraidClosure.mkR3 (p 0) (p 1) (p 2 - t * m4ζ (p 0) (p 1))
    Hinv := fun t p => BraidClosure.mkR3 (p 0) (p 1) (p 2 + t * m4ζ (p 0) (p 1))
    continuous := by
      have cζ : Continuous (fun q : ℝ × R3 => m4ζ (q.2 0) (q.2 1)) :=
        continuous_const.mul
          (continuous_const.max
            ((cY.sub continuous_const).max ((cY.neg).max (cX.sub continuous_const))))
      exact continuous_mkR3 _ _ _ cX cY (cZ.sub (cT.mul cζ))
    continuous_inv := by
      have cζ : Continuous (fun q : ℝ × R3 => m4ζ (q.2 0) (q.2 1)) :=
        continuous_const.mul
          (continuous_const.max
            ((cY.sub continuous_const).max ((cY.neg).max (cX.sub continuous_const))))
      exact continuous_mkR3 _ _ _ cX cY (cZ.add (cT.mul cζ))
    inv_left := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self p <;> ring
    inv_right := fun t p => by
      dsimp only
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self p <;> ring
    start := by
      funext p
      dsimp only [id_eq]
      apply mkR3_eq_self p <;> ring
  }

  
  let Φ_tot : TopAmbientIsotopy :=
    topComp Φ₀ (topComp Φ₁ (topComp Φ₂ (topComp Φ₃ Φ₄)))
  let F : R3 → R3 := Φ_tot.H 1
  have hF_eval : ∀ p : R3, F p = Φ₄.H 1 (Φ₃.H 1 (Φ₂.H 1 (Φ₁.H 1 (Φ₀.H 1 p)))) :=
    fun _ => rfl

  
  let InBraidBox : R3 → Prop := fun q =>
    1 ≤ q 0 ∧ q 0 ≤ 4 ∧ 0 ≤ q 1 ∧ q 1 ≤ 11 ∧
    0 ≤ q 2 ∧ q 2 ≤ 1 ∧ q 2 ≤ 4 * (q 1) ∧ q 2 ≤ 4 * (11 - q 1)
  have hFixBraid : ∀ q : R3, InBraidBox q → Φ₄.H 1 (Φ₃.H 1 (Φ₂.H 1 (Φ₁.H 1 q))) = q := by
    rintro q ⟨hx1, hx4, hy0, hy11, hz0, hz1, hzw1, hzw2⟩
    have h1 : Φ₁.H 1 q = q := by
      dsimp only [Φ₁, m1Z]
      have hA : 0 ≤ m1A 1 (q 0) := hm1A_nonneg 1 (q 0)
      have hL4 : (1 + m1A 1 (q 0) / 50) * q 2 + (-m1A 1 (q 0)) ≤ 1 * q 2 + 0 := by
        have hp : m1A 1 (q 0) / 50 * (q 2 - 50) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      have hL3 : (1 + m1A 1 (q 0) / 100) * q 2 + (-m1A 1 (q 0) * (44 - 4 * q 1) / 100) ≤
          1 * q 2 + 0 := by
        have hp : m1A 1 (q 0) / 100 * (q 2 - 4 * (11 - q 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      have hL2 : (1 + m1A 1 (q 0) / 100) * q 2 + (-4 * m1A 1 (q 0) * q 1 / 100) ≤
          1 * q 2 + 0 := by
        have hp : m1A 1 (q 0) / 100 * (q 2 - 4 * q 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      have hmax : max (1 * q 2 + 0)
          (max ((1 + m1A 1 (q 0) / 100) * q 2 + (-4 * m1A 1 (q 0) * q 1 / 100))
            (max ((1 + m1A 1 (q 0) / 100) * q 2 + (-m1A 1 (q 0) * (44 - 4 * q 1) / 100))
              ((1 + m1A 1 (q 0) / 50) * q 2 + (-m1A 1 (q 0))))) = 1 * q 2 + 0 :=
        max_eq_left (max_le hL2 (max_le hL3 hL4))
      rw [hmax, min_eq_right (by linarith), show 1 * q 2 + 0 = q 2 by ring, mkR3_self]
    have h2 : Φ₂.H 1 q = q := by
      dsimp only [Φ₂, m2η]
      have hmin : min (q 2) (2 * (q 2 - 50)) ≤ 0 :=
        le_trans (min_le_right _ _) (by linarith)
      have hη : max 0 (max (q 2 - 4 * q 1) (max (q 2 - 4 * (11 - q 1)) (min (q 2) (2 * (q 2 - 50))))) = 0 :=
        max_eq_left (max_le (by linarith) (max_le (by linarith) hmin))
      rw [hη, show q 0 + 2 / 100 * 1 * 0 = q 0 by ring, mkR3_self]
    have h3 : Φ₃.H 1 q = q := by
      dsimp only [Φ₃, m3Y]
      have hb : m3b (q 2) = 11 / 2 - q 2 / 4 := by
        dsimp only [m3b]
        rw [max_eq_right hz0, max_eq_right (by linarith)]
      have hm : 0 ≤ m3m 1 (q 2) := hm3m_nonneg 1 (q 2)
      rw [hb]
      have hhi : (1 + m3m 1 (q 2)) * q 1 + (-m3m 1 (q 2) * (11 / 2 - q 2 / 4 + 11 / 2)) ≤
          1 * q 1 + 0 := by
        have hp : m3m 1 (q 2) * (q 1 - (11 - q 2 / 4)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hm (by linarith)
        linarith
      have hlo : 1 * q 1 + 0 ≤
          (1 + m3m 1 (q 2)) * q 1 + m3m 1 (q 2) * (11 / 2 - q 2 / 4 - 11 / 2) := by
        have hp : 0 ≤ m3m 1 (q 2) * (q 1 - q 2 / 4) :=
          mul_nonneg hm (by linarith)
        linarith
      rw [max_eq_left hhi, min_eq_right hlo, show 1 * q 1 + 0 = q 1 by ring, mkR3_self]
    have h4 : Φ₄.H 1 q = q := by
      dsimp only [Φ₄, m4ζ]
      have hmax : max 0 (max (q 1 - 11) (max (-q 1) (q 0 - 5))) = 0 :=
        max_eq_left (max_le (by linarith) (max_le (by linarith) (by linarith)))
      rw [hmax, show q 2 - 1 * (100 * 0) = q 2 by ring, mkR3_self]
    rw [h1, h2, h3, h4]

  have hClass0 : ∀ (P Q : R3) (α : ℝ), 0 ≤ α → α ≤ 1 →
      InBraidBox (Φ₀.H 1 P) → InBraidBox (Φ₀.H 1 Q) →
      F ((1 - α) • P + α • Q) = (1 - α) • (Φ₀.H 1 P) + α • (Φ₀.H 1 Q) := by
    intro P Q α hα0 hα1 hP hQ
    let P' := Φ₀.H 1 P
    let Q' := Φ₀.H 1 Q
    have hRotLin : Φ₀.H 1 ((1 - α) • P + α • Q) = (1 - α) • P' + α • Q' := by
      rw [hΦ₀_one]
      apply mkR3_eq_self ((1 - α) • P' + α • Q')
      · simp only [P', Q', hΦ₀_one, hInterp, hmk0]
      · simp only [P', Q', hΦ₀_one, hInterp, hmk1]; ring
      · simp only [P', Q', hΦ₀_one, hInterp, hmk2]
    have hConv : InBraidBox ((1 - α) • P' + α • Q') := by
      rcases hP with ⟨hx1P, hx4P, hy0P, hy11P, hz0P, hz1P, hw1P, hw2P⟩
      rcases hQ with ⟨hx1Q, hx4Q, hy0Q, hy11Q, hz0Q, hz1Q, hw1Q, hw2Q⟩
      have hLe : ∀ a b c : ℝ, a ≤ c → b ≤ c → (1 - α) * a + α * b ≤ c := by
        intro a b c ha hb
        have h1 : (1 - α) * a ≤ (1 - α) * c := mul_le_mul_of_nonneg_left ha (by linarith)
        have h2 : α * b ≤ α * c := mul_le_mul_of_nonneg_left hb hα0
        linarith
      have hGe : ∀ a b c : ℝ, c ≤ a → c ≤ b → c ≤ (1 - α) * a + α * b := by
        intro a b c ha hb
        have h1 : (1 - α) * c ≤ (1 - α) * a := mul_le_mul_of_nonneg_left ha (by linarith)
        have h2 : α * c ≤ α * b := mul_le_mul_of_nonneg_left hb hα0
        linarith
      dsimp only [InBraidBox]
      simp only [hInterp]
      refine ⟨hGe _ _ _ hx1P hx1Q, hLe _ _ _ hx4P hx4Q,
        hGe _ _ _ hy0P hy0Q, hLe _ _ _ hy11P hy11Q,
        hGe _ _ _ hz0P hz0Q, hLe _ _ _ hz1P hz1Q, ?_, ?_⟩
      · have h1 : (1 - α) * P' 2 ≤ (1 - α) * (4 * P' 1) :=
          mul_le_mul_of_nonneg_left hw1P (by linarith)
        have h2 : α * Q' 2 ≤ α * (4 * Q' 1) := mul_le_mul_of_nonneg_left hw1Q hα0
        linarith
      · have h1 : (1 - α) * P' 2 ≤ (1 - α) * (4 * (11 - P' 1)) :=
          mul_le_mul_of_nonneg_left hw2P (by linarith)
        have h2 : α * Q' 2 ≤ α * (4 * (11 - Q' 1)) := mul_le_mul_of_nonneg_left hw2Q hα0
        linarith
    rw [hF_eval, hRotLin]
    exact hFixBraid _ hConv

  
  have hClass1 : ∀ (p : ℝ) (α : ℝ),
      (p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) → 0 ≤ α → α ≤ 1 →
      F ((1 - α) • BraidClosure.mkR3 p 0 (-11) + α • BraidClosure.mkR3 p 100 (-11)) =
        (1 - α) • BraidClosure.mkR3 p 11 0 + α • BraidClosure.mkR3 (10 - p) (16 - p) 0 := by
    intro p α hp hα0 hα1
    have hc₁_p : c₁ p = 4 - p := by
      dsimp only [c₁]; rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    have hA_p : m1A 1 p = 100 * (4 - p) := by
      dsimp only [m1A]; rw [hτc_one, hc₁_p]; ring
    have hS0 : Φ₀.H 1 ((1 - α) • BraidClosure.mkR3 p 0 (-11) + α • BraidClosure.mkR3 p 100 (-11)) =
        BraidClosure.mkR3 p 11 (100 * α) := by
      rw [hΦ₀_one]
      simp only [hInterp, hmk0, hmk1, hmk2]
      apply mkR3_eq <;> ring
    let z1 : ℝ := 100 * (5 - p) * α
    have hz1_0 : 0 ≤ z1 := by
      dsimp only [z1]; rcases hp with rfl | rfl | rfl | rfl <;> linarith
    have hS1 : Φ₁.H 1 (BraidClosure.mkR3 p 11 (100 * α)) = BraidClosure.mkR3 p 11 z1 := by
      dsimp only [Φ₁]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · rfl
      · rfl
      · dsimp only [m1Z, z1]
        rw [hA_p]
        have hL43 : (1 + 100 * (4 - p) / 50) * (100 * α) + -(100 * (4 - p)) ≤
            (1 + 100 * (4 - p) / 100) * (100 * α) + -(100 * (4 - p)) * (44 - 4 * 11) / 100 := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        have hL23 : (1 + 100 * (4 - p) / 100) * (100 * α) + -4 * (100 * (4 - p)) * 11 / 100 ≤
            (1 + 100 * (4 - p) / 100) * (100 * α) + -(100 * (4 - p)) * (44 - 4 * 11) / 100 := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        have hL13 : 1 * (100 * α) + 0 ≤
            (1 + 100 * (4 - p) / 100) * (100 * α) + -(100 * (4 - p)) * (44 - 4 * 11) / 100 := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        have hL30 : (1 + 100 * (4 - p) / 100) * (100 * α) + -(100 * (4 - p)) * (44 - 4 * 11) / 100 ≤
            1 * (100 * α) + 100 * (4 - p) := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        rw [max_eq_left hL43, max_eq_right hL23, max_eq_right hL13, min_eq_right hL30]
        ring
    have hS2 : Φ₂.H 1 (BraidClosure.mkR3 p 11 z1) =
        BraidClosure.mkR3 (p + 2 * (5 - p) * α) 11 z1 := by
      dsimp only [Φ₂]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · have hη : m2η 11 z1 = z1 := by
          dsimp only [m2η]
          have hsub : min z1 (2 * (z1 - 50)) ≤ z1 - 4 * (11 - 11) :=
            le_trans (min_le_left _ _) (by linarith)
          rw [max_eq_left hsub,
            max_eq_right (by linarith : z1 - 4 * 11 ≤ z1 - 4 * (11 - 11)),
            max_eq_right (by linarith : 0 ≤ z1 - 4 * (11 - 11))]
          ring
        rw [hη]
        dsimp only [z1]; ring
      · rfl
      · rfl
    have hS3 : Φ₃.H 1 (BraidClosure.mkR3 (p + 2 * (5 - p) * α) 11 z1) =
        BraidClosure.mkR3 (p + 2 * (5 - p) * α) (11 + (5 - p) * α) z1 := by
      dsimp only [Φ₃]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · rfl
      · rcases le_total z1 22 with hz22 | hz22
        · have hb : m3b z1 = 11 / 2 - z1 / 4 := by
            dsimp only [m3b]; rw [max_eq_right hz1_0, max_eq_right (by linarith)]
          have hm : m3m 1 z1 = 1 / 25 := by
            dsimp only [m3m]; rw [hτc_one, max_eq_left hz22]; norm_num
          dsimp only [m3Y]
          rw [hb, hm, max_eq_right (by linarith), min_eq_right (by linarith)]
          dsimp only [z1]; ring
        · have hb : m3b z1 = 0 := by
            dsimp only [m3b]; rw [max_eq_right hz1_0, max_eq_left (by linarith)]
          have hm : m3m 1 z1 = z1 / 550 := by
            dsimp only [m3m]; rw [hτc_one, max_eq_right hz22]; ring
          dsimp only [m3Y]
          rw [hb, hm]
          have elo : (1 + z1 / 550) * 11 + z1 / 550 * (0 - 11 / 2) = 11 + z1 / 100 := by ring
          have ehi : (1 + z1 / 550) * 11 + -(z1 / 550) * (0 + 11 / 2) = 11 + z1 / 100 := by ring
          rw [elo, ehi, min_eq_left (le_max_right _ _)]
          dsimp only [z1]; ring
      · rfl
    have hS4 : Φ₄.H 1 (BraidClosure.mkR3 (p + 2 * (5 - p) * α) (11 + (5 - p) * α) z1) =
        (1 - α) • BraidClosure.mkR3 p 11 0 + α • BraidClosure.mkR3 (10 - p) (16 - p) 0 := by
      dsimp only [Φ₄]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self ((1 - α) • BraidClosure.mkR3 p 11 0 + α • BraidClosure.mkR3 (10 - p) (16 - p) 0)
      · simp only [hInterp, hmk0]; ring
      · simp only [hInterp, hmk1]; ring
      · simp only [hInterp, hmk2]
        have hζ : m4ζ (p + 2 * (5 - p) * α) (11 + (5 - p) * α) = z1 := by
          dsimp only [m4ζ, z1]
          have h1 : p + 2 * (5 - p) * α - 5 ≤ 11 + (5 - p) * α - 11 := by
            rcases hp with rfl | rfl | rfl | rfl <;> linarith
          have h2 : -(11 + (5 - p) * α) ≤ 11 + (5 - p) * α - 11 := by
            rcases hp with rfl | rfl | rfl | rfl <;> linarith
          have h3 : 0 ≤ 11 + (5 - p) * α - 11 := by
            rcases hp with rfl | rfl | rfl | rfl <;> linarith
          rw [max_eq_left (max_le h2 h1), max_eq_right h3]
          ring
        rw [hζ]; ring
    rw [hF_eval, hS0, hS1, hS2, hS3, hS4]

  
  have hClass2 : ∀ (p : ℝ) (α : ℝ),
      (p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) → 0 ≤ α → α ≤ 1 →
      F ((1 - α) • BraidClosure.mkR3 p 100 (-11) + α • BraidClosure.mkR3 p 100 0) =
        (1 - α) • BraidClosure.mkR3 (10 - p) (16 - p) 0 +
          α • BraidClosure.mkR3 (10 - p) (p - 5) 0 := by
    intro p α hp hα0 hα1
    have hc₁_p : c₁ p = 4 - p := by
      dsimp only [c₁]; rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    have hA_p : m1A 1 p = 100 * (4 - p) := by
      dsimp only [m1A]; rw [hτc_one, hc₁_p]; ring
    let y0 : ℝ := 11 * (1 - α)
    let z2 : ℝ := 100 * (5 - p)
    have hz2_100 : 100 ≤ z2 := by
      dsimp only [z2]; rcases hp with rfl | rfl | rfl | rfl <;> linarith
    have hS0 : Φ₀.H 1 ((1 - α) • BraidClosure.mkR3 p 100 (-11) + α • BraidClosure.mkR3 p 100 0) =
        BraidClosure.mkR3 p y0 100 := by
      rw [hΦ₀_one]
      simp only [hInterp, hmk0, hmk1, hmk2, y0]
      apply mkR3_eq <;> ring
    have hS1 : Φ₁.H 1 (BraidClosure.mkR3 p y0 100) = BraidClosure.mkR3 p y0 z2 := by
      dsimp only [Φ₁]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · rfl
      · rfl
      · dsimp only [m1Z, z2]
        rw [hA_p]
        have e04 : (1 + 100 * (4 - p) / 50) * 100 + -(100 * (4 - p)) =
            1 * 100 + 100 * (4 - p) := by ring
        rw [e04]
        have hdom : 1 * 100 + 100 * (4 - p) ≤
            max (1 * 100 + 0)
              (max ((1 + 100 * (4 - p) / 100) * 100 + -4 * (100 * (4 - p)) * y0 / 100)
                (max ((1 + 100 * (4 - p) / 100) * 100 + -(100 * (4 - p)) * (44 - 4 * y0) / 100)
                  (1 * 100 + 100 * (4 - p)))) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        rw [min_eq_left hdom]
        ring
    have hS2 : Φ₂.H 1 (BraidClosure.mkR3 p y0 z2) = BraidClosure.mkR3 (10 - p) y0 z2 := by
      dsimp only [Φ₂]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · have hy0_lo : 0 ≤ y0 := by dsimp only [y0]; linarith
        have hy0_hi : y0 ≤ 11 := by dsimp only [y0]; linarith
        have hη : m2η y0 z2 = z2 := by
          dsimp only [m2η]
          rw [min_eq_left (by linarith : z2 ≤ 2 * (z2 - 50)),
            max_eq_right (by linarith : z2 - 4 * (11 - y0) ≤ z2),
            max_eq_right (by linarith : z2 - 4 * y0 ≤ z2),
            max_eq_right (by linarith : 0 ≤ z2)]
        rw [hη]
        dsimp only [z2]; ring
      · rfl
      · rfl
    let y2 : ℝ := (16 - p) * (1 - α) + (p - 5) * α
    have hS3 : Φ₃.H 1 (BraidClosure.mkR3 (10 - p) y0 z2) = BraidClosure.mkR3 (10 - p) y2 z2 := by
      dsimp only [Φ₃]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · rfl
      · have hb : m3b z2 = 0 := by
          dsimp only [m3b]
          have hz2_max : max 0 z2 = z2 := max_eq_right (by linarith)
          rw [hz2_max, max_eq_left (by linarith)]
        have hm : m3m 1 z2 = 2 * (5 - p) / 11 := by
          dsimp only [m3m]; rw [hτc_one, max_eq_right (by linarith)]
          dsimp only [z2]; ring
        dsimp only [m3Y]
        rw [hb, hm]
        have elo : (1 + 2 * (5 - p) / 11) * y0 + 2 * (5 - p) / 11 * (0 - 11 / 2) = y2 := by
          dsimp only [y0, y2]; ring
        have ehi : (1 + 2 * (5 - p) / 11) * y0 + -(2 * (5 - p) / 11) * (0 + 11 / 2) = y2 := by
          dsimp only [y0, y2]; ring
        rw [elo, ehi, min_eq_left (le_max_right _ _)]
      · rfl
    have hS4 : Φ₄.H 1 (BraidClosure.mkR3 (10 - p) y2 z2) =
        (1 - α) • BraidClosure.mkR3 (10 - p) (16 - p) 0 +
          α • BraidClosure.mkR3 (10 - p) (p - 5) 0 := by
      dsimp only [Φ₄]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self ((1 - α) • BraidClosure.mkR3 (10 - p) (16 - p) 0 +
        α • BraidClosure.mkR3 (10 - p) (p - 5) 0)
      · simp only [hInterp, hmk0]; ring
      · simp only [hInterp, hmk1, y2]; ring
      · simp only [hInterp, hmk2]
        have hζ : m4ζ (10 - p) y2 = z2 := by
          dsimp only [m4ζ, z2]
          have h1 : -y2 ≤ 10 - p - 5 := by
            dsimp only [y2]; rcases hp with rfl | rfl | rfl | rfl <;> linarith
          have h2 : y2 - 11 ≤ 10 - p - 5 := by
            dsimp only [y2]; rcases hp with rfl | rfl | rfl | rfl <;> linarith
          have h3 : 0 ≤ 10 - p - 5 := by
            rcases hp with rfl | rfl | rfl | rfl <;> linarith
          rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
          ring
        rw [hζ]; ring
    rw [hF_eval, hS0, hS1, hS2, hS3, hS4]

  
  have hClass3 : ∀ (p : ℝ) (α : ℝ),
      (p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) → 0 ≤ α → α ≤ 1 →
      F ((1 - α) • BraidClosure.mkR3 p 100 0 + α • BraidClosure.mkR3 p 0 0) =
        (1 - α) • BraidClosure.mkR3 (10 - p) (p - 5) 0 + α • BraidClosure.mkR3 p 0 0 := by
    intro p α hp hα0 hα1
    have hc₁_p : c₁ p = 4 - p := by
      dsimp only [c₁]; rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    have hA_p : m1A 1 p = 100 * (4 - p) := by
      dsimp only [m1A]; rw [hτc_one, hc₁_p]; ring
    let β : ℝ := 1 - α
    have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
    have hβ1 : β ≤ 1 := by dsimp only [β]; linarith
    let z3 : ℝ := 100 * (5 - p) * β
    have hz3_0 : 0 ≤ z3 := by
      dsimp only [z3]; rcases hp with rfl | rfl | rfl | rfl <;> linarith
    have hS0 : Φ₀.H 1 ((1 - α) • BraidClosure.mkR3 p 100 0 + α • BraidClosure.mkR3 p 0 0) =
        BraidClosure.mkR3 p 0 (100 * β) := by
      rw [hΦ₀_one]
      simp only [hInterp, hmk0, hmk1, hmk2, β]
      apply mkR3_eq <;> ring
    have hS1 : Φ₁.H 1 (BraidClosure.mkR3 p 0 (100 * β)) = BraidClosure.mkR3 p 0 z3 := by
      dsimp only [Φ₁]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · rfl
      · rfl
      · dsimp only [m1Z, z3]
        rw [hA_p]
        have hL42 : (1 + 100 * (4 - p) / 50) * (100 * β) + -(100 * (4 - p)) ≤
            (1 + 100 * (4 - p) / 100) * (100 * β) + -4 * (100 * (4 - p)) * 0 / 100 := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        have hL32 : (1 + 100 * (4 - p) / 100) * (100 * β) + -(100 * (4 - p)) * (44 - 4 * 0) / 100 ≤
            (1 + 100 * (4 - p) / 100) * (100 * β) + -4 * (100 * (4 - p)) * 0 / 100 := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        have hL12 : 1 * (100 * β) + 0 ≤
            (1 + 100 * (4 - p) / 100) * (100 * β) + -4 * (100 * (4 - p)) * 0 / 100 := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        have hL20 : (1 + 100 * (4 - p) / 100) * (100 * β) + -4 * (100 * (4 - p)) * 0 / 100 ≤
            1 * (100 * β) + 100 * (4 - p) := by
          rcases hp with rfl | rfl | rfl | rfl <;> linarith
        rw [max_eq_left (max_le hL32 hL42), max_eq_right hL12, min_eq_right hL20]
        ring
    have hS2 : Φ₂.H 1 (BraidClosure.mkR3 p 0 z3) =
        BraidClosure.mkR3 (p + 2 * (5 - p) * β) 0 z3 := by
      dsimp only [Φ₂]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · have hη : m2η 0 z3 = z3 := by
          dsimp only [m2η]
          have hsub : max (z3 - 4 * (11 - 0)) (min z3 (2 * (z3 - 50))) ≤ z3 - 4 * 0 :=
            max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))
          rw [max_eq_left hsub, max_eq_right (by linarith : 0 ≤ z3 - 4 * 0)]
          ring
        rw [hη]
        dsimp only [z3]; ring
      · rfl
      · rfl
    have hS3 : Φ₃.H 1 (BraidClosure.mkR3 (p + 2 * (5 - p) * β) 0 z3) =
        BraidClosure.mkR3 (p + 2 * (5 - p) * β) (-(5 - p) * β) z3 := by
      dsimp only [Φ₃]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq
      · rfl
      · rcases le_total z3 22 with hz22 | hz22
        · have hb : m3b z3 = 11 / 2 - z3 / 4 := by
            dsimp only [m3b]; rw [max_eq_right hz3_0, max_eq_right (by linarith)]
          have hm : m3m 1 z3 = 1 / 25 := by
            dsimp only [m3m]; rw [hτc_one, max_eq_left hz22]; norm_num
          dsimp only [m3Y]
          rw [hb, hm, max_eq_left (by linarith), min_eq_left (by linarith)]
          dsimp only [z3]; ring
        · have hb : m3b z3 = 0 := by
            dsimp only [m3b]; rw [max_eq_right hz3_0, max_eq_left (by linarith)]
          have hm : m3m 1 z3 = z3 / 550 := by
            dsimp only [m3m]; rw [hτc_one, max_eq_right hz22]; ring
          dsimp only [m3Y]
          rw [hb, hm, max_eq_left (by linarith), min_eq_left (by linarith)]
          dsimp only [z3]; ring
      · rfl
    have hS4 : Φ₄.H 1 (BraidClosure.mkR3 (p + 2 * (5 - p) * β) (-(5 - p) * β) z3) =
        (1 - α) • BraidClosure.mkR3 (10 - p) (p - 5) 0 + α • BraidClosure.mkR3 p 0 0 := by
      dsimp only [Φ₄]
      rw [hmk0, hmk1, hmk2]
      apply mkR3_eq_self ((1 - α) • BraidClosure.mkR3 (10 - p) (p - 5) 0 + α • BraidClosure.mkR3 p 0 0)
      · simp only [hInterp, hmk0, β]; ring
      · simp only [hInterp, hmk1, β]; ring
      · simp only [hInterp, hmk2]
        have hζ : m4ζ (p + 2 * (5 - p) * β) (-(5 - p) * β) = z3 := by
          dsimp only [m4ζ, z3]
          have h1 : p + 2 * (5 - p) * β - 5 ≤ -(-(5 - p) * β) := by
            rcases hp with rfl | rfl | rfl | rfl <;> linarith
          have h2 : -(5 - p) * β - 11 ≤ -(-(5 - p) * β) := by
            rcases hp with rfl | rfl | rfl | rfl <;> linarith
          have h3 : 0 ≤ -(-(5 - p) * β) := by
            rcases hp with rfl | rfl | rfl | rfl <;> linarith
          rw [max_eq_left h1, max_eq_right h2, max_eq_right h3]
          ring
        rw [hζ]; ring
    rw [hF_eval, hS0, hS1, hS2, hS3, hS4]

  
  let inBraidBoxBool : ℤ × ℤ × ℤ → Bool := fun q =>
    decide (4 ≤ q.1 ∧ q.1 ≤ 16 ∧ 0 ≤ -q.2.2 ∧ -q.2.2 ≤ 44 ∧
      0 ≤ q.2.1 ∧ q.2.1 ≤ 4 ∧ q.2.1 ≤ 4 * (-q.2.2) ∧ q.2.1 ≤ 4 * (44 - (-q.2.2)))
  let edgeClassBool : ℕ → Bool := fun i =>
    let P := conwayQ4.getD i (0, 0, 0)
    let Q := conwayQ4.getD ((i + 1) % 78) (0, 0, 0)
    let P' := planarConwayQ4.getD i (0, 0, 0)
    let Q' := planarConwayQ4.getD ((i + 1) % 78) (0, 0, 0)
    (inBraidBoxBool P && inBraidBoxBool Q &&
      decide (P' = (P.1, -P.2.2, P.2.1)) && decide (Q' = (Q.1, -Q.2.2, Q.2.1))) ||
    ([1, 2, 3, 4] : List ℤ).any (fun p =>
      decide (P = (4 * p, 0, -44) ∧ Q = (4 * p, 400, -44) ∧
        P' = (4 * p, 44, 0) ∧ Q' = (40 - 4 * p, 64 - 4 * p, 0))) ||
    ([1, 2, 3, 4] : List ℤ).any (fun p =>
      decide (P = (4 * p, 400, -44) ∧ Q = (4 * p, 400, 0) ∧
        P' = (40 - 4 * p, 64 - 4 * p, 0) ∧ Q' = (40 - 4 * p, 4 * p - 20, 0))) ||
    ([1, 2, 3, 4] : List ℤ).any (fun p =>
      decide (P = (4 * p, 400, 0) ∧ Q = (4 * p, 0, 0) ∧
        P' = (40 - 4 * p, 4 * p - 20, 0) ∧ Q' = (4 * p, 0, 0)))
  have hLenCQ4 : conwayQ4.length = 78 := rfl
  have hLenPQ4 : planarConwayQ4.length = 78 := rfl
  have hCertBool : (List.range 78).all edgeClassBool = true := rfl

  have hQ4Braid : ∀ q : ℤ × ℤ × ℤ, inBraidBoxBool q = true → InBraidBox (Φ₀.H 1 (q4ToR3 q)) := by
    intro q hq
    dsimp only [inBraidBoxBool] at hq
    rw [decide_eq_true_eq] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have r1 : (4 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h1
    have r2 : (q.1 : ℝ) ≤ 16 := by exact_mod_cast h2
    have r3 : (0 : ℝ) ≤ -(q.2.2 : ℝ) := by exact_mod_cast h3
    have r4 : -(q.2.2 : ℝ) ≤ 44 := by exact_mod_cast h4
    have r5 : (0 : ℝ) ≤ (q.2.1 : ℝ) := by exact_mod_cast h5
    have r6 : (q.2.1 : ℝ) ≤ 4 := by exact_mod_cast h6
    have r7 : (q.2.1 : ℝ) ≤ 4 * -(q.2.2 : ℝ) := by exact_mod_cast h7
    have r8 : (q.2.1 : ℝ) ≤ 4 * (44 - -(q.2.2 : ℝ)) := by exact_mod_cast h8
    dsimp only [InBraidBox, q4ToR3]
    rw [hΦ₀_one]
    simp only [hmk0, hmk1, hmk2]
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

  have hEdgeSeg : ∀ (i : ℕ), i < 78 → ∀ (α : ℝ), 0 ≤ α → α ≤ 1 →
      F ((1 - α) • q4ToR3 (conwayQ4.getD i (0, 0, 0)) +
          α • q4ToR3 (conwayQ4.getD ((i + 1) % 78) (0, 0, 0))) =
        (1 - α) • q4ToR3 (planarConwayQ4.getD i (0, 0, 0)) +
          α • q4ToR3 (planarConwayQ4.getD ((i + 1) % 78) (0, 0, 0)) := by
    intro i hi α hα0 hα1
    have hEdgeB : edgeClassBool i = true :=
      List.all_eq_true.mp hCertBool i (List.mem_range.mpr hi)
    dsimp only [edgeClassBool] at hEdgeB
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hEdgeB
    have hCastP : ∀ p : ℤ, p ∈ ([1, 2, 3, 4] : List ℤ) →
        ((p : ℝ) = 1 ∨ (p : ℝ) = 2 ∨ (p : ℝ) = 3 ∨ (p : ℝ) = 4) := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    rcases hEdgeB with ((⟨⟨⟨hbP, hbQ⟩, hP'⟩, hQ'⟩ | ⟨p, hp, hP, hQ, hP', hQ'⟩) |
        ⟨p, hp, hP, hQ, hP', hQ'⟩) | ⟨p, hp, hP, hQ, hP', hQ'⟩
    · rw [hClass0 _ _ α hα0 hα1 (hQ4Braid _ hbP) (hQ4Braid _ hbQ), hP', hQ']
      have hRotQ4 : ∀ u : ℤ × ℤ × ℤ, Φ₀.H 1 (q4ToR3 u) = q4ToR3 (u.1, -u.2.2, u.2.1) := by
        intro u
        dsimp only [q4ToR3]
        rw [hΦ₀_one, hmk0, hmk1, hmk2]
        apply mkR3_eq <;> (push_cast; ring)
      rw [hRotQ4, hRotQ4]
    · rw [hP, hQ, hP', hQ']
      have e1 : q4ToR3 (4 * p, 0, -44) = BraidClosure.mkR3 (p : ℝ) 0 (-11) := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e2 : q4ToR3 (4 * p, 400, -44) = BraidClosure.mkR3 (p : ℝ) 100 (-11) := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e3 : q4ToR3 (4 * p, 44, 0) = BraidClosure.mkR3 (p : ℝ) 11 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e4 : q4ToR3 (40 - 4 * p, 64 - 4 * p, 0) =
          BraidClosure.mkR3 (10 - (p : ℝ)) (16 - (p : ℝ)) 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      rw [e1, e2, e3, e4]
      exact hClass1 (p : ℝ) α (hCastP p hp) hα0 hα1
    · rw [hP, hQ, hP', hQ']
      have e1 : q4ToR3 (4 * p, 400, -44) = BraidClosure.mkR3 (p : ℝ) 100 (-11) := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e2 : q4ToR3 (4 * p, 400, 0) = BraidClosure.mkR3 (p : ℝ) 100 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e3 : q4ToR3 (40 - 4 * p, 64 - 4 * p, 0) =
          BraidClosure.mkR3 (10 - (p : ℝ)) (16 - (p : ℝ)) 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e4 : q4ToR3 (40 - 4 * p, 4 * p - 20, 0) =
          BraidClosure.mkR3 (10 - (p : ℝ)) ((p : ℝ) - 5) 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      rw [e1, e2, e3, e4]
      exact hClass2 (p : ℝ) α (hCastP p hp) hα0 hα1
    · rw [hP, hQ, hP', hQ']
      have e1 : q4ToR3 (4 * p, 400, 0) = BraidClosure.mkR3 (p : ℝ) 100 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e2 : q4ToR3 (4 * p, 0, 0) = BraidClosure.mkR3 (p : ℝ) 0 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      have e3 : q4ToR3 (40 - 4 * p, 4 * p - 20, 0) =
          BraidClosure.mkR3 (10 - (p : ℝ)) ((p : ℝ) - 5) 0 := by
        dsimp only [q4ToR3]; apply mkR3_eq <;> (push_cast; ring)
      rw [e1, e2, e3]
      exact hClass3 (p : ℝ) α (hCastP p hp) hα0 hα1

  
  have hPlCurve78 : ∀ (V : List (ℤ × ℤ × ℤ)), V.length = 78 → ∀ (t : ℝ),
      let s : ℝ := t - (78 : ℝ) * Int.floor (t / (78 : ℝ))
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - k
      plCurve (V.map q4ToR3) t =
        (1 - α) • q4ToR3 (V.getD (k % 78) (0, 0, 0)) +
          α • q4ToR3 (V.getD ((k + 1) % 78) (0, 0, 0)) := by
    intro V hV t
    have hL : (V.map q4ToR3).length = 78 := by rw [List.length_map, hV]
    have hL0 : (V.map q4ToR3).length ≠ 0 := by omega
    dsimp only [plCurve]
    simp only [hL0, ↓reduceDIte, List.getElem_map]
    rw [List.getElem_eq_getD (0, 0, 0), List.getElem_eq_getD (0, 0, 0), hL]
    norm_cast

  have hCurve : ∀ t : ℝ, F (plCurve conwayKnot.vertices t) = plCurve planarConwayKnot.vertices t := by
    intro t
    rw [hConwayQ4, hPlanarQ4, hPlCurve78 conwayQ4 hLenCQ4 t, hPlCurve78 planarConwayQ4 hLenPQ4 t]
    let s : ℝ := t - (78 : ℝ) * Int.floor (t / (78 : ℝ))
    let k : ℕ := (Int.floor s).toNat
    let α : ℝ := s - k
    have hs0 : 0 ≤ s := by
      dsimp only [s]
      have hf : (Int.floor (t / (78 : ℝ)) : ℝ) ≤ t / (78 : ℝ) := Int.floor_le _
      linarith
    have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hk_eq : (k : ℝ) = (Int.floor s : ℝ) := by
      dsimp only [k]
      exact_mod_cast Int.toNat_of_nonneg hfl0
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      rw [hk_eq]
      exact sub_nonneg.mpr (Int.floor_le s)
    have hα1 : α ≤ 1 := by
      dsimp only [α]
      rw [hk_eq]
      have hlt : s < (Int.floor s : ℝ) + 1 := Int.lt_floor_add_one s
      linarith
    have hmod : (k + 1) % 78 = (k % 78 + 1) % 78 := by omega
    rw [hmod]
    exact hEdgeSeg (k % 78) (Nat.mod_lt k (by omega)) α hα0 hα1

  have hLenC : conwayKnot.vertices.length = 78 := by
    rw [hConwayQ4, List.length_map, hLenCQ4]
  have hLenP : planarConwayKnot.vertices.length = 78 := by
    rw [hPlanarQ4, List.length_map, hLenPQ4]

  have hImg : F '' conwayKnot.image = planarConwayKnot.image := by
    dsimp only [PLKnot.image]
    rw [hLenC, hLenP, Set.image_image]
    exact Set.image_congr (fun t _ => hCurve t)

  refine ⟨topSymm Φ_tot, ?_⟩
  dsimp only [topSymm, F] at hImg ⊢
  rw [← hImg, Set.image_image]
  simp only [Φ_tot.inv_left 1, Set.image_id']


theorem planar_conway_smooth_rounding_model (hPlanarQ4 : planarConwayKnot.vertices = planarConwayQ4.map q4ToR3)
    (hSimple : planarConwayKnot.IsSimple)
    (hValid : ValidRoundingRadius planarConwayKnot.vertices (1 / 16 : ℝ)) :
    ∃ Ctilde : Knot, IsSmoothRoundedPlanarModel Ctilde :=
by
  
  
  
  have hsymm_symm : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    have hx : 1 - (1 - x) = x := by ring
    rw [hx]
    ring
  have hsymm_le_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hsymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hsymm_mono : Monotone symmStep := by
    intro x y hxy
    unfold symmStep
    have h1 := Real.smoothTransition.monotone hxy
    have h2 := Real.smoothTransition.monotone (show 1 - y ≤ 1 - x by linarith)
    linarith
  have hsymm_half : symmStep (1 / 2) = 1 / 2 := by
    have h1 := hsymm_symm (1 / 2)
    norm_num at h1 ⊢
    linarith
  let h : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
    dsimp [h, symmStep]
    fun_prop
  have hh_odd : ∀ σ : ℝ, h (-σ) = -h σ := by
    intro σ
    dsimp only [h]
    have harg : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
    rw [harg, hsymm_symm]
    ring
  have hh_le_neg_one : ∀ σ : ℝ, σ ≤ -1 → h σ = -1 := by
    intro σ hσ
    dsimp only [h]
    rw [hsymm_le_zero _ (by linarith)]
    ring
  have hh_bounds : ∀ σ : ℝ, -1 ≤ h σ ∧ h σ ≤ 1 := by
    intro σ
    dsimp only [h]
    obtain ⟨h0, h1⟩ := hsymm_bounds ((σ + 1) / 2)
    constructor <;> linarith
  have hh_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ h σ := by
    intro σ hσ
    dsimp only [h]
    have hm := hsymm_mono (show (1 : ℝ) / 2 ≤ (σ + 1) / 2 by linarith)
    linarith [hsymm_half]
  have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (h w) w := by
    intro w
    have h1 := (Continuous.integral_hasStrictDerivAt hh_smooth.continuous (-1) w).hasDerivAt
    exact h1.const_add (1 : ℝ)
  have hSAU_diff : Differentiable ℝ smoothAbsUnit := fun w => (hSAU_deriv w).differentiableAt
  have hSAU_deriv_eq : deriv smoothAbsUnit = h := by
    ext w
    exact (hSAU_deriv w).deriv
  have hSAU_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    induction m with
    | zero => exact contDiff_zero.mpr hSAU_diff.continuous
    | succ m _ =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
      rw [contDiff_succ_iff_deriv]
      refine ⟨hSAU_diff, by simp, ?_⟩
      rw [hSAU_deriv_eq]
      exact hh_smooth.of_le (by simp)
  have hSAU_neg_one : smoothAbsUnit (-1) = 1 := by
    simp [smoothAbsUnit, intervalIntegral.integral_same]
  have hSAU_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let D : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hD_deriv : ∀ w : ℝ, HasDerivAt D 0 w := by
      intro w
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) w := (hasDerivAt_id w).neg
      have hcomp : HasDerivAt (fun x : ℝ => smoothAbsUnit (-x)) (h (-w) * (-1)) w :=
        (hSAU_deriv (-w)).comp w hneg
      convert hcomp.sub (hSAU_deriv w) using 1
      rw [hh_odd w]
      ring
    have hD_diff : Differentiable ℝ D := fun w => (hD_deriv w).differentiableAt
    have hD_zero : ∀ w : ℝ, deriv D w = 0 := fun w => (hD_deriv w).deriv
    intro w
    have hEq := is_const_of_deriv_eq_zero hD_diff hD_zero w 0
    dsimp [D] at hEq
    norm_num at hEq
    linarith
  have hSAU_one : smoothAbsUnit 1 = 1 := by
    have h1 := hSAU_even 1
    linarith [hSAU_neg_one]
  have hSAU_left : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -1 * w := by
    let L : ℝ → ℝ := fun w => smoothAbsUnit w + w
    have hL_deriv : ∀ w : ℝ, HasDerivAt L (h w + 1) w :=
      fun w => (hSAU_deriv w).add (hasDerivAt_id w)
    have hL_diff : Differentiable ℝ L := fun w => (hL_deriv w).differentiableAt
    have hL_mono : MonotoneOn L (Set.Iic (-1 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic (-1)) hL_diff.continuous.continuousOn
        hL_diff.differentiableOn
      intro x hx
      rw [interior_Iic] at hx
      rw [(hL_deriv x).deriv, hh_le_neg_one x (le_of_lt hx)]
      norm_num
    have hL_anti : AntitoneOn L (Set.Iic (-1 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic (-1)) hL_diff.continuous.continuousOn
        hL_diff.differentiableOn
      intro x hx
      rw [interior_Iic] at hx
      rw [(hL_deriv x).deriv, hh_le_neg_one x (le_of_lt hx)]
      norm_num
    intro w hw
    have hw_mem : w ∈ Set.Iic (-1 : ℝ) := Set.mem_Iic.mpr hw
    have h1_mem : (-1 : ℝ) ∈ Set.Iic (-1 : ℝ) := Set.mem_Iic.mpr (le_refl (-1))
    have hle1 := hL_mono hw_mem h1_mem hw
    have hle2 := hL_anti hw_mem h1_mem hw
    dsimp [L] at hle1 hle2
    linarith [hSAU_neg_one]
  have hSAU_right : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
    intro w hw
    rw [← hSAU_even w, hSAU_left (-w) (by linarith)]
    ring
  have hSAU_ge_self : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
    let F : ℝ → ℝ := fun w => smoothAbsUnit w - w
    have hF_deriv : ∀ w : ℝ, HasDerivAt F (h w - 1) w :=
      fun w => (hSAU_deriv w).sub (hasDerivAt_id w)
    have hF_diff : Differentiable ℝ F := fun w => (hF_deriv w).differentiableAt
    have hF_anti : Antitone F := by
      apply antitone_of_deriv_nonpos hF_diff
      intro w
      rw [(hF_deriv w).deriv]
      linarith [(hh_bounds w).2]
    intro w
    by_cases hw : w ≤ 1
    · have hle := hF_anti hw
      dsimp [F] at hle
      linarith [hSAU_one]
    · rw [hSAU_right w (by linarith)]
  have hSAU_ge_abs : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
    intro w
    rw [abs_le]
    refine ⟨?_, hSAU_ge_self w⟩
    have h1 := hSAU_ge_self (-w)
    rw [hSAU_even] at h1
    linarith
  have hSAU_le_one : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hIcc : MonotoneOn smoothAbsUnit (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hSAU_diff.continuous.continuousOn
        hSAU_diff.differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      rw [hSAU_deriv_eq]
      exact hh_nonneg x (le_of_lt hx.1)
    intro w hw
    rw [abs_le] at hw
    by_cases hw0 : 0 ≤ w
    · have hle := hIcc ⟨hw0, hw.2⟩ ⟨by norm_num, by norm_num⟩ hw.2
      linarith [hSAU_one]
    · have hle := hIcc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith : -w ≤ 1)
      rw [hSAU_even] at hle
      linarith [hSAU_one]
  let g : ℝ → ℝ := smoothAbs (1 / 16 : ℝ)
  have hg_eq : ∀ u : ℝ, g u = (1 / 16 : ℝ) * smoothAbsUnit (16 * u) := by
    intro u
    dsimp [g, smoothAbs]
    rw [if_neg (by norm_num)]
    congr 2
    ring
  have hg_eq_fun : g = fun u => (1 / 16 : ℝ) * smoothAbsUnit (16 * u) := funext hg_eq
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hg_eq_fun]
    exact contDiff_const.mul (hSAU_smooth.comp (contDiff_const.mul contDiff_id))
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (2 * symmStep (8 * u + 1 / 2) - 1) u := by
    intro u
    rw [hg_eq_fun]
    have hlin : HasDerivAt (fun x : ℝ => 16 * x) 16 u := by
      have h1 : HasDerivAt (fun x : ℝ => 16 * x) (16 * 1) u :=
        (hasDerivAt_id u).const_mul (16 : ℝ)
      rw [mul_one] at h1
      exact h1
    have hcomp := ((hSAU_deriv (16 * u)).comp u hlin).const_mul (1 / 16 : ℝ)
    have hval : (1 / 16 : ℝ) * (h (16 * u) * 16) = 2 * symmStep (8 * u + 1 / 2) - 1 := by
      change (1 / 16 : ℝ) * ((2 * symmStep ((16 * u + 1) / 2) - 1) * 16) =
        2 * symmStep (8 * u + 1 / 2) - 1
      have harg : (16 * u + 1) / 2 = 8 * u + 1 / 2 := by ring
      rw [harg]
      ring
    rw [hval] at hcomp
    exact hcomp
  have hg_left : ∀ u : ℝ, u ≤ -(1 / 16 : ℝ) → g u = -u := by
    intro u hu
    rw [hg_eq u, hSAU_left (16 * u) (by linarith)]
    ring
  have hg_right : ∀ u : ℝ, (1 / 16 : ℝ) ≤ u → g u = u := by
    intro u hu
    rw [hg_eq u, hSAU_right (16 * u) (by linarith)]
    ring
  have hg_ge_abs : ∀ u : ℝ, |u| ≤ g u := by
    intro u
    rw [hg_eq u]
    have h1 := hSAU_ge_abs (16 * u)
    have habs : |16 * u| = 16 * |u| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hg_le : ∀ u : ℝ, |u| ≤ (1 / 16 : ℝ) → g u ≤ (1 / 16 : ℝ) := by
    intro u hu
    rw [hg_eq u]
    have habs : |16 * u| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      linarith
    have h1 := hSAU_le_one (16 * u) habs
    linarith

  
  
  
  let V : List R3 := planarConwayKnot.vertices
  have hLenQ4 : planarConwayQ4.length = 78 := rfl
  have hLenV : V.length = 78 := by
    dsimp [V]
    rw [hPlanarQ4, List.length_map, hLenQ4]
  have hVne : V.length ≠ 0 := by omega
  have hVR : (V.length : ℝ) = 78 := by exact_mod_cast hLenV
  have hVZ : (V.length : ℤ) = 78 := by exact_mod_cast hLenV
  have hModLt : ∀ m : ℤ, (m % 78).toNat < V.length := fun m => by
    rw [hLenV]
    omega
  let vZ : ℤ → R3 := fun m => V[(m % 78).toNat]'(hModLt m)
  have hGetEq : ∀ (a b : ℕ) (ha : a < V.length) (hb : b < V.length),
      a = b → V[a]'ha = V[b]'hb := by
    rintro a _ ha hb rfl
    rfl
  have hvZ_per : ∀ m : ℤ, vZ (m + 78) = vZ m := fun m => hGetEq _ _ _ _ (by omega)
  have hvZ_nat : ∀ (i : ℕ) (hi : i < V.length), vZ (i : ℤ) = V[i]'hi :=
    fun i hi => hGetEq _ _ _ _ (by rw [hLenV] at hi; omega)
  let sFn : ℝ → ℝ := fun t => 78 * t / (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hsFn_cont : Continuous sFn := by
    dsimp [sFn]
    fun_prop
  have hsFn_deriv : ∀ t : ℝ, HasDerivAt sFn (78 / (2 * Real.pi)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 78 * x / (2 * Real.pi)) (78 * 1 / (2 * Real.pi)) t :=
      ((hasDerivAt_id t).const_mul (78 : ℝ)).div_const (2 * Real.pi)
    rw [mul_one] at h1
    exact h1
  have hsFn_inj : ∀ t₁ t₂ : ℝ, sFn t₁ = sFn t₂ → t₁ = t₂ := by
    intro t₁ t₂ heq
    dsimp [sFn] at heq
    field_simp [h2pi_ne] at heq
    linarith
  have hsFn_add_per : ∀ t : ℝ, sFn (t + 2 * Real.pi) = sFn t + 78 := by
    intro t
    dsimp [sFn]
    field_simp [h2pi_ne]
  have hsFn_sub_per : ∀ t : ℝ, sFn (t - 2 * Real.pi) = sFn t - 78 := by
    intro t
    dsimp [sFn]
    field_simp [h2pi_ne]
  have hScale_le_iff : ∀ a t : ℝ, (2 * Real.pi / 78) * a ≤ t ↔ a ≤ sFn t := by
    intro a t
    have hc1 : (0 : ℝ) < 78 / (2 * Real.pi) := div_pos (by norm_num) h2pi_pos
    have hc2 : (0 : ℝ) < 2 * Real.pi / 78 := div_pos h2pi_pos (by norm_num)
    constructor
    · intro hle
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hc1)
      have hlhs : (78 / (2 * Real.pi)) * ((2 * Real.pi / 78) * a) = a := by
        field_simp [h2pi_ne]
      have hrhs : (78 / (2 * Real.pi)) * t = sFn t := by dsimp [sFn]; ring
      linarith
    · intro hle
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hc2)
      have hrhs : (2 * Real.pi / 78) * sFn t = t := by
        dsimp [sFn]
        field_simp [h2pi_ne]
      linarith
  have hScale_ge_iff : ∀ b t : ℝ, t ≤ (2 * Real.pi / 78) * b ↔ sFn t ≤ b := by
    intro b t
    have hc1 : (0 : ℝ) < 78 / (2 * Real.pi) := div_pos (by norm_num) h2pi_pos
    have hc2 : (0 : ℝ) < 2 * Real.pi / 78 := div_pos h2pi_pos (by norm_num)
    constructor
    · intro hle
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hc1)
      have hrhs : (78 / (2 * Real.pi)) * ((2 * Real.pi / 78) * b) = b := by
        field_simp [h2pi_ne]
      have hlhs : (78 / (2 * Real.pi)) * t = sFn t := by dsimp [sFn]; ring
      linarith
    · intro hle
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hc2)
      have hlhs : (2 * Real.pi / 78) * sFn t = t := by
        dsimp [sFn]
        field_simp [h2pi_ne]
      linarith
  have hScale_lt_iff : ∀ a t : ℝ, (2 * Real.pi / 78) * a < t ↔ a < sFn t := by
    intro a t
    rw [← not_le, ← not_le, hScale_ge_iff]
  have hScale_gt_iff : ∀ b t : ℝ, t < (2 * Real.pi / 78) * b ↔ sFn t < b := by
    intro b t
    rw [← not_le, ← not_le, hScale_le_iff]

  let γ : ℝ → R3 := smoothCornerRound V (1 / 16 : ℝ)
  have hγ_eval : ∀ t : ℝ,
      let k := Int.floor (sFn t + 1 / 2)
      let u := sFn t - (k : ℝ)
      γ t = vZ k + (u / 2) • ((vZ k - vZ (k - 1)) + (vZ (k + 1) - vZ k)) +
        (g u / 2) • ((vZ (k + 1) - vZ k) - (vZ k - vZ (k - 1))) := by
    intro t
    dsimp only [γ, smoothCornerRound]
    rw [dif_neg hVne]
    have hs_eq : (V.length : ℝ) * t / (2 * Real.pi) = sFn t := by rw [hVR]
    simp only [hs_eq, hVZ]
    set k : ℤ := Int.floor (sFn t + 1 / 2)
    have hprev : V[((k % 78).toNat + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVne)) =
        vZ (k - 1) := hGetEq _ _ _ _ (by rw [hLenV]; omega)
    have hcurr : V[(k % 78).toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVne)) =
        vZ k := hGetEq _ _ _ _ (by rw [hLenV]; omega)
    have hnext : V[((k % 78).toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVne)) =
        vZ (k + 1) := hGetEq _ _ _ _ (by rw [hLenV]; omega)
    rw [hprev, hcurr, hnext]

  have hpl_eval : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((m : ℝ) + α) = vZ m + α • (vZ (m + 1) - vZ m) := by
    intro m α hα0 hα1
    dsimp only [plCurve]
    rw [dif_neg hVne]
    let q : ℤ := m / 78
    let r : ℕ := (m % 78).toNat
    have hm_decomp : m = 78 * q + (r : ℤ) := by omega
    have hm_real : (m : ℝ) = 78 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hm_decomp
    have hr_lt : r < 78 := by omega
    have hr_real_lo : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr_real_hi : (r : ℝ) ≤ 77 := by exact_mod_cast (by omega : r ≤ 77)
    have hfl1 : Int.floor (((m : ℝ) + α) / (V.length : ℝ)) = q := by
      rw [hVR, Int.floor_eq_iff]
      rw [hm_real]
      constructor <;> linarith
    have hs_eq : ((m : ℝ) + α) - (V.length : ℝ) *
        (Int.floor (((m : ℝ) + α) / (V.length : ℝ)) : ℝ) = (r : ℝ) + α := by
      rw [hfl1, hVR, hm_real]
      ring
    have hfl2 : Int.floor ((r : ℝ) + α) = (r : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have htoNat2 : (Int.floor ((r : ℝ) + α)).toNat = r := by
      rw [hfl2]
      omega
    have hv0 : V[r % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVne)) = vZ m :=
      hGetEq _ _ _ _ (by rw [hLenV]; omega)
    have hv1 : V[(r + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVne)) = vZ (m + 1) :=
      hGetEq _ _ _ _ (by rw [hLenV]; omega)
    simp only [hs_eq, htoNat2, hv0, hv1]
    module

  
  
  
  let Fm : ℤ → ℝ → R3 := fun m t =>
    let u := sFn t - (m : ℝ)
    vZ m + (u / 2) • ((vZ m - vZ (m - 1)) + (vZ (m + 1) - vZ m)) +
      (g u / 2) • ((vZ (m + 1) - vZ m) - (vZ m - vZ (m - 1)))
  let Gm : ℤ → ℝ → R3 := fun m t =>
    vZ m + (sFn t - (m : ℝ)) • (vZ (m + 1) - vZ m)

  have hFm_smooth : ∀ m : ℤ, ContDiff ℝ (⊤ : ℕ∞) (Fm m) := by
    intro m
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => sFn t - (m : ℝ)) := by
      dsimp [sFn]
      fun_prop
    have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (sFn t - (m : ℝ)) / 2) :=
      hu.div_const 2
    have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => g (sFn t - (m : ℝ)) / 2) :=
      (hg_smooth.comp hu).div_const 2
    exact (contDiff_const.add (hc1.smul contDiff_const)).add (hc2.smul contDiff_const)

  have hGm_smooth : ∀ m : ℤ, ContDiff ℝ (⊤ : ℕ∞) (Gm m) := by
    intro m
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => sFn t - (m : ℝ)) := by
      dsimp [sFn]
      fun_prop
    exact contDiff_const.add (hu.smul contDiff_const)

  have hFm_deriv : ∀ (m : ℤ) (t : ℝ),
      let θ := symmStep (8 * (sFn t - (m : ℝ)) + 1 / 2)
      HasDerivAt (Fm m) ((78 / (2 * Real.pi)) •
        ((1 - θ) • (vZ m - vZ (m - 1)) + θ • (vZ (m + 1) - vZ m))) t := by
    intro m t
    set u : ℝ := sFn t - (m : ℝ)
    set θ : ℝ := symmStep (8 * u + 1 / 2)
    have hu_d : HasDerivAt (fun x : ℝ => sFn x - (m : ℝ)) (78 / (2 * Real.pi)) t := by
      convert (hsFn_deriv t).sub_const (m : ℝ) using 1
    have hc1_d : HasDerivAt (fun x : ℝ => (sFn x - (m : ℝ)) / 2)
        ((78 / (2 * Real.pi)) / 2) t := hu_d.div_const 2
    have hc2_d : HasDerivAt (fun x : ℝ => g (sFn x - (m : ℝ)) / 2)
        (((2 * θ - 1) * (78 / (2 * Real.pi))) / 2) t := by
      exact ((hg_deriv u).comp t hu_d).div_const 2
    have hsum_d := ((hc1_d.smul_const ((vZ m - vZ (m - 1)) + (vZ (m + 1) - vZ m))).const_add (vZ m)).add
      (hc2_d.smul_const ((vZ (m + 1) - vZ m) - (vZ m - vZ (m - 1))))
    convert hsum_d using 1
    module

  have hGm_deriv : ∀ (m : ℤ) (t : ℝ),
      HasDerivAt (Gm m) ((78 / (2 * Real.pi)) • (vZ (m + 1) - vZ m)) t := by
    intro m t
    have hu_d : HasDerivAt (fun x : ℝ => sFn x - (m : ℝ)) (78 / (2 * Real.pi)) t := by
      convert (hsFn_deriv t).sub_const (m : ℝ) using 1
    exact (hu_d.smul_const (vZ (m + 1) - vZ m)).const_add (vZ m)

  have hγ_eq_Fm : ∀ (m : ℤ) (t : ℝ),
      (m : ℝ) - 1 / 2 ≤ sFn t → sFn t < (m : ℝ) + 1 / 2 → γ t = Fm m t := by
    intro m t hlo hhi
    have hfl : Int.floor (sFn t + 1 / 2) = m := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hev := hγ_eval t
    dsimp only at hev
    rw [hfl] at hev
    exact hev

  have hγ_eq_Gm : ∀ (m : ℤ) (t : ℝ),
      (m : ℝ) + 1 / 16 ≤ sFn t → sFn t ≤ (m : ℝ) + 15 / 16 → γ t = Gm m t := by
    intro m t hlo hhi
    by_cases hlt : sFn t < (m : ℝ) + 1 / 2
    · rw [hγ_eq_Fm m t (by linarith) hlt]
      dsimp only [Fm, Gm]
      rw [hg_right (sFn t - (m : ℝ)) (by linarith)]
      module
    · have hge : (m : ℝ) + 1 / 2 ≤ sFn t := le_of_not_gt hlt
      have hm1_lo : ((m + 1 : ℤ) : ℝ) - 1 / 2 ≤ sFn t := by push_cast; linarith
      have hm1_hi : sFn t < ((m + 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
      rw [hγ_eq_Fm (m + 1) t hm1_lo hm1_hi]
      dsimp only [Fm, Gm]
      have hu' : sFn t - ((m + 1 : ℤ) : ℝ) ≤ -(1 / 16 : ℝ) := by push_cast; linarith
      rw [hg_left _ hu']
      have hv_prev : vZ (m + 1 - 1) = vZ m := by ring_nf
      rw [hv_prev]
      push_cast
      module

  have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    let m : ℤ := Int.floor (sFn t₀)
    have hm_le : (m : ℝ) ≤ sFn t₀ := Int.floor_le (sFn t₀)
    have hm_lt : sFn t₀ < (m : ℝ) + 1 := Int.lt_floor_add_one (sFn t₀)
    by_cases h1 : sFn t₀ < (m : ℝ) + 1 / 4
    · let U : Set ℝ := {t | (m : ℝ) - 1 / 2 < sFn t ∧ sFn t < (m : ℝ) + 1 / 2}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const hsFn_cont).inter (isOpen_lt hsFn_cont continuous_const)
      have ht₀U : t₀ ∈ U := ⟨by linarith, by linarith⟩
      have hev : γ =ᶠ[nhds t₀] Fm m :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds ht₀U) (fun t ht => hγ_eq_Fm m t (le_of_lt ht.1) ht.2)
      exact (hFm_smooth m).contDiffAt.congr_of_eventuallyEq hev
    · by_cases h2 : (m : ℝ) + 3 / 4 < sFn t₀
      · let U : Set ℝ := {t | ((m + 1 : ℤ) : ℝ) - 1 / 2 < sFn t ∧ sFn t < ((m + 1 : ℤ) : ℝ) + 1 / 2}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const hsFn_cont).inter (isOpen_lt hsFn_cont continuous_const)
        have ht₀U : t₀ ∈ U := ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hev : γ =ᶠ[nhds t₀] Fm (m + 1) :=
          Filter.eventuallyEq_of_mem (hU_open.mem_nhds ht₀U) (fun t ht => hγ_eq_Fm (m + 1) t (le_of_lt ht.1) ht.2)
        exact (hFm_smooth (m + 1)).contDiffAt.congr_of_eventuallyEq hev
      · let W : Set ℝ := {t | (m : ℝ) + 1 / 16 < sFn t ∧ sFn t < (m : ℝ) + 15 / 16}
        have hW_open : IsOpen W :=
          (isOpen_lt continuous_const hsFn_cont).inter (isOpen_lt hsFn_cont continuous_const)
        have ht₀W : t₀ ∈ W := ⟨by linarith, by linarith⟩
        have hev : γ =ᶠ[nhds t₀] Gm m :=
          Filter.eventuallyEq_of_mem (hW_open.mem_nhds ht₀W)
            (fun t ht => hγ_eq_Gm m t (le_of_lt ht.1) (le_of_lt ht.2))
        exact (hGm_smooth m).contDiffAt.congr_of_eventuallyEq hev

  have hγ_per : ∀ t : ℝ, γ (t + 2 * Real.pi) = γ t := by
    intro t
    have hev1 := hγ_eval (t + 2 * Real.pi)
    have hev2 := hγ_eval t
    dsimp only at hev1 hev2
    set k : ℤ := Int.floor (sFn t + 1 / 2)
    have hfl : Int.floor (sFn (t + 2 * Real.pi) + 1 / 2) = k + 78 := by
      rw [hsFn_add_per, Int.floor_eq_iff]
      have hk1 : (k : ℝ) ≤ sFn t + 1 / 2 := Int.floor_le (sFn t + 1 / 2)
      have hk2 : sFn t + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (sFn t + 1 / 2)
      constructor <;> push_cast <;> linarith
    have hu_eq : sFn (t + 2 * Real.pi) - ((k + 78 : ℤ) : ℝ) = sFn t - (k : ℝ) := by
      rw [hsFn_add_per]
      push_cast
      ring
    have hv_prev : vZ (k + 78 - 1) = vZ (k - 1) := by
      rw [show k + 78 - 1 = (k - 1) + 78 by ring, hvZ_per]
    have hv_next : vZ (k + 78 + 1) = vZ (k + 1) := by
      rw [show k + 78 + 1 = (k + 1) + 78 by ring, hvZ_per]
    rw [hfl, hu_eq, hvZ_per k, hv_prev, hv_next] at hev1
    exact hev1.trans hev2.symm

  have hγ_vel : ∀ (k : ℤ) (t : ℝ),
      (k : ℝ) - 15 / 16 < sFn t → sFn t < (k : ℝ) + 15 / 16 →
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        deriv γ t = (78 / (2 * Real.pi)) •
          ((1 - θ) • (vZ k - vZ (k - 1)) + θ • (vZ (k + 1) - vZ k)) := by
    intro k t hlo hhi
    by_cases h1 : sFn t < (k : ℝ) - 1 / 4
    · let W : Set ℝ := {x | ((k - 1 : ℤ) : ℝ) + 1 / 16 < sFn x ∧ sFn x < ((k - 1 : ℤ) : ℝ) + 15 / 16}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const hsFn_cont).inter (isOpen_lt hsFn_cont continuous_const)
      have htW : t ∈ W := ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hev : γ =ᶠ[nhds t] Gm (k - 1) :=
        Filter.eventuallyEq_of_mem (hW_open.mem_nhds htW)
          (fun x hx => hγ_eq_Gm (k - 1) x (le_of_lt hx.1) (le_of_lt hx.2))
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hev.deriv_eq, (hGm_deriv (k - 1) t).deriv]
      have hv_curr : vZ (k - 1 + 1) = vZ k := by ring_nf
      rw [hv_curr]
      module
    · by_cases h2 : (k : ℝ) + 1 / 4 < sFn t
      · let W : Set ℝ := {x | (k : ℝ) + 1 / 16 < sFn x ∧ sFn x < (k : ℝ) + 15 / 16}
        have hW_open : IsOpen W :=
          (isOpen_lt continuous_const hsFn_cont).inter (isOpen_lt hsFn_cont continuous_const)
        have htW : t ∈ W := ⟨by linarith, by linarith⟩
        have hev : γ =ᶠ[nhds t] Gm k :=
          Filter.eventuallyEq_of_mem (hW_open.mem_nhds htW)
            (fun x hx => hγ_eq_Gm k x (le_of_lt hx.1) (le_of_lt hx.2))
        refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [hev.deriv_eq, (hGm_deriv k t).deriv]
        module
      · let U : Set ℝ := {x | (k : ℝ) - 1 / 2 < sFn x ∧ sFn x < (k : ℝ) + 1 / 2}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const hsFn_cont).inter (isOpen_lt hsFn_cont continuous_const)
        have htU : t ∈ U := ⟨by linarith, by linarith⟩
        have hev : γ =ᶠ[nhds t] Fm k :=
          Filter.eventuallyEq_of_mem (hU_open.mem_nhds htU)
            (fun x hx => hγ_eq_Fm k x (le_of_lt hx.1) hx.2)
        refine ⟨symmStep (8 * (sFn t - (k : ℝ)) + 1 / 2), hsymm_bounds _, ?_⟩
        rw [hev.deriv_eq, (hFm_deriv k t).deriv]

  have hγ_straight : ∀ (k : ℤ) (t : ℝ),
      (k : ℝ) + 1 / 16 ≤ sFn t → sFn t ≤ (k : ℝ) + 15 / 16 →
      γ t = plCurve V (sFn t) ∧
      ∃ idx : Fin V.length, idx.val = (k % 78).toNat ∧ γ t ∈ truncSeg V (1 / 16 : ℝ) idx := by
    intro k t hlo hhi
    let α : ℝ := sFn t - (k : ℝ)
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    have hγ_gm : γ t = vZ k + α • (vZ (k + 1) - vZ k) := hγ_eq_Gm k t hlo hhi
    have hpl_eq : plCurve V (sFn t) = vZ k + α • (vZ (k + 1) - vZ k) := by
      have hs_decomp : sFn t = (k : ℝ) + α := by dsimp [α]; ring
      rw [hs_decomp, hpl_eval k α hα0 hα1]
    refine ⟨hγ_gm.trans hpl_eq.symm, ?_⟩
    let idx : Fin V.length := ⟨(k % 78).toNat, hModLt k⟩
    refine ⟨idx, rfl, ?_⟩
    have hv_idx0 : vZ (idx.val : ℤ) = vZ k := hGetEq _ _ _ _ (by dsimp [idx]; omega)
    have hv_idx1 : vZ ((idx.val : ℤ) + 1) = vZ (k + 1) := hGetEq _ _ _ _ (by dsimp [idx]; omega)
    have hP_lo : plCurve V ((idx.val : ℝ) + (1 / 16 : ℝ)) =
        vZ k + (1 / 16 : ℝ) • (vZ (k + 1) - vZ k) := by
      have h1 := hpl_eval (idx.val : ℤ) (1 / 16 : ℝ) (by norm_num) (by norm_num)
      rw [hv_idx0, hv_idx1] at h1
      exact h1
    have hP_hi : plCurve V ((idx.val : ℝ) + 1 - (1 / 16 : ℝ)) =
        vZ k + (15 / 16 : ℝ) • (vZ (k + 1) - vZ k) := by
      have harg : (idx.val : ℝ) + 1 - (1 / 16 : ℝ) = ((idx.val : ℤ) : ℝ) + (15 / 16 : ℝ) := by
        push_cast
        ring
      rw [harg, hpl_eval (idx.val : ℤ) (15 / 16 : ℝ) (by norm_num) (by norm_num), hv_idx0, hv_idx1]
    dsimp only [truncSeg]
    rw [mem_segment_iff_div]
    refine ⟨15 / 16 - α, α - 1 / 16, by dsimp [α]; linarith, by dsimp [α]; linarith,
      by norm_num, ?_⟩
    rw [hP_lo, hP_hi, hγ_gm]
    have hden : (15 / 16 - α) + (α - 1 / 16) = (7 / 8 : ℝ) := by ring
    rw [hden]
    module

  have hγ_corner : ∀ (k : ℤ) (t : ℝ),
      (k : ℝ) - 1 / 16 ≤ sFn t → sFn t ≤ (k : ℝ) + 1 / 16 →
      ∃ idx : Fin V.length, idx.val = (k % 78).toNat ∧ γ t ∈ cornerTri V (1 / 16 : ℝ) idx := by
    intro k t hlo hhi
    let idx : Fin V.length := ⟨(k % 78).toNat, hModLt k⟩
    refine ⟨idx, rfl, ?_⟩
    have hγ_fm : γ t = Fm k t := hγ_eq_Fm k t (by linarith) (by linarith)
    let u : ℝ := sFn t - (k : ℝ)
    have hu_abs : |u| ≤ (1 / 16 : ℝ) := abs_le.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hg_lo : |u| ≤ g u := hg_ge_abs u
    have hg_hi : g u ≤ (1 / 16 : ℝ) := hg_le u hu_abs
    have hu_le_g : u ≤ g u := le_trans (le_abs_self u) hg_lo
    have hnegu_le_g : -u ≤ g u := le_trans (neg_le_abs u) hg_lo
    have hv_idx_m1 : vZ ((idx.val : ℤ) - 1) = vZ (k - 1) := hGetEq _ _ _ _ (by dsimp [idx]; omega)
    have hv_idx0 : vZ (idx.val : ℤ) = vZ k := hGetEq _ _ _ _ (by dsimp [idx]; omega)
    have hv_idx1 : vZ ((idx.val : ℤ) + 1) = vZ (k + 1) := hGetEq _ _ _ _ (by dsimp [idx]; omega)
    let P0 : R3 := plCurve V ((idx.val : ℝ) - (1 / 16 : ℝ))
    let P1 : R3 := V[idx.val]'idx.isLt
    let P2 : R3 := plCurve V ((idx.val : ℝ) + (1 / 16 : ℝ))
    have hP0 : P0 = vZ k - (1 / 16 : ℝ) • (vZ k - vZ (k - 1)) := by
      dsimp only [P0]
      have harg : (idx.val : ℝ) - (1 / 16 : ℝ) = (((idx.val : ℤ) - 1 : ℤ) : ℝ) + (15 / 16 : ℝ) := by
        push_cast
        ring
      rw [harg, hpl_eval ((idx.val : ℤ) - 1) (15 / 16 : ℝ) (by norm_num) (by norm_num)]
      have hsubadd : (idx.val : ℤ) - 1 + 1 = (idx.val : ℤ) := by ring
      rw [hsubadd, hv_idx_m1, hv_idx0]
      module
    have hP1 : P1 = vZ k := rfl
    have hP2 : P2 = vZ k + (1 / 16 : ℝ) • (vZ (k + 1) - vZ k) := by
      dsimp only [P2]
      have h1 := hpl_eval (idx.val : ℤ) (1 / 16 : ℝ) (by norm_num) (by norm_num)
      rw [hv_idx0, hv_idx1] at h1
      exact h1
    let w0 : ℝ := 8 * (g u - u)
    let w1 : ℝ := 1 - 16 * g u
    let w2 : ℝ := 8 * (g u + u)
    let w : Fin 3 → ℝ := ![w0, w1, w2]
    let z : Fin 3 → R3 := ![P0, P1, P2]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · dsimp [w, w0]; linarith
      · dsimp [w, w1]; linarith
      · dsimp [w, w2]; linarith
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [w, w0, w1, w2]
      ring
    have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ ({P0, P1, P2} : Set R3) := by
      intro i _
      fin_cases i <;> simp [z]
    have hcm := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin 3)) hw_nonneg
      (by rw [hw_sum]; norm_num) hz_mem
    dsimp [Finset.centerMass] at hcm
    rw [hw_sum, inv_one, one_smul, Fin.sum_univ_three] at hcm
    have hbary : w 0 + w 1 + w 2 = 1 ∧ w 0 • z 0 + (w 1 • z 1 + w 2 • z 2) = γ t := by
      refine ⟨by dsimp [w, w0, w1, w2]; ring, ?_⟩
      dsimp [w, z, w0, w1, w2]
      rw [hP0, hP1, hP2, hγ_fm]
      dsimp [Fm, u]
      module
    dsimp only [cornerTri]
    rw [← hbary.2, ← add_assoc]
    exact hcm

  
  
  
  have hBoolCovec : ((List.range 78).all (fun r =>
      let prev := planarConwayQ4.getD ((r + 77) % 78) (0, 0, 0)
      let curr := planarConwayQ4.getD r (0, 0, 0)
      let next := planarConwayQ4.getD ((r + 1) % 78) (0, 0, 0)
      let ux : ℤ := curr.1 - prev.1
      let uy : ℤ := curr.2.1 - prev.2.1
      let vx : ℤ := next.1 - curr.1
      let vy : ℤ := next.2.1 - curr.2.1
      let det : ℤ := ux * vy - uy * vx
      let L : ℤ × ℤ :=
        if 0 < det then (vy - uy, ux - vx)
        else if det < 0 then (uy - vy, vx - ux)
        else (ux, uy)
      decide (0 < L.1 * ux + L.2 * uy) && decide (0 < L.1 * vx + L.2 * vy))) = true := rfl

  have hvZ_q4 : ∀ m : ℤ,
      vZ m = q4ToR3 (planarConwayQ4.getD (m % 78).toNat (0, 0, 0)) := by
    intro m
    let r : ℕ := (m % 78).toNat
    have hr78 : r < 78 := by dsimp [r]; omega
    have hrQ4 : r < planarConwayQ4.length := by rw [hLenQ4]; exact hr78
    have hgetD : planarConwayQ4.getD r (0, 0, 0) = planarConwayQ4[r]'hrQ4 := by
      simp [hrQ4]
    rw [hgetD]
    dsimp only [vZ, V]
    simp only [hPlanarQ4, List.getElem_map]
    rfl

  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl

  have hCovecReal : ∀ k : ℤ, ∃ Lx Ly : ℝ,
      0 < Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1 ∧
      0 < Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1 := by
    intro k
    let r : ℕ := (k % 78).toNat
    have hr78 : r < 78 := by dsimp [r]; omega
    have hr_ok := List.all_eq_true.mp hBoolCovec r (List.mem_range.mpr hr78)
    dsimp only at hr_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_ok
    let prev := planarConwayQ4.getD ((r + 77) % 78) (0, 0, 0)
    let curr := planarConwayQ4.getD r (0, 0, 0)
    let next := planarConwayQ4.getD ((r + 1) % 78) (0, 0, 0)
    let ux : ℤ := curr.1 - prev.1
    let uy : ℤ := curr.2.1 - prev.2.1
    let vx : ℤ := next.1 - curr.1
    let vy : ℤ := next.2.1 - curr.2.1
    let det : ℤ := ux * vy - uy * vx
    let L : ℤ × ℤ :=
      if 0 < det then (vy - uy, ux - vx)
      else if det < 0 then (uy - vy, vx - ux)
      else (ux, uy)
    have hprev_idx : ((k - 1) % 78).toNat = (r + 77) % 78 := by dsimp [r]; omega
    have hnext_idx : ((k + 1) % 78).toNat = (r + 1) % 78 := by dsimp [r]; omega
    have hv_prev : vZ (k - 1) = q4ToR3 prev := by
      rw [hvZ_q4 (k - 1), hprev_idx]
    have hv_curr : vZ k = q4ToR3 curr := hvZ_q4 k
    have hv_next : vZ (k + 1) = q4ToR3 next := by
      rw [hvZ_q4 (k + 1), hnext_idx]
    refine ⟨(L.1 : ℝ), (L.2 : ℝ), ?_, ?_⟩
    · have hin0 : (vZ k - vZ (k - 1)) 0 = ((ux : ℝ)) / 4 := by
        rw [hv_curr, hv_prev]
        simp only [PiLp.sub_apply, q4ToR3, hmk0]
        dsimp [ux]
        push_cast
        ring
      have hin1 : (vZ k - vZ (k - 1)) 1 = ((uy : ℝ)) / 4 := by
        rw [hv_curr, hv_prev]
        simp only [PiLp.sub_apply, q4ToR3, hmk1]
        dsimp [uy]
        push_cast
        ring
      rw [hin0, hin1]
      have hpos_int : (0 : ℝ) < ((L.1 * ux + L.2 * uy : ℤ) : ℝ) := by exact_mod_cast hr_ok.1
      push_cast at hpos_int
      linarith
    · have hout0 : (vZ (k + 1) - vZ k) 0 = ((vx : ℝ)) / 4 := by
        rw [hv_next, hv_curr]
        simp only [PiLp.sub_apply, q4ToR3, hmk0]
        dsimp [vx]
        push_cast
        ring
      have hout1 : (vZ (k + 1) - vZ k) 1 = ((vy : ℝ)) / 4 := by
        rw [hv_next, hv_curr]
        simp only [PiLp.sub_apply, q4ToR3, hmk1]
        dsimp [vy]
        push_cast
        ring
      rw [hout0, hout1]
      have hpos_int : (0 : ℝ) < ((L.1 * vx + L.2 * vy : ℤ) : ℝ) := by exact_mod_cast hr_ok.2
      push_cast at hpos_int
      linarith

  have hγ_diff : Differentiable ℝ γ := hγ_smooth.differentiable (by simp)
  let π0 : R3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
  let π1 : R3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1
  let Pxy : R3 →L[ℝ] ℝ × ℝ := π0.prod π1
  have hderiv_projXY : ∀ t : ℝ, deriv (projXY ∘ γ) t = ((deriv γ t) 0, (deriv γ t) 1) := by
    intro t
    have hcomp_eq : projXY ∘ γ = Pxy ∘ γ := rfl
    rw [hcomp_eq]
    exact (Pxy.hasFDerivAt.comp_hasDerivAt t (hγ_diff t).hasDerivAt).deriv

  have hWindowCovecDeriv : ∀ k : ℤ, ∃ Λ : R3 →L[ℝ] ℝ,
      (∀ p q : R3, projXY p = projXY q → Λ p = Λ q) ∧
      (∀ t : ℝ, (k : ℝ) - 15 / 16 < sFn t → sFn t < (k : ℝ) + 15 / 16 →
        0 < deriv (Λ ∘ γ) t) := by
    intro k
    obtain ⟨Lx, Ly, hInPos, hOutPos⟩ := hCovecReal k
    let Λ : R3 →L[ℝ] ℝ := Lx • π0 + Ly • π1
    refine ⟨Λ, ?_, ?_⟩
    · intro p q hpq
      have hp0 : p 0 = q 0 := congrArg Prod.fst hpq
      have hp1 : p 1 = q 1 := congrArg Prod.snd hpq
      change Lx * p 0 + Ly * p 1 = Lx * q 0 + Ly * q 1
      rw [hp0, hp1]
    · intro t hlo hhi
      have hd_eq : deriv (Λ ∘ γ) t = Λ (deriv γ t) :=
        (Λ.hasFDerivAt.comp_hasDerivAt t (hγ_diff t).hasDerivAt).deriv
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hvel⟩ := hγ_vel k t hlo hhi
      rw [hd_eq, hvel, map_smul, map_add, map_smul, map_smul]
      have hΛ_in : Λ (vZ k - vZ (k - 1)) =
          Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1 := rfl
      have hΛ_out : Λ (vZ (k + 1) - vZ k) =
          Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1 := rfl
      rw [hΛ_in, hΛ_out]
      have hconv_pos : 0 < (1 - θ) * (Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1) +
          θ * (Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1) := by
        by_cases hθ_gt : 0 < θ
        · have h1 : 0 ≤ (1 - θ) * (Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1) :=
            mul_nonneg (by linarith) (le_of_lt hInPos)
          have h2 : 0 < θ * (Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1) :=
            mul_pos hθ_gt hOutPos
          linarith
        · have hθ_eq : θ = 0 := le_antisymm (le_of_not_gt hθ_gt) hθ0
          rw [hθ_eq]
          linarith
      change 0 < (78 / (2 * Real.pi)) *
        ((1 - θ) * (Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1) +
         θ * (Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1))
      exact mul_pos (div_pos (by norm_num) h2pi_pos) hconv_pos

  have hImm2D : ∀ t : ℝ, deriv (projXY ∘ γ) t ≠ 0 := by
    intro t ht0
    let k : ℤ := Int.floor (sFn t + 1 / 2)
    have hk_lo : (k : ℝ) - 1 / 2 ≤ sFn t := by
      have := Int.floor_le (sFn t + 1 / 2)
      linarith
    have hk_hi : sFn t < (k : ℝ) + 1 / 2 := by
      have := Int.lt_floor_add_one (sFn t + 1 / 2)
      linarith
    obtain ⟨Lx, Ly, hInPos, hOutPos⟩ := hCovecReal k
    let Λ : R3 →L[ℝ] ℝ := Lx • π0 + Ly • π1
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hvel⟩ := hγ_vel k t (by linarith) (by linarith)
    rw [hderiv_projXY t] at ht0
    have hd0 : (deriv γ t) 0 = 0 := congrArg Prod.fst ht0
    have hd1 : (deriv γ t) 1 = 0 := congrArg Prod.snd ht0
    have hΛ0 : Λ (deriv γ t) = 0 := by
      change Lx * (deriv γ t) 0 + Ly * (deriv γ t) 1 = 0
      rw [hd0, hd1]
      ring
    rw [hvel, map_smul, map_add, map_smul, map_smul] at hΛ0
    change (78 / (2 * Real.pi)) *
      ((1 - θ) * (Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1) +
       θ * (Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1)) = 0 at hΛ0
    have hc_pos : (0 : ℝ) < 78 / (2 * Real.pi) := div_pos (by norm_num) h2pi_pos
    have hinner0 : (1 - θ) * (Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1) +
        θ * (Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1) = 0 :=
      (mul_eq_zero.mp hΛ0).resolve_left (ne_of_gt hc_pos)
    by_cases hθ_gt : 0 < θ
    · have h1 : 0 ≤ (1 - θ) * (Lx * (vZ k - vZ (k - 1)) 0 + Ly * (vZ k - vZ (k - 1)) 1) :=
        mul_nonneg (by linarith) (le_of_lt hInPos)
      have h2 : 0 < θ * (Lx * (vZ (k + 1) - vZ k) 0 + Ly * (vZ (k + 1) - vZ k) 1) :=
        mul_pos hθ_gt hOutPos
      linarith
    · have hθ_eq : θ = 0 := le_antisymm (le_of_not_gt hθ_gt) hθ0
      rw [hθ_eq] at hinner0
      linarith

  have hImm3D : ∀ t : ℝ, deriv γ t ≠ 0 := by
    intro t ht0
    apply hImm2D t
    rw [hderiv_projXY t, ht0]
    rfl

  have hInj2D : ∀ k : ℤ, Set.InjOn (projXY ∘ γ)
      {t : ℝ | (k : ℝ) - 15 / 16 ≤ sFn t ∧ sFn t ≤ (k : ℝ) + 15 / 16} := by
    intro k
    obtain ⟨Λ, hΛ_proj, hΛ_pos⟩ := hWindowCovecDeriv k
    let t_lo : ℝ := (2 * Real.pi / 78) * ((k : ℝ) - 15 / 16)
    let t_hi : ℝ := (2 * Real.pi / 78) * ((k : ℝ) + 15 / 16)
    have hSetEq : {t : ℝ | (k : ℝ) - 15 / 16 ≤ sFn t ∧ sFn t ≤ (k : ℝ) + 15 / 16} =
        Set.Icc t_lo t_hi := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_Icc, t_lo, t_hi, hScale_le_iff, hScale_ge_iff]
    rw [hSetEq]
    have hStrict : StrictMonoOn (Λ ∘ γ) (Set.Icc t_lo t_hi) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc t_lo t_hi)
        (Λ.continuous.comp hγ_smooth.continuous).continuousOn
      intro t ht
      rw [interior_Icc] at ht
      have ht_lo : (k : ℝ) - 15 / 16 < sFn t := (hScale_lt_iff _ _).mp ht.1
      have ht_hi : sFn t < (k : ℝ) + 15 / 16 := (hScale_gt_iff _ _).mp ht.2
      exact hΛ_pos t ht_lo ht_hi
    intro t₁ ht₁ t₂ ht₂ hpq
    exact hStrict.injOn ht₁ ht₂ (hΛ_proj (γ t₁) (γ t₂) hpq)

  have hInj3DLocal : ∀ k : ℤ, Set.InjOn γ
      {t : ℝ | (k : ℝ) - 15 / 16 ≤ sFn t ∧ sFn t ≤ (k : ℝ) + 15 / 16} := by
    intro k t₁ ht₁ t₂ ht₂ hγ_eq
    exact hInj2D k ht₁ ht₂ (congrArg projXY hγ_eq)

  
  
  
  have hγ_sub_per : ∀ t : ℝ, γ (t - 2 * Real.pi) = γ t := by
    intro t
    have h1 := hγ_per (t - 2 * Real.pi)
    rw [sub_add_cancel] at h1
    exact h1.symm

  let InStraight : Fin V.length → ℝ → Prop := fun j t =>
    0 ≤ t ∧ t < 2 * Real.pi ∧ (j.val : ℝ) + 1 / 16 < sFn t ∧ sFn t < (j.val : ℝ) + 15 / 16
  let InCorner : Fin V.length → ℤ → ℝ → Prop := fun idx k t =>
    0 ≤ t ∧ t < 2 * Real.pi ∧
    (k = (idx.val : ℤ) ∨ (idx.val = 0 ∧ k = 78)) ∧
    (k : ℝ) - 1 / 16 ≤ sFn t ∧ sFn t ≤ (k : ℝ) + 1 / 16

  have hClassify : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (∃ j : Fin V.length, InStraight j t) ∨
      (∃ idx : Fin V.length, ∃ k : ℤ, InCorner idx k t) := by
    intro t ⟨ht0, ht2pi⟩
    have hs0 : 0 ≤ sFn t := by
      dsimp [sFn]
      exact div_nonneg (mul_nonneg (by norm_num) ht0) (le_of_lt h2pi_pos)
    have hs78 : sFn t < 78 := by
      have ht_lt : t < (2 * Real.pi / 78) * 78 := by
        have heq : (2 * Real.pi / 78) * 78 = 2 * Real.pi := by ring
        rwa [heq]
      exact (hScale_gt_iff 78 t).mp ht_lt
    let m : ℤ := Int.floor (sFn t)
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hs0
    have hm78 : m < 78 := Int.floor_lt.mpr (by norm_num; exact hs78)
    let r : ℕ := m.toNat
    have hr78 : r < 78 := by dsimp [r]; omega
    have hrV : r < V.length := by rw [hLenV]; exact hr78
    have hrm_int : (r : ℤ) = m := by dsimp [r]; omega
    have hrm_real : (r : ℝ) = (m : ℝ) := by exact_mod_cast hrm_int
    have hs_ge_r : (r : ℝ) ≤ sFn t := by rw [hrm_real]; exact Int.floor_le (sFn t)
    have hs_lt_r1 : sFn t < (r : ℝ) + 1 := by rw [hrm_real]; exact Int.lt_floor_add_one (sFn t)
    by_cases hc1 : sFn t ≤ (r : ℝ) + 1 / 16
    · right
      refine ⟨⟨r, hrV⟩, (r : ℤ), ht0, ht2pi, Or.inl rfl, ?_, ?_⟩ <;> (push_cast; linarith)
    · by_cases hc2 : (r : ℝ) + 15 / 16 ≤ sFn t
      · right
        by_cases hr77 : r < 77
        · have hr1V : r + 1 < V.length := by rw [hLenV]; omega
          refine ⟨⟨r + 1, hr1V⟩, ((r + 1 : ℕ) : ℤ), ht0, ht2pi, Or.inl rfl, ?_, ?_⟩ <;>
            (push_cast; linarith)
        · have hr_eq : r = 77 := by omega
          have hr_real : (r : ℝ) = 77 := by exact_mod_cast hr_eq
          have h0V : 0 < V.length := by rw [hLenV]; omega
          refine ⟨⟨0, h0V⟩, 78, ht0, ht2pi, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
          · push_cast; linarith
          · push_cast; linarith
      · left
        exact ⟨⟨r, hrV⟩, ht0, ht2pi, lt_of_not_ge hc1, lt_of_not_ge hc2⟩

  have hInStraight_props : ∀ (j : Fin V.length) (t : ℝ), InStraight j t →
      γ t = plCurve V (sFn t) ∧ γ t ∈ truncSeg V (1 / 16 : ℝ) j ∧
      sFn t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
    intro j t ⟨ht0, ht2pi, hlo, hhi⟩
    have hj78 : j.val < 78 := by rw [← hLenV]; exact j.isLt
    obtain ⟨hpl, idx, hidx_val, hmem⟩ := hγ_straight (j.val : ℤ) t (le_of_lt hlo) (le_of_lt hhi)
    have hidx_eq : idx = j := by
      apply Fin.ext
      rw [hidx_val]
      omega
    rw [hidx_eq] at hmem
    have hs0 : 0 ≤ sFn t := by
      have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      linarith
    have hs78 : sFn t < (V.length : ℝ) := by
      rw [hVR]
      have : (j.val : ℝ) ≤ 77 := by exact_mod_cast (by omega : j.val ≤ 77)
      linarith
    exact ⟨hpl, hmem, ⟨hs0, hs78⟩⟩

  have hInCorner_mem : ∀ (idx : Fin V.length) (k : ℤ) (t : ℝ), InCorner idx k t →
      γ t ∈ cornerTri V (1 / 16 : ℝ) idx := by
    intro idx k t ⟨_, _, hkc, hlo, hhi⟩
    have hidx78 : idx.val < 78 := by rw [← hLenV]; exact idx.isLt
    obtain ⟨idx', hidx'_val, hmem⟩ := hγ_corner k t hlo hhi
    have hidx'_eq : idx' = idx := by
      apply Fin.ext
      rw [hidx'_val]
      rcases hkc with rfl | ⟨h0, rfl⟩
      · omega
      · omega
    rwa [hidx'_eq] at hmem

  have hNoCornerStraight : ∀ (idx j : Fin V.length) (k : ℤ) (t₁ t₂ : ℝ),
      InCorner idx k t₁ → InStraight j t₂ → γ t₁ ≠ γ t₂ := by
    intro idx j k t₁ t₂ hC hS heq
    have hmemC := hInCorner_mem idx k t₁ hC
    have hmemS := (hInStraight_props j t₂ hS).2.1
    obtain ⟨ht₁0, ht₁2pi, hkc, hClo, hChi⟩ := hC
    obtain ⟨ht₂0, ht₂2pi, hSlo, hShi⟩ := hS
    have hidx78 : idx.val < 78 := by rw [← hLenV]; exact idx.isLt
    have hj78 : j.val < 78 := by rw [← hLenV]; exact j.isLt
    by_cases hj_eq : j.val = idx.val
    · let t₁' : ℝ := if k = 78 then t₁ - 2 * Real.pi else t₁
      have hγ_t₁' : γ t₁' = γ t₁ := by
        dsimp [t₁']
        split_ifs
        · exact hγ_sub_per t₁
        · rfl
      have hs_t₁' : ((idx.val : ℤ) : ℝ) - 1 / 16 ≤ sFn t₁' ∧ sFn t₁' ≤ ((idx.val : ℤ) : ℝ) + 1 / 16 := by
        dsimp [t₁']
        rcases hkc with rfl | ⟨h0, rfl⟩
        · have hk_ne : (idx.val : ℤ) ≠ 78 := by omega
          rw [if_neg hk_ne]
          exact ⟨hClo, hChi⟩
        · simp only [↓reduceIte, hsFn_sub_per, h0]
          push_cast
          norm_num at hClo hChi ⊢
          exact ⟨by linarith, by linarith⟩
      have ht₁'_win : t₁' ∈ {t : ℝ | ((idx.val : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
          sFn t ≤ ((idx.val : ℤ) : ℝ) + 15 / 16} :=
        ⟨by linarith [hs_t₁'.1], by linarith [hs_t₁'.2]⟩
      have ht₂_win : t₂ ∈ {t : ℝ | ((idx.val : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
          sFn t ≤ ((idx.val : ℤ) : ℝ) + 15 / 16} := by
        rw [← hj_eq] at *
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have ht_eq : t₁' = t₂ := hInj3DLocal (idx.val : ℤ) ht₁'_win ht₂_win (hγ_t₁'.trans heq)
      have hs_eq : sFn t₁' = sFn t₂ := congrArg sFn ht_eq
      have hj_real : (j.val : ℝ) = ((idx.val : ℤ) : ℝ) := by exact_mod_cast hj_eq
      linarith [hs_t₁'.2]
    · by_cases hj1_eq : (j.val + 1) % V.length = idx.val
      · have hj1_78 : (j.val + 1) % 78 = idx.val := by rwa [← hLenV]
        by_cases hj77 : j.val < 77
        · have hidx_eq : idx.val = j.val + 1 := by omega
          have hidx_ne0 : idx.val ≠ 0 := by omega
          have hk_eq : k = (idx.val : ℤ) := hkc.resolve_right (fun h => hidx_ne0 h.1)
          subst hk_eq
          have ht₁_win : t₁ ∈ {t : ℝ | ((idx.val : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
              sFn t ≤ ((idx.val : ℤ) : ℝ) + 15 / 16} :=
            ⟨by linarith, by linarith⟩
          have hj_real : ((idx.val : ℤ) : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hidx_eq
          have ht₂_win : t₂ ∈ {t : ℝ | ((idx.val : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
              sFn t ≤ ((idx.val : ℤ) : ℝ) + 15 / 16} :=
            ⟨by linarith, by linarith⟩
          have ht_eq : t₁ = t₂ := hInj3DLocal (idx.val : ℤ) ht₁_win ht₂_win heq
          have hs_eq : sFn t₁ = sFn t₂ := congrArg sFn ht_eq
          linarith
        · have hj_val77 : j.val = 77 := by omega
          have hidx_val0 : idx.val = 0 := by omega
          let t₁'' : ℝ := if k = 0 then t₁ + 2 * Real.pi else t₁
          have hγ_t₁'' : γ t₁'' = γ t₁ := by
            dsimp [t₁'']
            split_ifs
            · exact hγ_per t₁
            · rfl
          have hs_t₁'' : (78 : ℝ) - 1 / 16 ≤ sFn t₁'' ∧ sFn t₁'' ≤ (78 : ℝ) + 1 / 16 := by
            dsimp [t₁'']
            rcases hkc with rfl | ⟨_, rfl⟩
            · simp only [hidx_val0, CharP.cast_eq_zero, ↓reduceIte, hsFn_add_per] at hClo hChi ⊢
              exact ⟨by linarith, by linarith⟩
            · norm_num at hClo hChi ⊢
              exact ⟨by linarith, by linarith⟩
          have ht₁''_win : t₁'' ∈ {t : ℝ | ((78 : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
              sFn t ≤ ((78 : ℤ) : ℝ) + 15 / 16} :=
            ⟨by push_cast; linarith [hs_t₁''.1], by push_cast; linarith [hs_t₁''.2]⟩
          have hj_real : (j.val : ℝ) = 77 := by exact_mod_cast hj_val77
          have ht₂_win : t₂ ∈ {t : ℝ | ((78 : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
              sFn t ≤ ((78 : ℤ) : ℝ) + 15 / 16} :=
            ⟨by push_cast; linarith, by push_cast; linarith⟩
          have ht_eq : t₁'' = t₂ := hInj3DLocal 78 ht₁''_win ht₂_win (hγ_t₁''.trans heq)
          have hs_eq : sFn t₁'' = sFn t₂ := congrArg sFn ht_eq
          linarith [hs_t₁''.1]
      · exact Set.disjoint_left.mp (hValid.2.2.2.2 idx j hj_eq hj1_eq) hmemC (heq ▸ hmemS)

  have hInjGlobal : Set.InjOn γ (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases hClassify t₁ ht₁ with ⟨j₁, hS₁⟩ | ⟨idx₁, k₁, hC₁⟩
    · rcases hClassify t₂ ht₂ with ⟨j₂, hS₂⟩ | ⟨idx₂, k₂, hC₂⟩
      · obtain ⟨hpl₁, _, hs₁_mem⟩ := hInStraight_props j₁ t₁ hS₁
        obtain ⟨hpl₂, _, hs₂_mem⟩ := hInStraight_props j₂ t₂ hS₂
        have hpl_eq : plCurve V (sFn t₁) = plCurve V (sFn t₂) :=
          hpl₁.symm.trans (heq.trans hpl₂)
        exact hsFn_inj t₁ t₂ (hSimple (sFn t₁) (sFn t₂) hs₁_mem hs₂_mem hpl_eq)
      · exact False.elim (hNoCornerStraight idx₂ j₁ k₂ t₂ t₁ hC₂ hS₁ heq.symm)
    · rcases hClassify t₂ ht₂ with ⟨j₂, hS₂⟩ | ⟨idx₂, k₂, hC₂⟩
      · exact False.elim (hNoCornerStraight idx₁ j₂ k₁ t₁ t₂ hC₁ hS₂ heq)
      · by_cases hidx_eq : idx₁ = idx₂
        · subst hidx_eq
          have hmem₁ := hInCorner_mem idx₁ k₁ t₁ hC₁
          obtain ⟨ht₁0, ht₁2pi, hkc₁, hClo₁, hChi₁⟩ := hC₁
          obtain ⟨ht₂0, ht₂2pi, hkc₂, hClo₂, hChi₂⟩ := hC₂
          have hidx78 : idx₁.val < 78 := by rw [← hLenV]; exact idx₁.isLt
          let t₁' : ℝ := if k₁ = 78 then t₁ - 2 * Real.pi else t₁
          let t₂' : ℝ := if k₂ = 78 then t₂ - 2 * Real.pi else t₂
          have hγ₁ : γ t₁' = γ t₁ := by
            dsimp [t₁']; split_ifs with hk; exact hγ_sub_per t₁; rfl
          have hγ₂ : γ t₂' = γ t₂ := by
            dsimp [t₂']; split_ifs with hk; exact hγ_sub_per t₂; rfl
          have ht₁'_win : t₁' ∈ {t : ℝ | ((idx₁.val : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
              sFn t ≤ ((idx₁.val : ℤ) : ℝ) + 15 / 16} := by
            dsimp [t₁']
            rcases hkc₁ with rfl | ⟨h0, rfl⟩
            · rw [if_neg (by omega : (idx₁.val : ℤ) ≠ 78)]
              exact ⟨by linarith, by linarith⟩
            · simp only [↓reduceIte, hsFn_sub_per, h0]
              push_cast
              norm_num at hClo₁ hChi₁ ⊢
              exact ⟨by linarith, by linarith⟩
          have ht₂'_win : t₂' ∈ {t : ℝ | ((idx₁.val : ℤ) : ℝ) - 15 / 16 ≤ sFn t ∧
              sFn t ≤ ((idx₁.val : ℤ) : ℝ) + 15 / 16} := by
            dsimp [t₂']
            rcases hkc₂ with rfl | ⟨h0, rfl⟩
            · rw [if_neg (by omega : (idx₁.val : ℤ) ≠ 78)]
              exact ⟨by linarith, by linarith⟩
            · simp only [↓reduceIte, hsFn_sub_per, h0]
              push_cast
              norm_num at hClo₂ hChi₂ ⊢
              exact ⟨by linarith, by linarith⟩
          have ht'_eq : t₁' = t₂' :=
            hInj3DLocal (idx₁.val : ℤ) ht₁'_win ht₂'_win (hγ₁.trans (heq.trans hγ₂.symm))
          dsimp [t₁', t₂'] at ht'_eq
          split_ifs at ht'_eq <;> linarith
        · have hmem₁ := hInCorner_mem idx₁ k₁ t₁ hC₁
          have hmem₂ := hInCorner_mem idx₂ k₂ t₂ hC₂
          exact False.elim
            (Set.disjoint_left.mp (hValid.2.2.2.1 idx₁ idx₂ hidx_eq) hmem₁ (heq ▸ hmem₂))

  
  
  
  let Ctilde : Knot :=
    { curve := γ
      smooth := hγ_smooth
      periodic := hγ_per
      injOn := hInjGlobal
      immersion := hImm3D }
  exact ⟨Ctilde, rfl, hImm2D, fun k t h1 h2 => (hγ_straight k t h1 h2).1, hγ_corner, hInj2D⟩

