import ChallengeDeps
import Mathlib
import Submission.Shared.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem midpoint_subdivision_knot_family (A C : R3) (R : List R3) (ε₀ : ℝ)
    (hSimple : IsSimplePoly (A :: C :: R))
    (hEpsPos : 0 < ε₀)
    (hEpsLe : ε₀ ≤ 1 / 8)
    (hValid : ValidRoundingRadius (A :: C :: R) ε₀) :
    ∃ Γ_sub : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ_sub ∧
      Set.range (Γ_sub 0) = Set.range (smoothCornerRound (A :: C :: R) ε₀) ∧
      Set.range (Γ_sub 1) =
        Set.range (smoothCornerRound (A :: ((1 / 2 : ℝ) • (A + C)) :: C :: R) ε₀) :=
by
  let V : List R3 := A :: C :: R
  let n : ℕ := V.length
  let M : R3 := (1 / 2 : ℝ) • (A + C)
  let V_mid : List R3 := A :: M :: C :: R
  have hn3 : 3 ≤ n := hSimple.1
  have hn_pos : 0 < n := by omega
  have hn_ne : n ≠ 0 := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_real_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hEpsNe : ε₀ ≠ 0 := ne_of_gt hEpsPos
  
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)
  have hSymm_zero : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm_one : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hSymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymm_symm : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x; unfold symmStep; ring
  have hSymm_one_le : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hSymm_half_le : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith
  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    ((contDiff_const.mul (hSymm_smooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
      contDiff_const)
  have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hψ_smooth.continuous.intervalIntegrable (-1) w)
      (hψ_smooth.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hψ_smooth.continuous.continuousAt
    exact hint.const_add 1
  have hSAU_diff : Differentiable ℝ smoothAbsUnit := fun w => (hSAU_deriv w).differentiableAt
  have hSAU_deq : deriv smoothAbsUnit = ψ := funext fun w => (hSAU_deriv w).deriv
  have hSAU_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit :=
    contDiff_infty_iff_deriv.mpr ⟨hSAU_diff, hSAU_deq ▸ hψ_smooth⟩
  have hψ_odd : ∀ w : ℝ, ψ (-w) = -ψ w := by
    intro w
    dsimp only [ψ]
    have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
    rw [harg, hSymm_symm]
    ring
  have hSAU_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let h_ev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hh_deriv : ∀ w : ℝ, HasDerivAt h_ev 0 w := by
      intro w
      have h1 : HasDerivAt (fun x => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
        (hSAU_deriv (-w)).comp w (hasDerivAt_id w).neg
      have h2 := h1.sub (hSAU_deriv w)
      have hz : ψ (-w) * (-1) - ψ w = 0 := by rw [hψ_odd]; ring
      rwa [hz] at h2
    have hh_mono : Monotone h_ev :=
      monotone_of_deriv_nonneg (fun w => (hh_deriv w).differentiableAt)
        (fun w => by rw [(hh_deriv w).deriv])
    have hh_anti : Antitone h_ev :=
      antitone_of_deriv_nonpos (fun w => (hh_deriv w).differentiableAt)
        (fun w => by rw [(hh_deriv w).deriv])
    intro w
    have h0 : h_ev 0 = 0 := by simp [h_ev]
    have heq : h_ev w = h_ev 0 := by
      rcases le_total 0 w with hw | hw
      · exact le_antisymm (hh_anti hw) (hh_mono hw)
      · exact le_antisymm (hh_mono hw) (hh_anti hw)
    linarith [show smoothAbsUnit (-w) - smoothAbsUnit w = 0 from heq.trans h0]
  have hSAU_neg_one : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]
  have hSAU_one : smoothAbsUnit 1 = 1 := by
    have := hSAU_even 1
    rw [hSAU_neg_one] at this
    exact this.symm
  have hSAU_bounds : (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
      (∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w) ∧
      (∀ w : ℝ, |w| ≤ smoothAbsUnit w) ∧
      (∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hg_deriv : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hSAU_deriv w)
    have hg_diff : Differentiable ℝ g := fun w => (hg_deriv w).differentiableAt
    have hg_mono : Monotone g :=
      monotone_of_deriv_nonneg hg_diff (fun w => by
        rw [(hg_deriv w).deriv]
        dsimp only [ψ]
        linarith [(hSymm_bounds ((w + 1) / 2)).2])
    have hg_anti_one : AntitoneOn g (Set.Ici 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 1) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn (fun w hw => by
          have hw1 : (1 : ℝ) ≤ w := interior_subset hw
          rw [(hg_deriv w).deriv]
          dsimp only [ψ]
          rw [hSymm_one_le _ (by linarith)]
          norm_num)
    have h_one_le : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have h1 : g 1 ≤ g w := hg_mono hw
      have h2 : g w ≤ g 1 := hg_anti_one (le_rfl : (1 : ℝ) ≤ 1) hw hw
      have hg1 : g 1 = 0 := by dsimp only [g]; rw [hSAU_one, sub_self]
      have hgw : w - smoothAbsUnit w = 0 := (le_antisymm h2 h1).trans hg1
      linarith
    have h_le_neg_one : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      rw [← hSAU_even w, h_one_le (-w) (by linarith)]
    have h_ge_id : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
      intro w
      rcases le_total w 1 with hw | hw
      · have := hg_mono hw
        dsimp only [g] at this
        rw [hSAU_one] at this
        linarith
      · rw [h_one_le w hw]
    have h_abs_le : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
      intro w
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]; exact h_ge_id w
      · rw [abs_of_nonpos hw, ← hSAU_even w]; exact h_ge_id (-w)
    have h_mono_nn : MonotoneOn smoothAbsUnit (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hSAU_diff.continuous.continuousOn
        hSAU_diff.differentiableOn (fun w hw => by
          have hw0 : (0 : ℝ) ≤ w := interior_subset hw
          rw [hSAU_deq]
          dsimp only [ψ]
          have := hSymm_half_le ((w + 1) / 2) (by linarith)
          linarith)
    have h_le_one : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
      intro w hw
      have h_abs_eq : smoothAbsUnit |w| = smoothAbsUnit w := by
        rcases le_total 0 w with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0, hSAU_even]
      rw [← h_abs_eq, ← hSAU_one]
      exact h_mono_nn (abs_nonneg w) (by norm_num) hw
    exact ⟨h_one_le, h_le_neg_one, h_abs_le, h_le_one⟩
  rcases hSAU_bounds with ⟨hSAU_of_one_le, hSAU_of_le_neg_one, hSAU_abs_le, hSAU_le_one⟩
  have hSA_eq : smoothAbs ε₀ = fun u => ε₀ * smoothAbsUnit (u / ε₀) := by
    funext u
    unfold smoothAbs
    rw [if_neg (not_le.mpr hEpsPos)]
  have hSA_smooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε₀) := by
    rw [hSA_eq]
    exact contDiff_const.mul (hSAU_smooth.comp (contDiff_id.div_const ε₀))
  have hSA_neg : ∀ u : ℝ, u ≤ -ε₀ → smoothAbs ε₀ u = -u := by
    intro u hu
    rw [hSA_eq]
    dsimp only
    have hdiv : u / ε₀ ≤ -1 := (div_le_iff₀ hEpsPos).mpr (by linarith)
    rw [hSAU_of_le_neg_one _ hdiv]
    field_simp
  have hSA_pos : ∀ u : ℝ, ε₀ ≤ u → smoothAbs ε₀ u = u := by
    intro u hu
    rw [hSA_eq]
    dsimp only
    have hdiv : 1 ≤ u / ε₀ := (le_div_iff₀ hEpsPos).mpr (by linarith)
    rw [hSAU_of_one_le _ hdiv]
    field_simp
  have hSA_ge_abs : ∀ u : ℝ, |u| ≤ smoothAbs ε₀ u := by
    intro u
    rw [hSA_eq]
    dsimp only
    have h1 := mul_le_mul_of_nonneg_left (hSAU_abs_le (u / ε₀)) (le_of_lt hEpsPos)
    have h2 : ε₀ * |u / ε₀| = |u| := by
      rw [abs_div, abs_of_pos hEpsPos]
      field_simp
    rwa [h2] at h1
  have hSA_le_eps : ∀ u : ℝ, |u| ≤ ε₀ → smoothAbs ε₀ u ≤ ε₀ := by
    intro u hu
    rw [hSA_eq]
    dsimp only
    have hdiv : |u / ε₀| ≤ 1 := by
      rw [abs_div, abs_of_pos hEpsPos]
      exact (div_le_one hEpsPos).mpr hu
    have h1 := mul_le_mul_of_nonneg_left (hSAU_le_one _ hdiv) (le_of_lt hEpsPos)
    linarith
  have hSA_deriv : ∀ u : ℝ, HasDerivAt (smoothAbs ε₀) (ψ (u / ε₀)) u := by
    intro u
    rw [hSA_eq]
    have hdiv : HasDerivAt (fun x : ℝ => x / ε₀) (1 / ε₀) u :=
      (hasDerivAt_id u).div_const ε₀
    have h1 : HasDerivAt (smoothAbsUnit ∘ fun x : ℝ => x / ε₀) (ψ (u / ε₀) * (1 / ε₀)) u :=
      HasDerivAt.comp u (hSAU_deriv (u / ε₀)) hdiv
    have h2 : HasDerivAt (fun x : ℝ => ε₀ * smoothAbsUnit (x / ε₀))
        (ε₀ * (ψ (u / ε₀) * (1 / ε₀))) u := h1.const_mul ε₀
    have heq : ε₀ * (ψ (u / ε₀) * (1 / ε₀)) = ψ (u / ε₀) := by field_simp
    rwa [heq] at h2
  let cornerArc : R3 → R3 → R3 → ℝ → R3 :=
    fun v d_in d_out u =>
      v + (u / 2) • (d_in + d_out) + (smoothAbs ε₀ u / 2) • (d_out - d_in)
  have hCA_neg : ∀ (v d_in d_out : R3) (u : ℝ),
      u ≤ -ε₀ → cornerArc v d_in d_out u = v + u • d_in := by
    intro v d_in d_out u hu
    dsimp only [cornerArc]
    rw [hSA_neg u hu]
    module
  have hCA_pos : ∀ (v d_in d_out : R3) (u : ℝ),
      ε₀ ≤ u → cornerArc v d_in d_out u = v + u • d_out := by
    intro v d_in d_out u hu
    dsimp only [cornerArc]
    rw [hSA_pos u hu]
    module
  have hCA_reg : ∀ (v d_in d_out b : R3),
      0 < inner ℝ b d_in → 0 < inner ℝ b d_out →
      (∀ u : ℝ, deriv (cornerArc v d_in d_out) u ≠ 0) ∧
        Function.Injective (cornerArc v d_in d_out) := by
    intro v d_in d_out b hb_in hb_out
    let μ_fn : ℝ → ℝ := fun u => symmStep ((u / ε₀ + 1) / 2)
    have hca_deriv : ∀ u : ℝ,
        HasDerivAt (cornerArc v d_in d_out) ((1 - μ_fn u) • d_in + μ_fn u • d_out) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ => (x / 2) • (d_in + d_out))
          ((1 / 2 : ℝ) • (d_in + d_out)) u :=
        ((hasDerivAt_id u).div_const 2).smul_const (d_in + d_out)
      have h2 : HasDerivAt (fun x : ℝ => (smoothAbs ε₀ x / 2) • (d_out - d_in))
          (((2 * μ_fn u - 1) / 2 : ℝ) • (d_out - d_in)) u :=
        ((hSA_deriv u).div_const 2).smul_const (d_out - d_in)
      have h3 := ((hasDerivAt_const u v).add h1).add h2
      have heq : (0 : R3) + (1 / 2 : ℝ) • (d_in + d_out) +
          ((2 * μ_fn u - 1) / 2 : ℝ) • (d_out - d_in) =
          (1 - μ_fn u) • d_in + μ_fn u • d_out := by module
      rwa [heq] at h3
    have hproj_deriv : ∀ u : ℝ,
        HasDerivAt (fun x => inner ℝ b (cornerArc v d_in d_out x))
          ((1 - μ_fn u) * inner ℝ b d_in + μ_fn u * inner ℝ b d_out) u := by
      intro u
      have h1 := (hasDerivAt_const u b).inner ℝ (hca_deriv u)
      have heq : inner ℝ b ((1 - μ_fn u) • d_in + μ_fn u • d_out) +
          inner ℝ (0 : R3) (cornerArc v d_in d_out u) =
          (1 - μ_fn u) * inner ℝ b d_in + μ_fn u * inner ℝ b d_out := by
        rw [inner_zero_left, add_zero, inner_add_right,
            real_inner_smul_right, real_inner_smul_right]
      rwa [heq] at h1
    have hproj_pos : ∀ u : ℝ, 0 < (1 - μ_fn u) * inner ℝ b d_in + μ_fn u * inner ℝ b d_out := by
      intro u
      rcases hSymm_bounds ((u / ε₀ + 1) / 2) with ⟨h0, h1⟩
      change 0 ≤ μ_fn u at h0
      change μ_fn u ≤ 1 at h1
      by_cases hμ0 : μ_fn u = 0
      · simp [hμ0, hb_in]
      · have hμ_pos : 0 < μ_fn u := lt_of_le_of_ne h0 (Ne.symm hμ0)
        have ht1 : 0 ≤ (1 - μ_fn u) * inner ℝ b d_in :=
          mul_nonneg (by linarith) (le_of_lt hb_in)
        have ht2 : 0 < μ_fn u * inner ℝ b d_out := mul_pos hμ_pos hb_out
        linarith
    refine ⟨?_, ?_⟩
    · intro u hzero
      rw [(hca_deriv u).deriv] at hzero
      have hin : inner ℝ b ((1 - μ_fn u) • d_in + μ_fn u • d_out) = 0 := by
        rw [hzero, inner_zero_right]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hin
      linarith [hproj_pos u]
    · have hmono : StrictMono (fun x => inner ℝ b (cornerArc v d_in d_out x)) :=
        strictMono_of_hasDerivAt_pos hproj_deriv hproj_pos
      intro u₁ u₂ heq
      exact hmono.injective (congrArg (inner ℝ b) heq)

  
  have hpl_int_per : ∀ (W : List R3) (m : ℤ) (x : ℝ),
      plCurve W (x + (m : ℝ) * (W.length : ℝ)) = plCurve W x := by
    intro W m x
    unfold plCurve
    split_ifs with h
    · rfl
    · have hnW_ne : (W.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      have hdiv : (x + (m : ℝ) * (W.length : ℝ)) / (W.length : ℝ) =
          x / (W.length : ℝ) + (m : ℝ) := by
        field_simp
      have hs : (x + (m : ℝ) * (W.length : ℝ)) -
          (W.length : ℝ) * (Int.floor ((x + (m : ℝ) * (W.length : ℝ)) / (W.length : ℝ)) : ℝ) =
          x - (W.length : ℝ) * (Int.floor (x / (W.length : ℝ)) : ℝ) := by
        rw [hdiv, Int.floor_add_intCast]
        push_cast
        ring
      dsimp only
      simp only [hs]
  have hpl_seg : ∀ (W : List R3) (hne : W.length ≠ 0) (j : Fin W.length) (α : ℝ),
      0 ≤ α → α < 1 →
      plCurve W ((j.val : ℝ) + α) =
        (1 - α) • W[j.val]'j.isLt +
          α • W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) := by
    intro W hne j α hα0 hα1
    have hnW_pos : (0 : ℝ) < (W.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hj_le : (j.val : ℝ) + 1 ≤ (W.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt j.isLt
    have ht0 : 0 ≤ (j.val : ℝ) + α := by positivity
    have htn : (j.val : ℝ) + α < (W.length : ℝ) := by linarith
    have hfl_div : Int.floor (((j.val : ℝ) + α) / (W.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp; positivity, by simp [(div_lt_one hnW_pos).mpr htn]⟩
    have hfl_s : Int.floor ((j.val : ℝ) + α) = (j.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [hα0], by push_cast; linarith⟩
    have hmod : j.val % W.length = j.val := Nat.mod_eq_of_lt j.isLt
    unfold plCurve
    simp only [hne, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left, hmod]
  have hpl_nat : ∀ (W : List R3) (j : ℕ) (hj : j < W.length),
      plCurve W (j : ℝ) = W[j]'hj := by
    intro W j hj
    simpa using hpl_seg W (by omega) ⟨j, hj⟩ 0 le_rfl zero_lt_one
  have hSCR_base : ∀ (W : List R3), 3 ≤ W.length → ∀ θ : ℝ,
      let s := (W.length : ℝ) * θ / (2 * Real.pi)
      let k := Int.floor (s + 1 / 2)
      smoothCornerRound W ε₀ θ =
        cornerArc (plCurve W (k : ℝ))
          (plCurve W (k : ℝ) - plCurve W ((k : ℝ) - 1))
          (plCurve W ((k : ℝ) + 1) - plCurve W (k : ℝ))
          (s - (k : ℝ)) := by
    intro W h3W θ
    have hneW : W.length ≠ 0 := by omega
    have hposW : 0 < W.length := by omega
    let s : ℝ := (W.length : ℝ) * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let q : ℤ := k / (W.length : ℤ)
    let idx : ℕ := (k % (W.length : ℤ)).toNat
    have hmod_nn : 0 ≤ k % (W.length : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (W.length : ℤ) < (W.length : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hidx_lt : idx < W.length := by
      dsimp only [idx]
      omega
    have hk_eq : k = (idx : ℤ) + q * (W.length : ℤ) := by
      have hdiv := Int.ediv_mul_add_emod k (W.length : ℤ)
      dsimp only [idx, q]
      omega
    have hv_curr : plCurve W (k : ℝ) = W[idx % W.length]'(Nat.mod_lt _ hposW) := by
      have hk_r : (k : ℝ) = (idx : ℝ) + (q : ℝ) * (W.length : ℝ) := by exact_mod_cast hk_eq
      have hmod_eq : idx % W.length = idx := Nat.mod_eq_of_lt hidx_lt
      rw [hk_r, hpl_int_per W q (idx : ℝ), hpl_nat W idx hidx_lt]
      simp only [hmod_eq]
    have hv_prev : plCurve W ((k : ℝ) - 1) =
        W[(idx + W.length - 1) % W.length]'(Nat.mod_lt _ hposW) := by
      by_cases hidx0 : idx = 0
      · have hp_eq : (idx + W.length - 1) % W.length = W.length - 1 := by
          rw [hidx0, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hkm1 : (k : ℝ) - 1 =
            ((W.length - 1 : ℕ) : ℝ) + ((q - 1 : ℤ) : ℝ) * (W.length : ℝ) := by
          have hk0 : (k : ℝ) = (q : ℝ) * (W.length : ℝ) := by
            have : k = q * (W.length : ℤ) := by omega
            exact_mod_cast this
          rw [hk0, Nat.cast_sub (by omega : 1 ≤ W.length)]
          push_cast
          ring
        rw [hkm1, hpl_int_per W (q - 1) ((W.length - 1 : ℕ) : ℝ),
            hpl_nat W (W.length - 1) (by omega)]
        simp only [hp_eq]
      · have hp_eq : (idx + W.length - 1) % W.length = idx - 1 := by
          have h1 : idx + W.length - 1 = (idx - 1) + W.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hkm1 : (k : ℝ) - 1 =
            ((idx - 1 : ℕ) : ℝ) + (q : ℝ) * (W.length : ℝ) := by
          have hk_r : (k : ℝ) = (idx : ℝ) + (q : ℝ) * (W.length : ℝ) := by exact_mod_cast hk_eq
          rw [hk_r, Nat.cast_sub (by omega : 1 ≤ idx)]
          push_cast
          ring
        rw [hkm1, hpl_int_per W q ((idx - 1 : ℕ) : ℝ), hpl_nat W (idx - 1) (by omega)]
        simp only [hp_eq]
    have hv_next : plCurve W ((k : ℝ) + 1) =
        W[(idx + 1) % W.length]'(Nat.mod_lt _ hposW) := by
      by_cases hlast : idx + 1 < W.length
      · have hnx_eq : (idx + 1) % W.length = idx + 1 := Nat.mod_eq_of_lt hlast
        have hkp1 : (k : ℝ) + 1 =
            ((idx + 1 : ℕ) : ℝ) + (q : ℝ) * (W.length : ℝ) := by
          have hk_r : (k : ℝ) = (idx : ℝ) + (q : ℝ) * (W.length : ℝ) := by exact_mod_cast hk_eq
          rw [hk_r]
          push_cast
          ring
        rw [hkp1, hpl_int_per W q ((idx + 1 : ℕ) : ℝ), hpl_nat W (idx + 1) hlast]
        simp only [hnx_eq]
      · have hidx_last : idx + 1 = W.length := by omega
        have hnx_eq : (idx + 1) % W.length = 0 := by rw [hidx_last, Nat.mod_self]
        have hkp1 : (k : ℝ) + 1 = (0 : ℝ) + ((q + 1 : ℤ) : ℝ) * (W.length : ℝ) := by
          have hk_r : (k : ℝ) = (idx : ℝ) + (q : ℝ) * (W.length : ℝ) := by exact_mod_cast hk_eq
          have hl_r : (idx : ℝ) + 1 = (W.length : ℝ) := by exact_mod_cast hidx_last
          rw [hk_r]
          push_cast
          linear_combination hl_r
        rw [hkp1, hpl_int_per W (q + 1) 0,
            show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, hpl_nat W 0 hposW]
        simp only [hnx_eq]
    unfold smoothCornerRound
    rw [dif_neg hneW]
    dsimp only [cornerArc, s, k, idx]
    rw [hv_curr, hv_prev, hv_next]
  have hSCR_win : ∀ (W : List R3), 3 ≤ W.length → ∀ (k : ℤ) (s_tilde : ℝ),
      (k : ℝ) - 1 + ε₀ ≤ s_tilde → s_tilde ≤ (k : ℝ) + 1 - ε₀ →
      smoothCornerRound W ε₀ (2 * Real.pi * s_tilde / (W.length : ℝ)) =
        cornerArc (plCurve W (k : ℝ))
          (plCurve W (k : ℝ) - plCurve W ((k : ℝ) - 1))
          (plCurve W ((k : ℝ) + 1) - plCurve W (k : ℝ))
          (s_tilde - (k : ℝ)) := by
    intro W h3W k s_tilde hs_lo hs_hi
    have hnW_ne : (W.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let θ_s : ℝ := 2 * Real.pi * s_tilde / (W.length : ℝ)
    have hs_eq : (W.length : ℝ) * θ_s / (2 * Real.pi) = s_tilde := by
      dsimp only [θ_s]
      field_simp
    have hbase := hSCR_base W h3W θ_s
    dsimp only at hbase
    rw [hs_eq] at hbase
    rw [hbase]
    by_cases hc1 : s_tilde < (k : ℝ) - 1 / 2
    · have hfl : Int.floor (s_tilde + 1 / 2) = k - 1 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl]
      push_cast
      have hkp : (k : ℝ) - 1 + 1 = (k : ℝ) := by ring
      rw [hkp, hCA_pos _ _ _ _ (by linarith), hCA_neg _ _ _ _ (by linarith)]
      module
    · by_cases hc2 : s_tilde < (k : ℝ) + 1 / 2
      · have hfl : Int.floor (s_tilde + 1 / 2) = k := by
          rw [Int.floor_eq_iff]
          exact ⟨by linarith, by linarith⟩
        rw [hfl]
      · have hfl : Int.floor (s_tilde + 1 / 2) = k + 1 := by
          rw [Int.floor_eq_iff]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [hfl]
        push_cast
        have hkm : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
        rw [hkm, hCA_neg _ _ _ _ (by linarith), hCA_pos _ _ _ _ (by linarith)]
        module
  have hV0 : plCurve V (0 : ℝ) = A := by
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, hpl_nat V 0 hn_pos]
    rfl
  have hV1 : plCurve V (1 : ℝ) = C := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, hpl_nat V 1 (by omega)]
    rfl
  have hVn : plCurve V (n : ℝ) = A := by
    have heq : (n : ℝ) = (0 : ℝ) + ((1 : ℤ) : ℝ) * (V.length : ℝ) := by
      dsimp only [n]; push_cast; ring
    rw [heq, hpl_int_per V 1 0, hV0]
  have hVn1 : plCurve V ((n : ℝ) - 1) = plCurve V (-1 : ℝ) := by
    have heq : (n : ℝ) - 1 = (-1 : ℝ) + ((1 : ℤ) : ℝ) * (V.length : ℝ) := by
      dsimp only [n]; push_cast; ring
    rw [heq, hpl_int_per V 1 (-1)]
  let d_in_A : R3 := A - plCurve V (-1 : ℝ)
  let d_out_C : R3 := plCurve V (2 : ℝ) - C
  let subdivCurveS : ℝ → ℝ → R3 := fun β s =>
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    let q : ℤ := Int.floor ((s + 1 / 2) / N)
    let s₀ : ℝ := s - (q : ℝ) * N
    let w : R3 := L⁻¹ • (C - A)
    if s₀ < L / 2 then
      cornerArc A d_in_A w s₀
    else if s₀ < L + 1 / 2 then
      cornerArc C w d_out_C (s₀ - L)
    else
      smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ))
  have hSub_shift : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ (m : ℤ) (s : ℝ),
      subdivCurveS β (s + (m : ℝ) * ((n : ℝ) + β)) = subdivCurveS β s := by
    intro β hβ0 _ m s
    let N : ℝ := (n : ℝ) + β
    have hN_pos : 0 < N := by dsimp only [N]; linarith
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hdiv : ((s + (m : ℝ) * N) + 1 / 2) / N = (s + 1 / 2) / N + (m : ℝ) := by
      field_simp; ring
    have hs₀ : (s + (m : ℝ) * N) -
        (Int.floor (((s + (m : ℝ) * N) + 1 / 2) / N) : ℝ) * N =
        s - (Int.floor ((s + 1 / 2) / N) : ℝ) * N := by
      rw [hdiv, Int.floor_add_intCast]
      push_cast
      ring
    dsimp only [subdivCurveS]
    change (let L : ℝ := 1 + β
      let s₀ : ℝ := (s + (m : ℝ) * N) -
        (Int.floor (((s + (m : ℝ) * N) + 1 / 2) / N) : ℝ) * N
      let w : R3 := L⁻¹ • (C - A)
      if s₀ < L / 2 then cornerArc A d_in_A w s₀
      else if s₀ < L + 1 / 2 then cornerArc C w d_out_C (s₀ - L)
      else smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ))) = _
    rw [hs₀]
  have hSub_q0 : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ σ : ℝ,
      -1 / 2 ≤ σ → σ < (n : ℝ) + β - 1 / 2 →
      subdivCurveS β σ =
        let L : ℝ := 1 + β
        let w : R3 := L⁻¹ • (C - A)
        if σ < L / 2 then cornerArc A d_in_A w σ
        else if σ < L + 1 / 2 then cornerArc C w d_out_C (σ - L)
        else smoothCornerRound V ε₀ (2 * Real.pi * (σ - β) / (n : ℝ)) := by
    intro β hβ0 _ σ hlo hhi
    have hN_pos : (0 : ℝ) < (n : ℝ) + β := by linarith
    have hfl : Int.floor ((σ + 1 / 2) / ((n : ℝ) + β)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_zero]; exact div_nonneg (by linarith) (le_of_lt hN_pos)
      · rw [Int.cast_zero, zero_add]; exact (div_lt_one hN_pos).mpr (by linarith)
    dsimp only [subdivCurveS]
    simp only [hfl, Int.cast_zero, zero_mul, sub_zero]
  have hSub_qm1 : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ σ : ℝ,
      -((n : ℝ) + β) - 1 / 2 ≤ σ → σ < -1 / 2 →
      subdivCurveS β σ =
        let L : ℝ := 1 + β
        let s₀ : ℝ := σ + ((n : ℝ) + β)
        let w : R3 := L⁻¹ • (C - A)
        if s₀ < L / 2 then cornerArc A d_in_A w s₀
        else if s₀ < L + 1 / 2 then cornerArc C w d_out_C (s₀ - L)
        else smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ)) := by
    intro β hβ0 _ σ hlo hhi
    have hN_pos : (0 : ℝ) < (n : ℝ) + β := by linarith
    have hfl : Int.floor ((σ + 1 / 2) / ((n : ℝ) + β)) = -1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_neg, Int.cast_one, le_div_iff₀ hN_pos]; linarith
      · rw [Int.cast_neg, Int.cast_one, neg_add_cancel, div_lt_iff₀ hN_pos]; linarith
    have hs₀ : σ - ((-1 : ℤ) : ℝ) * ((n : ℝ) + β) = σ + ((n : ℝ) + β) := by
      push_cast; ring
    dsimp only [subdivCurveS]
    simp only [hfl, hs₀]
  have hSub_qp1 : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ σ : ℝ,
      (n : ℝ) + β - 1 / 2 ≤ σ → σ < 2 * ((n : ℝ) + β) - 1 / 2 →
      subdivCurveS β σ =
        let L : ℝ := 1 + β
        let s₀ : ℝ := σ - ((n : ℝ) + β)
        let w : R3 := L⁻¹ • (C - A)
        if s₀ < L / 2 then cornerArc A d_in_A w s₀
        else if s₀ < L + 1 / 2 then cornerArc C w d_out_C (s₀ - L)
        else smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ)) := by
    intro β hβ0 _ σ hlo hhi
    have hN_pos : (0 : ℝ) < (n : ℝ) + β := by linarith
    have hfl : Int.floor ((σ + 1 / 2) / ((n : ℝ) + β)) = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ hN_pos]; linarith
      · rw [Int.cast_one, div_lt_iff₀ hN_pos]; linarith
    dsimp only [subdivCurveS]
    simp only [hfl, Int.cast_one, one_mul]
  have hn_ge3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hCA_seg_AC : ∀ (L σ : ℝ), L ≠ 0 →
      C + (σ - L) • (L⁻¹ • (C - A)) = A + σ • (L⁻¹ • (C - A)) := by
    intro L σ hL_ne
    rw [smul_smul, smul_smul, sub_mul, mul_inv_cancel₀ hL_ne]
    module
  have hWinA : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ (m : ℤ) (s : ℝ),
      -1 + ε₀ ≤ s - (m : ℝ) * ((n : ℝ) + β) →
      s - (m : ℝ) * ((n : ℝ) + β) ≤ 1 + β - ε₀ →
      subdivCurveS β s =
        cornerArc A d_in_A ((1 + β)⁻¹ • (C - A)) (s - (m : ℝ) * ((n : ℝ) + β)) := by
    intro β hβ0 hβ1 m s hσ_lo hσ_hi
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    let σ : ℝ := s - (m : ℝ) * N
    change -1 + ε₀ ≤ σ at hσ_lo
    change σ ≤ L - ε₀ at hσ_hi
    change subdivCurveS β s = cornerArc A d_in_A (L⁻¹ • (C - A)) σ
    have hs_eq : s = σ + (m : ℝ) * N := by dsimp only [σ]; ring
    rw [hs_eq, hSub_shift β hβ0 hβ1 m σ]
    have hL_ne : L ≠ 0 := by dsimp only [L]; linarith
    by_cases hc1 : σ < -1 / 2
    · rw [hSub_qm1 β hβ0 hβ1 σ (by linarith) hc1]
      dsimp only
      have hs0_gt1 : ¬ (σ + ((n : ℝ) + β) < (1 + β) / 2) := by
        dsimp only [L] at hσ_hi; linarith
      have hs0_gt2 : ¬ (σ + ((n : ℝ) + β) < (1 + β) + 1 / 2) := by
        dsimp only [L] at hσ_hi; linarith
      rw [if_neg hs0_gt1, if_neg hs0_gt2]
      have hsub : σ + ((n : ℝ) + β) - β = σ + (n : ℝ) := by ring
      rw [hsub]
      have hscr := hSCR_win V hn3 (n : ℤ) (σ + (n : ℝ))
        (by push_cast; linarith) (by push_cast; linarith)
      dsimp only [n] at hscr ⊢
      rw [hscr]
      push_cast
      have hdiff : σ + (V.length : ℝ) - (V.length : ℝ) = σ := by ring
      rw [hdiff, hVn, hVn1, hCA_neg _ _ _ σ (by linarith), hCA_neg _ _ _ σ (by linarith)]
    · rw [hSub_q0 β hβ0 hβ1 σ (by linarith) (by dsimp only [L] at hσ_hi; linarith)]
      dsimp only
      by_cases hc2 : σ < (1 + β) / 2
      · rw [if_pos hc2]
      · have hc3 : σ < (1 + β) + 1 / 2 := by dsimp only [L] at hσ_hi; linarith
        rw [if_neg hc2, if_pos hc3]
        have h1 : σ - (1 + β) ≤ -ε₀ := by dsimp only [L] at hσ_hi; linarith
        have h2 : ε₀ ≤ σ := by linarith
        rw [hCA_neg _ _ _ _ h1, hCA_pos _ _ _ _ h2]
        exact hCA_seg_AC (1 + β) σ hL_ne
  have hWinC : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ (m : ℤ) (s : ℝ),
      ε₀ ≤ s - (m : ℝ) * ((n : ℝ) + β) →
      s - (m : ℝ) * ((n : ℝ) + β) ≤ 1 + β + 1 - ε₀ →
      subdivCurveS β s =
        cornerArc C ((1 + β)⁻¹ • (C - A)) d_out_C (s - (m : ℝ) * ((n : ℝ) + β) - (1 + β)) := by
    intro β hβ0 hβ1 m s hσ_lo hσ_hi
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    let σ : ℝ := s - (m : ℝ) * N
    change ε₀ ≤ σ at hσ_lo
    change σ ≤ L + 1 - ε₀ at hσ_hi
    change subdivCurveS β s = cornerArc C ((1 + β)⁻¹ • (C - A)) d_out_C (σ - L)
    have hs_eq : s = σ + (m : ℝ) * N := by dsimp only [σ]; ring
    rw [hs_eq, hSub_shift β hβ0 hβ1 m σ]
    have hL_ne : L ≠ 0 := by dsimp only [L]; linarith
    rw [hSub_q0 β hβ0 hβ1 σ (by linarith) (by dsimp only [L] at hσ_hi; linarith)]
    dsimp only
    by_cases hc1 : σ < (1 + β) / 2
    · rw [if_pos hc1]
      have h2 : σ - (1 + β) ≤ -ε₀ := by linarith
      rw [hCA_pos _ _ _ _ hσ_lo, hCA_neg _ _ _ _ h2]
      exact (hCA_seg_AC (1 + β) σ hL_ne).symm
    · by_cases hc2 : σ < (1 + β) + 1 / 2
      · rw [if_neg hc1, if_pos hc2]
      · rw [if_neg hc1, if_neg hc2]
        have hscr := hSCR_win V hn3 2 (σ - β)
          (by norm_num; linarith)
          (by norm_num; dsimp only [L] at hσ_hi; linarith)
        dsimp only [n] at hscr ⊢
        rw [hscr]
        norm_num
        rw [hV1]
        have hneg : σ - β - 2 ≤ -ε₀ := by dsimp only [L] at hσ_hi; linarith
        have hpos : ε₀ ≤ σ - L := by dsimp only [L]; linarith
        rw [hCA_neg _ _ _ _ hneg, hCA_pos _ _ _ _ hpos]
        dsimp only [d_out_C, L]
        module
  have hWinR : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ (m : ℤ) (s : ℝ) (r : ℕ),
      2 ≤ r → r < n →
      (r : ℝ) - 1 + ε₀ ≤ s - (m : ℝ) * ((n : ℝ) + β) - β →
      s - (m : ℝ) * ((n : ℝ) + β) - β ≤ (r : ℝ) + 1 - ε₀ →
      subdivCurveS β s =
        cornerArc (plCurve V (r : ℝ))
          (plCurve V (r : ℝ) - plCurve V ((r : ℝ) - 1))
          (plCurve V ((r : ℝ) + 1) - plCurve V (r : ℝ))
          (s - (m : ℝ) * ((n : ℝ) + β) - β - (r : ℝ)) := by
    intro β hβ0 hβ1 m s r hr2 hrn hlo hhi
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    let σ : ℝ := s - (m : ℝ) * N
    change (r : ℝ) - 1 + ε₀ ≤ σ - β at hlo
    change σ - β ≤ (r : ℝ) + 1 - ε₀ at hhi
    change subdivCurveS β s =
      cornerArc (plCurve V (r : ℝ))
        (plCurve V (r : ℝ) - plCurve V ((r : ℝ) - 1))
        (plCurve V ((r : ℝ) + 1) - plCurve V (r : ℝ))
        (σ - β - (r : ℝ))
    have hs_eq : s = σ + (m : ℝ) * N := by dsimp only [σ]; ring
    rw [hs_eq, hSub_shift β hβ0 hβ1 m σ]
    have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hrn
    have hσ_gt : L / 2 < σ := by dsimp only [L]; linarith
    by_cases hc1 : σ < L + 1 / 2
    · rw [hSub_q0 β hβ0 hβ1 σ (by dsimp only [L] at hσ_gt; linarith)
            (by dsimp only [L] at hc1; linarith)]
      dsimp only
      have hnlt : ¬ (σ < (1 + β) / 2) := by dsimp only [L] at hσ_gt; linarith
      have hlt2 : σ < (1 + β) + 1 / 2 := hc1
      rw [if_neg hnlt, if_pos hlt2]
      have hr_lt3 : (r : ℝ) < 3 := by dsimp only [L] at hc1; linarith
      have hr_nat_lt3 : r < 3 := by exact_mod_cast hr_lt3
      have hr_eq2 : r = 2 := by omega
      subst hr_eq2
      norm_num at hlo ⊢
      rw [hV1]
      have hp1 : ε₀ ≤ σ - (1 + β) := by linarith
      have hn1 : σ - β - 2 ≤ -ε₀ := by dsimp only [L] at hc1; linarith
      rw [hCA_pos _ _ _ _ hp1, hCA_neg _ _ _ _ hn1]
      dsimp only [d_out_C]
      module
    · by_cases hc2 : σ < N - 1 / 2
      · rw [hSub_q0 β hβ0 hβ1 σ (by dsimp only [L] at hσ_gt; linarith) hc2]
        dsimp only
        have hnlt1 : ¬ (σ < (1 + β) / 2) := by dsimp only [L] at hσ_gt; linarith
        have hnlt2 : ¬ (σ < (1 + β) + 1 / 2) := hc1
        rw [if_neg hnlt1, if_neg hnlt2]
        have hscr := hSCR_win V hn3 (r : ℤ) (σ - β)
          (by push_cast; linarith) (by push_cast; linarith)
        dsimp only [n] at hscr ⊢
        rw [hscr]
        push_cast
        rfl
      · rw [hSub_qp1 β hβ0 hβ1 σ (by dsimp only [N] at hc2; linarith) (by linarith)]
        dsimp only
        have hs0_lt : σ - ((n : ℝ) + β) < (1 + β) / 2 := by linarith
        rw [if_pos hs0_lt]
        have hr_gt : (n : ℝ) - 2 < (r : ℝ) := by dsimp only [N] at hc2; linarith
        have hr_eq : r = n - 1 := by
          have : n - 1 ≤ r := by
            by_contra hlt
            have hle : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show r + 2 ≤ n by omega)
            linarith
          omega
        have hr_cast : (r : ℝ) = (n : ℝ) - 1 := by
          rw [hr_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hnp1 : (n : ℝ) - 1 + 1 = (n : ℝ) := by ring
        rw [hr_cast, hnp1, hVn, hVn1]
        have hn_lhs : σ - ((n : ℝ) + β) ≤ -ε₀ := by linarith
        have hp_rhs : ε₀ ≤ σ - β - ((n : ℝ) - 1) := by dsimp only [N] at hc2; linarith
        rw [hCA_neg _ _ _ _ hn_lhs, hCA_pos _ _ _ _ hp_rhs]
        dsimp only [d_in_A]
        module
  have hEdge0 : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ s : ℝ,
      ε₀ * (1 + β) ≤ s → s ≤ (1 + β) * (1 - ε₀) →
      subdivCurveS β s = plCurve V (s / (1 + β)) := by
    intro β hβ0 hβ1 s hlo hhi
    let L : ℝ := 1 + β
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hwA := hWinA β hβ0 hβ1 0 s
      (by simp; nlinarith) (by simp; nlinarith)
    simp only [Int.cast_zero, zero_mul, sub_zero] at hwA
    rw [hwA, hCA_pos _ _ _ _ (by nlinarith)]
    have hα0 : 0 ≤ s / L := div_nonneg (by nlinarith) (le_of_lt hL_pos)
    have hα1 : s / L < 1 := (div_lt_one hL_pos).mpr (by nlinarith)
    have hseg := hpl_seg V hn_ne ⟨0, hn_pos⟩ (s / L) hα0 hα1
    have hmod1 : (0 + 1) % V.length = 1 := Nat.mod_eq_of_lt (by dsimp only [n] at hn3; omega)
    simp only [Nat.cast_zero, zero_add, hmod1] at hseg
    have hv0 : V[0]'hn_pos = A := rfl
    have hv1 : V[1]'(by dsimp only [n] at hn3; omega) = C := rfl
    rw [hseg, hv0, hv1, smul_smul, div_eq_mul_inv]
    module
  have hEdgeJ : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ (j : Fin n), 1 ≤ j.val → ∀ s : ℝ,
      β + (j.val : ℝ) + ε₀ ≤ s → s ≤ β + (j.val : ℝ) + 1 - ε₀ →
      subdivCurveS β s = plCurve V (s - β) := by
    intro β hβ0 hβ1 j hj1 s hlo hhi
    let α : ℝ := s - β - (j.val : ℝ)
    have hα0 : 0 ≤ α := by dsimp only [α]; linarith
    have hα1 : α < 1 := by dsimp only [α]; linarith
    have hα_eps : ε₀ ≤ α := by dsimp only [α]; linarith
    have hpl_eq : plCurve V (s - β) =
        plCurve V (j.val : ℝ) + α • (plCurve V ((j.val : ℝ) + 1) - plCurve V (j.val : ℝ)) := by
      have hs_arg : s - β = (j.val : ℝ) + α := by dsimp only [α]; ring
      rw [hs_arg, hpl_seg V hn_ne j α hα0 hα1, hpl_nat V j.val j.isLt]
      have hnext : plCurve V ((j.val : ℝ) + 1) =
          V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) := by
        by_cases hlast : j.val + 1 < n
        · have hmod : (j.val + 1) % V.length = j.val + 1 := Nat.mod_eq_of_lt hlast
          have hcast : (j.val : ℝ) + 1 = ((j.val + 1 : ℕ) : ℝ) := by push_cast; rfl
          rw [hcast, hpl_nat V (j.val + 1) hlast]
          simp only [hmod]
        · have hj_last : j.val + 1 = n := by omega
          have hmod : (j.val + 1) % V.length = 0 := by
            dsimp only [n] at hj_last; rw [hj_last, Nat.mod_self]
          have hcast : (j.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hj_last
          rw [hcast, hVn]
          simp only [hmod]
          rfl
      rw [hnext]
      module
    rw [hpl_eq]
    by_cases hj_eq1 : j.val = 1
    · have hwC := hWinC β hβ0 hβ1 0 s
        (by simp [hj_eq1] at hlo ⊢; linarith)
        (by simp [hj_eq1] at hhi ⊢; linarith)
      simp only [Int.cast_zero, zero_mul, sub_zero] at hwC
      have h12 : (1 : ℝ) + 1 = 2 := by norm_num
      have harg : s - (1 + β) = α := by dsimp only [α]; rw [hj_eq1]; push_cast; ring
      rw [hwC, harg, hCA_pos _ _ _ _ hα_eps]
      simp only [hj_eq1, Nat.cast_one, h12, hV1, d_out_C]
    · have hj2 : 2 ≤ j.val := by omega
      have hwR := hWinR β hβ0 hβ1 0 s j.val hj2 j.isLt
        (by simp; linarith) (by simp; linarith)
      simp only [Int.cast_zero, zero_mul, sub_zero] at hwR
      rw [hwR, show s - β - (j.val : ℝ) = α from rfl, hCA_pos _ _ _ _ hα_eps]
  have hEnd0 : ∀ θ : ℝ,
      subdivCurveS 0 ((n : ℝ) * θ / (2 * Real.pi)) = smoothCornerRound V ε₀ θ := by
    intro θ
    let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let m : ℤ := k / (n : ℤ)
    let r : ℕ := (k % (n : ℤ)).toNat
    have hmod_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hr_lt : r < n := by dsimp only [r]; omega
    have hk_eq : k = (r : ℤ) + m * (n : ℤ) := by
      have hdiv := Int.ediv_mul_add_emod k (n : ℤ)
      dsimp only [r, m]
      omega
    have hk_r : (k : ℝ) = (r : ℝ) + (m : ℝ) * (n : ℝ) := by exact_mod_cast hk_eq
    let σ : ℝ := s - (m : ℝ) * ((n : ℝ) + 0)
    have hσ_sub : σ - (r : ℝ) = s - (k : ℝ) := by
      dsimp only [σ]; rw [hk_r]; ring
    have hsk_lo : -1 / 2 ≤ s - (k : ℝ) := by
      have hle : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      linarith
    have hsk_hi : s - (k : ℝ) < 1 / 2 := by
      have hlt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      linarith
    have hpl_k0 : plCurve V (k : ℝ) = plCurve V (r : ℝ) := by
      rw [hk_r]; exact hpl_int_per V m (r : ℝ)
    have hpl_km1 : plCurve V ((k : ℝ) - 1) = plCurve V ((r : ℝ) - 1) := by
      have : (k : ℝ) - 1 = ((r : ℝ) - 1) + (m : ℝ) * (n : ℝ) := by rw [hk_r]; ring
      rw [this]; exact hpl_int_per V m ((r : ℝ) - 1)
    have hpl_kp1 : plCurve V ((k : ℝ) + 1) = plCurve V ((r : ℝ) + 1) := by
      have : (k : ℝ) + 1 = ((r : ℝ) + 1) + (m : ℝ) * (n : ℝ) := by rw [hk_r]; ring
      rw [this]; exact hpl_int_per V m ((r : ℝ) + 1)
    have hbase := hSCR_base V hn3 θ
    dsimp only at hbase
    change subdivCurveS 0 s = smoothCornerRound V ε₀ θ
    rw [hbase]
    change subdivCurveS 0 s =
      cornerArc (plCurve V (k : ℝ))
        (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1))
        (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ))
        (s - (k : ℝ))
    rw [hpl_k0, hpl_km1, hpl_kp1]
    rcases r with _ | _ | r_tail
    · simp only [Nat.cast_zero, sub_zero] at hσ_sub
      have hwA := hWinA 0 le_rfl zero_le_one m s
        (by change -1 + ε₀ ≤ σ; linarith [hσ_sub])
        (by change σ ≤ 1 + 0 - ε₀; linarith [hσ_sub])
      rw [hwA]
      have h0sub : s - (m : ℝ) * (n : ℝ) = s - (k : ℝ) := by
        dsimp only [σ] at hσ_sub; linarith
      have h0m1 : (0 : ℝ) - 1 = -1 := by norm_num
      have h0p1 : (0 : ℝ) + 1 = 1 := by norm_num
      simp only [Nat.cast_zero, h0m1, h0p1, hV0, hV1, add_zero, inv_one, one_smul, h0sub, d_in_A]
    · have hr1_eq : (((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [hr1_eq] at hσ_sub ⊢
      have hwC := hWinC 0 le_rfl zero_le_one m s
        (by change ε₀ ≤ σ; linarith [hσ_sub])
        (by change σ ≤ 1 + 0 + 1 - ε₀; linarith [hσ_sub])
      rw [hwC]
      have h1sub : s - (m : ℝ) * (n : ℝ) - 1 = s - (k : ℝ) := by
        dsimp only [σ] at hσ_sub; linarith
      have h1m1 : (1 : ℝ) - 1 = 0 := by norm_num
      have h1p1 : (1 : ℝ) + 1 = 2 := by norm_num
      simp only [h1m1, h1p1, hV0, hV1, add_zero, inv_one, one_smul, h1sub, d_out_C]
    · have hwR := hWinR 0 le_rfl zero_le_one m s (r_tail + 2) (by omega) hr_lt
        (by change ((r_tail + 2 : ℕ) : ℝ) - 1 + ε₀ ≤ σ - 0; linarith [hσ_sub])
        (by change σ - 0 ≤ ((r_tail + 2 : ℕ) : ℝ) + 1 - ε₀; linarith [hσ_sub])
      rw [hwR]
      have hrsub : s - (m : ℝ) * ((n : ℝ) + 0) - 0 - ((r_tail + 2 : ℕ) : ℝ) = s - (k : ℝ) := by
        dsimp only [σ] at hσ_sub; linarith
      rw [hrsub]
  have hEnd1 : ∀ θ : ℝ,
      subdivCurveS 1 (((n : ℝ) + 1) * θ / (2 * Real.pi)) = smoothCornerRound V_mid ε₀ θ := by
    intro θ
    have hlen_mid : V_mid.length = n + 1 := by simp [V_mid, V, n]
    have h3_mid : 3 ≤ V_mid.length := by omega
    have hVmid_shift : ∀ (p : ℕ) (hp : p + 1 < n),
        V_mid[p + 2]'(by omega) = V[p + 1]'hp := fun _ _ => rfl
    have hVmid0 : plCurve V_mid (0 : ℝ) = A := by
      rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, hpl_nat V_mid 0 (by omega)]
      rfl
    have hVmid1 : plCurve V_mid (1 : ℝ) = M := by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, hpl_nat V_mid 1 (by omega)]
      rfl
    have hVmid2 : plCurve V_mid (2 : ℝ) = C := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, hpl_nat V_mid 2 (by omega)]
      rfl
    have hVmid3 : plCurve V_mid (3 : ℝ) = plCurve V (2 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hpl_nat V_mid 3 (by omega),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, hpl_nat V 2 hn3]
      exact hVmid_shift 1 hn3
    have hVmid_m1 : plCurve V_mid (-1 : ℝ) = plCurve V (-1 : ℝ) := by
      have heq1 : (-1 : ℝ) + ((1 : ℤ) : ℝ) * (V_mid.length : ℝ) = (n : ℝ) := by
        rw [hlen_mid]; push_cast; ring
      rw [← hpl_int_per V_mid 1 (-1), heq1, hpl_nat V_mid n (by omega), ← hVn1]
      have hn_cast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hn_cast, hpl_nat V (n - 1) (by omega)]
      have hidx_m : n = (n - 2) + 2 := by omega
      have hidx_v : n - 1 = (n - 2) + 1 := by omega
      have hp_lt : (n - 2) + 1 < n := by omega
      calc V_mid[n]'(by omega)
        _ = V_mid[(n - 2) + 2]'(by omega) := by congr 1
        _ = V[(n - 2) + 1]'hp_lt := hVmid_shift (n - 2) hp_lt
        _ = V[n - 1]'(by omega) := by congr 1
    let s : ℝ := ((n : ℝ) + 1) * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let m : ℤ := k / ((n + 1 : ℕ) : ℤ)
    let r' : ℕ := (k % ((n + 1 : ℕ) : ℤ)).toNat
    have hmod_nn : 0 ≤ k % ((n + 1 : ℕ) : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % ((n + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) :=
      Int.emod_lt_of_pos k (by omega)
    have hr'_lt : r' < n + 1 := by dsimp only [r']; omega
    have hk_eq : k = (r' : ℤ) + m * ((n + 1 : ℕ) : ℤ) := by
      have hdiv := Int.ediv_mul_add_emod k ((n + 1 : ℕ) : ℤ)
      dsimp only [r', m]
      omega
    have hk_r : (k : ℝ) = (r' : ℝ) + (m : ℝ) * ((n : ℝ) + 1) := by
      have : (k : ℝ) = (r' : ℝ) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk_eq
      push_cast at this
      exact this
    let σ : ℝ := s - (m : ℝ) * ((n : ℝ) + 1)
    have hσ_sub : σ - (r' : ℝ) = s - (k : ℝ) := by
      dsimp only [σ]; rw [hk_r]; ring
    have hsk_lo : -1 / 2 ≤ s - (k : ℝ) := by
      have hle : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      linarith
    have hsk_hi : s - (k : ℝ) < 1 / 2 := by
      have hlt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      linarith
    have hpl_k0 : plCurve V_mid (k : ℝ) = plCurve V_mid (r' : ℝ) := by
      have : (k : ℝ) = (r' : ℝ) + (m : ℝ) * (V_mid.length : ℝ) := by
        rw [hlen_mid]; push_cast; exact hk_r
      rw [this]; exact hpl_int_per V_mid m (r' : ℝ)
    have hpl_km1 : plCurve V_mid ((k : ℝ) - 1) = plCurve V_mid ((r' : ℝ) - 1) := by
      have : (k : ℝ) - 1 = ((r' : ℝ) - 1) + (m : ℝ) * (V_mid.length : ℝ) := by
        rw [hlen_mid]; push_cast; linarith [hk_r]
      rw [this]; exact hpl_int_per V_mid m ((r' : ℝ) - 1)
    have hpl_kp1 : plCurve V_mid ((k : ℝ) + 1) = plCurve V_mid ((r' : ℝ) + 1) := by
      have : (k : ℝ) + 1 = ((r' : ℝ) + 1) + (m : ℝ) * (V_mid.length : ℝ) := by
        rw [hlen_mid]; push_cast; linarith [hk_r]
      rw [this]; exact hpl_int_per V_mid m ((r' : ℝ) + 1)
    have hs_mid : (V_mid.length : ℝ) * θ / (2 * Real.pi) = s := by
      rw [hlen_mid]; push_cast; rfl
    have hbase := hSCR_base V_mid h3_mid θ
    dsimp only at hbase
    rw [hs_mid] at hbase
    change subdivCurveS 1 s = smoothCornerRound V_mid ε₀ θ
    rw [hbase, hpl_k0, hpl_km1, hpl_kp1]
    have hMA : M - A = (1 + (1 : ℝ))⁻¹ • (C - A) := by
      dsimp only [M]; norm_num; module
    have hCM : C - M = (1 + (1 : ℝ))⁻¹ • (C - A) := by
      dsimp only [M]; norm_num; module
    rcases r' with _ | _ | _ | r_tail
    · simp only [Nat.cast_zero, sub_zero] at hσ_sub
      have hwA := hWinA 1 zero_le_one le_rfl m s
        (by change -1 + ε₀ ≤ σ; linarith [hσ_sub])
        (by change σ ≤ 1 + 1 - ε₀; linarith [hσ_sub])
      rw [hwA]
      have h0sub : s - (m : ℝ) * ((n : ℝ) + 1) = s - (k : ℝ) := hσ_sub
      have h0m1 : (0 : ℝ) - 1 = -1 := by norm_num
      have h0p1 : (0 : ℝ) + 1 = 1 := by norm_num
      rw [Nat.cast_zero, h0m1, h0p1, hVmid0, hVmid_m1, hVmid1, hMA, h0sub]
    · have hr1_eq : (((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [hr1_eq] at hσ_sub ⊢
      have hwA := hWinA 1 zero_le_one le_rfl m s
        (by change -1 + ε₀ ≤ σ; linarith [hσ_sub])
        (by change σ ≤ 1 + 1 - ε₀; linarith [hσ_sub])
      have hσ_eps : ε₀ ≤ s - (m : ℝ) * ((n : ℝ) + 1) := by
        dsimp only [σ] at hσ_sub; linarith
      rw [hwA, hCA_pos _ _ _ _ hσ_eps]
      have h1m1 : (1 : ℝ) - 1 = 0 := by norm_num
      have h1p1 : (1 : ℝ) + 1 = 2 := by norm_num
      have h1sub : s - (m : ℝ) * ((n : ℝ) + 1) = (s - (k : ℝ)) + 1 := by
        dsimp only [σ] at hσ_sub; linarith
      rw [h1m1, h1p1, hVmid1, hVmid0, hVmid2, h1sub]
      dsimp only [cornerArc, M]
      have hzero_diff : (C - (1 / 2 : ℝ) • (A + C)) - ((1 / 2 : ℝ) • (A + C) - A) = 0 := by
        module
      rw [hzero_diff, smul_zero, add_zero]
      norm_num
      module
    · have hr2_eq : (((0 + 1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
      rw [hr2_eq] at hσ_sub ⊢
      have hwC := hWinC 1 zero_le_one le_rfl m s
        (by change ε₀ ≤ σ; linarith [hσ_sub])
        (by change σ ≤ 1 + 1 + 1 - ε₀; linarith [hσ_sub])
      rw [hwC]
      have h2sub : s - (m : ℝ) * ((n : ℝ) + 1) - (1 + 1) = s - (k : ℝ) := by
        dsimp only [σ] at hσ_sub; linarith
      have h2m1 : (2 : ℝ) - 1 = 1 := by norm_num
      have h2p1 : (2 : ℝ) + 1 = 3 := by norm_num
      rw [h2m1, h2p1, hVmid2, hVmid1, hVmid3, hCM, h2sub]
    · let r_v : ℕ := r_tail + 2
      have hrv_lt : r_v < n := by dsimp only [r_v]; omega
      have hr'_cast : ((r_tail + 3 : ℕ) : ℝ) = (r_v : ℝ) + 1 := by
        dsimp only [r_v]; push_cast; ring
      have hwR := hWinR 1 zero_le_one le_rfl m s r_v (by dsimp only [r_v]; omega) hrv_lt
        (by change (r_v : ℝ) - 1 + ε₀ ≤ σ - 1; linarith [hσ_sub, hr'_cast])
        (by change σ - 1 ≤ (r_v : ℝ) + 1 - ε₀; linarith [hσ_sub, hr'_cast])
      rw [hwR]
      have hrsub : s - (m : ℝ) * ((n : ℝ) + 1) - 1 - (r_v : ℝ) = s - (k : ℝ) := by
        dsimp only [σ] at hσ_sub; linarith [hσ_sub, hr'_cast]
      have hpt0 : plCurve V_mid ((r_v : ℝ) + 1) = plCurve V (r_v : ℝ) := by
        have hc : (r_v : ℝ) + 1 = ((r_tail + 1 + 2 : ℕ) : ℝ) := (Nat.cast_add_one r_v).symm
        have hc2 : (r_v : ℝ) = ((r_tail + 1 + 1 : ℕ) : ℝ) := rfl
        rw [hc, hpl_nat V_mid (r_tail + 1 + 2) (by omega),
            hc2, hpl_nat V (r_tail + 1 + 1) hrv_lt]
        exact hVmid_shift (r_tail + 1) hrv_lt
      have hpt_m1 : plCurve V_mid (((r_v : ℝ) + 1) - 1) = plCurve V ((r_v : ℝ) - 1) := by
        have hc : ((r_v : ℝ) + 1) - 1 = ((r_tail + 2 : ℕ) : ℝ) := by
          dsimp only [r_v]; push_cast; ring
        have hc2 : (r_v : ℝ) - 1 = ((r_tail + 1 : ℕ) : ℝ) := by
          dsimp only [r_v]; push_cast; ring
        rw [hc, hpl_nat V_mid (r_tail + 2) (by omega),
            hc2, hpl_nat V (r_tail + 1) (by omega)]
        exact hVmid_shift r_tail (by omega)
      have hpt_p1 : plCurve V_mid (((r_v : ℝ) + 1) + 1) = plCurve V ((r_v : ℝ) + 1) := by
        by_cases hlast : r_v + 1 < n
        · have hc : ((r_v : ℝ) + 1) + 1 = ((r_v + 2 : ℕ) : ℝ) := by push_cast; ring
          have hc2 : (r_v : ℝ) + 1 = ((r_v + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hc, hpl_nat V_mid (r_v + 2) (by omega),
              hc2, hpl_nat V (r_v + 1) hlast]
          exact hVmid_shift r_v hlast
        · have hrv_last : r_v + 1 = n := by omega
          have hc : ((r_v : ℝ) + 1) + 1 = (0 : ℝ) + ((1 : ℤ) : ℝ) * (V_mid.length : ℝ) := by
            rw [hlen_mid]
            have : (r_v : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hrv_last
            push_cast; linarith
          have hc2 : (r_v : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hrv_last
          rw [hc, hpl_int_per V_mid 1 0, hVmid0, hc2, hVn]
      rw [hr'_cast, hpt0, hpt_m1, hpt_p1, hrsub]

  
  have hBisect : ∀ k : ℤ, ∃ b : R3,
      0 < inner ℝ b (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)) ∧
      0 < inner ℝ b (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)) := by
    intro k
    let q : ℤ := k / (n : ℤ)
    let r_nat : ℕ := (k % (n : ℤ)).toNat
    have hmod_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hr_lt : r_nat < n := by dsimp only [r_nat]; omega
    have hk_eq : k = (r_nat : ℤ) + q * (n : ℤ) := by
      have hdiv := Int.ediv_mul_add_emod k (n : ℤ)
      dsimp only [r_nat, q]
      omega
    have hk_r : (k : ℝ) = (r_nat : ℝ) + (q : ℝ) * (n : ℝ) := by exact_mod_cast hk_eq
    let r_fin : Fin V.length := ⟨r_nat, hr_lt⟩
    let p_nat : ℕ := (r_nat + n - 1) % n
    let p_fin : Fin V.length := ⟨p_nat, Nat.mod_lt _ hn_pos⟩
    have hp_succ : (p_nat + 1) % n = r_nat := by
      dsimp only [p_nat]
      by_cases hr0 : r_nat = 0
      · rw [hr0, zero_add]
        have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : n - 1 + 1 = n := by omega
        rw [h1, h2, Nat.mod_self]
      · have h1 : r_nat + n - 1 = (r_nat - 1) + n := by omega
        have h2 : (r_nat - 1) % n = r_nat - 1 := Nat.mod_eq_of_lt (by omega)
        have h3 : r_nat - 1 + 1 = r_nat := by omega
        rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt hr_lt]
    have hp_ne_r : p_nat ≠ r_nat := by
      intro hpr
      rw [hpr] at hp_succ
      by_cases hlt : r_nat + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hp_succ; omega
      · have hrl : r_nat + 1 = n := by omega
        rw [hrl, Nat.mod_self] at hp_succ; omega
    have hvk : plCurve V (k : ℝ) = V[r_nat]'hr_lt := by
      rw [hk_r, hpl_int_per V q (r_nat : ℝ), hpl_nat V r_nat hr_lt]
    have hvkm1 : plCurve V ((k : ℝ) - 1) = V[p_nat]'p_fin.isLt := by
      have hkm1 : (k : ℝ) - 1 = ((r_nat : ℝ) - 1) + (q : ℝ) * (n : ℝ) := by rw [hk_r]; ring
      rw [hkm1, hpl_int_per V q ((r_nat : ℝ) - 1)]
      by_cases hr0 : r_nat = 0
      · have hp_eq : p_nat = n - 1 := by
          dsimp only [p_nat]; rw [hr0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hm1 : (0 : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) * (n : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
        rw [hr0, Nat.cast_zero, hm1, hpl_int_per V (-1) ((n - 1 : ℕ) : ℝ),
            hpl_nat V (n - 1) (by omega)]
        simp only [hp_eq]
      · have hp_eq : p_nat = r_nat - 1 := by
          dsimp only [p_nat]
          have h1 : r_nat + n - 1 = (r_nat - 1) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm1 : (r_nat : ℝ) - 1 = ((r_nat - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ r_nat), Nat.cast_one]
        rw [hm1, hpl_nat V (r_nat - 1) (by omega)]
        simp only [hp_eq]
    have hvkp1 : plCurve V ((k : ℝ) + 1) = V[(r_nat + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      have hkp1 : (k : ℝ) + 1 = ((r_nat : ℝ) + 1) + (q : ℝ) * (n : ℝ) := by rw [hk_r]; ring
      rw [hkp1, hpl_int_per V q ((r_nat : ℝ) + 1)]
      by_cases hlast : r_nat + 1 < n
      · have hmod : (r_nat + 1) % n = r_nat + 1 := Nat.mod_eq_of_lt hlast
        have hc : (r_nat : ℝ) + 1 = ((r_nat + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hc, hpl_nat V (r_nat + 1) hlast]
        simp only [hmod]
      · have hrl : r_nat + 1 = n := by omega
        have hmod : (r_nat + 1) % n = 0 := by rw [hrl, Nat.mod_self]
        have hc : (r_nat : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hrl
        rw [hc, hVn]
        simp only [hmod]
        rfl
    let vp : R3 := V[p_nat]'p_fin.isLt
    let vr : R3 := V[r_nat]'hr_lt
    let vnx : R3 := V[(r_nat + 1) % n]'(Nat.mod_lt _ hn_pos)
    let d_in : R3 := vr - vp
    let d_out : R3 := vnx - vr
    have hd_in_ne : d_in ≠ 0 := by
      intro hd0
      have hv_eq : vr = vp := sub_eq_zero.mp hd0
      have hs1_mem : (p_nat : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr p_fin.isLt⟩
      have hp_le : (p_nat : ℝ) + 1 ≤ (V.length : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt p_fin.isLt
      have hs2_mem : (p_nat : ℝ) + 1 / 2 ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨by positivity, by linarith⟩
      have hpl1 : plCurve V (p_nat : ℝ) = vp := hpl_nat V p_nat p_fin.isLt
      have hpl2 : plCurve V ((p_nat : ℝ) + 1 / 2) = vp := by
        rw [hpl_seg V hn_ne p_fin (1 / 2) (by norm_num) (by norm_num)]
        dsimp only [p_fin, n] at hp_succ ⊢
        simp only [hp_succ]
        change (1 - 1 / 2 : ℝ) • vp + (1 / 2 : ℝ) • vr = vp
        rw [hv_eq]; module
      have heq := hSimple.2 _ hs1_mem _ hs2_mem (hpl1.trans hpl2.symm)
      linarith
    have hd_out_ne : d_out ≠ 0 := by
      intro hd0
      have hv_eq : vnx = vr := sub_eq_zero.mp hd0
      have hs1_mem : (r_nat : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hr_lt⟩
      have hr_le : (r_nat : ℝ) + 1 ≤ (V.length : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hr_lt
      have hs2_mem : (r_nat : ℝ) + 1 / 2 ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨by positivity, by linarith⟩
      have hpl1 : plCurve V (r_nat : ℝ) = vr := hpl_nat V r_nat hr_lt
      have hpl2 : plCurve V ((r_nat : ℝ) + 1 / 2) = vr := by
        rw [hpl_seg V hn_ne r_fin (1 / 2) (by norm_num) (by norm_num)]
        change (1 - 1 / 2 : ℝ) • vr + (1 / 2 : ℝ) • vnx = vr
        rw [hv_eq]; module
      have heq := hSimple.2 _ hs1_mem _ hs2_mem (hpl1.trans hpl2.symm)
      linarith
    have hn_in_pos : 0 < ‖d_in‖ := norm_pos_iff.mpr hd_in_ne
    have hn_out_pos : 0 < ‖d_out‖ := norm_pos_iff.mpr hd_out_ne
    let u_in : R3 := ‖d_in‖⁻¹ • d_in
    let u_out : R3 := ‖d_out‖⁻¹ • d_out
    have hu_in_norm : ‖u_in‖ = 1 := by
      dsimp only [u_in]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hn_in_pos)]
    have hu_out_norm : ‖u_out‖ = 1 := by
      dsimp only [u_out]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hn_out_pos)]
    let b : R3 := u_in + u_out
    have hb_ne : b ≠ 0 := by
      intro hb0
      let c : ℝ := ‖d_out‖ / ‖d_in‖
      have hc_pos : 0 < c := div_pos hn_out_pos hn_in_pos
      have hd_opp : d_out = c • (vp - vr) := by
        have hu_eq : u_out = -u_in := eq_neg_of_add_eq_zero_right hb0
        have h1 : ‖d_out‖ • u_out = d_out := by
          dsimp only [u_out]; exact smul_inv_smul₀ (ne_of_gt hn_out_pos) d_out
        rw [← h1, hu_eq, smul_neg]
        dsimp only [u_in, c, d_in]
        rw [smul_smul, div_eq_mul_inv]
        module
      let δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * c))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hcδ_pos : 0 < c * δ := mul_pos hc_pos hδ_pos
      have hcδ_le_half : c * δ ≤ 1 / 2 := by
        have hle : δ ≤ 1 / (2 * c) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc_pos)
        have hsimp : c * (1 / (2 * c)) = 1 / 2 := by
          have hc_ne : c ≠ 0 := ne_of_gt hc_pos
          field_simp
        linarith
      let s₁ : ℝ := (p_nat : ℝ) + (1 - c * δ)
      let s₂ : ℝ := (r_nat : ℝ) + δ
      have hp_le : (p_nat : ℝ) + 1 ≤ (V.length : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt p_fin.isLt
      have hr_le : (r_nat : ℝ) + 1 ≤ (V.length : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hr_lt
      have hs1_mem : s₁ ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨by dsimp only [s₁]; linarith [Nat.cast_nonneg (α := ℝ) p_nat],
         by dsimp only [s₁]; linarith⟩
      have hs2_mem : s₂ ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨by dsimp only [s₂]; positivity, by dsimp only [s₂]; linarith⟩
      have hpl1 : plCurve V s₁ = vr + δ • d_out := by
        dsimp only [s₁]
        rw [hpl_seg V hn_ne p_fin (1 - c * δ) (by linarith) (by linarith)]
        dsimp only [p_fin, n] at hp_succ ⊢
        simp only [hp_succ]
        change (1 - (1 - c * δ)) • vp + (1 - c * δ) • vr = vr + δ • d_out
        rw [hd_opp]; module
      have hpl2 : plCurve V s₂ = vr + δ • d_out := by
        dsimp only [s₂]
        rw [hpl_seg V hn_ne r_fin δ (le_of_lt hδ_pos) (by linarith)]
        change (1 - δ) • vr + δ • vnx = vr + δ • (vnx - vr)
        module
      have hs_eq := hSimple.2 s₁ hs1_mem s₂ hs2_mem (hpl1.trans hpl2.symm)
      have hfl1 : Int.floor s₁ = (p_nat : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by dsimp only [s₁]; push_cast; linarith,
               by dsimp only [s₁]; push_cast; linarith⟩
      have hfl2 : Int.floor s₂ = (r_nat : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by dsimp only [s₂]; push_cast; linarith,
               by dsimp only [s₂]; push_cast; linarith⟩
      have hfl_eq : Int.floor s₁ = Int.floor s₂ := congrArg Int.floor hs_eq
      rw [hfl1, hfl2] at hfl_eq
      exact hp_ne_r (Int.ofNat.inj hfl_eq)
    have hnorm_b_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
    have hsq_eq : ‖b‖ ^ 2 = 2 * (1 + inner ℝ u_in u_out) := by
      dsimp only [b]
      rw [norm_add_sq_real, hu_in_norm, hu_out_norm]
      ring
    have h1p_pos : 0 < 1 + inner ℝ u_in u_out := by linarith
    have hbu_in : inner ℝ b u_in = 1 + inner ℝ u_in u_out := by
      dsimp only [b]
      rw [inner_add_left, real_inner_self_eq_norm_sq, hu_in_norm, real_inner_comm u_in u_out]
      ring
    have hbu_out : inner ℝ b u_out = 1 + inner ℝ u_in u_out := by
      dsimp only [b]
      rw [inner_add_left, real_inner_self_eq_norm_sq, hu_out_norm]
      ring
    refine ⟨b, ?_, ?_⟩
    · rw [hvk, hvkm1]
      change 0 < inner ℝ b d_in
      have hd_eq : d_in = ‖d_in‖ • u_in := (smul_inv_smul₀ (ne_of_gt hn_in_pos) d_in).symm
      rw [hd_eq, real_inner_smul_right, hbu_in]
      exact mul_pos hn_in_pos h1p_pos
    · rw [hvkp1, hvk]
      change 0 < inner ℝ b d_out
      have hd_eq : d_out = ‖d_out‖ • u_out := (smul_inv_smul₀ (ne_of_gt hn_out_pos) d_out).symm
      rw [hd_eq, real_inner_smul_right, hbu_out]
      exact mul_pos hn_out_pos h1p_pos
  have hBary3 : ∀ {S : Set R3}, Convex ℝ S →
      ∀ (v₀ δ_in δ_out : R3),
        v₀ - ε₀ • δ_in ∈ S → v₀ ∈ S → v₀ + ε₀ • δ_out ∈ S →
        ∀ (u g : ℝ), |u| ≤ g → g ≤ ε₀ →
        v₀ + (u / 2) • (δ_in + δ_out) + (g / 2) • (δ_out - δ_in) ∈ S := by
    intro S hConv v₀ δ_in δ_out hz0 hz1 hz2 u g hug hg
    rcases abs_le.mp hug with ⟨hu_lo, hu_hi⟩
    let w : Fin 3 → ℝ := ![(g - u) / (2 * ε₀), 1 - g / ε₀, (g + u) / (2 * ε₀)]
    let z : Fin 3 → R3 := ![v₀ - ε₀ • δ_in, v₀, v₀ + ε₀ • δ_out]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · dsimp [w]; exact div_nonneg (by linarith) (by positivity)
      · dsimp [w]; have : g / ε₀ ≤ 1 := (div_le_one hEpsPos).mpr hg; linarith
      · dsimp [w]; exact div_nonneg (by linarith) (by positivity)
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      rw [Fin.sum_univ_three]
      dsimp [w]
      field_simp
      ring
    have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ S := by
      intro i _
      fin_cases i
      · exact hz0
      · exact hz1
      · exact hz2
    have hmem := hConv.sum_mem hw_nonneg hw_sum hz_mem
    rw [Fin.sum_univ_three] at hmem
    dsimp [w, z] at hmem
    have h1 : (g - u) / (2 * ε₀) * ε₀ = (g - u) / 2 := by field_simp
    have h2 : (g + u) / (2 * ε₀) * ε₀ = (g + u) / 2 := by field_simp
    have heq : ((g - u) / (2 * ε₀)) • (v₀ - ε₀ • δ_in) + (1 - g / ε₀) • v₀ +
        ((g + u) / (2 * ε₀)) • (v₀ + ε₀ • δ_out) =
        v₀ + (u / 2) • (δ_in + δ_out) + (g / 2) • (δ_out - δ_in) := by
      calc ((g - u) / (2 * ε₀)) • (v₀ - ε₀ • δ_in) + (1 - g / ε₀) • v₀ +
            ((g + u) / (2 * ε₀)) • (v₀ + ε₀ • δ_out)
        _ = ((g - u) / (2 * ε₀) + (1 - g / ε₀) + (g + u) / (2 * ε₀)) • v₀ -
              ((g - u) / (2 * ε₀) * ε₀) • δ_in +
              ((g + u) / (2 * ε₀) * ε₀) • δ_out := by module
        _ = (1 : ℝ) • v₀ - ((g - u) / 2) • δ_in + ((g + u) / 2) • δ_out := by
              have hsum1 : (g - u) / (2 * ε₀) + (1 - g / ε₀) + (g + u) / (2 * ε₀) = 1 := by
                field_simp; ring
              rw [hsum1, h1, h2]
        _ = v₀ + (u / 2) • (δ_in + δ_out) + (g / 2) • (δ_out - δ_in) := by module
    rwa [heq] at hmem
  have hGen_plus : ∀ r : Fin V.length,
      plCurve V ((r.val : ℝ) + ε₀) =
        plCurve V (r.val : ℝ) + ε₀ • (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ)) := by
    intro r
    rw [hpl_seg V hn_ne r ε₀ (le_of_lt hEpsPos) (by linarith), hpl_nat V r.val r.isLt]
    have hnext : plCurve V ((r.val : ℝ) + 1) =
        V[(r.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) := by
      by_cases hlast : r.val + 1 < n
      · have hmod : (r.val + 1) % V.length = r.val + 1 := Nat.mod_eq_of_lt hlast
        have hc : (r.val : ℝ) + 1 = ((r.val + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hc, hpl_nat V (r.val + 1) hlast]
        simp only [hmod]
      · have hrl : r.val + 1 = n := by dsimp only [n] at *; omega
        have hmod : (r.val + 1) % V.length = 0 := by
          dsimp only [n] at hrl; rw [hrl, Nat.mod_self]
        have hc : (r.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hrl
        rw [hc, hVn]
        simp only [hmod]
        rfl
    rw [hnext]
    module
  have hGen_minus : ∀ r : Fin V.length,
      plCurve V ((r.val : ℝ) - ε₀) =
        plCurve V (r.val : ℝ) - ε₀ • (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1)) := by
    intro r
    let p_nat : ℕ := (r.val + n - 1) % n
    let p_fin : Fin V.length := ⟨p_nat, Nat.mod_lt _ hn_pos⟩
    have hp_succ : (p_nat + 1) % V.length = r.val := by
      dsimp only [p_nat, n]
      have hr_lt : r.val < V.length := r.isLt
      by_cases hr0 : r.val = 0
      · rw [hr0, zero_add]
        have h1 : (V.length - 1) % V.length = V.length - 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : V.length - 1 + 1 = V.length := by omega
        rw [h1, h2, Nat.mod_self]
      · have h1 : r.val + V.length - 1 = (r.val - 1) + V.length := by omega
        have h2 : (r.val - 1) % V.length = r.val - 1 := Nat.mod_eq_of_lt (by omega)
        have h3 : r.val - 1 + 1 = r.val := by omega
        rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt hr_lt]
    have hshift : plCurve V ((r.val : ℝ) - ε₀) = plCurve V ((p_nat : ℝ) + (1 - ε₀)) := by
      by_cases hr0 : r.val = 0
      · have hp_eq : p_nat = n - 1 := by
          dsimp only [p_nat]; rw [hr0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have heq : (0 : ℝ) - ε₀ + ((1 : ℤ) : ℝ) * (V.length : ℝ) =
            (p_nat : ℝ) + (1 - ε₀) := by
          rw [hp_eq, Nat.cast_sub (by omega : 1 ≤ n)]; dsimp only [n]; push_cast; ring
        rw [hr0, Nat.cast_zero, ← hpl_int_per V 1 ((0 : ℝ) - ε₀), heq]
      · have hp_eq : p_nat = r.val - 1 := by
          dsimp only [p_nat]
          have h1 : r.val + n - 1 = (r.val - 1) + n := by dsimp only [n] at *; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp only [n] at *; omega)]
        congr 1
        rw [hp_eq, Nat.cast_sub (by omega : 1 ≤ r.val)]
        push_cast; ring
    have hprev : plCurve V ((r.val : ℝ) - 1) = V[p_nat]'p_fin.isLt := by
      by_cases hr0 : r.val = 0
      · have hp_eq : p_nat = n - 1 := by
          dsimp only [p_nat]; rw [hr0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have heq : (0 : ℝ) - 1 + ((1 : ℤ) : ℝ) * (V.length : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; dsimp only [n]; push_cast; ring
        rw [hr0, Nat.cast_zero, ← hpl_int_per V 1 ((0 : ℝ) - 1), heq,
            hpl_nat V (n - 1) (by omega)]
        simp only [hp_eq]
      · have hp_eq : p_nat = r.val - 1 := by
          dsimp only [p_nat]
          have h1 : r.val + n - 1 = (r.val - 1) + n := by dsimp only [n] at *; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp only [n] at *; omega)]
        have heq : (r.val : ℝ) - 1 = ((r.val - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ r.val), Nat.cast_one]
        rw [heq, hpl_nat V (r.val - 1) (by dsimp only [n] at *; omega)]
        simp only [hp_eq]
    rw [hshift, hpl_seg V hn_ne p_fin (1 - ε₀) (by linarith) (by linarith),
        hpl_nat V r.val r.isLt, hprev]
    dsimp only [p_fin]
    simp only [hp_succ]
    module
  let fin0 : Fin V.length := ⟨0, hn_pos⟩
  let fin1 : Fin V.length := ⟨1, by dsimp only [n] at hn3; omega⟩
  have hRay0 : ∀ τ ∈ Set.Icc (0 : ℝ) ε₀, A + τ • (C - A) ∈ cornerTri V ε₀ fin0 := by
    intro τ ⟨hτ0, hτ1⟩
    let α : ℝ := τ / ε₀
    have hα0 : 0 ≤ α := div_nonneg hτ0 (le_of_lt hEpsPos)
    have hα1 : α ≤ 1 := (div_le_one hEpsPos).mpr hτ1
    have hα_mul : α * ε₀ = τ := div_mul_cancel₀ τ hEpsNe
    have hg1 : V[fin0.val]'fin0.isLt ∈ cornerTri V ε₀ fin0 :=
      subset_convexHull ℝ _ (by simp [fin0])
    have hg2 : plCurve V ((fin0.val : ℝ) + ε₀) ∈ cornerTri V ε₀ fin0 :=
      subset_convexHull ℝ _ (by simp [fin0])
    have hp := (convex_convexHull ℝ _) hg1 hg2 (by linarith : 0 ≤ 1 - α) hα0 (by ring)
    have heq : (1 - α) • (V[fin0.val]'fin0.isLt) + α • plCurve V ((fin0.val : ℝ) + ε₀) =
        A + τ • (C - A) := by
      rw [hGen_plus fin0]
      have hv0 : V[fin0.val]'fin0.isLt = A := rfl
      have h0p1 : (fin0.val : ℝ) + 1 = 1 := by simp [fin0]
      simp only [fin0, Nat.cast_zero, hV0] at *
      rw [hv0, show ((0 : ℝ) + 1) = 1 by norm_num, hV1, smul_add, smul_smul, hα_mul]
      module
    rwa [heq] at hp
  have hRay1 : ∀ τ ∈ Set.Icc (1 - ε₀) 1, A + τ • (C - A) ∈ cornerTri V ε₀ fin1 := by
    intro τ ⟨hτ0, hτ1⟩
    let α : ℝ := (1 - τ) / ε₀
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hEpsPos)
    have hα1 : α ≤ 1 := (div_le_one hEpsPos).mpr (by linarith)
    have hα_mul : α * ε₀ = 1 - τ := div_mul_cancel₀ (1 - τ) hEpsNe
    have hg1 : V[fin1.val]'fin1.isLt ∈ cornerTri V ε₀ fin1 :=
      subset_convexHull ℝ _ (by simp [fin1])
    have hg0 : plCurve V ((fin1.val : ℝ) - ε₀) ∈ cornerTri V ε₀ fin1 :=
      subset_convexHull ℝ _ (by simp [fin1])
    have hp := (convex_convexHull ℝ _) hg1 hg0 (by linarith : 0 ≤ 1 - α) hα0 (by ring)
    have heq : (1 - α) • (V[fin1.val]'fin1.isLt) + α • plCurve V ((fin1.val : ℝ) - ε₀) =
        A + τ • (C - A) := by
      rw [hGen_minus fin1]
      have hv1 : V[fin1.val]'fin1.isLt = C := rfl
      simp only [fin1, Nat.cast_one, sub_self, hV0, hV1] at *
      rw [hv1, smul_sub, smul_smul, hα_mul]
      module
    rwa [heq] at hp
  have hTri0_sub : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      ∀ s ∈ Set.Icc (-ε₀) (ε₀ * (1 + β)), subdivCurveS β s ∈ cornerTri V ε₀ fin0 := by
    intro β hβ0 hβ1 s ⟨hs_lo, hs_hi⟩
    let L : ℝ := 1 + β
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    have hwA := hWinA β hβ0 hβ1 0 s
      (by simp; linarith) (by simp; nlinarith)
    simp only [Int.cast_zero, zero_mul, sub_zero] at hwA
    rw [hwA]
    by_cases hs_le : s ≤ ε₀
    · have habs : |s| ≤ ε₀ := abs_le.mpr ⟨hs_lo, hs_le⟩
      have hα_mem : L⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨inv_nonneg.mpr (le_of_lt hL_pos), inv_le_one_of_one_le₀ (by dsimp only [L]; linarith)⟩
      have hz0 : A - ε₀ • d_in_A ∈ cornerTri V ε₀ fin0 := by
        have hgm := hGen_minus fin0
        simp only [fin0, Nat.cast_zero, zero_sub, hV0] at hgm
        rw [← hgm]
        exact subset_convexHull ℝ _ (by simp [fin0])
      have hz1 : A ∈ cornerTri V ε₀ fin0 := by
        change V[fin0.val]'fin0.isLt ∈ cornerTri V ε₀ fin0
        exact subset_convexHull ℝ _ (by simp [fin0])
      have hz2 : A + ε₀ • (L⁻¹ • (C - A)) ∈ cornerTri V ε₀ fin0 := by
        rw [smul_smul]
        exact hRay0 (ε₀ * L⁻¹)
          ⟨mul_nonneg (le_of_lt hEpsPos) hα_mem.1,
           by have := mul_le_mul_of_nonneg_left hα_mem.2 (le_of_lt hEpsPos); linarith⟩
      exact hBary3 (convex_convexHull ℝ _) A d_in_A (L⁻¹ • (C - A)) hz0 hz1 hz2
        s (smoothAbs ε₀ s) (hSA_ge_abs s) (hSA_le_eps s habs)
    · rw [hCA_pos _ _ _ _ (by linarith), smul_smul, ← div_eq_mul_inv]
      exact hRay0 (s / L)
        ⟨div_nonneg (by linarith) (le_of_lt hL_pos), (div_le_iff₀ hL_pos).mpr hs_hi⟩
  have hTri1_sub : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      ∀ s ∈ Set.Icc ((1 + β) * (1 - ε₀)) (1 + β + ε₀),
        subdivCurveS β s ∈ cornerTri V ε₀ fin1 := by
    intro β hβ0 hβ1 s ⟨hs_lo, hs_hi⟩
    let L : ℝ := 1 + β
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hwC := hWinC β hβ0 hβ1 0 s
      (by simp; nlinarith) (by simp; linarith)
    simp only [Int.cast_zero, zero_mul, sub_zero] at hwC
    rw [hwC]
    by_cases hs_lt : s < L - ε₀
    · rw [hCA_neg _ _ _ _ (by dsimp only [L] at hs_lt ⊢; linarith),
          hCA_seg_AC L s hL_ne, smul_smul, ← div_eq_mul_inv]
      exact hRay1 (s / L)
        ⟨(le_div_iff₀ hL_pos).mpr (by dsimp only [L]; linarith),
         (div_le_one hL_pos).mpr (by dsimp only [L] at hs_lt ⊢; linarith)⟩
    · have habs : |s - L| ≤ ε₀ := abs_le.mpr ⟨by linarith, by dsimp only [L]; linarith⟩
      have hα_mem : L⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨inv_nonneg.mpr (le_of_lt hL_pos), inv_le_one_of_one_le₀ (by dsimp only [L]; linarith)⟩
      have hz0 : C - ε₀ • (L⁻¹ • (C - A)) ∈ cornerTri V ε₀ fin1 := by
        have heq : C - ε₀ • (L⁻¹ • (C - A)) = A + (1 - ε₀ * L⁻¹) • (C - A) := by
          rw [smul_smul]; module
        rw [heq]
        have hmul_le : ε₀ * L⁻¹ ≤ ε₀ := by
          have := mul_le_mul_of_nonneg_left hα_mem.2 (le_of_lt hEpsPos)
          linarith
        have hmul_nn : 0 ≤ ε₀ * L⁻¹ := mul_nonneg (le_of_lt hEpsPos) hα_mem.1
        exact hRay1 (1 - ε₀ * L⁻¹) ⟨by linarith, by linarith⟩
      have hz1 : C ∈ cornerTri V ε₀ fin1 := by
        change V[fin1.val]'fin1.isLt ∈ cornerTri V ε₀ fin1
        exact subset_convexHull ℝ _ (by simp [fin1])
      have hz2 : C + ε₀ • d_out_C ∈ cornerTri V ε₀ fin1 := by
        have hgp := hGen_plus fin1
        have h1p1 : (1 : ℝ) + 1 = 2 := by norm_num
        simp only [fin1, Nat.cast_one, h1p1, hV1] at hgp
        rw [← hgp]
        exact subset_convexHull ℝ _ (by simp [fin1])
      exact hBary3 (convex_convexHull ℝ _) C (L⁻¹ • (C - A)) d_out_C hz0 hz1 hz2
        (s - L) (smoothAbs ε₀ (s - L)) (hSA_ge_abs _) (hSA_le_eps _ habs)
  have hTriR_sub : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ r : Fin V.length, 2 ≤ r.val →
      ∀ s ∈ Set.Icc (β + (r.val : ℝ) - ε₀) (β + (r.val : ℝ) + ε₀),
        subdivCurveS β s ∈ cornerTri V ε₀ r := by
    intro β hβ0 hβ1 r hr2 s ⟨hs_lo, hs_hi⟩
    have hwR := hWinR β hβ0 hβ1 0 s r.val hr2 r.isLt
      (by simp; linarith) (by simp; linarith)
    simp only [Int.cast_zero, zero_mul, sub_zero] at hwR
    rw [hwR]
    let u := s - β - (r.val : ℝ)
    have habs : |u| ≤ ε₀ := abs_le.mpr ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
    have hz0 : plCurve V (r.val : ℝ) -
        ε₀ • (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1)) ∈ cornerTri V ε₀ r := by
      rw [← hGen_minus r]
      exact subset_convexHull ℝ _ (by simp)
    have hz1 : plCurve V (r.val : ℝ) ∈ cornerTri V ε₀ r := by
      rw [hpl_nat V r.val r.isLt]
      exact subset_convexHull ℝ _ (by simp)
    have hz2 : plCurve V (r.val : ℝ) +
        ε₀ • (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ)) ∈ cornerTri V ε₀ r := by
      rw [← hGen_plus r]
      exact subset_convexHull ℝ _ (by simp)
    exact hBary3 (convex_convexHull ℝ _) (plCurve V (r.val : ℝ))
      (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1))
      (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ))
      hz0 hz1 hz2 u (smoothAbs ε₀ u) (hSA_ge_abs u) (hSA_le_eps u habs)
  have hTrunc_mem : ∀ (j : Fin V.length) (τ : ℝ),
      (j.val : ℝ) + ε₀ ≤ τ → τ ≤ (j.val : ℝ) + 1 - ε₀ →
      plCurve V τ ∈ truncSeg V ε₀ j := by
    intro j τ hτ_lo hτ_hi
    have hden_pos : (0 : ℝ) < 1 - 2 * ε₀ := by linarith
    let lam : ℝ := (τ - ((j.val : ℝ) + ε₀)) / (1 - 2 * ε₀)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have hlam_mul : lam * (1 - 2 * ε₀) = τ - ((j.val : ℝ) + ε₀) :=
      div_mul_cancel₀ _ (ne_of_gt hden_pos)
    unfold truncSeg
    rw [segment_eq_image]
    refine ⟨lam, ⟨hlam0, hlam1⟩, ?_⟩
    dsimp only
    let α := τ - (j.val : ℝ)
    have hτ_eq : τ = (j.val : ℝ) + α := by dsimp only [α]; ring
    have hp1 := hpl_seg V hn_ne j ε₀ (le_of_lt hEpsPos) (by linarith)
    have hp2_arg : (j.val : ℝ) + 1 - ε₀ = (j.val : ℝ) + (1 - ε₀) := by ring
    have hp2 := hpl_seg V hn_ne j (1 - ε₀) (by linarith) (by linarith)
    have hpτ := hpl_seg V hn_ne j α (by dsimp only [α]; linarith) (by dsimp only [α]; linarith)
    rw [hp2_arg, hp1, hp2, hτ_eq, hpτ]
    have hc1 : (1 - lam) * (1 - ε₀) + lam * ε₀ = 1 - α := by
      dsimp only [α]; linear_combination -hlam_mul
    have hc2 : (1 - lam) * ε₀ + lam * (1 - ε₀) = α := by
      dsimp only [α]; linear_combination hlam_mul
    let vj := V[j.val]'j.isLt
    let vj1 := V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)
    change (1 - lam) • ((1 - ε₀) • vj + ε₀ • vj1) +
        lam • ((1 - (1 - ε₀)) • vj + (1 - ε₀) • vj1) = (1 - α) • vj + α • vj1
    calc (1 - lam) • ((1 - ε₀) • vj + ε₀ • vj1) +
          lam • ((1 - (1 - ε₀)) • vj + (1 - ε₀) • vj1)
      _ = ((1 - lam) * (1 - ε₀) + lam * ε₀) • vj +
            ((1 - lam) * ε₀ + lam * (1 - ε₀)) • vj1 := by module
      _ = (1 - α) • vj + α • vj1 := by rw [hc1, hc2]

  
  have hSub_inj : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      Set.InjOn (subdivCurveS β) (Set.Ico 0 ((n : ℝ) + β)) := by
    intro β hβ0 hβ1
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    let γ : ℝ → R3 := subdivCurveS β
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    have hN_pos : 0 < N := by dsimp only [N]; linarith
    rcases hValid with ⟨_, _, _, hDisjTri, hDisjSeg⟩
    let I_win : Fin V.length → Set ℝ := fun r =>
      if r.val = 0 then Set.Icc (-1 + ε₀) (L - ε₀)
      else if r.val = 1 then Set.Icc ε₀ (L + 1 - ε₀)
      else Set.Icc (β + (r.val : ℝ) - 1 + ε₀) (β + (r.val : ℝ) + 1 - ε₀)
    have hInj_win : ∀ r : Fin V.length, Set.InjOn γ (I_win r) := by
      intro r
      by_cases hr0 : r.val = 0
      · obtain ⟨b₀, hb0_in, hb0_out⟩ := hBisect 0
        simp only [Int.cast_zero, zero_sub, zero_add, hV0, hV1] at hb0_in hb0_out
        have hb0_w : 0 < inner ℝ b₀ (L⁻¹ • (C - A)) := by
          rw [real_inner_smul_right]
          exact mul_pos (inv_pos.mpr hL_pos) hb0_out
        have hinj_ca := (hCA_reg A d_in_A (L⁻¹ • (C - A)) b₀ hb0_in hb0_w).2
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only [I_win] at hs₁ hs₂
        rw [if_pos hr0] at hs₁ hs₂
        have hw1 := hWinA β hβ0 hβ1 0 s₁ (by simpa using hs₁.1) (by simpa using hs₁.2)
        have hw2 := hWinA β hβ0 hβ1 0 s₂ (by simpa using hs₂.1) (by simpa using hs₂.2)
        simp only [Int.cast_zero, zero_mul, sub_zero] at hw1 hw2
        dsimp only [γ] at heq
        rw [hw1, hw2] at heq
        exact hinj_ca heq
      · by_cases hr1 : r.val = 1
        · obtain ⟨b₁, hb1_in, hb1_out⟩ := hBisect 1
          simp only [Int.cast_one, sub_self, show (1 : ℝ) + 1 = 2 by norm_num, hV0, hV1]
            at hb1_in hb1_out
          have hb1_w : 0 < inner ℝ b₁ (L⁻¹ • (C - A)) := by
            rw [real_inner_smul_right]
            exact mul_pos (inv_pos.mpr hL_pos) hb1_in
          have hinj_ca := (hCA_reg C (L⁻¹ • (C - A)) d_out_C b₁ hb1_w hb1_out).2
          intro s₁ hs₁ s₂ hs₂ heq
          dsimp only [I_win] at hs₁ hs₂
          rw [if_neg hr0, if_pos hr1] at hs₁ hs₂
          have hw1 := hWinC β hβ0 hβ1 0 s₁ (by simpa using hs₁.1) (by simpa using hs₁.2)
          have hw2 := hWinC β hβ0 hβ1 0 s₂ (by simpa using hs₂.1) (by simpa using hs₂.2)
          simp only [Int.cast_zero, zero_mul, sub_zero] at hw1 hw2
          dsimp only [γ] at heq
          rw [hw1, hw2] at heq
          linarith [hinj_ca heq]
        · have hr2 : 2 ≤ r.val := by omega
          obtain ⟨br, hbr_in, hbr_out⟩ := hBisect (r.val : ℤ)
          rw [Int.cast_natCast] at hbr_in hbr_out
          have hinj_ca := (hCA_reg (plCurve V (r.val : ℝ))
            (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1))
            (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ)) br hbr_in hbr_out).2
          intro s₁ hs₁ s₂ hs₂ heq
          dsimp only [I_win] at hs₁ hs₂
          rw [if_neg hr0, if_neg hr1] at hs₁ hs₂
          have hw1 := hWinR β hβ0 hβ1 0 s₁ r.val hr2 r.isLt
            (by simp; linarith [hs₁.1]) (by simp; linarith [hs₁.2])
          have hw2 := hWinR β hβ0 hβ1 0 s₂ r.val hr2 r.isLt
            (by simp; linarith [hs₂.1]) (by simp; linarith [hs₂.2])
          simp only [Int.cast_zero, zero_mul, sub_zero] at hw1 hw2
          dsimp only [γ] at heq
          rw [hw1, hw2] at heq
          linarith [hinj_ca heq]
    have hShift_uniq : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Ico 0 N → s₂ ∈ Set.Ico 0 N →
        ∀ {m₁ m₂ : ℤ}, s₁ + (m₁ : ℝ) * N = s₂ + (m₂ : ℝ) * N → s₁ = s₂ := by
      intro s₁ s₂ ⟨hs₁0, hs₁N⟩ ⟨hs₂0, hs₂N⟩ m₁ m₂ heq
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hge1 : (1 : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) := by
            have : m₁ + 1 ≤ m₂ := by omega
            have hc : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast this
            linarith
          have hmul := mul_le_mul_of_nonneg_right hge1 (le_of_lt hN_pos)
          linarith
        · have hge1 : (1 : ℝ) ≤ (m₁ : ℝ) - (m₂ : ℝ) := by
            have : m₂ + 1 ≤ m₁ := by omega
            have hc : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast this
            linarith
          have hmul := mul_le_mul_of_nonneg_right hge1 (le_of_lt hN_pos)
          linarith
      rw [hm_eq] at heq
      linarith
    let TypeC : ℝ → Prop := fun s =>
      ∃ r : Fin V.length, ∃ m : ℤ, s + (m : ℝ) * N ∈ I_win r ∧ γ s ∈ cornerTri V ε₀ r
    let TypeE : ℝ → Prop := fun s =>
      ∃ j : Fin V.length, ∃ τ ∈ Set.Ico (0 : ℝ) (n : ℝ),
        ((j.val = 0 ∧ ε₀ * L < s ∧ s < L * (1 - ε₀) ∧ τ = s / L) ∨
         (1 ≤ j.val ∧ β + (j.val : ℝ) + ε₀ ≤ s ∧ s ≤ β + (j.val : ℝ) + 1 - ε₀ ∧ τ = s - β)) ∧
        γ s = plCurve V τ ∧ γ s ∈ truncSeg V ε₀ j
    have hClassify : ∀ s ∈ Set.Ico 0 N, TypeC s ∨ TypeE s := by
      intro s ⟨hs0, hsN⟩
      by_cases hc1 : s ≤ ε₀ * L
      · refine Or.inl ⟨fin0, 0, ?_, ?_⟩
        · dsimp only [I_win, fin0]; rw [if_pos rfl]
          exact ⟨by simp; linarith, by simp; dsimp only [L] at *; nlinarith⟩
        · exact hTri0_sub β hβ0 hβ1 s ⟨by linarith, hc1⟩
      · by_cases hc2 : s < L * (1 - ε₀)
        · have hedg0 : γ s = plCurve V (s / L) := hEdge0 β hβ0 hβ1 s (by linarith) (le_of_lt hc2)
          refine Or.inr ⟨fin0, s / L, ?_, Or.inl ⟨rfl, by linarith, hc2, rfl⟩, hedg0, ?_⟩
          · exact ⟨div_nonneg hs0 (le_of_lt hL_pos),
                   lt_trans ((div_lt_one hL_pos).mpr (by nlinarith)) (by linarith)⟩
          · exact hedg0.symm ▸ hTrunc_mem fin0 (s / L)
              (by simp [fin0]; exact (le_div_iff₀ hL_pos).mpr (by linarith))
              (by simp [fin0]; exact (div_le_iff₀ hL_pos).mpr (by linarith))
        · by_cases hc3 : s ≤ L + ε₀
          · refine Or.inl ⟨fin1, 0, ?_, ?_⟩
            · dsimp only [I_win, fin1]
              rw [if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]
              exact ⟨by simp; dsimp only [L] at *; nlinarith, by simp; linarith⟩
            · exact hTri1_sub β hβ0 hβ1 s ⟨by linarith, hc3⟩
          · by_cases hc4 : s < N - ε₀
            · let s_tilde : ℝ := s - β
              have hst_lo : 1 + ε₀ < s_tilde := by dsimp only [s_tilde, L] at *; linarith
              have hst_hi : s_tilde < (n : ℝ) - ε₀ := by dsimp only [s_tilde, N] at *; linarith
              let k_fl : ℤ := Int.floor (s_tilde + 1 / 2)
              by_cases hnear : |s_tilde - (k_fl : ℝ)| ≤ ε₀
              · rcases abs_le.mp hnear with ⟨hn_lo, hn_hi⟩
                have hk_gt1 : (1 : ℝ) < (k_fl : ℝ) := by linarith
                have hk_ge2 : 2 ≤ k_fl := by
                  have : (1 : ℤ) < k_fl := by exact_mod_cast hk_gt1
                  omega
                have hk_lt_n : k_fl < (n : ℤ) := by
                  have : (k_fl : ℝ) < (n : ℝ) := by linarith
                  exact_mod_cast this
                let r_k : Fin V.length := ⟨k_fl.toNat, by dsimp only [n] at *; omega⟩
                have hrk_ge2 : 2 ≤ r_k.val := by dsimp only [r_k]; omega
                have hrk_cast : (r_k.val : ℝ) = (k_fl : ℝ) := by
                  dsimp only [r_k]
                  exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k_fl)
                refine Or.inl ⟨r_k, 0, ?_, ?_⟩
                · dsimp only [I_win]
                  rw [if_neg (by omega), if_neg (by omega), hrk_cast]
                  exact ⟨by simp; dsimp only [s_tilde] at *; linarith,
                         by simp; dsimp only [s_tilde] at *; linarith⟩
                · exact hTriR_sub β hβ0 hβ1 r_k hrk_ge2 s
                    ⟨by rw [hrk_cast]; dsimp only [s_tilde] at *; linarith,
                     by rw [hrk_cast]; dsimp only [s_tilde] at *; linarith⟩
              · let j_int : ℤ := Int.floor s_tilde
                have hj_ge1 : 1 ≤ j_int := Int.le_floor.mpr (by push_cast; linarith)
                have hj_lt_n : j_int < (n : ℤ) :=
                  Int.floor_lt.mpr (by exact_mod_cast (by linarith : s_tilde < (n : ℝ)))
                let j_fin : Fin V.length := ⟨j_int.toNat, by dsimp only [n] at *; omega⟩
                have hj_val1 : 1 ≤ j_fin.val := by dsimp only [j_fin]; omega
                have hj_cast : (j_fin.val : ℝ) = (j_int : ℝ) := by
                  dsimp only [j_fin]
                  exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j_int)
                have hj_le_st : (j_fin.val : ℝ) ≤ s_tilde := by
                  rw [hj_cast]; exact Int.floor_le s_tilde
                have hst_lt_j1 : s_tilde < (j_fin.val : ℝ) + 1 := by
                  rw [hj_cast]; exact Int.lt_floor_add_one s_tilde
                have hst_ge_eps : (j_fin.val : ℝ) + ε₀ ≤ s_tilde := by
                  by_contra hlt
                  have hk_eq_j : k_fl = j_int := by
                    dsimp only [k_fl]
                    rw [Int.floor_eq_iff, ← hj_cast]
                    exact ⟨by linarith, by linarith⟩
                  apply hnear
                  rw [hk_eq_j, ← hj_cast, abs_le]
                  exact ⟨by linarith, by linarith⟩
                have hst_le_eps : s_tilde ≤ (j_fin.val : ℝ) + 1 - ε₀ := by
                  by_contra hgt
                  have hk_eq_j1 : k_fl = j_int + 1 := by
                    dsimp only [k_fl]
                    rw [Int.floor_eq_iff]
                    push_cast
                    rw [← hj_cast]
                    exact ⟨by linarith, by linarith⟩
                  apply hnear
                  rw [hk_eq_j1]
                  push_cast
                  rw [← hj_cast, abs_le]
                  exact ⟨by linarith, by linarith⟩
                have hedg : γ s = plCurve V s_tilde :=
                  hEdgeJ β hβ0 hβ1 j_fin hj_val1 s
                    (by dsimp only [s_tilde] at *; linarith)
                    (by dsimp only [s_tilde] at *; linarith)
                refine Or.inr ⟨j_fin, s_tilde, ⟨by linarith, by linarith⟩,
                  Or.inr ⟨hj_val1, by dsimp only [s_tilde] at *; linarith,
                          by dsimp only [s_tilde] at *; linarith, rfl⟩,
                  hedg, hedg.symm ▸ hTrunc_mem j_fin s_tilde hst_ge_eps hst_le_eps⟩
            · refine Or.inl ⟨fin0, -1, ?_, ?_⟩
              · dsimp only [I_win, fin0]; rw [if_pos rfl]
                exact ⟨by push_cast; linarith, by push_cast; dsimp only [L]; linarith⟩
              · have hper := hSub_shift β hβ0 hβ1 (-1) s
                have harg : s + ((-1 : ℤ) : ℝ) * N = s - N := by push_cast; ring
                dsimp only [γ]
                rw [← hper]
                change subdivCurveS β (s + ((-1 : ℤ) : ℝ) * N) ∈ cornerTri V ε₀ fin0
                rw [harg]
                exact hTri0_sub β hβ0 hβ1 (s - N)
                  ⟨by linarith, by linarith [mul_nonneg (le_of_lt hEpsPos) (le_of_lt hL_pos)]⟩
    have hEdge_in_win : ∀ {s τ : ℝ} {j r : Fin V.length},
        ((j.val = 0 ∧ ε₀ * L < s ∧ s < L * (1 - ε₀) ∧ τ = s / L) ∨
         (1 ≤ j.val ∧ β + (j.val : ℝ) + ε₀ ≤ s ∧ s ≤ β + (j.val : ℝ) + 1 - ε₀ ∧ τ = s - β)) →
        (j.val = r.val ∨ (j.val + 1) % V.length = r.val) →
        ∃ m : ℤ, s + (m : ℝ) * N ∈ I_win r := by
      intro s τ j r hE hInc
      by_cases hr0 : r.val = 0
      · rcases hInc with hj_eq | hj_mod
        · rw [hr0] at hj_eq
          rcases hE with ⟨_, hs1, hs2, _⟩ | ⟨hj1, _⟩
          · refine ⟨0, ?_⟩
            dsimp only [I_win]; rw [if_pos hr0]
            exact ⟨by simp; nlinarith, by simp; dsimp only [L] at *; nlinarith⟩
          · omega
        · rw [hr0] at hj_mod
          have hj_lt : j.val < n := j.isLt
          have hj_last : j.val = n - 1 := by
            by_cases hlt : j.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hj_mod; omega
            · omega
          rcases hE with ⟨hj0, _⟩ | ⟨_, hs1, hs2, _⟩
          · omega
          · refine ⟨-1, ?_⟩
            dsimp only [I_win]; rw [if_pos hr0]
            have hjc : (j.val : ℝ) = (n : ℝ) - 1 := by
              rw [hj_last, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hjc] at hs1 hs2
            exact ⟨by push_cast; dsimp only [N]; linarith,
                   by push_cast; dsimp only [N, L]; linarith⟩
      · by_cases hr1 : r.val = 1
        · rcases hInc with hj_eq | hj_mod
          · rw [hr1] at hj_eq
            rcases hE with ⟨hj0, _⟩ | ⟨_, hs1, hs2, _⟩
            · omega
            · refine ⟨0, ?_⟩
              dsimp only [I_win]; rw [if_neg hr0, if_pos hr1]
              rw [hj_eq, Nat.cast_one] at hs1 hs2
              exact ⟨by simp; linarith, by simp; dsimp only [L] at *; linarith⟩
          · rw [hr1] at hj_mod
            have hj0_eq : j.val = 0 := by
              have hj_lt : j.val < n := j.isLt
              by_cases hlt : j.val + 1 < n
              · rw [Nat.mod_eq_of_lt hlt] at hj_mod; omega
              · have : j.val + 1 = n := by omega
                dsimp only [n] at this; rw [this, Nat.mod_self] at hj_mod; omega
            rcases hE with ⟨_, hs1, hs2, _⟩ | ⟨hj1, _⟩
            · refine ⟨0, ?_⟩
              dsimp only [I_win]; rw [if_neg hr0, if_pos hr1]
              exact ⟨by simp; dsimp only [L] at *; nlinarith,
                     by simp; dsimp only [L] at *; nlinarith⟩
            · omega
        · rcases hInc with hj_eq | hj_mod
          · rcases hE with ⟨hj0, _⟩ | ⟨_, hs1, hs2, _⟩
            · omega
            · refine ⟨0, ?_⟩
              dsimp only [I_win]; rw [if_neg hr0, if_neg hr1, ← hj_eq]
              exact ⟨by simp; linarith, by simp; linarith⟩
          · have hj_pred : j.val + 1 = r.val := by
              have hj_lt : j.val < n := j.isLt
              by_cases hlt : j.val + 1 < n
              · rwa [Nat.mod_eq_of_lt hlt] at hj_mod
              · have : j.val + 1 = n := by omega
                dsimp only [n] at this; rw [this, Nat.mod_self] at hj_mod; omega
            rcases hE with ⟨hj0, _⟩ | ⟨_, hs1, hs2, _⟩
            · omega
            · refine ⟨0, ?_⟩
              dsimp only [I_win]; rw [if_neg hr0, if_neg hr1]
              have hrc : (r.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hj_pred.symm
              rw [hrc]
              exact ⟨by simp; linarith, by simp; linarith⟩
    intro s₁ hs₁ s₂ hs₂ heq
    change γ s₁ = γ s₂ at heq
    rcases hClassify s₁ hs₁ with ⟨r₁, m₁, hm₁_win, hm₁_tri⟩ | ⟨j₁, τ₁, hτ₁_mem, hE₁, hγ₁, htr₁⟩
    · rcases hClassify s₂ hs₂ with ⟨r₂, m₂, hm₂_win, hm₂_tri⟩ | ⟨j₂, τ₂, _, hE₂, _, htr₂⟩
      · have hr_eq : r₁ = r₂ := by
          by_contra hr_ne
          rw [heq] at hm₁_tri
          exact Set.disjoint_left.mp (hDisjTri r₁ r₂ hr_ne) hm₁_tri hm₂_tri
        rw [← hr_eq] at hm₂_win
        have hper1 := hSub_shift β hβ0 hβ1 m₁ s₁
        have hper2 := hSub_shift β hβ0 hβ1 m₂ s₂
        have hγ_sh : γ (s₁ + (m₁ : ℝ) * N) = γ (s₂ + (m₂ : ℝ) * N) := by
          dsimp only [γ, N] at hper1 hper2 heq ⊢
          rw [hper1, hper2, heq]
        exact hShift_uniq hs₁ hs₂ (hInj_win r₁ hm₁_win hm₂_win hγ_sh)
      · have hInc : j₂.val = r₁.val ∨ (j₂.val + 1) % V.length = r₁.val := by
          by_contra hnot
          push_neg at hnot
          rw [heq] at hm₁_tri
          exact Set.disjoint_left.mp (hDisjSeg r₁ j₂ hnot.1 hnot.2) hm₁_tri htr₂
        obtain ⟨m₂, hm₂_win⟩ := hEdge_in_win hE₂ hInc
        have hper1 := hSub_shift β hβ0 hβ1 m₁ s₁
        have hper2 := hSub_shift β hβ0 hβ1 m₂ s₂
        have hγ_sh : γ (s₁ + (m₁ : ℝ) * N) = γ (s₂ + (m₂ : ℝ) * N) := by
          dsimp only [γ, N] at hper1 hper2 heq ⊢
          rw [hper1, hper2, heq]
        exact hShift_uniq hs₁ hs₂ (hInj_win r₁ hm₁_win hm₂_win hγ_sh)
    · rcases hClassify s₂ hs₂ with ⟨r₂, m₂, hm₂_win, hm₂_tri⟩ | ⟨j₂, τ₂, hτ₂_mem, hE₂, hγ₂, _⟩
      · have hInc : j₁.val = r₂.val ∨ (j₁.val + 1) % V.length = r₂.val := by
          by_contra hnot
          push_neg at hnot
          rw [← heq] at hm₂_tri
          exact Set.disjoint_left.mp (hDisjSeg r₂ j₁ hnot.1 hnot.2) hm₂_tri htr₁
        obtain ⟨m₁, hm₁_win⟩ := hEdge_in_win hE₁ hInc
        have hper1 := hSub_shift β hβ0 hβ1 m₁ s₁
        have hper2 := hSub_shift β hβ0 hβ1 m₂ s₂
        have hγ_sh : γ (s₁ + (m₁ : ℝ) * N) = γ (s₂ + (m₂ : ℝ) * N) := by
          dsimp only [γ, N] at hper1 hper2 heq ⊢
          rw [hper1, hper2, heq]
        exact hShift_uniq hs₁ hs₂ (hInj_win r₂ hm₁_win hm₂_win hγ_sh)
      · have hτ_eq : τ₁ = τ₂ := by
          apply hSimple.2 τ₁ hτ₁_mem τ₂ hτ₂_mem
          rw [← hγ₁, ← hγ₂, heq]
        rcases hE₁ with ⟨_, _, hs₁_hi, hτ₁_def⟩ | ⟨hj₁1, hs₁_lo, _, hτ₁_def⟩
        · have hτ₁_lt1 : τ₁ < 1 := by
            rw [hτ₁_def]; exact (div_lt_one hL_pos).mpr (by nlinarith)
          rcases hE₂ with ⟨_, _, _, hτ₂_def⟩ | ⟨hj₂1, hs₂_lo, _, hτ₂_def⟩
          · rw [hτ₁_def, hτ₂_def] at hτ_eq
            exact (div_left_inj' (ne_of_gt hL_pos)).mp hτ_eq
          · have hτ₂_gt1 : 1 < τ₂ := by
              have : (1 : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hj₂1
              rw [hτ₂_def]; linarith
            linarith
        · have hτ₁_gt1 : 1 < τ₁ := by
            have : (1 : ℝ) ≤ (j₁.val : ℝ) := by exact_mod_cast hj₁1
            rw [hτ₁_def]; linarith
          rcases hE₂ with ⟨_, _, hs₂_hi, hτ₂_def⟩ | ⟨_, _, _, hτ₂_def⟩
          · have hτ₂_lt1 : τ₂ < 1 := by
              rw [hτ₂_def]; exact (div_lt_one hL_pos).mpr (by nlinarith)
            linarith
          · rw [hτ₁_def, hτ₂_def] at hτ_eq
            linarith

  
  let Γ_sub : ℝ → ℝ → R3 := fun t θ =>
    subdivCurveS (symmStep t) (((n : ℝ) + symmStep t) * θ / (2 * Real.pi))
  refine ⟨Γ_sub, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · 
    rw [contDiff_iff_contDiffAt]
    intro p0
    let β_fn : ℝ × ℝ → ℝ := fun p => symmStep p.1
    let L_fn : ℝ × ℝ → ℝ := fun p => 1 + β_fn p
    let N_fn : ℝ × ℝ → ℝ := fun p => (n : ℝ) + β_fn p
    let s_fn : ℝ × ℝ → ℝ := fun p => N_fn p * p.2 / (2 * Real.pi)
    have hβ_sm : ContDiff ℝ (⊤ : ℕ∞) β_fn := hSymm_smooth.comp contDiff_fst
    have hL_sm : ContDiff ℝ (⊤ : ℕ∞) L_fn := contDiff_const.add hβ_sm
    have hL_ne_all : ∀ p : ℝ × ℝ, L_fn p ≠ 0 := fun p => by
      dsimp only [L_fn, β_fn]; linarith [(hSymm_bounds p.1).1]
    have hLinv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p => (L_fn p)⁻¹) := hL_sm.inv hL_ne_all
    have hN_sm : ContDiff ℝ (⊤ : ℕ∞) N_fn := contDiff_const.add hβ_sm
    have hs_sm : ContDiff ℝ (⊤ : ℕ∞) s_fn := (hN_sm.mul contDiff_snd).div_const (2 * Real.pi)
    let m0 : ℤ := Int.floor ((s_fn p0 + 1 / 2) / N_fn p0)
    let σ_fn : ℝ × ℝ → ℝ := fun p => s_fn p - (m0 : ℝ) * N_fn p
    have hσ_sm : ContDiff ℝ (⊤ : ℕ∞) σ_fn := hs_sm.sub (contDiff_const.mul hN_sm)
    have hN_pos0 : 0 < N_fn p0 := by
      dsimp only [N_fn, β_fn]; linarith [(hSymm_bounds p0.1).1]
    have hσ_lo0 : -1 / 2 ≤ σ_fn p0 := by
      have hle : (m0 : ℝ) ≤ (s_fn p0 + 1 / 2) / N_fn p0 :=
        Int.floor_le ((s_fn p0 + 1 / 2) / N_fn p0)
      have hm := (le_div_iff₀ hN_pos0).mp hle
      dsimp only [σ_fn]; linarith
    have hσ_hi0 : σ_fn p0 < N_fn p0 - 1 / 2 := by
      have hlt : (s_fn p0 + 1 / 2) / N_fn p0 < (m0 : ℝ) + 1 :=
        Int.lt_floor_add_one ((s_fn p0 + 1 / 2) / N_fn p0)
      have hm := (div_lt_iff₀ hN_pos0).mp hlt
      dsimp only [σ_fn]; linarith
    have hCA_sm2 : ∀ (v_c : R3) (d1 d2 u_fn : ℝ × ℝ → R3) (hu_fn : ℝ × ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) d1 → ContDiff ℝ (⊤ : ℕ∞) d2 → ContDiff ℝ (⊤ : ℕ∞) hu_fn →
        ContDiff ℝ (⊤ : ℕ∞) (fun p => cornerArc v_c (d1 p) (d2 p) (hu_fn p)) := by
      intro v_c d1 d2 _ hu_fn hd1 hd2 huf
      dsimp only [cornerArc]
      exact (contDiff_const.add ((huf.div_const 2).smul (hd1.add hd2))).add
        (((hSA_smooth.comp huf).div_const 2).smul (hd2.sub hd1))
    by_cases hcA : σ_fn p0 ≤ 1 / 2
    · let U_A : Set (ℝ × ℝ) := {p | -1 + ε₀ < σ_fn p ∧ σ_fn p < L_fn p - ε₀}
      have hU_open : IsOpen U_A :=
        (isOpen_lt continuous_const hσ_sm.continuous).inter
          (isOpen_lt hσ_sm.continuous (hL_sm.continuous.sub continuous_const))
      have hp_mem : p0 ∈ U_A :=
        ⟨by linarith, by dsimp only [L_fn, β_fn]; linarith [(hSymm_bounds p0.1).1]⟩
      let f_A : ℝ × ℝ → R3 := fun p => cornerArc A d_in_A ((L_fn p)⁻¹ • (C - A)) (σ_fn p)
      have hf_sm : ContDiff ℝ (⊤ : ℕ∞) f_A :=
        hCA_sm2 A (fun _ => d_in_A) (fun p => (L_fn p)⁻¹ • (C - A)) (fun _ => 0) σ_fn
          contDiff_const (hLinv_sm.smul contDiff_const) hσ_sm
      refine hf_sm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hp_mem] with p ⟨hp1, hp2⟩
      rcases hSymm_bounds p.1 with ⟨hb0, hb1⟩
      exact hWinA (β_fn p) hb0 hb1 m0 (s_fn p) (le_of_lt hp1) (le_of_lt hp2)
    · by_cases hcC : σ_fn p0 ≤ L_fn p0 + 1 / 2
      · let U_C : Set (ℝ × ℝ) := {p | ε₀ < σ_fn p ∧ σ_fn p < L_fn p + 1 - ε₀}
        have hU_open : IsOpen U_C :=
          (isOpen_lt continuous_const hσ_sm.continuous).inter
            (isOpen_lt hσ_sm.continuous
              ((hL_sm.continuous.add continuous_const).sub continuous_const))
        have hp_mem : p0 ∈ U_C := ⟨by linarith, by linarith⟩
        let f_C : ℝ × ℝ → R3 :=
          fun p => cornerArc C ((L_fn p)⁻¹ • (C - A)) d_out_C (σ_fn p - L_fn p)
        have hf_sm : ContDiff ℝ (⊤ : ℕ∞) f_C :=
          hCA_sm2 C (fun p => (L_fn p)⁻¹ • (C - A)) (fun _ => d_out_C) (fun _ => 0)
            (fun p => σ_fn p - L_fn p) (hLinv_sm.smul contDiff_const) contDiff_const
            (hσ_sm.sub hL_sm)
        refine hf_sm.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hU_open.mem_nhds hp_mem] with p ⟨hp1, hp2⟩
        rcases hSymm_bounds p.1 with ⟨hb0, hb1⟩
        exact hWinC (β_fn p) hb0 hb1 m0 (s_fn p) (le_of_lt hp1) (le_of_lt hp2)
      · let st0 : ℝ := σ_fn p0 - β_fn p0
        have hst_gt : 3 / 2 < st0 := by
          dsimp only [st0]; dsimp only [L_fn] at hcC; linarith
        have hst_lt : st0 < (n : ℝ) - 1 / 2 := by
          dsimp only [st0]; dsimp only [N_fn] at hσ_hi0; linarith
        let k0 : ℤ := Int.floor (st0 + 1 / 2)
        have hk_ge2 : 2 ≤ k0 := Int.le_floor.mpr (by push_cast; linarith)
        have hk_lt_n : k0 < (n : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast (by linarith : st0 + 1 / 2 < (n : ℝ)))
        let r_c : ℕ := k0.toNat
        have hrc_ge2 : 2 ≤ r_c := by dsimp only [r_c]; omega
        have hrc_lt : r_c < n := by dsimp only [r_c]; omega
        have hrc_cast : (r_c : ℝ) = (k0 : ℝ) := by
          dsimp only [r_c]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k0)
        have hst_r_lo : (r_c : ℝ) - 1 / 2 ≤ st0 := by
          have hle : (k0 : ℝ) ≤ st0 + 1 / 2 := Int.floor_le (st0 + 1 / 2)
          rw [hrc_cast]; linarith
        have hst_r_hi : st0 < (r_c : ℝ) + 1 / 2 := by
          have hlt : st0 + 1 / 2 < (k0 : ℝ) + 1 := Int.lt_floor_add_one (st0 + 1 / 2)
          rw [hrc_cast]; linarith
        let U_R : Set (ℝ × ℝ) :=
          {p | (r_c : ℝ) - 1 + ε₀ < σ_fn p - β_fn p ∧ σ_fn p - β_fn p < (r_c : ℝ) + 1 - ε₀}
        have hU_open : IsOpen U_R :=
          (isOpen_lt continuous_const (hσ_sm.sub hβ_sm).continuous).inter
            (isOpen_lt (hσ_sm.sub hβ_sm).continuous continuous_const)
        have hp_mem : p0 ∈ U_R :=
          ⟨by dsimp only [st0] at hst_r_lo; linarith,
           by dsimp only [st0] at hst_r_hi; linarith⟩
        let f_R : ℝ × ℝ → R3 := fun p =>
          cornerArc (plCurve V (r_c : ℝ))
            (plCurve V (r_c : ℝ) - plCurve V ((r_c : ℝ) - 1))
            (plCurve V ((r_c : ℝ) + 1) - plCurve V (r_c : ℝ))
            (σ_fn p - β_fn p - (r_c : ℝ))
        have hf_sm : ContDiff ℝ (⊤ : ℕ∞) f_R :=
          hCA_sm2 (plCurve V (r_c : ℝ))
            (fun _ => plCurve V (r_c : ℝ) - plCurve V ((r_c : ℝ) - 1))
            (fun _ => plCurve V ((r_c : ℝ) + 1) - plCurve V (r_c : ℝ))
            (fun _ => 0)
            (fun p => σ_fn p - β_fn p - (r_c : ℝ))
            contDiff_const contDiff_const ((hσ_sm.sub hβ_sm).sub contDiff_const)
        refine hf_sm.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hU_open.mem_nhds hp_mem] with p ⟨hp1, hp2⟩
        rcases hSymm_bounds p.1 with ⟨hb0, hb1⟩
        exact hWinR (β_fn p) hb0 hb1 m0 (s_fn p) r_c hrc_ge2 hrc_lt (le_of_lt hp1) (le_of_lt hp2)
  · 
    intro t _ θ
    rcases hSymm_bounds t with ⟨hb0, hb1⟩
    dsimp only [Γ_sub]
    have harg : ((n : ℝ) + symmStep t) * (θ + 2 * Real.pi) / (2 * Real.pi) =
        ((n : ℝ) + symmStep t) * θ / (2 * Real.pi) +
          ((1 : ℤ) : ℝ) * ((n : ℝ) + symmStep t) := by
      push_cast; field_simp
    rw [harg]
    exact hSub_shift (symmStep t) hb0 hb1 1 _
  · 
    intro t _ θ₁ hθ₁ θ₂ hθ₂ heq
    rcases hSymm_bounds t with ⟨hb0, hb1⟩
    let N : ℝ := (n : ℝ) + symmStep t
    have hN_pos : 0 < N := by dsimp only [N]; linarith
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hs1_mem : N * θ₁ / (2 * Real.pi) ∈ Set.Ico 0 N :=
      ⟨div_nonneg (mul_nonneg (le_of_lt hN_pos) hθ₁.1) (le_of_lt h2pi_pos),
       (div_lt_iff₀ h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₁.2 hN_pos)⟩
    have hs2_mem : N * θ₂ / (2 * Real.pi) ∈ Set.Ico 0 N :=
      ⟨div_nonneg (mul_nonneg (le_of_lt hN_pos) hθ₂.1) (le_of_lt h2pi_pos),
       (div_lt_iff₀ h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₂.2 hN_pos)⟩
    have hs_eq := hSub_inj (symmStep t) hb0 hb1 hs1_mem hs2_mem heq
    have hmul_eq : N * θ₁ = N * θ₂ := (div_left_inj' h2pi_ne).mp hs_eq
    exact mul_left_cancel₀ hN_ne hmul_eq
  · 
    intro t _ θ0
    rcases hSymm_bounds t with ⟨hb0, hb1⟩
    let β : ℝ := symmStep t
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    have hL_pos : 0 < L := by dsimp only [L, β]; linarith
    have hN_pos : 0 < N := by dsimp only [N, β]; linarith
    let a_vel : ℝ := N / (2 * Real.pi)
    have ha_ne : a_vel ≠ 0 := ne_of_gt (div_pos hN_pos h2pi_pos)
    let s_1d : ℝ → ℝ := fun θ => N * θ / (2 * Real.pi)
    let m0 : ℤ := Int.floor ((s_1d θ0 + 1 / 2) / N)
    let σ_1d : ℝ → ℝ := fun θ => s_1d θ - (m0 : ℝ) * N
    have hσ_cont : Continuous σ_1d :=
      ((continuous_const.mul continuous_id).div_const (2 * Real.pi)).sub continuous_const
    have hσ_lo : -1 / 2 ≤ σ_1d θ0 := by
      have hle : (m0 : ℝ) ≤ (s_1d θ0 + 1 / 2) / N :=
        Int.floor_le ((s_1d θ0 + 1 / 2) / N)
      have hm := (le_div_iff₀ hN_pos).mp hle
      dsimp only [σ_1d]; linarith
    have hσ_hi : σ_1d θ0 < N - 1 / 2 := by
      have hlt : (s_1d θ0 + 1 / 2) / N < (m0 : ℝ) + 1 :=
        Int.lt_floor_add_one ((s_1d θ0 + 1 / 2) / N)
      have hm := (div_lt_iff₀ hN_pos).mp hlt
      dsimp only [σ_1d]; linarith
    have hImm_aff : ∀ (v_c d1 d2 b_c : R3) (c_off : ℝ),
        0 < inner ℝ b_c d1 → 0 < inner ℝ b_c d2 →
        (Γ_sub t =ᶠ[nhds θ0] fun θ => cornerArc v_c d1 d2 (a_vel * θ + c_off)) →
        deriv (Γ_sub t) θ0 ≠ 0 := by
      intro v_c d1 d2 b_c c_off hb1 hb2 hev
      have hca_nz := (hCA_reg v_c d1 d2 b_c hb1 hb2).1 (a_vel * θ0 + c_off)
      have hca_diff : DifferentiableAt ℝ (cornerArc v_c d1 d2) (a_vel * θ0 + c_off) := by
        have hsm : ContDiff ℝ (⊤ : ℕ∞) (cornerArc v_c d1 d2) := by
          dsimp only [cornerArc]
          exact (contDiff_const.add ((contDiff_id.div_const 2).smul contDiff_const)).add
            (((hSA_smooth.comp contDiff_id).div_const 2).smul contDiff_const)
        exact hsm.differentiable (by simp) _
      have hlin : HasDerivAt (fun θ => a_vel * θ + c_off) a_vel θ0 := by
        simpa using ((hasDerivAt_id θ0).const_mul a_vel).add_const c_off
      have hcomp := (hca_diff.hasDerivAt.scomp θ0 hlin).congr_of_eventuallyEq hev
      rw [hcomp.deriv]
      exact smul_ne_zero ha_ne hca_nz
    by_cases hcA : σ_1d θ0 ≤ 1 / 2
    · obtain ⟨b₀, hb0_in, hb0_out⟩ := hBisect 0
      simp only [Int.cast_zero, zero_sub, zero_add, hV0, hV1] at hb0_in hb0_out
      have hb0_w : 0 < inner ℝ b₀ (L⁻¹ • (C - A)) := by
        rw [real_inner_smul_right]; exact mul_pos (inv_pos.mpr hL_pos) hb0_out
      let U : Set ℝ := {θ | -1 + ε₀ < σ_1d θ ∧ σ_1d θ < L - ε₀}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const hσ_cont).inter (isOpen_lt hσ_cont continuous_const)
      have h_mem : θ0 ∈ U := ⟨by linarith, by dsimp only [L, β]; linarith⟩
      apply hImm_aff A d_in_A (L⁻¹ • (C - A)) b₀ (-(m0 : ℝ) * N) hb0_in hb0_w
      filter_upwards [hU_open.mem_nhds h_mem] with θ ⟨h1, h2⟩
      have hw := hWinA β hb0 hb1 m0 (s_1d θ) (le_of_lt h1) (le_of_lt h2)
      have hlin_eq : s_1d θ - (m0 : ℝ) * N = a_vel * θ + (-(m0 : ℝ) * N) := by
        dsimp only [s_1d, a_vel]; ring
      dsimp only [Γ_sub, β]
      rwa [hlin_eq] at hw
    · by_cases hcC : σ_1d θ0 ≤ L + 1 / 2
      · obtain ⟨b₁, hb1_in, hb1_out⟩ := hBisect 1
        simp only [Int.cast_one, sub_self, show (1 : ℝ) + 1 = 2 by norm_num, hV0, hV1]
          at hb1_in hb1_out
        have hb1_w : 0 < inner ℝ b₁ (L⁻¹ • (C - A)) := by
          rw [real_inner_smul_right]; exact mul_pos (inv_pos.mpr hL_pos) hb1_in
        let U : Set ℝ := {θ | ε₀ < σ_1d θ ∧ σ_1d θ < L + 1 - ε₀}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const hσ_cont).inter (isOpen_lt hσ_cont continuous_const)
        have h_mem : θ0 ∈ U := ⟨by linarith, by linarith⟩
        apply hImm_aff C (L⁻¹ • (C - A)) d_out_C b₁ (-(m0 : ℝ) * N - L) hb1_w hb1_out
        filter_upwards [hU_open.mem_nhds h_mem] with θ ⟨h1, h2⟩
        have hw := hWinC β hb0 hb1 m0 (s_1d θ) (le_of_lt h1) (le_of_lt h2)
        have hlin_eq : s_1d θ - (m0 : ℝ) * N - L = a_vel * θ + (-(m0 : ℝ) * N - L) := by
          dsimp only [s_1d, a_vel]; ring
        dsimp only [Γ_sub, β]
        rwa [hlin_eq] at hw
      · let st0 : ℝ := σ_1d θ0 - β
        have hst_gt : 3 / 2 < st0 := by dsimp only [st0]; dsimp only [L] at hcC; linarith
        have hst_lt : st0 < (n : ℝ) - 1 / 2 := by
          dsimp only [st0]; dsimp only [N] at hσ_hi; linarith
        let k0 : ℤ := Int.floor (st0 + 1 / 2)
        have hk_ge2 : 2 ≤ k0 := Int.le_floor.mpr (by push_cast; linarith)
        have hk_lt_n : k0 < (n : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast (by linarith : st0 + 1 / 2 < (n : ℝ)))
        let r_c : ℕ := k0.toNat
        have hrc_ge2 : 2 ≤ r_c := by dsimp only [r_c]; omega
        have hrc_lt : r_c < n := by dsimp only [r_c]; omega
        have hrc_cast : (r_c : ℝ) = (k0 : ℝ) := by
          dsimp only [r_c]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k0)
        obtain ⟨br, hbr_in, hbr_out⟩ := hBisect (r_c : ℤ)
        rw [Int.cast_natCast] at hbr_in hbr_out
        let U : Set ℝ :=
          {θ | (r_c : ℝ) - 1 + ε₀ < σ_1d θ - β ∧ σ_1d θ - β < (r_c : ℝ) + 1 - ε₀}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const (hσ_cont.sub continuous_const)).inter
            (isOpen_lt (hσ_cont.sub continuous_const) continuous_const)
        have h_mem : θ0 ∈ U := by
          have hlo : (r_c : ℝ) - 1 / 2 ≤ st0 := by
            have hle : (k0 : ℝ) ≤ st0 + 1 / 2 := Int.floor_le (st0 + 1 / 2)
            rw [hrc_cast]; linarith
          have hhi : st0 < (r_c : ℝ) + 1 / 2 := by
            have hlt : st0 + 1 / 2 < (k0 : ℝ) + 1 := Int.lt_floor_add_one (st0 + 1 / 2)
            rw [hrc_cast]; linarith
          exact ⟨by dsimp only [st0] at hlo; linarith,
                 by dsimp only [st0] at hhi; linarith⟩
        apply hImm_aff (plCurve V (r_c : ℝ))
          (plCurve V (r_c : ℝ) - plCurve V ((r_c : ℝ) - 1))
          (plCurve V ((r_c : ℝ) + 1) - plCurve V (r_c : ℝ)) br
          (-(m0 : ℝ) * N - β - (r_c : ℝ)) hbr_in hbr_out
        filter_upwards [hU_open.mem_nhds h_mem] with θ ⟨h1, h2⟩
        have hw := hWinR β hb0 hb1 m0 (s_1d θ) r_c hrc_ge2 hrc_lt (le_of_lt h1) (le_of_lt h2)
        have hlin_eq : s_1d θ - (m0 : ℝ) * N - β - (r_c : ℝ) =
            a_vel * θ + (-(m0 : ℝ) * N - β - (r_c : ℝ)) := by
          dsimp only [s_1d, a_vel]; ring
        dsimp only [Γ_sub, β]
        rwa [hlin_eq] at hw
  · 
    have h0_eq : Γ_sub 0 = smoothCornerRound (A :: C :: R) ε₀ := by
      funext θ
      dsimp only [Γ_sub]
      rw [hSymm_zero, add_zero]
      exact hEnd0 θ
    rw [h0_eq]
  · 
    have h1_eq : Γ_sub 1 =
        smoothCornerRound (A :: ((1 / 2 : ℝ) • (A + C)) :: C :: R) ε₀ := by
      funext θ
      dsimp only [Γ_sub]
      rw [hSymm_one]
      exact hEnd1 θ
    rw [h1_eq]


theorem pl_delta_equiv_rounded_smooth_isotopic (P₁ P₂ : PLKnot)
    (hDelta : PLDeltaEquiv P₁ P₂)
    (ε₁ ε₂ : ℝ)
    (hValid₁ : ValidRoundingRadius P₁.vertices ε₁)
    (hValid₂ : ValidRoundingRadius P₂.vertices ε₂)
    (K₁ K₂ : Knot)
    (hK₁ : K₁.curve = smoothCornerRound P₁.vertices ε₁)
    (hK₂ : K₂.curve = smoothCornerRound P₂.vertices ε₂) :
    SmoothlyAmbIsotopicSet (Set.range K₁.curve) (Set.range K₂.curve) :=
by
  
  have hSmooth_refl : ∀ A : Set R3, SmoothlyAmbIsotopicSet A A := by
    intro A
    refine ⟨{
      H := fun _ x => x
      Hinv := fun _ x => x
      smooth := contDiff_snd
      smooth_inv := contDiff_snd
      inv_left := fun _ _ => rfl
      inv_right := fun _ _ => rfl
      start := rfl
    }, ?_⟩
    dsimp only
    exact Set.image_id' A
  have hSmooth_symm : ∀ {A B : Set R3},
      SmoothlyAmbIsotopicSet A B → SmoothlyAmbIsotopicSet B A := by
    rintro A B ⟨Φ, hΦ⟩
    refine ⟨{
      H := Φ.Hinv
      Hinv := Φ.H
      smooth := Φ.smooth_inv
      smooth_inv := Φ.smooth
      inv_left := Φ.inv_right
      inv_right := Φ.inv_left
      start := by
        funext x
        calc Φ.Hinv 0 x = Φ.Hinv 0 (Φ.H 0 x) := by rw [Φ.start]; rfl
          _ = x := Φ.inv_left 0 x
    }, ?_⟩
    rw [← hΦ, Set.image_image]
    simp only [Φ.inv_left 1, Set.image_id']
  have hSmooth_trans : ∀ {A B C : Set R3},
      SmoothlyAmbIsotopicSet A B →
      SmoothlyAmbIsotopicSet B C →
      SmoothlyAmbIsotopicSet A C := by
    rintro A B C ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩
    refine ⟨{
      H := fun t x => Φ₂.H t (Φ₁.H t x)
      Hinv := fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)
      smooth := by
        rw [show (Function.uncurry fun t x => Φ₂.H t (Φ₁.H t x)) =
          ((Function.uncurry Φ₂.H) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₁.H p)) from rfl]
        exact Φ₂.smooth.comp (contDiff_fst.prodMk Φ₁.smooth)
      smooth_inv := by
        rw [show (Function.uncurry fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)) =
          ((Function.uncurry Φ₁.Hinv) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₂.Hinv p)) from rfl]
        exact Φ₁.smooth_inv.comp (contDiff_fst.prodMk Φ₂.smooth_inv)
      inv_left := fun t x => by rw [Φ₂.inv_left, Φ₁.inv_left]
      inv_right := fun t z => by rw [Φ₁.inv_right, Φ₂.inv_right]
      start := by funext x; simp [Φ₁.start, Φ₂.start]
    }, ?_⟩
    dsimp only
    rw [← Set.image_image, hΦ₁, hΦ₂]
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)
  have hSymm_zero : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm_one : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hSymm_bounds : ∀ t : ℝ, 0 ≤ symmStep t ∧ symmStep t ≤ 1 := by
    intro t
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    have h3 := Real.smoothTransition.nonneg (1 - t)
    have h4 := Real.smoothTransition.le_one (1 - t)
    constructor <;> linarith
  
  
  have hFamilyIso : ∀ Γ : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ → SmoothlyAmbIsotopicSet (Set.range (Γ 0)) (Set.range (Γ 1)) := by
    rintro Γ ⟨hΓ_smooth, hΓ_per, hΓ_inj, hΓ_imm⟩
    let projR3 : Fin 3 → (R3 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
    have hPer_reduce : ∀ (P : ℝ → Prop),
        (∀ θ : ℝ, P (θ + 2 * Real.pi) ↔ P θ) →
        (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), P θ) →
        ∀ θ : ℝ, P θ := by
      intro P hP_per hP_Icc θ
      have hnat : ∀ (k : ℕ) (x : ℝ), P (x + (k : ℝ) * (2 * Real.pi)) ↔ P x := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
            intro x
            have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
                (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
            rw [heq, hP_per, ih]
      have hint : ∀ (m : ℤ) (x : ℝ), P (x + (m : ℝ) * (2 * Real.pi)) ↔ P x := by
        intro m x
        cases m with
        | ofNat k => simpa using hnat k x
        | negSucc k =>
            have h1 := hnat (k + 1) (x + (Int.negSucc k : ℝ) * (2 * Real.pi))
            have heq : (x + (Int.negSucc k : ℝ) * (2 * Real.pi)) +
                ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = x := by push_cast; ring
            rw [heq] at h1
            exact h1.symm
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let m : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
      have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
        have h2 : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hm1 := (le_div_iff₀ h2pi).mp h1
        have hm2 := (div_lt_iff₀ h2pi).mp h2
        exact ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
      have hshift := hint (-m) θ
      have heq : θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) = θ₀ := by dsimp [θ₀]; push_cast; ring
      rw [heq] at hshift
      exact hshift.mp (hP_Icc θ₀ hθ₀_mem)
    have hLocal : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        ∃ δ : ℝ, 0 < δ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
            SmoothlyAmbIsotopicSet (Set.range (Γ t₀)) (Set.range (Γ t)) := by
      intro t₀ ht₀
      let K₀ : Knot := {
        curve := Γ t₀
        smooth := by
          rw [show Γ t₀ = (Function.uncurry Γ) ∘ (fun θ : ℝ => (t₀, θ)) from rfl]
          exact hΓ_smooth.comp (contDiff_const.prodMk contDiff_id)
        periodic := hΓ_per t₀ ht₀
        injOn := hΓ_inj t₀ ht₀
        immersion := hΓ_imm t₀ ht₀
      }
      obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
        knot_solid_torus_tubular_nhd K₀
      obtain ⟨δ_sec, hδ_sec_pos, hSecIso, _⟩ :=
        solid_torus_section_isotopies r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff
      have hCore_eq : Φ '' stdUnitCircle = Set.range (Γ t₀) := by
        unfold stdUnitCircle
        rw [← Set.range_comp']
        congr 1
        funext θ
        exact hΦ_core θ
      let c_circ : ℝ → R3 := fun θ => BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
      have hc_coord : ∀ θ : ℝ, (c_circ θ) 0 = Real.cos θ ∧
          (c_circ θ) 1 = Real.sin θ ∧ (c_circ θ) 2 = 0 := by
        intro θ
        refine ⟨?_, ?_, ?_⟩ <;> simp [c_circ, BraidClosure.mkR3]
      have hc_src : ∀ θ : ℝ, c_circ θ ∈ Φ.source := by
        intro θ
        rw [hΦ_src]
        rcases hc_coord θ with ⟨h0, h1, h2⟩
        change 1 / 4 < (c_circ θ) 0 ^ 2 + (c_circ θ) 1 ^ 2 ∧
          (Real.sqrt ((c_circ θ) 0 ^ 2 + (c_circ θ) 1 ^ 2) - 1) ^ 2 + (c_circ θ) 2 ^ 2 < r₀ ^ 2
        rw [h0, h1, h2, Real.cos_sq_add_sin_sq, Real.sqrt_one, sub_self]
        exact ⟨by norm_num, by norm_num; positivity⟩
      have hΓt₀_tgt : ∀ θ : ℝ, Γ t₀ θ ∈ Φ.target := by
        intro θ
        have h1 : Φ (c_circ θ) = Γ t₀ θ := hΦ_core θ
        rw [← h1]
        exact Φ.map_source (hc_src θ)
      have hΓt₀_symm : ∀ θ : ℝ, Φ.symm (Γ t₀ θ) = c_circ θ := by
        intro θ
        have h1 : Φ (c_circ θ) = Γ t₀ θ := hΦ_core θ
        rw [← h1]
        exact Φ.left_inv (hc_src θ)
      let W : Set (ℝ × ℝ) := (Function.uncurry Γ) ⁻¹' Φ.target
      have hW_open : IsOpen W := Φ.open_target.preimage hΓ_smooth.continuous
      let u_map : ℝ × ℝ → R3 := fun x => Φ.symm (Γ x.1 x.2)
      have hu_diff : ContDiffOn ℝ (⊤ : ℕ∞) u_map W := by
        change ContDiffOn ℝ (⊤ : ℕ∞) (Φ.symm ∘ Function.uncurry Γ) W
        exact hΦ_symm_diff.comp hΓ_smooth.contDiffOn (fun _ hx => hx)
      let u0 : ℝ × ℝ → ℝ := (projR3 0) ∘ u_map
      let u1 : ℝ × ℝ → ℝ := (projR3 1) ∘ u_map
      let u2 : ℝ × ℝ → ℝ := (projR3 2) ∘ u_map
      have hu0_diff : ContDiffOn ℝ (⊤ : ℕ∞) u0 W := (projR3 0).contDiff.comp_contDiffOn hu_diff
      have hu1_diff : ContDiffOn ℝ (⊤ : ℕ∞) u1 W := (projR3 1).contDiff.comp_contDiffOn hu_diff
      have hu2_diff : ContDiffOn ℝ (⊤ : ℕ∞) u2 W := (projR3 2).contDiff.comp_contDiffOn hu_diff
      let p_fn : ℝ × ℝ → ℝ := fun x => u0 x * Real.cos x.2 + u1 x * Real.sin x.2
      let q_fn : ℝ × ℝ → ℝ := fun x => -u0 x * Real.sin x.2 + u1 x * Real.cos x.2
      have hp_diff : ContDiffOn ℝ (⊤ : ℕ∞) p_fn W :=
        (hu0_diff.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn).add
          (hu1_diff.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn)
      have hq_diff : ContDiffOn ℝ (⊤ : ℕ∞) q_fn W :=
        (hu0_diff.neg.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn).add
          (hu1_diff.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn)
      let W' : Set (ℝ × ℝ) := W ∩ p_fn ⁻¹' Set.Ioi (1 / 2 : ℝ)
      have hW'_open : IsOpen W' := hp_diff.continuousOn.isOpen_inter_preimage hW_open isOpen_Ioi
      let Φ_angle : ℝ × ℝ → ℝ := fun x => x.2 + Real.arctan (q_fn x / p_fn x)
      have hΦ_angle_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ_angle W' := by
        have hqp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => q_fn x / p_fn x) W' :=
          (hq_diff.mono Set.inter_subset_left).div
            (hp_diff.mono Set.inter_subset_left)
            (fun x hx => ne_of_gt (lt_trans (by norm_num) hx.2))
        exact contDiff_snd.contDiffOn.add (Real.contDiff_arctan.comp_contDiffOn hqp)
      let dθ_fn : ℝ × ℝ → ℝ := fun x => (fderiv ℝ Φ_angle x) (0, 1)
      have hdθ_cont : ContinuousOn dθ_fn W' := by
        have h1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
        exact (hΦ_angle_diff.continuousOn_fderiv_of_isOpen hW'_open h1).clm_apply continuousOn_const
      have hHasDeriv_angle : ∀ t θ : ℝ, (t, θ) ∈ W' →
          HasDerivAt (fun s => Φ_angle (t, s)) (dθ_fn (t, θ)) θ := by
        intro t θ hx
        have hcd : ContDiffAt ℝ (⊤ : ℕ∞) Φ_angle (t, θ) :=
          hΦ_angle_diff.contDiffAt (hW'_open.mem_nhds hx)
        have hda : DifferentiableAt ℝ Φ_angle (t, θ) :=
          hcd.differentiableAt (by simp)
        exact hda.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
      have ht₀_vals : ∀ θ : ℝ, (t₀, θ) ∈ W' ∧ p_fn (t₀, θ) = 1 ∧ q_fn (t₀, θ) = 0 ∧
          u2 (t₀, θ) = 0 ∧ dθ_fn (t₀, θ) = 1 := by
        have hp_t₀ : ∀ s : ℝ, p_fn (t₀, s) = 1 := by
          intro s
          rcases hc_coord s with ⟨h0s, h1s, _⟩
          have hu0s : u0 (t₀, s) = Real.cos s := by
            change (u_map (t₀, s)) 0 = Real.cos s
            dsimp [u_map]; rw [hΓt₀_symm s, h0s]
          have hu1s : u1 (t₀, s) = Real.sin s := by
            change (u_map (t₀, s)) 1 = Real.sin s
            dsimp [u_map]; rw [hΓt₀_symm s, h1s]
          dsimp [p_fn]
          rw [hu0s, hu1s]
          linear_combination Real.cos_sq_add_sin_sq s
        have hq_t₀ : ∀ s : ℝ, q_fn (t₀, s) = 0 := by
          intro s
          rcases hc_coord s with ⟨h0s, h1s, _⟩
          have hu0s : u0 (t₀, s) = Real.cos s := by
            change (u_map (t₀, s)) 0 = Real.cos s
            dsimp [u_map]; rw [hΓt₀_symm s, h0s]
          have hu1s : u1 (t₀, s) = Real.sin s := by
            change (u_map (t₀, s)) 1 = Real.sin s
            dsimp [u_map]; rw [hΓt₀_symm s, h1s]
          dsimp [q_fn]
          rw [hu0s, hu1s]
          ring
        intro θ
        have hW_mem : (t₀, θ) ∈ W := hΓt₀_tgt θ
        have hu2_eq : u2 (t₀, θ) = 0 := by
          change (u_map (t₀, θ)) 2 = 0
          dsimp [u_map]; rw [hΓt₀_symm θ, (hc_coord θ).2.2]
        have hW'_mem : (t₀, θ) ∈ W' := by
          refine ⟨hW_mem, ?_⟩
          change 1 / 2 < p_fn (t₀, θ)
          rw [hp_t₀ θ]; norm_num
        have hdθ_eq : dθ_fn (t₀, θ) = 1 := by
          have h1 := hHasDeriv_angle t₀ θ hW'_mem
          have hfn_eq : (fun s => Φ_angle (t₀, s)) = id := by
            funext s
            dsimp [Φ_angle]
            rw [hq_t₀ s, hp_t₀ s, zero_div, Real.arctan_zero, add_zero]
          rw [hfn_eq] at h1
          exact h1.unique (hasDerivAt_id θ)
        exact ⟨hW'_mem, hp_t₀ θ, hq_t₀ θ, hu2_eq, hdθ_eq⟩
      let r_b : ℝ := min (1 / 4 : ℝ) (δ_sec / 2)
      have hr_b_pos : 0 < r_b := lt_min (by norm_num) (half_pos hδ_sec_pos)
      let GoodPt : ℝ × ℝ → Prop := fun x =>
        x ∈ W' ∧ |p_fn x - 1| < r_b ∧ |q_fn x| < r_b ∧ |u2 x| ≤ δ_sec ∧ 1 / 2 < dθ_fn x
      have hUniform : ∃ δ : ℝ, 0 < δ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
          ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), GoodPt (t, θ) := by
        by_contra h_none
        have h_seq : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < 1 / ((n : ℝ) + 1) ∧
            ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ¬ GoodPt (t, θ) := by
          intro n
          by_contra h_all
          apply h_none
          refine ⟨1 / ((n : ℝ) + 1), by positivity, fun t ht hdist θ hθ => ?_⟩
          by_contra hng
          exact h_all ⟨t, ht, hdist, θ, hθ, hng⟩
        choose t_seq ht_mem ht_dist θ_seq hθ_mem h_fail using h_seq
        obtain ⟨θ_star, hθ_star_mem, φ_sub, hφ_mono, hθ_tend⟩ :=
          isCompact_Icc.tendsto_subseq hθ_mem
        have ht_tend : Filter.Tendsto (t_seq ∘ φ_sub) Filter.atTop (nhds t₀) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          refine ⟨Nat.ceil (1 / ε) + 1, fun m hm => ?_⟩
          rw [Function.comp_apply, Real.dist_eq]
          have hk_ge : m ≤ φ_sub m := hφ_mono.id_le m
          have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (φ_sub m : ℝ) := by
            exact_mod_cast le_trans hm hk_ge
          have hden : (0 : ℝ) < (φ_sub m : ℝ) + 1 := by positivity
          have hlt : 1 / ((φ_sub m : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ hden]
            have := (div_lt_iff₀ hε).mp (show 1 / ε < (φ_sub m : ℝ) + 1 by linarith)
            linarith
          exact lt_trans (ht_dist (φ_sub m)) hlt
        let x_sub : ℕ → ℝ × ℝ := fun m => (t_seq (φ_sub m), θ_seq (φ_sub m))
        have hx_tend : Filter.Tendsto x_sub Filter.atTop (nhds (t₀, θ_star)) :=
          ht_tend.prodMk_nhds hθ_tend
        rcases ht₀_vals θ_star with ⟨hx_W', hp_star, hq_star, hu2_star, hdθ_star⟩
        have hW'_nhds : W' ∈ nhds (t₀, θ_star) := hW'_open.mem_nhds hx_W'
        have hEv1 : ∀ᶠ m : ℕ in Filter.atTop, x_sub m ∈ W' := hx_tend.eventually hW'_nhds
        have hEv2 : ∀ᶠ m : ℕ in Filter.atTop, |p_fn (x_sub m) - 1| < r_b := by
          have hpc : ContinuousAt p_fn (t₀, θ_star) :=
            (hp_diff.mono Set.inter_subset_left).continuousOn.continuousAt hW'_nhds
          have ht := hpc.tendsto.comp hx_tend
          rw [hp_star] at ht
          exact ht.eventually (Metric.ball_mem_nhds 1 hr_b_pos)
        have hEv3 : ∀ᶠ m : ℕ in Filter.atTop, |q_fn (x_sub m)| < r_b := by
          have hqc : ContinuousAt q_fn (t₀, θ_star) :=
            (hq_diff.mono Set.inter_subset_left).continuousOn.continuousAt hW'_nhds
          have ht := hqc.tendsto.comp hx_tend
          rw [hq_star] at ht
          simpa [Real.dist_eq] using ht.eventually (Metric.ball_mem_nhds 0 hr_b_pos)
        have hEv4 : ∀ᶠ m : ℕ in Filter.atTop, |u2 (x_sub m)| ≤ δ_sec := by
          have hu2c : ContinuousAt u2 (t₀, θ_star) :=
            (hu2_diff.mono Set.inter_subset_left).continuousOn.continuousAt hW'_nhds
          have ht := hu2c.tendsto.comp hx_tend
          rw [hu2_star] at ht
          filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hδ_sec_pos)] with m hm
          simpa [Real.dist_eq] using le_of_lt hm
        have hEv5 : ∀ᶠ m : ℕ in Filter.atTop, 1 / 2 < dθ_fn (x_sub m) := by
          have hdθc : ContinuousAt dθ_fn (t₀, θ_star) := hdθ_cont.continuousAt hW'_nhds
          have ht := hdθc.tendsto.comp hx_tend
          rw [hdθ_star] at ht
          exact ht.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
        obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ :=
          (hEv1.and (hEv2.and (hEv3.and (hEv4.and hEv5)))).exists
        exact h_fail (φ_sub m) ⟨hm1, hm2, hm3, hm4, hm5⟩
      obtain ⟨δ, hδ_pos, hδ_prop⟩ := hUniform
      refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
      have hu_per : ∀ θ : ℝ, u_map (t, θ + 2 * Real.pi) = u_map (t, θ) := by
        intro θ
        dsimp [u_map]
        rw [hΓ_per t ht θ]
      have hp_per : ∀ θ : ℝ, p_fn (t, θ + 2 * Real.pi) = p_fn (t, θ) := by
        intro θ
        dsimp [p_fn, u0, u1]
        rw [hu_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hq_per : ∀ θ : ℝ, q_fn (t, θ + 2 * Real.pi) = q_fn (t, θ) := by
        intro θ
        dsimp [q_fn, u0, u1]
        rw [hu_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hu2_per : ∀ θ : ℝ, u2 (t, θ + 2 * Real.pi) = u2 (t, θ) := by
        intro θ
        dsimp [u2]
        rw [hu_per θ]
      have hAll_base : ∀ θ : ℝ,
          (t, θ) ∈ W' ∧ |p_fn (t, θ) - 1| < r_b ∧ |q_fn (t, θ)| < r_b ∧ |u2 (t, θ)| ≤ δ_sec := by
        apply hPer_reduce
        · intro θ
          have hW_iff : (t, θ + 2 * Real.pi) ∈ W ↔ (t, θ) ∈ W := by
            change Γ t (θ + 2 * Real.pi) ∈ Φ.target ↔ Γ t θ ∈ Φ.target
            rw [hΓ_per t ht θ]
          have hW'_iff : (t, θ + 2 * Real.pi) ∈ W' ↔ (t, θ) ∈ W' := by
            change ((t, θ + 2 * Real.pi) ∈ W ∧ 1 / 2 < p_fn (t, θ + 2 * Real.pi)) ↔
              ((t, θ) ∈ W ∧ 1 / 2 < p_fn (t, θ))
            rw [hW_iff, hp_per θ]
          rw [hW'_iff, hp_per θ, hq_per θ, hu2_per θ]
        · intro θ hθ
          rcases hδ_prop t ht hdist θ hθ with ⟨h1, h2, h3, h4, _⟩
          exact ⟨h1, h2, h3, h4⟩
      let f_t : ℝ → ℝ := fun θ => Φ_angle (t, θ)
      have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f_t :=
        hΦ_angle_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun θ => (hAll_base θ).1)
      have hf_per : ∀ θ : ℝ, f_t (θ + 2 * Real.pi) = f_t θ + 2 * Real.pi := by
        intro θ
        dsimp [f_t, Φ_angle]
        rw [hq_per θ, hp_per θ]
        ring
      have hf_hasDeriv : ∀ θ : ℝ, HasDerivAt f_t (dθ_fn (t, θ)) θ :=
        fun θ => hHasDeriv_angle t θ (hAll_base θ).1
      have hdθ_pos_all : ∀ θ : ℝ, 1 / 2 < dθ_fn (t, θ) := by
        have hdθ_per : ∀ θ : ℝ, dθ_fn (t, θ + 2 * Real.pi) = dθ_fn (t, θ) := by
          intro θ
          have h1 : HasDerivAt (f_t ∘ fun s => s + 2 * Real.pi)
              (dθ_fn (t, θ + 2 * Real.pi) * 1) θ :=
            (hf_hasDeriv (θ + 2 * Real.pi)).comp θ ((hasDerivAt_id' θ).add_const (2 * Real.pi))
          rw [mul_one] at h1
          change HasDerivAt (fun s => f_t (s + 2 * Real.pi)) (dθ_fn (t, θ + 2 * Real.pi)) θ at h1
          have hfn : (fun s => f_t (s + 2 * Real.pi)) = (fun s => f_t s + 2 * Real.pi) :=
            funext hf_per
          rw [hfn] at h1
          have h2 : HasDerivAt (fun s => f_t s + 2 * Real.pi) (dθ_fn (t, θ)) θ :=
            (hf_hasDeriv θ).add_const (2 * Real.pi)
          exact h1.unique h2
        apply hPer_reduce
        · intro θ
          rw [hdθ_per θ]
        · intro θ hθ
          exact (hδ_prop t ht hdist θ hθ).2.2.2.2
      have hf_mono : StrictMono f_t := by
        apply strictMono_of_deriv_pos
        intro θ
        rw [(hf_hasDeriv θ).deriv]
        linarith [hdθ_pos_all θ]
      have hf_surj : Function.Surjective f_t := by
        intro y
        have hbound : ∀ θ : ℝ, θ - 2 ≤ f_t θ ∧ f_t θ ≤ θ + 2 := by
          intro θ
          dsimp [f_t, Φ_angle]
          have h1 := Real.neg_pi_div_two_lt_arctan (q_fn (t, θ) / p_fn (t, θ))
          have h2 := Real.arctan_lt_pi_div_two (q_fn (t, θ) / p_fn (t, θ))
          have hpi := Real.pi_lt_four
          constructor <;> linarith
        have ha : f_t (y - 2) ≤ y := by linarith [(hbound (y - 2)).2]
        have hb : y ≤ f_t (y + 2) := by linarith [(hbound (y + 2)).1]
        obtain ⟨θ, _, hθy⟩ := intermediate_value_Icc (by linarith : y - 2 ≤ y + 2)
          hf_smooth.continuous.continuousOn ⟨ha, hb⟩
        exact ⟨θ, hθy⟩
      let e_homeo : ℝ ≃ₜ ℝ := (hf_mono.orderIsoOfSurjective f_t hf_surj).toHomeomorph
      let σ : ℝ → ℝ := e_homeo.symm
      have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ :=
        e_homeo.contDiff_symm_deriv
          (fun θ => ne_of_gt (by linarith [hdθ_pos_all θ]))
          hf_hasDeriv
          hf_smooth
      have hσ_left : ∀ θ : ℝ, σ (f_t θ) = θ := e_homeo.symm_apply_apply
      have hσ_right : ∀ ψ : ℝ, f_t (σ ψ) = ψ := e_homeo.apply_symm_apply
      have hσ_per : ∀ ψ : ℝ, σ (ψ + 2 * Real.pi) = σ ψ + 2 * Real.pi := by
        intro ψ
        apply hf_mono.injective
        rw [hσ_right, hf_per, hσ_right]
      let u_t : ℝ → R3 := fun θ => u_map (t, θ)
      have hut_smooth : ContDiff ℝ (⊤ : ℕ∞) u_t :=
        hu_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun θ => (hAll_base θ).1.1)
      have hnorm_sq : ∀ θ : ℝ,
          (u_t θ) 0 ^ 2 + (u_t θ) 1 ^ 2 = p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2 := by
        intro θ
        have h0 : u0 (t, θ) = (u_t θ) 0 := rfl
        have h1 : u1 (t, θ) = (u_t θ) 1 := rfl
        dsimp [p_fn, q_fn]
        rw [h0, h1]
        linear_combination ((u_t θ) 0 ^ 2 + (u_t θ) 1 ^ 2) * (Real.cos_sq_add_sin_sq θ).symm
      let ρ_t : ℝ → ℝ := fun θ => torusRho (u_t θ)
      have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_t := by
        rw [contDiff_iff_contDiffAt]
        intro θ
        have hsq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s => (u_t s) 0 ^ 2 + (u_t s) 1 ^ 2) := by
          have h0s : ContDiff ℝ (⊤ : ℕ∞) ((projR3 0) ∘ u_t) := (projR3 0).contDiff.comp hut_smooth
          have h1s : ContDiff ℝ (⊤ : ℕ∞) ((projR3 1) ∘ u_t) := (projR3 1).contDiff.comp hut_smooth
          exact (h0s.pow 2).add (h1s.pow 2)
        have hpos : (u_t θ) 0 ^ 2 + (u_t θ) 1 ^ 2 ≠ 0 := by
          rw [hnorm_sq θ]
          have hp_gt : 1 / 2 < p_fn (t, θ) := (hAll_base θ).1.2
          have hq_sq : 0 ≤ q_fn (t, θ) ^ 2 := sq_nonneg _
          nlinarith
        exact hsq_smooth.contDiffAt.sqrt hpos
      have hρ_bound : ∀ θ : ℝ, |ρ_t θ - 1| ≤ δ_sec := by
        intro θ
        rcases hAll_base θ with ⟨hW'_θ, hp_b, hq_b, _⟩
        have hp_pos : 0 < p_fn (t, θ) := lt_trans (by norm_num) hW'_θ.2
        have hrb_le : r_b ≤ δ_sec / 2 := min_le_right _ _
        have hp_lo : 1 - δ_sec / 2 ≤ p_fn (t, θ) := by linarith [(abs_lt.mp hp_b).1]
        have hp_hi : p_fn (t, θ) ≤ 1 + δ_sec / 2 := by linarith [(abs_lt.mp hp_b).2]
        have hq_hi : |q_fn (t, θ)| ≤ δ_sec / 2 := by linarith [hq_b]
        have hρ_eq : ρ_t θ = Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := by
          dsimp [ρ_t, torusRho]; rw [hnorm_sq θ]
        have hρ_ge : p_fn (t, θ) ≤ ρ_t θ := by
          have hsq_le : p_fn (t, θ) ^ 2 ≤ p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
          calc p_fn (t, θ) = Real.sqrt (p_fn (t, θ) ^ 2) := (Real.sqrt_sq (le_of_lt hp_pos)).symm
            _ ≤ Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = ρ_t θ := hρ_eq.symm
        have hρ_le : ρ_t θ ≤ p_fn (t, θ) + |q_fn (t, θ)| := by
          have hsum_nn : 0 ≤ p_fn (t, θ) + |q_fn (t, θ)| := by positivity
          have hsq_le : p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2 ≤ (p_fn (t, θ) + |q_fn (t, θ)|) ^ 2 := by
            have hq2 : |q_fn (t, θ)| ^ 2 = q_fn (t, θ) ^ 2 := sq_abs _
            have hpq : 0 ≤ p_fn (t, θ) * |q_fn (t, θ)| := mul_nonneg (le_of_lt hp_pos) (abs_nonneg _)
            have hexp : (p_fn (t, θ) + |q_fn (t, θ)|) ^ 2 =
                p_fn (t, θ) ^ 2 + 2 * (p_fn (t, θ) * |q_fn (t, θ)|) + |q_fn (t, θ)| ^ 2 := by ring
            linarith
          calc ρ_t θ = Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := hρ_eq
            _ ≤ Real.sqrt ((p_fn (t, θ) + |q_fn (t, θ)|) ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = p_fn (t, θ) + |q_fn (t, θ)| := Real.sqrt_sq hsum_nn
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      let ξ : ℝ → ℝ × ℝ := fun ψ => (ρ_t (σ ψ) - 1, (u_t (σ ψ)) 2)
      have hξ_smooth : ContDiff ℝ (⊤ : ℕ∞) ξ := by
        have hz_sm : ContDiff ℝ (⊤ : ℕ∞) (((projR3 2) ∘ u_t) ∘ σ) :=
          ((projR3 2).contDiff.comp hut_smooth).comp hσ_smooth
        exact ((hρ_smooth.comp hσ_smooth).sub contDiff_const).prodMk hz_sm
      have hξ_per : ∀ ψ : ℝ, ξ (ψ + 2 * Real.pi) = ξ ψ := by
        intro ψ
        dsimp [ξ, ρ_t, u_t]
        rw [hσ_per ψ, hu_per (σ ψ)]
      have hξ_bound : ∀ ψ : ℝ, |(ξ ψ).1| ≤ δ_sec ∧ |(ξ ψ).2| ≤ δ_sec :=
        fun ψ => ⟨hρ_bound (σ ψ), (hAll_base (σ ψ)).2.2.2⟩
      have hPolar_recon : ∀ θ : ℝ, torusSectionPoint ξ (f_t θ) = u_t θ := by
        intro θ
        unfold torusSectionPoint
        dsimp [ξ]
        rw [hσ_left θ, add_sub_cancel]
        have hp_pos : 0 < p_fn (t, θ) := lt_trans (by norm_num) (hAll_base θ).1.2
        have hp_ne : p_fn (t, θ) ≠ 0 := ne_of_gt hp_pos
        have hρ_eq : ρ_t θ = Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := by
          dsimp [ρ_t, torusRho]; rw [hnorm_sq θ]
        have hρ_pos : 0 < ρ_t θ := by
          rw [hρ_eq]
          exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (q_fn (t, θ))])
        have hρ_ne : ρ_t θ ≠ 0 := ne_of_gt hρ_pos
        have hsqrt_div : Real.sqrt (1 + (q_fn (t, θ) / p_fn (t, θ)) ^ 2) = ρ_t θ / p_fn (t, θ) := by
          have h1 : 1 + (q_fn (t, θ) / p_fn (t, θ)) ^ 2 =
              (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) / (p_fn (t, θ) ^ 2) := by
            field_simp
          rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hp_pos), hρ_eq]
        let α := Real.arctan (q_fn (t, θ) / p_fn (t, θ))
        have hcos_α : Real.cos α = p_fn (t, θ) / ρ_t θ := by
          dsimp [α]
          rw [Real.cos_arctan, hsqrt_div, one_div_div]
        have hsin_α : Real.sin α = q_fn (t, θ) / ρ_t θ := by
          dsimp [α]
          rw [Real.sin_arctan, hsqrt_div, div_div_div_cancel_right₀ hp_ne]
        have hf_eq : f_t θ = θ + α := rfl
        have hx_coord : ρ_t θ * Real.cos (f_t θ) = (u_t θ) 0 := by
          rw [hf_eq, Real.cos_add, hcos_α, hsin_α]
          have h0 : u0 (t, θ) = (u_t θ) 0 := rfl
          have h1 : u1 (t, θ) = (u_t θ) 1 := rfl
          have hmul : ρ_t θ * (Real.cos θ * (p_fn (t, θ) / ρ_t θ) -
              Real.sin θ * (q_fn (t, θ) / ρ_t θ)) =
              Real.cos θ * p_fn (t, θ) - Real.sin θ * q_fn (t, θ) := by
            field_simp [hρ_ne]
          rw [hmul]
          dsimp [p_fn, q_fn]
          rw [h0, h1]
          linear_combination (u_t θ) 0 * (Real.cos_sq_add_sin_sq θ)
        have hy_coord : ρ_t θ * Real.sin (f_t θ) = (u_t θ) 1 := by
          rw [hf_eq, Real.sin_add, hcos_α, hsin_α]
          have h0 : u0 (t, θ) = (u_t θ) 0 := rfl
          have h1 : u1 (t, θ) = (u_t θ) 1 := rfl
          have hmul : ρ_t θ * (Real.sin θ * (p_fn (t, θ) / ρ_t θ) +
              Real.cos θ * (q_fn (t, θ) / ρ_t θ)) =
              Real.sin θ * p_fn (t, θ) + Real.cos θ * q_fn (t, θ) := by
            field_simp [hρ_ne]
          rw [hmul]
          dsimp [p_fn, q_fn]
          rw [h0, h1]
          linear_combination (u_t θ) 1 * (Real.cos_sq_add_sin_sq θ)
        ext i
        fin_cases i
        · simpa [BraidClosure.mkR3] using hx_coord
        · simpa [BraidClosure.mkR3] using hy_coord
        · simp [BraidClosure.mkR3]
      have hSec_eq : Φ '' torusSectionSet ξ = Set.range (Γ t) := by
        ext y
        constructor
        · rintro ⟨w, ⟨ψ, rfl⟩, rfl⟩
          refine ⟨σ ψ, ?_⟩
          have h1 := hPolar_recon (σ ψ)
          rw [hσ_right ψ] at h1
          rw [h1]
          exact (Φ.right_inv (hAll_base (σ ψ)).1.1).symm
        · rintro ⟨θ, rfl⟩
          refine ⟨torusSectionPoint ξ (f_t θ), ⟨f_t θ, rfl⟩, ?_⟩
          rw [hPolar_recon θ]
          exact Φ.right_inv (hAll_base θ).1.1
      have hIso := hSecIso ξ hξ_smooth hξ_per hξ_bound
      rwa [hCore_eq, hSec_eq] at hIso
    let P_iso : ℝ → Prop := fun t => SmoothlyAmbIsotopicSet (Set.range (Γ 0)) (Set.range (Γ t))
    let U₁ : Set ℝ := {x : ℝ | ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, P_iso t₀ ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
          SmoothlyAmbIsotopicSet (Set.range (Γ t₀)) (Set.range (Γ t))) ∧
        x ∈ Metric.ball t₀ δ}
    let U₂ : Set ℝ := {x : ℝ | ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ¬ P_iso t₀ ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
          SmoothlyAmbIsotopicSet (Set.range (Γ t₀)) (Set.range (Γ t))) ∧
        x ∈ Metric.ball t₀ δ}
    have hU₁_open : IsOpen U₁ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, ht₀, hP, δ, hδ, hLoc, hx_ball⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball)
        (fun y hy => ⟨t₀, ht₀, hP, δ, hδ, hLoc, hy⟩)
    have hU₂_open : IsOpen U₂ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, ht₀, hnP, δ, hδ, hLoc, hx_ball⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball)
        (fun y hy => ⟨t₀, ht₀, hnP, δ, hδ, hLoc, hy⟩)
    have hSub_union : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, hLoc⟩ := hLocal t₀ ht₀
      have hmem_ball : t₀ ∈ Metric.ball t₀ δ := Metric.mem_ball_self hδ
      by_cases hP : P_iso t₀
      · exact Or.inl ⟨t₀, ht₀, hP, δ, hδ, hLoc, hmem_ball⟩
      · exact Or.inr ⟨t₀, ht₀, hP, δ, hδ, hLoc, hmem_ball⟩
    have hDisj : Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx_Icc, ⟨t₁, _, hP₁, δ₁, _, hLoc₁, hx₁⟩, ⟨t₂, _, hnP₂, δ₂, _, hLoc₂, hx₂⟩⟩
      rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
      have hPx : P_iso x := hSmooth_trans hP₁ (hLoc₁ x hx_Icc hx₁)
      have hxt₂ : SmoothlyAmbIsotopicSet (Set.range (Γ x)) (Set.range (Γ t₂)) :=
        hSmooth_symm (hLoc₂ x hx_Icc hx₂)
      exact hnP₂ (hSmooth_trans hPx hxt₂)
    have hIcc_or :=
      isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc U₁ U₂ hU₁_open hU₂_open hSub_union hDisj
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_U₁ : (0 : ℝ) ∈ U₁ := by
      obtain ⟨δ, hδ, hLoc⟩ := hLocal 0 h0_mem
      exact ⟨0, h0_mem, hSmooth_refl _, δ, hδ, hLoc, Metric.mem_ball_self hδ⟩
    have hSub_U₁ : Set.Icc (0 : ℝ) 1 ⊆ U₁ := by
      rcases hIcc_or with h1 | h2
      · exact h1
      · exfalso
        have hemp : (0 : ℝ) ∈ (∅ : Set ℝ) := by
          rw [← hDisj]
          exact ⟨h0_mem, h0_U₁, h2 h0_mem⟩
        exact hemp
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases hSub_U₁ h1_mem with ⟨t₁, _, hP₁, δ₁, _, hLoc₁, h1_ball⟩
    rw [Metric.mem_ball, Real.dist_eq] at h1_ball
    exact hSmooth_trans hP₁ (hLoc₁ 1 h1_mem h1_ball)
  
  have hpl_per : ∀ (V : List R3) (t : ℝ), plCurve V (t + (V.length : ℝ)) = plCurve V t := by
    intro V t
    unfold plCurve
    split_ifs with h
    · rfl
    · have hn_ne : (V.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      have hdiv : (t + (V.length : ℝ)) / (V.length : ℝ) = t / (V.length : ℝ) + 1 := by
        rw [add_div, div_self hn_ne]
      have hs : (t + (V.length : ℝ)) -
          (V.length : ℝ) * (Int.floor ((t + (V.length : ℝ)) / (V.length : ℝ)) : ℝ) =
          t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
        rw [hdiv, Int.floor_add_one]
        push_cast
        ring
      dsimp only
      simp only [hs]
  have hpl_seg : ∀ (V : List R3) (hne : V.length ≠ 0) (m : Fin V.length) (α : ℝ),
      0 ≤ α → α < 1 →
      plCurve V ((m.val : ℝ) + α) =
        (1 - α) • V[m.val]'m.isLt +
          α • V[(m.val + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) := by
    intro V hne m α hα0 hα1
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hm_le : (m.val : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt m.isLt
    have ht0 : 0 ≤ (m.val : ℝ) + α := by positivity
    have htn : (m.val : ℝ) + α < (V.length : ℝ) := by linarith
    have hfl_div : Int.floor (((m.val : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp; positivity, by simp [(div_lt_one hn_pos).mpr htn]⟩
    have hfl_s : Int.floor ((m.val : ℝ) + α) = (m.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [hα0], by push_cast; linarith⟩
    have hmod : m.val % V.length = m.val := Nat.mod_eq_of_lt m.isLt
    unfold plCurve
    simp only [hne, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left, hmod]
  have hpl_plus : ∀ (V : List R3) (h3 : 3 ≤ V.length) (k : Fin V.length) (ε : ℝ),
      0 < ε → ε ≤ 1 / 4 →
      plCurve V ((k.val : ℝ) + ε) =
        (1 - ε) • V[k.val]'k.isLt +
          ε • V[(k.val + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V h3 k ε hε0 hε1
    exact hpl_seg V (by omega) k ε (le_of_lt hε0) (by linarith)
  have hprev_succ : ∀ (n : ℕ) (h3 : 3 ≤ n) (k : Fin n),
      (((k.val + n - 1) % n) + 1) % n = k.val := by
    intro n h3 k
    have hk : k.val < n := k.isLt
    by_cases hk0 : k.val = 0
    · rw [hk0, zero_add]
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : n - 1 + 1 = n := by omega
      rw [h1, h2, Nat.mod_self]
    · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
      have hk1_lt : k.val - 1 < n := by omega
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk1_lt, h2, Nat.mod_eq_of_lt hk]
  have hpl_minus : ∀ (V : List R3) (h3 : 3 ≤ V.length) (k : Fin V.length) (ε : ℝ),
      0 < ε → ε ≤ 1 / 4 →
      plCurve V ((k.val : ℝ) - ε) =
        ε • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (by omega)) +
          (1 - ε) • V[k.val]'k.isLt := by
    intro V h3 k ε hε0 hε1
    have hn_pos : 0 < V.length := by omega
    let prev : Fin V.length := ⟨(k.val + V.length - 1) % V.length, Nat.mod_lt _ hn_pos⟩
    have hps : (prev.val + 1) % V.length = k.val := hprev_succ V.length h3 k
    have hα0 : 0 ≤ 1 - ε := by linarith
    have hα1 : 1 - ε < 1 := by linarith
    have harg : plCurve V ((k.val : ℝ) - ε) = plCurve V ((prev.val : ℝ) + (1 - ε)) := by
      by_cases hk0 : k.val = 0
      · rw [hk0, Nat.cast_zero, ← hpl_per V ((0 : ℝ) - ε)]
        have hpv : prev.val = V.length - 1 := by
          change (k.val + V.length - 1) % V.length = V.length - 1
          rw [hk0, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        congr 1
        rw [hpv, Nat.cast_sub (by omega : 1 ≤ V.length)]
        push_cast
        ring
      · have hpv : prev.val = k.val - 1 := by
          change (k.val + V.length - 1) % V.length = k.val - 1
          have h1 : k.val + V.length - 1 = (k.val - 1) + V.length := by omega
          have hk1_lt : k.val - 1 < V.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk1_lt]
        congr 1
        rw [hpv, Nat.cast_sub (by omega : 1 ≤ k.val)]
        push_cast
        ring
    rw [harg, hpl_seg V (by omega) prev (1 - ε) hα0 hα1]
    have hsub : 1 - (1 - ε) = ε := by ring
    simp only [hsub, hps]
    rfl
  have hValid_exists : ∀ V : List R3, IsSimplePoly V → ∃ ε : ℝ, ValidRoundingRadius V ε := by
    intro V ⟨h3, hInj⟩
    have hn_pos : 0 < V.length := by omega
    have hne : V.length ≠ 0 := by omega
    let C_vert : Fin V.length → ℝ := fun k =>
      max ‖V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt‖
          ‖V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt‖
    have hTri_ball : ∀ (k : Fin V.length) (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
        cornerTri V ε k ⊆ Metric.closedBall (V[k.val]'k.isLt) (ε * C_vert k) := by
      intro k ε hε0 hε1
      have hC_nonneg : 0 ≤ C_vert k := le_max_of_le_left (norm_nonneg _)
      apply convexHull_min _ (convex_closedBall _ _)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases hp with rfl | rfl | rfl
      · rw [hpl_minus V h3 k ε hε0 hε1]
        have heq : (ε • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) +
            (1 - ε) • V[k.val]'k.isLt) - V[k.val]'k.isLt =
            ε • (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt hε0)]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hε0)
      · simp only [sub_self, norm_zero]
        exact mul_nonneg (le_of_lt hε0) hC_nonneg
      · rw [hpl_plus V h3 k ε hε0 hε1]
        have heq : ((1 - ε) • V[k.val]'k.isLt +
            ε • V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) - V[k.val]'k.isLt =
            ε • (V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt hε0)]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hε0)
    have hTrunc_sub : ∀ (j : Fin V.length) (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
        truncSeg V ε j ⊆
          segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      intro j ε hε0 hε1
      unfold truncSeg
      have hp1 : plCurve V ((j.val : ℝ) + ε) ∈
          segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
        rw [hpl_plus V h3 j ε hε0 hε1, segment_eq_image]
        exact ⟨ε, ⟨le_of_lt hε0, by linarith⟩, rfl⟩
      have hp2 : plCurve V ((j.val : ℝ) + 1 - ε) ∈
          segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
        have harg : (j.val : ℝ) + 1 - ε = (j.val : ℝ) + (1 - ε) := by ring
        rw [harg, hpl_seg V hne j (1 - ε) (by linarith) (by linarith), segment_eq_image]
        exact ⟨1 - ε, ⟨by linarith, by linarith⟩, rfl⟩
      exact (convex_segment _ _).segment_subset hp1 hp2
    let ε_seq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 4)
    have hε_pos : ∀ m : ℕ, 0 < ε_seq m := fun m => by
      dsimp [ε_seq]; positivity
    have hε_le : ∀ m : ℕ, ε_seq m ≤ 1 / 4 := fun m => by
      dsimp [ε_seq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hEv_small : ∀ (B d : ℝ), 0 ≤ B → 0 < d →
        ∀ᶠ m : ℕ in Filter.atTop, ε_seq m * B < d := by
      intro B d hB hd
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil (B / d) + 1, fun m hm => ?_⟩
      have hm_gt : B / d < (m : ℝ) + 4 := by
        have h1 : B / d ≤ (Nat.ceil (B / d) : ℝ) := Nat.le_ceil (B / d)
        have h2 : (Nat.ceil (B / d) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hden_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      dsimp [ε_seq]
      rw [one_div_mul_eq_div, div_lt_iff₀ hden_pos]
      have := (div_lt_iff₀ hd).mp hm_gt
      linarith
    have hEvA : ∀ᶠ m : ℕ in Filter.atTop,
        ∀ i j : Fin V.length, i ≠ j → Disjoint (cornerTri V (ε_seq m) i) (cornerTri V (ε_seq m) j) := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ hne_ij => (hne_ij hij).elim)
      · have hvi_eq : plCurve V (i.val : ℝ) = V[i.val]'i.isLt := by
          simpa using hpl_seg V hne i 0 le_rfl zero_lt_one
        have hvj_eq : plCurve V (j.val : ℝ) = V[j.val]'j.isLt := by
          simpa using hpl_seg V hne j 0 le_rfl zero_lt_one
        have hv_ne : V[i.val]'i.isLt ≠ V[j.val]'j.isLt := by
          intro heq
          have hmem_i : (i.val : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
            ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.isLt⟩
          have hmem_j : (j.val : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
            ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr j.isLt⟩
          have hij_val : (i.val : ℝ) = (j.val : ℝ) := by
            apply hInj _ hmem_i _ hmem_j
            rw [hvi_eq, hvj_eq, heq]
          exact hij (Fin.ext (Nat.cast_injective hij_val))
        have hd_pos : 0 < dist (V[i.val]'i.isLt) (V[j.val]'j.isLt) := dist_pos.mpr hv_ne
        have hCi : 0 ≤ C_vert i := le_max_of_le_left (norm_nonneg _)
        have hCj : 0 ≤ C_vert j := le_max_of_le_left (norm_nonneg _)
        filter_upwards [hEv_small (C_vert i + C_vert j) _ (add_nonneg hCi hCj) hd_pos] with m hm _
        rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 := Metric.mem_closedBall.mp (hTri_ball i (ε_seq m) (hε_pos m) (hε_le m) hxi)
        have h2 := Metric.mem_closedBall.mp (hTri_ball j (ε_seq m) (hε_pos m) (hε_le m) hxj)
        have htri : dist (V[i.val]'i.isLt) (V[j.val]'j.isLt) ≤
            dist (V[i.val]'i.isLt) x + dist x (V[j.val]'j.isLt) := dist_triangle _ _ _
        rw [dist_comm (V[i.val]'i.isLt) x] at htri
        linarith
    have hEvB : ∀ᶠ m : ℕ in Filter.atTop,
        ∀ k j : Fin V.length, j.val ≠ k.val → (j.val + 1) % V.length ≠ k.val →
          Disjoint (cornerTri V (ε_seq m) k) (truncSeg V (ε_seq m) j) := by
      rw [Filter.eventually_all]
      intro k
      rw [Filter.eventually_all]
      intro j
      by_cases hjk : j.val = k.val ∨ (j.val + 1) % V.length = k.val
      · exact Filter.Eventually.of_forall
          (fun _ h1 h2 => hjk.elim (fun h => (h1 h).elim) (fun h => (h2 h).elim))
      · have hjk1 : j.val ≠ k.val := fun h => hjk (Or.inl h)
        have hjk2 : (j.val + 1) % V.length ≠ k.val := fun h => hjk (Or.inr h)
        let vj := V[j.val]'j.isLt
        let vj1 := V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)
        let E_j := segment ℝ vj vj1
        have hnot_mem : V[k.val]'k.isLt ∉ E_j := by
          change V[k.val]'k.isLt ∉ segment ℝ vj vj1
          rw [segment_eq_image]
          rintro ⟨α, ⟨hα0, hα1⟩, hEq⟩
          dsimp only at hEq
          have hvk_eq : plCurve V (k.val : ℝ) = V[k.val]'k.isLt := by
            simpa using hpl_seg V hne k 0 le_rfl zero_lt_one
          have hmem_k : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
            ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩
          rcases lt_or_eq_of_le hα1 with hα_lt | rfl
          · have hpl_j := hpl_seg V hne j α hα0 hα_lt
            have hmem_j : (j.val : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
              have hj_le : (j.val : ℝ) + 1 ≤ (V.length : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt j.isLt
              exact ⟨by positivity, by linarith⟩
            have heq_t : (j.val : ℝ) + α = (k.val : ℝ) := by
              apply hInj _ hmem_j _ hmem_k
              rw [hpl_j, hvk_eq]
              exact hEq
            have hfl_eq : Int.floor ((j.val : ℝ) + α) = Int.floor (k.val : ℝ) := by rw [heq_t]
            have hfl_j : Int.floor ((j.val : ℝ) + α) = (j.val : ℤ) := by
              rw [Int.floor_eq_iff]
              exact ⟨by simp [hα0], by push_cast; linarith⟩
            rw [hfl_j, Int.floor_natCast] at hfl_eq
            exact hjk1 (Int.ofNat.inj hfl_eq)
          · simp only [sub_self, zero_smul, one_smul, zero_add] at hEq
            let j1 : Fin V.length := ⟨(j.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩
            have hvj1_eq : plCurve V (j1.val : ℝ) = vj1 := by
              simpa [vj1, j1] using hpl_seg V hne j1 0 le_rfl zero_lt_one
            have hmem_j1 : (j1.val : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
              ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr j1.isLt⟩
            have heq_t : (j1.val : ℝ) = (k.val : ℝ) := by
              apply hInj _ hmem_j1 _ hmem_k
              rw [hvj1_eq, hEq, hvk_eq]
            exact hjk2 (Nat.cast_injective heq_t)
        have hEj_comp : IsCompact E_j := by
          change IsCompact (segment ℝ vj vj1)
          rw [segment_eq_image]
          exact isCompact_Icc.image
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
          hEj_comp.exists_isMinOn ⟨vj, left_mem_segment ℝ vj vj1⟩
            (continuous_const.dist continuous_id).continuousOn
        have hd_pos : 0 < dist (V[k.val]'k.isLt) q₀ := by
          refine dist_pos.mpr (fun heq => hnot_mem ?_)
          rwa [heq]
        have hCk : 0 ≤ C_vert k := le_max_of_le_left (norm_nonneg _)
        filter_upwards [hEv_small (C_vert k) _ hCk hd_pos] with m hm _ _
        rw [Set.disjoint_left]
        intro x hxk hxj
        have hx_ball := Metric.mem_closedBall.mp (hTri_ball k (ε_seq m) (hε_pos m) (hε_le m) hxk)
        have hx_Ej : x ∈ E_j := hTrunc_sub j (ε_seq m) (hε_pos m) (hε_le m) hxj
        have hmin_le : dist (V[k.val]'k.isLt) q₀ ≤ dist (V[k.val]'k.isLt) x := hq₀_min hx_Ej
        rw [dist_comm] at hx_ball
        linarith
    obtain ⟨m, hmA, hmB⟩ := (hEvA.and hEvB).exists
    exact ⟨ε_seq m, h3, hε_pos m, hε_le m, hmA, hmB⟩
  have hValid_mono : ∀ V : List R3, ∀ ε_a ε_b : ℝ,
      ValidRoundingRadius V ε_a → 0 < ε_b → ε_b ≤ ε_a → ValidRoundingRadius V ε_b := by
    intro V ε_a ε_b ⟨h3, hε₁0, hε₁1, hDisjTri, hDisjSeg⟩ hε₂0 hε₂_le
    have hn_pos : 0 < V.length := by omega
    have hne : V.length ≠ 0 := by omega
    have hε₂1 : ε_b ≤ 1 / 4 := le_trans hε₂_le hε₁1
    have hTri_mono : ∀ k : Fin V.length, cornerTri V ε_b k ⊆ cornerTri V ε_a k := by
      intro k
      let r : ℝ := ε_b / ε_a
      have hr0 : 0 ≤ r := div_nonneg (le_of_lt hε₂0) (le_of_lt hε₁0)
      have hr_mul : r * ε_a = ε_b := div_mul_cancel₀ ε_b (ne_of_gt hε₁0)
      have hgen1 : plCurve V ((k.val : ℝ) - ε_a) ∈ cornerTri V ε_a k :=
        subset_convexHull ℝ _ (by simp)
      have hgen2 : V[k.val]'k.isLt ∈ cornerTri V ε_a k :=
        subset_convexHull ℝ _ (by simp)
      have hgen3 : plCurve V ((k.val : ℝ) + ε_a) ∈ cornerTri V ε_a k :=
        subset_convexHull ℝ _ (by simp)
      let vk := V[k.val]'k.isLt
      let vprev := V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos)
      let vnext := V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)
      have hr1 : r ≤ 1 := (div_le_one hε₁0).mpr hε₂_le
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · have heq : plCurve V ((k.val : ℝ) - ε_b) =
            (1 - r) • vk + r • plCurve V ((k.val : ℝ) - ε_a) := by
          rw [hpl_minus V h3 k ε_b hε₂0 hε₂1, hpl_minus V h3 k ε_a hε₁0 hε₁1]
          change ε_b • vprev + (1 - ε_b) • vk = (1 - r) • vk + r • (ε_a • vprev + (1 - ε_a) • vk)
          rw [← hr_mul]
          module
        rw [heq]
        exact (convex_convexHull ℝ _) hgen2 hgen1 (by linarith) hr0 (by ring)
      · exact hgen2
      · have heq : plCurve V ((k.val : ℝ) + ε_b) =
            (1 - r) • vk + r • plCurve V ((k.val : ℝ) + ε_a) := by
          rw [hpl_plus V h3 k ε_b hε₂0 hε₂1, hpl_plus V h3 k ε_a hε₁0 hε₁1]
          change (1 - ε_b) • vk + ε_b • vnext = (1 - r) • vk + r • ((1 - ε_a) • vk + ε_a • vnext)
          rw [← hr_mul]
          module
        rw [heq]
        exact (convex_convexHull ℝ _) hgen2 hgen3 (by linarith) hr0 (by ring)
    refine ⟨h3, hε₂0, hε₂1, ?_, ?_⟩
    · intro i j hij
      exact (hDisjTri i j hij).mono (hTri_mono i) (hTri_mono j)
    · intro k j hjk1 hjk2
      rw [Set.disjoint_left]
      intro p hpk hpj
      have hpk1 : p ∈ cornerTri V ε_a k := hTri_mono k hpk
      let vj := V[j.val]'j.isLt
      let vj1 := V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)
      unfold truncSeg at hpj
      rw [segment_eq_image] at hpj
      rcases hpj with ⟨t, ⟨ht0, ht1⟩, hpt⟩
      dsimp only at hpt
      have hp1_eq : plCurve V ((j.val : ℝ) + ε_b) = (1 - ε_b) • vj + ε_b • vj1 :=
        hpl_plus V h3 j ε_b hε₂0 hε₂1
      have hp2_eq : plCurve V ((j.val : ℝ) + 1 - ε_b) = ε_b • vj + (1 - ε_b) • vj1 := by
        have harg : (j.val : ℝ) + 1 - ε_b = (j.val : ℝ) + (1 - ε_b) := by ring
        rw [harg, hpl_seg V hne j (1 - ε_b) (by linarith) (by linarith)]
        have hsub : 1 - (1 - ε_b) = ε_b := by ring
        rw [hsub]
      let s : ℝ := (1 - t) * ε_b + t * (1 - ε_b)
      have hs_lo : ε_b ≤ s := by
        have : s - ε_b = t * (1 - 2 * ε_b) := by dsimp [s]; ring
        nlinarith
      have hs_hi : s ≤ 1 - ε_b := by
        have : (1 - ε_b) - s = (1 - t) * (1 - 2 * ε_b) := by dsimp [s]; ring
        nlinarith
      have hp_bary : p = (1 - s) • vj + s • vj1 := by
        rw [← hpt, hp1_eq, hp2_eq]
        dsimp [s]
        module
      by_cases hs1 : s ≤ ε_a
      · let α := s / ε_a
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hε₁0)
        have hα1 : α ≤ 1 := (div_le_one hε₁0).mpr hs1
        have hα_mul : α * ε_a = s := div_mul_cancel₀ s (ne_of_gt hε₁0)
        have hp_mem : p ∈ cornerTri V ε_a j := by
          have heq : p = (1 - α) • vj + α • plCurve V ((j.val : ℝ) + ε_a) := by
            rw [hp_bary, hpl_plus V h3 j ε_a hε₁0 hε₁1]
            change (1 - s) • vj + s • vj1 = (1 - α) • vj + α • ((1 - ε_a) • vj + ε_a • vj1)
            rw [← hα_mul]
            module
          rw [heq]
          exact (convex_convexHull ℝ _)
            (subset_convexHull ℝ _ (by simp [vj]))
            (subset_convexHull ℝ _ (by simp))
            (by linarith) hα0 (by ring)
        have hjk_ne : k ≠ j := fun h => hjk1 (by rw [h])
        exact Set.disjoint_left.mp (hDisjTri k j hjk_ne) hpk1 hp_mem
      · by_cases hs2 : s ≤ 1 - ε_a
        · have hden : 0 < 1 - 2 * ε_a := by linarith
          let α := (s - ε_a) / (1 - 2 * ε_a)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden)
          have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
          have hα_mul : α * (1 - 2 * ε_a) = s - ε_a := div_mul_cancel₀ _ (ne_of_gt hden)
          have hp_mem : p ∈ truncSeg V ε_a j := by
            unfold truncSeg
            rw [segment_eq_image]
            refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
            dsimp only
            have hq1 : plCurve V ((j.val : ℝ) + ε_a) = (1 - ε_a) • vj + ε_a • vj1 :=
              hpl_plus V h3 j ε_a hε₁0 hε₁1
            have hq2 : plCurve V ((j.val : ℝ) + 1 - ε_a) = ε_a • vj + (1 - ε_a) • vj1 := by
              have harg : (j.val : ℝ) + 1 - ε_a = (j.val : ℝ) + (1 - ε_a) := by ring
              rw [harg, hpl_seg V hne j (1 - ε_a) (by linarith) (by linarith)]
              have hsub : 1 - (1 - ε_a) = ε_a := by ring
              rw [hsub]
            rw [hq1, hq2, hp_bary]
            have hs_eq : (1 - α) * ε_a + α * (1 - ε_a) = s := by linear_combination hα_mul
            have h1s_eq : (1 - α) * (1 - ε_a) + α * ε_a = 1 - s := by linear_combination -hα_mul
            calc (1 - α) • ((1 - ε_a) • vj + ε_a • vj1) + α • (ε_a • vj + (1 - ε_a) • vj1)
              _ = ((1 - α) * (1 - ε_a) + α * ε_a) • vj +
                    ((1 - α) * ε_a + α * (1 - ε_a)) • vj1 := by module
              _ = (1 - s) • vj + s • vj1 := by rw [h1s_eq, hs_eq]
          exact Set.disjoint_left.mp (hDisjSeg k j hjk1 hjk2) hpk1 hp_mem
        · let j_next : Fin V.length := ⟨(j.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩
          have hj_prev : (j_next.val + V.length - 1) % V.length = j.val := by
            dsimp [j_next]
            have hj_lt : j.val < V.length := j.isLt
            by_cases hj_last : j.val + 1 < V.length
            · rw [Nat.mod_eq_of_lt hj_last]
              have h1 : j.val + 1 + V.length - 1 = j.val + V.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
            · have hj_eq : j.val + 1 = V.length := by omega
              rw [hj_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
              omega
          let α := (1 - s) / ε_a
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hε₁0)
          have hα1 : α ≤ 1 := (div_le_one hε₁0).mpr (by linarith)
          have hα_mul : α * ε_a = 1 - s := div_mul_cancel₀ _ (ne_of_gt hε₁0)
          have hp_mem : p ∈ cornerTri V ε_a j_next := by
            have hminus_jn : plCurve V ((j_next.val : ℝ) - ε_a) = ε_a • vj + (1 - ε_a) • vj1 := by
              rw [hpl_minus V h3 j_next ε_a hε₁0 hε₁1]
              simp only [hj_prev]
              rfl
            have heq : p = α • plCurve V ((j_next.val : ℝ) - ε_a) +
                (1 - α) • (V[j_next.val]'j_next.isLt) := by
              rw [hp_bary, hminus_jn]
              change (1 - s) • vj + s • vj1 = α • (ε_a • vj + (1 - ε_a) • vj1) + (1 - α) • vj1
              have hs_eq : s = α * (1 - ε_a) + (1 - α) := by
                have hring : α * (1 - ε_a) + (1 - α) = 1 - α * ε_a := by ring
                linarith
              rw [← hα_mul, hs_eq]
              module
            rw [heq]
            exact (convex_convexHull ℝ _)
              (subset_convexHull ℝ _ (by simp))
              (subset_convexHull ℝ _ (by simp))
              hα0 (by linarith) (by ring)
          have hkj_ne : k ≠ j_next := fun h => hjk2 (by rw [h])
          exact Set.disjoint_left.mp (hDisjTri k j_next hkj_ne) hpk1 hp_mem
  
  have hRadiusIso : ∀ (V : List R3), IsSimplePoly V →
      ∀ (ε_a ε_b : ℝ), ValidRoundingRadius V ε_a → ValidRoundingRadius V ε_b →
      SmoothlyAmbIsotopicSet
        (Set.range (smoothCornerRound V ε_a))
        (Set.range (smoothCornerRound V ε_b)) := by
    intro V hSimp ε_a ε_b hVa hVb
    have hεa_pos : 0 < ε_a := hVa.2.1
    have hεa_le : ε_a ≤ 1 / 4 := hVa.2.2.1
    have hεb_pos : 0 < ε_b := hVb.2.1
    have hεb_le : ε_b ≤ 1 / 4 := hVb.2.2.1
    let ε_fn : ℝ → ℝ := fun t => (1 - symmStep t) * ε_a + symmStep t * ε_b
    have hε_sm : ContDiff ℝ (⊤ : ℕ∞) ε_fn :=
      (((contDiff_const.sub hSymm_smooth).mul contDiff_const).add
        (hSymm_smooth.mul contDiff_const))
    have hε_pos_all : ∀ t : ℝ, 0 < ε_fn t := by
      intro t
      rcases hSymm_bounds t with ⟨hs0, hs1⟩
      have hmin_pos : 0 < min ε_a ε_b := lt_min hεa_pos hεb_pos
      have hmin_a : min ε_a ε_b ≤ ε_a := min_le_left _ _
      have hmin_b : min ε_a ε_b ≤ ε_b := min_le_right _ _
      have hge : min ε_a ε_b ≤ ε_fn t := by
        dsimp [ε_fn]
        nlinarith
      exact lt_of_lt_of_le hmin_pos hge
    have hε_le_max : ∀ t : ℝ, ε_fn t ≤ max ε_a ε_b := by
      intro t
      rcases hSymm_bounds t with ⟨hs0, hs1⟩
      have hmax_a : ε_a ≤ max ε_a ε_b := le_max_left _ _
      have hmax_b : ε_b ≤ max ε_a ε_b := le_max_right _ _
      dsimp [ε_fn]
      nlinarith
    have hmax_le : max ε_a ε_b ≤ 1 / 4 := max_le hεa_le hεb_le
    have hVal_max : ValidRoundingRadius V (max ε_a ε_b) := by
      rcases max_choice ε_a ε_b with h | h <;> rwa [h]
    have hVal_all : ∀ t : ℝ, ValidRoundingRadius V (ε_fn t) :=
      fun t => hValid_mono V (max ε_a ε_b) (ε_fn t) hVal_max (hε_pos_all t) (hε_le_max t)
    have hFam : IsSmoothKnotFamily (fun t θ => smoothCornerRound V (ε_fn t) θ) :=
      parametric_corner_round_knot_family V.length (fun _ => V) ε_fn (fun _ => rfl)
        (fun _ => contDiff_const) hε_sm
        (fun t => ⟨hε_pos_all t, le_trans (hε_le_max t) hmax_le⟩)
        (fun _ _ => hSimp)
        (fun t _ => hVal_all t)
    have hIso := hFamilyIso _ hFam
    have h0 : ε_fn 0 = ε_a := by dsimp [ε_fn]; rw [hSymm_zero]; ring
    have h1 : ε_fn 1 = ε_b := by dsimp [ε_fn]; rw [hSymm_one]; ring
    rwa [h0, h1] at hIso
  have hRot : ∀ (L₁ rest : List R3),
      (IsSimplePoly (L₁ ++ rest) ↔ IsSimplePoly (rest ++ L₁)) ∧
      plPolyImage (L₁ ++ rest) = plPolyImage (rest ++ L₁) ∧
      (∀ ε : ℝ, ValidRoundingRadius (L₁ ++ rest) ε ↔ ValidRoundingRadius (rest ++ L₁) ε) ∧
      (∀ ε : ℝ, Set.range (smoothCornerRound (L₁ ++ rest) ε) =
        Set.range (smoothCornerRound (rest ++ L₁) ε)) := by
    intro L₁
    induction L₁ with
    | nil =>
        intro rest
        simp
    | cons v L₁' ih =>
        intro rest
        rcases reindexing_smooth_corner_round_invariance.1 v (L₁' ++ rest) with ⟨hS1, hI1, hV1, hR1⟩
        rcases ih (rest ++ [v]) with ⟨hS2, hI2, hV2, hR2⟩
        have ha1 : (v :: L₁') ++ rest = v :: (L₁' ++ rest) := List.cons_append
        have ha2 : (L₁' ++ rest) ++ [v] = L₁' ++ (rest ++ [v]) := List.append_assoc _ _ _
        have ha3 : (rest ++ [v]) ++ L₁' = rest ++ (v :: L₁') := by simp [List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ha1, hS1, ha2, hS2, ha3]
        · rw [ha1, hI1, ha2, hI2, ha3]
        · intro ε; rw [ha1, hV1 ε, ha2, hV2 ε, ha3]
        · intro ε; rw [ha1, hR1 ε, ha2, hR2 ε, ha3]
  have hExpandIso : ∀ (W₁ W₂ : List R3),
      IsSimplePoly W₁ → IsSimplePoly W₂ → ElementaryTriangleExpand W₁ W₂ →
      ∀ (ε_a ε_b : ℝ), ValidRoundingRadius W₁ ε_a → ValidRoundingRadius W₂ ε_b →
      SmoothlyAmbIsotopicSet
        (Set.range (smoothCornerRound W₁ ε_a))
        (Set.range (smoothCornerRound W₂ ε_b)) := by
    intro W₁ W₂ hSW₁ hSW₂ ⟨L₁, A, B, C, L₂, hW₁, hW₂, hNonCol, hEmpty⟩ ε_a ε_b hVa hVb
    let R : List R3 := L₂ ++ L₁
    have hW₁_rot : W₁ = L₁ ++ (A :: C :: L₂) := by simp [hW₁, List.append_assoc]
    have hW₂_rot : W₂ = L₁ ++ (A :: B :: C :: L₂) := by simp [hW₂, List.append_assoc]
    have hACR_eq : (A :: C :: L₂) ++ L₁ = A :: C :: R := by simp [R]
    have hABCR_eq : (A :: B :: C :: L₂) ++ L₁ = A :: B :: C :: R := by simp [R]
    rcases hRot L₁ (A :: C :: L₂) with ⟨hS_rot1, hI_rot1, hV_rot1, hR_rot1⟩
    rcases hRot L₁ (A :: B :: C :: L₂) with ⟨_, _, hV_rot2, hR_rot2⟩
    have hSimp_ACR : IsSimplePoly (A :: C :: R) := by
      rw [← hACR_eq, ← hS_rot1, ← hW₁_rot]
      exact hSW₁
    have hImg_ACR : plPolyImage (A :: C :: R) = plPolyImage W₁ := by
      rw [← hACR_eq, ← hI_rot1, ← hW₁_rot]
    have hEmpty_ACR :
        plPolyImage (A :: C :: R) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [hImg_ACR]; exact hEmpty
    obtain ⟨ε₀, hε₀_pos, hε₀_le8, hVal_ACR, hFam_ABCR⟩ :=
      head_triangle_expand_uniform_valid_radius A B C R hSimp_ACR hNonCol hEmpty_ACR
    obtain ⟨Γ_sub, hΓ_sub_fam, hΓ_sub_0, hΓ_sub_1⟩ :=
      midpoint_subdivision_knot_family A C R ε₀ hSimp_ACR hε₀_pos hε₀_le8 hVal_ACR
    let M : R3 := (1 / 2 : ℝ) • (A + C)
    have hIso_sub : SmoothlyAmbIsotopicSet
        (Set.range (smoothCornerRound (A :: C :: R) ε₀))
        (Set.range (smoothCornerRound (A :: M :: C :: R) ε₀)) := by
      have h := hFamilyIso Γ_sub hΓ_sub_fam
      rwa [hΓ_sub_0, hΓ_sub_1] at h
    let B_fn : ℝ → R3 := fun t => (1 - symmStep t) • M + symmStep t • B
    let V_lin : ℝ → List R3 := fun t => A :: B_fn t :: C :: R
    have hLen_lin : ∀ t : ℝ, (V_lin t).length = R.length + 3 := fun _ => rfl
    have hB_sm : ContDiff ℝ (⊤ : ℕ∞) B_fn :=
      (((contDiff_const.sub hSymm_smooth).smul contDiff_const).add
        (hSymm_smooth.smul contDiff_const))
    have hVert_sm : ∀ i : Fin (R.length + 3),
        ContDiff ℝ (⊤ : ℕ∞) (fun t => (V_lin t)[i.val]'(by rw [hLen_lin t]; exact i.isLt)) := by
      rintro ⟨_ | _ | k, hk⟩
      · change ContDiff ℝ (⊤ : ℕ∞) (fun _ => A)
        exact contDiff_const
      · change ContDiff ℝ (⊤ : ℕ∞) B_fn
        exact hB_sm
      · have hk' : k < (C :: R).length := by simpa using hk
        have hfn : (fun t => (V_lin t)[k + 2]'(by rw [hLen_lin t]; exact hk)) =
            (fun _ => (C :: R)[k]'hk') := by
          funext t
          rfl
        rw [hfn]
        exact contDiff_const
    have hFam_lin : IsSmoothKnotFamily (fun t θ => smoothCornerRound (V_lin t) ε₀ θ) :=
      parametric_corner_round_knot_family (R.length + 3) V_lin (fun _ => ε₀) hLen_lin
        hVert_sm contDiff_const
        (fun _ => ⟨hε₀_pos, by linarith⟩)
        (fun t _ => (hFam_ABCR (symmStep t) (hSymm_bounds t)).1)
        (fun t _ => (hFam_ABCR (symmStep t) (hSymm_bounds t)).2)
    have hIso_lin : SmoothlyAmbIsotopicSet
        (Set.range (smoothCornerRound (A :: M :: C :: R) ε₀))
        (Set.range (smoothCornerRound (A :: B :: C :: R) ε₀)) := by
      have h := hFamilyIso _ hFam_lin
      have hB0 : B_fn 0 = M := by dsimp [B_fn]; rw [hSymm_zero]; simp
      have hB1 : B_fn 1 = B := by dsimp [B_fn]; rw [hSymm_one]; simp
      dsimp only [V_lin] at h
      rwa [hB0, hB1] at h
    have hVal_W₁_0 : ValidRoundingRadius W₁ ε₀ := by
      rw [hW₁_rot, hV_rot1 ε₀, hACR_eq]
      exact hVal_ACR
    have hVal_ABCR_0 : ValidRoundingRadius (A :: B :: C :: R) ε₀ := by
      simpa using (hFam_ABCR 1 ⟨zero_le_one, le_rfl⟩).2
    have hVal_W₂_0 : ValidRoundingRadius W₂ ε₀ := by
      rw [hW₂_rot, hV_rot2 ε₀, hABCR_eq]
      exact hVal_ABCR_0
    have hRange_W₁ : Set.range (smoothCornerRound W₁ ε₀) =
        Set.range (smoothCornerRound (A :: C :: R) ε₀) := by
      rw [hW₁_rot, hR_rot1 ε₀, hACR_eq]
    have hRange_W₂ : Set.range (smoothCornerRound W₂ ε₀) =
        Set.range (smoothCornerRound (A :: B :: C :: R) ε₀) := by
      rw [hW₂_rot, hR_rot2 ε₀, hABCR_eq]
    have hIso_mid : SmoothlyAmbIsotopicSet
        (Set.range (smoothCornerRound W₁ ε₀))
        (Set.range (smoothCornerRound W₂ ε₀)) := by
      rw [hRange_W₁, hRange_W₂]
      exact hSmooth_trans hIso_sub hIso_lin
    exact hSmooth_trans (hRadiusIso W₁ hSW₁ ε_a ε₀ hVa hVal_W₁_0)
      (hSmooth_trans hIso_mid (hRadiusIso W₂ hSW₂ ε₀ ε_b hVal_W₂_0 hVb))
  have hStepIso : ∀ (W₁ W₂ : List R3), PLDeltaStep W₁ W₂ →
      ∀ (ε_a ε_b : ℝ), ValidRoundingRadius W₁ ε_a → ValidRoundingRadius W₂ ε_b →
      SmoothlyAmbIsotopicSet
        (Set.range (smoothCornerRound W₁ ε_a))
        (Set.range (smoothCornerRound W₂ ε_b)) := by
    rintro W₁ W₂ ⟨hSW₁, hSW₂, hStep⟩ ε_a ε_b hVa hVb
    rcases hStep with hCyc | hRev | hExpF | hExpB
    · rcases hCyc with ⟨v, vs, rfl, rfl⟩
      rcases reindexing_smooth_corner_round_invariance.1 v vs with ⟨_, _, hV_cyc, hR_cyc⟩
      rw [hR_cyc ε_a]
      exact hRadiusIso (vs ++ [v]) hSW₂ ε_a ε_b ((hV_cyc ε_a).mp hVa) hVb
    · rw [hRev] at hVb hSW₂ ⊢
      let ε_min : ℝ := min ε_a ε_b
      have hmin_pos : 0 < ε_min := lt_min hVa.2.1 hVb.2.1
      have hVa_min : ValidRoundingRadius W₁ ε_min :=
        hValid_mono W₁ ε_a ε_min hVa hmin_pos (min_le_left _ _)
      have hVb_min : ValidRoundingRadius W₁.reverse ε_min :=
        hValid_mono W₁.reverse ε_b ε_min hVb hmin_pos (min_le_right _ _)
      have hIso1 := hRadiusIso W₁ hSW₁ ε_a ε_min hVa hVa_min
      rw [reindexing_smooth_corner_round_invariance.2 W₁ ε_min hVa.1 hmin_pos hVa_min.2.2.1] at hIso1
      exact hSmooth_trans hIso1 (hRadiusIso W₁.reverse hSW₂ ε_min ε_b hVb_min hVb)
    · exact hExpandIso W₁ W₂ hSW₁ hSW₂ hExpF ε_a ε_b hVa hVb
    · exact hSmooth_symm (hExpandIso W₂ W₁ hSW₂ hSW₁ hExpB ε_b ε_a hVb hVa)
  have hEqv_ind : ∀ (X Y : List R3), Relation.EqvGen PLDeltaStep X Y →
      (X = Y) ∨
      (IsSimplePoly X ∧ IsSimplePoly Y ∧
        ∀ (ε_a ε_b : ℝ), ValidRoundingRadius X ε_a → ValidRoundingRadius Y ε_b →
          SmoothlyAmbIsotopicSet
            (Set.range (smoothCornerRound X ε_a))
            (Set.range (smoothCornerRound Y ε_b))) := by
    intro X Y hXY
    induction hXY with
    | rel x y hstep =>
        exact Or.inr ⟨hstep.1, hstep.2.1, hStepIso x y hstep⟩
    | refl x =>
        exact Or.inl rfl
    | symm x y _ ih =>
        rcases ih with rfl | ⟨hSx, hSy, hIso⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hSy, hSx, fun ε_a ε_b hVa hVb => hSmooth_symm (hIso ε_b ε_a hVb hVa)⟩
    | trans x y z _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨hSx, hSy, hIso1⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨_, hSz, hIso2⟩
          · exact Or.inr ⟨hSx, hSy, hIso1⟩
          · refine Or.inr ⟨hSx, hSz, fun ε_a ε_c hVa hVc => ?_⟩
            obtain ⟨ε_mid, hV_mid⟩ := hValid_exists y hSy
            exact hSmooth_trans (hIso1 ε_a ε_mid hVa hV_mid) (hIso2 ε_mid ε_c hV_mid hVc)
  rw [hK₁, hK₂]
  rcases hEqv_ind P₁.vertices P₂.vertices hDelta.2.2 with hEq | ⟨_, _, hIso⟩
  · have hSimp₁ : IsSimplePoly P₁.vertices :=
      ⟨P₁.three_le, fun s hs t ht h => hDelta.1 s t hs ht h⟩
    rw [← hEq] at hValid₂ ⊢
    exact hRadiusIso P₁.vertices hSimp₁ ε₁ ε₂ hValid₁ hValid₂
  · exact hIso ε₁ ε₂ hValid₁ hValid₂


theorem pl_curve_iff_segment_simple (V : List R3) (hLen : 3 ≤ V.length) :
    plPolyImage V = plEdgeUnion V ∧
    (IsSimplePoly V ↔ SegmentSimple V) ∧
    (SegmentSimple V →
      ∀ k : Fin V.length,
        Collinear ℝ ({
          V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
          V[k.val]'k.isLt,
          V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Set R3) →
        4 ≤ V.length ∧
        V[k.val]'k.isLt ∈ openSegment ℝ
          (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) :=
by
  let n : ℕ := V.length
  have hn_ge3 : 3 ≤ n := hLen
  have hn_pos : 0 < n := by omega
  have hn_ne : V.length ≠ 0 := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hGetEq : ∀ {a b : ℕ} (ha : a < V.length) (hb : b < V.length),
      a = b → V[a]'ha = V[b]'hb := by
    intro a b ha hb hab
    subst hab
    rfl
  have hSuccModInj : ∀ {i j : ℕ}, i < n → j < n → (i + 1) % n = (j + 1) % n → i = j := by
    intro i j hi hj hmod
    by_cases hi1 : i + 1 = n <;> by_cases hj1 : j + 1 = n
    · omega
    · have hlt : j + 1 < n := by omega
      rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt hlt] at hmod
      omega
    · have hlt : i + 1 < n := by omega
      rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt hlt] at hmod
      omega
    · have hlt_i : i + 1 < n := by omega
      have hlt_j : j + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] at hmod
      omega
  have hSuccModNe : ∀ {i : ℕ}, i < n → (i + 1) % n ≠ i := by
    intro i hi
    by_cases hi1 : i + 1 < n
    · rw [Nat.mod_eq_of_lt hi1]
      omega
    · have heq : i + 1 = n := by omega
      rw [heq, Nat.mod_self]
      omega
  have hAddTwoMod : ∀ (i : ℕ), ((i + 1) % n + 1) % n = (i + 2) % n := by
    intro i
    exact Nat.mod_add_mod (i + 1) n 1
  have hAddTwoModNe : ∀ {i : ℕ}, i < n → (i + 2) % n ≠ i := by
    intro i hi
    by_cases hi2 : i + 2 < n
    · rw [Nat.mod_eq_of_lt hi2]
      omega
    · have hdecomp : i + 2 = (i + 2 - n) + n := by omega
      have hlt : i + 2 - n < n := by omega
      rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      omega
  have hFloorUnit : ∀ (m : ℕ) (γ : ℝ), γ ∈ Set.Ico (0 : ℝ) 1 →
      Int.floor ((m : ℝ) + γ) = (m : ℤ) := by
    intro m γ hγ
    have h0 : Int.floor γ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hγ.1, by simpa using hγ.2⟩
    rw [Int.floor_natCast_add, h0, add_zero]
  have hCurveEval : ∀ (i : ℕ) (hi : i < n) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
      (i : ℝ) + α ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧
      plCurve V ((i : ℝ) + α) =
        (1 - α) • V[i]'hi + α • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro i hi α hα
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hi1_le : (i : ℝ) + 1 ≤ (n : ℝ) := by
      have : i + 1 ≤ n := by omega
      exact_mod_cast this
    have ht0 : 0 ≤ (i : ℝ) + α := by linarith [hα.1]
    have htn : (i : ℝ) + α < (n : ℝ) := by linarith [hα.2]
    refine ⟨⟨ht0, htn⟩, ?_⟩
    have hdiv0 : 0 ≤ ((i : ℝ) + α) / (n : ℝ) := div_nonneg ht0 (le_of_lt hn_rpos)
    have hdiv1 : ((i : ℝ) + α) / (n : ℝ) < 1 := (div_lt_one hn_rpos).mpr htn
    have hfloor_div : Int.floor (((i : ℝ) + α) / (n : ℝ)) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hdiv0, by simpa using hdiv1⟩
    let s : ℝ := ((i : ℝ) + α) - (n : ℝ) * (Int.floor (((i : ℝ) + α) / (n : ℝ)) : ℝ)
    have hs_eq : s = (i : ℝ) + α := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hfloor_s : Int.floor s = (i : ℤ) := by
      rw [hs_eq]
      exact hFloorUnit i α hα
    let k : ℕ := (Int.floor s).toNat
    have hk_eq : k = i := by
      dsimp only [k]
      rw [hfloor_s]
      exact Int.toNat_natCast i
    have hα_eq : s - (k : ℝ) = α := by
      rw [hs_eq, hk_eq]
      ring
    have hcurve_unfold : plCurve V ((i : ℝ) + α) =
        (1 - (s - (k : ℝ))) • V[k % n]'(Nat.mod_lt _ hn_pos) +
        (s - (k : ℝ)) • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      simp only [plCurve, hn_ne, ↓reduceDIte]
      rfl
    rw [hcurve_unfold]
    have hv0 : V[k % n]'(Nat.mod_lt _ hn_pos) = V[i]'hi := by
      apply hGetEq
      rw [hk_eq]
      exact Nat.mod_eq_of_lt hi
    have hv1 : V[(k + 1) % n]'(Nat.mod_lt _ hn_pos) = V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      apply hGetEq
      rw [hk_eq]
    rw [hα_eq, hv0, hv1]
  have hCurveNat : ∀ (i : ℕ) (hi : i < n),
      (i : ℝ) ∈ Set.Ico (0 : ℝ) (n : ℝ) ∧ plCurve V (i : ℝ) = V[i]'hi := by
    intro i hi
    have h := hCurveEval i hi 0 ⟨le_refl 0, zero_lt_one⟩
    simpa using h
  have hDecompIco : ∀ (t : ℝ), t ∈ Set.Ico (0 : ℝ) (n : ℝ) →
      ∃ (i : ℕ) (hi : i < n) (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 ∧ t = (i : ℝ) + α := by
    intro t ht
    let i : ℕ := (Int.floor t).toNat
    have hfloor0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht.1
    have hi_int : (i : ℤ) = Int.floor t := Int.toNat_of_nonneg hfloor0
    have hi_real : (i : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hi_int
    have hfloor_lt : Int.floor t < (n : ℤ) := by
      apply Int.floor_lt.mpr
      exact_mod_cast ht.2
    have hi : i < n := by omega
    let α : ℝ := t - (i : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      rw [hi_real]
      linarith [Int.floor_le t]
    have hα1 : α < 1 := by
      dsimp only [α]
      rw [hi_real]
      linarith [Int.lt_floor_add_one t]
    exact ⟨i, hi, α, ⟨hα0, hα1⟩, by dsimp only [α]; ring⟩
  let edgeOf : Fin n → Set R3 := fun i =>
    segment ℝ (V[i.val]'i.isLt) (V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))
  have hEdgeParam : ∀ (i : Fin n) {p : R3}, p ∈ edgeOf i →
      (∃ α ∈ Set.Ico (0 : ℝ) 1, plCurve V ((i.val : ℝ) + α) = p) ∨
      (p = V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos) ∧
        plCurve V (((i.val + 1) % n : ℕ) : ℝ) = p) := by
    intro i p hp
    dsimp only [edgeOf] at hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨α, hα, hEq⟩
    rcases lt_or_eq_of_le hα.2 with hlt | rfl
    · left
      refine ⟨α, ⟨hα.1, hlt⟩, ?_⟩
      rw [(hCurveEval i.val i.isLt α ⟨hα.1, hlt⟩).2]
      exact hEq
    · right
      have hp_eq : p = V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [← hEq]
        simp
      refine ⟨hp_eq, ?_⟩
      rw [hp_eq]
      exact (hCurveNat ((i.val + 1) % n) (Nat.mod_lt _ hn_pos)).2
  have hPolyEq : plPolyImage V = plEdgeUnion V := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, hi, α, hα, rfl⟩ := hDecompIco t ht
      rw [plEdgeUnion, Set.mem_iUnion]
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [segment_eq_image]
      refine ⟨α, ⟨hα.1, le_of_lt hα.2⟩, ?_⟩
      exact ((hCurveEval i hi α hα).2).symm
    · intro hy
      rw [plEdgeUnion, Set.mem_iUnion] at hy
      rcases hy with ⟨i, hyi⟩
      rcases hEdgeParam i hyi with ⟨α, hα, hEq⟩ | ⟨_, hEq⟩
      · exact ⟨(i.val : ℝ) + α, (hCurveEval i.val i.isLt α hα).1, hEq⟩
      · exact ⟨(((i.val + 1) % n : ℕ) : ℝ),
          (hCurveNat ((i.val + 1) % n) (Nat.mod_lt _ hn_pos)).1, hEq⟩
  have hFwd : IsSimplePoly V → SegmentSimple V := by
    intro hSimp
    have hInj := hSimp.2
    have hEdgeInter : ∀ (i j : Fin n) {p : R3}, p ∈ edgeOf i → p ∈ edgeOf j →
        i.val = j.val ∨
        ((i.val + 1) % n = j.val ∧ p = V[j.val]'j.isLt) ∨
        ((j.val + 1) % n = i.val ∧ p = V[i.val]'i.isLt) := by
      intro i j p hpi hpj
      rcases hEdgeParam i hpi with ⟨α, hα, hEqi⟩ | ⟨hp_vi, hCurve_vi⟩ <;>
        rcases hEdgeParam j hpj with ⟨β, hβ, hEqj⟩ | ⟨hp_vj, hCurve_vj⟩
      · left
        have hst : (i.val : ℝ) + α = (j.val : ℝ) + β :=
          hInj _ (hCurveEval i.val i.isLt α hα).1 _ (hCurveEval j.val j.isLt β hβ).1
            (hEqi.trans hEqj.symm)
        have hf := congrArg Int.floor hst
        rw [hFloorUnit i.val α hα, hFloorUnit j.val β hβ] at hf
        omega
      · right; right
        have hst : (i.val : ℝ) + α = (((j.val + 1) % n : ℕ) : ℝ) :=
          hInj _ (hCurveEval i.val i.isLt α hα).1 _
            (hCurveNat ((j.val + 1) % n) (Nat.mod_lt _ hn_pos)).1
            (hEqi.trans hCurve_vj.symm)
        have hf := congrArg Int.floor hst
        rw [hFloorUnit i.val α hα, Int.floor_natCast] at hf
        have hidx : (j.val + 1) % n = i.val := by omega
        exact ⟨hidx, hp_vj.trans (hGetEq _ _ hidx)⟩
      · right; left
        have hst : (((i.val + 1) % n : ℕ) : ℝ) = (j.val : ℝ) + β :=
          hInj _ (hCurveNat ((i.val + 1) % n) (Nat.mod_lt _ hn_pos)).1 _
            (hCurveEval j.val j.isLt β hβ).1
            (hCurve_vi.trans hEqj.symm)
        have hf := congrArg Int.floor hst
        rw [Int.floor_natCast, hFloorUnit j.val β hβ] at hf
        have hidx : (i.val + 1) % n = j.val := by omega
        exact ⟨hidx, hp_vi.trans (hGetEq _ _ hidx)⟩
      · left
        have hst : (((i.val + 1) % n : ℕ) : ℝ) = (((j.val + 1) % n : ℕ) : ℝ) :=
          hInj _ (hCurveNat ((i.val + 1) % n) (Nat.mod_lt _ hn_pos)).1 _
            (hCurveNat ((j.val + 1) % n) (Nat.mod_lt _ hn_pos)).1
            (hCurve_vi.trans hCurve_vj.symm)
        have hmod : (i.val + 1) % n = (j.val + 1) % n := Nat.cast_inj.mp hst
        exact hSuccModInj i.isLt j.isLt hmod
    refine ⟨hLen, ?_, ?_, ?_⟩
    · intro i hEqV
      have hCurveEq : plCurve V (i.val : ℝ) = plCurve V (((i.val + 1) % n : ℕ) : ℝ) := by
        rw [(hCurveNat i.val i.isLt).2,
            (hCurveNat ((i.val + 1) % n) (Nat.mod_lt _ hn_pos)).2]
        exact hEqV
      have hst := hInj _ (hCurveNat i.val i.isLt).1 _
        (hCurveNat ((i.val + 1) % n) (Nat.mod_lt _ hn_pos)).1 hCurveEq
      have hidx : i.val = (i.val + 1) % n := Nat.cast_inj.mp hst
      exact hSuccModNe i.isLt hidx.symm
    · intro i p hp
      let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
      have hv2 : V[(i.val + 2) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) :=
        hGetEq _ _ (hAddTwoMod i.val).symm
      have hpj : p ∈ edgeOf j := by
        dsimp only [edgeOf]
        rw [← hv2]
        exact hp.2
      rcases hEdgeInter i j hp.1 hpj with hij | ⟨_, hp_eq⟩ | ⟨hji1, _⟩
      · exact False.elim (hSuccModNe i.isLt hij.symm)
      · exact Set.mem_singleton_iff.mpr hp_eq
      · dsimp only [j] at hji1
        rw [hAddTwoMod i.val] at hji1
        exact False.elim (hAddTwoModNe i.isLt hji1)
    · intro i j hij hij1 hji1
      rw [Set.disjoint_left]
      intro p hpi hpj
      rcases hEdgeInter i j hpi hpj with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact hij h1
      · exact hij1 h2
      · exact hji1 h3
  have hRev : SegmentSimple V → IsSimplePoly V := by
    rintro ⟨_, hNeq, hAdj, hDisj⟩
    refine ⟨hLen, ?_⟩
    intro s hs t ht hEq
    obtain ⟨i, hi, α, hα, rfl⟩ := hDecompIco s hs
    obtain ⟨j, hj, β, hβ, rfl⟩ := hDecompIco t ht
    let fi : Fin n := ⟨i, hi⟩
    let fj : Fin n := ⟨j, hj⟩
    let p : R3 := plCurve V ((i : ℝ) + α)
    have hpi_eq : p = (1 - α) • V[i]'hi + α • V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) :=
      (hCurveEval i hi α hα).2
    have hpj_eq : p = (1 - β) • V[j]'hj + β • V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) :=
      hEq.trans (hCurveEval j hj β hβ).2
    have hpi : p ∈ edgeOf fi := by
      dsimp only [edgeOf]
      rw [segment_eq_image]
      exact ⟨α, ⟨hα.1, le_of_lt hα.2⟩, hpi_eq.symm⟩
    have hpj : p ∈ edgeOf fj := by
      dsimp only [edgeOf]
      rw [segment_eq_image]
      exact ⟨β, ⟨hβ.1, le_of_lt hβ.2⟩, hpj_eq.symm⟩
    have hNotRight : ∀ (m : Fin n) (γ : ℝ), γ ∈ Set.Ico (0 : ℝ) 1 →
        (1 - γ) • V[m.val]'m.isLt + γ • V[(m.val + 1) % n]'(Nat.mod_lt _ hn_pos) ≠
          V[(m.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      intro m γ hγ hEqR
      let a := V[m.val]'m.isLt
      let b := V[(m.val + 1) % n]'(Nat.mod_lt _ hn_pos)
      have hsmul : (1 - γ) • (a - b) = 0 := by
        calc (1 - γ) • (a - b)
            = (1 - γ) • a - (1 - γ) • b := smul_sub (1 - γ) a b
          _ = (1 - γ) • a - (b - γ • b) := by rw [sub_smul 1 γ b, one_smul]
          _ = ((1 - γ) • a + γ • b) - b := by abel
          _ = b - b := by rw [hEqR]
          _ = 0 := sub_self b
      rcases smul_eq_zero.mp hsmul with hγ1 | hdiff
      · linarith [hγ.2]
      · exact hNeq m (sub_eq_zero.mp hdiff)
    by_cases hij : i = j
    · subst hij
      let a := V[i]'hi
      let b := V[(i + 1) % n]'(Nat.mod_lt _ hn_pos)
      have hab : (1 - α) • a + α • b = (1 - β) • a + β • b := hpi_eq.symm.trans hpj_eq
      have hsmul : (α - β) • (b - a) = 0 := by
        calc (α - β) • (b - a)
            = α • (b - a) - β • (b - a) := sub_smul α β (b - a)
          _ = (α • b - α • a) - (β • b - β • a) := by rw [smul_sub, smul_sub]
          _ = ((a - α • a) + α • b) - ((a - β • a) + β • b) := by abel
          _ = ((1 - α) • a + α • b) - ((1 - β) • a + β • b) := by
                rw [sub_smul 1 α a, sub_smul 1 β a, one_smul]
          _ = 0 := sub_eq_zero.mpr hab
      rcases smul_eq_zero.mp hsmul with hαβ | hba
      · have : α = β := sub_eq_zero.mp hαβ
        rw [this]
      · exact False.elim (hNeq fi (sub_eq_zero.mp hba).symm)
    · by_cases hij1 : (i + 1) % n = j
      · have hv1 : V[j]'hj = V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) :=
          hGetEq _ _ hij1.symm
        have hv2 : V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) =
            V[(i + 2) % n]'(Nat.mod_lt _ hn_pos) := by
          apply hGetEq
          rw [← hij1]
          exact hAddTwoMod i
        have hpj_adj : p ∈ segment ℝ
            (V[(i + 1) % n]'(Nat.mod_lt _ hn_pos))
            (V[(i + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
          rw [← hv1, ← hv2]
          exact hpj
        have hp_mid : p = V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) :=
          Set.mem_singleton_iff.mp (hAdj fi ⟨hpi, hpj_adj⟩)
        exact False.elim (hNotRight fi α hα (hpi_eq.symm.trans hp_mid))
      · by_cases hji1 : (j + 1) % n = i
        · have hv1 : V[i]'hi = V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) :=
            hGetEq _ _ hji1.symm
          have hv2 : V[(i + 1) % n]'(Nat.mod_lt _ hn_pos) =
              V[(j + 2) % n]'(Nat.mod_lt _ hn_pos) := by
            apply hGetEq
            rw [← hji1]
            exact hAddTwoMod j
          have hpi_adj : p ∈ segment ℝ
              (V[(j + 1) % n]'(Nat.mod_lt _ hn_pos))
              (V[(j + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
            rw [← hv1, ← hv2]
            exact hpi
          have hp_mid : p = V[(j + 1) % n]'(Nat.mod_lt _ hn_pos) :=
            Set.mem_singleton_iff.mp (hAdj fj ⟨hpj, hpi_adj⟩)
          exact False.elim (hNotRight fj β hβ (hpj_eq.symm.trans hp_mid))
        · exact False.elim (Set.disjoint_left.mp (hDisj fi fj hij hij1 hji1) hpi hpj)
  have hColImp : SegmentSimple V →
      ∀ k : Fin V.length,
        Collinear ℝ ({
          V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
          V[k.val]'k.isLt,
          V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Set R3) →
        4 ≤ V.length ∧
        V[k.val]'k.isLt ∈ openSegment ℝ
          (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    rintro ⟨_, hNeq, hAdj, _⟩ k hCol
    let iprev : ℕ := (k.val + n - 1) % n
    have hiprev : iprev < n := Nat.mod_lt _ hn_pos
    let fprev : Fin n := ⟨iprev, hiprev⟩
    let inext : ℕ := (k.val + 1) % n
    have hinext : inext < n := Nat.mod_lt _ hn_pos
    let X : R3 := V[iprev]'hiprev
    let Y : R3 := V[k.val]'k.isLt
    let Z : R3 := V[inext]'hinext
    have hPrev1 : (iprev + 1) % n = k.val := by
      dsimp only [iprev]
      have h1 : k.val + n - 1 + 1 = k.val + n := by
        have := k.isLt
        omega
      rw [Nat.mod_add_mod, h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt k.isLt
    have hPrev2 : (iprev + 2) % n = inext := by
      dsimp only [iprev, inext]
      have h2 : k.val + n - 1 + 2 = (k.val + 1) + n := by
        have := k.isLt
        omega
      rw [Nat.mod_add_mod, h2, Nat.add_mod_right]
    have hVprev1 : V[(iprev + 1) % n]'(Nat.mod_lt _ hn_pos) = Y :=
      hGetEq _ _ hPrev1
    have hVprev2 : V[(iprev + 2) % n]'(Nat.mod_lt _ hn_pos) = Z :=
      hGetEq _ _ hPrev2
    have hXY : X ≠ Y := by
      have h := hNeq fprev
      dsimp only [fprev] at h
      rw [hVprev1] at h
      exact h
    have hYZ : Y ≠ Z := hNeq k
    have hAdjXYZ : segment ℝ X Y ∩ segment ℝ Y Z ⊆ {Y} := by
      have h := hAdj fprev
      dsimp only [fprev] at h
      rw [hVprev1, hVprev2] at h
      exact h
    have hY_mem : Y ∈ ({X, Y, Z} : Set R3) := by simp
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem hY_mem).mp hCol
    obtain ⟨rX, hrX_eq⟩ := hv X (by simp)
    obtain ⟨rZ, hrZ_eq⟩ := hv Z (by simp)
    rw [vadd_eq_add] at hrX_eq hrZ_eq
    have hXY_vec : X - Y = rX • v := by
      rw [hrX_eq]
      abel
    have hZY_vec : Z - Y = rZ • v := by
      rw [hrZ_eq]
      abel
    have hrX_ne : rX ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hXY_vec
      exact hXY (sub_eq_zero.mp hXY_vec)
    have hrZ_ne : rZ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hZY_vec
      exact hYZ.symm (sub_eq_zero.mp hZY_vec)
    let c : ℝ := rZ / rX
    have hc_ne : c ≠ 0 := div_ne_zero hrZ_ne hrX_ne
    have hc_vec : Z - Y = c • (X - Y) := by
      rw [hXY_vec, hZY_vec, ← mul_smul, div_mul_cancel₀ _ hrX_ne]
    have hNotPos : ¬ (0 < c) := by
      intro hc_pos
      rcases le_or_gt c 1 with hc_le | hc_gt
      · have hZ_comb : (1 - c) • Y + c • X = Z := by
          calc (1 - c) • Y + c • X
              = (Y - c • Y) + c • X := by rw [sub_smul 1 c Y, one_smul]
            _ = Y + (c • X - c • Y) := by abel
            _ = Y + c • (X - Y) := by rw [smul_sub]
            _ = Y + (Z - Y) := by rw [← hc_vec]
            _ = Z := add_sub_cancel Y Z
        have hZ_segXY : Z ∈ segment ℝ X Y := by
          rw [segment_symm ℝ X Y, segment_eq_image]
          exact ⟨c, ⟨le_of_lt hc_pos, hc_le⟩, hZ_comb⟩
        have hZ_segYZ : Z ∈ segment ℝ Y Z := right_mem_segment ℝ Y Z
        have hZY_eq : Z = Y := Set.mem_singleton_iff.mp (hAdjXYZ ⟨hZ_segXY, hZ_segYZ⟩)
        exact hYZ hZY_eq.symm
      · let d : ℝ := c⁻¹
        have hd_pos : 0 < d := inv_pos.mpr hc_pos
        have hd_lt1 : d < 1 := inv_lt_one_of_one_lt₀ hc_gt
        have hd_vec : X - Y = d • (Z - Y) := by
          rw [hc_vec, ← mul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        have hX_comb : (1 - d) • Y + d • Z = X := by
          calc (1 - d) • Y + d • Z
              = (Y - d • Y) + d • Z := by rw [sub_smul 1 d Y, one_smul]
            _ = Y + (d • Z - d • Y) := by abel
            _ = Y + d • (Z - Y) := by rw [smul_sub]
            _ = Y + (X - Y) := by rw [← hd_vec]
            _ = X := add_sub_cancel Y X
        have hX_segYZ : X ∈ segment ℝ Y Z := by
          rw [segment_eq_image]
          exact ⟨d, ⟨le_of_lt hd_pos, le_of_lt hd_lt1⟩, hX_comb⟩
        have hX_segXY : X ∈ segment ℝ X Y := left_mem_segment ℝ X Y
        have hXY_eq : X = Y := Set.mem_singleton_iff.mp (hAdjXYZ ⟨hX_segXY, hX_segYZ⟩)
        exact hXY hXY_eq
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hNotPos) hc_ne
    have h1c_pos : 0 < 1 - c := by linarith
    have h1c_ne : 1 - c ≠ 0 := ne_of_gt h1c_pos
    let θ : ℝ := (1 - c)⁻¹
    have hθ_pos : 0 < θ := inv_pos.mpr h1c_pos
    have hθ_lt1 : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hZ_expr : Z = (1 - c) • Y + c • X := by
      calc Z = Y + (Z - Y) := (add_sub_cancel Y Z).symm
        _ = Y + c • (X - Y) := by rw [hc_vec]
        _ = Y + (c • X - c • Y) := by rw [smul_sub]
        _ = (Y - c • Y) + c • X := by abel
        _ = (1 - c) • Y + c • X := by rw [sub_smul 1 c Y, one_smul]
    have h1_sub_θ : 1 - θ + θ * c = 0 := by
      dsimp only [θ]
      field_simp [h1c_ne]
      ring
    have hY_comb : (1 - θ) • X + θ • Z = Y := by
      calc (1 - θ) • X + θ • Z
          = (1 - θ) • X + θ • ((1 - c) • Y + c • X) := by rw [hZ_expr]
        _ = (1 - θ) • X + (θ • (1 - c) • Y + θ • c • X) := by rw [smul_add]
        _ = ((1 - θ) • X + (θ * c) • X) + (θ * (1 - c)) • Y := by
              rw [← mul_smul θ (1 - c) Y, ← mul_smul θ c X]
              abel
        _ = (1 - θ + θ * c) • X + (θ * (1 - c)) • Y := by rw [← add_smul]
        _ = (0 : ℝ) • X + (1 : ℝ) • Y := by
              rw [h1_sub_θ]
              have hθ1c : θ * (1 - c) = 1 := inv_mul_cancel₀ h1c_ne
              rw [hθ1c]
        _ = Y := by rw [zero_smul, one_smul, zero_add]
    have hY_open : Y ∈ openSegment ℝ X Z := by
      rw [openSegment_eq_image]
      exact ⟨θ, ⟨hθ_pos, hθ_lt1⟩, hY_comb⟩
    have hLen4 : 4 ≤ V.length := by
      by_contra hNot4
      have hn3 : n = 3 := by omega
      have hk2_eq : (k.val + 2) % n = iprev := by
        dsimp only [iprev]
        have hkeq : k.val + 2 = k.val + n - 1 := by omega
        rw [hkeq]
      have hVk2 : V[(k.val + 2) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = X :=
        hGetEq _ _ hk2_eq
      have hAdjk : segment ℝ Y Z ∩ segment ℝ Z X ⊆ {Z} := by
        have h := hAdj k
        rw [hVk2] at h
        exact h
      have hY_segYZ : Y ∈ segment ℝ Y Z := left_mem_segment ℝ Y Z
      have hY_segZX : Y ∈ segment ℝ Z X := by
        rw [segment_symm ℝ Z X]
        exact openSegment_subset_segment ℝ X Z hY_open
      have hYZ_eq : Y = Z := Set.mem_singleton_iff.mp (hAdjk ⟨hY_segYZ, hY_segZX⟩)
      exact hYZ hYZ_eq
    exact ⟨hLen4, hY_open⟩
  exact ⟨hPolyEq, ⟨hFwd, hRev⟩, hColImp⟩


theorem pl_cyclic_and_reverse_delta_equiv (V : List R3) (hSimple : IsSimplePoly V) :
    (IsSimplePoly V.reverse ∧
      plPolyImage V.reverse = plPolyImage V ∧
      Relation.EqvGen PLDeltaStep V V.reverse) ∧
    (∀ k : ℕ, k ≤ V.length →
      (V.drop k ++ V.take k).length = V.length ∧
      (∀ j : Fin (V.drop k ++ V.take k).length,
        (V.drop k ++ V.take k)[j.val]'j.isLt =
          V[(k + j.val) % V.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hSimple.1))) ∧
      IsSimplePoly (V.drop k ++ V.take k) ∧
      plPolyImage (V.drop k ++ V.take k) = plPolyImage V ∧
      Relation.EqvGen PLDeltaStep V (V.drop k ++ V.take k)) :=
by
  have hGetEq : ∀ {L : List R3} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha hb rfl
    rfl
  have hPlCurveUnit : ∀ (U : List R3) (hn : U.length ≠ 0) (m : ℕ) (hm : m < U.length)
      (t : ℝ), (m : ℝ) ≤ t → t < (m : ℝ) + 1 →
      plCurve U t =
        (1 - (t - (m : ℝ))) • U[m]'hm +
          (t - (m : ℝ)) • U[(m + 1) % U.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) := by
    intro U hn m hm t hlo hhi
    have hn_pos : 0 < U.length := Nat.pos_of_ne_zero hn
    have hn_rpos : (0 : ℝ) < (U.length : ℝ) := Nat.cast_pos.mpr hn_pos
    have hm_succ : (m : ℝ) + 1 ≤ (U.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hm
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) hlo
    have htn : t < (U.length : ℝ) := lt_of_lt_of_le hhi hm_succ
    have hdiv0 : 0 ≤ t / (U.length : ℝ) := div_nonneg ht0 (le_of_lt hn_rpos)
    have hdiv1 : t / (U.length : ℝ) < 1 := (div_lt_one hn_rpos).mpr htn
    have hfl_div : Int.floor (t / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨hdiv0, hdiv1⟩
    let s : ℝ := t - (U.length : ℝ) * (Int.floor (t / (U.length : ℝ)) : ℝ)
    let k : ℕ := (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    have hcurve_def : plCurve U t =
        (1 - α) • U[k % U.length]'(Nat.mod_lt _ hn_pos) +
          α • U[(k + 1) % U.length]'(Nat.mod_lt _ hn_pos) := by
      simp only [plCurve, hn, ↓reduceDIte]
      rfl
    have hs : s = t := by
      dsimp only [s]
      rw [hfl_div]
      ring
    have hfl_t : Int.floor t = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hlo, hhi⟩
    have hk : k = m := by
      dsimp only [k]
      rw [hs, hfl_t]
      exact Int.toNat_natCast m
    have hα : α = t - (m : ℝ) := by
      dsimp only [α]
      rw [hs, hk]
    have hv1 : U[k % U.length]'(Nat.mod_lt _ hn_pos) = U[m]'hm := by
      apply hGetEq
      rw [hk]
      exact Nat.mod_eq_of_lt hm
    have hv2 : U[(k + 1) % U.length]'(Nat.mod_lt _ hn_pos) =
        U[(m + 1) % U.length]'(Nat.mod_lt _ hn_pos) := by
      apply hGetEq
      rw [hk]
    rw [hcurve_def, hα, hv1, hv2]
  have hPlCurveNat : ∀ (U : List R3) (hn : U.length ≠ 0) (m : ℕ) (hm : m < U.length),
      plCurve U (m : ℝ) = U[m]'hm := by
    intro U hn m hm
    rw [hPlCurveUnit U hn m hm (m : ℝ) (le_refl _) (by linarith)]
    simp only [sub_self, sub_zero, one_smul, zero_smul, add_zero]
  have hReparam : ∀ (U W : List R3) (hLen : W.length = U.length) (hSimpU : IsSimplePoly U)
      (f g : ℝ → ℝ)
      (hf_mem : ∀ t ∈ Set.Ico (0 : ℝ) (U.length : ℝ), f t ∈ Set.Ico (0 : ℝ) (U.length : ℝ))
      (hg_mem : ∀ u ∈ Set.Ico (0 : ℝ) (U.length : ℝ), g u ∈ Set.Ico (0 : ℝ) (U.length : ℝ))
      (hgf : ∀ t ∈ Set.Ico (0 : ℝ) (U.length : ℝ), g (f t) = t)
      (hfg : ∀ u ∈ Set.Ico (0 : ℝ) (U.length : ℝ), f (g u) = u)
      (hCurve : ∀ t ∈ Set.Ico (0 : ℝ) (U.length : ℝ), plCurve W t = plCurve U (f t)),
      IsSimplePoly W ∧ plPolyImage W = plPolyImage U := by
    intro U W hLen hSimpU f g hf_mem hg_mem hgf hfg hCurve
    refine ⟨⟨by rw [hLen]; exact hSimpU.1, ?_⟩, ?_⟩
    · intro s hs t ht hEq
      rw [hLen] at hs ht
      rw [hCurve s hs, hCurve t ht] at hEq
      have hf_eq : f s = f t := hSimpU.2 (f s) (hf_mem s hs) (f t) (hf_mem t ht) hEq
      calc s = g (f s) := (hgf s hs).symm
        _ = g (f t) := congrArg g hf_eq
        _ = t := hgf t ht
    · simp only [plPolyImage, hLen]
      apply Set.Subset.antisymm
      · rintro y ⟨t, ht, rfl⟩
        exact ⟨f t, hf_mem t ht, (hCurve t ht).symm⟩
      · rintro y ⟨u, hu, rfl⟩
        refine ⟨g u, hg_mem u hu, ?_⟩
        rw [hCurve (g u) (hg_mem u hu), hfg u hu]
  have hPart1 : IsSimplePoly V.reverse ∧
      plPolyImage V.reverse = plPolyImage V ∧
      Relation.EqvGen PLDeltaStep V V.reverse := by
    let n : ℕ := V.length
    have hn3 : 3 ≤ n := hSimple.1
    have hn_pos : 0 < n := by omega
    have hn_ne : V.length ≠ 0 := by omega
    have hn_r3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hLenRev : V.reverse.length = V.length := List.length_reverse
    have hn_rev_ne : V.reverse.length ≠ 0 := by rw [hLenRev]; exact hn_ne
    let τ : ℝ → ℝ := fun t => if t ≤ (n : ℝ) - 1 then (n : ℝ) - 1 - t else 2 * (n : ℝ) - 1 - t
    have hτ_mem : ∀ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ), τ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
      rintro t ⟨ht0, htn⟩
      change 0 ≤ τ t ∧ τ t < (n : ℝ)
      change t < (n : ℝ) at htn
      dsimp only [τ]
      split_ifs with h
      · constructor <;> linarith
      · constructor <;> linarith
    have hτ_inv : ∀ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ), τ (τ t) = t := by
      rintro t ⟨ht0, htn⟩
      change t < (n : ℝ) at htn
      by_cases h : t ≤ (n : ℝ) - 1
      · have hτ1 : τ t = (n : ℝ) - 1 - t := by simp only [τ, h, ↓reduceIte]
        have h2 : (n : ℝ) - 1 - t ≤ (n : ℝ) - 1 := by linarith
        rw [hτ1]
        simp only [τ, h2, ↓reduceIte]
        ring
      · have hτ1 : τ t = 2 * (n : ℝ) - 1 - t := by simp only [τ, h, ↓reduceIte]
        have h2 : ¬ (2 * (n : ℝ) - 1 - t ≤ (n : ℝ) - 1) := by linarith
        rw [hτ1]
        simp only [τ, h2, ↓reduceIte]
        ring
    have hτ_curve : ∀ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ), plCurve V.reverse t = plCurve V (τ t) := by
      rintro t ⟨ht0, htn⟩
      change t < (n : ℝ) at htn
      let m : ℕ := (Int.floor t).toNat
      have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
      have hfl_lt : Int.floor t < (n : ℤ) := Int.floor_lt.mpr htn
      have hm_int : (m : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
      have hm : m < n := by omega
      have hm_rev : m < V.reverse.length := by rw [hLenRev]; exact hm
      have hm_real : (m : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hm_int
      have hlo : (m : ℝ) ≤ t := by rw [hm_real]; exact Int.floor_le t
      have hhi : t < (m : ℝ) + 1 := by rw [hm_real]; exact Int.lt_floor_add_one t
      let α : ℝ := t - (m : ℝ)
      have hα0 : 0 ≤ α := by dsimp only [α]; linarith
      have hα1 : α < 1 := by dsimp only [α]; linarith
      rw [hPlCurveUnit V.reverse hn_rev_ne m hm_rev t hlo hhi]
      change (1 - α) • V.reverse[m]'hm_rev +
        α • V.reverse[(m + 1) % V.reverse.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_rev_ne)) =
        plCurve V (τ t)
      by_cases hα_zero : α = 0
      · have ht_m : t = (m : ℝ) := by dsimp only [α] at hα_zero; linarith
        have hm_le_n : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
        have ht_le : t ≤ (n : ℝ) - 1 := by linarith
        let j : ℕ := n - 1 - m
        have hj : j < V.length := by change j < n; omega
        have hj_sum : j + m + 1 = n := by omega
        have hj_sum_r : (j : ℝ) + (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hj_sum
        have hτ_eq : τ t = (j : ℝ) := by
          simp only [τ, ht_le, ↓reduceIte]
          linarith
        rw [hα_zero, sub_zero, one_smul, zero_smul, add_zero, hτ_eq, hPlCurveNat V hn_ne j hj]
        rw [List.getElem_reverse]
      · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
        by_cases hm1 : m + 1 < n
        · have hm2_nat : m + 2 ≤ n := by omega
          have hm2_r : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hm2_nat
          have ht_le : t ≤ (n : ℝ) - 1 := by linarith
          let j : ℕ := n - 2 - m
          have hj : j < V.length := by change j < n; omega
          have hj1 : j + 1 < V.length := by change j + 1 < n; omega
          have hj_sum : j + m + 2 = n := by omega
          have hj_sum_r : (j : ℝ) + (m : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hj_sum
          have hτ_val : τ t = (j : ℝ) + (1 - α) := by
            simp only [τ, α, ht_le, ↓reduceIte]
            linarith
          have hτ_lo : (j : ℝ) ≤ τ t := by linarith
          have hτ_hi : τ t < (j : ℝ) + 1 := by linarith
          rw [hPlCurveUnit V hn_ne j hj (τ t) hτ_lo hτ_hi]
          have hdiff1 : τ t - (j : ℝ) = 1 - α := by linarith
          have hdiff2 : 1 - (τ t - (j : ℝ)) = α := by linarith
          rw [hdiff2, hdiff1]
          have hm1_rev : m + 1 < V.reverse.length := by rw [hLenRev]; exact hm1
          have hL1 : V.reverse[m]'hm_rev = V[j + 1]'hj1 := by
            rw [List.getElem_reverse]
            apply hGetEq
            omega
          have hL2 : V.reverse[(m + 1) % V.reverse.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_rev_ne)) =
              V[j]'hj := by
            have hmod_rev : (m + 1) % V.reverse.length = m + 1 := Nat.mod_eq_of_lt hm1_rev
            rw [hGetEq _ hm1_rev hmod_rev, List.getElem_reverse]
            apply hGetEq
            omega
          have hR2 : V[(j + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = V[j + 1]'hj1 :=
            hGetEq _ hj1 (Nat.mod_eq_of_lt hj1)
          rw [hL1, hL2, hR2, add_comm]
        · have hm_eq : m + 1 = n := by omega
          have hm_eq_r : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hm_eq
          have ht_nle : ¬ (t ≤ (n : ℝ) - 1) := by dsimp only [α] at hα_pos; linarith
          have hτ_val : τ t = (m : ℝ) + (1 - α) := by
            simp only [τ, α, ht_nle, ↓reduceIte]
            linarith
          have hτ_lo : (m : ℝ) ≤ τ t := by linarith
          have hτ_hi : τ t < (m : ℝ) + 1 := by linarith
          have hm_V : m < V.length := hm
          rw [hPlCurveUnit V hn_ne m hm_V (τ t) hτ_lo hτ_hi]
          have hdiff1 : τ t - (m : ℝ) = 1 - α := by linarith
          have hdiff2 : 1 - (τ t - (m : ℝ)) = α := by linarith
          rw [hdiff2, hdiff1]
          have h0_rev : 0 < V.reverse.length := by rw [hLenRev]; exact hn_pos
          have hL1 : V.reverse[m]'hm_rev = V[0]'hn_pos := by
            rw [List.getElem_reverse]
            apply hGetEq
            omega
          have hL2 : V.reverse[(m + 1) % V.reverse.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_rev_ne)) =
              V[m]'hm_V := by
            have hmod_rev : (m + 1) % V.reverse.length = 0 := by
              rw [hLenRev, hm_eq, Nat.mod_self]
            rw [hGetEq _ h0_rev hmod_rev, List.getElem_reverse]
            apply hGetEq
            omega
          have hR2 : V[(m + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = V[0]'hn_pos := by
            apply hGetEq
            change (m + 1) % n = 0
            rw [hm_eq, Nat.mod_self]
          rw [hL1, hL2, hR2, add_comm]
    obtain ⟨hSimpRev, hImgRev⟩ := hReparam V V.reverse hLenRev hSimple τ τ hτ_mem hτ_mem hτ_inv hτ_inv hτ_curve
    have hStepRev : PLDeltaStep V V.reverse := ⟨hSimple, hSimpRev, Or.inr (Or.inl rfl)⟩
    exact ⟨hSimpRev, hImgRev, Relation.EqvGen.rel _ _ hStepRev⟩
  have hSingleShift : ∀ (v : R3) (vs : List R3), IsSimplePoly (v :: vs) →
      IsSimplePoly (vs ++ [v]) ∧
      plPolyImage (vs ++ [v]) = plPolyImage (v :: vs) ∧
      PLDeltaStep (v :: vs) (vs ++ [v]) := by
    intro v vs hSimp
    let m : ℕ := vs.length
    have hLen1 : (v :: vs).length = m + 1 := rfl
    have hLen2 : (vs ++ [v]).length = m + 1 := by simp [m]
    have hLenEq : (vs ++ [v]).length = (v :: vs).length := by rw [hLen2, hLen1]
    have hm3 : 3 ≤ m + 1 := hSimp.1
    have hn_ne1 : (v :: vs).length ≠ 0 := by rw [hLen1]; omega
    have hn_ne2 : (vs ++ [v]).length ≠ 0 := by rw [hLen2]; omega
    have hLen1_r : ((v :: vs).length : ℝ) = (m : ℝ) + 1 := by rw [hLen1]; push_cast; ring
    have hShiftVert : ∀ (r : ℕ) (hr2 : r < (vs ++ [v]).length),
        (vs ++ [v])[r]'hr2 =
          (v :: vs)[(r + 1) % (v :: vs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne1)) := by
      intro r hr2
      by_cases hrm : r < m
      · have hr_vs : r < vs.length := hrm
        rw [List.getElem_append_left hr_vs]
        have hr1_lt : r + 1 < (v :: vs).length := by rw [hLen1]; omega
        rw [hGetEq _ hr1_lt (Nat.mod_eq_of_lt hr1_lt)]
        simp
      · have hr_eq : r = m := by rw [hLen2] at hr2; omega
        have hge : vs.length ≤ r := by change m ≤ r; omega
        rw [List.getElem_append_right hge]
        have hsub0 : r - vs.length = 0 := by change r - m = 0; omega
        have h0_lt1 : 0 < ([v] : List R3).length := by simp
        rw [hGetEq _ h0_lt1 hsub0]
        have hmod0 : (r + 1) % (v :: vs).length = 0 := by
          rw [hLen1, hr_eq, Nat.mod_self]
        have h0_lt_cons : 0 < (v :: vs).length := by rw [hLen1]; omega
        rw [hGetEq _ h0_lt_cons hmod0]
        rfl
    let φ : ℝ → ℝ := fun t => if t < (m : ℝ) then t + 1 else t - (m : ℝ)
    let ψ : ℝ → ℝ := fun u => if u < 1 then u + (m : ℝ) else u - 1
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hφ_mem : ∀ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ),
        φ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      rintro t ⟨ht0, htn⟩
      rw [hLen1_r] at htn ⊢
      dsimp only [φ]
      split_ifs with h <;> constructor <;> linarith
    have hψ_mem : ∀ u ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ),
        ψ u ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      rintro u ⟨hu0, hun⟩
      rw [hLen1_r] at hun ⊢
      dsimp only [ψ]
      split_ifs with h <;> constructor <;> linarith
    have hψφ : ∀ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ), ψ (φ t) = t := by
      rintro t ⟨ht0, htn⟩
      rw [hLen1_r] at htn
      by_cases h : t < (m : ℝ)
      · have hφ1 : φ t = t + 1 := by simp only [φ, h, ↓reduceIte]
        have h2 : ¬ (t + 1 < 1) := by linarith
        rw [hφ1]
        simp only [ψ, h2, ↓reduceIte]
        ring
      · have hφ1 : φ t = t - (m : ℝ) := by simp only [φ, h, ↓reduceIte]
        have h2 : t - (m : ℝ) < 1 := by linarith
        rw [hφ1]
        simp only [ψ, h2, ↓reduceIte]
        ring
    have hφψ : ∀ u ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ), φ (ψ u) = u := by
      rintro u ⟨hu0, hun⟩
      rw [hLen1_r] at hun
      by_cases h : u < 1
      · have hψ1 : ψ u = u + (m : ℝ) := by simp only [ψ, h, ↓reduceIte]
        have h2 : ¬ (u + (m : ℝ) < (m : ℝ)) := by linarith
        rw [hψ1]
        simp only [φ, h2, ↓reduceIte]
        ring
      · have hψ1 : ψ u = u - 1 := by simp only [ψ, h, ↓reduceIte]
        have h2 : u - 1 < (m : ℝ) := by linarith
        rw [hψ1]
        simp only [φ, h2, ↓reduceIte]
        ring
    have hφ_curve : ∀ t ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ),
        plCurve (vs ++ [v]) t = plCurve (v :: vs) (φ t) := by
      rintro t ⟨ht0, htn⟩
      rw [hLen1_r] at htn
      by_cases htm : t < (m : ℝ)
      · have hφ1 : φ t = t + 1 := by simp only [φ, htm, ↓reduceIte]
        rw [hφ1]
        let k : ℕ := (Int.floor t).toNat
        have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
        have hfl_lt : Int.floor t < (m : ℤ) := Int.floor_lt.mpr htm
        have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
        have hk_m : k < m := by omega
        have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
        have hlo : (k : ℝ) ≤ t := by rw [hk_real]; exact Int.floor_le t
        have hhi : t < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one t
        have hk_len2 : k < (vs ++ [v]).length := by rw [hLen2]; omega
        have hk1_len2 : k + 1 < (vs ++ [v]).length := by rw [hLen2]; omega
        have hk1_len1 : k + 1 < (v :: vs).length := by rw [hLen1]; omega
        have hlo1 : ((k + 1 : ℕ) : ℝ) ≤ t + 1 := by push_cast; linarith
        have hhi1 : t + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        rw [hPlCurveUnit (vs ++ [v]) hn_ne2 k hk_len2 t hlo hhi,
            hPlCurveUnit (v :: vs) hn_ne1 (k + 1) hk1_len1 (t + 1) hlo1 hhi1]
        have hw : (t + 1) - ((k + 1 : ℕ) : ℝ) = t - (k : ℝ) := by push_cast; ring
        rw [hw]
        have hv1 : (vs ++ [v])[k]'hk_len2 = (v :: vs)[k + 1]'hk1_len1 := by
          rw [hShiftVert k hk_len2]
          exact hGetEq _ hk1_len1 (Nat.mod_eq_of_lt hk1_len1)
        have hv2 : (vs ++ [v])[(k + 1) % (vs ++ [v]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne2)) =
            (v :: vs)[(k + 1 + 1) % (v :: vs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne1)) := by
          rw [hGetEq _ hk1_len2 (Nat.mod_eq_of_lt hk1_len2)]
          exact hShiftVert (k + 1) hk1_len2
        rw [hv1, hv2]
      · have hφ1 : φ t = t - (m : ℝ) := by simp only [φ, htm, ↓reduceIte]
        rw [hφ1]
        have hlo_m : (m : ℝ) ≤ t := by linarith
        have hhi_m : t < (m : ℝ) + 1 := htn
        have hm_len2 : m < (vs ++ [v]).length := by rw [hLen2]; omega
        have h0_len2 : 0 < (vs ++ [v]).length := by rw [hLen2]; omega
        have h0_len1 : 0 < (v :: vs).length := by rw [hLen1]; omega
        have hlo0 : ((0 : ℕ) : ℝ) ≤ t - (m : ℝ) := by norm_num; linarith
        have hhi0 : t - (m : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num; linarith
        rw [hPlCurveUnit (vs ++ [v]) hn_ne2 m hm_len2 t hlo_m hhi_m,
            hPlCurveUnit (v :: vs) hn_ne1 0 h0_len1 (t - (m : ℝ)) hlo0 hhi0]
        have hw : (t - (m : ℝ)) - ((0 : ℕ) : ℝ) = t - (m : ℝ) := by push_cast; ring
        rw [hw]
        have hv1 : (vs ++ [v])[m]'hm_len2 = (v :: vs)[0]'h0_len1 := by
          rw [hShiftVert m hm_len2]
          apply hGetEq
          rw [hLen1, Nat.mod_self]
        have hv2 : (vs ++ [v])[(m + 1) % (vs ++ [v]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne2)) =
            (v :: vs)[(0 + 1) % (v :: vs).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne1)) := by
          have hmod2 : (m + 1) % (vs ++ [v]).length = 0 := by rw [hLen2, Nat.mod_self]
          rw [hGetEq _ h0_len2 hmod2]
          exact hShiftVert 0 h0_len2
        rw [hv1, hv2]
    obtain ⟨hSimp2, hImg2⟩ :=
      hReparam (v :: vs) (vs ++ [v]) hLenEq hSimp φ ψ hφ_mem hψ_mem hψφ hφψ hφ_curve
    exact ⟨hSimp2, hImg2, ⟨hSimp, hSimp2, Or.inl ⟨v, vs, rfl, rfl⟩⟩⟩
  have hRotChain : ∀ k : ℕ, k ≤ V.length →
      IsSimplePoly (V.drop k ++ V.take k) ∧
      plPolyImage (V.drop k ++ V.take k) = plPolyImage V ∧
      Relation.EqvGen PLDeltaStep V (V.drop k ++ V.take k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : V.drop 0 ++ V.take 0 = V := by simp
      rw [h0]
      exact ⟨hSimple, rfl, Relation.EqvGen.refl V⟩
    | succ k ih =>
      intro hk1
      have hk_lt : k < V.length := by omega
      have hk_le : k ≤ V.length := by omega
      obtain ⟨hSimp_k, hImg_k, hEqv_k⟩ := ih hk_le
      let v : R3 := V[k]'hk_lt
      let vs : List R3 := V.drop (k + 1) ++ V.take k
      have h1 : V.drop k ++ V.take k = v :: vs := by
        dsimp only [v, vs]
        rw [List.drop_eq_getElem_cons hk_lt, List.cons_append]
      have h2 : V.drop (k + 1) ++ V.take (k + 1) = vs ++ [v] := by
        dsimp only [v, vs]
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]
        simp only [Option.toList, List.append_assoc]
      have hSimp_vvs : IsSimplePoly (v :: vs) := h1 ▸ hSimp_k
      obtain ⟨hSimp_next, hImg_next, hStep_next⟩ := hSingleShift v vs hSimp_vvs
      have hSimp_k1 : IsSimplePoly (V.drop (k + 1) ++ V.take (k + 1)) := h2.symm ▸ hSimp_next
      have hImg_k1 : plPolyImage (V.drop (k + 1) ++ V.take (k + 1)) = plPolyImage V := by
        rw [h2, hImg_next, ← h1, hImg_k]
      have hStep_k : PLDeltaStep (V.drop k ++ V.take k) (V.drop (k + 1) ++ V.take (k + 1)) := by
        rw [h1, h2]
        exact hStep_next
      exact ⟨hSimp_k1, hImg_k1,
        Relation.EqvGen.trans _ _ _ hEqv_k (Relation.EqvGen.rel _ _ hStep_k)⟩
  refine ⟨hPart1, ?_⟩
  intro k hk
  have hLen_rot : (V.drop k ++ V.take k).length = V.length := by
    simp only [List.length_append, List.length_drop, List.length_take]
    omega
  refine ⟨hLen_rot, ?_, hRotChain k hk⟩
  intro j
  have hj_n : j.val < V.length := by
    have := j.isLt
    omega
  by_cases hjk : j.val < V.length - k
  · have hj_drop : j.val < (V.drop k).length := by
      rw [List.length_drop]
      exact hjk
    rw [List.getElem_append_left hj_drop, List.getElem_drop]
    apply hGetEq
    have hkj_lt : k + j.val < V.length := by omega
    exact (Nat.mod_eq_of_lt hkj_lt).symm
  · have hge_drop : (V.drop k).length ≤ j.val := by
      rw [List.length_drop]
      omega
    rw [List.getElem_append_right hge_drop, List.getElem_take]
    apply hGetEq
    rw [List.length_drop]
    let r : ℕ := j.val - (V.length - k)
    have hr_lt : r < V.length := by omega
    have hkj_eq : k + j.val = r + V.length := by omega
    change r = (k + j.val) % V.length
    rw [hkj_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]


theorem head_collinear_waypoint_triangles (A M C : R3) (R : List R3)
    (hRLen : 1 ≤ R.length)
    (hSimp : SegmentSimple (A :: M :: C :: R))
    (hMid : M ∈ openSegment ℝ A C) :
    ∃ B : R3,
      (SegmentSimple (A :: C :: R) ∧
        plEdgeUnion (A :: C :: R) = plEdgeUnion (A :: M :: C :: R)) ∧
      (SegmentSimple (A :: B :: C :: R) ∧
        ¬ Collinear ℝ ({A, B, C} : Set R3) ∧
        plEdgeUnion (A :: C :: R) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C) ∧
      (SegmentSimple (A :: M :: B :: C :: R) ∧
        ¬ Collinear ℝ ({A, M, B} : Set R3) ∧
        plEdgeUnion (A :: B :: C :: R) ∩ convexHull ℝ ({A, M, B} : Set R3) = segment ℝ A B) ∧
      (¬ Collinear ℝ ({M, B, C} : Set R3) ∧
        plEdgeUnion (A :: M :: C :: R) ∩ convexHull ℝ ({M, B, C} : Set R3) = segment ℝ M C) :=
by
  have hGetEq : ∀ (L : List R3) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab; subst hab; rfl
  have hr_pos : 0 < R.length := by omega
  have hr_last : R.length - 1 < R.length := by omega
  obtain ⟨Y, hY_def⟩ : ∃ Y : R3, Y = R[0]'hr_pos := ⟨_, rfl⟩
  obtain ⟨X, hX_def⟩ : ∃ X : R3, X = R[R.length - 1]'hr_last := ⟨_, rfl⟩
  have hn₀ : (A :: M :: C :: R).length = R.length + 3 := by simp
  have hLenCR : (C :: R).length = R.length + 1 := by simp

  
  
  
  obtain ⟨tailUnion, hComb⟩ :
      ∃ tailUnion : Set R3,
        A ≠ M ∧
        A ≠ C ∧
        segment ℝ A M ∪ segment ℝ M C = segment ℝ A C ∧
        segment ℝ X A ∩ segment ℝ A C ⊆ {A} ∧
        segment ℝ A C ∩ segment ℝ C Y ⊆ {C} ∧
        (∀ (m : ℕ) (hm : m + 1 < R.length),
          Disjoint (segment ℝ A C) (segment ℝ (R[m]'(by omega)) (R[m + 1]'hm))) ∧
        SegmentSimple (A :: C :: R) ∧
        plEdgeUnion (A :: C :: R) = plEdgeUnion (A :: M :: C :: R) ∧
        tailUnion ⊆
          segment ℝ C Y ∪ segment ℝ X A ∪
            (⋃ (m : ℕ) (hm : m + 1 < R.length),
              segment ℝ (R[m]'(by omega)) (R[m + 1]'hm)) ∧
        (∀ H : List R3,
          plEdgeUnion ((A :: H) ++ (C :: R)) =
            (⋃ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
              segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
                (((A :: H) ++ [C])[i + 1]'hi)) ∪ tailUnion) ∧
        (∀ (H : List R3) (S : Set R3),
          segment ℝ X A ∩ S ⊆ {A} →
          S ∩ segment ℝ C Y ⊆ {C} →
          (∀ (m : ℕ) (hm : m + 1 < R.length),
            Disjoint S (segment ℝ (R[m]'(by omega)) (R[m + 1]'hm))) →
          (∀ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
            segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
              (((A :: H) ++ [C])[i + 1]'hi) ⊆ S) →
          (∀ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
            ((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega) ≠
              ((A :: H) ++ [C])[i + 1]'hi) →
          (∀ (i : ℕ) (hi : i + 2 < ((A :: H) ++ [C]).length),
            segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
                (((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega)) ∩
              segment ℝ (((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega))
                (((A :: H) ++ [C])[i + 2]'hi) ⊆
              {((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega)}) →
          (∀ (i j : ℕ) (hij : i + 1 < j) (hj : j + 1 < ((A :: H) ++ [C]).length),
            Disjoint
              (segment ℝ (((A :: H) ++ [C])[i]'(by simp at hj ⊢; omega))
                (((A :: H) ++ [C])[i + 1]'(by simp at hj ⊢; omega)))
              (segment ℝ (((A :: H) ++ [C])[j]'(by simp at hj ⊢; omega))
                (((A :: H) ++ [C])[j + 1]'hj))) →
          (∀ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
            0 < i → A ∉ segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
              (((A :: H) ++ [C])[i + 1]'hi)) →
          (∀ (i : ℕ) (hi : i + 2 < ((A :: H) ++ [C]).length),
            C ∉ segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
              (((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega))) →
          SegmentSimple ((A :: H) ++ (C :: R))) := by
    have hVP_eq : ∀ (H : List R3) (i : ℕ)
        (hiV : i < ((A :: H) ++ (C :: R)).length)
        (hiP : i < ((A :: H) ++ [C]).length),
        ((A :: H) ++ (C :: R))[i]'hiV = ((A :: H) ++ [C])[i]'hiP := by
      intro H i hiV hiP
      have hLenP : ((A :: H) ++ [C]).length = H.length + 2 := by simp
      have hLenAH : (A :: H).length = H.length + 1 := by simp
      by_cases hi : i < (A :: H).length
      · rw [List.getElem_append_left hi, List.getElem_append_left hi]
      · have hle : (A :: H).length ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem_append_right hle, List.getElem_append_right hle]
        have hz : i - (A :: H).length = 0 := by omega
        rw [hGetEq (C :: R) _ (by omega) hz, hGetEq [C] _ (by simp) hz]
        rfl

    have hP_zero : ∀ (H : List R3) (h0 : 0 < ((A :: H) ++ [C]).length),
        ((A :: H) ++ [C])[0]'h0 = A := by
      intro H h0
      rw [List.getElem_append_left (by simp)]
      rfl

    have hV_tail : ∀ (H : List R3) (a : ℕ) (ha : a ≤ R.length)
        (hi : H.length + 1 + a < ((A :: H) ++ (C :: R)).length),
        ((A :: H) ++ (C :: R))[H.length + 1 + a]'hi = (C :: R)[a]'(by omega) := by
      intro H a ha hi
      have hLenAH : (A :: H).length = H.length + 1 := by simp
      have hle : (A :: H).length ≤ H.length + 1 + a := by omega
      rw [List.getElem_append_right hle]
      exact hGetEq (C :: R) _ _ (by omega)

    have hV_tail_next : ∀ (H : List R3) (a : ℕ) (ha : a ≤ R.length)
        (hi : (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length <
          ((A :: H) ++ (C :: R)).length),
        ((A :: H) ++ (C :: R))[(H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length]'hi =
          if hlt : a < R.length then (C :: R)[a + 1]'(by omega) else A := by
      intro H a ha hi
      have hLenV : ((A :: H) ++ (C :: R)).length = H.length + R.length + 2 := by simp; omega
      by_cases hlt : a < R.length
      · simp only [hlt, ↓reduceDIte]
        have hmod : (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length =
            H.length + 1 + (a + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hGetEq ((A :: H) ++ (C :: R)) hi (by omega) hmod]
        exact hV_tail H (a + 1) (by omega) _
      · simp only [hlt, ↓reduceDIte]
        have hmod : (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length = 0 := by
          have heq : H.length + 1 + a + 1 = ((A :: H) ++ (C :: R)).length := by omega
          rw [heq, Nat.mod_self]
        rw [hGetEq ((A :: H) ++ (C :: R)) hi (by omega) hmod]
        rw [List.getElem_append_left (by simp)]
        rfl

    have hV₀_tail : ∀ (a : ℕ) (ha : a ≤ R.length)
        (hi0 : 2 + a < (A :: M :: C :: R).length),
        (A :: M :: C :: R)[2 + a]'hi0 = (C :: R)[a]'(by omega) :=
      fun a ha hi0 => hV_tail [M] a ha hi0

    have hV₀_tail_next : ∀ (a : ℕ) (ha : a ≤ R.length)
        (hi0 : (2 + a + 1) % (A :: M :: C :: R).length < (A :: M :: C :: R).length),
        (A :: M :: C :: R)[(2 + a + 1) % (A :: M :: C :: R).length]'hi0 =
          if hlt : a < R.length then (C :: R)[a + 1]'(by omega) else A :=
      fun a ha hi0 => hV_tail_next [M] a ha hi0

    have hTail_v0 : ∀ (H : List R3) (a : ℕ) (ha : a ≤ R.length)
        (hi : H.length + 1 + a < ((A :: H) ++ (C :: R)).length)
        (hi0 : 2 + a < (A :: M :: C :: R).length),
        ((A :: H) ++ (C :: R))[H.length + 1 + a]'hi = (A :: M :: C :: R)[2 + a]'hi0 := by
      intro H a ha hi hi0
      rw [hV_tail H a ha hi, hV₀_tail a ha hi0]

    have hTail_v1 : ∀ (H : List R3) (a : ℕ) (ha : a ≤ R.length)
        (hi : (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length <
          ((A :: H) ++ (C :: R)).length)
        (hi0 : (2 + a + 1) % (A :: M :: C :: R).length < (A :: M :: C :: R).length),
        ((A :: H) ++ (C :: R))[(H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length]'hi =
          (A :: M :: C :: R)[(2 + a + 1) % (A :: M :: C :: R).length]'hi0 := by
      intro H a ha hi hi0
      rw [hV_tail_next H a ha hi, hV₀_tail_next a ha hi0]

    have hTail_v2 : ∀ (H : List R3) (a : ℕ) (ha : a < R.length)
        (hi : (H.length + 1 + a + 2) % ((A :: H) ++ (C :: R)).length <
          ((A :: H) ++ (C :: R)).length)
        (hi0 : (2 + a + 2) % (A :: M :: C :: R).length < (A :: M :: C :: R).length),
        ((A :: H) ++ (C :: R))[(H.length + 1 + a + 2) % ((A :: H) ++ (C :: R)).length]'hi =
          (A :: M :: C :: R)[(2 + a + 2) % (A :: M :: C :: R).length]'hi0 := by
      intro H a ha hi hi0
      have hLenV : ((A :: H) ++ (C :: R)).length = H.length + R.length + 2 := by simp; omega
      have heq1 : H.length + 1 + a + 2 = H.length + 1 + (a + 1) + 1 := by omega
      have heq2 : 2 + a + 2 = 2 + (a + 1) + 1 := by omega
      rw [hGetEq ((A :: H) ++ (C :: R)) hi
            (Nat.mod_lt _ (by omega)) (congrArg (· % _) heq1),
          hGetEq (A :: M :: C :: R) hi0
            (Nat.mod_lt _ (by omega)) (congrArg (· % _) heq2)]
      exact hTail_v1 H (a + 1) (by omega) _ _

    have hV₀_e0 : segment ℝ ((A :: M :: C :: R)[0]'(by omega))
        ((A :: M :: C :: R)[(0 + 1) % (A :: M :: C :: R).length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ A M := by
      rw [hGetEq (A :: M :: C :: R) _ (by omega) (Nat.mod_eq_of_lt (by omega))]
      rfl

    have hV₀_e1 : segment ℝ ((A :: M :: C :: R)[1]'(by omega))
        ((A :: M :: C :: R)[(1 + 1) % (A :: M :: C :: R).length]'(Nat.mod_lt _ (by omega))) =
        segment ℝ M C := by
      rw [hGetEq (A :: M :: C :: R) _ (by omega) (Nat.mod_eq_of_lt (by omega))]
      rfl

    have hV₀_e2 : ∀ (h2 : 2 < (A :: M :: C :: R).length)
        (h3 : (2 + 1) % (A :: M :: C :: R).length < (A :: M :: C :: R).length),
        segment ℝ ((A :: M :: C :: R)[2]'h2)
          ((A :: M :: C :: R)[(2 + 1) % (A :: M :: C :: R).length]'h3) =
          segment ℝ C Y := by
      intro h2 h3
      have hv0 : (A :: M :: C :: R)[2]'h2 = C := rfl
      have hv1 : (A :: M :: C :: R)[(2 + 1) % (A :: M :: C :: R).length]'h3 = Y := by
        have ht := hV₀_tail_next 0 (by omega) h3
        simp only [hr_pos, ↓reduceDIte] at ht
        exact ht.trans hY_def.symm
      rw [hv0, hv1]

    have hV₀_em : ∀ (m : ℕ) (hm : m + 1 < R.length)
        (h0 : 2 + (m + 1) < (A :: M :: C :: R).length)
        (h1 : (2 + (m + 1) + 1) % (A :: M :: C :: R).length < (A :: M :: C :: R).length),
        segment ℝ ((A :: M :: C :: R)[2 + (m + 1)]'h0)
          ((A :: M :: C :: R)[(2 + (m + 1) + 1) % (A :: M :: C :: R).length]'h1) =
          segment ℝ (R[m]'(by omega)) (R[m + 1]'hm) := by
      intro m hm h0 h1
      have hv0 : (A :: M :: C :: R)[2 + (m + 1)]'h0 = R[m]'(by omega) :=
        hV₀_tail (m + 1) (by omega) h0
      have hv1 : (A :: M :: C :: R)[(2 + (m + 1) + 1) % (A :: M :: C :: R).length]'h1 =
          R[m + 1]'hm := by
        have ht := hV₀_tail_next (m + 1) (by omega) h1
        simp only [hm, ↓reduceDIte] at ht
        exact ht
      rw [hv0, hv1]

    have hV₀_elast : ∀ (h0 : 2 + R.length < (A :: M :: C :: R).length)
        (h1 : (2 + R.length + 1) % (A :: M :: C :: R).length < (A :: M :: C :: R).length),
        segment ℝ ((A :: M :: C :: R)[2 + R.length]'h0)
          ((A :: M :: C :: R)[(2 + R.length + 1) % (A :: M :: C :: R).length]'h1) =
          segment ℝ X A := by
      intro h0 h1
      have hv0 : (A :: M :: C :: R)[2 + R.length]'h0 = X := by
        rw [hV₀_tail R.length (le_refl _) h0]
        have hidx : R.length = (R.length - 1) + 1 := by omega
        rw [hGetEq (C :: R) _ (by omega) hidx]
        exact hX_def.symm
      have hv1 : (A :: M :: C :: R)[(2 + R.length + 1) % (A :: M :: C :: R).length]'h1 = A := by
        have ht := hV₀_tail_next R.length (le_refl _) h1
        have hirr : ¬ R.length < R.length := Nat.lt_irrefl _
        simp only [hirr, ↓reduceDIte] at ht
        exact ht
      rw [hv0, hv1]

    have hAM_ne : A ≠ M := by
      have h0 := hSimp.2.1 ⟨0, by omega⟩
      dsimp only at h0
      rw [hGetEq (A :: M :: C :: R) _ (by omega) (Nat.mod_eq_of_lt (by omega))] at h0
      exact h0

    have hAC : A ≠ C := by
      intro heq
      subst heq
      have hM_mem : M ∈ ({A} : Set R3) := by
        rw [← openSegment_same ℝ A]
        exact hMid
      exact hAM_ne (Set.mem_singleton_iff.mp hM_mem).symm

    have hSegUnion : segment ℝ A M ∪ segment ℝ M C = segment ℝ A C := by
      rcases hMid with ⟨a₀, lam, ha₀, hlam, hsum₀, hM_eq⟩
      have hM_in : M ∈ segment ℝ A C := ⟨a₀, lam, ha₀.le, hlam.le, hsum₀, hM_eq⟩
      apply Set.Subset.antisymm
      · rintro x (⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
        · exact convex_segment A C (left_mem_segment ℝ A C) hM_in ha hb hab
        · exact convex_segment A C hM_in (right_mem_segment ℝ A C) ha hb hab
      · rintro x ⟨u₀, v₀, hu₀, hv₀, huv₀, rfl⟩
        by_cases hv : v₀ ≤ lam
        · left
          refine ⟨1 - v₀ / lam, v₀ / lam, ?_, div_nonneg hv₀ hlam.le, by ring, ?_⟩
          · have : v₀ / lam ≤ 1 := (div_le_one hlam).mpr hv
            linarith
          · rw [← hM_eq]
            have h1 : (1 - v₀ / lam) • A + (v₀ / lam) • (a₀ • A + lam • C) =
                ((1 - v₀ / lam) + (v₀ / lam) * a₀) • A + ((v₀ / lam) * lam) • C := by
              ext i; simp; ring
            rw [h1, div_mul_cancel₀ v₀ hlam.ne']
            have hcoeff : (1 - v₀ / lam) + (v₀ / lam) * a₀ = u₀ := by
              have ha : a₀ = 1 - lam := by linarith
              rw [ha]
              have : (1 - v₀ / lam) + (v₀ / lam) * (1 - lam) = 1 - v₀ := by
                field_simp [hlam.ne']; ring
              linarith
            rw [hcoeff]
        · right
          have hu : u₀ ≤ a₀ := by linarith
          refine ⟨u₀ / a₀, 1 - u₀ / a₀, div_nonneg hu₀ ha₀.le, ?_, by ring, ?_⟩
          · have : u₀ / a₀ ≤ 1 := (div_le_one ha₀).mpr hu
            linarith
          · rw [← hM_eq]
            have h1 : (u₀ / a₀) • (a₀ • A + lam • C) + (1 - u₀ / a₀) • C =
                ((u₀ / a₀) * a₀) • A + ((u₀ / a₀) * lam + (1 - u₀ / a₀)) • C := by
              ext i; simp; ring
            rw [h1, div_mul_cancel₀ u₀ ha₀.ne']
            have hcoeff : (u₀ / a₀) * lam + (1 - u₀ / a₀) = v₀ := by
              have hl : lam = 1 - a₀ := by linarith
              rw [hl]
              have : (u₀ / a₀) * (1 - a₀) + (1 - u₀ / a₀) = 1 - u₀ := by
                field_simp [ha₀.ne']; ring
              linarith
            rw [hcoeff]

    have hXA_AC : segment ℝ X A ∩ segment ℝ A C ⊆ {A} := by
      have hadj := hSimp.2.2.1 ⟨2 + R.length, by omega⟩
      dsimp only at hadj
      have hmod1 : (2 + R.length + 1) % (A :: M :: C :: R).length = 0 := by
        have : 2 + R.length + 1 = (A :: M :: C :: R).length := by omega
        rw [this, Nat.mod_self]
      have hmod2 : (2 + R.length + 2) % (A :: M :: C :: R).length = 1 := by
        have : 2 + R.length + 2 = 1 + (A :: M :: C :: R).length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have he_last := hV₀_elast (by omega) (Nat.mod_lt _ (by omega))
      rw [he_last] at hadj
      have he_next : segment ℝ
          ((A :: M :: C :: R)[(2 + R.length + 1) % (A :: M :: C :: R).length]'(
            Nat.mod_lt _ (by omega)))
          ((A :: M :: C :: R)[(2 + R.length + 2) % (A :: M :: C :: R).length]'(
            Nat.mod_lt _ (by omega))) = segment ℝ A M := by
        rw [hGetEq (A :: M :: C :: R) _ (by omega) hmod1,
            hGetEq (A :: M :: C :: R) _ (by omega) hmod2]
        rfl
      have hv_mid : (A :: M :: C :: R)[(2 + R.length + 1) % (A :: M :: C :: R).length]'(
          Nat.mod_lt _ (by omega)) = A := by
        rw [hGetEq (A :: M :: C :: R) _ (by omega) hmod1]; rfl
      rw [he_next, hv_mid] at hadj
      have hdisj := hSimp.2.2.2 ⟨2 + R.length, by omega⟩ ⟨1, by omega⟩
        (by dsimp only; omega)
        (by dsimp only; rw [hmod1]; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      dsimp only at hdisj
      rw [he_last, hV₀_e1] at hdisj
      rw [← hSegUnion, Set.inter_union_distrib_left]
      rintro x (hx1 | hx2)
      · exact hadj hx1
      · exact False.elim (Set.disjoint_left.mp hdisj hx2.1 hx2.2)

    have hAC_CY : segment ℝ A C ∩ segment ℝ C Y ⊆ {C} := by
      have hadj := hSimp.2.2.1 ⟨1, by omega⟩
      dsimp only at hadj
      have hmod1 : (1 + 1) % (A :: M :: C :: R).length = 2 := Nat.mod_eq_of_lt (by omega)
      have he_next : segment ℝ
          ((A :: M :: C :: R)[(1 + 1) % (A :: M :: C :: R).length]'(Nat.mod_lt _ (by omega)))
          ((A :: M :: C :: R)[(1 + 2) % (A :: M :: C :: R).length]'(Nat.mod_lt _ (by omega))) =
          segment ℝ C Y := by
        rw [hGetEq (A :: M :: C :: R) _ (by omega) hmod1]
        exact hV₀_e2 (by omega) (Nat.mod_lt _ (by omega))
      have hv_mid : (A :: M :: C :: R)[(1 + 1) % (A :: M :: C :: R).length]'(
          Nat.mod_lt _ (by omega)) = C := by
        rw [hGetEq (A :: M :: C :: R) _ (by omega) hmod1]; rfl
      rw [hV₀_e1, he_next, hv_mid] at hadj
      have hdisj := hSimp.2.2.2 ⟨0, by omega⟩ ⟨2, by omega⟩
        (by dsimp only; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      dsimp only at hdisj
      rw [hV₀_e0, hV₀_e2 (by omega) (Nat.mod_lt _ (by omega))] at hdisj
      rw [← hSegUnion, Set.union_inter_distrib_right]
      rintro x (hx1 | hx2)
      · exact False.elim (Set.disjoint_left.mp hdisj hx1.1 hx1.2)
      · exact hadj hx2

    have hDisj_AC : ∀ (m : ℕ) (hm : m + 1 < R.length),
        Disjoint (segment ℝ A C) (segment ℝ (R[m]'(by omega)) (R[m + 1]'hm)) := by
      intro m hm
      have h0 := hSimp.2.2.2 ⟨0, by omega⟩ ⟨2 + (m + 1), by omega⟩
        (by dsimp only; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      dsimp only at h0
      rw [hV₀_e0, hV₀_em m hm (by omega) (Nat.mod_lt _ (by omega))] at h0
      have h1 := hSimp.2.2.2 ⟨1, by omega⟩ ⟨2 + (m + 1), by omega⟩
        (by dsimp only; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      dsimp only at h1
      rw [hV₀_e1, hV₀_em m hm (by omega) (Nat.mod_lt _ (by omega))] at h1
      rw [← hSegUnion]
      exact Disjoint.union_left h0 h1

    obtain ⟨tailUnion, hTail_def⟩ : ∃ tailUnion : Set R3,
        tailUnion = ⋃ (a : Fin (R.length + 1)),
          segment ℝ ((A :: M :: C :: R)[2 + a.val]'(by omega))
            ((A :: M :: C :: R)[(2 + a.val + 1) % (A :: M :: C :: R).length]'(
              Nat.mod_lt _ (by omega))) := ⟨_, rfl⟩

    have hTailUnion_sub : tailUnion ⊆
        segment ℝ C Y ∪ segment ℝ X A ∪
          ⋃ (m : ℕ) (hm : m + 1 < R.length),
            segment ℝ (R[m]'(by omega)) (R[m + 1]'hm) := by
      intro x hx
      rw [hTail_def] at hx
      rcases Set.mem_iUnion.mp hx with ⟨a, ha_mem⟩
      by_cases ha0 : a.val = 0
      · left; left
        have heq : segment ℝ ((A :: M :: C :: R)[2 + a.val]'(by omega))
            ((A :: M :: C :: R)[(2 + a.val + 1) % (A :: M :: C :: R).length]'(
              Nat.mod_lt _ (by omega))) = segment ℝ C Y := by
          have hidx0 : 2 + a.val = 2 := by omega
          have hidx1 : (2 + a.val + 1) % (A :: M :: C :: R).length =
              (2 + 1) % (A :: M :: C :: R).length := by congr 1; omega
          rw [hGetEq (A :: M :: C :: R) _ (by omega) hidx0,
              hGetEq (A :: M :: C :: R) _ (Nat.mod_lt _ (by omega)) hidx1]
          exact hV₀_e2 (by omega) (Nat.mod_lt _ (by omega))
        rwa [heq] at ha_mem
      · by_cases haR : a.val = R.length
        · left; right
          have heq : segment ℝ ((A :: M :: C :: R)[2 + a.val]'(by omega))
              ((A :: M :: C :: R)[(2 + a.val + 1) % (A :: M :: C :: R).length]'(
                Nat.mod_lt _ (by omega))) = segment ℝ X A := by
            have hidx0 : 2 + a.val = 2 + R.length := by omega
            have hidx1 : (2 + a.val + 1) % (A :: M :: C :: R).length =
                (2 + R.length + 1) % (A :: M :: C :: R).length := by congr 1; omega
            rw [hGetEq (A :: M :: C :: R) _ (by omega) hidx0,
                hGetEq (A :: M :: C :: R) _ (Nat.mod_lt _ (by omega)) hidx1]
            exact hV₀_elast (by omega) (Nat.mod_lt _ (by omega))
          rwa [heq] at ha_mem
        · right
          set m : ℕ := a.val - 1 with hm_def
          have hm : m + 1 < R.length := by have := a.isLt; omega
          refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, ?_⟩⟩
          have heq : segment ℝ ((A :: M :: C :: R)[2 + a.val]'(by omega))
              ((A :: M :: C :: R)[(2 + a.val + 1) % (A :: M :: C :: R).length]'(
                Nat.mod_lt _ (by omega))) =
                segment ℝ (R[m]'(by omega)) (R[m + 1]'hm) := by
            have hidx0 : 2 + a.val = 2 + (m + 1) := by omega
            have hidx1 : (2 + a.val + 1) % (A :: M :: C :: R).length =
                (2 + (m + 1) + 1) % (A :: M :: C :: R).length := by congr 1; omega
            rw [hGetEq (A :: M :: C :: R) _ (by omega) hidx0,
                hGetEq (A :: M :: C :: R) _ (Nat.mod_lt _ (by omega)) hidx1]
            exact hV₀_em m hm (by omega) (Nat.mod_lt _ (by omega))
          rwa [heq] at ha_mem

    have hEdgeUnion_eq : ∀ H : List R3,
        plEdgeUnion ((A :: H) ++ (C :: R)) =
          (⋃ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
            segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
              (((A :: H) ++ [C])[i + 1]'hi)) ∪ tailUnion := by
      intro H
      have hLenV : ((A :: H) ++ (C :: R)).length = H.length + R.length + 2 := by simp; omega
      have hLenP : ((A :: H) ++ [C]).length = H.length + 2 := by simp
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨idx, hidx⟩
        by_cases hhead : idx.val ≤ H.length
        · left
          have hiP : idx.val + 1 < ((A :: H) ++ [C]).length := by omega
          refine Set.mem_iUnion.mpr ⟨idx.val, Set.mem_iUnion.mpr ⟨hiP, ?_⟩⟩
          have hmod : (idx.val + 1) % ((A :: H) ++ (C :: R)).length = idx.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hv0 := hVP_eq H idx.val idx.isLt (by omega)
          have hv1 : ((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
              ((A :: H) ++ [C])[idx.val + 1]'hiP := by
            rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod]
            exact hVP_eq H (idx.val + 1) (by omega) hiP
          rwa [hv0, hv1] at hidx
        · right
          rw [hTail_def]
          set a : ℕ := idx.val - (H.length + 1) with ha_def
          have ha_le : a ≤ R.length := by have := idx.isLt; omega
          have hidx_eq : idx.val = H.length + 1 + a := by omega
          refine Set.mem_iUnion.mpr ⟨⟨a, by omega⟩, ?_⟩
          have hv0 : ((A :: H) ++ (C :: R))[idx.val]'idx.isLt =
              (A :: M :: C :: R)[2 + a]'(by omega) := by
            rw [hGetEq ((A :: H) ++ (C :: R)) idx.isLt (by omega) hidx_eq]
            exact hTail_v0 H a ha_le (by omega) (by omega)
          have hv1 : ((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
              (A :: M :: C :: R)[(2 + a + 1) % (A :: M :: C :: R).length]'(
                Nat.mod_lt _ (by omega)) := by
            have hmod_eq : (idx.val + 1) % ((A :: H) ++ (C :: R)).length =
                (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length := by
              congr 1; omega
            rw [hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hmod_eq]
            exact hTail_v1 H a ha_le _ _
          rwa [hv0, hv1] at hidx
      · rintro (hxHead | hxTail)
        · rcases Set.mem_iUnion.mp hxHead with ⟨i, hi_mem⟩
          rcases Set.mem_iUnion.mp hi_mem with ⟨hiP, hseg⟩
          have hiV : i < ((A :: H) ++ (C :: R)).length := by omega
          refine Set.mem_iUnion.mpr ⟨⟨i, hiV⟩, ?_⟩
          dsimp only
          have hmod : (i + 1) % ((A :: H) ++ (C :: R)).length = i + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hv0 := hVP_eq H i hiV (by omega)
          have hv1 : ((A :: H) ++ (C :: R))[(i + 1) % ((A :: H) ++ (C :: R)).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hiV)) =
              ((A :: H) ++ [C])[i + 1]'hiP := by
            rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod]
            exact hVP_eq H (i + 1) (by omega) hiP
          rwa [hv0, hv1]
        · rw [hTail_def] at hxTail
          rcases Set.mem_iUnion.mp hxTail with ⟨a, hseg⟩
          have ha_le : a.val ≤ R.length := by have := a.isLt; omega
          have hiV : H.length + 1 + a.val < ((A :: H) ++ (C :: R)).length := by omega
          refine Set.mem_iUnion.mpr ⟨⟨H.length + 1 + a.val, hiV⟩, ?_⟩
          dsimp only
          rw [hTail_v0 H a.val ha_le hiV (by omega),
              hTail_v1 H a.val ha_le (Nat.mod_lt _ (Nat.zero_lt_of_lt hiV))
                (Nat.mod_lt _ (by omega))]
          exact hseg

    have hBuildSimp : ∀ (H : List R3) (S : Set R3),
        segment ℝ X A ∩ S ⊆ {A} →
        S ∩ segment ℝ C Y ⊆ {C} →
        (∀ (m : ℕ) (hm : m + 1 < R.length),
          Disjoint S (segment ℝ (R[m]'(by omega)) (R[m + 1]'hm))) →
        (∀ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
          segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
            (((A :: H) ++ [C])[i + 1]'hi) ⊆ S) →
        (∀ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
          ((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega) ≠
            ((A :: H) ++ [C])[i + 1]'hi) →
        (∀ (i : ℕ) (hi : i + 2 < ((A :: H) ++ [C]).length),
          segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
              (((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega)) ∩
            segment ℝ (((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega))
              (((A :: H) ++ [C])[i + 2]'hi) ⊆
            {((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega)}) →
        (∀ (i j : ℕ) (hij : i + 1 < j) (hj : j + 1 < ((A :: H) ++ [C]).length),
          Disjoint
            (segment ℝ (((A :: H) ++ [C])[i]'(by simp at hj ⊢; omega))
              (((A :: H) ++ [C])[i + 1]'(by simp at hj ⊢; omega)))
            (segment ℝ (((A :: H) ++ [C])[j]'(by simp at hj ⊢; omega))
              (((A :: H) ++ [C])[j + 1]'hj))) →
        (∀ (i : ℕ) (hi : i + 1 < ((A :: H) ++ [C]).length),
          0 < i → A ∉ segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
            (((A :: H) ++ [C])[i + 1]'hi)) →
        (∀ (i : ℕ) (hi : i + 2 < ((A :: H) ++ [C]).length),
          C ∉ segment ℝ (((A :: H) ++ [C])[i]'(by simp at hi ⊢; omega))
            (((A :: H) ++ [C])[i + 1]'(by simp at hi ⊢; omega))) →
        SegmentSimple ((A :: H) ++ (C :: R)) := by
      intro H S hXAS hSCY hDisjS hHeadSub hHeadNe hHeadAdj hHeadDisj hNoA hNoC
      have hLenV : ((A :: H) ++ (C :: R)).length = H.length + R.length + 2 := by simp; omega
      have hLenP : ((A :: H) ++ [C]).length = H.length + 2 := by simp
      have hHeadEdge : ∀ (i : ℕ) (hi : i ≤ H.length)
          (hiV : i < ((A :: H) ++ (C :: R)).length)
          (hiV1 : (i + 1) % ((A :: H) ++ (C :: R)).length < ((A :: H) ++ (C :: R)).length),
          segment ℝ (((A :: H) ++ (C :: R))[i]'hiV)
            (((A :: H) ++ (C :: R))[(i + 1) % ((A :: H) ++ (C :: R)).length]'hiV1) =
            segment ℝ (((A :: H) ++ [C])[i]'(by omega))
              (((A :: H) ++ [C])[i + 1]'(by omega)) := by
        intro i hi hiV hiV1
        have hmod : (i + 1) % ((A :: H) ++ (C :: R)).length = i + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hv0 := hVP_eq H i hiV (by omega)
        have hv1 : ((A :: H) ++ (C :: R))[(i + 1) % ((A :: H) ++ (C :: R)).length]'hiV1 =
            ((A :: H) ++ [C])[i + 1]'(by omega) := by
          rw [hGetEq ((A :: H) ++ (C :: R)) hiV1 (by omega) hmod]
          exact hVP_eq H (i + 1) (by omega) (by omega)
        rw [hv0, hv1]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro idx
        by_cases hhead : idx.val ≤ H.length
        · have hmod : (idx.val + 1) % ((A :: H) ++ (C :: R)).length = idx.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hVP_eq H idx.val idx.isLt (by omega),
              hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod,
              hVP_eq H (idx.val + 1) (by omega) (by omega)]
          exact hHeadNe idx.val (by omega)
        · set a : ℕ := idx.val - (H.length + 1) with ha_def
          have ha_le : a ≤ R.length := by have := idx.isLt; omega
          have hidx_eq : idx.val = H.length + 1 + a := by omega
          have hmod_eq : (idx.val + 1) % ((A :: H) ++ (C :: R)).length =
              (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length := by congr 1; omega
          rw [hGetEq ((A :: H) ++ (C :: R)) idx.isLt (by omega) hidx_eq,
              hTail_v0 H a ha_le (by omega) (by omega),
              hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hmod_eq,
              hTail_v1 H a ha_le (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
          exact hSimp.2.1 ⟨2 + a, by omega⟩
      · intro idx
        by_cases hlt_k : idx.val < H.length
        · have hmod1 : (idx.val + 1) % ((A :: H) ++ (C :: R)).length = idx.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hmod2 : (idx.val + 2) % ((A :: H) ++ (C :: R)).length = idx.val + 2 :=
            Nat.mod_eq_of_lt (by omega)
          have he1 := hHeadEdge idx.val (by omega) idx.isLt (Nat.mod_lt _ (by omega))
          have he2 : segment ℝ
              (((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                Nat.mod_lt _ (by omega)))
              (((A :: H) ++ (C :: R))[(idx.val + 2) % ((A :: H) ++ (C :: R)).length]'(
                Nat.mod_lt _ (by omega))) =
              segment ℝ (((A :: H) ++ [C])[idx.val + 1]'(by omega))
                (((A :: H) ++ [C])[idx.val + 2]'(by omega)) := by
            rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod1,
                hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod2,
                hVP_eq H (idx.val + 1) (by omega) (by omega),
                hVP_eq H (idx.val + 2) (by omega) (by omega)]
          have hvm : ((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
              Nat.mod_lt _ (by omega)) =
              ((A :: H) ++ [C])[idx.val + 1]'(by omega) := by
            rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod1]
            exact hVP_eq H (idx.val + 1) (by omega) (by omega)
          rw [he1, he2, hvm]
          exact hHeadAdj idx.val (by omega)
        · by_cases heq_k : idx.val = H.length
          · have he1 := hHeadEdge idx.val (by omega) idx.isLt (Nat.mod_lt _ (by omega))
            have hmod1 : (idx.val + 1) % ((A :: H) ++ (C :: R)).length = H.length + 1 + 0 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hmod2 : (idx.val + 2) % ((A :: H) ++ (C :: R)).length =
                (H.length + 1 + 0 + 1) % ((A :: H) ++ (C :: R)).length := by congr 1; omega
            have he2 : segment ℝ
                (((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                  Nat.mod_lt _ (by omega)))
                (((A :: H) ++ (C :: R))[(idx.val + 2) % ((A :: H) ++ (C :: R)).length]'(
                  Nat.mod_lt _ (by omega))) = segment ℝ C Y := by
              rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod1,
                  hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hmod2,
                  hTail_v0 H 0 (by omega) (by omega) (by omega),
                  hTail_v1 H 0 (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
              exact hV₀_e2 (by omega) (Nat.mod_lt _ (by omega))
            have hvm : ((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                Nat.mod_lt _ (by omega)) = C := by
              rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod1,
                  hTail_v0 H 0 (by omega) (by omega) (by omega)]
              rfl
            rw [he1, he2, hvm]
            exact Set.Subset.trans
              (Set.inter_subset_inter_left _ (hHeadSub idx.val (by omega))) hSCY
          · by_cases hlt_end : idx.val ≤ H.length + R.length
            · set a : ℕ := idx.val - (H.length + 1) with ha_def
              have ha_lt : a < R.length := by omega
              have hidx0 : idx.val = H.length + 1 + a := by omega
              have hidx1 : (idx.val + 1) % ((A :: H) ++ (C :: R)).length =
                  (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length := by congr 1; omega
              have hidx2 : (idx.val + 2) % ((A :: H) ++ (C :: R)).length =
                  (H.length + 1 + a + 2) % ((A :: H) ++ (C :: R)).length := by congr 1; omega
              rw [hGetEq ((A :: H) ++ (C :: R)) idx.isLt (by omega) hidx0,
                  hGetEq ((A :: H) ++ (C :: R)) (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
                    (Nat.mod_lt _ (by omega)) hidx1,
                  hGetEq ((A :: H) ++ (C :: R)) (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
                    (Nat.mod_lt _ (by omega)) hidx2,
                  hTail_v0 H a (by omega) (by omega) (by omega),
                  hTail_v1 H a (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
                  hTail_v2 H a ha_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
              exact hSimp.2.2.1 ⟨2 + a, by omega⟩
            · have hidx_end : idx.val = H.length + 1 + R.length := by
                have := idx.isLt; omega
              have hmod1 : (idx.val + 1) % ((A :: H) ++ (C :: R)).length = 0 := by
                have : idx.val + 1 = ((A :: H) ++ (C :: R)).length := by omega
                rw [this, Nat.mod_self]
              have hmod2 : (idx.val + 2) % ((A :: H) ++ (C :: R)).length =
                  (0 + 1) % ((A :: H) ++ (C :: R)).length := by
                have h1 : idx.val + 2 = 1 + ((A :: H) ++ (C :: R)).length := by omega
                rw [h1, Nat.add_mod_right]
              have he1 : segment ℝ (((A :: H) ++ (C :: R))[idx.val]'idx.isLt)
                  (((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                    Nat.mod_lt _ (by omega))) = segment ℝ X A := by
                have hidx1 : (idx.val + 1) % ((A :: H) ++ (C :: R)).length =
                    (H.length + 1 + R.length + 1) % ((A :: H) ++ (C :: R)).length := by
                  congr 1; omega
                rw [hGetEq ((A :: H) ++ (C :: R)) idx.isLt (by omega) hidx_end,
                    hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hidx1,
                    hTail_v0 H R.length (le_refl _) (by omega) (by omega),
                    hTail_v1 H R.length (le_refl _) (Nat.mod_lt _ (by omega))
                      (Nat.mod_lt _ (by omega))]
                exact hV₀_elast (by omega) (Nat.mod_lt _ (by omega))
              have he2 : segment ℝ
                  (((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                    Nat.mod_lt _ (by omega)))
                  (((A :: H) ++ (C :: R))[(idx.val + 2) % ((A :: H) ++ (C :: R)).length]'(
                    Nat.mod_lt _ (by omega))) =
                  segment ℝ (((A :: H) ++ [C])[0]'(by omega))
                    (((A :: H) ++ [C])[1]'(by omega)) := by
                rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod1,
                    hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hmod2]
                exact hHeadEdge 0 (by omega) (by omega) (Nat.mod_lt _ (by omega))
              have hvm : ((A :: H) ++ (C :: R))[(idx.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                  Nat.mod_lt _ (by omega)) = A := by
                rw [hGetEq ((A :: H) ++ (C :: R)) _ (by omega) hmod1,
                    hVP_eq H 0 (by omega) (by omega)]
                exact hP_zero H (by omega)
              rw [he1, he2, hvm]
              exact Set.Subset.trans
                (Set.inter_subset_inter_right _ (hHeadSub 0 (by omega))) hXAS
      · have hDisjLt : ∀ (i j : Fin ((A :: H) ++ (C :: R)).length),
            i.val < j.val →
            (i.val + 1) % ((A :: H) ++ (C :: R)).length ≠ j.val →
            (j.val + 1) % ((A :: H) ++ (C :: R)).length ≠ i.val →
            Disjoint
              (segment ℝ (((A :: H) ++ (C :: R))[i.val]'i.isLt)
                (((A :: H) ++ (C :: R))[(i.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                  Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
              (segment ℝ (((A :: H) ++ (C :: R))[j.val]'j.isLt)
                (((A :: H) ++ (C :: R))[(j.val + 1) % ((A :: H) ++ (C :: R)).length]'(
                  Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
          intro i j hij hij1 hji1
          by_cases hj_head : j.val ≤ H.length
          · have hmod_i : (i.val + 1) % ((A :: H) ++ (C :: R)).length = i.val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hHeadEdge i.val (by omega) i.isLt _, hHeadEdge j.val hj_head j.isLt _]
            exact hHeadDisj i.val j.val (by omega) (by omega)
          · by_cases hi_head : i.val ≤ H.length
            · rw [hHeadEdge i.val hi_head i.isLt _]
              by_cases hj_CY : j.val = H.length + 1
              · have hmod_i : (i.val + 1) % ((A :: H) ++ (C :: R)).length = i.val + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                have hi_lt_k : i.val + 2 < ((A :: H) ++ [C]).length := by omega
                have hj0 : j.val = H.length + 1 + 0 := by omega
                have hj1 : (j.val + 1) % ((A :: H) ++ (C :: R)).length =
                    (H.length + 1 + 0 + 1) % ((A :: H) ++ (C :: R)).length := by congr 1; omega
                rw [hGetEq ((A :: H) ++ (C :: R)) j.isLt (by omega) hj0,
                    hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hj1,
                    hTail_v0 H 0 (by omega) (by omega) (by omega),
                    hTail_v1 H 0 (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
                    hV₀_e2 (by omega) (Nat.mod_lt _ (by omega))]
                rw [Set.disjoint_left]
                intro x hxP hxCY
                have hxC : x = C :=
                  Set.mem_singleton_iff.mp (hSCY ⟨hHeadSub i.val (by omega) hxP, hxCY⟩)
                subst hxC
                exact hNoC i.val hi_lt_k hxP
              · by_cases hj_end : j.val = H.length + R.length + 1
                · have hmod_j : (j.val + 1) % ((A :: H) ++ (C :: R)).length = 0 := by
                    have : j.val + 1 = ((A :: H) ++ (C :: R)).length := by omega
                    rw [this, Nat.mod_self]
                  have hi_pos : 0 < i.val := by omega
                  have hj0 : j.val = H.length + 1 + R.length := by omega
                  have hj1 : (j.val + 1) % ((A :: H) ++ (C :: R)).length =
                      (H.length + 1 + R.length + 1) % ((A :: H) ++ (C :: R)).length := by
                    congr 1; omega
                  rw [hGetEq ((A :: H) ++ (C :: R)) j.isLt (by omega) hj0,
                      hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hj1,
                      hTail_v0 H R.length (le_refl _) (by omega) (by omega),
                      hTail_v1 H R.length (le_refl _) (Nat.mod_lt _ (by omega))
                        (Nat.mod_lt _ (by omega)),
                      hV₀_elast (by omega) (Nat.mod_lt _ (by omega))]
                  rw [Set.disjoint_left]
                  intro x hxP hxXA
                  have hxA : x = A :=
                    Set.mem_singleton_iff.mp (hXAS ⟨hxXA, hHeadSub i.val (by omega) hxP⟩)
                  subst hxA
                  exact hNoA i.val (by omega) hi_pos hxP
                · set m : ℕ := j.val - (H.length + 2) with hm_def
                  have hm : m + 1 < R.length := by have := j.isLt; omega
                  have hj0 : j.val = H.length + 1 + (m + 1) := by omega
                  have hj1 : (j.val + 1) % ((A :: H) ++ (C :: R)).length =
                      (H.length + 1 + (m + 1) + 1) % ((A :: H) ++ (C :: R)).length := by
                    congr 1; omega
                  rw [hGetEq ((A :: H) ++ (C :: R)) j.isLt (by omega) hj0,
                      hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hj1,
                      hTail_v0 H (m + 1) (by omega) (by omega) (by omega),
                      hTail_v1 H (m + 1) (by omega) (Nat.mod_lt _ (by omega))
                        (Nat.mod_lt _ (by omega)),
                      hV₀_em m hm (by omega) (Nat.mod_lt _ (by omega))]
                  exact Disjoint.mono_left (hHeadSub i.val (by omega)) (hDisjS m hm)
            · set a : ℕ := i.val - (H.length + 1) with ha_def
              set b : ℕ := j.val - (H.length + 1) with hb_def
              have hb_le : b ≤ R.length := by have := j.isLt; omega
              have hab : a < b := by omega
              have ha_le : a ≤ R.length := by omega
              have hi0 : i.val = H.length + 1 + a := by omega
              have hi1 : (i.val + 1) % ((A :: H) ++ (C :: R)).length =
                  (H.length + 1 + a + 1) % ((A :: H) ++ (C :: R)).length := by congr 1; omega
              have hj0 : j.val = H.length + 1 + b := by omega
              have hj1 : (j.val + 1) % ((A :: H) ++ (C :: R)).length =
                  (H.length + 1 + b + 1) % ((A :: H) ++ (C :: R)).length := by congr 1; omega
              rw [hGetEq ((A :: H) ++ (C :: R)) i.isLt (by omega) hi0,
                  hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hi1,
                  hGetEq ((A :: H) ++ (C :: R)) j.isLt (by omega) hj0,
                  hGetEq ((A :: H) ++ (C :: R)) _ (Nat.mod_lt _ (by omega)) hj1,
                  hTail_v0 H a ha_le (by omega) (by omega),
                  hTail_v1 H a ha_le (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
                  hTail_v0 H b hb_le (by omega) (by omega),
                  hTail_v1 H b hb_le (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
              have hmod_iV : (i.val + 1) % ((A :: H) ++ (C :: R)).length = i.val + 1 :=
                Nat.mod_eq_of_lt (by omega)
              have hab1 : a + 1 ≠ b := by omega
              apply hSimp.2.2.2 ⟨2 + a, by omega⟩ ⟨2 + b, by omega⟩
              · dsimp only; omega
              · dsimp only
                rw [Nat.mod_eq_of_lt (by omega)]
                omega
              · dsimp only
                by_cases hbR : b < R.length
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
                · have : 2 + b + 1 = (A :: M :: C :: R).length := by omega
                  rw [this, Nat.mod_self]; omega
        intro i j hne hij1 hji1
        rcases lt_trichotomy i.val j.val with hij | heq | hji
        · exact hDisjLt i j hij hij1 hji1
        · exact absurd heq hne
        · exact (hDisjLt j i hji hji1 hij1).symm

    have hSimp_ACR : SegmentSimple (A :: C :: R) := by
      apply hBuildSimp [] (segment ℝ A C) hXA_AC hAC_CY hDisj_AC
      · intro i hi
        have : i = 0 := by simp at hi; omega
        subst this; exact Set.Subset.rfl
      · intro i hi
        have : i = 0 := by simp at hi; omega
        subst this; exact hAC
      · intro i hi; simp at hi
      · intro i j hij hj; simp at hj; omega
      · intro i hi hpos; simp at hi; omega
      · intro i hi; simp at hi

    have hHeadUnion_empty :
        (⋃ (i : ℕ) (hi : i + 1 < ((A :: ([] : List R3)) ++ [C]).length),
          segment ℝ (((A :: ([] : List R3)) ++ [C])[i]'(by simp at hi ⊢; omega))
            (((A :: ([] : List R3)) ++ [C])[i + 1]'hi)) = segment ℝ A C := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi, hx⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hx
      · intro hx
        exact ⟨0, by simp, hx⟩

    have hHeadUnion_M :
        (⋃ (i : ℕ) (hi : i + 1 < ((A :: [M]) ++ [C]).length),
          segment ℝ (((A :: [M]) ++ [C])[i]'(by simp at hi ⊢; omega))
            (((A :: [M]) ++ [C])[i + 1]'hi)) = segment ℝ A M ∪ segment ℝ M C := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hx⟩
        have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hi01 with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨0, by simp, hx⟩
        · exact ⟨1, by simp, hx⟩

    have hEdge_ACR : plEdgeUnion (A :: C :: R) = plEdgeUnion (A :: M :: C :: R) := by
      change plEdgeUnion ((A :: []) ++ (C :: R)) = plEdgeUnion ((A :: [M]) ++ (C :: R))
      rw [hEdgeUnion_eq [], hEdgeUnion_eq [M], hHeadUnion_empty, hHeadUnion_M, hSegUnion]

    exact ⟨tailUnion, hAM_ne, hAC, hSegUnion, hXA_AC, hAC_CY, hDisj_AC,
      hSimp_ACR, hEdge_ACR, hTailUnion_sub, hEdgeUnion_eq, hBuildSimp⟩

  rcases hComb with ⟨hAM_ne, hAC, hSegUnion, hXA_AC, hAC_CY, hDisj_AC,
    hSimp_ACR, hEdge_ACR, hTailUnion_sub, hEdgeUnion_eq, hBuildSimp⟩

  
  
  
  obtain ⟨u, h, hOrth, hUnit, hh, hu_X, hu_Y, hClear⟩ :
      ∃ (u : R3) (h : ℝ),
        inner ℝ (C - A) u = 0 ∧
        ‖u‖ = 1 ∧
        0 < h ∧
        u ∉ Submodule.span ℝ ({C - A, X - A} : Set R3) ∧
        u ∉ Submodule.span ℝ ({C - A, Y - C} : Set R3) ∧
        (∀ (m : ℕ) (hm : m + 1 < R.length),
          ∀ p ∈ segment ℝ A C, ∀ q ∈ segment ℝ (R[m]'(by omega)) (R[m + 1]'hm),
            h < ‖p - q‖) := by
    obtain ⟨v, hv_def⟩ : ∃ v : R3, v = C - A := ⟨_, rfl⟩
    have hv_ne : v ≠ 0 := by rw [hv_def]; exact sub_ne_zero.mpr hAC.symm
    have hvv_pos : 0 < inner ℝ v v := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv_ne)

    obtain ⟨u₁, hu₁_def⟩ : ∃ u₁ : R3,
        u₁ = (if v 0 ≠ 0 ∨ v 1 ≠ 0 then BraidClosure.mkR3 (-v 1) (v 0) 0
              else BraidClosure.mkR3 1 0 0) := ⟨_, rfl⟩

    have hvu₁ : inner ℝ v u₁ = 0 := by
      rw [hu₁_def]
      split_ifs with h01
      · rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [BraidClosure.mkR3]; ring
      · rw [not_or, not_not, not_not] at h01
        have hv0 : v.ofLp 0 = 0 := h01.1
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [BraidClosure.mkR3, hv0]

    have hu₁_pos : 0 < inner ℝ u₁ u₁ := by
      rw [hu₁_def]
      split_ifs with h01
      · rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [BraidClosure.mkR3]
        rcases h01 with h0 | h1
        · have hsq : 0 < (v.ofLp 0) ^ 2 := sq_pos_of_ne_zero h0
          nlinarith [sq_nonneg (v.ofLp 1)]
        · have hsq : 0 < (v.ofLp 1) ^ 2 := sq_pos_of_ne_zero h1
          nlinarith [sq_nonneg (v.ofLp 0)]
      · rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [BraidClosure.mkR3]

    clear hu₁_def

    obtain ⟨u₂, hu₂_def⟩ : ∃ u₂ : R3, u₂ = crossR3 v u₁ := ⟨_, rfl⟩
    have hvu₂ : inner ℝ v u₂ = 0 := by
      rw [hu₂_def, PiLp.inner_apply, Fin.sum_univ_three]
      simp [crossR3, BraidClosure.mkR3]; ring
    have hu₁u₂ : inner ℝ u₁ u₂ = 0 := by
      rw [hu₂_def, PiLp.inner_apply, Fin.sum_univ_three]
      simp [crossR3, BraidClosure.mkR3]; ring
    have hu₂_pos : 0 < inner ℝ u₂ u₂ := by
      have hlag : inner ℝ u₂ u₂ = inner ℝ v v * inner ℝ u₁ u₁ - (inner ℝ v u₁) ^ 2 := by
        rw [hu₂_def]
        simp only [PiLp.inner_apply, Fin.sum_univ_three, crossR3, BraidClosure.mkR3]
        simp; ring
      rw [hlag, hvu₁]
      nlinarith

    clear hu₂_def

    have hvw : ∀ c : ℝ, inner ℝ v (u₁ + c • u₂) = 0 := by
      intro c
      rw [inner_add_right, real_inner_smul_right, hvu₁, hvu₂]
      ring

    have hw_pos : ∀ c : ℝ, 0 < ‖u₁ + c • u₂‖ := by
      intro c
      have hinner : 0 < inner ℝ (u₁ + c • u₂) (u₁ + c • u₂) := by
        rw [inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_comm u₁ u₂, hu₁u₂]
        nlinarith [sq_nonneg c]
      rw [real_inner_self_eq_norm_sq] at hinner
      have hne : u₁ + c • u₂ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hinner
        norm_num at hinner
      exact norm_pos_iff.mpr hne

    have hSpanAtMostOne : ∀ (z : R3) (c₁ c₂ : ℝ),
        c₁ ≠ c₂ →
        u₁ + c₁ • u₂ ∈ Submodule.span ℝ ({v, z} : Set R3) →
        u₁ + c₂ • u₂ ∈ Submodule.span ℝ ({v, z} : Set R3) →
        False := by
      intro z c₁ c₂ hne hw₁ hw₂
      have hdiff : (c₂ - c₁) • u₂ ∈ Submodule.span ℝ ({v, z} : Set R3) := by
        have heq : (u₁ + c₂ • u₂) - (u₁ + c₁ • u₂) = (c₂ - c₁) • u₂ := by
          ext i; simp; ring
        rw [← heq]
        exact Submodule.sub_mem _ hw₂ hw₁
      have hc_ne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      have hu₂_mem : u₂ ∈ Submodule.span ℝ ({v, z} : Set R3) := by
        have heq : (c₂ - c₁)⁻¹ • ((c₂ - c₁) • u₂) = u₂ := inv_smul_smul₀ hc_ne u₂
        rw [← heq]
        exact Submodule.smul_mem _ (c₂ - c₁)⁻¹ hdiff
      have hu₁_mem : u₁ ∈ Submodule.span ℝ ({v, z} : Set R3) := by
        have heq : (u₁ + c₁ • u₂) - c₁ • u₂ = u₁ := by abel
        rw [← heq]
        exact Submodule.sub_mem _ hw₁ (Submodule.smul_mem _ c₁ hu₂_mem)
      rcases Submodule.mem_span_pair.mp hu₁_mem with ⟨a₁, b₁, heq₁⟩
      rcases Submodule.mem_span_pair.mp hu₂_mem with ⟨a₂, b₂, heq₂⟩
      have hd : b₂ • u₁ - b₁ • u₂ = (b₂ * a₁ - b₁ * a₂) • v := by
        rw [← heq₁, ← heq₂]
        ext i; simp; ring
      have hd_u₂ : inner ℝ (b₂ • u₁ - b₁ • u₂) u₂ = 0 := by
        rw [hd, real_inner_smul_left, hvu₂, mul_zero]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hu₁u₂] at hd_u₂
      have hb₁ : b₁ = 0 := by nlinarith
      rw [hb₁, zero_smul, add_zero] at heq₁
      have hu₁_zero : inner ℝ u₁ u₁ = 0 := by
        calc inner ℝ u₁ u₁ = inner ℝ (a₁ • v) u₁ := by nth_rw 1 [← heq₁]
          _ = a₁ * inner ℝ v u₁ := real_inner_smul_left _ _ _
          _ = 0 := by rw [hvu₁, mul_zero]
      linarith

    have hExistsSlope : ∃ c : ℝ,
        u₁ + c • u₂ ∉ Submodule.span ℝ ({v, X - A} : Set R3) ∧
        u₁ + c • u₂ ∉ Submodule.span ℝ ({v, Y - C} : Set R3) := by
      by_cases h0 : u₁ + (0 : ℝ) • u₂ ∉ Submodule.span ℝ ({v, X - A} : Set R3) ∧
          u₁ + (0 : ℝ) • u₂ ∉ Submodule.span ℝ ({v, Y - C} : Set R3)
      · exact ⟨0, h0⟩
      · by_cases h1 : u₁ + (1 : ℝ) • u₂ ∉ Submodule.span ℝ ({v, X - A} : Set R3) ∧
            u₁ + (1 : ℝ) • u₂ ∉ Submodule.span ℝ ({v, Y - C} : Set R3)
        · exact ⟨1, h1⟩
        · by_cases h2 : u₁ + (2 : ℝ) • u₂ ∉ Submodule.span ℝ ({v, X - A} : Set R3) ∧
              u₁ + (2 : ℝ) • u₂ ∉ Submodule.span ℝ ({v, Y - C} : Set R3)
          · exact ⟨2, h2⟩
          · have hm0 : u₁ + (0 : ℝ) • u₂ ∈ Submodule.span ℝ ({v, X - A} : Set R3) ∨
                u₁ + (0 : ℝ) • u₂ ∈ Submodule.span ℝ ({v, Y - C} : Set R3) := by tauto
            have hm1 : u₁ + (1 : ℝ) • u₂ ∈ Submodule.span ℝ ({v, X - A} : Set R3) ∨
                u₁ + (1 : ℝ) • u₂ ∈ Submodule.span ℝ ({v, Y - C} : Set R3) := by tauto
            have hm2 : u₁ + (2 : ℝ) • u₂ ∈ Submodule.span ℝ ({v, X - A} : Set R3) ∨
                u₁ + (2 : ℝ) • u₂ ∈ Submodule.span ℝ ({v, Y - C} : Set R3) := by tauto
            rcases hm0 with h0a | h0b <;> rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
            · exact False.elim (hSpanAtMostOne (X - A) 0 1 (by norm_num) h0a h1a)
            · exact False.elim (hSpanAtMostOne (X - A) 0 1 (by norm_num) h0a h1a)
            · exact False.elim (hSpanAtMostOne (X - A) 0 2 (by norm_num) h0a h2a)
            · exact False.elim (hSpanAtMostOne (Y - C) 1 2 (by norm_num) h1b h2b)
            · exact False.elim (hSpanAtMostOne (X - A) 1 2 (by norm_num) h1a h2a)
            · exact False.elim (hSpanAtMostOne (Y - C) 0 2 (by norm_num) h0b h2b)
            · exact False.elim (hSpanAtMostOne (Y - C) 0 1 (by norm_num) h0b h1b)
            · exact False.elim (hSpanAtMostOne (Y - C) 0 1 (by norm_num) h0b h1b)

    rcases hExistsSlope with ⟨c₀, hwc_X, hwc_Y⟩
    obtain ⟨u, hu_def⟩ : ∃ u : R3, u = ‖u₁ + c₀ • u₂‖⁻¹ • (u₁ + c₀ • u₂) := ⟨_, rfl⟩
    have hwc_norm : 0 < ‖u₁ + c₀ • u₂‖ := hw_pos c₀
    have hOrth : inner ℝ (C - A) u = 0 := by
      rw [← hv_def, hu_def, real_inner_smul_right, hvw c₀, mul_zero]
    have hUnit : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwc_norm.le),
          inv_mul_cancel₀ hwc_norm.ne']
    have hu_X : u ∉ Submodule.span ℝ ({C - A, X - A} : Set R3) := by
      rw [← hv_def]
      intro hu
      apply hwc_X
      have heq : ‖u₁ + c₀ • u₂‖ • u = u₁ + c₀ • u₂ := by
        rw [hu_def]; exact smul_inv_smul₀ hwc_norm.ne' _
      rw [← heq]
      exact Submodule.smul_mem _ _ hu
    have hu_Y : u ∉ Submodule.span ℝ ({C - A, Y - C} : Set R3) := by
      rw [← hv_def]
      intro hu
      apply hwc_Y
      have heq : ‖u₁ + c₀ • u₂‖ • u = u₁ + c₀ • u₂ := by
        rw [hu_def]; exact smul_inv_smul₀ hwc_norm.ne' _
      rw [← heq]
      exact Submodule.smul_mem _ _ hu

    have hCompactSeg : ∀ x y : R3, IsCompact (segment ℝ x y) := by
      intro x y
      rw [segment_eq_image]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))

    have hExistsClear : ∃ h : ℝ, 0 < h ∧
        ∀ (m : ℕ) (hm : m + 1 < R.length),
          ∀ p ∈ segment ℝ A C, ∀ q ∈ segment ℝ (R[m]'(by omega)) (R[m + 1]'hm),
            h < ‖p - q‖ := by
      by_cases hr2 : 2 ≤ R.length
      · let K : Set R3 :=
          ⋃ (m : Fin (R.length - 1)),
            segment ℝ (R[m.val]'(by omega)) (R[m.val + 1]'(by omega))
        have hK_comp : IsCompact K := isCompact_iUnion (fun _ => hCompactSeg _ _)
        have hProd_comp : IsCompact (segment ℝ A C ×ˢ K) := (hCompactSeg A C).prod hK_comp
        have hProd_ne : (segment ℝ A C ×ˢ K).Nonempty :=
          ⟨(A, R[0]'hr_pos), left_mem_segment ℝ A C,
            Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, left_mem_segment ℝ _ _⟩⟩
        have hf_cont : ContinuousOn (fun x : R3 × R3 => ‖x.1 - x.2‖) (segment ℝ A C ×ˢ K) :=
          ((continuous_fst.sub continuous_snd).norm).continuousOn
        obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin⟩ := hProd_comp.exists_isMinOn hProd_ne hf_cont
        rcases Set.mem_iUnion.mp hq₀ with ⟨m₀, hq₀_m⟩
        have hpq_ne : p₀ ≠ q₀ := by
          intro heq; subst heq
          exact Set.disjoint_left.mp (hDisj_AC m₀.val (by omega)) hp₀ hq₀_m
        have hd₀ : 0 < ‖p₀ - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq_ne)
        refine ⟨‖p₀ - q₀‖ / 2, by linarith, ?_⟩
        intro m hm p hp q hq
        have hqK : q ∈ K := Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, hq⟩
        have hle : ‖p₀ - q₀‖ ≤ ‖p - q‖ := isMinOn_iff.mp hMin (p, q) ⟨hp, hqK⟩
        linarith
      · refine ⟨1 / 2, by norm_num, ?_⟩
        intro m hm; omega

    rcases hExistsClear with ⟨h, hh, hClear⟩
    exact ⟨u, h, hOrth, hUnit, hh, hu_X, hu_Y, hClear⟩

  
  
  
  obtain ⟨B, hB_def⟩ : ∃ B : R3, B = M + h • u := ⟨_, rfl⟩

  have hGeom :
      (A ≠ B ∧ B ≠ C ∧ M ≠ B) ∧
      (¬ Collinear ℝ ({A, B, C} : Set R3) ∧
        ¬ Collinear ℝ ({A, M, B} : Set R3) ∧
        ¬ Collinear ℝ ({M, B, C} : Set R3)) ∧
      (segment ℝ A B ∩ segment ℝ B C ⊆ {B} ∧
        segment ℝ A M ∩ segment ℝ M B ⊆ {M} ∧
        segment ℝ M B ∩ segment ℝ B C ⊆ {B} ∧
        Disjoint (segment ℝ A M) (segment ℝ B C)) ∧
      (C ∉ convexHull ℝ ({A, M, B} : Set R3) ∧
        A ∉ convexHull ℝ ({M, B, C} : Set R3) ∧
        convexHull ℝ ({A, M, B} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) ∧
        convexHull ℝ ({M, B, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3)) ∧
      ((segment ℝ A B ∪ segment ℝ B C) ∩ convexHull ℝ ({A, M, B} : Set R3) = segment ℝ A B ∧
        segment ℝ A C ∩ convexHull ℝ ({M, B, C} : Set R3) = segment ℝ M C) ∧
      (∀ p ∈ convexHull ℝ ({A, B, C} : Set R3),
        ∃ q ∈ segment ℝ A C, ∃ t ∈ Set.Icc (0 : ℝ) h, p = q + t • u) := by
    have hMid_copy : M ∈ openSegment ℝ A C := hMid
    rcases hMid_copy with ⟨a₀, lam, ha₀, hlam, hsum₀, hM_eq⟩
    have hlam_lt1 : lam < 1 := by linarith
    have hv_ne : C - A ≠ 0 := sub_ne_zero.mpr hAC.symm
    have hvv_pos : 0 < inner ℝ (C - A) (C - A) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv_ne)

    have hCombSub : ∀ (x y : R3) {a b : ℝ},
        a + b = 1 → (a • x + b • y) - A = a • (x - A) + b • (y - A) := by
      intro x y a b hab
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      ext i; simp; ring

    obtain ⟨σ, hσ_def⟩ : ∃ σ : R3 → ℝ,
        σ = fun p => inner ℝ (p - A) (C - A) / inner ℝ (C - A) (C - A) := ⟨_, rfl⟩
    obtain ⟨τ, hτ_def⟩ : ∃ τ : R3 → ℝ, τ = fun p => inner ℝ (p - A) u := ⟨_, rfl⟩

    have hσ_aff : ∀ (x y : R3) {a b : ℝ},
        a + b = 1 → σ (a • x + b • y) = a * σ x + b * σ y := by
      intro x y a b hab
      rw [hσ_def]
      dsimp only
      rw [hCombSub x y hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring

    have hτ_aff : ∀ (x y : R3) {a b : ℝ},
        a + b = 1 → τ (a • x + b • y) = a * τ x + b * τ y := by
      intro x y a b hab
      rw [hτ_def]
      dsimp only
      rw [hCombSub x y hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]

    have hτ_diff : ∀ x y : R3, inner ℝ (x - y) u = τ x - τ y := by
      intro x y
      rw [hτ_def]
      dsimp only
      have hsub : x - y = (x - A) - (y - A) := by abel
      rw [hsub, inner_sub_left]

    have hσA : σ A = 0 := by rw [hσ_def]; simp
    have hτA : τ A = 0 := by rw [hτ_def]; simp
    have hσC : σ C = 1 := by
      rw [hσ_def]; dsimp only
      exact div_self hvv_pos.ne'
    have hτC : τ C = 0 := by rw [hτ_def]; exact hOrth

    have hM_sub : M - A = lam • (C - A) := by
      rw [← hM_eq, hCombSub A C hsum₀]; simp
    have hCM_sub : C - M = a₀ • (C - A) := by
      have hsub : C - M = (C - A) - (M - A) := by abel
      rw [hsub, hM_sub]
      have ha_eq : a₀ = 1 - lam := by linarith
      rw [ha_eq, sub_smul, one_smul]

    have hσM : σ M = lam := by
      rw [← hM_eq, hσ_aff A C hsum₀, hσA, hσC]; ring
    have hτM : τ M = 0 := by
      rw [← hM_eq, hτ_aff A C hsum₀, hτA, hτC]; ring

    have hσB : σ B = lam := by
      rw [hB_def, hσ_def]; dsimp only
      have hsub : M + h • u - A = (M - A) + h • u := by abel
      have huv : inner ℝ u (C - A) = 0 := by rw [real_inner_comm]; exact hOrth
      rw [hsub, inner_add_left, real_inner_smul_left, huv, mul_zero, add_zero]
      rw [← hσM, hσ_def]

    have hτB : τ B = h := by
      rw [hB_def, hτ_def]; dsimp only
      have hsub : M + h • u - A = (M - A) + h • u := by abel
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hUnit]; norm_num
      rw [hsub, inner_add_left, real_inner_smul_left, huu, mul_one]
      have hM0 : inner ℝ (M - A) u = 0 := by rw [← hτM, hτ_def]
      linarith

    clear hσ_def hτ_def

    have hAB_ne : A ≠ B := by intro heq; have := congrArg τ heq; linarith [hτA, hτB]
    have hBC_ne : B ≠ C := by intro heq; have := congrArg τ heq; linarith [hτB, hτC]
    have hMB_ne : M ≠ B := by intro heq; have := congrArg τ heq; linarith [hτM, hτB]

    have hNonColHelper : ∀ (S : Set R3) (P Q : R3) (c : ℝ),
        P ∈ S → Q ∈ S → B ∈ S → Q - P = c • (C - A) → c ≠ 0 → τ P = 0 →
        ¬ Collinear ℝ S := by
      intro S P Q c hP hQ hBS hQP hc hτP hCol
      rw [collinear_iff_of_mem hP] at hCol
      rcases hCol with ⟨w₀, hw₀⟩
      rcases hw₀ Q hQ with ⟨r₁, hr₁⟩
      rcases hw₀ B hBS with ⟨r₂, hr₂⟩
      have hr₁w : r₁ • w₀ = c • (C - A) := by
        calc r₁ • w₀ = (r₁ • w₀ +ᵥ P) - P := by simp [vadd_eq_add]
          _ = Q - P := by rw [← hr₁]
          _ = c • (C - A) := hQP
      have hr₁_ne : r₁ ≠ 0 := by
        intro hr0
        rw [hr0, zero_smul] at hr₁w
        rcases smul_eq_zero.mp hr₁w.symm with hc0 | hv0
        · exact hc hc0
        · exact hv_ne hv0
      have hw_eq : w₀ = (r₁⁻¹ * c) • (C - A) := by
        calc w₀ = r₁⁻¹ • (r₁ • w₀) := (inv_smul_smul₀ hr₁_ne w₀).symm
          _ = r₁⁻¹ • (c • (C - A)) := by rw [hr₁w]
          _ = (r₁⁻¹ * c) • (C - A) := smul_smul _ _ _
      have hBP_eq : B - P = (r₂ * (r₁⁻¹ * c)) • (C - A) := by
        calc B - P = (r₂ • w₀ +ᵥ P) - P := by rw [← hr₂]
          _ = r₂ • w₀ := by simp [vadd_eq_add]
          _ = r₂ • ((r₁⁻¹ * c) • (C - A)) := by rw [hw_eq]
          _ = (r₂ * (r₁⁻¹ * c)) • (C - A) := smul_smul _ _ _
      have hBP_u1 : inner ℝ (B - P) u = h := by
        rw [hτ_diff B P]; linarith [hτB, hτP]
      have hBP_u2 : inner ℝ (B - P) u = 0 := by
        rw [hBP_eq, real_inner_smul_left, hOrth, mul_zero]
      linarith

    have hNonCol_ABC : ¬ Collinear ℝ ({A, B, C} : Set R3) :=
      hNonColHelper _ A C 1 (by simp) (by simp) (by simp) (by simp) one_ne_zero hτA
    have hNonCol_AMB : ¬ Collinear ℝ ({A, M, B} : Set R3) :=
      hNonColHelper _ A M lam (by simp) (by simp) (by simp) hM_sub hlam.ne' hτA
    have hNonCol_MBC : ¬ Collinear ℝ ({M, B, C} : Set R3) :=
      hNonColHelper _ M C a₀ (by simp) (by simp) (by simp) hCM_sub ha₀.ne' hτM

    have hInt_AB_BC : segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
      rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
      have hσ1 : σ p = b₁ * lam := by rw [← hp₁, hσ_aff A B hab₁, hσA, hσB]; ring
      have hσ2 : σ p = a₂ * lam + b₂ := by rw [← hp₂, hσ_aff B C hab₂, hσB, hσC]; ring
      have hb₂0 : b₂ = 0 := by nlinarith
      have ha₂1 : a₂ = 1 := by linarith
      rw [Set.mem_singleton_iff, ← hp₂, ha₂1, hb₂0, one_smul, zero_smul, add_zero]

    have hInt_AM_MB : segment ℝ A M ∩ segment ℝ M B ⊆ {M} := by
      rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
      have hτ1 : τ p = 0 := by rw [← hp₁, hτ_aff A M hab₁, hτA, hτM]; ring
      have hτ2 : τ p = b₂ * h := by rw [← hp₂, hτ_aff M B hab₂, hτM, hτB]; ring
      have hb₂0 : b₂ = 0 := by nlinarith
      have ha₂1 : a₂ = 1 := by linarith
      rw [Set.mem_singleton_iff, ← hp₂, ha₂1, hb₂0, one_smul, zero_smul, add_zero]

    have hInt_MB_BC : segment ℝ M B ∩ segment ℝ B C ⊆ {B} := by
      rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
      have hσ1 : σ p = lam := by
        rw [← hp₁, hσ_aff M B hab₁, hσM, hσB]
        calc a₁ * lam + b₁ * lam = (a₁ + b₁) * lam := by ring
          _ = lam := by rw [hab₁, one_mul]
      have hσ2 : σ p = a₂ * lam + b₂ := by rw [← hp₂, hσ_aff B C hab₂, hσB, hσC]; ring
      have hb₂0 : b₂ = 0 := by nlinarith
      have ha₂1 : a₂ = 1 := by linarith
      rw [Set.mem_singleton_iff, ← hp₂, ha₂1, hb₂0, one_smul, zero_smul, add_zero]

    have hDisj_AM_BC : Disjoint (segment ℝ A M) (segment ℝ B C) := by
      rw [Set.disjoint_left]
      rintro p ⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩
      have hσ1 : σ p = b₁ * lam := by rw [← hp₁, hσ_aff A M hab₁, hσA, hσM]; ring
      have hτ1 : τ p = 0 := by rw [← hp₁, hτ_aff A M hab₁, hτA, hτM]; ring
      have hσ2 : σ p = a₂ * lam + b₂ := by rw [← hp₂, hσ_aff B C hab₂, hσB, hσC]; ring
      have hτ2 : τ p = a₂ * h := by rw [← hp₂, hτ_aff B C hab₂, hτB, hτC]; ring
      have ha₂0 : a₂ = 0 := by nlinarith
      have hb₂1 : b₂ = 1 := by linarith
      nlinarith

    have hM_in_AC : M ∈ segment ℝ A C := openSegment_subset_segment ℝ A C hMid
    have hAC_sub_ABC : segment ℝ A C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)
    have hAB_sub_AMB : segment ℝ A B ⊆ convexHull ℝ ({A, M, B} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)
    have hMC_sub_MBC : segment ℝ M C ⊆ convexHull ℝ ({M, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)

    have hΔL_sub_Δ : convexHull ℝ ({A, M, B} : Set R3) ⊆
        convexHull ℝ ({A, B, C} : Set R3) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact subset_convexHull ℝ _ (by simp)
      · rw [hx]; exact hAC_sub_ABC hM_in_AC
      · rw [hx]; exact subset_convexHull ℝ _ (by simp)

    have hΔR_sub_Δ : convexHull ℝ ({M, B, C} : Set R3) ⊆
        convexHull ℝ ({A, B, C} : Set R3) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact hAC_sub_ABC hM_in_AC
      · rw [hx]; exact subset_convexHull ℝ _ (by simp)
      · rw [hx]; exact subset_convexHull ℝ _ (by simp)

    have hProj : ∀ p ∈ convexHull ℝ ({A, B, C} : Set R3),
        ∃ q ∈ segment ℝ A C, ∃ t ∈ Set.Icc (0 : ℝ) h, p = q + t • u := by
      suffices hsub : convexHull ℝ ({A, B, C} : Set R3) ⊆
          {p | ∃ q ∈ segment ℝ A C, ∃ t ∈ Set.Icc (0 : ℝ) h, p = q + t • u} from
        fun p hp => hsub hp
      apply convexHull_min
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx
        · rw [hx]; exact ⟨A, left_mem_segment ℝ A C, 0, ⟨le_refl 0, hh.le⟩, by simp⟩
        · rw [hx]; exact ⟨M, hM_in_AC, h, ⟨hh.le, le_refl h⟩, hB_def⟩
        · rw [hx]; exact ⟨C, right_mem_segment ℝ A C, 0, ⟨le_refl 0, hh.le⟩, by simp⟩
      · rintro x ⟨q₁, hq₁, t₁, ⟨ht₁0, ht₁h⟩, rfl⟩ y ⟨q₂, hq₂, t₂, ⟨ht₂0, ht₂h⟩, rfl⟩ a b ha hb hab
        refine ⟨a • q₁ + b • q₂, convex_segment A C hq₁ hq₂ ha hb hab,
          a * t₁ + b * t₂, ⟨by positivity, by nlinarith⟩, ?_⟩
        ext i; simp; ring

    have hΔL_le : ∀ p ∈ convexHull ℝ ({A, M, B} : Set R3), σ p ≤ lam := by
      suffices hsub : convexHull ℝ ({A, M, B} : Set R3) ⊆ {p | σ p ≤ lam} from
        fun p hp => hsub hp
      apply convexHull_min
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx
        · rw [hx]; change σ A ≤ lam; linarith [hσA]
        · rw [hx]; change σ M ≤ lam; linarith [hσM]
        · rw [hx]; change σ B ≤ lam; linarith [hσB]
      · intro x hx y hy a b ha hb hab
        change σ (a • x + b • y) ≤ lam
        rw [hσ_aff x y hab]
        change σ x ≤ lam at hx
        change σ y ≤ lam at hy
        nlinarith

    have hΔR_ge : ∀ p ∈ convexHull ℝ ({M, B, C} : Set R3), lam ≤ σ p := by
      suffices hsub : convexHull ℝ ({M, B, C} : Set R3) ⊆ {p | lam ≤ σ p} from
        fun p hp => hsub hp
      apply convexHull_min
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx
        · rw [hx]; change lam ≤ σ M; linarith [hσM]
        · rw [hx]; change lam ≤ σ B; linarith [hσB]
        · rw [hx]; change lam ≤ σ C; linarith [hσC]
      · intro x hx y hy a b ha hb hab
        change lam ≤ σ (a • x + b • y)
        rw [hσ_aff x y hab]
        change lam ≤ σ x at hx
        change lam ≤ σ y at hy
        nlinarith

    have hC_not_ΔL : C ∉ convexHull ℝ ({A, M, B} : Set R3) := by
      intro hC; have := hΔL_le C hC; linarith [hσC]

    have hA_not_ΔR : A ∉ convexHull ℝ ({M, B, C} : Set R3) := by
      intro hA; have := hΔR_ge A hA; linarith [hσA]

    have hAB_BC_ΔL :
        (segment ℝ A B ∪ segment ℝ B C) ∩ convexHull ℝ ({A, M, B} : Set R3) = segment ℝ A B := by
      apply Set.Subset.antisymm
      · rintro p ⟨hp_seg | hp_seg, hp_hull⟩
        · exact hp_seg
        · rcases hp_seg with ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩
          have hσ2 : σ p = a₂ * lam + b₂ := by rw [← hp₂, hσ_aff B C hab₂, hσB, hσC]; ring
          have hle := hΔL_le p hp_hull
          have hb₂0 : b₂ = 0 := by nlinarith
          have ha₂1 : a₂ = 1 := by linarith
          have hpB : p = B := by rw [← hp₂, ha₂1, hb₂0, one_smul, zero_smul, add_zero]
          rw [hpB]
          exact right_mem_segment ℝ A B
      · intro p hp
        exact ⟨Or.inl hp, hAB_sub_AMB hp⟩

    have hAC_ΔR :
        segment ℝ A C ∩ convexHull ℝ ({M, B, C} : Set R3) = segment ℝ M C := by
      apply Set.Subset.antisymm
      · rintro p ⟨hpAC, hpR⟩
        rw [← hSegUnion] at hpAC
        rcases hpAC with hpAM | hpMC
        · rcases hpAM with ⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩
          have hσ1 : σ p = b₁ * lam := by rw [← hp₁, hσ_aff A M hab₁, hσA, hσM]; ring
          have hge := hΔR_ge p hpR
          have ha₁0 : a₁ = 0 := by nlinarith
          have hb₁1 : b₁ = 1 := by linarith
          have hpM : p = M := by rw [← hp₁, ha₁0, hb₁1, zero_smul, one_smul, zero_add]
          rw [hpM]
          exact left_mem_segment ℝ M C
        · exact hpMC
      · intro p hp
        refine ⟨?_, hMC_sub_MBC hp⟩
        rw [← hSegUnion]
        exact Or.inr hp

    exact ⟨⟨hAB_ne, hBC_ne, hMB_ne⟩,
      ⟨hNonCol_ABC, hNonCol_AMB, hNonCol_MBC⟩,
      ⟨hInt_AB_BC, hInt_AM_MB, hInt_MB_BC, hDisj_AM_BC⟩,
      ⟨hC_not_ΔL, hA_not_ΔR, hΔL_sub_Δ, hΔR_sub_Δ⟩,
      ⟨hAB_BC_ΔL, hAC_ΔR⟩,
      hProj⟩

  clear hB_def
  rcases hGeom with ⟨⟨hAB_ne, hBC_ne, hMB_ne⟩,
    ⟨hNonCol_ABC, hNonCol_AMB, hNonCol_MBC⟩,
    ⟨hInt_AB_BC, hInt_AM_MB, hInt_MB_BC, hDisj_AM_BC⟩,
    ⟨hC_not_ΔL, hA_not_ΔR, hΔL_sub_Δ, hΔR_sub_Δ⟩,
    ⟨hAB_BC_ΔL, hAC_ΔR⟩,
    hProj⟩

  
  
  
  obtain ⟨Δ, hΔ_def⟩ : ∃ Δ : Set R3, Δ = convexHull ℝ ({A, B, C} : Set R3) := ⟨_, rfl⟩
  obtain ⟨Δ_L, hΔL_def⟩ : ∃ Δ_L : Set R3, Δ_L = convexHull ℝ ({A, M, B} : Set R3) := ⟨_, rfl⟩
  obtain ⟨Δ_R, hΔR_def⟩ : ∃ Δ_R : Set R3, Δ_R = convexHull ℝ ({M, B, C} : Set R3) := ⟨_, rfl⟩

  have hAC_sub_Δ : segment ℝ A C ⊆ Δ := by
    rw [hΔ_def]; exact segment_subset_convexHull (by simp) (by simp)
  have hAB_sub_Δ : segment ℝ A B ⊆ Δ := by
    rw [hΔ_def]; exact segment_subset_convexHull (by simp) (by simp)
  have hBC_sub_Δ : segment ℝ B C ⊆ Δ := by
    rw [hΔ_def]; exact segment_subset_convexHull (by simp) (by simp)
  have hAB_sub_ΔL : segment ℝ A B ⊆ Δ_L := by
    rw [hΔL_def]; exact segment_subset_convexHull (by simp) (by simp)
  have hAM_sub_ΔL : segment ℝ A M ⊆ Δ_L := by
    rw [hΔL_def]; exact segment_subset_convexHull (by simp) (by simp)
  have hMB_sub_ΔL : segment ℝ M B ⊆ Δ_L := by
    rw [hΔL_def]; exact segment_subset_convexHull (by simp) (by simp)
  have hMB_sub_ΔR : segment ℝ M B ⊆ Δ_R := by
    rw [hΔR_def]; exact segment_subset_convexHull (by simp) (by simp)
  have hBC_sub_ΔR : segment ℝ B C ⊆ Δ_R := by
    rw [hΔR_def]; exact segment_subset_convexHull (by simp) (by simp)

  rw [← hΔ_def] at hProj hΔL_sub_Δ hΔR_sub_Δ
  rw [← hΔL_def] at hC_not_ΔL hΔL_sub_Δ hAB_BC_ΔL
  rw [← hΔR_def] at hA_not_ΔR hΔR_sub_Δ hAC_ΔR

  have hXA_Δ : segment ℝ X A ∩ Δ ⊆ {A} := by
    rintro p ⟨hpXA, hpΔ⟩
    rcases hProj p hpΔ with ⟨q, hqAC, t, _, rfl⟩
    have hq_mem : q ∈ segment ℝ A C := hqAC
    have hp_mem : q + t • u ∈ segment ℝ X A := hpXA
    rcases hpXA with ⟨a₁, b₁, _, _, hab₁, hp₁⟩
    rcases hqAC with ⟨a₂, b₂, _, _, hab₂, hq₂⟩
    have htu : (-b₂) • (C - A) + a₁ • (X - A) = t • u := by
      have hb₁_eq : b₁ = 1 - a₁ := by linarith
      have ha₂_eq : a₂ = 1 - b₂ := by linarith
      have hdiff : (a₁ • X + b₁ • A) - (a₂ • A + b₂ • C) = t • u := by
        rw [hp₁, hq₂]; abel
      rw [← hdiff, hb₁_eq, ha₂_eq]
      ext i; simp; ring
    have ht0 : t = 0 := by
      by_contra ht_ne
      apply hu_X
      have hmem : t • u ∈ Submodule.span ℝ ({C - A, X - A} : Set R3) :=
        Submodule.mem_span_pair.mpr ⟨-b₂, a₁, htu⟩
      have heq : t⁻¹ • (t • u) = u := inv_smul_smul₀ ht_ne u
      rw [← heq]
      exact Submodule.smul_mem _ t⁻¹ hmem
    subst ht0
    simp only [zero_smul, add_zero] at hp_mem ⊢
    exact hXA_AC ⟨hp_mem, hq_mem⟩

  have hΔ_CY : Δ ∩ segment ℝ C Y ⊆ {C} := by
    rintro p ⟨hpΔ, hpCY⟩
    rcases hProj p hpΔ with ⟨q, hqAC, t, _, rfl⟩
    have hq_mem : q ∈ segment ℝ A C := hqAC
    have hp_mem : q + t • u ∈ segment ℝ C Y := hpCY
    rcases hpCY with ⟨a₁, b₁, _, _, hab₁, hp₁⟩
    rcases hqAC with ⟨a₂, b₂, _, _, hab₂, hq₂⟩
    have htu : a₂ • (C - A) + b₁ • (Y - C) = t • u := by
      have ha₁_eq : a₁ = 1 - b₁ := by linarith
      have hb₂_eq : b₂ = 1 - a₂ := by linarith
      have hdiff : (a₁ • C + b₁ • Y) - (a₂ • A + b₂ • C) = t • u := by
        rw [hp₁, hq₂]; abel
      rw [← hdiff, ha₁_eq, hb₂_eq]
      ext i; simp; ring
    have ht0 : t = 0 := by
      by_contra ht_ne
      apply hu_Y
      have hmem : t • u ∈ Submodule.span ℝ ({C - A, Y - C} : Set R3) :=
        Submodule.mem_span_pair.mpr ⟨a₂, b₁, htu⟩
      have heq : t⁻¹ • (t • u) = u := inv_smul_smul₀ ht_ne u
      rw [← heq]
      exact Submodule.smul_mem _ t⁻¹ hmem
    subst ht0
    simp only [zero_smul, add_zero] at hp_mem ⊢
    exact hAC_CY ⟨hq_mem, hp_mem⟩

  have hDisj_Δ : ∀ (m : ℕ) (hm : m + 1 < R.length),
      Disjoint Δ (segment ℝ (R[m]'(by omega)) (R[m + 1]'hm)) := by
    intro m hm
    rw [Set.disjoint_left]
    intro p hpΔ hpR
    rcases hProj p hpΔ with ⟨q, hqAC, t, ⟨ht0, hth⟩, rfl⟩
    have hlt := hClear m hm q hqAC (q + t • u) hpR
    have hnorm : ‖q - (q + t • u)‖ = t := by
      have hsub : q - (q + t • u) = (-t) • u := by ext i; simp
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, hUnit, mul_one]
    linarith

  have hHeadUnion_empty :
      (⋃ (i : ℕ) (hi : i + 1 < ((A :: ([] : List R3)) ++ [C]).length),
        segment ℝ (((A :: ([] : List R3)) ++ [C])[i]'(by simp at hi ⊢; omega))
          (((A :: ([] : List R3)) ++ [C])[i + 1]'hi)) = segment ℝ A C := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hx
    · intro hx
      exact ⟨0, by simp, hx⟩

  have hHeadUnion_B :
      (⋃ (i : ℕ) (hi : i + 1 < ((A :: [B]) ++ [C]).length),
        segment ℝ (((A :: [B]) ++ [C])[i]'(by simp at hi ⊢; omega))
          (((A :: [B]) ++ [C])[i + 1]'hi)) = segment ℝ A B ∪ segment ℝ B C := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi, hx⟩
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨0, by simp, hx⟩
      · exact ⟨1, by simp, hx⟩

  have hSimp_ABC : SegmentSimple (A :: B :: C :: R) := by
    apply hBuildSimp [B] Δ hXA_Δ hΔ_CY hDisj_Δ
    · intro i hi
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl
      · exact hAB_sub_Δ
      · exact hBC_sub_Δ
    · intro i hi
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl
      · exact hAB_ne
      · exact hBC_ne
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact hInt_AB_BC
    · intro i j hij hj; simp at hj; omega
    · intro i hi hpos
      have hi1 : i = 1 := by simp at hi; omega
      subst hi1
      intro hA
      exact hA_not_ΔR (hBC_sub_ΔR hA)
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      intro hC
      exact hC_not_ΔL (hAB_sub_ΔL hC)

  have hHull_ABC : plEdgeUnion (A :: C :: R) ∩ Δ = segment ℝ A C := by
    apply Set.Subset.antisymm
    · intro x ⟨hxE, hxΔ⟩
      change x ∈ plEdgeUnion ((A :: []) ++ (C :: R)) at hxE
      rw [hEdgeUnion_eq [], hHeadUnion_empty] at hxE
      rcases hxE with hxAC | hxTail
      · exact hxAC
      · rcases hTailUnion_sub hxTail with (hxCY | hxXA) | hxInt
        · have hxC : x = C := Set.mem_singleton_iff.mp (hΔ_CY ⟨hxΔ, hxCY⟩)
          rw [hxC]; exact right_mem_segment ℝ A C
        · have hxA : x = A := Set.mem_singleton_iff.mp (hXA_Δ ⟨hxXA, hxΔ⟩)
          rw [hxA]; exact left_mem_segment ℝ A C
        · rcases Set.mem_iUnion.mp hxInt with ⟨m, hm_mem⟩
          rcases Set.mem_iUnion.mp hm_mem with ⟨hm, hxR⟩
          exact False.elim (Set.disjoint_left.mp (hDisj_Δ m hm) hxΔ hxR)
    · intro x hxAC
      refine ⟨?_, hAC_sub_Δ hxAC⟩
      change x ∈ plEdgeUnion ((A :: []) ++ (C :: R))
      rw [hEdgeUnion_eq [], hHeadUnion_empty]
      exact Or.inl hxAC

  have hSimp_AMBC : SegmentSimple (A :: M :: B :: C :: R) := by
    apply hBuildSimp [M, B] Δ hXA_Δ hΔ_CY hDisj_Δ
    · intro i hi
      have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi012 with rfl | rfl | rfl
      · exact Set.Subset.trans hAM_sub_ΔL hΔL_sub_Δ
      · exact Set.Subset.trans hMB_sub_ΔL hΔL_sub_Δ
      · exact hBC_sub_Δ
    · intro i hi
      have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi012 with rfl | rfl | rfl
      · exact hAM_ne
      · exact hMB_ne
      · exact hBC_ne
    · intro i hi
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl
      · exact hInt_AM_MB
      · exact hInt_MB_BC
    · intro i j hij hj
      have hij02 : i = 0 ∧ j = 2 := by simp at hj; omega
      rcases hij02 with ⟨rfl, rfl⟩
      exact hDisj_AM_BC
    · intro i hi hpos
      have hi12 : i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi12 with rfl | rfl
      · intro hA; exact hA_not_ΔR (hMB_sub_ΔR hA)
      · intro hA; exact hA_not_ΔR (hBC_sub_ΔR hA)
    · intro i hi
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl
      · intro hC; exact hC_not_ΔL (hAM_sub_ΔL hC)
      · intro hC; exact hC_not_ΔL (hMB_sub_ΔL hC)

  have hHull_AMB : plEdgeUnion (A :: B :: C :: R) ∩ Δ_L = segment ℝ A B := by
    apply Set.Subset.antisymm
    · intro x ⟨hxE, hxΔL⟩
      have hxΔ : x ∈ Δ := hΔL_sub_Δ hxΔL
      change x ∈ plEdgeUnion ((A :: [B]) ++ (C :: R)) at hxE
      rw [hEdgeUnion_eq [B], hHeadUnion_B] at hxE
      rcases hxE with hxHead | hxTail
      · have : x ∈ (segment ℝ A B ∪ segment ℝ B C) ∩ Δ_L := ⟨hxHead, hxΔL⟩
        rwa [hAB_BC_ΔL] at this
      · rcases hTailUnion_sub hxTail with (hxCY | hxXA) | hxInt
        · have hxC : x = C := Set.mem_singleton_iff.mp (hΔ_CY ⟨hxΔ, hxCY⟩)
          subst hxC
          exact False.elim (hC_not_ΔL hxΔL)
        · have hxA : x = A := Set.mem_singleton_iff.mp (hXA_Δ ⟨hxXA, hxΔ⟩)
          rw [hxA]; exact left_mem_segment ℝ A B
        · rcases Set.mem_iUnion.mp hxInt with ⟨m, hm_mem⟩
          rcases Set.mem_iUnion.mp hm_mem with ⟨hm, hxR⟩
          exact False.elim (Set.disjoint_left.mp (hDisj_Δ m hm) hxΔ hxR)
    · intro x hxAB
      refine ⟨?_, hAB_sub_ΔL hxAB⟩
      change x ∈ plEdgeUnion ((A :: [B]) ++ (C :: R))
      rw [hEdgeUnion_eq [B], hHeadUnion_B]
      exact Or.inl (Or.inl hxAB)

  have hHull_MBC : plEdgeUnion (A :: M :: C :: R) ∩ Δ_R = segment ℝ M C := by
    calc plEdgeUnion (A :: M :: C :: R) ∩ Δ_R
        = plEdgeUnion (A :: C :: R) ∩ (Δ ∩ Δ_R) := by
            rw [← hEdge_ACR, Set.inter_eq_self_of_subset_right hΔR_sub_Δ]
      _ = (plEdgeUnion (A :: C :: R) ∩ Δ) ∩ Δ_R := (Set.inter_assoc _ _ _).symm
      _ = segment ℝ A C ∩ Δ_R := by rw [hHull_ABC]
      _ = segment ℝ M C := hAC_ΔR

  rw [hΔ_def] at hHull_ABC
  rw [hΔL_def] at hHull_AMB
  rw [hΔR_def] at hHull_MBC
  exact ⟨B, ⟨hSimp_ACR, hEdge_ACR⟩, ⟨hSimp_ABC, hNonCol_ABC, hHull_ABC⟩,
    ⟨hSimp_AMBC, hNonCol_AMB, hHull_AMB⟩, ⟨hNonCol_MBC, hHull_MBC⟩⟩


theorem reduced_segment_simple_dihedral_match (U₁ U₂ : List R3)
    (hRed₁ : IsReducedSegmentSimple U₁)
    (hRed₂ : IsReducedSegmentSimple U₂)
    (hEdge : plEdgeUnion U₁ = plEdgeUnion U₂) :
    ∃ k : ℕ, k ≤ U₂.length ∧
      (U₁ = U₂.drop k ++ U₂.take k ∨
       U₁ = U₂.reverse.drop k ++ U₂.reverse.take k) :=
by
  have hGetEq : ∀ {L : List R3} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl
  have hSegClosed : ∀ x y : R3, IsClosed (segment ℝ x y) := by
    intro x y
    rw [← closure_openSegment]
    exact isClosed_closure
  have hInterOther : ∀ {W : List R3}, SegmentSimple W → ∀ (j r : Fin W.length), r ≠ j →
      ∀ {q : R3},
        q ∈ segment ℝ (W[j.val]'j.isLt)
          (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
        q ∈ segment ℝ (W[r.val]'r.isLt)
          (W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) →
        q = W[j.val]'j.isLt ∨
          q = W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by
    intro W hSegW j r hrj q hqj hqr
    have hjr_val : j.val ≠ r.val := fun h => hrj (Fin.ext h.symm)
    by_cases h1 : (j.val + 1) % W.length = r.val
    · right
      have hr0 : W[r.val]'r.isLt =
          W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
        hGetEq _ _ h1.symm
      have hr1_idx : (r.val + 1) % W.length = (j.val + 2) % W.length := by
        rw [← h1, Nat.mod_add_mod]
      have hr1 : W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          W[(j.val + 2) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
        hGetEq _ _ hr1_idx
      rw [hr0, hr1] at hqr
      exact hSegW.2.2.1 j ⟨hqj, hqr⟩
    · by_cases h2 : (r.val + 1) % W.length = j.val
      · left
        have hj0 : W[j.val]'j.isLt =
            W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) :=
          hGetEq _ _ h2.symm
        have hj1_idx : (j.val + 1) % W.length = (r.val + 2) % W.length := by
          rw [← h2, Nat.mod_add_mod]
        have hj1 : W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            W[(r.val + 2) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) :=
          hGetEq _ _ hj1_idx
        have hqj' : q ∈ segment ℝ
            (W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
            (W[(r.val + 2) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
          rwa [← hj0, ← hj1]
        have hq_eq : q = W[(r.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) :=
          hSegW.2.2.1 r ⟨hqr, hqj'⟩
        exact hq_eq.trans hj0.symm
      · exfalso
        exact Set.disjoint_left.mp (hSegW.2.2.2 j r hjr_val h1 h2) hqj hqr
  have hNoOpen : ∀ (U W : List R3),
      IsReducedSegmentSimple U → SegmentSimple W → plEdgeUnion U ⊆ plEdgeUnion W →
      ∀ (k : Fin U.length) (j : Fin W.length),
        U[k.val]'k.isLt ∉ openSegment ℝ (W[j.val]'j.isLt)
          (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro U W hRedU hSegW hSub k j hv
    let v : R3 := U[k.val]'k.isLt
    let C : R3 := W[j.val]'j.isLt
    let D : R3 := W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    have hCD_ne : C ≠ D := hSegW.2.1 j
    have hDC_ne : D - C ≠ 0 := sub_ne_zero.mpr hCD_ne.symm
    have hv_open : v ∈ openSegment ℝ C D := hv
    rw [openSegment_eq_image] at hv_open
    rcases hv_open with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
    dsimp only at hθ_eq
    have hvC_ne : v ≠ C := by
      intro hvC
      have hsmul : θ • (D - C) = 0 := by
        calc θ • (D - C) = ((1 - θ) • C + θ • D) - C := by
              rw [sub_smul, one_smul, smul_sub]
              abel
          _ = v - C := by rw [hθ_eq]
          _ = 0 := sub_eq_zero.mpr hvC
      rcases smul_eq_zero.mp hsmul with hθz | hDCz
      · linarith
      · exact hDC_ne hDCz
    have hvD_ne : v ≠ D := by
      intro hvD
      have hsmul : (1 - θ) • (D - C) = 0 := by
        calc (1 - θ) • (D - C) = D - C - (θ • D - θ • C) := by
              rw [sub_smul, one_smul, smul_sub]
          _ = D - (C - θ • C + θ • D) := by abel
          _ = D - ((1 - θ) • C + θ • D) := by rw [sub_smul, one_smul]
          _ = D - v := by rw [hθ_eq]
          _ = 0 := sub_eq_zero.mpr hvD.symm
      rcases smul_eq_zero.mp hsmul with hθz | hDCz
      · linarith
      · exact hDC_ne hDCz
    let F_other : Set R3 :=
      ⋃ r : {r : Fin W.length // r ≠ j},
        segment ℝ (W[r.1.val]'r.1.isLt)
          (W[(r.1.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.1.isLt)))
    have hClosed_other : IsClosed F_other :=
      isClosed_iUnion_of_finite (fun r => hSegClosed _ _)
    have hv_seg : v ∈ segment ℝ C D := openSegment_subset_segment ℝ C D hv
    have hv_not_other : v ∈ F_otherᶜ := by
      intro hv_in
      rcases Set.mem_iUnion.mp hv_in with ⟨⟨r, hrj⟩, hvr⟩
      rcases hInterOther hSegW j r hrj hv_seg hvr with hvC | hvD
      · exact hvC_ne hvC
      · exact hvD_ne hvD
    obtain ⟨ε, hε_pos, hBall⟩ :=
      Metric.isOpen_iff.mp hClosed_other.isOpen_compl v hv_not_other
    have hLocal : ∀ {q : R3}, q ∈ plEdgeUnion U → q ∈ Metric.ball v ε → q ∈ segment ℝ C D := by
      intro q hqU hqB
      rcases Set.mem_iUnion.mp (hSub hqU) with ⟨r, hqr⟩
      by_cases hrj : r = j
      · subst hrj
        exact hqr
      · exfalso
        exact hBall hqB (Set.mem_iUnion.mpr ⟨⟨r, hrj⟩, hqr⟩)
    set kp : ℕ := (k.val + U.length - 1) % U.length with hkp_def
    have hkp_lt : kp < U.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    let X : R3 := U[kp]'hkp_lt
    let Z : R3 := U[(k.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hkp_succ : (kp + 1) % U.length = k.val := by
      rw [hkp_def]
      have hk_add : k.val + U.length - 1 + 1 = k.val + U.length := by
        have := k.isLt
        omega
      rw [Nat.mod_add_mod, hk_add, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt k.isLt
    have hXv_sub : segment ℝ X v ⊆ plEdgeUnion U := by
      intro q hq
      refine Set.mem_iUnion.mpr ⟨⟨kp, hkp_lt⟩, ?_⟩
      have hv_eq : U[(kp + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkp_lt)) = v :=
        hGetEq _ _ hkp_succ
      simpa only [hv_eq] using hq
    have hvZ_sub : segment ℝ v Z ⊆ plEdgeUnion U := by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨k, hq⟩
    let denom : ℝ := 2 * (‖X - v‖ + ‖Z - v‖ + 1)
    have hX_norm : 0 ≤ ‖X - v‖ := norm_nonneg _
    have hZ_norm : 0 ≤ ‖Z - v‖ := norm_nonneg _
    have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith
    let τ : ℝ := min (1 / 2) (ε / denom)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos hε_pos hdenom_pos)
    have hτ_nonneg : 0 ≤ τ := le_of_lt hτ_pos
    have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
    have hτ_le_one : τ ≤ 1 := by linarith
    have hτ_mul_le : τ * denom ≤ ε := (le_div_iff₀ hdenom_pos).mp (min_le_right _ _)
    let x' : R3 := (1 - τ) • v + τ • X
    let z' : R3 := (1 - τ) • v + τ • Z
    have hx'_mem_U : x' ∈ plEdgeUnion U := by
      apply hXv_sub
      rw [segment_symm, segment_eq_image]
      exact ⟨τ, ⟨hτ_nonneg, hτ_le_one⟩, rfl⟩
    have hz'_mem_U : z' ∈ plEdgeUnion U := by
      apply hvZ_sub
      rw [segment_eq_image]
      exact ⟨τ, ⟨hτ_nonneg, hτ_le_one⟩, rfl⟩
    have hx'_sub : x' - v = τ • (X - v) := by
      dsimp only [x']
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hz'_sub : z' - v = τ • (Z - v) := by
      dsimp only [z']
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hx'_ball : x' ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm, hx'_sub, norm_smul, Real.norm_of_nonneg hτ_nonneg]
      have hlt : ‖X - v‖ < denom := by dsimp only [denom]; linarith
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hτ_pos) hτ_mul_le
    have hz'_ball : z' ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm, hz'_sub, norm_smul, Real.norm_of_nonneg hτ_nonneg]
      have hlt : ‖Z - v‖ < denom := by dsimp only [denom]; linarith
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hτ_pos) hτ_mul_le
    have hx'_CD : x' ∈ segment ℝ C D := hLocal hx'_mem_U hx'_ball
    have hz'_CD : z' ∈ segment ℝ C D := hLocal hz'_mem_U hz'_ball
    rw [segment_eq_image'] at hv_seg hx'_CD hz'_CD
    rcases hv_seg with ⟨tv, _, htv⟩
    rcases hx'_CD with ⟨tx, _, htx⟩
    rcases hz'_CD with ⟨tz, _, htz⟩
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
    have hX_dir : τ • (X - v) = (tx - tv) • (D - C) := by
      calc τ • (X - v) = x' - v := hx'_sub.symm
        _ = (C + tx • (D - C)) - (C + tv • (D - C)) := by rw [← htx, ← htv]
        _ = tx • (D - C) - tv • (D - C) := by abel
        _ = (tx - tv) • (D - C) := (sub_smul tx tv (D - C)).symm
    have hZ_dir : τ • (Z - v) = (tz - tv) • (D - C) := by
      calc τ • (Z - v) = z' - v := hz'_sub.symm
        _ = (C + tz • (D - C)) - (C + tv • (D - C)) := by rw [← htz, ← htv]
        _ = tz • (D - C) - tv • (D - C) := by abel
        _ = (tz - tv) • (D - C) := (sub_smul tz tv (D - C)).symm
    have hX_eq : X = (τ⁻¹ * (tx - tv)) • (D - C) + v := by
      have h1 := congrArg (fun u : R3 => τ⁻¹ • u) hX_dir
      simp only [inv_smul_smul₀ hτ_ne, smul_smul] at h1
      exact eq_add_of_sub_eq h1
    have hZ_eq : Z = (τ⁻¹ * (tz - tv)) • (D - C) + v := by
      have h1 := congrArg (fun u : R3 => τ⁻¹ • u) hZ_dir
      simp only [inv_smul_smul₀ hτ_ne, smul_smul] at h1
      exact eq_add_of_sub_eq h1
    have hv_mem_set : v ∈ ({X, v, Z} : Set R3) := by simp
    have hCol : Collinear ℝ ({X, v, Z} : Set R3) := by
      refine (collinear_iff_of_mem hv_mem_set).mpr ⟨D - C, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨τ⁻¹ * (tx - tv), by simpa [vadd_eq_add] using hX_eq⟩
      · exact ⟨0, by simp⟩
      · exact ⟨τ⁻¹ * (tz - tv), by simpa [vadd_eq_add] using hZ_eq⟩
    exact hRedU.2 k hCol
  have hOpenSubEdge : ∀ (A B : R3) (W : List R3),
      SegmentSimple W →
      openSegment ℝ A B ⊆ plEdgeUnion W →
      (∀ r : Fin W.length, W[r.val]'r.isLt ∉ openSegment ℝ A B) →
      ∃ j : Fin W.length,
        segment ℝ A B ⊆
          segment ℝ (W[j.val]'j.isLt)
            (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro A B W hSegW hSub hAvoid
    let O : Set R3 := openSegment ℝ A B
    let M : R3 := (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B
    have hM_mem : M ∈ O := by
      change M ∈ openSegment ℝ A B
      rw [openSegment_eq_image]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rcases Set.mem_iUnion.mp (hSub hM_mem) with ⟨j, hMj⟩
    let C : R3 := W[j.val]'j.isLt
    let D : R3 := W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    have hC_not : C ∉ O := hAvoid j
    have hD_not : D ∉ O := hAvoid ⟨(j.val + 1) % W.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    let F₁ : Set R3 := segment ℝ C D
    let F₂ : Set R3 :=
      ⋃ r : {r : Fin W.length // r ≠ j},
        segment ℝ (W[r.1.val]'r.1.isLt)
          (W[(r.1.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.1.isLt)))
    have hClosed₁ : IsClosed F₁ := hSegClosed C D
    have hClosed₂ : IsClosed F₂ := isClosed_iUnion_of_finite (fun r => hSegClosed _ _)
    have hCov : O ⊆ F₁ ∪ F₂ := by
      intro q hq
      rcases Set.mem_iUnion.mp (hSub hq) with ⟨r, hqr⟩
      by_cases hrj : r = j
      · subst hrj
        exact Or.inl hqr
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r, hrj⟩, hqr⟩)
    have hDisj : O ∩ (F₁ ∩ F₂) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro q ⟨hqO, hqF₁, hqF₂⟩
      rcases Set.mem_iUnion.mp hqF₂ with ⟨⟨r, hrj⟩, hqr⟩
      rcases hInterOther hSegW j r hrj hqF₁ hqr with hqC | hqD
      · rw [hqC] at hqO; exact hC_not hqO
      · rw [hqD] at hqO; exact hD_not hqO
    have hPre : IsPreconnected O := (convex_openSegment A B).isPreconnected
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre F₁ F₂ hClosed₁ hClosed₂ hCov hDisj
      with hSub₁ | hSub₂
    · refine ⟨j, ?_⟩
      have hClos : closure O ⊆ F₁ := hClosed₁.closure_subset_iff.mpr hSub₁
      rwa [closure_openSegment] at hClos
    · exfalso
      have hMF₂ : M ∈ F₂ := hSub₂ hM_mem
      rcases Set.mem_iUnion.mp hMF₂ with ⟨⟨r, hrj⟩, hMr⟩
      rcases hInterOther hSegW j r hrj hMj hMr with hMC | hMD
      · rw [hMC] at hM_mem; exact hC_not hM_mem
      · rw [hMD] at hM_mem; exact hD_not hM_mem
  have hSegNodup : ∀ {U : List R3}, SegmentSimple U → U.Nodup := by
    intro U hSeg
    refine List.nodup_iff_injective_get.mpr ?_
    intro i j hij_eq
    by_contra hij_ne
    have hij_val : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
    have hij_elem : U[i.val]'i.isLt = U[j.val]'j.isLt := hij_eq
    by_cases h1 : (i.val + 1) % U.length = j.val
    · have hj_eq : U[j.val]'j.isLt =
          U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
        hGetEq _ _ h1.symm
      exact hSeg.2.1 i (hij_elem.trans hj_eq)
    · by_cases h2 : (j.val + 1) % U.length = i.val
      · have hi_eq : U[i.val]'i.isLt =
            U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          hGetEq _ _ h2.symm
        exact hSeg.2.1 j (hij_elem.symm.trans hi_eq)
      · have hp_i : U[i.val]'i.isLt ∈
            segment ℝ (U[i.val]'i.isLt)
              (U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
          left_mem_segment ℝ _ _
        have hp_j : U[i.val]'i.isLt ∈
            segment ℝ (U[j.val]'j.isLt)
              (U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
          rw [hij_elem]
          exact left_mem_segment ℝ _ _
        exact Set.disjoint_left.mp (hSeg.2.2.2 i j hij_val h1 h2) hp_i hp_j
  have hNodup₁ : U₁.Nodup := hSegNodup hRed₁.1
  have hNodup₂ : U₂.Nodup := hSegNodup hRed₂.1
  have hNo₁ : ∀ (k : Fin U₁.length) (j : Fin U₂.length),
      U₁[k.val]'k.isLt ∉ openSegment ℝ (U₂[j.val]'j.isLt)
        (U₂[(j.val + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) :=
    hNoOpen U₁ U₂ hRed₁ hRed₂.1 hEdge.le
  have hNo₂ : ∀ (r : Fin U₂.length) (i : Fin U₁.length),
      U₂[r.val]'r.isLt ∉ openSegment ℝ (U₁[i.val]'i.isLt)
        (U₁[(i.val + 1) % U₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
    hNoOpen U₂ U₁ hRed₂ hRed₁.1 hEdge.ge
  have hMem : ∀ x : R3, x ∈ U₁ ↔ x ∈ U₂ := by
    intro x
    constructor
    · intro hx
      rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
      have hk_in : U₁[k]'hk ∈ plEdgeUnion U₂ := by
        rw [← hEdge]
        exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, left_mem_segment ℝ _ _⟩
      rcases Set.mem_iUnion.mp hk_in with ⟨j, hj⟩
      rw [← insert_endpoints_openSegment] at hj
      simp only [Set.mem_insert_iff] at hj
      rcases hj with hEqC | hEqD | hInOpen
      · rw [hEqC]; exact List.getElem_mem _
      · rw [hEqD]; exact List.getElem_mem _
      · exact False.elim (hNo₁ ⟨k, hk⟩ j hInOpen)
    · intro hx
      rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
      have hr_in : U₂[r]'hr ∈ plEdgeUnion U₁ := by
        rw [hEdge]
        exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, left_mem_segment ℝ _ _⟩
      rcases Set.mem_iUnion.mp hr_in with ⟨i, hi⟩
      rw [← insert_endpoints_openSegment] at hi
      simp only [Set.mem_insert_iff] at hi
      rcases hi with hEqA | hEqB | hInOpen
      · rw [hEqA]; exact List.getElem_mem _
      · rw [hEqB]; exact List.getElem_mem _
      · exact False.elim (hNo₂ ⟨r, hr⟩ i hInOpen)
  have hEdges : ∀ i : Fin U₁.length, ∃ j : Fin U₂.length,
      (U₁[i.val]'i.isLt = U₂[j.val]'j.isLt ∧
        U₁[(i.val + 1) % U₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          U₂[(j.val + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∨
      (U₁[i.val]'i.isLt =
          U₂[(j.val + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) ∧
        U₁[(i.val + 1) % U₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          U₂[j.val]'j.isLt) := by
    intro i
    let A : R3 := U₁[i.val]'i.isLt
    let B : R3 := U₁[(i.val + 1) % U₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hAB_ne : A ≠ B := hRed₁.1.2.1 i
    have hSubO : openSegment ℝ A B ⊆ plEdgeUnion U₂ := by
      intro q hq
      rw [← hEdge]
      exact Set.mem_iUnion.mpr ⟨i, openSegment_subset_segment ℝ A B hq⟩
    obtain ⟨j, hSegSub⟩ := hOpenSubEdge A B U₂ hRed₂.1 hSubO (fun r => hNo₂ r i)
    let C : R3 := U₂[j.val]'j.isLt
    let D : R3 := U₂[(j.val + 1) % U₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    have hA_CD : A ∈ segment ℝ C D := hSegSub (left_mem_segment ℝ A B)
    have hB_CD : B ∈ segment ℝ C D := hSegSub (right_mem_segment ℝ A B)
    rw [← insert_endpoints_openSegment] at hA_CD hB_CD
    simp only [Set.mem_insert_iff] at hA_CD hB_CD
    have hA_end : A = C ∨ A = D := by
      rcases hA_CD with hAC | hAD | hAopen
      · exact Or.inl hAC
      · exact Or.inr hAD
      · exact False.elim (hNo₁ i j hAopen)
    have hB_end : B = C ∨ B = D := by
      rcases hB_CD with hBC | hBD | hBopen
      · exact Or.inl hBC
      · exact Or.inr hBD
      · exact False.elim
          (hNo₁ ⟨(i.val + 1) % U₁.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ j hBopen)
    refine ⟨j, ?_⟩
    rcases hA_end with hAC | hAD <;> rcases hB_end with hBC | hBD
    · exact False.elim (hAB_ne (hAC.trans hBC.symm))
    · exact Or.inl ⟨hAC, hBD⟩
    · exact Or.inr ⟨hAD, hBC⟩
    · exact False.elim (hAB_ne (hAD.trans hBD.symm))
  set m : ℕ := U₂.length with hm_def
  have hm3 : 3 ≤ m := hRed₂.1.1
  have hm_eq : U₁.length = m :=
    ((List.perm_ext_iff_of_nodup hNodup₁ hNodup₂).mpr hMem).length_eq
  have hNodupInj : ∀ {L : List R3}, L.Nodup →
      ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b := by
    intro L hNod a b ha hb hab
    have hinj := List.nodup_iff_injective_get.mp hNod
    have hfin : (⟨a, ha⟩ : Fin L.length) = ⟨b, hb⟩ := hinj hab
    exact congrArg Fin.val hfin
  have hSuccInj : ∀ {a b : ℕ}, a < m → b < m → (a + 1) % m = (b + 1) % m → a = b := by
    intro a b ha hb hab
    by_cases ha1 : a + 1 = m <;> by_cases hb1 : b + 1 = m
    · omega
    · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
      omega
  have hChain : ∀ (L : List R3) (hLenL : L.length = m) (hNodL : L.Nodup),
      (∀ (r : ℕ) (hr : r + 1 < m),
        ∃ (s : ℕ) (hs : s < m),
          (U₁[r]'(by omega) = L[s]'(by omega) ∧
            U₁[r + 1]'(by omega) = L[(s + 1) % m]'(by rw [hLenL]; exact Nat.mod_lt _ (by omega))) ∨
          (U₁[r]'(by omega) = L[(s + 1) % m]'(by rw [hLenL]; exact Nat.mod_lt _ (by omega)) ∧
            U₁[r + 1]'(by omega) = L[s]'(by omega))) →
      ∀ (k : ℕ) (hk : k < m),
        U₁[0]'(by omega) = L[k]'(by omega) →
        U₁[1]'(by omega) = L[(k + 1) % m]'(by rw [hLenL]; exact Nat.mod_lt _ (by omega)) →
        U₁ = L.drop k ++ L.take k := by
    intro L hLenL hNodL hAdjL k hk h0 h1
    have hm_pos : 0 < m := by omega
    have hIdx : ∀ r : ℕ, (hr : r < m) →
        U₁[r]'(by omega) = L[(k + r) % m]'(by rw [hLenL]; exact Nat.mod_lt _ hm_pos) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro hr
        rcases r with _ | _ | t
        · have hk0 : (k + 0) % m = k := by
            rw [Nat.add_zero]
            exact Nat.mod_eq_of_lt hk
          exact h0.trans (hGetEq _ _ hk0.symm)
        · exact h1
        · have ht0 := ih t (by omega) (by omega)
          have ht1 := ih (t + 1) (by omega) (by omega)
          obtain ⟨s, hs, hMatch⟩ := hAdjL (t + 1) (by omega)
          rcases hMatch with ⟨hFwd1, hFwd2⟩ | ⟨hBwd1, hBwd2⟩
          · have hs_eq : s = (k + (t + 1)) % m :=
              hNodupInj hNodL _ _ (hFwd1.symm.trans ht1)
            have hs_succ : (s + 1) % m = (k + (t + 1 + 1)) % m := by
              rw [hs_eq, Nat.mod_add_mod, show k + (t + 1) + 1 = k + (t + 1 + 1) from by omega]
            exact hFwd2.trans (hGetEq _ _ hs_succ)
          · have hs_mod : (s + 1) % m = ((k + t) % m + 1) % m := by
              have h1' : (s + 1) % m = (k + (t + 1)) % m :=
                hNodupInj hNodL _ _ (hBwd1.symm.trans ht1)
              rw [h1', Nat.mod_add_mod, show k + t + 1 = k + (t + 1) from by omega]
            have hs_eq : s = (k + t) % m :=
              hSuccInj hs (Nat.mod_lt _ hm_pos) hs_mod
            have hU_eq : U₁[t + 1 + 1]'(by omega) = U₁[t]'(by omega) :=
              hBwd2.trans ((hGetEq _ _ hs_eq).trans ht0.symm)
            have ht_eq : t + 1 + 1 = t := hNodupInj hNodup₁ _ _ hU_eq
            omega
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_append, List.length_drop, List.length_take, hLenL, hm_eq]
      omega
    · intro r hr1 hr2
      have hr_m : r < m := by omega
      rw [hIdx r hr_m]
      by_cases hlt : r < (L.drop k).length
      · rw [List.getElem_append_left hlt, List.getElem_drop]
        have hlt' : k + r < m := by
          simp only [List.length_drop, hLenL] at hlt
          omega
        exact hGetEq _ _ (Nat.mod_eq_of_lt hlt')
      · have hle : (L.drop k).length ≤ r := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hle, List.getElem_take]
        have hdrop_len : (L.drop k).length = m - k := by
          simp only [List.length_drop, hLenL]
        have hmod : (k + r) % m = r - (L.drop k).length := by
          rw [hdrop_len]
          have hkr : k + r = (r - (m - k)) + m := by omega
          have hsub_lt : r - (m - k) < m := by omega
          rw [hkr, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
        exact hGetEq _ _ hmod
  have hAdjU₂ : ∀ (r : ℕ) (hr : r + 1 < m),
      ∃ (s : ℕ) (hs : s < m),
        (U₁[r]'(by omega) = U₂[s]'hs ∧
          U₁[r + 1]'(by omega) = U₂[(s + 1) % m]'(Nat.mod_lt _ (by omega))) ∨
        (U₁[r]'(by omega) = U₂[(s + 1) % m]'(Nat.mod_lt _ (by omega)) ∧
          U₁[r + 1]'(by omega) = U₂[s]'hs) := by
    intro r hr
    obtain ⟨j, hjMatch⟩ := hEdges ⟨r, by omega⟩
    have hr_mod : (r + 1) % U₁.length = r + 1 := Nat.mod_eq_of_lt (by omega)
    have hr_get : U₁[(r + 1) % U₁.length]'(Nat.mod_lt _ (by omega)) = U₁[r + 1]'(by omega) :=
      hGetEq _ _ hr_mod
    refine ⟨j.val, j.isLt, ?_⟩
    rcases hjMatch with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inl ⟨hA, hr_get.symm.trans hB⟩
    · exact Or.inr ⟨hA, hr_get.symm.trans hB⟩
  obtain ⟨j₀, hj₀, hMatch₀⟩ := hAdjU₂ 0 (by omega)
  rcases hMatch₀ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨j₀, Nat.le_of_lt hj₀, Or.inl (hChain U₂ rfl hNodup₂ hAdjU₂ j₀ hj₀ h0 h1)⟩
  · have hLenW : U₂.reverse.length = m := List.length_reverse
    have hNodW : U₂.reverse.Nodup := List.nodup_reverse.mpr hNodup₂
    have hRevPair : ∀ (j : ℕ) (hj : j < m),
        ∃ hsj : m - 1 - (j + 1) % m < m,
          (U₂.reverse)[m - 1 - (j + 1) % m]'(by rw [hLenW]; exact hsj) =
            U₂[(j + 1) % m]'(Nat.mod_lt _ (by omega)) ∧
          (U₂.reverse)[(m - 1 - (j + 1) % m + 1) % m]'(by
              rw [hLenW]; exact Nat.mod_lt _ (by omega)) =
            U₂[j]'hj := by
      intro j hj
      set sj : ℕ := m - 1 - (j + 1) % m with hsj_def
      have hmod_lt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have hsj_lt : sj < m := by omega
      refine ⟨hsj_lt, ?_, ?_⟩
      · rw [List.getElem_reverse]
        exact hGetEq _ _ (by omega)
      · have hsj_succ : (sj + 1) % m = m - 1 - j := by
          by_cases hj1 : j + 1 < m
          · have hmod_eq : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj1
            have hadd : sj + 1 = m - 1 - j := by omega
            rw [hadd, Nat.mod_eq_of_lt (by omega)]
          · have hj_eq : j + 1 = m := by omega
            have hmod_eq : (j + 1) % m = 0 := by rw [hj_eq, Nat.mod_self]
            have hadd : sj + 1 = m := by omega
            rw [hadd, Nat.mod_self]
            omega
        have hW_succ :
            (U₂.reverse)[(sj + 1) % m]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega)) =
              (U₂.reverse)[m - 1 - j]'(by rw [hLenW]; omega) :=
          hGetEq _ _ hsj_succ
        rw [hW_succ, List.getElem_reverse]
        exact hGetEq _ _ (by omega)
    have hAdjW : ∀ (r : ℕ) (hr : r + 1 < m),
        ∃ (s : ℕ) (hs : s < m),
          (U₁[r]'(by omega) = (U₂.reverse)[s]'(by omega) ∧
            U₁[r + 1]'(by omega) =
              (U₂.reverse)[(s + 1) % m]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega))) ∨
          (U₁[r]'(by omega) =
              (U₂.reverse)[(s + 1) % m]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega)) ∧
            U₁[r + 1]'(by omega) = (U₂.reverse)[s]'(by omega)) := by
      intro r hr
      obtain ⟨j, hj, hjMatch⟩ := hAdjU₂ r hr
      obtain ⟨hsj, hWs0, hWs1⟩ := hRevPair j hj
      refine ⟨m - 1 - (j + 1) % m, hsj, ?_⟩
      rcases hjMatch with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inr ⟨hA.trans hWs1.symm, hB.trans hWs0.symm⟩
      · exact Or.inl ⟨hA.trans hWs0.symm, hB.trans hWs1.symm⟩
    obtain ⟨hk₀, hWk0, hWk1⟩ := hRevPair j₀ hj₀
    refine ⟨m - 1 - (j₀ + 1) % m, Nat.le_of_lt hk₀, Or.inr ?_⟩
    exact hChain U₂.reverse hLenW hNodW hAdjW (m - 1 - (j₀ + 1) % m) hk₀
      (h0.trans hWk0.symm) (h1.trans hWk1.symm)

