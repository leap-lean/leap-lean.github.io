import ChallengeDeps
import Mathlib
import Submission.Shared.Part06
import Submission.TraceSibling.Part14
import Submission.TraceSibling.Part22
import Submission.TraceSibling.Part23

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem regular_rounded_poly_blackboard_framing_int : RBGGaussHomotopyInv →
    (∀ (γ₁ γ₂ : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      DisjointUpperDiskBounds γ₁ γ₂ →
      gaussLinking γ₁ γ₂ = 0) →
    ∀ (W : List R3) (ε_r : ℝ) (K_W : Knot),
      IsSimplePoly W →
      ValidRoundingRadius W ε_r →
      K_W.curve = smoothCornerRound W ε_r →
      (∀ ε' ∈ Set.Ioc (0 : ℝ) ε_r, ∀ θ : ℝ,
        deriv (projXY ∘ smoothCornerRound W ε') θ ≠ (0, 0)) →
      (∀ (i j : Fin W.length),
        i.val ≠ j.val → (j.val + 1) % W.length ≠ i.val →
        projXY (W[i.val]'i.isLt) ∉
          segment ℝ (projXY (W[j.val]'j.isLt))
            (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) →
      (∀ (i j : Fin W.length),
        i.val ≠ j.val → (i.val + 1) % W.length ≠ j.val → (j.val + 1) % W.length ≠ i.val →
        (segment ℝ (projXY (W[i.val]'i.isLt))
            (projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∩
          segment ℝ (projXY (W[j.val]'j.isLt))
            (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))).Nonempty →
        let di := projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
          projXY (W[i.val]'i.isLt)
        let dj := projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
          projXY (W[j.val]'j.isLt)
        di.1 * dj.2 - di.2 * dj.1 ≠ 0) →
      (let e₁_bb := fun θ : ℝ =>
        (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)‖) •
          crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)
       ∃ (w₀ : ℤ) (ρ₀ : ℝ),
        0 < ρ₀ ∧
        ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ₀,
          (∀ s t : ℝ, K_W.curve s ≠ K_W.curve t + ρ • e₁_bb t) ∧
          gaussLinking K_W.curve (fun θ => K_W.curve θ + ρ • e₁_bb θ) = (w₀ : ℝ)) :=
by
  intro hGauss _hDiskZero W ε_r K_W hSimpW hValidW hKW_eq hRegW hVertNoHit hTransv
  dsimp only
  
  
  
  
  have hJump : ∀ (vo vu : ℝ × ℝ) (δ : ℝ),
      vo.1 * vu.2 - vo.2 * vu.1 ≠ 0 →
      0 < δ →
      let D := vo.1 * vu.2 - vo.2 * vu.1
      let sgn : ℤ := if 0 < D then 1 else -1
      Filter.Tendsto
        (fun h : ℝ =>
          (1 / (2 * Real.pi)) *
            intervalIntegral
              (fun ξ =>
                intervalIntegral
                  (fun ζ =>
                    (D * h) /
                      ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
                  (-δ) δ MeasureTheory.volume)
              (-δ) δ MeasureTheory.volume)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sgn : ℝ)) := by
    intro vo vu δ hD hδ
    dsimp only
    set D : ℝ := vo.1 * vu.2 - vo.2 * vu.1
    set sgn : ℤ := if 0 < D then 1 else -1
    let a : ℝ := vu.1 ^ 2 + vu.2 ^ 2
    let b : ℝ := vo.1 * vu.1 + vo.2 * vu.2
    let c₀ : ℝ := vo.1 ^ 2 + vo.2 ^ 2
    have hLagrange : a * c₀ - b ^ 2 = D ^ 2 := by
      dsimp [a, b, c₀, D]
      ring
    have hD_sq_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hD
    have ha_pos : 0 < a := by
      have hac : 0 < a * c₀ := by linarith [sq_nonneg b]
      by_contra hle
      rw [not_lt] at hle
      have ha0 : a = 0 := le_antisymm hle (by dsimp [a]; positivity)
      rw [ha0, zero_mul] at hac
      exact lt_irrefl 0 hac
    have hc₀_pos : 0 < c₀ := by
      have hac : 0 < a * c₀ := by linarith [sq_nonneg b]
      by_contra hle
      rw [not_lt] at hle
      have hc0 : c₀ = 0 := le_antisymm hle (by dsimp [c₀]; positivity)
      rw [hc0, mul_zero] at hac
      exact lt_irrefl 0 hac
    let Q : ℝ → ℝ → ℝ → ℝ := fun h ξ ζ =>
      (ξ * vo.1 - ζ * vu.1) ^ 2 + (ξ * vo.2 - ζ * vu.2) ^ 2 + h ^ 2
    let r : ℝ → ℝ → ℝ → ℝ := fun h ξ ζ => Real.sqrt (Q h ξ ζ)
    let Φ : ℝ → ℝ → ℝ → ℝ := fun h ξ ζ =>
      Real.arctan ((D ^ 2 * ξ * ζ + b * h ^ 2) / (D * h * r h ξ ζ))
    have hQ_poly : ∀ h ξ ζ : ℝ, Q h ξ ζ = c₀ * ξ ^ 2 - 2 * b * ξ * ζ + a * ζ ^ 2 + h ^ 2 := by
      intro h ξ ζ
      dsimp [Q, a, b, c₀]
      ring
    have hQ_pos : ∀ {h : ℝ}, 0 < h → ∀ ξ ζ : ℝ, 0 < Q h ξ ζ := by
      intro h hh ξ ζ
      dsimp [Q]
      have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
      nlinarith [sq_nonneg (ξ * vo.1 - ζ * vu.1), sq_nonneg (ξ * vo.2 - ζ * vu.2)]
    have hr_pos : ∀ {h : ℝ}, 0 < h → ∀ ξ ζ : ℝ, 0 < r h ξ ζ :=
      fun hh ξ ζ => Real.sqrt_pos.mpr (hQ_pos hh ξ ζ)
    have hnorm_eq : ∀ {h : ℝ}, 0 < h → ∀ ξ ζ : ℝ,
        ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3 =
          (r h ξ ζ) ^ 3 := by
      intro h _ ξ ζ
      have hsq :
          ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 2 = Q h ξ ζ := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [BraidClosure.mkR3, Q, Real.norm_eq_abs, sq_abs]
      have hn :
          ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ = r h ξ ζ := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [hn]
    have hEval : ∀ h : ℝ, 0 < h →
        intervalIntegral
          (fun ξ =>
            intervalIntegral
              (fun ζ =>
                (D * h) /
                  ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
              (-δ) δ MeasureTheory.volume)
          (-δ) δ MeasureTheory.volume =
        (Φ h δ δ - Φ h (-δ) δ) - (Φ h δ (-δ) - Φ h (-δ) (-δ)) := by
      intro h hh
      have hh_ne : h ≠ 0 := ne_of_gt hh
      let F₁ : ℝ → ℝ → ℝ := fun ξ ζ =>
        ((D * h) / (D ^ 2 * ξ ^ 2 + a * h ^ 2)) * ((a * ζ - b * ξ) / r h ξ ζ)
      have hA_pos : ∀ ξ : ℝ, 0 < D ^ 2 * ξ ^ 2 + a * h ^ 2 := by
        intro ξ
        have : 0 < a * h ^ 2 := mul_pos ha_pos (sq_pos_of_pos hh)
        nlinarith [sq_nonneg (D * ξ)]
      have hInner : ∀ ξ : ℝ,
          intervalIntegral
            (fun ζ =>
              (D * h) /
                ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
            (-δ) δ MeasureTheory.volume =
          F₁ ξ δ - F₁ ξ (-δ) := by
        intro ξ
        have hcongr : ∀ ζ : ℝ,
            (D * h) /
              ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3 =
              (D * h) / (r h ξ ζ) ^ 3 := by
          intro ζ
          rw [hnorm_eq hh ξ ζ]
        simp_rw [hcongr]
        have hderiv_F₁ : ∀ ζ : ℝ, HasDerivAt (fun z => F₁ ξ z) ((D * h) / (r h ξ ζ) ^ 3) ζ := by
          intro ζ
          have hQ_d : HasDerivAt (fun z => Q h ξ z) (2 * (a * ζ - b * ξ)) ζ := by
            have hfn : (fun z => Q h ξ z) =
                fun z => c₀ * ξ ^ 2 - 2 * b * ξ * z + a * z ^ 2 + h ^ 2 :=
              funext (hQ_poly h ξ)
            rw [hfn]
            convert (((hasDerivAt_const ζ (c₀ * ξ ^ 2)).sub
                ((hasDerivAt_id ζ).const_mul (2 * b * ξ))).add
                (((hasDerivAt_id ζ).pow 2).const_mul a)).add
                (hasDerivAt_const ζ (h ^ 2)) using 1
            · funext z
              simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
            · norm_num
              ring
          have hr_ne : r h ξ ζ ≠ 0 := ne_of_gt (hr_pos hh ξ ζ)
          have hr_sq : (r h ξ ζ) ^ 2 = Q h ξ ζ := Real.sq_sqrt (le_of_lt (hQ_pos hh ξ ζ))
          have hr_d : HasDerivAt (fun z => r h ξ z) ((a * ζ - b * ξ) / r h ξ ζ) ζ := by
            convert hQ_d.sqrt (ne_of_gt (hQ_pos hh ξ ζ)) using 1
            change (a * ζ - b * ξ) / r h ξ ζ = 2 * (a * ζ - b * ξ) / (2 * r h ξ ζ)
            field_simp [hr_ne]
          have hnum_d : HasDerivAt (fun z => a * z - b * ξ) a ζ := by
            convert ((hasDerivAt_id ζ).const_mul a).sub (hasDerivAt_const ζ (b * ξ)) using 1
            · funext z
              simp only [Pi.sub_apply, id_eq]
            · ring
          have hquot_d := hnum_d.div hr_d hr_ne
          have hF_d := hquot_d.const_mul ((D * h) / (D ^ 2 * ξ ^ 2 + a * h ^ 2))
          convert hF_d using 1
          have hA_ne : D ^ 2 * ξ ^ 2 + a * h ^ 2 ≠ 0 := ne_of_gt (hA_pos ξ)
          field_simp [hr_ne, hA_ne]
          rw [hr_sq, hQ_poly h ξ ζ, ← hLagrange]
          ring
        have hcont_rhs : Continuous (fun ζ => (D * h) / (r h ξ ζ) ^ 3) := by
          have hQ_c : Continuous (fun ζ => Q h ξ ζ) := by
            have hfn : (fun ζ => Q h ξ ζ) =
                fun ζ => c₀ * ξ ^ 2 - 2 * b * ξ * ζ + a * ζ ^ 2 + h ^ 2 :=
              funext (hQ_poly h ξ)
            rw [hfn]
            continuity
          exact continuous_const.div ((Real.continuous_sqrt.comp hQ_c).pow 3)
            (fun ζ => pow_ne_zero 3 (ne_of_gt (hr_pos hh ξ ζ)))
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun ζ _ => hderiv_F₁ ζ) (hcont_rhs.intervalIntegrable (-δ) δ)
      simp_rw [hInner]
      have hOuter : ∀ ζ : ℝ,
          intervalIntegral (fun ξ => F₁ ξ ζ) (-δ) δ MeasureTheory.volume =
            Φ h δ ζ - Φ h (-δ) ζ := by
        intro ζ
        have hderiv_Φ : ∀ ξ : ℝ, HasDerivAt (fun x => Φ h x ζ) (F₁ ξ ζ) ξ := by
          intro ξ
          have hQ_d : HasDerivAt (fun x => Q h x ζ) (2 * (c₀ * ξ - b * ζ)) ξ := by
            have hfn : (fun x => Q h x ζ) =
                fun x => c₀ * x ^ 2 - 2 * b * x * ζ + a * ζ ^ 2 + h ^ 2 :=
              funext (fun x => hQ_poly h x ζ)
            rw [hfn]
            convert (((((hasDerivAt_id ξ).pow 2).const_mul c₀).sub
                (((hasDerivAt_id ξ).const_mul (2 * b)).mul_const ζ)).add
                (hasDerivAt_const ξ (a * ζ ^ 2))).add
                (hasDerivAt_const ξ (h ^ 2)) using 1
            · funext x
              simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
            · norm_num
              ring
          have hr_ne : r h ξ ζ ≠ 0 := ne_of_gt (hr_pos hh ξ ζ)
          have hr_sq : (r h ξ ζ) ^ 2 = Q h ξ ζ := Real.sq_sqrt (le_of_lt (hQ_pos hh ξ ζ))
          have hr_d : HasDerivAt (fun x => r h x ζ) ((c₀ * ξ - b * ζ) / r h ξ ζ) ξ := by
            convert hQ_d.sqrt (ne_of_gt (hQ_pos hh ξ ζ)) using 1
            change (c₀ * ξ - b * ζ) / r h ξ ζ = 2 * (c₀ * ξ - b * ζ) / (2 * r h ξ ζ)
            field_simp [hr_ne]
          have hden_d : HasDerivAt (fun x => D * h * r h x ζ)
              (D * h * ((c₀ * ξ - b * ζ) / r h ξ ζ)) ξ :=
            hr_d.const_mul (D * h)
          have hnum_d : HasDerivAt (fun x => D ^ 2 * x * ζ + b * h ^ 2) (D ^ 2 * ζ) ξ := by
            convert (((hasDerivAt_id ξ).const_mul (D ^ 2)).mul_const ζ).add
              (hasDerivAt_const ξ (b * h ^ 2)) using 1
            · funext x
              simp only [Pi.add_apply, id_eq]
            · ring
          have hden_ne : D * h * r h ξ ζ ≠ 0 := mul_ne_zero (mul_ne_zero hD hh_ne) hr_ne
          have hquot_d := hnum_d.div hden_d hden_ne
          have harc_d := hquot_d.arctan
          convert harc_d using 1
          dsimp [F₁]
          have hA_ne : D ^ 2 * ξ ^ 2 + a * h ^ 2 ≠ 0 := ne_of_gt (hA_pos ξ)
          have hsum_sq_pos :
              0 < (D * h * r h ξ ζ) ^ 2 + (D ^ 2 * ξ * ζ + b * h ^ 2) ^ 2 := by
            have : 0 < (D * h * r h ξ ζ) ^ 2 := sq_pos_of_ne_zero hden_ne
            positivity
          have h1_ne : 1 + ((D ^ 2 * ξ * ζ + b * h ^ 2) / (D * h * r h ξ ζ)) ^ 2 ≠ 0 := by
            have : 0 ≤ ((D ^ 2 * ξ * ζ + b * h ^ 2) / (D * h * r h ξ ζ)) ^ 2 := sq_nonneg _
            linarith
          field_simp [hD, hh_ne, hr_ne, hA_ne, h1_ne, ne_of_gt hsum_sq_pos]
          rw [hr_sq, hQ_poly h ξ ζ, ← hLagrange]
          ring
        have hF₁_cont : Continuous (fun x => F₁ x ζ) := by
          have hQ_c : Continuous (fun x => Q h x ζ) := by
            have hfn : (fun x => Q h x ζ) =
                fun x => c₀ * x ^ 2 - 2 * b * x * ζ + a * ζ ^ 2 + h ^ 2 :=
              funext (fun x => hQ_poly h x ζ)
            rw [hfn]
            continuity
          have h1_c : Continuous (fun x => (D * h) / (D ^ 2 * x ^ 2 + a * h ^ 2)) :=
            continuous_const.div (by continuity) (fun x => ne_of_gt (hA_pos x))
          have h2_c : Continuous (fun x => (a * ζ - b * x) / r h x ζ) :=
            (by continuity : Continuous (fun x => a * ζ - b * x)).div
              (Real.continuous_sqrt.comp hQ_c) (fun x => ne_of_gt (hr_pos hh x ζ))
          exact h1_c.mul h2_c
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun ξ _ => hderiv_Φ ξ) (hF₁_cont.intervalIntegrable (-δ) δ)
      have hF₁_int : ∀ ζ : ℝ, IntervalIntegrable (fun ξ => F₁ ξ ζ) MeasureTheory.volume (-δ) δ := by
        intro ζ
        have hQ_c : Continuous (fun x => Q h x ζ) := by
          have hfn : (fun x => Q h x ζ) =
              fun x => c₀ * x ^ 2 - 2 * b * x * ζ + a * ζ ^ 2 + h ^ 2 :=
            funext (fun x => hQ_poly h x ζ)
          rw [hfn]
          continuity
        have h1_c : Continuous (fun x => (D * h) / (D ^ 2 * x ^ 2 + a * h ^ 2)) :=
          continuous_const.div (by continuity) (fun x => ne_of_gt (hA_pos x))
        have h2_c : Continuous (fun x => (a * ζ - b * x) / r h x ζ) :=
          (by continuity : Continuous (fun x => a * ζ - b * x)).div
            (Real.continuous_sqrt.comp hQ_c) (fun x => ne_of_gt (hr_pos hh x ζ))
        exact (h1_c.mul h2_c).intervalIntegrable (-δ) δ
      rw [intervalIntegral.integral_sub (hF₁_int δ) (hF₁_int (-δ)), hOuter δ, hOuter (-δ)]
    have hPosLim : ∀ (K β R₀Sq : ℝ), 0 < K → 0 < R₀Sq →
        Filter.Tendsto
          (fun h : ℝ => Real.arctan ((K + β * h ^ 2) / (h * Real.sqrt (R₀Sq + h ^ 2))))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.pi / 2)) := by
      intro K β R₀Sq hK hR₀Sq
      let R₀ : ℝ := Real.sqrt R₀Sq
      have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr hR₀Sq
      have hR₀_sq : R₀ ^ 2 = R₀Sq := Real.sq_sqrt (le_of_lt hR₀Sq)
      let h₁ : ℝ := min (Real.sqrt (K / (2 * (|β| + 1)))) (Real.sqrt (3 * R₀Sq))
      have hh₁_pos : 0 < h₁ := by
        apply lt_min
        · exact Real.sqrt_pos.mpr (div_pos hK (by positivity))
        · exact Real.sqrt_pos.mpr (by positivity)
      let c_lo : ℝ := K / (4 * R₀)
      have hc_lo_pos : 0 < c_lo := div_pos hK (by positivity)
      have h_inv_atTop : Filter.Tendsto (fun h : ℝ => c_lo * h⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc_lo_pos tendsto_inv_nhdsGT_zero
      have h_ev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
          c_lo * h⁻¹ ≤ (K + β * h ^ 2) / (h * Real.sqrt (R₀Sq + h ^ 2)) := by
        have hmem : Set.Ioi (0 : ℝ) ∩ Set.Ioo (-h₁) h₁ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          inter_mem_nhdsWithin (Set.Ioi 0) (Ioo_mem_nhds (by linarith : -h₁ < 0) hh₁_pos)
        filter_upwards [hmem] with h ⟨hh_pos, ⟨_, hh_lt⟩⟩
        have hh_pos' : 0 < h := hh_pos
        have hh_lt1 : h < Real.sqrt (K / (2 * (|β| + 1))) := lt_of_lt_of_le hh_lt (min_le_left _ _)
        have hh_lt2 : h < Real.sqrt (3 * R₀Sq) := lt_of_lt_of_le hh_lt (min_le_right _ _)
        have hsq1 : h ^ 2 ≤ K / (2 * (|β| + 1)) := by
          have h1 : h ^ 2 ≤ (Real.sqrt (K / (2 * (|β| + 1)))) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hh_pos') (le_of_lt hh_lt1) 2
          rwa [Real.sq_sqrt (le_of_lt (div_pos hK (by positivity)))] at h1
        have hnum_ge : K / 2 ≤ K + β * h ^ 2 := by
          have hmul : (|β| + 1) * h ^ 2 ≤ K / 2 := by
            have hpos_b : 0 < 2 * (|β| + 1) := by positivity
            have := (le_div_iff₀ hpos_b).mp hsq1
            linarith
          have hb_lo : -|β| * h ^ 2 ≤ β * h ^ 2 :=
            mul_le_mul_of_nonneg_right (neg_abs_le β) (sq_nonneg h)
          nlinarith [sq_nonneg h]
        have hsq2 : h ^ 2 ≤ 3 * R₀Sq := by
          have h2 : h ^ 2 ≤ (Real.sqrt (3 * R₀Sq)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hh_pos') (le_of_lt hh_lt2) 2
          rwa [Real.sq_sqrt (by positivity)] at h2
        have hsqrt_le : Real.sqrt (R₀Sq + h ^ 2) ≤ 2 * R₀ := by
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity, by nlinarith [hR₀_sq]⟩
        have hden_pos : 0 < h * Real.sqrt (R₀Sq + h ^ 2) :=
          mul_pos hh_pos' (Real.sqrt_pos.mpr (by positivity))
        have hden_le : h * Real.sqrt (R₀Sq + h ^ 2) ≤ 2 * R₀ * h := by
          nlinarith
        calc c_lo * h⁻¹
            = (K / 2) / (2 * R₀ * h) := by
              dsimp [c_lo]
              field_simp [ne_of_gt hh_pos', ne_of_gt hR₀_pos]
              ring
          _ ≤ (K / 2) / (h * Real.sqrt (R₀Sq + h ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
          _ ≤ (K + β * h ^ 2) / (h * Real.sqrt (R₀Sq + h ^ 2)) :=
              div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
      have h_arg_atTop : Filter.Tendsto
          (fun h : ℝ => (K + β * h ^ 2) / (h * Real.sqrt (R₀Sq + h ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        Filter.tendsto_atTop_mono' _ h_ev h_inv_atTop
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h_arg_atTop
    have hCorner : ∀ (ξ₀ ζ₀ : ℝ), ξ₀ ≠ 0 → ζ₀ ≠ 0 →
        Filter.Tendsto (fun h : ℝ => Φ h ξ₀ ζ₀)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (if 0 < D * ξ₀ * ζ₀ then Real.pi / 2 else -(Real.pi / 2))) := by
      intro ξ₀ ζ₀ hξ₀ hζ₀
      let R₀Sq : ℝ := (ξ₀ * vo.1 - ζ₀ * vu.1) ^ 2 + (ξ₀ * vo.2 - ζ₀ * vu.2) ^ 2
      have hR₀Sq_pos : 0 < R₀Sq := by
        by_contra hle
        rw [not_lt] at hle
        have h1 : ξ₀ * vo.1 - ζ₀ * vu.1 = 0 := by
          dsimp [R₀Sq] at hle
          nlinarith [sq_nonneg (ξ₀ * vo.1 - ζ₀ * vu.1), sq_nonneg (ξ₀ * vo.2 - ζ₀ * vu.2)]
        have h2 : ξ₀ * vo.2 - ζ₀ * vu.2 = 0 := by
          dsimp [R₀Sq] at hle
          nlinarith [sq_nonneg (ξ₀ * vo.1 - ζ₀ * vu.1), sq_nonneg (ξ₀ * vo.2 - ζ₀ * vu.2)]
        have hdet0 : (ξ₀ * vo.1 - ζ₀ * vu.1) * vu.2 - (ξ₀ * vo.2 - ζ₀ * vu.2) * vu.1 = 0 := by
          rw [h1, h2]; ring
        have hdet_eq :
            (ξ₀ * vo.1 - ζ₀ * vu.1) * vu.2 - (ξ₀ * vo.2 - ζ₀ * vu.2) * vu.1 = ξ₀ * D := by
          dsimp [D]; ring
        rw [hdet_eq] at hdet0
        exact mul_ne_zero hξ₀ hD hdet0
      let K : ℝ := D * ξ₀ * ζ₀
      have hK_ne : K ≠ 0 := mul_ne_zero (mul_ne_zero hD hξ₀) hζ₀
      let β : ℝ := b / D
      have hΦ_eq : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
          Real.arctan ((K + β * h ^ 2) / (h * Real.sqrt (R₀Sq + h ^ 2))) = Φ h ξ₀ ζ₀ := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh_ne : h ≠ 0 := ne_of_gt hh
        dsimp [Φ, r, Q, R₀Sq, K, β]
        congr 1
        have hsqrt_ne : Real.sqrt
            ((ξ₀ * vo.1 - ζ₀ * vu.1) ^ 2 + (ξ₀ * vo.2 - ζ₀ * vu.2) ^ 2 + h ^ 2) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (hQ_pos hh ξ₀ ζ₀))
        field_simp [hD, hh_ne, hsqrt_ne]
      change Filter.Tendsto (fun h : ℝ => Φ h ξ₀ ζ₀) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (if 0 < K then Real.pi / 2 else -(Real.pi / 2)))
      by_cases hK_pos : 0 < K
      · simp only [hK_pos, ↓reduceIte]
        exact (hPosLim K β R₀Sq hK_pos hR₀Sq_pos).congr' hΦ_eq
      · simp only [hK_pos, ↓reduceIte]
        have hK_neg : K < 0 := lt_of_le_of_ne (not_lt.mp hK_pos) hK_ne
        have h_neg_pos : 0 < -K := neg_pos.mpr hK_neg
        have h1 := (hPosLim (-K) (-β) R₀Sq h_neg_pos hR₀Sq_pos).neg
        have h_neg_eq : (fun h : ℝ =>
            -Real.arctan (((-K) + (-β) * h ^ 2) / (h * Real.sqrt (R₀Sq + h ^ 2)))) =
            fun h : ℝ => Real.arctan ((K + β * h ^ 2) / (h * Real.sqrt (R₀Sq + h ^ 2))) := by
          funext h
          rw [← Real.arctan_neg]
          congr 1
          ring
        rw [h_neg_eq] at h1
        exact h1.congr' hΦ_eq
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have hnδ_ne : -δ ≠ 0 := neg_ne_zero.mpr hδ_ne
    have hLim_pp := hCorner δ δ hδ_ne hδ_ne
    have hLim_np := hCorner (-δ) δ hnδ_ne hδ_ne
    have hLim_pn := hCorner δ (-δ) hδ_ne hnδ_ne
    have hLim_nn := hCorner (-δ) (-δ) hnδ_ne hnδ_ne
    have hComb := ((hLim_pp.sub hLim_np).sub (hLim_pn.sub hLim_nn)).const_mul (1 / (2 * Real.pi))
    have hEvEq : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (1 / (2 * Real.pi)) * ((Φ h δ δ - Φ h (-δ) δ) - (Φ h δ (-δ) - Φ h (-δ) (-δ))) =
        (1 / (2 * Real.pi)) *
          intervalIntegral
            (fun ξ =>
              intervalIntegral
                (fun ζ =>
                  (D * h) /
                    ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
                (-δ) δ MeasureTheory.volume)
            (-δ) δ MeasureTheory.volume := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [hEval h hh]
    have hVal :
        (1 / (2 * Real.pi)) *
          (((if 0 < D * δ * δ then Real.pi / 2 else -(Real.pi / 2)) -
            (if 0 < D * -δ * δ then Real.pi / 2 else -(Real.pi / 2))) -
           ((if 0 < D * δ * -δ then Real.pi / 2 else -(Real.pi / 2)) -
            (if 0 < D * -δ * -δ then Real.pi / 2 else -(Real.pi / 2)))) =
        (sgn : ℝ) := by
      have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
      by_cases hD_pos : 0 < D
      · have hp1 : 0 < D * δ * δ := by nlinarith
        have hn1 : ¬ (0 < D * -δ * δ) := by nlinarith
        have hn2 : ¬ (0 < D * δ * -δ) := by nlinarith
        have hp2 : 0 < D * -δ * -δ := by nlinarith
        dsimp [sgn]
        simp only [hp1, hn1, hn2, hp2, hD_pos, ↓reduceIte]
        push_cast
        field_simp [ne_of_gt Real.pi_pos]
        ring
      · have hD_neg : D < 0 := lt_of_le_of_ne (not_lt.mp hD_pos) hD
        have hp1 : ¬ (0 < D * δ * δ) := by nlinarith
        have hn1 : 0 < D * -δ * δ := by nlinarith
        have hn2 : 0 < D * δ * -δ := by nlinarith
        have hp2 : ¬ (0 < D * -δ * -δ) := by nlinarith
        dsimp [sgn]
        simp only [hp1, hn1, hn2, hp2, hD_pos, ↓reduceIte]
        push_cast
        field_simp [ne_of_gt Real.pi_pos]
        ring
    rw [hVal] at hComb
    exact hComb.congr' hEvEq
  
  
  
  
  obtain ⟨v_min, c_ch, M₁, M₂, _M₃,
      hv_min, hc_ch, hM₁, hM₂, _hM₃,
      hDerivBd, _hd2Bd, _hLip0, _hLip1, hChord, hTay, _hTay1⟩ :=
    rbg_knot_chord_arc_and_taylor2 K_W
  have hRegKW : ∀ θ : ℝ, deriv (projXY ∘ K_W.curve) θ ≠ (0, 0) := by
    intro θ
    rw [hKW_eq]
    exact hRegW ε_r ⟨hValidW.2.1, le_rfl⟩ θ
  let e₁_bb : ℝ → R3 := fun θ =>
    (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)‖) •
      crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)
  have hStep4 :
      ∃ (ρ₀ ρ_vert : ℝ),
        0 < ρ₀ ∧
        0 < ρ_vert ∧
        (∀ ρ ∈ Set.Ioc (0 : ℝ) ρ₀, ∀ s t : ℝ, K_W.curve s ≠ K_W.curve t + ρ • e₁_bb t) ∧
        (∀ ρ ∈ Set.Ioc (0 : ℝ) ρ₀, ∀ ρ_v ∈ Set.Ioc (0 : ℝ) ρ_vert,
          gaussLinking K_W.curve (fun θ => K_W.curve θ + ρ • e₁_bb θ) =
            gaussLinking K_W.curve (fun θ => K_W.curve θ + BraidClosure.mkR3 0 0 ρ_v)) := by
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have norm_sq_r3 : ∀ u : R3, ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
      intro u
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have inner_r3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have he₂_norm : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by
        rw [norm_sq_r3]
        simp [e₂, BraidClosure.mkR3]
      have h1 := Real.sqrt_sq (norm_nonneg e₂)
      rw [hsq, Real.sqrt_one] at h1
      exact h1.symm
    let dK : ℝ → R3 := deriv K_W.curve
    have hdK_smooth : ContDiff ℝ (⊤ : ℕ∞) dK := by
      rw [contDiff_infty]
      intro n
      have h1 : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) K_W.curve :=
        K_W.smooth.of_le (by exact_mod_cast le_top)
      exact h1.deriv'
    have hdK_per : ∀ t : ℝ, dK (t + 2 * Real.pi) = dK t := by
      intro t
      dsimp [dK]
      rw [← deriv_comp_add_const K_W.curve (2 * Real.pi) t]
      have hfun : (fun x => K_W.curve (x + 2 * Real.pi)) = K_W.curve := funext K_W.periodic
      rw [hfun]
    let d0 : ℝ → ℝ := fun θ => dK θ 0
    let d1 : ℝ → ℝ := fun θ => dK θ 1
    let d2 : ℝ → ℝ := fun θ => dK θ 2
    have hd0_smooth : ContDiff ℝ (⊤ : ℕ∞) d0 := (inscribedProjR3 0).contDiff.comp hdK_smooth
    have hd1_smooth : ContDiff ℝ (⊤ : ℕ∞) d1 := (inscribedProjR3 1).contDiff.comp hdK_smooth
    have hd2_smooth : ContDiff ℝ (⊤ : ℕ∞) d2 := (inscribedProjR3 2).contDiff.comp hdK_smooth
    let projXY_CLM : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
    let Q_xy : ℝ → ℝ := fun θ => (d0 θ) ^ 2 + (d1 θ) ^ 2
    have hQ_xy_pos : ∀ θ : ℝ, 0 < Q_xy θ := by
      intro θ
      have hK_diff : DifferentiableAt ℝ K_W.curve θ :=
        (K_W.smooth.differentiable (by decide)).differentiableAt
      have hComp : HasDerivAt (projXY_CLM ∘ K_W.curve) (projXY_CLM (dK θ)) θ :=
        projXY_CLM.hasFDerivAt.comp_hasDerivAt θ hK_diff.hasDerivAt
      have hEqProj : (projXY_CLM ∘ K_W.curve : ℝ → ℝ × ℝ) = projXY ∘ K_W.curve := rfl
      rw [hEqProj] at hComp
      have hDerivXY : deriv (projXY ∘ K_W.curve) θ = (d0 θ, d1 θ) := hComp.deriv
      have hNe : (d0 θ, d1 θ) ≠ (0, 0) := by
        rw [← hDerivXY]
        exact hRegKW θ
      by_contra hle
      rw [not_lt] at hle
      have h0 : d0 θ = 0 := by
        dsimp [Q_xy] at hle
        nlinarith [sq_nonneg (d0 θ), sq_nonneg (d1 θ)]
      have h1 : d1 θ = 0 := by
        dsimp [Q_xy] at hle
        nlinarith [sq_nonneg (d0 θ), sq_nonneg (d1 θ)]
      exact hNe (Prod.ext h0 h1)
    have hQ_xy_smooth : ContDiff ℝ (⊤ : ℕ∞) Q_xy := (hd0_smooth.pow 2).add (hd1_smooth.pow 2)
    let S_xy : ℝ → ℝ := fun θ => Real.sqrt (Q_xy θ)
    have hS_xy_pos : ∀ θ : ℝ, 0 < S_xy θ := fun θ => Real.sqrt_pos.mpr (hQ_xy_pos θ)
    have hS_xy_ne : ∀ θ : ℝ, S_xy θ ≠ 0 := fun θ => ne_of_gt (hS_xy_pos θ)
    have hS_xy_sq : ∀ θ : ℝ, (S_xy θ) ^ 2 = Q_xy θ :=
      fun θ => Real.sq_sqrt (le_of_lt (hQ_xy_pos θ))
    have hS_xy_smooth : ContDiff ℝ (⊤ : ℕ∞) S_xy := by
      rw [contDiff_iff_contDiffAt]
      intro θ
      exact (hQ_xy_smooth.contDiffAt).sqrt (ne_of_gt (hQ_xy_pos θ))
    have hS_xy_per : Function.Periodic S_xy (2 * Real.pi) := by
      intro t
      dsimp [S_xy, Q_xy, d0, d1]
      rw [hdK_per t]
    let Q_all : ℝ → ℝ := fun θ => (d0 θ) ^ 2 + (d1 θ) ^ 2 + (d2 θ) ^ 2
    have hQ_all_eq : ∀ θ : ℝ, Q_all θ = ‖dK θ‖ ^ 2 := fun θ => (norm_sq_r3 (dK θ)).symm
    have hQ_all_pos : ∀ θ : ℝ, 0 < Q_all θ := by
      intro θ
      rw [hQ_all_eq θ]
      exact sq_pos_of_pos (lt_of_lt_of_le hv_min (hDerivBd θ).1)
    have hQ_all_smooth : ContDiff ℝ (⊤ : ℕ∞) Q_all :=
      ((hd0_smooth.pow 2).add (hd1_smooth.pow 2)).add (hd2_smooth.pow 2)
    let S_all : ℝ → ℝ := fun θ => ‖dK θ‖
    have hS_all_sqrt : ∀ θ : ℝ, S_all θ = Real.sqrt (Q_all θ) := by
      intro θ
      dsimp [S_all]
      rw [hQ_all_eq θ, Real.sqrt_sq (norm_nonneg _)]
    have hS_all_pos : ∀ θ : ℝ, 0 < S_all θ := fun θ => lt_of_lt_of_le hv_min (hDerivBd θ).1
    have hS_all_ne : ∀ θ : ℝ, S_all θ ≠ 0 := fun θ => ne_of_gt (hS_all_pos θ)
    have hS_all_sq : ∀ θ : ℝ, (S_all θ) ^ 2 = Q_all θ := fun θ => norm_sq_r3 (dK θ)
    have hS_all_smooth : ContDiff ℝ (⊤ : ℕ∞) S_all := by
      have hfn : S_all = fun θ => Real.sqrt (Q_all θ) := funext hS_all_sqrt
      rw [hfn, contDiff_iff_contDiffAt]
      intro θ
      exact (hQ_all_smooth.contDiffAt).sqrt (ne_of_gt (hQ_all_pos θ))
    have hS_all_per : Function.Periodic S_all (2 * Real.pi) := by
      intro t
      dsimp [S_all]
      rw [hdK_per t]
    have hcK_norm : ∀ θ : ℝ, ‖crossR3 (BraidClosure.mkR3 0 0 1) (dK θ)‖ = S_xy θ := by
      intro θ
      have hsq : ‖crossR3 (BraidClosure.mkR3 0 0 1) (dK θ)‖ ^ 2 = Q_xy θ := by
        rw [norm_sq_r3]
        simp [crossR3, BraidClosure.mkR3, Q_xy, d0, d1]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have he1_eq : ∀ θ : ℝ,
        e₁_bb θ = (-(d1 θ / S_xy θ)) • e₀ + (d0 θ / S_xy θ) • e₁ := by
      intro θ
      dsimp [e₁_bb]
      change (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (dK θ)‖) •
        crossR3 (BraidClosure.mkR3 0 0 1) (dK θ) = _
      rw [hcK_norm θ]
      ext i
      fin_cases i <;> simp [crossR3, BraidClosure.mkR3, e₀, e₁, d0, d1, div_eq_mul_inv, mul_comm]
    have he1_smooth : ContDiff ℝ (⊤ : ℕ∞) e₁_bb := by
      have hfn : e₁_bb = fun θ => (-(d1 θ / S_xy θ)) • e₀ + (d0 θ / S_xy θ) • e₁ :=
        funext he1_eq
      rw [hfn]
      exact ((hd1_smooth.div hS_xy_smooth hS_xy_ne).neg.smul contDiff_const).add
        ((hd0_smooth.div hS_xy_smooth hS_xy_ne).smul contDiff_const)
    have he1_per : ∀ t : ℝ, e₁_bb (t + 2 * Real.pi) = e₁_bb t := by
      intro t
      rw [he1_eq (t + 2 * Real.pi), he1_eq t]
      dsimp [d0, d1]
      rw [hdK_per t, hS_xy_per t]
    have he1_norm : ∀ θ : ℝ, ‖e₁_bb θ‖ = 1 := by
      intro θ
      have hsq : ‖e₁_bb θ‖ ^ 2 = 1 := by
        rw [norm_sq_r3, he1_eq θ]
        simp only [e₀, e₁, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          WithLp.ofLp_toLp]
        norm_num
        have hne := hS_xy_ne θ
        have hsq_xy := hS_xy_sq θ
        dsimp [Q_xy] at hsq_xy
        field_simp [hne]
        linarith
      have h1 := Real.sqrt_sq (norm_nonneg (e₁_bb θ))
      rw [hsq, Real.sqrt_one] at h1
      exact h1.symm
    have he1_orth : ∀ θ : ℝ, inner ℝ (dK θ) (e₁_bb θ) = 0 := by
      intro θ
      rw [inner_r3, he1_eq θ]
      simp only [e₀, e₁, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_toLp]
      norm_num
      dsimp [d0, d1]
      ring
    let e₂_bb : ℝ → R3 := fun θ =>
      (-(d0 θ * d2 θ / (S_all θ * S_xy θ))) • e₀ +
      (-(d1 θ * d2 θ / (S_all θ * S_xy θ))) • e₁ +
      (S_xy θ / S_all θ) • e₂
    have he2_smooth : ContDiff ℝ (⊤ : ℕ∞) e₂_bb := by
      have hprod_ne : ∀ θ : ℝ, S_all θ * S_xy θ ≠ 0 :=
        fun θ => mul_ne_zero (hS_all_ne θ) (hS_xy_ne θ)
      have hprod_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => S_all θ * S_xy θ) :=
        hS_all_smooth.mul hS_xy_smooth
      exact ((((hd0_smooth.mul hd2_smooth).div hprod_sm hprod_ne).neg.smul contDiff_const).add
        (((hd1_smooth.mul hd2_smooth).div hprod_sm hprod_ne).neg.smul contDiff_const)).add
        ((hS_xy_smooth.div hS_all_smooth hS_all_ne).smul contDiff_const)
    have he2_per : ∀ t : ℝ, e₂_bb (t + 2 * Real.pi) = e₂_bb t := by
      intro t
      dsimp [e₂_bb, d0, d1, d2]
      rw [hdK_per t, hS_all_per t, hS_xy_per t]
    have he2_coords : ∀ θ : ℝ,
        e₂_bb θ 0 = -(d0 θ * d2 θ / (S_all θ * S_xy θ)) ∧
        e₂_bb θ 1 = -(d1 θ * d2 θ / (S_all θ * S_xy θ)) ∧
        e₂_bb θ 2 = S_xy θ / S_all θ := by
      intro θ
      refine ⟨?_, ?_, ?_⟩ <;> simp [e₂_bb, e₀, e₁, e₂, BraidClosure.mkR3]
    have he2_norm : ∀ θ : ℝ, ‖e₂_bb θ‖ = 1 := by
      intro θ
      obtain ⟨hc0, hc1, hc2⟩ := he2_coords θ
      have hsq : ‖e₂_bb θ‖ ^ 2 = 1 := by
        rw [norm_sq_r3, hc0, hc1, hc2]
        have hne1 := hS_all_ne θ
        have hne2 := hS_xy_ne θ
        have hsq1 := hS_all_sq θ
        have hsq2 := hS_xy_sq θ
        dsimp [Q_all] at hsq1
        dsimp [Q_xy] at hsq2
        field_simp [hne1, hne2]
        have h4 : (S_xy θ) ^ 4 = ((S_xy θ) ^ 2) ^ 2 := by ring
        rw [h4, hsq1, hsq2]
        ring
      have h1 := Real.sqrt_sq (norm_nonneg (e₂_bb θ))
      rw [hsq, Real.sqrt_one] at h1
      exact h1.symm
    have he2_orth_dK : ∀ θ : ℝ, inner ℝ (dK θ) (e₂_bb θ) = 0 := by
      intro θ
      obtain ⟨hc0, hc1, hc2⟩ := he2_coords θ
      rw [inner_r3, hc0, hc1, hc2]
      change d0 θ * -(d0 θ * d2 θ / (S_all θ * S_xy θ)) +
        d1 θ * -(d1 θ * d2 θ / (S_all θ * S_xy θ)) +
        d2 θ * (S_xy θ / S_all θ) = 0
      have hne1 := hS_all_ne θ
      have hne2 := hS_xy_ne θ
      have hsq2 := hS_xy_sq θ
      dsimp [Q_xy] at hsq2
      field_simp [hne1, hne2]
      rw [hsq2]
      ring
    have he12_orth : ∀ θ : ℝ, inner ℝ (e₁_bb θ) (e₂_bb θ) = 0 := by
      intro θ
      obtain ⟨hc0, hc1, hc2⟩ := he2_coords θ
      rw [inner_r3, he1_eq θ, hc0, hc1, hc2]
      simp only [e₀, e₁, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_toLp]
      norm_num
      ring
    have he2_z : ∀ θ : ℝ, inner ℝ e₂ (e₂_bb θ) = S_xy θ / S_all θ := by
      intro θ
      obtain ⟨hc0, hc1, hc2⟩ := he2_coords θ
      rw [inner_r3, hc0, hc1, hc2]
      simp [e₂, BraidClosure.mkR3]
    obtain ⟨θ_min, _, hθ_min⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi))).exists_isMinOn
        ⟨0, le_rfl, le_of_lt Real.two_pi_pos⟩
        hS_xy_smooth.continuous.continuousOn
    let s_min : ℝ := S_xy θ_min
    have hs_min_pos : 0 < s_min := hS_xy_pos θ_min
    have hs_min_le : ∀ θ : ℝ, s_min ≤ S_xy θ := by
      intro θ
      obtain ⟨y, hy, hSy⟩ := hS_xy_per.exists_mem_Ico₀ Real.two_pi_pos θ
      calc s_min ≤ S_xy y := isMinOn_iff.mp hθ_min y (Set.Ico_subset_Icc_self hy)
        _ = S_xy θ := hSy.symm
    let h_min : ℝ := min 1 (s_min / M₁)
    have hh_min_pos : 0 < h_min := lt_min zero_lt_one (div_pos hs_min_pos hM₁)
    have hh_min_le1 : h_min ≤ 1 := min_le_left _ _
    have hh_min_ratio : ∀ θ : ℝ, h_min ≤ S_xy θ / S_all θ := by
      intro θ
      rw [le_div_iff₀ (hS_all_pos θ)]
      have h1 : h_min ≤ s_min / M₁ := min_le_right _ _
      have h2 : S_all θ ≤ M₁ := (hDerivBd θ).2
      have h3 : h_min * S_all θ ≤ (s_min / M₁) * M₁ := by
        calc h_min * S_all θ ≤ (s_min / M₁) * S_all θ :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (hS_all_pos θ))
          _ ≤ (s_min / M₁) * M₁ :=
              mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos hs_min_pos hM₁))
      rw [div_mul_cancel₀ _ (ne_of_gt hM₁)] at h3
      exact le_trans h3 (hs_min_le θ)
    let δ₀ : ℝ := min Real.pi (v_min / (4 * M₂))
    have hδ₀_pos : 0 < δ₀ := lt_min Real.pi_pos (div_pos hv_min (by positivity))
    have hM₂_δ₀ : ∀ h : ℝ, |h| ≤ δ₀ → M₂ * |h| ≤ v_min / 4 := by
      intro h hh
      have h1 : δ₀ ≤ v_min / (4 * M₂) := min_le_right _ _
      have h2 : M₂ * |h| ≤ M₂ * (v_min / (4 * M₂)) :=
        mul_le_mul_of_nonneg_left (le_trans hh h1) (le_of_lt hM₂)
      have h3 : M₂ * (v_min / (4 * M₂)) = v_min / 4 := by
        field_simp [ne_of_gt hM₂]
      linarith
    let ρ₀ : ℝ := c_ch * δ₀ / 2
    have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
    let ρ_vert : ℝ := min ρ₀ (h_min * v_min ^ 2 / (8 * M₂))
    have hρ_vert_pos : 0 < ρ_vert := lt_min hρ₀_pos (div_pos (by positivity) (by positivity))
    have hρ_vert_le_ρ₀ : ρ_vert ≤ ρ₀ := min_le_left _ _
    have hShift : ∀ s t : ℝ, ∃ h ∈ Set.Icc (-Real.pi) Real.pi, K_W.curve (t + h) = K_W.curve s := by
      intro s t
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      let k : ℤ := Int.floor ((s - t + Real.pi) / (2 * Real.pi))
      let h : ℝ := s - t - (k : ℝ) * (2 * Real.pi)
      refine ⟨h, ⟨?_, ?_⟩, ?_⟩
      · have hle : (k : ℝ) ≤ (s - t + Real.pi) / (2 * Real.pi) := Int.floor_le _
        have hmul : (k : ℝ) * (2 * Real.pi) ≤ s - t + Real.pi := (le_div_iff₀ hp).mp hle
        dsimp only [h]
        linarith
      · have hlt : (s - t + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : s - t + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
        have hexp : ((k : ℝ) + 1) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
          ring
        rw [hexp] at hmul
        dsimp only [h]
        linarith
      · have harg : t + h = s - (k : ℝ) * (2 * Real.pi) := by dsimp only [h]; ring
        rw [harg]
        exact (Function.Periodic.sub_int_mul_eq K_W.periodic k)
    have hModeA : ∀ (N : R3) (t r : ℝ),
        ‖N‖ = 1 → inner ℝ (dK t) N = 0 → r ∈ Set.Ioc (0 : ℝ) ρ₀ →
        ∀ s : ℝ, K_W.curve s ≠ K_W.curve t + r • N := by
      intro N t r hN_norm hN_orth ⟨hr_pos, hr_le⟩ s hEq
      obtain ⟨h, hh_icc, hKh⟩ := hShift s t
      have hDiff : K_W.curve (t + h) - K_W.curve t = r • N := by
        rw [hKh, hEq, add_sub_cancel_left]
      have hrN_norm : ‖r • N‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hN_norm, mul_one]
      rcases le_or_gt δ₀ |h| with h_far | h_near
      · have h1 : c_ch * δ₀ ≤ c_ch * |h| := mul_le_mul_of_nonneg_left h_far (le_of_lt hc_ch)
        have h2 : c_ch * |h| ≤ r := by
          have := hChord t h hh_icc
          rwa [hDiff, hrN_norm] at this
        dsimp [ρ₀] at hr_le
        linarith [mul_pos hc_ch hδ₀_pos]
      · have hrem_eq : K_W.curve (t + h) - K_W.curve t - h • dK t = r • N - h • dK t := by
          rw [hDiff]
        have horth_smul : inner ℝ (r • N) (h • dK t) = 0 := by
          rw [inner_smul_left, inner_smul_right, real_inner_comm (dK t) N, hN_orth]
          simp
        have hpyth : ‖r • N - h • dK t‖ ^ 2 = r ^ 2 + h ^ 2 * ‖dK t‖ ^ 2 := by
          rw [norm_sub_sq_real, hrN_norm, horth_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        have hdK_ge : v_min ^ 2 * h ^ 2 ≤ h ^ 2 * ‖dK t‖ ^ 2 := by
          have hv_le := (hDerivBd t).1
          have hsq : v_min ^ 2 ≤ ‖dK t‖ ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hv_min) hv_le 2
          nlinarith [sq_nonneg h]
        have htay : ‖r • N - h • dK t‖ ≤ M₂ * h ^ 2 := by
          rw [← hrem_eq]
          exact hTay t h
        have htay_sq : ‖r • N - h • dK t‖ ^ 2 ≤ (M₂ * |h|) ^ 2 * h ^ 2 := by
          have h1 : ‖r • N - h • dK t‖ ^ 2 ≤ (M₂ * h ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htay 2
          have h2 : (M₂ * h ^ 2) ^ 2 = (M₂ * |h|) ^ 2 * h ^ 2 := by
            have habs : |h| ^ 2 = h ^ 2 := sq_abs h
            calc (M₂ * h ^ 2) ^ 2 = M₂ ^ 2 * h ^ 2 * h ^ 2 := by ring
              _ = M₂ ^ 2 * |h| ^ 2 * h ^ 2 := by rw [habs]
              _ = (M₂ * |h|) ^ 2 * h ^ 2 := by ring
          rwa [h2] at h1
        have hM_le : (M₂ * |h|) ^ 2 ≤ (v_min / 4) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hM₂_δ₀ h (le_of_lt h_near)) 2
        have hub : (M₂ * |h|) ^ 2 * h ^ 2 ≤ (v_min ^ 2 / 16) * h ^ 2 := by
          nlinarith [sq_nonneg h]
        nlinarith [sq_pos_of_pos hr_pos, sq_nonneg h]
    have hModeB : ∀ (v t r : ℝ),
        v ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Ioc (0 : ℝ) ρ_vert →
        ∀ s : ℝ, K_W.curve s ≠ K_W.curve t + r • ((1 - v) • e₂_bb t + v • e₂) := by
      intro v t r ⟨hv0, hv1⟩ ⟨hr_pos, hr_le⟩ s hEq
      obtain ⟨h, hh_icc, hKh⟩ := hShift s t
      let V : R3 := (1 - v) • e₂_bb t + v • e₂
      have hV_norm : ‖V‖ ≤ 1 := by
        calc ‖V‖ ≤ ‖(1 - v) • e₂_bb t‖ + ‖v • e₂‖ := norm_add_le _ _
          _ = |1 - v| * ‖e₂_bb t‖ + |v| * ‖e₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = (1 - v) * 1 + v * 1 := by
              rw [abs_of_nonneg (by linarith), abs_of_nonneg hv0, he2_norm t, he₂_norm]
          _ = 1 := by ring
      have hV_inner : h_min ≤ inner ℝ V (e₂_bb t) := by
        dsimp [V]
        rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
          he2_norm t, he2_z t]
        simp only [conj_trivial]
        have hrat := hh_min_ratio t
        nlinarith [hh_min_le1]
      have hDiff : K_W.curve (t + h) - K_W.curve t = r • V := by
        rw [hKh, hEq, add_sub_cancel_left]
      have hrV_norm : ‖r • V‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        nlinarith [norm_nonneg V]
      rcases le_or_gt δ₀ |h| with h_far | h_near
      · have h1 : c_ch * δ₀ ≤ c_ch * |h| := mul_le_mul_of_nonneg_left h_far (le_of_lt hc_ch)
        have h2 : c_ch * |h| ≤ r := by
          have := hChord t h hh_icc
          rw [hDiff] at this
          exact le_trans this hrV_norm
        have hr_le0 : r ≤ ρ₀ := le_trans hr_le hρ_vert_le_ρ₀
        dsimp [ρ₀] at hr_le0
        linarith [mul_pos hc_ch hδ₀_pos]
      · let rem : R3 := K_W.curve (t + h) - K_W.curve t - h • dK t
        have hrem_eq : rem = r • V - h • dK t := by dsimp [rem]; rw [hDiff]
        have hrem_le : ‖rem‖ ≤ M₂ * h ^ 2 := hTay t h
        have hM_h : M₂ * h ^ 2 ≤ (v_min / 4) * |h| := by
          have h1 := hM₂_δ₀ h (le_of_lt h_near)
          calc M₂ * h ^ 2 = (M₂ * |h|) * |h| := by rw [← sq_abs h]; ring
            _ ≤ (v_min / 4) * |h| := mul_le_mul_of_nonneg_right h1 (abs_nonneg h)
        have h_hdK_eq : h • dK t = r • V - rem := by rw [hrem_eq]; abel
        have h_hdK_ge : |h| * v_min ≤ ‖h • dK t‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hDerivBd t).1 (abs_nonneg h)
        have h_hdK_le : ‖h • dK t‖ ≤ r + (v_min / 4) * |h| := by
          rw [h_hdK_eq]
          calc ‖r • V - rem‖ ≤ ‖r • V‖ + ‖rem‖ := norm_sub_le _ _
            _ ≤ r + M₂ * h ^ 2 := add_le_add hrV_norm hrem_le
            _ ≤ r + (v_min / 4) * |h| := add_le_add le_rfl hM_h
        have hh_bound : |h| * v_min ≤ 2 * r := by linarith
        have hh_sq_bound : h ^ 2 * v_min ^ 2 ≤ 4 * r ^ 2 := by
          have h1 : (|h| * v_min) ^ 2 ≤ (2 * r) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hh_bound 2
          have h2 : (|h| * v_min) ^ 2 = h ^ 2 * v_min ^ 2 := by
            rw [mul_pow, sq_abs]
          linarith
        have hcs : inner ℝ rem (e₂_bb t) ≤ M₂ * h ^ 2 := by
          calc inner ℝ rem (e₂_bb t) ≤ ‖rem‖ * ‖e₂_bb t‖ := real_inner_le_norm _ _
            _ = ‖rem‖ := by rw [he2_norm t, mul_one]
            _ ≤ M₂ * h ^ 2 := hrem_le
        have hinner_ge : r * h_min ≤ inner ℝ rem (e₂_bb t) := by
          rw [hrem_eq, inner_sub_left, inner_smul_left, inner_smul_left, he2_orth_dK t]
          simp only [conj_trivial, mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_left hV_inner (le_of_lt hr_pos)
        have hrh_le : r * h_min ≤ M₂ * h ^ 2 := le_trans hinner_ge hcs
        have hmul_v : r * h_min * v_min ^ 2 ≤ 4 * M₂ * r ^ 2 := by
          calc r * h_min * v_min ^ 2 ≤ (M₂ * h ^ 2) * v_min ^ 2 :=
                mul_le_mul_of_nonneg_right hrh_le (by positivity)
            _ = M₂ * (h ^ 2 * v_min ^ 2) := by ring
            _ ≤ M₂ * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hh_sq_bound (le_of_lt hM₂)
            _ = 4 * M₂ * r ^ 2 := by ring
        have hr_vert_bd : 8 * M₂ * r ≤ h_min * v_min ^ 2 := by
          have h1 : r ≤ h_min * v_min ^ 2 / (8 * M₂) := le_trans hr_le (min_le_right _ _)
          have hpos8 : 0 < 8 * M₂ := by positivity
          have := (le_div_iff₀ hpos8).mp h1
          linarith
        nlinarith [mul_pos hM₂ (sq_pos_of_pos hr_pos)]
    refine ⟨ρ₀, ρ_vert, hρ₀_pos, hρ_vert_pos, ?_, ?_⟩
    · intro ρ hρ s t
      exact hModeA (e₁_bb t) t ρ (he1_norm t) (he1_orth t) hρ s
    · intro ρ hρ ρ_v hρ_v
      let γ₁ : ℝ × ℝ → R3 := fun p => K_W.curve p.2
      have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := K_W.smooth.comp contDiff_snd
      have hγ₁_per : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) := fun _ s => K_W.periodic s
      have he1_p2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => e₁_bb p.2) :=
        he1_smooth.comp contDiff_snd
      have he2_p2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => e₂_bb p.2) :=
        he2_smooth.comp contDiff_snd
      let γ₂_1 : ℝ × ℝ → R3 := fun p =>
        K_W.curve p.2 + ((1 - p.1) * ρ + p.1 * ρ_vert) • e₁_bb p.2
      have hγ₂_1_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂_1 :=
        hγ₁_sm.add
          (((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul contDiff_const))).smul he1_p2)
      have hγ₂_1_per : ∀ u t : ℝ, γ₂_1 (u, t + 2 * Real.pi) = γ₂_1 (u, t) := by
        intro u t; dsimp [γ₂_1]; rw [K_W.periodic t, he1_per t]
      have hHom1 := hGauss γ₁ γ₂_1 hγ₁_sm hγ₁_per hγ₂_1_sm hγ₂_1_per (by
        intro u ⟨hu0, hu1⟩ s t
        have hru_pos : 0 < (1 - u) * ρ + u * ρ_vert := by
          rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
          · simpa using hρ_vert_pos
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu1_lt) hρ.1)
              (mul_nonneg hu0 (le_of_lt hρ_vert_pos))
        have hru_le : (1 - u) * ρ + u * ρ_vert ≤ ρ₀ := by
          calc (1 - u) * ρ + u * ρ_vert
              ≤ (1 - u) * ρ₀ + u * ρ₀ :=
                add_le_add (mul_le_mul_of_nonneg_left hρ.2 (sub_nonneg.mpr hu1))
                  (mul_le_mul_of_nonneg_left hρ_vert_le_ρ₀ hu0)
            _ = ρ₀ := by ring
        exact hModeA (e₁_bb t) t _ (he1_norm t) (he1_orth t) ⟨hru_pos, hru_le⟩ s)
      let γ₂_2 : ℝ × ℝ → R3 := fun p =>
        K_W.curve p.2 + ρ_vert •
          (Real.cos ((Real.pi / 2) * p.1) • e₁_bb p.2 +
           Real.sin ((Real.pi / 2) * p.1) • e₂_bb p.2)
      have hcos_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.cos ((Real.pi / 2) * p.1)) :=
        Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
      have hsin_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sin ((Real.pi / 2) * p.1)) :=
        Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
      have hrot_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ =>
            Real.cos ((Real.pi / 2) * p.1) • e₁_bb p.2 +
            Real.sin ((Real.pi / 2) * p.1) • e₂_bb p.2) :=
        (hcos_sm.smul he1_p2).add (hsin_sm.smul he2_p2)
      have hγ₂_2_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂_2 :=
        hγ₁_sm.add ((contDiff_const (c := ρ_vert)).smul hrot_sm)
      have hγ₂_2_per : ∀ u t : ℝ, γ₂_2 (u, t + 2 * Real.pi) = γ₂_2 (u, t) := by
        intro u t; dsimp [γ₂_2]; rw [K_W.periodic t, he1_per t, he2_per t]
      have hHom2 := hGauss γ₁ γ₂_2 hγ₁_sm hγ₁_per hγ₂_2_sm hγ₂_2_per (by
        intro u _ s t
        clear_value e₁_bb e₂_bb
        let N_u : R3 := Real.cos ((Real.pi / 2) * u) • e₁_bb t +
          Real.sin ((Real.pi / 2) * u) • e₂_bb t
        have hNu_norm : ‖N_u‖ = 1 := by
          have hsq : ‖N_u‖ ^ 2 = 1 := by
            dsimp only [N_u]
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              he1_norm t, he2_norm t, mul_one, mul_one, sq_abs, sq_abs,
              inner_smul_left, inner_smul_right, he12_orth t]
            simp only [conj_trivial, mul_zero]
            have hcs := Real.cos_sq_add_sin_sq ((Real.pi / 2) * u)
            linarith
          have h1 := Real.sqrt_sq (norm_nonneg N_u)
          rw [hsq, Real.sqrt_one] at h1
          exact h1.symm
        have hNu_orth : inner ℝ (dK t) N_u = 0 := by
          dsimp only [N_u]
          rw [inner_add_right, inner_smul_right, inner_smul_right, he1_orth t, he2_orth_dK t]
          simp
        exact hModeA N_u t ρ_vert hNu_norm hNu_orth ⟨hρ_vert_pos, hρ_vert_le_ρ₀⟩ s)
      let γ₂_3 : ℝ × ℝ → R3 := fun p =>
        K_W.curve p.2 + ρ_vert • ((1 - p.1) • e₂_bb p.2 + p.1 • e₂)
      have htilt_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - p.1) • e₂_bb p.2 + p.1 • e₂) :=
        ((contDiff_const.sub contDiff_fst).smul he2_p2).add (contDiff_fst.smul contDiff_const)
      have hγ₂_3_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂_3 :=
        hγ₁_sm.add ((contDiff_const (c := ρ_vert)).smul htilt_sm)
      have hγ₂_3_per : ∀ u t : ℝ, γ₂_3 (u, t + 2 * Real.pi) = γ₂_3 (u, t) := by
        intro u t; dsimp [γ₂_3]; rw [K_W.periodic t, he2_per t]
      have hHom3 := hGauss γ₁ γ₂_3 hγ₁_sm hγ₁_per hγ₂_3_sm hγ₂_3_per (by
        intro u hu s t
        exact hModeB u t ρ_vert hu ⟨hρ_vert_pos, le_rfl⟩ s)
      let γ₂_4 : ℝ × ℝ → R3 := fun p =>
        K_W.curve p.2 + ((1 - p.1) * ρ_vert + p.1 * ρ_v) • ((1 - (1 : ℝ)) • e₂_bb p.2 + (1 : ℝ) • e₂)
      have hv1_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - (1 : ℝ)) • e₂_bb p.2 + (1 : ℝ) • e₂) :=
        ((contDiff_const (c := 1 - (1 : ℝ))).smul he2_p2).add
          ((contDiff_const (c := (1 : ℝ))).smul contDiff_const)
      have hγ₂_4_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂_4 :=
        hγ₁_sm.add
          (((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul contDiff_const))).smul hv1_sm)
      have hγ₂_4_per : ∀ u t : ℝ, γ₂_4 (u, t + 2 * Real.pi) = γ₂_4 (u, t) := by
        intro u t; dsimp [γ₂_4]; rw [K_W.periodic t, he2_per t]
      have hHom4 := hGauss γ₁ γ₂_4 hγ₁_sm hγ₁_per hγ₂_4_sm hγ₂_4_per (by
        intro u ⟨hu0, hu1⟩ s t
        have hru_pos : 0 < (1 - u) * ρ_vert + u * ρ_v := by
          rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
          · simpa using hρ_v.1
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu1_lt) hρ_vert_pos)
              (mul_nonneg hu0 (le_of_lt hρ_v.1))
        have hru_le : (1 - u) * ρ_vert + u * ρ_v ≤ ρ_vert := by
          calc (1 - u) * ρ_vert + u * ρ_v
              ≤ (1 - u) * ρ_vert + u * ρ_vert :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ_v.2 hu0)
            _ = ρ_vert := by ring
        exact hModeB 1 t _ ⟨zero_le_one, le_rfl⟩ ⟨hru_pos, hru_le⟩ s)
      have h1_0 : (fun t => γ₂_1 (0, t)) = fun θ => K_W.curve θ + ρ • e₁_bb θ := by
        funext t; dsimp [γ₂_1]
        have : (1 - (0 : ℝ)) * ρ + 0 * ρ_vert = ρ := by ring
        rw [this]
      have h1_1 : (fun t => γ₂_1 (1, t)) = fun t => γ₂_2 (0, t) := by
        funext t; dsimp [γ₂_1, γ₂_2]
        rw [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
        have : (1 - (1 : ℝ)) * ρ + 1 * ρ_vert = ρ_vert := by ring
        rw [this]
      have h2_1 : (fun t => γ₂_2 (1, t)) = fun t => γ₂_3 (0, t) := by
        funext t; dsimp [γ₂_2, γ₂_3]
        rw [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add,
          sub_zero, one_smul, zero_smul, add_zero]
      have h3_1 : (fun t => γ₂_3 (1, t)) = fun t => γ₂_4 (0, t) := by
        funext t; dsimp [γ₂_3, γ₂_4]
        have : (1 - (0 : ℝ)) * ρ_vert + 0 * ρ_v = ρ_vert := by ring
        rw [this]
      have h4_1 : (fun t => γ₂_4 (1, t)) = fun θ => K_W.curve θ + BraidClosure.mkR3 0 0 ρ_v := by
        funext t; dsimp [γ₂_4]
        have : (1 - (1 : ℝ)) * ρ_vert + 1 * ρ_v = ρ_v := by ring
        rw [this, sub_self, zero_smul, zero_add, one_smul]
        congr 1
        ext i
        fin_cases i <;> simp [e₂, BraidClosure.mkR3]
      change gaussLinking (fun s => γ₁ (0, s)) (fun θ => K_W.curve θ + ρ • e₁_bb θ) =
        gaussLinking (fun s => γ₁ (1, s)) (fun θ => K_W.curve θ + BraidClosure.mkR3 0 0 ρ_v)
      rw [← h1_0, ← hHom1, h1_1, ← hHom2, h2_1, ← hHom3, h3_1, ← hHom4, h4_1]
  obtain ⟨ρ₀, ρ_vert, hρ₀_pos, hρ_vert_pos, hDisj_bb, hLk_bb_vert⟩ := hStep4
  
  
  
  
  have hFam_gen : ∀ ε_sm ∈ Set.Ioc (0 : ℝ) ε_r,
      IsSmoothKnotFamily
        (fun u θ => smoothCornerRound W ((1 - symmStep u) * ε_r + symmStep u * ε_sm) θ) := by
    intro ε_sm ⟨hε_sm_pos, hε_sm_le⟩
    have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hSymm_bd : ∀ u : ℝ, 0 ≤ symmStep u ∧ symmStep u ≤ 1 := by
      intro u
      unfold symmStep
      have h1 := Real.smoothTransition.nonneg u
      have h2 := Real.smoothTransition.le_one u
      have h3 := Real.smoothTransition.nonneg (1 - u)
      have h4 := Real.smoothTransition.le_one (1 - u)
      exact ⟨by linarith, by linarith⟩
    let ε_fn : ℝ → ℝ := fun u => (1 - symmStep u) * ε_r + symmStep u * ε_sm
    have hε_fn_sm : ContDiff ℝ (⊤ : ℕ∞) ε_fn :=
      ((contDiff_const.sub hSymm_sm).mul contDiff_const).add (hSymm_sm.mul contDiff_const)
    have hε_fn_pos_le : ∀ u : ℝ, 0 < ε_fn u ∧ ε_fn u ≤ ε_r := by
      intro u
      obtain ⟨hs0, hs1⟩ := hSymm_bd u
      refine ⟨?_, ?_⟩
      · have h_ge : ε_sm ≤ ε_fn u := by
          dsimp only [ε_fn]
          calc ε_sm = (1 - symmStep u) * ε_sm + symmStep u * ε_sm := by ring
            _ ≤ (1 - symmStep u) * ε_r + symmStep u * ε_sm :=
                add_le_add (mul_le_mul_of_nonneg_left hε_sm_le (by linarith)) le_rfl
        exact lt_of_lt_of_le hε_sm_pos h_ge
      · dsimp only [ε_fn]
        calc (1 - symmStep u) * ε_r + symmStep u * ε_sm
            ≤ (1 - symmStep u) * ε_r + symmStep u * ε_r :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hε_sm_le hs0)
          _ = ε_r := by ring
    have hε_r_le_q : ε_r ≤ 1 / 4 := hValidW.2.2.1
    exact parametric_corner_round_knot_family W.length (fun _ => W) ε_fn
      (fun _ => rfl)
      (fun i => by simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => W[i.val]'i.isLt)))
      hε_fn_sm
      (fun u => ⟨(hε_fn_pos_le u).1, le_trans (hε_fn_pos_le u).2 hε_r_le_q⟩)
      (fun _ _ => hSimpW)
      (fun u _ =>
        (corner_round_avoidance_and_radius_tools.2.1 W ε_r (ε_fn u)
          hValidW (hε_fn_pos_le u).1 (hε_fn_pos_le u).2).1)
  obtain ⟨γ_sm, ρ_rd, M, θ_cr, v_cr, η,
      hγ_sm_smooth, hγ_sm_per, hρ_rd_pos, hLk_rd,
      hη_pos, hη_lt, hθ_bounds, hθ_sep, hAffXY, hExhaust, hZTransv⟩ :=
    rbg_bb_small_radius_crossing_isolation hGauss W ε_r
      hSimpW hValidW hFam_gen hRegW hVertNoHit hTransv
  obtain ⟨ρ_int, hρ_int_pos, hInt⟩ :=
    rbg_bb_flat_bump_lowering_integrality hGauss hJump
      γ_sm M θ_cr v_cr η
      hγ_sm_smooth hγ_sm_per hη_pos hη_lt hθ_bounds hθ_sep hAffXY hExhaust hZTransv
  let ρ_v : ℝ := min ρ_vert (min ρ_rd ρ_int)
  have hρ_v_pos : 0 < ρ_v := lt_min hρ_vert_pos (lt_min hρ_rd_pos hρ_int_pos)
  have hρ_v_vert : ρ_v ∈ Set.Ioc (0 : ℝ) ρ_vert := ⟨hρ_v_pos, min_le_left _ _⟩
  have hρ_v_rd : ρ_v ∈ Set.Ioc (0 : ℝ) ρ_rd :=
    ⟨hρ_v_pos, le_trans (min_le_right _ _) (min_le_left _ _)⟩
  have hρ_v_int : ρ_v ∈ Set.Ioc (0 : ℝ) ρ_int :=
    ⟨hρ_v_pos, le_trans (min_le_right _ _) (min_le_right _ _)⟩
  obtain ⟨w₀, hw₀⟩ := hInt ρ_v hρ_v_int
  refine ⟨w₀, ρ₀, hρ₀_pos, fun ρ hρ => ⟨hDisj_bb ρ hρ, ?_⟩⟩
  calc gaussLinking K_W.curve (fun θ => K_W.curve θ + ρ • e₁_bb θ)
      = gaussLinking K_W.curve (fun θ => K_W.curve θ + BraidClosure.mkR3 0 0 ρ_v) :=
        hLk_bb_vert ρ hρ ρ_v hρ_v_vert
    _ = gaussLinking (smoothCornerRound W ε_r)
          (fun θ => smoothCornerRound W ε_r θ + BraidClosure.mkR3 0 0 ρ_v) := by
        rw [hKW_eq]
    _ = gaussLinking γ_sm (fun θ => γ_sm θ + BraidClosure.mkR3 0 0 ρ_v) :=
        hLk_rd ρ_v hρ_v_rd
    _ = (w₀ : ℝ) := hw₀


theorem rbg_polygonal_band_sum_engine : GeneralBandSumStepProp :=
by
  have hGauss : RBGGaussHomotopyInv := rbg_annulus_gauss_shrink_birth_extract.1
  constructor
  · 
    intro K₁ K₂ m₁ m₂ lk ε avoid τ₁ τ₂ β_box δ₁ δ₂
      hε _hClosed hT₁ hT₂ hLk hβ_smooth hβ_inj hβ_det
      hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt
      hDisj₁₂ hAv₁ hAv₂ hAvβ hDisj_β_τ₂
      hOv₁ hNonRe₁ hOv₂ hNonRe₂
    obtain ⟨K_sum, τ_sum, σ₁, σ₂, γ₁, γ₂,
        hσ₁_smooth, hσ₂_smooth, hσ₁_deriv, hσ₁_0, hσ₁_end,
        hσ₂_deriv, hσ₂_pi, hσ₂_end,
        hγ₁_smooth, hγ₂_smooth, hγ₁_inj, hγ₂_inj,
        hγ₁_start, hγ₁_end, hγ₂_start, hγ₂_end,
        hγ₁_int, hγ₂_int, hγ₁_star, hγ₂_star,
        hτ_sum_smooth, hτ_sum_per, hτ_sum_core, hτ_sum_inj, hτ_sum_det,
        hBranches⟩ :=
      rbg_collar_matched_band_tube_geometry K₁ K₂ m₁ m₂ ε avoid τ₁ τ₂ β_box δ₁ δ₂
        hε hT₁ hT₂ hβ_smooth hβ_inj hβ_det
        hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt
        hDisj₁₂ hAv₁ hAv₂ hAvβ hDisj_β_τ₂
        hOv₁ hNonRe₁ hOv₂ hNonRe₂
    obtain ⟨hSelfLk, hCrossLk, hExtLk⟩ :=
      rbg_band_sum_biot_savart_linking hGauss gauss_linking_zero_of_disjoint_upper_disks
        K₁ K₂ K_sum m₁ m₂ lk ε τ₁ τ₂ τ_sum β_box δ₁ δ₂ σ₁ σ₂ γ₁ γ₂
        hε hT₁ hT₂ hLk hβ_smooth hβ_inj hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt
        hDisj₁₂ hDisj_β_τ₂ hOv₁ hNonRe₁ hOv₂ hNonRe₂
        hσ₁_smooth hσ₂_smooth hσ₁_deriv hσ₁_0 hσ₁_end hσ₂_deriv hσ₂_pi hσ₂_end
        hγ₁_smooth hγ₂_smooth hγ₁_start hγ₁_end hγ₂_start hγ₂_end hγ₁_int hγ₂_int
        hτ_sum_smooth hτ_sum_per hτ_sum_core hτ_sum_inj hBranches
    have hT_sum : IsFramedTube K_sum (m₁ + m₂ + 2 * (if ε = 1 then lk else -lk)) τ_sum :=
      ⟨hτ_sum_smooth, hτ_sum_per, hτ_sum_core, hτ_sum_inj, hτ_sum_det, hSelfLk⟩
    have hWit : IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum
        (m₁ + m₂ + 2 * (if ε = 1 then lk else -lk)) avoid
        τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ (Real.pi / 2) Real.pi (3 * Real.pi / 2) σ₁ σ₂ γ₁ γ₂ :=
      ⟨hε, hβ_smooth, hβ_inj, hβ_det,
       hδ₁_pos, hδ₁_lt, hδ₂_pos, hδ₂_lt,
       by linarith [Real.pi_pos], by linarith [Real.pi_pos],
       by linarith [Real.pi_pos], by linarith [Real.pi_pos],
       hσ₁_smooth, hσ₂_smooth, hσ₁_deriv, hσ₁_0, hσ₁_end,
       hσ₂_deriv, hσ₂_pi, hσ₂_end,
       hγ₁_smooth, hγ₂_smooth, hγ₁_inj, hγ₂_inj,
       hγ₁_start, hγ₁_end, hγ₂_start, hγ₂_end,
       hγ₁_int, hγ₂_int, hγ₁_star, hγ₂_star,
       hT₁, hT₂, hT_sum,
       hDisj₁₂, hAv₁, hAv₂, hAvβ, hDisj_β_τ₂,
       hOv₁, hNonRe₁, hOv₂, hNonRe₂, hBranches⟩
    have hFBS : IsFramedBandSum K₁ m₁ K₂ m₂ K_sum
        (m₁ + m₂ + 2 * (if ε = 1 then lk else -lk)) avoid :=
      ⟨τ₁, τ₂, τ_sum, ε, β_box, δ₁, δ₂, Real.pi / 2, Real.pi, 3 * Real.pi / 2,
       σ₁, σ₂, γ₁, γ₂, hWit⟩
    have h0_disk : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2
      norm_num
    obtain ⟨hBr1, hBr2, hBr3, hBr4⟩ := hBranches (0, 0) h0_disk
    have hσ₁_mono : MonotoneOn σ₁ (Set.Icc 0 (Real.pi / 2)) := by
      apply StrictMonoOn.monotoneOn
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hσ₁_smooth.continuous.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      exact hσ₁_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hσ₂_mono : MonotoneOn σ₂ (Set.Icc Real.pi (3 * Real.pi / 2)) := by
      apply StrictMonoOn.monotoneOn
      apply strictMonoOn_of_deriv_pos (convex_Icc Real.pi (3 * Real.pi / 2))
        hσ₂_smooth.continuous.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      exact hσ₂_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    refine ⟨K_sum, hFBS, ⟨τ_sum, σ₁, σ₂, γ₁, γ₂, hWit⟩, hCrossLk, hExtLk, ?_, ?_, ?_, ?_⟩
    · intro θ hθ
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
      have hpi2_mem : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [Real.pi_pos], le_rfl⟩
      refine ⟨σ₁ θ, ⟨?_, ?_⟩, ?_⟩
      · rw [← hσ₁_0]
        exact hσ₁_mono h0_mem hθ hθ.1
      · rw [← hσ₁_end]
        exact hσ₁_mono hθ hpi2_mem hθ.2
      · rw [← hτ_sum_core θ, hBr1 θ hθ]
        simp only [mul_zero]
        exact hT₁.2.2.1 (σ₁ θ)
    · intro θ hθ
      have hEq : K_sum.curve θ = β_box ((γ₁ θ).1, ((γ₁ θ).2, 0)) := by
        rw [← hτ_sum_core θ]
        have h := hBr2 θ hθ
        dsimp only at h
        simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
        exact h
      rcases eq_or_lt_of_le hθ.1 with h_lo | h_lo
      · rw [← h_lo] at hEq ⊢
        refine ⟨-1, by norm_num, -3 / 4, by norm_num, ?_⟩
        rw [hEq, hγ₁_start]
      · rcases lt_or_eq_of_le hθ.2 with h_hi | h_hi
        · obtain ⟨hu_ioo, hv_icc⟩ := hγ₁_int θ ⟨h_lo, h_hi⟩
          exact ⟨(γ₁ θ).1, ⟨le_of_lt hu_ioo.1, le_of_lt hu_ioo.2⟩, (γ₁ θ).2, hv_icc, hEq⟩
        · rw [h_hi] at hEq ⊢
          refine ⟨-1, by norm_num, 3 / 4, by norm_num, ?_⟩
          rw [hEq, hγ₁_end]
    · intro θ hθ
      have hpi_mem : Real.pi ∈ Set.Icc Real.pi (3 * Real.pi / 2) :=
        ⟨le_rfl, by linarith [Real.pi_pos]⟩
      have h3pi2_mem : 3 * Real.pi / 2 ∈ Set.Icc Real.pi (3 * Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], le_rfl⟩
      refine ⟨σ₂ θ, ⟨?_, ?_⟩, ?_⟩
      · rw [← hσ₂_pi]
        exact hσ₂_mono hpi_mem hθ hθ.1
      · rw [← hσ₂_end]
        exact hσ₂_mono hθ h3pi2_mem hθ.2
      · rw [← hτ_sum_core θ, hBr3 θ hθ]
        simp only [mul_zero, add_zero]
    · intro θ hθ
      have hEq : K_sum.curve θ = β_box ((γ₂ θ).1, ((γ₂ θ).2, 0)) := by
        rw [← hτ_sum_core θ]
        have h := hBr4 θ hθ
        dsimp only at h
        simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
        exact h
      rcases eq_or_lt_of_le hθ.1 with h_lo | h_lo
      · rw [← h_lo] at hEq ⊢
        refine ⟨1, by norm_num, 3 / 4, by norm_num, ?_⟩
        rw [hEq, hγ₂_start]
      · rcases lt_or_eq_of_le hθ.2 with h_hi | h_hi
        · obtain ⟨hu_ioo, hv_icc⟩ := hγ₂_int θ ⟨h_lo, h_hi⟩
          exact ⟨(γ₂ θ).1, ⟨le_of_lt hu_ioo.1, le_of_lt hu_ioo.2⟩, (γ₂ θ).2, hv_icc, hEq⟩
        · rw [h_hi] at hEq ⊢
          refine ⟨1, by norm_num, -3 / 4, by norm_num, ?_⟩
          rw [hEq, hγ₂_end]
  · 
    intro K V ε_r m avoid θ₀ δ r_max p₀ u_tan n₁ n₂
      hSimpV hValidV hK_eq hClosed hDisjK hδ_pos hδ_lt hrmax_pos
      hK_aff hun₁ hun₂ hn₁n₂ hn₁_norm hn₂_norm hdet_un
    obtain ⟨W, K_W, e₁_al, e₂_al, r_tube,
        hSimpW, hValidW, hKW_eq, hRegW, hVertNoHit, hTransv,
        hr_pos, hr_le, ⟨hDisj_bb_rad, hLk_al_bb⟩, hTubeFam⟩ :=
      polygonal_regular_projection_and_thin_tube hGauss
        K V ε_r avoid θ₀ δ r_max p₀ u_tan n₁ n₂
        hSimpV hValidV hK_eq hClosed hDisjK hδ_pos hδ_lt hrmax_pos
        hK_aff hun₁ hun₂ hn₁n₂ hn₁_norm hn₂_norm hdet_un
    obtain ⟨w₀, ρ₀, hρ₀_pos, h_bb_int⟩ :=
      regular_rounded_poly_blackboard_framing_int
        hGauss gauss_linking_zero_of_disjoint_upper_disks
        W ε_r K_W hSimpW hValidW hKW_eq hRegW hVertNoHit hTransv
    
    let e₁_bb : ℝ → R3 := fun θ =>
      (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)‖) •
        crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)
    let dKW : ℝ → R3 := deriv K_W.curve
    have hdKW_smooth : ContDiff ℝ (⊤ : ℕ∞) dKW := by
      rw [contDiff_infty]
      intro n
      have h1 : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) K_W.curve :=
        K_W.smooth.of_le (by exact_mod_cast le_top)
      exact h1.deriv'
    have hdKW_per : ∀ t : ℝ, dKW (t + 2 * Real.pi) = dKW t := by
      intro t
      dsimp [dKW]
      rw [← deriv_comp_add_const K_W.curve (2 * Real.pi) t]
      have hfun : (fun x => K_W.curve (x + 2 * Real.pi)) = K_W.curve :=
        funext K_W.periodic
      rw [hfun]
    have hcKW_eq : ∀ θ : ℝ,
        crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ) =
          (-(dKW θ 1)) • BraidClosure.mkR3 1 0 0 + (dKW θ 0) • BraidClosure.mkR3 0 1 0 := by
      intro θ
      ext i
      fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
    have hd0_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ => dKW θ 0) :=
      (inscribedProjR3 0).contDiff.comp hdKW_smooth
    have hd1_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ => dKW θ 1) :=
      (inscribedProjR3 1).contDiff.comp hdKW_smooth
    have hcKW_smooth :
        ContDiff ℝ (⊤ : ℕ∞) (fun θ => crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)) := by
      have hfun : (fun θ => crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)) =
          fun θ => (-(dKW θ 1)) • BraidClosure.mkR3 1 0 0 + (dKW θ 0) • BraidClosure.mkR3 0 1 0 :=
        funext hcKW_eq
      rw [hfun]
      exact (hd1_smooth.neg.smul contDiff_const).add (hd0_smooth.smul contDiff_const)
    have hcKW_norm_sq : ∀ θ : ℝ,
        ‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)‖ ^ 2 = (dKW θ 1) ^ 2 + (dKW θ 0) ^ 2 := by
      intro θ
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [crossR3, BraidClosure.mkR3]
    have hcKW_norm : ∀ θ : ℝ,
        ‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)‖ =
          Real.sqrt ((dKW θ 1) ^ 2 + (dKW θ 0) ^ 2) := by
      intro θ
      rw [← hcKW_norm_sq θ, Real.sqrt_sq (norm_nonneg _)]
    let projXY_CLM : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
    have hSq_pos : ∀ θ : ℝ, 0 < (dKW θ 1) ^ 2 + (dKW θ 0) ^ 2 := by
      intro θ
      have hK_diff : DifferentiableAt ℝ K_W.curve θ :=
        (K_W.smooth.differentiable (by decide)).differentiableAt
      have hComp : HasDerivAt (projXY_CLM ∘ K_W.curve) (projXY_CLM (dKW θ)) θ :=
        projXY_CLM.hasFDerivAt.comp_hasDerivAt θ hK_diff.hasDerivAt
      have hEqProj : (projXY_CLM ∘ K_W.curve : ℝ → ℝ × ℝ) = projXY ∘ K_W.curve := rfl
      rw [hEqProj] at hComp
      have hDerivXY : deriv (projXY ∘ K_W.curve) θ = (dKW θ 0, dKW θ 1) := hComp.deriv
      have hRegKW : deriv (projXY ∘ K_W.curve) θ ≠ (0, 0) := by
        rw [hKW_eq]
        exact hRegW ε_r ⟨hValidW.2.1, le_rfl⟩ θ
      have hNe : (dKW θ 0, dKW θ 1) ≠ (0, 0) := by
        rw [← hDerivXY]
        exact hRegKW
      by_contra hle
      rw [not_lt] at hle
      have h0 : dKW θ 0 = 0 := by nlinarith [sq_nonneg (dKW θ 1), sq_nonneg (dKW θ 0)]
      have h1 : dKW θ 1 = 0 := by nlinarith [sq_nonneg (dKW θ 1), sq_nonneg (dKW θ 0)]
      exact hNe (Prod.ext h0 h1)
    have hSq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ => (dKW θ 1) ^ 2 + (dKW θ 0) ^ 2) :=
      (hd1_smooth.pow 2).add (hd0_smooth.pow 2)
    have hNorm_smooth :
        ContDiff ℝ (⊤ : ℕ∞) (fun θ => ‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)‖) := by
      have hfun : (fun θ => ‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)‖) =
          fun θ => Real.sqrt ((dKW θ 1) ^ 2 + (dKW θ 0) ^ 2) := funext hcKW_norm
      rw [hfun, contDiff_iff_contDiffAt]
      intro θ
      exact (hSq_smooth.contDiffAt).sqrt (ne_of_gt (hSq_pos θ))
    have hNorm_ne : ∀ θ : ℝ, ‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)‖ ≠ 0 := by
      intro θ
      rw [hcKW_norm θ]
      exact ne_of_gt (Real.sqrt_pos.mpr (hSq_pos θ))
    have he1_smooth : ContDiff ℝ (⊤ : ℕ∞) e₁_bb := by
      have hEq : e₁_bb = fun θ => (‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ)‖)⁻¹ •
          crossR3 (BraidClosure.mkR3 0 0 1) (dKW θ) := by
        funext θ
        simp [e₁_bb, dKW, one_div]
      rw [hEq]
      exact (hNorm_smooth.inv hNorm_ne).smul hcKW_smooth
    have he1_per : ∀ t : ℝ, e₁_bb (t + 2 * Real.pi) = e₁_bb t := by
      intro t
      dsimp [e₁_bb]
      change (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW (t + 2 * Real.pi))‖) •
          crossR3 (BraidClosure.mkR3 0 0 1) (dKW (t + 2 * Real.pi)) =
        (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (dKW t)‖) •
          crossR3 (BraidClosure.mkR3 0 0 1) (dKW t)
      rw [hdKW_per t]
    
    let ρ_mid : ℝ := min (r_tube / 2) ρ₀
    have hρ_mid_pos : 0 < ρ_mid := lt_min (half_pos hr_pos) hρ₀_pos
    have hρ_mid_le_tube : ρ_mid ≤ r_tube / 2 := min_le_left _ _
    have hρ_mid_le_ρ₀ : ρ_mid ≤ ρ₀ := min_le_right _ _
    let γ₁_rad : ℝ × ℝ → R3 := fun p => K_W.curve p.2
    let γ₂_rad : ℝ × ℝ → R3 := fun p =>
      K_W.curve p.2 + ((1 - p.1) * (r_tube / 2) + p.1 * ρ_mid) • e₁_bb p.2
    have hγ₁_rad_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₁_rad := K_W.smooth.comp contDiff_snd
    have hγ₁_rad_per : ∀ u s : ℝ, γ₁_rad (u, s + 2 * Real.pi) = γ₁_rad (u, s) :=
      fun _ s => K_W.periodic s
    have hγ₂_rad_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂_rad :=
      (K_W.smooth.comp contDiff_snd).add
        ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul contDiff_const)).smul (he1_smooth.comp contDiff_snd))
    have hγ₂_rad_per : ∀ u t : ℝ, γ₂_rad (u, t + 2 * Real.pi) = γ₂_rad (u, t) := by
      intro u t
      dsimp [γ₂_rad]
      rw [K_W.periodic t, he1_per t]
    have h_rad_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁_rad (u, s) ≠ γ₂_rad (u, t) := by
      intro u hu s t
      let ρ_u : ℝ := (1 - u) * (r_tube / 2) + u * ρ_mid
      have hρ_u_pos : 0 < ρ_u := by
        dsimp [ρ_u]
        nlinarith [hu.1, hu.2, hρ_mid_pos, hρ_mid_le_tube]
      have hρ_u_le : ρ_u ≤ r_tube / 2 := by
        dsimp [ρ_u]
        nlinarith [hu.1, hu.2, hρ_mid_le_tube]
      exact hDisj_bb_rad ρ_u ⟨hρ_u_pos, hρ_u_le⟩ s t
    have h_rad_hom :=
      hGauss γ₁_rad γ₂_rad hγ₁_rad_smooth hγ₁_rad_per hγ₂_rad_smooth hγ₂_rad_per h_rad_disj
    have hγ₂_rad_1 : (fun t => γ₂_rad (1, t)) = fun t => K_W.curve t + ρ_mid • e₁_bb t := by
      funext t
      have hsc1 : (1 - (1 : ℝ)) * (r_tube / 2) + (1 : ℝ) * ρ_mid = ρ_mid := by ring
      dsimp [γ₂_rad]
      rw [hsc1]
    have hγ₂_rad_0 : (fun t => γ₂_rad (0, t)) = fun t => K_W.curve t + (r_tube / 2) • e₁_bb t := by
      funext t
      have hsc0 : (1 - (0 : ℝ)) * (r_tube / 2) + (0 : ℝ) * ρ_mid = r_tube / 2 := by ring
      dsimp [γ₂_rad]
      rw [hsc0]
    have hLk_K_w₀ :
        gaussLinking K.curve (fun θ => K.curve θ + (r_tube / 2) • e₁_al θ) = (w₀ : ℝ) := by
      rw [hLk_al_bb]
      change gaussLinking (fun s => γ₁_rad (0, s)) (fun t => K_W.curve t + (r_tube / 2) • e₁_bb t) =
        (w₀ : ℝ)
      rw [← hγ₂_rad_0, ← h_rad_hom, hγ₂_rad_1]
      exact (h_bb_int ρ_mid ⟨hρ_mid_pos, hρ_mid_le_ρ₀⟩).2
    
    obtain ⟨hτ₀_smooth, hτ₀_per, hτ₀_core, hτ₀_inj, hτ₀_det, _, _, _⟩ :=
      hTubeFam 0 (fun _ => 0) contDiff_const (by intro _; simp) (by intro _ _; rfl)
    let τ₀ : ℝ × (ℝ × ℝ) → R3 := fun p =>
      K.curve p.1 + r_tube •
        ((p.2.1 * Real.cos 0 - p.2.2 * Real.sin 0) • e₁_al p.1 +
         (p.2.1 * Real.sin 0 + p.2.2 * Real.cos 0) • e₂_al p.1)
    have hτ₀_push_eq :
        (fun θ => τ₀ (θ, (1 / 2, 0))) = fun θ => K.curve θ + (r_tube / 2) • e₁_al θ := by
      funext θ
      dsimp [τ₀]
      rw [Real.cos_zero, Real.sin_zero]
      simp only [mul_one, mul_zero, sub_zero, zero_smul, add_zero, smul_smul]
      have hr : r_tube * (1 / 2 : ℝ) = r_tube / 2 := by ring
      rw [hr]
    have hT₀ : IsFramedTube K w₀ τ₀ :=
      ⟨hτ₀_smooth, hτ₀_per, hτ₀_core, hτ₀_inj, hτ₀_det, by rw [hτ₀_push_eq]; exact hLk_K_w₀⟩
    
    let k : ℤ := m - w₀
    let ω_tw : ℝ → ℝ := fun u => Real.smoothTransition (-2 * Real.cos (u - θ₀))
    have hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω_tw :=
      Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)))
    have hω_per : Function.Periodic ω_tw (2 * Real.pi) := by
      intro u
      dsimp [ω_tw]
      have hsub : u + 2 * Real.pi - θ₀ = (u - θ₀) + 2 * Real.pi := by ring
      rw [hsub, Real.cos_add_two_pi]
    let I_tw : ℝ := intervalIntegral ω_tw θ₀ (θ₀ + 2 * Real.pi) MeasureTheory.volume
    have hI_tw_pos : 0 < I_tw := by
      apply intervalIntegral.integral_pos
      · linarith [Real.pi_pos]
      · exact hω_smooth.continuous.continuousOn
      · intro u _
        exact Real.smoothTransition.nonneg _
      · refine ⟨θ₀ + Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
        show 0 < Real.smoothTransition (-2 * Real.cos (θ₀ + Real.pi - θ₀))
        have hsub : θ₀ + Real.pi - θ₀ = Real.pi := by ring
        rw [hsub, Real.cos_pi, Real.smoothTransition.one_of_one_le (by norm_num)]
        norm_num
    have hI_tw_ne : I_tw ≠ 0 := ne_of_gt hI_tw_pos
    let F_tw : ℝ → ℝ := fun θ => intervalIntegral ω_tw θ₀ θ MeasureTheory.volume
    have hF_hasDeriv : ∀ θ : ℝ, HasDerivAt F_tw (ω_tw θ) θ := by
      intro θ
      exact intervalIntegral.integral_hasDerivAt_right
        (hω_smooth.continuous.intervalIntegrable θ₀ θ)
        (hω_smooth.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
        hω_smooth.continuous.continuousAt
    have hF_diff : Differentiable ℝ F_tw := fun θ => (hF_hasDeriv θ).differentiableAt
    have hF_deriv : deriv F_tw = ω_tw := funext fun θ => (hF_hasDeriv θ).deriv
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_tw := by
      rw [contDiff_infty]
      intro n
      induction n with
      | zero => exact contDiff_zero.mpr hF_diff.continuous
      | succ n _ =>
          change ContDiff ℝ ((n : WithTop ℕ∞) + 1) F_tw
          rw [contDiff_succ_iff_deriv]
          refine ⟨hF_diff, by simp, ?_⟩
          rw [hF_deriv]
          exact hω_smooth.of_le (by exact_mod_cast le_top)
    let α : ℝ → ℝ := fun θ => (((k : ℝ) * (2 * Real.pi)) / I_tw) * F_tw θ
    have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α := contDiff_const.mul hF_smooth
    have hα_per : ∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + (k : ℝ) * (2 * Real.pi) := by
      intro θ
      have hF_add : F_tw (θ + 2 * Real.pi) = F_tw θ + I_tw := by
        dsimp [F_tw, I_tw]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hω_smooth.continuous.intervalIntegrable θ₀ θ)
          (hω_smooth.continuous.intervalIntegrable θ (θ + 2 * Real.pi))]
        rw [hω_per.intervalIntegral_add_eq θ θ₀]
      dsimp [α]
      rw [hF_add, mul_add, div_mul_cancel₀ _ hI_tw_ne]
    have hα_col : ∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ), α (θ₀ + φ) = 0 := by
      intro φ hφ
      have hF_zero : F_tw (θ₀ + φ) = 0 := by
        dsimp [F_tw]
        have hEq0 : Set.EqOn ω_tw (fun _ => (0 : ℝ)) (Set.uIcc θ₀ (θ₀ + φ)) := by
          intro u hu
          have hu_bounds : -(Real.pi / 2) < u - θ₀ ∧ u - θ₀ < Real.pi / 2 := by
            rcases le_total 0 φ with hφ0 | hφ0
            · rw [Set.uIcc_of_le (by linarith)] at hu
              exact ⟨by linarith [hu.1, hδ_lt], by linarith [hu.2, hφ.2, hδ_lt]⟩
            · rw [Set.uIcc_of_ge (by linarith)] at hu
              exact ⟨by linarith [hu.1, hφ.1, hδ_lt], by linarith [hu.2, hδ_lt]⟩
          have hcos_pos : 0 < Real.cos (u - θ₀) := Real.cos_pos_of_mem_Ioo hu_bounds
          dsimp [ω_tw]
          exact Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [intervalIntegral.integral_congr hEq0, intervalIntegral.integral_zero]
      dsimp [α]
      rw [hF_zero, mul_zero]
    obtain ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_norm, hτ_disj, hτ_aff⟩ :=
      hTubeFam k α hα_smooth hα_per hα_col
    let τ : ℝ × (ℝ × ℝ) → R3 := fun p =>
      K.curve p.1 + r_tube •
        ((p.2.1 * Real.cos (α p.1) - p.2.2 * Real.sin (α p.1)) • e₁_al p.1 +
         (p.2.1 * Real.sin (α p.1) + p.2.2 * Real.cos (α p.1)) • e₂_al p.1)
    
    let α_hom : ℝ × ℝ → ℝ := fun p => (1 - p.1) * α p.2 + p.1 * ((k : ℝ) * p.2)
    have hα_hom_smooth : ContDiff ℝ (⊤ : ℕ∞) α_hom :=
      ((contDiff_const.sub contDiff_fst).mul (hα_smooth.comp contDiff_snd)).add
        (contDiff_fst.mul (contDiff_const.mul contDiff_snd))
    let γ₁_tw : ℝ × ℝ → R3 := fun p => K.curve p.2
    let γ₂_tw : ℝ × ℝ → R3 := fun p =>
      τ₀ (p.2, ((1 / 2) * Real.cos (α_hom p), (1 / 2) * Real.sin (α_hom p)))
    have hγ₁_tw_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₁_tw := K.smooth.comp contDiff_snd
    have hγ₁_tw_per : ∀ u s : ℝ, γ₁_tw (u, s + 2 * Real.pi) = γ₁_tw (u, s) :=
      fun _ s => K.periodic s
    have hγ₂_tw_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂_tw :=
      hτ₀_smooth.comp
        (contDiff_snd.prodMk
          ((contDiff_const.mul (Real.contDiff_cos.comp hα_hom_smooth)).prodMk
           (contDiff_const.mul (Real.contDiff_sin.comp hα_hom_smooth))))
    have hγ₂_tw_per : ∀ u t : ℝ, γ₂_tw (u, t + 2 * Real.pi) = γ₂_tw (u, t) := by
      intro u t
      have hα_shift : α_hom (u, t + 2 * Real.pi) = α_hom (u, t) + (k : ℝ) * (2 * Real.pi) := by
        dsimp [α_hom]
        rw [hα_per t]
        ring
      dsimp [γ₂_tw]
      rw [hα_shift, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact hτ₀_per t _
    have h_tw_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁_tw (u, s) ≠ γ₂_tw (u, t) := by
      intro u _ s t hEq
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      let ks : ℤ := Int.floor (s / (2 * Real.pi))
      let s₀ : ℝ := s - (ks : ℝ) * (2 * Real.pi)
      let kt : ℤ := Int.floor (t / (2 * Real.pi))
      let t₀ : ℝ := t - (kt : ℝ) * (2 * Real.pi)
      have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        refine ⟨?_, ?_⟩
        · have hle : (ks : ℝ) ≤ s / (2 * Real.pi) := Int.floor_le _
          have hmul : (ks : ℝ) * (2 * Real.pi) ≤ s := (le_div_iff₀ hp).mp hle
          linarith
        · have hlt : s / (2 * Real.pi) < (ks : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : s < ((ks : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
          linarith
      have ht₀_mem : t₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        refine ⟨?_, ?_⟩
        · have hle : (kt : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
          have hmul : (kt : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ hp).mp hle
          linarith
        · have hlt : t / (2 * Real.pi) < (kt : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : t < ((kt : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
          linarith
      let w_tw : ℝ × ℝ := ((1 / 2) * Real.cos (α_hom (u, t)), (1 / 2) * Real.sin (α_hom (u, t)))
      have hw_sq : w_tw.1 ^ 2 + w_tw.2 ^ 2 = 1 / 4 := by
        dsimp [w_tw]
        have hcs := Real.cos_sq_add_sin_sq (α_hom (u, t))
        linear_combination (1 / 4 : ℝ) * hcs
      have hw_mem : w_tw ∈ openDisk2 1 := by
        show w_tw.1 ^ 2 + w_tw.2 ^ 2 < 1 ^ 2
        rw [hw_sq]
        norm_num
      have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
        show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2
        norm_num
      have hPer_0 : Function.Periodic (fun x => τ₀ (x, (0, 0))) (2 * Real.pi) :=
        fun x => hτ₀_per x (0, 0)
      have hPer_w : Function.Periodic (fun x => τ₀ (x, w_tw)) (2 * Real.pi) :=
        fun x => hτ₀_per x w_tw
      have hτ₀_eq : τ₀ (s₀, (0, 0)) = τ₀ (t₀, w_tw) := by
        calc τ₀ (s₀, (0, 0)) = τ₀ (s, (0, 0)) := hPer_0.sub_int_mul_eq ks
          _ = K.curve s := hτ₀_core s
          _ = γ₂_tw (u, t) := hEq
          _ = τ₀ (t, w_tw) := rfl
          _ = τ₀ (t₀, w_tw) := (hPer_w.sub_int_mul_eq kt).symm
      have hPair_eq := hτ₀_inj ⟨hs₀_mem, h0_mem⟩ ⟨ht₀_mem, hw_mem⟩ hτ₀_eq
      have hw_zero : ((0 : ℝ), (0 : ℝ)) = w_tw := congrArg Prod.snd hPair_eq
      rw [← hw_zero] at hw_sq
      norm_num at hw_sq
    have hγ₂_tw_0 : (fun θ => γ₂_tw (0, θ)) = fun θ => τ (θ, (1 / 2, 0)) := by
      funext θ
      have hα0 : α_hom (0, θ) = α θ := by
        dsimp [α_hom]
        ring
      dsimp [γ₂_tw, τ₀, τ]
      rw [hα0, Real.cos_zero, Real.sin_zero]
      simp only [mul_one, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    have hγ₂_tw_1 : (fun θ => γ₂_tw (1, θ)) =
        fun θ => τ₀ (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ))) := by
      funext θ
      have hα1 : α_hom (1, θ) = (k : ℝ) * θ := by
        dsimp [α_hom]
        ring
      dsimp [γ₂_tw]
      rw [hα1]
    have h_tw_hom :=
      hGauss γ₁_tw γ₂_tw hγ₁_tw_smooth hγ₁_tw_per hγ₂_tw_smooth hγ₂_tw_per h_tw_disj
    have hLk_τ : gaussLinking K.curve (fun θ => τ (θ, (1 / 2, 0))) = (m : ℝ) := by
      have h01 : gaussLinking K.curve (fun θ => τ (θ, (1 / 2, 0))) =
          gaussLinking K.curve
            (fun θ => τ₀ (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ)))) := by
        change gaussLinking (fun s => γ₁_tw (0, s)) (fun θ => τ (θ, (1 / 2, 0))) =
          gaussLinking (fun s => γ₁_tw (1, s))
            (fun θ => τ₀ (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ))))
        rw [← hγ₂_tw_0, ← hγ₂_tw_1]
        exact h_tw_hom.symm
      rw [h01, rbg_tube_twisted_pushoff_linking hGauss K w₀ k τ₀ hT₀]
      dsimp [k]
      push_cast
      ring
    exact ⟨r_tube, τ, hr_pos, hr_le, hτ_norm,
      ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hLk_τ⟩,
      hτ_disj, hτ_aff⟩


theorem frame8_to_b8prep_avoid_chain : IsSimplePoly b8PrepVerts ∧
    ValidRoundingRadius b8PrepVerts (1 / 1024 : ℝ) ∧
    ∀ (hAvoidIso : AvoidPLChainIsoProp) (B₈ G₈ B₈_prep : Knot),
      IsFrame8Checkpoint B₈ G₈ →
      B₈_prep.curve = smoothCornerRound b8PrepVerts (1 / 1024 : ℝ) →
      RBGAnnulusStep B₈ (-2) G₈ 0 B₈_prep (-2) G₈ 0 :=
by
  
  
  
  let z3Add (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  let z3Scale (c : ℤ) (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (c * a.1, c * a.2.1, c * a.2.2)
  let z3Neg (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-a.1, -a.2.1, -a.2.2)
  let scaleToR3 (s : ℝ) (p : ℤ × ℤ × ℤ) : R3 :=
    BraidClosure.mkR3 ((p.1 : ℝ) / s) ((p.2.1 : ℝ) / s) ((p.2.2 : ℝ) / s)
  let q65536ToR3 : (ℤ × ℤ × ℤ) → R3 := scaleToR3 65536
  let listHull (s : ℝ) (S : List (ℤ × ℤ × ℤ)) : Set R3 :=
    convexHull ℝ (scaleToR3 s '' {p | p ∈ S})
  let linForm (w : ℤ × ℤ × ℤ) (x : R3) : ℝ :=
    (w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hQ64_eq_scale : ∀ q : ℤ × ℤ × ℤ, q64ToR3 q = scaleToR3 64 q := fun _ => rfl
  have hQ64_to_65536 : ∀ q : ℤ × ℤ × ℤ, q64ToR3 q = q65536ToR3 (z3Scale 1024 q) := by
    intro q
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · dsimp [q64ToR3, q65536ToR3, scaleToR3, z3Scale, BraidClosure.mkR3]
        push_cast
        ring
  have hLinForm_linear : ∀ w : ℤ × ℤ × ℤ, IsLinearMap ℝ (linForm w) := by
    intro w
    refine ⟨?_, ?_⟩
    · intro x y
      dsimp [linForm]
      change (w.1 : ℝ) * (x 0 + y 0) + (w.2.1 : ℝ) * (x 1 + y 1) + (w.2.2 : ℝ) * (x 2 + y 2) = _
      ring
    · intro c x
      dsimp [linForm]
      change (w.1 : ℝ) * (c * x 0) + (w.2.1 : ℝ) * (c * x 1) + (w.2.2 : ℝ) * (c * x 2) = _
      ring
  have hLinForm_scale : ∀ (w p : ℤ × ℤ × ℤ) (s : ℝ),
      linForm w (scaleToR3 s p) = (z3Dot w p : ℝ) / s := by
    intro w p s
    dsimp [linForm, scaleToR3, z3Dot]
    rw [hMkR3_0, hMkR3_1, hMkR3_2]
    push_cast
    ring
  have hFoldrMax_init : ∀ (L : List ℤ) (init : ℤ), init ≤ L.foldr max init := by
    intro L
    induction L with
    | nil => intro init; exact le_rfl
    | cons a as ih => intro init; exact le_max_of_le_right (ih init)
  have hFoldrMax_mem : ∀ (L : List ℤ) (init x : ℤ), x ∈ L → x ≤ L.foldr max init := by
    intro L
    induction L with
    | nil => intro _ _ hx; nomatch hx
    | cons a as ih =>
      intro init x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih init x hmem)
  let sepOneDir (w : ℤ × ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ × ℤ)) : Bool :=
    match S₁ with
    | [] => true
    | p₀ :: ps =>
        let m : ℤ := (ps.map (z3Dot w)).foldr max (z3Dot w p₀)
        S₂.all (fun q => decide (m < z3Dot w q))
  let sepByBank (bank : List (ℤ × ℤ × ℤ)) (S₁ S₂ : List (ℤ × ℤ × ℤ)) : Bool :=
    bank.any (fun w => sepOneDir w S₁ S₂ || sepOneDir w S₂ S₁)
  have hSepOneDir_sound : ∀ (s : ℝ), 0 < s →
      ∀ (w : ℤ × ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ × ℤ)),
      sepOneDir w S₁ S₂ = true → Disjoint (listHull s S₁) (listHull s S₂) := by
    intro s hs w S₁ S₂ hsep
    rcases S₁ with _ | ⟨p₀, ps⟩
    · dsimp [listHull]
      have hemp : (scaleToR3 s '' {p : ℤ × ℤ × ℤ | p ∈ ([] : List (ℤ × ℤ × ℤ))}) = ∅ := by
        ext x; simp
      rw [hemp, convexHull_empty]
      exact disjoint_bot_left
    · dsimp [sepOneDir] at hsep
      let m : ℤ := (ps.map (z3Dot w)).foldr max (z3Dot w p₀)
      have hS₂ : ∀ q ∈ S₂, m < z3Dot w q := by
        intro q hq
        exact of_decide_eq_true (List.all_eq_true.mp hsep q hq)
      have hSub₁ : listHull s (p₀ :: ps) ⊆ {x : R3 | linForm w x ≤ (m : ℝ) / s} := by
        apply convexHull_min
        · rintro x ⟨p, hp, rfl⟩
          change linForm w (scaleToR3 s p) ≤ (m : ℝ) / s
          rw [hLinForm_scale]
          have hpm : z3Dot w p ≤ m := by
            rcases List.mem_cons.mp hp with rfl | hps
            · exact hFoldrMax_init _ _
            · exact hFoldrMax_mem _ _ _ (List.mem_map_of_mem hps)
          exact div_le_div_of_nonneg_right (by exact_mod_cast hpm) (le_of_lt hs)
        · exact convex_halfSpace_le (hLinForm_linear w) ((m : ℝ) / s)
      have hSub₂ : listHull s S₂ ⊆ {x : R3 | (m : ℝ) / s < linForm w x} := by
        apply convexHull_min
        · rintro x ⟨q, hq, rfl⟩
          change (m : ℝ) / s < linForm w (scaleToR3 s q)
          rw [hLinForm_scale]
          exact div_lt_div_of_pos_right (by exact_mod_cast hS₂ q hq) hs
        · exact convex_halfSpace_gt (hLinForm_linear w) ((m : ℝ) / s)
      refine Set.disjoint_left.mpr (fun x hx₁ hx₂ => ?_)
      have hle : linForm w x ≤ (m : ℝ) / s := hSub₁ hx₁
      have hgt : (m : ℝ) / s < linForm w x := hSub₂ hx₂
      linarith
  have hSepSound : ∀ (s : ℝ), 0 < s →
      ∀ (bank : List (ℤ × ℤ × ℤ)) (S₁ S₂ : List (ℤ × ℤ × ℤ)),
      sepByBank bank S₁ S₂ = true → Disjoint (listHull s S₁) (listHull s S₂) := by
    intro s hs bank S₁ S₂ hsep
    rcases List.any_eq_true.mp hsep with ⟨w, _, hw⟩
    rcases Bool.or_eq_true_iff.mp hw with h1 | h2
    · exact hSepOneDir_sound s hs w S₁ S₂ h1
    · exact (hSepOneDir_sound s hs w S₂ S₁ h2).symm
  let cov3 : List (ℤ × ℤ × ℤ) := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  let cov7 : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 2), (3, -1, -2), (1, 0, -3), (1, 2, -1)]
  let cov14 : List (ℤ × ℤ × ℤ) := cov7 ++ cov7.map z3Neg

  
  have hQ64_blend : ∀ (q₁ q₂ : ℤ × ℤ × ℤ) (r : ℤ),
      (1 - (r : ℝ) / 1024) • q64ToR3 q₁ + ((r : ℝ) / 1024) • q64ToR3 q₂ =
        q65536ToR3 (z3Add (z3Scale (1024 - r) q₁) (z3Scale r q₂)) := by
    intro q₁ q₂ r
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [q64ToR3, q65536ToR3, scaleToR3, z3Add, z3Scale, BraidClosure.mkR3]
        push_cast
        ring
  have hMapVert_getD : ∀ (Q : List (ℤ × ℤ × ℤ)) (j : ℕ) (hj : j < (Q.map q64ToR3).length),
      (Q.map q64ToR3)[j]'hj = q64ToR3 (Q.getD j (0, 0, 0)) := by
    intro Q j hj
    have hjQ : j < Q.length := by simpa using hj
    rw [List.getElem_map, List.getD_eq_getElem Q (0, 0, 0) hjQ]
  have hPlCurve_frac : ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ (m : ℕ), m < Q.length → ∀ (r : ℤ), 0 ≤ r → r < 1024 →
      plCurve (Q.map q64ToR3) ((m : ℝ) + (r : ℝ) / 1024) =
        q65536ToR3 (z3Add (z3Scale (1024 - r) (Q.getD m (0, 0, 0)))
          (z3Scale r (Q.getD ((m + 1) % Q.length) (0, 0, 0)))) := by
    intro Q hLen m hm r hr0 hr1
    let n : ℕ := Q.length
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hVLen : (Q.map q64ToR3).length = n := List.length_map _
    have hVNe : (Q.map q64ToR3).length ≠ 0 := by omega
    have hr_lo : (0 : ℝ) ≤ (r : ℝ) / 1024 := by
      have : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      linarith
    have hr_hi : (r : ℝ) / 1024 < 1 := by
      have : (r : ℝ) < 1024 := by exact_mod_cast hr1
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
    have hfl_div : Int.floor (((m : ℝ) + (r : ℝ) / 1024) / ((Q.map q64ToR3).length : ℝ)) = 0 := by
      rw [hVLen, Int.floor_eq_iff]
      push_cast
      constructor
      · exact div_nonneg (by linarith) (le_of_lt hn_pos)
      · rw [zero_add, div_lt_one hn_pos]; linarith
    have hfl_s : Int.floor ((m : ℝ) + (r : ℝ) / 1024) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold plCurve
    simp only [hVNe, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left]
    rw [hMapVert_getD, hMapVert_getD, hVLen, Nat.mod_eq_of_lt hm]
    exact hQ64_blend _ _ r
  have hPlCurve_sub : ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ (m : ℕ), m < Q.length →
      plCurve (Q.map q64ToR3) ((m : ℝ) - 1 / 1024) =
        q65536ToR3 (z3Add (z3Scale 1023 (Q.getD m (0, 0, 0)))
          (Q.getD ((m + Q.length - 1) % Q.length) (0, 0, 0))) := by
    intro Q hLen m hm
    let n : ℕ := Q.length
    by_cases hm0 : m = 0
    · subst hm0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLen
      have hVLen : (Q.map q64ToR3).length = n := List.length_map _
      have hVNe : (Q.map q64ToR3).length ≠ 0 := by omega
      have hfl_div : Int.floor (((0 : ℝ) - 1 / 1024) / ((Q.map q64ToR3).length : ℝ)) = -1 := by
        rw [hVLen, Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ hn_pos]; linarith
        · rw [div_lt_iff₀ hn_pos]; linarith
      let s0 : ℝ := ((0 : ℝ) - 1 / 1024) - ((Q.map q64ToR3).length : ℝ) * ((-1 : ℤ) : ℝ)
      have hs0_eq : s0 = ((n - 1 : ℕ) : ℝ) + 1023 / 1024 := by
        dsimp [s0]
        rw [hVLen, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        ring
      have hfl_s : Int.floor s0 = ((n - 1 : ℕ) : ℤ) := by
        rw [hs0_eq, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have htoNat : (Int.floor s0).toNat = n - 1 := by
        rw [hfl_s, Int.toNat_natCast]
      have halpha : s0 - (((n - 1 : ℕ) : ℝ)) = ((1023 : ℤ) : ℝ) / 1024 := by
        rw [hs0_eq]; push_cast; ring
      simp only [Nat.cast_zero]
      unfold plCurve
      simp only [hVNe, ↓reduceDIte, hfl_div]
      change (1 - (s0 - (((Int.floor s0).toNat : ℕ) : ℝ))) •
          (Q.map q64ToR3)[(Int.floor s0).toNat % (Q.map q64ToR3).length]'_ +
        (s0 - (((Int.floor s0).toNat : ℕ) : ℝ)) •
          (Q.map q64ToR3)[((Int.floor s0).toNat + 1) % (Q.map q64ToR3).length]'_ = _
      rw [hMapVert_getD, hMapVert_getD]
      simp only [htoNat, halpha, hVLen]
      have hmod_prev : (n - 1) % n = (0 + n - 1) % n := by simp
      have hmod_curr : (n - 1 + 1) % n = 0 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      rw [hmod_prev, hmod_curr, hQ64_blend _ _ 1023]
      congr 1
      dsimp [z3Add, z3Scale, n]
      simp only [Prod.mk.injEq]
      omega
    · have hm1 : 1 ≤ m := by omega
      have harg : (m : ℝ) - 1 / 1024 = ((m - 1 : ℕ) : ℝ) + (1023 : ℤ) / 1024 := by
        rw [Nat.cast_sub hm1]; push_cast; ring
      rw [harg, hPlCurve_frac Q hLen (m - 1) (by omega) 1023 (by omega) (by omega)]
      have hmod_curr : (m - 1 + 1) % n = m := by
        rw [Nat.sub_add_cancel hm1]
        exact Nat.mod_eq_of_lt hm
      have hmod_prev : m - 1 = (m + n - 1) % n := by
        have heq : m + n - 1 = n + (m - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : m - 1 < n)]
      change q65536ToR3 (z3Add (z3Scale (1024 - 1023) (Q.getD (m - 1) (0, 0, 0)))
        (z3Scale 1023 (Q.getD ((m - 1 + 1) % n) (0, 0, 0)))) = _
      rw [hmod_curr, ← hmod_prev]
      congr 1
      dsimp [z3Add, z3Scale, n]
      simp only [Prod.mk.injEq]
      omega

  let edgePts65536 (Q : List (ℤ × ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ × ℤ) :=
    [z3Scale 1024 (Q.getD k (0, 0, 0)), z3Scale 1024 (Q.getD ((k + 1) % Q.length) (0, 0, 0))]
  let cornerPts65536 (Q : List (ℤ × ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ × ℤ) :=
    let qCurr := Q.getD k (0, 0, 0)
    [z3Add (z3Scale 1023 qCurr) (Q.getD ((k + Q.length - 1) % Q.length) (0, 0, 0)),
     z3Scale 1024 qCurr,
     z3Add (z3Scale 1023 qCurr) (Q.getD ((k + 1) % Q.length) (0, 0, 0))]
  let truncPts65536 (Q : List (ℤ × ℤ × ℤ)) (k : ℕ) : List (ℤ × ℤ × ℤ) :=
    let qCurr := Q.getD k (0, 0, 0)
    let qNext := Q.getD ((k + 1) % Q.length) (0, 0, 0)
    [z3Add (z3Scale 1023 qCurr) qNext, z3Add qCurr (z3Scale 1023 qNext)]

  have hEdge_sub_hull64 : ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ i : Fin (Q.map q64ToR3).length,
      segment ℝ ((Q.map q64ToR3)[i.val]'i.isLt)
        ((Q.map q64ToR3)[(i.val + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
      listHull 64 [Q.getD i.val (0, 0, 0), Q.getD ((i.val + 1) % Q.length) (0, 0, 0)] := by
    intro Q _ i
    have hmod_eq : (i.val + 1) % (Q.map q64ToR3).length = (i.val + 1) % Q.length :=
      congrArg ((i.val + 1) % ·) (List.length_map _)
    apply segment_subset_convexHull
    · rw [hMapVert_getD]; exact ⟨_, by simp, rfl⟩
    · rw [hMapVert_getD, hmod_eq]; exact ⟨_, by simp, rfl⟩

  have hEdge_sub_hull65536 : ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ i : Fin (Q.map q64ToR3).length,
      segment ℝ ((Q.map q64ToR3)[i.val]'i.isLt)
        ((Q.map q64ToR3)[(i.val + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
      listHull 65536 (edgePts65536 Q i.val) := by
    intro Q _ i
    have hmod_eq : (i.val + 1) % (Q.map q64ToR3).length = (i.val + 1) % Q.length :=
      congrArg ((i.val + 1) % ·) (List.length_map _)
    apply segment_subset_convexHull
    · rw [hMapVert_getD, hQ64_to_65536]; exact ⟨_, by simp [edgePts65536], rfl⟩
    · rw [hMapVert_getD, hQ64_to_65536, hmod_eq]; exact ⟨_, by simp [edgePts65536], rfl⟩

  have hCorner_sub_hull65536 : ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ k : Fin (Q.map q64ToR3).length,
      cornerTri (Q.map q64ToR3) (1 / 1024 : ℝ) k ⊆ listHull 65536 (cornerPts65536 Q k.val) := by
    intro Q hLen k
    have hkQ : k.val < Q.length := by simpa using k.isLt
    apply convexHull_mono
    rintro x (rfl | rfl | rfl)
    · rw [hPlCurve_sub Q hLen k.val hkQ]
      exact ⟨_, by simp [cornerPts65536], rfl⟩
    · rw [hMapVert_getD Q k.val k.isLt, hQ64_to_65536]
      exact ⟨_, by simp [cornerPts65536], rfl⟩
    · have h1 : (k.val : ℝ) + (1 / 1024 : ℝ) = (k.val : ℝ) + ((1 : ℤ) : ℝ) / 1024 := by norm_num
      rw [h1, hPlCurve_frac Q hLen k.val hkQ 1 (by omega) (by omega)]
      refine ⟨_, ?_, rfl⟩
      simp [cornerPts65536, z3Scale]

  have hTrunc_sub_hull65536 : ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ k : Fin (Q.map q64ToR3).length,
      truncSeg (Q.map q64ToR3) (1 / 1024 : ℝ) k ⊆ listHull 65536 (truncPts65536 Q k.val) := by
    intro Q hLen k
    have hkQ : k.val < Q.length := by simpa using k.isLt
    unfold truncSeg
    apply segment_subset_convexHull
    · have h1 : (k.val : ℝ) + (1 / 1024 : ℝ) = (k.val : ℝ) + ((1 : ℤ) : ℝ) / 1024 := by norm_num
      rw [h1, hPlCurve_frac Q hLen k.val hkQ 1 (by omega) (by omega)]
      refine ⟨_, ?_, rfl⟩
      simp [truncPts65536, z3Scale]
    · have h2 : (k.val : ℝ) + 1 - (1 / 1024 : ℝ) = (k.val : ℝ) + ((1023 : ℤ) : ℝ) / 1024 := by ring
      rw [h2, hPlCurve_frac Q hLen k.val hkQ 1023 (by omega) (by omega)]
      refine ⟨_, ?_, rfl⟩
      simp [truncPts65536, z3Scale]

  
  let avoidTorus65536 (S : List (ℤ × ℤ × ℤ)) : Bool :=
    S.all (fun p => decide (4096 < p.2.2)) ||
    S.all (fun p => decide (p.2.2 < -4096)) ||
    S.all (fun p => decide (p.1 < -73728)) ||
    S.all (fun p => decide (-43008 ≤ p.1 ∧ p.1 ≤ 43008 ∧ -10240 ≤ p.2.1 ∧ p.2.1 ≤ 10240))
  have hAvoidTorus_sound : ∀ S : List (ℤ × ℤ × ℤ),
      avoidTorus65536 S = true → Disjoint (listHull 65536 S) rbgTorus3 := by
    intro S hAv
    dsimp [avoidTorus65536] at hAv
    rcases Bool.or_eq_true_iff.mp hAv with h123 | h4
    · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · have hSub : listHull 65536 S ⊆ {x : R3 | (1 / 16 : ℝ) < linForm (0, 0, 1) x} := by
            apply convexHull_min
            · rintro x ⟨p, hp, rfl⟩
              have hpz : (4096 : ℝ) < (p.2.2 : ℝ) := by
                exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h1 p hp)
              change (1 / 16 : ℝ) < linForm (0, 0, 1) (scaleToR3 65536 p)
              rw [hLinForm_scale]; dsimp [z3Dot]; push_cast; linarith
            · exact convex_halfSpace_gt (hLinForm_linear (0, 0, 1)) (1 / 16)
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hz_gt : (1 / 16 : ℝ) < x 2 := by
            have := hSub hxS; dsimp [linForm] at this; linarith
          have hz_le : x 2 ≤ 1 / 16 := (abs_le.mp hxT.2.2).2
          linarith
        · have hSub : listHull 65536 S ⊆ {x : R3 | linForm (0, 0, 1) x < -(1 / 16 : ℝ)} := by
            apply convexHull_min
            · rintro x ⟨p, hp, rfl⟩
              have hpz : (p.2.2 : ℝ) < -4096 := by
                exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h2 p hp)
              change linForm (0, 0, 1) (scaleToR3 65536 p) < -(1 / 16 : ℝ)
              rw [hLinForm_scale]; dsimp [z3Dot]; push_cast; linarith
            · exact convex_halfSpace_lt (hLinForm_linear (0, 0, 1)) (-(1 / 16))
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hz_lt : x 2 < -(1 / 16 : ℝ) := by
            have := hSub hxS; dsimp [linForm] at this; linarith
          have hz_ge : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxT.2.2).1
          linarith
      · have hSub : listHull 65536 S ⊆ {x : R3 | linForm (1, 0, 0) x < -(9 / 8 : ℝ)} := by
          apply convexHull_min
          · rintro x ⟨p, hp, rfl⟩
            have hpx : (p.1 : ℝ) < -73728 := by
              exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h3 p hp)
            change linForm (1, 0, 0) (scaleToR3 65536 p) < -(9 / 8 : ℝ)
            rw [hLinForm_scale]; dsimp [z3Dot]; push_cast; linarith
          · exact convex_halfSpace_lt (hLinForm_linear (1, 0, 0)) (-(9 / 8))
        refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
        have hx0_lt : x 0 < -(9 / 8 : ℝ) := by
          have := hSub hxS; dsimp [linForm] at this; linarith
        have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
        nlinarith [sq_nonneg (x 1)]
    · have hSub : listHull 65536 S ⊆
          ({x : R3 | -(42 / 64 : ℝ) ≤ linForm (1, 0, 0) x} ∩
           {x : R3 | linForm (1, 0, 0) x ≤ (42 / 64 : ℝ)}) ∩
          ({x : R3 | -(10 / 64 : ℝ) ≤ linForm (0, 1, 0) x} ∩
           {x : R3 | linForm (0, 1, 0) x ≤ (10 / 64 : ℝ)}) := by
        apply convexHull_min
        · rintro x ⟨p, hp, rfl⟩
          obtain ⟨hx1, hx2, hy1, hy2⟩ := of_decide_eq_true (List.all_eq_true.mp h4 p hp)
          have hpx1 : (-43008 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx1
          have hpx2 : (p.1 : ℝ) ≤ 43008 := by exact_mod_cast hx2
          have hpy1 : (-10240 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast hy1
          have hpy2 : (p.2.1 : ℝ) ≤ 10240 := by exact_mod_cast hy2
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · change -(42 / 64 : ℝ) ≤ linForm (1, 0, 0) (scaleToR3 65536 p)
            rw [hLinForm_scale]; dsimp [z3Dot]; push_cast; linarith
          · change linForm (1, 0, 0) (scaleToR3 65536 p) ≤ (42 / 64 : ℝ)
            rw [hLinForm_scale]; dsimp [z3Dot]; push_cast; linarith
          · change -(10 / 64 : ℝ) ≤ linForm (0, 1, 0) (scaleToR3 65536 p)
            rw [hLinForm_scale]; dsimp [z3Dot]; push_cast; linarith
          · change linForm (0, 1, 0) (scaleToR3 65536 p) ≤ (10 / 64 : ℝ)
            rw [hLinForm_scale]; dsimp [z3Dot]; push_cast; linarith
        · exact ((convex_halfSpace_ge (hLinForm_linear (1, 0, 0)) _).inter
            (convex_halfSpace_le (hLinForm_linear (1, 0, 0)) _)).inter
            ((convex_halfSpace_ge (hLinForm_linear (0, 1, 0)) _).inter
            (convex_halfSpace_le (hLinForm_linear (0, 1, 0)) _))
      refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
      rcases hSub hxS with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      dsimp [linForm] at hx0a hx0b hx1a hx1b
      have hr_ge : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
      nlinarith

  
  
  
  have hStepB : IsSimplePoly frame8BlueVerts ∧ IsSimplePoly b8PrepVerts := by
    have hQ64_inj : ∀ q₁ q₂ : ℤ × ℤ × ℤ, q64ToR3 q₁ = q64ToR3 q₂ → q₁ = q₂ := by
      intro q₁ q₂ hEq
      have h0 : (q64ToR3 q₁) 0 = (q64ToR3 q₂) 0 := congrArg (fun v : R3 => v 0) hEq
      have h1 : (q64ToR3 q₁) 1 = (q64ToR3 q₂) 1 := congrArg (fun v : R3 => v 1) hEq
      have h2 : (q64ToR3 q₁) 2 = (q64ToR3 q₂) 2 := congrArg (fun v : R3 => v 2) hEq
      dsimp [q64ToR3, BraidClosure.mkR3] at h0 h1 h2
      have i0 : q₁.1 = q₂.1 := by exact_mod_cast (by linarith : (q₁.1 : ℝ) = (q₂.1 : ℝ))
      have i1 : q₁.2.1 = q₂.2.1 := by exact_mod_cast (by linarith : (q₁.2.1 : ℝ) = (q₂.2.1 : ℝ))
      have i2 : q₁.2.2 = q₂.2.2 := by exact_mod_cast (by linarith : (q₁.2.2 : ℝ) = (q₂.2.2 : ℝ))
      exact Prod.ext i0 (Prod.ext i1 i2)
    have hAdjTurn_sound : ∀ (q₀ q₁ q₂ : ℤ × ℤ × ℤ),
        q₀ ≠ q₁ →
        (z3Cross (z3Sub q₁ q₀) (z3Sub q₂ q₁) ≠ (0, 0, 0) ∨
          0 < z3Dot (z3Sub q₁ q₀) (z3Sub q₂ q₁)) →
        segment ℝ (q64ToR3 q₀) (q64ToR3 q₁) ∩ segment ℝ (q64ToR3 q₁) (q64ToR3 q₂) ⊆
          {q64ToR3 q₁} := by
      intro q₀ q₁ q₂ hne hturn x ⟨hx₁, hx₂⟩
      rw [segment_eq_image] at hx₁ hx₂
      rcases hx₁ with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      rcases hx₂ with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
      let u : ℤ × ℤ × ℤ := z3Sub q₁ q₀
      let v : ℤ × ℤ × ℤ := z3Sub q₂ q₁
      have hc0 : (1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ) = 0 := by
        have h0 := congrArg (fun w : R3 => w 0) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        dsimp [q64ToR3, BraidClosure.mkR3, u, v, z3Sub] at h0 ⊢
        push_cast; linarith
      have hc1 : (1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ) = 0 := by
        have h1 := congrArg (fun w : R3 => w 1) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
        dsimp [q64ToR3, BraidClosure.mkR3, u, v, z3Sub] at h1 ⊢
        push_cast; linarith
      have hc2 : (1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ) = 0 := by
        have h2 := congrArg (fun w : R3 => w 2) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        dsimp [q64ToR3, BraidClosure.mkR3, u, v, z3Sub] at h2 ⊢
        push_cast; linarith
      have hα_eq1 : α = 1 := by
        rcases hturn with hCr | hDt
        · let cr : ℤ × ℤ × ℤ := z3Cross u v
          have hCrSq_pos : (0 : ℝ) < (cr.1 : ℝ) ^ 2 + (cr.2.1 : ℝ) ^ 2 + (cr.2.2 : ℝ) ^ 2 := by
            have hCrZ_pos : (0 : ℤ) < cr.1 ^ 2 + cr.2.1 ^ 2 + cr.2.2 ^ 2 := by
              by_contra hle
              have h0z : cr.1 = 0 := by nlinarith [sq_nonneg cr.1, sq_nonneg cr.2.1, sq_nonneg cr.2.2]
              have h1z : cr.2.1 = 0 := by nlinarith [sq_nonneg cr.1, sq_nonneg cr.2.1, sq_nonneg cr.2.2]
              have h2z : cr.2.2 = 0 := by nlinarith [sq_nonneg cr.1, sq_nonneg cr.2.1, sq_nonneg cr.2.2]
              exact hCr (Prod.ext h0z (Prod.ext h1z h2z))
            exact_mod_cast hCrZ_pos
          have hId : (1 - α) * ((cr.1 : ℝ) ^ 2 + (cr.2.1 : ℝ) ^ 2 + (cr.2.2 : ℝ) ^ 2) =
              ((1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ)) * (v.2.2 : ℝ) * (cr.1 : ℝ) -
              ((1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ)) * (v.2.1 : ℝ) * (cr.1 : ℝ) +
              ((1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ)) * (v.1 : ℝ) * (cr.2.1 : ℝ) -
              ((1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ)) * (v.2.2 : ℝ) * (cr.2.1 : ℝ) +
              ((1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ)) * (v.2.1 : ℝ) * (cr.2.2 : ℝ) -
              ((1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ)) * (v.1 : ℝ) * (cr.2.2 : ℝ) := by
            dsimp [cr, z3Cross]; push_cast; ring
          rw [hc0, hc1, hc2] at hId
          have h0_mul : (1 - α) * ((cr.1 : ℝ) ^ 2 + (cr.2.1 : ℝ) ^ 2 + (cr.2.2 : ℝ) ^ 2) = 0 := by
            linarith
          rcases mul_eq_zero.mp h0_mul with h1a | hsq
          · linarith
          · linarith
        · have huSq_pos : (0 : ℝ) < (u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2 := by
            have huZ_pos : (0 : ℤ) < u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 := by
              by_contra hle
              have h0z : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              have h1z : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              have h2z : u.2.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              dsimp [u, z3Sub] at h0z h1z h2z
              exact hne (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
            exact_mod_cast huZ_pos
          have hDtR : (0 : ℝ) < (u.1 : ℝ) * (v.1 : ℝ) + (u.2.1 : ℝ) * (v.2.1 : ℝ) +
              (u.2.2 : ℝ) * (v.2.2 : ℝ) := by
            dsimp [z3Dot] at hDt; exact_mod_cast hDt
          have hId : (1 - α) * ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2) +
              β * ((u.1 : ℝ) * (v.1 : ℝ) + (u.2.1 : ℝ) * (v.2.1 : ℝ) + (u.2.2 : ℝ) * (v.2.2 : ℝ)) =
              (u.1 : ℝ) * ((1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ)) +
              (u.2.1 : ℝ) * ((1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ)) +
              (u.2.2 : ℝ) * ((1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ)) := by ring
          rw [hc0, hc1, hc2] at hId
          have hterm2 : 0 ≤ β * ((u.1 : ℝ) * (v.1 : ℝ) + (u.2.1 : ℝ) * (v.2.1 : ℝ) +
              (u.2.2 : ℝ) * (v.2.2 : ℝ)) := mul_nonneg hβ0 (le_of_lt hDtR)
          by_contra hne1
          have hpos1 : 0 < (1 - α) * ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2) :=
            mul_pos (by have := lt_of_le_of_ne hα1 hne1; linarith) huSq_pos
          linarith
      rw [hα_eq1]; simp

    let checkSimpleQ64 (Q : List (ℤ × ℤ × ℤ)) : Bool :=
      let n := Q.length
      decide (3 ≤ n) &&
      let edges := (List.range n).map (fun i =>
        (i, [Q.getD i (0, 0, 0), Q.getD ((i + 1) % n) (0, 0, 0)]))
      ((List.range n).all (fun i =>
        let q₀ := Q.getD i (0, 0, 0)
        let q₁ := Q.getD ((i + 1) % n) (0, 0, 0)
        let q₂ := Q.getD ((i + 2) % n) (0, 0, 0)
        (q₀ != q₁) &&
        ((z3Cross (z3Sub q₁ q₀) (z3Sub q₂ q₁) != (0, 0, 0)) ||
          decide (0 < z3Dot (z3Sub q₁ q₀) (z3Sub q₂ q₁)))) &&
      edges.all (fun ei =>
        edges.all (fun ej =>
          (ei.1 == ej.1) || ((ei.1 + 1) % n == ej.1) || ((ej.1 + 1) % n == ei.1) ||
            sepByBank cov7 ei.2 ej.2)))

    have hSimpleQ64_sound : ∀ Q : List (ℤ × ℤ × ℤ),
        checkSimpleQ64 Q = true → IsSimplePoly (Q.map q64ToR3) := by
      intro Q hChk
      dsimp [checkSimpleQ64] at hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hLenB, hRest⟩
      rcases Bool.and_eq_true_iff.mp hRest with ⟨hAdjB, hNonAdjB⟩
      have hLen : 3 ≤ Q.length := of_decide_eq_true hLenB
      have hLenV : 3 ≤ (Q.map q64ToR3).length := by simpa using hLen
      rw [(pl_curve_iff_segment_simple (Q.map q64ToR3) hLenV).2.1]
      refine ⟨hLenV, ?_, ?_, ?_⟩
      · intro i
        have hiQ : i.val < Q.length := by simpa using i.isLt
        have hRow := List.all_eq_true.mp hAdjB i.val (List.mem_range.mpr hiQ)
        rcases Bool.and_eq_true_iff.mp hRow with ⟨hneB, _⟩
        have hneZ : Q.getD i.val (0, 0, 0) ≠ Q.getD ((i.val + 1) % Q.length) (0, 0, 0) :=
          bne_iff_ne.mp hneB
        have hmod1 : (i.val + 1) % (Q.map q64ToR3).length = (i.val + 1) % Q.length :=
          congrArg ((i.val + 1) % ·) (List.length_map _)
        rw [hMapVert_getD, hMapVert_getD, hmod1]
        intro hEq
        exact hneZ (hQ64_inj _ _ hEq)
      · intro i
        have hiQ : i.val < Q.length := by simpa using i.isLt
        have hRow := List.all_eq_true.mp hAdjB i.val (List.mem_range.mpr hiQ)
        rcases Bool.and_eq_true_iff.mp hRow with ⟨hneB, hturnB⟩
        have hneZ : Q.getD i.val (0, 0, 0) ≠ Q.getD ((i.val + 1) % Q.length) (0, 0, 0) :=
          bne_iff_ne.mp hneB
        have hturn : z3Cross (z3Sub (Q.getD ((i.val + 1) % Q.length) (0, 0, 0)) (Q.getD i.val (0, 0, 0)))
              (z3Sub (Q.getD ((i.val + 2) % Q.length) (0, 0, 0)) (Q.getD ((i.val + 1) % Q.length) (0, 0, 0))) ≠
              (0, 0, 0) ∨
            0 < z3Dot (z3Sub (Q.getD ((i.val + 1) % Q.length) (0, 0, 0)) (Q.getD i.val (0, 0, 0)))
              (z3Sub (Q.getD ((i.val + 2) % Q.length) (0, 0, 0)) (Q.getD ((i.val + 1) % Q.length) (0, 0, 0))) := by
          rcases Bool.or_eq_true_iff.mp hturnB with hL | hR
          · left; exact bne_iff_ne.mp hL
          · right; exact of_decide_eq_true hR
        have hmod1 : (i.val + 1) % (Q.map q64ToR3).length = (i.val + 1) % Q.length :=
          congrArg ((i.val + 1) % ·) (List.length_map _)
        have hmod2 : (i.val + 2) % (Q.map q64ToR3).length = (i.val + 2) % Q.length :=
          congrArg ((i.val + 2) % ·) (List.length_map _)
        rw [hMapVert_getD, hMapVert_getD, hMapVert_getD, hmod1, hmod2]
        exact hAdjTurn_sound _ _ _ hneZ hturn
      · intro i j hij hij1 hji1
        have hiQ : i.val < Q.length := by simpa using i.isLt
        have hjQ : j.val < Q.length := by simpa using j.isLt
        have hij1' : (i.val + 1) % Q.length ≠ j.val := by
          rwa [← congrArg ((i.val + 1) % ·) (List.length_map q64ToR3)]
        have hji1' : (j.val + 1) % Q.length ≠ i.val := by
          rwa [← congrArg ((j.val + 1) % ·) (List.length_map q64ToR3)]
        let eI := [Q.getD i.val (0, 0, 0), Q.getD ((i.val + 1) % Q.length) (0, 0, 0)]
        let eJ := [Q.getD j.val (0, 0, 0), Q.getD ((j.val + 1) % Q.length) (0, 0, 0)]
        let edges := (List.range Q.length).map (fun m =>
          (m, [Q.getD m (0, 0, 0), Q.getD ((m + 1) % Q.length) (0, 0, 0)]))
        have hMemI : (i.val, eI) ∈ edges := List.mem_map_of_mem (List.mem_range.mpr hiQ)
        have hMemJ : (j.val, eJ) ∈ edges := List.mem_map_of_mem (List.mem_range.mpr hjQ)
        have hPair := List.all_eq_true.mp (List.all_eq_true.mp hNonAdjB (i.val, eI) hMemI) (j.val, eJ) hMemJ
        have hSep : sepByBank cov7 eI eJ = true := by
          rcases Bool.or_eq_true_iff.mp hPair with h123 | hS
          · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
            · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
              · exact absurd (beq_iff_eq.mp h1) hij
              · exact absurd (beq_iff_eq.mp h2) hij1'
            · exact absurd (beq_iff_eq.mp h3) hji1'
          · exact hS
        have hDisjHull := hSepSound 64 (by norm_num) cov7 eI eJ hSep
        exact Disjoint.mono (hEdge_sub_hull64 Q hLen i) (hEdge_sub_hull64 Q hLen j) hDisjHull

    have hSimp8_cert : checkSimpleQ64 frame8BlueQ64 = true := by
      dsimp only [checkSimpleQ64, sepByBank, sepOneDir, cov7, z3Sub, z3Dot, z3Cross]
      decide
    have hSimpPrep_cert : checkSimpleQ64 b8PrepQ64 = true := by
      dsimp only [checkSimpleQ64, sepByBank, sepOneDir, cov7, z3Sub, z3Dot, z3Cross]
      decide
    exact ⟨hSimpleQ64_sound frame8BlueQ64 hSimp8_cert, hSimpleQ64_sound b8PrepQ64 hSimpPrep_cert⟩
  rcases hStepB with ⟨hSimp8, hSimpPrep⟩

  
  
  
  have hStepC : ValidRoundingRadius frame8BlueVerts (1 / 1024 : ℝ) ∧
      ValidRoundingRadius b8PrepVerts (1 / 1024 : ℝ) := by
    let checkValidRadiusQ64 (Q : List (ℤ × ℤ × ℤ)) : Bool :=
      let n := Q.length
      decide (3 ≤ n) &&
      let corners := (List.range n).map (fun i => (i, cornerPts65536 Q i))
      let truncs := (List.range n).map (fun j => (j, truncPts65536 Q j))
      (corners.all (fun ci =>
        corners.all (fun cj =>
          !(decide (ci.1 < cj.1)) || sepByBank cov3 ci.2 cj.2)) &&
      corners.all (fun ck =>
        truncs.all (fun tj =>
          (tj.1 == ck.1) || ((tj.1 + 1) % n == ck.1) || sepByBank cov3 ck.2 tj.2)))

    have hValidQ64_sound : ∀ Q : List (ℤ × ℤ × ℤ),
        checkValidRadiusQ64 Q = true → ValidRoundingRadius (Q.map q64ToR3) (1 / 1024 : ℝ) := by
      intro Q hChk
      dsimp [checkValidRadiusQ64] at hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hLenB, hRest⟩
      rcases Bool.and_eq_true_iff.mp hRest with ⟨hCC, hCT⟩
      have hLen : 3 ≤ Q.length := of_decide_eq_true hLenB
      have hLenV : 3 ≤ (Q.map q64ToR3).length := by simpa using hLen
      let corners := (List.range Q.length).map (fun m => (m, cornerPts65536 Q m))
      let truncs := (List.range Q.length).map (fun m => (m, truncPts65536 Q m))
      have hCC_lt : ∀ (i j : Fin (Q.map q64ToR3).length), i.val < j.val →
          Disjoint (cornerTri (Q.map q64ToR3) (1 / 1024 : ℝ) i)
            (cornerTri (Q.map q64ToR3) (1 / 1024 : ℝ) j) := by
        intro i j hij
        have hiQ : i.val < Q.length := by simpa using i.isLt
        have hjQ : j.val < Q.length := by simpa using j.isLt
        have hMemI : (i.val, cornerPts65536 Q i.val) ∈ corners :=
          List.mem_map_of_mem (List.mem_range.mpr hiQ)
        have hMemJ : (j.val, cornerPts65536 Q j.val) ∈ corners :=
          List.mem_map_of_mem (List.mem_range.mpr hjQ)
        have hPair := List.all_eq_true.mp (List.all_eq_true.mp hCC _ hMemI) _ hMemJ
        have hSep : sepByBank cov3 (cornerPts65536 Q i.val) (cornerPts65536 Q j.val) = true := by
          rcases Bool.or_eq_true_iff.mp hPair with hNotLt | hS
          · rw [decide_eq_true hij] at hNotLt
            cases hNotLt
          · exact hS
        exact Disjoint.mono (hCorner_sub_hull65536 Q hLen i) (hCorner_sub_hull65536 Q hLen j)
          (hSepSound 65536 (by norm_num) cov3 (cornerPts65536 Q i.val) (cornerPts65536 Q j.val) hSep)
      refine ⟨hLenV, by norm_num, by norm_num, ?_, ?_⟩
      · intro i j hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact hCC_lt i j hlt
        · exact absurd (Fin.ext heq) hij
        · exact (hCC_lt j i hgt).symm
      · intro k j hjk hmod
        have hkQ : k.val < Q.length := by simpa using k.isLt
        have hjQ : j.val < Q.length := by simpa using j.isLt
        have hmod' : (j.val + 1) % Q.length ≠ k.val := by
          rwa [← congrArg ((j.val + 1) % ·) (List.length_map q64ToR3)]
        have hMemK : (k.val, cornerPts65536 Q k.val) ∈ corners :=
          List.mem_map_of_mem (List.mem_range.mpr hkQ)
        have hMemJ : (j.val, truncPts65536 Q j.val) ∈ truncs :=
          List.mem_map_of_mem (List.mem_range.mpr hjQ)
        have hPair := List.all_eq_true.mp (List.all_eq_true.mp hCT _ hMemK) _ hMemJ
        have hSep : sepByBank cov3 (cornerPts65536 Q k.val) (truncPts65536 Q j.val) = true := by
          rcases Bool.or_eq_true_iff.mp hPair with h12 | hS
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · exact absurd (beq_iff_eq.mp h1) hjk
            · exact absurd (beq_iff_eq.mp h2) hmod'
          · exact hS
        exact Disjoint.mono (hCorner_sub_hull65536 Q hLen k) (hTrunc_sub_hull65536 Q hLen j)
          (hSepSound 65536 (by norm_num) cov3 (cornerPts65536 Q k.val) (truncPts65536 Q j.val) hSep)

    have hValid8_cert : checkValidRadiusQ64 frame8BlueQ64 = true := by
      dsimp only [checkValidRadiusQ64, cornerPts65536, truncPts65536, sepByBank, sepOneDir,
        cov3, z3Add, z3Scale, z3Dot]
      decide
    have hValidPrep_cert : checkValidRadiusQ64 b8PrepQ64 = true := by
      dsimp only [checkValidRadiusQ64, cornerPts65536, truncPts65536, sepByBank, sepOneDir,
        cov3, z3Add, z3Scale, z3Dot]
      decide
    exact ⟨hValidQ64_sound frame8BlueQ64 hValid8_cert, hValidQ64_sound b8PrepQ64 hValidPrep_cert⟩
  rcases hStepC with ⟨hValid8, hValidPrep⟩

  
  
  
  let frame8AvoidEnv3 : Set R3 :=
    rbgTorus3 ∪
      (plPolyImage frame8GreenVerts ∪
        ⋃ j : Fin frame8GreenVerts.length, cornerTri frame8GreenVerts (1 / 1024 : ℝ) j)
  have hLenG8_Q : frame8GreenQ64.length = 50 := by decide
  have hLenG8 : frame8GreenVerts.length = 50 := by
    change (frame8GreenQ64.map q64ToR3).length = 50
    rw [List.length_map, hLenG8_Q]
  have hLenG8_3 : 3 ≤ frame8GreenQ64.length := by omega
  have hLenG8_V3 : 3 ≤ frame8GreenVerts.length := by omega

  have hStepDE :
      Disjoint (plPolyImage frame8BlueVerts) frame8AvoidEnv3 ∧
      (∀ k : Fin frame8BlueVerts.length,
        Disjoint (cornerTri frame8BlueVerts (1 / 1024 : ℝ) k) frame8AvoidEnv3) ∧
      (∀ k : Fin b8PrepVerts.length,
        Disjoint (cornerTri b8PrepVerts (1 / 1024 : ℝ) k) frame8AvoidEnv3) ∧
      Relation.ReflTransGen (AvoidPLStep frame8AvoidEnv3) frame8BlueVerts b8PrepVerts := by
    have hNonCol_of_cross : ∀ qA qB qC : ℤ × ℤ × ℤ,
        z3Cross (z3Sub qB qA) (z3Sub qC qA) ≠ (0, 0, 0) →
        ¬ Collinear ℝ ({q64ToR3 qA, q64ToR3 qB, q64ToR3 qC} : Set R3) := by
      intro qA qB qC hCr hCol
      rw [collinear_iff_of_mem (Set.mem_insert (q64ToR3 qA) _)] at hCol
      rcases hCol with ⟨v, hv⟩
      obtain ⟨rB, hrB⟩ := hv (q64ToR3 qB) (by simp)
      obtain ⟨rC, hrC⟩ := hv (q64ToR3 qC) (by simp)
      rw [vadd_eq_add] at hrB hrC
      have hdB : ∀ i : Fin 3, (q64ToR3 qB) i - (q64ToR3 qA) i = rB * v i := by
        intro i
        have hi := congrArg (fun x : R3 => x i) hrB
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        linarith
      have hdC : ∀ i : Fin 3, (q64ToR3 qC) i - (q64ToR3 qA) i = rC * v i := by
        intro i
        have hi := congrArg (fun x : R3 => x i) hrC
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        linarith
      have hB0 := hdB 0; have hB1 := hdB 1; have hB2 := hdB 2
      have hC0 := hdC 0; have hC1 := hdC 1; have hC2 := hdC 2
      dsimp [q64ToR3, BraidClosure.mkR3] at hB0 hB1 hB2 hC0 hC1 hC2
      have hCr0 : ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).1 : ℝ) / 4096 = 0 := by
        calc ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).1 : ℝ) / 4096
            = ((qB.2.1 : ℝ) / 64 - (qA.2.1 : ℝ) / 64) * ((qC.2.2 : ℝ) / 64 - (qA.2.2 : ℝ) / 64) -
              ((qB.2.2 : ℝ) / 64 - (qA.2.2 : ℝ) / 64) * ((qC.2.1 : ℝ) / 64 - (qA.2.1 : ℝ) / 64) := by
                dsimp [z3Cross, z3Sub]; push_cast; ring
          _ = (rB * v 1) * (rC * v 2) - (rB * v 2) * (rC * v 1) := by rw [hB1, hB2, hC1, hC2]
          _ = 0 := by ring
      have hCr1 : ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.1 : ℝ) / 4096 = 0 := by
        calc ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.1 : ℝ) / 4096
            = ((qB.2.2 : ℝ) / 64 - (qA.2.2 : ℝ) / 64) * ((qC.1 : ℝ) / 64 - (qA.1 : ℝ) / 64) -
              ((qB.1 : ℝ) / 64 - (qA.1 : ℝ) / 64) * ((qC.2.2 : ℝ) / 64 - (qA.2.2 : ℝ) / 64) := by
                dsimp [z3Cross, z3Sub]; push_cast; ring
          _ = (rB * v 2) * (rC * v 0) - (rB * v 0) * (rC * v 2) := by rw [hB0, hB2, hC0, hC2]
          _ = 0 := by ring
      have hCr2 : ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.2 : ℝ) / 4096 = 0 := by
        calc ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.2 : ℝ) / 4096
            = ((qB.1 : ℝ) / 64 - (qA.1 : ℝ) / 64) * ((qC.2.1 : ℝ) / 64 - (qA.2.1 : ℝ) / 64) -
              ((qB.2.1 : ℝ) / 64 - (qA.2.1 : ℝ) / 64) * ((qC.1 : ℝ) / 64 - (qA.1 : ℝ) / 64) := by
                dsimp [z3Cross, z3Sub]; push_cast; ring
          _ = (rB * v 0) * (rC * v 1) - (rB * v 1) * (rC * v 0) := by rw [hB0, hB1, hC0, hC1]
          _ = 0 := by ring
      have z0 : (z3Cross (z3Sub qB qA) (z3Sub qC qA)).1 = 0 := by
        exact_mod_cast (by linarith : ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).1 : ℝ) = 0)
      have z1 : (z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.1 = 0 := by
        exact_mod_cast (by linarith : ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.1 : ℝ) = 0)
      have z2 : (z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.2 = 0 := by
        exact_mod_cast (by linarith : ((z3Cross (z3Sub qB qA) (z3Sub qC qA)).2.2 : ℝ) = 0)
      exact hCr (Prod.ext z0 (Prod.ext z1 z2))

    have hRayPinch_sound : ∀ (w qOther qEnd : ℤ × ℤ × ℤ) (S_tri : Set R3),
        z3Dot w qOther < z3Dot w qEnd →
        (∀ y ∈ S_tri, linForm w (q64ToR3 qEnd) ≤ linForm w y) →
        ∀ x ∈ segment ℝ (q64ToR3 qOther) (q64ToR3 qEnd),
          x ∈ convexHull ℝ S_tri → x = q64ToR3 qEnd := by
      intro w qOther qEnd S_tri hlt hTri x hxSeg hxHull
      have hGe : linForm w (q64ToR3 qEnd) ≤ linForm w x := by
        have hSub : convexHull ℝ S_tri ⊆ {y : R3 | linForm w (q64ToR3 qEnd) ≤ linForm w y} :=
          convexHull_min hTri (convex_halfSpace_ge (hLinForm_linear w) _)
        exact hSub hxHull
      rw [segment_eq_image] at hxSeg
      rcases hxSeg with ⟨θ, ⟨_, hθ1⟩, rfl⟩
      have hLin : linForm w ((1 - θ) • q64ToR3 qOther + θ • q64ToR3 qEnd) =
          (1 - θ) * linForm w (q64ToR3 qOther) + θ * linForm w (q64ToR3 qEnd) := by
        rw [(hLinForm_linear w).map_add, (hLinForm_linear w).map_smul, (hLinForm_linear w).map_smul]
        rfl
      have hLtR : linForm w (q64ToR3 qOther) < linForm w (q64ToR3 qEnd) := by
        rw [hQ64_eq_scale, hQ64_eq_scale, hLinForm_scale, hLinForm_scale]
        exact div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num)
      rw [hLin] at hGe
      have hθ_eq1 : θ = 1 := by
        by_contra hne1
        have hlt1 : θ < 1 := lt_of_le_of_ne hθ1 hne1
        have hpos : 0 < (1 - θ) * (linForm w (q64ToR3 qEnd) - linForm w (q64ToR3 qOther)) :=
          mul_pos (by linarith) (by linarith)
        have hident : (1 - θ) * linForm w (q64ToR3 qOther) + θ * linForm w (q64ToR3 qEnd) =
            linForm w (q64ToR3 qEnd) -
              (1 - θ) * (linForm w (q64ToR3 qEnd) - linForm w (q64ToR3 qOther)) := by ring
        linarith
      rw [hθ_eq1]; simp

    have hEdgeUnion_expand : ∀ (L₁ L₂ : List R3) (A B C : R3),
        1 ≤ L₁.length →
        plEdgeUnion (L₁ ++ [A, B, C] ++ L₂) ⊆
          plEdgeUnion (L₁ ++ [A, C] ++ L₂) ∪ convexHull ℝ ({A, B, C} : Set R3) := by
      intro L₁ L₂ A B C hL₁ x hx
      let V₁ : List R3 := L₁ ++ [A, C] ++ L₂
      let V₂ : List R3 := L₁ ++ [A, B, C] ++ L₂
      have hLen₁ : V₁.length = L₁.length + 2 + L₂.length := by simp [V₁]; omega
      have hLen₂ : V₂.length = L₁.length + 3 + L₂.length := by simp [V₂]; omega
      have hIdxLeft : ∀ (m : ℕ) (hm₂ : m < V₂.length) (hm₁ : m < V₁.length),
          m < L₁.length → V₂[m]'hm₂ = V₁[m]'hm₁ := by
        intro m hm₂ hm₁ hm_lt
        have hL : V₂[m]'hm₂ = L₁[m]'hm_lt := by
          dsimp [V₂]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt]
        have hR : V₁[m]'hm₁ = L₁[m]'hm_lt := by
          dsimp [V₁]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt]
        rw [hL, hR]
      have hIdxA₂ : ∀ hm : L₁.length < V₂.length, V₂[L₁.length]'hm = A := by
        intro hm
        dsimp [V₂]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (le_rfl)]
        simp
      have hIdxA₁ : ∀ hm : L₁.length < V₁.length, V₁[L₁.length]'hm = A := by
        intro hm
        dsimp [V₁]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (le_rfl)]
        simp
      have hIdxB₂ : ∀ hm : L₁.length + 1 < V₂.length, V₂[L₁.length + 1]'hm = B := by
        intro hm
        dsimp [V₂]
        rw [List.getElem_append_left (by simp),
          List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
        have hsub : L₁.length + 1 - L₁.length = 1 := by omega
        simp [hsub]
      have hIdxC₂ : ∀ hm : L₁.length + 2 < V₂.length, V₂[L₁.length + 2]'hm = C := by
        intro hm
        dsimp [V₂]
        rw [List.getElem_append_left (by simp),
          List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 2)]
        have hsub : L₁.length + 2 - L₁.length = 2 := by omega
        simp [hsub]
      have hIdxC₁ : ∀ hm : L₁.length + 1 < V₁.length, V₁[L₁.length + 1]'hm = C := by
        intro hm
        dsimp [V₁]
        rw [List.getElem_append_left (by simp),
          List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
        have hsub : L₁.length + 1 - L₁.length = 1 := by omega
        simp [hsub]
      have hTailGet : ∀ (m : ℕ) (hm₂ : m + 1 < V₂.length) (hm₁ : m < V₁.length),
          L₁.length + 1 ≤ m → V₂[m + 1]'hm₂ = V₁[m]'hm₁ := by
        intro m hm₂ hm₁ hm_ge
        by_cases hm_eq : m = L₁.length + 1
        · subst hm_eq
          have hL : V₂[L₁.length + 2]'hm₂ = C := hIdxC₂ hm₂
          have hR : V₁[L₁.length + 1]'hm₁ = C := hIdxC₁ hm₁
          exact hL.trans hR.symm
        · have hm_gt : L₁.length + 2 ≤ m := by omega
          have hL : V₂[m + 1]'hm₂ = L₂[m - (L₁.length + 2)]'(by omega) := by
            dsimp [V₂]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have hR : V₁[m]'hm₁ = L₂[m - (L₁.length + 2)]'(by omega) := by
            dsimp [V₁]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp only [List.length_append, List.length_cons, List.length_nil]
          rw [hL, hR]
      rcases Set.mem_iUnion.mp hx with ⟨⟨jv, hjv⟩, hjSeg⟩
      change x ∈ segment ℝ (V₂[jv]'hjv)
        (V₂[(jv + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv))) at hjSeg
      have hjv_len : jv < L₁.length + 3 + L₂.length := by rwa [← hLen₂]
      by_cases hj_lo : jv < L₁.length
      · left
        have hi : jv < V₁.length := by omega
        refine Set.mem_iUnion.mpr ⟨⟨jv, hi⟩, ?_⟩
        change x ∈ segment ℝ (V₁[jv]'hi)
          (V₁[(jv + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
        have hmod₂ : (jv + 1) % V₂.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod₁ : (jv + 1) % V₁.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
        have hv0 : V₂[jv]'hjv = V₁[jv]'hi := hIdxLeft jv hjv hi hj_lo
        have hv1 : V₂[(jv + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) =
            V₁[(jv + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
          simp only [hmod₂, hmod₁]
          by_cases hj1 : jv + 1 < L₁.length
          · exact hIdxLeft (jv + 1) (by omega) (by omega) hj1
          · have hj_eq : jv + 1 = L₁.length := by omega
            simp only [hj_eq]
            exact (hIdxA₂ (by omega)).trans (hIdxA₁ (by omega)).symm
        rwa [← hv0, ← hv1]
      · by_cases hj_mid : jv < L₁.length + 2
        · right
          have hmod₂ : (jv + 1) % V₂.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
          by_cases hjA : jv = L₁.length
          · subst hjA
            have hv0 : V₂[L₁.length]'hjv = A := hIdxA₂ hjv
            have hv1 : V₂[(L₁.length + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) = B := by
              simp only [hmod₂]
              exact hIdxB₂ (by omega)
            rw [hv0, hv1] at hjSeg
            exact segment_subset_convexHull (by simp) (by simp) hjSeg
          · have hjB : jv = L₁.length + 1 := by omega
            subst hjB
            have hv0 : V₂[L₁.length + 1]'hjv = B := hIdxB₂ hjv
            have hv1 : V₂[(L₁.length + 1 + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) = C := by
              have h2 : (L₁.length + 1 + 1) % V₂.length = L₁.length + 2 := hmod₂
              simp only [h2]
              exact hIdxC₂ (by omega)
            rw [hv0, hv1] at hjSeg
            exact segment_subset_convexHull (by simp) (by simp) hjSeg
        · left
          have hi : jv - 1 < V₁.length := by omega
          refine Set.mem_iUnion.mpr ⟨⟨jv - 1, hi⟩, ?_⟩
          change x ∈ segment ℝ (V₁[jv - 1]'hi)
            (V₁[(jv - 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
          have hv0 : V₂[jv]'hjv = V₁[jv - 1]'hi := by
            have hj_eq : (jv - 1) + 1 = jv := by omega
            have hT := hTailGet (jv - 1) (by omega) hi (by omega)
            simpa only [hj_eq] using hT
          have hv1 : V₂[(jv + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) =
              V₁[(jv - 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
            by_cases hj_last : jv + 1 = V₂.length
            · have hi_last : jv - 1 + 1 = V₁.length := by omega
              simp only [hj_last, hi_last, Nat.mod_self]
              exact hIdxLeft 0 (by omega) (by omega) hL₁
            · have hj1_lt : jv + 1 < V₂.length := by omega
              have hi1_lt : jv - 1 + 1 < V₁.length := by omega
              simp only [Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hi1_lt]
              have hj_eq : jv - 1 + 1 = jv := by omega
              simp only [hj_eq]
              exact hTailGet jv hj1_lt (by omega) (by omega)
          rwa [← hv0, ← hv1]

    have hStepExpand : ∀ (L₁ L₂ : List R3) (A B C : R3),
        1 ≤ L₁.length →
        IsSimplePoly (L₁ ++ [A, C] ++ L₂) →
        Disjoint (plPolyImage (L₁ ++ [A, C] ++ L₂)) frame8AvoidEnv3 →
        ¬ Collinear ℝ ({A, B, C} : Set R3) →
        plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
        Disjoint (convexHull ℝ ({A, B, C} : Set R3)) frame8AvoidEnv3 →
        IsSimplePoly (L₁ ++ [A, B, C] ++ L₂) ∧
        Disjoint (plPolyImage (L₁ ++ [A, B, C] ++ L₂)) frame8AvoidEnv3 ∧
        AvoidPLStep frame8AvoidEnv3 (L₁ ++ [A, C] ++ L₂) (L₁ ++ [A, B, C] ++ L₂) := by
      intro L₁ L₂ A B C hL₁ hSimp₁ hDisj₁ hNonCol hEmpty hTriAvoid
      let V₁ : List R3 := L₁ ++ [A, C] ++ L₂
      let V₂ : List R3 := L₁ ++ [A, B, C] ++ L₂
      have hk₁ : L₁.length ≤ V₁.length := by simp [V₁]
      have hRot₁_eq : V₁.drop L₁.length ++ V₁.take L₁.length = A :: C :: (L₂ ++ L₁) := by
        have hV₁_assoc : V₁ = L₁ ++ ([A, C] ++ L₂) := by simp [V₁]
        rw [hV₁_assoc, List.drop_left' rfl, List.take_left' rfl]
        simp
      have hRot₁ := (pl_cyclic_and_reverse_delta_equiv V₁ hSimp₁).2 L₁.length hk₁
      have hSimpHead : IsSimplePoly (A :: C :: (L₂ ++ L₁)) := by
        rw [← hRot₁_eq]; exact hRot₁.2.2.1
      have hImgHead : plPolyImage (A :: C :: (L₂ ++ L₁)) = plPolyImage V₁ := by
        rw [← hRot₁_eq]; exact hRot₁.2.2.2.1
      obtain ⟨_, _, _, _, hFam⟩ :=
        head_triangle_expand_uniform_valid_radius A B C (L₂ ++ L₁) hSimpHead hNonCol
          (by rw [hImgHead]; exact hEmpty)
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hSimpW : IsSimplePoly (A :: B :: C :: (L₂ ++ L₁)) := by
        have h1 := (hFam 1 h1_mem).1
        simpa using h1
      let W : List R3 := ([A, B, C] ++ L₂) ++ L₁
      have hW_eq : W = A :: B :: C :: (L₂ ++ L₁) := by simp [W]
      have hSimpW' : IsSimplePoly W := by rwa [hW_eq]
      have hrW : ([A, B, C] ++ L₂).length ≤ W.length := by simp [W]
      have hRot₂ := (pl_cyclic_and_reverse_delta_equiv W hSimpW').2 ([A, B, C] ++ L₂).length hrW
      have hRot₂_eq : W.drop ([A, B, C] ++ L₂).length ++ W.take ([A, B, C] ++ L₂).length = V₂ := by
        change List.drop ([A, B, C] ++ L₂).length (([A, B, C] ++ L₂) ++ L₁) ++
          List.take ([A, B, C] ++ L₂).length (([A, B, C] ++ L₂) ++ L₁) = L₁ ++ [A, B, C] ++ L₂
        rw [List.drop_left' rfl, List.take_left' rfl, List.append_assoc]
      have hSimp₂ : IsSimplePoly V₂ := by
        rw [← hRot₂_eq]; exact hRot₂.2.2.1
      have hSub₂ : plPolyImage V₂ ⊆ plPolyImage V₁ ∪ convexHull ℝ ({A, B, C} : Set R3) := by
        rw [(pl_curve_iff_segment_simple V₂ hSimp₂.1).1, (pl_curve_iff_segment_simple V₁ hSimp₁.1).1]
        exact hEdgeUnion_expand L₁ L₂ A B C hL₁
      have hDisj₂ : Disjoint (plPolyImage V₂) frame8AvoidEnv3 :=
        Disjoint.mono_left hSub₂ (Set.disjoint_union_left.mpr ⟨hDisj₁, hTriAvoid⟩)
      have hExpand : AvoidElementaryExpand frame8AvoidEnv3 V₁ V₂ :=
        ⟨L₁, A, B, C, L₂, rfl, rfl, hNonCol, hEmpty, hTriAvoid⟩
      exact ⟨hSimp₂, hDisj₂,
        ⟨hSimp₁, hSimp₂, hDisj₁, hDisj₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hExpand))))⟩⟩

    let greenAllPts : List (List (ℤ × ℤ × ℤ)) :=
      (List.range 50).map (edgePts65536 frame8GreenQ64) ++
      (List.range 50).map (cornerPts65536 frame8GreenQ64)
    have hAvoidEnv65536_sound : ∀ S : List (ℤ × ℤ × ℤ),
        (avoidTorus65536 S && greenAllPts.all (fun G => sepByBank cov7 S G)) = true →
        Disjoint (listHull 65536 S) frame8AvoidEnv3 := by
      intro S hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hTor, hGrn⟩
      refine Set.disjoint_union_right.mpr ⟨hAvoidTorus_sound S hTor, ?_⟩
      refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · rw [(pl_curve_iff_segment_simple frame8GreenVerts hLenG8_V3).1]
        unfold plEdgeUnion
        refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj50 : j.val < 50 := by omega
        have hMem : edgePts65536 frame8GreenQ64 j.val ∈ greenAllPts :=
          List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_range.mpr hj50)))
        have hSep := List.all_eq_true.mp hGrn _ hMem
        exact Disjoint.mono_right (hEdge_sub_hull65536 frame8GreenQ64 hLenG8_3 j)
          (hSepSound 65536 (by norm_num) cov7 S (edgePts65536 frame8GreenQ64 j.val) hSep)
      · refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj50 : j.val < 50 := by omega
        have hMem : cornerPts65536 frame8GreenQ64 j.val ∈ greenAllPts :=
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem (List.mem_range.mpr hj50)))
        have hSep := List.all_eq_true.mp hGrn _ hMem
        exact Disjoint.mono_right (hCorner_sub_hull65536 frame8GreenQ64 hLenG8_3 j)
          (hSepSound 65536 (by norm_num) cov7 S (cornerPts65536 frame8GreenQ64 j.val) hSep)

    let applyMoveQ64 (Q : List (ℤ × ℤ × ℤ)) (mv : ℕ × (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
      Q.take mv.1 ++ [Q.getD mv.1 (0, 0, 0), mv.2, Q.getD (mv.1 + 1) (0, 0, 0)] ++ Q.drop (mv.1 + 2)
    let certifyMoveQ64 (gAll : List (List (ℤ × ℤ × ℤ))) (Q : List (ℤ × ℤ × ℤ))
        (mv : ℕ × (ℤ × ℤ × ℤ)) : Bool :=
      let ia := mv.1
      let qB := mv.2
      let n := Q.length
      decide (1 ≤ ia ∧ ia + 1 < n) &&
      let qPrev := Q.getD (ia - 1) (0, 0, 0)
      let qA := Q.getD ia (0, 0, 0)
      let qC := Q.getD (ia + 1) (0, 0, 0)
      let qNext := Q.getD ((ia + 2) % n) (0, 0, 0)
      let tri64 := [qA, qB, qC]
      let tri65536 := [z3Scale 1024 qA, z3Scale 1024 qB, z3Scale 1024 qC]
      let qEdges := (List.range n).map (fun j =>
        (j, [Q.getD j (0, 0, 0), Q.getD ((j + 1) % n) (0, 0, 0)]))
      ((z3Cross (z3Sub qB qA) (z3Sub qC qA) != (0, 0, 0)) &&
      (cov14.any (fun w =>
        decide (z3Dot w qPrev < z3Dot w qA ∧ z3Dot w qA ≤ z3Dot w qB ∧ z3Dot w qA ≤ z3Dot w qC)) &&
      (cov14.any (fun w =>
        decide (z3Dot w qNext < z3Dot w qC ∧ z3Dot w qC ≤ z3Dot w qA ∧ z3Dot w qC ≤ z3Dot w qB)) &&
      (qEdges.all (fun ej =>
        (ej.1 == ia - 1) || (ej.1 == ia) || (ej.1 == ia + 1) || sepByBank cov7 ej.2 tri64) &&
      (avoidTorus65536 tri65536 && gAll.all (fun G => sepByBank cov7 tri65536 G))))))

    have hCertMove_sound : ∀ (Q : List (ℤ × ℤ × ℤ)) (mv : ℕ × (ℤ × ℤ × ℤ)),
        IsSimplePoly (Q.map q64ToR3) →
        Disjoint (plPolyImage (Q.map q64ToR3)) frame8AvoidEnv3 →
        certifyMoveQ64 greenAllPts Q mv = true →
        IsSimplePoly ((applyMoveQ64 Q mv).map q64ToR3) ∧
        Disjoint (plPolyImage ((applyMoveQ64 Q mv).map q64ToR3)) frame8AvoidEnv3 ∧
        AvoidPLStep frame8AvoidEnv3 (Q.map q64ToR3) ((applyMoveQ64 Q mv).map q64ToR3) := by
      intro Q mv hSimpQ hDisjQ hCert
      let ia := mv.1
      let qB := mv.2
      let n := Q.length
      dsimp [certifyMoveQ64] at hCert
      rcases Bool.and_eq_true_iff.mp hCert with ⟨hBoundsB, hR1⟩
      rcases Bool.and_eq_true_iff.mp hR1 with ⟨hCrB, hR2⟩
      rcases Bool.and_eq_true_iff.mp hR2 with ⟨hPrevB, hR3⟩
      rcases Bool.and_eq_true_iff.mp hR3 with ⟨hNextB, hR4⟩
      rcases Bool.and_eq_true_iff.mp hR4 with ⟨hEdgesB, hEnvB⟩
      obtain ⟨hia1, hia_lt⟩ : 1 ≤ ia ∧ ia + 1 < n := of_decide_eq_true hBoundsB
      have hn3 : 3 ≤ n := by omega
      let qPrev := Q.getD (ia - 1) (0, 0, 0)
      let qA := Q.getD ia (0, 0, 0)
      let qC := Q.getD (ia + 1) (0, 0, 0)
      let qNext := Q.getD ((ia + 2) % n) (0, 0, 0)
      let A := q64ToR3 qA
      let B := q64ToR3 qB
      let C := q64ToR3 qC
      let L₁ := (Q.take ia).map q64ToR3
      let L₂ := (Q.drop (ia + 2)).map q64ToR3
      have hQ_split : Q = Q.take ia ++ [qA, qC] ++ Q.drop (ia + 2) := by
        have hia_lt0 : ia < Q.length := by omega
        have hd0 : Q.drop ia = Q[ia]'hia_lt0 :: Q.drop (ia + 1) := List.drop_eq_getElem_cons hia_lt0
        have hd1 : Q.drop (ia + 1) = Q[ia + 1]'hia_lt :: Q.drop (ia + 2) :=
          List.drop_eq_getElem_cons hia_lt
        have hgA : qA = Q[ia]'hia_lt0 := List.getD_eq_getElem Q (0, 0, 0) hia_lt0
        have hgC : qC = Q[ia + 1]'hia_lt := List.getD_eq_getElem Q (0, 0, 0) hia_lt
        calc Q = Q.take ia ++ Q.drop ia := (List.take_append_drop ia Q).symm
          _ = Q.take ia ++ (qA :: qC :: Q.drop (ia + 2)) := by rw [hd0, hd1, ← hgA, ← hgC]
          _ = Q.take ia ++ [qA, qC] ++ Q.drop (ia + 2) := by simp [List.append_assoc]
      have hV₁_eq : Q.map q64ToR3 = L₁ ++ [A, C] ++ L₂ := by
        conv_lhs => rw [hQ_split]
        simp [L₁, L₂, A, C, List.map_append]
      have hV₂_eq : (applyMoveQ64 Q mv).map q64ToR3 = L₁ ++ [A, B, C] ++ L₂ := by
        dsimp [applyMoveQ64, L₁, L₂, A, B, C, ia, qB, qA, qC]
        simp [List.map_append]
      have hL₁_len : 1 ≤ L₁.length := by
        dsimp [L₁]; rw [List.length_map, List.length_take_of_le (by omega)]; exact hia1
      have hNonCol : ¬ Collinear ℝ ({A, B, C} : Set R3) :=
        hNonCol_of_cross qA qB qC (bne_iff_ne.mp hCrB)
      have hTriAvoid : Disjoint (convexHull ℝ ({A, B, C} : Set R3)) frame8AvoidEnv3 := by
        have hSub : convexHull ℝ ({A, B, C} : Set R3) ⊆
            listHull 65536 [z3Scale 1024 qA, z3Scale 1024 qB, z3Scale 1024 qC] := by
          apply convexHull_mono
          rintro x (rfl | rfl | rfl)
          · dsimp only [A]; rw [hQ64_to_65536]; exact ⟨_, by simp, rfl⟩
          · dsimp only [B]; rw [hQ64_to_65536]; exact ⟨_, by simp, rfl⟩
          · dsimp only [C]; rw [hQ64_to_65536]; exact ⟨_, by simp, rfl⟩
        exact Disjoint.mono_left hSub (hAvoidEnv65536_sound _ hEnvB)
      have hEmpty : plPolyImage (Q.map q64ToR3) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
        rw [(pl_curve_iff_segment_simple (Q.map q64ToR3) hSimpQ.1).1]
        apply Set.Subset.antisymm
        · rintro x ⟨hxU, hxTri⟩
          rcases Set.mem_iUnion.mp hxU with ⟨j, hxSeg⟩
          have hjQ : j.val < n := by simpa [n] using j.isLt
          have hmod_j : (j.val + 1) % (Q.map q64ToR3).length = (j.val + 1) % n :=
            congrArg ((j.val + 1) % ·) (List.length_map _)
          rw [hMapVert_getD, hMapVert_getD, hmod_j] at hxSeg
          by_cases hj_ia : j.val = ia
          · rw [hj_ia, Nat.mod_eq_of_lt hia_lt] at hxSeg
            exact hxSeg
          · by_cases hj_prev : j.val = ia - 1
            · have hmod : (j.val + 1) % n = ia := by
                have heq : j.val + 1 = ia := by omega
                rw [heq]; exact Nat.mod_eq_of_lt (by omega)
              rw [hmod, hj_prev] at hxSeg
              rcases List.any_eq_true.mp hPrevB with ⟨w, _, hwB⟩
              obtain ⟨hw1, hw2, hw3⟩ := of_decide_eq_true hwB
              have hTriGe : ∀ y ∈ ({A, B, C} : Set R3), linForm w A ≤ linForm w y := by
                rintro y (rfl | rfl | rfl)
                · exact le_rfl
                · dsimp only [A, B]
                  rw [hQ64_eq_scale, hQ64_eq_scale, hLinForm_scale, hLinForm_scale]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hw2) (by norm_num)
                · dsimp only [A, C]
                  rw [hQ64_eq_scale, hQ64_eq_scale, hLinForm_scale, hLinForm_scale]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hw3) (by norm_num)
              have hxA : x = A := hRayPinch_sound w qPrev qA {A, B, C} hw1 hTriGe x hxSeg hxTri
              rw [hxA]
              exact left_mem_segment ℝ A C
            · by_cases hj_next : j.val = ia + 1
              · have hmod : (j.val + 1) % n = (ia + 2) % n := by rw [hj_next]
                rw [hmod, hj_next, segment_symm] at hxSeg
                rcases List.any_eq_true.mp hNextB with ⟨w, _, hwB⟩
                obtain ⟨hw1, hw2, hw3⟩ := of_decide_eq_true hwB
                have hTriGe : ∀ y ∈ ({A, B, C} : Set R3), linForm w C ≤ linForm w y := by
                  rintro y (rfl | rfl | rfl)
                  · dsimp only [A, C]
                    rw [hQ64_eq_scale, hQ64_eq_scale, hLinForm_scale, hLinForm_scale]
                    exact div_le_div_of_nonneg_right (by exact_mod_cast hw2) (by norm_num)
                  · dsimp only [B, C]
                    rw [hQ64_eq_scale, hQ64_eq_scale, hLinForm_scale, hLinForm_scale]
                    exact div_le_div_of_nonneg_right (by exact_mod_cast hw3) (by norm_num)
                  · exact le_rfl
                have hxC : x = C := hRayPinch_sound w qNext qC {A, B, C} hw1 hTriGe x hxSeg hxTri
                rw [hxC]
                exact right_mem_segment ℝ A C
              · let eJ := [Q.getD j.val (0, 0, 0), Q.getD ((j.val + 1) % n) (0, 0, 0)]
                let qEdges := (List.range n).map (fun m =>
                  (m, [Q.getD m (0, 0, 0), Q.getD ((m + 1) % n) (0, 0, 0)]))
                have hMemJ : (j.val, eJ) ∈ qEdges := List.mem_map_of_mem (List.mem_range.mpr hjQ)
                have hRow := List.all_eq_true.mp hEdgesB (j.val, eJ) hMemJ
                have hSep : sepByBank cov7 eJ [qA, qB, qC] = true := by
                  rcases Bool.or_eq_true_iff.mp hRow with h123 | hS
                  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
                    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                      · exact absurd (beq_iff_eq.mp h1) hj_prev
                      · exact absurd (beq_iff_eq.mp h2) hj_ia
                    · exact absurd (beq_iff_eq.mp h3) hj_next
                  · exact hS
                have hSegSub : x ∈ listHull 64 eJ := by
                  have hSeg0 : x ∈ segment ℝ ((Q.map q64ToR3)[j.val]'j.isLt)
                      ((Q.map q64ToR3)[(j.val + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
                    rwa [hMapVert_getD, hMapVert_getD, hmod_j]
                  exact hEdge_sub_hull64 Q hn3 j hSeg0
                have hTriSub : x ∈ listHull 64 [qA, qB, qC] := by
                  refine convexHull_mono ?_ hxTri
                  rintro y (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
                exact False.elim (Set.disjoint_left.mp
                  (hSepSound 64 (by norm_num) cov7 eJ [qA, qB, qC] hSep) hSegSub hTriSub)
        · intro x hxAC
          refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hxAC⟩
          have hia_fin : ia < (Q.map q64ToR3).length := by rw [List.length_map]; omega
          refine Set.mem_iUnion.mpr ⟨⟨ia, hia_fin⟩, ?_⟩
          have hmod_ia : (ia + 1) % (Q.map q64ToR3).length = ia + 1 := by
            rw [List.length_map]; exact Nat.mod_eq_of_lt hia_lt
          change x ∈ segment ℝ ((Q.map q64ToR3)[ia]'hia_fin)
            ((Q.map q64ToR3)[(ia + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hia_fin)))
          rw [hMapVert_getD, hMapVert_getD, hmod_ia]
          exact hxAC
      rw [hV₁_eq] at hSimpQ hDisjQ hEmpty ⊢
      rw [hV₂_eq]
      exact hStepExpand L₁ L₂ A B C hL₁_len hSimpQ hDisjQ hNonCol hEmpty hTriAvoid

    have hFoldChain_sound : ∀ (mvs : List (ℕ × (ℤ × ℤ × ℤ))) (Q₀ : List (ℤ × ℤ × ℤ)) (ok₀ : Bool),
        (mvs.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
          (acc.1 && certifyMoveQ64 greenAllPts acc.2 mv, applyMoveQ64 acc.2 mv)) (ok₀, Q₀)).1 = true →
        IsSimplePoly (Q₀.map q64ToR3) →
        Disjoint (plPolyImage (Q₀.map q64ToR3)) frame8AvoidEnv3 →
        Relation.ReflTransGen (AvoidPLStep frame8AvoidEnv3)
          (Q₀.map q64ToR3) ((mvs.foldl applyMoveQ64 Q₀).map q64ToR3) := by
      intro mvs
      induction mvs with
      | nil =>
        intro Q₀ _ _ _ _
        exact Relation.ReflTransGen.refl
      | cons mv rest ih =>
        intro Q₀ ok₀ hFold hSimp₀ hDisj₀
        dsimp [List.foldl] at hFold ⊢
        have hFirstTrue : (ok₀ && certifyMoveQ64 greenAllPts Q₀ mv) = true := by
          by_contra hFalse
          have hEqF : (ok₀ && certifyMoveQ64 greenAllPts Q₀ mv) = false :=
            Bool.eq_false_iff.mpr hFalse
          rw [hEqF] at hFold
          have hAllFalse : ∀ (ms : List (ℕ × (ℤ × ℤ × ℤ))) (Q : List (ℤ × ℤ × ℤ)),
              (ms.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) m =>
                (acc.1 && certifyMoveQ64 greenAllPts acc.2 m, applyMoveQ64 acc.2 m)) (false, Q)).1 = false := by
            intro ms
            induction ms with
            | nil => intro _; rfl
            | cons m ms' ih' => intro Q; exact ih' (applyMoveQ64 Q m)
          rw [hAllFalse] at hFold
          cases hFold
        have hCert : certifyMoveQ64 greenAllPts Q₀ mv = true := (Bool.and_eq_true_iff.mp hFirstTrue).2
        obtain ⟨hSimp₁, hDisj₁, hStep⟩ := hCertMove_sound Q₀ mv hSimp₀ hDisj₀ hCert
        exact Relation.ReflTransGen.head hStep (ih (applyMoveQ64 Q₀ mv) _ hFold hSimp₁ hDisj₁)

    let srcAvoidPieces : List (List (ℤ × ℤ × ℤ)) :=
      (List.range 9).map (edgePts65536 frame8BlueQ64) ++
      ((List.range 9).map (cornerPts65536 frame8BlueQ64) ++
       (List.range 28).map (cornerPts65536 b8PrepQ64))
    have hAvoidEndpoints_cert :
        (let gAll := greenAllPts
         srcAvoidPieces.all (fun S =>
           avoidTorus65536 S && gAll.all (fun G => sepByBank cov7 S G))) = true := by
      dsimp only [srcAvoidPieces, greenAllPts, edgePts65536, cornerPts65536, avoidTorus65536,
        sepByBank, sepOneDir, cov7, z3Add, z3Scale, z3Dot]
      decide
    have hLenB8_Q : frame8BlueQ64.length = 9 := by decide
    have hLenB8 : frame8BlueVerts.length = 9 := by
      change (frame8BlueQ64.map q64ToR3).length = 9; rw [List.length_map, hLenB8_Q]
    have hLenPrep_Q : b8PrepQ64.length = 28 := by decide
    have hLenPrep : b8PrepVerts.length = 28 := by
      change (b8PrepQ64.map q64ToR3).length = 28; rw [List.length_map, hLenPrep_Q]

    have hDisj8_env : Disjoint (plPolyImage frame8BlueVerts) frame8AvoidEnv3 := by
      rw [(pl_curve_iff_segment_simple frame8BlueVerts hSimp8.1).1]
      unfold plEdgeUnion
      refine Set.disjoint_iUnion_left.mpr (fun i => ?_)
      have hi9 : i.val < 9 := by omega
      have hMem : edgePts65536 frame8BlueQ64 i.val ∈ srcAvoidPieces :=
        List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_range.mpr hi9)))
      have hRow := List.all_eq_true.mp hAvoidEndpoints_cert _ hMem
      exact Disjoint.mono_left (hEdge_sub_hull65536 frame8BlueQ64 (by omega) i)
        (hAvoidEnv65536_sound _ hRow)
    have hCorner8_env : ∀ k : Fin frame8BlueVerts.length,
        Disjoint (cornerTri frame8BlueVerts (1 / 1024 : ℝ) k) frame8AvoidEnv3 := by
      intro k
      have hk9 : k.val < 9 := by omega
      have hMem : cornerPts65536 frame8BlueQ64 k.val ∈ srcAvoidPieces :=
        List.mem_append.mpr (Or.inr (List.mem_append.mpr
          (Or.inl (List.mem_map_of_mem (List.mem_range.mpr hk9)))))
      have hRow := List.all_eq_true.mp hAvoidEndpoints_cert _ hMem
      exact Disjoint.mono_left (hCorner_sub_hull65536 frame8BlueQ64 (by omega) k)
        (hAvoidEnv65536_sound _ hRow)
    have hCornerPrep_env : ∀ k : Fin b8PrepVerts.length,
        Disjoint (cornerTri b8PrepVerts (1 / 1024 : ℝ) k) frame8AvoidEnv3 := by
      intro k
      have hk28 : k.val < 28 := by omega
      have hMem : cornerPts65536 b8PrepQ64 k.val ∈ srcAvoidPieces :=
        List.mem_append.mpr (Or.inr (List.mem_append.mpr
          (Or.inr (List.mem_map_of_mem (List.mem_range.mpr hk28)))))
      have hRow := List.all_eq_true.mp hAvoidEndpoints_cert _ hMem
      exact Disjoint.mono_left (hCorner_sub_hull65536 b8PrepQ64 (by omega) k)
        (hAvoidEnv65536_sound _ hRow)

    let prepMoves19 : List (ℕ × (ℤ × ℤ × ℤ)) :=
      [(7, (-36, -16, 16)),
       (8, (-50, 13, 16)),  (8, (-48, 12, 8)),
       (9, (-41, 32, 16)),  (9, (-39, 30, 8)),
       (10, (-25, 45, 16)), (10, (-24, 43, 8)),
       (11, (-6, 52, 16)),  (11, (-6, 50, 8)),
       (12, (15, 50, 16)),  (12, (14, 48, 8)),
       (13, (33, 40, 16)),  (13, (31, 38, 8)),
       (14, (46, 24, 16)),  (14, (44, 22, 8)),
       (15, (52, 5, 16)),   (15, (44, 2, 8)),
       (16, (46, -2, 12)),  (16, (44, -2, 8))]
    have hMoves19_cert :
        (prepMoves19.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
          (acc.1 && certifyMoveQ64 greenAllPts acc.2 mv, applyMoveQ64 acc.2 mv))
          (true, frame8BlueQ64)).1 = true := by
      dsimp only [prepMoves19, greenAllPts, certifyMoveQ64, applyMoveQ64,
        edgePts65536, cornerPts65536, avoidTorus65536, sepByBank, sepOneDir,
        cov7, cov14, z3Add, z3Sub, z3Scale, z3Neg, z3Dot, z3Cross]
      decide
    have hMoves19_end : prepMoves19.foldl applyMoveQ64 frame8BlueQ64 = b8PrepQ64 := by
      dsimp only [prepMoves19, applyMoveQ64]
      decide
    have hExpandChain_env :
        Relation.ReflTransGen (AvoidPLStep frame8AvoidEnv3) frame8BlueVerts b8PrepVerts := by
      have hChain := hFoldChain_sound prepMoves19 frame8BlueQ64 true hMoves19_cert hSimp8 hDisj8_env
      rwa [hMoves19_end] at hChain
    exact ⟨hDisj8_env, hCorner8_env, hCornerPrep_env, hExpandChain_env⟩
  rcases hStepDE with ⟨hDisj8_env, hCorner8_env, hCornerPrep_env, hExpandChain_env⟩

  
  
  
  refine ⟨hSimpPrep, hValidPrep, ?_⟩
  intro hAvoidIso B₈ G₈ B₈_prep hChk8 hB_prep
  let avoid_B : Set R3 := rbgTorus3 ∪ Set.range G₈.curve
  have hClosed_torus : IsClosed rbgTorus3 := by
    have hc : ∀ i : Fin 3, Continuous (fun x : R3 => x i) := fun i => PiLp.continuous_apply 2 _ i
    have hr2 : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((hc 0).pow 2).add ((hc 1).pow 2)
    exact (isClosed_le continuous_const hr2).inter
      ((isClosed_le hr2 continuous_const).inter (isClosed_le (hc 2).abs continuous_const))
  have hRangeG8 : Set.range G₈.curve = G₈.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
    apply Set.Subset.antisymm
    · rintro y ⟨θ, rfl⟩
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hPer : Function.Periodic G₈.curve (2 * Real.pi) := G₈.periodic
      refine ⟨θ₀, ?_, hPer.sub_int_mul_eq k⟩
      constructor
      · have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp (Int.floor_le _)
        linarith
      · have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
        linarith
    · rintro y ⟨θ, _, rfl⟩
      exact ⟨θ, rfl⟩
  have hClosed_G8 : IsClosed (Set.range G₈.curve) := by
    rw [hRangeG8]
    exact (isCompact_Icc.image G₈.smooth.continuous).isClosed
  have hClosed_avoid : IsClosed avoid_B := hClosed_torus.union hClosed_G8

  have hSub_env : avoid_B ⊆ frame8AvoidEnv3 := by
    have hG8_sub : Set.range G₈.curve ⊆
        plPolyImage frame8GreenVerts ∪
          ⋃ j : Fin frame8GreenVerts.length, cornerTri frame8GreenVerts (1 / 1024 : ℝ) j := by
      rw [hChk8.2]
      exact corner_round_avoidance_and_radius_tools.1 frame8GreenVerts (1 / 1024 : ℝ)
        hLenG8_V3 (by norm_num) (by norm_num)
    exact Set.union_subset_union_right rbgTorus3 hG8_sub

  have hDisj8 : Disjoint (plPolyImage frame8BlueVerts) avoid_B :=
    Disjoint.mono_right hSub_env hDisj8_env
  have hCorner8 : ∀ k : Fin frame8BlueVerts.length,
      Disjoint (cornerTri frame8BlueVerts (1 / 1024 : ℝ) k) avoid_B :=
    fun k => Disjoint.mono_right hSub_env (hCorner8_env k)
  have hCornerPrep : ∀ k : Fin b8PrepVerts.length,
      Disjoint (cornerTri b8PrepVerts (1 / 1024 : ℝ) k) avoid_B :=
    fun k => Disjoint.mono_right hSub_env (hCornerPrep_env k)

  have hStep_mono : ∀ {U₁ U₂ : List R3},
      AvoidPLStep frame8AvoidEnv3 U₁ U₂ → AvoidPLStep avoid_B U₁ U₂ := by
    rintro U₁ U₂ ⟨hs1, hs2, hd1, hd2, hkind⟩
    refine ⟨hs1, hs2, Disjoint.mono_right hSub_env hd1, Disjoint.mono_right hSub_env hd2, ?_⟩
    rcases hkind with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · rcases h5 with ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, hdt⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, Disjoint.mono_right hSub_env hdt⟩))))
    · rcases h6 with ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, hdt⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, Disjoint.mono_right hSub_env hdt⟩))))

  have hChain_mono : ∀ {U₁ U₂ : List R3},
      Relation.ReflTransGen (AvoidPLStep frame8AvoidEnv3) U₁ U₂ →
      Relation.ReflTransGen (AvoidPLStep avoid_B) U₁ U₂ := by
    intro U₁ U₂ hRel
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih => exact Relation.ReflTransGen.tail ih (hStep_mono hStep)
  have hChain_avoid : Relation.ReflTransGen (AvoidPLStep avoid_B) frame8BlueVerts b8PrepVerts :=
    hChain_mono hExpandChain_env

  let P₁ : PLKnot := ⟨frame8BlueVerts, hSimp8.1⟩
  let P₂ : PLKnot := ⟨b8PrepVerts, hSimpPrep.1⟩
  have hSimpP₁ : P₁.IsSimple := fun s t hs ht hEq => hSimp8.2 s hs t ht hEq
  have hSimpP₂ : P₂.IsSimple := fun s t hs ht hEq => hSimpPrep.2 s hs t ht hEq
  obtain ⟨Ψ, hFix, hImgB⟩ :=
    hAvoidIso avoid_B hClosed_avoid P₁ P₂ hSimpP₁ hSimpP₂ hDisj8 hChain_avoid
      (1 / 1024 : ℝ) (1 / 1024 : ℝ) hValid8 hValidPrep hCorner8 hCornerPrep
      B₈ B₈_prep hChk8.1 hB_prep

  have hFix_torus : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x :=
    fun t ht x hx => hFix t ht x (Or.inl hx)
  have hImgG : Ψ.H 1 '' Set.range G₈.curve = Set.range G₈.curve := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hFix 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]
      exact hx
    · intro x hx
      exact ⟨x, hx, hFix 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)⟩
  exact RBGAnnulusStep.isotopy B₈ (-2) G₈ 0 B₈_prep G₈ Ψ hFix_torus hImgB hImgG


theorem b8prep_to_subdiv_and_rin_linking (hAvoidIso : AvoidPLChainIsoProp)
    (hGauss : RBGGaussHomotopyInv)
    (B₈_prep G₈ B_after : Knot)
    (hSimp_prep : IsSimplePoly b8PrepVerts)
    (hValid_prep : ValidRoundingRadius b8PrepVerts (1 / 1024 : ℝ))
    (hSimp_after : IsSimplePoly b8AfterSlideVerts)
    (hValid_after : ValidRoundingRadius b8AfterSlideVerts (1 / 1024 : ℝ))
    (hB_prep : B₈_prep.curve = smoothCornerRound b8PrepVerts (1 / 1024 : ℝ))
    (hG8 : G₈.curve = smoothCornerRound frame8GreenVerts (1 / 1024 : ℝ))
    (hB_after : B_after.curve = smoothCornerRound b8AfterSlideVerts (1 / 1024 : ℝ)) :
    ∃ (B_sub R_in : Knot),
      IsSimplePoly slide2SubdivVerts ∧
      ValidRoundingRadius slide2SubdivVerts (1 / 1024 : ℝ) ∧
      B_sub.curve = smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) ∧
      IsInnerRLongitude R_in ∧
      RBGAnnulusStep B₈_prep (-2) G₈ 0 B_sub (-2) G₈ 0 ∧
      Disjoint (Set.range B_sub.curve) rInTorus3 ∧
      Disjoint (Set.range G₈.curve) rInTorus3 ∧
      Disjoint (Set.range B_sub.curve) (rbgTorus3 ∪ Set.range G₈.curve) ∧
      Disjoint (Set.range B_after.curve) (rbgTorus3 ∪ Set.range G₈.curve) ∧
      Disjoint slide2SafeShell (rbgTorus3 ∪ Set.range G₈.curve) ∧
      gaussLinking B_sub.curve R_in.curve = 1 :=
by
  
  
  
  have hStage1 : IsSimplePoly slide2SubdivVerts ∧
      plPolyImage slide2SubdivVerts = plPolyImage b8PrepVerts ∧
      ∀ (avoid : Set R3), Disjoint (plPolyImage b8PrepVerts) avoid →
        Relation.ReflTransGen (AvoidPLStep avoid) b8PrepVerts slide2SubdivVerts := by
    have hHeadSubdiv : ∀ (A C : R3) (R : List R3),
        IsSimplePoly (A :: C :: R) →
        let M : R3 := (1 / 2 : ℝ) • (A + C)
        IsSimplePoly (A :: M :: C :: R) ∧
        plPolyImage (A :: M :: C :: R) = plPolyImage (A :: C :: R) := by
      intro A C R hSimpV
      dsimp only
      set M : R3 := (1 / 2 : ℝ) • (A + C)
      set V : List R3 := A :: C :: R
      set W : List R3 := A :: M :: C :: R
      have hVlen : V.length = R.length + 2 := by simp [V]
      have hWlen : W.length = R.length + 3 := by simp [W]
      have hLenV : 3 ≤ V.length := hSimpV.1
      have hLenR : 1 ≤ R.length := by omega
      have hLenW : 3 ≤ W.length := by omega
      have hW_get : ∀ (k : ℕ) (hk : k + 2 < W.length),
          W[k + 2]'hk = V[k + 1]'(by omega) := by
        intro k hk
        simp [W, V]
      have hPlV := pl_curve_iff_segment_simple V hLenV
      have hPlW := pl_curve_iff_segment_simple W hLenW
      have hSegV : SegmentSimple V := hPlV.2.1.mp hSimpV
      rcases hSegV with ⟨_, hNeV, hAdjV, hDisjV⟩
      have hAC : A ≠ C := by
        have h0 := hNeV ⟨0, by omega⟩
        have hmod : (0 + 1) % V.length = 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only at h0
        simp only [hmod] at h0
        exact h0
      have hSub_ne : A - C ≠ 0 := sub_ne_zero.mpr hAC
      have hM_mem : M ∈ segment ℝ A C := by
        rw [segment_eq_image ℝ A C]
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp [M]
        module
      have hSegAM_sub : segment ℝ A M ⊆ segment ℝ A C :=
        (convex_segment A C).segment_subset (left_mem_segment ℝ A C) hM_mem
      have hSegMC_sub : segment ℝ M C ⊆ segment ℝ A C :=
        (convex_segment A C).segment_subset hM_mem (right_mem_segment ℝ A C)
      have hSegSplit : segment ℝ A M ∪ segment ℝ M C = segment ℝ A C := by
        apply Set.Subset.antisymm (Set.union_subset hSegAM_sub hSegMC_sub)
        intro x hx
        rw [segment_eq_image ℝ A C] at hx
        rcases hx with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        by_cases hα : α ≤ 1 / 2
        · left
          rw [segment_eq_image ℝ A M]
          refine ⟨2 * α, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [M]
          module
        · right
          rw [segment_eq_image ℝ M C]
          refine ⟨2 * α - 1, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [M]
          module
      have hEdgeW_eq : ∀ (i : Fin W.length) (hi : 2 ≤ i.val),
          segment ℝ (W[i.val]'i.isLt)
            (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          segment ℝ (V[i.val - 1]'(by have := i.isLt; omega))
            (V[(i.val - 1 + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
        intro i hi
        have hi_lt : i.val < W.length := i.isLt
        have h1 : W[i.val]'i.isLt = V[i.val - 1]'(by omega) := by
          obtain ⟨k, hk⟩ : ∃ k, i.val = k + 2 := ⟨i.val - 2, by omega⟩
          simp only [hk, show k + 2 - 1 = k + 1 from rfl]
          exact hW_get k (by omega)
        have h2 : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            V[(i.val - 1 + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
          by_cases hlt : i.val + 1 < W.length
          · have hmW : (i.val + 1) % W.length = (i.val - 1) + 2 := by
              rw [Nat.mod_eq_of_lt hlt]; omega
            have hmV : (i.val - 1 + 1) % V.length = (i.val - 1) + 1 := by
              rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt (by omega)]
            simp only [hmW, hmV]
            exact hW_get (i.val - 1) (by omega)
          · have heqW : i.val + 1 = W.length := by omega
            have hmW : (i.val + 1) % W.length = 0 := by rw [heqW, Nat.mod_self]
            have hmV : (i.val - 1 + 1) % V.length = 0 := by
              rw [show i.val - 1 + 1 = V.length by omega, Nat.mod_self]
            simp only [hmW, hmV]
            rfl
        rw [h1, h2]
      have hEdgeW0 : segment ℝ (W[0]'(by omega))
          (W[(0 + 1) % W.length]'(Nat.mod_lt _ (by omega))) = segment ℝ A M := by
        have hm : (0 + 1) % W.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm]; rfl
      have hEdgeW1 : segment ℝ (W[1]'(by omega))
          (W[(1 + 1) % W.length]'(Nat.mod_lt _ (by omega))) = segment ℝ M C := by
        have hm : (1 + 1) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [hm]; rfl
      have hEdgeV0 : segment ℝ (V[0]'(by omega))
          (V[(0 + 1) % V.length]'(Nat.mod_lt _ (by omega))) = segment ℝ A C := by
        have hm : (0 + 1) % V.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm]; rfl
      have hImgEq : plPolyImage W = plPolyImage V := by
        rw [hPlW.1, hPlV.1]
        ext x
        simp only [plEdgeUnion, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hx⟩
          have hi_lt : i.val < W.length := i.isLt
          by_cases hi0 : i.val = 0
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi_eq, hEdgeW0] at hx
            rw [hEdgeV0]
            exact hSegAM_sub hx
          · by_cases hi1 : i.val = 1
            · refine ⟨⟨0, by omega⟩, ?_⟩
              have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
              rw [hi_eq, hEdgeW1] at hx
              rw [hEdgeV0]
              exact hSegMC_sub hx
            · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
              rwa [hEdgeW_eq i (by omega)] at hx
        · rintro ⟨j, hx⟩
          have hj_lt : j.val < V.length := j.isLt
          by_cases hj0 : j.val = 0
          · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj_eq, hEdgeV0, ← hSegSplit] at hx
            rcases hx with hxAM | hxMC
            · exact ⟨⟨0, by omega⟩, by rwa [hEdgeW0]⟩
            · exact ⟨⟨1, by omega⟩, by rwa [hEdgeW1]⟩
          · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
            have hge2 : 2 ≤ j.val + 1 := by omega
            rw [hEdgeW_eq ⟨j.val + 1, by omega⟩ hge2]
            simpa using hx
      have hAM_ne : A ≠ M := by
        intro hEq
        have hzero : (1 / 2 : ℝ) • (A - C) = 0 := by
          calc (1 / 2 : ℝ) • (A - C) = A - (1 / 2 : ℝ) • (A + C) := by module
            _ = A - M := rfl
            _ = 0 := by rw [← hEq, sub_self]
        rcases smul_eq_zero.mp hzero with hnum | hsub
        · norm_num at hnum
        · exact hSub_ne hsub
      have hMC_ne : M ≠ C := by
        intro hEq
        have hzero : (1 / 2 : ℝ) • (A - C) = 0 := by
          calc (1 / 2 : ℝ) • (A - C) = (1 / 2 : ℝ) • (A + C) - C := by module
            _ = M - C := rfl
            _ = 0 := by rw [hEq, sub_self]
        rcases smul_eq_zero.mp hzero with hnum | hsub
        · norm_num at hnum
        · exact hSub_ne hsub
      have hNotC_in_AM : C ∉ segment ℝ A M := by
        rw [segment_eq_image ℝ A M]
        rintro ⟨α, ⟨hα0, hα1⟩, hEq⟩
        dsimp only at hEq
        have hzero : (1 - α / 2) • (A - C) = 0 := by
          calc (1 - α / 2) • (A - C) = ((1 - α) • A + α • M) - C := by dsimp [M]; module
            _ = C - C := by rw [hEq]
            _ = 0 := sub_self C
        rcases smul_eq_zero.mp hzero with hsc | hsub
        · linarith
        · exact hSub_ne hsub
      have hNotA_in_MC : A ∉ segment ℝ M C := by
        rw [segment_eq_image ℝ M C]
        rintro ⟨α, ⟨hα0, hα1⟩, hEq⟩
        dsimp only at hEq
        have hzero : ((1 + α) / 2) • (A - C) = 0 := by
          calc ((1 + α) / 2) • (A - C) = A - ((1 - α) • M + α • C) := by dsimp [M]; module
            _ = A - A := by rw [hEq]
            _ = 0 := sub_self A
        rcases smul_eq_zero.mp hzero with hsc | hsub
        · linarith
        · exact hSub_ne hsub
      have hSegW : SegmentSimple W := by
        refine ⟨hLenW, ?_, ?_, ?_⟩
        · intro i
          have hi_lt : i.val < W.length := i.isLt
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            have hm : (0 + 1) % W.length = 1 := Nat.mod_eq_of_lt (by omega)
            rw [hi_eq]; dsimp only; simp only [hm]; exact hAM_ne
          · by_cases hi1 : i.val = 1
            · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
              have hm : (1 + 1) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
              rw [hi_eq]; dsimp only; simp only [hm]; exact hMC_ne
            · intro hEq
              have hSegEq := hEdgeW_eq i (by omega)
              rw [hEq, segment_same] at hSegEq
              have hNe := hNeV ⟨i.val - 1, by omega⟩
              apply hNe
              have hmem := right_mem_segment ℝ
                (V[i.val - 1]'(by omega))
                (V[(i.val - 1 + 1) % V.length]'(Nat.mod_lt _ (by omega)))
              rw [← hSegEq, Set.mem_singleton_iff] at hmem
              have hmemL := left_mem_segment ℝ
                (V[i.val - 1]'(by omega))
                (V[(i.val - 1 + 1) % V.length]'(Nat.mod_lt _ (by omega)))
              rw [← hSegEq, Set.mem_singleton_iff] at hmemL
              exact hmemL.trans hmem.symm
        · intro i x hx
          have hi_lt : i.val < W.length := i.isLt
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            have hm1 : (0 + 1) % W.length = 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (0 + 2) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
            rw [hi_eq] at hx ⊢
            dsimp only at hx ⊢
            simp only [hm1, hm2] at hx ⊢
            change x ∈ segment ℝ A M ∧ x ∈ segment ℝ M C at hx
            change x ∈ ({M} : Set R3)
            rcases hx with ⟨hxAM, hxMC⟩
            rw [segment_eq_image ℝ A M] at hxAM
            rw [segment_eq_image ℝ M C] at hxMC
            rcases hxAM with ⟨α, ⟨hα0, hα1⟩, rfl⟩
            rcases hxMC with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
            dsimp only at hEq ⊢
            have hzero : ((1 - α + β) / 2) • (A - C) = 0 := by
              calc ((1 - α + β) / 2) • (A - C) =
                  ((1 - α) • A + α • M) - ((1 - β) • M + β • C) := by dsimp [M]; module
                _ = 0 := sub_eq_zero.mpr hEq.symm
            rcases smul_eq_zero.mp hzero with hsc | hsub
            · have hα_eq : α = 1 := by linarith
              subst hα_eq
              simp
            · exact False.elim (hSub_ne hsub)
          · by_cases hi1 : i.val = 1
            · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
              have hm1 : (1 + 1) % W.length = 2 := Nat.mod_eq_of_lt (by omega)
              let i2 : Fin W.length := ⟨2, by omega⟩
              have he2 : segment ℝ (W[2]'(by omega))
                  (W[(1 + 2) % W.length]'(Nat.mod_lt _ (by omega))) =
                  segment ℝ (V[1]'(by omega))
                    (V[(0 + 2) % V.length]'(Nat.mod_lt _ (by omega))) :=
                hEdgeW_eq i2 le_rfl
              rw [hi_eq] at hx ⊢
              dsimp only at hx ⊢
              simp only [hm1] at hx ⊢
              have hx1 : x ∈ segment ℝ M C := hx.1
              have hx2 : x ∈ segment ℝ (V[1]'(by omega))
                  (V[(0 + 2) % V.length]'(Nat.mod_lt _ (by omega))) := by
                rw [← he2]; exact hx.2
              have hSub0 := hAdjV ⟨0, by omega⟩
              dsimp only at hSub0
              have hmV1 : (0 + 1) % V.length = 1 := Nat.mod_eq_of_lt (by omega)
              have hxV0 : x ∈ segment ℝ (V[0]'(by omega)) (V[(0 + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
                rw [hEdgeV0]; exact hSegMC_sub hx1
              simp only [hmV1] at hSub0 hxV0
              exact hSub0 ⟨hxV0, hx2⟩
            · by_cases hiLast : i.val = R.length + 2
              · have hm1 : (i.val + 1) % W.length = 0 := by
                  rw [show i.val + 1 = W.length by omega, Nat.mod_self]
                have hm2 : (i.val + 2) % W.length = 1 := by
                  rw [show i.val + 2 = 1 + W.length by omega, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                have hx1 : x ∈ segment ℝ (V[R.length + 1]'(by omega))
                    (V[(R.length + 1 + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
                  have htmp := hx.1
                  rw [hEdgeW_eq i (by omega)] at htmp
                  simpa [hiLast, show R.length + 2 - 1 = R.length + 1 by omega] using htmp
                have hx2 : x ∈ segment ℝ A M := by
                  have htmp := hx.2
                  simp only [hm1, hm2] at htmp
                  exact htmp
                have hSubLast := hAdjV ⟨R.length + 1, by omega⟩
                dsimp only at hSubLast
                have hmV1 : (R.length + 1 + 1) % V.length = 0 := by
                  rw [show R.length + 1 + 1 = V.length by omega, Nat.mod_self]
                have hmV2 : (R.length + 1 + 2) % V.length = 1 := by
                  rw [show R.length + 1 + 2 = 1 + V.length by omega, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                have hx2V : x ∈ segment ℝ (V[(R.length + 1 + 1) % V.length]'(Nat.mod_lt _ (by omega)))
                    (V[(R.length + 1 + 2) % V.length]'(Nat.mod_lt _ (by omega))) := by
                  simp only [hmV1, hmV2]
                  exact hSegAM_sub hx2
                have hIn := hSubLast ⟨hx1, hx2V⟩
                simp only [hmV1] at hIn
                simp only [hm1]
                exact hIn
              · have hltW : i.val + 1 < W.length := by omega
                have hm1 : (i.val + 1) % W.length = i.val + 1 := Nat.mod_eq_of_lt hltW
                let iNext : Fin W.length := ⟨i.val + 1, hltW⟩
                have he1 := hEdgeW_eq i (by omega)
                have he2 : segment ℝ (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)))
                    (W[(i.val + 2) % W.length]'(Nat.mod_lt _ (by omega))) =
                    segment ℝ (V[i.val]'(by omega))
                      (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
                  have htmp := hEdgeW_eq iNext (by dsimp [iNext]; omega)
                  simpa [iNext, hm1, Nat.add_assoc] using htmp
                have hmV1 : (i.val - 1 + 1) % V.length = i.val := by
                  rw [show i.val - 1 + 1 = i.val by omega]
                  exact Nat.mod_eq_of_lt (by omega)
                have hmV2 : (i.val - 1 + 2) % V.length = (i.val + 1) % V.length := by
                  rw [show i.val - 1 + 2 = i.val + 1 by omega]
                have hSubMid := hAdjV ⟨i.val - 1, by omega⟩
                dsimp only at hSubMid
                have hx2_mid : x ∈ segment ℝ (V[(i.val - 1 + 1) % V.length]'(Nat.mod_lt _ (by omega)))
                    (V[(i.val - 1 + 2) % V.length]'(Nat.mod_lt _ (by omega))) := by
                  simp only [hmV1, hmV2]
                  exact he2 ▸ hx.2
                have hIn := hSubMid ⟨he1 ▸ hx.1, hx2_mid⟩
                simp only [hmV1] at hIn
                have hVtxEq : W[i.val + 1]'hltW = V[i.val]'(by omega) := by
                  obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
                  simp only [hk, show k + 1 + 1 = k + 2 from rfl]
                  exact hW_get k (by omega)
                simp only [hm1, hVtxEq]
                exact hIn
        · have hOrd : ∀ (i j : Fin W.length),
              i.val < j.val →
              (i.val + 1) % W.length ≠ j.val →
              (j.val + 1) % W.length ≠ i.val →
              Disjoint
                (segment ℝ (W[i.val]'i.isLt)
                  (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
                (segment ℝ (W[j.val]'j.isLt)
                  (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
            intro i j hij hni hnj
            have hi_lt : i.val < W.length := i.isLt
            have hj_lt : j.val < W.length := j.isLt
            have hij2 : i.val + 1 < j.val := by
              have hm : (i.val + 1) % W.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              omega
            by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
              have hj_not_last : j.val ≠ R.length + 2 := by
                intro hlast
                apply hnj
                rw [hlast, show R.length + 2 + 1 = W.length by omega, Nat.mod_self, hi0]
              rw [hi_eq, hEdgeW0, hEdgeW_eq j (by omega)]
              by_cases hj2 : j.val = 2
              · rw [Set.disjoint_left]
                intro x hxAM hxEj
                have hSub0 := hAdjV ⟨0, by omega⟩
                dsimp only at hSub0
                have hmV1 : (0 + 1) % V.length = 1 := Nat.mod_eq_of_lt (by omega)
                have hxV0 : x ∈ segment ℝ (V[0]'(by omega)) (V[(0 + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
                  rw [hEdgeV0]; exact hSegAM_sub hxAM
                simp only [hmV1] at hSub0 hxV0
                have hxEj' : x ∈ segment ℝ (V[1]'(by omega)) (V[(0 + 2) % V.length]'(Nat.mod_lt _ (by omega))) := by
                  simpa [hj2] using hxEj
                have hxC : x = C := Set.mem_singleton_iff.mp (hSub0 ⟨hxV0, hxEj'⟩)
                exact hNotC_in_AM (hxC ▸ hxAM)
              · apply Disjoint.mono_left hSegAM_sub
                rw [← hEdgeV0]
                apply hDisjV ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩
                · dsimp; omega
                · dsimp
                  rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                · dsimp
                  rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt (by omega)]
                  omega
            · by_cases hi1 : i.val = 1
              · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
                rw [hi_eq, hEdgeW1, hEdgeW_eq j (by omega)]
                by_cases hjLast : j.val = R.length + 2
                · rw [Set.disjoint_left]
                  intro x hxMC hxEj
                  have hSubLast := hAdjV ⟨R.length + 1, by omega⟩
                  dsimp only at hSubLast
                  have hmV1 : (R.length + 1 + 1) % V.length = 0 := by
                    rw [show R.length + 1 + 1 = V.length by omega, Nat.mod_self]
                  have hmV2 : (R.length + 1 + 2) % V.length = 1 := by
                    rw [show R.length + 1 + 2 = 1 + V.length by omega, Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hx2V : x ∈ segment ℝ (V[(R.length + 1 + 1) % V.length]'(Nat.mod_lt _ (by omega)))
                      (V[(R.length + 1 + 2) % V.length]'(Nat.mod_lt _ (by omega))) := by
                    simp only [hmV1, hmV2]
                    exact hSegMC_sub hxMC
                  have hxEj' : x ∈ segment ℝ (V[R.length + 1]'(by omega))
                      (V[(R.length + 1 + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
                    simpa [hjLast] using hxEj
                  have hIn := hSubLast ⟨hxEj', hx2V⟩
                  simp only [hmV1] at hIn
                  have hxA : x = A := Set.mem_singleton_iff.mp hIn
                  exact hNotA_in_MC (hxA ▸ hxMC)
                · apply Disjoint.mono_left hSegMC_sub
                  rw [← hEdgeV0]
                  apply hDisjV ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩
                  · dsimp; omega
                  · dsimp
                    rw [Nat.mod_eq_of_lt (by omega)]
                    omega
                  · dsimp
                    rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt (by omega)]
                    omega
              · rw [hEdgeW_eq i (by omega), hEdgeW_eq j (by omega)]
                apply hDisjV ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
                · dsimp; omega
                · dsimp
                  rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt (by omega)]
                  omega
                · dsimp
                  by_cases hjLast : j.val = R.length + 2
                  · rw [hjLast, show R.length + 2 - 1 + 1 = V.length by omega, Nat.mod_self]
                    omega
                  · rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt (by omega)]
                    omega
          intro i j hij hni hnj
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · exact hOrd i j hlt hni hnj
          · exact False.elim (hij heq)
          · exact (hOrd j i hgt hnj hni).symm
      exact ⟨hPlW.2.1.mpr hSegW, hImgEq⟩
    have hRotChain : ∀ (avoid : Set R3) (k : ℕ) (V : List R3),
        k ≤ V.length → IsSimplePoly V → Disjoint (plPolyImage V) avoid →
        Relation.ReflTransGen (AvoidPLStep avoid) V (V.drop k ++ V.take k) := by
      intro avoid k
      induction k with
      | zero =>
          intro V _ _ _
          simp only [List.drop_zero, List.take_zero, List.append_nil]
          exact Relation.ReflTransGen.refl
      | succ k ih =>
          intro V hk hSimp hDisj
          cases V with
          | nil => simp at hk
          | cons v vs =>
              have hk_vs : k ≤ vs.length := by simp at hk; omega
              have hInv := reindexing_smooth_corner_round_invariance.1 v vs
              have hSimp1 : IsSimplePoly (vs ++ [v]) := hInv.1.mp hSimp
              have hDisj1 : Disjoint (plPolyImage (vs ++ [v])) avoid := by
                rw [← hInv.2.1]; exact hDisj
              have hStep1 : AvoidPLStep avoid (v :: vs) (vs ++ [v]) :=
                ⟨hSimp, hSimp1, hDisj, hDisj1, Or.inl ⟨v, vs, rfl, rfl⟩⟩
              have hRest := ih (vs ++ [v]) (by simp; omega) hSimp1 hDisj1
              have hEqList : (vs ++ [v]).drop k ++ (vs ++ [v]).take k =
                  (v :: vs).drop (k + 1) ++ (v :: vs).take (k + 1) := by
                rw [List.drop_append_of_le_length hk_vs, List.take_append_of_le_length hk_vs]
                simp [List.append_assoc]
              rw [hEqList] at hRest
              exact Relation.ReflTransGen.head hStep1 hRest
    have hSubdivProps : ∀ (V₁ V₂ : List R3),
        IsSimplePoly V₁ → AvoidCollinearSubdiv V₁ V₂ →
        IsSimplePoly V₂ ∧ plPolyImage V₂ = plPolyImage V₁ := by
      intro V₁ V₂ hSimp₁ hSub
      rcases hSub with ⟨L₁, A, C, L₂, rfl, rfl⟩
      set M : R3 := (1 / 2 : ℝ) • (A + C)
      let k₁ : ℕ := L₁.length
      have hk₁ : k₁ ≤ (L₁ ++ [A, C] ++ L₂).length := by simp [k₁]
      have hCyc₁ := (pl_cyclic_and_reverse_delta_equiv (L₁ ++ [A, C] ++ L₂) hSimp₁).2 k₁ hk₁
      have hRot₁ : (L₁ ++ [A, C] ++ L₂).drop k₁ ++ (L₁ ++ [A, C] ++ L₂).take k₁ =
          A :: C :: (L₂ ++ L₁) := by
        simp [k₁, List.append_assoc]
      have hSimp_head : IsSimplePoly (A :: C :: (L₂ ++ L₁)) := by
        rw [← hRot₁]; exact hCyc₁.2.2.1
      have hImg_head : plPolyImage (A :: C :: (L₂ ++ L₁)) = plPolyImage (L₁ ++ [A, C] ++ L₂) := by
        rw [← hRot₁]; exact hCyc₁.2.2.2.1
      obtain ⟨hSimp_subH, hImg_subH⟩ := hHeadSubdiv A C (L₂ ++ L₁) hSimp_head
      let U₂ : List R3 := (A :: M :: C :: L₂) ++ L₁
      have hU₂_eq : U₂ = A :: M :: C :: (L₂ ++ L₁) := by simp [U₂]
      have hSimp_U₂ : IsSimplePoly U₂ := by rw [hU₂_eq]; exact hSimp_subH
      let k₂ : ℕ := (A :: M :: C :: L₂).length
      have hk₂ : k₂ ≤ U₂.length := by simp [U₂, k₂]
      have hCyc₂ := (pl_cyclic_and_reverse_delta_equiv U₂ hSimp_U₂).2 k₂ hk₂
      have hRot₂ : U₂.drop k₂ ++ U₂.take k₂ = L₁ ++ [A, M, C] ++ L₂ := by
        simp [U₂, k₂, List.append_assoc]
      refine ⟨?_, ?_⟩
      · rw [← hRot₂]; exact hCyc₂.2.2.1
      · rw [← hRot₂, hCyc₂.2.2.2.1, hU₂_eq, hImg_subH, hImg_head]
    have hQ64Mid : ∀ (a c m : ℤ × ℤ × ℤ),
        2 * m.1 = a.1 + c.1 → 2 * m.2.1 = a.2.1 + c.2.1 → 2 * m.2.2 = a.2.2 + c.2.2 →
        (1 / 2 : ℝ) • (q64ToR3 a + q64ToR3 c) = q64ToR3 m := by
      intro a c m h0 h1 h2
      have h0r : (2 : ℝ) * (m.1 : ℝ) = (a.1 : ℝ) + (c.1 : ℝ) := by exact_mod_cast h0
      have h1r : (2 : ℝ) * (m.2.1 : ℝ) = (a.2.1 : ℝ) + (c.2.1 : ℝ) := by exact_mod_cast h1
      have h2r : (2 : ℝ) * (m.2.2 : ℝ) = (a.2.2 : ℝ) + (c.2.2 : ℝ) := by exact_mod_cast h2
      ext i
      fin_cases i <;>
        simp [q64ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        linarith
    let Q₀ : List (ℤ × ℤ × ℤ) := b8PrepQ64
    let Q₁ : List (ℤ × ℤ × ℤ) := Q₀.take 17 ++ [(44, 0, 8)] ++ Q₀.drop 17
    let Q₂ : List (ℤ × ℤ × ℤ) := Q₁.take 17 ++ [(44, 1, 8)] ++ Q₁.drop 17
    let Q₃ : List (ℤ × ℤ × ℤ) := Q₂.take 19 ++ [(44, -1, 8)] ++ Q₂.drop 19
    let V₀ : List R3 := Q₀.map q64ToR3
    let V₁ : List R3 := Q₁.map q64ToR3
    let V₂ : List R3 := Q₂.map q64ToR3
    let V₃ : List R3 := Q₃.map q64ToR3
    have hV₀_eq : V₀ = b8PrepVerts := rfl
    have hSub01 : AvoidCollinearSubdiv V₀ V₁ := by
      refine ⟨(Q₀.take 16).map q64ToR3, q64ToR3 (44, 2, 8), q64ToR3 (44, -2, 8),
        (Q₀.drop 18).map q64ToR3, ?_, ?_⟩
      · have hq : Q₀ = Q₀.take 16 ++ [(44, 2, 8), (44, -2, 8)] ++ Q₀.drop 18 := by decide
        simpa [V₀, List.map_append] using congrArg (List.map q64ToR3) hq
      · rw [hQ64Mid (44, 2, 8) (44, -2, 8) (44, 0, 8) (by decide) (by decide) (by decide)]
        have hq : Q₁ = Q₀.take 16 ++ [(44, 2, 8), (44, 0, 8), (44, -2, 8)] ++ Q₀.drop 18 := by decide
        simpa [V₁, List.map_append] using congrArg (List.map q64ToR3) hq
    have hSub12 : AvoidCollinearSubdiv V₁ V₂ := by
      refine ⟨(Q₁.take 16).map q64ToR3, q64ToR3 (44, 2, 8), q64ToR3 (44, 0, 8),
        (Q₁.drop 18).map q64ToR3, ?_, ?_⟩
      · have hq : Q₁ = Q₁.take 16 ++ [(44, 2, 8), (44, 0, 8)] ++ Q₁.drop 18 := by decide
        simpa [V₁, List.map_append] using congrArg (List.map q64ToR3) hq
      · rw [hQ64Mid (44, 2, 8) (44, 0, 8) (44, 1, 8) (by decide) (by decide) (by decide)]
        have hq : Q₂ = Q₁.take 16 ++ [(44, 2, 8), (44, 1, 8), (44, 0, 8)] ++ Q₁.drop 18 := by decide
        simpa [V₂, List.map_append] using congrArg (List.map q64ToR3) hq
    have hSub23 : AvoidCollinearSubdiv V₂ V₃ := by
      refine ⟨(Q₂.take 18).map q64ToR3, q64ToR3 (44, 0, 8), q64ToR3 (44, -2, 8),
        (Q₂.drop 20).map q64ToR3, ?_, ?_⟩
      · have hq : Q₂ = Q₂.take 18 ++ [(44, 0, 8), (44, -2, 8)] ++ Q₂.drop 20 := by decide
        simpa [V₂, List.map_append] using congrArg (List.map q64ToR3) hq
      · rw [hQ64Mid (44, 0, 8) (44, -2, 8) (44, -1, 8) (by decide) (by decide) (by decide)]
        have hq : Q₃ = Q₂.take 18 ++ [(44, 0, 8), (44, -1, 8), (44, -2, 8)] ++ Q₂.drop 20 := by decide
        simpa [V₃, List.map_append] using congrArg (List.map q64ToR3) hq
    obtain ⟨hSimp₁, hImg₁⟩ := hSubdivProps V₀ V₁ hSimp_prep hSub01
    obtain ⟨hSimp₂, hImg₂⟩ := hSubdivProps V₁ V₂ hSimp₁ hSub12
    obtain ⟨hSimp₃, hImg₃⟩ := hSubdivProps V₂ V₃ hSimp₂ hSub23
    have hLenV₃ : 18 ≤ V₃.length := by
      have hlenQ₃ : Q₃.length = 31 := by decide
      simp [V₃, hlenQ₃]
    have hV₃_rot : V₃.drop 18 ++ V₃.take 18 = slide2SubdivVerts := by
      have hq : Q₃.drop 18 ++ Q₃.take 18 = slide2SubdivQ64 := by decide
      calc V₃.drop 18 ++ V₃.take 18
          = (Q₃.drop 18).map q64ToR3 ++ (Q₃.take 18).map q64ToR3 := by
              rw [← List.map_drop, ← List.map_take]
        _ = (Q₃.drop 18 ++ Q₃.take 18).map q64ToR3 := (List.map_append).symm
        _ = slide2SubdivVerts := by rw [hq]; rfl
    have hCyc₃ := (pl_cyclic_and_reverse_delta_equiv V₃ hSimp₃).2 18 hLenV₃
    have hSimp_sub : IsSimplePoly slide2SubdivVerts := by
      rw [← hV₃_rot]; exact hCyc₃.2.2.1
    have hImg_sub : plPolyImage slide2SubdivVerts = plPolyImage b8PrepVerts := by
      rw [← hV₃_rot, hCyc₃.2.2.2.1, hImg₃, hImg₂, hImg₁, hV₀_eq]
    refine ⟨hSimp_sub, hImg_sub, ?_⟩
    intro avoid hDisj₀
    have hDisj₁ : Disjoint (plPolyImage V₁) avoid := by rw [hImg₁]; exact hDisj₀
    have hDisj₂ : Disjoint (plPolyImage V₂) avoid := by rw [hImg₂]; exact hDisj₁
    have hDisj₃ : Disjoint (plPolyImage V₃) avoid := by rw [hImg₃]; exact hDisj₂
    have hSt01 : AvoidPLStep avoid V₀ V₁ :=
      ⟨hSimp_prep, hSimp₁, hDisj₀, hDisj₁, Or.inr (Or.inr (Or.inl hSub01))⟩
    have hSt12 : AvoidPLStep avoid V₁ V₂ :=
      ⟨hSimp₁, hSimp₂, hDisj₁, hDisj₂, Or.inr (Or.inr (Or.inl hSub12))⟩
    have hSt23 : AvoidPLStep avoid V₂ V₃ :=
      ⟨hSimp₂, hSimp₃, hDisj₂, hDisj₃, Or.inr (Or.inr (Or.inl hSub23))⟩
    have hRot₃ := hRotChain avoid 18 V₃ hLenV₃ hSimp₃ hDisj₃
    rw [hV₃_rot] at hRot₃
    exact Relation.ReflTransGen.head hSt01
      (Relation.ReflTransGen.head hSt12 (Relation.ReflTransGen.head hSt23 hRot₃))

  
  
  
  have hStage2 : ValidRoundingRadius slide2SubdivVerts (1 / 1024 : ℝ) ∧
      Disjoint (plPolyImage b8PrepVerts) (rbgTorus3 ∪ Set.range G₈.curve) ∧
      (∀ k : Fin b8PrepVerts.length,
        Disjoint (cornerTri b8PrepVerts (1 / 1024 : ℝ) k) (rbgTorus3 ∪ Set.range G₈.curve)) ∧
      (∀ k : Fin slide2SubdivVerts.length,
        Disjoint (cornerTri slide2SubdivVerts (1 / 1024 : ℝ) k) (rbgTorus3 ∪ Set.range G₈.curve)) ∧
      Disjoint (Set.range (smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ))) rInTorus3 ∧
      Disjoint (Set.range G₈.curve) rInTorus3 ∧
      Disjoint (Set.range (smoothCornerRound b8AfterSlideVerts (1 / 1024 : ℝ)))
        (rbgTorus3 ∪ Set.range G₈.curve) ∧
      Disjoint slide2SafeShell (rbgTorus3 ∪ Set.range G₈.curve) := by
    let scale65536 : BsPt3 → R3 := bsScaleToR3 65536
    let ptSet : List BsPt3 → Set R3 := fun pts => {x : R3 | ∃ p ∈ pts, scale65536 p = x}
    let linForm : BsPt3 → R3 → ℝ := fun w x =>
      (w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2
    let addPt : BsPt3 → BsPt3 → BsPt3 := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let smulPt : ℤ → BsPt3 → BsPt3 := fun c a => (c * a.1, c * a.2.1, c * a.2.2)
    let cornerPts65536 : List BsPt3 → ℕ → List BsPt3 := fun Q k =>
      let n := Q.length
      let vp := Q.getD ((k + n - 1) % n) (0, 0, 0)
      let vc := Q.getD k (0, 0, 0)
      let vn := Q.getD ((k + 1) % n) (0, 0, 0)
      [addPt (smulPt 1023 vc) vp, smulPt 1024 vc, addPt (smulPt 1023 vc) vn]
    let truncPts65536 : List BsPt3 → ℕ → List BsPt3 := fun Q j =>
      let n := Q.length
      let vj := Q.getD j (0, 0, 0)
      let vn := Q.getD ((j + 1) % n) (0, 0, 0)
      [addPt (smulPt 1023 vj) vn, addPt vj (smulPt 1023 vn)]
    let edgePts65536 : List BsPt3 → ℕ → List BsPt3 := fun Q j =>
      let n := Q.length
      let vj := Q.getD j (0, 0, 0)
      let vn := Q.getD ((j + 1) % n) (0, 0, 0)
      [smulPt 1024 vj, smulPt 1024 vn]
    let subEdgePts65536 : List BsPt3 → ℕ → ℕ → List BsPt3 := fun Q j m =>
      let n := Q.length
      let vj := Q.getD j (0, 0, 0)
      let vn := Q.getD ((j + 1) % n) (0, 0, 0)
      [addPt (smulPt (128 * (8 - (m : ℤ))) vj) (smulPt (128 * (m : ℤ)) vn),
       addPt (smulPt (128 * (7 - (m : ℤ))) vj) (smulPt (128 * ((m : ℤ) + 1)) vn)]

    have hLin_scale : ∀ (w p : BsPt3),
        linForm w (scale65536 p) = (bsDotZ w p : ℝ) / 65536 := by
      intro w p
      dsimp [linForm, scale65536, bsScaleToR3, BraidClosure.mkR3, bsDotZ]
      push_cast
      ring
    have hConv_le : ∀ (w : BsPt3) (c : ℝ), Convex ℝ {x : R3 | linForm w x ≤ c} := by
      intro w c x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq, linForm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc (w.1 : ℝ) * (a * x 0 + b * y 0) + (w.2.1 : ℝ) * (a * x 1 + b * y 1) +
            (w.2.2 : ℝ) * (a * x 2 + b * y 2)
          = a * ((w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2) +
            b * ((w.1 : ℝ) * y 0 + (w.2.1 : ℝ) * y 1 + (w.2.2 : ℝ) * y 2) := by ring
        _ ≤ a * c + b * c := by nlinarith
        _ = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
    have hConv_gt : ∀ (w : BsPt3) (c : ℝ), Convex ℝ {x : R3 | c < linForm w x} := by
      intro w c x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq, linForm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc c = (a + b) * c := by rw [hab, one_mul]
        _ = a * c + b * c := by ring
        _ < a * ((w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2) +
            b * ((w.1 : ℝ) * y 0 + (w.2.1 : ℝ) * y 1 + (w.2.2 : ℝ) * y 2) := by
          rcases lt_or_eq_of_le ha with ha_pos | rfl
          · have hb_le : b * c ≤ b * ((w.1 : ℝ) * y 0 + (w.2.1 : ℝ) * y 1 + (w.2.2 : ℝ) * y 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hy) hb
            linarith [mul_lt_mul_of_pos_left hx ha_pos]
          · have hb1 : b = 1 := by linarith
            subst hb1
            linarith
        _ = (w.1 : ℝ) * (a * x 0 + b * y 0) + (w.2.1 : ℝ) * (a * x 1 + b * y 1) +
            (w.2.2 : ℝ) * (a * x 2 + b * y 2) := by ring
    have hMaxDot_le : ∀ (w : BsPt3) (S : List BsPt3) (m : ℤ),
        bsMaxDotZ w S = some m → ∀ p ∈ S, bsDotZ w p ≤ m := by
      intro w S
      induction S with
      | nil => intro m h; simp [bsMaxDotZ] at h
      | cons a rest ih =>
          cases rest with
          | nil =>
              intro m h p hp
              simp [bsMaxDotZ] at h
              simp at hp
              subst hp
              omega
          | cons b rs =>
              intro m h p hp
              simp only [bsMaxDotZ, Option.map_eq_some_iff] at h
              rcases h with ⟨m', hm', rfl⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact le_max_left _ _
              · exact le_trans (ih m' hm' p hp') (le_max_right _ _)
    have hMinDot_ge : ∀ (w : BsPt3) (T : List BsPt3) (m : ℤ),
        bsMinDotZ w T = some m → ∀ q ∈ T, m ≤ bsDotZ w q := by
      intro w T
      induction T with
      | nil => intro m h; simp [bsMinDotZ] at h
      | cons a rest ih =>
          cases rest with
          | nil =>
              intro m h q hq
              simp [bsMinDotZ] at h
              simp at hq
              subst hq
              omega
          | cons b rs =>
              intro m h q hq
              simp only [bsMinDotZ, Option.map_eq_some_iff] at h
              rcases h with ⟨m', hm', rfl⟩
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) (ih m' hm' q hq')
    have hSepDir_sound : ∀ (S T : List BsPt3) (w : BsPt3),
        bsStrictSepDirZ S T w = true →
        Disjoint (convexHull ℝ (ptSet S)) (convexHull ℝ (ptSet T)) := by
      intro S T w hSep
      unfold bsStrictSepDirZ at hSep
      cases hS : bsMaxDotZ w S <;> rw [hS] at hSep
      · simp at hSep
      · rename_i mS
        cases hT : bsMinDotZ w T <;> rw [hT] at hSep
        · simp at hSep
        · rename_i mT
          simp only [decide_eq_true_eq] at hSep
          have hSubS : convexHull ℝ (ptSet S) ⊆ {x : R3 | linForm w x ≤ (mS : ℝ) / 65536} := by
            apply convexHull_min _ (hConv_le w _)
            rintro x ⟨p, hp, rfl⟩
            simp only [Set.mem_setOf_eq, hLin_scale]
            have hle : (bsDotZ w p : ℝ) ≤ (mS : ℝ) := by exact_mod_cast hMaxDot_le w S mS hS p hp
            linarith
          have hSubT : convexHull ℝ (ptSet T) ⊆ {x : R3 | (mS : ℝ) / 65536 < linForm w x} := by
            apply convexHull_min _ (hConv_gt w _)
            rintro x ⟨q, hq, rfl⟩
            simp only [Set.mem_setOf_eq, hLin_scale]
            have hlt : (mS : ℝ) < (bsDotZ w q : ℝ) := by
              exact_mod_cast lt_of_lt_of_le hSep (hMinDot_ge w T mT hT q hq)
            linarith
          refine Disjoint.mono hSubS hSubT (Set.disjoint_left.mpr ?_)
          intro x hx1 hx2
          simp only [Set.mem_setOf_eq] at hx1 hx2
          linarith
    have hSepSym_sound : ∀ (S T : List BsPt3) (w : BsPt3),
        bsStrictSepSymZ S T w = true →
        Disjoint (convexHull ℝ (ptSet S)) (convexHull ℝ (ptSet T)) := by
      intro S T w hSym
      unfold bsStrictSepSymZ at hSym
      rw [Bool.or_eq_true] at hSym
      rcases hSym with h1 | h2
      · exact hSepDir_sound S T w h1
      · exact (hSepDir_sound T S w h2).symm

    
    have hPlCurve_add : ∀ (Q : List BsPt3) (hLen : 3 ≤ Q.length) (k : Fin Q.length) (r : ℕ),
        r < 1024 →
        plCurve (Q.map q64ToR3) ((k.val : ℝ) + (r : ℝ) / 1024) =
          scale65536 (addPt (smulPt (1024 - (r : ℤ)) (Q.getD k.val (0, 0, 0)))
                            (smulPt (r : ℤ) (Q.getD ((k.val + 1) % Q.length) (0, 0, 0)))) := by
      intro Q hLen k r hr
      have hne : (Q.map q64ToR3).length ≠ 0 := by rw [List.length_map]; omega
      have hn_pos : (0 : ℝ) < (Q.length : ℝ) := by exact_mod_cast (show 0 < Q.length by omega)
      set t : ℝ := (k.val : ℝ) + (r : ℝ) / 1024
      have ht_lo : 0 ≤ t := by positivity
      have hk_lt : (k.val : ℝ) + 1 ≤ (Q.length : ℝ) := by exact_mod_cast k.isLt
      have hr_lt : (r : ℝ) / 1024 < 1 := by
        have : (r : ℝ) < 1024 := by exact_mod_cast hr
        linarith
      have ht_hi : t < (Q.length : ℝ) := by dsimp [t]; linarith
      have hfl_div : Int.floor (t / (Q.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
        exact ⟨div_nonneg ht_lo hn_pos.le, (div_lt_one hn_pos).mpr ht_hi⟩
      have hfl_s : Int.floor t = (k.val : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨by dsimp [t]; linarith [show (0 : ℝ) ≤ (r : ℝ) / 1024 by positivity], by dsimp [t]; linarith⟩
      have hk_mod : k.val % Q.length = k.val := Nat.mod_eq_of_lt k.isLt
      have hget1 : Q.getD k.val (0, 0, 0) = Q[k.val]'k.isLt := List.getD_eq_getElem _ _ k.isLt
      have hk1_lt : (k.val + 1) % Q.length < Q.length := Nat.mod_lt _ (by omega)
      have hget2 : Q.getD ((k.val + 1) % Q.length) (0, 0, 0) = Q[(k.val + 1) % Q.length]'hk1_lt :=
        List.getD_eq_getElem _ _ hk1_lt
      unfold plCurve
      rw [dif_neg hne]
      simp only [List.length_map, hfl_div, Int.cast_zero, mul_zero, sub_zero,
        hfl_s, Int.toNat_natCast, hk_mod, List.getElem_map, hget1, hget2]
      have hα : t - (k.val : ℝ) = (r : ℝ) / 1024 := by dsimp [t]; ring
      rw [hα]
      ext idx
      fin_cases idx <;>
        simp only [q64ToR3, scale65536, bsScaleToR3, addPt, smulPt, BraidClosure.mkR3,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero, Fin.isValue, show (2 : Fin 3).val = 2 from rfl,
          OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide] <;>
        push_cast <;>
        ring

    have hPlCurve_sub1 : ∀ (Q : List BsPt3) (hLen : 3 ≤ Q.length) (k : Fin Q.length),
        plCurve (Q.map q64ToR3) ((k.val : ℝ) - 1 / 1024) =
          scale65536 (addPt (smulPt 1023 (Q.getD k.val (0, 0, 0)))
                            (Q.getD ((k.val + Q.length - 1) % Q.length) (0, 0, 0))) := by
      intro Q hLen k
      have hne : (Q.map q64ToR3).length ≠ 0 := by rw [List.length_map]; omega
      have hn_pos : (0 : ℝ) < (Q.length : ℝ) := by exact_mod_cast (show 0 < Q.length by omega)
      have hget_k : Q.getD k.val (0, 0, 0) = Q[k.val]'k.isLt := List.getD_eq_getElem _ _ k.isLt
      have hp_lt : (k.val + Q.length - 1) % Q.length < Q.length := Nat.mod_lt _ (by omega)
      have hget_p : Q.getD ((k.val + Q.length - 1) % Q.length) (0, 0, 0) =
          Q[(k.val + Q.length - 1) % Q.length]'hp_lt := List.getD_eq_getElem _ _ hp_lt
      by_cases hk0 : k.val = 0
      · set t : ℝ := (0 : ℝ) - 1 / 1024
        have hk_cast : ((k.val : ℝ) - 1 / 1024) = t := by simp [hk0, t]
        rw [hk_cast]
        have hfl_div : Int.floor (t / (Q.length : ℝ)) = -1 := by
          rw [Int.floor_eq_iff]
          constructor
          · have h3 : (3 : ℝ) ≤ (Q.length : ℝ) := by exact_mod_cast hLen
            rw [le_div_iff₀ hn_pos]
            dsimp [t]; linarith
          · simp only [Int.cast_neg, Int.cast_one, neg_add_cancel]
            exact div_neg_of_neg_of_pos (by dsimp [t]; norm_num) hn_pos
        set s : ℝ := t - (Q.length : ℝ) * (-1 : ℝ)
        have hs_eq : s = ((Q.length - 1 : ℕ) : ℝ) + 1023 / 1024 := by
          have h1 : (1 : ℕ) ≤ Q.length := by omega
          rw [Nat.cast_sub h1, Nat.cast_one]
          dsimp [s, t]; ring
        have hfl_s : Int.floor s = ((Q.length - 1 : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff, hs_eq]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hm_prev : (Q.length - 1) % Q.length = (k.val + Q.length - 1) % Q.length := by
          simp [hk0]
        have hm_curr : (Q.length - 1 + 1) % Q.length = k.val := by
          rw [show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self, hk0]
        unfold plCurve
        rw [dif_neg hne]
        simp only [List.length_map, hfl_div, Int.cast_neg, Int.cast_one,
          show t - (Q.length : ℝ) * (-1 : ℝ) = s from rfl, hfl_s, Int.toNat_natCast,
          List.getElem_map, hget_k, hget_p, hm_curr]
        have hidx_eq : (Q.length - 1) % Q.length = (k.val + Q.length - 1) % Q.length := hm_prev
        have hα : s - ((Q.length - 1 : ℕ) : ℝ) = 1023 / 1024 := by rw [hs_eq]; ring
        rw [hα]
        simp only [hidx_eq]
        ext idx
        fin_cases idx <;>
          simp only [q64ToR3, scale65536, bsScaleToR3, addPt, smulPt, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.val_zero, ↓reduceIte,
            Fin.val_one, one_ne_zero, Fin.isValue, show (2 : Fin 3).val = 2 from rfl,
            OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide] <;>
          push_cast <;>
          ring
      · have hk1 : 1 ≤ k.val := by omega
        have heq_t : ((k.val : ℝ) - 1 / 1024) = (((k.val - 1 : ℕ) : ℝ) + (1023 : ℕ) / 1024) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
          push_cast
          ring
        rw [heq_t, hPlCurve_add Q hLen ⟨k.val - 1, by omega⟩ 1023 (by decide)]
        dsimp only
        have hm1 : (k.val - 1) = (k.val + Q.length - 1) % Q.length := by
          rw [show k.val + Q.length - 1 = (k.val - 1) + Q.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hm2 : (k.val - 1 + 1) % Q.length = k.val := by
          rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
        rw [hm2, ← hm1]
        ext idx
        fin_cases idx <;>
          simp only [scale65536, bsScaleToR3, addPt, smulPt, BraidClosure.mkR3,
            Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.isValue,
            show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
            show (2 : ℕ) ≠ 1 by decide] <;>
          push_cast <;>
          ring

    have hCornerTri_eq : ∀ (Q : List BsPt3) (hLen : 3 ≤ Q.length) (k : Fin (Q.map q64ToR3).length),
        cornerTri (Q.map q64ToR3) (1 / 1024 : ℝ) k =
          convexHull ℝ (ptSet (cornerPts65536 Q k.val)) := by
      intro Q hLen k
      have hkQ : k.val < Q.length := by simpa using k.isLt
      let k' : Fin Q.length := ⟨k.val, hkQ⟩
      unfold cornerTri
      congr 1
      have hp1 := hPlCurve_sub1 Q hLen k'
      have hp2 : (Q.map q64ToR3)[k.val]'k.isLt = scale65536 (smulPt 1024 (Q.getD k.val (0, 0, 0))) := by
        rw [List.getElem_map, List.getD_eq_getElem _ _ hkQ]
        ext idx
        fin_cases idx <;> simp [q64ToR3, scale65536, bsScaleToR3, smulPt, BraidClosure.mkR3] <;> ring
      have hp3 : plCurve (Q.map q64ToR3) ((k.val : ℝ) + (1 / 1024 : ℝ)) =
          scale65536 (addPt (smulPt 1023 (Q.getD k.val (0, 0, 0)))
                            (Q.getD ((k.val + 1) % Q.length) (0, 0, 0))) := by
        have htmp := hPlCurve_add Q hLen k' 1 (by decide)
        simpa [k', addPt, smulPt] using htmp
      dsimp [k'] at hp1
      rw [hp1, hp2, hp3]
      ext x
      simp only [ptSet, cornerPts65536, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨p, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

    have hTruncSeg_sub : ∀ (Q : List BsPt3) (hLen : 3 ≤ Q.length) (j : Fin (Q.map q64ToR3).length),
        truncSeg (Q.map q64ToR3) (1 / 1024 : ℝ) j ⊆
          convexHull ℝ (ptSet (truncPts65536 Q j.val)) := by
      intro Q hLen j
      have hjQ : j.val < Q.length := by simpa using j.isLt
      let j' : Fin Q.length := ⟨j.val, hjQ⟩
      unfold truncSeg
      have hp1 : plCurve (Q.map q64ToR3) ((j.val : ℝ) + (1 / 1024 : ℝ)) =
          scale65536 (addPt (smulPt 1023 (Q.getD j.val (0, 0, 0)))
                            (Q.getD ((j.val + 1) % Q.length) (0, 0, 0))) := by
        have htmp := hPlCurve_add Q hLen j' 1 (by decide)
        simpa [j', addPt, smulPt] using htmp
      have hp2 : plCurve (Q.map q64ToR3) ((j.val : ℝ) + 1 - (1 / 1024 : ℝ)) =
          scale65536 (addPt (Q.getD j.val (0, 0, 0))
                            (smulPt 1023 (Q.getD ((j.val + 1) % Q.length) (0, 0, 0)))) := by
        have harg : (j.val : ℝ) + 1 - (1 / 1024 : ℝ) = (j.val : ℝ) + ((1023 : ℕ) : ℝ) / 1024 := by
          norm_num; ring
        rw [harg]
        have htmp := hPlCurve_add Q hLen j' 1023 (by decide)
        simpa [j', addPt, smulPt] using htmp
      rw [hp1, hp2]
      apply (convex_convexHull ℝ _).segment_subset
      · exact subset_convexHull ℝ _ ⟨_, by simp [truncPts65536], rfl⟩
      · exact subset_convexHull ℝ _ ⟨_, by simp [truncPts65536], rfl⟩

    have hEdgeSeg_sub : ∀ (Q : List BsPt3) (hLen : 3 ≤ Q.length) (j : Fin (Q.map q64ToR3).length),
        segment ℝ ((Q.map q64ToR3)[j.val]'j.isLt)
          ((Q.map q64ToR3)[(j.val + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (by simp; omega))) ⊆
          convexHull ℝ (ptSet (edgePts65536 Q j.val)) := by
      intro Q hLen j
      have hjQ : j.val < Q.length := by simpa using j.isLt
      have hj1Q : (j.val + 1) % Q.length < Q.length := Nat.mod_lt _ (by omega)
      have hp1 : (Q.map q64ToR3)[j.val]'j.isLt = scale65536 (smulPt 1024 (Q.getD j.val (0, 0, 0))) := by
        rw [List.getElem_map, List.getD_eq_getElem _ _ hjQ]
        ext idx
        fin_cases idx <;> simp [q64ToR3, scale65536, bsScaleToR3, smulPt, BraidClosure.mkR3] <;> ring
      have hp2 : (Q.map q64ToR3)[(j.val + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (by simp; omega)) =
          scale65536 (smulPt 1024 (Q.getD ((j.val + 1) % Q.length) (0, 0, 0))) := by
        simp only [List.length_map, List.getElem_map, List.getD_eq_getElem _ _ hj1Q]
        ext idx
        fin_cases idx <;> simp [q64ToR3, scale65536, bsScaleToR3, smulPt, BraidClosure.mkR3] <;> ring
      rw [hp1, hp2]
      apply (convex_convexHull ℝ _).segment_subset
      · exact subset_convexHull ℝ _ ⟨_, by simp [edgePts65536], rfl⟩
      · exact subset_convexHull ℝ _ ⟨_, by simp [edgePts65536], rfl⟩

    
    have hLen_subQ : slide2SubdivQ64.length = 31 := by decide
    have hLen_subV : slide2SubdivVerts.length = 31 := by simp [slide2SubdivVerts, hLen_subQ]
    have hValid_sub : ValidRoundingRadius slide2SubdivVerts (1 / 1024 : ℝ) := by
      let cov3 : List BsPt3 := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
      let sepBy3 : List BsPt3 → List BsPt3 → Bool := fun S T => cov3.any (bsStrictSepSymZ S T)
      let checkValidSubdiv : Bool :=
        let Q := slide2SubdivQ64
        let n := Q.length
        let tris := (List.range n).map (fun i => (i, cornerPts65536 Q i))
        let segs := (List.range n).map (fun j => (j, truncPts65536 Q j))
        tris.all (fun t1 => tris.all (fun t2 => decide (t2.1 ≤ t1.1) || sepBy3 t1.2 t2.2)) &&
        tris.all (fun tk => segs.all (fun sj =>
          decide (sj.1 = tk.1) || decide ((sj.1 + 1) % n = tk.1) || sepBy3 tk.2 sj.2))
      have hCertValid : checkValidSubdiv = true := by decide
      refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
      · have hOrd : ∀ (i j : Fin slide2SubdivVerts.length), i.val < j.val →
            Disjoint (cornerTri slide2SubdivVerts (1 / 1024 : ℝ) i)
              (cornerTri slide2SubdivVerts (1 / 1024 : ℝ) j) := by
          intro i j hij
          change Disjoint (cornerTri (slide2SubdivQ64.map q64ToR3) (1 / 1024 : ℝ) i)
            (cornerTri (slide2SubdivQ64.map q64ToR3) (1 / 1024 : ℝ) j)
          rw [hCornerTri_eq slide2SubdivQ64 (by omega) i,
              hCornerTri_eq slide2SubdivQ64 (by omega) j]
          have h1 := (Bool.and_eq_true _ _).mp hCertValid |>.1
          rw [List.all_eq_true] at h1
          have hi_mem : (i.val, cornerPts65536 slide2SubdivQ64 i.val) ∈
              (List.range slide2SubdivQ64.length).map (fun k => (k, cornerPts65536 slide2SubdivQ64 k)) :=
            List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩
          have h2 := h1 _ hi_mem
          rw [List.all_eq_true] at h2
          have hj_mem : (j.val, cornerPts65536 slide2SubdivQ64 j.val) ∈
              (List.range slide2SubdivQ64.length).map (fun k => (k, cornerPts65536 slide2SubdivQ64 k)) :=
            List.mem_map.mpr ⟨j.val, List.mem_range.mpr (by omega), rfl⟩
          have h3 := h2 _ hj_mem
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
          rcases h3 with hle | hsep
          · omega
          · rcases List.any_eq_true.mp hsep with ⟨w, _, hw⟩
            exact hSepSym_sound _ _ w hw
        intro i j hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact hOrd i j hlt
        · exact False.elim (hij (Fin.ext heq))
        · exact (hOrd j i hgt).symm
      · intro k j hjk hmod
        change Disjoint (cornerTri (slide2SubdivQ64.map q64ToR3) (1 / 1024 : ℝ) k)
          (truncSeg (slide2SubdivQ64.map q64ToR3) (1 / 1024 : ℝ) j)
        rw [hCornerTri_eq slide2SubdivQ64 (by omega) k]
        apply Disjoint.mono_right (hTruncSeg_sub slide2SubdivQ64 (by omega) j)
        have h1 := (Bool.and_eq_true _ _).mp hCertValid |>.2
        rw [List.all_eq_true] at h1
        have hk_mem : (k.val, cornerPts65536 slide2SubdivQ64 k.val) ∈
            (List.range slide2SubdivQ64.length).map (fun i => (i, cornerPts65536 slide2SubdivQ64 i)) :=
          List.mem_map.mpr ⟨k.val, List.mem_range.mpr (by omega), rfl⟩
        have h2 := h1 _ hk_mem
        rw [List.all_eq_true] at h2
        have hj_mem : (j.val, truncPts65536 slide2SubdivQ64 j.val) ∈
            (List.range slide2SubdivQ64.length).map (fun i => (i, truncPts65536 slide2SubdivQ64 i)) :=
          List.mem_map.mpr ⟨j.val, List.mem_range.mpr (by omega), rfl⟩
        have h3 := h2 _ hj_mem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
        have hmodQ : (j.val + 1) % slide2SubdivQ64.length ≠ k.val := by
          simpa [slide2SubdivVerts] using hmod
        rcases h3 with (heq | hmeq) | hsep
        · exact False.elim (hjk heq)
        · exact False.elim (hmodQ hmeq)
        · rcases List.any_eq_true.mp hsep with ⟨w, _, hw⟩
          exact hSepSym_sound _ _ w hw

    
    let W8 : List BsPt3 :=
      [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 2),
       (3, -1, -2), (1, 0, -3), (1, 2, -1), (3, -3, -1)]
    let boundsOf : List BsPt3 → List BsPt3 → List (Option ℤ × Option ℤ) :=
      fun bank pts => bank.map (fun w => (bsMaxDotZ w pts, bsMinDotZ w pts))
    let sepRowPair2 : List (Option ℤ × Option ℤ) → List (Option ℤ × Option ℤ) → Bool :=
      fun rA rB => (List.zip rA rB).any (fun pq =>
        match pq.1.1, pq.2.2 with
        | some maxA, some minB =>
            if decide (maxA < minB) then true
            else match pq.2.1, pq.1.2 with
            | some maxB, some minA => decide (maxB < minA)
            | _, _ => false
        | _, _ =>
            match pq.2.1, pq.1.2 with
            | some maxB, some minA => decide (maxB < minA)
            | _, _ => false)
    have hSepRow_sound : ∀ (bank S T : List BsPt3),
        sepRowPair2 (boundsOf bank S) (boundsOf bank T) = true →
        ∃ w ∈ bank, bsStrictSepSymZ S T w = true := by
      intro bank S T
      induction bank with
      | nil => simp [sepRowPair2, boundsOf]
      | cons w ws ih =>
          simp only [sepRowPair2, boundsOf, List.map_cons, List.zip_cons_cons, List.any_cons,
            Bool.or_eq_true]
          rintro (hHead | hTail)
          · refine ⟨w, List.mem_cons_self, ?_⟩
            unfold bsStrictSepSymZ bsStrictSepDirZ
            cases h1 : bsMaxDotZ w S <;> cases h2 : bsMinDotZ w T <;>
              cases h3 : bsMaxDotZ w T <;> cases h4 : bsMinDotZ w S <;>
              simp [h1, h2, h3, h4] at hHead ⊢ <;> omega
          · obtain ⟨w', hw', hok⟩ := ih hTail
            exact ⟨w', List.mem_cons_of_mem w hw', hok⟩

    let envPieces65536 : List BsPt3 → List (List BsPt3) := fun Q =>
      let n := Q.length
      (List.range n).map (edgePts65536 Q) ++ (List.range n).map (cornerPts65536 Q)
    let checkEnvDisjW8 : List BsPt3 → List BsPt3 → Bool := fun QA QB =>
      let rowsA := (envPieces65536 QA).map (boundsOf W8)
      let rowsB := (envPieces65536 QB).map (boundsOf W8)
      rowsA.all (fun rA => rowsB.all (fun rB => sepRowPair2 rA rB))

    have hEnvDisj_sound : ∀ (QA QB : List BsPt3),
        3 ≤ QA.length → 3 ≤ QB.length →
        checkEnvDisjW8 QA QB = true →
        Disjoint
          (plPolyImage (QA.map q64ToR3) ∪
            ⋃ k : Fin (QA.map q64ToR3).length, cornerTri (QA.map q64ToR3) (1 / 1024 : ℝ) k)
          (plPolyImage (QB.map q64ToR3) ∪
            ⋃ j : Fin (QB.map q64ToR3).length, cornerTri (QB.map q64ToR3) (1 / 1024 : ℝ) j) := by
      intro QA QB hLA hLB hCert
      have hSubEnv : ∀ (Q : List BsPt3) (hL : 3 ≤ Q.length),
          plPolyImage (Q.map q64ToR3) ∪
            (⋃ k : Fin (Q.map q64ToR3).length, cornerTri (Q.map q64ToR3) (1 / 1024 : ℝ) k) ⊆
          ⋃ P ∈ envPieces65536 Q, convexHull ℝ (ptSet P) := by
        intro Q hL
        rw [(pl_curve_iff_segment_simple (Q.map q64ToR3) (by simp; omega)).1]
        apply Set.union_subset
        · apply Set.iUnion_subset
          intro i
          refine Set.Subset.trans (hEdgeSeg_sub Q hL i) ?_
          intro y hy
          exact Set.mem_biUnion
            (List.mem_append_left _
              (List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by simpa using i.isLt), rfl⟩)) hy
        · apply Set.iUnion_subset
          intro k
          rw [hCornerTri_eq Q hL k]
          intro y hy
          exact Set.mem_biUnion
            (List.mem_append_right _
              (List.mem_map.mpr ⟨k.val, List.mem_range.mpr (by simpa using k.isLt), rfl⟩)) hy
      apply Disjoint.mono (hSubEnv QA hLA) (hSubEnv QB hLB)
      rw [Set.disjoint_iUnion₂_left]
      intro PA hPA
      rw [Set.disjoint_iUnion₂_right]
      intro PB hPB
      unfold checkEnvDisjW8 at hCert
      rw [List.all_eq_true] at hCert
      have h1 := hCert (boundsOf W8 PA) (List.mem_map.mpr ⟨PA, hPA, rfl⟩)
      rw [List.all_eq_true] at h1
      have h2 := h1 (boundsOf W8 PB) (List.mem_map.mpr ⟨PB, hPB, rfl⟩)
      obtain ⟨w, _, hw⟩ := hSepRow_sound W8 PA PB h2
      exact hSepSym_sound PA PB w hw

    
    let annShell : ℝ → ℝ → ℝ → ℝ → Set R3 := fun rInSq rOutSq zLo zHi =>
      {x : R3 | rInSq ≤ (x 0) ^ 2 + (x 1) ^ 2 ∧
                (x 0) ^ 2 + (x 1) ^ 2 ≤ rOutSq ∧
                zLo ≤ x 2 ∧ x 2 ≤ zHi}
    let avoidsShellPts : ℤ → ℤ → ℤ → ℤ → List BsPt3 → Bool :=
      fun rInSqZ rOutZ zLoZ zHiZ pts =>
        pts.all (fun p => decide (zHiZ < p.2.2)) ||
        pts.all (fun p => decide (p.2.2 < zLoZ)) ||
        pts.all (fun p => decide (p.1 * p.1 + p.2.1 * p.2.1 < rInSqZ)) ||
        pts.all (fun p => decide (rOutZ < p.1)) ||
        pts.all (fun p => decide (p.1 < -rOutZ)) ||
        pts.all (fun p => decide (rOutZ < p.2.1)) ||
        pts.all (fun p => decide (p.2.1 < -rOutZ))
    let checkPolyAvoidsShell : ℤ → ℤ → ℤ → ℤ → List BsPt3 → Bool :=
      fun rInSqZ rOutZ zLoZ zHiZ Q =>
        (List.range Q.length).all (fun k =>
          avoidsShellPts rInSqZ rOutZ zLoZ zHiZ (cornerPts65536 Q k) &&
          (List.range 8).all (fun m =>
            avoidsShellPts rInSqZ rOutZ zLoZ zHiZ (subEdgePts65536 Q k m)))

    have hSubSeg8_cover : ∀ (Q : List BsPt3) (hLen : 3 ≤ Q.length) (j : Fin (Q.map q64ToR3).length),
        segment ℝ ((Q.map q64ToR3)[j.val]'j.isLt)
          ((Q.map q64ToR3)[(j.val + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (by simp; omega))) ⊆
        ⋃ m ∈ List.range 8, convexHull ℝ (ptSet (subEdgePts65536 Q j.val m)) := by
      intro Q hLen j x hx
      have hjQ : j.val < Q.length := by simpa using j.isLt
      have hj1Q : (j.val + 1) % Q.length < Q.length := Nat.mod_lt _ (by omega)
      set P : R3 := (Q.map q64ToR3)[j.val]'j.isLt
      set R : R3 := (Q.map q64ToR3)[(j.val + 1) % (Q.map q64ToR3).length]'(Nat.mod_lt _ (by simp; omega))
      rw [segment_eq_image ℝ P R] at hx
      rcases hx with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      dsimp only
      let m : ℕ := min 7 (Int.floor (8 * α)).toNat
      have hm_lt : m < 8 := by dsimp [m]; omega
      let β : ℝ := 8 * α - (m : ℝ)
      have hfl_nn : 0 ≤ Int.floor (8 * α) := Int.floor_nonneg.mpr (by positivity)
      have hβ0 : 0 ≤ β := by
        dsimp [β, m]
        by_cases h7 : 7 ≤ (Int.floor (8 * α)).toNat
        · rw [Nat.min_eq_left h7]
          have h7z : (7 : ℤ) ≤ Int.floor (8 * α) := by
            have := Int.toNat_of_nonneg hfl_nn; omega
          have h7r : (7 : ℝ) ≤ (Int.floor (8 * α) : ℝ) := by exact_mod_cast h7z
          push_cast
          linarith [Int.floor_le (8 * α)]
        · rw [Nat.min_eq_right (by omega)]
          have hcast : (((Int.floor (8 * α)).toNat : ℕ) : ℝ) = (Int.floor (8 * α) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl_nn
          linarith [Int.floor_le (8 * α)]
      have hβ1 : β ≤ 1 := by
        dsimp [β, m]
        by_cases h7 : 7 ≤ (Int.floor (8 * α)).toNat
        · rw [Nat.min_eq_left h7]
          push_cast; linarith
        · rw [Nat.min_eq_right (by omega)]
          have hcast : (((Int.floor (8 * α)).toNat : ℕ) : ℝ) = (Int.floor (8 * α) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl_nn
          linarith [Int.lt_floor_add_one (8 * α)]
      let p0 := addPt (smulPt (128 * (8 - (m : ℤ))) (Q.getD j.val (0, 0, 0)))
                      (smulPt (128 * (m : ℤ)) (Q.getD ((j.val + 1) % Q.length) (0, 0, 0)))
      let p1 := addPt (smulPt (128 * (7 - (m : ℤ))) (Q.getD j.val (0, 0, 0)))
                      (smulPt (128 * ((m : ℤ) + 1)) (Q.getD ((j.val + 1) % Q.length) (0, 0, 0)))
      have hEqPt : (1 - α) • P + α • R = (1 - β) • scale65536 p0 + β • scale65536 p1 := by
        have hP : P = q64ToR3 (Q.getD j.val (0, 0, 0)) := by
          simp only [P, List.getElem_map]
          rw [← List.getD_eq_getElem _ (0, 0, 0) hjQ]
        have hR : R = q64ToR3 (Q.getD ((j.val + 1) % Q.length) (0, 0, 0)) := by
          simp only [R, List.length_map, List.getElem_map]
          rw [← List.getD_eq_getElem _ (0, 0, 0) hj1Q]
        rw [hP, hR]
        ext idx
        fin_cases idx <;>
          simp [β, p0, p1, q64ToR3, scale65536, bsScaleToR3, addPt, smulPt, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          ring
      rw [hEqPt]
      refine Set.mem_biUnion (List.mem_range.mpr hm_lt) ?_
      apply (convex_convexHull ℝ _).segment_subset
      · exact subset_convexHull ℝ _ ⟨p0, by simp [subEdgePts65536, p0], rfl⟩
      · exact subset_convexHull ℝ _ ⟨p1, by simp [subEdgePts65536, p1], rfl⟩
      · rw [segment_eq_image]; exact ⟨β, ⟨hβ0, hβ1⟩, rfl⟩

    have hAvoidsShellPts_sound : ∀ (rInSqZ rOutZ zLoZ zHiZ : ℤ) (pts : List BsPt3),
        0 ≤ rOutZ →
        avoidsShellPts rInSqZ rOutZ zLoZ zHiZ pts = true →
        Disjoint (convexHull ℝ (ptSet pts))
          (annShell ((rInSqZ : ℝ) / 65536 ^ 2) (((rOutZ : ℝ) / 65536) ^ 2)
                    ((zLoZ : ℝ) / 65536) ((zHiZ : ℝ) / 65536)) := by
      intro rInSqZ rOutZ zLoZ zHiZ pts hrOut hOk
      have hOr :
          pts.all (fun p => decide (zHiZ < p.2.2)) = true ∨
          pts.all (fun p => decide (p.2.2 < zLoZ)) = true ∨
          pts.all (fun p => decide (p.1 * p.1 + p.2.1 * p.2.1 < rInSqZ)) = true ∨
          pts.all (fun p => decide (rOutZ < p.1)) = true ∨
          pts.all (fun p => decide (p.1 < -rOutZ)) = true ∨
          pts.all (fun p => decide (rOutZ < p.2.1)) = true ∨
          pts.all (fun p => decide (p.2.1 < -rOutZ)) = true := by
        unfold avoidsShellPts at hOk
        simpa [Bool.or_eq_true, or_assoc] using hOk
      have hrOutR : (0 : ℝ) ≤ (rOutZ : ℝ) / 65536 := by
        have : (0 : ℝ) ≤ (rOutZ : ℝ) := by exact_mod_cast hrOut
        positivity
      rcases hOr with hZhi | hZlo | hRin | hXpos | hXneg | hYpos | hYneg
      · have hSub : convexHull ℝ (ptSet pts) ⊆ {x : R3 | (zHiZ : ℝ) / 65536 < linForm (0, 0, 1) x} := by
          apply convexHull_min _ (hConv_gt (0, 0, 1) _)
          rintro x ⟨p, hp, rfl⟩
          rw [List.all_eq_true] at hZhi
          have hp' : (zHiZ : ℝ) < (p.2.2 : ℝ) := by exact_mod_cast of_decide_eq_true (hZhi p hp)
          simp only [Set.mem_ofPred_eq, hLin_scale, bsDotZ]; push_cast; linarith
        refine Disjoint.mono_left hSub (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
        simp only [Set.mem_ofPred_eq, linForm, annShell] at hx1 hx2
        linarith
      · have hSub : convexHull ℝ (ptSet pts) ⊆ {x : R3 | linForm (0, 0, -1) x > -(zLoZ : ℝ) / 65536} := by
          apply convexHull_min _ (hConv_gt (0, 0, -1) _)
          rintro x ⟨p, hp, rfl⟩
          rw [List.all_eq_true] at hZlo
          have hp' : (p.2.2 : ℝ) < (zLoZ : ℝ) := by exact_mod_cast of_decide_eq_true (hZlo p hp)
          simp only [Set.mem_ofPred_eq, gt_iff_lt, hLin_scale, bsDotZ]; push_cast; linarith
        refine Disjoint.mono_left hSub (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
        simp only [Set.mem_ofPred_eq, gt_iff_lt, linForm, annShell] at hx1 hx2
        linarith
      · have hConvDisk : Convex ℝ {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 < (rInSqZ : ℝ) / 65536 ^ 2} := by
          intro x hx y hy a b ha hb hab
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
          have hId : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
              (a + b) * (a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2)) -
              a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
          have hSq_nn : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
          rw [hId, hab, one_mul]
          rcases lt_or_eq_of_le ha with ha_pos | rfl
          · have hb_le : b * ((y 0) ^ 2 + (y 1) ^ 2) ≤ b * ((rInSqZ : ℝ) / 65536 ^ 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hy) hb
            have ha_lt := mul_lt_mul_of_pos_left hx ha_pos
            have habR : a * ((rInSqZ : ℝ) / 65536 ^ 2) + b * ((rInSqZ : ℝ) / 65536 ^ 2) =
                (rInSqZ : ℝ) / 65536 ^ 2 := by
              calc a * ((rInSqZ : ℝ) / 65536 ^ 2) + b * ((rInSqZ : ℝ) / 65536 ^ 2)
                  = (a + b) * ((rInSqZ : ℝ) / 65536 ^ 2) := by ring
                _ = (rInSqZ : ℝ) / 65536 ^ 2 := by rw [hab, one_mul]
            linarith
          · have hb1 : b = 1 := by linarith
            subst hb1
            linarith
        have hSub : convexHull ℝ (ptSet pts) ⊆
            {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 < (rInSqZ : ℝ) / 65536 ^ 2} := by
          apply convexHull_min _ hConvDisk
          rintro x ⟨p, hp, rfl⟩
          rw [List.all_eq_true] at hRin
          have hp' : (p.1 : ℝ) * (p.1 : ℝ) + (p.2.1 : ℝ) * (p.2.1 : ℝ) < (rInSqZ : ℝ) := by
            exact_mod_cast of_decide_eq_true (hRin p hp)
          simp only [Set.mem_ofPred_eq, scale65536, bsScaleToR3, BraidClosure.mkR3]
          dsimp
          linarith [show ((p.1 : ℝ) / 65536) ^ 2 + ((p.2.1 : ℝ) / 65536) ^ 2 =
            ((p.1 : ℝ) * (p.1 : ℝ) + (p.2.1 : ℝ) * (p.2.1 : ℝ)) / 65536 ^ 2 by ring,
            (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 65536 ^ 2)).mpr hp']
        refine Disjoint.mono_left hSub (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
        simp only [Set.mem_ofPred_eq, annShell] at hx1 hx2
        linarith
      · have hSub : convexHull ℝ (ptSet pts) ⊆ {x : R3 | (rOutZ : ℝ) / 65536 < linForm (1, 0, 0) x} := by
          apply convexHull_min _ (hConv_gt (1, 0, 0) _)
          rintro x ⟨p, hp, rfl⟩
          rw [List.all_eq_true] at hXpos
          have hp' : (rOutZ : ℝ) < (p.1 : ℝ) := by exact_mod_cast of_decide_eq_true (hXpos p hp)
          simp only [Set.mem_ofPred_eq, hLin_scale, bsDotZ]; push_cast; linarith
        refine Disjoint.mono_left hSub (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
        simp only [Set.mem_ofPred_eq, linForm, annShell] at hx1 hx2
        have hsq : ((rOutZ : ℝ) / 65536) ^ 2 < (x 0) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hrOutR, abs_of_pos (by linarith)]; linarith)
        linarith [sq_nonneg (x 1)]
      · have hSub : convexHull ℝ (ptSet pts) ⊆ {x : R3 | (rOutZ : ℝ) / 65536 < linForm (-1, 0, 0) x} := by
          apply convexHull_min _ (hConv_gt (-1, 0, 0) _)
          rintro x ⟨p, hp, rfl⟩
          rw [List.all_eq_true] at hXneg
          have hp' : (p.1 : ℝ) < -(rOutZ : ℝ) := by exact_mod_cast of_decide_eq_true (hXneg p hp)
          simp only [Set.mem_ofPred_eq, hLin_scale, bsDotZ]; push_cast; linarith
        refine Disjoint.mono_left hSub (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
        simp only [Set.mem_ofPred_eq, linForm, annShell] at hx1 hx2
        have hsq : ((rOutZ : ℝ) / 65536) ^ 2 < (-x 0) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hrOutR, abs_of_pos (by linarith)]; linarith)
        rw [neg_sq] at hsq
        linarith [sq_nonneg (x 1)]
      · have hSub : convexHull ℝ (ptSet pts) ⊆ {x : R3 | (rOutZ : ℝ) / 65536 < linForm (0, 1, 0) x} := by
          apply convexHull_min _ (hConv_gt (0, 1, 0) _)
          rintro x ⟨p, hp, rfl⟩
          rw [List.all_eq_true] at hYpos
          have hp' : (rOutZ : ℝ) < (p.2.1 : ℝ) := by exact_mod_cast of_decide_eq_true (hYpos p hp)
          simp only [Set.mem_ofPred_eq, hLin_scale, bsDotZ]; push_cast; linarith
        refine Disjoint.mono_left hSub (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
        simp only [Set.mem_ofPred_eq, linForm, annShell] at hx1 hx2
        have hsq : ((rOutZ : ℝ) / 65536) ^ 2 < (x 1) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hrOutR, abs_of_pos (by linarith)]; linarith)
        linarith [sq_nonneg (x 0)]
      · have hSub : convexHull ℝ (ptSet pts) ⊆ {x : R3 | (rOutZ : ℝ) / 65536 < linForm (0, -1, 0) x} := by
          apply convexHull_min _ (hConv_gt (0, -1, 0) _)
          rintro x ⟨p, hp, rfl⟩
          rw [List.all_eq_true] at hYneg
          have hp' : (p.2.1 : ℝ) < -(rOutZ : ℝ) := by exact_mod_cast of_decide_eq_true (hYneg p hp)
          simp only [Set.mem_ofPred_eq, hLin_scale, bsDotZ]; push_cast; linarith
        refine Disjoint.mono_left hSub (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
        simp only [Set.mem_ofPred_eq, linForm, annShell] at hx1 hx2
        have hsq : ((rOutZ : ℝ) / 65536) ^ 2 < (-x 1) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg hrOutR, abs_of_pos (by linarith)]; linarith)
        rw [neg_sq] at hsq
        linarith [sq_nonneg (x 0)]

    have hCrossPrep : checkEnvDisjW8 b8PrepQ64 frame8GreenQ64 = true := by decide
    have hCrossSub : checkEnvDisjW8 slide2SubdivQ64 frame8GreenQ64 = true := by decide
    have hCrossAfter : checkEnvDisjW8 b8AfterSlideQ64 frame8GreenQ64 = true := by decide

    have hPolyAvoidsShell_sound : ∀ (rInSqZ rOutZ zLoZ zHiZ : ℤ) (Q : List BsPt3),
        3 ≤ Q.length → 0 ≤ rOutZ →
        checkPolyAvoidsShell rInSqZ rOutZ zLoZ zHiZ Q = true →
        Disjoint
          (plPolyImage (Q.map q64ToR3) ∪
            ⋃ k : Fin (Q.map q64ToR3).length, cornerTri (Q.map q64ToR3) (1 / 1024 : ℝ) k)
          (annShell ((rInSqZ : ℝ) / 65536 ^ 2) (((rOutZ : ℝ) / 65536) ^ 2)
                    ((zLoZ : ℝ) / 65536) ((zHiZ : ℝ) / 65536)) := by
      intro rInSqZ rOutZ zLoZ zHiZ Q hLQ hrOut hCert
      unfold checkPolyAvoidsShell at hCert
      rw [List.all_eq_true] at hCert
      rw [(pl_curve_iff_segment_simple (Q.map q64ToR3) (by simp; omega)).1, Set.disjoint_union_left]
      constructor
      · rw [plEdgeUnion, Set.disjoint_iUnion_left]
        intro j
        apply Disjoint.mono_left (hSubSeg8_cover Q hLQ j)
        rw [Set.disjoint_iUnion₂_left]
        intro m hm
        have hj := (Bool.and_eq_true _ _).mp
          (hCert j.val (List.mem_range.mpr (by simpa using j.isLt))) |>.2
        rw [List.all_eq_true] at hj
        exact hAvoidsShellPts_sound _ _ _ _ _ hrOut (hj m hm)
      · rw [Set.disjoint_iUnion_left]
        intro k
        rw [hCornerTri_eq Q hLQ k]
        have hk := (Bool.and_eq_true _ _).mp
          (hCert k.val (List.mem_range.mpr (by simpa using k.isLt))) |>.1
        exact hAvoidsShellPts_sound _ _ _ _ _ hrOut hk

    have hShell_rbg_eq : rbgTorus3 =
        annShell (((3288334336 : ℤ) : ℝ) / 65536 ^ 2) ((((73728 : ℤ) : ℝ) / 65536) ^ 2)
                 (((-4096 : ℤ) : ℝ) / 65536) (((4096 : ℤ) : ℝ) / 65536) := by
      ext x
      simp only [rbgTorus3, annShell, Set.mem_ofPred_eq, abs_le]
      norm_num
    have hShell_rin_eq : rInTorus3 =
        annShell (((2147483648 : ℤ) : ℝ) / 65536 ^ 2) ((((57344 : ℤ) : ℝ) / 65536) ^ 2)
                 (((-4096 : ℤ) : ℝ) / 65536) (((4096 : ℤ) : ℝ) / 65536) := by
      ext x
      simp only [rInTorus3, annShell, Set.mem_ofPred_eq, abs_le]
      norm_num
    have hShell_safe_eq : slide2SafeShell =
        annShell (((1984167936 : ℤ) : ℝ) / 65536 ^ 2) ((((56320 : ℤ) : ℝ) / 65536) ^ 2)
                 (((-1024 : ℤ) : ℝ) / 65536) (((11264 : ℤ) : ℝ) / 65536) := by
      ext x
      simp only [slide2SafeShell, annShell, Set.mem_ofPred_eq]
      norm_num

    have hSh1 : checkPolyAvoidsShell 3288334336 73728 (-4096) 4096 b8PrepQ64 = true := by decide
    have hSh2 : checkPolyAvoidsShell 3288334336 73728 (-4096) 4096 slide2SubdivQ64 = true := by decide
    have hSh3 : checkPolyAvoidsShell 3288334336 73728 (-4096) 4096 b8AfterSlideQ64 = true := by decide
    have hSh4 : checkPolyAvoidsShell 2147483648 57344 (-4096) 4096 slide2SubdivQ64 = true := by decide
    have hSh5 : checkPolyAvoidsShell 2147483648 57344 (-4096) 4096 frame8GreenQ64 = true := by decide
    have hSh6 : checkPolyAvoidsShell 1984167936 56320 (-1024) 11264 frame8GreenQ64 = true := by decide

    have hLen_prepQ : 3 ≤ b8PrepQ64.length := by decide
    have hLen_afterQ : 3 ≤ b8AfterSlideQ64.length := by decide
    have hLen_greenQ : 3 ≤ frame8GreenQ64.length := by decide

    have hG8_sub : Set.range G₈.curve ⊆
        plPolyImage frame8GreenVerts ∪
          ⋃ k : Fin frame8GreenVerts.length, cornerTri frame8GreenVerts (1 / 1024 : ℝ) k := by
      rw [hG8]
      exact corner_round_avoidance_and_radius_tools.1 frame8GreenVerts (1 / 1024 : ℝ)
        (by simp [frame8GreenVerts]; exact hLen_greenQ) (by norm_num) (by norm_num)
    have hSub_sub_env : Set.range (smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ)) ⊆
        plPolyImage slide2SubdivVerts ∪
          ⋃ k : Fin slide2SubdivVerts.length, cornerTri slide2SubdivVerts (1 / 1024 : ℝ) k :=
      corner_round_avoidance_and_radius_tools.1 slide2SubdivVerts (1 / 1024 : ℝ)
        (by omega) (by norm_num) (by norm_num)
    have hAfter_sub_env : Set.range (smoothCornerRound b8AfterSlideVerts (1 / 1024 : ℝ)) ⊆
        plPolyImage b8AfterSlideVerts ∪
          ⋃ k : Fin b8AfterSlideVerts.length, cornerTri b8AfterSlideVerts (1 / 1024 : ℝ) k :=
      corner_round_avoidance_and_radius_tools.1 b8AfterSlideVerts (1 / 1024 : ℝ)
        (by simp [b8AfterSlideVerts]; exact hLen_afterQ) (by norm_num) (by norm_num)

    have hPrepEnv_av : Disjoint
        (plPolyImage b8PrepVerts ∪
          ⋃ k : Fin b8PrepVerts.length, cornerTri b8PrepVerts (1 / 1024 : ℝ) k)
        (rbgTorus3 ∪ Set.range G₈.curve) := by
      rw [Set.disjoint_union_right]
      refine ⟨?_, Disjoint.mono_right hG8_sub (hEnvDisj_sound b8PrepQ64 frame8GreenQ64 hLen_prepQ hLen_greenQ hCrossPrep)⟩
      rw [hShell_rbg_eq]
      exact hPolyAvoidsShell_sound _ _ _ _ b8PrepQ64 hLen_prepQ (by decide) hSh1

    have hSubEnv_av : Disjoint
        (plPolyImage slide2SubdivVerts ∪
          ⋃ k : Fin slide2SubdivVerts.length, cornerTri slide2SubdivVerts (1 / 1024 : ℝ) k)
        (rbgTorus3 ∪ Set.range G₈.curve) := by
      rw [Set.disjoint_union_right]
      refine ⟨?_, Disjoint.mono_right hG8_sub (hEnvDisj_sound slide2SubdivQ64 frame8GreenQ64 (by omega) hLen_greenQ hCrossSub)⟩
      rw [hShell_rbg_eq]
      exact hPolyAvoidsShell_sound _ _ _ _ slide2SubdivQ64 (by omega) (by decide) hSh2

    have hAfterEnv_av : Disjoint
        (plPolyImage b8AfterSlideVerts ∪
          ⋃ k : Fin b8AfterSlideVerts.length, cornerTri b8AfterSlideVerts (1 / 1024 : ℝ) k)
        (rbgTorus3 ∪ Set.range G₈.curve) := by
      rw [Set.disjoint_union_right]
      refine ⟨?_, Disjoint.mono_right hG8_sub (hEnvDisj_sound b8AfterSlideQ64 frame8GreenQ64 hLen_afterQ hLen_greenQ hCrossAfter)⟩
      rw [hShell_rbg_eq]
      exact hPolyAvoidsShell_sound _ _ _ _ b8AfterSlideQ64 hLen_afterQ (by decide) hSh3

    have hDisj_safe_rbg : Disjoint slide2SafeShell rbgTorus3 := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : (x 0) ^ 2 + (x 1) ^ 2 ≤ (55 / 64 : ℝ) ^ 2 := hx1.2.1
      have h2 : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hx2.1
      linarith

    refine ⟨hValid_sub,
      (Set.disjoint_union_left.mp hPrepEnv_av).1,
      fun k => Set.disjoint_iUnion_left.mp (Set.disjoint_union_left.mp hPrepEnv_av).2 k,
      fun k => Set.disjoint_iUnion_left.mp (Set.disjoint_union_left.mp hSubEnv_av).2 k,
      ?_, ?_, Disjoint.mono_left hAfter_sub_env hAfterEnv_av, ?_⟩
    · apply Disjoint.mono_left hSub_sub_env
      rw [hShell_rin_eq]
      exact hPolyAvoidsShell_sound _ _ _ _ slide2SubdivQ64 (by omega) (by decide) hSh4
    · apply Disjoint.mono_left hG8_sub
      rw [hShell_rin_eq]
      exact hPolyAvoidsShell_sound _ _ _ _ frame8GreenQ64 hLen_greenQ (by decide) hSh5
    · rw [Set.disjoint_union_right]
      refine ⟨hDisj_safe_rbg, ?_⟩
      apply (Disjoint.mono_left hG8_sub ?_).symm
      rw [hShell_safe_eq]
      exact hPolyAvoidsShell_sound _ _ _ _ frame8GreenQ64 hLen_greenQ (by decide) hSh6

  obtain ⟨hSimp_sub, hImg_sub, hChain_fn⟩ := hStage1
  obtain ⟨hValid_sub, hDisj_prep_pl, hDisj_prep_ct, hDisj_sub_ct,
    hDisj_sub_rin_raw, hDisj_G_rin, hDisj_after_raw, hDisj_shell⟩ := hStage2

  
  have hLen_sub : slide2SubdivVerts.length = 31 := by
    change (slide2SubdivQ64.map q64ToR3).length = 31
    rw [List.length_map]
    decide
  have hB_sub_ex : ∃ K : Knot, K.curve = smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) := by
    have hSliceSmooth : ∀ (f : ℝ → R3),
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun (_ : ℝ) (θ : ℝ) => f θ)) →
        ContDiff ℝ (⊤ : ℕ∞) f := by
      intro f hf
      have hPair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
        (contDiff_const (c := (0 : ℝ))).prodMk contDiff_id
      exact hf.comp hPair
    have hFam : IsSmoothKnotFamily
        (fun _ θ => smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) θ) :=
      parametric_corner_round_knot_family 31 (fun _ => slide2SubdivVerts) (fun _ => (1 / 1024 : ℝ))
        (fun _ => hLen_sub)
        (fun _ => contDiff_const)
        contDiff_const
        (fun _ => by constructor <;> norm_num)
        (fun _ _ => hSimp_sub)
        (fun _ _ => hValid_sub)
    rcases hFam with ⟨hUncurry, hPer, hInj, hImm⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact ⟨{
      curve := smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ)
      smooth := hSliceSmooth (smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ)) hUncurry
      periodic := hPer 0 h0_mem
      injOn := hInj 0 h0_mem
      immersion := hImm 0 h0_mem
    }, rfl⟩
  obtain ⟨B_sub, hB_sub⟩ := hB_sub_ex

  
  have hStep1 : RBGAnnulusStep B₈_prep (-2) G₈ 0 B_sub (-2) G₈ 0 := by
    let avoid : Set R3 := rbgTorus3 ∪ Set.range G₈.curve
    have hClosed_avoid : IsClosed avoid := by
      have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
      have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
      have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
      have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
        (hc0.pow 2).add (hc1.pow 2)
      have hz : Continuous (fun x : R3 => |x 2|) := hc2.abs
      have hT_eq : rbgTorus3 =
          {x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
          ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩
           {x : R3 | |x 2| ≤ 1 / 16}) := by
        ext x; rfl
      have hClosedT : IsClosed rbgTorus3 := by
        rw [hT_eq]
        exact (isClosed_le continuous_const hxy).inter
          ((isClosed_le hxy continuous_const).inter (isClosed_le hz continuous_const))
      have hperG : Function.Periodic G₈.curve (2 * Real.pi) := G₈.periodic
      have hRange_eq : Set.range G₈.curve = G₈.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
        apply Set.Subset.antisymm
        · rintro y ⟨θ, rfl⟩
          have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
          let k : ℤ := Int.floor (θ / (2 * Real.pi))
          let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
          refine ⟨θ₀, ?_, hperG.sub_int_mul_eq k⟩
          constructor
          · have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp (Int.floor_le _)
            linarith
          · have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
            linarith
        · exact Set.image_subset_range G₈.curve _
      have hClosedG : IsClosed (Set.range G₈.curve) := by
        rw [hRange_eq]
        exact (isCompact_Icc.image G₈.smooth.continuous).isClosed
      exact hClosedT.union hClosedG
    let P₁ : PLKnot := ⟨b8PrepVerts, hSimp_prep.1⟩
    let P₂ : PLKnot := ⟨slide2SubdivVerts, hSimp_sub.1⟩
    have hSimpP₁ : P₁.IsSimple := fun s t hs ht hEq => hSimp_prep.2 s hs t ht hEq
    have hSimpP₂ : P₂.IsSimple := fun s t hs ht hEq => hSimp_sub.2 s hs t ht hEq
    obtain ⟨Ψ, hFix, hImgB⟩ :=
      hAvoidIso avoid hClosed_avoid P₁ P₂ hSimpP₁ hSimpP₂
        hDisj_prep_pl (hChain_fn avoid hDisj_prep_pl)
        (1 / 1024 : ℝ) (1 / 1024 : ℝ) hValid_prep hValid_sub
        hDisj_prep_ct hDisj_sub_ct B₈_prep B_sub hB_prep hB_sub
    have hFix_torus : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x :=
      fun t ht x hx => hFix t ht x (Or.inl hx)
    have hImgG : Ψ.H 1 '' Set.range G₈.curve = Set.range G₈.curve := by
      apply Set.Subset.antisymm
      · rintro y ⟨x, hx, rfl⟩
        rw [hFix 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]
        exact hx
      · intro x hx
        exact ⟨x, hx, hFix 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)⟩
    exact RBGAnnulusStep.isotopy B₈_prep (-2) G₈ 0 B_sub G₈ Ψ hFix_torus hImgB hImgG

  
  
  
  have hStage3 : ∃ R_in : Knot,
      IsInnerRLongitude R_in ∧
      gaussLinking B_sub.curve R_in.curve = 1 := by
    have hMkR3_smooth : ∀ (f₀ f₁ f₂ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f₀ → ContDiff ℝ (⊤ : ℕ∞) f₁ → ContDiff ℝ (⊤ : ℕ∞) f₂ →
        ContDiff ℝ (⊤ : ℕ∞) (fun p => BraidClosure.mkR3 (f₀ p) (f₁ p) (f₂ p)) := by
      intro f₀ f₁ f₂ h₀ h₁ h₂
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i <;> simp [h₀, h₁, h₂])

    have hMkR3_hasDerivAt : ∀ (f₀ f₁ f₂ : ℝ → ℝ) (d₀ d₁ d₂ t : ℝ),
        HasDerivAt f₀ d₀ t → HasDerivAt f₁ d₁ t → HasDerivAt f₂ d₂ t →
        HasDerivAt (fun s => BraidClosure.mkR3 (f₀ s) (f₁ s) (f₂ s))
          (BraidClosure.mkR3 d₀ d₁ d₂) t := by
      intro f₀ f₁ f₂ d₀ d₁ d₂ t h₀ h₁ h₂
      have hpi : HasDerivAt
          (fun s : ℝ => fun i : Fin 3 => if i.val = 0 then f₀ s else if i.val = 1 then f₁ s else f₂ s)
          (fun i : Fin 3 => if i.val = 0 then d₀ else if i.val = 1 then d₁ else d₂) t :=
        hasDerivAt_pi.mpr fun i => by fin_cases i <;> simp [h₀, h₁, h₂]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi

    have hDerivRinCurve : ∀ t : ℝ,
        HasDerivAt slide2InnerRCurve
          (BraidClosure.mkR3 (-(3 / 4) * Real.sin t) ((3 / 4) * Real.cos t) 0) t := by
      intro t
      unfold slide2InnerRCurve
      apply hMkR3_hasDerivAt
      · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos t).const_mul (3 / 4 : ℝ)
      · simpa using (Real.hasDerivAt_sin t).const_mul (3 / 4 : ℝ)
      · exact hasDerivAt_const t 0

    let R_in : Knot := {
      curve := slide2InnerRCurve
      smooth := hMkR3_smooth
        (fun θ => (3 / 4) * Real.cos θ)
        (fun θ => (3 / 4) * Real.sin θ)
        (fun _ => 0)
        (contDiff_const.mul Real.contDiff_cos)
        (contDiff_const.mul Real.contDiff_sin)
        contDiff_const
      periodic := by
        intro t
        ext i
        fin_cases i <;> simp [slide2InnerRCurve, BraidClosure.mkR3, Real.cos_add_two_pi, Real.sin_add_two_pi]
      injOn := by
        intro s hs t ht hEq
        have hc0 := congrArg (fun x : R3 => x 0) hEq
        have hc1 := congrArg (fun x : R3 => x 1) hEq
        simp only [slide2InnerRCurve, BraidClosure.mkR3, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero] at hc0 hc1
        have hcos : Real.cos s = Real.cos t := by linarith
        have hsin : Real.sin s = Real.sin t := by linarith
        have hexp : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I]
          simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
        rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨n, hn⟩
        have him : s = t + (n : ℝ) * (2 * Real.pi) := by
          have h1 := congrArg Complex.im hn
          simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_assoc] using h1
        have hpi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        have hn_lo : (-1 : ℝ) < (n : ℝ) := by
          nlinarith [hs.1, ht.2]
        have hn_hi : (n : ℝ) < 1 := by
          nlinarith [hs.2, ht.1]
        have hn0 : n = 0 := by
          have hlo' : (-1 : ℤ) < n := by exact_mod_cast hn_lo
          have hhi' : n < (1 : ℤ) := by exact_mod_cast hn_hi
          omega
        simp [hn0] at him
        exact him
      immersion := by
        intro t h0
        have hd := (hDerivRinCurve t).deriv
        rw [h0] at hd
        have hd0 := congrArg (fun x : R3 => x 0) hd
        have hd1 := congrArg (fun x : R3 => x 1) hd
        simp [BraidClosure.mkR3] at hd0 hd1
        nlinarith [Real.sin_sq_add_cos_sq t]
    }
    have hRin : IsInnerRLongitude R_in := fun _ => rfl
    have hDerivRin : ∀ t : ℝ,
        deriv R_in.curve t = BraidClosure.mkR3 (-(3 / 4) * Real.sin t) ((3 / 4) * Real.cos t) 0 :=
      fun t => (hDerivRinCurve t).deriv

    
    have hSmoothAbs_bounds : ∀ u : ℝ,
        |u| ≤ smoothAbs (1 / 1024 : ℝ) u ∧
        smoothAbs (1 / 1024 : ℝ) u ≤ max (|u|) (1 / 1024 : ℝ) := by
      let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
      have hg_cont : Continuous g := by
        unfold g symmStep
        have hc := Real.smoothTransition.continuous
        continuity
      have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
        fun a b => hg_cont.intervalIntegrable a b
      have hSymm_compl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
        intro x
        unfold symmStep
        rw [sub_sub_cancel]
        ring
      have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
        intro σ
        dsimp [g]
        have harg : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
        rw [harg, hSymm_compl]
        ring
      have hInt_neg1_1 : ∫ σ in (-1 : ℝ)..1, g σ = 0 := by
        have hcomp := intervalIntegral.integral_comp_neg (a := -1) (b := 1) g
        simp only [neg_neg, hg_odd, intervalIntegral.integral_neg] at hcomp
        linarith
      have hg_bd : ∀ σ : ℝ, -1 ≤ g σ ∧ g σ ≤ 1 := by
        intro σ
        dsimp [g, symmStep]
        have h0 := Real.smoothTransition.nonneg ((σ + 1) / 2)
        have h1 := Real.smoothTransition.le_one ((σ + 1) / 2)
        have h2 := Real.smoothTransition.nonneg (1 - (σ + 1) / 2)
        have h3 := Real.smoothTransition.le_one (1 - (σ + 1) / 2)
        constructor <;> linarith
      have hg_le_neg1 : ∀ σ : ℝ, σ ≤ -1 → g σ = -1 := by
        intro σ hσ
        dsimp [g, symmStep]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith)]
        norm_num
      have hg_ge_pos1 : ∀ σ : ℝ, 1 ≤ σ → g σ = 1 := by
        intro σ hσ
        dsimp [g, symmStep]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.zero_of_nonpos (by linarith)]
        norm_num
      have hg_nonpos : ∀ σ : ℝ, σ ≤ 0 → g σ ≤ 0 := by
        intro σ hσ
        dsimp [g, symmStep]
        have hmono := Real.smoothTransition.monotone (show (σ + 1) / 2 ≤ 1 - (σ + 1) / 2 by linarith)
        linarith
      have hg_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ g σ := by
        intro σ hσ
        have h := hg_nonpos (-σ) (by linarith)
        rw [hg_odd] at h
        linarith
      have hUnit : ∀ w : ℝ, |w| ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ max (|w|) 1 := by
        intro w
        have hDef : smoothAbsUnit w = 1 + ∫ σ in (-1 : ℝ)..w, g σ := rfl
        rw [hDef]
        by_cases hw_lo : w ≤ -1
        · rw [intervalIntegral.integral_symm w (-1)]
          have hcongr : ∫ σ in w..(-1 : ℝ), g σ = ∫ _ in w..(-1 : ℝ), (-1 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro σ hσ
            rw [Set.uIcc_of_le hw_lo] at hσ
            exact hg_le_neg1 σ hσ.2
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
          have habs : |w| = -w := abs_of_nonpos (by linarith)
          rw [habs, max_eq_left (by linarith)]
          constructor <;> linarith
        · push_neg at hw_lo
          by_cases hw0 : w ≤ 0
          · have habs : |w| = -w := abs_of_nonpos hw0
            rw [habs, max_eq_right (by linarith)]
            have hlo := intervalIntegral.integral_mono_on (by linarith)
              intervalIntegrable_const (hg_int (-1) w) (fun σ _ => (hg_bd σ).1)
            have hhi := intervalIntegral.integral_mono_on (by linarith)
              (hg_int (-1) w) intervalIntegrable_const (fun σ hσ => hg_nonpos σ (le_trans hσ.2 hw0))
            simp only [intervalIntegral.integral_const, smul_eq_mul, mul_neg, mul_one,
              intervalIntegral.integral_zero] at hlo hhi
            constructor <;> linarith
          · push_neg at hw0
            by_cases hw1 : w ≤ 1
            · have habs : |w| = w := abs_of_pos hw0
              rw [habs, max_eq_right hw1]
              have hsplit := intervalIntegral.integral_add_adjacent_intervals
                (hg_int (-1) w) (hg_int w 1)
              rw [hInt_neg1_1] at hsplit
              have hlo := intervalIntegral.integral_mono_on hw1
                intervalIntegrable_const (hg_int w 1) (fun σ hσ => hg_nonneg σ (by linarith [hσ.1]))
              have hhi := intervalIntegral.integral_mono_on hw1
                (hg_int w 1) intervalIntegrable_const (fun σ _ => (hg_bd σ).2)
              simp only [intervalIntegral.integral_zero, intervalIntegral.integral_const,
                smul_eq_mul, mul_one] at hlo hhi
              constructor <;> linarith
            · push_neg at hw1
              have habs : |w| = w := abs_of_pos (by linarith)
              rw [habs, max_eq_left (by linarith)]
              have hsplit := intervalIntegral.integral_add_adjacent_intervals
                (hg_int (-1) 1) (hg_int 1 w)
              rw [hInt_neg1_1, zero_add] at hsplit
              have hcongr : ∫ σ in (1 : ℝ)..w, g σ = ∫ _ in (1 : ℝ)..w, (1 : ℝ) := by
                apply intervalIntegral.integral_congr
                intro σ hσ
                rw [Set.uIcc_of_le (by linarith)] at hσ
                exact hg_ge_pos1 σ hσ.1
              rw [← hsplit, hcongr, intervalIntegral.integral_const, smul_eq_mul]
              constructor <;> linarith
      intro u
      unfold smoothAbs
      rw [if_neg (by norm_num)]
      obtain ⟨h1, h2⟩ := hUnit (u / (1 / 1024 : ℝ))
      have habs_div : |u / (1 / 1024 : ℝ)| = 1024 * |u| := by
        rw [abs_div, show |(1 / 1024 : ℝ)| = 1 / 1024 by norm_num]
        ring
      rw [habs_div] at h1 h2
      constructor
      · linarith
      · rcases le_total (1024 * |u|) 1 with hle | hge
        · rw [max_eq_right hle] at h2
          rw [max_eq_right (by linarith)]
          linarith
        · rw [max_eq_left hge] at h2
          rw [max_eq_left (by linarith)]
          linarith

    
    have hLen_subQ : slide2SubdivQ64.length = 31 := by decide
    have hLen_subV : slide2SubdivVerts.length = 31 := hLen_sub

    let checkSubdivZGe8 : Bool :=
      (List.range 31).all (fun idx =>
        decide (idx = 13) || decide (idx = 14) ||
        (let vp := slide2SubdivQ64.getD ((idx + 30) % 31) (0, 0, 0)
         let vc := slide2SubdivQ64.getD idx (0, 0, 0)
         let vn := slide2SubdivQ64.getD ((idx + 1) % 31) (0, 0, 0)
         decide (8 ≤ vc.2.2) && decide (16 ≤ vp.2.2 + vc.2.2) && decide (16 ≤ vc.2.2 + vn.2.2)))
    have hCertZGe8 : checkSubdivZGe8 = true := by decide

    have hSin_gt_3_40 : (1 / 16 : ℝ) < Real.sin (3 / 40) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 40)
      linarith
    have hSin_gt_1_10 : (599 / 6000 : ℝ) < Real.sin (1 / 10) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 10)
      linarith
    have hSin_gt_1_20 : (1 / 32 : ℝ) < Real.sin (1 / 20) := by
      have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 20)
      linarith

    have hSin_pos_on_Icc : ∀ (a x : ℝ),
        0 < a → a ≤ Real.pi / 2 → a ≤ x → x ≤ Real.pi - a → Real.sin a ≤ Real.sin x := by
      intro a x ha0 hapi hax hxpi
      by_cases hx : x ≤ Real.pi / 2
      · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hapi⟩ ⟨by linarith, hx⟩ hax
      · push_neg at hx
        rw [← Real.sin_pi_sub x]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hapi⟩ ⟨by linarith, by linarith⟩ (by linarith)

    have hTrigPer : ∀ H θ : ℝ, slide2TrigLoop H (θ + 2 * Real.pi) = slide2TrigLoop H θ := by
      intro H θ
      unfold slide2TrigLoop
      have hψ : θ + 2 * Real.pi - 27 * Real.pi / 31 = (θ - 27 * Real.pi / 31) + 2 * Real.pi := by ring
      simp only [hψ, Real.sin_add_two_pi, Real.cos_add_two_pi]

    have hTrigSmooth : ∀ H : ℝ, ContDiff ℝ (⊤ : ℕ∞) (slide2TrigLoop H) := by
      intro H
      unfold slide2TrigLoop
      have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => θ - 27 * Real.pi / 31) :=
        contDiff_id.sub contDiff_const
      apply hMkR3_smooth
      · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp hψ))))
      · exact contDiff_const
      · exact contDiff_const.mul ((contDiff_const.mul
          (contDiff_const.sub (Real.contDiff_cos.comp hψ))).sub contDiff_const)

    have hHomDisj : ∀ (H : ℝ), 2 ≤ H → ∀ u_hom ∈ Set.Icc (0 : ℝ) 1,
        ∀ θ t : ℝ,
          (1 - u_hom) • B_sub.curve θ + u_hom • slide2TrigLoop H θ ≠ R_in.curve t := by
      intro H hH2 u_hom ⟨hu0, hu1⟩ θ₀ t
      have hPerΓ : Function.Periodic
          (fun θ : ℝ => (1 - u_hom) • B_sub.curve θ + u_hom • slide2TrigLoop H θ) (2 * Real.pi) := by
        intro θ
        simp [B_sub.periodic θ, hTrigPer H θ]
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      let s₀ : ℝ := 31 * θ₀ / (2 * Real.pi)
      let m : ℤ := Int.floor ((s₀ - 25 / 2) / 31)
      let θ : ℝ := θ₀ - (m : ℝ) * (2 * Real.pi)
      have hShiftEq : (1 - u_hom) • B_sub.curve θ + u_hom • slide2TrigLoop H θ =
          (1 - u_hom) • B_sub.curve θ₀ + u_hom • slide2TrigLoop H θ₀ :=
        hPerΓ.sub_int_mul_eq m
      rw [← hShiftEq]
      set s : ℝ := 31 * θ / (2 * Real.pi)
      have hs_eq : s = s₀ - 31 * (m : ℝ) := by
        dsimp [s, θ, s₀]
        field_simp [Real.pi_ne_zero]
      have hs_lo : 25 / 2 ≤ s := by
        have h1 : (m : ℝ) ≤ (s₀ - 25 / 2) / 31 := Int.floor_le _
        rw [hs_eq]; linarith
      have hs_hi : s < 87 / 2 := by
        have h1 : (s₀ - 25 / 2) / 31 < (m : ℝ) + 1 := Int.lt_floor_add_one _
        rw [hs_eq]; linarith
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let σ : ℝ := smoothAbs (1 / 1024 : ℝ) u
      let idx : ℕ := (k % 31).toNat
      have hidx_lt : idx < 31 := by
        dsimp [idx]
        have hmod_lt : k % 31 < 31 := Int.emod_lt_of_pos k (by decide)
        have hmod_nn : 0 ≤ k % 31 := Int.emod_nonneg k (by decide)
        omega
      have hu_lo : -1 / 2 ≤ u := by
        dsimp [u, k]; linarith [Int.floor_le (s + 1 / 2)]
      have hu_hi : u < 1 / 2 := by
        dsimp [u, k]; linarith [Int.lt_floor_add_one (s + 1 / 2)]
      have habs_u : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨hσ_lo, hσ_hi⟩ := hSmoothAbs_bounds u
      have hσ_le_half : σ ≤ 1 / 2 := le_trans hσ_hi (max_le habs_u (by norm_num))
      let w_p : ℝ := (σ - u) / 2
      let w_0 : ℝ := 1 - σ
      let w_n : ℝ := (σ + u) / 2
      have hwp_nn : 0 ≤ w_p := by dsimp [w_p]; linarith [le_abs_self u]
      have hwn_nn : 0 ≤ w_n := by dsimp [w_n]; linarith [neg_le_abs u]
      have hw0_nn : 1 / 2 ≤ w_0 := by dsimp [w_0]; linarith
      have hw_sum : w_p + w_0 + w_n = 1 := by dsimp [w_p, w_0, w_n]; ring
      let vp : R3 := q64ToR3 (slide2SubdivQ64.getD ((idx + 30) % 31) (0, 0, 0))
      let vc : R3 := q64ToR3 (slide2SubdivQ64.getD idx (0, 0, 0))
      let vn : R3 := q64ToR3 (slide2SubdivQ64.getD ((idx + 1) % 31) (0, 0, 0))
      have hB_bary : B_sub.curve θ = w_p • vp + w_0 • vc + w_n • vn := by
        have hm_curr : idx % 31 = idx := Nat.mod_eq_of_lt hidx_lt
        have hm_prev : idx + 31 - 1 = idx + 30 := by omega
        have hget_c : slide2SubdivVerts[idx % 31]'(by omega) = vc := by
          simp only [hm_curr, slide2SubdivVerts, List.getElem_map]
          rw [← List.getD_eq_getElem _ (0, 0, 0) (by omega)]
        have hget_p : slide2SubdivVerts[(idx + 31 - 1) % 31]'(by omega) = vp := by
          simp only [hm_prev, slide2SubdivVerts, List.getElem_map]
          rw [← List.getD_eq_getElem _ (0, 0, 0) (by rw [hLen_subQ]; exact Nat.mod_lt _ (by decide))]
        have hget_n : slide2SubdivVerts[(idx + 1) % 31]'(by omega) = vn := by
          simp only [slide2SubdivVerts, List.getElem_map]
          rw [← List.getD_eq_getElem _ (0, 0, 0) (by rw [hLen_subQ]; exact Nat.mod_lt _ (by decide))]
        rw [hB_sub]
        unfold smoothCornerRound
        have hne : slide2SubdivVerts.length ≠ 0 := by omega
        rw [dif_neg hne]
        dsimp only
        have h31 : (slide2SubdivVerts.length : ℝ) = 31 := by exact_mod_cast hLen_subV
        have h31z : (slide2SubdivVerts.length : ℤ) = 31 := by exact_mod_cast hLen_subV
        have hs_def : (slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) = s := by
          rw [h31]
        have hk_def : Int.floor ((slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) + 1 / 2) = k := by
          rw [hs_def]
        have hu_def : (slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) -
            (Int.floor ((slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) + 1 / 2) : ℝ) = u := by
          rw [hs_def]
        have hidx_def : (Int.floor ((slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) + 1 / 2) %
            (slide2SubdivVerts.length : ℤ)).toNat = idx := by
          rw [hk_def, h31z]
        have hV_c : slide2SubdivVerts[
            (Int.floor ((slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) + 1 / 2) %
              (slide2SubdivVerts.length : ℤ)).toNat % slide2SubdivVerts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) = vc := by
          simp only [hLen_subV]
          exact hget_c
        have hV_p : slide2SubdivVerts[
            ((Int.floor ((slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) + 1 / 2) %
              (slide2SubdivVerts.length : ℤ)).toNat + slide2SubdivVerts.length - 1) %
              slide2SubdivVerts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) = vp := by
          simp only [hLen_subV]
          exact hget_p
        have hV_n : slide2SubdivVerts[
            ((Int.floor ((slide2SubdivVerts.length : ℝ) * θ / (2 * Real.pi) + 1 / 2) %
              (slide2SubdivVerts.length : ℤ)).toNat + 1) %
              slide2SubdivVerts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) = vn := by
          simp only [hLen_subV]
          exact hget_n
        rw [hV_c, hV_p, hV_n, hu_def]
        change vc + (u / 2) • (vc - vp + (vn - vc)) + (σ / 2) • (vn - vc - (vc - vp)) =
          w_p • vp + w_0 • vc + w_n • vn
        dsimp only [w_p, w_0, w_n]
        module

      have hQ12 : slide2SubdivQ64.getD 12 (0, 0, 0) = (-83, -8, 32) := by decide
      have hQ13 : slide2SubdivQ64.getD 13 (0, 0, 0) = (-77, 1, -16) := by decide
      have hQ14 : slide2SubdivQ64.getD 14 (0, 0, 0) = (-41, 0, -16) := by decide
      have hQ15 : slide2SubdivQ64.getD 15 (0, 0, 0) = (17, -9, 32) := by decide
      have h13_prev : idx = 13 → vp = q64ToR3 (-83, -8, 32) := by
        intro h; dsimp [vp]; rw [h]; change q64ToR3 (slide2SubdivQ64.getD 12 (0, 0, 0)) = _; rw [hQ12]
      have h13_curr : idx = 13 → vc = q64ToR3 (-77, 1, -16) := by
        intro h; dsimp [vc]; rw [h]; rw [hQ13]
      have h13_next : idx = 13 → vn = q64ToR3 (-41, 0, -16) := by
        intro h; dsimp [vn]; rw [h]; change q64ToR3 (slide2SubdivQ64.getD 14 (0, 0, 0)) = _; rw [hQ14]
      have h14_prev : idx = 14 → vp = q64ToR3 (-77, 1, -16) := by
        intro h; dsimp [vp]; rw [h]; change q64ToR3 (slide2SubdivQ64.getD 13 (0, 0, 0)) = _; rw [hQ13]
      have h14_curr : idx = 14 → vc = q64ToR3 (-41, 0, -16) := by
        intro h; dsimp [vc]; rw [h]; rw [hQ14]
      have h14_next : idx = 14 → vn = q64ToR3 (17, -9, 32) := by
        intro h; dsimp [vn]; rw [h]; change q64ToR3 (slide2SubdivQ64.getD 15 (0, 0, 0)) = _; rw [hQ15]

      set ψ : ℝ := θ - 27 * Real.pi / 31
      have hψ_eq : ψ = (2 * Real.pi / 31) * (s - 27 / 2) := by
        have hθ : θ = (2 * Real.pi / 31) * s := by
          dsimp [s]
          field_simp [Real.pi_ne_zero]
        dsimp [ψ]
        rw [hθ]
        ring
      have hPi_lo := Real.pi_gt_d4
      have hPi_hi := Real.pi_lt_d4

      
      by_cases hI1 : s ≤ 105 / 8
      · 
        have hk13 : k = 13 := by
          dsimp [k]
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hidx13 : idx = 13 := by simp [idx, hk13]
        have hu_le : u ≤ 1 / 8 := by dsimp [u]; rw [hk13]; norm_num; linarith
        have hwn_le : w_n ≤ 1 / 8 := by
          dsimp [w_n]
          rcases le_total u 0 with hu_neg | hu_pos
          · have : |u| = -u := abs_of_nonpos hu_neg
            rw [this] at hσ_hi
            rcases le_total (-u) (1 / 1024) with h1 | h2
            · rw [max_eq_right h1] at hσ_hi; linarith
            · rw [max_eq_left h2] at hσ_hi; linarith
          · have : |u| = u := abs_of_nonneg hu_pos
            rw [this] at hσ_hi
            have : max u (1 / 1024 : ℝ) ≤ 1 / 8 := max_le hu_le (by norm_num)
            linarith
        have hB0 : (B_sub.curve θ) 0 ≤ -145 / 128 := by
          have hvp0 : vp 0 = -83 / 64 := by
            rw [h13_prev hidx13]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
          have hvc0 : vc 0 = -77 / 64 := by
            rw [h13_curr hidx13]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
          have hvn0 : vn 0 = -41 / 64 := by
            rw [h13_next hidx13]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
          rw [hB_bary]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvp0, hvc0, hvn0]
          linarith
        have hψ_neg_lo : 3 / 40 ≤ -ψ := by
          rw [hψ_eq]
          have hs_sub : s - 27 / 2 ≤ -3 / 8 := by linarith
          nlinarith
        have hψ_neg_hi : -ψ ≤ Real.pi / 2 := by
          rw [hψ_eq]
          have hs_sub : -1 ≤ s - 27 / 2 := by linarith
          nlinarith
        have hsin_neg : (1 / 16 : ℝ) < -Real.sin ψ := by
          rw [← Real.sin_neg]
          exact lt_of_lt_of_le hSin_gt_3_40
            (hSin_pos_on_Icc (3 / 40) (-ψ) (by norm_num) (by linarith) hψ_neg_lo (by linarith))
        have hTrig0 : (slide2TrigLoop H θ) 0 = -H := by
          unfold slide2TrigLoop
          change (-H * Real.smoothTransition (1 / 2 - 16 * Real.sin ψ)) = -H
          rw [Real.smoothTransition.one_of_one_le (by linarith)]
          ring
        intro hEq
        have hc0 := congrArg (fun x : R3 => x 0) hEq
        rw [hRin t] at hc0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3,
          Fin.val_zero, ↓reduceIte, hTrig0] at hc0
        have hcos_lo : -1 ≤ Real.cos t := Real.neg_one_le_cos t
        nlinarith
      · push_neg at hI1
        by_cases hI2 : s ≤ 111 / 8
        · 
          have hB2 : (B_sub.curve θ) 2 = -1 / 4 := by
            by_cases hs_mid : s < 27 / 2
            · have hk13 : k = 13 := by
                dsimp [k]; rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
              have hidx13 : idx = 13 := by simp [idx, hk13]
              have hu_ge : 1 / 8 ≤ u := by dsimp [u]; rw [hk13]; norm_num; linarith
              have habs : |u| = u := abs_of_pos (by linarith)
              have hσ_eq : σ = u := by
                rw [habs] at hσ_lo hσ_hi
                rw [max_eq_left (by linarith)] at hσ_hi
                linarith
              have hwp0 : w_p = 0 := by dsimp [w_p]; linarith
              have hvc2 : vc 2 = -16 / 64 := by
                rw [h13_curr hidx13]; simp [q64ToR3, BraidClosure.mkR3]
              have hvn2 : vn 2 = -16 / 64 := by
                rw [h13_next hidx13]; simp [q64ToR3, BraidClosure.mkR3]
              rw [hB_bary]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwp0, zero_mul, zero_add, hvc2, hvn2]
              linarith
            · push_neg at hs_mid
              have hk14 : k = 14 := by
                dsimp [k]; rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
              have hidx14 : idx = 14 := by simp [idx, hk14]
              have hu_le : u ≤ -1 / 8 := by dsimp [u]; rw [hk14]; norm_num; linarith
              have habs : |u| = -u := abs_of_neg (by linarith)
              have hσ_eq : σ = -u := by
                rw [habs] at hσ_lo hσ_hi
                rw [max_eq_left (by linarith)] at hσ_hi
                linarith
              have hwn0 : w_n = 0 := by dsimp [w_n]; linarith
              have hvp2 : vp 2 = -16 / 64 := by
                rw [h14_prev hidx14]; simp [q64ToR3, BraidClosure.mkR3]
              have hvc2 : vc 2 = -16 / 64 := by
                rw [h14_curr hidx14]; simp [q64ToR3, BraidClosure.mkR3]
              rw [hB_bary]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwn0, zero_mul, add_zero, hvp2, hvc2]
              linarith
          have hψ_abs : |ψ| < 1 / 12 := by
            rw [abs_lt, hψ_eq]
            constructor <;> nlinarith
          have hcos_bd : 1 - Real.cos ψ < 1 / 80 := by
            have h1 : 1 - ψ ^ 2 / 2 ≤ Real.cos ψ := Real.one_sub_sq_div_two_le_cos
            have hψ_bd := abs_lt.mp hψ_abs
            have h2 : ψ ^ 2 < (1 / 12 : ℝ) ^ 2 := by nlinarith
            linarith
          have hTrig2 : (slide2TrigLoop H θ) 2 < 0 := by
            unfold slide2TrigLoop
            change H * (80 * (1 - Real.cos ψ) - 1) < 0
            nlinarith
          intro hEq
          have hc2 := congrArg (fun x : R3 => x 2) hEq
          rw [hRin t] at hc2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3,
            Fin.isValue, show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
            show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hB2] at hc2
          rcases eq_or_lt_of_le hu0 with rfl | hu_pos
          · norm_num at hc2
          · linarith [mul_lt_mul_of_pos_left hTrig2 hu_pos,
              show (1 - u_hom) * (-1 / 4 : ℝ) ≤ 0 by linarith]
        · push_neg at hI2
          by_cases hI3 : s < 29 / 2
          · 
            have hk14 : k = 14 := by
              dsimp [k]; rw [Int.floor_eq_iff]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
            have hidx14 : idx = 14 := by simp [idx, hk14]
            have hu_ge : -1 / 8 ≤ u := by dsimp [u]; rw [hk14]; norm_num; linarith
            have hwp_le : w_p ≤ 1 / 8 := by
              dsimp [w_p]
              rcases le_total u 0 with hu_neg | hu_pos
              · have : |u| = -u := abs_of_nonpos hu_neg
                rw [this] at hσ_hi
                have : max (-u) (1 / 1024 : ℝ) ≤ 1 / 8 := max_le (by linarith) (by norm_num)
                linarith
              · have : |u| = u := abs_of_nonneg hu_pos
                rw [this] at hσ_hi
                rcases le_total u (1 / 1024) with h1 | h2
                · rw [max_eq_right h1] at hσ_hi; linarith
                · rw [max_eq_left h2] at hσ_hi; linarith
            have hvp0 : vp 0 = -77 / 64 := by
              rw [h14_prev hidx14]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
            have hvc0 : vc 0 = -41 / 64 := by
              rw [h14_curr hidx14]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
            have hvn0 : vn 0 = 17 / 64 := by
              rw [h14_next hidx14]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
            have hvp1 : vp 1 = 1 / 64 := by
              rw [h14_prev hidx14]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
            have hvc1 : vc 1 = 0 := by
              rw [h14_curr hidx14]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
            have hvn1 : vn 1 = -9 / 64 := by
              rw [h14_next hidx14]; simp [q64ToR3, BraidClosure.mkR3]; try norm_num
            have hB0_abs : |(B_sub.curve θ) 0| ≤ 91 / 128 := by
              rw [hB_bary, abs_le]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvp0, hvc0, hvn0]
              constructor <;> linarith
            have hB1_abs : |(B_sub.curve θ) 1| ≤ 18 / 128 := by
              rw [hB_bary, abs_le]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvp1, hvc1, hvn1]
              constructor <;> linarith
            have hB_rad : ((B_sub.curve θ) 0) ^ 2 + ((B_sub.curve θ) 1) ^ 2 < 9 / 16 := by
              have h0_bd := abs_le.mp hB0_abs
              have h1_bd := abs_le.mp hB1_abs
              have h0sq : ((B_sub.curve θ) 0) ^ 2 ≤ (91 / 128 : ℝ) ^ 2 := by nlinarith
              have h1sq : ((B_sub.curve θ) 1) ^ 2 ≤ (18 / 128 : ℝ) ^ 2 := by nlinarith
              linarith
            have hψ_lo : 3 / 40 ≤ ψ := by rw [hψ_eq]; nlinarith
            have hψ_hi : ψ ≤ Real.pi / 2 := by rw [hψ_eq]; nlinarith
            have hsin_pos : (1 / 16 : ℝ) < Real.sin ψ :=
              lt_of_lt_of_le hSin_gt_3_40
                (hSin_pos_on_Icc (3 / 40) ψ (by norm_num) (by linarith) hψ_lo (by linarith))
            have hTrig0 : (slide2TrigLoop H θ) 0 = 0 := by
              unfold slide2TrigLoop
              change (-H * Real.smoothTransition (1 / 2 - 16 * Real.sin ψ)) = 0
              rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
            have hTrig1 : (slide2TrigLoop H θ) 1 = 0 := by
              unfold slide2TrigLoop; simp [BraidClosure.mkR3]
            intro hEq
            have hc0 := congrArg (fun x : R3 => x 0) hEq
            have hc1 := congrArg (fun x : R3 => x 1) hEq
            rw [hRin t] at hc0 hc1
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3,
              Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, hTrig0, hTrig1, mul_zero,
              add_zero] at hc0 hc1
            have hRin_rad : ((3 / 4 : ℝ) * Real.cos t) ^ 2 + ((3 / 4 : ℝ) * Real.sin t) ^ 2 = 9 / 16 := by
              calc ((3 / 4 : ℝ) * Real.cos t) ^ 2 + ((3 / 4 : ℝ) * Real.sin t) ^ 2
                  = (9 / 16 : ℝ) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
                _ = 9 / 16 := by rw [Real.sin_sq_add_cos_sq, mul_one]
            have hle1 : (1 - u_hom) ^ 2 ≤ 1 := by nlinarith
            have hsq_eq : (1 - u_hom) ^ 2 * (((B_sub.curve θ) 0) ^ 2 + ((B_sub.curve θ) 1) ^ 2) = 9 / 16 := by
              calc (1 - u_hom) ^ 2 * (((B_sub.curve θ) 0) ^ 2 + ((B_sub.curve θ) 1) ^ 2)
                  = ((1 - u_hom) * (B_sub.curve θ) 0) ^ 2 + ((1 - u_hom) * (B_sub.curve θ) 1) ^ 2 := by ring
                _ = 9 / 16 := by rw [hc0, hc1]; exact hRin_rad
            have hsq_le : (1 - u_hom) ^ 2 * (((B_sub.curve θ) 0) ^ 2 + ((B_sub.curve θ) 1) ^ 2) ≤
                1 * (((B_sub.curve θ) 0) ^ 2 + ((B_sub.curve θ) 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
            linarith
          · push_neg at hI3
            
            have hk_lo : 15 ≤ k := by
              dsimp [k]
              exact Int.le_floor.mpr (by norm_num; linarith)
            have hk_hi : k ≤ 43 := by
              dsimp [k]
              have : Int.floor (s + 1 / 2) < 44 :=
                (Int.floor_lt).mpr (by norm_num; linarith)
              omega
            have hidx_ne13 : idx ≠ 13 := by dsimp [idx]; omega
            have hidx_ne14 : idx ≠ 14 := by dsimp [idx]; omega
            have hCertIdx : (8 ≤ (slide2SubdivQ64.getD idx (0, 0, 0)).2.2) ∧
                (16 ≤ (slide2SubdivQ64.getD ((idx + 30) % 31) (0, 0, 0)).2.2 +
                      (slide2SubdivQ64.getD idx (0, 0, 0)).2.2) ∧
                (16 ≤ (slide2SubdivQ64.getD idx (0, 0, 0)).2.2 +
                      (slide2SubdivQ64.getD ((idx + 1) % 31) (0, 0, 0)).2.2) := by
              have hAll := hCertZGe8
              unfold checkSubdivZGe8 at hAll
              rw [List.all_eq_true] at hAll
              have h1 := hAll idx (List.mem_range.mpr hidx_lt)
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (h13 | h14) | ⟨⟨hc1, hc2⟩, hc3⟩
              · exact False.elim (hidx_ne13 h13)
              · exact False.elim (hidx_ne14 h14)
              · exact ⟨hc1, hc2, hc3⟩
            have hB2_pos : 1 / 8 ≤ (B_sub.curve θ) 2 := by
              have hc1R : (8 : ℝ) ≤ ((slide2SubdivQ64.getD idx (0, 0, 0)).2.2 : ℝ) := by
                exact_mod_cast hCertIdx.1
              have hc2R : (16 : ℝ) ≤
                  ((slide2SubdivQ64.getD ((idx + 30) % 31) (0, 0, 0)).2.2 : ℝ) +
                  ((slide2SubdivQ64.getD idx (0, 0, 0)).2.2 : ℝ) := by
                exact_mod_cast hCertIdx.2.1
              have hc3R : (16 : ℝ) ≤
                  ((slide2SubdivQ64.getD idx (0, 0, 0)).2.2 : ℝ) +
                  ((slide2SubdivQ64.getD ((idx + 1) % 31) (0, 0, 0)).2.2 : ℝ) := by
                exact_mod_cast hCertIdx.2.2
              rw [hB_bary]
              simp only [vp, vc, vn, q64ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
                smul_eq_mul, Fin.isValue, show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
                show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
              have hα0_nn : 0 ≤ 1 - 2 * σ := by linarith
              have hIdent : w_p * (((slide2SubdivQ64.getD ((idx + 30) % 31) (0, 0, 0)).2.2 : ℝ) / 64) +
                  w_0 * (((slide2SubdivQ64.getD idx (0, 0, 0)).2.2 : ℝ) / 64) +
                  w_n * (((slide2SubdivQ64.getD ((idx + 1) % 31) (0, 0, 0)).2.2 : ℝ) / 64) =
                  (2 * w_p) * ((((slide2SubdivQ64.getD ((idx + 30) % 31) (0, 0, 0)).2.2 : ℝ) +
                                ((slide2SubdivQ64.getD idx (0, 0, 0)).2.2 : ℝ)) / 128) +
                  (1 - 2 * σ) * (((slide2SubdivQ64.getD idx (0, 0, 0)).2.2 : ℝ) / 64) +
                  (2 * w_n) * ((((slide2SubdivQ64.getD idx (0, 0, 0)).2.2 : ℝ) +
                                ((slide2SubdivQ64.getD ((idx + 1) % 31) (0, 0, 0)).2.2 : ℝ)) / 128) := by
                dsimp [w_p, w_0, w_n]; ring
              have hα_sum : (2 * w_p) + (1 - 2 * σ) + (2 * w_n) = 1 := by dsimp [w_p, w_n]; ring
              rw [hIdent]
              nlinarith
            have hψ_half_lo : 1 / 10 ≤ ψ / 2 := by rw [hψ_eq]; nlinarith
            have hψ_half_hi : ψ / 2 ≤ Real.pi - 1 / 10 := by rw [hψ_eq]; nlinarith
            have hsin_half : (599 / 6000 : ℝ) < Real.sin (ψ / 2) :=
              lt_of_lt_of_le hSin_gt_1_10
                (hSin_pos_on_Icc (1 / 10) (ψ / 2) (by norm_num) (by linarith) hψ_half_lo hψ_half_hi)
            have hcos_double : 1 - Real.cos ψ = 2 * (Real.sin (ψ / 2)) ^ 2 := by
              have h2 : ψ = 2 * (ψ / 2) := by ring
              conv_lhs => rw [h2, Real.cos_two_mul]
              linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
            have hTrig2_pos : 0 < (slide2TrigLoop H θ) 2 := by
              unfold slide2TrigLoop
              change 0 < H * (80 * (1 - Real.cos ψ) - 1)
              rw [hcos_double]
              have hsq : (599 / 6000 : ℝ) ^ 2 < (Real.sin (ψ / 2)) ^ 2 :=
                sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]; exact hsin_half)
              nlinarith
            intro hEq
            have hc2 := congrArg (fun x : R3 => x 2) hEq
            rw [hRin t] at hc2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3,
              Fin.isValue, show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
              show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc2
            rcases eq_or_lt_of_le hu0 with rfl | hu_pos
            · linarith
            · linarith [mul_pos hu_pos hTrig2_pos,
                mul_nonneg (show 0 ≤ 1 - u_hom by linarith) (show (0 : ℝ) ≤ (B_sub.curve θ) 2 by linarith)]

    have hLk_eq_trig : ∀ (H : ℝ), 2 ≤ H →
        gaussLinking B_sub.curve R_in.curve = gaussLinking (slide2TrigLoop H) R_in.curve := by
      intro H hH2
      let γ₁ : ℝ × ℝ → R3 := fun p => (1 - p.1) • B_sub.curve p.2 + p.1 • slide2TrigLoop H p.2
      let γ₂ : ℝ × ℝ → R3 := fun p => R_in.curve p.2
      have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ :=
        ((contDiff_const.sub contDiff_fst).smul (B_sub.smooth.comp contDiff_snd)).add
          (contDiff_fst.smul ((hTrigSmooth H).comp contDiff_snd))
      have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ := R_in.smooth.comp contDiff_snd
      have hEq := hGauss γ₁ γ₂ hγ₁_sm
        (fun u s => by simp [γ₁, B_sub.periodic s, hTrigPer H s])
        hγ₂_sm
        (fun u t => by simp [γ₂, R_in.periodic t])
        (fun u hu s t => hHomDisj H hH2 u hu s t)
      have h0 : (fun s => γ₁ (0, s)) = B_sub.curve := by funext s; simp [γ₁]
      have h1 : (fun s => γ₁ (1, s)) = slide2TrigLoop H := by funext s; simp [γ₁]
      rw [h0, h1] at hEq
      exact hEq.symm

    
    have hDerivTrig1_cont : Continuous (deriv (slide2TrigLoop 1)) :=
      (hTrigSmooth 1).continuous_deriv (by decide)
    have hDerivTrig_per : ∀ H : ℝ, Function.Periodic (deriv (slide2TrigLoop H)) (2 * Real.pi) := by
      intro H θ
      have hfn : (fun s => slide2TrigLoop H (s + 2 * Real.pi)) = slide2TrigLoop H := by
        funext s; exact hTrigPer H s
      calc deriv (slide2TrigLoop H) (θ + 2 * Real.pi)
          = deriv (fun s => slide2TrigLoop H (s + 2 * Real.pi)) θ :=
              (deriv_comp_add_const (slide2TrigLoop H) (2 * Real.pi) θ).symm
        _ = deriv (slide2TrigLoop H) θ := by rw [hfn]
    have hBdd1 : BddAbove ((fun θ : ℝ => ‖deriv (slide2TrigLoop 1) θ‖) '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.bddAbove_image hDerivTrig1_cont.norm.continuousOn
    rcases hBdd1 with ⟨M₀, hM₀⟩
    let M₁ : ℝ := max M₀ 1
    have hM₁_pos : 1 ≤ M₁ := le_max_right M₀ 1
    have hDerivTrig1_le : ∀ θ : ℝ, ‖deriv (slide2TrigLoop 1) θ‖ ≤ M₁ := by
      intro θ
      let m : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ' : ℝ := θ - (m : ℝ) * (2 * Real.pi)
      have hEq := (hDerivTrig_per 1).sub_int_mul_eq m (x := θ)
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      have hmem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        constructor
        · have := (le_div_iff₀ hp).mp (Int.floor_le (θ / (2 * Real.pi)))
          dsimp [θ']; linarith
        · have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          dsimp [θ']; linarith
      change deriv (slide2TrigLoop 1) θ' = deriv (slide2TrigLoop 1) θ at hEq
      rw [← hEq]
      exact le_trans (hM₀ ⟨θ', hmem, rfl⟩) (le_max_left M₀ 1)

    have hTrigScale : ∀ (H : ℝ), slide2TrigLoop H = fun θ => H • slide2TrigLoop 1 θ := by
      intro H
      funext θ
      ext i
      fin_cases i <;> simp [slide2TrigLoop, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring

    have hDerivTrig_le : ∀ (H : ℝ), 0 ≤ H → ∀ θ : ℝ, ‖deriv (slide2TrigLoop H) θ‖ ≤ H * M₁ := by
      intro H hH0 θ
      have hd : deriv (slide2TrigLoop H) θ = H • deriv (slide2TrigLoop 1) θ := by
        rw [hTrigScale H]
        exact (((hTrigSmooth 1).differentiable (by decide)).differentiableAt.hasDerivAt.const_smul H).deriv
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hH0]
      exact mul_le_mul_of_nonneg_left (hDerivTrig1_le θ) hH0

    have hNormR3_sq : ∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      try ring

    have hDerivRin_le : ∀ t : ℝ, ‖deriv R_in.curve t‖ ≤ 1 := by
      intro t
      have hsq : ‖deriv R_in.curve t‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
        rw [hNormR3_sq, hDerivRin t]
        simp only [BraidClosure.mkR3, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
          Fin.isValue, show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
          show (2 : ℕ) ≠ 1 by decide]
        calc (-(3 / 4 : ℝ) * Real.sin t) ^ 2 + ((3 / 4 : ℝ) * Real.cos t) ^ 2 + 0 ^ 2
            = (3 / 4 : ℝ) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
          _ = (3 / 4 : ℝ) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      have hnorm_eq : ‖deriv R_in.curve t‖ = 3 / 4 := by
        nlinarith [norm_nonneg (deriv R_in.curve t)]
      linarith

    have hDet3_bound : ∀ u v w : R3, |det3Vec u v w| ≤ 6 * ‖u‖ * ‖v‖ * ‖w‖ := by
      intro u v w
      have hu0 := PiLp.norm_apply_le u 0
      have hu1 := PiLp.norm_apply_le u 1
      have hu2 := PiLp.norm_apply_le u 2
      have hv0 := PiLp.norm_apply_le v 0
      have hv1 := PiLp.norm_apply_le v 1
      have hv2 := PiLp.norm_apply_le v 2
      have hw0 := PiLp.norm_apply_le w 0
      have hw1 := PiLp.norm_apply_le w 1
      have hw2 := PiLp.norm_apply_le w 2
      simp only [Real.norm_eq_abs] at hu0 hu1 hu2 hv0 hv1 hv2 hw0 hw1 hw2
      have hp : ∀ (a b c A B C : ℝ), |a| ≤ A → |b| ≤ B → |c| ≤ C → 0 ≤ A → 0 ≤ B → 0 ≤ C →
          |a * b * c| ≤ A * B * C := by
        intro a b c A B C ha hb hc hA hB hC
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul ha hb (abs_nonneg b) hA) hc (abs_nonneg c) (mul_nonneg hA hB)
      have hNu := norm_nonneg u
      have hNv := norm_nonneg v
      have hNw := norm_nonneg w
      have h1 := hp (u 0) (v 1) (w 2) ‖u‖ ‖v‖ ‖w‖ hu0 hv1 hw2 hNu hNv hNw
      have h2 := hp (u 0) (v 2) (w 1) ‖u‖ ‖v‖ ‖w‖ hu0 hv2 hw1 hNu hNv hNw
      have h3 := hp (u 1) (v 0) (w 2) ‖u‖ ‖v‖ ‖w‖ hu1 hv0 hw2 hNu hNv hNw
      have h4 := hp (u 1) (v 2) (w 0) ‖u‖ ‖v‖ ‖w‖ hu1 hv2 hw0 hNu hNv hNw
      have h5 := hp (u 2) (v 0) (w 1) ‖u‖ ‖v‖ ‖w‖ hu2 hv0 hw1 hNu hNv hNw
      have h6 := hp (u 2) (v 1) (w 0) ‖u‖ ‖v‖ ‖w‖ hu2 hv1 hw0 hNu hNv hNw
      rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
      unfold det3Vec
      constructor <;> linarith

    have hTrigLk_approx : ∀ (H : ℝ), 2 ≤ H →
        |gaussLinking (slide2TrigLoop H) R_in.curve - 1| ≤ (72 * M₁ + 2) / H := by
      intro H hH2
      have hH_pos : 0 < H := by linarith
      set c : ℝ := 27 * Real.pi / 31
      let K_H : ℝ → ℝ → ℝ := fun θ t =>
        det3Vec (deriv (slide2TrigLoop H) θ) (deriv R_in.curve t)
          (slide2TrigLoop H θ - R_in.curve t) / ‖slide2TrigLoop H θ - R_in.curve t‖ ^ 3
      let I_H : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..(2 * Real.pi), K_H θ t
      have hDisjH : ∀ θ t : ℝ, slide2TrigLoop H θ ≠ R_in.curve t := by
        intro θ t
        simpa using hHomDisj H hH2 1 ⟨zero_le_one, le_rfl⟩ θ t
      have hK_cont : Continuous (Function.uncurry K_H) := by
        have hd1 : Continuous (fun p : ℝ × ℝ => deriv (slide2TrigLoop H) p.1) :=
          ((hTrigSmooth H).continuous_deriv (by decide)).comp continuous_fst
        have hd2 : Continuous (fun p : ℝ × ℝ => deriv R_in.curve p.2) :=
          (R_in.smooth.continuous_deriv (by decide)).comp continuous_snd
        have hdiff : Continuous (fun p : ℝ × ℝ => slide2TrigLoop H p.1 - R_in.curve p.2) :=
          ((hTrigSmooth H).continuous.comp continuous_fst).sub
            (R_in.smooth.continuous.comp continuous_snd)
        have hdet : Continuous (fun p : ℝ × ℝ =>
            det3Vec (deriv (slide2TrigLoop H) p.1) (deriv R_in.curve p.2)
              (slide2TrigLoop H p.1 - R_in.curve p.2)) := by
          unfold det3Vec
          have pr : ∀ (j : Fin 3) {f : ℝ × ℝ → R3}, Continuous f → Continuous (fun p => f p j) :=
            fun j _ hf => (inscribedProjR3 j).continuous.comp hf
          exact (((pr 0 hd1).mul (((pr 1 hd2).mul (pr 2 hdiff)).sub ((pr 2 hd2).mul (pr 1 hdiff)))).sub
                 ((pr 1 hd1).mul (((pr 0 hd2).mul (pr 2 hdiff)).sub ((pr 2 hd2).mul (pr 0 hdiff))))).add
                 ((pr 2 hd1).mul (((pr 0 hd2).mul (pr 1 hdiff)).sub ((pr 1 hd2).mul (pr 0 hdiff))))
        exact hdet.div ((hdiff.norm).pow 3) fun p =>
          pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hDisjH p.1 p.2)))
      have hI_cont : Continuous I_H :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont 0 (2 * Real.pi)
      have hI_per : Function.Periodic I_H (2 * Real.pi) := by
        intro θ
        dsimp [I_H, K_H]
        simp only [hDerivTrig_per H θ, hTrigPer H θ]
      have hShift : ∫ θ in (0 : ℝ)..(2 * Real.pi), I_H θ =
          ∫ ψ in (-Real.pi)..Real.pi, I_H (ψ + c) := by
        rw [intervalIntegral.integral_comp_add_right I_H c]
        have hper := hI_per.intervalIntegral_add_eq (-Real.pi + c) 0
        simpa [show -Real.pi + c + 2 * Real.pi = Real.pi + c by ring] using hper.symm
      have hIc_cont : Continuous (fun ψ : ℝ => I_H (ψ + c)) :=
        hI_cont.comp (continuous_id.add continuous_const)
      have hIc_int : ∀ a b : ℝ,
          IntervalIntegrable (fun ψ : ℝ => I_H (ψ + c)) MeasureTheory.volume a b :=
        fun a b => hIc_cont.intervalIntegrable a b
      have hSplitA := intervalIntegral.integral_add_adjacent_intervals
        (hIc_int (-Real.pi) (1 / 10))
        (hIc_int (1 / 10) Real.pi)
      have hSplitB := intervalIntegral.integral_add_adjacent_intervals
        (hIc_int (1 / 10) (Real.pi / 2))
        (hIc_int (Real.pi / 2) Real.pi)

      let Z_H : ℝ → ℝ := fun ψ => H * (80 * (1 - Real.cos ψ) - 1)
      let F : ℝ → ℝ := fun z => z / Real.sqrt (9 / 16 + z ^ 2)
      have hActive_I : ∀ ψ ∈ Set.Icc (1 / 10 : ℝ) (Real.pi / 2),
          I_H (ψ + c) =
            (2 * Real.pi) * (((9 / 16 : ℝ) * (80 * H * Real.sin ψ)) /
              (Real.sqrt (9 / 16 + (Z_H ψ) ^ 2)) ^ 3) := by
        intro ψ ⟨hψ_lo, hψ_hi⟩
        have hPi_lo := Real.pi_gt_d4
        have hEvEq : slide2TrigLoop H =ᶠ[nhds (ψ + c)]
            (fun θ => BraidClosure.mkR3 0 0 (Z_H (θ - c))) := by
          filter_upwards [Ioo_mem_nhds (show 1 / 20 + c < ψ + c by linarith)
            (show ψ + c < Real.pi - 1 / 20 + c by linarith)] with θ' hθ'
          have hsin' : (1 / 32 : ℝ) < Real.sin (θ' - c) :=
            lt_of_lt_of_le hSin_gt_1_20
              (hSin_pos_on_Icc (1 / 20) (θ' - c) (by norm_num) (by linarith)
                (by linarith [hθ'.1]) (by linarith [hθ'.2]))
          unfold slide2TrigLoop
          change BraidClosure.mkR3 (-H * Real.smoothTransition (1 / 2 - 16 * Real.sin (θ' - c)))
              0 (Z_H (θ' - c)) = BraidClosure.mkR3 0 0 (Z_H (θ' - c))
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
        have hVal : slide2TrigLoop H (ψ + c) = BraidClosure.mkR3 0 0 (Z_H ψ) := by
          have := hEvEq.eq_of_nhds
          simpa [add_sub_cancel_right] using this
        have hDerivZ : HasDerivAt (fun θ => Z_H (θ - c)) (80 * H * Real.sin ψ) (ψ + c) := by
          dsimp [Z_H]
          have hsub : HasDerivAt (fun θ => θ - c) 1 (ψ + c) :=
            (hasDerivAt_id (ψ + c)).sub_const c
          have hcos : HasDerivAt (fun θ => Real.cos (θ - c)) (-Real.sin ψ) (ψ + c) := by
            have hc := hsub.cos
            rw [add_sub_cancel_right, mul_one] at hc
            exact hc
          have h1 : HasDerivAt (fun θ => 80 * (1 - Real.cos (θ - c)) - 1) (80 * Real.sin ψ) (ψ + c) := by
            have h1raw := (((hasDerivAt_const (ψ + c) (1 : ℝ)).sub hcos).const_mul 80).sub_const 1
            convert h1raw using 1
            ring
          simpa [mul_assoc, mul_left_comm, mul_comm] using h1.const_mul H
        have hDerivLoop : deriv (slide2TrigLoop H) (ψ + c) =
            BraidClosure.mkR3 0 0 (80 * H * Real.sin ψ) := by
          rw [hEvEq.deriv_eq]
          exact (hMkR3_hasDerivAt _ _ _ 0 0 (80 * H * Real.sin ψ) (ψ + c)
            (hasDerivAt_const _ 0) (hasDerivAt_const _ 0) hDerivZ).deriv
        have hConstK : ∀ t : ℝ, K_H (ψ + c) t =
            ((9 / 16 : ℝ) * (80 * H * Real.sin ψ)) / (Real.sqrt (9 / 16 + (Z_H ψ) ^ 2)) ^ 3 := by
          intro t
          dsimp [K_H]
          rw [hDerivLoop, hDerivRin t, hVal, hRin t]
          have hNormDiff : ‖BraidClosure.mkR3 0 0 (Z_H ψ) -
              BraidClosure.mkR3 ((3 / 4) * Real.cos t) ((3 / 4) * Real.sin t) 0‖ =
              Real.sqrt (9 / 16 + (Z_H ψ) ^ 2) := by
            have hsq : ‖BraidClosure.mkR3 0 0 (Z_H ψ) -
                BraidClosure.mkR3 ((3 / 4) * Real.cos t) ((3 / 4) * Real.sin t) 0‖ ^ 2 =
                9 / 16 + (Z_H ψ) ^ 2 := by
              rw [hNormR3_sq]
              simp only [PiLp.sub_apply, BraidClosure.mkR3, Fin.val_zero, ↓reduceIte, Fin.val_one,
                one_ne_zero, Fin.isValue, show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
                show (2 : ℕ) ≠ 1 by decide]
              calc (0 - (3 / 4 : ℝ) * Real.cos t) ^ 2 + (0 - (3 / 4 : ℝ) * Real.sin t) ^ 2 +
                    (Z_H ψ - 0) ^ 2
                  = (9 / 16 : ℝ) * (Real.sin t ^ 2 + Real.cos t ^ 2) + (Z_H ψ) ^ 2 := by ring
                _ = 9 / 16 + (Z_H ψ) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
            rw [← Real.sqrt_sq (norm_nonneg _), hsq]
          have hDetVal : det3Vec (BraidClosure.mkR3 0 0 (80 * H * Real.sin ψ))
              (BraidClosure.mkR3 (-(3 / 4) * Real.sin t) ((3 / 4) * Real.cos t) 0)
              (BraidClosure.mkR3 0 0 (Z_H ψ) -
                BraidClosure.mkR3 ((3 / 4) * Real.cos t) ((3 / 4) * Real.sin t) 0) =
              (9 / 16 : ℝ) * (80 * H * Real.sin ψ) := by
            unfold det3Vec
            simp only [PiLp.sub_apply, BraidClosure.mkR3, Fin.val_zero, ↓reduceIte, Fin.val_one,
              one_ne_zero, Fin.isValue, show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
              show (2 : ℕ) ≠ 1 by decide]
            calc 0 * ((3 / 4) * Real.cos t * (Z_H ψ - 0) - 0 * (0 - (3 / 4) * Real.sin t)) -
                  0 * (-(3 / 4) * Real.sin t * (Z_H ψ - 0) - 0 * (0 - (3 / 4) * Real.cos t)) +
                  80 * H * Real.sin ψ * (-(3 / 4) * Real.sin t * (0 - (3 / 4) * Real.sin t) -
                    (3 / 4) * Real.cos t * (0 - (3 / 4) * Real.cos t))
                = (9 / 16 : ℝ) * (Real.sin t ^ 2 + Real.cos t ^ 2) * (80 * H * Real.sin ψ) := by ring
              _ = (9 / 16 : ℝ) * (80 * H * Real.sin ψ) := by rw [Real.sin_sq_add_cos_sq, mul_one]
          rw [hNormDiff, hDetVal]
        dsimp [I_H]
        simp only [hConstK, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

      have hFTC_F : ∀ ψ : ℝ,
          HasDerivAt (fun x => F (Z_H x))
            (((9 / 16 : ℝ) * (80 * H * Real.sin ψ)) / (Real.sqrt (9 / 16 + (Z_H ψ) ^ 2)) ^ 3) ψ := by
        intro ψ
        set z : ℝ := Z_H ψ
        have ha_pos : 0 < (9 / 16 : ℝ) + z ^ 2 := by positivity
        have hsqrt_pos : 0 < Real.sqrt (9 / 16 + z ^ 2) := Real.sqrt_pos.mpr ha_pos
        have hsq_deriv : HasDerivAt (fun w : ℝ => (9 / 16 : ℝ) + w ^ 2) (2 * z) z := by
          simpa using (hasDerivAt_pow 2 z).const_add (9 / 16 : ℝ)
        have hsqrt_deriv : HasDerivAt (fun w : ℝ => Real.sqrt (9 / 16 + w ^ 2))
            ((2 * z) / (2 * Real.sqrt (9 / 16 + z ^ 2))) z :=
          hsq_deriv.sqrt ha_pos.ne'
        have hF_deriv : HasDerivAt F ((9 / 16 : ℝ) / (Real.sqrt (9 / 16 + z ^ 2)) ^ 3) z := by
          set s : ℝ := Real.sqrt (9 / 16 + z ^ 2)
          have hs_ne : s ≠ 0 := hsqrt_pos.ne'
          have hs_sq : s ^ 2 = 9 / 16 + z ^ 2 := Real.sq_sqrt ha_pos.le
          have hraw : HasDerivAt F ((1 * s - z * ((2 * z) / (2 * s))) / s ^ 2) z :=
            (hasDerivAt_id z).div hsqrt_deriv hs_ne
          refine hraw.congr_deriv ?_
          calc (1 * s - z * ((2 * z) / (2 * s))) / s ^ 2
              = (s ^ 2 - z ^ 2) / s ^ 3 := by field_simp [hs_ne]
            _ = (9 / 16 : ℝ) / s ^ 3 := by rw [hs_sq]; ring
        have hZ_deriv : HasDerivAt Z_H (80 * H * Real.sin ψ) ψ := by
          dsimp [Z_H]
          have h1 : HasDerivAt (fun x => 80 * (1 - Real.cos x) - 1) (80 * Real.sin ψ) ψ := by
            simpa using (((hasDerivAt_const ψ (1 : ℝ)).sub (Real.hasDerivAt_cos ψ)).const_mul 80).sub_const 1
          simpa [mul_assoc, mul_left_comm, mul_comm] using h1.const_mul H
        have hcomp : HasDerivAt (F ∘ Z_H)
            (((9 / 16 : ℝ) / (Real.sqrt (9 / 16 + (Z_H ψ) ^ 2)) ^ 3) * (80 * H * Real.sin ψ)) ψ :=
          HasDerivAt.comp ψ hF_deriv hZ_deriv
        change HasDerivAt (fun x => F (Z_H x)) _ ψ at hcomp
        exact hcomp.congr_deriv (by ring)

      have hActive_eval : (1 / (4 * Real.pi)) * ∫ ψ in (1 / 10 : ℝ)..(Real.pi / 2), I_H (ψ + c) =
          (1 / 2 : ℝ) * (F (Z_H (Real.pi / 2)) - F (Z_H (1 / 10))) := by
        have hPi_lo := Real.pi_gt_d4
        have hle : (1 / 10 : ℝ) ≤ Real.pi / 2 := by linarith
        have hCongr : ∫ ψ in (1 / 10 : ℝ)..(Real.pi / 2), I_H (ψ + c) =
            ∫ ψ in (1 / 10 : ℝ)..(Real.pi / 2),
              (2 * Real.pi) * (((9 / 16 : ℝ) * (80 * H * Real.sin ψ)) /
                (Real.sqrt (9 / 16 + (Z_H ψ) ^ 2)) ^ 3) := by
          apply intervalIntegral.integral_congr
          intro ψ hψ
          rw [Set.uIcc_of_le hle] at hψ
          exact hActive_I ψ hψ
        have hContDeriv : Continuous (fun ψ : ℝ =>
            ((9 / 16 : ℝ) * (80 * H * Real.sin ψ)) / (Real.sqrt (9 / 16 + (Z_H ψ) ^ 2)) ^ 3) := by
          have hZ_cont : Continuous Z_H :=
            continuous_const.mul ((continuous_const.mul (continuous_const.sub Real.continuous_cos)).sub continuous_const)
          refine ((continuous_const.mul (continuous_const.mul Real.continuous_sin)).div
            (((continuous_const.add (hZ_cont.pow 2)).sqrt).pow 3) fun x => ?_)
          exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [hCongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFTC_F x)
            (hContDeriv.intervalIntegrable _ _)]
        field_simp [Real.pi_ne_zero]
        ring

      have hF_close : ∀ w : ℝ, 1 ≤ w → 0 ≤ 1 - F w ∧ 1 - F w ≤ 1 / w := by
        intro w hw1
        have hw_pos : 0 < w := by linarith
        have ha_pos : 0 < (9 / 16 : ℝ) + w ^ 2 := by positivity
        have hsqrt_ge : w ≤ Real.sqrt (9 / 16 + w ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hw_pos.le]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsqrt_pos : 0 < Real.sqrt (9 / 16 + w ^ 2) := by linarith
        dsimp [F]
        constructor
        · rw [sub_nonneg, div_le_one hsqrt_pos]
          exact hsqrt_ge
        · have hdiff_eq : (Real.sqrt (9 / 16 + w ^ 2) - w) * (Real.sqrt (9 / 16 + w ^ 2) + w) = 9 / 16 := by
            calc (Real.sqrt (9 / 16 + w ^ 2) - w) * (Real.sqrt (9 / 16 + w ^ 2) + w)
                = (Real.sqrt (9 / 16 + w ^ 2)) ^ 2 - w ^ 2 := by ring
              _ = 9 / 16 + w ^ 2 - w ^ 2 := by rw [Real.sq_sqrt ha_pos.le]
              _ = 9 / 16 := by ring
          have hnum_le : Real.sqrt (9 / 16 + w ^ 2) - w ≤ 1 := by
            nlinarith
          have h1_sub : 1 - w / Real.sqrt (9 / 16 + w ^ 2) =
              (Real.sqrt (9 / 16 + w ^ 2) - w) / Real.sqrt (9 / 16 + w ^ 2) := by
            field_simp [hsqrt_pos.ne']
          rw [h1_sub, div_le_div_iff₀ hsqrt_pos hw_pos]
          nlinarith

      have hActive_err : |(1 / 2 : ℝ) * (F (Z_H (Real.pi / 2)) - F (Z_H (1 / 10))) - 1| ≤ 2 / H := by
        have hz_hi : Z_H (Real.pi / 2) = 79 * H := by
          dsimp [Z_H]; rw [Real.cos_pi_div_two]; ring
        have hz_lo_neg : (3 / 5 : ℝ) * H ≤ -Z_H (1 / 10) := by
          dsimp [Z_H]
          have hcos : 1 - (1 / 10 : ℝ) ^ 2 / 2 ≤ Real.cos (1 / 10) := Real.one_sub_sq_div_two_le_cos
          nlinarith
        set w₁ : ℝ := 79 * H
        set w₂ : ℝ := -Z_H (1 / 10)
        have hw₁_ge1 : 1 ≤ w₁ := by dsimp [w₁]; linarith
        have hw₂_ge1 : 1 ≤ w₂ := by linarith
        have hF_odd : F (Z_H (1 / 10)) = -F w₂ := by
          have hz_eq : Z_H (1 / 10) = -w₂ := by dsimp [w₂]; ring
          rw [hz_eq]
          dsimp [F]
          rw [neg_sq, neg_div]
        rw [hz_hi, hF_odd]
        obtain ⟨h1_lo, h1_hi⟩ := hF_close w₁ hw₁_ge1
        obtain ⟨h2_lo, h2_hi⟩ := hF_close w₂ hw₂_ge1
        have hw₁_inv : 1 / w₁ ≤ 1 / H :=
          one_div_le_one_div_of_le hH_pos (by dsimp [w₁]; linarith)
        have hw₂_inv : 1 / w₂ ≤ 2 / H := by
          rw [div_le_div_iff₀ (by linarith : 0 < w₂) hH_pos]
          linarith
        have h1H_nn : (0 : ℝ) ≤ 1 / H := by positivity
        have h2H_eq : (2 : ℝ) / H = 2 * (1 / H) := by ring
        rw [abs_le]
        constructor <;> linarith

      have hComp_dist : ∀ ψ : ℝ,
          (ψ ∈ Set.Icc (-Real.pi) (1 / 10) ∨ ψ ∈ Set.Icc (Real.pi / 2) Real.pi) →
          ∀ t : ℝ, (1 / 2 : ℝ) * H ≤ ‖slide2TrigLoop H (ψ + c) - R_in.curve t‖ := by
        intro ψ hψ t
        have hψ_diff : ψ + c - 27 * Real.pi / 31 = ψ := by dsimp [c]; ring
        by_cases hBig : Real.pi / 2 ≤ |ψ| ∧ |ψ| ≤ Real.pi
        · have hcos_np : Real.cos ψ ≤ 0 := by
            rw [← Real.cos_abs]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le hBig.1 (by linarith [hBig.2, Real.pi_pos])
          have hz_ge : (1 / 2 : ℝ) * H ≤ |(slide2TrigLoop H (ψ + c) - R_in.curve t) 2| := by
            rw [hRin t]
            unfold slide2TrigLoop
            simp only [PiLp.sub_apply, BraidClosure.mkR3, Fin.isValue,
              show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
              show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hψ_diff, sub_zero]
            rw [abs_of_nonneg (by nlinarith)]
            nlinarith
          have hNorm2 := PiLp.norm_apply_le (slide2TrigLoop H (ψ + c) - R_in.curve t) 2
          rw [Real.norm_eq_abs] at hNorm2
          exact le_trans hz_ge hNorm2
        · have hSmall : -Real.pi / 2 ≤ ψ ∧ ψ ≤ 1 / 10 := by
            rcases hψ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · by_cases hlt : ψ < -Real.pi / 2
              · exfalso; apply hBig
                rw [abs_of_neg (by linarith [Real.pi_pos])]
                exact ⟨by linarith, by linarith⟩
              · exact ⟨by linarith, h2⟩
            · exfalso; apply hBig
              rw [abs_of_nonneg (by linarith [Real.pi_pos])]
              exact ⟨h1, h2⟩
          by_cases hMid : ψ ≤ -1 / 10
          · have hsin_neg : (1 / 16 : ℝ) < -Real.sin ψ := by
              rw [← Real.sin_neg]
              have hPi_lo := Real.pi_gt_d4
              have h1 : (1 / 16 : ℝ) < Real.sin (1 / 10) := by linarith [hSin_gt_1_10]
              exact lt_of_lt_of_le h1
                (hSin_pos_on_Icc (1 / 10) (-ψ) (by norm_num) (by linarith)
                  (by linarith) (by linarith [hSmall.1]))
            have hx_ge : (1 / 2 : ℝ) * H ≤ |(slide2TrigLoop H (ψ + c) - R_in.curve t) 0| := by
              rw [hRin t]
              unfold slide2TrigLoop
              simp only [PiLp.sub_apply, BraidClosure.mkR3, Fin.val_zero, ↓reduceIte, hψ_diff]
              rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
              have hcos_hi : Real.cos t ≤ 1 := Real.cos_le_one t
              have hcos_lo : -1 ≤ Real.cos t := Real.neg_one_le_cos t
              rw [abs_of_nonpos (by linarith)]
              linarith
            have hNorm0 := PiLp.norm_apply_le (slide2TrigLoop H (ψ + c) - R_in.curve t) 0
            rw [Real.norm_eq_abs] at hNorm0
            exact le_trans hx_ge hNorm0
          · push_neg at hMid
            have hcos_bd : 1 - ψ ^ 2 / 2 ≤ Real.cos ψ := Real.one_sub_sq_div_two_le_cos
            have hsq : ψ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [hSmall.2]
            have hz_ge : (1 / 2 : ℝ) * H ≤ |(slide2TrigLoop H (ψ + c) - R_in.curve t) 2| := by
              rw [hRin t]
              unfold slide2TrigLoop
              simp only [PiLp.sub_apply, BraidClosure.mkR3, Fin.isValue,
                show (2 : Fin 3).val = 2 from rfl, OfNat.ofNat_ne_zero,
                show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hψ_diff, sub_zero]
              rw [abs_of_nonpos (by nlinarith)]
              nlinarith
            have hNorm2 := PiLp.norm_apply_le (slide2TrigLoop H (ψ + c) - R_in.curve t) 2
            rw [Real.norm_eq_abs] at hNorm2
            exact le_trans hz_ge hNorm2

      have hComp_I_bound : ∀ ψ : ℝ,
          (ψ ∈ Set.Icc (-Real.pi) (1 / 10) ∨ ψ ∈ Set.Icc (Real.pi / 2) Real.pi) →
          ‖I_H (ψ + c)‖ ≤ (2 * Real.pi) * (24 * M₁ / H) := by
        intro ψ hψ
        have hK_le : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖K_H (ψ + c) t‖ ≤ 24 * M₁ / H := by
          intro t _
          rw [Real.norm_eq_abs]
          dsimp [K_H]
          set d : R3 := slide2TrigLoop H (ψ + c) - R_in.curve t
          have hd_ge : (1 / 2 : ℝ) * H ≤ ‖d‖ := hComp_dist ψ hψ t
          have hd_pos : 0 < ‖d‖ := by linarith
          rw [abs_div, abs_of_pos (pow_pos hd_pos 3)]
          have hdet := hDet3_bound (deriv (slide2TrigLoop H) (ψ + c)) (deriv R_in.curve t) d
          have hdu := hDerivTrig_le H hH_pos.le (ψ + c)
          have hdv := hDerivRin_le t
          have hnum : |det3Vec (deriv (slide2TrigLoop H) (ψ + c)) (deriv R_in.curve t) d| ≤
              6 * (H * M₁) * ‖d‖ := by
            calc |det3Vec (deriv (slide2TrigLoop H) (ψ + c)) (deriv R_in.curve t) d|
                ≤ 6 * ‖deriv (slide2TrigLoop H) (ψ + c)‖ * ‖deriv R_in.curve t‖ * ‖d‖ := hdet
              _ ≤ 6 * (H * M₁) * 1 * ‖d‖ := by
                  apply mul_le_mul_of_nonneg_right _ hd_pos.le
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hdu (by norm_num)) hdv
                    (norm_nonneg _) (by positivity)
              _ = 6 * (H * M₁) * ‖d‖ := by ring
          calc |det3Vec (deriv (slide2TrigLoop H) (ψ + c)) (deriv R_in.curve t) d| / ‖d‖ ^ 3
              ≤ (6 * (H * M₁) * ‖d‖) / ‖d‖ ^ 3 :=
                  div_le_div_of_nonneg_right hnum (by positivity)
            _ = (6 * H * M₁) / ‖d‖ ^ 2 := by
                  field_simp [hd_pos.ne']
            _ ≤ (6 * H * M₁) / ((1 / 2 : ℝ) * H) ^ 2 := by
                  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                  exact pow_le_pow_left₀ (by positivity) hd_ge 2
            _ = 24 * M₁ / H := by
                  field_simp [hH_pos.ne']
                  ring
        have hraw := intervalIntegral.norm_integral_le_of_norm_le_const hK_le
        rw [sub_zero, abs_of_pos Real.two_pi_pos] at hraw
        linarith

      have hPi_lo := Real.pi_gt_d4
      have hPi_hi := Real.pi_lt_d4
      have hComp1_le : ‖∫ ψ in (-Real.pi)..(1 / 10 : ℝ), I_H (ψ + c)‖ ≤
          4 * ((2 * Real.pi) * (24 * M₁ / H)) := by
        have hle : (-Real.pi : ℝ) ≤ 1 / 10 := by linarith
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := -Real.pi) (b := 1 / 10) (C := (2 * Real.pi) * (24 * M₁ / H))
          (f := fun ψ => I_H (ψ + c))
          (fun ψ hψ => by
            rw [Set.uIoc_of_le hle] at hψ
            exact hComp_I_bound ψ (Or.inl ⟨hψ.1.le, hψ.2⟩))
        have habs : |1 / 10 - (-Real.pi)| ≤ 4 := by
          rw [abs_of_pos (by linarith)]; linarith
        nlinarith [show (0 : ℝ) ≤ (2 * Real.pi) * (24 * M₁ / H) by positivity]

      have hComp2_le : ‖∫ ψ in (Real.pi / 2)..Real.pi, I_H (ψ + c)‖ ≤
          2 * ((2 * Real.pi) * (24 * M₁ / H)) := by
        have hle : Real.pi / 2 ≤ Real.pi := by linarith
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := Real.pi / 2) (b := Real.pi) (C := (2 * Real.pi) * (24 * M₁ / H))
          (f := fun ψ => I_H (ψ + c))
          (fun ψ hψ => by
            rw [Set.uIoc_of_le hle] at hψ
            exact hComp_I_bound ψ (Or.inr ⟨hψ.1.le, hψ.2⟩))
        have habs : |Real.pi - Real.pi / 2| ≤ 2 := by
          rw [abs_of_pos (by linarith)]; linarith
        nlinarith [show (0 : ℝ) ≤ (2 * Real.pi) * (24 * M₁ / H) by positivity]

      have hFullEq : gaussLinking (slide2TrigLoop H) R_in.curve - 1 =
          ((1 / 2 : ℝ) * (F (Z_H (Real.pi / 2)) - F (Z_H (1 / 10))) - 1) +
          (1 / (4 * Real.pi)) * (∫ ψ in (-Real.pi)..(1 / 10 : ℝ), I_H (ψ + c)) +
          (1 / (4 * Real.pi)) * (∫ ψ in (Real.pi / 2)..Real.pi, I_H (ψ + c)) := by
        change (1 / (4 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), I_H θ) - 1 = _
        rw [hShift, ← hSplitA, ← hSplitB]
        have hAct := hActive_eval
        linarith
      rw [hFullEq]
      simp only [Real.norm_eq_abs] at hComp1_le hComp2_le
      have h4pi_pos : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
      have hC1 : |(1 / (4 * Real.pi)) * ∫ ψ in (-Real.pi)..(1 / 10 : ℝ), I_H (ψ + c)| ≤ 48 * M₁ / H := by
        rw [abs_mul, abs_of_pos h4pi_pos]
        calc (1 / (4 * Real.pi)) * |∫ ψ in (-Real.pi)..(1 / 10 : ℝ), I_H (ψ + c)|
            ≤ (1 / (4 * Real.pi)) * (4 * ((2 * Real.pi) * (24 * M₁ / H))) :=
                mul_le_mul_of_nonneg_left hComp1_le h4pi_pos.le
          _ = 48 * M₁ / H := by field_simp [Real.pi_ne_zero]; ring
      have hC2 : |(1 / (4 * Real.pi)) * ∫ ψ in (Real.pi / 2)..Real.pi, I_H (ψ + c)| ≤ 24 * M₁ / H := by
        rw [abs_mul, abs_of_pos h4pi_pos]
        calc (1 / (4 * Real.pi)) * |∫ ψ in (Real.pi / 2)..Real.pi, I_H (ψ + c)|
            ≤ (1 / (4 * Real.pi)) * (2 * ((2 * Real.pi) * (24 * M₁ / H))) :=
                mul_le_mul_of_nonneg_left hComp2_le h4pi_pos.le
          _ = 24 * M₁ / H := by field_simp [Real.pi_ne_zero]; ring
      calc |((1 / 2 : ℝ) * (F (Z_H (Real.pi / 2)) - F (Z_H (1 / 10))) - 1) +
              (1 / (4 * Real.pi)) * (∫ ψ in (-Real.pi)..(1 / 10 : ℝ), I_H (ψ + c)) +
              (1 / (4 * Real.pi)) * (∫ ψ in (Real.pi / 2)..Real.pi, I_H (ψ + c))|
          ≤ |(1 / 2 : ℝ) * (F (Z_H (Real.pi / 2)) - F (Z_H (1 / 10))) - 1| +
            |(1 / (4 * Real.pi)) * (∫ ψ in (-Real.pi)..(1 / 10 : ℝ), I_H (ψ + c))| +
            |(1 / (4 * Real.pi)) * (∫ ψ in (Real.pi / 2)..Real.pi, I_H (ψ + c))| :=
              le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 2 / H + 48 * M₁ / H + 24 * M₁ / H := by linarith
        _ = (72 * M₁ + 2) / H := by ring

    refine ⟨R_in, hRin, ?_⟩
    by_contra hNe
    set δ : ℝ := |gaussLinking B_sub.curve R_in.curve - 1|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hNe)
    let H₀ : ℝ := max 2 ((144 * M₁ + 4) / δ)
    have hH₀_ge2 : 2 ≤ H₀ := le_max_left _ _
    have hH₀_pos : 0 < H₀ := by linarith
    have hH₀_big : (144 * M₁ + 4) / δ ≤ H₀ := le_max_right _ _
    have hEst : δ ≤ (72 * M₁ + 2) / H₀ := by
      dsimp [δ]
      rw [hLk_eq_trig H₀ hH₀_ge2]
      exact hTrigLk_approx H₀ hH₀_ge2
    have hMul1 : δ * H₀ ≤ 72 * M₁ + 2 := (le_div_iff₀ hH₀_pos).mp hEst
    have hMul2 : 144 * M₁ + 4 ≤ δ * H₀ := by
      have := (div_le_iff₀ hδ_pos).mp hH₀_big
      linarith
    linarith

  obtain ⟨R_in, hRin, hLk⟩ := hStage3

  
  
  
  have hDisjB_rin : Disjoint (Set.range B_sub.curve) rInTorus3 := by
    rw [hB_sub]
    exact hDisj_sub_rin_raw
  have hDisjAfter_av : Disjoint (Set.range B_after.curve) (rbgTorus3 ∪ Set.range G₈.curve) := by
    rw [hB_after]
    exact hDisj_after_raw
  have hDisjB_av : Disjoint (Set.range B_sub.curve) (rbgTorus3 ∪ Set.range G₈.curve) := by
    have hSubEnv : Set.range B_sub.curve ⊆
        plPolyImage slide2SubdivVerts ∪
          ⋃ k : Fin slide2SubdivVerts.length, cornerTri slide2SubdivVerts (1 / 1024 : ℝ) k := by
      rw [hB_sub]
      exact corner_round_avoidance_and_radius_tools.1 slide2SubdivVerts (1 / 1024 : ℝ)
        hSimp_sub.1 (by norm_num) (by norm_num)
    apply Disjoint.mono_left hSubEnv
    rw [Set.disjoint_union_left, hImg_sub]
    exact ⟨hDisj_prep_pl, Set.disjoint_iUnion_left.mpr hDisj_sub_ct⟩

  exact ⟨B_sub, R_in, hSimp_sub, hValid_sub, hB_sub, hRin, hStep1,
    hDisjB_rin, hDisj_G_rin, hDisjB_av, hDisjAfter_av, hDisj_shell, hLk⟩

