import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slide2_band_box_and_handle_slide (hBand : GeneralBandSumStepProp)
    (B_sub G₈ R_in : Knot)
    (hSimp_sub : IsSimplePoly slide2SubdivVerts)
    (hValid_sub : ValidRoundingRadius slide2SubdivVerts (1 / 1024 : ℝ))
    (hB_sub : B_sub.curve = smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ))
    (hRin : IsInnerRLongitude R_in)
    (hClosed : IsClosed (rbgTorus3 ∪ Set.range G₈.curve))
    (hDisjB_rin : Disjoint (Set.range B_sub.curve) rInTorus3)
    (hDisjG_rin : Disjoint (Set.range G₈.curve) rInTorus3)
    (hDisjB_av : Disjoint (Set.range B_sub.curve) (rbgTorus3 ∪ Set.range G₈.curve))
    (hDisjShell_av : Disjoint slide2SafeShell (rbgTorus3 ∪ Set.range G₈.curve))
    (hLk : gaussLinking B_sub.curve R_in.curve = 1) :
    ∃ (r_tube : ℝ) (K_sum : Knot) (τ₁ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
      0 < r_tube ∧
      r_tube ≤ 1 / 4096 ∧
      RBGAnnulusStep B_sub (-2) G₈ 0 K_sum 0 G₈ 0 ∧
      IsRBGBandSumWitness B_sub (-2) R_in 0 K_sum 0
        (rbgTorus3 ∪ Set.range G₈.curve)
        τ₁ (slide2Tau2 r_tube) τ_sum 1 (slide2BetaBox r_tube)
        (slide2Delta1 r_tube) r_tube (Real.pi / 2) Real.pi (3 * Real.pi / 2)
        σ₁ σ₂ γ₁ γ₂ :=
by
  
  
  
  have hChiAll : ContDiff ℝ (⊤ : ℕ∞) slide2ChiInt ∧
      (∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1) ∧
      (∀ x : ℝ, 0 ≤ slide2ChiInt x ∧ slide2ChiInt x ≤ 1) ∧
      (∀ x : ℝ, HasDerivAt slide2ChiInt ((4 / 3 : ℝ) * slide2Psi0 x) x) ∧
      (∀ x : ℝ, 0 ≤ (4 / 3 : ℝ) * slide2Psi0 x ∧ (4 / 3 : ℝ) * slide2Psi0 x ≤ 4 / 3) := by
    clear hClosed hDisjB_rin hDisjG_rin hDisjB_av hDisjShell_av hLk hB_sub hRin
      hSimp_sub hValid_sub hBand B_sub G₈ R_in
    have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      have hST : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
      exact ((hST.add contDiff_const).sub (hST.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
          Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
    have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    have hSymm_bd : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x
      unfold symmStep
      have h0 := Real.smoothTransition.nonneg x
      have h1 := Real.smoothTransition.le_one x
      have h2 := Real.smoothTransition.nonneg (1 - x)
      have h3 := Real.smoothTransition.le_one (1 - x)
      constructor <;> linarith
    have hSymm_add : ∀ w : ℝ, symmStep w + symmStep (1 - w) = 1 := by
      intro w; unfold symmStep; ring
    have hPsi_sm : ContDiff ℝ (⊤ : ℕ∞) slide2Psi0 := by
      unfold slide2Psi0
      exact (hSymm_sm.comp (contDiff_const.mul contDiff_id)).mul
        (hSymm_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    have hPsi_cont : Continuous slide2Psi0 := hPsi_sm.continuous
    have hPsi_bd : ∀ x : ℝ, 0 ≤ slide2Psi0 x ∧ slide2Psi0 x ≤ 1 := by
      intro x
      unfold slide2Psi0
      have ha := hSymm_bd (4 * x)
      have hb := hSymm_bd (4 * (1 - x))
      exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
    have hPsi_scaled_bd : ∀ x : ℝ, 0 ≤ (4 / 3 : ℝ) * slide2Psi0 x ∧ (4 / 3 : ℝ) * slide2Psi0 x ≤ 4 / 3 := by
      intro x; have h := hPsi_bd x; constructor <;> linarith
    have hPsi_zero_left : ∀ u : ℝ, u ≤ 0 → slide2Psi0 u = 0 := by
      intro u hu; unfold slide2Psi0; rw [hSymm_zero (4 * u) (by linarith), zero_mul]
    have hPsi_zero_right : ∀ u : ℝ, 1 ≤ u → slide2Psi0 u = 0 := by
      intro u hu; unfold slide2Psi0; rw [hSymm_zero (4 * (1 - u)) (by linarith), mul_zero]
    have hPsi_symm : ∀ u : ℝ, slide2Psi0 (1 - u) = slide2Psi0 u := by
      intro u; unfold slide2Psi0
      have hsub : 1 - (1 - u) = u := by ring
      rw [hsub, mul_comm]
    have hChiDeriv : ∀ x : ℝ, HasDerivAt slide2ChiInt ((4 / 3 : ℝ) * slide2Psi0 x) x := by
      intro x
      unfold slide2ChiInt
      have hIntDeriv : HasDerivAt (fun t => intervalIntegral slide2Psi0 0 t MeasureTheory.volume)
          (slide2Psi0 x) x :=
        intervalIntegral.integral_hasDerivAt_right
          (hPsi_cont.intervalIntegrable 0 x)
          (hPsi_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
          hPsi_cont.continuousAt
      exact hIntDeriv.const_mul (4 / 3 : ℝ)
    have hChiDiff : Differentiable ℝ slide2ChiInt := fun x => (hChiDeriv x).differentiableAt
    have hChiDerivEq : deriv slide2ChiInt = fun x => (4 / 3 : ℝ) * slide2Psi0 x := by
      funext x; exact (hChiDeriv x).deriv
    have hChiDerivSm : ContDiff ℝ (⊤ : ℕ∞) (deriv slide2ChiInt) := by
      rw [hChiDerivEq]; exact contDiff_const.mul hPsi_sm
    have hChiSm : ContDiff ℝ (⊤ : ℕ∞) slide2ChiInt := by
      rw [contDiff_infty]
      intro n
      induction n with
      | zero => exact contDiff_zero.mpr hChiDiff.continuous
      | succ m _ =>
          exact (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
            ⟨hChiDiff, by simp, hChiDerivSm.of_le (WithTop.coe_le_coe.mpr le_top)⟩
    have hIntSymm : intervalIntegral symmStep 0 1 MeasureTheory.volume = 1 / 2 := by
      have hContSymm : Continuous symmStep := hSymm_sm.continuous
      have hComp : intervalIntegral (fun w => symmStep (1 - w)) 0 1 MeasureTheory.volume =
          intervalIntegral symmStep 0 1 MeasureTheory.volume := by
        have h := intervalIntegral.integral_comp_sub_left symmStep (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
        have h10 : (1 : ℝ) - 1 = 0 := by norm_num
        have h11 : (1 : ℝ) - 0 = 1 := by norm_num
        rw [h10, h11] at h
        exact h
      have hSum : intervalIntegral (fun w => symmStep w + symmStep (1 - w)) 0 1 MeasureTheory.volume = 1 := by
        have hCongr : intervalIntegral (fun w => symmStep w + symmStep (1 - w)) 0 1 MeasureTheory.volume =
            intervalIntegral (fun _ : ℝ => (1 : ℝ)) 0 1 MeasureTheory.volume :=
          intervalIntegral.integral_congr (fun w _ => hSymm_add w)
        rw [hCongr, intervalIntegral.integral_const]
        norm_num
      have hSplit : intervalIntegral (fun w => symmStep w + symmStep (1 - w)) 0 1 MeasureTheory.volume =
          intervalIntegral symmStep 0 1 MeasureTheory.volume +
            intervalIntegral (fun w => symmStep (1 - w)) 0 1 MeasureTheory.volume :=
        intervalIntegral.integral_add (hContSymm.intervalIntegrable 0 1)
          ((hContSymm.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
      linarith
    have hIntPsi_q1 : intervalIntegral slide2Psi0 0 (1 / 4) MeasureTheory.volume = 1 / 8 := by
      have hCongr : intervalIntegral slide2Psi0 0 (1 / 4) MeasureTheory.volume =
          intervalIntegral (fun u => symmStep (4 * u)) 0 (1 / 4) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num)] at hu
        unfold slide2Psi0
        rw [hSymm_one (4 * (1 - u)) (by linarith [hu.2]), mul_one]
      have hMul := intervalIntegral.mul_integral_comp_mul_left (f := symmStep) (a := (0 : ℝ)) (b := (1 / 4 : ℝ)) (4 : ℝ)
      have h40 : (4 : ℝ) * 0 = 0 := by norm_num
      have h41 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
      rw [h40, h41, hIntSymm] at hMul
      rw [hCongr]
      linarith
    have hIntPsi_mid : intervalIntegral slide2Psi0 (1 / 4) (3 / 4) MeasureTheory.volume = 1 / 2 := by
      have hCongr : intervalIntegral slide2Psi0 (1 / 4) (3 / 4) MeasureTheory.volume =
          intervalIntegral (fun _ : ℝ => (1 : ℝ)) (1 / 4) (3 / 4) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num)] at hu
        unfold slide2Psi0
        rw [hSymm_one (4 * u) (by linarith [hu.1]), hSymm_one (4 * (1 - u)) (by linarith [hu.2]), mul_one]
      rw [hCongr, intervalIntegral.integral_const]
      norm_num
    have hIntPsi_q3 : intervalIntegral slide2Psi0 (3 / 4) 1 MeasureTheory.volume = 1 / 8 := by
      have hComp := intervalIntegral.integral_comp_sub_left slide2Psi0 (1 : ℝ) (a := (3 / 4 : ℝ)) (b := (1 : ℝ))
      have h1 : (1 : ℝ) - 1 = 0 := by norm_num
      have h2 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
      rw [h1, h2] at hComp
      have hCongr : intervalIntegral (fun x => slide2Psi0 (1 - x)) (3 / 4) 1 MeasureTheory.volume =
          intervalIntegral slide2Psi0 (3 / 4) 1 MeasureTheory.volume :=
        intervalIntegral.integral_congr (fun u _ => hPsi_symm u)
      rw [hCongr] at hComp
      rw [hComp, hIntPsi_q1]
    have hChiOne_exact : slide2ChiInt 1 = 1 := by
      unfold slide2ChiInt
      have hAdj1 := intervalIntegral.integral_add_adjacent_intervals
        (hPsi_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 4))
        (hPsi_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 4 : ℝ) (3 / 4))
      have hAdj2 := intervalIntegral.integral_add_adjacent_intervals
        (hPsi_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (3 / 4))
        (hPsi_cont.intervalIntegrable (μ := MeasureTheory.volume) (3 / 4 : ℝ) 1)
      linarith
    have hChi0 : ∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0 := by
      intro x hx
      unfold slide2ChiInt
      have hCongr : intervalIntegral slide2Psi0 0 x MeasureTheory.volume =
          intervalIntegral (fun _ : ℝ => (0 : ℝ)) 0 x MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_ge hx] at hu
        exact hPsi_zero_left u hu.2
      rw [hCongr, intervalIntegral.integral_zero, mul_zero]
    have hChi1 : ∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1 := by
      intro x hx
      have hAdj := intervalIntegral.integral_add_adjacent_intervals
        (hPsi_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hPsi_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 x)
      have hTail : intervalIntegral slide2Psi0 1 x MeasureTheory.volume = 0 := by
        have hCongr : intervalIntegral slide2Psi0 1 x MeasureTheory.volume =
            intervalIntegral (fun _ : ℝ => (0 : ℝ)) 1 x MeasureTheory.volume := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le hx] at hu
          exact hPsi_zero_right u hu.1
        rw [hCongr, intervalIntegral.integral_zero]
      have hEq : slide2ChiInt x = slide2ChiInt 1 + (4 / 3 : ℝ) * intervalIntegral slide2Psi0 1 x MeasureTheory.volume := by
        unfold slide2ChiInt; rw [← hAdj]; ring
      rw [hEq, hTail, mul_zero, add_zero, hChiOne_exact]
    have hChiMono : Monotone slide2ChiInt := by
      apply monotone_of_deriv_nonneg hChiDiff
      intro x; rw [hChiDerivEq]; exact (hPsi_scaled_bd x).1
    have hChiBd : ∀ x : ℝ, 0 ≤ slide2ChiInt x ∧ slide2ChiInt x ≤ 1 := by
      intro x
      by_cases hx0 : x ≤ 0
      · rw [hChi0 x hx0]; norm_num
      · by_cases hx1 : 1 ≤ x
        · rw [hChi1 x hx1]; norm_num
        · push_neg at hx0 hx1
          have hlo : slide2ChiInt 0 ≤ slide2ChiInt x := hChiMono (le_of_lt hx0)
          have hhi : slide2ChiInt x ≤ slide2ChiInt 1 := hChiMono (le_of_lt hx1)
          rw [hChi0 0 le_rfl] at hlo
          rw [hChiOne_exact] at hhi
          exact ⟨hlo, hhi⟩
    exact ⟨hChiSm, hChi0, hChi1, hChiBd, hChiDeriv, hPsi_scaled_bd⟩
  rcases hChiAll with ⟨hChiSm, hChi0, hChi1, hChiBd, hChiDeriv, hPsiBd⟩

  
  
  
  have hPart2_gen : ∀ (avoid : Set R3),
      IsClosed avoid →
      Disjoint (Set.range B_sub.curve) avoid →
      ∃ (r_tube : ℝ) (τ₁ : ℝ × (ℝ × ℝ) → R3),
        0 < r_tube ∧
        r_tube ≤ 1 / 4096 ∧
        IsFramedTube B_sub (-2) τ₁ ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) avoid ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) rInTorus3 ∧
        (∀ θ ∈ Set.Icc (-(3 / 2) * slide2Delta1 r_tube) ((3 / 2) * slide2Delta1 r_tube),
          ∀ w ∈ openDisk2 1,
            τ₁ (θ, w) = slide2BetaBox r_tube (θ / slide2Delta1 r_tube,
              (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) ∧
        (∀ θ ∈ Set.Icc ((3 / 2) * slide2Delta1 r_tube) (2 * Real.pi - (3 / 2) * slide2Delta1 r_tube),
          ∀ w ∈ openDisk2 1,
            τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
              slide2BetaBox r_tube '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
                (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) := by
    have hBand2 := hBand.2
    clear hClosed hDisjG_rin hDisjB_av hDisjShell_av hLk hRin hBand
      hChiSm hChi1 hChiDeriv hPsiBd G₈ R_in
    intro avoid hClosed hDisjB_av
    have hClosed_rin : IsClosed rInTorus3 := by
      have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
      have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
      have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
      have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) := (hc0.pow 2).add (hc1.pow 2)
      have hz : Continuous (fun x : R3 => |x 2|) := hc2.abs
      have hEq : rInTorus3 =
          {x : R3 | (1 / 2 : ℝ) ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
          ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (7 / 8 : ℝ) ^ 2} ∩
           {x : R3 | |x 2| ≤ 1 / 16}) := by
        ext x; rfl
      rw [hEq]
      exact (isClosed_le continuous_const hxy).inter
        ((isClosed_le hxy continuous_const).inter (isClosed_le hz continuous_const))
    let avoid_ext : Set R3 := avoid ∪ rInTorus3
    have hClosed_ext : IsClosed avoid_ext := hClosed.union hClosed_rin
    have hDisj_ext : Disjoint (Set.range B_sub.curve) avoid_ext :=
      hDisjB_av.union_right hDisjB_rin
    have hLenQ : slide2SubdivQ64.length = 31 := rfl
    have hLenV : slide2SubdivVerts.length = 31 := by
      unfold slide2SubdivVerts
      rw [List.length_map, hLenQ]
    have hLenV_ne : slide2SubdivVerts.length ≠ 0 := by rw [hLenV]; decide
    have hQ0 : slide2SubdivQ64[0]'(by decide) = (44, 0, 8) := rfl
    have hQ1 : slide2SubdivQ64[1]'(by decide) = (44, -1, 8) := rfl
    have hQ30 : slide2SubdivQ64[30]'(by decide) = (44, 1, 8) := rfl
    have hIdx0_eval : ∀ t : ℝ,
        let s : ℝ := 31 * t / (2 * Real.pi)
        let k : ℤ := Int.floor (s + 1 / 2)
        let u : ℝ := s - (k : ℝ)
        (k % 31).toNat = 0 →
        smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) t =
          BraidClosure.mkR3 (11 / 16) (-(1 / 64) * u) (1 / 8) := by
      intro t s k u hidx0
      unfold smoothCornerRound slide2SubdivVerts
      simp only [List.length_map, hLenQ, OfNat.ofNat_ne_zero, ↓reduceDIte, Nat.cast_ofNat, List.getElem_map]
      change (let idx := (k % 31).toNat
        let v_prev := q64ToR3 (slide2SubdivQ64[(idx + 31 - 1) % 31]'(Nat.mod_lt _ (by decide)))
        let v_curr := q64ToR3 (slide2SubdivQ64[idx % 31]'(Nat.mod_lt _ (by decide)))
        let v_next := q64ToR3 (slide2SubdivQ64[(idx + 1) % 31]'(Nat.mod_lt _ (by decide)))
        let d_in := v_curr - v_prev
        let d_out := v_next - v_curr
        v_curr + (u / 2) • (d_in + d_out) + (smoothAbs (1 / 1024) u / 2) • (d_out - d_in)) = _
      have hm_prev : ((k % 31).toNat + 31 - 1) % 31 = 30 := by rw [hidx0]
      have hm_curr : (k % 31).toNat % 31 = 0 := by rw [hidx0]
      have hm_next : ((k % 31).toNat + 1) % 31 = 1 := by rw [hidx0]
      dsimp only
      simp only [hm_prev, hm_curr, hm_next, hQ30, hQ0, hQ1]
      ext i
      fin_cases i <;> simp [q64ToR3, BraidClosure.mkR3] <;> ring
    let p₀ : R3 := BraidClosure.mkR3 (11 / 16) 0 (1 / 8)
    let u_tan : R3 := BraidClosure.mkR3 0 (-slide2SpdSub) 0
    let n₁ : R3 := BraidClosure.mkR3 1 0 0
    let n₂ : R3 := BraidClosure.mkR3 0 0 1
    have hStraight : ∀ φ ∈ Set.Icc (-2 * (1 / 64 : ℝ)) (2 * (1 / 64 : ℝ)),
        B_sub.curve (0 + φ) = p₀ + φ • u_tan := by
      intro φ hφ
      rw [zero_add, hB_sub]
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
      let s : ℝ := 31 * φ / (2 * Real.pi)
      have hs_lo : -1 / 2 ≤ s := by
        dsimp [s]
        rw [le_div_iff₀ h2pi_pos]
        linarith [hφ.1]
      have hs_hi : s < 1 / 2 := by
        dsimp [s]
        rw [div_lt_iff₀ h2pi_pos]
        linarith [hφ.2]
      have hk0 : Int.floor (s + 1 / 2) = 0 :=
        Int.floor_eq_iff.mpr ⟨by linarith, by norm_num; linarith⟩
      have hidx0 : ((Int.floor (s + 1 / 2)) % 31).toNat = 0 := by rw [hk0]; rfl
      rw [hIdx0_eval φ hidx0]
      rw [show Int.floor (31 * φ / (2 * Real.pi) + 1 / 2) = 0 from hk0, Int.cast_zero, sub_zero]
      ext i
      fin_cases i <;> simp [p₀, u_tan, BraidClosure.mkR3, slide2SpdSub] <;> ring
    have hInner1 : inner ℝ u_tan n₁ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [u_tan, n₁, BraidClosure.mkR3]
    have hInner2 : inner ℝ u_tan n₂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [u_tan, n₂, BraidClosure.mkR3]
    have hInner12 : inner ℝ n₁ n₂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [n₁, n₂, BraidClosure.mkR3]
    have hNorm1 : ‖n₁‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_three]
      simp [n₁, BraidClosure.mkR3]
    have hNorm2 : ‖n₂‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_three]
      simp [n₂, BraidClosure.mkR3]
    have hDet_frame : 0 < det3Vec u_tan n₁ n₂ := by
      unfold det3Vec
      simp [u_tan, n₁, n₂, BraidClosure.mkR3, slide2SpdSub]
      positivity
    have hδ_lt_pi4 : (1 / 64 : ℝ) < Real.pi / 4 := by
      linarith [Real.pi_gt_three]
    obtain ⟨r_tube, τ₁, hr_pos, hr_le, hDist, hTube1, hDisj1_ext, hCol_macro⟩ :=
      hBand2 B_sub slide2SubdivVerts (1 / 1024 : ℝ) (-2) avoid_ext 0 (1 / 64 : ℝ) (1 / 4096 : ℝ)
        p₀ u_tan n₁ n₂ hSimp_sub hValid_sub hB_sub hClosed_ext hDisj_ext
        (by norm_num) hδ_lt_pi4 (by norm_num) hStraight
        hInner1 hInner2 hInner12 hNorm1 hNorm2 hDet_frame
    have hDisj1_av : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) avoid :=
      hDisj1_ext.mono_right Set.subset_union_left
    have hDisj1_rin : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) rInTorus3 :=
      hDisj1_ext.mono_right Set.subset_union_right
    have hDiskBounds : ∀ {R : ℝ} {w : ℝ × ℝ}, 0 < R → w ∈ openDisk2 R →
        -R < w.1 ∧ w.1 < R ∧ -R < w.2 ∧ w.2 < R := by
      intro R w hR hw
      change w.1 ^ 2 + w.2 ^ 2 < R ^ 2 at hw
      refine ⟨by nlinarith [sq_nonneg (w.1 + R), sq_nonneg w.2],
              by nlinarith [sq_nonneg (w.1 - R), sq_nonneg w.2],
              by nlinarith [sq_nonneg (w.2 + R), sq_nonneg w.1],
              by nlinarith [sq_nonneg (w.2 - R), sq_nonneg w.1]⟩
    let δ₁ : ℝ := slide2Delta1 r_tube
    have hSpd_pos : 0 < slide2SpdSub := by unfold slide2SpdSub; positivity
    have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; unfold slide2Delta1; positivity
    have hδ₁_eq : δ₁ = (96 / 31) * Real.pi * r_tube := by
      dsimp [δ₁]; unfold slide2Delta1 slide2SpdSub; field_simp [ne_of_gt Real.pi_pos]; ring
    have hδ₁_lt_col : δ₁ < 1 / 64 := by
      rw [hδ₁_eq]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith [hr_pos, hr_le, hpi4]
    have hCol1 : ∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        τ₁ (θ, w) = slide2BetaBox r_tube (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) := by
      intro θ hθ w hw
      obtain ⟨_, hw1_hi, _, _⟩ := hDiskBounds one_pos hw
      have hθ_macro : θ ∈ Set.Icc (-(3 / 2) * (1 / 64 : ℝ)) ((3 / 2) * (1 / 64 : ℝ)) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have htau := hCol_macro θ hθ_macro w hw
      rw [zero_add] at htau
      rw [htau]
      have hv1 : 16 * (-3 / 4 + (1 / 8) * w.1) + 10 ≤ 0 := by linarith
      have hv2 : (-3 / 4 + (1 / 8) * w.1) + 1 / 2 ≤ 0 := by linarith
      unfold slide2BetaBox
      dsimp only
      rw [hChi0 _ hv1, hChi0 _ hv2]
      have hspdd1 : slide2SpdSub * δ₁ = (3 / 4) * r_tube := by
        dsimp [δ₁]; unfold slide2Delta1; field_simp [ne_of_gt hSpd_pos]
      ext i
      fin_cases i <;> simp [p₀, u_tan, n₁, n₂, BraidClosure.mkR3]
      · ring
      · dsimp [δ₁]; unfold slide2Delta1
        field_simp [ne_of_gt hSpd_pos, ne_of_gt hr_pos]
      · ring
    have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
          Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
    have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    have hSymm_bd : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x
      unfold symmStep
      have h0 := Real.smoothTransition.nonneg x
      have h1 := Real.smoothTransition.le_one x
      have h2 := Real.smoothTransition.nonneg (1 - x)
      have h3 := Real.smoothTransition.le_one (1 - x)
      constructor <;> linarith
    have hSmoothAbs_err : ∀ u : ℝ, abs (smoothAbs (1 / 1024 : ℝ) u - |u|) ≤ 3 / 1024 := by
      intro u
      let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
      have hg_cont : Continuous g := by
        dsimp [g]
        have hST : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
        have hSymmC : Continuous symmStep :=
          (((hST.add contDiff_const).sub (hST.comp (contDiff_const.sub contDiff_id))).div_const 2).continuous
        exact ((continuous_const.mul (hSymmC.comp ((continuous_id.add continuous_const).div_const 2))).sub
          continuous_const)
      have hg_norm : ∀ σ : ℝ, ‖g σ‖ ≤ 1 := by
        intro σ
        rw [Real.norm_eq_abs, abs_le]
        dsimp [g]
        have hb := hSymm_bd ((σ + 1) / 2)
        constructor <;> linarith
      have hUnit_err : ∀ w : ℝ, abs (smoothAbsUnit w - |w|) ≤ 3 := by
        intro w
        by_cases hw_lo : w ≤ -1
        · have hCongr : intervalIntegral g (-1) w MeasureTheory.volume =
              intervalIntegral (fun _ : ℝ => (-1 : ℝ)) (-1) w MeasureTheory.volume := by
            apply intervalIntegral.integral_congr
            intro σ hσ
            rw [Set.uIcc_of_ge hw_lo] at hσ
            dsimp [g]
            rw [hSymm_zero ((σ + 1) / 2) (by linarith [hσ.2])]
            norm_num
          have heq : smoothAbsUnit w = |w| := by
            unfold smoothAbsUnit
            change 1 + intervalIntegral g (-1) w MeasureTheory.volume = |w|
            rw [hCongr, intervalIntegral.integral_const, abs_of_nonpos (by linarith)]
            simp
          rw [heq, sub_self, abs_zero]
          norm_num
        · push_neg at hw_lo
          by_cases hw_hi : w ≤ 1
          · have hInt_bd : ‖intervalIntegral g (-1) w MeasureTheory.volume‖ ≤ 1 * |w - (-1)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const (fun σ _ => hg_norm σ)
            have hw_abs_pos : |w - (-1)| = w + 1 := by
              rw [sub_neg_eq_add, abs_of_pos (by linarith)]
            rw [Real.norm_eq_abs, one_mul, hw_abs_pos] at hInt_bd
            have habs_w : |w| ≤ 1 := abs_le.mpr ⟨le_of_lt hw_lo, hw_hi⟩
            unfold smoothAbsUnit
            change abs (1 + intervalIntegral g (-1) w MeasureTheory.volume - |w|) ≤ 3
            have htri : abs (1 + intervalIntegral g (-1) w MeasureTheory.volume - |w|) ≤
                abs (1 - |w|) + |intervalIntegral g (-1) w MeasureTheory.volume| := by
              have : 1 + intervalIntegral g (-1) w MeasureTheory.volume - |w| =
                  (1 - |w|) + intervalIntegral g (-1) w MeasureTheory.volume := by ring
              rw [this]
              exact abs_add_le _ _
            have h1w : abs (1 - |w|) = 1 - |w| := abs_of_nonneg (by linarith)
            linarith [abs_nonneg w]
          · push_neg at hw_hi
            have hAdj := intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
              (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 w)
            have hTail : intervalIntegral g 1 w MeasureTheory.volume = w - 1 := by
              have hCongr : intervalIntegral g 1 w MeasureTheory.volume =
                  intervalIntegral (fun _ : ℝ => (1 : ℝ)) 1 w MeasureTheory.volume := by
                apply intervalIntegral.integral_congr
                intro σ hσ
                rw [Set.uIcc_of_le (le_of_lt hw_hi)] at hσ
                dsimp [g]
                rw [hSymm_one ((σ + 1) / 2) (by linarith [hσ.1])]
                norm_num
              rw [hCongr, intervalIntegral.integral_const]
              simp
            have hInt_mid : ‖intervalIntegral g (-1) 1 MeasureTheory.volume‖ ≤ 1 * |(1 : ℝ) - (-1)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const (fun σ _ => hg_norm σ)
            rw [Real.norm_eq_abs] at hInt_mid
            have hInt_mid' : |intervalIntegral g (-1) 1 MeasureTheory.volume| ≤ 2 := by
              norm_num at hInt_mid; exact hInt_mid
            unfold smoothAbsUnit
            change abs (1 + intervalIntegral g (-1) w MeasureTheory.volume - |w|) ≤ 3
            have hw_pos_abs : |w| = w := abs_of_pos (by linarith)
            rw [← hAdj, hTail, hw_pos_abs]
            have heq : 1 + (intervalIntegral g (-1) 1 MeasureTheory.volume + (w - 1)) - w =
                intervalIntegral g (-1) 1 MeasureTheory.volume := by ring
            rw [heq]
            linarith
      unfold smoothAbs
      rw [if_neg (by norm_num)]
      have hmul : (1 / 1024 : ℝ) * smoothAbsUnit (u / (1 / 1024 : ℝ)) - |u| =
          (1 / 1024 : ℝ) * (smoothAbsUnit (1024 * u) - |1024 * u|) := by
        have habs : |1024 * u| = 1024 * |u| := by rw [abs_mul, abs_of_pos (by norm_num)]
        have hdiv : u / (1 / 1024 : ℝ) = 1024 * u := by ring
        rw [hdiv, habs]
        ring
      rw [hmul, abs_mul, abs_of_pos (by norm_num)]
      have hb := hUnit_err (1024 * u)
      linarith
    have hTable : ∀ i : Fin 31, i.val ≠ 0 →
        let vp := slide2SubdivQ64[(i.val + 30) % 31]'(Nat.mod_lt _ (by decide))
        let vc := slide2SubdivQ64[i.val]'i.isLt
        let vn := slide2SubdivQ64[(i.val + 1) % 31]'(Nat.mod_lt _ (by decide))
        let A0 := vp.1 + vc.1; let B0 := 2 * vc.1; let C0 := vc.1 + vn.1; let D0 := vn.1 - 2 * vc.1 + vp.1
        let A1 := vp.2.1 + vc.2.1; let B1 := 2 * vc.2.1; let C1 := vc.2.1 + vn.2.1; let D1 := vn.2.1 - 2 * vc.2.1 + vp.2.1
        let A2 := vp.2.2 + vc.2.2; let B2 := 2 * vc.2.2; let C2 := vc.2.2 + vn.2.2; let D2 := vn.2.2 - 2 * vc.2.2 + vp.2.2
        (A0 ≤ 80 ∧ B0 ≤ 80 ∧ C0 ≤ 80 ∧ -128 ≤ D0 ∧ D0 ≤ 128) ∨
        (20 ≤ A2 ∧ 20 ≤ B2 ∧ 20 ≤ C2 ∧ -64 ≤ D2 ∧ D2 ≤ 64) ∨
        (A1 ≤ -1 ∧ B1 ≤ -1 ∧ C1 ≤ -1 ∧ -64 ≤ D1 ∧ D1 ≤ 64) ∨
        (1 ≤ A1 ∧ 1 ≤ B1 ∧ 1 ≤ C1 ∧ -64 ≤ D1 ∧ D1 ≤ 64) := by decide
    have hScalar_hi : ∀ (zp zc zn_i M K : ℤ) (u s_abs : ℝ),
        -1 / 2 ≤ u → u < 1 / 2 → abs (s_abs - |u|) ≤ 3 / 1024 → 0 ≤ K →
        zp + zc ≤ M → 2 * zc ≤ M → zc + zn_i ≤ M →
        -K ≤ zn_i - 2 * zc + zp → zn_i - 2 * zc + zp ≤ K →
        (zc : ℝ) / 64 + (u / 2) * (((zc : ℝ) / 64 - (zp : ℝ) / 64) + ((zn_i : ℝ) / 64 - (zc : ℝ) / 64)) +
          (s_abs / 2) * (((zn_i : ℝ) / 64 - (zc : ℝ) / 64) - ((zc : ℝ) / 64 - (zp : ℝ) / 64)) ≤
          (M : ℝ) / 128 + (3 / 2048) * ((K : ℝ) / 64) := by
      intro zp zc zn_i M K u s_abs hu_lo hu_hi herr hK hA hB hC hD_lo hD_hi
      have hA' : (zp : ℝ) + (zc : ℝ) ≤ (M : ℝ) := by exact_mod_cast hA
      have hB' : 2 * (zc : ℝ) ≤ (M : ℝ) := by exact_mod_cast hB
      have hC' : (zc : ℝ) + (zn_i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hC
      have hD_abs : |(zn_i : ℝ) - 2 * (zc : ℝ) + (zp : ℝ)| ≤ (K : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hD_lo, by exact_mod_cast hD_hi⟩
      have herr_prod : |((s_abs - |u|) / 2) * (((zn_i : ℝ) - 2 * (zc : ℝ) + (zp : ℝ)) / 64)| ≤
          (3 / 2048) * ((K : ℝ) / 64) := by
        rw [abs_mul, abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num, show |(64 : ℝ)| = 64 by norm_num]
        have hK' : 0 ≤ (K : ℝ) := by exact_mod_cast hK
        nlinarith [abs_nonneg (s_abs - |u|), abs_nonneg ((zn_i : ℝ) - 2 * (zc : ℝ) + (zp : ℝ))]
      have herr_hi := (abs_le.mp herr_prod).2
      by_cases hu0 : u ≤ 0
      · have habs : |u| = -u := abs_of_nonpos hu0
        have hid : (zc : ℝ) / 64 + (u / 2) * (((zc : ℝ) / 64 - (zp : ℝ) / 64) + ((zn_i : ℝ) / 64 - (zc : ℝ) / 64)) +
            (s_abs / 2) * (((zn_i : ℝ) / 64 - (zc : ℝ) / 64) - ((zc : ℝ) / 64 - (zp : ℝ) / 64)) =
            (1 - (-2 * u)) * ((2 * (zc : ℝ)) / 128) + (-2 * u) * (((zp : ℝ) + (zc : ℝ)) / 128) +
            ((s_abs - (-u)) / 2) * (((zn_i : ℝ) - 2 * (zc : ℝ) + (zp : ℝ)) / 64) := by ring
        rw [hid, ← habs]
        nlinarith
      · push_neg at hu0
        have habs : |u| = u := abs_of_pos hu0
        have hid : (zc : ℝ) / 64 + (u / 2) * (((zc : ℝ) / 64 - (zp : ℝ) / 64) + ((zn_i : ℝ) / 64 - (zc : ℝ) / 64)) +
            (s_abs / 2) * (((zn_i : ℝ) / 64 - (zc : ℝ) / 64) - ((zc : ℝ) / 64 - (zp : ℝ) / 64)) =
            (1 - 2 * u) * ((2 * (zc : ℝ)) / 128) + (2 * u) * (((zc : ℝ) + (zn_i : ℝ)) / 128) +
            ((s_abs - u) / 2) * (((zn_i : ℝ) - 2 * (zc : ℝ) + (zp : ℝ)) / 64) := by ring
        rw [hid, ← habs]
        nlinarith
    have hScalar_lo : ∀ (zp zc zn_i M K : ℤ) (u s_abs : ℝ),
        -1 / 2 ≤ u → u < 1 / 2 → abs (s_abs - |u|) ≤ 3 / 1024 → 0 ≤ K →
        M ≤ zp + zc → M ≤ 2 * zc → M ≤ zc + zn_i →
        -K ≤ zn_i - 2 * zc + zp → zn_i - 2 * zc + zp ≤ K →
        (M : ℝ) / 128 - (3 / 2048) * ((K : ℝ) / 64) ≤
        (zc : ℝ) / 64 + (u / 2) * (((zc : ℝ) / 64 - (zp : ℝ) / 64) + ((zn_i : ℝ) / 64 - (zc : ℝ) / 64)) +
          (s_abs / 2) * (((zn_i : ℝ) / 64 - (zc : ℝ) / 64) - ((zc : ℝ) / 64 - (zp : ℝ) / 64)) := by
      intro zp zc zn_i M K u s_abs hu_lo hu_hi herr hK hA hB hC hD_lo hD_hi
      have h := hScalar_hi (-zp) (-zc) (-zn_i) (-M) K u s_abs hu_lo hu_hi herr hK
        (by omega) (by omega) (by omega) (by omega) (by omega)
      push_cast at h
      linarith
    have hNonRe1 : ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          slide2BetaBox r_tube '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
      rintro θ hθ w hw ⟨⟨u_b, v_b, zn_b⟩, ⟨hu_b, hv_b, hzn_b⟩, heq⟩
      change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 at hw
      let w' : ℝ × ℝ := ((1 / 2) * w.1, (1 / 2) * w.2)
      have hw' : w' ∈ openDisk2 1 := by
        change ((1 / 2) * w.1) ^ 2 + ((1 / 2) * w.2) ^ 2 < 1 ^ 2
        nlinarith
      obtain ⟨q, hq_def⟩ : ∃ pt : R3, pt = slide2BetaBox r_tube (u_b, (v_b, zn_b)) := ⟨_, rfl⟩
      rw [← hq_def] at heq
      have heq' : τ₁ (θ, w') = q := heq.symm
      clear heq
      have hq_bounds : 43 / 64 ≤ q 0 ∧ |q 1| ≤ (15 / 16) * r_tube ∧ q 2 ≤ 9 / 64 := by
        clear hBand2 hSimp_sub hValid_sub hB_sub hClosed hDisjB_rin hDisjB_av hChi0
          hClosed_rin avoid_ext hClosed_ext hDisj_ext hLenQ hLenV hLenV_ne hQ0 hQ1 hQ30
          hIdx0_eval p₀ u_tan n₁ n₂ hStraight hInner1 hInner2 hInner12 hNorm1 hNorm2 hDet_frame
          hδ_lt_pi4 hDist hTube1 hDisj1_ext hCol_macro hDisj1_av hDisj1_rin hDiskBounds
          δ₁ hSpd_pos hδ₁_pos hδ₁_eq hδ₁_lt_col hCol1 hSymm_zero hSymm_one hSymm_bd
          hSmoothAbs_err hTable hScalar_hi hScalar_lo θ hθ w hw w' hw' heq' τ₁ B_sub avoid
        dsimp only at hu_b hv_b hzn_b
        obtain ⟨c₁, hc₁_def⟩ : ∃ x : ℝ, x = slide2ChiInt (16 * v_b + 10) := ⟨_, rfl⟩
        obtain ⟨c₂, hc₂_def⟩ : ∃ x : ℝ, x = slide2ChiInt (v_b + 1 / 2) := ⟨_, rfl⟩
        let R₁ : ℝ := (11 / 16 : ℝ) + (8 * r_tube) * (v_b + 3 / 4)
        let R₂ : ℝ := (3 / 4 : ℝ) - (8 * r_tube) * (1 - v_b)
        obtain ⟨Rv, hRv_def⟩ : ∃ x : ℝ, x = (1 - c₂) * R₁ + c₂ * R₂ := ⟨_, rfl⟩
        have hc1_bd : 0 ≤ c₁ ∧ c₁ ≤ 1 := hc₁_def ▸ hChiBd (16 * v_b + 10)
        have hc2_bd : 0 ≤ c₂ ∧ c₂ ≤ 1 := hc₂_def ▸ hChiBd (v_b + 1 / 2)
        have hq0_eq : q 0 = Rv * (1 - c₁ * (1 - Real.cos (r_tube * u_b))) := by
          rw [hq_def, hRv_def, hc₁_def, hc₂_def]
          simp only [slide2BetaBox, BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_zero, ↓reduceIte]
          rfl
        have hq1_eq : q 1 = -(1 - c₁) * (3 / 4) * r_tube * u_b - c₁ * Rv * Real.sin (r_tube * u_b) := by
          rw [hq_def, hRv_def, hc₁_def, hc₂_def]
          simp only [slide2BetaBox, BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_one, one_ne_zero, ↓reduceIte]
          rfl
        have hq2_eq : q 2 = (1 / 8 : ℝ) * (1 - c₂) + (8 * r_tube) * zn_b := by
          rw [hq_def, hc₂_def]
          simp only [slide2BetaBox, BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_two, OfNat.ofNat_ne_zero,
            (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
        clear hq_def hc₁_def hc₂_def hChiBd
        have hRv_lo : 87 / 128 ≤ Rv := by
          have h1 : 87 / 128 ≤ R₁ := by dsimp [R₁]; nlinarith [hv_b.1, hr_pos, hr_le]
          have h2 : 87 / 128 ≤ R₂ := by dsimp [R₂]; nlinarith [hv_b.1, hr_pos, hr_le]
          rw [hRv_def]; nlinarith [hc2_bd.1, hc2_bd.2]
        have hRv_hi : Rv ≤ 3 / 4 := by
          have h1 : R₁ ≤ 3 / 4 := by dsimp [R₁]; nlinarith [hv_b.2, hr_pos, hr_le]
          have h2 : R₂ ≤ 3 / 4 := by dsimp [R₂]; nlinarith [hv_b.2, hr_pos, hr_le]
          rw [hRv_def]; nlinarith [hc2_bd.1, hc2_bd.2]
        clear hRv_def R₁ R₂
        have hcos_le : 1 - Real.cos (r_tube * u_b) ≤ 2 * r_tube ^ 2 := by
          have hcos := @Real.one_sub_sq_div_two_le_cos (r_tube * u_b)
          have hub2 : u_b ^ 2 ≤ 4 := by nlinarith [hu_b.1, hu_b.2]
          have hsq : (r_tube * u_b) ^ 2 ≤ 4 * r_tube ^ 2 := by
            calc (r_tube * u_b) ^ 2 = r_tube ^ 2 * u_b ^ 2 := by ring
              _ ≤ 4 * r_tube ^ 2 := by nlinarith [sq_nonneg r_tube, hub2]
          linarith
        have hq0 : 43 / 64 ≤ q 0 := by
          rw [hq0_eq]
          have hfac : 1 - 2 * r_tube ^ 2 ≤ 1 - c₁ * (1 - Real.cos (r_tube * u_b)) := by
            nlinarith [hc1_bd.1, hc1_bd.2, Real.cos_le_one (r_tube * u_b), hcos_le]
          nlinarith [hr_pos, hr_le, hRv_lo, hfac]
        have hq1 : |q 1| ≤ (15 / 16) * r_tube := by
          rw [hq1_eq]
          have hub_abs : |u_b| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hu_b.1], hu_b.2⟩
          have hsin_bd : |Real.sin (r_tube * u_b)| ≤ r_tube * |u_b| := by
            calc |Real.sin (r_tube * u_b)| ≤ |r_tube * u_b| := @Real.abs_sin_le_abs (r_tube * u_b)
              _ = r_tube * |u_b| := by rw [abs_mul, abs_of_pos hr_pos]
          have h1 : |-(1 - c₁) * (3 / 4) * r_tube * u_b - c₁ * Rv * Real.sin (r_tube * u_b)| ≤
              |(1 - c₁) * (3 / 4) * r_tube * u_b| + |c₁ * Rv * Real.sin (r_tube * u_b)| := by
            have : -(1 - c₁) * (3 / 4) * r_tube * u_b - c₁ * Rv * Real.sin (r_tube * u_b) =
                -((1 - c₁) * (3 / 4) * r_tube * u_b) + -(c₁ * Rv * Real.sin (r_tube * u_b)) := by ring
            rw [this]
            exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
          have h2 : |(1 - c₁) * (3 / 4) * r_tube * u_b| = (1 - c₁) * (3 / 4) * (r_tube * |u_b|) := by
            have : (1 - c₁) * (3 / 4) * r_tube * u_b = ((1 - c₁) * (3 / 4) * r_tube) * u_b := by ring
            rw [this, abs_mul, abs_of_nonneg (by nlinarith [hc1_bd.2, hr_pos])]; ring
          have h3 : |c₁ * Rv * Real.sin (r_tube * u_b)| ≤ c₁ * (3 / 4) * (r_tube * |u_b|) := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hc1_bd.1 (by linarith [hRv_lo]))]
            have hcr : c₁ * Rv ≤ c₁ * (3 / 4) := mul_le_mul_of_nonneg_left hRv_hi hc1_bd.1
            exact le_trans (mul_le_mul hcr hsin_bd (abs_nonneg _) (mul_nonneg hc1_bd.1 (by norm_num)))
              (by ring_nf; rfl)
          have hru : r_tube * |u_b| ≤ (5 / 4) * r_tube := by nlinarith [hr_pos, hub_abs]
          linarith [mul_le_mul_of_nonneg_left hru (show 0 ≤ (1 - c₁) * (3 / 4) by linarith [hc1_bd.2]),
                    mul_le_mul_of_nonneg_left hru (show 0 ≤ c₁ * (3 / 4) by linarith [hc1_bd.1])]
        have hq2 : q 2 ≤ 9 / 64 := by
          rw [hq2_eq]
          nlinarith [hc2_bd.1, hzn_b.2, hr_pos, hr_le]
        exact ⟨hq0, hq1, hq2⟩
      clear hq_def
      have hDist_coord : ∀ j : Fin 3, |τ₁ (θ, w') j - (B_sub.curve θ) j| < 1 / 4096 := by
        intro j
        have hle : |(τ₁ (θ, w') - B_sub.curve θ) j| ≤ ‖τ₁ (θ, w') - B_sub.curve θ‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (τ₁ (θ, w') - B_sub.curve θ) j
        exact lt_of_le_of_lt hle (hDist θ w' hw')
      have hspdd1 : slide2SpdSub * δ₁ = (3 / 4) * r_tube := by
        dsimp [δ₁]; unfold slide2Delta1; field_simp [ne_of_gt hSpd_pos]
      by_cases hA1 : θ ≤ 3 / 128
      · have hcol := hCol_macro θ ⟨by linarith [hθ.1], by linarith⟩ w' hw'
        rw [zero_add, heq'] at hcol
        have hq1_eq : q 1 = -slide2SpdSub * θ := by
          have hc := congrArg (fun x : R3 => x 1) hcol
          simp only [p₀, u_tan, n₁, n₂, BraidClosure.mkR3, WithLp.ofLp_toLp, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, Fin.val_one, one_ne_zero, ↓reduceIte] at hc
          linarith
        have hlo : (9 / 8) * r_tube ≤ slide2SpdSub * θ := by nlinarith [hθ.1, hSpd_pos]
        have hhi : -q 1 ≤ (15 / 16) * r_tube := (abs_le.mp hq_bounds.2.1).1 |> fun h => by linarith
        linarith
      · push_neg at hA1
        by_cases hA2 : 2 * Real.pi - 3 / 128 ≤ θ
        · let φ : ℝ := θ - 2 * Real.pi
          have hper : τ₁ (θ, w') = τ₁ (φ, w') := by
            have := hTube1.2.1 φ w'
            have hφ_add : φ + 2 * Real.pi = θ := by dsimp [φ]; ring
            rw [hφ_add] at this
            exact this
          have hcol := hCol_macro φ ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith [hθ.2]⟩ w' hw'
          rw [zero_add, ← hper, heq'] at hcol
          have hq1_eq : q 1 = -slide2SpdSub * φ := by
            have hc := congrArg (fun x : R3 => x 1) hcol
            simp only [p₀, u_tan, n₁, n₂, BraidClosure.mkR3, WithLp.ofLp_toLp, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, Fin.val_one, one_ne_zero, ↓reduceIte] at hc
            linarith
          have hlo : (9 / 8) * r_tube ≤ -slide2SpdSub * φ := by
            dsimp [φ]; nlinarith [hθ.2, hSpd_pos]
          have hhi : q 1 ≤ (15 / 16) * r_tube := (abs_le.mp hq_bounds.2.1).2
          linarith
        · push_neg at hA2
          have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
          have hpi_gt : 3 < Real.pi := Real.pi_gt_three
          have hpi_lt : Real.pi < 4 := Real.pi_lt_four
          by_cases hB1 : θ < Real.pi / 31
          · let s : ℝ := 31 * θ / (2 * Real.pi)
            have hs_pos : 0 < s := by dsimp [s]; positivity
            have hs_lt : s < 1 / 2 := by
              dsimp [s]; rw [div_lt_iff₀ h2pi_pos]; linarith
            have hk0 : Int.floor (s + 1 / 2) = 0 :=
              Int.floor_eq_iff.mpr ⟨by linarith, by norm_num; linarith⟩
            have hidx0 : ((Int.floor (s + 1 / 2)) % 31).toNat = 0 := by rw [hk0]; rfl
            have hBeval := hIdx0_eval θ hidx0
            rw [← hB_sub] at hBeval
            have hB1_val : (B_sub.curve θ) 1 = -(1 / 64) * s := by
              rw [hBeval]
              rw [show Int.floor (31 * θ / (2 * Real.pi) + 1 / 2) = 0 from hk0, Int.cast_zero, sub_zero]
              simp [BraidClosure.mkR3, s]
            have hs_gt : 93 / 1024 < s := by
              dsimp [s]; rw [lt_div_iff₀ h2pi_pos]; linarith
            have hB1_lt : (B_sub.curve θ) 1 < -93 / 65536 := by linarith
            have hd1 := (abs_lt.mp (hDist_coord 1)).2
            rw [heq'] at hd1
            have hq1_lo : -((15 / 16) * r_tube) ≤ q 1 := (abs_le.mp hq_bounds.2.1).1
            linarith
          · push_neg at hB1
            by_cases hB2 : 2 * Real.pi - Real.pi / 31 ≤ θ
            · let s : ℝ := 31 * θ / (2 * Real.pi)
              have hs_lo : 30.5 ≤ s := by
                dsimp [s]; rw [le_div_iff₀ h2pi_pos]; linarith
              have hs_hi : s < 31 - 93 / 1024 := by
                dsimp [s]; rw [div_lt_iff₀ h2pi_pos]; linarith
              have hk31 : Int.floor (s + 1 / 2) = 31 :=
                Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
              have hidx0 : ((Int.floor (s + 1 / 2)) % 31).toNat = 0 := by rw [hk31]; decide
              have hBeval := hIdx0_eval θ hidx0
              rw [← hB_sub] at hBeval
              have hB1_val : (B_sub.curve θ) 1 = -(1 / 64) * (s - 31) := by
                rw [hBeval]
                rw [show Int.floor (31 * θ / (2 * Real.pi) + 1 / 2) = 31 from hk31]
                simp [BraidClosure.mkR3, s]
              have hB1_gt : 93 / 65536 < (B_sub.curve θ) 1 := by linarith
              have hd1 := (abs_lt.mp (hDist_coord 1)).1
              rw [heq'] at hd1
              have hq1_hi : q 1 ≤ (15 / 16) * r_tube := (abs_le.mp hq_bounds.2.1).2
              linarith
            · push_neg at hB2
              let s : ℝ := 31 * θ / (2 * Real.pi)
              have hs_lo : 1 / 2 ≤ s := by
                dsimp [s]; rw [le_div_iff₀ h2pi_pos]; linarith
              have hs_hi : s < 61 / 2 := by
                dsimp [s]; rw [div_lt_iff₀ h2pi_pos]; linarith
              let k : ℤ := Int.floor (s + 1 / 2)
              have hk_lo_r : (1 : ℝ) ≤ s + 1 / 2 := by linarith
              have hk_hi_r : s + 1 / 2 < (31 : ℝ) := by linarith
              have hk_ge1 : 1 ≤ k := Int.le_floor.mpr (by exact_mod_cast hk_lo_r)
              have hk_lt31 : k < 31 := (Int.floor_lt).mpr (by exact_mod_cast hk_hi_r)
              let idx : ℕ := (k % 31).toNat
              have hk_mod : k % 31 = k := Int.emod_eq_of_lt (by omega) hk_lt31
              have hidx_lt : idx < 31 := by dsimp [idx]; rw [hk_mod]; omega
              have hidx_ne0 : idx ≠ 0 := by dsimp [idx]; rw [hk_mod]; omega
              let u : ℝ := s - (k : ℝ)
              have hu_lo : -1 / 2 ≤ u := by
                have hle : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
                change -1 / 2 ≤ s - (k : ℝ); linarith
              have hu_hi : u < 1 / 2 := by
                have hlt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
                change s - (k : ℝ) < 1 / 2; linarith
              let vp := slide2SubdivQ64[(idx + 30) % 31]'(Nat.mod_lt _ (by decide))
              let vc := slide2SubdivQ64[idx]'hidx_lt
              let vn := slide2SubdivQ64[(idx + 1) % 31]'(Nat.mod_lt _ (by decide))
              have hCurve_coords :
                  (B_sub.curve θ) 0 = (vc.1 : ℝ) / 64 + (u / 2) * (((vc.1 : ℝ) / 64 - (vp.1 : ℝ) / 64) + ((vn.1 : ℝ) / 64 - (vc.1 : ℝ) / 64)) +
                    (smoothAbs (1 / 1024 : ℝ) u / 2) * (((vn.1 : ℝ) / 64 - (vc.1 : ℝ) / 64) - ((vc.1 : ℝ) / 64 - (vp.1 : ℝ) / 64)) ∧
                  (B_sub.curve θ) 1 = (vc.2.1 : ℝ) / 64 + (u / 2) * (((vc.2.1 : ℝ) / 64 - (vp.2.1 : ℝ) / 64) + ((vn.2.1 : ℝ) / 64 - (vc.2.1 : ℝ) / 64)) +
                    (smoothAbs (1 / 1024 : ℝ) u / 2) * (((vn.2.1 : ℝ) / 64 - (vc.2.1 : ℝ) / 64) - ((vc.2.1 : ℝ) / 64 - (vp.2.1 : ℝ) / 64)) ∧
                  (B_sub.curve θ) 2 = (vc.2.2 : ℝ) / 64 + (u / 2) * (((vc.2.2 : ℝ) / 64 - (vp.2.2 : ℝ) / 64) + ((vn.2.2 : ℝ) / 64 - (vc.2.2 : ℝ) / 64)) +
                    (smoothAbs (1 / 1024 : ℝ) u / 2) * (((vn.2.2 : ℝ) / 64 - (vc.2.2 : ℝ) / 64) - ((vc.2.2 : ℝ) / 64 - (vp.2.2 : ℝ) / 64)) := by
                rw [hB_sub]
                unfold smoothCornerRound slide2SubdivVerts
                simp only [List.length_map, hLenQ, OfNat.ofNat_ne_zero, ↓reduceDIte, Nat.cast_ofNat, List.getElem_map]
                have hm_curr : idx % 31 = idx := Nat.mod_eq_of_lt hidx_lt
                have hm_prev : (idx + 31 - 1) % 31 = (idx + 30) % 31 := rfl
                change (let v_prev := q64ToR3 (slide2SubdivQ64[(idx + 31 - 1) % 31]'(Nat.mod_lt _ (by decide)))
                  let v_curr := q64ToR3 (slide2SubdivQ64[idx % 31]'(Nat.mod_lt _ (by decide)))
                  let v_next := q64ToR3 (slide2SubdivQ64[(idx + 1) % 31]'(Nat.mod_lt _ (by decide)))
                  let d_in := v_curr - v_prev
                  let d_out := v_next - v_curr
                  (v_curr + (u / 2) • (d_in + d_out) + (smoothAbs (1 / 1024) u / 2) • (d_out - d_in)) 0 = _ ∧
                  (v_curr + (u / 2) • (d_in + d_out) + (smoothAbs (1 / 1024) u / 2) • (d_out - d_in)) 1 = _ ∧
                  (v_curr + (u / 2) • (d_in + d_out) + (smoothAbs (1 / 1024) u / 2) • (d_out - d_in)) 2 = _)
                dsimp only
                simp only [hm_curr, hm_prev]
                refine ⟨?_, ?_, ?_⟩ <;> simp only [q64ToR3, BraidClosure.mkR3, WithLp.ofLp_toLp,
                  PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                  Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero,
                  (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, vp, vc, vn] <;> rfl
              have herr := hSmoothAbs_err u
              rcases hTable ⟨idx, hidx_lt⟩ hidx_ne0 with hc_x | hc_z | hc_yn | hc_yp
              · have hBx := hScalar_hi vp.1 vc.1 vn.1 80 128 u (smoothAbs (1 / 1024) u)
                  hu_lo hu_hi herr (by norm_num) hc_x.1 hc_x.2.1 hc_x.2.2.1 hc_x.2.2.2.1 hc_x.2.2.2.2
                rw [← hCurve_coords.1] at hBx
                have hd0 := (abs_lt.mp (hDist_coord 0)).2
                rw [heq'] at hd0
                norm_num at hBx
                linarith [hq_bounds.1]
              · have hBz := hScalar_lo vp.2.2 vc.2.2 vn.2.2 20 64 u (smoothAbs (1 / 1024) u)
                  hu_lo hu_hi herr (by norm_num) hc_z.1 hc_z.2.1 hc_z.2.2.1 hc_z.2.2.2.1 hc_z.2.2.2.2
                rw [← hCurve_coords.2.2] at hBz
                have hd2 := (abs_lt.mp (hDist_coord 2)).1
                rw [heq'] at hd2
                norm_num at hBz
                linarith [hq_bounds.2.2]
              · have hBy := hScalar_hi vp.2.1 vc.2.1 vn.2.1 (-1) 64 u (smoothAbs (1 / 1024) u)
                  hu_lo hu_hi herr (by norm_num) hc_yn.1 hc_yn.2.1 hc_yn.2.2.1 hc_yn.2.2.2.1 hc_yn.2.2.2.2
                rw [← hCurve_coords.2.1] at hBy
                have hd1 := (abs_lt.mp (hDist_coord 1)).2
                rw [heq'] at hd1
                have hq1_lo : -((15 / 16) * r_tube) ≤ q 1 := (abs_le.mp hq_bounds.2.1).1
                norm_num at hBy
                linarith
              · have hBy := hScalar_lo vp.2.1 vc.2.1 vn.2.1 1 64 u (smoothAbs (1 / 1024) u)
                  hu_lo hu_hi herr (by norm_num) hc_yp.1 hc_yp.2.1 hc_yp.2.2.1 hc_yp.2.2.2.1 hc_yp.2.2.2.2
                rw [← hCurve_coords.2.1] at hBy
                have hd1 := (abs_lt.mp (hDist_coord 1)).1
                rw [heq'] at hd1
                have hq1_hi : q 1 ≤ (15 / 16) * r_tube := (abs_le.mp hq_bounds.2.1).2
                norm_num at hBy
                linarith
    exact ⟨r_tube, τ₁, hr_pos, hr_le, hTube1, hDisj1_av, hDisj1_rin, hCol1, hNonRe1⟩
  obtain ⟨r_tube, τ₁, hr_pos, hr_le, hTube1, hDisj1_av, hDisj1_rin, hCol1, hNonRe1⟩ :=
    hPart2_gen (rbgTorus3 ∪ Set.range G₈.curve) hClosed hDisjB_av
  clear hPart2_gen

  
  
  
  have hPart3 : IsFramedTube R_in 0 (slide2Tau2 r_tube) ∧
      slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 1) ⊆ rInTorus3 ∧
      slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 1) ⊆ slide2SafeShell ∧
      (∀ θ ∈ Set.Icc (-(3 / 2) * r_tube) ((3 / 2) * r_tube), ∀ w ∈ openDisk2 1,
        slide2Tau2 r_tube (1 * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * 1 * w.2)) =
          slide2BetaBox r_tube (-θ / r_tube, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) ∧
      (∀ θ ∈ Set.Icc ((3 / 2) * r_tube) (2 * Real.pi - (3 / 2) * r_tube), ∀ w ∈ openDisk2 1,
        slide2Tau2 r_tube (1 * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * 1 * w.2)) ∉
          slide2BetaBox r_tube '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) := by
    have hPsi_scaled_bd := hPsiBd
    clear hNonRe1 hCol1 hDisj1_rin hDisj1_av hTube1
      hClosed hDisjB_rin hDisjG_rin hDisjB_av hDisjShell_av hLk hB_sub
      hSimp_sub hValid_sub hBand hPsiBd τ₁ B_sub G₈
    have hDiskBounds : ∀ {R : ℝ} {w : ℝ × ℝ}, 0 < R → w ∈ openDisk2 R →
        -R < w.1 ∧ w.1 < R ∧ -R < w.2 ∧ w.2 < R := by
      intro R w hR hw
      change w.1 ^ 2 + w.2 ^ 2 < R ^ 2 at hw
      refine ⟨by nlinarith [sq_nonneg (w.1 + R), sq_nonneg w.2],
              by nlinarith [sq_nonneg (w.1 - R), sq_nonneg w.2],
              by nlinarith [sq_nonneg (w.2 + R), sq_nonneg w.1],
              by nlinarith [sq_nonneg (w.2 - R), sq_nonneg w.1]⟩
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have hMkR3_eq : ∀ x y z : ℝ, BraidClosure.mkR3 x y z = x • e₀ + (y • e₁ + z • e₂) := by
      intro x y z; ext i; fin_cases i <;> simp [BraidClosure.mkR3, e₀, e₁, e₂]
    let ρ₂ : ℝ := 8 * r_tube
    have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith
    have hρ₂_le : ρ₂ ≤ 1 / 512 := by dsimp [ρ₂]; linarith
    have hTau2_eq : slide2Tau2 r_tube = fun p : ℝ × (ℝ × ℝ) =>
        ((3 / 4 - ρ₂ * p.2.1) * Real.cos p.1) • e₀ +
        (((3 / 4 - ρ₂ * p.2.1) * Real.sin p.1) • e₁ + (ρ₂ * p.2.2) • e₂) := by
      funext p; exact hMkR3_eq _ _ _
    have hTau2_sm : ContDiff ℝ (⊤ : ℕ∞) (slide2Tau2 r_tube) := by
      rw [hTau2_eq]
      have hR : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => 3 / 4 - ρ₂ * p.2.1) :=
        contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
      have hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (3 / 4 - ρ₂ * p.2.1) * Real.cos p.1) :=
        hR.mul (Real.contDiff_cos.comp contDiff_fst)
      have hg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (3 / 4 - ρ₂ * p.2.1) * Real.sin p.1) :=
        hR.mul (Real.contDiff_sin.comp contDiff_fst)
      have hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => ρ₂ * p.2.2) :=
        contDiff_const.mul (contDiff_snd.comp contDiff_snd)
      exact (hf.smul contDiff_const).add ((hg.smul contDiff_const).add (hh.smul contDiff_const))
    have hTau2_per : ∀ θ w, slide2Tau2 r_tube (θ + 2 * Real.pi, w) = slide2Tau2 r_tube (θ, w) := by
      intro θ w; unfold slide2Tau2; simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hTau2_core : ∀ θ, slide2Tau2 r_tube (θ, (0, 0)) = R_in.curve θ := by
      intro θ; rw [hRin θ]; unfold slide2Tau2; simp
    have hTau2_inj : Set.InjOn (slide2Tau2 r_tube)
        (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) := by
      clear hChiSm hChi0 hChi1 hChiBd hChiDeriv hPsi_scaled_bd hTau2_eq hTau2_sm hTau2_per hTau2_core
      rintro ⟨θ₁, w₁, w₂⟩ ⟨hθ₁, hw⟩ ⟨θ₂, w₁', w₂'⟩ ⟨hθ₂, hw'⟩ heq
      dsimp only at hθ₁ hθ₂
      obtain ⟨hw₁_lo, hw₁_hi, _, _⟩ := hDiskBounds one_pos hw
      obtain ⟨hw₁'_lo, hw₁'_hi, _, _⟩ := hDiskBounds one_pos hw'
      have hc0 := congrArg (fun v : R3 => v 0) heq
      have hc1 := congrArg (fun v : R3 => v 1) heq
      have hc2 := congrArg (fun v : R3 => v 2) heq
      simp only [slide2Tau2, BraidClosure.mkR3] at hc0 hc1 hc2
      change (3 / 4 - 8 * r_tube * w₁) * Real.cos θ₁ = (3 / 4 - 8 * r_tube * w₁') * Real.cos θ₂ at hc0
      change (3 / 4 - 8 * r_tube * w₁) * Real.sin θ₁ = (3 / 4 - 8 * r_tube * w₁') * Real.sin θ₂ at hc1
      change 8 * r_tube * w₂ = 8 * r_tube * w₂' at hc2
      have hw₂_eq : w₂ = w₂' := mul_left_cancel₀ (by linarith) hc2
      have hr₁_pos : 0 < 3 / 4 - 8 * r_tube * w₁ := by nlinarith
      have hr₂_pos : 0 < 3 / 4 - 8 * r_tube * w₁' := by nlinarith
      have hr_sq : (3 / 4 - 8 * r_tube * w₁) ^ 2 = (3 / 4 - 8 * r_tube * w₁') ^ 2 := by
        calc (3 / 4 - 8 * r_tube * w₁) ^ 2
            = (3 / 4 - 8 * r_tube * w₁) ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by
                rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = ((3 / 4 - 8 * r_tube * w₁) * Real.cos θ₁) ^ 2 +
              ((3 / 4 - 8 * r_tube * w₁) * Real.sin θ₁) ^ 2 := by ring
          _ = ((3 / 4 - 8 * r_tube * w₁') * Real.cos θ₂) ^ 2 +
              ((3 / 4 - 8 * r_tube * w₁') * Real.sin θ₂) ^ 2 := by rw [hc0, hc1]
          _ = (3 / 4 - 8 * r_tube * w₁') ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) := by ring
          _ = (3 / 4 - 8 * r_tube * w₁') ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hr_eq : 3 / 4 - 8 * r_tube * w₁ = 3 / 4 - 8 * r_tube * w₁' := by nlinarith
      have hw₁_eq : w₁ = w₁' := by nlinarith
      have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
        rw [hw₁_eq] at hc0
        exact mul_left_cancel₀ (ne_of_gt hr₂_pos) hc0
      have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
        rw [hw₁_eq] at hc1
        exact mul_left_cancel₀ (ne_of_gt hr₂_pos) hc1
      have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hk' : (θ₁ : ℂ) * Complex.I = ((θ₂ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hk
      have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hk')
      have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hθ₁.1, hθ₂.2, hk_real]
      have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [hθ₁.2, hθ₂.1, hk_real]
      have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
      have hk0 : k = 0 := by omega
      have hθ_eq : θ₁ = θ₂ := by rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real; exact hk_real
      ext <;> assumption
    have hTau2_det : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        let L := fderiv ℝ (slide2Tau2 r_tube) (θ, w)
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      clear hChiSm hChi0 hChi1 hChiBd hChiDeriv hPsi_scaled_bd hTau2_sm hTau2_per hTau2_core hTau2_inj
      intro θ w hw
      obtain ⟨hw₁_lo, hw₁_hi, _, _⟩ := hDiskBounds one_pos hw
      let π_θ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      let π_w1 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      let π_w2 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      have hR_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => 3 / 4 - ρ₂ * p.2.1)
          (-(ρ₂ • π_w1)) (θ, w) := by
        rw [← zero_sub]
        exact (hasFDerivAt_const (3 / 4 : ℝ) (θ, w)).sub (π_w1.hasFDerivAt.const_mul ρ₂)
      have hCos_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => Real.cos p.1)
          ((-Real.sin θ) • π_θ) (θ, w) := by
        have h := (Real.hasDerivAt_cos θ).comp_hasFDerivAt (θ, w) π_θ.hasFDerivAt
        have hf : (Real.cos ∘ ⇑π_θ) = (fun p : ℝ × (ℝ × ℝ) => Real.cos p.1) := rfl
        rw [hf] at h; exact h
      have hSin_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => Real.sin p.1)
          ((Real.cos θ) • π_θ) (θ, w) := by
        have h := (Real.hasDerivAt_sin θ).comp_hasFDerivAt (θ, w) π_θ.hasFDerivAt
        have hf : (Real.sin ∘ ⇑π_θ) = (fun p : ℝ × (ℝ × ℝ) => Real.sin p.1) := rfl
        rw [hf] at h; exact h
      have hf_fd := hR_fd.mul hCos_fd
      have hg_fd := hR_fd.mul hSin_fd
      have hh_fd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => ρ₂ * p.2.2) (ρ₂ • π_w2) (θ, w) :=
        π_w2.hasFDerivAt.const_mul ρ₂
      let Lmap : (ℝ × (ℝ × ℝ)) →L[ℝ] R3 :=
        (((3 / 4 - ρ₂ * w.1) • ((-Real.sin θ) • π_θ) + Real.cos θ • -(ρ₂ • π_w1)).smulRight e₀ +
         ((((3 / 4 - ρ₂ * w.1) • (Real.cos θ • π_θ) + Real.sin θ • -(ρ₂ • π_w1)).smulRight e₁) +
          (ρ₂ • π_w2).smulRight e₂))
      have hTot_fd : HasFDerivAt (slide2Tau2 r_tube) Lmap (θ, w) := by
        rw [hTau2_eq]
        exact (hf_fd.smul_const e₀).add ((hg_fd.smul_const e₁).add (hh_fd.smul_const e₂))
      dsimp only
      rw [hTot_fd.fderiv]
      change 0 < det3Vec (Lmap (1, (0, 0))) (Lmap (0, (1, 0))) (Lmap (0, (0, 1)))
      have hv1 : Lmap (1, (0, 0)) =
          BraidClosure.mkR3 (-(3 / 4 - ρ₂ * w.1) * Real.sin θ) ((3 / 4 - ρ₂ * w.1) * Real.cos θ) 0 := by
        rw [hMkR3_eq]; ext i; fin_cases i <;> simp [Lmap, π_θ, π_w1, π_w2, e₀, e₁, e₂, BraidClosure.mkR3] <;> ring
      have hv2 : Lmap (0, (1, 0)) =
          BraidClosure.mkR3 (-ρ₂ * Real.cos θ) (-ρ₂ * Real.sin θ) 0 := by
        rw [hMkR3_eq]; ext i; fin_cases i <;> simp [Lmap, π_θ, π_w1, π_w2, e₀, e₁, e₂, BraidClosure.mkR3] <;> ring
      have hv3 : Lmap (0, (0, 1)) = BraidClosure.mkR3 0 0 ρ₂ := by
        rw [hMkR3_eq]; ext i; fin_cases i <;> simp [Lmap, π_θ, π_w1, π_w2, e₀, e₁, e₂, BraidClosure.mkR3]
      rw [hv1, hv2, hv3]
      unfold det3Vec
      simp only [BraidClosure.mkR3]
      have hval : (-(3 / 4 - ρ₂ * w.1) * Real.sin θ) * ((-ρ₂ * Real.sin θ) * ρ₂ - 0 * 0) -
          ((3 / 4 - ρ₂ * w.1) * Real.cos θ) * ((-ρ₂ * Real.cos θ) * ρ₂ - 0 * 0) +
          0 * ((-ρ₂ * Real.cos θ) * 0 - (-ρ₂ * Real.sin θ) * 0) =
          (3 / 4 - ρ₂ * w.1) * ρ₂ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      change 0 < (-(3 / 4 - ρ₂ * w.1) * Real.sin θ) * ((-ρ₂ * Real.sin θ) * ρ₂ - 0 * 0) -
          ((3 / 4 - ρ₂ * w.1) * Real.cos θ) * ((-ρ₂ * Real.cos θ) * ρ₂ - 0 * 0) +
          0 * ((-ρ₂ * Real.cos θ) * 0 - (-ρ₂ * Real.sin θ) * 0)
      rw [hval, Real.sin_sq_add_cos_sq, mul_one]
      have hr_pos' : 0 < 3 / 4 - ρ₂ * w.1 := by nlinarith
      positivity
    have hTau2_lk : gaussLinking R_in.curve (fun θ => slide2Tau2 r_tube (θ, (1 / 2, 0))) = ((0 : ℤ) : ℝ) := by
      let γ₂ : ℝ → R3 := fun θ => slide2Tau2 r_tube (θ, (1 / 2, 0))
      have hZ0_of_zero : ∀ (γ : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) γ → (∀ t, γ t 2 = 0) →
          ∀ t, (deriv γ t) 2 = 0 := by
        intro γ hγ hzero t
        have hd : DifferentiableAt ℝ γ t := (hγ.differentiable (by decide)).differentiableAt
        have hcomp : HasDerivAt ((inscribedProjR3 2) ∘ γ) (inscribedProjR3 2 (deriv γ t)) t :=
          HasFDerivAt.comp_hasDerivAt t (inscribedProjR3 2).hasFDerivAt hd.hasDerivAt
        have heq : (inscribedProjR3 2) ∘ γ = fun _ => 0 := by
          funext s; exact hzero s
        rw [heq] at hcomp
        have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
        exact hcomp.unique h0
      have hRin_z : ∀ t, (R_in.curve t) 2 = 0 := by
        intro t; rw [hRin t]; simp [BraidClosure.mkR3]
      have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
        hTau2_sm.comp (contDiff_id.prodMk contDiff_const)
      have hγ₂_z : ∀ t, (γ₂ t) 2 = 0 := by
        intro t; dsimp [γ₂, slide2Tau2]; simp [BraidClosure.mkR3]
      have hdRin_z := hZ0_of_zero R_in.curve R_in.smooth hRin_z
      have hdγ₂_z := hZ0_of_zero γ₂ hγ₂_sm hγ₂_z
      unfold gaussLinking
      have hInner0 : ∀ s : ℝ,
          intervalIntegral
            (fun t => det3Vec (deriv R_in.curve s) (deriv γ₂ t) (R_in.curve s - γ₂ t) /
              ‖R_in.curve s - γ₂ t‖ ^ 3)
            0 (2 * Real.pi) MeasureTheory.volume = 0 := by
        intro s
        have hpt : ∀ t : ℝ, det3Vec (deriv R_in.curve s) (deriv γ₂ t) (R_in.curve s - γ₂ t) /
            ‖R_in.curve s - γ₂ t‖ ^ 3 = 0 := by
          intro t
          have hsub_z : (R_in.curve s - γ₂ t) 2 = 0 := by
            simp [hRin_z s, hγ₂_z t]
          have hdet : det3Vec (deriv R_in.curve s) (deriv γ₂ t) (R_in.curve s - γ₂ t) = 0 := by
            unfold det3Vec; rw [hdRin_z s, hdγ₂_z t, hsub_z]; ring
          rw [hdet, zero_div]
        have hCongr0 : intervalIntegral
            (fun t => det3Vec (deriv R_in.curve s) (deriv γ₂ t) (R_in.curve s - γ₂ t) /
              ‖R_in.curve s - γ₂ t‖ ^ 3)
            0 (2 * Real.pi) MeasureTheory.volume =
            intervalIntegral (fun _ => (0 : ℝ)) 0 (2 * Real.pi) MeasureTheory.volume :=
          intervalIntegral.integral_congr (fun t _ => hpt t)
        rw [hCongr0, intervalIntegral.integral_zero]
      have hOuter0 : intervalIntegral
          (fun s => intervalIntegral
            (fun t => det3Vec (deriv R_in.curve s) (deriv γ₂ t) (R_in.curve s - γ₂ t) /
              ‖R_in.curve s - γ₂ t‖ ^ 3)
            0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) 0 (2 * Real.pi) MeasureTheory.volume :=
        intervalIntegral.integral_congr (fun s _ => hInner0 s)
      rw [hOuter0, intervalIntegral.integral_zero, mul_zero, Int.cast_zero]
    have hTube2 : IsFramedTube R_in 0 (slide2Tau2 r_tube) :=
      ⟨hTau2_sm, hTau2_per, hTau2_core, hTau2_inj, hTau2_det, hTau2_lk⟩
    have hTau2_rin : slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 1) ⊆ rInTorus3 := by
      clear hChiSm hChi0 hChi1 hChiBd hChiDeriv hPsi_scaled_bd hTube2 hTau2_sm hTau2_per hTau2_core hTau2_inj hTau2_det hTau2_lk
      rintro y ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      obtain ⟨hw₁_lo, hw₁_hi, hw₂_lo, hw₂_hi⟩ := hDiskBounds one_pos hw
      have hr_lo : 383 / 512 < 3 / 4 - ρ₂ * w.1 := by nlinarith
      have hr_hi : 3 / 4 - ρ₂ * w.1 < 385 / 512 := by nlinarith
      have hxy : ((slide2Tau2 r_tube (θ, w)) 0) ^ 2 + ((slide2Tau2 r_tube (θ, w)) 1) ^ 2 =
          (3 / 4 - ρ₂ * w.1) ^ 2 := by
        dsimp [slide2Tau2, BraidClosure.mkR3, ρ₂]
        calc ((3 / 4 - 8 * r_tube * w.1) * Real.cos θ) ^ 2 +
              ((3 / 4 - 8 * r_tube * w.1) * Real.sin θ) ^ 2
            = (3 / 4 - 8 * r_tube * w.1) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = (3 / 4 - 8 * r_tube * w.1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hz : (slide2Tau2 r_tube (θ, w)) 2 = ρ₂ * w.2 := by
        dsimp [slide2Tau2, BraidClosure.mkR3, ρ₂]
      refine ⟨?_, ?_, ?_⟩
      · rw [hxy]; nlinarith
      · rw [hxy]; nlinarith
      · rw [hz, abs_le]; constructor <;> nlinarith
    have hTau2_shell : slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 1) ⊆ slide2SafeShell := by
      clear hChiSm hChi0 hChi1 hChiBd hChiDeriv hPsi_scaled_bd hTube2 hTau2_sm hTau2_per hTau2_core hTau2_inj hTau2_det hTau2_lk hTau2_rin
      rintro y ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      obtain ⟨hw₁_lo, hw₁_hi, hw₂_lo, hw₂_hi⟩ := hDiskBounds one_pos hw
      have hr_lo : 383 / 512 < 3 / 4 - ρ₂ * w.1 := by nlinarith
      have hr_hi : 3 / 4 - ρ₂ * w.1 < 385 / 512 := by nlinarith
      have hxy : ((slide2Tau2 r_tube (θ, w)) 0) ^ 2 + ((slide2Tau2 r_tube (θ, w)) 1) ^ 2 =
          (3 / 4 - ρ₂ * w.1) ^ 2 := by
        dsimp [slide2Tau2, BraidClosure.mkR3, ρ₂]
        calc ((3 / 4 - 8 * r_tube * w.1) * Real.cos θ) ^ 2 +
              ((3 / 4 - 8 * r_tube * w.1) * Real.sin θ) ^ 2
            = (3 / 4 - 8 * r_tube * w.1) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = (3 / 4 - 8 * r_tube * w.1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hz : (slide2Tau2 r_tube (θ, w)) 2 = ρ₂ * w.2 := by
        dsimp [slide2Tau2, BraidClosure.mkR3, ρ₂]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hxy]; nlinarith
      · rw [hxy]; nlinarith
      · rw [hz]; nlinarith
      · rw [hz]; nlinarith
    have hCol2 : ∀ θ ∈ Set.Icc (-(3 / 2) * r_tube) ((3 / 2) * r_tube), ∀ w ∈ openDisk2 1,
        slide2Tau2 r_tube (1 * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * 1 * w.2)) =
          slide2BetaBox r_tube (-θ / r_tube, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2)) := by
      clear hChiSm hChi0 hChiBd hChiDeriv hPsi_scaled_bd hTube2 hTau2_sm hTau2_per hTau2_core hTau2_inj hTau2_det hTau2_lk hTau2_rin hTau2_shell
      intro θ _ w hw
      obtain ⟨hw₁_lo, hw₁_hi, _, _⟩ := hDiskBounds one_pos hw
      have hv1 : 1 ≤ 16 * (3 / 4 - (1 / 8) * w.1) + 10 := by linarith
      have hv2 : 1 ≤ (3 / 4 - (1 / 8) * w.1) + 1 / 2 := by linarith
      unfold slide2Tau2 slide2BetaBox
      dsimp only
      rw [hChi1 _ hv1, hChi1 _ hv2]
      have hth : r_tube * (-θ / r_tube) = -θ := by field_simp [ne_of_gt hr_pos]
      rw [hth, Real.cos_neg, Real.sin_neg, one_mul]
      ext i
      fin_cases i <;> simp only [BraidClosure.mkR3, WithLp.ofLp_toLp] <;> split_ifs <;> ring
    have hNonRe2 : ∀ θ ∈ Set.Icc ((3 / 2) * r_tube) (2 * Real.pi - (3 / 2) * r_tube), ∀ w ∈ openDisk2 1,
        slide2Tau2 r_tube (1 * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * 1 * w.2)) ∉
          slide2BetaBox r_tube '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
      clear hChiSm hChiDeriv hPsi_scaled_bd hTube2 hTau2_eq hTau2_sm hTau2_per hTau2_core hTau2_inj hTau2_det hTau2_lk hTau2_rin hTau2_shell hCol2 e₀ e₁ e₂ hMkR3_eq R_in hRin
      rintro θ hθ w hw ⟨⟨u_b, v_b, zn_b⟩, ⟨hu_b, hv_b, hzn_b⟩, heq⟩
      dsimp only at hu_b hv_b hzn_b
      obtain ⟨hw₁_lo, hw₁_hi, _, _⟩ := hDiskBounds one_pos hw
      have hr'_gt : 3 / 4 - (5 / 16) * ρ₂ < 3 / 4 - ρ₂ * (1 / 4 + (1 / 16) * w.1) := by nlinarith
      set r' : ℝ := 3 / 4 - ρ₂ * (1 / 4 + (1 / 16) * w.1)
      have hr'_pos : 0 < r' := by linarith
      have hc0 := congrArg (fun x : R3 => x 0) heq
      have hc1 := congrArg (fun x : R3 => x 1) heq
      obtain ⟨c₁, hc₁_def⟩ : ∃ x : ℝ, x = slide2ChiInt (16 * v_b + 10) := ⟨_, rfl⟩
      obtain ⟨c₂, hc₂_def⟩ : ∃ x : ℝ, x = slide2ChiInt (v_b + 1 / 2) := ⟨_, rfl⟩
      let R₁ : ℝ := (11 / 16 : ℝ) + ρ₂ * (v_b + 3 / 4)
      let R₂ : ℝ := (3 / 4 : ℝ) - ρ₂ * (1 - v_b)
      obtain ⟨Rv, hRv_def⟩ : ∃ x : ℝ, x = (1 - c₂) * R₁ + c₂ * R₂ := ⟨_, rfl⟩
      have hc1_bd : 0 ≤ c₁ ∧ c₁ ≤ 1 := hc₁_def ▸ hChiBd (16 * v_b + 10)
      have hc2_bd : 0 ≤ c₂ ∧ c₂ ≤ 1 := hc₂_def ▸ hChiBd (v_b + 1 / 2)
      have h0_eq : Rv * (1 - c₁ * (1 - Real.cos (r_tube * u_b))) = r' * Real.cos θ := by
        have hL : (slide2BetaBox r_tube (u_b, (v_b, zn_b))) 0 =
            Rv * (1 - c₁ * (1 - Real.cos (r_tube * u_b))) := by
          rw [hRv_def, hc₁_def, hc₂_def]; simp [slide2BetaBox, BraidClosure.mkR3, R₁, R₂, ρ₂]
        have hR : (slide2Tau2 r_tube (1 * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * 1 * w.2))) 0 =
            r' * Real.cos θ := by
          simp [slide2Tau2, BraidClosure.mkR3, r', ρ₂]
        linarith
      have h1_eq : -(1 - c₁) * (3 / 4) * r_tube * u_b - c₁ * Rv * Real.sin (r_tube * u_b) =
          r' * Real.sin θ := by
        have hL : (slide2BetaBox r_tube (u_b, (v_b, zn_b))) 1 =
            -(1 - c₁) * (3 / 4) * r_tube * u_b - c₁ * Rv * Real.sin (r_tube * u_b) := by
          rw [hRv_def, hc₁_def, hc₂_def]; simp [slide2BetaBox, BraidClosure.mkR3, R₁, R₂, ρ₂]
        have hR : (slide2Tau2 r_tube (1 * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * 1 * w.2))) 1 =
            r' * Real.sin θ := by
          simp [slide2Tau2, BraidClosure.mkR3, r', ρ₂]
        linarith
      clear hc0 hc1 heq
      have hRv_pos : 0 < Rv := by
        have h1 : 1 / 2 ≤ R₁ := by dsimp [R₁]; nlinarith [hv_b.1, hρ₂_pos, hρ₂_le]
        have h2 : 1 / 2 ≤ R₂ := by dsimp [R₂]; nlinarith [hv_b.1, hρ₂_le, hρ₂_pos]
        have hp1 : (1 - c₂) * (1 / 2) ≤ (1 - c₂) * R₁ :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hc2_bd.2])
        have hp2 : c₂ * (1 / 2) ≤ c₂ * R₂ :=
          mul_le_mul_of_nonneg_left h2 hc2_bd.1
        rw [hRv_def]; linarith
      have hv_ge : -9 / 16 ≤ v_b := by
        by_contra hv_lt
        push_neg at hv_lt
        have hc2_0 : c₂ = 0 := by rw [hc₂_def]; exact hChi0 (v_b + 1 / 2) (by linarith)
        have hRv_lt : Rv < 11 / 16 + (3 / 16) * ρ₂ := by
          rw [hRv_def, hc2_0]; dsimp [R₁]; nlinarith [hρ₂_pos]
        have hcos_lo : 0 ≤ 1 - c₁ * (1 - Real.cos (r_tube * u_b)) := by
          have hcos := @Real.one_sub_sq_div_two_le_cos (r_tube * u_b)
          have hru_bd : -1 ≤ r_tube * u_b ∧ r_tube * u_b ≤ 1 := by
            constructor <;> nlinarith [hu_b.1, hu_b.2, hr_pos, hr_le]
          have hsq : (r_tube * u_b) ^ 2 ≤ 1 := by nlinarith [hru_bd.1, hru_bd.2]
          nlinarith [hc1_bd.1, hc1_bd.2, Real.cos_le_one (r_tube * u_b)]
        have hcos_hi : 1 - c₁ * (1 - Real.cos (r_tube * u_b)) ≤ 1 := by
          nlinarith [hc1_bd.1, Real.cos_le_one (r_tube * u_b)]
        obtain ⟨X_val, hX_def⟩ : ∃ x : ℝ, x = Rv * (1 - c₁ * (1 - Real.cos (r_tube * u_b))) := ⟨_, rfl⟩
        obtain ⟨Y_val, hY_def⟩ : ∃ y : ℝ, y = -(1 - c₁) * (3 / 4) * r_tube * u_b - c₁ * Rv * Real.sin (r_tube * u_b) := ⟨_, rfl⟩
        have hX_lo : 0 ≤ X_val := by rw [hX_def]; exact mul_nonneg (le_of_lt hRv_pos) hcos_lo
        have hX_hi : X_val ≤ Rv := by rw [hX_def]; nlinarith [hRv_pos, hcos_hi]
        have hub_abs : |u_b| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hu_b.1], hu_b.2⟩
        have hsin_bd : |Real.sin (r_tube * u_b)| ≤ r_tube * |u_b| := by
          calc |Real.sin (r_tube * u_b)| ≤ |r_tube * u_b| := @Real.abs_sin_le_abs (r_tube * u_b)
            _ = r_tube * |u_b| := by rw [abs_mul, abs_of_pos hr_pos]
        have hRv_le34 : Rv ≤ 3 / 4 := by linarith [hRv_lt, hρ₂_le]
        have hY_abs : |Y_val| ≤ (15 / 16) * r_tube := by
          have h1 : |Y_val| ≤ |(1 - c₁) * (3 / 4) * r_tube * u_b| + |c₁ * Rv * Real.sin (r_tube * u_b)| := by
            have heq' : Y_val = -((1 - c₁) * (3 / 4) * r_tube * u_b) + -(c₁ * Rv * Real.sin (r_tube * u_b)) := by
              rw [hY_def]; ring
            rw [heq']
            exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
          have h2 : |(1 - c₁) * (3 / 4) * r_tube * u_b| = (1 - c₁) * (3 / 4) * (r_tube * |u_b|) := by
            have : (1 - c₁) * (3 / 4) * r_tube * u_b = ((1 - c₁) * (3 / 4) * r_tube) * u_b := by ring
            rw [this, abs_mul, abs_of_nonneg (by nlinarith [hc1_bd.2, hr_pos])]; ring
          have h3 : |c₁ * Rv * Real.sin (r_tube * u_b)| ≤ c₁ * (3 / 4) * (r_tube * |u_b|) := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hc1_bd.1 (le_of_lt hRv_pos))]
            have hcr : c₁ * Rv ≤ c₁ * (3 / 4) := mul_le_mul_of_nonneg_left hRv_le34 hc1_bd.1
            exact le_trans (mul_le_mul hcr hsin_bd (abs_nonneg _) (mul_nonneg hc1_bd.1 (by norm_num)))
              (by ring_nf; rfl)
          have hru : r_tube * |u_b| ≤ (5 / 4) * r_tube := by nlinarith [hr_pos, hub_abs]
          linarith [mul_le_mul_of_nonneg_left hru (show 0 ≤ (1 - c₁) * (3 / 4) by linarith [hc1_bd.2]),
                    mul_le_mul_of_nonneg_left hru (show 0 ≤ c₁ * (3 / 4) by linarith [hc1_bd.1])]
        have hr'_sq : r' ^ 2 = X_val ^ 2 + Y_val ^ 2 := by
          rw [hX_def, hY_def, h0_eq, h1_eq]
          calc r' ^ 2 = r' ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
                rw [Real.cos_sq_add_sin_sq, mul_one]
            _ = (r' * Real.cos θ) ^ 2 + (r' * Real.sin θ) ^ 2 := by ring
        clear hc₁_def hc₂_def hRv_def hX_def hY_def h0_eq h1_eq hChi0 hChi1 hChiBd
        have hX_sq : X_val ^ 2 < (11 / 16 + (3 / 16) * ρ₂) ^ 2 := by
          nlinarith [hX_lo, hX_hi, hRv_lt]
        have hY_sq : Y_val ^ 2 ≤ ((15 / 16) * r_tube) ^ 2 := by
          have hb := abs_le.mp hY_abs
          nlinarith [hb.1, hb.2, hr_pos]
        have hgap : (11 / 16 + (3 / 16) * (8 * r_tube)) ^ 2 + ((15 / 16) * r_tube) ^ 2 <
            (3 / 4 - (5 / 16) * (8 * r_tube)) ^ 2 := by
          nlinarith [hr_pos, hr_le]
        have hρ_def : ρ₂ = 8 * r_tube := rfl
        rw [← hρ_def] at hgap
        have hr'_sq_gt : (3 / 4 - (5 / 16) * ρ₂) ^ 2 < r' ^ 2 := by
          nlinarith [hr'_gt, hρ₂_le]
        linarith
      have hc1_1 : c₁ = 1 := by rw [hc₁_def]; exact hChi1 (16 * v_b + 10) (by linarith)
      rw [hc1_1] at h0_eq h1_eq
      have h0_eq' : Rv * Real.cos (r_tube * u_b) = r' * Real.cos θ := by linarith
      have h1_eq' : -Rv * Real.sin (r_tube * u_b) = r' * Real.sin θ := by linarith
      have hRv_sq : Rv ^ 2 = r' ^ 2 := by
        calc Rv ^ 2 = Rv ^ 2 * (Real.cos (r_tube * u_b) ^ 2 + Real.sin (r_tube * u_b) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (Rv * Real.cos (r_tube * u_b)) ^ 2 + (-Rv * Real.sin (r_tube * u_b)) ^ 2 := by ring
          _ = (r' * Real.cos θ) ^ 2 + (r' * Real.sin θ) ^ 2 := by rw [h0_eq', h1_eq']
          _ = r' ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r' ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hRv_eq : Rv = r' := by nlinarith [hRv_pos, hr'_pos, hRv_sq]
      rw [hRv_eq] at h0_eq'
      have hcos_eq : Real.cos |r_tube * u_b| = Real.cos θ := by
        rw [Real.cos_abs]
        exact mul_left_cancel₀ (ne_of_gt hr'_pos) h0_eq'
      have hub_lt : |r_tube * u_b| < (3 / 2) * r_tube := by
        rw [abs_mul, abs_of_pos hr_pos]
        have : |u_b| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hu_b.1], hu_b.2⟩
        nlinarith [hr_pos, this]
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      by_cases hθ_le : θ ≤ Real.pi
      · have hlt : Real.cos θ < Real.cos |r_tube * u_b| :=
          Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [hθ.1]⟩ ⟨by linarith [hθ.1], hθ_le⟩
            (by linarith [hθ.1])
        linarith
      · push_neg at hθ_le
        have hcos_sub : Real.cos (2 * Real.pi - θ) = Real.cos θ := Real.cos_two_pi_sub θ
        have hlt : Real.cos (2 * Real.pi - θ) < Real.cos |r_tube * u_b| :=
          Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [hθ.2]⟩
            ⟨by linarith [hθ.2], by linarith⟩ (by linarith [hθ.2])
        linarith
    exact ⟨hTube2, hTau2_rin, hTau2_shell, hCol2, hNonRe2⟩
  rcases hPart3 with ⟨hTube2, hTau2_rin, hTau2_shell, hCol2, hNonRe2⟩

  
  
  
  have hPart4 : ContDiff ℝ (⊤ : ℕ∞) (slide2BetaBox r_tube) ∧
      Set.InjOn (slide2BetaBox r_tube) openBandBox3 ∧
      (∀ p ∈ openBandBox3,
        let L := fderiv ℝ (slide2BetaBox r_tube) p
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
      slide2BetaBox r_tube '' openBandBox3 ⊆ slide2SafeShell ∧
      Disjoint (slide2BetaBox r_tube '' openBandBox3)
        (slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 (1 / 16))) := by
    clear hNonRe2 hCol2 hTau2_shell hTau2_rin hTube2
      hNonRe1 hCol1 hDisj1_rin hDisj1_av hTube1
      hClosed hDisjB_rin hDisjG_rin hDisjB_av hDisjShell_av hLk
      hB_sub hRin hSimp_sub hValid_sub hBand τ₁ B_sub G₈ R_in
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have hMkR3_eq : ∀ x y z : ℝ, BraidClosure.mkR3 x y z = x • e₀ + (y • e₁ + z • e₂) := by
      intro x y z; ext i; fin_cases i <;> simp [BraidClosure.mkR3, e₀, e₁, e₂]
    let ρ₂ : ℝ := 8 * r_tube
    have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith
    have hρ₂_le : ρ₂ ≤ 1 / 512 := by dsimp [ρ₂]; linarith
    have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
      intro x hx; unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hx,
          Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
    have hPsi_zero_left : ∀ u : ℝ, u ≤ 0 → slide2Psi0 u = 0 := by
      intro u hu; unfold slide2Psi0; rw [hSymm_zero (4 * u) (by linarith), zero_mul]
    have hPsi_zero_right : ∀ u : ℝ, 1 ≤ u → slide2Psi0 u = 0 := by
      intro u hu; unfold slide2Psi0; rw [hSymm_zero (4 * (1 - u)) (by linarith), mul_zero]
    obtain ⟨Rv, hRv_def⟩ : ∃ f : ℝ → ℝ, ∀ v, f v =
      (1 - slide2ChiInt (v + 1 / 2)) * ((11 / 16 : ℝ) + ρ₂ * (v + 3 / 4)) +
        slide2ChiInt (v + 1 / 2) * ((3 / 4 : ℝ) - ρ₂ * (1 - v)) := ⟨_, fun _ => rfl⟩
    obtain ⟨dRv, hdRv_def⟩ : ∃ f : ℝ → ℝ, ∀ v, f v =
      ρ₂ + (1 / 16 - (7 / 4) * ρ₂) * ((4 / 3 : ℝ) * slide2Psi0 (v + 1 / 2)) := ⟨_, fun _ => rfl⟩
    obtain ⟨c₁Fn, hc₁Fn_def⟩ : ∃ f : ℝ → ℝ, ∀ v, f v = slide2ChiInt (16 * v + 10) := ⟨_, fun _ => rfl⟩
    obtain ⟨dc₁Fn, hdc₁Fn_def⟩ : ∃ f : ℝ → ℝ, ∀ v, f v =
      16 * ((4 / 3 : ℝ) * slide2Psi0 (16 * v + 10)) := ⟨_, fun _ => rfl⟩
    obtain ⟨XFn, hXFn_def⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ u v, f u v =
      Rv v * (1 - c₁Fn v * (1 - Real.cos (r_tube * u))) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨YFn, hYFn_def⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ u v, f u v =
      -(1 - c₁Fn v) * (3 / 4) * r_tube * u - c₁Fn v * Rv v * Real.sin (r_tube * u) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨ZFn, hZFn_def⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ v zn, f v zn =
      (1 / 8 : ℝ) * (1 - slide2ChiInt (v + 1 / 2)) + ρ₂ * zn := ⟨_, fun _ _ => rfl⟩
    have hBeta_coords : ∀ u v zn : ℝ,
        (slide2BetaBox r_tube (u, (v, zn))) 0 = XFn u v ∧
        (slide2BetaBox r_tube (u, (v, zn))) 1 = YFn u v ∧
        (slide2BetaBox r_tube (u, (v, zn))) 2 = ZFn v zn := by
      intro u v zn
      rw [hXFn_def, hYFn_def, hZFn_def, hRv_def, hc₁Fn_def]
      refine ⟨?_, ?_, ?_⟩ <;> simp [slide2BetaBox, BraidClosure.mkR3, ρ₂]
    have hBeta_eq : slide2BetaBox r_tube = fun p : ℝ × (ℝ × ℝ) =>
        (XFn p.1 p.2.1) • e₀ + ((YFn p.1 p.2.1) • e₁ + (ZFn p.2.1 p.2.2) • e₂) := by
      funext ⟨u, v, zn⟩
      rw [hXFn_def, hYFn_def, hZFn_def, hRv_def, hc₁Fn_def]
      exact hMkR3_eq _ _ _
    have hBetaSm : ContDiff ℝ (⊤ : ℕ∞) (slide2BetaBox r_tube) := by
      have hBeta_raw : slide2BetaBox r_tube = fun p : ℝ × (ℝ × ℝ) =>
          (((1 - slide2ChiInt (p.2.1 + 1 / 2)) * ((11 / 16 : ℝ) + ρ₂ * (p.2.1 + 3 / 4)) +
              slide2ChiInt (p.2.1 + 1 / 2) * ((3 / 4 : ℝ) - ρ₂ * (1 - p.2.1))) *
            (1 - slide2ChiInt (16 * p.2.1 + 10) * (1 - Real.cos (r_tube * p.1)))) • e₀ +
          ((-(1 - slide2ChiInt (16 * p.2.1 + 10)) * (3 / 4) * r_tube * p.1 -
              slide2ChiInt (16 * p.2.1 + 10) *
                ((1 - slide2ChiInt (p.2.1 + 1 / 2)) * ((11 / 16 : ℝ) + ρ₂ * (p.2.1 + 3 / 4)) +
                  slide2ChiInt (p.2.1 + 1 / 2) * ((3 / 4 : ℝ) - ρ₂ * (1 - p.2.1))) *
                Real.sin (r_tube * p.1)) • e₁ +
            ((1 / 8 : ℝ) * (1 - slide2ChiInt (p.2.1 + 1 / 2)) + ρ₂ * p.2.2) • e₂) := by
        funext p
        exact hMkR3_eq _ _ _
      rw [hBeta_raw]
      have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.1) := contDiff_fst
      have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.1) := contDiff_fst.comp contDiff_snd
      have hzn : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.2) := contDiff_snd.comp contDiff_snd
      have hc1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => slide2ChiInt (16 * p.2.1 + 10)) :=
        hChiSm.comp ((contDiff_const.mul hv).add contDiff_const)
      have hc2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => slide2ChiInt (p.2.1 + 1 / 2)) :=
        hChiSm.comp (hv.add contDiff_const)
      have hRv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) =>
          (1 - slide2ChiInt (p.2.1 + 1 / 2)) * ((11 / 16 : ℝ) + ρ₂ * (p.2.1 + 3 / 4)) +
            slide2ChiInt (p.2.1 + 1 / 2) * ((3 / 4 : ℝ) - ρ₂ * (1 - p.2.1))) := by
        have hR1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (11 / 16 : ℝ) + ρ₂ * (p.2.1 + 3 / 4)) :=
          contDiff_const.add (contDiff_const.mul (hv.add contDiff_const))
        have hR2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (3 / 4 : ℝ) - ρ₂ * (1 - p.2.1)) :=
          contDiff_const.sub (contDiff_const.mul (contDiff_const.sub hv))
        exact ((contDiff_const.sub hc2_sm).mul hR1).add (hc2_sm.mul hR2)
      have hCos_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => Real.cos (r_tube * p.1)) :=
        Real.contDiff_cos.comp (contDiff_const.mul hu)
      have hSin_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => Real.sin (r_tube * p.1)) :=
        Real.contDiff_sin.comp (contDiff_const.mul hu)
      have hX_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) =>
          ((1 - slide2ChiInt (p.2.1 + 1 / 2)) * ((11 / 16 : ℝ) + ρ₂ * (p.2.1 + 3 / 4)) +
              slide2ChiInt (p.2.1 + 1 / 2) * ((3 / 4 : ℝ) - ρ₂ * (1 - p.2.1))) *
            (1 - slide2ChiInt (16 * p.2.1 + 10) * (1 - Real.cos (r_tube * p.1)))) :=
        hRv_sm.mul (contDiff_const.sub (hc1_sm.mul (contDiff_const.sub hCos_sm)))
      have hY_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) =>
          -(1 - slide2ChiInt (16 * p.2.1 + 10)) * (3 / 4) * r_tube * p.1 -
            slide2ChiInt (16 * p.2.1 + 10) *
              ((1 - slide2ChiInt (p.2.1 + 1 / 2)) * ((11 / 16 : ℝ) + ρ₂ * (p.2.1 + 3 / 4)) +
                slide2ChiInt (p.2.1 + 1 / 2) * ((3 / 4 : ℝ) - ρ₂ * (1 - p.2.1))) *
              Real.sin (r_tube * p.1)) :=
        ((((contDiff_const.sub hc1_sm).neg.mul contDiff_const).mul contDiff_const).mul hu).sub
          ((hc1_sm.mul hRv_sm).mul hSin_sm)
      have hZ_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) =>
          (1 / 8 : ℝ) * (1 - slide2ChiInt (p.2.1 + 1 / 2)) + ρ₂ * p.2.2) :=
        (contDiff_const.mul (contDiff_const.sub hc2_sm)).add (contDiff_const.mul hzn)
      exact (hX_sm.smul contDiff_const).add ((hY_sm.smul contDiff_const).add (hZ_sm.smul contDiff_const))
    have hRv_alt : Rv = fun v =>
        (11 / 16 : ℝ) + ρ₂ * (v + 3 / 4) + (1 / 16 - (7 / 4) * ρ₂) * slide2ChiInt (v + 1 / 2) := by
      funext v; rw [hRv_def]; ring
    have hRv_deriv : ∀ v : ℝ, HasDerivAt Rv (dRv v) v := by
      intro v
      rw [hRv_alt, hdRv_def]
      have h1_raw := (hasDerivAt_const v (11 / 16 : ℝ)).add
        (((hasDerivAt_id v).add_const (3 / 4 : ℝ)).const_mul ρ₂)
      have h1 : HasDerivAt (fun t : ℝ => (11 / 16 : ℝ) + ρ₂ * (t + 3 / 4)) ρ₂ v := by
        have hf : ((fun _ : ℝ => (11 / 16 : ℝ)) + fun y : ℝ => ρ₂ * (id y + 3 / 4)) =
            (fun t : ℝ => (11 / 16 : ℝ) + ρ₂ * (t + 3 / 4)) := rfl
        have hd : (0 : ℝ) + ρ₂ * 1 = ρ₂ := by ring
        rw [hf, hd] at h1_raw
        exact h1_raw
      have h2_raw := (hChiDeriv (v + 1 / 2)).comp v ((hasDerivAt_id v).add_const (1 / 2 : ℝ))
      have h2 : HasDerivAt (fun t : ℝ => slide2ChiInt (t + 1 / 2))
          ((4 / 3 : ℝ) * slide2Psi0 (v + 1 / 2)) v := by
        have hf : (slide2ChiInt ∘ fun y : ℝ => id y + 1 / 2) =
            (fun t : ℝ => slide2ChiInt (t + 1 / 2)) := rfl
        have hd : ((4 / 3 : ℝ) * slide2Psi0 (v + 1 / 2)) * 1 =
            (4 / 3 : ℝ) * slide2Psi0 (v + 1 / 2) := mul_one _
        rw [hf, hd] at h2_raw
        exact h2_raw
      exact h1.add (h2.const_mul (1 / 16 - (7 / 4) * ρ₂))
    have hdRv_ge : ∀ v : ℝ, ρ₂ ≤ dRv v := by
      intro v; rw [hdRv_def]
      have hpsi := (hPsiBd (v + 1 / 2)).1
      nlinarith [hρ₂_le, hpsi]
    have hdRv_pos : ∀ v : ℝ, 0 < dRv v := fun v => lt_of_lt_of_le hρ₂_pos (hdRv_ge v)
    have hRv_mono : StrictMono Rv := by
      apply strictMono_of_deriv_pos
      intro v; rw [(hRv_deriv v).deriv]; exact hdRv_pos v
    have hRv_low_eq : ∀ v : ℝ, v ≤ -1 / 2 → Rv v = (11 / 16 : ℝ) + ρ₂ * (v + 3 / 4) := by
      intro v hv; rw [hRv_def, hChi0 (v + 1 / 2) (by linarith)]; ring
    have hRv_high_eq : ∀ v : ℝ, 1 / 2 ≤ v → Rv v = (3 / 4 : ℝ) - ρ₂ * (1 - v) := by
      intro v hv; rw [hRv_def, hChi1 (v + 1 / 2) (by linarith)]; ring
    clear hRv_def hRv_alt
    have hRv_m15 : Rv (-15 / 16) = 11 / 16 - (3 / 16) * ρ₂ := by
      rw [hRv_low_eq (-15 / 16) (by norm_num)]; ring
    have hRv_m9 : Rv (-9 / 16) = 11 / 16 + (3 / 16) * ρ₂ := by
      rw [hRv_low_eq (-9 / 16) (by norm_num)]; ring
    have hRv_m58 : Rv (-5 / 8) = 11 / 16 + (1 / 8) * ρ₂ := by
      rw [hRv_low_eq (-5 / 8) (by norm_num)]; ring
    have hRv_m12 : Rv (-1 / 2) = 11 / 16 + (1 / 4) * ρ₂ := by
      rw [hRv_low_eq (-1 / 2) (by norm_num)]; ring
    have hRv_p15 : Rv (15 / 16) = 3 / 4 - (1 / 16) * ρ₂ := by
      rw [hRv_high_eq (15 / 16) (by norm_num)]; ring
    have hRv_bounds : ∀ v ∈ Set.Ioo (-15 / 16 : ℝ) (15 / 16),
        87 / 128 < Rv v ∧ Rv v < 3 / 4 - (1 / 16) * ρ₂ := by
      intro v hv
      have hlo : Rv (-15 / 16) < Rv v := hRv_mono hv.1
      have hhi : Rv v < Rv (15 / 16) := hRv_mono hv.2
      rw [hRv_m15] at hlo
      rw [hRv_p15] at hhi
      exact ⟨by linarith [hρ₂_le], hhi⟩
    have hc₁_deriv : ∀ v : ℝ, HasDerivAt c₁Fn (dc₁Fn v) v := by
      intro v
      have hfn : c₁Fn = fun t => slide2ChiInt (16 * t + 10) := funext hc₁Fn_def
      rw [hfn, hdc₁Fn_def]
      have hlin_raw := ((hasDerivAt_id v).const_mul (16 : ℝ)).add_const (10 : ℝ)
      have hlin : HasDerivAt (fun t : ℝ => 16 * t + 10) 16 v := by
        have hf : (fun y : ℝ => 16 * id y + 10) = (fun t : ℝ => 16 * t + 10) := rfl
        have hd : (16 : ℝ) * 1 = 16 := mul_one _
        rw [hf, hd] at hlin_raw
        exact hlin_raw
      have hc_raw := (hChiDeriv (16 * v + 10)).comp v hlin
      have hcf : (slide2ChiInt ∘ fun t : ℝ => 16 * t + 10) = (fun t : ℝ => slide2ChiInt (16 * t + 10)) := rfl
      have hcd : ((4 / 3 : ℝ) * slide2Psi0 (16 * v + 10)) * 16 =
          16 * ((4 / 3 : ℝ) * slide2Psi0 (16 * v + 10)) := mul_comm _ _
      rw [hcf, hcd] at hc_raw
      exact hc_raw
    have hc₁_bd : ∀ v : ℝ, 0 ≤ c₁Fn v ∧ c₁Fn v ≤ 1 := by
      intro v; rw [hc₁Fn_def]; exact hChiBd (16 * v + 10)
    have hc₁_0 : ∀ v : ℝ, v ≤ -5 / 8 → c₁Fn v = 0 := by
      intro v hv; rw [hc₁Fn_def]; exact hChi0 (16 * v + 10) (by linarith)
    have hc₁_1 : ∀ v : ℝ, -9 / 16 ≤ v → c₁Fn v = 1 := by
      intro v hv; rw [hc₁Fn_def]; exact hChi1 (16 * v + 10) (by linarith)
    have hdc₁_bd : ∀ v : ℝ, 0 ≤ dc₁Fn v ∧ dc₁Fn v ≤ 64 / 3 := by
      intro v; rw [hdc₁Fn_def]; have h := hPsiBd (16 * v + 10); constructor <;> linarith
    have hdc₁_0 : ∀ v : ℝ, -9 / 16 ≤ v → dc₁Fn v = 0 := by
      intro v hv; rw [hdc₁Fn_def, hPsi_zero_right (16 * v + 10) (by linarith), mul_zero, mul_zero]
    have hdRv_A_eq : ∀ v : ℝ, v ≤ -1 / 2 → dRv v = ρ₂ := by
      intro v hv; rw [hdRv_def, hPsi_zero_left (v + 1 / 2) (by linarith), mul_zero, mul_zero, add_zero]
    clear hc₁Fn_def hdc₁Fn_def hdRv_def
    have hTrig_u : ∀ u ∈ Set.Ioo (-2 : ℝ) 2,
        0 ≤ 1 - Real.cos (r_tube * u) ∧
        1 - Real.cos (r_tube * u) ≤ 2 * r_tube ^ 2 ∧
        |Real.sin (r_tube * u)| ≤ r_tube * |u| ∧
        r_tube * |u| < 2 * r_tube := by
      intro u hu
      have hu_abs : |u| < 2 := abs_lt.mpr hu
      have h1 : 0 ≤ 1 - Real.cos (r_tube * u) := by linarith [Real.cos_le_one (r_tube * u)]
      have h2 : 1 - Real.cos (r_tube * u) ≤ 2 * r_tube ^ 2 := by
        have hcos := @Real.one_sub_sq_div_two_le_cos (r_tube * u)
        have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
        have hsq : (r_tube * u) ^ 2 ≤ 4 * r_tube ^ 2 := by
          calc (r_tube * u) ^ 2 = r_tube ^ 2 * u ^ 2 := by ring
            _ ≤ 4 * r_tube ^ 2 := by nlinarith [sq_nonneg r_tube, hu2]
        linarith
      have h3 : |Real.sin (r_tube * u)| ≤ r_tube * |u| := by
        calc |Real.sin (r_tube * u)| ≤ |r_tube * u| := @Real.abs_sin_le_abs (r_tube * u)
          _ = r_tube * |u| := by rw [abs_mul, abs_of_pos hr_pos]
      exact ⟨h1, h2, h3, by nlinarith [hr_pos, hu_abs]⟩
    have hXY_bounds : ∀ p ∈ openBandBox3,
        87 / 128 < XFn p.1 p.2.1 ∧ XFn p.1 p.2.1 ≤ Rv p.2.1 ∧ |YFn p.1 p.2.1| < (3 / 2) * r_tube := by
      rintro ⟨u, v, zn⟩ ⟨hu, hv, _⟩
      dsimp only at hu hv ⊢
      obtain ⟨hc_nonneg, hc_le, hsin_le, hru_lt⟩ := hTrig_u u hu
      obtain ⟨hRv_lo, hRv_hi⟩ := hRv_bounds v hv
      have hc1 := hc₁_bd v
      have hX_eq := hXFn_def u v
      have hY_eq := hYFn_def u v
      have hX_hi : XFn u v ≤ Rv v := by
        rw [hX_eq]
        have : 0 ≤ Rv v * (c₁Fn v * (1 - Real.cos (r_tube * u))) :=
          mul_nonneg (by linarith) (mul_nonneg hc1.1 hc_nonneg)
        linarith
      have hX_lo : 87 / 128 < XFn u v := by
        by_cases hv_le : v ≤ -5 / 8
        · rw [hX_eq, hc₁_0 v hv_le]; linarith
        · push_neg at hv_le
          have hRv_gt : 11 / 16 < Rv v := by
            have := hRv_mono hv_le
            rw [hRv_m58] at this
            linarith [hρ₂_pos]
          rw [hX_eq]
          have hfac : 1 - 2 * r_tube ^ 2 ≤ 1 - c₁Fn v * (1 - Real.cos (r_tube * u)) := by
            nlinarith [hc1.1, hc1.2, hc_nonneg, hc_le]
          nlinarith [hr_pos, hr_le, hRv_gt, hfac]
      have hY_lt : |YFn u v| < (3 / 2) * r_tube := by
        rw [hY_eq]
        have hRv_lt34 : Rv v ≤ 3 / 4 := by linarith [hRv_hi, hρ₂_pos]
        have h1 : |-(1 - c₁Fn v) * (3 / 4) * r_tube * u - c₁Fn v * Rv v * Real.sin (r_tube * u)| ≤
            |(1 - c₁Fn v) * (3 / 4) * r_tube * u| + |c₁Fn v * Rv v * Real.sin (r_tube * u)| := by
          have heq : -(1 - c₁Fn v) * (3 / 4) * r_tube * u - c₁Fn v * Rv v * Real.sin (r_tube * u) =
              -((1 - c₁Fn v) * (3 / 4) * r_tube * u) + -(c₁Fn v * Rv v * Real.sin (r_tube * u)) := by ring
          rw [heq]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
        have h2 : |(1 - c₁Fn v) * (3 / 4) * r_tube * u| =
            (1 - c₁Fn v) * (3 / 4) * (r_tube * |u|) := by
          have : (1 - c₁Fn v) * (3 / 4) * r_tube * u = ((1 - c₁Fn v) * (3 / 4) * r_tube) * u := by ring
          rw [this, abs_mul, abs_of_nonneg (by nlinarith [hc1.2, hr_pos])]; ring
        have h3 : |c₁Fn v * Rv v * Real.sin (r_tube * u)| ≤
            c₁Fn v * (3 / 4) * (r_tube * |u|) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hc1.1 (by linarith [hRv_lo]))]
          have hcr : c₁Fn v * Rv v ≤ c₁Fn v * (3 / 4) := mul_le_mul_of_nonneg_left hRv_lt34 hc1.1
          exact le_trans (mul_le_mul hcr hsin_le (abs_nonneg _) (mul_nonneg hc1.1 (by norm_num)))
            (by ring_nf; rfl)
        have hsum : (1 - c₁Fn v) * (3 / 4) * (r_tube * |u|) + c₁Fn v * (3 / 4) * (r_tube * |u|) =
            (3 / 4) * (r_tube * |u|) := by ring
        linarith
      exact ⟨hX_lo, hX_hi, hY_lt⟩
    have hBeta_shell : slide2BetaBox r_tube '' openBandBox3 ⊆ slide2SafeShell := by
      rintro y ⟨⟨u, v, zn⟩, hp, rfl⟩
      obtain ⟨hX_lo, hX_hi, hY_lt⟩ := hXY_bounds (u, (v, zn)) hp
      dsimp only at hX_lo hX_hi hY_lt
      obtain ⟨_, hRv_hi⟩ := hRv_bounds v hp.2.1
      have hc2_bd := hChiBd (v + 1 / 2)
      have hzn : -1 < zn ∧ zn < 1 := hp.2.2
      obtain ⟨h0, h1, h2⟩ := hBeta_coords u v zn
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0, h1]
        have hY2 : 0 ≤ (YFn u v) ^ 2 := sq_nonneg _
        nlinarith [hX_lo, hY2]
      · rw [h0, h1]
        have hY_sq : (YFn u v) ^ 2 < ((3 / 2) * r_tube) ^ 2 := by
          have hb := abs_lt.mp hY_lt
          nlinarith [hb.1, hb.2, hr_pos]
        have hX_lt34 : XFn u v < 3 / 4 := by linarith [hX_hi, hRv_hi, hρ₂_pos]
        nlinarith [hX_lo, hX_lt34, hY_sq, hr_pos, hr_le]
      · rw [h2, hZFn_def]; nlinarith [hzn.1, hc2_bd.2, hρ₂_pos, hρ₂_le]
      · rw [h2, hZFn_def]; nlinarith [hzn.2, hc2_bd.1, hρ₂_pos, hρ₂_le]
    have hRad_low_lt : ∀ p ∈ openBandBox3, p.2.1 < -9 / 16 →
        (XFn p.1 p.2.1) ^ 2 + (YFn p.1 p.2.1) ^ 2 < (11 / 16 + (1 / 4) * ρ₂) ^ 2 := by
      rintro ⟨u, v, zn⟩ hp hv_lt
      dsimp only at hv_lt ⊢
      obtain ⟨hX_lo, hX_hi, hY_lt⟩ := hXY_bounds (u, (v, zn)) hp
      dsimp only at hX_lo hX_hi hY_lt
      have hRv_lt : Rv v < 11 / 16 + (3 / 16) * ρ₂ := by
        have := hRv_mono hv_lt
        rw [hRv_m9] at this; exact this
      have hX_sq : (XFn u v) ^ 2 < (11 / 16 + (3 / 16) * ρ₂) ^ 2 := by
        nlinarith [hX_lo, hX_hi, hRv_lt]
      have hY_sq : (YFn u v) ^ 2 < ((3 / 16) * ρ₂) ^ 2 := by
        have hconv : (3 / 2) * r_tube = (3 / 16) * ρ₂ := by dsimp [ρ₂]; ring
        rw [hconv] at hY_lt
        have hb := abs_lt.mp hY_lt
        nlinarith [hb.1, hb.2, hρ₂_pos]
      nlinarith [hX_sq, hY_sq, hρ₂_pos, hρ₂_le]
    have hRad_B_eq : ∀ u v : ℝ, -9 / 16 ≤ v →
        XFn u v = Rv v * Real.cos (r_tube * u) ∧
        YFn u v = -Rv v * Real.sin (r_tube * u) ∧
        (XFn u v) ^ 2 + (YFn u v) ^ 2 = (Rv v) ^ 2 := by
      intro u v hv
      have hx : XFn u v = Rv v * Real.cos (r_tube * u) := by
        rw [hXFn_def, hc₁_1 v hv]; ring
      have hy : YFn u v = -Rv v * Real.sin (r_tube * u) := by
        rw [hYFn_def, hc₁_1 v hv]; ring
      refine ⟨hx, hy, ?_⟩
      rw [hx, hy]
      calc (Rv v * Real.cos (r_tube * u)) ^ 2 + (-Rv v * Real.sin (r_tube * u)) ^ 2
          = (Rv v) ^ 2 * (Real.cos (r_tube * u) ^ 2 + Real.sin (r_tube * u) ^ 2) := by ring
        _ = (Rv v) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hDisj_tau2_16 : Disjoint (slide2BetaBox r_tube '' openBandBox3)
        (slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 (1 / 16))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨u, v, zn⟩, hp, rfl⟩ ⟨⟨θ, w⟩, ⟨_, hw⟩, heq⟩
      change w.1 ^ 2 + w.2 ^ 2 < (1 / 16 : ℝ) ^ 2 at hw
      have hw1_lt : w.1 < 1 / 16 := by nlinarith [sq_nonneg (w.1 - 1 / 16), sq_nonneg w.2, hw]
      have hc0 := congrArg (fun x : R3 => x 0) heq
      have hc1 := congrArg (fun x : R3 => x 1) heq
      have htau_r2 : ((slide2Tau2 r_tube (θ, w)) 0) ^ 2 + ((slide2Tau2 r_tube (θ, w)) 1) ^ 2 =
          (3 / 4 - ρ₂ * w.1) ^ 2 := by
        dsimp [slide2Tau2, BraidClosure.mkR3, ρ₂]
        calc ((3 / 4 - 8 * r_tube * w.1) * Real.cos θ) ^ 2 +
              ((3 / 4 - 8 * r_tube * w.1) * Real.sin θ) ^ 2
            = (3 / 4 - 8 * r_tube * w.1) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = (3 / 4 - 8 * r_tube * w.1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have htau_gt : (3 / 4 - (1 / 16) * ρ₂) ^ 2 <
          ((slide2Tau2 r_tube (θ, w)) 0) ^ 2 + ((slide2Tau2 r_tube (θ, w)) 1) ^ 2 := by
        rw [htau_r2]
        have h1 : 0 < 3 / 4 - (1 / 16) * ρ₂ := by linarith [hρ₂_le]
        have h2 : 3 / 4 - (1 / 16) * ρ₂ < 3 / 4 - ρ₂ * w.1 := by nlinarith [hρ₂_pos, hw1_lt]
        nlinarith [h1, h2]
      obtain ⟨hb0, hb1, _⟩ := hBeta_coords u v zn
      have hbeta_lt : (XFn u v) ^ 2 + (YFn u v) ^ 2 < (3 / 4 - (1 / 16) * ρ₂) ^ 2 := by
        by_cases hv_ge : -9 / 16 ≤ v
        · rw [(hRad_B_eq u v hv_ge).2.2]
          obtain ⟨hlo, hhi⟩ := hRv_bounds v hp.2.1
          nlinarith [hlo, hhi]
        · push_neg at hv_ge
          have hlow := hRad_low_lt (u, (v, zn)) hp hv_ge
          dsimp only at hlow
          have hgap : (11 / 16 + (1 / 4) * ρ₂) ^ 2 < (3 / 4 - (1 / 16) * ρ₂) ^ 2 := by
            nlinarith [hρ₂_pos, hρ₂_le]
          linarith
      rw [hc0, hc1, hb0, hb1] at htau_gt
      linarith
    obtain ⟨dX_du, hdX_du_def⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ u v, f u v =
      -Rv v * c₁Fn v * r_tube * Real.sin (r_tube * u) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨dX_dv, hdX_dv_def⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ u v, f u v =
      dRv v * (1 - c₁Fn v * (1 - Real.cos (r_tube * u))) -
        Rv v * dc₁Fn v * (1 - Real.cos (r_tube * u)) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨dY_du, hdY_du_def⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ u v, f u v =
      -(1 - c₁Fn v) * (3 / 4) * r_tube - c₁Fn v * Rv v * r_tube * Real.cos (r_tube * u) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨dY_dv, hdY_dv_def⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ u v, f u v =
      dc₁Fn v * ((3 / 4) * r_tube * u - Rv v * Real.sin (r_tube * u)) -
        c₁Fn v * dRv v * Real.sin (r_tube * u) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨dZ_dv, hdZ_dv_def⟩ : ∃ f : ℝ → ℝ, ∀ v, f v =
      -(1 / 8 : ℝ) * ((4 / 3 : ℝ) * slide2Psi0 (v + 1 / 2)) := ⟨_, fun _ => rfl⟩
    let π_u : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let π_v : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let π_z : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hXZ_fderiv : ∀ p : ℝ × (ℝ × ℝ),
        HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => XFn q.1 q.2.1)
          (dX_du p.1 p.2.1 • π_u + dX_dv p.1 p.2.1 • π_v) p ∧
        HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => YFn q.1 q.2.1)
          (dY_du p.1 p.2.1 • π_u + dY_dv p.1 p.2.1 • π_v) p ∧
        HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => ZFn q.2.1 q.2.2)
          (dZ_dv p.2.1 • π_v + ρ₂ • π_z) p := by
      rintro ⟨u, v, zn⟩
      dsimp only
      have hRv_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => Rv q.2.1) (dRv v • π_v) (u, (v, zn)) := by
        have h := (hRv_deriv v).comp_hasFDerivAt (u, (v, zn)) π_v.hasFDerivAt
        have hf : (Rv ∘ ⇑π_v) = (fun q : ℝ × (ℝ × ℝ) => Rv q.2.1) := rfl
        rw [hf] at h; exact h
      have hc1_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => c₁Fn q.2.1) (dc₁Fn v • π_v) (u, (v, zn)) := by
        have h := (hc₁_deriv v).comp_hasFDerivAt (u, (v, zn)) π_v.hasFDerivAt
        have hf : (c₁Fn ∘ ⇑π_v) = (fun q : ℝ × (ℝ × ℝ) => c₁Fn q.2.1) := rfl
        rw [hf] at h; exact h
      have hru_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => r_tube * q.1) (r_tube • π_u) (u, (v, zn)) :=
        π_u.hasFDerivAt.const_mul r_tube
      have hCos_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => Real.cos (r_tube * q.1))
          ((-Real.sin (r_tube * u) * r_tube) • π_u) (u, (v, zn)) := by
        have h := (Real.hasDerivAt_cos (r_tube * u)).comp_hasFDerivAt (u, (v, zn)) hru_fd
        have hf : (Real.cos ∘ fun q : ℝ × (ℝ × ℝ) => r_tube * q.1) =
            (fun q : ℝ × (ℝ × ℝ) => Real.cos (r_tube * q.1)) := rfl
        rw [hf, smul_smul] at h; exact h
      have hSin_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => Real.sin (r_tube * q.1))
          ((Real.cos (r_tube * u) * r_tube) • π_u) (u, (v, zn)) := by
        have h := (Real.hasDerivAt_sin (r_tube * u)).comp_hasFDerivAt (u, (v, zn)) hru_fd
        have hf : (Real.sin ∘ fun q : ℝ × (ℝ × ℝ) => r_tube * q.1) =
            (fun q : ℝ × (ℝ × ℝ) => Real.sin (r_tube * q.1)) := rfl
        rw [hf, smul_smul] at h; exact h
      have hOneSubCos_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => 1 - Real.cos (r_tube * q.1))
          ((Real.sin (r_tube * u) * r_tube) • π_u) (u, (v, zn)) := by
        have h := (hasFDerivAt_const (1 : ℝ) (u, (v, zn))).sub hCos_fd
        have hf : ((fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) - fun q => Real.cos (r_tube * q.1)) =
            (fun q : ℝ × (ℝ × ℝ) => 1 - Real.cos (r_tube * q.1)) := rfl
        have hL : (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ) - (-Real.sin (r_tube * u) * r_tube) • π_u =
            (Real.sin (r_tube * u) * r_tube) • π_u := by
          apply ContinuousLinearMap.ext; rintro ⟨du, dv, dzn⟩; simp [π_u]
        rw [hf, hL] at h; exact h
      have hX_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => XFn q.1 q.2.1)
          (dX_du u v • π_u + dX_dv u v • π_v) (u, (v, zn)) := by
        have h := hRv_fd.mul ((hasFDerivAt_const (1 : ℝ) (u, (v, zn))).sub (hc1_fd.mul hOneSubCos_fd))
        have hf : (((fun q : ℝ × (ℝ × ℝ) => Rv q.2.1) *
            ((fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) - ((fun q : ℝ × (ℝ × ℝ) => c₁Fn q.2.1) * fun q : ℝ × (ℝ × ℝ) => 1 - Real.cos (r_tube * q.1))))) =
            (fun q : ℝ × (ℝ × ℝ) => XFn q.1 q.2.1) := by funext q; exact (hXFn_def q.1 q.2.1).symm
        rw [hf] at h
        refine h.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨du, dv, dzn⟩
        rw [hdX_du_def, hdX_dv_def]
        simp [π_u, π_v]; ring
      have hY_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => YFn q.1 q.2.1)
          (dY_du u v • π_u + dY_dv u v • π_v) (u, (v, zn)) := by
        have hY_t1 := ((((hasFDerivAt_const (1 : ℝ) (u, (v, zn))).sub hc1_fd).neg.mul_const (3 / 4 : ℝ)).mul_const r_tube).mul π_u.hasFDerivAt
        have hY_t2 := (hc1_fd.mul hRv_fd).mul hSin_fd
        have h := hY_t1.sub hY_t2
        have hf : (((fun y : ℝ × (ℝ × ℝ) => (-((fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) - fun q : ℝ × (ℝ × ℝ) => c₁Fn q.2.1)) y * (3 / 4) * r_tube) * ⇑π_u) -
            (((fun q : ℝ × (ℝ × ℝ) => c₁Fn q.2.1) * fun q : ℝ × (ℝ × ℝ) => Rv q.2.1) * fun q : ℝ × (ℝ × ℝ) => Real.sin (r_tube * q.1))) =
            (fun q : ℝ × (ℝ × ℝ) => YFn q.1 q.2.1) := by funext q; exact (hYFn_def q.1 q.2.1).symm
        rw [hf] at h
        refine h.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨du, dv, dzn⟩
        rw [hdY_du_def, hdY_dv_def]
        simp [π_u, π_v]; ring
      have hc2_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => slide2ChiInt (q.2.1 + 1 / 2))
          (((4 / 3 : ℝ) * slide2Psi0 (v + 1 / 2)) • π_v) (u, (v, zn)) := by
        have hsh_raw := π_v.hasFDerivAt.add (hasFDerivAt_const (1 / 2 : ℝ) (u, (v, zn)))
        have hsh : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => q.2.1 + 1 / 2) π_v (u, (v, zn)) := by
          have hf : (⇑π_v + fun _ : ℝ × (ℝ × ℝ) => (1 / 2 : ℝ)) = (fun q : ℝ × (ℝ × ℝ) => q.2.1 + 1 / 2) := rfl
          rw [hf, add_zero] at hsh_raw; exact hsh_raw
        have h := (hChiDeriv (v + 1 / 2)).comp_hasFDerivAt (u, (v, zn)) hsh
        have hf : (slide2ChiInt ∘ fun q : ℝ × (ℝ × ℝ) => q.2.1 + 1 / 2) =
            (fun q : ℝ × (ℝ × ℝ) => slide2ChiInt (q.2.1 + 1 / 2)) := rfl
        rw [hf] at h; exact h
      have hZ_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => ZFn q.2.1 q.2.2)
          (dZ_dv v • π_v + ρ₂ • π_z) (u, (v, zn)) := by
        have h := (((hasFDerivAt_const (1 : ℝ) (u, (v, zn))).sub hc2_fd).const_mul (1 / 8 : ℝ)).add
          (π_z.hasFDerivAt.const_mul ρ₂)
        have hf : ((fun y : ℝ × (ℝ × ℝ) => (1 / 8 : ℝ) * (((fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ)) - fun q : ℝ × (ℝ × ℝ) => slide2ChiInt (q.2.1 + 1 / 2)) y)) +
            fun y : ℝ × (ℝ × ℝ) => ρ₂ * π_z y) = (fun q : ℝ × (ℝ × ℝ) => ZFn q.2.1 q.2.2) := by
          funext q; exact (hZFn_def q.2.1 q.2.2).symm
        rw [hf] at h
        refine h.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨du, dv, dzn⟩
        rw [hdZ_dv_def]
        simp [π_v, π_z]; ring
      exact ⟨hX_fd, hY_fd, hZ_fd⟩
    have hDet_formula : ∀ p : ℝ × (ℝ × ℝ),
        let L := fderiv ℝ (slide2BetaBox r_tube) p
        det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) =
          (dX_du p.1 p.2.1 * dY_dv p.1 p.2.1 - dY_du p.1 p.2.1 * dX_dv p.1 p.2.1) * ρ₂ := by
      intro p
      obtain ⟨hX_fd, hY_fd, hZ_fd⟩ := hXZ_fderiv p
      let Lmap : (ℝ × (ℝ × ℝ)) →L[ℝ] R3 := (dX_du p.1 p.2.1 • π_u + dX_dv p.1 p.2.1 • π_v).smulRight e₀ +
        ((dY_du p.1 p.2.1 • π_u + dY_dv p.1 p.2.1 • π_v).smulRight e₁ +
         (dZ_dv p.2.1 • π_v + ρ₂ • π_z).smulRight e₂)
      have hTot : HasFDerivAt (slide2BetaBox r_tube) Lmap p := by
        rw [hBeta_eq]
        exact (hX_fd.smul_const e₀).add ((hY_fd.smul_const e₁).add (hZ_fd.smul_const e₂))
      dsimp only
      rw [hTot.fderiv]
      change det3Vec (Lmap (1, (0, 0))) (Lmap (0, (1, 0))) (Lmap (0, (0, 1))) = _
      have hv1 : Lmap (1, (0, 0)) = BraidClosure.mkR3 (dX_du p.1 p.2.1) (dY_du p.1 p.2.1) 0 := by
        rw [hMkR3_eq]; ext i; fin_cases i <;> simp [Lmap, π_u, π_v, π_z, e₀, e₁, e₂, BraidClosure.mkR3]
      have hv2 : Lmap (0, (1, 0)) = BraidClosure.mkR3 (dX_dv p.1 p.2.1) (dY_dv p.1 p.2.1) (dZ_dv p.2.1) := by
        rw [hMkR3_eq]; ext i; fin_cases i <;> simp [Lmap, π_u, π_v, π_z, e₀, e₁, e₂, BraidClosure.mkR3]
      have hv3 : Lmap (0, (0, 1)) = BraidClosure.mkR3 0 0 ρ₂ := by
        rw [hMkR3_eq]; ext i; fin_cases i <;> simp [Lmap, π_u, π_v, π_z, e₀, e₁, e₂, BraidClosure.mkR3]
      rw [hv1, hv2, hv3]
      simp [det3Vec, BraidClosure.mkR3]; ring
    have h1D_partials : ∀ u v : ℝ,
        HasDerivAt (fun s => XFn s v) (dX_du u v) u ∧
        HasDerivAt (fun t => XFn u t) (dX_dv u v) v ∧
        HasDerivAt (fun s => YFn s v) (dY_du u v) u ∧
        HasDerivAt (fun t => YFn u t) (dY_dv u v) v := by
      intro u v
      obtain ⟨hX_fd, hY_fd, _⟩ := hXZ_fderiv (u, (v, 0))
      have h_emb_u : HasDerivAt (fun s : ℝ => (s, (v, (0 : ℝ)))) (1, (0, 0)) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u (v, (0 : ℝ)))
      have h_emb_v : HasDerivAt (fun t : ℝ => (u, (t, (0 : ℝ)))) (0, (1, 0)) v :=
        (hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v (0 : ℝ)))
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := HasFDerivAt.comp_hasDerivAt u hX_fd h_emb_u
        have hf : ((fun q : ℝ × (ℝ × ℝ) => XFn q.1 q.2.1) ∘ fun s => (s, (v, (0 : ℝ)))) = (fun s => XFn s v) := rfl
        have hd : (dX_du (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_u +
            dX_dv (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_v) (1, (0, 0)) = dX_du u v := by
          simp [π_u, π_v]
        rw [hf, hd] at h; exact h
      · have h := HasFDerivAt.comp_hasDerivAt v hX_fd h_emb_v
        have hf : ((fun q : ℝ × (ℝ × ℝ) => XFn q.1 q.2.1) ∘ fun t => (u, (t, (0 : ℝ)))) = (fun t => XFn u t) := rfl
        have hd : (dX_du (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_u +
            dX_dv (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_v) (0, (1, 0)) = dX_dv u v := by
          simp [π_u, π_v]
        rw [hf, hd] at h; exact h
      · have h := HasFDerivAt.comp_hasDerivAt u hY_fd h_emb_u
        have hf : ((fun q : ℝ × (ℝ × ℝ) => YFn q.1 q.2.1) ∘ fun s => (s, (v, (0 : ℝ)))) = (fun s => YFn s v) := rfl
        have hd : (dY_du (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_u +
            dY_dv (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_v) (1, (0, 0)) = dY_du u v := by
          simp [π_u, π_v]
        rw [hf, hd] at h; exact h
      · have h := HasFDerivAt.comp_hasDerivAt v hY_fd h_emb_v
        have hf : ((fun q : ℝ × (ℝ × ℝ) => YFn q.1 q.2.1) ∘ fun t => (u, (t, (0 : ℝ)))) = (fun t => YFn u t) := rfl
        have hd : (dY_du (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_u +
            dY_dv (u, (v, (0 : ℝ))).1 (u, (v, (0 : ℝ))).2.1 • π_v) (0, (1, 0)) = dY_dv u v := by
          simp [π_u, π_v]
        rw [hf, hd] at h; exact h
    clear hXZ_fderiv π_u π_v π_z hBeta_eq e₀ e₁ e₂ hMkR3_eq hXFn_def hYFn_def hdZ_dv_def dZ_dv
    let A : Set (ℝ × (ℝ × ℝ)) := {p ∈ openBandBox3 | p.2.1 ≤ -1 / 2}
    let B : Set (ℝ × (ℝ × ℝ)) := {p ∈ openBandBox3 | -9 / 16 ≤ p.2.1}
    have hDet_B : ∀ p ∈ B,
        let L := fderiv ℝ (slide2BetaBox r_tube) p
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      rintro ⟨u, v, zn⟩ ⟨hp, hv_ge⟩
      dsimp only at hv_ge ⊢
      rw [hDet_formula (u, (v, zn))]
      have hsimp : dX_du u v * dY_dv u v - dY_du u v * dX_dv u v =
          Rv v * dRv v * r_tube * (Real.sin (r_tube * u) ^ 2 + Real.cos (r_tube * u) ^ 2) := by
        rw [hdX_du_def, hdX_dv_def, hdY_du_def, hdY_dv_def, hc₁_1 v hv_ge, hdc₁_0 v hv_ge]
        ring
      rw [hsimp, Real.sin_sq_add_cos_sq, mul_one]
      have hRv_pos : 0 < Rv v := lt_trans (by norm_num) (hRv_bounds v hp.2.1).1
      have hdRv_p : 0 < dRv v := hdRv_pos v
      positivity
    have hInj_B : Set.InjOn (slide2BetaBox r_tube) B := by
      rintro ⟨u₁, v₁, z₁⟩ ⟨hp₁, hv₁⟩ ⟨u₂, v₂, z₂⟩ ⟨hp₂, hv₂⟩ heq
      dsimp only at hv₁ hv₂
      obtain ⟨hx₁, hy₁, hr₁⟩ := hRad_B_eq u₁ v₁ hv₁
      obtain ⟨hx₂, hy₂, hr₂⟩ := hRad_B_eq u₂ v₂ hv₂
      obtain ⟨hb0_1, hb1_1, hb2_1⟩ := hBeta_coords u₁ v₁ z₁
      obtain ⟨hb0_2, hb1_2, hb2_2⟩ := hBeta_coords u₂ v₂ z₂
      have hc0 : XFn u₁ v₁ = XFn u₂ v₂ := by rw [← hb0_1, ← hb0_2, heq]
      have hc1 : YFn u₁ v₁ = YFn u₂ v₂ := by rw [← hb1_1, ← hb1_2, heq]
      have hc2 : ZFn v₁ z₁ = ZFn v₂ z₂ := by rw [← hb2_1, ← hb2_2, heq]
      have hRv₁_pos : 0 < Rv v₁ := lt_trans (by norm_num) (hRv_bounds v₁ hp₁.2.1).1
      have hRv₂_pos : 0 < Rv v₂ := lt_trans (by norm_num) (hRv_bounds v₂ hp₂.2.1).1
      have hRv_sq : (Rv v₁) ^ 2 = (Rv v₂) ^ 2 := by rw [← hr₁, hc0, hc1, hr₂]
      have hRv_eq : Rv v₁ = Rv v₂ := by nlinarith [hRv₁_pos, hRv₂_pos, hRv_sq]
      have hv_eq : v₁ = v₂ := hRv_mono.injective hRv_eq
      have hz_eq : z₁ = z₂ := by
        rw [hv_eq, hZFn_def, hZFn_def] at hc2
        exact mul_left_cancel₀ (ne_of_gt hρ₂_pos) (add_left_cancel hc2)
      rw [hx₁, hx₂, hv_eq] at hc0
      rw [hy₁, hy₂, hv_eq] at hc1
      have hcos_eq : Real.cos (r_tube * u₁) = Real.cos (r_tube * u₂) :=
        mul_left_cancel₀ (ne_of_gt hRv₂_pos) hc0
      have hsin_eq : Real.sin (r_tube * u₁) = Real.sin (r_tube * u₂) := by
        have : -Rv v₂ * Real.sin (r_tube * u₁) = -Rv v₂ * Real.sin (r_tube * u₂) := hc1
        nlinarith [hRv₂_pos, this]
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      have hmem₁ : r_tube * u₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        have hu1 := hp₁.1; dsimp only at hu1
        constructor <;> nlinarith [hu1.1, hu1.2, hr_pos, hr_le, hpi_gt]
      have hmem₂ : r_tube * u₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        have hu2 := hp₂.1; dsimp only at hu2
        constructor <;> nlinarith [hu2.1, hu2.2, hr_pos, hr_le, hpi_gt]
      have htan_eq : Real.tan (r_tube * u₁) = Real.tan (r_tube * u₂) := by
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
      have hru_eq : r_tube * u₁ = r_tube * u₂ :=
        Real.strictMonoOn_tan.injOn hmem₁ hmem₂ htan_eq
      have hu_eq : u₁ = u₂ := mul_left_cancel₀ (ne_of_gt hr_pos) hru_eq
      ext <;> assumption
    have hPartials_A : ∀ u ∈ Set.Ioo (-2 : ℝ) 2, ∀ v : ℝ, -15 / 16 < v → v ≤ -1 / 2 →
        |dX_du u v| ≤ 2 * r_tube ^ 2 ∧
        (9 / 10) * ρ₂ ≤ dX_dv u v ∧
        dY_du u v ≤ -(5 / 8) * r_tube ∧
        |dY_dv u v| ≤ 65 * r_tube := by
      intro u hu v hv_lo hv_hi
      have hv_mem : v ∈ Set.Ioo (-15 / 16 : ℝ) (15 / 16) := ⟨hv_lo, by linarith⟩
      obtain ⟨hRv_lo, hRv_hi⟩ := hRv_bounds v hv_mem
      obtain ⟨hc_nonneg, hc_le, hsin_le, hru_lt⟩ := hTrig_u u hu
      have hc1 := hc₁_bd v
      have hdc1 := hdc₁_bd v
      have hdRv_A : dRv v = ρ₂ := hdRv_A_eq v hv_hi
      have hRv_lt34 : Rv v < 3 / 4 := by linarith [hRv_hi, hρ₂_pos]
      have hsin2 : |Real.sin (r_tube * u)| ≤ 2 * r_tube := le_of_lt (lt_of_le_of_lt hsin_le hru_lt)
      have hb1 : |dX_du u v| ≤ 2 * r_tube ^ 2 := by
        rw [hdX_du_def]
        have heq : |-Rv v * c₁Fn v * r_tube * Real.sin (r_tube * u)| =
            (Rv v * c₁Fn v) * (r_tube * |Real.sin (r_tube * u)|) := by
          have : -Rv v * c₁Fn v * r_tube * Real.sin (r_tube * u) =
              -(Rv v * c₁Fn v * r_tube) * Real.sin (r_tube * u) := by ring
          rw [this, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hc1.1) (le_of_lt hr_pos))]
          ring
        rw [heq]
        have hprod1 : Rv v * c₁Fn v ≤ 3 / 4 := by nlinarith [hc1.1, hc1.2, hRv_lo, hRv_lt34]
        have hprod2 : r_tube * |Real.sin (r_tube * u)| ≤ 2 * r_tube ^ 2 := by
          nlinarith [hr_pos, hsin2, abs_nonneg (Real.sin (r_tube * u))]
        exact le_trans (mul_le_mul hprod1 hprod2 (mul_nonneg (le_of_lt hr_pos) (abs_nonneg _)) (by norm_num))
          (by nlinarith)
      have hb2 : (9 / 10) * ρ₂ ≤ dX_dv u v := by
        rw [hdX_dv_def, hdRv_A]
        have ht1 : 1 - 2 * r_tube ^ 2 ≤ 1 - c₁Fn v * (1 - Real.cos (r_tube * u)) := by
          nlinarith [hc1.1, hc1.2, hc_nonneg, hc_le]
        have hrc : Rv v * dc₁Fn v ≤ (3 / 4) * (64 / 3) := by nlinarith [hdc1.1, hdc1.2, hRv_lo, hRv_lt34]
        have ht2 : (Rv v * dc₁Fn v) * (1 - Real.cos (r_tube * u)) ≤ 16 * (2 * r_tube ^ 2) :=
          le_trans (mul_le_mul hrc hc_le hc_nonneg (by norm_num)) (by ring_nf; rfl)
        have hρ_def : ρ₂ = 8 * r_tube := rfl
        rw [hρ_def]
        nlinarith [hr_pos, hr_le, ht1, ht2]
      have hb3 : dY_du u v ≤ -(5 / 8) * r_tube := by
        rw [hdY_du_def]
        have hcos_gt : 31 / 32 < Real.cos (r_tube * u) := by nlinarith [hc_le, hr_pos, hr_le]
        have hRcos : 5 / 8 < Rv v * Real.cos (r_tube * u) := by nlinarith [hRv_lo, hcos_gt]
        have hterm2 : c₁Fn v * (5 / 8) * r_tube ≤ c₁Fn v * (Rv v * Real.cos (r_tube * u)) * r_tube := by
          have hcr : c₁Fn v * (5 / 8) ≤ c₁Fn v * (Rv v * Real.cos (r_tube * u)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hRcos) hc1.1
          exact mul_le_mul_of_nonneg_right hcr (le_of_lt hr_pos)
        have hrew : c₁Fn v * Rv v * r_tube * Real.cos (r_tube * u) =
            c₁Fn v * (Rv v * Real.cos (r_tube * u)) * r_tube := by ring
        rw [hrew]
        nlinarith [hc1.1, hc1.2, hr_pos, hterm2]
      have hb4 : |dY_dv u v| ≤ 65 * r_tube := by
        rw [hdY_dv_def, hdRv_A]
        have hsub : |dc₁Fn v * ((3 / 4) * r_tube * u - Rv v * Real.sin (r_tube * u)) -
            c₁Fn v * ρ₂ * Real.sin (r_tube * u)| ≤
            |dc₁Fn v * ((3 / 4) * r_tube * u - Rv v * Real.sin (r_tube * u))| +
            |c₁Fn v * ρ₂ * Real.sin (r_tube * u)| := abs_sub _ _
        have hru_abs : |(3 / 4) * r_tube * u| ≤ (3 / 2) * r_tube := by
          have : (3 / 4) * r_tube * u = (3 / 4) * (r_tube * u) := by ring
          rw [this, abs_mul, abs_of_pos (by norm_num), abs_mul, abs_of_pos hr_pos]
          linarith
        have hRsin : |Rv v * Real.sin (r_tube * u)| ≤ (3 / 2) * r_tube := by
          rw [abs_mul, abs_of_pos (lt_trans (by norm_num) hRv_lo)]
          nlinarith [hRv_lt34, hsin2, abs_nonneg (Real.sin (r_tube * u))]
        have hinner : |(3 / 4) * r_tube * u - Rv v * Real.sin (r_tube * u)| ≤ 3 * r_tube := by
          linarith [abs_sub ((3 / 4) * r_tube * u) (Rv v * Real.sin (r_tube * u))]
        have ht1 : |dc₁Fn v * ((3 / 4) * r_tube * u - Rv v * Real.sin (r_tube * u))| ≤ 64 * r_tube := by
          rw [abs_mul, abs_of_nonneg hdc1.1]
          nlinarith [hdc1.2, hinner, abs_nonneg ((3 / 4) * r_tube * u - Rv v * Real.sin (r_tube * u))]
        have ht2 : |c₁Fn v * ρ₂ * Real.sin (r_tube * u)| ≤ r_tube := by
          have : c₁Fn v * ρ₂ * Real.sin (r_tube * u) = (c₁Fn v * ρ₂) * Real.sin (r_tube * u) := by ring
          rw [this, abs_mul, abs_of_nonneg (mul_nonneg hc1.1 (le_of_lt hρ₂_pos))]
          have hcp : c₁Fn v * ρ₂ ≤ 1 / 512 := by nlinarith [hc1.1, hc1.2, hρ₂_pos, hρ₂_le]
          exact le_trans (mul_le_mul hcp hsin2 (abs_nonneg _) (by norm_num)) (by linarith [hr_pos])
        linarith
      exact ⟨hb1, hb2, hb3, hb4⟩
    clear hdX_du_def hdX_dv_def hdY_du_def hdY_dv_def
    have hDet_A : ∀ p ∈ A,
        let L := fderiv ℝ (slide2BetaBox r_tube) p
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      rintro ⟨u, v, zn⟩ ⟨hp, hv_le⟩
      dsimp only at hv_le ⊢
      rw [hDet_formula (u, (v, zn))]
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hPartials_A u hp.1 v hp.2.1.1 hv_le
      have hmain : (9 / 16) * ρ₂ * r_tube ≤ -dY_du u v * dX_dv u v := by
        have hpos1 : (5 / 8) * r_tube ≤ -dY_du u v := by linarith
        have : ((5 / 8) * r_tube) * ((9 / 10) * ρ₂) ≤ (-dY_du u v) * (dX_dv u v) :=
          mul_le_mul hpos1 hb2 (by positivity) (le_trans (by positivity) hpos1)
        linarith
      have hoff : |dX_du u v * dY_dv u v| ≤ 130 * r_tube ^ 3 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul hb1 hb4 (abs_nonneg _) (by positivity)) (by ring_nf; rfl)
      have hoff_lo : -(130 * r_tube ^ 3) ≤ dX_du u v * dY_dv u v := (abs_le.mp hoff).1
      have hgap : 130 * r_tube ^ 3 < (9 / 16) * ρ₂ * r_tube := by
        have hρ_def : ρ₂ = 8 * r_tube := rfl
        rw [hρ_def]
        have hr2_pos : 0 < r_tube ^ 2 := sq_pos_of_pos hr_pos
        have : 130 * r_tube < 9 / 2 := by linarith [hr_le]
        nlinarith [hr2_pos, this]
      have hpar_pos : 0 < dX_du u v * dY_dv u v - dY_du u v * dX_dv u v := by linarith
      exact mul_pos hpar_pos hρ₂_pos
    have hMVT_upper : ∀ (g g' : ℝ → ℝ) (M a b : ℝ), 0 ≤ M →
        (∀ x ∈ Set.Icc (min a b) (max a b), HasDerivAt g (g' x) x ∧ |g' x| ≤ M) →
        |g b - g a| ≤ M * |b - a| := by
      intro g g' M a b hM hderiv
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hmin : min a b = a := min_eq_left (le_of_lt hab)
        have hmax : max a b = b := max_eq_right (le_of_lt hab)
        rw [hmin, hmax] at hderiv
        have hcont : ContinuousOn g (Set.Icc a b) :=
          fun x hx => (hderiv x hx).1.continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab hcont
          (fun x hx => (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).1)
        have hgc_bd : |g' c| ≤ M := (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).2
        have hdiff : g b - g a = g' c * (b - a) := by
          rw [hslope]; field_simp [ne_of_gt (sub_pos.mpr hab)]
        rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
        exact mul_le_mul_of_nonneg_right hgc_bd (le_of_lt (sub_pos.mpr hab))
      · simp
      · have hmin : min a b = b := min_eq_right (le_of_lt hba)
        have hmax : max a b = a := max_eq_left (le_of_lt hba)
        rw [hmin, hmax] at hderiv
        have hcont : ContinuousOn g (Set.Icc b a) :=
          fun x hx => (hderiv x hx).1.continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hba hcont
          (fun x hx => (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).1)
        have hgc_bd : |g' c| ≤ M := (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).2
        have hdiff : g a - g b = g' c * (a - b) := by
          rw [hslope]; field_simp [ne_of_gt (sub_pos.mpr hba)]
        rw [abs_sub_comm b a, abs_sub_comm (g b) (g a), hdiff, abs_mul, abs_of_pos (sub_pos.mpr hba)]
        exact mul_le_mul_of_nonneg_right hgc_bd (le_of_lt (sub_pos.mpr hba))
    have hMVT_lower : ∀ (g g' : ℝ → ℝ) (m a b : ℝ), 0 ≤ m →
        (∀ x ∈ Set.Icc (min a b) (max a b), HasDerivAt g (g' x) x ∧ m ≤ |g' x|) →
        m * |b - a| ≤ |g b - g a| := by
      intro g g' m a b hm hderiv
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hmin : min a b = a := min_eq_left (le_of_lt hab)
        have hmax : max a b = b := max_eq_right (le_of_lt hab)
        rw [hmin, hmax] at hderiv
        have hcont : ContinuousOn g (Set.Icc a b) :=
          fun x hx => (hderiv x hx).1.continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab hcont
          (fun x hx => (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).1)
        have hgc_bd : m ≤ |g' c| := (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).2
        have hdiff : g b - g a = g' c * (b - a) := by
          rw [hslope]; field_simp [ne_of_gt (sub_pos.mpr hab)]
        rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
        exact mul_le_mul_of_nonneg_right hgc_bd (le_of_lt (sub_pos.mpr hab))
      · simp
      · have hmin : min a b = b := min_eq_right (le_of_lt hba)
        have hmax : max a b = a := max_eq_left (le_of_lt hba)
        rw [hmin, hmax] at hderiv
        have hcont : ContinuousOn g (Set.Icc b a) :=
          fun x hx => (hderiv x hx).1.continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hba hcont
          (fun x hx => (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).1)
        have hgc_bd : m ≤ |g' c| := (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).2
        have hdiff : g a - g b = g' c * (a - b) := by
          rw [hslope]; field_simp [ne_of_gt (sub_pos.mpr hba)]
        rw [abs_sub_comm b a, abs_sub_comm (g b) (g a), hdiff, abs_mul, abs_of_pos (sub_pos.mpr hba)]
        exact mul_le_mul_of_nonneg_right hgc_bd (le_of_lt (sub_pos.mpr hba))
    have hInj_A : Set.InjOn (slide2BetaBox r_tube) A := by
      rintro ⟨u₁, v₁, z₁⟩ ⟨hp₁, hv₁⟩ ⟨u₂, v₂, z₂⟩ ⟨hp₂, hv₂⟩ heq
      dsimp only at hv₁ hv₂
      obtain ⟨hb0_1, hb1_1, hb2_1⟩ := hBeta_coords u₁ v₁ z₁
      obtain ⟨hb0_2, hb1_2, hb2_2⟩ := hBeta_coords u₂ v₂ z₂
      have hc0 : XFn u₁ v₁ = XFn u₂ v₂ := by rw [← hb0_1, ← hb0_2, heq]
      have hc1 : YFn u₁ v₁ = YFn u₂ v₂ := by rw [← hb1_1, ← hb1_2, heq]
      have hc2 : ZFn v₁ z₁ = ZFn v₂ z₂ := by rw [← hb2_1, ← hb2_2, heq]
      have hz_eq : z₁ = z₂ := by
        rw [hZFn_def, hZFn_def, hChi0 (v₁ + 1 / 2) (by linarith), hChi0 (v₂ + 1 / 2) (by linarith)] at hc2
        exact mul_left_cancel₀ (ne_of_gt hρ₂_pos) (add_left_cancel hc2)
      have hXv_lo : (9 / 10) * ρ₂ * |v₂ - v₁| ≤ |XFn u₁ v₂ - XFn u₁ v₁| := by
        apply hMVT_lower (fun t => XFn u₁ t) (fun t => dX_dv u₁ t) ((9 / 10) * ρ₂) v₁ v₂ (by positivity)
        intro t ht
        have ht_lo : -15 / 16 < t := lt_of_lt_of_le (lt_min hp₁.2.1.1 hp₂.2.1.1) ht.1
        have ht_hi : t ≤ -1 / 2 := le_trans ht.2 (max_le hv₁ hv₂)
        refine ⟨(h1D_partials u₁ t).2.1, ?_⟩
        exact le_trans (hPartials_A u₁ hp₁.1 t ht_lo ht_hi).2.1 (le_abs_self _)
      have hXu_hi : |XFn u₂ v₂ - XFn u₁ v₂| ≤ 2 * r_tube ^ 2 * |u₂ - u₁| := by
        apply hMVT_upper (fun s => XFn s v₂) (fun s => dX_du s v₂) (2 * r_tube ^ 2) u₁ u₂ (by positivity)
        intro s hs
        have hs_mem : s ∈ Set.Ioo (-2 : ℝ) 2 :=
          ⟨lt_of_lt_of_le (lt_min hp₁.1.1 hp₂.1.1) hs.1,
           lt_of_le_of_lt hs.2 (max_lt hp₁.1.2 hp₂.1.2)⟩
        exact ⟨(h1D_partials s v₂).1, (hPartials_A s hs_mem v₂ hp₂.2.1.1 hv₂).1⟩
      have hYu_lo : (5 / 8) * r_tube * |u₂ - u₁| ≤ |YFn u₂ v₂ - YFn u₁ v₂| := by
        apply hMVT_lower (fun s => YFn s v₂) (fun s => dY_du s v₂) ((5 / 8) * r_tube) u₁ u₂ (by positivity)
        intro s hs
        have hs_mem : s ∈ Set.Ioo (-2 : ℝ) 2 :=
          ⟨lt_of_lt_of_le (lt_min hp₁.1.1 hp₂.1.1) hs.1,
           lt_of_le_of_lt hs.2 (max_lt hp₁.1.2 hp₂.1.2)⟩
        refine ⟨(h1D_partials s v₂).2.2.1, ?_⟩
        have hb := (hPartials_A s hs_mem v₂ hp₂.2.1.1 hv₂).2.2.1
        have : (5 / 8) * r_tube ≤ -dY_du s v₂ := by linarith
        exact le_trans this (neg_le_abs _)
      have hYv_hi : |YFn u₁ v₂ - YFn u₁ v₁| ≤ 65 * r_tube * |v₂ - v₁| := by
        apply hMVT_upper (fun t => YFn u₁ t) (fun t => dY_dv u₁ t) (65 * r_tube) v₁ v₂ (by positivity)
        intro t ht
        have ht_lo : -15 / 16 < t := lt_of_lt_of_le (lt_min hp₁.2.1.1 hp₂.2.1.1) ht.1
        have ht_hi : t ≤ -1 / 2 := le_trans ht.2 (max_le hv₁ hv₂)
        exact ⟨(h1D_partials u₁ t).2.2.2, (hPartials_A u₁ hp₁.1 t ht_lo ht_hi).2.2.2⟩
      have hX_eq_abs : |XFn u₁ v₂ - XFn u₁ v₁| = |XFn u₂ v₂ - XFn u₁ v₂| := by
        rw [hc0, abs_sub_comm]
      have hY_eq_abs : |YFn u₂ v₂ - YFn u₁ v₂| = |YFn u₁ v₂ - YFn u₁ v₁| := by
        rw [← hc1, abs_sub_comm]
      have hv_le_u : (36 / 5) * |v₂ - v₁| ≤ 2 * r_tube * |u₂ - u₁| := by
        have h1 : (9 / 10) * (8 * r_tube) * |v₂ - v₁| ≤ 2 * r_tube ^ 2 * |u₂ - u₁| := by
          have hρ_def : ρ₂ = 8 * r_tube := rfl
          rw [← hρ_def]; linarith
        nlinarith [hr_pos, h1]
      have hu_le_v : (5 / 8) * |u₂ - u₁| ≤ 65 * |v₂ - v₁| := by
        have h1 : (5 / 8) * r_tube * |u₂ - u₁| ≤ 65 * r_tube * |v₂ - v₁| := by linarith
        nlinarith [hr_pos, h1]
      have hu_zero : |u₂ - u₁| = 0 := by
        have hnn : 0 ≤ |u₂ - u₁| := abs_nonneg _
        nlinarith [hr_le, hnn, hv_le_u, hu_le_v]
      have hv_zero : |v₂ - v₁| = 0 := by
        rw [hu_zero, mul_zero] at hv_le_u
        have hnn : 0 ≤ |v₂ - v₁| := abs_nonneg _
        linarith
      have hu_eq : u₁ = u₂ := (sub_eq_zero.mp (abs_eq_zero.mp hu_zero)).symm
      have hv_eq : v₁ = v₂ := (sub_eq_zero.mp (abs_eq_zero.mp hv_zero)).symm
      ext <;> assumption
    have hBetaDet : ∀ p ∈ openBandBox3,
        let L := fderiv ℝ (slide2BetaBox r_tube) p
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      intro p hp
      by_cases hv : p.2.1 ≤ -1 / 2
      · exact hDet_A p ⟨hp, hv⟩
      · exact hDet_B p ⟨hp, by linarith⟩
    have hSep_AB : ∀ p₁ ∈ openBandBox3, p₁.2.1 < -9 / 16 →
        ∀ p₂ ∈ openBandBox3, -1 / 2 < p₂.2.1 →
        slide2BetaBox r_tube p₁ ≠ slide2BetaBox r_tube p₂ := by
      rintro ⟨u₁, v₁, z₁⟩ hp₁ hv₁ ⟨u₂, v₂, z₂⟩ hp₂ hv₂ heq
      dsimp only at hv₁ hv₂
      have hlow := hRad_low_lt (u₁, (v₁, z₁)) hp₁ hv₁
      dsimp only at hlow
      have hv₂_ge : -9 / 16 ≤ v₂ := by linarith
      have hhigh_eq := (hRad_B_eq u₂ v₂ hv₂_ge).2.2
      have hRv_gt : 11 / 16 + (1 / 4) * ρ₂ < Rv v₂ := by
        have := hRv_mono hv₂
        rw [hRv_m12] at this; exact this
      obtain ⟨hb0_1, hb1_1, _⟩ := hBeta_coords u₁ v₁ z₁
      obtain ⟨hb0_2, hb1_2, _⟩ := hBeta_coords u₂ v₂ z₂
      have hc0 : XFn u₁ v₁ = XFn u₂ v₂ := by rw [← hb0_1, ← hb0_2, heq]
      have hc1 : YFn u₁ v₁ = YFn u₂ v₂ := by rw [← hb1_1, ← hb1_2, heq]
      rw [hc0, hc1, hhigh_eq] at hlow
      have hpos : 0 < 11 / 16 + (1 / 4) * ρ₂ := by positivity
      nlinarith [hlow, hRv_gt, hpos]
    have hBetaInj : Set.InjOn (slide2BetaBox r_tube) openBandBox3 := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_cases h1A : p₁.2.1 ≤ -1 / 2
      · by_cases h2A : p₂.2.1 ≤ -1 / 2
        · exact hInj_A ⟨hp₁, h1A⟩ ⟨hp₂, h2A⟩ heq
        · push_neg at h2A
          by_cases h1B : -9 / 16 ≤ p₁.2.1
          · exact hInj_B ⟨hp₁, h1B⟩ ⟨hp₂, by linarith⟩ heq
          · push_neg at h1B
            exact False.elim (hSep_AB p₁ hp₁ h1B p₂ hp₂ h2A heq)
      · push_neg at h1A
        by_cases h2B : -9 / 16 ≤ p₂.2.1
        · exact hInj_B ⟨hp₁, by linarith⟩ ⟨hp₂, h2B⟩ heq
        · push_neg at h2B
          exact False.elim (hSep_AB p₂ hp₂ h2B p₁ hp₁ h1A heq.symm)
    exact ⟨hBetaSm, hBetaInj, hBetaDet, hBeta_shell, hDisj_tau2_16⟩
  rcases hPart4 with ⟨hBetaSm, hBetaInj, hBetaDet, hBeta_shell, hDisj_tau2_16⟩
  clear hChiSm hChi0 hChi1 hChiBd hChiDeriv hPsiBd

  
  
  
  have hDisj12 : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 1)) :=
    hDisj1_rin.mono_right hTau2_rin
  have hDisj2_av : Disjoint (slide2Tau2 r_tube '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₈.curve) :=
    hDisjShell_av.mono_left hTau2_shell
  have hDisjBeta_av : Disjoint (slide2BetaBox r_tube '' openBandBox3)
      (rbgTorus3 ∪ Set.range G₈.curve) :=
    hDisjShell_av.mono_left hBeta_shell
  have hδ₁_pos : 0 < slide2Delta1 r_tube := by
    unfold slide2Delta1 slide2SpdSub; positivity
  have hδ₁_lt : slide2Delta1 r_tube < Real.pi / 2 := by
    have heq : slide2Delta1 r_tube = (96 / 31) * r_tube * Real.pi := by
      unfold slide2Delta1 slide2SpdSub; field_simp [ne_of_gt Real.pi_pos]; ring
    rw [heq]
    have hlt : (96 / 31) * r_tube < 1 / 2 := by linarith [hr_le]
    have hmul := mul_lt_mul_of_pos_right hlt Real.pi_pos
    linarith
  have hr_lt_pi2 : r_tube < Real.pi / 2 := by
    linarith [hr_le, Real.pi_gt_three]
  have hLk_cast : gaussLinking B_sub.curve R_in.curve = ((1 : ℤ) : ℝ) := by
    norm_num [hLk]
  obtain ⟨K_sum, hFBS, ⟨τ_sum, σ₁, σ₂, γ₁, γ₂, hWit⟩, _⟩ :=
    hBand.1 B_sub R_in (-2) 0 1 1 (rbgTorus3 ∪ Set.range G₈.curve)
      τ₁ (slide2Tau2 r_tube) (slide2BetaBox r_tube) (slide2Delta1 r_tube) r_tube
      (Or.inl rfl) hClosed hTube1 hTube2 hLk_cast hBetaSm hBetaInj hBetaDet
      hδ₁_pos hδ₁_lt hr_pos hr_lt_pi2 hDisj12 hDisj1_av hDisj2_av hDisjBeta_av
      hDisj_tau2_16 hCol1 hNonRe1 hCol2 hNonRe2
  have hFraming : (-2 : ℤ) + 0 + 2 * (if (1 : ℝ) = 1 then (1 : ℤ) else -1) = 0 := by
    norm_num
  rw [hFraming] at hFBS hWit
  have hStep : RBGAnnulusStep B_sub (-2) G₈ 0 K_sum 0 G₈ 0 :=
    RBGAnnulusStep.slide_B_over_R B_sub (-2) G₈ 0 K_sum 0 R_in
      hDisjB_rin hDisjG_rin hRin hFBS
  exact ⟨r_tube, K_sum, τ₁, τ_sum, σ₁, σ₂, γ₁, γ₂, hr_pos, hr_le, hStep, hWit⟩


theorem slide2_std_uturn_and_sigma_calculus : (ContDiff ℝ (⊤ : ℕ∞) slide2ChiInt ∧
      (∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1) ∧
      (∀ x : ℝ, slide2ChiInt x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : ℝ, slide2ChiInt (1 - x) = 1 - slide2ChiInt x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv slide2ChiInt x)) ∧
    (ContDiff ℝ (⊤ : ℕ∞) slide2UStd ∧
      ContDiff ℝ (⊤ : ℕ∞) slide2VStd ∧
      (∀ s : ℝ, s ≤ -1 / 2 → slide2UStd s = -1 / 2 + s / 2 ∧ slide2VStd s = -3 / 4) ∧
      (∀ s : ℝ, 1 / 2 ≤ s → slide2UStd s = -1 / 2 - s / 2 ∧ slide2VStd s = 3 / 4) ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        slide2UStd s ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        slide2VStd s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      Set.InjOn (fun s => (slide2UStd s, slide2VStd s)) (Set.Icc (-1 : ℝ) 1) ∧
      (∀ s : ℝ, ∀ κ : ℝ, 0 ≤ κ →
        1 / 8 < (slide2UStd s + 1 + κ) * deriv slide2VStd s - slide2VStd s * deriv slide2UStd s) ∧
      (∀ κ ∈ Set.Ioc (0 : ℝ) (1 / 8),
        let Φ_std : ℝ → ℝ := fun s => Real.arctan (slide2VStd s / (slide2UStd s + 1 + κ))
        let a_κ : ℝ := -1 - (3 / 2) * κ
        let b_κ : ℝ := 1 + (3 / 2) * κ
        (∀ s ∈ Set.Icc a_κ b_κ, 0 < slide2UStd s + 1 + κ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ_std (Set.Ioo a_κ b_κ) ∧
        StrictMonoOn Φ_std (Set.Icc a_κ b_κ) ∧
        ∃ Ψ_inv : ℝ → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inv (Set.Ioo (Φ_std a_κ) (Φ_std b_κ)) ∧
          (∀ s ∈ Set.Ioo a_κ b_κ, Ψ_inv (Φ_std s) = s) ∧
          (∀ y ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ),
            Ψ_inv y ∈ Set.Ioo a_κ b_κ ∧ Φ_std (Ψ_inv y) = y))) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux δ) ∧
      (∀ θ : ℝ, θ ≤ Real.pi / 16 → slide2SigmaAux δ θ = δ + (2 / Real.pi) * δ * θ) ∧
      (∀ θ : ℝ, 7 * Real.pi / 16 ≤ θ →
        slide2SigmaAux δ θ = 2 * Real.pi - δ + (2 / Real.pi) * δ * (θ - Real.pi / 2)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < deriv (slide2SigmaAux δ) θ) ∧
      (slide2SigmaAux δ) '' Set.Icc (0 : ℝ) (Real.pi / 2) = Set.Icc δ (2 * Real.pi - δ)) :=
by
  
  have hContDiff_of_deriv : ∀ (f f' : ℝ → ℝ),
      (∀ x : ℝ, HasDerivAt f (f' x) x) →
      ContDiff ℝ (⊤ : ℕ∞) f' →
      ContDiff ℝ (⊤ : ℕ∞) f := by
    intro f f' hd hf'
    have hDiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
    have hDerivEq : deriv f = f' := funext fun x => (hd x).deriv
    rw [contDiff_infty]
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hDiff.continuous
    | succ n _ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hDiff, by simp, ?_⟩
      rw [hDerivEq]
      exact hf'.of_le (WithTop.coe_le_coe.mpr le_top)

  
  have hSmoothInvIoo : ∀ (f : ℝ → ℝ) (A B a b : ℝ),
      A < a → a < b → b < B →
      ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo A B) →
      (∀ s ∈ Set.Ioo A B, 0 < deriv f s) →
      StrictMonoOn f (Set.Icc a b) ∧
      ∃ g : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioo (f a) (f b)) ∧
        (∀ s ∈ Set.Ioo a b, g (f s) = s) ∧
        (∀ y ∈ Set.Ioo (f a) (f b), g y ∈ Set.Ioo a b ∧ f (g y) = y) := by
    intro f A B a b hAa hab hbB hf hderiv
    have hSub_Icc : Set.Icc a b ⊆ Set.Ioo A B := fun s hs =>
      ⟨lt_of_lt_of_le hAa hs.1, lt_of_le_of_lt hs.2 hbB⟩
    have hMono_AB : StrictMonoOn f (Set.Ioo A B) :=
      strictMonoOn_of_deriv_pos (convex_Ioo A B) hf.continuousOn
        (by simpa [interior_Ioo] using hderiv)
    have hMono_ab : StrictMonoOn f (Set.Icc a b) := hMono_AB.mono hSub_Icc
    have hInj : Set.InjOn f (Set.Ioo a b) := (hMono_ab.mono Set.Ioo_subset_Icc_self).injOn
    let g : ℝ → ℝ := Function.invFunOn f (Set.Ioo a b)
    have hLeft : ∀ s ∈ Set.Ioo a b, g (f s) = s := fun s hs => hInj.leftInvOn_invFunOn hs
    have hRight : ∀ y ∈ Set.Ioo (f a) (f b), g y ∈ Set.Ioo a b ∧ f (g y) = y := by
      intro y hy
      have h_iv := intermediate_value_Ioo (le_of_lt hab) (hf.continuousOn.mono hSub_Icc) hy
      rcases h_iv with ⟨s₀, hs₀, rfl⟩
      exact ⟨by rw [hLeft s₀ hs₀]; exact hs₀, by rw [hLeft s₀ hs₀]⟩
    refine ⟨hMono_ab, g, ?_, hLeft, hRight⟩
    intro y₀ hy₀
    obtain ⟨hs₀_ab, hfs₀⟩ := hRight y₀ hy₀
    set s₀ : ℝ := g y₀
    have hs₀_AB : s₀ ∈ Set.Ioo A B := hSub_Icc (Set.Ioo_subset_Icc_self hs₀_ab)
    have hf_s₀ : ContDiffAt ℝ (⊤ : ℕ∞) f s₀ := hf.contDiffAt (isOpen_Ioo.mem_nhds hs₀_AB)
    set d : ℝ := deriv f s₀
    have hd_pos : 0 < d := hderiv s₀ hs₀_AB
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have hderiv_at : HasDerivAt f d s₀ := (hf_s₀.differentiableAt (by decide)).hasDerivAt
    let e_lin : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd_ne)
    have h_lin : (e_lin : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ d := by
      ext1
      simp [e_lin, ContinuousLinearEquiv.unitsEquivAut]
    have hf'_fderiv : HasFDerivAt f (e_lin : ℝ →L[ℝ] ℝ) s₀ := by
      rw [h_lin]
      exact hderiv_at.hasFDerivAt
    let e : OpenPartialHomeomorph ℝ ℝ :=
      ContDiffAt.toOpenPartialHomeomorph f hf_s₀ hf'_fderiv (by decide)
    have he_coe : (e : ℝ → ℝ) = f :=
      ContDiffAt.toOpenPartialHomeomorph_coe hf_s₀ hf'_fderiv (by decide)
    have hs₀_src : s₀ ∈ e.source :=
      ContDiffAt.mem_toOpenPartialHomeomorph_source hf_s₀ hf'_fderiv (by decide)
    have hes₀ : e s₀ = y₀ := by rw [he_coe]; exact hfs₀
    have hy₀_tgt : y₀ ∈ e.target := hes₀ ▸ e.map_source hs₀_src
    have he_symm_y₀ : e.symm y₀ = s₀ := hes₀ ▸ e.left_inv hs₀_src
    have he_symm_sm : ContDiffAt ℝ (⊤ : ℕ∞) e.symm y₀ := by
      apply OpenPartialHomeomorph.contDiffAt_symm_deriv e hd_ne hy₀_tgt
      · rw [he_coe, he_symm_y₀]
        exact hderiv_at
      · rw [he_coe, he_symm_y₀]
        exact hf_s₀
    have hEv : g =ᶠ[nhds y₀] e.symm := by
      have hV1 : e.target ∈ nhds y₀ := e.open_target.mem_nhds hy₀_tgt
      have hV2 : e.symm ⁻¹' Set.Ioo a b ∈ nhds y₀ :=
        he_symm_sm.continuousAt.preimage_mem_nhds
          (by rw [he_symm_y₀]; exact isOpen_Ioo.mem_nhds hs₀_ab)
      filter_upwards [hV1, hV2] with y hy1 hy2
      have hfy : f (e.symm y) = y := by
        rw [← he_coe]
        exact e.right_inv hy1
      calc g y = g (f (e.symm y)) := by rw [hfy]
        _ = e.symm y := hLeft (e.symm y) hy2
    exact (he_symm_sm.congr_of_eventuallyEq hEv).contDiffWithinAt

  
  
  
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_le0 : ∀ w : ℝ, w ≤ 0 → symmStep w = 0 := by
    intro w hw
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hw,
      Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 1 - w)]
    norm_num
  have hSymm_ge1 : ∀ w : ℝ, 1 ≤ w → symmStep w = 1 := by
    intro w hw
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hw,
      Real.smoothTransition.zero_of_nonpos (by linarith : 1 - w ≤ 0)]
    norm_num
  have hSymm_Icc : ∀ w : ℝ, 0 ≤ symmStep w ∧ symmStep w ≤ 1 := by
    intro w
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg w
    have h2 := Real.smoothTransition.le_one w
    have h3 := Real.smoothTransition.nonneg (1 - w)
    have h4 := Real.smoothTransition.le_one (1 - w)
    exact ⟨by linarith, by linarith⟩
  have hSymm_pos : ∀ w : ℝ, 0 < w → 0 < symmStep w := by
    intro w hw
    unfold symmStep
    have h1 := Real.smoothTransition.pos_of_pos hw
    have h2 := Real.smoothTransition.le_one (1 - w)
    linarith
  have hSymm_refl : ∀ w : ℝ, symmStep w + symmStep (1 - w) = 1 := by
    intro w
    unfold symmStep
    rw [sub_sub_cancel]
    ring
  have hSymm_int : intervalIntegral symmStep 0 1 MeasureTheory.volume = 1 / 2 := by
    have hsub : intervalIntegral (fun w => symmStep (1 - w)) 0 1 MeasureTheory.volume =
        intervalIntegral symmStep 0 1 MeasureTheory.volume := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) symmStep 1
      have ha0 : (1 : ℝ) - 1 = 0 := sub_self 1
      have hb0 : (1 : ℝ) - 0 = 1 := sub_zero 1
      rw [ha0, hb0] at h
      exact h
    have hi1 : IntervalIntegrable symmStep MeasureTheory.volume 0 1 :=
      hSymm_sm.continuous.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun w => symmStep (1 - w)) MeasureTheory.volume 0 1 :=
      (hSymm_sm.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    have hadd : intervalIntegral symmStep 0 1 MeasureTheory.volume +
        intervalIntegral (fun w => symmStep (1 - w)) 0 1 MeasureTheory.volume = 1 := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      have hcongr :
          intervalIntegral (fun w => symmStep w + symmStep (1 - w)) 0 1 MeasureTheory.volume =
          intervalIntegral (fun _ => (1 : ℝ)) 0 1 MeasureTheory.volume :=
        intervalIntegral.integral_congr (fun w _ => hSymm_refl w)
      rw [hcongr, intervalIntegral.integral_const]
      norm_num
    linarith

  have hPsi_sm : ContDiff ℝ (⊤ : ℕ∞) slide2Psi0 := by
    unfold slide2Psi0
    exact (hSymm_sm.comp (contDiff_const.mul contDiff_id)).mul
      (hSymm_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hPsi_le0 : ∀ u : ℝ, u ≤ 0 → slide2Psi0 u = 0 := by
    intro u hu
    unfold slide2Psi0
    rw [hSymm_le0 (4 * u) (by linarith), zero_mul]
  have hPsi_ge1 : ∀ u : ℝ, 1 ≤ u → slide2Psi0 u = 0 := by
    intro u hu
    unfold slide2Psi0
    rw [hSymm_le0 (4 * (1 - u)) (by linarith), mul_zero]
  have hPsi_nonneg : ∀ u : ℝ, 0 ≤ slide2Psi0 u := by
    intro u
    unfold slide2Psi0
    exact mul_nonneg (hSymm_Icc (4 * u)).1 (hSymm_Icc (4 * (1 - u))).1
  have hPsi_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < slide2Psi0 u := by
    intro u hu
    unfold slide2Psi0
    exact mul_pos (hSymm_pos (4 * u) (by linarith [hu.1]))
      (hSymm_pos (4 * (1 - u)) (by linarith [hu.2]))
  have hPsi_one : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), slide2Psi0 u = 1 := by
    intro u hu
    unfold slide2Psi0
    rw [hSymm_ge1 (4 * u) (by linarith [hu.1]),
      hSymm_ge1 (4 * (1 - u)) (by linarith [hu.2]), mul_one]
  have hPsi_sym : ∀ u : ℝ, slide2Psi0 (1 - u) = slide2Psi0 u := by
    intro u
    unfold slide2Psi0
    rw [sub_sub_cancel, mul_comm]
  have hPsi_int_q1 : intervalIntegral slide2Psi0 0 (1 / 4) MeasureTheory.volume = 1 / 8 := by
    have hcongr : intervalIntegral slide2Psi0 0 (1 / 4) MeasureTheory.volume =
        intervalIntegral (fun u => symmStep (4 * u)) 0 (1 / 4) MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hu
      unfold slide2Psi0
      rw [hSymm_ge1 (4 * (1 - u)) (by linarith [hu.2]), mul_one]
    have hmul :=
      intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / 4) (f := symmStep) 4
    have ha0 : (4 : ℝ) * 0 = 0 := by norm_num
    have hb0 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
    rw [ha0, hb0] at hmul
    change 4 * intervalIntegral (fun u => symmStep (4 * u)) 0 (1 / 4) MeasureTheory.volume =
      intervalIntegral symmStep 0 1 MeasureTheory.volume at hmul
    linarith [hcongr, hmul, hSymm_int]
  have hPsi_int_mid : intervalIntegral slide2Psi0 (1 / 4) (3 / 4) MeasureTheory.volume = 1 / 2 := by
    have hcongr : intervalIntegral slide2Psi0 (1 / 4) (3 / 4) MeasureTheory.volume =
        intervalIntegral (fun _ => (1 : ℝ)) (1 / 4) (3 / 4) MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
      exact hPsi_one u hu
    rw [hcongr, intervalIntegral.integral_const]
    norm_num
  have hPsi_int_q3 : intervalIntegral slide2Psi0 (3 / 4) 1 MeasureTheory.volume = 1 / 8 := by
    have hcongr : intervalIntegral slide2Psi0 (3 / 4) 1 MeasureTheory.volume =
        intervalIntegral (fun u => slide2Psi0 (1 - u)) (3 / 4) 1 MeasureTheory.volume :=
      intervalIntegral.integral_congr (fun u _ => (hPsi_sym u).symm)
    have hsub := intervalIntegral.integral_comp_sub_left (a := (3 / 4 : ℝ)) (b := 1) slide2Psi0 1
    have ha0 : (1 : ℝ) - 1 = 0 := sub_self 1
    have hb0 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [ha0, hb0] at hsub
    exact (hcongr.trans hsub).trans hPsi_int_q1
  have hPsi_int01 : intervalIntegral slide2Psi0 0 1 MeasureTheory.volume = 3 / 4 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 4))
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 / 4 : ℝ) (3 / 4))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (3 / 4))
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (3 / 4 : ℝ) 1)
    linarith [h1, h2, hPsi_int_q1, hPsi_int_mid, hPsi_int_q3]

  have hChi_hd : ∀ x : ℝ, HasDerivAt slide2ChiInt ((4 / 3) * slide2Psi0 x) x := by
    intro x
    unfold slide2ChiInt
    exact ((hPsi_sm.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (4 / 3 : ℝ)
  have hChi_sm : ContDiff ℝ (⊤ : ℕ∞) slide2ChiInt :=
    hContDiff_of_deriv slide2ChiInt (fun x => (4 / 3) * slide2Psi0 x) hChi_hd
      (contDiff_const.mul hPsi_sm)
  have hChi_qtr : slide2ChiInt (1 / 4) = 1 / 6 := by
    unfold slide2ChiInt
    rw [hPsi_int_q1]
    norm_num
  have hChi_le0 : ∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0 := by
    intro x hx
    unfold slide2ChiInt
    have hcongr : intervalIntegral slide2Psi0 0 x MeasureTheory.volume =
        intervalIntegral (fun _ => (0 : ℝ)) 0 x MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_ge hx] at hu
      exact hPsi_le0 u hu.2
    rw [hcongr, intervalIntegral.integral_zero, mul_zero]
  have hChi_ge1 : ∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1 := by
    intro x hx
    unfold slide2ChiInt
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1)
      (hPsi_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 : ℝ) x)
    have htail : intervalIntegral slide2Psi0 1 x MeasureTheory.volume = 0 := by
      have hcongr : intervalIntegral slide2Psi0 1 x MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) 1 x MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hx] at hu
        exact hPsi_ge1 u hu.1
      rw [hcongr, intervalIntegral.integral_zero]
    rw [← hadj, hPsi_int01, htail]
    norm_num
  have hChi_mono : Monotone slide2ChiInt := by
    apply monotone_of_deriv_nonneg (fun x => (hChi_hd x).differentiableAt)
    intro x
    rw [(hChi_hd x).deriv]
    exact mul_nonneg (by norm_num) (hPsi_nonneg x)
  have hChi_Icc : ∀ x : ℝ, slide2ChiInt x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    constructor
    · by_cases hx : x ≤ 0
      · rw [hChi_le0 x hx]
      · calc (0 : ℝ) = slide2ChiInt 0 := (hChi_le0 0 le_rfl).symm
          _ ≤ slide2ChiInt x := hChi_mono (le_of_lt (not_le.mp hx))
    · by_cases hx : 1 ≤ x
      · rw [hChi_ge1 x hx]
      · calc slide2ChiInt x ≤ slide2ChiInt 1 := hChi_mono (le_of_lt (not_le.mp hx))
          _ = 1 := hChi_ge1 1 le_rfl
  have hChi_sym : ∀ x : ℝ, slide2ChiInt (1 - x) = 1 - slide2ChiInt x := by
    let H : ℝ → ℝ := fun x => slide2ChiInt (1 - x) + slide2ChiInt x
    have hH_hd : ∀ x : ℝ, HasDerivAt H 0 x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
        HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_id x)
      have h2 : HasDerivAt (slide2ChiInt ∘ fun t : ℝ => 1 - t)
          (((4 / 3) * slide2Psi0 (1 - x)) * (0 - 1)) x :=
        HasDerivAt.comp x (hChi_hd (1 - x)) h1
      have h3 : HasDerivAt H
          (((4 / 3) * slide2Psi0 (1 - x)) * (0 - 1) + (4 / 3) * slide2Psi0 x) x :=
        h2.add (hChi_hd x)
      have h0 : ((4 / 3) * slide2Psi0 (1 - x)) * (0 - 1) + (4 / 3) * slide2Psi0 x = 0 := by
        rw [hPsi_sym x]
        ring
      rw [h0] at h3
      exact h3
    have hH_const : ∀ x : ℝ, H x = H 0 := fun x =>
      is_const_of_deriv_eq_zero (fun t => (hH_hd t).differentiableAt)
        (fun t => (hH_hd t).deriv) x 0
    intro x
    have hx := hH_const x
    dsimp [H] at hx
    rw [sub_zero, hChi_ge1 1 le_rfl, hChi_le0 0 le_rfl, add_zero] at hx
    linarith
  have hChi_deriv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv slide2ChiInt x := by
    intro x hx
    rw [(hChi_hd x).deriv]
    exact mul_pos (by norm_num) (hPsi_pos x hx)
  have hChi_strictMono : StrictMonoOn slide2ChiInt (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hChi_sm.continuous.continuousOn
      (by simpa [interior_Icc] using hChi_deriv_pos)
  have hChi_half : slide2ChiInt (1 / 2) = 1 / 2 := by
    have h := hChi_sym (1 / 2)
    norm_num at h
    linarith

  
  
  
  have hV_sm : ContDiff ℝ (⊤ : ℕ∞) slide2VStd := by
    unfold slide2VStd
    exact contDiff_const.add (contDiff_const.mul (hChi_sm.comp (contDiff_id.add contDiff_const)))
  have hV_hd : ∀ s : ℝ, HasDerivAt slide2VStd (2 * slide2Psi0 (s + 1 / 2)) s := by
    intro s
    unfold slide2VStd
    have h1 : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 s :=
      (hasDerivAt_id s).add_const (1 / 2 : ℝ)
    have h2 : HasDerivAt (slide2ChiInt ∘ fun t : ℝ => t + 1 / 2)
        (((4 / 3) * slide2Psi0 (s + 1 / 2)) * 1) s :=
      HasDerivAt.comp s (hChi_hd (s + 1 / 2)) h1
    have h3 : HasDerivAt (fun t : ℝ => -(3 / 4 : ℝ) + (3 / 2 : ℝ) * slide2ChiInt (t + 1 / 2))
        ((3 / 2 : ℝ) * (((4 / 3) * slide2Psi0 (s + 1 / 2)) * 1)) s :=
      (h2.const_mul (3 / 2 : ℝ)).const_add (-(3 / 4 : ℝ))
    have hval : (3 / 2 : ℝ) * (((4 / 3) * slide2Psi0 (s + 1 / 2)) * 1) =
        2 * slide2Psi0 (s + 1 / 2) := by ring
    rw [hval] at h3
    exact h3
  have hV_left : ∀ s : ℝ, s ≤ -1 / 2 → slide2VStd s = -3 / 4 := by
    intro s hs
    unfold slide2VStd
    rw [hChi_le0 (s + 1 / 2) (by linarith)]
    norm_num
  have hV_right : ∀ s : ℝ, 1 / 2 ≤ s → slide2VStd s = 3 / 4 := by
    intro s hs
    unfold slide2VStd
    rw [hChi_ge1 (s + 1 / 2) (by linarith)]
    norm_num
  have hV_Icc : ∀ s : ℝ, slide2VStd s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro s
    unfold slide2VStd
    have hc := hChi_Icc (s + 1 / 2)
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hV_odd : ∀ s : ℝ, slide2VStd (-s) = -slide2VStd s := by
    intro s
    unfold slide2VStd
    have harg : -s + (1 / 2 : ℝ) = 1 - (s + 1 / 2) := by ring
    rw [harg, hChi_sym (s + 1 / 2)]
    ring
  have hV_zero : slide2VStd 0 = 0 := by
    have h := hV_odd 0
    rw [neg_zero] at h
    linarith
  have hV_mono : Monotone slide2VStd := by
    apply monotone_of_deriv_nonneg (fun s => (hV_hd s).differentiableAt)
    intro s
    rw [(hV_hd s).deriv]
    exact mul_nonneg (by norm_num) (hPsi_nonneg (s + 1 / 2))
  have hV_nonpos : ∀ s : ℝ, s ≤ 0 → slide2VStd s ≤ 0 := by
    intro s hs
    calc slide2VStd s ≤ slide2VStd 0 := hV_mono hs
      _ = 0 := hV_zero
  have hV_lt_neg_half : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (-1 / 4), slide2VStd s < -1 / 2 := by
    intro s hs
    unfold slide2VStd
    have hlt : slide2ChiInt (s + 1 / 2) < slide2ChiInt (1 / 4) :=
      hChi_strictMono ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by norm_num) (by linarith [hs.2])
    rw [hChi_qtr] at hlt
    linarith

  have hUVel_sm : ContDiff ℝ (⊤ : ℕ∞) slide2UVel := by
    unfold slide2UVel
    exact contDiff_const.mul
      ((contDiff_const.sub (hChi_sm.comp ((contDiff_const.mul contDiff_id).add contDiff_const))).sub
        (hChi_sm.comp (contDiff_const.mul contDiff_id)))
  have hUVel_odd : ∀ t : ℝ, slide2UVel (-t) = -slide2UVel t := by
    intro t
    unfold slide2UVel
    have h1 : 2 * (-t) + 1 = 1 - 2 * t := by ring
    have h2 : 2 * (-t) = 1 - (2 * t + 1) := by ring
    rw [h1, h2, hChi_sym (2 * t), hChi_sym (2 * t + 1)]
    ring
  have hUVel_le_half : ∀ t : ℝ, slide2UVel t ≤ 1 / 2 := by
    intro t
    unfold slide2UVel
    have hc1 := (hChi_Icc (2 * t + 1)).1
    have hc2 := (hChi_Icc (2 * t)).1
    linarith
  have hUVel_left : ∀ t : ℝ, t ≤ -1 / 2 → slide2UVel t = 1 / 2 := by
    intro t ht
    unfold slide2UVel
    rw [hChi_le0 (2 * t + 1) (by linarith), hChi_le0 (2 * t) (by linarith)]
    norm_num
  have hUVel_nonneg_neg : ∀ t : ℝ, t ≤ 0 → 0 ≤ slide2UVel t := by
    intro t ht
    unfold slide2UVel
    rw [hChi_le0 (2 * t) (by linarith)]
    have hc1 := (hChi_Icc (2 * t + 1)).2
    linarith
  have hUVel_pos_neg : ∀ t : ℝ, t < 0 → 0 < slide2UVel t := by
    intro t ht
    by_cases hle : t ≤ -1 / 2
    · rw [hUVel_left t hle]
      norm_num
    · have hgt : -1 / 2 < t := not_le.mp hle
      unfold slide2UVel
      rw [hChi_le0 (2 * t) (by linarith)]
      have hlt : slide2ChiInt (2 * t + 1) < slide2ChiInt 1 :=
        hChi_strictMono ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith)
      rw [hChi_ge1 1 le_rfl] at hlt
      linarith

  have hU_hd : ∀ s : ℝ, HasDerivAt slide2UStd (slide2UVel s) s := by
    intro s
    unfold slide2UStd
    simpa using ((hUVel_sm.continuous.integral_hasStrictDerivAt (-1) s).hasDerivAt).const_add (-1)
  have hU_sm : ContDiff ℝ (⊤ : ℕ∞) slide2UStd :=
    hContDiff_of_deriv slide2UStd slide2UVel hU_hd hUVel_sm
  have hU_even : ∀ s : ℝ, slide2UStd (-s) = slide2UStd s := by
    let G : ℝ → ℝ := fun s => slide2UStd (-s) - slide2UStd s
    have hG_hd : ∀ s : ℝ, HasDerivAt G 0 s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
      have h2 := ((hU_hd (-s)).comp s h1).sub (hU_hd s)
      have h0 : slide2UVel (-s) * (-1) - slide2UVel s = 0 := by
        rw [hUVel_odd s]
        ring
      rw [h0] at h2
      exact h2
    have hG_const : ∀ s : ℝ, G s = G 0 := fun s =>
      is_const_of_deriv_eq_zero (fun t => (hG_hd t).differentiableAt)
        (fun t => (hG_hd t).deriv) s 0
    intro s
    have hs := hG_const s
    dsimp [G] at hs
    rw [neg_zero, sub_self] at hs
    linarith
  have hU_left : ∀ s : ℝ, s ≤ -1 / 2 → slide2UStd s = -1 / 2 + s / 2 := by
    intro s hs
    unfold slide2UStd
    have hcongr : intervalIntegral slide2UVel (-1) s MeasureTheory.volume =
        intervalIntegral (fun _ => (1 / 2 : ℝ)) (-1) s MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht_le : t ≤ -1 / 2 := by
        rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      exact hUVel_left t ht_le
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hU_right : ∀ s : ℝ, 1 / 2 ≤ s → slide2UStd s = -1 / 2 - s / 2 := by
    intro s hs
    rw [← hU_even s, hU_left (-s) (by linarith)]
    ring
  have hU_strictMono_neg : StrictMonoOn slide2UStd (Set.Icc (-1 : ℝ) 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-1) 0) hU_sm.continuous.continuousOn
      (by
        rw [interior_Icc]
        intro t ht
        rw [(hU_hd t).deriv]
        exact hUVel_pos_neg t ht.2)
  have hU_zero_le : slide2UStd 0 ≤ -1 / 2 := by
    let K : ℝ → ℝ := fun t => (1 / 2) * t - slide2UStd t
    have hK_hd : ∀ t : ℝ, HasDerivAt K (1 / 2 - slide2UVel t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
      exact h1.sub (hU_hd t)
    have hK_mono : Monotone K := by
      apply monotone_of_deriv_nonneg (fun t => (hK_hd t).differentiableAt)
      intro t
      rw [(hK_hd t).deriv]
      linarith [hUVel_le_half t]
    have hcmp : K (-1 / 2) ≤ K 0 := hK_mono (by norm_num)
    dsimp [K] at hcmp
    rw [hU_left (-1 / 2) le_rfl] at hcmp
    linarith
  have hU_Ioo : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, slide2UStd s ∈ Set.Ioo (-1 : ℝ) (-1 / 4) := by
    intro s hs
    have habs : |s| < 1 := abs_lt.mpr hs
    have habs_nn : 0 ≤ |s| := abs_nonneg s
    set r : ℝ := -|s|
    have hr_eq : slide2UStd r = slide2UStd s := by
      dsimp [r]
      rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, hU_even s]
      · rw [h, neg_neg]
    have hr_mem : r ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hlo : -1 < slide2UStd r := by
      have h1 := hU_strictMono_neg ⟨le_rfl, by norm_num⟩ hr_mem (by linarith)
      rw [hU_left (-1) (by norm_num)] at h1
      linarith
    have hhi : slide2UStd r ≤ slide2UStd 0 :=
      hU_strictMono_neg.monotoneOn hr_mem ⟨by norm_num, le_rfl⟩ (by linarith)
    rw [← hr_eq]
    exact ⟨hlo, by linarith [hhi, hU_zero_le]⟩

  have hUV_left : ∀ s : ℝ, s ≤ -1 / 2 → slide2UStd s = -1 / 2 + s / 2 ∧ slide2VStd s = -3 / 4 :=
    fun s hs => ⟨hU_left s hs, hV_left s hs⟩
  have hUV_right : ∀ s : ℝ, 1 / 2 ≤ s → slide2UStd s = -1 / 2 - s / 2 ∧ slide2VStd s = 3 / 4 :=
    fun s hs => ⟨hU_right s hs, hV_right s hs⟩
  have hUV_mid : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      slide2UStd s ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ slide2VStd s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) :=
    fun s hs => ⟨hU_Ioo s hs, hV_Icc s⟩

  
  have hUV_star_neg : ∀ s : ℝ, s ≤ 0 → ∀ κ : ℝ, 0 ≤ κ →
      1 / 8 < (slide2UStd s + 1 + κ) * deriv slide2VStd s - slide2VStd s * deriv slide2UStd s := by
    intro s hs κ hκ
    rw [(hV_hd s).deriv, (hU_hd s).deriv]
    by_cases h1 : s ≤ -1 / 2
    · rw [hPsi_le0 (s + 1 / 2) (by linarith), hV_left s h1, hUVel_left s h1]
      norm_num
    · have h1_gt : -1 / 2 < s := not_le.mp h1
      have hu_gt : -3 / 4 < slide2UStd s := by
        have hm := hU_strictMono_neg (by norm_num : (-1 / 2 : ℝ) ∈ Set.Icc (-1) 0)
          ⟨by linarith, hs⟩ h1_gt
        rw [hU_left (-1 / 2) le_rfl] at hm
        linarith
      by_cases h2 : s < -1 / 4
      · have hterm1 : 0 < (slide2UStd s + 1 + κ) * (2 * slide2Psi0 (s + 1 / 2)) :=
          mul_pos (by linarith)
            (mul_pos (by norm_num) (hPsi_pos (s + 1 / 2) ⟨by linarith, by linarith⟩))
        have hv_lt : slide2VStd s < -1 / 2 := hV_lt_neg_half s ⟨h1_gt, h2⟩
        have huvel_gt : 1 / 4 < slide2UVel s := by
          unfold slide2UVel
          rw [hChi_le0 (2 * s) (by linarith)]
          have hchi_lt : slide2ChiInt (2 * s + 1) < slide2ChiInt (1 / 2) :=
            hChi_strictMono ⟨by linarith, by linarith⟩ (by norm_num) (by linarith)
          rw [hChi_half] at hchi_lt
          linarith
        nlinarith
      · have h2_ge : -1 / 4 ≤ s := not_lt.mp h2
        have hpsi_eq : slide2Psi0 (s + 1 / 2) = 1 :=
          hPsi_one (s + 1 / 2) ⟨by linarith, by linarith⟩
        rw [hpsi_eq]
        have hv_np : slide2VStd s ≤ 0 := hV_nonpos s hs
        have huvel_nn : 0 ≤ slide2UVel s := hUVel_nonneg_neg s hs
        nlinarith
  have hUV_star : ∀ s : ℝ, ∀ κ : ℝ, 0 ≤ κ →
      1 / 8 < (slide2UStd s + 1 + κ) * deriv slide2VStd s - slide2VStd s * deriv slide2UStd s := by
    intro s κ hκ
    by_cases hs : s ≤ 0
    · exact hUV_star_neg s hs κ hκ
    · have hs_pos : 0 < s := not_le.mp hs
      have hneg := hUV_star_neg (-s) (by linarith) κ hκ
      have hdV_even : deriv slide2VStd (-s) = deriv slide2VStd s := by
        rw [(hV_hd (-s)).deriv, (hV_hd s).deriv]
        have harg : -s + (1 / 2 : ℝ) = 1 - (s + 1 / 2) := by ring
        rw [harg, hPsi_sym (s + 1 / 2)]
      have hdU_odd : deriv slide2UStd (-s) = -deriv slide2UStd s := by
        rw [(hU_hd (-s)).deriv, (hU_hd s).deriv, hUVel_odd s]
      rw [hU_even s, hdV_even, hV_odd s, hdU_odd] at hneg
      linarith

  
  have hPolar : ∀ κ ∈ Set.Ioc (0 : ℝ) (1 / 8),
      let Φ_std : ℝ → ℝ := fun s => Real.arctan (slide2VStd s / (slide2UStd s + 1 + κ))
      let a_κ : ℝ := -1 - (3 / 2) * κ
      let b_κ : ℝ := 1 + (3 / 2) * κ
      (∀ s ∈ Set.Icc a_κ b_κ, 0 < slide2UStd s + 1 + κ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ_std (Set.Ioo a_κ b_κ) ∧
      StrictMonoOn Φ_std (Set.Icc a_κ b_κ) ∧
      ∃ Ψ_inv : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inv (Set.Ioo (Φ_std a_κ) (Φ_std b_κ)) ∧
        (∀ s ∈ Set.Ioo a_κ b_κ, Ψ_inv (Φ_std s) = s) ∧
        (∀ y ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ),
          Ψ_inv y ∈ Set.Ioo a_κ b_κ ∧ Φ_std (Ψ_inv y) = y) := by
    intro κ hκ Φ_std a_κ b_κ
    have hκ_pos : 0 < κ := hκ.1
    let A_κ : ℝ := -1 - (7 / 4) * κ
    let B_κ : ℝ := 1 + (7 / 4) * κ
    have hAa : A_κ < a_κ := by dsimp [A_κ, a_κ]; linarith
    have hab : a_κ < b_κ := by dsimp [a_κ, b_κ]; linarith
    have hbB : b_κ < B_κ := by dsimp [b_κ, B_κ]; linarith
    have hDen_AB : ∀ s ∈ Set.Ioo A_κ B_κ, 0 < slide2UStd s + 1 + κ := by
      intro s hs
      by_cases hL : s ≤ -1 / 2
      · rw [hU_left s hL]
        dsimp [A_κ] at hs
        linarith [hs.1]
      · by_cases hR : 1 / 2 ≤ s
        · rw [hU_right s hR]
          dsimp [B_κ] at hs
          linarith [hs.2]
        · have hL_gt : -1 / 2 < s := not_le.mp hL
          have hR_lt : s < 1 / 2 := not_le.mp hR
          have hu := (hU_Ioo s ⟨by linarith, by linarith⟩).1
          linarith
    have hDen_Icc : ∀ s ∈ Set.Icc a_κ b_κ, 0 < slide2UStd s + 1 + κ := fun s hs =>
      hDen_AB s ⟨lt_of_lt_of_le hAa hs.1, lt_of_le_of_lt hs.2 hbB⟩
    have hRatio_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s => slide2VStd s / (slide2UStd s + 1 + κ)) (Set.Ioo A_κ B_κ) :=
      hV_sm.contDiffOn.div
        (((hU_sm.add contDiff_const).add contDiff_const).contDiffOn)
        (fun s hs => ne_of_gt (hDen_AB s hs))
    have hΦ_sm_AB : ContDiffOn ℝ (⊤ : ℕ∞) Φ_std (Set.Ioo A_κ B_κ) :=
      Real.contDiff_arctan.comp_contDiffOn hRatio_sm
    have hΦ_sm_ab : ContDiffOn ℝ (⊤ : ℕ∞) Φ_std (Set.Ioo a_κ b_κ) :=
      hΦ_sm_AB.mono (fun s hs => ⟨lt_trans hAa hs.1, lt_trans hs.2 hbB⟩)
    have hΦ_deriv_pos : ∀ s ∈ Set.Ioo A_κ B_κ, 0 < deriv Φ_std s := by
      intro s hs
      have hden_pos : 0 < slide2UStd s + 1 + κ := hDen_AB s hs
      have hdV : HasDerivAt slide2VStd (deriv slide2VStd s) s :=
        ((hV_sm.differentiable (by decide)).differentiableAt).hasDerivAt
      have hdDen : HasDerivAt (fun t => slide2UStd t + 1 + κ) (deriv slide2UStd s) s := by
        simpa using
          ((((hU_sm.differentiable (by decide)).differentiableAt).hasDerivAt).add_const 1).add_const κ
      have hdDiv : HasDerivAt (fun t => slide2VStd t / (slide2UStd t + 1 + κ))
          ((deriv slide2VStd s * (slide2UStd s + 1 + κ) -
            slide2VStd s * deriv slide2UStd s) / (slide2UStd s + 1 + κ) ^ 2) s :=
        hdV.div hdDen (ne_of_gt hden_pos)
      have hdArc : HasDerivAt Φ_std
          (1 / (1 + (slide2VStd s / (slide2UStd s + 1 + κ)) ^ 2) *
            ((deriv slide2VStd s * (slide2UStd s + 1 + κ) -
              slide2VStd s * deriv slide2UStd s) / (slide2UStd s + 1 + κ) ^ 2)) s :=
        hdDiv.arctan
      rw [hdArc.deriv]
      have hnum_pos :
          0 < deriv slide2VStd s * (slide2UStd s + 1 + κ) -
            slide2VStd s * deriv slide2UStd s := by
        have hst := hUV_star s κ (le_of_lt hκ_pos)
        linarith
      exact mul_pos (by positivity) (div_pos hnum_pos (sq_pos_of_pos hden_pos))
    obtain ⟨hΦ_mono, Ψ_inv, hΨ_sm, hΨ_left, hΨ_right⟩ :=
      hSmoothInvIoo Φ_std A_κ B_κ a_κ b_κ hAa hab hbB hΦ_sm_AB hΦ_deriv_pos
    exact ⟨hDen_Icc, hΦ_sm_ab, hΦ_mono, Ψ_inv, hΨ_sm, hΨ_left, hΨ_right⟩

  have hUV_inj : Set.InjOn (fun s => (slide2UStd s, slide2VStd s)) (Set.Icc (-1 : ℝ) 1) := by
    have hP := hPolar (1 / 8) ⟨by norm_num, le_rfl⟩
    dsimp only at hP
    rcases hP with ⟨_, _, hMono8, _⟩
    intro s₁ hs₁ s₂ hs₂ hEq
    have hu_eq : slide2UStd s₁ = slide2UStd s₂ := congrArg Prod.fst hEq
    have hv_eq : slide2VStd s₁ = slide2VStd s₂ := congrArg Prod.snd hEq
    have hΦ_eq :
        Real.arctan (slide2VStd s₁ / (slide2UStd s₁ + 1 + 1 / 8)) =
        Real.arctan (slide2VStd s₂ / (slide2UStd s₂ + 1 + 1 / 8)) := by
      rw [hu_eq, hv_eq]
    exact hMono8.injOn
      ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      hΦ_eq

  
  
  
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h3pi8_pos : (0 : ℝ) < 3 * Real.pi / 8 := by positivity
  have hBump_sm : ContDiff ℝ (⊤ : ℕ∞) slide2SigmaBump := by
    unfold slide2SigmaBump
    exact hPsi_sm.comp ((contDiff_id.sub contDiff_const).div_const (3 * Real.pi / 8))
  have hBump_nonneg : ∀ θ : ℝ, 0 ≤ slide2SigmaBump θ := fun θ => hPsi_nonneg _
  have hBump_left : ∀ θ : ℝ, θ ≤ Real.pi / 16 → slide2SigmaBump θ = 0 := by
    intro θ hθ
    unfold slide2SigmaBump
    exact hPsi_le0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h3pi8_pos))
  have hBump_right : ∀ θ : ℝ, 7 * Real.pi / 16 ≤ θ → slide2SigmaBump θ = 0 := by
    intro θ hθ
    unfold slide2SigmaBump
    exact hPsi_ge1 _ ((one_le_div h3pi8_pos).mpr (by linarith))
  have hBump_int_core :
      intervalIntegral slide2SigmaBump (Real.pi / 16) (7 * Real.pi / 16) MeasureTheory.volume =
        9 * Real.pi / 32 := by
    unfold slide2SigmaBump
    have hshift := intervalIntegral.integral_comp_sub_right
      (a := Real.pi / 16) (b := 7 * Real.pi / 16)
      (fun x => slide2Psi0 (x / (3 * Real.pi / 8))) (Real.pi / 16)
    have ha0 : Real.pi / 16 - Real.pi / 16 = 0 := sub_self _
    have hb0 : 7 * Real.pi / 16 - Real.pi / 16 = 3 * Real.pi / 8 := by ring
    rw [ha0, hb0] at hshift
    rw [hshift, intervalIntegral.integral_comp_div slide2Psi0 (ne_of_gt h3pi8_pos),
      zero_div, div_self (ne_of_gt h3pi8_pos), smul_eq_mul, hPsi_int01]
    ring

  have hSigPkg : ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux δ) ∧
      (∀ θ : ℝ, θ ≤ Real.pi / 16 → slide2SigmaAux δ θ = δ + (2 / Real.pi) * δ * θ) ∧
      (∀ θ : ℝ, 7 * Real.pi / 16 ≤ θ →
        slide2SigmaAux δ θ = 2 * Real.pi - δ + (2 / Real.pi) * δ * (θ - Real.pi / 2)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < deriv (slide2SigmaAux δ) θ) ∧
      (slide2SigmaAux δ) '' Set.Icc (0 : ℝ) (Real.pi / 2) = Set.Icc δ (2 * Real.pi - δ) := by
    intro δ hδ
    let C : ℝ := (2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)
    have h9pi32_pos : (0 : ℝ) < 9 * Real.pi / 32 := by positivity
    have hC_pos : 0 < C := div_pos (by linarith [hpi_pos, hδ.2]) h9pi32_pos
    have hSig_hd : ∀ θ : ℝ,
        HasDerivAt (slide2SigmaAux δ) ((2 / Real.pi) * δ + C * slide2SigmaBump θ) θ := by
      intro θ
      unfold slide2SigmaAux
      have h1 : HasDerivAt (fun t : ℝ => δ + (2 / Real.pi) * δ * t) ((2 / Real.pi) * δ) θ := by
        simpa using ((hasDerivAt_id θ).const_mul ((2 / Real.pi) * δ)).const_add δ
      have h2 : HasDerivAt
          (fun t : ℝ => C * intervalIntegral slide2SigmaBump 0 t MeasureTheory.volume)
          (C * slide2SigmaBump θ) θ :=
        ((hBump_sm.continuous.integral_hasStrictDerivAt 0 θ).hasDerivAt).const_mul C
      exact h1.add h2
    have hSig_sm : ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux δ) :=
      hContDiff_of_deriv (slide2SigmaAux δ)
        (fun θ => (2 / Real.pi) * δ + C * slide2SigmaBump θ)
        hSig_hd (contDiff_const.add (contDiff_const.mul hBump_sm))
    have hSig_deriv_pos_all : ∀ θ : ℝ, 0 < deriv (slide2SigmaAux δ) θ := by
      intro θ
      rw [(hSig_hd θ).deriv]
      have h1 : 0 < (2 / Real.pi) * δ := mul_pos (by positivity) hδ.1
      have h2 : 0 ≤ C * slide2SigmaBump θ := mul_nonneg (le_of_lt hC_pos) (hBump_nonneg θ)
      linarith
    have hBump_int_left : ∀ θ : ℝ, θ ≤ Real.pi / 16 →
        intervalIntegral slide2SigmaBump 0 θ MeasureTheory.volume = 0 := by
      intro θ hθ
      have hcongr : intervalIntegral slide2SigmaBump 0 θ MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) 0 θ MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hu_le : u ≤ Real.pi / 16 := by
          rcases Set.mem_uIcc.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hpi_pos]
        exact hBump_left u hu_le
      rw [hcongr, intervalIntegral.integral_zero]
    have hSig_left : ∀ θ : ℝ, θ ≤ Real.pi / 16 →
        slide2SigmaAux δ θ = δ + (2 / Real.pi) * δ * θ := by
      intro θ hθ
      unfold slide2SigmaAux
      dsimp only
      rw [hBump_int_left θ hθ, mul_zero, add_zero]
    have hSig_right : ∀ θ : ℝ, 7 * Real.pi / 16 ≤ θ →
        slide2SigmaAux δ θ = 2 * Real.pi - δ + (2 / Real.pi) * δ * (θ - Real.pi / 2) := by
      intro θ hθ
      unfold slide2SigmaAux
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (Real.pi / 16))
        (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 16) (7 * Real.pi / 16))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (7 * Real.pi / 16))
        (hBump_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (7 * Real.pi / 16) θ)
      have htail : intervalIntegral slide2SigmaBump (7 * Real.pi / 16) θ MeasureTheory.volume = 0 := by
        have hcongr :
            intervalIntegral slide2SigmaBump (7 * Real.pi / 16) θ MeasureTheory.volume =
            intervalIntegral (fun _ => (0 : ℝ)) (7 * Real.pi / 16) θ MeasureTheory.volume := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le hθ] at hu
          exact hBump_right u hu.1
        rw [hcongr, intervalIntegral.integral_zero]
      have hint_tot : intervalIntegral slide2SigmaBump 0 θ MeasureTheory.volume = 9 * Real.pi / 32 := by
        linarith [hadj1, hadj2, hBump_int_left (Real.pi / 16) le_rfl, hBump_int_core, htail]
      rw [hint_tot]
      have hC_mul : ((2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)) * (9 * Real.pi / 32) =
          2 * Real.pi - 3 * δ :=
        div_mul_cancel₀ _ (ne_of_gt h9pi32_pos)
      dsimp only
      rw [hC_mul]
      field_simp [ne_of_gt hpi_pos]
      ring
    have hSig_img :
        (slide2SigmaAux δ) '' Set.Icc (0 : ℝ) (Real.pi / 2) = Set.Icc δ (2 * Real.pi - δ) := by
      have h0 : slide2SigmaAux δ 0 = δ := by
        rw [hSig_left 0 (by positivity)]
        ring
      have hpi2 : slide2SigmaAux δ (Real.pi / 2) = 2 * Real.pi - δ := by
        rw [hSig_right (Real.pi / 2) (by linarith)]
        ring
      have hMono : StrictMono (slide2SigmaAux δ) :=
        strictMono_of_deriv_pos hSig_deriv_pos_all
      apply Set.Subset.antisymm
      · rintro y ⟨θ, hθ, rfl⟩
        exact ⟨by linarith [hMono.monotone hθ.1, h0], by linarith [hMono.monotone hθ.2, hpi2]⟩
      · have hiv := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
          hSig_sm.continuous.continuousOn
        rw [h0, hpi2] at hiv
        exact hiv
    exact ⟨hSig_sm, hSig_left, hSig_right, fun θ _ => hSig_deriv_pos_all θ, hSig_img⟩

  exact ⟨⟨hChi_sm, hChi_le0, hChi_ge1, hChi_Icc, hChi_sym, hChi_deriv_pos⟩,
    ⟨hU_sm, hV_sm, hUV_left, hUV_right, hUV_mid, hUV_inj, hUV_star, hPolar⟩,
    hSigPkg⟩


theorem slide2_std_curve_is_knot (hUStd : ContDiff ℝ (⊤ : ℕ∞) slide2UStd ∧
      ContDiff ℝ (⊤ : ℕ∞) slide2VStd ∧
      (∀ s : ℝ, s ≤ -1 / 2 → slide2UStd s = -1 / 2 + s / 2 ∧ slide2VStd s = -3 / 4) ∧
      (∀ s : ℝ, 1 / 2 ≤ s → slide2UStd s = -1 / 2 - s / 2 ∧ slide2VStd s = 3 / 4) ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        slide2UStd s ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        slide2VStd s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      Set.InjOn (fun s => (slide2UStd s, slide2VStd s)) (Set.Icc (-1 : ℝ) 1) ∧
      (∀ s : ℝ, 1 / 8 < (slide2UStd s + 1) * deriv slide2VStd s - slide2VStd s * deriv slide2UStd s))
    (hSig : ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux δ) ∧
      (∀ θ : ℝ, θ ≤ Real.pi / 16 → slide2SigmaAux δ θ = δ + (2 / Real.pi) * δ * θ) ∧
      (∀ θ : ℝ, 7 * Real.pi / 16 ≤ θ →
        slide2SigmaAux δ θ = 2 * Real.pi - δ + (2 / Real.pi) * δ * (θ - Real.pi / 2)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < deriv (slide2SigmaAux δ) θ) ∧
      (slide2SigmaAux δ) '' Set.Icc (0 : ℝ) (Real.pi / 2) = Set.Icc δ (2 * Real.pi - δ))
    (B_sub R_in K_sum : Knot) (avoid : Set R3) (r_tube : ℝ)
    (τ₁ τ_sum : ℝ × (ℝ × ℝ) → R3)
    (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
    (hB_sub : B_sub.curve = smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ))
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096)
    (hWit : IsRBGBandSumWitness B_sub (-2) R_in 0 K_sum 0 avoid
      τ₁ (slide2Tau2 r_tube) τ_sum 1 (slide2BetaBox r_tube)
      (slide2Delta1 r_tube) r_tube (Real.pi / 2) Real.pi (3 * Real.pi / 2)
      σ₁ σ₂ γ₁ γ₂) :
    ∃ K_std : Knot, K_std.curve = slide2StdCurve r_tube :=
by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases hUStd with ⟨hU_sm, hV_sm, hUV_left, hUV_right, hUV_mid, hUV_inj, hUV_star⟩
  rcases hWit with ⟨_hε, hβ_smooth, hβ_inj, hβ_det,
    hδ₁_pos, _hδ₁_lt, _hδ₂_pos, _hδ₂_lt,
    _hθb_pos, _hθbc, _hθcd, _hθd_lt,
    _hσ₁_smooth, _hσ₂_smooth, _hσ₁_deriv, _hσ₁_0, _hσ₁_b, _hσ₂_deriv, _hσ₂_c, _hσ₂_d,
    _hγ₁_smooth, _hγ₂_smooth, _hγ₁_inj, _hγ₂_inj,
    _hγ₁_b, _hγ₁_c, _hγ₂_d, _hγ₂_2pi,
    _hγ₁_box, _hγ₂_box, _hγ₁_star, _hγ₂_star,
    hT₁, hT₂, _hT_sum,
    hDisj₁₂, _hAv₁, _hAv₂, _hAvβ, _hDisjβ₂,
    hOv₁, hNonRe₁, hOv₂, hNonRe₂, _hBranches⟩
  have hw0 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    unfold openDisk2
    norm_num
  have hw_q : ((1 / 4 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    unfold openDisk2
    norm_num
  have hδ₁_lt_pi4 : slide2Delta1 r_tube < Real.pi / 4 := by
    unfold slide2Delta1 slide2SpdSub
    have h1 : (3 / 4 : ℝ) * r_tube / (31 / (128 * Real.pi)) =
        (96 / 31 : ℝ) * r_tube * Real.pi := by
      field_simp [ne_of_gt hpi_pos]
      ring
    rw [h1]
    nlinarith [hr_le, hpi_pos]
  have hr_lt_pi4 : r_tube < Real.pi / 4 := by linarith
  rcases hSig (slide2Delta1 r_tube) ⟨hδ₁_pos, hδ₁_lt_pi4⟩ with
    ⟨hSig₁_sm, hSig₁_left, hSig₁_right, hSig₁_deriv, hSig₁_img⟩
  rcases hSig r_tube ⟨hr_pos, hr_lt_pi4⟩ with
    ⟨hSig₂_sm, hSig₂_left, hSig₂_right, hSig₂_deriv, hSig₂_img⟩

  have hFloorEq : ∀ (θ : ℝ) (k : ℤ),
      0 ≤ θ - 2 * Real.pi * (k : ℝ) →
      θ - 2 * Real.pi * (k : ℝ) < 2 * Real.pi →
      Int.floor (θ / (2 * Real.pi)) = k := by
    intro θ k hlo hhi
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ h2pi_pos]
      linarith
    · rw [div_lt_iff₀ h2pi_pos]
      linarith
  have hModBounds : ∀ θ : ℝ,
      let u := θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)
      0 ≤ u ∧ u < 2 * Real.pi := by
    intro θ
    dsimp only
    have hlo : (Int.floor (θ / (2 * Real.pi)) : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hhi : θ / (2 * Real.pi) < (Int.floor (θ / (2 * Real.pi)) : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 := (le_div_iff₀ h2pi_pos).mp hlo
    have h2 := (div_lt_iff₀ h2pi_pos).mp hhi
    exact ⟨by linarith, by linarith⟩
  have hModPer : ∀ θ : ℝ,
      (θ + 2 * Real.pi) - 2 * Real.pi * (Int.floor ((θ + 2 * Real.pi) / (2 * Real.pi)) : ℝ) =
        θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) := by
    intro θ
    have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp [ne_of_gt h2pi_pos]
    rw [hdiv, Int.floor_add_one]
    push_cast
    ring
  have hStd_per : ∀ θ : ℝ,
      slide2StdCurve r_tube (θ + 2 * Real.pi) = slide2StdCurve r_tube θ := by
    intro θ
    dsimp only [slide2StdCurve]
    rw [hModPer θ]

  let s₂_fn : ℝ → ℝ := fun u => -1 + (4 / Real.pi) * (u - Real.pi / 2)
  let s₄_fn : ℝ → ℝ := fun w => -1 + (4 / Real.pi) * (w - 3 * Real.pi / 2)
  let F₂ : ℝ → R3 := fun u =>
    slide2BetaBox r_tube (slide2UStd (s₂_fn u), (slide2VStd (s₂_fn u), 0))
  let F₄ : ℝ → R3 := fun w =>
    slide2BetaBox r_tube (-slide2UStd (s₄_fn w), (-slide2VStd (s₄_fn w), 0))

  have hStrip2Eq : ∀ (k : ℤ) (θ : ℝ),
      θ - 2 * Real.pi * (k : ℝ) ∈ Set.Ioo (7 * Real.pi / 16) (17 * Real.pi / 16) →
      slide2StdCurve r_tube θ = F₂ (θ - 2 * Real.pi * (k : ℝ)) := by
    intro k θ hu
    set u := θ - 2 * Real.pi * (k : ℝ)
    have hk : Int.floor (θ / (2 * Real.pi)) = k :=
      hFloorEq θ k (by linarith [hu.1]) (by linarith [hu.2])
    dsimp only [slide2StdCurve, F₂, s₂_fn]
    rw [hk]
    change (if u ≤ Real.pi / 2 then
        smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ)
          (slide2SigmaAux (slide2Delta1 r_tube) u)
      else if u ≤ Real.pi then
        slide2BetaBox r_tube
          (slide2UStd (-1 + (4 / Real.pi) * (u - Real.pi / 2)),
           (slide2VStd (-1 + (4 / Real.pi) * (u - Real.pi / 2)), 0))
      else if u ≤ 3 * Real.pi / 2 then
        slide2Tau2 r_tube (slide2SigmaAux r_tube (u - Real.pi), (1 / 4, 0))
      else
        slide2BetaBox r_tube
          (-slide2UStd (-1 + (4 / Real.pi) * (u - 3 * Real.pi / 2)),
           (-slide2VStd (-1 + (4 / Real.pi) * (u - 3 * Real.pi / 2)), 0))) = _
    by_cases h1 : u ≤ Real.pi / 2
    · rw [if_pos h1, ← hB_sub, hSig₁_right u (by linarith [hu.1])]
      let φ₁ := -slide2Delta1 r_tube +
        (2 / Real.pi) * slide2Delta1 r_tube * (u - Real.pi / 2)
      have harg_eq : 2 * Real.pi - slide2Delta1 r_tube +
          (2 / Real.pi) * slide2Delta1 r_tube * (u - Real.pi / 2) =
          φ₁ + 2 * Real.pi := by dsimp [φ₁]; ring
      rw [harg_eq, B_sub.periodic φ₁, ← hT₁.2.2.1 φ₁]
      have hφ₁_lo : -(3 / 2 : ℝ) * slide2Delta1 r_tube ≤ φ₁ := by
        have hdiff : φ₁ - (-(9 / 8 : ℝ) * slide2Delta1 r_tube) =
            (2 / Real.pi) * slide2Delta1 r_tube * (u - 7 * Real.pi / 16) := by
          dsimp [φ₁]
          field_simp [ne_of_gt hpi_pos]
          ring
        have hpos : 0 < (2 / Real.pi) * slide2Delta1 r_tube * (u - 7 * Real.pi / 16) := by
          have : 0 < u - 7 * Real.pi / 16 := by linarith [hu.1]
          positivity
        linarith
      have hφ₁_hi : φ₁ ≤ (3 / 2 : ℝ) * slide2Delta1 r_tube := by
        have hnonpos : (2 / Real.pi) * slide2Delta1 r_tube * (u - Real.pi / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h1])
        dsimp [φ₁]
        linarith
      have hov := hOv₁ φ₁ ⟨hφ₁_lo, hφ₁_hi⟩ (0, 0) hw0
      simp only [mul_zero, add_zero] at hov
      rw [hov]
      have hs_le : -1 + (4 / Real.pi) * (u - Real.pi / 2) ≤ -1 / 2 := by
        have hnonpos : (4 / Real.pi) * (u - Real.pi / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h1])
        linarith
      rcases hUV_left (-1 + (4 / Real.pi) * (u - Real.pi / 2)) hs_le with ⟨hU_eq, hV_eq⟩
      rw [hU_eq, hV_eq]
      congr 1
      refine Prod.ext ?_ (Prod.ext (by norm_num) rfl)
      dsimp [φ₁]
      field_simp [ne_of_gt hpi_pos, ne_of_gt hδ₁_pos]
      ring
    · rw [if_neg h1]
      by_cases h2 : u ≤ Real.pi
      · rw [if_pos h2]
      · rw [if_neg h2]
        have h3 : u ≤ 3 * Real.pi / 2 := by linarith [hu.2]
        rw [if_pos h3, hSig₂_left (u - Real.pi) (by linarith [hu.2])]
        let φ₂ := r_tube + (2 / Real.pi) * r_tube * (u - Real.pi)
        change slide2Tau2 r_tube (φ₂, (1 / 4, 0)) = _
        have hφ₂_lo : -(3 / 2 : ℝ) * r_tube ≤ φ₂ := by
          have hpos : 0 < (2 / Real.pi) * r_tube * (u - Real.pi) := by
            have : 0 < u - Real.pi := by linarith [h2]
            positivity
          dsimp [φ₂]
          linarith
        have hφ₂_hi : φ₂ ≤ (3 / 2 : ℝ) * r_tube := by
          have hdiff : (9 / 8 : ℝ) * r_tube - φ₂ =
              (2 / Real.pi) * r_tube * (17 * Real.pi / 16 - u) := by
            dsimp [φ₂]
            field_simp [ne_of_gt hpi_pos]
            ring
          have hpos : 0 < (2 / Real.pi) * r_tube * (17 * Real.pi / 16 - u) := by
            have : 0 < 17 * Real.pi / 16 - u := by linarith [hu.2]
            positivity
          linarith
        have hov := hOv₂ φ₂ ⟨hφ₂_lo, hφ₂_hi⟩ (0, 0) hw0
        simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
        rw [hov]
        have hs_eq : -1 + (4 / Real.pi) * (u - Real.pi / 2) =
            1 + (4 / Real.pi) * (u - Real.pi) := by
          field_simp [ne_of_gt hpi_pos]
          ring
        have hs_ge : 1 / 2 ≤ -1 + (4 / Real.pi) * (u - Real.pi / 2) := by
          rw [hs_eq]
          have hpos : 0 < (4 / Real.pi) * (u - Real.pi) := by
            have : 0 < u - Real.pi := by linarith [h2]
            positivity
          linarith
        rcases hUV_right (-1 + (4 / Real.pi) * (u - Real.pi / 2)) hs_ge with ⟨hU_eq, hV_eq⟩
        rw [hU_eq, hV_eq]
        congr 1
        refine Prod.ext ?_ (Prod.ext (by norm_num) rfl)
        dsimp [φ₂]
        field_simp [ne_of_gt hpi_pos, ne_of_gt hr_pos]
        ring

  have hStrip4Eq : ∀ (m : ℤ) (θ : ℝ),
      θ - 2 * Real.pi * (m : ℝ) ∈ Set.Ioo (23 * Real.pi / 16) (33 * Real.pi / 16) →
      slide2StdCurve r_tube θ = F₄ (θ - 2 * Real.pi * (m : ℝ)) := by
    intro m θ hw
    set w := θ - 2 * Real.pi * (m : ℝ)
    by_cases hw2 : w < 2 * Real.pi
    · have hm : Int.floor (θ / (2 * Real.pi)) = m :=
        hFloorEq θ m (by linarith [hw.1]) hw2
      dsimp only [slide2StdCurve, F₄, s₄_fn]
      rw [hm]
      change (if w ≤ Real.pi / 2 then
          smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ)
            (slide2SigmaAux (slide2Delta1 r_tube) w)
        else if w ≤ Real.pi then
          slide2BetaBox r_tube
            (slide2UStd (-1 + (4 / Real.pi) * (w - Real.pi / 2)),
             (slide2VStd (-1 + (4 / Real.pi) * (w - Real.pi / 2)), 0))
        else if w ≤ 3 * Real.pi / 2 then
          slide2Tau2 r_tube (slide2SigmaAux r_tube (w - Real.pi), (1 / 4, 0))
        else
          slide2BetaBox r_tube
            (-slide2UStd (-1 + (4 / Real.pi) * (w - 3 * Real.pi / 2)),
             (-slide2VStd (-1 + (4 / Real.pi) * (w - 3 * Real.pi / 2)), 0))) = _
      rw [if_neg (by linarith [hw.1]), if_neg (by linarith [hw.1])]
      by_cases hw3 : w ≤ 3 * Real.pi / 2
      · rw [if_pos hw3, hSig₂_right (w - Real.pi) (by linarith [hw.1])]
        let φ₂ := -r_tube + (2 / Real.pi) * r_tube * (w - 3 * Real.pi / 2)
        have harg_eq : 2 * Real.pi - r_tube +
            (2 / Real.pi) * r_tube * ((w - Real.pi) - Real.pi / 2) =
            φ₂ + 2 * Real.pi := by dsimp [φ₂]; ring
        rw [harg_eq, hT₂.2.1 φ₂ (1 / 4, 0)]
        have hφ₂_lo : -(3 / 2 : ℝ) * r_tube ≤ φ₂ := by
          have hdiff : φ₂ - (-(9 / 8 : ℝ) * r_tube) =
              (2 / Real.pi) * r_tube * (w - 23 * Real.pi / 16) := by
            dsimp [φ₂]
            field_simp [ne_of_gt hpi_pos]
            ring
          have hpos : 0 < (2 / Real.pi) * r_tube * (w - 23 * Real.pi / 16) := by
            have : 0 < w - 23 * Real.pi / 16 := by linarith [hw.1]
            positivity
          linarith
        have hφ₂_hi : φ₂ ≤ (3 / 2 : ℝ) * r_tube := by
          have hnonpos : (2 / Real.pi) * r_tube * (w - 3 * Real.pi / 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hw3])
          dsimp [φ₂]
          linarith
        have hov := hOv₂ φ₂ ⟨hφ₂_lo, hφ₂_hi⟩ (0, 0) hw0
        simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
        rw [hov]
        have hs_le : -1 + (4 / Real.pi) * (w - 3 * Real.pi / 2) ≤ -1 / 2 := by
          have hnonpos : (4 / Real.pi) * (w - 3 * Real.pi / 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hw3])
          linarith
        rcases hUV_left (-1 + (4 / Real.pi) * (w - 3 * Real.pi / 2)) hs_le with ⟨hU_eq, hV_eq⟩
        rw [hU_eq, hV_eq]
        congr 1
        refine Prod.ext ?_ (Prod.ext (by norm_num) rfl)
        dsimp [φ₂]
        field_simp [ne_of_gt hpi_pos, ne_of_gt hr_pos]
        ring
      · rw [if_neg hw3]
    · push_neg at hw2
      have hu_shift : θ - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) = w - 2 * Real.pi := by
        dsimp [w]
        push_cast
        ring
      have hm1 : Int.floor (θ / (2 * Real.pi)) = m + 1 := by
        apply hFloorEq θ (m + 1)
        · rw [hu_shift]; linarith [hw2]
        · rw [hu_shift]; linarith [hw.2]
      dsimp only [slide2StdCurve, F₄, s₄_fn]
      rw [hm1, hu_shift]
      have hu_le : w - 2 * Real.pi ≤ Real.pi / 2 := by linarith [hw.2]
      rw [if_pos hu_le, ← hB_sub, hSig₁_left (w - 2 * Real.pi) (by linarith [hw.2])]
      let φ₁ := slide2Delta1 r_tube +
        (2 / Real.pi) * slide2Delta1 r_tube * (w - 2 * Real.pi)
      change B_sub.curve φ₁ = _
      rw [← hT₁.2.2.1 φ₁]
      have hφ₁_lo : -(3 / 2 : ℝ) * slide2Delta1 r_tube ≤ φ₁ := by
        have hnonneg : 0 ≤ (2 / Real.pi) * slide2Delta1 r_tube * (w - 2 * Real.pi) :=
          mul_nonneg (by positivity) (by linarith [hw2])
        dsimp [φ₁]
        linarith
      have hφ₁_hi : φ₁ ≤ (3 / 2 : ℝ) * slide2Delta1 r_tube := by
        have hdiff : (9 / 8 : ℝ) * slide2Delta1 r_tube - φ₁ =
            (2 / Real.pi) * slide2Delta1 r_tube * (33 * Real.pi / 16 - w) := by
          dsimp [φ₁]
          field_simp [ne_of_gt hpi_pos]
          ring
        have hpos : 0 < (2 / Real.pi) * slide2Delta1 r_tube * (33 * Real.pi / 16 - w) := by
          have : 0 < 33 * Real.pi / 16 - w := by linarith [hw.2]
          positivity
        linarith
      have hov := hOv₁ φ₁ ⟨hφ₁_lo, hφ₁_hi⟩ (0, 0) hw0
      simp only [mul_zero, add_zero] at hov
      rw [hov]
      have hs_eq : -1 + (4 / Real.pi) * (w - 3 * Real.pi / 2) =
          1 + (4 / Real.pi) * (w - 2 * Real.pi) := by
        field_simp [ne_of_gt hpi_pos]
        ring
      have hs_ge : 1 / 2 ≤ -1 + (4 / Real.pi) * (w - 3 * Real.pi / 2) := by
        rw [hs_eq]
        have hnonneg : 0 ≤ (4 / Real.pi) * (w - 2 * Real.pi) :=
          mul_nonneg (by positivity) (by linarith [hw2])
        linarith
      rcases hUV_right (-1 + (4 / Real.pi) * (w - 3 * Real.pi / 2)) hs_ge with ⟨hU_eq, hV_eq⟩
      rw [hU_eq, hV_eq]
      congr 1
      refine Prod.ext ?_ (Prod.ext (by norm_num) rfl)
      dsimp [φ₁]
      field_simp [ne_of_gt hpi_pos, ne_of_gt hδ₁_pos]
      ring

  have hUV_openBox : ∀ s ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4),
      (slide2UStd s, (slide2VStd s, (0 : ℝ))) ∈ openBandBox3 ∧
      (-slide2UStd s, (-slide2VStd s, (0 : ℝ))) ∈ openBandBox3 := by
    intro s hs
    have hbds : -2 < slide2UStd s ∧ slide2UStd s < 2 ∧
        -15 / 16 < slide2VStd s ∧ slide2VStd s < 15 / 16 := by
      by_cases hL : s ≤ -1
      · rcases hUV_left s (by linarith) with ⟨hu, hv⟩
        exact ⟨by linarith [hs.1], by linarith, by linarith, by linarith⟩
      · by_cases hR : 1 ≤ s
        · rcases hUV_right s (by linarith) with ⟨hu, hv⟩
          exact ⟨by linarith [hs.2], by linarith, by linarith, by linarith⟩
        · rcases hUV_mid s ⟨by linarith, by linarith⟩ with ⟨hu, hv⟩
          exact ⟨by linarith [hu.1], by linarith [hu.2],
            by linarith [hv.1], by linarith [hv.2]⟩
    unfold openBandBox3
    exact ⟨⟨⟨hbds.1, hbds.2.1⟩, ⟨hbds.2.2.1, hbds.2.2.2⟩, by norm_num⟩,
      ⟨⟨by linarith [hbds.2.1], by linarith [hbds.1]⟩,
       ⟨by linarith [hbds.2.2.2], by linarith [hbds.2.2.1]⟩, by norm_num⟩⟩

  have hs₂_in_box : ∀ u ∈ Set.Ioo (7 * Real.pi / 16) (17 * Real.pi / 16),
      s₂_fn u ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4) := by
    intro u hu
    have hlo_diff : s₂_fn u - (-5 / 4 : ℝ) = (4 / Real.pi) * (u - 7 * Real.pi / 16) := by
      dsimp [s₂_fn]; field_simp [ne_of_gt hpi_pos]; ring
    have hhi_diff : (5 / 4 : ℝ) - s₂_fn u = (4 / Real.pi) * (17 * Real.pi / 16 - u) := by
      dsimp [s₂_fn]; field_simp [ne_of_gt hpi_pos]; ring
    have h1 : 0 < (4 / Real.pi) * (u - 7 * Real.pi / 16) := by
      have : 0 < u - 7 * Real.pi / 16 := by linarith [hu.1]
      positivity
    have h2 : 0 < (4 / Real.pi) * (17 * Real.pi / 16 - u) := by
      have : 0 < 17 * Real.pi / 16 - u := by linarith [hu.2]
      positivity
    exact ⟨by linarith, by linarith⟩

  have hs₄_in_box : ∀ w ∈ Set.Ioo (23 * Real.pi / 16) (33 * Real.pi / 16),
      s₄_fn w ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4) := by
    intro w hw
    have hlo_diff : s₄_fn w - (-5 / 4 : ℝ) = (4 / Real.pi) * (w - 23 * Real.pi / 16) := by
      dsimp [s₄_fn]; field_simp [ne_of_gt hpi_pos]; ring
    have hhi_diff : (5 / 4 : ℝ) - s₄_fn w = (4 / Real.pi) * (33 * Real.pi / 16 - w) := by
      dsimp [s₄_fn]; field_simp [ne_of_gt hpi_pos]; ring
    have h1 : 0 < (4 / Real.pi) * (w - 23 * Real.pi / 16) := by
      have : 0 < w - 23 * Real.pi / 16 := by linarith [hw.1]
      positivity
    have h2 : 0 < (4 / Real.pi) * (33 * Real.pi / 16 - w) := by
      have : 0 < 33 * Real.pi / 16 - w := by linarith [hw.2]
      positivity
    exact ⟨by linarith, by linarith⟩

  have hF₂_shift_sm : ∀ c : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => F₂ (θ - c)) := by
    intro c
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => s₂_fn (θ - c)) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const))
    exact hβ_smooth.comp ((hU_sm.comp hs).prodMk ((hV_sm.comp hs).prodMk contDiff_const))

  have hF₄_shift_sm : ∀ c : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => F₄ (θ - c)) := by
    intro c
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => s₄_fn (θ - c)) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const))
    exact hβ_smooth.comp ((hU_sm.comp hs).neg.prodMk ((hV_sm.comp hs).neg.prodMk contDiff_const))

  have hStd_smooth : ContDiff ℝ (⊤ : ℕ∞) (slide2StdCurve r_tube) := by
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    let k : ℤ := Int.floor (θ₀ / (2 * Real.pi))
    let u₀ : ℝ := θ₀ - 2 * Real.pi * (k : ℝ)
    have hu₀_bds : 0 ≤ u₀ ∧ u₀ < 2 * Real.pi := hModBounds θ₀
    by_cases hc4a : u₀ < Real.pi / 32
    · let m : ℤ := k - 1
      have hw₀_eq : θ₀ - 2 * Real.pi * (m : ℝ) = u₀ + 2 * Real.pi := by
        dsimp [u₀, m]; push_cast; ring
      refine (hF₄_shift_sm (2 * Real.pi * (m : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - Real.pi / 32 < θ₀)
        (by linarith : θ₀ < θ₀ + Real.pi / 32)] with θ hθ_in
      have hdiff : (θ - 2 * Real.pi * (m : ℝ)) - (u₀ + 2 * Real.pi) = θ - θ₀ := by
        rw [← hw₀_eq]; ring
      exact hStrip4Eq m θ ⟨by linarith [hu₀_bds.1, hθ_in.1, hdiff],
        by linarith [hc4a, hθ_in.2, hdiff]⟩
    · push_neg at hc4a
      by_cases hc1 : u₀ < Real.pi / 2
      · let δ := min u₀ (Real.pi / 2 - u₀)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_le1 : δ ≤ u₀ := min_le_left _ _
        have hδ_le2 : δ ≤ Real.pi / 2 - u₀ := min_le_right _ _
        have hQ1_sm : ContDiff ℝ (⊤ : ℕ∞)
            (fun θ : ℝ => B_sub.curve
              (slide2SigmaAux (slide2Delta1 r_tube) (θ - 2 * Real.pi * (k : ℝ)))) :=
          B_sub.smooth.comp (hSig₁_sm.comp (contDiff_id.sub contDiff_const))
        refine hQ1_sm.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - δ < θ₀)
          (by linarith : θ₀ < θ₀ + δ)] with θ hθ_in
        have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
          dsimp [u₀]; ring
        have hu_lo : 0 ≤ θ - 2 * Real.pi * (k : ℝ) := by linarith [hθ_in.1, hδ_le1, hdiff]
        have hu_hi : θ - 2 * Real.pi * (k : ℝ) ≤ Real.pi / 2 := by
          linarith [hθ_in.2, hδ_le2, hdiff]
        have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
          hFloorEq θ k hu_lo (by linarith [hu_hi])
        dsimp only [slide2StdCurve]
        rw [hk_eq, if_pos hu_hi, ← hB_sub]
      · push_neg at hc1
        by_cases hc2 : u₀ ≤ Real.pi
        · refine (hF₂_shift_sm (2 * Real.pi * (k : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - Real.pi / 32 < θ₀)
            (by linarith : θ₀ < θ₀ + Real.pi / 32)] with θ hθ_in
          have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
            dsimp [u₀]; ring
          exact hStrip2Eq k θ ⟨by linarith [hc1, hθ_in.1, hdiff],
            by linarith [hc2, hθ_in.2, hdiff]⟩
        · push_neg at hc2
          by_cases hc3 : u₀ < 3 * Real.pi / 2
          · let δ := min (u₀ - Real.pi) (3 * Real.pi / 2 - u₀)
            have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
            have hδ_le1 : δ ≤ u₀ - Real.pi := min_le_left _ _
            have hδ_le2 : δ ≤ 3 * Real.pi / 2 - u₀ := min_le_right _ _
            have hQ3_sm : ContDiff ℝ (⊤ : ℕ∞)
                (fun θ : ℝ => slide2Tau2 r_tube
                  (slide2SigmaAux r_tube (θ - 2 * Real.pi * (k : ℝ) - Real.pi), (1 / 4, 0))) :=
              hT₂.1.comp ((hSig₂_sm.comp
                ((contDiff_id.sub contDiff_const).sub contDiff_const)).prodMk contDiff_const)
            refine hQ3_sm.contDiffAt.congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - δ < θ₀)
              (by linarith : θ₀ < θ₀ + δ)] with θ hθ_in
            have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
              dsimp [u₀]; ring
            have hu_gt_pi : Real.pi < θ - 2 * Real.pi * (k : ℝ) := by
              linarith [hθ_in.1, hδ_le1, hdiff]
            have hu_le_3pi2 : θ - 2 * Real.pi * (k : ℝ) ≤ 3 * Real.pi / 2 := by
              linarith [hθ_in.2, hδ_le2, hdiff]
            have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
              hFloorEq θ k (by linarith [hu_gt_pi]) (by linarith [hu_le_3pi2])
            dsimp only [slide2StdCurve]
            rw [hk_eq, if_neg (by linarith [hu_gt_pi]), if_neg (by linarith [hu_gt_pi]),
              if_pos hu_le_3pi2]
          · push_neg at hc3
            refine (hF₄_shift_sm (2 * Real.pi * (k : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - Real.pi / 32 < θ₀)
              (by linarith : θ₀ < θ₀ + Real.pi / 32)] with θ hθ_in
            have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
              dsimp [u₀]; ring
            exact hStrip4Eq k θ ⟨by linarith [hc3, hθ_in.1, hdiff],
              by linarith [hu₀_bds.2, hθ_in.2, hdiff]⟩

  have hβ_imm : ∀ (u_fn v_fn : ℝ → ℝ) (u' v' θ₀ : ℝ),
      HasDerivAt u_fn u' θ₀ →
      HasDerivAt v_fn v' θ₀ →
      ¬ (u' = 0 ∧ v' = 0) →
      (u_fn θ₀, (v_fn θ₀, (0 : ℝ))) ∈ openBandBox3 →
      deriv (fun θ => slide2BetaBox r_tube (u_fn θ, (v_fn θ, 0))) θ₀ ≠ 0 := by
    intro u_fn v_fn u' v' θ₀ hu hv huv_nz hp
    let p : ℝ × (ℝ × ℝ) := (u_fn θ₀, (v_fn θ₀, 0))
    let L := fderiv ℝ (slide2BetaBox r_tube) p
    have hdet := hβ_det p hp
    have hβ_diff : DifferentiableAt ℝ (slide2BetaBox r_tube) p :=
      (hβ_smooth.differentiable (by decide)).differentiableAt
    have hEmb : HasDerivAt (fun θ => (u_fn θ, (v_fn θ, (0 : ℝ))))
        (u', (v', 0)) θ₀ :=
      hu.prodMk (hv.prodMk (hasDerivAt_const θ₀ 0))
    have hComp : HasDerivAt ((slide2BetaBox r_tube) ∘ fun θ => (u_fn θ, (v_fn θ, (0 : ℝ))))
        (L (u', (v', 0))) θ₀ :=
      HasFDerivAt.comp_hasDerivAt θ₀ hβ_diff.hasFDerivAt hEmb
    intro hZero
    have hL0 : L (u', (v', 0)) = 0 := by
      rw [← hComp.deriv]
      exact hZero
    have hVecEq : (u', (v', (0 : ℝ))) =
        u' • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
        v' • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
      ext <;> simp
    rw [hVecEq, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul] at hL0
    change 0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) at hdet
    by_cases hu0 : u' = 0
    · have hv0 : v' ≠ 0 := fun hv0 => huv_nz ⟨hu0, hv0⟩
      rw [hu0, zero_smul, zero_add] at hL0
      have hv2 : L (0, (1, 0)) = 0 := (smul_eq_zero.mp hL0).resolve_left hv0
      rw [hv2] at hdet
      unfold det3Vec at hdet
      simp at hdet
    · have hv1 : L (1, (0, 0)) = (-(v' / u')) • L (0, (1, 0)) := by
        have h1 : u' • L (1, (0, 0)) = -(v' • L (0, (1, 0))) :=
          eq_neg_of_add_eq_zero_left hL0
        have h2 := congrArg (u'⁻¹ • ·) h1
        simp only [inv_smul_smul₀ hu0, smul_neg, smul_smul] at h2
        rw [h2, ← neg_smul]
        congr 1
        ring
      rw [hv1] at hdet
      unfold det3Vec at hdet
      simp only [PiLp.smul_apply, smul_eq_mul] at hdet
      linarith [show (-(v' / u') * L (0, (1, 0)) 0) *
          (L (0, (1, 0)) 1 * L (0, (0, 1)) 2 - L (0, (1, 0)) 2 * L (0, (0, 1)) 1) -
        (-(v' / u') * L (0, (1, 0)) 1) *
          (L (0, (1, 0)) 0 * L (0, (0, 1)) 2 - L (0, (1, 0)) 2 * L (0, (0, 1)) 0) +
        (-(v' / u') * L (0, (1, 0)) 2) *
          (L (0, (1, 0)) 0 * L (0, (0, 1)) 1 - L (0, (1, 0)) 1 * L (0, (0, 1)) 0) = 0 by ring]

  have hF₂_imm : ∀ (c θ₀ : ℝ),
      θ₀ - c ∈ Set.Ioo (7 * Real.pi / 16) (17 * Real.pi / 16) →
      deriv (fun θ => F₂ (θ - c)) θ₀ ≠ 0 := by
    intro c θ₀ hu₀
    let α : ℝ → ℝ := fun θ => s₂_fn (θ - c)
    let s₀ : ℝ := α θ₀
    have hα_hd : HasDerivAt α (4 / Real.pi) θ₀ := by
      dsimp [α, s₂_fn]
      simpa using ((((hasDerivAt_id θ₀).sub_const c).sub_const (Real.pi / 2)).const_mul
        (4 / Real.pi)).const_add (-1)
    have hU_hd : HasDerivAt slide2UStd (deriv slide2UStd s₀) s₀ :=
      ((hU_sm.differentiable (by decide)).differentiableAt).hasDerivAt
    have hV_hd : HasDerivAt slide2VStd (deriv slide2VStd s₀) s₀ :=
      ((hV_sm.differentiable (by decide)).differentiableAt).hasDerivAt
    have hu_hd : HasDerivAt (fun θ => slide2UStd (α θ))
        (deriv slide2UStd s₀ * (4 / Real.pi)) θ₀ :=
      HasDerivAt.comp (h := α) (h₂ := slide2UStd) θ₀ hU_hd hα_hd
    have hv_hd : HasDerivAt (fun θ => slide2VStd (α θ))
        (deriv slide2VStd s₀ * (4 / Real.pi)) θ₀ :=
      HasDerivAt.comp (h := α) (h₂ := slide2VStd) θ₀ hV_hd hα_hd
    have h_nz : ¬ (deriv slide2UStd s₀ * (4 / Real.pi) = 0 ∧
        deriv slide2VStd s₀ * (4 / Real.pi) = 0) := by
      rintro ⟨hdu, hdv⟩
      have h4pi : (4 / Real.pi) ≠ 0 := by positivity
      have hu0 : deriv slide2UStd s₀ = 0 := (mul_eq_zero.mp hdu).resolve_right h4pi
      have hv0 : deriv slide2VStd s₀ = 0 := (mul_eq_zero.mp hdv).resolve_right h4pi
      have hst := hUV_star s₀
      rw [hu0, hv0] at hst
      linarith
    exact hβ_imm (fun θ => slide2UStd (α θ)) (fun θ => slide2VStd (α θ))
      (deriv slide2UStd s₀ * (4 / Real.pi)) (deriv slide2VStd s₀ * (4 / Real.pi)) θ₀
      hu_hd hv_hd h_nz (hUV_openBox s₀ (hs₂_in_box (θ₀ - c) hu₀)).1

  have hF₄_imm : ∀ (c θ₀ : ℝ),
      θ₀ - c ∈ Set.Ioo (23 * Real.pi / 16) (33 * Real.pi / 16) →
      deriv (fun θ => F₄ (θ - c)) θ₀ ≠ 0 := by
    intro c θ₀ hw₀
    let α : ℝ → ℝ := fun θ => s₄_fn (θ - c)
    let s₀ : ℝ := α θ₀
    have hα_hd : HasDerivAt α (4 / Real.pi) θ₀ := by
      dsimp [α, s₄_fn]
      simpa using ((((hasDerivAt_id θ₀).sub_const c).sub_const (3 * Real.pi / 2)).const_mul
        (4 / Real.pi)).const_add (-1)
    have hU_hd : HasDerivAt slide2UStd (deriv slide2UStd s₀) s₀ :=
      ((hU_sm.differentiable (by decide)).differentiableAt).hasDerivAt
    have hV_hd : HasDerivAt slide2VStd (deriv slide2VStd s₀) s₀ :=
      ((hV_sm.differentiable (by decide)).differentiableAt).hasDerivAt
    have hu_c : HasDerivAt (fun θ => slide2UStd (α θ))
        (deriv slide2UStd s₀ * (4 / Real.pi)) θ₀ :=
      HasDerivAt.comp (h := α) (h₂ := slide2UStd) θ₀ hU_hd hα_hd
    have hv_c : HasDerivAt (fun θ => slide2VStd (α θ))
        (deriv slide2VStd s₀ * (4 / Real.pi)) θ₀ :=
      HasDerivAt.comp (h := α) (h₂ := slide2VStd) θ₀ hV_hd hα_hd
    have hu_hd : HasDerivAt (fun θ => -slide2UStd (α θ))
        (-(deriv slide2UStd s₀ * (4 / Real.pi))) θ₀ := hu_c.neg
    have hv_hd : HasDerivAt (fun θ => -slide2VStd (α θ))
        (-(deriv slide2VStd s₀ * (4 / Real.pi))) θ₀ := hv_c.neg
    have h_nz : ¬ (-(deriv slide2UStd s₀ * (4 / Real.pi)) = 0 ∧
        -(deriv slide2VStd s₀ * (4 / Real.pi)) = 0) := by
      rintro ⟨hdu, hdv⟩
      have h4pi : (4 / Real.pi) ≠ 0 := by positivity
      have hu0 : deriv slide2UStd s₀ = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp hdu)).resolve_right h4pi
      have hv0 : deriv slide2VStd s₀ = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp hdv)).resolve_right h4pi
      have hst := hUV_star s₀
      rw [hu0, hv0] at hst
      linarith
    exact hβ_imm (fun θ => -slide2UStd (α θ)) (fun θ => -slide2VStd (α θ))
      (-(deriv slide2UStd s₀ * (4 / Real.pi))) (-(deriv slide2VStd s₀ * (4 / Real.pi))) θ₀
      hu_hd hv_hd h_nz (hUV_openBox s₀ (hs₄_in_box (θ₀ - c) hw₀)).2

  have hStd_imm : ∀ θ₀ : ℝ, deriv (slide2StdCurve r_tube) θ₀ ≠ 0 := by
    intro θ₀
    let k : ℤ := Int.floor (θ₀ / (2 * Real.pi))
    let u₀ : ℝ := θ₀ - 2 * Real.pi * (k : ℝ)
    have hu₀_bds : 0 ≤ u₀ ∧ u₀ < 2 * Real.pi := hModBounds θ₀
    by_cases hc4a : u₀ < Real.pi / 32
    · let m : ℤ := k - 1
      have hw₀_eq : θ₀ - 2 * Real.pi * (m : ℝ) = u₀ + 2 * Real.pi := by
        dsimp [u₀, m]; push_cast; ring
      have hEv : slide2StdCurve r_tube =ᶠ[nhds θ₀]
          fun θ => F₄ (θ - 2 * Real.pi * (m : ℝ)) := by
        filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - Real.pi / 32 < θ₀)
          (by linarith : θ₀ < θ₀ + Real.pi / 32)] with θ hθ_in
        have hdiff : (θ - 2 * Real.pi * (m : ℝ)) - (u₀ + 2 * Real.pi) = θ - θ₀ := by
          rw [← hw₀_eq]; ring
        exact hStrip4Eq m θ ⟨by linarith [hu₀_bds.1, hθ_in.1, hdiff],
          by linarith [hc4a, hθ_in.2, hdiff]⟩
      rw [hEv.deriv_eq]
      exact hF₄_imm (2 * Real.pi * (m : ℝ)) θ₀
        ⟨by linarith [hu₀_bds.1, hw₀_eq], by linarith [hc4a, hw₀_eq]⟩
    · push_neg at hc4a
      by_cases hc1 : u₀ < Real.pi / 2
      · let δ := min u₀ (Real.pi / 2 - u₀)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_le1 : δ ≤ u₀ := min_le_left _ _
        have hδ_le2 : δ ≤ Real.pi / 2 - u₀ := min_le_right _ _
        let g₁ : ℝ → ℝ := fun θ =>
          slide2SigmaAux (slide2Delta1 r_tube) (θ - 2 * Real.pi * (k : ℝ))
        have hEv : slide2StdCurve r_tube =ᶠ[nhds θ₀] fun θ => B_sub.curve (g₁ θ) := by
          filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - δ < θ₀)
            (by linarith : θ₀ < θ₀ + δ)] with θ hθ_in
          have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
            dsimp [u₀]; ring
          have hu_lo : 0 ≤ θ - 2 * Real.pi * (k : ℝ) := by linarith [hθ_in.1, hδ_le1, hdiff]
          have hu_hi : θ - 2 * Real.pi * (k : ℝ) ≤ Real.pi / 2 := by
            linarith [hθ_in.2, hδ_le2, hdiff]
          have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
            hFloorEq θ k hu_lo (by linarith [hu_hi])
          dsimp only [slide2StdCurve, g₁]
          rw [hk_eq, if_pos hu_hi, ← hB_sub]
        rw [hEv.deriv_eq]
        have hShift : HasDerivAt (fun θ : ℝ => θ - 2 * Real.pi * (k : ℝ)) 1 θ₀ := by
          simpa using (hasDerivAt_id θ₀).sub_const (2 * Real.pi * (k : ℝ))
        have hSig_hd : HasDerivAt (slide2SigmaAux (slide2Delta1 r_tube))
            (deriv (slide2SigmaAux (slide2Delta1 r_tube)) u₀) u₀ :=
          ((hSig₁_sm.differentiable (by decide)).differentiableAt).hasDerivAt
        have hg₁_hd : HasDerivAt g₁
            (deriv (slide2SigmaAux (slide2Delta1 r_tube)) u₀) θ₀ := by
          have h0 := HasDerivAt.comp θ₀ hSig_hd hShift
          rw [mul_one] at h0
          exact h0
        have hB_hd : HasDerivAt B_sub.curve (deriv B_sub.curve (g₁ θ₀)) (g₁ θ₀) :=
          ((B_sub.smooth.differentiable (by decide)).differentiableAt).hasDerivAt
        have hComp : HasDerivAt (B_sub.curve ∘ g₁)
            (deriv (slide2SigmaAux (slide2Delta1 r_tube)) u₀ •
              deriv B_sub.curve (g₁ θ₀)) θ₀ :=
          HasDerivAt.scomp θ₀ hB_hd hg₁_hd
        change deriv (B_sub.curve ∘ g₁) θ₀ ≠ 0
        rw [hComp.deriv]
        exact smul_ne_zero
          (ne_of_gt (hSig₁_deriv u₀ ⟨hu₀_bds.1, le_of_lt hc1⟩))
          (B_sub.immersion (g₁ θ₀))
      · push_neg at hc1
        by_cases hc2 : u₀ ≤ Real.pi
        · have hEv : slide2StdCurve r_tube =ᶠ[nhds θ₀]
              fun θ => F₂ (θ - 2 * Real.pi * (k : ℝ)) := by
            filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - Real.pi / 32 < θ₀)
              (by linarith : θ₀ < θ₀ + Real.pi / 32)] with θ hθ_in
            have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
              dsimp [u₀]; ring
            exact hStrip2Eq k θ ⟨by linarith [hc1, hθ_in.1, hdiff],
              by linarith [hc2, hθ_in.2, hdiff]⟩
          rw [hEv.deriv_eq]
          exact hF₂_imm (2 * Real.pi * (k : ℝ)) θ₀ ⟨by linarith [hc1], by linarith [hc2]⟩
        · push_neg at hc2
          by_cases hc3 : u₀ < 3 * Real.pi / 2
          · let δ := min (u₀ - Real.pi) (3 * Real.pi / 2 - u₀)
            have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
            have hδ_le1 : δ ≤ u₀ - Real.pi := min_le_left _ _
            have hδ_le2 : δ ≤ 3 * Real.pi / 2 - u₀ := min_le_right _ _
            let v₀ : ℝ := u₀ - Real.pi
            let g₂ : ℝ → ℝ := fun θ =>
              slide2SigmaAux r_tube ((θ - 2 * Real.pi * (k : ℝ)) - Real.pi)
            have hEv : slide2StdCurve r_tube =ᶠ[nhds θ₀]
                fun θ => slide2Tau2 r_tube (g₂ θ, (1 / 4, 0)) := by
              filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - δ < θ₀)
                (by linarith : θ₀ < θ₀ + δ)] with θ hθ_in
              have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
                dsimp [u₀]; ring
              have hu_gt_pi : Real.pi < θ - 2 * Real.pi * (k : ℝ) := by
                linarith [hθ_in.1, hδ_le1, hdiff]
              have hu_le_3pi2 : θ - 2 * Real.pi * (k : ℝ) ≤ 3 * Real.pi / 2 := by
                linarith [hθ_in.2, hδ_le2, hdiff]
              have hk_eq : Int.floor (θ / (2 * Real.pi)) = k :=
                hFloorEq θ k (by linarith [hu_gt_pi]) (by linarith [hu_le_3pi2])
              dsimp only [slide2StdCurve, g₂]
              rw [hk_eq, if_neg (by linarith [hu_gt_pi]), if_neg (by linarith [hu_gt_pi]),
                if_pos hu_le_3pi2]
            rw [hEv.deriv_eq]
            have hShift : HasDerivAt
                (fun θ : ℝ => (θ - 2 * Real.pi * (k : ℝ)) - Real.pi) 1 θ₀ := by
              simpa using ((hasDerivAt_id θ₀).sub_const (2 * Real.pi * (k : ℝ))).sub_const Real.pi
            have hSig_hd : HasDerivAt (slide2SigmaAux r_tube)
                (deriv (slide2SigmaAux r_tube) v₀) v₀ :=
              ((hSig₂_sm.differentiable (by decide)).differentiableAt).hasDerivAt
            have hg₂_hd : HasDerivAt g₂ (deriv (slide2SigmaAux r_tube) v₀) θ₀ := by
              have h0 := HasDerivAt.comp θ₀ hSig_hd hShift
              rw [mul_one] at h0
              exact h0
            have hEmb : HasDerivAt (fun θ => (g₂ θ, ((1 / 4 : ℝ), (0 : ℝ))))
                (deriv (slide2SigmaAux r_tube) v₀, (0, 0)) θ₀ :=
              hg₂_hd.prodMk (hasDerivAt_const θ₀ ((1 / 4 : ℝ), (0 : ℝ)))
            let L₂ := fderiv ℝ (slide2Tau2 r_tube) (g₂ θ₀, (1 / 4, 0))
            have hT2_diff : DifferentiableAt ℝ (slide2Tau2 r_tube) (g₂ θ₀, (1 / 4, 0)) :=
              (hT₂.1.differentiable (by decide)).differentiableAt
            have hComp : HasDerivAt
                ((slide2Tau2 r_tube) ∘ fun θ => (g₂ θ, ((1 / 4 : ℝ), (0 : ℝ))))
                (L₂ (deriv (slide2SigmaAux r_tube) v₀, (0, 0))) θ₀ :=
              HasFDerivAt.comp_hasDerivAt θ₀ hT2_diff.hasFDerivAt hEmb
            change deriv ((slide2Tau2 r_tube) ∘ fun θ => (g₂ θ, ((1 / 4 : ℝ), (0 : ℝ)))) θ₀ ≠ 0
            rw [hComp.deriv]
            have hVecEq : (deriv (slide2SigmaAux r_tube) v₀, ((0 : ℝ), (0 : ℝ))) =
                deriv (slide2SigmaAux r_tube) v₀ • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by
              ext <;> simp
            rw [hVecEq, ContinuousLinearMap.map_smul]
            have hg'_pos : 0 < deriv (slide2SigmaAux r_tube) v₀ :=
              hSig₂_deriv v₀ ⟨by dsimp [v₀]; linarith [hc2], by dsimp [v₀]; linarith [hc3]⟩
            apply smul_ne_zero (ne_of_gt hg'_pos)
            intro hL0
            have hdet := hT₂.2.2.2.2.1 (g₂ θ₀) (1 / 4, 0) hw_q
            change 0 < det3Vec (L₂ (1, (0, 0))) (L₂ (0, (1, 0))) (L₂ (0, (0, 1))) at hdet
            rw [hL0] at hdet
            unfold det3Vec at hdet
            simp at hdet
          · push_neg at hc3
            have hEv : slide2StdCurve r_tube =ᶠ[nhds θ₀]
                fun θ => F₄ (θ - 2 * Real.pi * (k : ℝ)) := by
              filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - Real.pi / 32 < θ₀)
                (by linarith : θ₀ < θ₀ + Real.pi / 32)] with θ hθ_in
              have hdiff : (θ - 2 * Real.pi * (k : ℝ)) - u₀ = θ - θ₀ := by
                dsimp [u₀]; ring
              exact hStrip4Eq k θ ⟨by linarith [hc3, hθ_in.1, hdiff],
                by linarith [hu₀_bds.2, hθ_in.2, hdiff]⟩
            rw [hEv.deriv_eq]
            exact hF₄_imm (2 * Real.pi * (k : ℝ)) θ₀
              ⟨by linarith [hc3], by linarith [hu₀_bds.2]⟩

  have hSig₁_inj : Set.InjOn (slide2SigmaAux (slide2Delta1 r_tube))
      (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      hSig₁_sm.continuous.continuousOn
      (fun x hx => hSig₁_deriv x (interior_subset hx))).injOn
  have hSig₂_inj : Set.InjOn (slide2SigmaAux r_tube)
      (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      hSig₂_sm.continuous.continuousOn
      (fun x hx => hSig₂_deriv x (interior_subset hx))).injOn
  have hSig₁_mem : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      slide2SigmaAux (slide2Delta1 r_tube) θ ∈
        Set.Icc (slide2Delta1 r_tube) (2 * Real.pi - slide2Delta1 r_tube) := by
    intro θ hθ
    rw [← hSig₁_img]
    exact ⟨θ, hθ, rfl⟩
  have hSig₂_mem : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      slide2SigmaAux r_tube θ ∈ Set.Icc r_tube (2 * Real.pi - r_tube) := by
    intro θ hθ
    rw [← hSig₂_img]
    exact ⟨θ, hθ, rfl⟩

  have hQ1_eval : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      slide2StdCurve r_tube θ =
        B_sub.curve (slide2SigmaAux (slide2Delta1 r_tube) θ) := by
    intro θ hθ
    have hk0 := hFloorEq θ 0 (by simpa using hθ.1) (by simp; linarith [hθ.2])
    dsimp only [slide2StdCurve]
    rw [hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero, if_pos hθ.2, ← hB_sub]
  have hQ2_eval : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      slide2StdCurve r_tube θ = F₂ θ := by
    intro θ hθ
    have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
    dsimp only [slide2StdCurve, F₂, s₂_fn]
    rw [hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [if_neg (by linarith [hθ.1]), if_pos (le_of_lt hθ.2)]
  have hQ3_eval : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
      slide2StdCurve r_tube θ =
        slide2Tau2 r_tube (slide2SigmaAux r_tube (θ - Real.pi), (1 / 4, 0)) := by
    intro θ hθ
    have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
    dsimp only [slide2StdCurve]
    rw [hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [if_neg (by linarith [hθ.1])]
    by_cases hpi : θ ≤ Real.pi
    · have hθ_eq : θ = Real.pi := le_antisymm hpi hθ.1
      rw [if_pos hpi, hθ_eq]
      have hs_eq : -1 + (4 / Real.pi) * (Real.pi - Real.pi / 2) = (1 : ℝ) := by
        field_simp [ne_of_gt hpi_pos]; ring
      rw [hs_eq]
      rcases hUV_right 1 (by norm_num) with ⟨hu, hv⟩
      have hu1 : slide2UStd 1 = -1 := by linarith
      rw [hu1, hv]
      have hsig0 : slide2SigmaAux r_tube (Real.pi - Real.pi) = r_tube := by
        rw [sub_self, hSig₂_left 0 (by positivity)]
        ring
      rw [hsig0]
      have hov := hOv₂ r_tube ⟨by linarith, by linarith⟩ (0, 0) hw0
      simp only [one_mul, mul_zero, add_zero, sub_zero, neg_div,
        div_self (ne_of_gt hr_pos)] at hov
      exact hov.symm
    · rw [if_neg hpi, if_pos hθ.2]
  have hQ4_eval : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      slide2StdCurve r_tube θ = F₄ θ := by
    intro θ hθ
    have hk0 := hFloorEq θ 0 (by simp; linarith [hθ.1]) (by simp; linarith [hθ.2])
    dsimp only [slide2StdCurve, F₄, s₄_fn]
    rw [hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [if_neg (by linarith [hθ.1]), if_neg (by linarith [hθ.1]), if_neg (by linarith [hθ.1])]

  have hNoCross_Q13_Box : ∀ (θ_a : ℝ) (u_b v_b : ℝ),
      (θ_a ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∨ θ_a ∈ Set.Icc Real.pi (3 * Real.pi / 2)) →
      -1 < u_b → u_b < 1 → -3 / 4 ≤ v_b → v_b ≤ 3 / 4 →
      slide2StdCurve r_tube θ_a ≠ slide2BetaBox r_tube (u_b, (v_b, 0)) := by
    intro θ_a u_b v_b hθ_a hub_lo hub_hi hvb_lo hvb_hi hEq
    have hp_open : (u_b, (v_b, (0 : ℝ))) ∈ openBandBox3 := by
      unfold openBandBox3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
    have hp_closed : slide2BetaBox r_tube (u_b, (v_b, 0)) ∈
        (slide2BetaBox r_tube) '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
      refine ⟨(u_b, (v_b, 0)), ?_, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
    rcases hθ_a with hQ1 | hQ3
    · rw [hQ1_eval θ_a hQ1] at hEq
      let s₁ := slide2SigmaAux (slide2Delta1 r_tube) θ_a
      change B_sub.curve s₁ = _ at hEq
      rw [← hT₁.2.2.1 s₁] at hEq
      have hs₁_mem : s₁ ∈ Set.Icc (slide2Delta1 r_tube)
          (2 * Real.pi - slide2Delta1 r_tube) := hSig₁_mem θ_a hQ1
      by_cases hs_mid : (3 / 2) * slide2Delta1 r_tube ≤ s₁ ∧
          s₁ ≤ 2 * Real.pi - (3 / 2) * slide2Delta1 r_tube
      · have hNot := hNonRe₁ s₁ hs_mid (0, 0) hw0
        simp only [mul_zero] at hNot
        exact hNot (hEq ▸ hp_closed)
      · by_cases hs_lo : s₁ < (3 / 2) * slide2Delta1 r_tube
        · have hov := hOv₁ s₁ ⟨by linarith [hs₁_mem.1], le_of_lt hs_lo⟩ (0, 0) hw0
          simp only [mul_zero, add_zero] at hov
          rw [hov] at hEq
          have hq1 : 1 ≤ s₁ / slide2Delta1 r_tube := (one_le_div hδ₁_pos).mpr hs₁_mem.1
          have hq2 : s₁ / slide2Delta1 r_tube < 3 / 2 :=
            (div_lt_iff₀ hδ₁_pos).mpr (by linarith)
          have hq_open : (s₁ / slide2Delta1 r_tube, (-3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : s₁ / slide2Delta1 r_tube = u_b := congrArg Prod.fst hinj
          linarith
        · have hs_hi : 2 * Real.pi - (3 / 2) * slide2Delta1 r_tube < s₁ := by
            by_contra hle
            exact hs_mid ⟨not_lt.mp hs_lo, not_lt.mp hle⟩
          let s₁' := s₁ - 2 * Real.pi
          have hPer₁ : τ₁ (s₁, (0, 0)) = τ₁ (s₁', (0, 0)) := by
            have h := hT₁.2.1 s₁' (0, 0)
            have heq : s₁' + 2 * Real.pi = s₁ := by dsimp [s₁']; ring
            rw [heq] at h
            exact h
          rw [hPer₁] at hEq
          have hov := hOv₁ s₁' ⟨by dsimp [s₁']; linarith [hs_hi],
            by dsimp [s₁']; linarith [hs₁_mem.2]⟩ (0, 0) hw0
          simp only [mul_zero, add_zero] at hov
          rw [hov] at hEq
          have hq_hi : s₁' / slide2Delta1 r_tube ≤ -1 := by
            rw [div_le_iff₀ hδ₁_pos]
            dsimp [s₁']
            linarith [hs₁_mem.2]
          have hq_lo : -(3 / 2 : ℝ) < s₁' / slide2Delta1 r_tube := by
            rw [lt_div_iff₀ hδ₁_pos]
            dsimp [s₁']
            linarith [hs_hi]
          have hq_open : (s₁' / slide2Delta1 r_tube, (-3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : s₁' / slide2Delta1 r_tube = u_b := congrArg Prod.fst hinj
          linarith
    · rw [hQ3_eval θ_a hQ3] at hEq
      let s₂ := slide2SigmaAux r_tube (θ_a - Real.pi)
      change slide2Tau2 r_tube (s₂, (1 / 4, 0)) = _ at hEq
      have hs₂_mem : s₂ ∈ Set.Icc r_tube (2 * Real.pi - r_tube) :=
        hSig₂_mem (θ_a - Real.pi) ⟨by linarith [hQ3.1], by linarith [hQ3.2]⟩
      by_cases hs_mid : (3 / 2) * r_tube ≤ s₂ ∧ s₂ ≤ 2 * Real.pi - (3 / 2) * r_tube
      · have hNot := hNonRe₂ s₂ hs_mid (0, 0) hw0
        simp only [one_mul, mul_zero, add_zero] at hNot
        exact hNot (hEq ▸ hp_closed)
      · by_cases hs_lo : s₂ < (3 / 2) * r_tube
        · have hov := hOv₂ s₂ ⟨by linarith [hs₂_mem.1], le_of_lt hs_lo⟩ (0, 0) hw0
          simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
          rw [hov] at hEq
          have hq_hi : -s₂ / r_tube ≤ -1 := by
            rw [div_le_iff₀ hr_pos]
            linarith [hs₂_mem.1]
          have hq_lo : -(3 / 2 : ℝ) < -s₂ / r_tube := by
            rw [lt_div_iff₀ hr_pos]
            linarith [hs_lo]
          have hq_open : (-s₂ / r_tube, (3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : -s₂ / r_tube = u_b := congrArg Prod.fst hinj
          linarith
        · have hs_hi : 2 * Real.pi - (3 / 2) * r_tube < s₂ := by
            by_contra hle
            exact hs_mid ⟨not_lt.mp hs_lo, not_lt.mp hle⟩
          let s₂' := s₂ - 2 * Real.pi
          have hPer₂ : slide2Tau2 r_tube (s₂, (1 / 4, 0)) =
              slide2Tau2 r_tube (s₂', (1 / 4, 0)) := by
            have h := hT₂.2.1 s₂' (1 / 4, 0)
            have heq : s₂' + 2 * Real.pi = s₂ := by dsimp [s₂']; ring
            rw [heq] at h
            exact h
          rw [hPer₂] at hEq
          have hov := hOv₂ s₂' ⟨by dsimp [s₂']; linarith [hs_hi],
            by dsimp [s₂']; linarith [hs₂_mem.2]⟩ (0, 0) hw0
          simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
          rw [hov] at hEq
          have hq_lo : 1 ≤ -s₂' / r_tube := by
            rw [le_div_iff₀ hr_pos]
            dsimp [s₂']
            linarith [hs₂_mem.2]
          have hq_hi : -s₂' / r_tube < 3 / 2 := by
            rw [div_lt_iff₀ hr_pos]
            dsimp [s₂']
            linarith [hs_hi]
          have hq_open : (-s₂' / r_tube, (3 / 4, (0 : ℝ))) ∈ openBandBox3 := by
            unfold openBandBox3
            exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
          have hinj := hβ_inj hq_open hp_open hEq
          have hu_eq : -s₂' / r_tube = u_b := congrArg Prod.fst hinj
          linarith

  have hQ2_s_mem : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, s₂_fn θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro θ hθ
    have hd1 : s₂_fn θ - (-1 : ℝ) = (4 / Real.pi) * (θ - Real.pi / 2) := by
      dsimp [s₂_fn]; ring
    have hd2 : (1 : ℝ) - s₂_fn θ = (4 / Real.pi) * (Real.pi - θ) := by
      dsimp [s₂_fn]; field_simp [ne_of_gt hpi_pos]; ring
    have hp1 : 0 < (4 / Real.pi) * (θ - Real.pi / 2) := by
      have : 0 < θ - Real.pi / 2 := by linarith [hθ.1]
      positivity
    have hp2 : 0 < (4 / Real.pi) * (Real.pi - θ) := by
      have : 0 < Real.pi - θ := by linarith [hθ.2]
      positivity
    exact ⟨by linarith, by linarith⟩

  have hQ4_s_mem : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      s₄_fn θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro θ hθ
    have hd1 : s₄_fn θ - (-1 : ℝ) = (4 / Real.pi) * (θ - 3 * Real.pi / 2) := by
      dsimp [s₄_fn]; ring
    have hd2 : (1 : ℝ) - s₄_fn θ = (4 / Real.pi) * (2 * Real.pi - θ) := by
      dsimp [s₄_fn]; field_simp [ne_of_gt hpi_pos]; ring
    have hp1 : 0 < (4 / Real.pi) * (θ - 3 * Real.pi / 2) := by
      have : 0 < θ - 3 * Real.pi / 2 := by linarith [hθ.1]
      positivity
    have hp2 : 0 < (4 / Real.pi) * (2 * Real.pi - θ) := by
      have : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
      positivity
    exact ⟨by linarith, by linarith⟩

  have hStd_inj : Set.InjOn (slide2StdCurve r_tube) (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hPart : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        (θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∨ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2)) ∨
        θ ∈ Set.Ioo (Real.pi / 2) Real.pi ∨
        θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
      intro θ hθ
      by_cases h1 : θ ≤ Real.pi / 2
      · exact Or.inl (Or.inl ⟨hθ.1, h1⟩)
      · by_cases h2 : θ < Real.pi
        · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
        · by_cases h3 : θ ≤ 3 * Real.pi / 2
          · exact Or.inl (Or.inr ⟨not_lt.mp h2, h3⟩)
          · exact Or.inr (Or.inr ⟨not_le.mp h3, hθ.2⟩)
    rcases hPart θ₁ hθ₁ with h1_13 | h1_2 | h1_4
    · rcases hPart θ₂ hθ₂ with h2_13 | h2_2 | h2_4
      · rcases h1_13 with h1_1 | h1_3 <;> rcases h2_13 with h2_1 | h2_3
        · rw [hQ1_eval θ₁ h1_1, hQ1_eval θ₂ h2_1] at hEq
          have hm1 := hSig₁_mem θ₁ h1_1
          have hm2 := hSig₁_mem θ₂ h2_1
          have hs_eq := B_sub.injOn ⟨by linarith [hm1.1], by linarith [hm1.2]⟩
            ⟨by linarith [hm2.1], by linarith [hm2.2]⟩ hEq
          exact hSig₁_inj h1_1 h2_1 hs_eq
        · rw [hQ1_eval θ₁ h1_1, ← hT₁.2.2.1, hQ3_eval θ₂ h2_3] at hEq
          exact False.elim (Set.disjoint_left.mp hDisj₁₂
            ⟨(_, (0, 0)), ⟨trivial, hw0⟩, rfl⟩
            ⟨(_, (1 / 4, 0)), ⟨trivial, hw_q⟩, hEq.symm⟩)
        · rw [hQ3_eval θ₁ h1_3, hQ1_eval θ₂ h2_1, ← hT₁.2.2.1] at hEq
          exact False.elim (Set.disjoint_left.mp hDisj₁₂
            ⟨(_, (0, 0)), ⟨trivial, hw0⟩, rfl⟩
            ⟨(_, (1 / 4, 0)), ⟨trivial, hw_q⟩, hEq⟩)
        · rw [hQ3_eval θ₁ h1_3, hQ3_eval θ₂ h2_3] at hEq
          have hm1 := hSig₂_mem (θ₁ - Real.pi) ⟨by linarith [h1_3.1], by linarith [h1_3.2]⟩
          have hm2 := hSig₂_mem (θ₂ - Real.pi) ⟨by linarith [h2_3.1], by linarith [h2_3.2]⟩
          have hp_eq := hT₂.2.2.2.1
            ⟨⟨by linarith [hm1.1], by linarith [hm1.2]⟩, hw_q⟩
            ⟨⟨by linarith [hm2.1], by linarith [hm2.2]⟩, hw_q⟩ hEq
          have hs_eq : slide2SigmaAux r_tube (θ₁ - Real.pi) =
              slide2SigmaAux r_tube (θ₂ - Real.pi) := congrArg Prod.fst hp_eq
          have hsub_eq := hSig₂_inj ⟨by linarith [h1_3.1], by linarith [h1_3.2]⟩
            ⟨by linarith [h2_3.1], by linarith [h2_3.2]⟩ hs_eq
          linarith
      · rw [hQ2_eval θ₂ h2_2] at hEq
        have hb := hUV_mid (s₂_fn θ₂) (hQ2_s_mem θ₂ h2_2)
        exact False.elim (hNoCross_Q13_Box θ₁
          (slide2UStd (s₂_fn θ₂)) (slide2VStd (s₂_fn θ₂)) h1_13
          hb.1.1 (by linarith [hb.1.2]) hb.2.1 hb.2.2 hEq)
      · rw [hQ4_eval θ₂ h2_4] at hEq
        have hb := hUV_mid (s₄_fn θ₂) (hQ4_s_mem θ₂ h2_4)
        exact False.elim (hNoCross_Q13_Box θ₁
          (-slide2UStd (s₄_fn θ₂)) (-slide2VStd (s₄_fn θ₂)) h1_13
          (by linarith [hb.1.2]) (by linarith [hb.1.1])
          (by linarith [hb.2.2]) (by linarith [hb.2.1]) hEq)
    · rcases hPart θ₂ hθ₂ with h2_13 | h2_2 | h2_4
      · rw [hQ2_eval θ₁ h1_2] at hEq
        have hb := hUV_mid (s₂_fn θ₁) (hQ2_s_mem θ₁ h1_2)
        exact False.elim (hNoCross_Q13_Box θ₂
          (slide2UStd (s₂_fn θ₁)) (slide2VStd (s₂_fn θ₁)) h2_13
          hb.1.1 (by linarith [hb.1.2]) hb.2.1 hb.2.2 hEq.symm)
      · rw [hQ2_eval θ₁ h1_2, hQ2_eval θ₂ h2_2] at hEq
        have hs1 := hQ2_s_mem θ₁ h1_2
        have hs2 := hQ2_s_mem θ₂ h2_2
        have hinj := hβ_inj
          (hUV_openBox (s₂_fn θ₁) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩).1
          (hUV_openBox (s₂_fn θ₂) ⟨by linarith [hs2.1], by linarith [hs2.2]⟩).1 hEq
        have hc1_eq : slide2UStd (s₂_fn θ₁) = slide2UStd (s₂_fn θ₂) :=
          congrArg Prod.fst hinj
        have hc2_eq : slide2VStd (s₂_fn θ₁) = slide2VStd (s₂_fn θ₂) :=
          congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.1) hinj
        have hs_eq : s₂_fn θ₁ = s₂_fn θ₂ :=
          hUV_inj ⟨le_of_lt hs1.1, le_of_lt hs1.2⟩ ⟨le_of_lt hs2.1, le_of_lt hs2.2⟩
            (Prod.ext hc1_eq hc2_eq)
        have hmul0 : (4 / Real.pi) * (θ₁ - θ₂) = 0 := by
          have : s₂_fn θ₁ - s₂_fn θ₂ = (4 / Real.pi) * (θ₁ - θ₂) := by dsimp [s₂_fn]; ring
          linarith
        have h4pi : (4 / Real.pi) ≠ 0 := by positivity
        linarith [(mul_eq_zero.mp hmul0).resolve_left h4pi]
      · rw [hQ2_eval θ₁ h1_2, hQ4_eval θ₂ h2_4] at hEq
        have hs1 := hQ2_s_mem θ₁ h1_2
        have hs2 := hQ4_s_mem θ₂ h2_4
        have hinj := hβ_inj
          (hUV_openBox (s₂_fn θ₁) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩).1
          (hUV_openBox (s₄_fn θ₂) ⟨by linarith [hs2.1], by linarith [hs2.2]⟩).2 hEq
        have hu_eq : slide2UStd (s₂_fn θ₁) = -slide2UStd (s₄_fn θ₂) :=
          congrArg Prod.fst hinj
        have hb1 := hUV_mid (s₂_fn θ₁) hs1
        have hb2 := hUV_mid (s₄_fn θ₂) hs2
        linarith [hb1.1.2, hb2.1.2]
    · rcases hPart θ₂ hθ₂ with h2_13 | h2_2 | h2_4
      · rw [hQ4_eval θ₁ h1_4] at hEq
        have hb := hUV_mid (s₄_fn θ₁) (hQ4_s_mem θ₁ h1_4)
        exact False.elim (hNoCross_Q13_Box θ₂
          (-slide2UStd (s₄_fn θ₁)) (-slide2VStd (s₄_fn θ₁)) h2_13
          (by linarith [hb.1.2]) (by linarith [hb.1.1])
          (by linarith [hb.2.2]) (by linarith [hb.2.1]) hEq.symm)
      · rw [hQ4_eval θ₁ h1_4, hQ2_eval θ₂ h2_2] at hEq
        have hs1 := hQ4_s_mem θ₁ h1_4
        have hs2 := hQ2_s_mem θ₂ h2_2
        have hinj := hβ_inj
          (hUV_openBox (s₄_fn θ₁) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩).2
          (hUV_openBox (s₂_fn θ₂) ⟨by linarith [hs2.1], by linarith [hs2.2]⟩).1 hEq
        have hu_eq : -slide2UStd (s₄_fn θ₁) = slide2UStd (s₂_fn θ₂) :=
          congrArg Prod.fst hinj
        have hb1 := hUV_mid (s₄_fn θ₁) hs1
        have hb2 := hUV_mid (s₂_fn θ₂) hs2
        linarith [hb1.1.2, hb2.1.2]
      · rw [hQ4_eval θ₁ h1_4, hQ4_eval θ₂ h2_4] at hEq
        have hs1 := hQ4_s_mem θ₁ h1_4
        have hs2 := hQ4_s_mem θ₂ h2_4
        have hinj := hβ_inj
          (hUV_openBox (s₄_fn θ₁) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩).2
          (hUV_openBox (s₄_fn θ₂) ⟨by linarith [hs2.1], by linarith [hs2.2]⟩).2 hEq
        have hc1_eq : -slide2UStd (s₄_fn θ₁) = -slide2UStd (s₄_fn θ₂) :=
          congrArg Prod.fst hinj
        have hc2_eq : -slide2VStd (s₄_fn θ₁) = -slide2VStd (s₄_fn θ₂) :=
          congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.1) hinj
        have hs_eq : s₄_fn θ₁ = s₄_fn θ₂ :=
          hUV_inj ⟨le_of_lt hs1.1, le_of_lt hs1.2⟩ ⟨le_of_lt hs2.1, le_of_lt hs2.2⟩
            (Prod.ext (neg_inj.mp hc1_eq) (neg_inj.mp hc2_eq))
        have hmul0 : (4 / Real.pi) * (θ₁ - θ₂) = 0 := by
          have : s₄_fn θ₁ - s₄_fn θ₂ = (4 / Real.pi) * (θ₁ - θ₂) := by dsimp [s₄_fn]; ring
          linarith
        have h4pi : (4 / Real.pi) ≠ 0 := by positivity
        linarith [(mul_eq_zero.mp hmul0).resolve_left h4pi]

  exact ⟨{
    curve := slide2StdCurve r_tube
    smooth := hStd_smooth
    periodic := hStd_per
    injOn := hStd_inj
    immersion := hStd_imm
  }, rfl⟩


theorem slide2_beta_box_seam_pullback_smooth (hChi0 : ∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0)
    (hChi1 : ∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1)
    (B_sub R_in K_sum : Knot) (avoid : Set R3) (r_tube : ℝ)
    (τ₁ τ_sum : ℝ × (ℝ × ℝ) → R3)
    (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
    (hr_pos : 0 < r_tube)
    (hr_le : r_tube ≤ 1 / 4096)
    (hWit : IsRBGBandSumWitness B_sub (-2) R_in 0 K_sum 0 avoid
      τ₁ (slide2Tau2 r_tube) τ_sum 1 (slide2BetaBox r_tube)
      (slide2Delta1 r_tube) r_tube (Real.pi / 2) Real.pi (3 * Real.pi / 2)
      σ₁ σ₂ γ₁ γ₂) :
    ∃ (κ η : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ),
      κ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
      η ∈ Set.Ioo (0 : ℝ) (Real.pi / 8) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c₁ (Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c₂ (Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η)) ∧
      (∀ θ ∈ Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η),
        K_sum.curve θ = slide2BetaBox r_tube ((c₁ θ).1, ((c₁ θ).2, 0))) ∧
      (∀ θ ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η),
        K_sum.curve θ = slide2BetaBox r_tube (-(c₂ θ).1, (-(c₂ θ).2, 0))) ∧
      (∀ θ ∈ Set.Ioc (Real.pi / 2 - 2 * η) (Real.pi / 2),
        (c₁ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₁ θ).2 = -3 / 4) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, c₁ θ = γ₁ θ) ∧
      (∀ θ ∈ Set.Ico Real.pi (Real.pi + 2 * η),
        (c₁ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₁ θ).2 = 3 / 4) ∧
      (∀ θ ∈ Set.Ioc (3 * Real.pi / 2 - 2 * η) (3 * Real.pi / 2),
        (c₂ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₂ θ).2 = -3 / 4) ∧
      (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        c₂ θ = (-(γ₂ θ).1, -(γ₂ θ).2)) ∧
      (∀ θ ∈ Set.Ico (2 * Real.pi) (2 * Real.pi + 2 * η),
        (c₂ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₂ θ).2 = 3 / 4) ∧
      (∀ θ ∈ Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η),
        0 < (c₁ θ).1 + 1 + κ ∧
        0 < ((c₁ θ).1 + 1 + κ) * (deriv c₁ θ).2 - (c₁ θ).2 * (deriv c₁ θ).1) ∧
      (∀ θ ∈ Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η),
        0 < (c₂ θ).1 + 1 + κ ∧
        0 < ((c₂ θ).1 + 1 + κ) * (deriv c₂ θ).2 - (c₂ θ).2 * (deriv c₂ θ).1) :=
by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let δ₁ : ℝ := slide2Delta1 r_tube
  let δ₂ : ℝ := r_tube
  rcases hWit with ⟨_hε, _hβ_smooth, _hβ_inj, _hβ_det,
    hδ₁_pos, _hδ₁_lt, _hδ₂_pos, _hδ₂_lt,
    _hθb_pos, _hθbc, _hθcd, _hθd_lt,
    hσ₁_smooth, hσ₂_smooth, hσ₁_deriv, hσ₁_0, hσ₁_b, hσ₂_deriv, hσ₂_c, hσ₂_d,
    hγ₁_smooth, hγ₂_smooth, _hγ₁_inj, _hγ₂_inj,
    hγ₁_b, hγ₁_c, hγ₂_d, hγ₂_2pi,
    hγ₁_box, hγ₂_box, hγ₁_star, hγ₂_star,
    hT₁, hT₂, hT_sum,
    _hDisj₁₂, _hAv₁, _hAv₂, _hAvβ, _hDisjβ₂,
    hOv₁, _hNonRe₁, hOv₂, _hNonRe₂, hBranches⟩
  
  have hγ₁_cont : Continuous γ₁ := hγ₁_smooth.continuous
  have hdγ₁_cont : Continuous (deriv γ₁) := hγ₁_smooth.continuous_deriv (by decide)
  have hγ₂_cont : Continuous γ₂ := hγ₂_smooth.continuous
  have hdγ₂_cont : Continuous (deriv γ₂) := hγ₂_smooth.continuous_deriv (by decide)
  let f_star1 : ℝ → ℝ := fun θ =>
    ((γ₁ θ).1 + 1) * (deriv γ₁ θ).2 - (γ₁ θ).2 * (deriv γ₁ θ).1
  let f_star2 : ℝ → ℝ := fun θ =>
    ((γ₂ θ).1 - 1) * (deriv γ₂ θ).2 - (γ₂ θ).2 * (deriv γ₂ θ).1
  have hf1_cont : Continuous f_star1 :=
    (((continuous_fst.comp hγ₁_cont).add continuous_const).mul
      (continuous_snd.comp hdγ₁_cont)).sub
    ((continuous_snd.comp hγ₁_cont).mul (continuous_fst.comp hdγ₁_cont))
  have hf2_cont : Continuous f_star2 :=
    (((continuous_fst.comp hγ₂_cont).sub continuous_const).mul
      (continuous_snd.comp hdγ₂_cont)).sub
    ((continuous_snd.comp hγ₂_cont).mul (continuous_fst.comp hdγ₂_cont))
  let I₁ : Set ℝ := Set.Icc (Real.pi / 2) Real.pi
  let I₂ : Set ℝ := Set.Icc (3 * Real.pi / 2) (2 * Real.pi)
  have hI₁_ne : I₁.Nonempty := Set.nonempty_Icc.mpr (by linarith)
  have hI₂_ne : I₂.Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨θ_m1, hθ_m1, hm1_min⟩ := isCompact_Icc.exists_isMinOn hI₁_ne hf1_cont.continuousOn
  obtain ⟨θ_m2, hθ_m2, hm2_min⟩ := isCompact_Icc.exists_isMinOn hI₂_ne hf2_cont.continuousOn
  rw [isMinOn_iff] at hm1_min hm2_min
  let m₁ : ℝ := f_star1 θ_m1
  let m₂ : ℝ := f_star2 θ_m2
  have hm₁_pos : 0 < m₁ := hγ₁_star θ_m1 hθ_m1
  have hm₂_pos : 0 < m₂ := hγ₂_star θ_m2 hθ_m2
  let m_star : ℝ := min m₁ m₂
  have hm_star_pos : 0 < m_star := lt_min hm₁_pos hm₂_pos
  have hm_star_le1 : m_star ≤ m₁ := min_le_left _ _
  have hm_star_le2 : m_star ≤ m₂ := min_le_right _ _
  have hd1_abs_cont : Continuous (fun θ => |(deriv γ₁ θ).2|) :=
    (continuous_snd.comp hdγ₁_cont).abs
  have hd2_abs_cont : Continuous (fun θ => |(deriv γ₂ θ).2|) :=
    (continuous_snd.comp hdγ₂_cont).abs
  obtain ⟨θ_M1, _, hM1_max⟩ := isCompact_Icc.exists_isMaxOn hI₁_ne hd1_abs_cont.continuousOn
  obtain ⟨θ_M2, _, hM2_max⟩ := isCompact_Icc.exists_isMaxOn hI₂_ne hd2_abs_cont.continuousOn
  rw [isMaxOn_iff] at hM1_max hM2_max
  let M₁ : ℝ := |(deriv γ₁ θ_M1).2|
  let M₂ : ℝ := |(deriv γ₂ θ_M2).2|
  have hM₁_nonneg : 0 ≤ M₁ := abs_nonneg _
  let M_v : ℝ := max M₁ M₂ + 1
  have hMv_pos : 0 < M_v := by
    have hle : M₁ ≤ max M₁ M₂ := le_max_left _ _
    dsimp [M_v]
    linarith
  let κ : ℝ := min (1 / 8 : ℝ) (m_star / (2 * M_v))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_le : κ ≤ 1 / 8 := min_le_left _ _
  have hκ_mem : κ ∈ Set.Ioc (0 : ℝ) (1 / 8) := ⟨hκ_pos, hκ_le⟩
  have hκ_Mv : κ * M_v ≤ m_star / 2 := by
    have hle : κ ≤ m_star / (2 * M_v) := min_le_right _ _
    have h2Mv : 0 < 2 * M_v := by positivity
    have hmul : κ * (2 * M_v) ≤ m_star := (le_div_iff₀ h2Mv).mp hle
    linarith
  
  have hσ₁_cont : Continuous σ₁ := hσ₁_smooth.continuous
  have hσ₂_cont : Continuous σ₂ := hσ₂_smooth.continuous
  have hσ₁_mono : MonotoneOn σ₁ (Set.Icc 0 (Real.pi / 2)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hσ₁_cont.continuousOn
      (fun x hx => hσ₁_deriv x (interior_subset hx))).monotoneOn
  have hσ₂_mono : MonotoneOn σ₂ (Set.Icc Real.pi (3 * Real.pi / 2)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc Real.pi (3 * Real.pi / 2)) hσ₂_cont.continuousOn
      (fun x hx => hσ₂_deriv x (interior_subset hx))).monotoneOn
  have hε₁_pos : 0 < (κ / 2) * δ₁ := by positivity
  have hε₂_pos : 0 < (κ / 2) * δ₂ := by positivity
  obtain ⟨η₁, hη₁_pos, hη₁_bd⟩ :=
    Metric.continuousAt_iff.mp (hσ₁_cont.continuousAt (x := Real.pi / 2)) ((κ / 2) * δ₁) hε₁_pos
  obtain ⟨η₂, hη₂_pos, hη₂_bd⟩ :=
    Metric.continuousAt_iff.mp (hσ₂_cont.continuousAt (x := Real.pi)) ((κ / 2) * δ₂) hε₂_pos
  obtain ⟨η₃, hη₃_pos, hη₃_bd⟩ :=
    Metric.continuousAt_iff.mp (hσ₂_cont.continuousAt (x := 3 * Real.pi / 2)) ((κ / 2) * δ₂) hε₂_pos
  obtain ⟨η₄, hη₄_pos, hη₄_bd⟩ :=
    Metric.continuousAt_iff.mp (hσ₁_cont.continuousAt (x := (0 : ℝ))) ((κ / 2) * δ₁) hε₁_pos
  let η_min : ℝ := min (Real.pi / 8) (min η₁ (min η₂ (min η₃ η₄)))
  have hη_min_pos : 0 < η_min :=
    lt_min (by positivity) (lt_min hη₁_pos (lt_min hη₂_pos (lt_min hη₃_pos hη₄_pos)))
  let η : ℝ := (1 / 3 : ℝ) * η_min
  have hη_pos : 0 < η := by positivity
  have hη_le_pi24 : η ≤ Real.pi / 24 := by
    have h1 : η_min ≤ Real.pi / 8 := min_le_left _ _
    dsimp [η]
    linarith
  have hη_lt_pi8 : η < Real.pi / 8 := by linarith
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) (Real.pi / 8) := ⟨hη_pos, hη_lt_pi8⟩
  have h2η_lt_1 : 2 * η < η₁ := by
    have h1 : η_min ≤ η₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [η]; linarith
  have h2η_lt_2 : 2 * η < η₂ := by
    have h1 : η_min ≤ η₂ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp [η]; linarith
  have h2η_lt_3 : 2 * η < η₃ := by
    have h1 : η_min ≤ η₃ :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    dsimp [η]; linarith
  have h2η_lt_4 : 2 * η < η₄ := by
    have h1 : η_min ≤ η₄ :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    dsimp [η]; linarith
  
  let c₁ : ℝ → ℝ × ℝ := fun θ =>
    if θ ≤ Real.pi / 2 then
      ((σ₁ θ - 2 * Real.pi) / δ₁, -3 / 4)
    else if θ ≤ Real.pi then
      γ₁ θ
    else
      (-σ₂ θ / δ₂, 3 / 4)
  let c₂ : ℝ → ℝ × ℝ := fun θ =>
    if θ ≤ 3 * Real.pi / 2 then
      ((σ₂ θ - 2 * Real.pi) / δ₂, -3 / 4)
    else if θ ≤ 2 * Real.pi then
      -(γ₂ θ)
    else
      (-σ₁ (θ - 2 * Real.pi) / δ₁, 3 / 4)
  have hSeam1 : ((σ₁ (Real.pi / 2) - 2 * Real.pi) / δ₁, (-3 / 4 : ℝ)) = γ₁ (Real.pi / 2) := by
    rw [hσ₁_b, hγ₁_b]
    ext
    · dsimp [δ₁]; field_simp [ne_of_gt hδ₁_pos]; ring
    · rfl
  have hSeam2 : γ₁ Real.pi = (-σ₂ Real.pi / δ₂, (3 / 4 : ℝ)) := by
    rw [hγ₁_c, hσ₂_c]
    ext
    · dsimp [δ₂]; field_simp [ne_of_gt hr_pos]
    · rfl
  have hSeam3 : ((σ₂ (3 * Real.pi / 2) - 2 * Real.pi) / δ₂, (-3 / 4 : ℝ)) =
      -(γ₂ (3 * Real.pi / 2)) := by
    rw [hσ₂_d, hγ₂_d]
    ext
    · dsimp [δ₂]; field_simp [ne_of_gt hr_pos]; ring
    · norm_num
  have hSeam4 : -(γ₂ (2 * Real.pi)) = (-σ₁ (2 * Real.pi - 2 * Real.pi) / δ₁, (3 / 4 : ℝ)) := by
    rw [hγ₂_2pi, sub_self, hσ₁_0]
    ext
    · dsimp [δ₁]; field_simp [ne_of_gt hδ₁_pos]
    · norm_num
  have hc₁_cont : Continuous c₁ := by
    have hL : Continuous (fun θ => ((σ₁ θ - 2 * Real.pi) / δ₁, (-3 / 4 : ℝ))) :=
      (((hσ₁_cont.sub continuous_const).div_const δ₁).prodMk continuous_const)
    have hR : Continuous (fun θ => (-σ₂ θ / δ₂, (3 / 4 : ℝ))) :=
      ((hσ₂_cont.neg.div_const δ₂).prodMk continuous_const)
    have hMR : Continuous (fun θ => if θ ≤ Real.pi then γ₁ θ else (-σ₂ θ / δ₂, 3 / 4)) :=
      continuous_if_le continuous_id continuous_const hγ₁_cont.continuousOn hR.continuousOn
        (fun x hx => by rw [show x = Real.pi from hx]; exact hSeam2)
    exact continuous_if_le continuous_id continuous_const hL.continuousOn hMR.continuousOn
      (fun x hx => by
        have hxb : x = Real.pi / 2 := hx
        rw [hxb]
        simp only [show Real.pi / 2 ≤ Real.pi by linarith, ↓reduceIte]
        exact hSeam1)
  have hc₂_cont : Continuous c₂ := by
    have hL : Continuous (fun θ => ((σ₂ θ - 2 * Real.pi) / δ₂, (-3 / 4 : ℝ))) :=
      (((hσ₂_cont.sub continuous_const).div_const δ₂).prodMk continuous_const)
    have hR : Continuous (fun θ => (-σ₁ (θ - 2 * Real.pi) / δ₁, (3 / 4 : ℝ))) :=
      (((hσ₁_cont.comp (continuous_id.sub continuous_const)).neg.div_const δ₁).prodMk
        continuous_const)
    have hMR : Continuous (fun θ =>
        if θ ≤ 2 * Real.pi then -(γ₂ θ) else (-σ₁ (θ - 2 * Real.pi) / δ₁, 3 / 4)) :=
      continuous_if_le continuous_id continuous_const hγ₂_cont.neg.continuousOn hR.continuousOn
        (fun x hx => by rw [show x = 2 * Real.pi from hx]; exact hSeam4)
    exact continuous_if_le continuous_id continuous_const hL.continuousOn hMR.continuousOn
      (fun x hx => by
        have hxd : x = 3 * Real.pi / 2 := hx
        rw [hxd]
        simp only [show 3 * Real.pi / 2 ≤ 2 * Real.pi by linarith, ↓reduceIte]
        exact hSeam3)
  have hc₁_le : ∀ θ : ℝ, θ ≤ Real.pi / 2 →
      c₁ θ = ((σ₁ θ - 2 * Real.pi) / δ₁, -3 / 4) := by
    intro θ hθ
    simp only [c₁, hθ, ↓reduceIte]
  have hc₁_mid : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, c₁ θ = γ₁ θ := by
    intro θ hθ
    dsimp only [c₁]
    by_cases h1 : θ ≤ Real.pi / 2
    · have heq : θ = Real.pi / 2 := le_antisymm h1 hθ.1
      rw [heq]
      simp only [le_rfl, ↓reduceIte]
      exact hSeam1
    · simp only [h1, hθ.2, ↓reduceIte]
  have hc₁_ge : ∀ θ : ℝ, Real.pi ≤ θ → c₁ θ = (-σ₂ θ / δ₂, 3 / 4) := by
    intro θ hθ
    dsimp only [c₁]
    have hn1 : ¬ (θ ≤ Real.pi / 2) := by linarith
    simp only [hn1, ↓reduceIte]
    by_cases h2 : θ ≤ Real.pi
    · have heq : θ = Real.pi := le_antisymm h2 hθ
      rw [heq]
      simp only [le_rfl, ↓reduceIte]
      exact hSeam2
    · simp only [h2, ↓reduceIte]
  have hc₂_le : ∀ θ : ℝ, θ ≤ 3 * Real.pi / 2 →
      c₂ θ = ((σ₂ θ - 2 * Real.pi) / δ₂, -3 / 4) := by
    intro θ hθ
    simp only [c₂, hθ, ↓reduceIte]
  have hc₂_mid_neg : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), c₂ θ = -(γ₂ θ) := by
    intro θ hθ
    dsimp only [c₂]
    by_cases h1 : θ ≤ 3 * Real.pi / 2
    · have heq : θ = 3 * Real.pi / 2 := le_antisymm h1 hθ.1
      rw [heq]
      simp only [le_rfl, ↓reduceIte]
      exact hSeam3
    · simp only [h1, hθ.2, ↓reduceIte]
  have hc₂_mid : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
      c₂ θ = (-(γ₂ θ).1, -(γ₂ θ).2) :=
    fun θ hθ => hc₂_mid_neg θ hθ
  have hc₂_ge : ∀ θ : ℝ, 2 * Real.pi ≤ θ →
      c₂ θ = (-σ₁ (θ - 2 * Real.pi) / δ₁, 3 / 4) := by
    intro θ hθ
    dsimp only [c₂]
    have hn1 : ¬ (θ ≤ 3 * Real.pi / 2) := by linarith
    simp only [hn1, ↓reduceIte]
    by_cases h2 : θ ≤ 2 * Real.pi
    · have heq : θ = 2 * Real.pi := le_antisymm h2 hθ
      rw [heq]
      simp only [le_rfl, ↓reduceIte]
      exact hSeam4
    · simp only [h2, ↓reduceIte]
  
  have hc₁_left : ∀ θ ∈ Set.Ioc (Real.pi / 2 - 2 * η) (Real.pi / 2),
      (c₁ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₁ θ).2 = -3 / 4 := by
    intro θ hθ
    have hθ_Icc : θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
    have hhi : σ₁ θ ≤ 2 * Real.pi - δ₁ := by
      rw [← hσ₁_b]
      exact hσ₁_mono hθ_Icc ⟨by positivity, le_rfl⟩ hθ.2
    have hdist : dist θ (Real.pi / 2) < η₁ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hθ.2])]
      linarith [hθ.1]
    have hbd := hη₁_bd hdist
    rw [Real.dist_eq, hσ₁_b] at hbd
    have hlo : 2 * Real.pi - δ₁ - (κ / 2) * δ₁ < σ₁ θ := by linarith [(abs_lt.mp hbd).1]
    rw [hc₁_le θ hθ.2]
    exact ⟨⟨(le_div_iff₀ hδ₁_pos).mpr (by linarith),
      (div_le_iff₀ hδ₁_pos).mpr (by linarith)⟩, rfl⟩
  have hc₁_right : ∀ θ ∈ Set.Ico Real.pi (Real.pi + 2 * η),
      (c₁ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₁ θ).2 = 3 / 4 := by
    intro θ hθ
    have hθ_Icc : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨hθ.1, by linarith [hθ.2]⟩
    have hlo : δ₂ ≤ σ₂ θ := by
      dsimp [δ₂]
      rw [← hσ₂_c]
      exact hσ₂_mono ⟨le_rfl, by linarith⟩ hθ_Icc hθ.1
    have hdist : dist θ Real.pi < η₂ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.2]
    have hbd := hη₂_bd hdist
    rw [Real.dist_eq, hσ₂_c] at hbd
    have hhi : σ₂ θ < δ₂ + (κ / 2) * δ₂ := by linarith [(abs_lt.mp hbd).2]
    rw [hc₁_ge θ hθ.1]
    exact ⟨⟨(le_div_iff₀ hr_pos).mpr (by dsimp [δ₂] at *; linarith),
      (div_le_iff₀ hr_pos).mpr (by dsimp [δ₂] at *; linarith)⟩, rfl⟩
  have hc₂_left : ∀ θ ∈ Set.Ioc (3 * Real.pi / 2 - 2 * η) (3 * Real.pi / 2),
      (c₂ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₂ θ).2 = -3 / 4 := by
    intro θ hθ
    have hθ_Icc : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
    have hhi : σ₂ θ ≤ 2 * Real.pi - δ₂ := by
      rw [← hσ₂_d]
      exact hσ₂_mono hθ_Icc ⟨by linarith, le_rfl⟩ hθ.2
    have hdist : dist θ (3 * Real.pi / 2) < η₃ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hθ.2])]
      linarith [hθ.1]
    have hbd := hη₃_bd hdist
    rw [Real.dist_eq, hσ₂_d] at hbd
    have hlo : 2 * Real.pi - δ₂ - (κ / 2) * δ₂ < σ₂ θ := by linarith [(abs_lt.mp hbd).1]
    rw [hc₂_le θ hθ.2]
    exact ⟨⟨(le_div_iff₀ hr_pos).mpr (by dsimp [δ₂] at *; linarith),
      (div_le_iff₀ hr_pos).mpr (by dsimp [δ₂] at *; linarith)⟩, rfl⟩
  have hc₂_right : ∀ θ ∈ Set.Ico (2 * Real.pi) (2 * Real.pi + 2 * η),
      (c₂ θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c₂ θ).2 = 3 / 4 := by
    intro θ hθ
    let u : ℝ := θ - 2 * Real.pi
    have hu_Icc : u ∈ Set.Icc 0 (Real.pi / 2) := ⟨by dsimp [u]; linarith [hθ.1],
      by dsimp [u]; linarith [hθ.2]⟩
    have hlo : δ₁ ≤ σ₁ u := by
      dsimp [δ₁]
      rw [← hσ₁_0]
      exact hσ₁_mono ⟨le_rfl, by positivity⟩ hu_Icc hu_Icc.1
    have hdist : dist u 0 < η₄ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_Icc.1]
      dsimp [u]
      linarith [hθ.2]
    have hbd := hη₄_bd hdist
    rw [Real.dist_eq, hσ₁_0] at hbd
    have hhi : σ₁ u < δ₁ + (κ / 2) * δ₁ := by linarith [(abs_lt.mp hbd).2]
    rw [hc₂_ge θ hθ.1]
    exact ⟨⟨(le_div_iff₀ hδ₁_pos).mpr (by change (-1 - κ / 2) * δ₁ ≤ -σ₁ u; linarith),
      (div_le_iff₀ hδ₁_pos).mpr (by change -σ₁ u ≤ (-1) * δ₁; linarith)⟩, rfl⟩
  
  have hw0 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    unfold openDisk2
    norm_num
  rcases hBranches (0, 0) hw0 with ⟨hBr1, hBr2, hBr3, hBr4⟩
  let J₁ : Set ℝ := Set.Ioo (Real.pi / 2 - 2 * η) (Real.pi + 2 * η)
  let J₂ : Set ℝ := Set.Ioo (3 * Real.pi / 2 - 2 * η) (2 * Real.pi + 2 * η)
  have hc₁_Ksum : ∀ θ ∈ J₁,
      K_sum.curve θ = slide2BetaBox r_tube ((c₁ θ).1, ((c₁ θ).2, 0)) := by
    intro θ hθ
    by_cases h1 : θ ≤ Real.pi / 2
    · have hθ_Q1 : θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hθ.1], h1⟩
      have hK : K_sum.curve θ = τ₁ (σ₁ θ, (0, 0)) := by
        rw [← hT_sum.2.2.1 θ, hBr1 θ hθ_Q1]
        norm_num
      let s : ℝ := σ₁ θ - 2 * Real.pi
      have hc := hc₁_left θ ⟨hθ.1, h1⟩
      have hc_eq : (c₁ θ).1 = s / δ₁ := by rw [hc₁_le θ h1]
      have hs_lo : -(3 / 2) * δ₁ ≤ s := by
        have hdiv : -(3 / 2 : ℝ) ≤ s / δ₁ := by linarith [hc.1.1, hκ_le, hc_eq]
        exact (le_div_iff₀ hδ₁_pos).mp hdiv
      have hs_hi : s ≤ (3 / 2) * δ₁ := by
        have hdiv : s / δ₁ ≤ (3 / 2 : ℝ) := by linarith [hc.1.2, hc_eq]
        exact (div_le_iff₀ hδ₁_pos).mp hdiv
      have hPer : τ₁ (σ₁ θ, (0, 0)) = τ₁ (s, (0, 0)) := by
        have hp := hT₁.2.1 s (0, 0)
        have hs_add : s + 2 * Real.pi = σ₁ θ := by dsimp [s]; ring
        rw [hs_add] at hp
        exact hp
      have hov := hOv₁ s ⟨hs_lo, hs_hi⟩ (0, 0) hw0
      simp only [mul_zero, add_zero] at hov
      rw [hK, hPer, hov, hc₁_le θ h1]
    · by_cases h2 : θ ≤ Real.pi
      · have hθ_Q2 : θ ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨by linarith, h2⟩
        rw [← hT_sum.2.2.1 θ, hBr2 θ hθ_Q2, hc₁_mid θ hθ_Q2]
        simp only [mul_zero, zero_mul, sub_zero, add_zero]
      · have hθ_gt : Real.pi < θ := not_le.mp h2
        have hθ_Q3 : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨le_of_lt hθ_gt, by linarith [hθ.2]⟩
        have hK : K_sum.curve θ = slide2Tau2 r_tube (σ₂ θ, (1 / 4, 0)) := by
          rw [← hT_sum.2.2.1 θ, hBr3 θ hθ_Q3]
          norm_num
        have hc := hc₁_right θ ⟨le_of_lt hθ_gt, hθ.2⟩
        have hc_eq : (c₁ θ).1 = -σ₂ θ / δ₂ := by rw [hc₁_ge θ (le_of_lt hθ_gt)]
        have hs_hi : σ₂ θ ≤ (3 / 2) * δ₂ := by
          have hdiv : -(3 / 2 : ℝ) ≤ -σ₂ θ / δ₂ := by linarith [hc.1.1, hκ_le, hc_eq]
          have hm := (le_div_iff₀ hr_pos).mp hdiv
          dsimp [δ₂] at *; linarith
        have hs_lo : -(3 / 2) * δ₂ ≤ σ₂ θ := by
          have hdiv : -σ₂ θ / δ₂ ≤ (3 / 2 : ℝ) := by linarith [hc.1.2, hc_eq]
          have hm := (div_le_iff₀ hr_pos).mp hdiv
          dsimp [δ₂] at *; linarith
        have hov := hOv₂ (σ₂ θ) ⟨hs_lo, hs_hi⟩ (0, 0) hw0
        simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
        rw [hK, hov, hc₁_ge θ (le_of_lt hθ_gt)]
  have hc₂_Ksum : ∀ θ ∈ J₂,
      K_sum.curve θ = slide2BetaBox r_tube (-(c₂ θ).1, (-(c₂ θ).2, 0)) := by
    intro θ hθ
    by_cases h1 : θ ≤ 3 * Real.pi / 2
    · have hθ_Q3 : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith [hθ.1], h1⟩
      have hK : K_sum.curve θ = slide2Tau2 r_tube (σ₂ θ, (1 / 4, 0)) := by
        rw [← hT_sum.2.2.1 θ, hBr3 θ hθ_Q3]
        norm_num
      let s : ℝ := σ₂ θ - 2 * Real.pi
      have hc := hc₂_left θ ⟨hθ.1, h1⟩
      have hc_eq : (c₂ θ).1 = s / δ₂ := by rw [hc₂_le θ h1]
      have hs_lo : -(3 / 2) * δ₂ ≤ s := by
        have hdiv : -(3 / 2 : ℝ) ≤ s / δ₂ := by linarith [hc.1.1, hκ_le, hc_eq]
        exact (le_div_iff₀ hr_pos).mp hdiv
      have hs_hi : s ≤ (3 / 2) * δ₂ := by
        have hdiv : s / δ₂ ≤ (3 / 2 : ℝ) := by linarith [hc.1.2, hc_eq]
        exact (div_le_iff₀ hr_pos).mp hdiv
      have hPer : slide2Tau2 r_tube (σ₂ θ, (1 / 4, 0)) = slide2Tau2 r_tube (s, (1 / 4, 0)) := by
        have hp := hT₂.2.1 s (1 / 4, 0)
        have hs_add : s + 2 * Real.pi = σ₂ θ := by dsimp [s]; ring
        rw [hs_add] at hp
        exact hp
      have hov := hOv₂ s ⟨hs_lo, hs_hi⟩ (0, 0) hw0
      simp only [one_mul, mul_zero, add_zero, sub_zero] at hov
      rw [hK, hPer, hov, hc₂_le θ h1]
      congr 1
      ext
      · dsimp [s, δ₂]; ring
      · norm_num
      · rfl
    · by_cases h2 : θ ≤ 2 * Real.pi
      · have hθ_Q4 : θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi) := ⟨by linarith, h2⟩
        rw [← hT_sum.2.2.1 θ, hBr4 θ hθ_Q4, hc₂_mid θ hθ_Q4]
        simp only [mul_zero, zero_mul, sub_zero, add_zero, neg_neg]
      · have hθ_gt : 2 * Real.pi < θ := not_le.mp h2
        let u : ℝ := θ - 2 * Real.pi
        have hu_Q1 : u ∈ Set.Icc 0 (Real.pi / 2) := ⟨by dsimp [u]; linarith,
          by dsimp [u]; linarith [hθ.2]⟩
        have hPerK : K_sum.curve θ = K_sum.curve u := by
          have hp := K_sum.periodic u
          have hu_add : u + 2 * Real.pi = θ := by dsimp [u]; ring
          rw [hu_add] at hp
          exact hp
        have hK : K_sum.curve u = τ₁ (σ₁ u, (0, 0)) := by
          rw [← hT_sum.2.2.1 u, hBr1 u hu_Q1]
          norm_num
        have hc := hc₂_right θ ⟨le_of_lt hθ_gt, hθ.2⟩
        have hc_eq : (c₂ θ).1 = -σ₁ u / δ₁ := by rw [hc₂_ge θ (le_of_lt hθ_gt)]
        have hs_hi : σ₁ u ≤ (3 / 2) * δ₁ := by
          have hdiv : -(3 / 2 : ℝ) ≤ -σ₁ u / δ₁ := by linarith [hc.1.1, hκ_le, hc_eq]
          have hm := (le_div_iff₀ hδ₁_pos).mp hdiv
          linarith
        have hs_lo : -(3 / 2) * δ₁ ≤ σ₁ u := by
          have hdiv : -σ₁ u / δ₁ ≤ (3 / 2 : ℝ) := by linarith [hc.1.2, hc_eq]
          have hm := (div_le_iff₀ hδ₁_pos).mp hdiv
          linarith
        have hov := hOv₁ (σ₁ u) ⟨hs_lo, hs_hi⟩ (0, 0) hw0
        simp only [mul_zero, add_zero] at hov
        rw [hPerK, hK, hov, hc₂_ge θ (le_of_lt hθ_gt)]
        congr 1
        ext
        · dsimp [u]; ring
        · norm_num
        · rfl
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hProj0_sm : ContDiff ℝ (⊤ : ℕ∞) (fun P : R3 => P 0) :=
    (inscribedProjR3 0).contDiff
  have hProj1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun P : R3 => P 1) :=
    (inscribedProjR3 1).contDiff
  let F_bot : R3 → ℝ × ℝ := fun P =>
    (-(4 / (3 * r_tube)) * P 1, -3 / 4 + (P 0 - 11 / 16) / (8 * r_tube))
  have hF_bot_sm : ContDiff ℝ (⊤ : ℕ∞) F_bot :=
    (contDiff_const.mul hProj1_sm).prodMk
      (contDiff_const.add ((hProj0_sm.sub contDiff_const).div_const (8 * r_tube)))
  have hF_bot_inv : ∀ u v : ℝ, v ≤ -5 / 8 →
      F_bot (slide2BetaBox r_tube (u, (v, 0))) = (u, v) := by
    intro u v hv
    have hc1 : slide2ChiInt (16 * v + 10) = 0 := hChi0 (16 * v + 10) (by linarith)
    have hc2 : slide2ChiInt (v + 1 / 2) = 0 := hChi0 (v + 1 / 2) (by linarith)
    have hP0 : (slide2BetaBox r_tube (u, (v, 0))) 0 =
        (11 / 16 : ℝ) + 8 * r_tube * (v + 3 / 4) := by
      unfold slide2BetaBox
      dsimp only
      rw [hMk0, hc1, hc2]
      ring
    have hP1 : (slide2BetaBox r_tube (u, (v, 0))) 1 = -(3 / 4 : ℝ) * r_tube * u := by
      unfold slide2BetaBox
      dsimp only
      rw [hMk1, hc1]
      ring
    dsimp only [F_bot]
    rw [hP0, hP1]
    ext
    · field_simp [ne_of_gt hr_pos]
    · field_simp [ne_of_gt hr_pos]; ring
  let F_top : R3 → ℝ × ℝ := fun P =>
    (-(1 / r_tube) * Real.arctan (P 1 / P 0),
      1 - (3 / 4 - Real.sqrt ((P 0) ^ 2 + (P 1) ^ 2)) / (8 * r_tube))
  have hF_top_sm : ∀ P : R3, 0 < P 0 → ContDiffAt ℝ (⊤ : ℕ∞) F_top P := by
    intro P hP0
    have hp0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun Q : R3 => Q 0) P := hProj0_sm.contDiffAt
    have hp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun Q : R3 => Q 1) P := hProj1_sm.contDiffAt
    have hquot : ContDiffAt ℝ (⊤ : ℕ∞) (fun Q : R3 => Q 1 / Q 0) P :=
      hp1.div hp0 (ne_of_gt hP0)
    have hatan : ContDiffAt ℝ (⊤ : ℕ∞) (fun Q : R3 => Real.arctan (Q 1 / Q 0)) P :=
      Real.contDiff_arctan.contDiffAt.comp P hquot
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun Q : R3 => -(1 / r_tube) * Real.arctan (Q 1 / Q 0)) P :=
      contDiff_const.contDiffAt.mul hatan
    have hsq_pos : 0 < (P 0) ^ 2 + (P 1) ^ 2 := by positivity
    have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun Q : R3 => (Q 0) ^ 2 + (Q 1) ^ 2) P :=
      (hp0.pow 2).add (hp1.pow 2)
    have hrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun Q : R3 => Real.sqrt ((Q 0) ^ 2 + (Q 1) ^ 2)) P :=
      hsq.sqrt (ne_of_gt hsq_pos)
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun Q : R3 => 1 - (3 / 4 - Real.sqrt ((Q 0) ^ 2 + (Q 1) ^ 2)) / (8 * r_tube)) P :=
      contDiff_const.contDiffAt.sub
        ((contDiff_const.contDiffAt.sub hrt).div_const (8 * r_tube))
    exact hc1.prodMk hc2
  have hF_top_inv : ∀ u v : ℝ, -2 < u → u < 2 → 1 / 2 ≤ v →
      0 < (slide2BetaBox r_tube (u, (v, 0))) 0 ∧
      F_top (slide2BetaBox r_tube (u, (v, 0))) = (u, v) := by
    intro u v hu_lo hu_hi hv
    have hc1 : slide2ChiInt (16 * v + 10) = 1 := hChi1 (16 * v + 10) (by linarith)
    have hc2 : slide2ChiInt (v + 1 / 2) = 1 := hChi1 (v + 1 / 2) (by linarith)
    let R₂ : ℝ := (3 / 4 : ℝ) - 8 * r_tube * (1 - v)
    have hR₂_pos : 0 < R₂ := by
      dsimp [R₂]
      nlinarith [hr_pos, hr_le]
    have hP0 : (slide2BetaBox r_tube (u, (v, 0))) 0 = R₂ * Real.cos (r_tube * u) := by
      unfold slide2BetaBox
      dsimp only
      rw [hMk0, hc1, hc2]
      dsimp [R₂]
      ring
    have hP1 : (slide2BetaBox r_tube (u, (v, 0))) 1 = -R₂ * Real.sin (r_tube * u) := by
      unfold slide2BetaBox
      dsimp only
      rw [hMk1, hc1, hc2]
      dsimp [R₂]
      ring
    have hru_lo : -(Real.pi / 2) < r_tube * u := by nlinarith [hr_pos, hr_le, hpi_gt3]
    have hru_hi : r_tube * u < Real.pi / 2 := by nlinarith [hr_pos, hr_le, hpi_gt3]
    have hcos_pos : 0 < Real.cos (r_tube * u) :=
      Real.cos_pos_of_mem_Ioo ⟨hru_lo, hru_hi⟩
    have hP0_pos : 0 < (slide2BetaBox r_tube (u, (v, 0))) 0 := by
      rw [hP0]
      exact mul_pos hR₂_pos hcos_pos
    refine ⟨hP0_pos, ?_⟩
    dsimp only [F_top]
    rw [hP0, hP1]
    have hdiv_tan : (-R₂ * Real.sin (r_tube * u)) / (R₂ * Real.cos (r_tube * u)) =
        Real.tan (-(r_tube * u)) := by
      rw [Real.tan_neg, Real.tan_eq_sin_div_cos]
      field_simp [ne_of_gt hR₂_pos, ne_of_gt hcos_pos]
    have hsq_eq : (R₂ * Real.cos (r_tube * u)) ^ 2 + (-R₂ * Real.sin (r_tube * u)) ^ 2 =
        R₂ ^ 2 := by
      calc (R₂ * Real.cos (r_tube * u)) ^ 2 + (-R₂ * Real.sin (r_tube * u)) ^ 2
          = R₂ ^ 2 * (Real.cos (r_tube * u) ^ 2 + Real.sin (r_tube * u) ^ 2) := by ring
        _ = R₂ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = R₂ ^ 2 := mul_one _
    rw [hdiv_tan, Real.arctan_tan (by linarith) (by linarith), hsq_eq,
      Real.sqrt_sq (le_of_lt hR₂_pos)]
    dsimp [R₂]
    ext
    · field_simp [ne_of_gt hr_pos]
    · field_simp [ne_of_gt hr_pos]; ring
  
  have hc₁_at : ∀ θ₀ ∈ J₁, ContDiffAt ℝ (⊤ : ℕ∞) c₁ θ₀ := by
    intro θ₀ hθ₀
    by_cases h1 : θ₀ < Real.pi / 2
    · have hsm : ContDiff ℝ (⊤ : ℕ∞)
          (fun θ => ((σ₁ θ - 2 * Real.pi) / δ₁, (-3 / 4 : ℝ))) :=
        ((hσ₁_smooth.sub contDiff_const).div_const δ₁).prodMk contDiff_const
      refine hsm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h1] with θ hθ
      exact hc₁_le θ (le_of_lt hθ)
    · by_cases h1_eq : θ₀ = Real.pi / 2
      · rw [h1_eq]
        let U : Set ℝ := J₁ ∩ {θ | (c₁ θ).2 < -5 / 8}
        have hU_open : IsOpen U :=
          isOpen_Ioo.inter (isOpen_lt (continuous_snd.comp hc₁_cont) continuous_const)
        have hmem : Real.pi / 2 ∈ U := by
          refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          change (c₁ (Real.pi / 2)).2 < -5 / 8
          rw [hc₁_mid (Real.pi / 2) ⟨le_rfl, by linarith⟩, hγ₁_b]
          norm_num
        refine (hF_bot_sm.comp K_sum.smooth).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hU_open.mem_nhds hmem] with θ ⟨hθJ, hθv⟩
        change c₁ θ = F_bot (K_sum.curve θ)
        rw [hc₁_Ksum θ hθJ, hF_bot_inv (c₁ θ).1 (c₁ θ).2 (le_of_lt hθv)]
      · have h1_gt : Real.pi / 2 < θ₀ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1_eq)
        by_cases h2 : θ₀ < Real.pi
        · refine hγ₁_smooth.contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds h1_gt h2] with θ hθ
          exact hc₁_mid θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
        · by_cases h2_eq : θ₀ = Real.pi
          · rw [h2_eq]
            let U : Set ℝ :=
              J₁ ∩ ({θ | -2 < (c₁ θ).1} ∩ ({θ | (c₁ θ).1 < 2} ∩ {θ | 1 / 2 < (c₁ θ).2}))
            have hU_open : IsOpen U :=
              isOpen_Ioo.inter
                ((isOpen_lt continuous_const (continuous_fst.comp hc₁_cont)).inter
                  ((isOpen_lt (continuous_fst.comp hc₁_cont) continuous_const).inter
                    (isOpen_lt continuous_const (continuous_snd.comp hc₁_cont))))
            have hc_pi : c₁ Real.pi = (-1, 3 / 4) := by
              rw [hc₁_mid Real.pi ⟨by linarith, le_rfl⟩, hγ₁_c]
            have hmem : Real.pi ∈ U :=
              ⟨⟨by linarith, by linarith⟩,
                by change -2 < (c₁ Real.pi).1; rw [hc_pi]; norm_num,
                by change (c₁ Real.pi).1 < 2; rw [hc_pi]; norm_num,
                by change 1 / 2 < (c₁ Real.pi).2; rw [hc_pi]; norm_num⟩
            have hP0_pi : 0 < (K_sum.curve Real.pi) 0 := by
              rw [hc₁_Ksum Real.pi hmem.1, hc_pi]
              exact (hF_top_inv (-1) (3 / 4) (by norm_num) (by norm_num) (by norm_num)).1
            have hComp_sm : ContDiffAt ℝ (⊤ : ℕ∞) (F_top ∘ K_sum.curve) Real.pi :=
              (hF_top_sm (K_sum.curve Real.pi) hP0_pi).comp Real.pi K_sum.smooth.contDiffAt
            refine hComp_sm.congr_of_eventuallyEq ?_
            filter_upwards [hU_open.mem_nhds hmem] with θ ⟨hθJ, hu1, hu2, hv⟩
            change c₁ θ = F_top (K_sum.curve θ)
            rw [hc₁_Ksum θ hθJ, (hF_top_inv (c₁ θ).1 (c₁ θ).2 hu1 hu2 (le_of_lt hv)).2]
          · have h2_gt : Real.pi < θ₀ := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2_eq)
            have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => (-σ₂ θ / δ₂, (3 / 4 : ℝ))) :=
              (hσ₂_smooth.neg.div_const δ₂).prodMk contDiff_const
            refine hsm.contDiffAt.congr_of_eventuallyEq ?_
            filter_upwards [Ioi_mem_nhds h2_gt] with θ hθ
            exact hc₁_ge θ (le_of_lt hθ)
  have hc₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₁ J₁ :=
    fun θ₀ hθ₀ => (hc₁_at θ₀ hθ₀).contDiffWithinAt
  have hc₂_at : ∀ θ₀ ∈ J₂, ContDiffAt ℝ (⊤ : ℕ∞) c₂ θ₀ := by
    intro θ₀ hθ₀
    by_cases h1 : θ₀ < 3 * Real.pi / 2
    · have hsm : ContDiff ℝ (⊤ : ℕ∞)
          (fun θ => ((σ₂ θ - 2 * Real.pi) / δ₂, (-3 / 4 : ℝ))) :=
        ((hσ₂_smooth.sub contDiff_const).div_const δ₂).prodMk contDiff_const
      refine hsm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h1] with θ hθ
      exact hc₂_le θ (le_of_lt hθ)
    · by_cases h1_eq : θ₀ = 3 * Real.pi / 2
      · rw [h1_eq]
        let U : Set ℝ :=
          J₂ ∩ ({θ | -2 < -(c₂ θ).1} ∩ ({θ | -(c₂ θ).1 < 2} ∩ {θ | 1 / 2 < -(c₂ θ).2}))
        have hU_open : IsOpen U :=
          isOpen_Ioo.inter
            ((isOpen_lt continuous_const (continuous_fst.comp hc₂_cont).neg).inter
              ((isOpen_lt (continuous_fst.comp hc₂_cont).neg continuous_const).inter
                (isOpen_lt continuous_const (continuous_snd.comp hc₂_cont).neg)))
        have hc_d : c₂ (3 * Real.pi / 2) = (-1, -3 / 4) := by
          rw [hc₂_mid (3 * Real.pi / 2) ⟨le_rfl, by linarith⟩, hγ₂_d]
          norm_num
        have hmem : 3 * Real.pi / 2 ∈ U :=
          ⟨⟨by linarith, by linarith⟩,
            by change -2 < -(c₂ (3 * Real.pi / 2)).1; rw [hc_d]; norm_num,
            by change -(c₂ (3 * Real.pi / 2)).1 < 2; rw [hc_d]; norm_num,
            by change 1 / 2 < -(c₂ (3 * Real.pi / 2)).2; rw [hc_d]; norm_num⟩
        have hP0_d : 0 < (K_sum.curve (3 * Real.pi / 2)) 0 := by
          rw [hc₂_Ksum (3 * Real.pi / 2) hmem.1, hc_d]
          norm_num
          exact (hF_top_inv 1 (3 / 4) (by norm_num) (by norm_num) (by norm_num)).1
        have hComp_sm : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun θ => -(F_top (K_sum.curve θ))) (3 * Real.pi / 2) :=
          ((hF_top_sm (K_sum.curve (3 * Real.pi / 2)) hP0_d).comp
            (3 * Real.pi / 2) K_sum.smooth.contDiffAt).neg
        refine hComp_sm.congr_of_eventuallyEq ?_
        filter_upwards [hU_open.mem_nhds hmem] with θ ⟨hθJ, hu1, hu2, hv⟩
        change c₂ θ = -(F_top (K_sum.curve θ))
        rw [hc₂_Ksum θ hθJ, (hF_top_inv (-(c₂ θ).1) (-(c₂ θ).2) hu1 hu2 (le_of_lt hv)).2]
        exact (neg_neg (c₂ θ)).symm
      · have h1_gt : 3 * Real.pi / 2 < θ₀ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1_eq)
        by_cases h2 : θ₀ < 2 * Real.pi
        · refine hγ₂_smooth.neg.contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds h1_gt h2] with θ hθ
          exact hc₂_mid_neg θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
        · by_cases h2_eq : θ₀ = 2 * Real.pi
          · rw [h2_eq]
            let U : Set ℝ := J₂ ∩ {θ | -(c₂ θ).2 < -5 / 8}
            have hU_open : IsOpen U :=
              isOpen_Ioo.inter (isOpen_lt (continuous_snd.comp hc₂_cont).neg continuous_const)
            have hc_2pi : c₂ (2 * Real.pi) = (-1, 3 / 4) := by
              rw [hc₂_mid (2 * Real.pi) ⟨by linarith, le_rfl⟩, hγ₂_2pi]
              norm_num
            have hmem : 2 * Real.pi ∈ U :=
              ⟨⟨by linarith, by linarith⟩,
                by change -(c₂ (2 * Real.pi)).2 < -5 / 8; rw [hc_2pi]; norm_num⟩
            refine (hF_bot_sm.comp K_sum.smooth).neg.contDiffAt.congr_of_eventuallyEq ?_
            filter_upwards [hU_open.mem_nhds hmem] with θ ⟨hθJ, hθv⟩
            change c₂ θ = -(F_bot (K_sum.curve θ))
            rw [hc₂_Ksum θ hθJ, hF_bot_inv (-(c₂ θ).1) (-(c₂ θ).2) (le_of_lt hθv)]
            exact (neg_neg (c₂ θ)).symm
          · have h2_gt : 2 * Real.pi < θ₀ := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2_eq)
            have hsm : ContDiff ℝ (⊤ : ℕ∞)
                (fun θ => (-σ₁ (θ - 2 * Real.pi) / δ₁, (3 / 4 : ℝ))) :=
              ((hσ₁_smooth.comp (contDiff_id.sub contDiff_const)).neg.div_const δ₁).prodMk
                contDiff_const
            refine hsm.contDiffAt.congr_of_eventuallyEq ?_
            filter_upwards [Ioi_mem_nhds h2_gt] with θ hθ
            exact hc₂_ge θ (le_of_lt hθ)
  have hc₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₂ J₂ :=
    fun θ₀ hθ₀ => (hc₂_at θ₀ hθ₀).contDiffWithinAt
  
  have hc₁_star : ∀ θ ∈ J₁,
      0 < (c₁ θ).1 + 1 + κ ∧
      0 < ((c₁ θ).1 + 1 + κ) * (deriv c₁ θ).2 - (c₁ θ).2 * (deriv c₁ θ).1 := by
    intro θ hθ
    have hdu : 0 < (c₁ θ).1 + 1 + κ := by
      by_cases hL : θ ≤ Real.pi / 2
      · have hc := (hc₁_left θ ⟨hθ.1, hL⟩).1.1
        linarith
      · by_cases hR : Real.pi ≤ θ
        · have hc := (hc₁_right θ ⟨hR, hθ.2⟩).1.1
          linarith
        · rw [hc₁_mid θ ⟨by linarith, by linarith⟩]
          have hb := (hγ₁_box θ ⟨by linarith, by linarith⟩).1.1
          linarith
    refine ⟨hdu, ?_⟩
    by_cases hL : θ < Real.pi / 2
    · have hEv : c₁ =ᶠ[nhds θ] fun x => ((σ₁ x - 2 * Real.pi) / δ₁, (-3 / 4 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hL] with x hx
        exact hc₁_le x (le_of_lt hx)
      have hσ_diff : DifferentiableAt ℝ σ₁ θ :=
        (hσ₁_smooth.differentiable (by decide)).differentiableAt
      have hHd : HasDerivAt (fun x => ((σ₁ x - 2 * Real.pi) / δ₁, (-3 / 4 : ℝ)))
          (deriv σ₁ θ / δ₁, 0) θ :=
        ((hσ_diff.hasDerivAt.sub_const (2 * Real.pi)).div_const δ₁).prodMk
          (hasDerivAt_const θ (-3 / 4))
      rw [hEv.deriv_eq, hHd.deriv, hc₁_le θ (le_of_lt hL)]
      have hpos : 0 < deriv σ₁ θ := hσ₁_deriv θ ⟨by linarith [hθ.1], le_of_lt hL⟩
      have hdiv : 0 < deriv σ₁ θ / δ₁ := div_pos hpos hδ₁_pos
      dsimp only
      linarith
    · by_cases hR : Real.pi < θ
      · have hEv : c₁ =ᶠ[nhds θ] fun x => (-σ₂ x / δ₂, (3 / 4 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hR] with x hx
          exact hc₁_ge x (le_of_lt hx)
        have hσ_diff : DifferentiableAt ℝ σ₂ θ :=
          (hσ₂_smooth.differentiable (by decide)).differentiableAt
        have hHd : HasDerivAt (fun x => (-σ₂ x / δ₂, (3 / 4 : ℝ)))
            (-deriv σ₂ θ / δ₂, 0) θ :=
          (hσ_diff.hasDerivAt.neg.div_const δ₂).prodMk (hasDerivAt_const θ (3 / 4))
        rw [hEv.deriv_eq, hHd.deriv, hc₁_ge θ (le_of_lt hR)]
        have hpos : 0 < deriv σ₂ θ := hσ₂_deriv θ ⟨le_of_lt hR, by linarith [hθ.2]⟩
        have hdiv : 0 < deriv σ₂ θ / δ₂ := div_pos hpos hr_pos
        have hneg_eq : (-deriv σ₂ θ) / δ₂ = -(deriv σ₂ θ / δ₂) := neg_div _ _
        dsimp only
        rw [hneg_eq]
        linarith
      · have hθ_mid : θ ∈ I₁ := ⟨not_lt.mp hL, not_lt.mp hR⟩
        have hc_diff : DifferentiableAt ℝ c₁ θ := (hc₁_at θ hθ).differentiableAt (by decide)
        have hγ_diff : DifferentiableAt ℝ γ₁ θ :=
          (hγ₁_smooth.differentiable (by decide)).differentiableAt
        have hd1 : HasDerivWithinAt γ₁ (deriv c₁ θ) I₁ θ :=
          hc_diff.hasDerivAt.hasDerivWithinAt.congr
            (fun x hx => (hc₁_mid x hx).symm) (hc₁_mid θ hθ_mid).symm
        have hd2 : HasDerivWithinAt γ₁ (deriv γ₁ θ) I₁ θ :=
          hγ_diff.hasDerivAt.hasDerivWithinAt
        have hderiv_eq : deriv c₁ θ = deriv γ₁ θ :=
          (uniqueDiffOn_Icc (by linarith : Real.pi / 2 < Real.pi) θ hθ_mid).eq_deriv _ hd1 hd2
        rw [hc₁_mid θ hθ_mid, hderiv_eq]
        have hmin1 : m₁ ≤ f_star1 θ := hm1_min θ hθ_mid
        have hmax1 : |(deriv γ₁ θ).2| ≤ M₁ := hM1_max θ hθ_mid
        have hlo_v : -M_v ≤ (deriv γ₁ θ).2 := by
          have h1 := neg_abs_le ((deriv γ₁ θ).2)
          have h2 : M₁ ≤ M_v := by dsimp [M_v]; linarith [le_max_left M₁ M₂]
          linarith
        have hexp : ((γ₁ θ).1 + 1 + κ) * (deriv γ₁ θ).2 - (γ₁ θ).2 * (deriv γ₁ θ).1 =
            f_star1 θ + κ * (deriv γ₁ θ).2 := by
          dsimp [f_star1]
          ring
        rw [hexp]
        nlinarith [hm_star_pos, hm_star_le1, hmin1, hlo_v, hκ_pos, hκ_Mv]
  have hc₂_star : ∀ θ ∈ J₂,
      0 < (c₂ θ).1 + 1 + κ ∧
      0 < ((c₂ θ).1 + 1 + κ) * (deriv c₂ θ).2 - (c₂ θ).2 * (deriv c₂ θ).1 := by
    intro θ hθ
    have hdu : 0 < (c₂ θ).1 + 1 + κ := by
      by_cases hL : θ ≤ 3 * Real.pi / 2
      · have hc := (hc₂_left θ ⟨hθ.1, hL⟩).1.1
        linarith
      · by_cases hR : 2 * Real.pi ≤ θ
        · have hc := (hc₂_right θ ⟨hR, hθ.2⟩).1.1
          linarith
        · rw [hc₂_mid θ ⟨by linarith, by linarith⟩]
          have hb := (hγ₂_box θ ⟨by linarith, by linarith⟩).1.2
          dsimp only
          linarith
    refine ⟨hdu, ?_⟩
    by_cases hL : θ < 3 * Real.pi / 2
    · have hEv : c₂ =ᶠ[nhds θ] fun x => ((σ₂ x - 2 * Real.pi) / δ₂, (-3 / 4 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hL] with x hx
        exact hc₂_le x (le_of_lt hx)
      have hσ_diff : DifferentiableAt ℝ σ₂ θ :=
        (hσ₂_smooth.differentiable (by decide)).differentiableAt
      have hHd : HasDerivAt (fun x => ((σ₂ x - 2 * Real.pi) / δ₂, (-3 / 4 : ℝ)))
          (deriv σ₂ θ / δ₂, 0) θ :=
        ((hσ_diff.hasDerivAt.sub_const (2 * Real.pi)).div_const δ₂).prodMk
          (hasDerivAt_const θ (-3 / 4))
      rw [hEv.deriv_eq, hHd.deriv, hc₂_le θ (le_of_lt hL)]
      have hpos : 0 < deriv σ₂ θ := hσ₂_deriv θ ⟨by linarith [hθ.1], le_of_lt hL⟩
      have hdiv : 0 < deriv σ₂ θ / δ₂ := div_pos hpos hr_pos
      dsimp only
      linarith
    · by_cases hR : 2 * Real.pi < θ
      · have hEv : c₂ =ᶠ[nhds θ] fun x => (-σ₁ (x - 2 * Real.pi) / δ₁, (3 / 4 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hR] with x hx
          exact hc₂_ge x (le_of_lt hx)
        have hσ_diff : DifferentiableAt ℝ σ₁ (θ - 2 * Real.pi) :=
          (hσ₁_smooth.differentiable (by decide)).differentiableAt
        have hShift : HasDerivAt (fun x : ℝ => x - 2 * Real.pi) 1 θ := by
          simpa using (hasDerivAt_id θ).sub_const (2 * Real.pi)
        have hComp : HasDerivAt (fun x => σ₁ (x - 2 * Real.pi))
            (deriv σ₁ (θ - 2 * Real.pi)) θ := by
          have h0 : HasDerivAt (σ₁ ∘ fun x : ℝ => x - 2 * Real.pi)
              (deriv σ₁ (θ - 2 * Real.pi) * 1) θ :=
            HasDerivAt.comp θ hσ_diff.hasDerivAt hShift
          rw [mul_one] at h0
          exact h0
        have hHd : HasDerivAt (fun x => (-σ₁ (x - 2 * Real.pi) / δ₁, (3 / 4 : ℝ)))
            (-deriv σ₁ (θ - 2 * Real.pi) / δ₁, 0) θ :=
          (hComp.neg.div_const δ₁).prodMk (hasDerivAt_const θ (3 / 4))
        rw [hEv.deriv_eq, hHd.deriv, hc₂_ge θ (le_of_lt hR)]
        have hpos : 0 < deriv σ₁ (θ - 2 * Real.pi) :=
          hσ₁_deriv (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩
        have hdiv : 0 < deriv σ₁ (θ - 2 * Real.pi) / δ₁ := div_pos hpos hδ₁_pos
        have hneg_eq : (-deriv σ₁ (θ - 2 * Real.pi)) / δ₁ =
            -(deriv σ₁ (θ - 2 * Real.pi) / δ₁) := neg_div _ _
        dsimp only
        rw [hneg_eq]
        linarith
      · have hθ_mid : θ ∈ I₂ := ⟨not_lt.mp hL, not_lt.mp hR⟩
        have hc_diff : DifferentiableAt ℝ c₂ θ := (hc₂_at θ hθ).differentiableAt (by decide)
        have hγ_diff : DifferentiableAt ℝ γ₂ θ :=
          (hγ₂_smooth.differentiable (by decide)).differentiableAt
        have hd1 : HasDerivWithinAt (fun x => -(γ₂ x)) (deriv c₂ θ) I₂ θ :=
          hc_diff.hasDerivAt.hasDerivWithinAt.congr
            (fun x hx => (hc₂_mid_neg x hx).symm) (hc₂_mid_neg θ hθ_mid).symm
        have hd2 : HasDerivWithinAt (fun x => -(γ₂ x)) (-deriv γ₂ θ) I₂ θ :=
          hγ_diff.hasDerivAt.neg.hasDerivWithinAt
        have hderiv_eq : deriv c₂ θ = -deriv γ₂ θ :=
          (uniqueDiffOn_Icc (by linarith : 3 * Real.pi / 2 < 2 * Real.pi) θ hθ_mid).eq_deriv
            _ hd1 hd2
        rw [hc₂_mid_neg θ hθ_mid, hderiv_eq]
        have hmin2 : m₂ ≤ f_star2 θ := hm2_min θ hθ_mid
        have hmax2 : |(deriv γ₂ θ).2| ≤ M₂ := hM2_max θ hθ_mid
        have hhi_v : (deriv γ₂ θ).2 ≤ M_v := by
          have h1 := le_abs_self ((deriv γ₂ θ).2)
          have h2 : M₂ ≤ M_v := by dsimp [M_v]; linarith [le_max_right M₁ M₂]
          linarith
        have hexp : ((-(γ₂ θ)).1 + 1 + κ) * (-deriv γ₂ θ).2 -
            (-(γ₂ θ)).2 * (-deriv γ₂ θ).1 = f_star2 θ - κ * (deriv γ₂ θ).2 := by
          change (-(γ₂ θ).1 + 1 + κ) * (-(deriv γ₂ θ).2) -
            (-(γ₂ θ).2) * (-(deriv γ₂ θ).1) = f_star2 θ - κ * (deriv γ₂ θ).2
          dsimp [f_star2]
          ring
        rw [hexp]
        nlinarith [hm_star_pos, hm_star_le2, hmin2, hhi_v, hκ_pos, hκ_Mv]
  exact ⟨κ, η, c₁, c₂, hκ_mem, hη_mem, hc₁_sm, hc₂_sm, hc₁_Ksum, hc₂_Ksum,
    hc₁_left, hc₁_mid, hc₁_right, hc₂_left, hc₂_mid, hc₂_right, hc₁_star, hc₂_star⟩


theorem planar_shifted_polar_uturn_homotopy (hUStd : ContDiff ℝ (⊤ : ℕ∞) slide2UStd ∧
      ContDiff ℝ (⊤ : ℕ∞) slide2VStd ∧
      (∀ s : ℝ, s ≤ -1 / 2 → slide2UStd s = -1 / 2 + s / 2 ∧ slide2VStd s = -3 / 4) ∧
      (∀ s : ℝ, 1 / 2 ≤ s → slide2UStd s = -1 / 2 - s / 2 ∧ slide2VStd s = 3 / 4) ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        slide2UStd s ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        slide2VStd s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)))
    (κ η θ_L θ_R : ℝ) (Ψ_inv : ℝ → ℝ) (c : ℝ → ℝ × ℝ)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 8))
    (hη : 0 < η)
    (hθ : θ_L < θ_R)
    (hPolarInv :
      let Φ_std : ℝ → ℝ := fun s => Real.arctan (slide2VStd s / (slide2UStd s + 1 + κ))
      let a_κ : ℝ := -1 - (3 / 2) * κ
      let b_κ : ℝ := 1 + (3 / 2) * κ
      (∀ s ∈ Set.Icc a_κ b_κ, 0 < slide2UStd s + 1 + κ) ∧
      StrictMonoOn Φ_std (Set.Icc a_κ b_κ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inv (Set.Ioo (Φ_std a_κ) (Φ_std b_κ)) ∧
      (∀ s ∈ Set.Ioo a_κ b_κ, Ψ_inv (Φ_std s) = s) ∧
      (∀ y ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ),
        Ψ_inv y ∈ Set.Ioo a_κ b_κ ∧ Φ_std (Ψ_inv y) = y))
    (hc_smooth : ContDiffOn ℝ (⊤ : ℕ∞) c (Set.Ioo (θ_L - 2 * η) (θ_R + 2 * η)))
    (hc_left : ∀ θ ∈ Set.Ioc (θ_L - 2 * η) θ_L,
      (c θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c θ).2 = -3 / 4)
    (hc_L : c θ_L = (-1, -3 / 4))
    (hc_mid : ∀ θ ∈ Set.Ioo θ_L θ_R,
      (c θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (c θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4))
    (hc_R : c θ_R = (-1, 3 / 4))
    (hc_right : ∀ θ ∈ Set.Ico θ_R (θ_R + 2 * η),
      (c θ).1 ∈ Set.Icc (-1 - κ / 2) (-1) ∧ (c θ).2 = 3 / 4)
    (hc_star : ∀ θ ∈ Set.Ioo (θ_L - 2 * η) (θ_R + 2 * η),
      0 < (c θ).1 + 1 + κ ∧
      0 < ((c θ).1 + 1 + κ) * (deriv c θ).2 - (c θ).2 * (deriv c θ).1) :
    ∃ H : ℝ → ℝ → ℝ × ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry H)
        (Set.prod Set.univ (Set.Ioo (θ_L - 2 * η) (θ_R + 2 * η))) ∧
      (∀ t : ℝ, ∀ θ ∈ Set.Ioc (θ_L - 2 * η) θ_L ∪ Set.Ico θ_R (θ_R + 2 * η),
        H t θ = c θ) ∧
      (∀ θ ∈ Set.Icc θ_L θ_R, H 0 θ = c θ) ∧
      (H 1) '' Set.Icc θ_L θ_R =
        (fun s => (slide2UStd s, slide2VStd s)) '' Set.Icc (-1 : ℝ) 1 ∧
      (∀ t : ℝ, ∀ θ ∈ Set.Ioo θ_L θ_R,
        (H t θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (H t θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      (∀ t : ℝ, Set.InjOn (H t) (Set.Icc θ_L θ_R)) ∧
      (∀ t : ℝ, ∀ θ ∈ Set.Ioo (θ_L - 2 * η) (θ_R + 2 * η), deriv (H t) θ ≠ (0, 0)) :=
by
  rcases hUStd with ⟨hU_sm, hV_sm, hUV_left, hUV_right, hUV_mid⟩
  let Φ_std : ℝ → ℝ := fun s => Real.arctan (slide2VStd s / (slide2UStd s + 1 + κ))
  let a_κ : ℝ := -1 - (3 / 2) * κ
  let b_κ : ℝ := 1 + (3 / 2) * κ
  change (∀ s ∈ Set.Icc a_κ b_κ, 0 < slide2UStd s + 1 + κ) ∧
    StrictMonoOn Φ_std (Set.Icc a_κ b_κ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inv (Set.Ioo (Φ_std a_κ) (Φ_std b_κ)) ∧
    (∀ s ∈ Set.Ioo a_κ b_κ, Ψ_inv (Φ_std s) = s) ∧
    (∀ y ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ),
      Ψ_inv y ∈ Set.Ioo a_κ b_κ ∧ Φ_std (Ψ_inv y) = y) at hPolarInv
  rcases hPolarInv with ⟨hΦ_den, hΦ_mono, hΨ_sm, hΨ_left, hΨ_right⟩
  have hκ_pos : 0 < κ := hκ.1
  let I_ext : Set ℝ := Set.Ioo (θ_L - 2 * η) (θ_R + 2 * η)
  let u₁ : ℝ → ℝ := fun θ => (c θ).1 + 1 + κ
  let v₁ : ℝ → ℝ := fun θ => (c θ).2
  let Φ_c : ℝ → ℝ := fun θ => Real.arctan (v₁ θ / u₁ θ)
  have hc1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => (c θ).1) I_ext :=
    contDiff_fst.fun_comp_contDiffOn hc_smooth
  have hc2_sm : ContDiffOn ℝ (⊤ : ℕ∞) v₁ I_ext :=
    contDiff_snd.fun_comp_contDiffOn hc_smooth
  have hu1_sm : ContDiffOn ℝ (⊤ : ℕ∞) u₁ I_ext :=
    (hc1_sm.add contDiffOn_const).add contDiffOn_const
  have hu1_nz : ∀ θ ∈ I_ext, u₁ θ ≠ 0 :=
    fun θ hθ => ne_of_gt (hc_star θ hθ).1
  have hΦ_c_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ_c I_ext :=
    Real.contDiff_arctan.fun_comp_contDiffOn (hc2_sm.fun_div hu1_sm hu1_nz)
  have hΦ_c_cont : ContinuousOn Φ_c I_ext := hΦ_c_sm.continuousOn
  have hc_coord_hd : ∀ θ ∈ I_ext,
      HasDerivAt (fun x => (c x).1) (deriv c θ).1 θ ∧
      HasDerivAt (fun x => (c x).2) (deriv c θ).2 θ := by
    intro θ hθ
    have hc_diff : DifferentiableAt ℝ c θ :=
      (hc_smooth.contDiffAt (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by decide)
    have h1 : HasDerivAt (fun x => (c x).1) (deriv (fun x => (c x).1) θ) θ :=
      hc_diff.fst.hasDerivAt
    have h2 : HasDerivAt (fun x => (c x).2) (deriv (fun x => (c x).2) θ) θ :=
      hc_diff.snd.hasDerivAt
    have hprod : deriv c θ = (deriv (fun x => (c x).1) θ, deriv (fun x => (c x).2) θ) :=
      (h1.prodMk h2).deriv
    have hd1 : deriv (fun x => (c x).1) θ = (deriv c θ).1 := (congrArg Prod.fst hprod).symm
    have hd2 : deriv (fun x => (c x).2) θ = (deriv c θ).2 := (congrArg Prod.snd hprod).symm
    rw [hd1] at h1
    rw [hd2] at h2
    exact ⟨h1, h2⟩
  have hu1_hd : ∀ θ ∈ I_ext, HasDerivAt u₁ (deriv c θ).1 θ := by
    intro θ hθ
    exact ((hc_coord_hd θ hθ).1.add_const 1).add_const κ
  have hv1_hd : ∀ θ ∈ I_ext, HasDerivAt v₁ (deriv c θ).2 θ :=
    fun θ hθ => (hc_coord_hd θ hθ).2
  have hΦ_c_deriv_pos : ∀ θ ∈ I_ext, 0 < deriv Φ_c θ := by
    intro θ hθ
    have hu_pos : 0 < u₁ θ := (hc_star θ hθ).1
    have hcross : 0 < u₁ θ * (deriv c θ).2 - v₁ θ * (deriv c θ).1 := (hc_star θ hθ).2
    have hdiv_hd := (hv1_hd θ hθ).fun_div (hu1_hd θ hθ) (ne_of_gt hu_pos)
    have hΦ_hd : HasDerivAt Φ_c
        (1 / (1 + (v₁ θ / u₁ θ) ^ 2) *
          (((deriv c θ).2 * u₁ θ - v₁ θ * (deriv c θ).1) / u₁ θ ^ 2)) θ :=
      hdiv_hd.arctan
    rw [hΦ_hd.deriv]
    have hnum_pos : 0 < (deriv c θ).2 * u₁ θ - v₁ θ * (deriv c θ).1 := by linarith
    have hden_pos : 0 < u₁ θ ^ 2 := pow_pos hu_pos 2
    have hfac_pos : 0 < 1 / (1 + (v₁ θ / u₁ θ) ^ 2) := by positivity
    exact mul_pos hfac_pos (div_pos hnum_pos hden_pos)
  have hΦ_c_mono : StrictMonoOn Φ_c I_ext := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hΦ_c_cont
    rw [interior_Ioo]
    exact hΦ_c_deriv_pos
  let s : ℝ → ℝ := fun θ => Ψ_inv (Φ_c θ)
  let c_sync : ℝ → ℝ × ℝ := fun θ => (slide2UStd (s θ), slide2VStd (s θ))
  have hm1_mem_Ioo : (-1 : ℝ) ∈ Set.Ioo a_κ b_κ :=
    ⟨by dsimp [a_κ]; linarith, by dsimp [b_κ]; linarith⟩
  have hp1_mem_Ioo : (1 : ℝ) ∈ Set.Ioo a_κ b_κ :=
    ⟨by dsimp [a_κ]; linarith, by dsimp [b_κ]; linarith⟩
  have ha_mem_Icc : a_κ ∈ Set.Icc a_κ b_κ := ⟨le_rfl, by dsimp [a_κ, b_κ]; linarith⟩
  have hb_mem_Icc : b_κ ∈ Set.Icc a_κ b_κ := ⟨by dsimp [a_κ, b_κ]; linarith, le_rfl⟩
  have hLeftCollar : ∀ θ ∈ Set.Ioc (θ_L - 2 * η) θ_L,
      Φ_c θ = Φ_std (2 * (c θ).1 + 1) ∧
      Φ_c θ ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ) ∧
      s θ = 2 * (c θ).1 + 1 ∧
      c_sync θ = c θ := by
    intro θ hθ
    rcases hc_left θ hθ with ⟨⟨hc1_lo, hc1_hi⟩, hc2_eq⟩
    let s_L : ℝ := 2 * (c θ).1 + 1
    have hsL_Ioo : s_L ∈ Set.Ioo a_κ b_κ :=
      ⟨by dsimp [s_L, a_κ]; linarith, by dsimp [s_L, b_κ]; linarith⟩
    have hsL_Icc : s_L ∈ Set.Icc a_κ b_κ := ⟨le_of_lt hsL_Ioo.1, le_of_lt hsL_Ioo.2⟩
    have hsL_le : s_L ≤ -1 / 2 := by dsimp [s_L]; linarith
    rcases hUV_left s_L hsL_le with ⟨hu_eq, hv_eq⟩
    have hu_c : slide2UStd s_L = (c θ).1 := by rw [hu_eq]; dsimp [s_L]; ring
    have hv_c : slide2VStd s_L = (c θ).2 := by rw [hv_eq, hc2_eq]
    have hΦ_eq : Φ_c θ = Φ_std s_L := by
      dsimp [Φ_c, Φ_std, u₁, v₁]
      rw [hu_c, hv_c]
    have hΦ_in : Φ_c θ ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ) := by
      rw [hΦ_eq]
      exact ⟨hΦ_mono ha_mem_Icc hsL_Icc hsL_Ioo.1, hΦ_mono hsL_Icc hb_mem_Icc hsL_Ioo.2⟩
    have hs_eq : s θ = s_L := by
      dsimp [s]
      rw [hΦ_eq]
      exact hΨ_left s_L hsL_Ioo
    have hcsync_eq : c_sync θ = c θ := by
      dsimp [c_sync]
      rw [hs_eq, hu_c, hv_c]
    exact ⟨hΦ_eq, hΦ_in, hs_eq, hcsync_eq⟩
  have hRightCollar : ∀ θ ∈ Set.Ico θ_R (θ_R + 2 * η),
      Φ_c θ = Φ_std (-2 * (c θ).1 - 1) ∧
      Φ_c θ ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ) ∧
      s θ = -2 * (c θ).1 - 1 ∧
      c_sync θ = c θ := by
    intro θ hθ
    rcases hc_right θ hθ with ⟨⟨hc1_lo, hc1_hi⟩, hc2_eq⟩
    let s_R : ℝ := -2 * (c θ).1 - 1
    have hsR_Ioo : s_R ∈ Set.Ioo a_κ b_κ :=
      ⟨by dsimp [s_R, a_κ]; linarith, by dsimp [s_R, b_κ]; linarith⟩
    have hsR_Icc : s_R ∈ Set.Icc a_κ b_κ := ⟨le_of_lt hsR_Ioo.1, le_of_lt hsR_Ioo.2⟩
    have hsR_ge : 1 / 2 ≤ s_R := by dsimp [s_R]; linarith
    rcases hUV_right s_R hsR_ge with ⟨hu_eq, hv_eq⟩
    have hu_c : slide2UStd s_R = (c θ).1 := by rw [hu_eq]; dsimp [s_R]; ring
    have hv_c : slide2VStd s_R = (c θ).2 := by rw [hv_eq, hc2_eq]
    have hΦ_eq : Φ_c θ = Φ_std s_R := by
      dsimp [Φ_c, Φ_std, u₁, v₁]
      rw [hu_c, hv_c]
    have hΦ_in : Φ_c θ ∈ Set.Ioo (Φ_std a_κ) (Φ_std b_κ) := by
      rw [hΦ_eq]
      exact ⟨hΦ_mono ha_mem_Icc hsR_Icc hsR_Ioo.1, hΦ_mono hsR_Icc hb_mem_Icc hsR_Ioo.2⟩
    have hs_eq : s θ = s_R := by
      dsimp [s]
      rw [hΦ_eq]
      exact hΨ_left s_R hsR_Ioo
    have hcsync_eq : c_sync θ = c θ := by
      dsimp [c_sync]
      rw [hs_eq, hu_c, hv_c]
    exact ⟨hΦ_eq, hΦ_in, hs_eq, hcsync_eq⟩
  have hθL_Ioc : θ_L ∈ Set.Ioc (θ_L - 2 * η) θ_L := ⟨by linarith, le_rfl⟩
  have hθR_Ico : θ_R ∈ Set.Ico θ_R (θ_R + 2 * η) := ⟨le_rfl, by linarith⟩
  have hθL_ext : θ_L ∈ I_ext := ⟨by linarith, by linarith⟩
  have hθR_ext : θ_R ∈ I_ext := ⟨by linarith, by linarith⟩
  have hcL_fst : (c θ_L).1 = -1 := by rw [hc_L]
  have hcR_fst : (c θ_R).1 = -1 := by rw [hc_R]
  have hΦ_L : Φ_c θ_L = Φ_std (-1) := by
    have h := (hLeftCollar θ_L hθL_Ioc).1
    have hnum : (2 : ℝ) * -1 + 1 = -1 := by ring
    rw [hcL_fst, hnum] at h
    exact h
  have hs_L_val : s θ_L = -1 := by
    have h := (hLeftCollar θ_L hθL_Ioc).2.2.1
    rw [hcL_fst] at h
    linarith
  have hΦ_R : Φ_c θ_R = Φ_std 1 := by
    have h := (hRightCollar θ_R hθR_Ico).1
    have hnum : (-2 : ℝ) * -1 - 1 = 1 := by ring
    rw [hcR_fst, hnum] at h
    exact h
  have hs_R_val : s θ_R = 1 := by
    have h := (hRightCollar θ_R hθR_Ico).2.2.1
    rw [hcR_fst] at h
    linarith
  have hΦ_maps : Set.MapsTo Φ_c I_ext (Set.Ioo (Φ_std a_κ) (Φ_std b_κ)) := by
    intro θ hθ
    by_cases hL : θ ≤ θ_L
    · exact (hLeftCollar θ ⟨hθ.1, hL⟩).2.1
    · by_cases hR : θ_R ≤ θ
      · exact (hRightCollar θ ⟨hR, hθ.2⟩).2.1
      · have hL' : θ_L < θ := not_le.mp hL
        have hR' : θ < θ_R := not_le.mp hR
        have h1 : Φ_std a_κ < Φ_c θ_L := (hLeftCollar θ_L hθL_Ioc).2.1.1
        have h2 : Φ_c θ_L < Φ_c θ := hΦ_c_mono hθL_ext hθ hL'
        have h3 : Φ_c θ < Φ_c θ_R := hΦ_c_mono hθ hθR_ext hR'
        have h4 : Φ_c θ_R < Φ_std b_κ := (hRightCollar θ_R hθR_Ico).2.1.2
        exact ⟨lt_trans h1 h2, lt_trans h3 h4⟩
  have hs_sm : ContDiffOn ℝ (⊤ : ℕ∞) s I_ext := hΨ_sm.comp hΦ_c_sm hΦ_maps
  have hs_inv : ∀ θ ∈ I_ext, s θ ∈ Set.Ioo a_κ b_κ ∧ Φ_std (s θ) = Φ_c θ :=
    fun θ hθ => hΨ_right (Φ_c θ) (hΦ_maps hθ)
  have hs_mid : ∀ θ ∈ Set.Ioo θ_L θ_R, s θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro θ hθ
    have hθ_ext : θ ∈ I_ext := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rcases hs_inv θ hθ_ext with ⟨hs_ab, hΦ_s⟩
    have hs_Icc_ab : s θ ∈ Set.Icc a_κ b_κ := ⟨le_of_lt hs_ab.1, le_of_lt hs_ab.2⟩
    have hm1_Icc_ab : (-1 : ℝ) ∈ Set.Icc a_κ b_κ :=
      ⟨le_of_lt hm1_mem_Ioo.1, le_of_lt hm1_mem_Ioo.2⟩
    have hp1_Icc_ab : (1 : ℝ) ∈ Set.Icc a_κ b_κ :=
      ⟨le_of_lt hp1_mem_Ioo.1, le_of_lt hp1_mem_Ioo.2⟩
    constructor
    · by_contra hle
      have hle' : s θ ≤ -1 := not_lt.mp hle
      have hmono := hΦ_mono.monotoneOn hs_Icc_ab hm1_Icc_ab hle'
      rw [hΦ_s, ← hΦ_L] at hmono
      have hlt := hΦ_c_mono hθL_ext hθ_ext hθ.1
      linarith
    · by_contra hge
      have hge' : 1 ≤ s θ := not_lt.mp hge
      have hmono := hΦ_mono.monotoneOn hp1_Icc_ab hs_Icc_ab hge'
      rw [hΦ_s, ← hΦ_R] at hmono
      have hlt := hΦ_c_mono hθ_ext hθR_ext hθ.2
      linarith
  have hs_Icc : ∀ θ ∈ Set.Icc θ_L θ_R, s θ ∈ Set.Icc (-1 : ℝ) 1 := by
    intro θ hθ
    by_cases hL : θ = θ_L
    · rw [hL, hs_L_val]; norm_num
    · by_cases hR : θ = θ_R
      · rw [hR, hs_R_val]; norm_num
      · have hmid := hs_mid θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hL), lt_of_le_of_ne hθ.2 hR⟩
        exact ⟨le_of_lt hmid.1, le_of_lt hmid.2⟩
  let lam : ℝ → ℝ := fun t => Real.smoothTransition t
  let H : ℝ → ℝ → ℝ × ℝ := fun t θ =>
    ((1 - lam t) * (c θ).1 + lam t * (c_sync θ).1,
     (1 - lam t) * (c θ).2 + lam t * (c_sync θ).2)
  let u₂ : ℝ → ℝ := fun x => slide2UStd (s x) + 1 + κ
  let v₂ : ℝ → ℝ := fun x => slide2VStd (s x)
  let μ : ℝ → ℝ := fun x => u₂ x / u₁ x
  let ρ : ℝ → ℝ → ℝ := fun t x => (1 - lam t) + lam t * μ x
  have hRay : ∀ (t : ℝ) (x : ℝ), x ∈ I_ext →
      0 < ρ t x ∧
      (H t x).1 + 1 + κ = ρ t x * u₁ x ∧
      (H t x).2 = ρ t x * v₁ x ∧
      H t x = (-1 - κ + ρ t x * u₁ x, ρ t x * v₁ x) := by
    intro t x hx
    have hu1_pos : 0 < u₁ x := (hc_star x hx).1
    rcases hs_inv x hx with ⟨hs_ab, hΦ_eq⟩
    have hu2_pos : 0 < u₂ x := hΦ_den (s x) ⟨le_of_lt hs_ab.1, le_of_lt hs_ab.2⟩
    have hμ_pos : 0 < μ x := div_pos hu2_pos hu1_pos
    have hlam_nn : 0 ≤ lam t := Real.smoothTransition.nonneg t
    have hlam_le : lam t ≤ 1 := Real.smoothTransition.le_one t
    have hρ_pos : 0 < ρ t x := by
      dsimp [ρ]
      by_cases h0 : lam t = 0
      · rw [h0]; norm_num
      · have hlam_pos : 0 < lam t := lt_of_le_of_ne hlam_nn (Ne.symm h0)
        have h1 : 0 ≤ 1 - lam t := by linarith
        have h2 : 0 < lam t * μ x := mul_pos hlam_pos hμ_pos
        linarith
    have htan : v₂ x / u₂ x = v₁ x / u₁ x := by
      have ht := congrArg Real.tan hΦ_eq
      dsimp [Φ_std, Φ_c, u₂, v₂] at ht
      rw [Real.tan_arctan, Real.tan_arctan] at ht
      exact ht
    have hu2_eq : u₂ x = μ x * u₁ x := by
      dsimp [μ]
      exact (div_mul_cancel₀ (u₂ x) (ne_of_gt hu1_pos)).symm
    have hv2_eq : v₂ x = μ x * v₁ x := by
      calc v₂ x = (v₂ x / u₂ x) * u₂ x := (div_mul_cancel₀ (v₂ x) (ne_of_gt hu2_pos)).symm
        _ = (v₁ x / u₁ x) * (μ x * u₁ x) := by rw [htan, hu2_eq]
        _ = μ x * v₁ x := by
          have hu1_ne : u₁ x ≠ 0 := ne_of_gt hu1_pos
          field_simp [hu1_ne]
    have hcs1 : (c_sync x).1 = μ x * u₁ x - 1 - κ := by
      have h : (c_sync x).1 + 1 + κ = u₂ x := rfl
      linarith [hu2_eq]
    have hcs2 : (c_sync x).2 = μ x * v₁ x := hv2_eq
    have hc1_u1 : (c x).1 = u₁ x - 1 - κ := by dsimp [u₁]; ring
    have hH1_val : (H t x).1 = -1 - κ + ρ t x * u₁ x := by
      dsimp [H, ρ]
      rw [hc1_u1, hcs1]
      ring
    have hH2_val : (H t x).2 = ρ t x * v₁ x := by
      dsimp [H, ρ, v₁]
      rw [hcs2]
      ring
    refine ⟨hρ_pos, by linarith [hH1_val], hH2_val, Prod.ext hH1_val hH2_val⟩
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let S : Set (ℝ × ℝ) := Set.prod Set.univ I_ext
    have hS_snd : Set.MapsTo Prod.snd S I_ext := fun _ hp => hp.2
    have hlam_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => lam p.1) S :=
      ((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).contDiffOn
    have h1_lam_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - lam p.1) S :=
      contDiffOn_const.sub hlam_sm
    have hc1_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (c p.2).1) S :=
      hc1_sm.comp contDiff_snd.contDiffOn hS_snd
    have hc2_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (c p.2).2) S :=
      hc2_sm.comp contDiff_snd.contDiffOn hS_snd
    have hcs1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => (c_sync θ).1) I_ext :=
      hU_sm.fun_comp_contDiffOn hs_sm
    have hcs2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => (c_sync θ).2) I_ext :=
      hV_sm.fun_comp_contDiffOn hs_sm
    have hcs1_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (c_sync p.2).1) S :=
      hcs1_sm.comp contDiff_snd.contDiffOn hS_snd
    have hcs2_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (c_sync p.2).2) S :=
      hcs2_sm.comp contDiff_snd.contDiffOn hS_snd
    exact ((h1_lam_sm.mul hc1_S).add (hlam_sm.mul hcs1_S)).prodMk
      ((h1_lam_sm.mul hc2_S).add (hlam_sm.mul hcs2_S))
  · intro t θ hθ_col
    have hcs : c_sync θ = c θ := by
      rcases hθ_col with hL | hR
      · exact (hLeftCollar θ hL).2.2.2
      · exact (hRightCollar θ hR).2.2.2
    dsimp [H]
    rw [hcs]
    ext <;> simp <;> ring
  · intro θ _hθ
    have hlam0 : lam 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    dsimp [H]
    rw [hlam0]
    ext <;> simp
  · have hlam1 : lam 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have hH1 : ∀ θ : ℝ, H 1 θ = c_sync θ := by
      intro θ
      dsimp [H]
      rw [hlam1]
      ext <;> simp
    apply Set.Subset.antisymm
    · rintro p ⟨θ, hθ_in, rfl⟩
      rw [hH1 θ]
      exact ⟨s θ, hs_Icc θ hθ_in, rfl⟩
    · rintro p ⟨s₀, hs₀, rfl⟩
      have hs₀_Ioo : s₀ ∈ Set.Ioo a_κ b_κ :=
        ⟨by dsimp [a_κ]; linarith [hs₀.1], by dsimp [b_κ]; linarith [hs₀.2]⟩
      have hs₀_Icc : s₀ ∈ Set.Icc a_κ b_κ := ⟨le_of_lt hs₀_Ioo.1, le_of_lt hs₀_Ioo.2⟩
      have hm1_Icc : (-1 : ℝ) ∈ Set.Icc a_κ b_κ :=
        ⟨le_of_lt hm1_mem_Ioo.1, le_of_lt hm1_mem_Ioo.2⟩
      have hp1_Icc : (1 : ℝ) ∈ Set.Icc a_κ b_κ :=
        ⟨le_of_lt hp1_mem_Ioo.1, le_of_lt hp1_mem_Ioo.2⟩
      have hΦ_s₀_mem : Φ_std s₀ ∈ Set.Icc (Φ_c θ_L) (Φ_c θ_R) := by
        rw [hΦ_L, hΦ_R]
        exact ⟨hΦ_mono.monotoneOn hm1_Icc hs₀_Icc hs₀.1,
          hΦ_mono.monotoneOn hs₀_Icc hp1_Icc hs₀.2⟩
      have hIcc_sub : Set.Icc θ_L θ_R ⊆ I_ext :=
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hivt := intermediate_value_Icc (le_of_lt hθ) (hΦ_c_cont.mono hIcc_sub) hΦ_s₀_mem
      rcases hivt with ⟨θ₀, hθ₀_in, hΦ_θ₀⟩
      refine ⟨θ₀, hθ₀_in, ?_⟩
      rw [hH1 θ₀]
      have hs_θ₀ : s θ₀ = s₀ := by
        dsimp [s]
        rw [hΦ_θ₀]
        exact hΨ_left s₀ hs₀_Ioo
      dsimp [c_sync]
      rw [hs_θ₀]
  · intro t θ hθ_in
    have hlam_nn : 0 ≤ lam t := Real.smoothTransition.nonneg t
    have hlam_le : lam t ≤ 1 := Real.smoothTransition.le_one t
    have h1_nn : 0 ≤ 1 - lam t := by linarith
    rcases hc_mid θ hθ_in with ⟨⟨hc1_lo, hc1_hi⟩, ⟨hc2_lo, hc2_hi⟩⟩
    rcases hUV_mid (s θ) (hs_mid θ hθ_in) with ⟨⟨hs1_lo, hs1_hi⟩, ⟨hs2_lo, hs2_hi⟩⟩
    dsimp [H, c_sync]
    have hv_lo1 : 0 ≤ (1 - lam t) * ((c θ).2 + 3 / 4) := mul_nonneg h1_nn (by linarith)
    have hv_lo2 : 0 ≤ lam t * (slide2VStd (s θ) + 3 / 4) := mul_nonneg hlam_nn (by linarith)
    have hv_id1 : (1 - lam t) * (c θ).2 + lam t * slide2VStd (s θ) + 3 / 4 =
        (1 - lam t) * ((c θ).2 + 3 / 4) + lam t * (slide2VStd (s θ) + 3 / 4) := by ring
    have hv_hi1 : 0 ≤ (1 - lam t) * (3 / 4 - (c θ).2) := mul_nonneg h1_nn (by linarith)
    have hv_hi2 : 0 ≤ lam t * (3 / 4 - slide2VStd (s θ)) := mul_nonneg hlam_nn (by linarith)
    have hv_id2 : 3 / 4 - ((1 - lam t) * (c θ).2 + lam t * slide2VStd (s θ)) =
        (1 - lam t) * (3 / 4 - (c θ).2) + lam t * (3 / 4 - slide2VStd (s θ)) := by ring
    refine ⟨?_, ⟨by linarith, by linarith⟩⟩
    by_cases h0 : lam t = 0
    · rw [h0]
      exact ⟨by linarith, by linarith⟩
    · have hlam_pos : 0 < lam t := lt_of_le_of_ne hlam_nn (Ne.symm h0)
      have hlo1 : 0 ≤ (1 - lam t) * ((c θ).1 + 1) := mul_nonneg h1_nn (by linarith)
      have hlo2 : 0 < lam t * (slide2UStd (s θ) + 1) := mul_pos hlam_pos (by linarith)
      have hid1 : (1 - lam t) * (c θ).1 + lam t * slide2UStd (s θ) + 1 =
          (1 - lam t) * ((c θ).1 + 1) + lam t * (slide2UStd (s θ) + 1) := by ring
      have hhi1 : 0 ≤ (1 - lam t) * (-1 / 4 - (c θ).1) := mul_nonneg h1_nn (by linarith)
      have hhi2 : 0 < lam t * (-1 / 4 - slide2UStd (s θ)) := mul_pos hlam_pos (by linarith)
      have hid2 : -1 / 4 - ((1 - lam t) * (c θ).1 + lam t * slide2UStd (s θ)) =
          (1 - lam t) * (-1 / 4 - (c θ).1) + lam t * (-1 / 4 - slide2UStd (s θ)) := by ring
      exact ⟨by linarith, by linarith⟩
  · intro t θ₁ hθ₁ θ₂ hθ₂ hEq
    have h₁_ext : θ₁ ∈ I_ext := ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
    have h₂_ext : θ₂ ∈ I_ext := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
    have hpolar : ∀ θ ∈ I_ext,
        Real.arctan ((H t θ).2 / ((H t θ).1 + 1 + κ)) = Φ_c θ := by
      intro θ hθ_e
      rcases hRay t θ hθ_e with ⟨hρ_pos, hH1_u1, hH2_v1, _⟩
      rw [hH1_u1, hH2_v1, mul_div_mul_left (v₁ θ) (u₁ θ) (ne_of_gt hρ_pos)]
    have hΦ_eq : Φ_c θ₁ = Φ_c θ₂ := by
      rw [← hpolar θ₁ h₁_ext, ← hpolar θ₂ h₂_ext, hEq]
    exact hΦ_c_mono.injOn h₁_ext h₂_ext hΦ_eq
  · intro t θ hθ_ext
    let g_t : ℝ → ℝ × ℝ := fun x => (-1 - κ + ρ t x * u₁ x, ρ t x * v₁ x)
    have hu2_sm : ContDiffOn ℝ (⊤ : ℕ∞) u₂ I_ext :=
      ((hU_sm.fun_comp_contDiffOn hs_sm).add contDiffOn_const).add contDiffOn_const
    have hμ_sm : ContDiffOn ℝ (⊤ : ℕ∞) μ I_ext :=
      hu2_sm.fun_div hu1_sm hu1_nz
    have hρ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ρ t) I_ext :=
      contDiffOn_const.add (contDiffOn_const.mul hμ_sm)
    have hρ_diff : DifferentiableAt ℝ (ρ t) θ :=
      (hρ_sm.contDiffAt (isOpen_Ioo.mem_nhds hθ_ext)).differentiableAt (by decide)
    let ρ' : ℝ := deriv (ρ t) θ
    have hρ_hd : HasDerivAt (ρ t) ρ' θ := hρ_diff.hasDerivAt
    have hg1_hd : HasDerivAt (fun x => (-1 - κ) + ρ t x * u₁ x)
        (ρ' * u₁ θ + ρ t θ * (deriv c θ).1) θ :=
      (hρ_hd.fun_mul (hu1_hd θ hθ_ext)).const_add (-1 - κ)
    have hg2_hd : HasDerivAt (fun x => ρ t x * v₁ x)
        (ρ' * v₁ θ + ρ t θ * (deriv c θ).2) θ :=
      hρ_hd.fun_mul (hv1_hd θ hθ_ext)
    have hg_hd : HasDerivAt g_t
        (ρ' * u₁ θ + ρ t θ * (deriv c θ).1, ρ' * v₁ θ + ρ t θ * (deriv c θ).2) θ :=
      hg1_hd.prodMk hg2_hd
    have hEv : H t =ᶠ[nhds θ] g_t := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ_ext] with x hx
      exact (hRay t x hx).2.2.2
    have hH_deriv : deriv (H t) θ =
        (ρ' * u₁ θ + ρ t θ * (deriv c θ).1, ρ' * v₁ θ + ρ t θ * (deriv c θ).2) :=
      (hg_hd.congr_of_eventuallyEq hEv).deriv
    intro hZero
    rw [hH_deriv] at hZero
    have h1 : ρ' * u₁ θ + ρ t θ * (deriv c θ).1 = 0 := congrArg Prod.fst hZero
    have h2 : ρ' * v₁ θ + ρ t θ * (deriv c θ).2 = 0 := congrArg Prod.snd hZero
    have hid : u₁ θ * (ρ' * v₁ θ + ρ t θ * (deriv c θ).2) -
        v₁ θ * (ρ' * u₁ θ + ρ t θ * (deriv c θ).1) =
        ρ t θ * (u₁ θ * (deriv c θ).2 - v₁ θ * (deriv c θ).1) := by ring
    rw [h1, h2, mul_zero, mul_zero, sub_self] at hid
    have hpos : 0 < ρ t θ * (u₁ θ * (deriv c θ).2 - v₁ θ * (deriv c θ).1) :=
      mul_pos (hRay t θ hθ_ext).1 (hc_star θ hθ_ext).2
    linarith

