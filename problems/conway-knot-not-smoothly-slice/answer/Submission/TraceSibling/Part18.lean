import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem frame6_sheared_uturn_and_strip_regularity : ContDiff ℝ (⊤ : ℕ∞) frame6Sigma1 ∧
    ContDiff ℝ (⊤ : ℕ∞) frame6Sigma2 ∧
    (∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 θ) ∧
    frame6Sigma1 0 = frame6Delta1 ∧
    frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1 ∧
    (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 θ) ∧
    frame6Sigma2 Real.pi = frame6Delta2 ∧
    frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2 ∧
    (∀ s : ℝ, |s| < Real.pi / 512 →
      frame6Sigma1 s = frame6Delta1 + (1 / 2) * frame6Delta1 * s ∧
      frame6Sigma1 (Real.pi / 2 + s) = 2 * Real.pi - frame6Delta1 + (1 / 2) * frame6Delta1 * s ∧
      frame6Sigma2 (Real.pi + s) = frame6Delta2 + (1 / 2) * frame6Delta2 * s ∧
      frame6Sigma2 (3 * Real.pi / 2 + s) = 2 * Real.pi - frame6Delta2 + (1 / 2) * frame6Delta2 * s) ∧
    ContDiff ℝ (⊤ : ℕ∞) frame6Gamma1Sheared ∧
    ContDiff ℝ (⊤ : ℕ∞) frame6Gamma2Sheared ∧
    Set.InjOn frame6Gamma1Sheared (Set.Icc (Real.pi / 2) Real.pi) ∧
    Set.InjOn frame6Gamma2Sheared (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) ∧
    frame6Gamma1Sheared (Real.pi / 2) = (-1, -3 / 4) ∧
    frame6Gamma1Sheared Real.pi = (-1, 3 / 4) ∧
    frame6Gamma2Sheared (3 * Real.pi / 2) = (1, 3 / 4) ∧
    frame6Gamma2Sheared (2 * Real.pi) = (1, -3 / 4) ∧
    (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      (frame6Gamma1Sheared θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
      (frame6Gamma1Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
    (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      (frame6Gamma2Sheared θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
      (frame6Gamma2Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
    (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
      0 < ((frame6Gamma1Sheared θ).1 + 1) * (deriv frame6Gamma1Sheared θ).2 -
          (frame6Gamma1Sheared θ).2 * (deriv frame6Gamma1Sheared θ).1) ∧
    (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
      0 < ((frame6Gamma2Sheared θ).1 - 1) * (deriv frame6Gamma2Sheared θ).2 -
          (frame6Gamma2Sheared θ).2 * (deriv frame6Gamma2Sheared θ).1) ∧
    (∀ s : ℝ, |s| < Real.pi / 16 →
      frame6Gamma1Sheared (Real.pi / 2 + s) = (-1 + (1 / 2) * s, -3 / 4) ∧
      frame6Gamma1Sheared (Real.pi + s) = (-1 - (1 / 2) * s, 3 / 4) ∧
      frame6Gamma2Sheared (3 * Real.pi / 2 + s) = (1 - (1 / 2) * s, 3 / 4) ∧
      frame6Gamma2Sheared (2 * Real.pi + s) = (1 + (1 / 2) * s, -3 / 4)) ∧
    (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
      frame6BoxShear1 (frame6Gamma1Sheared θ).1 (frame6Gamma1Sheared θ).2 = (frame6Gamma1 θ).1) ∧
    (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
      frame6BoxShear1 (frame6Gamma2Sheared θ).1 (frame6Gamma2Sheared θ).2 = (frame6Gamma2 θ).1) ∧
    (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, deriv frame6Gamma1Sheared θ ≠ (0, 0)) ∧
    (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), deriv frame6Gamma2Sheared θ ≠ (0, 0)) ∧
    Set.InjOn (frame6StripMap frame6Gamma1Sheared)
      (Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1)) ∧
    Set.InjOn (frame6StripMap frame6Gamma2Sheared)
      (Set.prod (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) (Set.Ioo (-1 : ℝ) 1)) ∧
    (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (frame6StripMap frame6Gamma1Sheared (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
      (frame6StripMap frame6Gamma1Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
    (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (frame6StripMap frame6Gamma2Sheared (θ, w₁)).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
      (frame6StripMap frame6Gamma2Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
    (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      0 < det2Linear (fderiv ℝ (frame6StripMap frame6Gamma1Sheared) (θ, w₁))) ∧
    (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      0 < det2Linear (fderiv ℝ (frame6StripMap frame6Gamma2Sheared) (θ, w₁))) :=
by
  have hle_of_sq : ∀ {a b : ℝ}, 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := by
    intro a b hb hsq; nlinarith
  
  have hSymm_eq : ∀ x : ℝ, symmStep x = Real.smoothTransition x := by
    intro x
    have hsum : Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
      unfold Real.smoothTransition
      rw [show 1 - (1 - x) = x by ring]
      have ha : 0 ≤ expNegInvGlue x := expNegInvGlue.nonneg x
      have hb : 0 ≤ expNegInvGlue (1 - x) := expNegInvGlue.nonneg (1 - x)
      have hab : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := by
        rcases le_or_gt x (1 / 2) with hx | hx
        · linarith [expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)]
        · linarith [expNegInvGlue.pos_of_pos (show 0 < x by linarith)]
      field_simp [show expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 by linarith,
        show expNegInvGlue (1 - x) + expNegInvGlue x ≠ 0 by linarith]
      ring
    unfold symmStep; linarith
  have hSymm_symm : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x; unfold symmStep; rw [show 1 - (1 - x) = x by ring]; ring
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    rw [show symmStep = Real.smoothTransition from funext hSymm_eq]
    exact Real.smoothTransition.contDiff
  have hSymm_nonneg : ∀ x : ℝ, 0 ≤ symmStep x := fun x => by
    rw [hSymm_eq]; exact Real.smoothTransition.nonneg x
  have hSymm_le_one : ∀ x : ℝ, symmStep x ≤ 1 := fun x => by
    rw [hSymm_eq]; exact Real.smoothTransition.le_one x
  have hSymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := fun x hx => by
    rw [hSymm_eq]; exact Real.smoothTransition.zero_of_nonpos hx
  have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := fun x hx => by
    rw [hSymm_eq]; exact Real.smoothTransition.one_of_one_le hx
  have hSymm_pos : ∀ x : ℝ, 0 < x → 0 < symmStep x := fun x hx => by
    rw [hSymm_eq]; exact Real.smoothTransition.pos_of_pos hx
  have hSymm_lt_one : ∀ x : ℝ, x < 1 → symmStep x < 1 := fun x hx => by
    rw [hSymm_eq]; exact Real.smoothTransition.lt_one_of_lt_one hx
  have hSymm_mono : Monotone symmStep := by
    rw [show symmStep = Real.smoothTransition from funext hSymm_eq]
    exact Real.smoothTransition.monotone
  have hSymm_half : symmStep (1 / 2) = 1 / 2 := by
    have := hSymm_symm (1 / 2); norm_num at this; linarith
  have hContDiff_deriv : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
    intro g hg
    rw [contDiff_infty] at hg ⊢
    intro n
    exact (contDiff_succ_iff_deriv.mp (hg (n + 1))).2.2
  have hContDiff_prim : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => intervalIntegral f 0 x MeasureTheory.volume) ∧
      ∀ x : ℝ, HasDerivAt (fun t => intervalIntegral f 0 t MeasureTheory.volume) (f x) x := by
    intro f hf
    have hhd : ∀ x : ℝ, HasDerivAt (fun t => intervalIntegral f 0 t MeasureTheory.volume) (f x) x :=
      fun x => intervalIntegral.integral_hasDerivAt_right
        (hf.continuous.intervalIntegrable 0 x)
        (hf.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
        hf.continuous.continuousAt
    refine ⟨?_, hhd⟩
    have hdiff : Differentiable ℝ (fun t => intervalIntegral f 0 t MeasureTheory.volume) :=
      fun x => (hhd x).differentiableAt
    have hder_eq : deriv (fun t => intervalIntegral f 0 t MeasureTheory.volume) = f :=
      funext fun x => (hhd x).deriv
    rw [contDiff_infty]
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ m _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hdiff, by simp, ?_⟩
      rw [hder_eq]
      exact (contDiff_infty.mp hf) m
  
  have hPillar1 :
      ContDiff ℝ (⊤ : ℕ∞) frame6Sigma1 ∧
      ContDiff ℝ (⊤ : ℕ∞) frame6Sigma2 ∧
      (∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 θ) ∧
      frame6Sigma1 0 = frame6Delta1 ∧
      frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1 ∧
      (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 θ) ∧
      frame6Sigma2 Real.pi = frame6Delta2 ∧
      frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2 ∧
      (∀ s : ℝ, |s| < Real.pi / 512 →
        frame6Sigma1 s = frame6Delta1 + (1 / 2) * frame6Delta1 * s ∧
        frame6Sigma1 (Real.pi / 2 + s) = 2 * Real.pi - frame6Delta1 + (1 / 2) * frame6Delta1 * s ∧
        frame6Sigma2 (Real.pi + s) = frame6Delta2 + (1 / 2) * frame6Delta2 * s ∧
        frame6Sigma2 (3 * Real.pi / 2 + s) = 2 * Real.pi - frame6Delta2 + (1 / 2) * frame6Delta2 * s) := by
    have hBump_sm : ContDiff ℝ (⊤ : ℕ∞) frame6SigmaBump := by
      unfold frame6SigmaBump
      exact (hSymm_sm.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        (hSymm_sm.comp (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))
    have hBump_nonneg : ∀ u : ℝ, 0 ≤ frame6SigmaBump u := fun u =>
      mul_nonneg (hSymm_nonneg _) (hSymm_nonneg _)
    have hBump_zero_left : ∀ u : ℝ, u ≤ Real.pi / 512 → frame6SigmaBump u = 0 := by
      intro u hu
      unfold frame6SigmaBump
      have hle : (u - Real.pi / 512) / (Real.pi / 512) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [hSymm_zero _ hle, zero_mul]
    have hBump_zero_right : ∀ u : ℝ, Real.pi / 2 - Real.pi / 512 ≤ u → frame6SigmaBump u = 0 := by
      intro u hu
      unfold frame6SigmaBump
      have hle : (Real.pi / 2 - u - Real.pi / 512) / (Real.pi / 512) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [hSymm_zero _ hle, mul_zero]
    have hBump_mid : 0 < frame6SigmaBump (Real.pi / 4) := by
      unfold frame6SigmaBump
      have hpi : 0 < Real.pi / 512 := by positivity
      have h1 : (Real.pi / 4 - Real.pi / 512) / (Real.pi / 512) = 127 := by field_simp; ring
      have h2 : (Real.pi / 2 - Real.pi / 4 - Real.pi / 512) / (Real.pi / 512) = 127 := by field_simp; ring
      rw [h1, h2, hSymm_one 127 (by norm_num)]
      norm_num
    have hItot_pos : 0 < intervalIntegral frame6SigmaBump 0 (Real.pi / 2) MeasureTheory.volume := by
      apply intervalIntegral.integral_pos (by positivity) hBump_sm.continuous.continuousOn
      · intro u _; exact hBump_nonneg u
      · exact ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hBump_mid⟩
    obtain ⟨hPrim_sm, hPrim_hd⟩ := hContDiff_prim frame6SigmaBump hBump_sm
    have hAux_spec : ∀ δ : ℝ, 0 < δ → δ < Real.pi / 16 →
        ContDiff ℝ (⊤ : ℕ∞) (frame6SigmaAux δ) ∧
        (∀ s : ℝ, 0 < deriv (frame6SigmaAux δ) s) ∧
        frame6SigmaAux δ 0 = δ ∧
        frame6SigmaAux δ (Real.pi / 2) = 2 * Real.pi - δ ∧
        (∀ s : ℝ, |s| < Real.pi / 512 →
          frame6SigmaAux δ s = δ + (1 / 2) * δ * s ∧
          frame6SigmaAux δ (Real.pi / 2 + s) = 2 * Real.pi - δ + (1 / 2) * δ * s) := by
      intro δ hδ_pos hδ_lt
      let I_tot := intervalIntegral frame6SigmaBump 0 (Real.pi / 2) MeasureTheory.volume
      let C := (2 * Real.pi - 2 * δ - (1 / 2) * δ * (Real.pi / 2)) / I_tot
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
      have hNum_pos : 0 < 2 * Real.pi - 2 * δ - (1 / 2) * δ * (Real.pi / 2) := by nlinarith
      have hC_pos : 0 < C := div_pos hNum_pos hItot_pos
      have hsm : ContDiff ℝ (⊤ : ℕ∞) (frame6SigmaAux δ) := by
        unfold frame6SigmaAux
        exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add (contDiff_const.mul hPrim_sm)
      have hhd : ∀ s : ℝ, HasDerivAt (frame6SigmaAux δ) ((1 / 2) * δ + C * frame6SigmaBump s) s := by
        intro s
        unfold frame6SigmaAux
        have h1 : HasDerivAt (fun t : ℝ => δ + (1 / 2) * δ * t) ((1 / 2) * δ) s := by
          simpa using ((hasDerivAt_id s).const_mul ((1 / 2) * δ)).const_add δ
        exact h1.add ((hPrim_hd s).const_mul C)
      have hpos : ∀ s : ℝ, 0 < deriv (frame6SigmaAux δ) s := by
        intro s
        rw [(hhd s).deriv]
        have := mul_nonneg (le_of_lt hC_pos) (hBump_nonneg s)
        linarith
      have h0 : frame6SigmaAux δ 0 = δ := by
        unfold frame6SigmaAux
        simp [intervalIntegral.integral_same]
      have h1_val : frame6SigmaAux δ (Real.pi / 2) = 2 * Real.pi - δ := by
        unfold frame6SigmaAux
        have hne : I_tot ≠ 0 := ne_of_gt hItot_pos
        dsimp only
        field_simp [hne]
        ring
      refine ⟨hsm, hpos, h0, h1_val, ?_⟩
      intro s hs
      rw [abs_lt] at hs
      constructor
      · unfold frame6SigmaAux
        have hint0 : intervalIntegral frame6SigmaBump 0 s MeasureTheory.volume = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
          · exact intervalIntegral.integral_zero
          · intro u hu
            apply hBump_zero_left u
            rcases Set.mem_uIcc.mp hu with ⟨_, hus⟩ | ⟨_, hu0⟩ <;> linarith [Real.pi_pos]
        rw [hint0]
        ring
      · have hsplit : intervalIntegral frame6SigmaBump 0 (Real.pi / 2 + s) MeasureTheory.volume =
            I_tot + intervalIntegral frame6SigmaBump (Real.pi / 2) (Real.pi / 2 + s) MeasureTheory.volume :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hBump_sm.continuous.intervalIntegrable 0 (Real.pi / 2))
            (hBump_sm.continuous.intervalIntegrable (Real.pi / 2) (Real.pi / 2 + s))).symm
        have hint_tail : intervalIntegral frame6SigmaBump (Real.pi / 2) (Real.pi / 2 + s) MeasureTheory.volume = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
          · exact intervalIntegral.integral_zero
          · intro u hu
            apply hBump_zero_right u
            rcases Set.mem_uIcc.mp hu with ⟨hpiu, _⟩ | ⟨hpus, _⟩ <;> linarith [Real.pi_pos]
        calc frame6SigmaAux δ (Real.pi / 2 + s)
            = δ + (1 / 2) * δ * (Real.pi / 2 + s) + C * (I_tot + 0) := by
              unfold frame6SigmaAux
              dsimp only [I_tot, C]
              rw [hsplit, hint_tail]
          _ = frame6SigmaAux δ (Real.pi / 2) + (1 / 2) * δ * s := by
              unfold frame6SigmaAux
              dsimp only [I_tot, C]
              ring
          _ = 2 * Real.pi - δ + (1 / 2) * δ * s := by rw [h1_val]
    have hDel1_pos : 0 < frame6Delta1 := by unfold frame6Delta1 frame6Delta2; positivity
    have hDel1_lt : frame6Delta1 < Real.pi / 16 := by
      unfold frame6Delta1 frame6Delta2
      linarith [Real.pi_pos]
    have hDel2_pos : 0 < frame6Delta2 := by unfold frame6Delta2; norm_num
    have hDel2_lt : frame6Delta2 < Real.pi / 16 := by
      unfold frame6Delta2
      linarith [Real.pi_gt_d2]
    obtain ⟨hS1_sm, hS1_pos_all, hS1_0, hS1_1, hS1_germ⟩ := hAux_spec frame6Delta1 hDel1_pos hDel1_lt
    obtain ⟨hA2_sm, hA2_pos_all, hA2_0, hA2_1, hA2_germ⟩ := hAux_spec frame6Delta2 hDel2_pos hDel2_lt
    have hS2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Sigma2 := by
      unfold frame6Sigma2
      exact hA2_sm.comp (contDiff_id.sub contDiff_const)
    have hS2_pos : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 θ := by
      intro θ _
      have hhd : HasDerivAt frame6Sigma2 (deriv (frame6SigmaAux frame6Delta2) (θ - Real.pi) * 1) θ :=
        ((hA2_sm.differentiable (by simp) (θ - Real.pi)).hasDerivAt).comp θ
          ((hasDerivAt_id θ).sub_const Real.pi)
      rw [hhd.deriv, mul_one]
      exact hA2_pos_all (θ - Real.pi)
    have hS2_0 : frame6Sigma2 Real.pi = frame6Delta2 := by
      unfold frame6Sigma2; rw [sub_self]; exact hA2_0
    have hS2_1 : frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2 := by
      unfold frame6Sigma2
      have heq : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
      rw [heq]; exact hA2_1
    refine ⟨hS1_sm, hS2_sm, fun θ _ => hS1_pos_all θ, hS1_0, hS1_1, hS2_pos, hS2_0, hS2_1, ?_⟩
    intro s hs
    obtain ⟨hg1a, hg1b⟩ := hS1_germ s hs
    obtain ⟨hg2a, hg2b⟩ := hA2_germ s hs
    refine ⟨hg1a, hg1b, ?_, ?_⟩
    · unfold frame6Sigma2
      have heq : Real.pi + s - Real.pi = s := by ring
      rw [heq]; exact hg2a
    · unfold frame6Sigma2
      have heq : 3 * Real.pi / 2 + s - Real.pi = Real.pi / 2 + s := by ring
      rw [heq]; exact hg2b
  
  have hPillar2 :
      ContDiff ℝ (⊤ : ℕ∞) frame6Gamma1Sheared ∧
      ContDiff ℝ (⊤ : ℕ∞) frame6Gamma2Sheared ∧
      (∀ θ : ℝ, frame6Gamma2Sheared θ = -frame6Gamma1Sheared (θ - Real.pi)) ∧
      (∀ θ : ℝ, deriv frame6Gamma2Sheared θ = -deriv frame6Gamma1Sheared (θ - Real.pi)) ∧
      Set.InjOn frame6Gamma1Sheared (Set.Icc (Real.pi / 2) Real.pi) ∧
      Set.InjOn frame6Gamma2Sheared (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) ∧
      frame6Gamma1Sheared (Real.pi / 2) = (-1, -3 / 4) ∧
      frame6Gamma1Sheared Real.pi = (-1, 3 / 4) ∧
      frame6Gamma2Sheared (3 * Real.pi / 2) = (1, 3 / 4) ∧
      frame6Gamma2Sheared (2 * Real.pi) = (1, -3 / 4) ∧
      (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        (frame6Gamma1Sheared θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        (frame6Gamma1Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        (frame6Gamma2Sheared θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
        (frame6Gamma2Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        0 < ((frame6Gamma1Sheared θ).1 + 1) * (deriv frame6Gamma1Sheared θ).2 -
            (frame6Gamma1Sheared θ).2 * (deriv frame6Gamma1Sheared θ).1) ∧
      (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        0 < ((frame6Gamma2Sheared θ).1 - 1) * (deriv frame6Gamma2Sheared θ).2 -
            (frame6Gamma2Sheared θ).2 * (deriv frame6Gamma2Sheared θ).1) ∧
      (∀ s : ℝ, |s| < Real.pi / 16 →
        frame6Gamma1Sheared (Real.pi / 2 + s) = (-1 + (1 / 2) * s, -3 / 4) ∧
        frame6Gamma1Sheared (Real.pi + s) = (-1 - (1 / 2) * s, 3 / 4) ∧
        frame6Gamma2Sheared (3 * Real.pi / 2 + s) = (1 - (1 / 2) * s, 3 / 4) ∧
        frame6Gamma2Sheared (2 * Real.pi + s) = (1 + (1 / 2) * s, -3 / 4)) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        frame6BoxShear1 (frame6Gamma1Sheared θ).1 (frame6Gamma1Sheared θ).2 = (frame6Gamma1 θ).1) ∧
      (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        frame6BoxShear1 (frame6Gamma2Sheared θ).1 (frame6Gamma2Sheared θ).2 = (frame6Gamma2 θ).1) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, deriv frame6Gamma1Sheared θ ≠ (0, 0)) ∧
      (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), deriv frame6Gamma2Sheared θ ≠ (0, 0)) ∧
      (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        (frame6StripMap frame6Gamma1Sheared (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        (frame6StripMap frame6Gamma1Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) ∧
      (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        (frame6StripMap frame6Gamma2Sheared (θ, w₁)).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
        (frame6StripMap frame6Gamma2Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8)) := by
    clear hPillar1
    have hSymm_open_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        symmStep t = (1 + Real.exp (t⁻¹ - (1 - t)⁻¹))⁻¹ := by
      intro t ht
      rw [hSymm_eq t]
      unfold Real.smoothTransition expNegInvGlue
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ht.1)),
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (show 0 < 1 - t by linarith [ht.2])))]
      have he1 : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
      have hexp : Real.exp (-(1 - t)⁻¹) = Real.exp (-t⁻¹) * Real.exp (t⁻¹ - (1 - t)⁻¹) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      field_simp [ne_of_gt he1]
    have hSymm_deriv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv symmStep x := by
      intro x hx
      have hev : symmStep =ᶠ[nhds x] fun t => (1 + Real.exp (t⁻¹ - (1 - t)⁻¹))⁻¹ := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hSymm_open_eq t ht
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv (ne_of_gt hx.1)
      have h2 : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (((1 - x) ^ 2)⁻¹) x := by
        refine ((hasDerivAt_inv (show 1 - x ≠ 0 by linarith [hx.2])).comp x
          ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
        ring
      have h3 : HasDerivAt (fun t : ℝ => 1 + Real.exp (t⁻¹ - (1 - t)⁻¹))
          (Real.exp (x⁻¹ - (1 - x)⁻¹) * (-(x ^ 2)⁻¹ - ((1 - x) ^ 2)⁻¹)) x :=
        ((Real.hasDerivAt_exp _).comp x (h1.sub h2)).const_add 1
      have hden_pos : 0 < 1 + Real.exp (x⁻¹ - (1 - x)⁻¹) := by positivity
      have h4 : HasDerivAt (fun t : ℝ => (1 + Real.exp (t⁻¹ - (1 - t)⁻¹))⁻¹) _ x :=
        h3.inv (ne_of_gt hden_pos)
      rw [h4.deriv]
      have hp_pos : 0 < (x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹ :=
        add_pos (inv_pos.mpr (pow_pos hx.1 2)) (inv_pos.mpr (pow_pos (by linarith [hx.2]) 2))
      have hexp_pos : 0 < Real.exp (x⁻¹ - (1 - x)⁻¹) := Real.exp_pos _
      have hnum_eq : -(Real.exp (x⁻¹ - (1 - x)⁻¹) * (-(x ^ 2)⁻¹ - ((1 - x) ^ 2)⁻¹)) =
          Real.exp (x⁻¹ - (1 - x)⁻¹) * ((x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹) := by ring
      rw [hnum_eq]
      positivity
    have hSymm_strictMono : StrictMonoOn symmStep (Set.Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hSymm_sm.continuous.continuousOn
      intro x hx; rw [interior_Icc] at hx; exact hSymm_deriv_pos x hx
    have hSymm_lt_eighth : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), symmStep x < 1 / 8 := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [hSymm_zero 0 le_rfl]; norm_num
      · rw [hSymm_open_eq x ⟨hx_pos, by linarith [hx.2]⟩]
        have hx_inv : 4 ≤ x⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) hx_pos]; linarith [hx.2]
        have h1x_inv : (1 - x)⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ (by linarith [hx.2]) (by norm_num)]; linarith [hx.2]
        have h2_le : (2 : ℝ) ≤ x⁻¹ - (1 - x)⁻¹ := by linarith
        have hexp2 : (7 : ℝ) < Real.exp (x⁻¹ - (1 - x)⁻¹) := by
          have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
            simpa using Real.exp_nat_mul 1 2
          have hle : Real.exp 2 ≤ Real.exp (x⁻¹ - (1 - x)⁻¹) := Real.exp_le_exp.mpr h2_le
          nlinarith
        rw [inv_lt_comm₀ (by linarith) (by norm_num)]
        norm_num
        linarith
    have hSymm_deriv_zero_end : deriv symmStep 0 = 0 ∧ deriv symmStep 1 = 0 := by
      have hcont : Continuous (deriv symmStep) := (hContDiff_deriv symmStep hSymm_sm).continuous
      constructor
      · have hseq : ∀ n : ℕ, deriv symmStep (-(1 / ((n : ℝ) + 1))) = 0 := by
          intro n
          have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
          have hev : symmStep =ᶠ[nhds (-(1 / ((n : ℝ) + 1)))] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht using hSymm_zero t (le_of_lt ht)
          rw [hev.deriv_eq, deriv_const]
        have htend : Filter.Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
          rw [show (0 : ℝ) = -0 by norm_num]
          exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        exact tendsto_nhds_unique ((hcont.continuousAt.tendsto).comp htend)
          (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm))
      · have hseq : ∀ n : ℕ, deriv symmStep (1 + 1 / ((n : ℝ) + 1)) = 0 := by
          intro n
          have hgt : 1 < 1 + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          have hev : symmStep =ᶠ[nhds (1 + 1 / ((n : ℝ) + 1))] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht using hSymm_one t (le_of_lt ht)
          rw [hev.deriv_eq, deriv_const]
        have htend : Filter.Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [add_zero] at h
          exact h
        exact tendsto_nhds_unique ((hcont.continuousAt.tendsto).comp htend)
          (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm))
    let D_phi : ℝ → ℝ := fun v =>
      1 + 2048 * ((9 / 16 - v ^ 2) * (1 - symmStep ((v ^ 2 - 9 / 16) * 4096)))
    have hD_phi_sm : ContDiff ℝ (⊤ : ℕ∞) D_phi := by
      dsimp only [D_phi]
      exact contDiff_const.add (contDiff_const.mul
        ((contDiff_const.sub (contDiff_id.pow 2)).mul
          (contDiff_const.sub (hSymm_sm.comp (((contDiff_id.pow 2).sub contDiff_const).mul contDiff_const)))))
    have hD_phi_pos : ∀ v : ℝ, 1 / 2 ≤ D_phi v := by
      intro v
      dsimp only [D_phi]
      rcases le_or_gt (v ^ 2 - 9 / 16) 0 with hz | hz
      · rw [hSymm_zero _ (by linarith)]
        nlinarith
      · rcases le_or_gt (1 / 4096 : ℝ) (v ^ 2 - 9 / 16) with hz1 | hz1
        · rw [hSymm_one _ (by linarith)]
          norm_num
        · have hs0 := hSymm_nonneg ((v ^ 2 - 9 / 16) * 4096)
          have hs1 := hSymm_le_one ((v ^ 2 - 9 / 16) * 4096)
          nlinarith
    have hPhi_sm : ContDiff ℝ (⊤ : ℕ∞) frame6ShearPhi := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun v => (3 / 64 : ℝ) * Real.log (D_phi v))
      exact contDiff_const.mul (hD_phi_sm.log (fun v => by linarith [hD_phi_pos v]))
    have hPhi_even : ∀ v : ℝ, frame6ShearPhi (-v) = frame6ShearPhi v := by
      intro v; unfold frame6ShearPhi; ring_nf
    have hPhi_end : frame6ShearPhi (-3 / 4) = 0 ∧ frame6ShearPhi (3 / 4) = 0 := by
      constructor <;> (unfold frame6ShearPhi; norm_num)
    have hPhi_bounds : ∀ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
        0 ≤ frame6ShearPhi v ∧ frame6ShearPhi v < 3 / 8 := by
      intro v hv
      have hv2 : v ^ 2 ≤ 9 / 16 := by nlinarith [hv.1, hv.2]
      have hD_eq : D_phi v = 1 + 2048 * (9 / 16 - v ^ 2) := by
        dsimp only [D_phi]
        rw [hSymm_zero _ (by linarith)]
        ring
      have hD_ge1 : 1 ≤ D_phi v := by rw [hD_eq]; nlinarith [sq_nonneg v]
      have hD_le : D_phi v ≤ 1153 := by rw [hD_eq]; nlinarith [sq_nonneg v]
      unfold frame6ShearPhi
      change 0 ≤ (3 / 64 : ℝ) * Real.log (D_phi v) ∧ (3 / 64 : ℝ) * Real.log (D_phi v) < 3 / 8
      constructor
      · exact mul_nonneg (by norm_num) (Real.log_nonneg hD_ge1)
      · have hexp8 : D_phi v < Real.exp 8 := by
          have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he8 : Real.exp (8 : ℝ) = (Real.exp 1) ^ 8 := by
            simpa using Real.exp_nat_mul 1 8
          have hpow : (5 / 2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
          have h1153 : (1153 : ℝ) < (5 / 2 : ℝ) ^ 8 := by norm_num
          linarith
        have hlog8 : Real.log (D_phi v) < 8 :=
          (Real.log_lt_iff_lt_exp (by linarith)).mpr hexp8
        linarith
    have hPhi_hd : ∀ v ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4),
        HasDerivAt frame6ShearPhi (-192 * v / (1 + 2048 * (9 / 16 - v ^ 2))) v := by
      intro v hv
      have hev : frame6ShearPhi =ᶠ[nhds v] fun w =>
          (3 / 64 : ℝ) * Real.log (1 + 2048 * (9 / 16 - w ^ 2)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
        unfold frame6ShearPhi
        have hw2 : (w ^ 2 - 9 / 16) * 4096 ≤ 0 := by nlinarith [hw.1, hw.2]
        rw [hSymm_zero _ hw2]
        ring_nf
      have hpos : 0 < 1 + 2048 * (9 / 16 - v ^ 2) := by nlinarith [hv.1, hv.2]
      have h1 : HasDerivAt (fun w : ℝ => 1 + 2048 * (9 / 16 - w ^ 2)) (-4096 * v) v := by
        refine ((((hasDerivAt_id v).pow 2).const_sub (9 / 16 : ℝ)).const_mul 2048).const_add 1
          |>.congr_deriv ?_
        dsimp only [id]; ring
      have h2 := ((Real.hasDerivAt_log (ne_of_gt hpos)).comp v h1).const_mul (3 / 64 : ℝ)
      refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
      field_simp [ne_of_gt hpos]
      ring
    have hBump16_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Bump16 := by
      unfold frame6Bump16
      exact (hSymm_sm.comp (contDiff_const.mul contDiff_id)).mul
        (hSymm_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    obtain ⟨hG16_sm, hG16_hd⟩ := hContDiff_prim frame6Bump16 hBump16_sm
    let G16 : ℝ → ℝ := fun x => intervalIntegral frame6Bump16 0 x MeasureTheory.volume
    have hStep16_zero : ∀ x : ℝ, x ≤ 0 → frame6Step16 x = 0 := by
      intro x hx
      unfold frame6Step16
      have hint : intervalIntegral frame6Bump16 0 x MeasureTheory.volume = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · exact intervalIntegral.integral_zero
        · intro u hu
          unfold frame6Bump16
          have hu0 : u ≤ 0 := by rcases Set.mem_uIcc.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
          rw [hSymm_zero _ (by linarith), zero_mul]
      rw [hint, mul_zero]
    have hG16_symm : ∀ x : ℝ, G16 (1 - x) + G16 x = 2 * G16 (1 / 2) := by
      have hdiffH : Differentiable ℝ (fun x => G16 (1 - x) + G16 x) :=
        (hG16_sm.comp (contDiff_const.sub contDiff_id)).differentiable (by simp) |>.add
          (hG16_sm.differentiable (by simp))
      have hderH : ∀ x : ℝ, deriv (fun t => G16 (1 - t) + G16 t) x = 0 := by
        intro x
        have h1 : HasDerivAt (fun t => G16 (1 - t)) (-frame6Bump16 (1 - x)) x := by
          refine ((hG16_hd (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
          ring
        have hsum : HasDerivAt (fun t => G16 (1 - t) + G16 t) (-frame6Bump16 (1 - x) + frame6Bump16 x) x :=
          h1.add (hG16_hd x)
        rw [hsum.deriv]
        unfold frame6Bump16
        rw [show 1 - (1 - x) = x by ring]
        ring
      intro x
      have hc := is_const_of_deriv_eq_zero hdiffH hderH x (1 / 2)
      norm_num at hc
      linarith
    have hG16_one : G16 1 = 15 / 16 := by
      have hG16_0 : G16 0 = 0 := intervalIntegral.integral_same
      have hG16_16 : G16 (1 / 16) = 1 / 32 := by
        let B16 : ℝ → ℝ := fun t => G16 (1 / 32 + t) - G16 (1 / 32 - t) - t
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := B16) (f' := fun _ => (0 : ℝ)) (a := 0) (b := 1 / 32)
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num)] at ht
            have h1 : HasDerivAt (fun s => G16 (1 / 32 + s)) (frame6Bump16 (1 / 32 + t)) t := by
              refine ((hG16_hd (1 / 32 + t)).comp t ((hasDerivAt_id t).const_add (1 / 32))).congr_deriv ?_
              ring
            have h2 : HasDerivAt (fun s => G16 (1 / 32 - s)) (-frame6Bump16 (1 / 32 - t)) t := by
              refine ((hG16_hd (1 / 32 - t)).comp t ((hasDerivAt_id t).const_sub (1 / 32))).congr_deriv ?_
              ring
            refine ((h1.sub h2).sub (hasDerivAt_id t)).congr_deriv ?_
            unfold frame6Bump16
            rw [hSymm_one (16 * (1 - (1 / 32 + t))) (by linarith [ht.2]),
                hSymm_one (16 * (1 - (1 / 32 - t))) (by linarith [ht.1]), mul_one, mul_one]
            have harg : 16 * (1 / 32 - t) = 1 - 16 * (1 / 32 + t) := by ring
            rw [harg, hSymm_symm]
            ring)
          (continuousOn_const.intervalIntegrable)
        rw [intervalIntegral.integral_zero] at hftc
        dsimp only [B16] at hftc
        norm_num [hG16_0] at hftc
        linarith
      have hG16_half : G16 (1 / 2) = 15 / 32 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => G16 t - t) (f' := fun _ => (0 : ℝ)) (a := 1 / 16) (b := 1 / 2)
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num)] at ht
            refine ((hG16_hd t).sub (hasDerivAt_id t)).congr_deriv ?_
            unfold frame6Bump16
            rw [hSymm_one (16 * t) (by linarith [ht.1]),
                hSymm_one (16 * (1 - t)) (by linarith [ht.2])]
            norm_num)
          (continuousOn_const.intervalIntegrable)
        rw [intervalIntegral.integral_zero] at hftc
        linarith
      have hsym0 := hG16_symm 0
      norm_num [hG16_0, hG16_half] at hsym0
      exact hsym0
    have hStep16_symm : ∀ x : ℝ, frame6Step16 (1 - x) = 1 - frame6Step16 x := by
      intro x
      unfold frame6Step16
      have h := hG16_symm x
      have h2 : 2 * G16 (1 / 2) = 15 / 16 := by
        have h0 := hG16_symm 0
        have hG0 : G16 0 = 0 := intervalIntegral.integral_same
        norm_num [hG0, hG16_one] at h0
        linarith
      dsimp only [G16] at h h2
      linarith
    have hStep16_one : ∀ x : ℝ, 1 ≤ x → frame6Step16 x = 1 := by
      intro x hx
      have hle : 1 - x ≤ 0 := by linarith
      have h0 := hStep16_zero (1 - x) hle
      have hs := hStep16_symm x
      linarith
    have hSgn_plateau : ∀ ut ∈ Set.Icc (-27 / 32 : ℝ) (-1 / 4), frame6ShearSgn ut = 1 := by
      intro ut hut
      unfold frame6ShearSgn
      rw [hStep16_one _ (by linarith [hut.1]),
          hStep16_zero _ (by linarith [hut.2]),
          hStep16_zero _ (by linarith [hut.2])]
      norm_num
    have hSgn_odd : ∀ ut : ℝ, frame6ShearSgn (-ut) = -frame6ShearSgn ut := by
      intro ut
      unfold frame6ShearSgn
      have ha1 : (-ut + 5 / 4) / (13 / 32) = 1 - (ut - 27 / 32) / (13 / 32) := by ring
      have ha2 : (-ut + 1 / 4) / (1 / 2) = 1 - (ut + 1 / 4) / (1 / 2) := by ring
      have ha3 : (-ut - 27 / 32) / (13 / 32) = 1 - (ut + 5 / 4) / (13 / 32) := by ring
      rw [ha1, ha2, ha3, hStep16_symm, hStep16_symm, hStep16_symm]
      ring
    let F_G : ℝ → ℝ := fun u =>
      (1 / 2 : ℝ) *
        ((1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) -
         (1 - symmStep ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8))))
    have hFG_sm : ContDiff ℝ (⊤ : ℕ∞) F_G := by
      dsimp only [F_G]
      exact contDiff_const.mul
        ((contDiff_const.sub (hSymm_sm.comp ((contDiff_id.sub contDiff_const).div_const _))).sub
         (contDiff_const.sub (hSymm_sm.comp (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))))
    obtain ⟨hUTG_sm, hUTG_hd⟩ := hContDiff_prim F_G hFG_sm
    have hUTG_eq : frame6UTurnG = fun s => intervalIntegral F_G 0 s MeasureTheory.volume := rfl
    rw [← hUTG_eq] at hUTG_sm hUTG_hd
    have hUTY_sm : ContDiff ℝ (⊤ : ℕ∞) frame6UTurnY := by
      unfold frame6UTurnY
      exact contDiff_const.add (contDiff_const.mul (hSymm_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
    have hFG_odd : ∀ u : ℝ, F_G (Real.pi / 2 - u) = -F_G u := by
      intro u; dsimp only [F_G]; ring_nf
    have hUTG_refl : ∀ s : ℝ, frame6UTurnG (Real.pi / 2 - s) = frame6UTurnG s := by
      have hdiff : Differentiable ℝ (fun s => frame6UTurnG (Real.pi / 2 - s) - frame6UTurnG s) :=
        ((hUTG_sm.comp (contDiff_const.sub contDiff_id)).sub hUTG_sm).differentiable (by simp)
      have hder0 : ∀ s : ℝ, deriv (fun t => frame6UTurnG (Real.pi / 2 - t) - frame6UTurnG t) s = 0 := by
        intro s
        have h1 : HasDerivAt (fun t => frame6UTurnG (Real.pi / 2 - t)) (-F_G (Real.pi / 2 - s)) s := by
          refine ((hUTG_hd (Real.pi / 2 - s)).comp s ((hasDerivAt_id s).const_sub (Real.pi / 2))).congr_deriv ?_
          ring
        have hsub : HasDerivAt (fun t => frame6UTurnG (Real.pi / 2 - t) - frame6UTurnG t)
            (-F_G (Real.pi / 2 - s) - F_G s) s :=
          h1.sub (hUTG_hd s)
        rw [hsub.deriv, hFG_odd s]
        ring
      intro s
      have hc := is_const_of_deriv_eq_zero hdiff hder0 s (Real.pi / 4)
      rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, sub_self] at hc
      linarith
    have hUTY_refl : ∀ s : ℝ, frame6UTurnY (Real.pi / 2 - s) = -frame6UTurnY s := by
      intro s
      unfold frame6UTurnY
      have harg : (Real.pi / 2 - s - Real.pi / 8) / (Real.pi / 4) =
          1 - (s - Real.pi / 8) / (Real.pi / 4) := by
        have : Real.pi / 4 ≠ 0 := by positivity
        field_simp; ring
      rw [harg, hSymm_symm]
      ring
    have hFG_left : ∀ u : ℝ, u ≤ 5 * Real.pi / 16 →
        F_G u = (1 / 2) * (1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) := by
      intro u hu
      dsimp only [F_G]
      have h1 : 1 ≤ (Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [hSymm_one _ h1]
      ring
    have hUTG_germ0 : ∀ s : ℝ, s ≤ Real.pi / 16 → frame6UTurnG s = (1 / 2) * s := by
      intro s hs
      unfold frame6UTurnG
      rw [intervalIntegral.integral_congr (g := fun _ => (1 / 2 : ℝ))]
      · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      · intro u hu
        have hu_le : u ≤ Real.pi / 16 := by
          rcases Set.mem_uIcc.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [Real.pi_pos]
        change F_G u = 1 / 2
        rw [hFG_left u (by linarith [Real.pi_pos]),
            hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
        norm_num
    have hFG_pos_left : ∀ u : ℝ, u < 3 * Real.pi / 16 → 0 < F_G u := by
      intro u hu
      rw [hFG_left u (by linarith [Real.pi_pos])]
      have hlt1 : (u - Real.pi / 16) / (Real.pi / 8) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith [hSymm_lt_one _ hlt1]
    have hFG_nonneg_left : ∀ u : ℝ, u ≤ 5 * Real.pi / 16 → 0 ≤ F_G u := by
      intro u hu
      rw [hFG_left u hu]
      linarith [hSymm_le_one ((u - Real.pi / 16) / (Real.pi / 8))]
    have hFG_zero_mid : ∀ u ∈ Set.Icc (3 * Real.pi / 16) (5 * Real.pi / 16), F_G u = 0 := by
      intro u hu
      rw [hFG_left u hu.2]
      have hge1 : 1 ≤ (u - Real.pi / 16) / (Real.pi / 8) := by
        rw [le_div_iff₀ (by positivity)]; linarith [hu.1]
      rw [hSymm_one _ hge1]; norm_num
    have hUTG_mono_left : MonotoneOn frame6UTurnG (Set.Icc 0 (5 * Real.pi / 16)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hUTG_sm.continuous.continuousOn
      · exact (hUTG_sm.differentiable (by simp)).differentiableOn
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hUTG_hd u).deriv]
        exact hFG_nonneg_left u (le_of_lt hu.2)
    have hUTG_strictMono_left : StrictMonoOn frame6UTurnG (Set.Icc 0 (3 * Real.pi / 16)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hUTG_sm.continuous.continuousOn
      intro u hu
      rw [interior_Icc] at hu
      rw [(hUTG_hd u).deriv]
      exact hFG_pos_left u hu.2
    have hUTG_max : frame6UTurnG (Real.pi / 4) = Real.pi / 16 := by
      have h16 : frame6UTurnG (Real.pi / 16) = Real.pi / 32 := by
        rw [hUTG_germ0 (Real.pi / 16) le_rfl]; ring
      have h316 : frame6UTurnG (3 * Real.pi / 16) = Real.pi / 16 := by
        let N : ℝ → ℝ := fun t =>
          frame6UTurnG (Real.pi / 8 + t) - frame6UTurnG (Real.pi / 8 - t) - (1 / 2) * t
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := N) (f' := fun _ => (0 : ℝ)) (a := 0) (b := Real.pi / 16)
          (fun t ht => by
            rw [Set.uIcc_of_le (by positivity)] at ht
            have h1 : HasDerivAt (fun s => frame6UTurnG (Real.pi / 8 + s)) (F_G (Real.pi / 8 + t)) t := by
              refine ((hUTG_hd (Real.pi / 8 + t)).comp t ((hasDerivAt_id t).const_add (Real.pi / 8))).congr_deriv ?_
              ring
            have h2 : HasDerivAt (fun s => frame6UTurnG (Real.pi / 8 - s)) (-F_G (Real.pi / 8 - t)) t := by
              refine ((hUTG_hd (Real.pi / 8 - t)).comp t ((hasDerivAt_id t).const_sub (Real.pi / 8))).congr_deriv ?_
              ring
            have h3 := ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            rw [hFG_left (Real.pi / 8 + t) (by linarith [ht.2, Real.pi_pos]),
                hFG_left (Real.pi / 8 - t) (by linarith [ht.1, Real.pi_pos])]
            have harg : (Real.pi / 8 - t - Real.pi / 16) / (Real.pi / 8) =
                1 - (Real.pi / 8 + t - Real.pi / 16) / (Real.pi / 8) := by
              have : Real.pi / 8 ≠ 0 := by positivity
              field_simp; ring
            rw [harg, hSymm_symm]
            ring)
          (continuousOn_const.intervalIntegrable)
        rw [intervalIntegral.integral_zero] at hftc
        dsimp only [N] at hftc
        have hp1 : Real.pi / 8 + Real.pi / 16 = 3 * Real.pi / 16 := by ring
        have hp2 : Real.pi / 8 - Real.pi / 16 = Real.pi / 16 := by ring
        have hp0a : Real.pi / 8 + 0 = Real.pi / 8 := by ring
        have hp0b : Real.pi / 8 - 0 = Real.pi / 8 := by ring
        rw [hp1, hp2, hp0a, hp0b] at hftc
        linarith
      have hconst_mid := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := frame6UTurnG) (f' := fun _ => (0 : ℝ)) (a := 3 * Real.pi / 16) (b := Real.pi / 4)
        (fun t ht => by
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
          refine (hUTG_hd t).congr_deriv ?_
          exact hFG_zero_mid t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
        (continuousOn_const.intervalIntegrable)
      rw [intervalIntegral.integral_zero] at hconst_mid
      linarith
    have hUTG_le_max : ∀ s ∈ Set.Icc 0 (Real.pi / 2), frame6UTurnG s ≤ Real.pi / 16 := by
      intro s hs
      rcases le_or_gt s (Real.pi / 4) with hs4 | hs4
      · rw [← hUTG_max]
        exact hUTG_mono_left ⟨hs.1, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hs4
      · rw [← hUTG_refl s, ← hUTG_max]
        exact hUTG_mono_left ⟨by linarith [hs.2], by linarith [hs4, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
    have hUTG_pos_open : ∀ s ∈ Set.Ioo 0 (Real.pi / 2), 0 < frame6UTurnG s := by
      intro s hs
      have h0 : frame6UTurnG 0 = 0 := intervalIntegral.integral_same
      rcases le_or_gt s (Real.pi / 4) with hs4 | hs4
      · rcases lt_or_ge s (3 * Real.pi / 16) with hs3 | hs3
        · rw [← h0]
          exact hUTG_strictMono_left ⟨le_rfl, by positivity⟩ ⟨le_of_lt hs.1, le_of_lt hs3⟩ hs.1
        · calc (0 : ℝ) < frame6UTurnG (3 * Real.pi / 16) := by
                rw [← h0]
                exact hUTG_strictMono_left ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
            _ ≤ frame6UTurnG s :=
                hUTG_mono_left ⟨by positivity, by linarith [Real.pi_pos]⟩
                  ⟨le_of_lt hs.1, by linarith [hs4, Real.pi_pos]⟩ hs3
      · rw [← hUTG_refl s]
        have hs' : Real.pi / 2 - s ∈ Set.Ioo 0 (Real.pi / 4) := ⟨by linarith [hs.2], by linarith [hs4]⟩
        rcases lt_or_ge (Real.pi / 2 - s) (3 * Real.pi / 16) with hs3 | hs3
        · rw [← h0]
          exact hUTG_strictMono_left ⟨le_rfl, by positivity⟩ ⟨le_of_lt hs'.1, le_of_lt hs3⟩ hs'.1
        · calc (0 : ℝ) < frame6UTurnG (3 * Real.pi / 16) := by
                rw [← h0]
                exact hUTG_strictMono_left ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
            _ ≤ frame6UTurnG (Real.pi / 2 - s) :=
                hUTG_mono_left ⟨by positivity, by linarith [Real.pi_pos]⟩
                  ⟨le_of_lt hs'.1, by linarith [hs'.2, Real.pi_pos]⟩ hs3
    have hUTG_mid_gt : ∀ s ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8), 5 / 32 < frame6UTurnG s := by
      have hpi8 : 5 / 32 < frame6UTurnG (Real.pi / 8) := by
        have h16 : frame6UTurnG (Real.pi / 16) = Real.pi / 32 := by
          rw [hUTG_germ0 (Real.pi / 16) le_rfl]; ring
        have h_int1 : (7 / 16 : ℝ) * (Real.pi / 32) ≤
            frame6UTurnG (3 * Real.pi / 32) - frame6UTurnG (Real.pi / 16) := by
          have hftc : intervalIntegral F_G (Real.pi / 16) (3 * Real.pi / 32) MeasureTheory.volume =
              frame6UTurnG (3 * Real.pi / 32) - frame6UTurnG (Real.pi / 16) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hUTG_hd t)
              (hFG_sm.continuous.intervalIntegrable _ _)
          rw [← hftc]
          have hconst : (7 / 16 : ℝ) * (Real.pi / 32) =
              intervalIntegral (fun _ => (7 / 16 : ℝ)) (Real.pi / 16) (3 * Real.pi / 32) MeasureTheory.volume := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hconst]
          apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            continuousOn_const.intervalIntegrable (hFG_sm.continuous.intervalIntegrable _ _)
          intro u hu
          rw [hFG_left u (by linarith [hu.2, Real.pi_pos])]
          have hx : (u - Real.pi / 16) / (Real.pi / 8) ∈ Set.Icc (0 : ℝ) (1 / 4) := by
            constructor
            · exact div_nonneg (by linarith [hu.1]) (by positivity)
            · rw [div_le_iff₀ (by positivity)]; linarith [hu.2]
          have := hSymm_lt_eighth _ hx
          linarith
        have h_int2 : (1 / 4 : ℝ) * (Real.pi / 32) ≤
            frame6UTurnG (Real.pi / 8) - frame6UTurnG (3 * Real.pi / 32) := by
          have hftc : intervalIntegral F_G (3 * Real.pi / 32) (Real.pi / 8) MeasureTheory.volume =
              frame6UTurnG (Real.pi / 8) - frame6UTurnG (3 * Real.pi / 32) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hUTG_hd t)
              (hFG_sm.continuous.intervalIntegrable _ _)
          rw [← hftc]
          have hconst : (1 / 4 : ℝ) * (Real.pi / 32) =
              intervalIntegral (fun _ => (1 / 4 : ℝ)) (3 * Real.pi / 32) (Real.pi / 8) MeasureTheory.volume := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hconst]
          apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            continuousOn_const.intervalIntegrable (hFG_sm.continuous.intervalIntegrable _ _)
          intro u hu
          rw [hFG_left u (by linarith [hu.2, Real.pi_pos])]
          have hx_le : (u - Real.pi / 16) / (Real.pi / 8) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith [hu.2]
          have := hSymm_mono hx_le
          rw [hSymm_half] at this
          linarith
        linarith [Real.pi_gt_d2]
      intro s hs
      rcases le_or_gt s (Real.pi / 4) with hs4 | hs4
      · calc (5 / 32 : ℝ) < frame6UTurnG (Real.pi / 8) := hpi8
          _ ≤ frame6UTurnG s :=
            hUTG_mono_left ⟨by positivity, by linarith [Real.pi_pos]⟩
              ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs4, Real.pi_pos]⟩ hs.1
      · rw [← hUTG_refl s]
        calc (5 / 32 : ℝ) < frame6UTurnG (Real.pi / 8) := hpi8
          _ ≤ frame6UTurnG (Real.pi / 2 - s) :=
            hUTG_mono_left ⟨by positivity, by linarith [Real.pi_pos]⟩
              ⟨by linarith [hs.2], by linarith [hs4, Real.pi_pos]⟩ (by linarith [hs.2])
    have hG1_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Gamma1Sheared := by
      unfold frame6Gamma1Sheared frame6Gamma1
      have hs1 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => -1 + frame6UTurnG (θ - Real.pi / 2)) :=
        contDiff_const.add (hUTG_sm.comp (contDiff_id.sub contDiff_const))
      have hs2 : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => frame6UTurnY (θ - Real.pi / 2)) :=
        hUTY_sm.comp (contDiff_id.sub contDiff_const)
      exact (hs1.add (hPhi_sm.comp hs2)).prodMk hs2
    have hG2_eq : ∀ θ : ℝ, frame6Gamma2Sheared θ = -frame6Gamma1Sheared (θ - Real.pi) := by
      intro θ
      unfold frame6Gamma2Sheared frame6Gamma1Sheared frame6Gamma2 frame6Gamma1
      have hs_eq : θ - 3 * Real.pi / 2 = θ - Real.pi - Real.pi / 2 := by ring
      dsimp only
      rw [hs_eq, hPhi_even]
      ext <;> dsimp only [Prod.fst_neg, Prod.snd_neg] <;> ring
    have hG2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Gamma2Sheared := by
      rw [show frame6Gamma2Sheared = fun θ => -frame6Gamma1Sheared (θ - Real.pi) from funext hG2_eq]
      exact (hG1_sm.comp (contDiff_id.sub contDiff_const)).neg
    have hG1_refl : ∀ s : ℝ,
        frame6Gamma1Sheared (Real.pi - s) =
          ((frame6Gamma1Sheared (Real.pi / 2 + s)).1, -(frame6Gamma1Sheared (Real.pi / 2 + s)).2) := by
      intro s
      unfold frame6Gamma1Sheared frame6Gamma1
      have h1 : Real.pi - s - Real.pi / 2 = Real.pi / 2 - s := by ring
      have h2 : Real.pi / 2 + s - Real.pi / 2 = s := by ring
      dsimp only
      rw [h1, h2, hUTG_refl s, hUTY_refl s, hPhi_even]
    have hGam_germ : ∀ s : ℝ, |s| < Real.pi / 16 →
        frame6Gamma1Sheared (Real.pi / 2 + s) = (-1 + (1 / 2) * s, -3 / 4) ∧
        frame6Gamma1Sheared (Real.pi + s) = (-1 - (1 / 2) * s, 3 / 4) ∧
        frame6Gamma2Sheared (3 * Real.pi / 2 + s) = (1 - (1 / 2) * s, 3 / 4) ∧
        frame6Gamma2Sheared (2 * Real.pi + s) = (1 + (1 / 2) * s, -3 / 4) := by
      intro s hs
      rw [abs_lt] at hs
      have hg1 : ∀ t : ℝ, -Real.pi / 16 < t → t < Real.pi / 16 →
          frame6Gamma1Sheared (Real.pi / 2 + t) = (-1 + (1 / 2) * t, -3 / 4) := by
        intro t _ ht_hi
        unfold frame6Gamma1Sheared frame6Gamma1
        dsimp only
        rw [show Real.pi / 2 + t - Real.pi / 2 = t by ring, hUTG_germ0 t (le_of_lt ht_hi)]
        have hy : frame6UTurnY t = -3 / 4 := by
          unfold frame6UTurnY
          rw [hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (by positivity))]
          ring
        rw [hy, hPhi_end.1, add_zero]
      have hc1 := hg1 s (by linarith [hs.1]) hs.2
      have hc2 : frame6Gamma1Sheared (Real.pi + s) = (-1 - (1 / 2) * s, 3 / 4) := by
        rw [show Real.pi + s = Real.pi - (-s) by ring, hG1_refl (-s),
            hg1 (-s) (by linarith) (by linarith)]
        ext <;> dsimp only <;> ring
      refine ⟨hc1, hc2, ?_, ?_⟩
      · rw [hG2_eq, show 3 * Real.pi / 2 + s - Real.pi = Real.pi / 2 + s by ring, hc1]
        ext <;> dsimp only [Prod.fst_neg, Prod.snd_neg] <;> ring
      · rw [hG2_eq, show 2 * Real.pi + s - Real.pi = Real.pi + s by ring, hc2]
        ext <;> dsimp only [Prod.fst_neg, Prod.snd_neg] <;> ring
    have hEnds := hGam_germ 0 (by rw [abs_zero]; positivity)
    have hG1_0 : frame6Gamma1Sheared (Real.pi / 2) = (-1, -3 / 4) := by
      rw [show Real.pi / 2 = Real.pi / 2 + 0 by ring, hEnds.1]
      ext <;> norm_num
    have hG1_1 : frame6Gamma1Sheared Real.pi = (-1, 3 / 4) := by
      rw [show Real.pi = Real.pi + 0 by ring, hEnds.2.1]
      ext <;> norm_num
    have hG2_0 : frame6Gamma2Sheared (3 * Real.pi / 2) = (1, 3 / 4) := by
      rw [show 3 * Real.pi / 2 = 3 * Real.pi / 2 + 0 by ring, hEnds.2.2.1]
      ext <;> norm_num
    have hG2_1 : frame6Gamma2Sheared (2 * Real.pi) = (1, -3 / 4) := by
      rw [show 2 * Real.pi = 2 * Real.pi + 0 by ring, hEnds.2.2.2]
      ext <;> norm_num
    have hG1_inj : Set.InjOn frame6Gamma1Sheared (Set.Icc (Real.pi / 2) Real.pi) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      let s₁ := θ₁ - Real.pi / 2
      let s₂ := θ₂ - Real.pi / 2
      have hs₁ : s₁ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by dsimp only [s₁]; linarith [hθ₁.1], by dsimp only [s₁]; linarith [hθ₁.2]⟩
      have hs₂ : s₂ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by dsimp only [s₂]; linarith [hθ₂.1], by dsimp only [s₂]; linarith [hθ₂.2]⟩
      have heq_y : frame6UTurnY s₁ = frame6UTurnY s₂ := congr_arg Prod.snd heq
      have heq_g : frame6UTurnG s₁ = frame6UTurnG s₂ := by
        have heq_x := congr_arg Prod.fst heq
        unfold frame6Gamma1Sheared frame6Gamma1 at heq_x
        dsimp only at heq_x
        change -1 + frame6UTurnG s₁ + frame6ShearPhi (frame6UTurnY s₁) =
          -1 + frame6UTurnG s₂ + frame6ShearPhi (frame6UTurnY s₂) at heq_x
        rw [heq_y] at heq_x
        linarith
      have hy_low : ∀ s : ℝ, frame6UTurnY s = -3 / 4 ↔ s ≤ Real.pi / 8 := by
        intro s
        unfold frame6UTurnY
        constructor
        · intro hy
          have hs0 : symmStep ((s - Real.pi / 8) / (Real.pi / 4)) = 0 := by linarith
          by_contra hgt
          have hpos : 0 < symmStep ((s - Real.pi / 8) / (Real.pi / 4)) :=
            hSymm_pos _ (div_pos (by linarith [lt_of_not_ge hgt]) (by positivity))
          linarith
        · intro hle
          rw [hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
          ring
      have hy_high : ∀ s : ℝ, frame6UTurnY s = 3 / 4 ↔ 3 * Real.pi / 8 ≤ s := by
        intro s
        unfold frame6UTurnY
        constructor
        · intro hy
          have hs1 : symmStep ((s - Real.pi / 8) / (Real.pi / 4)) = 1 := by linarith
          by_contra hlt
          have hlt1 : symmStep ((s - Real.pi / 8) / (Real.pi / 4)) < 1 :=
            hSymm_lt_one _ ((div_lt_one (by positivity)).mpr (by linarith [lt_of_not_ge hlt]))
          linarith
        · intro hge
          rw [hSymm_one _ ((le_div_iff₀ (by positivity)).mpr (by linarith))]
          ring
      suffices hs_eq : s₁ = s₂ by dsimp only [s₁, s₂] at hs_eq; linarith
      rcases le_or_gt s₁ (Real.pi / 8) with h1_lo | h1_gt
      · have hs₂_lo : s₂ ≤ Real.pi / 8 := (hy_low s₂).mp (heq_y.symm.trans ((hy_low s₁).mpr h1_lo))
        exact hUTG_strictMono_left.injOn ⟨hs₁.1, by linarith [Real.pi_pos]⟩
          ⟨hs₂.1, by linarith [Real.pi_pos]⟩ heq_g
      · rcases le_or_gt (3 * Real.pi / 8) s₁ with h1_hi | h1_mid
        · have hs₂_hi : 3 * Real.pi / 8 ≤ s₂ := (hy_high s₂).mp (heq_y.symm.trans ((hy_high s₁).mpr h1_hi))
          have hg_refl : frame6UTurnG (Real.pi / 2 - s₁) = frame6UTurnG (Real.pi / 2 - s₂) := by
            rw [hUTG_refl, hUTG_refl, heq_g]
          have hsub := hUTG_strictMono_left.injOn
            ⟨by linarith [hs₁.2], by linarith [h1_hi, Real.pi_pos]⟩
            ⟨by linarith [hs₂.2], by linarith [hs₂_hi, Real.pi_pos]⟩ hg_refl
          linarith
        · have hs₂_gt : Real.pi / 8 < s₂ := by
            by_contra hle; exact (not_le_of_gt h1_gt) ((hy_low s₁).mp (heq_y.trans ((hy_low s₂).mpr (le_of_not_gt hle))))
          have hs₂_lt : s₂ < 3 * Real.pi / 8 := by
            by_contra hge
            exact (not_le_of_gt h1_mid) ((hy_high s₁).mp (heq_y.trans ((hy_high s₂).mpr (le_of_not_gt hge))))
          unfold frame6UTurnY at heq_y
          have hsym_eq : symmStep ((s₁ - Real.pi / 8) / (Real.pi / 4)) =
              symmStep ((s₂ - Real.pi / 8) / (Real.pi / 4)) := by linarith
          have harg_eq := hSymm_strictMono.injOn
            ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
            ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
            hsym_eq
          have : Real.pi / 4 ≠ 0 := by positivity
          field_simp at harg_eq
          linarith
    have hG2_inj : Set.InjOn frame6Gamma2Sheared (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      rw [hG2_eq θ₁, hG2_eq θ₂, neg_inj] at heq
      have := hG1_inj ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
        ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩ heq
      linarith
    have hG1_mem : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        (frame6Gamma1Sheared θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        (frame6Gamma1Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro θ hθ
      let s := θ - Real.pi / 2
      have hs : s ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by dsimp only [s]; linarith [hθ.1], by dsimp only [s]; linarith [hθ.2]⟩
      have hy_mem : frame6UTurnY s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
        unfold frame6UTurnY
        have h0 := hSymm_nonneg ((s - Real.pi / 8) / (Real.pi / 4))
        have h1 := hSymm_le_one ((s - Real.pi / 8) / (Real.pi / 4))
        exact ⟨by linarith, by linarith⟩
      obtain ⟨hphi_lo, hphi_hi⟩ := hPhi_bounds (frame6UTurnY s) hy_mem
      have hg_pos : 0 < frame6UTurnG s := hUTG_pos_open s hs
      have hg_le : frame6UTurnG s ≤ Real.pi / 16 := hUTG_le_max s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      unfold frame6Gamma1Sheared frame6Gamma1
      dsimp only
      refine ⟨⟨?_, ?_⟩, hy_mem⟩
      · change -1 < -1 + frame6UTurnG s + frame6ShearPhi (frame6UTurnY s)
        linarith
      · change -1 + frame6UTurnG s + frame6ShearPhi (frame6UTurnY s) < -1 / 4
        linarith [Real.pi_lt_d2]
    have hG2_mem : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        (frame6Gamma2Sheared θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
        (frame6Gamma2Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro θ hθ
      rw [hG2_eq θ]
      obtain ⟨h1, h2⟩ := hG1_mem (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact ⟨⟨by dsimp only [Prod.fst_neg]; linarith [h1.2],
              by dsimp only [Prod.fst_neg]; linarith [h1.1]⟩,
             ⟨by dsimp only [Prod.snd_neg]; linarith [h2.2],
              by dsimp only [Prod.snd_neg]; linarith [h2.1]⟩⟩
    have hRec1 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        frame6BoxShear1 (frame6Gamma1Sheared θ).1 (frame6Gamma1Sheared θ).2 = (frame6Gamma1 θ).1 := by
      intro θ hθ
      let s := θ - Real.pi / 2
      unfold frame6Gamma1Sheared frame6Gamma1 frame6BoxShear1
      dsimp only
      change -1 + frame6UTurnG s + frame6ShearPhi (frame6UTurnY s) -
        frame6ShearSgn (-1 + frame6UTurnG s + frame6ShearPhi (frame6UTurnY s)) *
          frame6ShearPhi (frame6UTurnY s) = -1 + frame6UTurnG s
      rcases le_or_gt s (Real.pi / 8) with hs_lo | hs_gt
      · have hy : frame6UTurnY s = -3 / 4 := by
          unfold frame6UTurnY
          rw [hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]; ring
        rw [hy, hPhi_end.1]; ring
      · rcases le_or_gt (3 * Real.pi / 8) s with hs_hi | hs_mid
        · have hy : frame6UTurnY s = 3 / 4 := by
            unfold frame6UTurnY
            rw [hSymm_one _ ((le_div_iff₀ (by positivity)).mpr (by linarith))]; ring
          rw [hy, hPhi_end.2]; ring
        · have hg_gt := hUTG_mid_gt s ⟨le_of_lt hs_gt, le_of_lt hs_mid⟩
          have hg_le := hUTG_le_max s ⟨by dsimp only [s]; linarith [hθ.1], by dsimp only [s]; linarith [hθ.2]⟩
          have hy_mem : frame6UTurnY s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
            unfold frame6UTurnY
            exact ⟨by linarith [hSymm_nonneg ((s - Real.pi / 8) / (Real.pi / 4))],
                   by linarith [hSymm_le_one ((s - Real.pi / 8) / (Real.pi / 4))]⟩
          obtain ⟨hp_lo, hp_hi⟩ := hPhi_bounds (frame6UTurnY s) hy_mem
          have hut_mem : -1 + frame6UTurnG s + frame6ShearPhi (frame6UTurnY s) ∈
              Set.Icc (-27 / 32 : ℝ) (-1 / 4) :=
            ⟨by linarith, by linarith [Real.pi_lt_d2]⟩
          rw [hSgn_plateau _ hut_mem]
          ring
    have hRec2 : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        frame6BoxShear1 (frame6Gamma2Sheared θ).1 (frame6Gamma2Sheared θ).2 = (frame6Gamma2 θ).1 := by
      intro θ hθ
      rw [hG2_eq θ]
      have hr1 := hRec1 (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      unfold frame6BoxShear1 at hr1 ⊢
      dsimp only [Prod.fst_neg, Prod.snd_neg]
      rw [hSgn_odd, hPhi_even]
      have hg2 : (frame6Gamma2 θ).1 = -(frame6Gamma1 (θ - Real.pi)).1 := by
        unfold frame6Gamma2 frame6Gamma1
        dsimp only
        rw [show θ - 3 * Real.pi / 2 = θ - Real.pi - Real.pi / 2 by ring]
        ring
      rw [hg2]
      linarith
    have hG1_deriv : ∀ θ : ℝ,
        deriv frame6Gamma1Sheared θ =
          (deriv (fun t => (frame6Gamma1Sheared t).1) θ,
           deriv (fun t => (frame6Gamma1Sheared t).2) θ) := by
      intro θ
      exact ((((contDiff_fst.comp hG1_sm).differentiable (by simp) θ).hasDerivAt).prodMk
        (((contDiff_snd.comp hG1_sm).differentiable (by simp) θ).hasDerivAt)).deriv
    have hG2_deriv : ∀ θ : ℝ,
        deriv frame6Gamma2Sheared θ = -deriv frame6Gamma1Sheared (θ - Real.pi) := by
      intro θ
      have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun r => (frame6Gamma1Sheared r).1) := contDiff_fst.comp hG1_sm
      have hv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun r => (frame6Gamma1Sheared r).2) := contDiff_snd.comp hG1_sm
      have hd_u : HasDerivAt (fun r => (frame6Gamma2Sheared r).1)
          (-deriv (fun r => (frame6Gamma1Sheared r).1) (θ - Real.pi)) θ := by
        have heq_u : (fun r => (frame6Gamma2Sheared r).1) =
            fun r => -(frame6Gamma1Sheared (r - Real.pi)).1 :=
          funext fun r => by rw [hG2_eq r]; rfl
        rw [heq_u]
        refine (((hu_sm.differentiable (by simp) (θ - Real.pi)).hasDerivAt.comp θ
          ((hasDerivAt_id θ).sub_const Real.pi)).neg).congr_deriv ?_
        ring
      have hd_v : HasDerivAt (fun r => (frame6Gamma2Sheared r).2)
          (-deriv (fun r => (frame6Gamma1Sheared r).2) (θ - Real.pi)) θ := by
        have heq_v : (fun r => (frame6Gamma2Sheared r).2) =
            fun r => -(frame6Gamma1Sheared (r - Real.pi)).2 :=
          funext fun r => by rw [hG2_eq r]; rfl
        rw [heq_v]
        refine (((hv_sm.differentiable (by simp) (θ - Real.pi)).hasDerivAt.comp θ
          ((hasDerivAt_id θ).sub_const Real.pi)).neg).congr_deriv ?_
        ring
      rw [(hd_u.prodMk hd_v).deriv, hG1_deriv (θ - Real.pi)]
      rfl
    have hG1_refl_deriv : ∀ s : ℝ,
        deriv frame6Gamma1Sheared (Real.pi - s) =
          (-(deriv frame6Gamma1Sheared (Real.pi / 2 + s)).1,
           (deriv frame6Gamma1Sheared (Real.pi / 2 + s)).2) := by
      intro s
      have hu_eq : ∀ t : ℝ, (frame6Gamma1Sheared (Real.pi - t)).1 =
          (frame6Gamma1Sheared (Real.pi / 2 + t)).1 := fun t => by rw [hG1_refl t]
      have hv_eq : ∀ t : ℝ, (frame6Gamma1Sheared (Real.pi - t)).2 =
          -(frame6Gamma1Sheared (Real.pi / 2 + t)).2 := fun t => by rw [hG1_refl t]
      have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun r => (frame6Gamma1Sheared r).1) := contDiff_fst.comp hG1_sm
      have hv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun r => (frame6Gamma1Sheared r).2) := contDiff_snd.comp hG1_sm
      have hd_u1 : HasDerivAt (fun t => (frame6Gamma1Sheared (Real.pi - t)).1)
          (-deriv (fun r => (frame6Gamma1Sheared r).1) (Real.pi - s)) s := by
        refine ((hu_sm.differentiable (by simp) (Real.pi - s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_sub Real.pi)).congr_deriv ?_
        ring
      have hd_u2 : HasDerivAt (fun t => (frame6Gamma1Sheared (Real.pi / 2 + t)).1)
          (deriv (fun r => (frame6Gamma1Sheared r).1) (Real.pi / 2 + s)) s := by
        refine ((hu_sm.differentiable (by simp) (Real.pi / 2 + s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_add (Real.pi / 2))).congr_deriv ?_
        ring
      have hd_v1 : HasDerivAt (fun t => (frame6Gamma1Sheared (Real.pi - t)).2)
          (-deriv (fun r => (frame6Gamma1Sheared r).2) (Real.pi - s)) s := by
        refine ((hv_sm.differentiable (by simp) (Real.pi - s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_sub Real.pi)).congr_deriv ?_
        ring
      have hd_v2 : HasDerivAt (fun t => -(frame6Gamma1Sheared (Real.pi / 2 + t)).2)
          (-deriv (fun r => (frame6Gamma1Sheared r).2) (Real.pi / 2 + s)) s := by
        refine (((hv_sm.differentiable (by simp) (Real.pi / 2 + s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_add (Real.pi / 2))).neg).congr_deriv ?_
        ring
      rw [funext hu_eq] at hd_u1
      rw [funext hv_eq] at hd_v1
      have eq1 := hd_u1.unique hd_u2
      have eq2 := hd_v1.unique hd_v2
      rw [hG1_deriv (Real.pi - s), hG1_deriv (Real.pi / 2 + s)]
      ext <;> dsimp only <;> linarith
    have hG1_d2_zero : ∀ s ≤ Real.pi / 8, (deriv frame6Gamma1Sheared (Real.pi / 2 + s)).2 = 0 := by
      intro s hs
      rw [hG1_deriv]
      dsimp only
      have hy_hd : HasDerivAt (fun t : ℝ => (frame6Gamma1Sheared t).2)
          ((6 / Real.pi) * deriv symmStep ((Real.pi / 2 + s - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4)))
          (Real.pi / 2 + s) := by
        change HasDerivAt (fun t : ℝ => -(3 / 4 : ℝ) +
          (3 / 2 : ℝ) * symmStep ((t - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))) _ _
        have harg : HasDerivAt (fun t : ℝ => (t - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))
            (1 / (Real.pi / 4)) (Real.pi / 2 + s) := by
          simpa using (((hasDerivAt_id (Real.pi / 2 + s)).sub_const (Real.pi / 2)).sub_const (Real.pi / 8)).div_const (Real.pi / 4)
        have h1 := ((hSymm_sm.differentiable (by simp) _).hasDerivAt.comp (Real.pi / 2 + s) harg).const_mul (3 / 2 : ℝ)
        refine (h1.const_add (-(3 / 4 : ℝ))).congr_deriv ?_
        have : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp; ring
      rw [hy_hd.deriv]
      rcases lt_or_eq_of_le hs with hslt | rfl
      · have hneg : (Real.pi / 2 + s - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by positivity)
        have hev : symmStep =ᶠ[nhds ((Real.pi / 2 + s - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))]
            fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht using hSymm_zero t (le_of_lt ht)
        rw [hev.deriv_eq, deriv_const, mul_zero]
      · have h0 : (Real.pi / 2 + Real.pi / 8 - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4) = 0 := by
          have : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          field_simp; ring
        rw [h0, hSymm_deriv_zero_end.1, mul_zero]
    have hG1_star : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        0 < ((frame6Gamma1Sheared θ).1 + 1) * (deriv frame6Gamma1Sheared θ).2 -
            (frame6Gamma1Sheared θ).2 * (deriv frame6Gamma1Sheared θ).1 := by
      have hstar_half : ∀ s ∈ Set.Icc 0 (Real.pi / 4),
          0 < ((frame6Gamma1Sheared (Real.pi / 2 + s)).1 + 1) *
                (deriv frame6Gamma1Sheared (Real.pi / 2 + s)).2 -
              (frame6Gamma1Sheared (Real.pi / 2 + s)).2 *
                (deriv frame6Gamma1Sheared (Real.pi / 2 + s)).1 := by
        intro s hs
        have hd2_hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => (frame6Gamma1Sheared r).2)
            ((6 / Real.pi) * deriv symmStep ((t - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))) t := by
          intro t
          change HasDerivAt (fun r : ℝ => -(3 / 4 : ℝ) +
            (3 / 2 : ℝ) * symmStep ((r - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))) _ t
          have harg : HasDerivAt (fun r : ℝ => (r - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))
              (1 / (Real.pi / 4)) t := by
            simpa using (((hasDerivAt_id t).sub_const (Real.pi / 2)).sub_const (Real.pi / 8)).div_const (Real.pi / 4)
          refine (((hSymm_sm.differentiable (by simp) _).hasDerivAt.comp t harg).const_mul (3 / 2 : ℝ)
            |>.const_add (-(3 / 4 : ℝ))).congr_deriv ?_
          have : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          field_simp; ring
        rcases le_or_gt s (Real.pi / 8) with hs_lo | hs_gt
        · rw [hG1_d2_zero s hs_lo, mul_zero, zero_sub]
          have hy_val : (frame6Gamma1Sheared (Real.pi / 2 + s)).2 = -3 / 4 := by
            unfold frame6Gamma1Sheared frame6Gamma1 frame6UTurnY
            dsimp only
            rw [show Real.pi / 2 + s - Real.pi / 2 = s by ring,
                hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
            ring
          have hd1_val : (deriv frame6Gamma1Sheared (Real.pi / 2 + s)).1 = F_G s := by
            rw [hG1_deriv]; dsimp only
            have hd_g : HasDerivAt (fun r => -1 + frame6UTurnG (r - Real.pi / 2)) (F_G s) (Real.pi / 2 + s) := by
              have hsub : HasDerivAt (fun r => r - Real.pi / 2) 1 (Real.pi / 2 + s) :=
                (hasDerivAt_id (Real.pi / 2 + s)).sub_const (Real.pi / 2)
              refine (((hUTG_hd (Real.pi / 2 + s - Real.pi / 2)).comp (Real.pi / 2 + s) hsub).const_add (-1)).congr_deriv ?_
              rw [show Real.pi / 2 + s - Real.pi / 2 = s by ring, mul_one]
            have hd_phi : HasDerivAt (fun r => frame6ShearPhi (frame6UTurnY (r - Real.pi / 2))) 0 (Real.pi / 2 + s) := by
              have h1 := ((hPhi_sm.differentiable (by simp) _).hasDerivAt).comp (Real.pi / 2 + s)
                (hd2_hd (Real.pi / 2 + s))
              have hd20 : (6 / Real.pi) * deriv symmStep ((Real.pi / 2 + s - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4)) = 0 := by
                rw [← (hd2_hd (Real.pi / 2 + s)).deriv]
                have := hG1_d2_zero s hs_lo
                rw [hG1_deriv] at this
                exact this
              rw [hd20, mul_zero] at h1
              exact h1
            have htot : HasDerivAt (fun t => (frame6Gamma1Sheared t).1) (F_G s + 0) (Real.pi / 2 + s) :=
              hd_g.add hd_phi
            exact htot.deriv.trans (add_zero _)
          rw [hy_val, hd1_val]
          have hfg_ge : 1 / 4 ≤ F_G s := by
            rw [hFG_left s (by linarith [Real.pi_pos])]
            have hx_le : (s - Real.pi / 16) / (Real.pi / 8) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have := hSymm_mono hx_le
            rw [hSymm_half] at this
            linarith
          linarith
        · have hx2_mem : (s - Real.pi / 8) / (Real.pi / 4) ∈ Set.Ioo (0 : ℝ) 1 := by
            refine ⟨div_pos (by linarith) (by positivity), ?_⟩
            rw [div_lt_one (by positivity)]; linarith [hs.2, Real.pi_pos]
          have hx2_le_half : (s - Real.pi / 8) / (Real.pi / 4) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith [hs.2]
          have hy_open : frame6UTurnY s ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) := by
            unfold frame6UTurnY
            exact ⟨by linarith [hSymm_pos _ hx2_mem.1], by linarith [hSymm_lt_one _ hx2_mem.2]⟩
          have hy_nonpos : frame6UTurnY s ≤ 0 := by
            unfold frame6UTurnY
            have := hSymm_mono hx2_le_half
            rw [hSymm_half] at this
            linarith
          have hu1_pos : 0 < (frame6Gamma1Sheared (Real.pi / 2 + s)).1 + 1 := by
            unfold frame6Gamma1Sheared frame6Gamma1
            dsimp only
            rw [show Real.pi / 2 + s - Real.pi / 2 = s by ring]
            have hg_gt := hUTG_mid_gt s ⟨le_of_lt hs_gt, by linarith [hs.2, Real.pi_pos]⟩
            have hp_nonneg := (hPhi_bounds (frame6UTurnY s) ⟨le_of_lt hy_open.1, le_of_lt hy_open.2⟩).1
            linarith
          have hd2_pos : 0 < (deriv frame6Gamma1Sheared (Real.pi / 2 + s)).2 := by
            rw [hG1_deriv]; dsimp only
            rw [(hd2_hd (Real.pi / 2 + s)).deriv,
                show Real.pi / 2 + s - Real.pi / 2 - Real.pi / 8 = s - Real.pi / 8 by ring]
            exact mul_pos (by positivity) (hSymm_deriv_pos _ hx2_mem)
          have hd1_nonneg : 0 ≤ (deriv frame6Gamma1Sheared (Real.pi / 2 + s)).1 := by
            rw [hG1_deriv]; dsimp only
            have hd_g : HasDerivAt (fun r => -1 + frame6UTurnG (r - Real.pi / 2)) (F_G s) (Real.pi / 2 + s) := by
              have hsub : HasDerivAt (fun r => r - Real.pi / 2) 1 (Real.pi / 2 + s) :=
                (hasDerivAt_id (Real.pi / 2 + s)).sub_const (Real.pi / 2)
              refine (((hUTG_hd (Real.pi / 2 + s - Real.pi / 2)).comp (Real.pi / 2 + s) hsub).const_add (-1)).congr_deriv ?_
              rw [show Real.pi / 2 + s - Real.pi / 2 = s by ring, mul_one]
            have hy_eq : frame6UTurnY (Real.pi / 2 + s - Real.pi / 2) = frame6UTurnY s := by
              rw [show Real.pi / 2 + s - Real.pi / 2 = s by ring]
            have hd_phi := (hPhi_hd (frame6UTurnY (Real.pi / 2 + s - Real.pi / 2))
                (by rw [hy_eq]; exact hy_open)).comp (Real.pi / 2 + s) (hd2_hd (Real.pi / 2 + s))
            have htot : HasDerivAt (fun t => (frame6Gamma1Sheared t).1) _ (Real.pi / 2 + s) :=
              hd_g.add hd_phi
            rw [htot.deriv, hy_eq,
                show Real.pi / 2 + s - Real.pi / 2 - Real.pi / 8 = s - Real.pi / 8 by ring]
            have hfg0 := hFG_nonneg_left s (by linarith [hs.2, Real.pi_pos])
            have hphi_p_nonneg : 0 ≤ -192 * frame6UTurnY s / (1 + 2048 * (9 / 16 - (frame6UTurnY s) ^ 2)) :=
              div_nonneg (by linarith [hy_nonpos]) (by nlinarith [hy_open.1, hy_open.2])
            have hd2_p : 0 < (6 / Real.pi) * deriv symmStep ((s - Real.pi / 8) / (Real.pi / 4)) :=
              mul_pos (by positivity) (hSymm_deriv_pos _ hx2_mem)
            exact add_nonneg hfg0 (mul_nonneg hphi_p_nonneg (le_of_lt hd2_p))
          have hy_coord : (frame6Gamma1Sheared (Real.pi / 2 + s)).2 = frame6UTurnY s := by
            unfold frame6Gamma1Sheared frame6Gamma1
            dsimp only
            rw [show Real.pi / 2 + s - Real.pi / 2 = s by ring]
          rw [hy_coord]
          nlinarith
      intro θ hθ
      rcases le_or_gt θ (3 * Real.pi / 4) with hle | hgt
      · rw [show θ = Real.pi / 2 + (θ - Real.pi / 2) by ring]
        exact hstar_half (θ - Real.pi / 2) ⟨by linarith [hθ.1], by linarith [hle]⟩
      · let s := Real.pi - θ
        have hs : s ∈ Set.Icc 0 (Real.pi / 4) := ⟨by dsimp only [s]; linarith [hθ.2], by dsimp only [s]; linarith [hgt]⟩
        have hθ_eq : θ = Real.pi - s := by dsimp only [s]; ring
        rw [hθ_eq, hG1_refl s, hG1_refl_deriv s]
        dsimp only
        have := hstar_half s hs
        linarith
    have hG2_star : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        0 < ((frame6Gamma2Sheared θ).1 - 1) * (deriv frame6Gamma2Sheared θ).2 -
            (frame6Gamma2Sheared θ).2 * (deriv frame6Gamma2Sheared θ).1 := by
      intro θ hθ
      rw [hG2_eq θ, hG2_deriv θ]
      dsimp only [Prod.fst_neg, Prod.snd_neg]
      have := hG1_star (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      linarith
    have hG1_imm : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, deriv frame6Gamma1Sheared θ ≠ (0, 0) := by
      intro θ hθ h0
      have hst := hG1_star θ hθ
      rw [h0] at hst
      norm_num at hst
    have hG2_imm : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), deriv frame6Gamma2Sheared θ ≠ (0, 0) := by
      intro θ hθ h0
      have hst := hG2_star θ hθ
      rw [h0] at hst
      norm_num at hst
    have hSt1_mem : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        (frame6StripMap frame6Gamma1Sheared (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        (frame6StripMap frame6Gamma1Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) := by
      intro θ hθ w₁ hw₁
      unfold frame6StripMap
      dsimp only
      set d := deriv frame6Gamma1Sheared θ
      set spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
      have hunit1 : |d.1 / spd| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rcases eq_or_lt_of_le (Real.sqrt_nonneg (d.1 ^ 2 + d.2 ^ 2)) with h0 | hpos
        · rw [← h0, div_zero]; norm_num
        · rw [div_le_one hpos]
          exact Real.abs_le_sqrt (by nlinarith)
      have hunit2 : |d.2 / spd| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        rcases eq_or_lt_of_le (Real.sqrt_nonneg (d.1 ^ 2 + d.2 ^ 2)) with h0 | hpos
        · rw [← h0, div_zero]; norm_num
        · rw [div_le_one hpos]
          exact Real.abs_le_sqrt (by nlinarith)
      have hw_abs : |w₁| < 1 := abs_lt.mpr hw₁
      have hoff1 : |(1 / 16) * w₁ * (d.1 / spd)| < 1 / 16 := by
        rw [abs_mul, abs_mul, show |(1 / 16 : ℝ)| = 1 / 16 by norm_num]
        calc (1 / 16 : ℝ) * |w₁| * |d.1 / spd|
            ≤ (1 / 16) * |w₁| * 1 := mul_le_mul_of_nonneg_left hunit1 (by positivity)
          _ < 1 / 16 := by linarith
      have hoff2 : |(1 / 16) * w₁ * (d.2 / spd)| < 1 / 16 := by
        rw [abs_mul, abs_mul, show |(1 / 16 : ℝ)| = 1 / 16 by norm_num]
        calc (1 / 16 : ℝ) * |w₁| * |d.2 / spd|
            ≤ (1 / 16) * |w₁| * 1 := mul_le_mul_of_nonneg_left hunit2 (by positivity)
          _ < 1 / 16 := by linarith
      rw [abs_lt] at hoff1 hoff2
      obtain ⟨_, hy_mem⟩ := hG1_mem θ hθ
      let s := θ - Real.pi / 2
      have hs : s ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by dsimp only [s]; linarith [hθ.1], by dsimp only [s]; linarith [hθ.2]⟩
      have hu_hi : (frame6Gamma1Sheared θ).1 < -17 / 40 := by
        unfold frame6Gamma1Sheared frame6Gamma1
        dsimp only
        have hg_le := hUTG_le_max s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
        have hp_hi := (hPhi_bounds (frame6UTurnY s) hy_mem).2
        change -1 + frame6UTurnG s + frame6ShearPhi (frame6UTurnY s) < -17 / 40
        linarith [Real.pi_lt_d2]
      refine ⟨⟨?_, by linarith⟩, ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩⟩
      rcases le_or_gt s (Real.pi / 8) with hs_lo | hs_gt
      · have hd20 : d.2 = 0 := by
          dsimp only [d]
          rw [show θ = Real.pi / 2 + s by dsimp only [s]; ring]
          exact hG1_d2_zero s hs_lo
        rw [hd20, zero_div, mul_zero, sub_zero]
        exact (hG1_mem θ hθ).1.1
      · rcases le_or_gt (3 * Real.pi / 8) s with hs_hi | hs_mid
        · have hd20 : d.2 = 0 := by
            dsimp only [d]
            rw [show θ = Real.pi - (Real.pi - θ) by ring, hG1_refl_deriv (Real.pi - θ)]
            dsimp only
            exact hG1_d2_zero (Real.pi - θ) (by dsimp only [s] at hs_hi; linarith)
          rw [hd20, zero_div, mul_zero, sub_zero]
          exact (hG1_mem θ hθ).1.1
        · have hg_gt := hUTG_mid_gt s ⟨le_of_lt hs_gt, le_of_lt hs_mid⟩
          have hp_lo := (hPhi_bounds (frame6UTurnY s) hy_mem).1
          have hu_gt : -27 / 32 < (frame6Gamma1Sheared θ).1 := by
            unfold frame6Gamma1Sheared frame6Gamma1
            dsimp only
            change -27 / 32 < -1 + frame6UTurnG s + frame6ShearPhi (frame6UTurnY s)
            linarith
          linarith
    have hSt2_mem : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        (frame6StripMap frame6Gamma2Sheared (θ, w₁)).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
        (frame6StripMap frame6Gamma2Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) := by
      intro θ hθ w₁ hw₁
      have hSt_neg : frame6StripMap frame6Gamma2Sheared (θ, w₁) =
          -frame6StripMap frame6Gamma1Sheared (θ - Real.pi, w₁) := by
        unfold frame6StripMap
        dsimp only
        rw [hG2_eq θ, hG2_deriv θ]
        dsimp only [Prod.fst_neg, Prod.snd_neg]
        have hsq : (-(deriv frame6Gamma1Sheared (θ - Real.pi)).1) ^ 2 +
            (-(deriv frame6Gamma1Sheared (θ - Real.pi)).2) ^ 2 =
            (deriv frame6Gamma1Sheared (θ - Real.pi)).1 ^ 2 +
            (deriv frame6Gamma1Sheared (θ - Real.pi)).2 ^ 2 := by ring
        rw [hsq]
        ext <;> dsimp only [Prod.fst_neg, Prod.snd_neg] <;> ring
      rw [hSt_neg]
      obtain ⟨h1, h2⟩ := hSt1_mem (θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ w₁ hw₁
      exact ⟨⟨by dsimp only [Prod.fst_neg]; linarith [h1.2],
              by dsimp only [Prod.fst_neg]; linarith [h1.1]⟩,
             ⟨by dsimp only [Prod.snd_neg]; linarith [h2.2],
              by dsimp only [Prod.snd_neg]; linarith [h2.1]⟩⟩
    exact ⟨hG1_sm, hG2_sm, hG2_eq, hG2_deriv, hG1_inj, hG2_inj, hG1_0, hG1_1, hG2_0, hG2_1,
      hG1_mem, hG2_mem, hG1_star, hG2_star, hGam_germ, hRec1, hRec2,
      hG1_imm, hG2_imm, hSt1_mem, hSt2_mem⟩
  
  have hPillar3 :
      ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        let u₁ := deriv (fun t => (frame6Gamma1Sheared t).1) θ
        let v₁ := deriv (fun t => (frame6Gamma1Sheared t).2) θ
        let u₂ := deriv (deriv (fun t => (frame6Gamma1Sheared t).1)) θ
        let v₂ := deriv (deriv (fun t => (frame6Gamma1Sheared t).2)) θ
        0 ≤ v₁ ∧ 0 < u₁ ^ 2 + v₁ ^ 2 ∧ 0 ≤ u₁ * v₂ - v₁ * u₂ ∧
          u₁ * v₂ - v₁ * u₂ ≤ (31 / 2 : ℝ) * (Real.sqrt (u₁ ^ 2 + v₁ ^ 2)) ^ 3 := by
    clear hPillar1 hPillar2
    let h_st : ℝ → ℝ := fun x => x⁻¹ - (1 - x)⁻¹
    let p_st : ℝ → ℝ := fun x => (x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹
    let p_st' : ℝ → ℝ := fun x => -2 * (x ^ 3)⁻¹ + 2 * ((1 - x) ^ 3)⁻¹
    have hSymm_open_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, symmStep t = (1 + Real.exp (h_st t))⁻¹ := by
      intro t ht
      rw [hSymm_eq t]
      unfold Real.smoothTransition expNegInvGlue
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ht.1)),
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (show 0 < 1 - t by linarith [ht.2])))]
      have he1 : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
      have hexp : Real.exp (-(1 - t)⁻¹) = Real.exp (-t⁻¹) * Real.exp (h_st t) := by
        dsimp only [h_st]; rw [← Real.exp_add]; ring_nf
      rw [hexp]
      field_simp [ne_of_gt he1]
    have hSymm_hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt symmStep (symmStep x * (1 - symmStep x) * p_st x) x := by
      intro x hx
      have hev : symmStep =ᶠ[nhds x] fun t => (1 + Real.exp (h_st t))⁻¹ := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hSymm_open_eq t ht
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv (ne_of_gt hx.1)
      have h2 : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (((1 - x) ^ 2)⁻¹) x := by
        refine ((hasDerivAt_inv (show 1 - x ≠ 0 by linarith [hx.2])).comp x
          ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
        ring
      have h3 : HasDerivAt (fun t : ℝ => 1 + Real.exp (h_st t))
          (Real.exp (h_st x) * (-p_st x)) x := by
        refine (((Real.hasDerivAt_exp _).comp x (h1.sub h2)).const_add 1).congr_deriv ?_
        dsimp only [Pi.sub_apply, h_st, p_st]; ring
      have hden_pos : 0 < 1 + Real.exp (h_st x) := by positivity
      refine ((h3.inv (ne_of_gt hden_pos)).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hSymm_open_eq x hx]
      field_simp [ne_of_gt hden_pos]
      ring
    have hp_hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt p_st (p_st' x) x := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx.1
      have h1x_ne : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2])
      have hd1 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 * (x ^ 3)⁻¹) x := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          refine ((hasDerivAt_id x).pow 2).congr_deriv ?_; dsimp only [id]; ring
        refine (hsq.inv (pow_ne_zero 2 hx_ne)).congr_deriv ?_
        field_simp [hx_ne]
      have hd2 : HasDerivAt (fun t : ℝ => ((1 - t) ^ 2)⁻¹) (2 * ((1 - x) ^ 3)⁻¹) x := by
        have hsq : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - x)) x := by
          refine (((hasDerivAt_id x).const_sub 1).pow 2).congr_deriv ?_; dsimp only [id]; ring
        refine (hsq.inv (pow_ne_zero 2 h1x_ne)).congr_deriv ?_
        field_simp [h1x_ne]
      exact hd1.add hd2
    have hp_antitone : AntitoneOn p_st (Set.Icc (1 / 64 : ℝ) (1 / 4)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro x hx
        exact (hp_hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hp_hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hp_hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
        dsimp only [p_st']
        have hx_pos : 0 < x := by linarith [hx.1]
        have hlt : x ^ 3 < (1 - x) ^ 3 :=
          pow_lt_pow_left₀ (by linarith [hx.2]) (le_of_lt hx_pos) (by norm_num)
        have hinv : ((1 - x) ^ 3)⁻¹ < (x ^ 3)⁻¹ :=
          (inv_lt_inv₀ (pow_pos (by linarith [hx.2]) 3) (pow_pos hx_pos 3)).mpr hlt
        linarith
    have hSymm_hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv symmStep) x =
          deriv symmStep x * ((1 - 2 * symmStep x) * p_st x + p_st' x / p_st x) := by
      intro x hx
      have hev : deriv symmStep =ᶠ[nhds x] fun t => symmStep t * (1 - symmStep t) * p_st t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using (hSymm_hd1 t ht).deriv
      rw [hev.deriv_eq]
      have hs1 := hSymm_hd1 x hx
      have hprod1 : HasDerivAt (fun t => symmStep t * (1 - symmStep t))
          (deriv symmStep x * (1 - 2 * symmStep x)) x := by
        refine (hs1.mul (hs1.const_sub 1)).congr_deriv ?_
        rw [hs1.deriv]; ring
      have hfull : HasDerivAt (fun t => symmStep t * (1 - symmStep t) * p_st t) _ x :=
        hprod1.mul (hp_hd x hx)
      rw [hfull.deriv]
      have hp_pos : 0 < p_st x :=
        add_pos (inv_pos.mpr (pow_pos hx.1 2)) (inv_pos.mpr (pow_pos (by linarith [hx.2]) 2))
      have hs_eq := hs1.deriv
      field_simp [ne_of_gt hp_pos]
      calc p_st x * (deriv symmStep x * (1 - 2 * symmStep x) * p_st x +
              symmStep x * (1 - symmStep x) * p_st' x)
          = deriv symmStep x * (1 - 2 * symmStep x) * (p_st x) ^ 2 +
              (symmStep x * (1 - symmStep x) * p_st x) * p_st' x := by ring
        _ = deriv symmStep x * ((1 - 2 * symmStep x) * (p_st x) ^ 2 + p_st' x) := by
              rw [← hs_eq]; ring
    have hCosh_quad : ∀ h : ℝ, 2 + h ^ 2 ≤ Real.exp h + Real.exp (-h) := by
      have hnonneg : ∀ h : ℝ, 0 ≤ h → 2 + h ^ 2 ≤ Real.exp h + Real.exp (-h) := by
        let ψ₁ : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
        have hψ₁_hd : ∀ t : ℝ, HasDerivAt ψ₁ (Real.exp t + Real.exp (-t) - 2) t := by
          intro t
          have h1 := Real.hasDerivAt_exp t
          have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
            refine ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv ?_
            ring
          have h3 := (hasDerivAt_id t).const_mul (2 : ℝ)
          refine ((h1.sub h2).sub h3).congr_deriv ?_
          ring
        have hψ₁_diff : Differentiable ℝ ψ₁ := fun t => (hψ₁_hd t).differentiableAt
        have hψ₁_mono : MonotoneOn ψ₁ (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ₁_diff.continuous.continuousOn hψ₁_diff.differentiableOn
          intro t _
          rw [(hψ₁_hd t).deriv]
          have hprod : Real.exp (-t) * Real.exp t = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have hsq : 0 ≤ Real.exp (-t) * (Real.exp t - 1) ^ 2 :=
            mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
          nlinarith
        let ψ : ℝ → ℝ := fun t => Real.exp t + Real.exp (-t) - 2 - t ^ 2
        have hψ_hd : ∀ t : ℝ, HasDerivAt ψ (ψ₁ t) t := by
          intro t
          have h1 := Real.hasDerivAt_exp t
          have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
            refine ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv ?_
            ring
          have h3 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            refine ((hasDerivAt_id t).pow 2).congr_deriv ?_
            dsimp only [id]; ring
          refine (((h1.add h2).sub_const 2).sub h3).congr_deriv ?_
          dsimp only [ψ₁]; ring
        have hψ_diff : Differentiable ℝ ψ := fun t => (hψ_hd t).differentiableAt
        have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_diff.continuous.continuousOn hψ_diff.differentiableOn
          intro t ht
          rw [(hψ_hd t).deriv]
          have h0 : ψ₁ 0 = 0 := by dsimp only [ψ₁]; norm_num
          rw [← h0]
          exact hψ₁_mono (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (interior_subset ht)
        intro h hh
        have h0 : ψ 0 = 0 := by dsimp only [ψ]; norm_num
        have hge := hψ_mono (Set.mem_Ici.mpr le_rfl) hh hh
        rw [h0] at hge
        dsimp only [ψ] at hge
        linarith
      intro h
      rcases le_or_gt 0 h with hh | hh
      · exact hnonneg h hh
      · have := hnonneg (-h) (by linarith)
        rw [neg_neg, neg_sq] at this
        linarith
    have hSymm_deriv_bounds : ∀ x : ℝ, 0 ≤ deriv symmStep x ∧ deriv symmStep x ≤ 2 := by
      have hcont : Continuous (deriv symmStep) := (hContDiff_deriv symmStep hSymm_sm).continuous
      have hopen : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv symmStep x ∧ deriv symmStep x ≤ 2 := by
        intro x hx
        rw [(hSymm_hd1 x hx).deriv]
        have hs_pos : 0 < symmStep x := hSymm_pos x hx.1
        have hs_lt1 : symmStep x < 1 := hSymm_lt_one x hx.2
        have hp_pos : 0 < p_st x :=
          add_pos (inv_pos.mpr (pow_pos hx.1 2)) (inv_pos.mpr (pow_pos (by linarith [hx.2]) 2))
        refine ⟨by positivity, ?_⟩
        have hprod_eq : symmStep x * (1 - symmStep x) =
            1 / (2 + Real.exp (h_st x) + Real.exp (-h_st x)) := by
          rw [hSymm_open_eq x hx]
          have hE_pos : 0 < Real.exp (h_st x) := Real.exp_pos _
          have hEn_pos : 0 < Real.exp (-h_st x) := Real.exp_pos _
          have hEE : Real.exp (h_st x) * Real.exp (-h_st x) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hden1 : 1 + Real.exp (h_st x) ≠ 0 := by linarith
          have hden2 : 2 + Real.exp (h_st x) + Real.exp (-h_st x) ≠ 0 := by linarith
          field_simp [hden1, hden2]
          nlinarith [hEE]
        rw [hprod_eq]
        have hquad := hCosh_quad (h_st x)
        have hden_ge : 4 + (h_st x) ^ 2 ≤ 2 + Real.exp (h_st x) + Real.exp (-h_st x) := by linarith
        have hstep1 : 1 / (2 + Real.exp (h_st x) + Real.exp (-h_st x)) * p_st x ≤
            p_st x / (4 + (h_st x) ^ 2) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (le_of_lt hp_pos) (by positivity) hden_ge
        refine le_trans hstep1 ?_
        rw [div_le_iff₀ (by positivity)]
        let a := x⁻¹
        let b := (1 - x)⁻¹
        have hab_sum : a + b = a * b := by
          dsimp only [a, b]
          field_simp [ne_of_gt hx.1, show 1 - x ≠ 0 by linarith [hx.2]]
          ring
        have hab_ge4 : 4 ≤ a * b := by
          dsimp only [a, b]
          rw [← mul_inv, le_inv_comm₀ (by norm_num) (mul_pos hx.1 (by linarith [hx.2]))]
          nlinarith [sq_nonneg (2 * x - 1)]
        dsimp only [p_st, h_st]
        have ha_eq : (x ^ 2)⁻¹ = a ^ 2 := by dsimp only [a]; rw [inv_pow]
        have hb_eq : ((1 - x) ^ 2)⁻¹ = b ^ 2 := by dsimp only [b]; rw [inv_pow]
        rw [ha_eq, hb_eq]
        change a ^ 2 + b ^ 2 ≤ 2 * (4 + (a - b) ^ 2)
        have hsos : 2 * (4 + (a - b) ^ 2) - (a ^ 2 + b ^ 2) = (a * b - 2) * (a * b - 4) := by
          calc 2 * (4 + (a - b) ^ 2) - (a ^ 2 + b ^ 2)
              = 8 + (a + b) ^ 2 - 6 * (a * b) := by ring
            _ = 8 + (a * b) ^ 2 - 6 * (a * b) := by rw [hab_sum]
            _ = (a * b - 2) * (a * b - 4) := by ring
        nlinarith [hsos, hab_ge4]
      intro x
      rcases lt_or_ge x 0 with hx0 | hx0
      · have hev : symmStep =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hx0] with t ht using hSymm_zero t (le_of_lt ht)
        rw [hev.deriv_eq, deriv_const]; norm_num
      · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · have hseq : ∀ n : ℕ, deriv symmStep (-(1 / ((n : ℝ) + 1))) = 0 := by
            intro n
            have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
            have hev : symmStep =ᶠ[nhds (-(1 / ((n : ℝ) + 1)))] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht using hSymm_zero t (le_of_lt ht)
            rw [hev.deriv_eq, deriv_const]
          have htend : Filter.Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
            have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
            rw [neg_zero] at h
            exact h
          have hd0 : deriv symmStep 0 = 0 :=
            tendsto_nhds_unique ((hcont.continuousAt.tendsto).comp htend)
              (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm))
          rw [hd0]; norm_num
        · rcases lt_or_ge x 1 with hx1 | hx1
          · exact ⟨le_of_lt (hopen x ⟨hx_pos, hx1⟩).1, (hopen x ⟨hx_pos, hx1⟩).2⟩
          · rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
            · have hseq : ∀ n : ℕ, deriv symmStep (1 + 1 / ((n : ℝ) + 1)) = 0 := by
                intro n
                have hgt : 1 < 1 + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
                have hev : symmStep =ᶠ[nhds (1 + 1 / ((n : ℝ) + 1))] fun _ => (1 : ℝ) := by
                  filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht using hSymm_one t (le_of_lt ht)
                rw [hev.deriv_eq, deriv_const]
              have htend : Filter.Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
                have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
                rw [add_zero] at h
                exact h
              have hd1 : deriv symmStep 1 = 0 :=
                tendsto_nhds_unique ((hcont.continuousAt.tendsto).comp htend)
                  (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm))
              rw [hd1]; norm_num
            · have hev : symmStep =ᶠ[nhds x] fun _ => (1 : ℝ) := by
                filter_upwards [isOpen_Ioi.mem_nhds hx_gt1] with t ht using hSymm_one t (le_of_lt ht)
              rw [hev.deriv_eq, deriv_const]; norm_num
    have hSymm_deriv_symm : ∀ x : ℝ, deriv symmStep (1 - x) = deriv symmStep x := by
      intro x
      have h1 : HasDerivAt (fun t => symmStep (1 - t)) (-deriv symmStep (1 - x)) x := by
        refine (((hSymm_sm.differentiable (by simp) (1 - x)).hasDerivAt).comp x
          ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun t => 1 - symmStep t) (-deriv symmStep x) x :=
        ((hSymm_sm.differentiable (by simp) x).hasDerivAt).const_sub 1
      rw [funext hSymm_symm] at h1
      linarith [h1.unique h2]
    have hSymm_d2_quarter : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 4),
        0 < deriv (deriv symmStep) x ∧
        deriv (deriv symmStep) x ≤ deriv symmStep x * ((x ^ 2)⁻¹ + 16 / 9) := by
      intro x hx
      have hx_open : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      rw [hSymm_hd2 x hx_open]
      have hd1_pos : 0 < deriv symmStep x := by
        rw [(hSymm_hd1 x hx_open).deriv]
        have := hSymm_pos x hx.1
        have := hSymm_lt_one x hx_open.2
        have hp_pos : 0 < p_st x :=
          add_pos (inv_pos.mpr (pow_pos hx.1 2)) (inv_pos.mpr (pow_pos (by linarith [hx.2]) 2))
        positivity
      have hs_lt8 : symmStep x < 1 / 8 := by
        rw [hSymm_open_eq x hx_open]
        have hx_inv : 4 ≤ x⁻¹ := (le_inv_comm₀ (by norm_num) hx.1).mpr (by linarith [hx.2])
        have h1x_inv : (1 - x)⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ (by linarith [hx.2]) (by norm_num)]; linarith [hx.2]
        have h2_le : (2 : ℝ) ≤ h_st x := by dsimp only [h_st]; linarith
        have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by simp [← Real.exp_nat_mul]
        have hexp7 : (7 : ℝ) < Real.exp (h_st x) := by
          have := Real.exp_le_exp.mpr h2_le; nlinarith
        rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
      have hp_pos : 0 < p_st x :=
        add_pos (inv_pos.mpr (pow_pos hx.1 2)) (inv_pos.mpr (pow_pos (by linarith [hx.2]) 2))
      constructor
      · apply mul_pos hd1_pos
        have hp_gt : (x ^ 2)⁻¹ < p_st x := by
          dsimp only [p_st]
          linarith [show (0 : ℝ) < ((1 - x) ^ 2)⁻¹ from inv_pos.mpr (pow_pos (by linarith [hx.2]) 2)]
        have hp'_gt : -2 * (x ^ 3)⁻¹ < p_st' x := by
          dsimp only [p_st']
          linarith [show (0 : ℝ) < ((1 - x) ^ 3)⁻¹ from inv_pos.mpr (pow_pos (by linarith [hx.2]) 3)]
        have hdiv_gt : -2 * x⁻¹ < p_st' x / p_st x := by
          rw [lt_div_iff₀ hp_pos]
          have hstep : -2 * x⁻¹ * p_st x < -2 * x⁻¹ * (x ^ 2)⁻¹ :=
            mul_lt_mul_of_neg_left hp_gt (by linarith [inv_pos.mpr hx.1])
          have hpow : -2 * x⁻¹ * (x ^ 2)⁻¹ = -2 * (x ^ 3)⁻¹ := by
            field_simp [ne_of_gt hx.1]
          linarith
        have hterm1_gt : (3 / 4 : ℝ) * (x ^ 2)⁻¹ < (1 - 2 * symmStep x) * p_st x := by
          have h1 : 3 / 4 < 1 - 2 * symmStep x := by linarith
          nlinarith [inv_pos.mpr (pow_pos hx.1 2)]
        have hcomb : (x ^ 2)⁻¹ * (3 / 4 - 2 * x) = (3 / 4 : ℝ) * (x ^ 2)⁻¹ + (-2 * x⁻¹) := by
          field_simp [ne_of_gt hx.1]; ring
        have hpos_lhs : 0 < (x ^ 2)⁻¹ * (3 / 4 - 2 * x) :=
          mul_pos (inv_pos.mpr (pow_pos hx.1 2)) (by linarith [hx.2])
        linarith
      · apply mul_le_mul_of_nonneg_left _ (le_of_lt hd1_pos)
        have hp'_neg : p_st' x < 0 := by
          dsimp only [p_st']
          have hlt : x ^ 3 < (1 - x) ^ 3 :=
            pow_lt_pow_left₀ (by linarith [hx.2]) (le_of_lt hx.1) (by norm_num)
          have hinv : ((1 - x) ^ 3)⁻¹ < (x ^ 3)⁻¹ :=
            (inv_lt_inv₀ (pow_pos (by linarith [hx.2]) 3) (pow_pos hx.1 3)).mpr hlt
          linarith
        have hdiv_neg : p_st' x / p_st x < 0 := div_neg_of_neg_of_pos hp'_neg hp_pos
        have hs_pos := hSymm_pos x hx.1
        have h1 : (1 - 2 * symmStep x) * p_st x ≤ p_st x := by nlinarith
        have h2 : p_st x ≤ (x ^ 2)⁻¹ + 16 / 9 := by
          dsimp only [p_st]
          have h1x : (9 / 16 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith [hx.2]
          have hinv : ((1 - x) ^ 2)⁻¹ ≤ 16 / 9 := by
            rw [inv_le_comm₀ (pow_pos (by linarith [hx.2]) 2) (by norm_num)]
            norm_num; exact h1x
          linarith
        linarith
    have hSymm_deriv_mono_eighth : MonotoneOn (deriv symmStep) (Set.Icc 0 (1 / 8)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hContDiff_deriv symmStep hSymm_sm).continuous.continuousOn
        ((hContDiff_deriv symmStep hSymm_sm).differentiable (by simp)).differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      exact le_of_lt (hSymm_d2_quarter x ⟨hx.1, by linarith [hx.2]⟩).1
    have hPosExp : ∀ (x L U : ℝ) (m M : ℕ),
        x ∈ Set.Ioo 0 1 → 0 < L → 0 < U →
        (m : ℝ) / 2 ≤ h_st x → h_st x ≤ (M : ℝ) / 2 →
        L ^ 2 ≤ (271 / 100 : ℝ) ^ m → (272 / 100 : ℝ) ^ M ≤ U ^ 2 →
        (1 + U)⁻¹ ≤ symmStep x ∧ symmStep x ≤ (1 + L)⁻¹ := by
      intro x L U m M hx hL hU hm hM hL_sq hU_sq
      rw [hSymm_open_eq x hx]
      set E := Real.exp (h_st x)
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_sq : E ^ 2 = Real.exp (2 * h_st x) := by
        dsimp only [E]; symm; simpa using Real.exp_nat_mul (h_st x) 2
      have he_lo : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he_hi : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hL_le_E : L ≤ E := by
        have hm_exp : (271 / 100 : ℝ) ^ m ≤ E ^ 2 := by
          calc (271 / 100 : ℝ) ^ m ≤ (Real.exp 1) ^ m := by gcongr
            _ = Real.exp (m : ℝ) := by symm; simpa using Real.exp_nat_mul 1 m
            _ ≤ Real.exp (2 * h_st x) := Real.exp_le_exp.mpr (by linarith)
            _ = E ^ 2 := hE_sq.symm
        exact hle_of_sq (le_of_lt hE_pos) (le_trans hL_sq hm_exp)
      have hE_le_U : E ≤ U := by
        have hM_exp : E ^ 2 ≤ (272 / 100 : ℝ) ^ M := by
          calc E ^ 2 = Real.exp (2 * h_st x) := hE_sq
            _ ≤ Real.exp (M : ℝ) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp 1) ^ M := by simpa using Real.exp_nat_mul 1 M
            _ ≤ (272 / 100 : ℝ) ^ M := by gcongr
        exact hle_of_sq (le_of_lt hU) (le_trans hM_exp hU_sq)
      exact ⟨inv_anti₀ (by positivity) (by linarith), inv_anti₀ (by positivity) (by linarith)⟩
    have hNegExp : ∀ (x L U : ℝ) (m M : ℕ),
        x ∈ Set.Ioo 0 1 → 0 < L → 0 < U →
        -((M : ℝ) / 2) ≤ h_st x → h_st x ≤ -((m : ℝ) / 2) →
        L ^ 2 * (272 / 100 : ℝ) ^ M ≤ 1 → 1 ≤ U ^ 2 * (271 / 100 : ℝ) ^ m →
        (1 + U)⁻¹ ≤ symmStep x ∧ symmStep x ≤ (1 + L)⁻¹ := by
      intro x L U m M hx hL hU hM hm hL_sq hU_sq
      rw [hSymm_open_eq x hx]
      set E := Real.exp (h_st x)
      set En := Real.exp (-h_st x)
      have hE_pos : 0 < E := Real.exp_pos _
      have hEn_pos : 0 < En := Real.exp_pos _
      have hEEn : E * En = 1 := by
        dsimp only [E, En]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hEn_sq : En ^ 2 = Real.exp (2 * (-h_st x)) := by
        dsimp only [En]; symm; simpa using Real.exp_nat_mul (-h_st x) 2
      have he_lo : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he_hi : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hEn_lo : (271 / 100 : ℝ) ^ m ≤ En ^ 2 := by
        calc (271 / 100 : ℝ) ^ m ≤ (Real.exp 1) ^ m := by gcongr
          _ = Real.exp (m : ℝ) := by symm; simpa using Real.exp_nat_mul 1 m
          _ ≤ Real.exp (2 * (-h_st x)) := Real.exp_le_exp.mpr (by linarith)
          _ = En ^ 2 := hEn_sq.symm
      have hEn_hi : En ^ 2 ≤ (272 / 100 : ℝ) ^ M := by
        calc En ^ 2 = Real.exp (2 * (-h_st x)) := hEn_sq
          _ ≤ Real.exp (M : ℝ) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 1) ^ M := by simpa using Real.exp_nat_mul 1 M
          _ ≤ (272 / 100 : ℝ) ^ M := by gcongr
      have hL_le_E : L ≤ E := by
        have h1 : L ^ 2 * En ^ 2 ≤ E ^ 2 * En ^ 2 := by
          calc L ^ 2 * En ^ 2 ≤ L ^ 2 * (272 / 100 : ℝ) ^ M :=
                mul_le_mul_of_nonneg_left hEn_hi (sq_nonneg L)
            _ ≤ 1 := hL_sq
            _ = (E * En) ^ 2 := by rw [hEEn]; norm_num
            _ = E ^ 2 * En ^ 2 := by ring
        exact hle_of_sq (le_of_lt hE_pos) (le_of_mul_le_mul_right h1 (pow_pos hEn_pos 2))
      have hE_le_U : E ≤ U := by
        have h1 : E ^ 2 * En ^ 2 ≤ U ^ 2 * En ^ 2 := by
          calc E ^ 2 * En ^ 2 = (E * En) ^ 2 := by ring
            _ = 1 := by rw [hEEn]; norm_num
            _ ≤ U ^ 2 * (271 / 100 : ℝ) ^ m := hU_sq
            _ ≤ U ^ 2 * En ^ 2 := mul_le_mul_of_nonneg_left hEn_lo (sq_nonneg U)
        exact hle_of_sq (le_of_lt hU) (le_of_mul_le_mul_right h1 (pow_pos hEn_pos 2))
      exact ⟨inv_anti₀ (by positivity) (by linarith), inv_anti₀ (by positivity) (by linarith)⟩
    let F_G : ℝ → ℝ := fun u =>
      (1 / 2 : ℝ) *
        ((1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) -
         (1 - symmStep ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8))))
    have hFG_sm : ContDiff ℝ (⊤ : ℕ∞) F_G := by
      dsimp only [F_G]
      exact contDiff_const.mul
        ((contDiff_const.sub (hSymm_sm.comp ((contDiff_id.sub contDiff_const).div_const _))).sub
         (contDiff_const.sub (hSymm_sm.comp (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))))
    obtain ⟨hUTG_sm, hUTG_hd⟩ := hContDiff_prim F_G hFG_sm
    have hUTG_eq : frame6UTurnG = fun s => intervalIntegral F_G 0 s MeasureTheory.volume := rfl
    rw [← hUTG_eq] at hUTG_sm hUTG_hd
    have hD_phi_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun v => 1 + 2048 * ((9 / 16 - v ^ 2) * (1 - symmStep ((v ^ 2 - 9 / 16) * 4096)))) :=
      contDiff_const.add (contDiff_const.mul
        ((contDiff_const.sub (contDiff_id.pow 2)).mul
          (contDiff_const.sub (hSymm_sm.comp (((contDiff_id.pow 2).sub contDiff_const).mul contDiff_const)))))
    have hD_phi_pos : ∀ v : ℝ,
        1 / 2 ≤ 1 + 2048 * ((9 / 16 - v ^ 2) * (1 - symmStep ((v ^ 2 - 9 / 16) * 4096))) := by
      intro v
      rcases le_or_gt (v ^ 2 - 9 / 16) 0 with hz | hz
      · rw [hSymm_zero _ (by linarith)]; nlinarith
      · rcases le_or_gt (1 / 4096 : ℝ) (v ^ 2 - 9 / 16) with hz1 | hz1
        · rw [hSymm_one _ (by linarith)]; norm_num
        · nlinarith [hSymm_nonneg ((v ^ 2 - 9 / 16) * 4096), hSymm_le_one ((v ^ 2 - 9 / 16) * 4096)]
    have hPhi_sm : ContDiff ℝ (⊤ : ℕ∞) frame6ShearPhi :=
      contDiff_const.mul (hD_phi_sm.log (fun v => by linarith [hD_phi_pos v]))
    have hPhi_even : ∀ v : ℝ, frame6ShearPhi (-v) = frame6ShearPhi v := by
      intro v; unfold frame6ShearPhi; ring_nf
    have hUTY_sm : ContDiff ℝ (⊤ : ℕ∞) frame6UTurnY := by
      unfold frame6UTurnY
      exact contDiff_const.add (contDiff_const.mul (hSymm_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
    let u_fn : ℝ → ℝ := fun t => (frame6Gamma1Sheared t).1
    let v_fn : ℝ → ℝ := fun t => (frame6Gamma1Sheared t).2
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u_fn := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun t =>
        (-1 + frame6UTurnG (t - Real.pi / 2)) + frame6ShearPhi (frame6UTurnY (t - Real.pi / 2)))
      exact (contDiff_const.add (hUTG_sm.comp (contDiff_id.sub contDiff_const))).add
        (hPhi_sm.comp (hUTY_sm.comp (contDiff_id.sub contDiff_const)))
    have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v_fn :=
      hUTY_sm.comp (contDiff_id.sub contDiff_const)
    have hu_refl : ∀ t : ℝ, u_fn (3 * Real.pi / 2 - t) = u_fn t := by
      have hUTG_refl : ∀ s : ℝ, frame6UTurnG (Real.pi / 2 - s) = frame6UTurnG s := by
        have hdiff : Differentiable ℝ (fun s => frame6UTurnG (Real.pi / 2 - s) - frame6UTurnG s) :=
          ((hUTG_sm.comp (contDiff_const.sub contDiff_id)).sub hUTG_sm).differentiable (by simp)
        have hder0 : ∀ s : ℝ, deriv (fun r => frame6UTurnG (Real.pi / 2 - r) - frame6UTurnG r) s = 0 := by
          intro s
          have h1 : HasDerivAt (fun r => frame6UTurnG (Real.pi / 2 - r)) (-F_G (Real.pi / 2 - s)) s := by
            refine ((hUTG_hd (Real.pi / 2 - s)).comp s ((hasDerivAt_id s).const_sub (Real.pi / 2))).congr_deriv ?_
            ring
          have hodd : F_G (Real.pi / 2 - s) = -F_G s := by dsimp only [F_G]; ring_nf
          have hsub : HasDerivAt (fun r => frame6UTurnG (Real.pi / 2 - r) - frame6UTurnG r)
              (-F_G (Real.pi / 2 - s) - F_G s) s := h1.sub (hUTG_hd s)
          rw [hsub.deriv, hodd]; ring
        intro s
        have hc := is_const_of_deriv_eq_zero hdiff hder0 s (Real.pi / 4)
        rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, sub_self] at hc
        linarith
      have hUTY_refl : ∀ s : ℝ, frame6UTurnY (Real.pi / 2 - s) = -frame6UTurnY s := by
        intro s; unfold frame6UTurnY
        have harg : (Real.pi / 2 - s - Real.pi / 8) / (Real.pi / 4) =
            1 - (s - Real.pi / 8) / (Real.pi / 4) := by
          have : Real.pi / 4 ≠ 0 := by positivity
          field_simp; ring
        rw [harg, hSymm_symm]; ring
      intro t
      change -1 + frame6UTurnG (3 * Real.pi / 2 - t - Real.pi / 2) +
          frame6ShearPhi (frame6UTurnY (3 * Real.pi / 2 - t - Real.pi / 2)) =
        -1 + frame6UTurnG (t - Real.pi / 2) + frame6ShearPhi (frame6UTurnY (t - Real.pi / 2))
      rw [show 3 * Real.pi / 2 - t - Real.pi / 2 = Real.pi / 2 - (t - Real.pi / 2) by ring,
          hUTG_refl, hUTY_refl, hPhi_even]
    have hv_refl : ∀ t : ℝ, v_fn (3 * Real.pi / 2 - t) = -v_fn t := by
      intro t
      change frame6UTurnY (3 * Real.pi / 2 - t - Real.pi / 2) = -frame6UTurnY (t - Real.pi / 2)
      unfold frame6UTurnY
      have harg : (3 * Real.pi / 2 - t - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4) =
          1 - (t - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4) := by
        have : Real.pi / 4 ≠ 0 := by positivity
        field_simp; ring
      rw [harg, hSymm_symm]; ring
    have hu1_refl : ∀ t : ℝ, deriv u_fn (3 * Real.pi / 2 - t) = -deriv u_fn t := by
      intro t
      have h1 : HasDerivAt (fun r => u_fn (3 * Real.pi / 2 - r)) (-deriv u_fn (3 * Real.pi / 2 - t)) t := by
        refine ((hu_sm.differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub (3 * Real.pi / 2))).congr_deriv ?_
        dsimp only [id]; ring
      have h2 : HasDerivAt u_fn (deriv u_fn t) t := (hu_sm.differentiable (by simp) t).hasDerivAt
      rw [funext hu_refl] at h1
      linarith [h1.unique h2]
    have hu2_refl : ∀ t : ℝ, deriv (deriv u_fn) (3 * Real.pi / 2 - t) = deriv (deriv u_fn) t := by
      intro t
      have hu1_sm := hContDiff_deriv u_fn hu_sm
      have h1 : HasDerivAt (fun r => deriv u_fn (3 * Real.pi / 2 - r))
          (-deriv (deriv u_fn) (3 * Real.pi / 2 - t)) t := by
        refine ((hu1_sm.differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub (3 * Real.pi / 2))).congr_deriv ?_
        dsimp only [id]; ring
      have h2 : HasDerivAt (fun r => -deriv u_fn r) (-deriv (deriv u_fn) t) t :=
        ((hu1_sm.differentiable (by simp) t).hasDerivAt).neg
      rw [funext hu1_refl] at h1
      linarith [h1.unique h2]
    have hv1_refl : ∀ t : ℝ, deriv v_fn (3 * Real.pi / 2 - t) = deriv v_fn t := by
      intro t
      have h1 : HasDerivAt (fun r => v_fn (3 * Real.pi / 2 - r)) (-deriv v_fn (3 * Real.pi / 2 - t)) t := by
        refine ((hv_sm.differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub (3 * Real.pi / 2))).congr_deriv ?_
        dsimp only [id]; ring
      have h2 : HasDerivAt (fun r => -v_fn r) (-deriv v_fn t) t :=
        ((hv_sm.differentiable (by simp) t).hasDerivAt).neg
      rw [funext hv_refl] at h1
      linarith [h1.unique h2]
    have hv2_refl : ∀ t : ℝ, deriv (deriv v_fn) (3 * Real.pi / 2 - t) = -deriv (deriv v_fn) t := by
      intro t
      have hv1_sm := hContDiff_deriv v_fn hv_sm
      have h1 : HasDerivAt (fun r => deriv v_fn (3 * Real.pi / 2 - r))
          (-deriv (deriv v_fn) (3 * Real.pi / 2 - t)) t := by
        refine ((hv1_sm.differentiable (by simp) _).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub (3 * Real.pi / 2))).congr_deriv ?_
        dsimp only [id]; ring
      have h2 : HasDerivAt (deriv v_fn) (deriv (deriv v_fn) t) t :=
        (hv1_sm.differentiable (by simp) t).hasDerivAt
      rw [funext hv1_refl] at h1
      linarith [h1.unique h2]
    have hHalf : ∀ s ∈ Set.Icc 0 (Real.pi / 4),
        let θ := Real.pi / 2 + s
        let u₁ := deriv u_fn θ
        let v₁ := deriv v_fn θ
        let u₂ := deriv (deriv u_fn) θ
        let v₂ := deriv (deriv v_fn) θ
        0 ≤ v₁ ∧ 0 < u₁ ^ 2 + v₁ ^ 2 ∧ 0 ≤ u₁ * v₂ - v₁ * u₂ ∧
          u₁ * v₂ - v₁ * u₂ ≤ (31 / 2 : ℝ) * (Real.sqrt (u₁ ^ 2 + v₁ ^ 2)) ^ 3 := by
      intro s hs
      have hFG_left : ∀ u : ℝ, u < 5 * Real.pi / 16 →
          F_G u = (1 / 2) * (1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) := by
        intro u hu
        dsimp only [F_G]
        rw [hSymm_one ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8))
          ((le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_pos]))]
        ring
      rcases le_or_gt s (Real.pi / 8) with hs_lo | hs_gt
      · have hv_zero_lt : ∀ t < 5 * Real.pi / 8, deriv v_fn t = 0 ∧ deriv (deriv v_fn) t = 0 := by
          intro t ht
          have hev_v : v_fn =ᶠ[nhds t] fun _ => (-3 / 4 : ℝ) := by
            filter_upwards [isOpen_Iio.mem_nhds ht] with r hr
            change -(3 / 4 : ℝ) + (3 / 2 : ℝ) * symmStep ((r - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4)) = -3 / 4
            rw [hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.mp hr]) (by positivity))]
            ring
          have hev_v1 : deriv v_fn =ᶠ[nhds t] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Iio.mem_nhds ht] with r hr
            have hev_r : v_fn =ᶠ[nhds r] fun _ => (-3 / 4 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hr] with q hq
              change -(3 / 4 : ℝ) + (3 / 2 : ℝ) * symmStep ((q - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4)) = -3 / 4
              rw [hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.mp hq]) (by positivity))]
              ring
            rw [hev_r.deriv_eq, deriv_const]
          exact ⟨by rw [hev_v.deriv_eq, deriv_const], by rw [hev_v1.deriv_eq, deriv_const]⟩
        have hu_lt : ∀ t ∈ Set.Ico (Real.pi / 2 - 1 / 16) (5 * Real.pi / 8),
            deriv u_fn t = F_G (t - Real.pi / 2) := by
          intro t ht
          have hev_u : u_fn =ᶠ[nhds t] fun r => -1 + frame6UTurnG (r - Real.pi / 2) := by
            filter_upwards [isOpen_Iio.mem_nhds ht.2] with r hr
            change -1 + frame6UTurnG (r - Real.pi / 2) + frame6ShearPhi (frame6UTurnY (r - Real.pi / 2)) =
              -1 + frame6UTurnG (r - Real.pi / 2)
            have hy : frame6UTurnY (r - Real.pi / 2) = -3 / 4 := by
              unfold frame6UTurnY
              rw [hSymm_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.mp hr]) (by positivity))]; ring
            have hp0 : frame6ShearPhi (-3 / 4) = 0 := by unfold frame6ShearPhi; norm_num
            rw [hy, hp0, add_zero]
          rw [hev_u.deriv_eq]
          have hhd : HasDerivAt (fun r => -1 + frame6UTurnG (r - Real.pi / 2)) (F_G (t - Real.pi / 2)) t := by
            refine (((hUTG_hd (t - Real.pi / 2)).comp t
              ((hasDerivAt_id t).sub_const (Real.pi / 2))).const_add (-1)).congr_deriv ?_
            ring
          exact hhd.deriv
        have hv_zero_le : deriv v_fn (Real.pi / 2 + s) = 0 ∧
            deriv (deriv v_fn) (Real.pi / 2 + s) = 0 ∧
            1 / 4 ≤ deriv u_fn (Real.pi / 2 + s) := by
          rcases lt_or_eq_of_le hs_lo with hslt | rfl
          · obtain ⟨hz1, hz2⟩ := hv_zero_lt (Real.pi / 2 + s) (by linarith)
            refine ⟨hz1, hz2, ?_⟩
            rw [hu_lt (Real.pi / 2 + s) ⟨by linarith [hs.1], by linarith⟩,
                show Real.pi / 2 + s - Real.pi / 2 = s by ring,
                hFG_left s (by linarith [Real.pi_pos])]
            have hx_le : (s - Real.pi / 16) / (Real.pi / 8) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have := hSymm_mono hx_le
            rw [hSymm_half] at this
            linarith
          · have hθ_eq : Real.pi / 2 + Real.pi / 8 = 5 * Real.pi / 8 := by ring
            rw [hθ_eq]
            let seq : ℕ → ℝ := fun n => 5 * Real.pi / 8 - 1 / ((n : ℝ) + 17)
            have htend : Filter.Tendsto seq Filter.atTop (nhds (5 * Real.pi / 8)) := by
              have hsub : Filter.Tendsto (fun n : ℕ => 1 / (((n + 16 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 16)
              have heq : seq = fun n : ℕ => 5 * Real.pi / 8 - 1 / (((n + 16 : ℕ) : ℝ) + 1) := by
                funext n; dsimp only [seq]; push_cast; ring
              rw [heq]
              have h := (tendsto_const_nhds (x := 5 * Real.pi / 8)).sub hsub
              rw [sub_zero] at h
              exact h
            have hseq_lt : ∀ n : ℕ, seq n < 5 * Real.pi / 8 := fun n => by
              dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 17) by positivity]
            have hv1_0 : deriv v_fn (5 * Real.pi / 8) = 0 :=
              tendsto_nhds_unique (((hContDiff_deriv v_fn hv_sm).continuous.continuousAt.tendsto).comp htend)
                (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hv_zero_lt _ (hseq_lt n)).1.symm))
            have hv2_0 : deriv (deriv v_fn) (5 * Real.pi / 8) = 0 :=
              tendsto_nhds_unique
                (((hContDiff_deriv _ (hContDiff_deriv v_fn hv_sm)).continuous.continuousAt.tendsto).comp htend)
                (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hv_zero_lt _ (hseq_lt n)).2.symm))
            have hu1_ge : 1 / 4 ≤ deriv u_fn (5 * Real.pi / 8) := by
              apply ge_of_tendsto (((hContDiff_deriv u_fn hu_sm).continuous.continuousAt.tendsto).comp htend)
              filter_upwards with n
              change 1 / 4 ≤ deriv u_fn (seq n)
              have hge_lo : Real.pi / 2 - 1 / 16 ≤ seq n := by
                dsimp only [seq]
                have hsmall : 1 / ((n : ℝ) + 17) ≤ 1 / 16 :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
                linarith [Real.pi_gt_d2]
              rw [hu_lt (seq n) ⟨hge_lo, hseq_lt n⟩,
                  hFG_left (seq n - Real.pi / 2) (by linarith [hseq_lt n, Real.pi_pos])]
              have hx_le : (seq n - Real.pi / 2 - Real.pi / 16) / (Real.pi / 8) ≤ 1 / 2 := by
                rw [div_le_iff₀ (by positivity)]; linarith [hseq_lt n]
              have := hSymm_mono hx_le
              rw [hSymm_half] at this
              linarith
            exact ⟨hv1_0, hv2_0, hu1_ge⟩
        obtain ⟨hv1_0, hv2_0, hu1_ge⟩ := hv_zero_le
        dsimp only
        rw [hv1_0, hv2_0]
        refine ⟨le_rfl, by nlinarith, by norm_num, ?_⟩
        simp only [mul_zero, zero_mul, sub_zero]
        positivity
      · let θ := Real.pi / 2 + s
        let x₂ := (s - Real.pi / 8) / (Real.pi / 4)
        let x₁ := (s - Real.pi / 16) / (Real.pi / 8)
        have hx₂_pos : 0 < x₂ := div_pos (by linarith) (by positivity)
        have hx₂_le_half : x₂ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [hs.2])
        have hx₂_open : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₂_pos, by linarith⟩
        have hx₁_eq : x₁ = 1 / 2 + 2 * x₂ := by
          dsimp only [x₁, x₂]
          have : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          field_simp; ring
        let y := frame6UTurnY s
        have hy_eq : y = -(3 / 4 : ℝ) + (3 / 2 : ℝ) * symmStep x₂ := rfl
        have hy_open : y ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) :=
          ⟨by rw [hy_eq]; linarith [hSymm_pos x₂ hx₂_pos],
           by rw [hy_eq]; linarith [hSymm_lt_one x₂ hx₂_open.2]⟩
        have hy_nonpos : y ≤ 0 := by
          rw [hy_eq]; have := hSymm_mono hx₂_le_half; rw [hSymm_half] at this; linarith
        let d_y := 1 + 2048 * (9 / 16 - y ^ 2)
        have hd_y_bounds : 1 ≤ d_y ∧ d_y ≤ 1153 := by
          dsimp only [d_y]
          exact ⟨by nlinarith [hy_open.1, hy_open.2], by nlinarith [sq_nonneg y]⟩
        let phi_p := -192 * y / d_y
        let neg_phi_pp := (192 * d_y + 786432 * y ^ 2) / d_y ^ 2
        have hphi_p_nonneg : 0 ≤ phi_p := div_nonneg (by linarith) (by linarith [hd_y_bounds.1])
        have hneg_phi_pp_pos : 0 < neg_phi_pp :=
          div_pos (by linarith [hd_y_bounds.1, sq_nonneg y]) (pow_pos (by linarith [hd_y_bounds.1]) 2)
        have hv_jet : ∀ r : ℝ,
            HasDerivAt v_fn ((6 / Real.pi) * deriv symmStep ((r - 5 * Real.pi / 8) / (Real.pi / 4))) r := by
          intro r
          change HasDerivAt (fun q : ℝ => -(3 / 4 : ℝ) +
            (3 / 2 : ℝ) * symmStep ((q - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))) _ r
          have harg : HasDerivAt (fun q : ℝ => (q - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4))
              (4 / Real.pi) r := by
            refine ((((hasDerivAt_id r).sub_const (Real.pi / 2)).sub_const (Real.pi / 8)).div_const (Real.pi / 4)).congr_deriv ?_
            have : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            field_simp
          have hcomp := (((hSymm_sm.differentiable (by simp) _).hasDerivAt.comp r harg).const_mul (3 / 2 : ℝ)).const_add (-(3 / 4 : ℝ))
          refine hcomp.congr_deriv ?_
          rw [show r - Real.pi / 2 - Real.pi / 8 = r - 5 * Real.pi / 8 by ring]
          ring
        have hθ_arg2 : (θ - 5 * Real.pi / 8) / (Real.pi / 4) = x₂ := by
          dsimp only [θ, x₂]; congr 1; ring
        have hv1_eq : deriv v_fn θ = (6 / Real.pi) * deriv symmStep x₂ := by
          rw [(hv_jet θ).deriv, hθ_arg2]
        have hv2_eq : deriv (deriv v_fn) θ = (24 / Real.pi ^ 2) * deriv (deriv symmStep) x₂ := by
          have hv1_fn : deriv v_fn = fun r => (6 / Real.pi) * deriv symmStep ((r - 5 * Real.pi / 8) / (Real.pi / 4)) :=
            funext fun r => (hv_jet r).deriv
          rw [hv1_fn]
          have harg : HasDerivAt (fun r : ℝ => (r - 5 * Real.pi / 8) / (Real.pi / 4)) (4 / Real.pi) θ := by
            refine (((hasDerivAt_id θ).sub_const (5 * Real.pi / 8)).div_const (Real.pi / 4)).congr_deriv ?_
            have : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            field_simp
          have hd1_sm := hContDiff_deriv symmStep hSymm_sm
          have hcomp : HasDerivAt (fun r => (6 / Real.pi) * deriv symmStep ((r - 5 * Real.pi / 8) / (Real.pi / 4))) _ θ :=
            ((hd1_sm.differentiable (by simp) _).hasDerivAt.comp θ harg).const_mul (6 / Real.pi)
          rw [hcomp.deriv, hθ_arg2]
          ring
        have hPhi_jet : ∀ w ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4),
            HasDerivAt frame6ShearPhi (-192 * w / (1 + 2048 * (9 / 16 - w ^ 2))) w ∧
            HasDerivAt (deriv frame6ShearPhi)
              (-((192 * (1 + 2048 * (9 / 16 - w ^ 2)) + 786432 * w ^ 2) /
                  (1 + 2048 * (9 / 16 - w ^ 2)) ^ 2)) w := by
          have h1_fn : ∀ w ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4),
              HasDerivAt frame6ShearPhi (-192 * w / (1 + 2048 * (9 / 16 - w ^ 2))) w := by
            intro w hw
            have hev : frame6ShearPhi =ᶠ[nhds w] fun z =>
                (3 / 64 : ℝ) * Real.log (1 + 2048 * (9 / 16 - z ^ 2)) := by
              filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz
              unfold frame6ShearPhi
              rw [hSymm_zero _ (by nlinarith [hz.1, hz.2])]
              ring_nf
            have hpos : 0 < 1 + 2048 * (9 / 16 - w ^ 2) := by nlinarith [hw.1, hw.2]
            have hd_in : HasDerivAt (fun z : ℝ => 1 + 2048 * (9 / 16 - z ^ 2)) (-4096 * w) w := by
              refine (((((hasDerivAt_id w).pow 2).const_sub (9 / 16 : ℝ)).const_mul 2048).const_add 1).congr_deriv ?_
              dsimp only [id]; ring
            refine ((((Real.hasDerivAt_log (ne_of_gt hpos)).comp w hd_in).const_mul (3 / 64 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
            field_simp [ne_of_gt hpos]; ring
          intro w hw
          refine ⟨h1_fn w hw, ?_⟩
          have hev1 : deriv frame6ShearPhi =ᶠ[nhds w]
              fun z => -192 * z / (1 + 2048 * (9 / 16 - z ^ 2)) := by
            filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz using (h1_fn z hz).deriv
          have hpos : 0 < 1 + 2048 * (9 / 16 - w ^ 2) := by nlinarith [hw.1, hw.2]
          have hnum : HasDerivAt (fun z : ℝ => -192 * z) (-192) w := by
            refine ((hasDerivAt_id w).const_mul (-192 : ℝ)).congr_deriv ?_
            ring
          have hden : HasDerivAt (fun z : ℝ => 1 + 2048 * (9 / 16 - z ^ 2)) (-4096 * w) w := by
            refine (((((hasDerivAt_id w).pow 2).const_sub (9 / 16 : ℝ)).const_mul 2048).const_add 1).congr_deriv ?_
            dsimp only [id]; ring
          refine ((hnum.div hden (ne_of_gt hpos)).congr_of_eventuallyEq hev1).congr_deriv ?_
          field_simp [ne_of_gt hpos]
          ring
        have hθ_open : θ ∈ Set.Ioo (5 * Real.pi / 8) (13 * Real.pi / 16) := by
          dsimp only [θ]; exact ⟨by linarith [hs_gt], by linarith [hs.2, Real.pi_pos]⟩
        have hu1_near : ∀ r ∈ Set.Ioo (5 * Real.pi / 8) (13 * Real.pi / 16),
            HasDerivAt u_fn
              ((1 / 2) * (1 - symmStep ((r - 9 * Real.pi / 16) / (Real.pi / 8))) +
                deriv frame6ShearPhi (v_fn r) * deriv v_fn r) r := by
          intro r hr
          change HasDerivAt (fun q => (-1 + frame6UTurnG (q - Real.pi / 2)) + frame6ShearPhi (v_fn q)) _ r
          have hg_r : HasDerivAt (fun q => -1 + frame6UTurnG (q - Real.pi / 2))
              ((1 / 2) * (1 - symmStep ((r - 9 * Real.pi / 16) / (Real.pi / 8)))) r := by
            have h1 := ((hUTG_hd (r - Real.pi / 2)).comp r
              ((hasDerivAt_id r).sub_const (Real.pi / 2))).const_add (-1)
            refine h1.congr_deriv ?_
            rw [mul_one, hFG_left (r - Real.pi / 2) (by linarith [hr.2]),
                show r - Real.pi / 2 - Real.pi / 16 = r - 9 * Real.pi / 16 by ring]
          have hp_r : HasDerivAt (fun q => frame6ShearPhi (v_fn q))
              (deriv frame6ShearPhi (v_fn r) * deriv v_fn r) r :=
            ((hPhi_sm.differentiable (by simp) (v_fn r)).hasDerivAt).comp r
              ((hv_sm.differentiable (by simp) r).hasDerivAt)
          exact hg_r.add hp_r
        let gp := (1 / 2 : ℝ) * (1 - symmStep x₁)
        let neg_gpp := (4 / Real.pi) * deriv symmStep x₁
        have hθ_arg1 : (θ - 9 * Real.pi / 16) / (Real.pi / 8) = x₁ := by
          dsimp only [θ, x₁]; congr 1; ring
        have hv_θ_eq : v_fn θ = y := by
          dsimp only [v_fn, y, frame6Gamma1Sheared, frame6Gamma1, θ]
          rw [show Real.pi / 2 + s - Real.pi / 2 = s by ring]
        have hu1_eq : deriv u_fn θ = gp + phi_p * deriv v_fn θ := by
          rw [(hu1_near θ hθ_open).deriv, hθ_arg1, hv_θ_eq, (hPhi_jet y hy_open).1.deriv]
        have hu2_eq : deriv (deriv u_fn) θ =
            -neg_gpp - neg_phi_pp * (deriv v_fn θ) ^ 2 + phi_p * deriv (deriv v_fn) θ := by
          have hev_u1 : deriv u_fn =ᶠ[nhds θ] fun r =>
              (1 / 2) * (1 - symmStep ((r - 9 * Real.pi / 16) / (Real.pi / 8))) +
                deriv frame6ShearPhi (v_fn r) * deriv v_fn r := by
            filter_upwards [isOpen_Ioo.mem_nhds hθ_open] with r hr using (hu1_near r hr).deriv
          rw [hev_u1.deriv_eq]
          have hd_g1 : HasDerivAt (fun r => (1 / 2 : ℝ) * (1 - symmStep ((r - 9 * Real.pi / 16) / (Real.pi / 8))))
              (-neg_gpp) θ := by
            have harg : HasDerivAt (fun r : ℝ => (r - 9 * Real.pi / 16) / (Real.pi / 8)) (8 / Real.pi) θ := by
              refine (((hasDerivAt_id θ).sub_const (9 * Real.pi / 16)).div_const (Real.pi / 8)).congr_deriv ?_
              have : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
              field_simp
            have h1 := (((hSymm_sm.differentiable (by simp) _).hasDerivAt.comp θ harg).const_sub 1).const_mul (1 / 2 : ℝ)
            refine h1.congr_deriv ?_
            rw [hθ_arg1]; dsimp only [neg_gpp]; ring
          have hd_p1 : HasDerivAt (fun r => deriv frame6ShearPhi (v_fn r))
              (-neg_phi_pp * deriv v_fn θ) θ := by
            have h1 := (hPhi_jet y hy_open).2
            rw [← hv_θ_eq] at h1
            refine (h1.comp θ ((hv_sm.differentiable (by simp) θ).hasDerivAt)).congr_deriv ?_
            rw [hv_θ_eq]
          have hd_v1 : HasDerivAt (deriv v_fn) (deriv (deriv v_fn) θ) θ :=
            ((hContDiff_deriv v_fn hv_sm).differentiable (by simp) θ).hasDerivAt
          have hd_prod := hd_p1.mul hd_v1
          have htot2 : HasDerivAt (fun r =>
              (1 / 2) * (1 - symmStep ((r - 9 * Real.pi / 16) / (Real.pi / 8))) +
                deriv frame6ShearPhi (v_fn r) * deriv v_fn r) _ θ :=
            hd_g1.add hd_prod
          rw [htot2.deriv, hv_θ_eq, (hPhi_jet y hy_open).1.deriv]
          dsimp only [phi_p]
          ring
        have hv1_pos : 0 < deriv v_fn θ := by
          rw [hv1_eq]
          have hd1_pos : 0 < deriv symmStep x₂ := by
            rw [(hSymm_hd1 x₂ hx₂_open).deriv]
            have hp_pos : 0 < p_st x₂ :=
              add_pos (inv_pos.mpr (pow_pos hx₂_pos 2)) (inv_pos.mpr (pow_pos (by linarith [hx₂_open.2]) 2))
            have := hSymm_pos x₂ hx₂_pos
            have := hSymm_lt_one x₂ hx₂_open.2
            positivity
          exact mul_pos (by positivity) hd1_pos
        have hgp_nonneg : 0 ≤ gp := by dsimp only [gp]; linarith [hSymm_le_one x₁]
        have hneg_gpp_nonneg : 0 ≤ neg_gpp :=
          mul_nonneg (by positivity) (hSymm_deriv_bounds x₁).1
        have hW_eq : deriv u_fn θ * deriv (deriv v_fn) θ - deriv v_fn θ * deriv (deriv u_fn) θ =
            gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp + neg_phi_pp * (deriv v_fn θ) ^ 3 := by
          rw [hu1_eq, hu2_eq]; ring
        let S := Real.sqrt ((deriv u_fn θ) ^ 2 + (deriv v_fn θ) ^ 2)
        have hsq_pos : 0 < (deriv u_fn θ) ^ 2 + (deriv v_fn θ) ^ 2 := by positivity
        have hS_pos : 0 < S := Real.sqrt_pos.mpr hsq_pos
        have hS_sq : S ^ 2 = (deriv u_fn θ) ^ 2 + (deriv v_fn θ) ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
        have hTC_le_9 : neg_phi_pp * (deriv v_fn θ) ^ 3 ≤ 9 * S ^ 3 := by
          have hS2_ge : ((phi_p ^ 2 + 1) * (deriv v_fn θ) ^ 2) ≤ S ^ 2 := by
            rw [hS_sq, hu1_eq]
            have hcross : 0 ≤ gp * phi_p * deriv v_fn θ :=
              mul_nonneg (mul_nonneg hgp_nonneg hphi_p_nonneg) (le_of_lt hv1_pos)
            have hid_s : (gp + phi_p * deriv v_fn θ) ^ 2 + (deriv v_fn θ) ^ 2 -
                (phi_p ^ 2 + 1) * (deriv v_fn θ) ^ 2 =
                gp ^ 2 + 2 * (gp * phi_p * deriv v_fn θ) := by ring
            linarith [sq_nonneg gp]
          have hpoly_d : ∀ d : ℝ, 1 ≤ d → d ≤ 1153 →
              4096 * d ^ 2 * (20754 - 9 * d) ^ 2 ≤ 729 * ((d - 9) ^ 2 + 20673) ^ 3 := by
            intro d hd1 hd2
            let X := (d - 9) ^ 2 + 1249
            let Y : ℝ := 9712
            have hX_pos : 0 < X := by dsimp only [X]; positivity
            have hamgm : 27 * X * Y ^ 2 ≤ (X + 2 * Y) ^ 3 := by
              have hid : (X + 2 * Y) ^ 3 - 27 * X * Y ^ 2 = (X - Y) ^ 2 * (X + 8 * Y) := by ring
              have hnn : 0 ≤ (X - Y) ^ 2 * (X + 8 * Y) :=
                mul_nonneg (sq_nonneg _) (by dsimp only [Y]; linarith)
              linarith
            have hlin : d * (20754 - 9 * d) ≤ 18954 * d + 90000 := by
              have hid : (18954 * d + 90000) - d * (20754 - 9 * d) = 9 * (d - 100) ^ 2 := by ring
              linarith [sq_nonneg (d - 100)]
            have hlin_nonneg : 0 ≤ d * (20754 - 9 * d) := mul_nonneg (by linarith) (by linarith)
            have hsq_le : d ^ 2 * (20754 - 9 * d) ^ 2 ≤ (18954 * d + 90000) ^ 2 := by
              calc d ^ 2 * (20754 - 9 * d) ^ 2 = (d * (20754 - 9 * d)) ^ 2 := by ring
                _ ≤ (18954 * d + 90000) ^ 2 := by gcongr
            let K₁ : ℝ := 729 * 27 * 9712 ^ 2
            have hquad : 4096 * (18954 * d + 90000) ^ 2 ≤ K₁ * X := by
              dsimp only [K₁, X]
              let A₂ : ℝ := 385053647616
              let A₁ : ℝ := -47392458241536
              let A₀ : ℝ := 2436045213980160
              have hdiff : (729 * 27 * (9712 : ℝ) ^ 2) * ((d - 9) ^ 2 + 1249) -
                  4096 * (18954 * d + 90000) ^ 2 = A₂ * d ^ 2 + A₁ * d + A₀ := by
                dsimp only [A₂, A₁, A₀]; ring
              have hdisc : 0 < 4 * A₂ * A₀ - A₁ ^ 2 := by dsimp only [A₂, A₁, A₀]; norm_num
              have hid2 : 4 * A₂ * (A₂ * d ^ 2 + A₁ * d + A₀) =
                  (2 * A₂ * d + A₁) ^ 2 + (4 * A₂ * A₀ - A₁ ^ 2) := by ring
              have h4A_pos : 0 < 4 * A₂ * (A₂ * d ^ 2 + A₁ * d + A₀) := by
                rw [hid2]; linarith [sq_nonneg (2 * A₂ * d + A₁)]
              have hq_pos : 0 < A₂ * d ^ 2 + A₁ * d + A₀ := by
                dsimp only [A₂] at h4A_pos; linarith
              linarith
            have hXY : X + 2 * Y = (d - 9) ^ 2 + 20673 := by dsimp only [X, Y]; ring
            calc 4096 * d ^ 2 * (20754 - 9 * d) ^ 2
                ≤ 4096 * (18954 * d + 90000) ^ 2 := by linarith [hsq_le]
              _ ≤ K₁ * X := hquad
              _ = 729 * (27 * X * Y ^ 2) := by dsimp only [K₁, Y]; ring
              _ ≤ 729 * (X + 2 * Y) ^ 3 := by linarith [hamgm]
              _ = 729 * ((d - 9) ^ 2 + 20673) ^ 3 := by rw [hXY]
          have hy2_eq : y ^ 2 = (1153 - d_y) / 2048 := by dsimp only [d_y]; ring
          have h_ident1 : 36864 * y ^ 2 + d_y ^ 2 = (d_y - 9) ^ 2 + 20673 := by
            rw [hy2_eq]; ring
          have h_ident2 : 192 * d_y + 786432 * y ^ 2 = (64 / 3) * (20754 - 9 * d_y) := by
            rw [hy2_eq]; ring
          have hdy_pos : 0 < d_y := by linarith [hd_y_bounds.1]
          have hdy_ne : d_y ≠ 0 := ne_of_gt hdy_pos
          have hsq_main : (neg_phi_pp) ^ 2 ≤ 81 * (phi_p ^ 2 + 1) ^ 3 := by
            dsimp only [neg_phi_pp, phi_p]
            have h1 : (-192 * y / d_y) ^ 2 + 1 = ((d_y - 9) ^ 2 + 20673) / d_y ^ 2 := by
              field_simp [hdy_ne]; linarith [h_ident1]
            rw [h1, h_ident2, div_pow, div_pow, mul_div_assoc',
                div_le_div_iff₀ (pow_pos (pow_pos hdy_pos 2) 2) (pow_pos (pow_pos hdy_pos 2) 3)]
            have hp := hpoly_d d_y hd_y_bounds.1 hd_y_bounds.2
            have hscale : ((64 / 3 : ℝ) * (20754 - 9 * d_y)) ^ 2 * (d_y ^ 2) ^ 3 =
                (d_y ^ 4 / 9) * (4096 * d_y ^ 2 * (20754 - 9 * d_y) ^ 2) := by ring
            have hscale2 : 81 * ((d_y - 9) ^ 2 + 20673) ^ 3 * (d_y ^ 2) ^ 2 =
                (d_y ^ 4 / 9) * (729 * ((d_y - 9) ^ 2 + 20673) ^ 3) := by ring
            rw [hscale, hscale2]
            exact mul_le_mul_of_nonneg_left hp (div_nonneg (pow_nonneg (le_of_lt hdy_pos) 4) (by norm_num))
          have hsq_v : (neg_phi_pp * (deriv v_fn θ) ^ 3) ^ 2 ≤ (9 * S ^ 3) ^ 2 := by
            calc (neg_phi_pp * (deriv v_fn θ) ^ 3) ^ 2
                = neg_phi_pp ^ 2 * ((deriv v_fn θ) ^ 2) ^ 3 := by ring
              _ ≤ 81 * (phi_p ^ 2 + 1) ^ 3 * ((deriv v_fn θ) ^ 2) ^ 3 :=
                  mul_le_mul_of_nonneg_right hsq_main (by positivity)
              _ = 81 * ((phi_p ^ 2 + 1) * (deriv v_fn θ) ^ 2) ^ 3 := by ring
              _ ≤ 81 * (S ^ 2) ^ 3 := by gcongr
              _ = (9 * S ^ 3) ^ 2 := by ring
          exact hle_of_sq (by positivity) hsq_v
        rcases lt_or_ge (1 / 4 : ℝ) x₂ with hx₂_gt4 | hx₂_le4
        · have hx₁_gt1 : 1 < x₁ := by linarith [hx₁_eq]
          have hgp0 : gp = 0 := by
            dsimp only [gp]; rw [hSymm_one x₁ (le_of_lt hx₁_gt1)]; norm_num
          have hgpp0 : neg_gpp = 0 := by
            dsimp only [neg_gpp]
            have hev : symmStep =ᶠ[nhds x₁] fun _ => (1 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds hx₁_gt1] with r hr using hSymm_one r (le_of_lt hr)
            rw [hev.deriv_eq, deriv_const, mul_zero]
          dsimp only
          refine ⟨le_of_lt hv1_pos, hsq_pos, ?_, ?_⟩
          · rw [hW_eq, hgp0, hgpp0]
            simp only [zero_mul, mul_zero, add_zero, zero_add]
            exact le_of_lt (mul_pos hneg_phi_pp_pos (pow_pos hv1_pos 3))
          · rw [hW_eq, hgp0, hgpp0]
            have hS3_pos : 0 < S ^ 3 := pow_pos hS_pos 3
            linarith [hTC_le_9]
        · obtain ⟨hd2_pos, hd2_ub⟩ := hSymm_d2_quarter x₂ ⟨hx₂_pos, hx₂_le4⟩
          have hv2_pos : 0 < deriv (deriv v_fn) θ := by rw [hv2_eq]; positivity
          have hW_nonneg : 0 ≤ deriv u_fn θ * deriv (deriv v_fn) θ - deriv v_fn θ * deriv (deriv u_fn) θ := by
            rw [hW_eq]; positivity
          suffices hTAB : gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp ≤ (13 / 2 : ℝ) * S ^ 3 by
            dsimp only
            exact ⟨le_of_lt hv1_pos, hsq_pos, hW_nonneg, by rw [hW_eq]; linarith [hTC_le_9, hTAB]⟩
          have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
          have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
          have hpow271_4 : (53 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 := by norm_num
          have hneg_gpp_glob : neg_gpp ≤ 800 / 314 := by
            dsimp only [neg_gpp]
            calc (4 / Real.pi) * deriv symmStep x₁
                ≤ (4 / Real.pi) * 2 := mul_le_mul_of_nonneg_left (hSymm_deriv_bounds x₁).2 (by positivity)
              _ = 8 / Real.pi := by ring
              _ ≤ 8 / (314 / 100) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi_lo)
              _ = 800 / 314 := by norm_num
          have hYoungSub : ∀ (a₂ b₂ eh2_lo eh1_lo : ℝ) (m2 M1 : ℕ),
              x₂ ∈ Set.Icc a₂ b₂ →
              0 < a₂ → b₂ ≤ 1 / 8 →
              1 < eh2_lo → 0 < eh1_lo →
              (m2 : ℝ) / 2 ≤ h_st b₂ → eh2_lo ^ 2 ≤ (271 / 100 : ℝ) ^ m2 →
              -((M1 : ℝ) / 2) ≤ h_st (1 / 2 + 2 * b₂) → eh1_lo ^ 2 * (272 / 100 : ℝ) ^ M1 ≤ 1 →
              (let s2_hi := (1 + eh2_lo)⁻¹
               let s1_hi := (1 + eh1_lo)⁻¹
               let gp_lb := (1 / 2) * (1 - s1_hi)
               let phip_lb := 144 * (1 - 2 * s2_hi) / (1 + 4608 * s2_hi)
               let r_ub := (400 / 314) * ((a₂ ^ 2)⁻¹ + 16 / 9)
               (4 / 27) * (r_ub / (gp_lb * phip_lb) + (800 / 314) / (gp_lb ^ 2 * phip_lb)) ≤ 13 / 2) →
              gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp ≤ (13 / 2 : ℝ) * S ^ 3 := by
            intro a₂ b₂ eh2_lo eh1_lo m2 M1 hx_in ha_pos hb_le heh2_gt1 heh1 hm2 hpow2 hM1 hpow1 hnum
            dsimp only at hnum
            let s2_hi := (1 + eh2_lo)⁻¹
            let s1_hi := (1 + eh1_lo)⁻¹
            let gp_lb := (1 / 2 : ℝ) * (1 - s1_hi)
            let phip_lb := 144 * (1 - 2 * s2_hi) / (1 + 4608 * s2_hi)
            let r_ub := (400 / 314 : ℝ) * ((a₂ ^ 2)⁻¹ + 16 / 9)
            have hb_open : b₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx_in.1, hx_in.2], by linarith⟩
            have hs2_le : symmStep x₂ ≤ s2_hi := by
              calc symmStep x₂ ≤ symmStep b₂ := hSymm_mono hx_in.2
                _ ≤ s2_hi := by
                    rw [hSymm_open_eq b₂ hb_open]
                    have hE2 : eh2_lo ^ 2 ≤ Real.exp (h_st b₂) ^ 2 := by
                      calc eh2_lo ^ 2 ≤ (271 / 100 : ℝ) ^ m2 := hpow2
                        _ ≤ (Real.exp 1) ^ m2 := by gcongr; linarith [Real.exp_one_gt_d9]
                        _ = Real.exp (m2 : ℝ) := by simp [← Real.exp_nat_mul]
                        _ ≤ Real.exp (2 * h_st b₂) := Real.exp_le_exp.mpr (by linarith)
                        _ = Real.exp (h_st b₂) ^ 2 := by symm; simpa using (Real.exp_nat_mul (h_st b₂) 2).symm
                    have hE : eh2_lo ≤ Real.exp (h_st b₂) :=
                      hle_of_sq (le_of_lt (Real.exp_pos _)) hE2
                    exact inv_anti₀ (by linarith) (by linarith)
            have hs1_le : symmStep x₁ ≤ s1_hi := by
              have hx1_le : x₁ ≤ 1 / 2 + 2 * b₂ := by linarith [hx₁_eq, hx_in.2]
              calc symmStep x₁ ≤ symmStep (1 / 2 + 2 * b₂) := hSymm_mono hx1_le
                _ ≤ s1_hi := by
                    have hb1_open : 1 / 2 + 2 * b₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
                    rw [hSymm_open_eq _ hb1_open]
                    set E1 := Real.exp (h_st (1 / 2 + 2 * b₂))
                    set En1 := Real.exp (-h_st (1 / 2 + 2 * b₂))
                    have hE1_pos : 0 < E1 := Real.exp_pos _
                    have hEn1_pos : 0 < En1 := Real.exp_pos _
                    have hprod1 : E1 * En1 = 1 := by
                      dsimp only [E1, En1]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                    have hEn1_hi : En1 ^ 2 ≤ (272 / 100 : ℝ) ^ M1 := by
                      calc En1 ^ 2 = Real.exp (2 * (-h_st (1 / 2 + 2 * b₂))) := by
                            dsimp only [En1]; symm; simpa using Real.exp_nat_mul (-h_st (1 / 2 + 2 * b₂)) 2
                        _ ≤ Real.exp (M1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
                        _ = (Real.exp 1) ^ M1 := by simp [← Real.exp_nat_mul]
                        _ ≤ (272 / 100 : ℝ) ^ M1 := by gcongr; linarith [Real.exp_one_lt_d9]
                    have h1 : eh1_lo ^ 2 * En1 ^ 2 ≤ E1 ^ 2 * En1 ^ 2 := by
                      calc eh1_lo ^ 2 * En1 ^ 2 ≤ eh1_lo ^ 2 * (272 / 100 : ℝ) ^ M1 :=
                            mul_le_mul_of_nonneg_left hEn1_hi (sq_nonneg _)
                        _ ≤ 1 := hpow1
                        _ = (E1 * En1) ^ 2 := by rw [hprod1]; norm_num
                        _ = E1 ^ 2 * En1 ^ 2 := by ring
                    have h2 : eh1_lo ^ 2 ≤ E1 ^ 2 :=
                      le_of_mul_le_mul_right h1 (pow_pos hEn1_pos 2)
                    have h3 : eh1_lo ≤ E1 := hle_of_sq (le_of_lt hE1_pos) h2
                    exact inv_anti₀ (by positivity) (by linarith)
            have hs1_hi_lt1 : s1_hi < 1 := by
              dsimp only [s1_hi]; rw [inv_lt_one_iff₀]; right; linarith
            have hs2_hi_lt_half : s2_hi < 1 / 2 := by
              dsimp only [s2_hi]; rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
            have hs2_hi_pos : 0 < s2_hi := by dsimp only [s2_hi]; positivity
            have hgp_lb_pos : 0 < gp_lb := by dsimp only [gp_lb]; linarith
            have hgp_ge : gp_lb ≤ gp := by dsimp only [gp, gp_lb]; linarith
            have hphip_lb_pos : 0 < phip_lb := by
              dsimp only [phip_lb]; exact div_pos (by linarith) (by positivity)
            have hphip_ge : phip_lb ≤ phi_p := by
              dsimp only [phip_lb, phi_p]
              have hnum_eq : -192 * y = 144 * (1 - 2 * symmStep x₂) := by rw [hy_eq]; ring
              have hden_eq : d_y = 1 + 4608 * symmStep x₂ * (1 - symmStep x₂) := by
                dsimp only [d_y]; rw [hy_eq]; ring
              have hnum_ge : 144 * (1 - 2 * s2_hi) ≤ -192 * y := by rw [hnum_eq]; linarith
              have hden_le : d_y ≤ 1 + 4608 * s2_hi := by
                rw [hden_eq]
                have hv0 := hSymm_nonneg x₂
                have hprod_le : symmStep x₂ * (1 - symmStep x₂) ≤ symmStep x₂ := by
                  have hid : symmStep x₂ - symmStep x₂ * (1 - symmStep x₂) = (symmStep x₂) ^ 2 := by ring
                  linarith [sq_nonneg (symmStep x₂)]
                linarith
              calc 144 * (1 - 2 * s2_hi) / (1 + 4608 * s2_hi)
                  ≤ (-192 * y) / (1 + 4608 * s2_hi) :=
                    div_le_div_of_nonneg_right hnum_ge (by positivity)
                _ ≤ (-192 * y) / d_y :=
                    div_le_div_of_nonneg_left (by linarith) (by linarith [hd_y_bounds.1]) hden_le
            have hv2_ratio : deriv (deriv v_fn) θ ≤ deriv v_fn θ * r_ub := by
              rw [hv2_eq, hv1_eq]
              have h_inv_a : (x₂ ^ 2)⁻¹ ≤ (a₂ ^ 2)⁻¹ :=
                (inv_le_inv₀ (pow_pos hx₂_pos 2) (pow_pos ha_pos 2)).mpr (by gcongr; exact hx_in.1)
              have h_d2 : deriv (deriv symmStep) x₂ ≤ deriv symmStep x₂ * ((a₂ ^ 2)⁻¹ + 16 / 9) :=
                le_trans hd2_ub (mul_le_mul_of_nonneg_left (by linarith) (hSymm_deriv_bounds x₂).1)
              have h_pi : 4 / Real.pi ≤ 400 / 314 := by
                calc 4 / Real.pi ≤ 4 / (314 / 100) :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi_lo)
                  _ = 400 / 314 := by norm_num
              calc (24 / Real.pi ^ 2) * deriv (deriv symmStep) x₂
                  = (6 / Real.pi) * (4 / Real.pi) * deriv (deriv symmStep) x₂ := by ring
                _ ≤ (6 / Real.pi) * (4 / Real.pi) * (deriv symmStep x₂ * ((a₂ ^ 2)⁻¹ + 16 / 9)) :=
                    mul_le_mul_of_nonneg_left h_d2 (by positivity)
                _ = ((6 / Real.pi) * deriv symmStep x₂) * ((4 / Real.pi) * ((a₂ ^ 2)⁻¹ + 16 / 9)) := by ring
                _ ≤ ((6 / Real.pi) * deriv symmStep x₂) * r_ub :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right h_pi (by positivity))
                      (by rw [← hv1_eq]; exact le_of_lt hv1_pos)
            have hyoung : (27 / 4 : ℝ) * gp ^ 2 * phi_p * deriv v_fn θ ≤ S ^ 3 := by
              have hS_ge_u1 : gp + phi_p * deriv v_fn θ ≤ S := by
                have hsq : (gp + phi_p * deriv v_fn θ) ^ 2 ≤ S ^ 2 := by
                  rw [hS_sq, hu1_eq]; linarith [sq_nonneg (deriv v_fn θ)]
                exact hle_of_sq (le_of_lt hS_pos) hsq
              have hcube : (gp + phi_p * deriv v_fn θ) ^ 3 ≤ S ^ 3 :=
                pow_le_pow_left₀ (add_nonneg hgp_nonneg (mul_nonneg hphi_p_nonneg (le_of_lt hv1_pos))) hS_ge_u1 3
              have halg : (27 / 4 : ℝ) * gp ^ 2 * (phi_p * deriv v_fn θ) ≤
                  (gp + phi_p * deriv v_fn θ) ^ 3 := by
                let B := phi_p * deriv v_fn θ
                have hB : 0 ≤ B := mul_nonneg hphi_p_nonneg (le_of_lt hv1_pos)
                have hid : 4 * (gp + B) ^ 3 - 27 * gp ^ 2 * B = (gp - 2 * B) ^ 2 * (4 * gp + B) := by ring
                have hnn : 0 ≤ (gp - 2 * B) ^ 2 * (4 * gp + B) :=
                  mul_nonneg (sq_nonneg _) (by linarith)
                linarith
              linarith
            have h_lhs_le : gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp ≤
                deriv v_fn θ * gp ^ 2 * (r_ub / gp_lb + (800 / 314) / gp_lb ^ 2) := by
              have h1 : gp * deriv (deriv v_fn) θ ≤ deriv v_fn θ * (gp * r_ub) := by
                have := mul_le_mul_of_nonneg_left hv2_ratio hgp_nonneg
                linarith
              have h2 : deriv v_fn θ * neg_gpp ≤ deriv v_fn θ * (800 / 314) :=
                mul_le_mul_of_nonneg_left hneg_gpp_glob (le_of_lt hv1_pos)
              have hr_pos : 0 < r_ub := by dsimp only [r_ub]; positivity
              have hg1 : gp * r_ub ≤ gp ^ 2 * (r_ub / gp_lb) := by
                rw [mul_div_assoc', le_div_iff₀ hgp_lb_pos]
                have : gp * r_ub * gp_lb ≤ gp * r_ub * gp :=
                  mul_le_mul_of_nonneg_left hgp_ge (mul_nonneg hgp_nonneg (le_of_lt hr_pos))
                linarith [show gp ^ 2 * r_ub = gp * r_ub * gp by ring]
              have hg2 : (800 / 314 : ℝ) ≤ gp ^ 2 * ((800 / 314) / gp_lb ^ 2) := by
                rw [mul_div_assoc', le_div_iff₀ (pow_pos hgp_lb_pos 2)]
                have hsq_g : gp_lb ^ 2 ≤ gp ^ 2 := by gcongr
                have := mul_le_mul_of_nonneg_left hsq_g (show (0 : ℝ) ≤ 800 / 314 by norm_num)
                linarith
              have hsum_g : gp * r_ub + 800 / 314 ≤ gp ^ 2 * (r_ub / gp_lb + (800 / 314) / gp_lb ^ 2) := by
                linarith
              have hmul_v := mul_le_mul_of_nonneg_left hsum_g (le_of_lt hv1_pos)
              linarith
            have hnum' : r_ub / gp_lb + (800 / 314) / gp_lb ^ 2 ≤ (13 / 2) * (27 / 4) * phip_lb := by
              have h_eq : (r_ub / gp_lb + (800 / 314) / gp_lb ^ 2) / phip_lb =
                  r_ub / (gp_lb * phip_lb) + (800 / 314) / (gp_lb ^ 2 * phip_lb) := by
                field_simp [ne_of_gt hgp_lb_pos, ne_of_gt hphip_lb_pos]
              have hdiv : (r_ub / gp_lb + (800 / 314) / gp_lb ^ 2) / phip_lb ≤ (13 / 2) * (27 / 4) := by
                rw [h_eq]
                dsimp only [gp_lb, phip_lb, r_ub, s2_hi, s1_hi]
                linarith [hnum]
              exact (div_le_iff₀ hphip_lb_pos).mp hdiv
            calc gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp
                ≤ deriv v_fn θ * gp ^ 2 * (r_ub / gp_lb + (800 / 314) / gp_lb ^ 2) := h_lhs_le
              _ ≤ deriv v_fn θ * gp ^ 2 * ((13 / 2) * (27 / 4) * phip_lb) :=
                  mul_le_mul_of_nonneg_left hnum' (mul_nonneg (le_of_lt hv1_pos) (sq_nonneg gp))
              _ ≤ deriv v_fn θ * gp ^ 2 * ((13 / 2) * (27 / 4) * phi_p) := by
                  have : 0 ≤ deriv v_fn θ * gp ^ 2 := mul_nonneg (le_of_lt hv1_pos) (sq_nonneg gp)
                  gcongr
              _ = (13 / 2) * ((27 / 4) * gp ^ 2 * phi_p * deriv v_fn θ) := by ring
              _ ≤ (13 / 2) * S ^ 3 := mul_le_mul_of_nonneg_left hyoung (by norm_num)
          have hWMonoSub : ∀ (a₂ b₂ eh2_hi eh2_lo gp_ub gpp_ub : ℝ) (M2 m2 : ℕ),
              x₂ ∈ Set.Icc a₂ b₂ →
              1 / 64 ≤ a₂ → b₂ ≤ 1 / 4 →
              0 < eh2_hi → 1 < eh2_lo → 0 ≤ gp_ub → 0 ≤ gpp_ub →
              h_st a₂ ≤ (M2 : ℝ) / 2 → (272 / 100 : ℝ) ^ M2 ≤ eh2_hi ^ 2 →
              (m2 : ℝ) / 2 ≤ h_st b₂ → eh2_lo ^ 2 ≤ (271 / 100 : ℝ) ^ m2 →
              gp ≤ gp_ub → neg_gpp ≤ gpp_ub →
              (let s2_lo := (1 + eh2_hi)⁻¹
               let s2_hi := (1 + eh2_lo)⁻¹
               let w_lo := s2_lo * (1 - s2_lo)
               let w_hi := s2_hi * (1 - s2_hi)
               let p_b := (b₂ ^ 2)⁻¹ + ((1 - b₂) ^ 2)⁻¹
               let p_a := (a₂ ^ 2)⁻¹ + ((1 - a₂) ^ 2)⁻¹
               let utp_lb := (86400 / 315) * (w_lo / (1 + 4608 * w_lo)) * (1 - 2 * s2_hi) * p_b
               let yp_lb := (600 / 315) * w_lo * p_b
               let spd_sq_lb := utp_lb ^ 2 + yp_lb ^ 2
               let yp_ub := (600 / 314) * w_hi * p_a
               let ypp_ub := yp_ub * (400 / 314) * ((a₂ ^ 2)⁻¹ + 16 / 9)
               let num_ub := gp_ub * ypp_ub + yp_ub * gpp_ub
               4 * num_ub ^ 2 ≤ 169 * spd_sq_lb ^ 3) →
              gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp ≤ (13 / 2 : ℝ) * S ^ 3 := by
            intro a₂ b₂ eh2_hi eh2_lo gp_ub gpp_ub M2 m2 hx_in ha_ge hb_le heh2_hi heh2_lo hgp_ub0 hgpp_ub0
              hM2 hpowM2 hm2 hpowm2 hgp_le hgpp_le hnum
            dsimp only at hnum
            let s2_lo := (1 + eh2_hi)⁻¹
            let s2_hi := (1 + eh2_lo)⁻¹
            have ha_pos : 0 < a₂ := by linarith
            have ha_open : a₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_pos, by linarith [hx_in.1, hx_in.2]⟩
            have hb_open : b₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx_in.1, hx_in.2], by linarith⟩
            have hs2_ge : s2_lo ≤ symmStep x₂ := by
              calc s2_lo ≤ symmStep a₂ := by
                    rw [hSymm_open_eq a₂ ha_open]
                    have hE2 : Real.exp (h_st a₂) ^ 2 ≤ eh2_hi ^ 2 := by
                      calc Real.exp (h_st a₂) ^ 2 = Real.exp (2 * h_st a₂) := by
                            symm; simpa using Real.exp_nat_mul (h_st a₂) 2
                        _ ≤ Real.exp (M2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
                        _ = (Real.exp 1) ^ M2 := by simp [← Real.exp_nat_mul]
                        _ ≤ (272 / 100 : ℝ) ^ M2 := by gcongr; linarith [Real.exp_one_lt_d9]
                        _ ≤ eh2_hi ^ 2 := hpowM2
                    have hE : Real.exp (h_st a₂) ≤ eh2_hi := hle_of_sq (le_of_lt heh2_hi) hE2
                    exact inv_anti₀ (by positivity) (by linarith)
                _ ≤ symmStep x₂ := hSymm_mono hx_in.1
            have hs2_le : symmStep x₂ ≤ s2_hi := by
              calc symmStep x₂ ≤ symmStep b₂ := hSymm_mono hx_in.2
                _ ≤ s2_hi := by
                    rw [hSymm_open_eq b₂ hb_open]
                    have hE2 : eh2_lo ^ 2 ≤ Real.exp (h_st b₂) ^ 2 := by
                      calc eh2_lo ^ 2 ≤ (271 / 100 : ℝ) ^ m2 := hpowm2
                        _ ≤ (Real.exp 1) ^ m2 := by gcongr; linarith [Real.exp_one_gt_d9]
                        _ = Real.exp (m2 : ℝ) := by simp [← Real.exp_nat_mul]
                        _ ≤ Real.exp (2 * h_st b₂) := Real.exp_le_exp.mpr (by linarith)
                        _ = Real.exp (h_st b₂) ^ 2 := by symm; simpa using (Real.exp_nat_mul (h_st b₂) 2).symm
                    have hE : eh2_lo ≤ Real.exp (h_st b₂) :=
                      hle_of_sq (le_of_lt (Real.exp_pos _)) hE2
                    exact inv_anti₀ (by linarith) (by linarith)
            have hs2_lo_pos : 0 < s2_lo := by dsimp only [s2_lo]; positivity
            have hs2_hi_lt_half : s2_hi < 1 / 2 := by
              dsimp only [s2_hi]; rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
            let w := symmStep x₂ * (1 - symmStep x₂)
            let w_lo := s2_lo * (1 - s2_lo)
            let w_hi := s2_hi * (1 - s2_hi)
            have hw_lo_pos : 0 < w_lo := mul_pos hs2_lo_pos (by linarith)
            have hw_ge : w_lo ≤ w := by
              have hid : w - w_lo = (symmStep x₂ - s2_lo) * (1 - symmStep x₂ - s2_lo) := by
                dsimp only [w, w_lo]; ring
              have hnn := mul_nonneg (show 0 ≤ symmStep x₂ - s2_lo by linarith)
                (show 0 ≤ 1 - symmStep x₂ - s2_lo by linarith)
              linarith
            have hw_le : w ≤ w_hi := by
              have hid : w_hi - w = (s2_hi - symmStep x₂) * (1 - s2_hi - symmStep x₂) := by
                dsimp only [w, w_hi]; ring
              have hnn := mul_nonneg (show 0 ≤ s2_hi - symmStep x₂ by linarith)
                (show 0 ≤ 1 - s2_hi - symmStep x₂ by linarith)
              linarith
            have hw_frac_ge : w_lo / (1 + 4608 * w_lo) ≤ w / (1 + 4608 * w) := by
              rw [div_le_div_iff₀ (by positivity) (by linarith [hw_lo_pos, hw_ge])]
              have hid : w * (1 + 4608 * w_lo) - w_lo * (1 + 4608 * w) = w - w_lo := by ring
              linarith
            have hp_ge : p_st b₂ ≤ p_st x₂ :=
              hp_antitone ⟨le_trans ha_ge hx_in.1, le_trans hx_in.2 hb_le⟩
                ⟨le_trans ha_ge (le_trans hx_in.1 hx_in.2), hb_le⟩ hx_in.2
            have hp_le : p_st x₂ ≤ p_st a₂ :=
              hp_antitone ⟨ha_ge, le_trans (le_trans hx_in.1 hx_in.2) hb_le⟩
                ⟨le_trans ha_ge hx_in.1, le_trans hx_in.2 hb_le⟩ hx_in.1
            have hpb_pos : 0 < p_st b₂ :=
              add_pos (inv_pos.mpr (pow_pos hb_open.1 2)) (inv_pos.mpr (pow_pos (by linarith [hb_open.2]) 2))
            have hw_nonneg : 0 ≤ w := by linarith [hw_lo_pos, hw_ge]
            have hphip_v1_eq : phi_p * deriv v_fn θ =
                (864 / Real.pi) * (w / (1 + 4608 * w)) * (1 - 2 * symmStep x₂) * p_st x₂ := by
              dsimp only [phi_p]
              have hnum_y : -192 * y = 144 * (1 - 2 * symmStep x₂) := by rw [hy_eq]; ring
              have hden_y : d_y = 1 + 4608 * w := by dsimp only [d_y, w]; rw [hy_eq]; ring
              have hv1_w : deriv v_fn θ = (6 / Real.pi) * (w * p_st x₂) := by
                rw [hv1_eq, (hSymm_hd1 x₂ hx₂_open).deriv]
              rw [hnum_y, hden_y, hv1_w]
              ring
            let utp_lb := (86400 / 315 : ℝ) * (w_lo / (1 + 4608 * w_lo)) * (1 - 2 * s2_hi) * p_st b₂
            let yp_lb := (600 / 315 : ℝ) * w_lo * p_st b₂
            have hutp_lb_pos : 0 < utp_lb := by
              dsimp only [utp_lb]; exact mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (by linarith)) hpb_pos
            have hyp_lb_pos : 0 < yp_lb := by dsimp only [yp_lb]; positivity
            have hu1_ge_lb : utp_lb ≤ deriv u_fn θ := by
              have h864 : 86400 / 315 ≤ 864 / Real.pi := by
                calc (86400 / 315 : ℝ) = 864 / (315 / 100) := by norm_num
                  _ ≤ 864 / Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos (le_of_lt hpi_hi)
              have h1 : utp_lb ≤ phi_p * deriv v_fn θ := by
                rw [hphip_v1_eq]
                dsimp only [utp_lb]
                have hw_f_nn : 0 ≤ w / (1 + 4608 * w) := div_nonneg hw_nonneg (by linarith)
                have h864_nn : 0 ≤ 864 / Real.pi := by positivity
                have hm1 := mul_le_mul h864 hw_frac_ge (by positivity) h864_nn
                have hm2 := mul_le_mul hm1 (show 1 - 2 * s2_hi ≤ 1 - 2 * symmStep x₂ by linarith)
                  (by linarith) (mul_nonneg h864_nn hw_f_nn)
                exact mul_le_mul hm2 hp_ge (le_of_lt hpb_pos)
                  (mul_nonneg (mul_nonneg h864_nn hw_f_nn) (by linarith))
              rw [hu1_eq]; linarith [hgp_nonneg]
            have hv1_ge_lb : yp_lb ≤ deriv v_fn θ := by
              rw [hv1_eq, (hSymm_hd1 x₂ hx₂_open).deriv]
              change yp_lb ≤ (6 / Real.pi) * (w * p_st x₂)
              rw [← mul_assoc]
              have h6 : 600 / 315 ≤ 6 / Real.pi := by
                calc (600 / 315 : ℝ) = 6 / (315 / 100) := by norm_num
                  _ ≤ 6 / Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos (le_of_lt hpi_hi)
              dsimp only [yp_lb]
              have hm1 := mul_le_mul h6 hw_ge (le_of_lt hw_lo_pos) (by positivity)
              exact mul_le_mul hm1 hp_ge (le_of_lt hpb_pos) (mul_nonneg (by positivity) hw_nonneg)
            let yp_ub := (600 / 314 : ℝ) * w_hi * p_st a₂
            have hv1_le_ub : deriv v_fn θ ≤ yp_ub := by
              rw [hv1_eq, (hSymm_hd1 x₂ hx₂_open).deriv]
              change (6 / Real.pi) * (w * p_st x₂) ≤ yp_ub
              rw [← mul_assoc]
              have h6 : 6 / Real.pi ≤ 600 / 314 := by
                calc 6 / Real.pi ≤ 6 / (314 / 100) :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi_lo)
                  _ = 600 / 314 := by norm_num
              dsimp only [yp_ub]
              have hm1 := mul_le_mul h6 hw_le hw_nonneg (by norm_num)
              exact mul_le_mul hm1 hp_le (le_trans (le_of_lt hpb_pos) hp_ge)
                (mul_nonneg (by norm_num) (by linarith [hw_nonneg, hw_le]))
            let ypp_ub := yp_ub * (400 / 314) * ((a₂ ^ 2)⁻¹ + 16 / 9)
            have hv2_le_ub : deriv (deriv v_fn) θ ≤ ypp_ub := by
              rw [hv2_eq]
              have h_inv_a : (x₂ ^ 2)⁻¹ ≤ (a₂ ^ 2)⁻¹ :=
                (inv_le_inv₀ (pow_pos hx₂_pos 2) (pow_pos ha_pos 2)).mpr (by gcongr; exact hx_in.1)
              have h_d2 : deriv (deriv symmStep) x₂ ≤ deriv symmStep x₂ * ((a₂ ^ 2)⁻¹ + 16 / 9) :=
                le_trans hd2_ub (mul_le_mul_of_nonneg_left (by linarith) (hSymm_deriv_bounds x₂).1)
              have h_pi : 4 / Real.pi ≤ 400 / 314 := by
                calc 4 / Real.pi ≤ 4 / (314 / 100) :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi_lo)
                  _ = 400 / 314 := by norm_num
              calc (24 / Real.pi ^ 2) * deriv (deriv symmStep) x₂
                  ≤ (24 / Real.pi ^ 2) * (deriv symmStep x₂ * ((a₂ ^ 2)⁻¹ + 16 / 9)) :=
                    mul_le_mul_of_nonneg_left h_d2 (by positivity)
                _ = ((6 / Real.pi) * deriv symmStep x₂) * (4 / Real.pi) * ((a₂ ^ 2)⁻¹ + 16 / 9) := by ring
                _ = deriv v_fn θ * (4 / Real.pi) * ((a₂ ^ 2)⁻¹ + 16 / 9) := by rw [← hv1_eq]
                _ ≤ yp_ub * (400 / 314) * ((a₂ ^ 2)⁻¹ + 16 / 9) := by
                    have hm := mul_le_mul hv1_le_ub h_pi (by positivity) (by linarith [hv1_pos])
                    exact mul_le_mul_of_nonneg_right hm (by positivity)
            let num_ub := gp_ub * ypp_ub + yp_ub * gpp_ub
            have h_num_le : gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp ≤ num_ub := by
              have hm1 := mul_le_mul hgp_le hv2_le_ub (le_of_lt hv2_pos) hgp_ub0
              have hm2 := mul_le_mul hv1_le_ub hgpp_le hneg_gpp_nonneg (by linarith [hv1_pos])
              dsimp only [num_ub]; linarith
            let spd_sq_lb := utp_lb ^ 2 + yp_lb ^ 2
            have h_spd_ge : spd_sq_lb ≤ S ^ 2 := by
              rw [hS_sq]
              have h1 : utp_lb ^ 2 ≤ (deriv u_fn θ) ^ 2 :=
                pow_le_pow_left₀ (le_of_lt hutp_lb_pos) hu1_ge_lb 2
              have h2 : yp_lb ^ 2 ≤ (deriv v_fn θ) ^ 2 :=
                pow_le_pow_left₀ (le_of_lt hyp_lb_pos) hv1_ge_lb 2
              dsimp only [spd_sq_lb]; linarith
            have h_sq_final : (2 * (gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp)) ^ 2 ≤
                (13 * S ^ 3) ^ 2 := by
              have hnn_lhs : 0 ≤ gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp := by positivity
              calc (2 * (gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp)) ^ 2
                  = 4 * (gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp) ^ 2 := by ring
                _ ≤ 4 * num_ub ^ 2 := by gcongr
                _ ≤ 169 * spd_sq_lb ^ 3 := hnum
                _ ≤ 169 * (S ^ 2) ^ 3 :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by dsimp only [spd_sq_lb]; positivity) h_spd_ge 3) (by norm_num)
                _ = (13 * S ^ 3) ^ 2 := by ring
            have h_lin := hle_of_sq (by positivity) h_sq_final
            linarith
          
          rcases le_or_gt x₂ (1 / 20) with hp1 | hp1
          · 
            have hx1_le : x₁ ≤ 3 / 5 := by linarith [hx₁_eq]
            have hs35 : symmStep (3 / 5) ≤ (1 + (23 / 64 : ℝ))⁻¹ :=
              (hNegExp (3 / 5) (23 / 64) (39 / 64) 1 2 (by norm_num) (by norm_num) (by norm_num)
                (by dsimp only [h_st]; norm_num) (by dsimp only [h_st]; norm_num)
                (by norm_num) (by norm_num)).2
            have hgp_lo1 : 23 / 174 ≤ gp := by
              have hsx1 : symmStep x₁ ≤ (1 + (23 / 64 : ℝ))⁻¹ :=
                le_trans (hSymm_mono hx1_le) hs35
              dsimp only [gp]; linarith
            have hS_ge1 : 23 / 174 ≤ S := by
              have hu1_ge : 23 / 174 ≤ deriv u_fn θ := by
                rw [hu1_eq]; linarith [mul_nonneg hphi_p_nonneg (le_of_lt hv1_pos)]
              have hsq : (23 / 174 : ℝ) ^ 2 ≤ S ^ 2 := by
                rw [hS_sq]
                have : (23 / 174 : ℝ) ^ 2 ≤ (deriv u_fn θ) ^ 2 :=
                  pow_le_pow_left₀ (by norm_num) hu1_ge 2
                linarith [sq_nonneg (deriv v_fn θ)]
              exact hle_of_sq (le_of_lt hS_pos) hsq
            let t := x₂⁻¹
            have ht_ge20 : 20 ≤ t := (le_inv_comm₀ (by norm_num) hx₂_pos).mpr (by linarith [hp1])
            have h1x_le : (1 - x₂)⁻¹ ≤ 3 / 2 := by
              rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
            have h_exp32 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
              have hsq : Real.exp (3 / 2 : ℝ) ^ 2 ≤ 5 ^ 2 := by
                calc Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp (2 * (3 / 2 : ℝ)) := by
                      symm; simpa using Real.exp_nat_mul (3 / 2 : ℝ) 2
                  _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := by congr 1; norm_num
                  _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
                  _ ≤ (272 / 100 : ℝ) ^ 3 := by gcongr; linarith [Real.exp_one_lt_d9]
                  _ ≤ 5 ^ 2 := by norm_num
              exact hle_of_sq (by norm_num) hsq
            have hs2_exp : symmStep x₂ ≤ 5 * Real.exp (-t) := by
              rw [hSymm_open_eq x₂ hx₂_open]
              have hh_ge : t - 3 / 2 ≤ h_st x₂ := by dsimp only [h_st, t]; linarith
              have he_ge : Real.exp (t - 3 / 2) ≤ Real.exp (h_st x₂) := Real.exp_le_exp.mpr hh_ge
              have he_prod : Real.exp (t - 3 / 2) * Real.exp (3 / 2) = Real.exp t := by
                rw [← Real.exp_add]; congr 1; ring
              have he_neg : Real.exp t * Real.exp (-t) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              have hpos_den : 0 < 1 + Real.exp (h_st x₂) := by positivity
              rw [inv_le_iff_one_le_mul₀ hpos_den]
              have hstep : 1 ≤ Real.exp (h_st x₂) * 5 * Real.exp (-t) := by
                calc (1 : ℝ) = Real.exp t * Real.exp (-t) := he_neg.symm
                  _ = Real.exp (t - 3 / 2) * Real.exp (3 / 2) * Real.exp (-t) := by rw [← he_prod]
                  _ ≤ Real.exp (h_st x₂) * 5 * Real.exp (-t) := by
                      have hm := mul_le_mul he_ge h_exp32 (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
                      exact mul_le_mul_of_nonneg_right hm (le_of_lt (Real.exp_pos _))
              have hid_e : 5 * Real.exp (-t) * (1 + Real.exp (h_st x₂)) =
                  5 * Real.exp (-t) + Real.exp (h_st x₂) * 5 * Real.exp (-t) := by ring
              rw [hid_e]; linarith [Real.exp_pos (-t)]
            have ht2_ge400 : (400 : ℝ) ≤ t ^ 2 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht_ge20 2
              norm_num at h; exact h
            have hp_t2 : p_st x₂ ≤ (5 / 4) * t ^ 2 := by
              dsimp only [p_st]
              have hinv_t2 : (x₂ ^ 2)⁻¹ = t ^ 2 := by dsimp only [t]; rw [inv_pow]
              have h19 : ((1 - x₂) ^ 2)⁻¹ ≤ 2 := by
                rw [inv_le_comm₀ (pow_pos (by linarith) 2) (by norm_num)]
                have hsub : (19 / 20 : ℝ) ≤ 1 - x₂ := by linarith
                have hsq19 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 20) hsub 2
                linarith
              rw [hinv_t2]; linarith
            have hd1_exp : deriv symmStep x₂ ≤ (25 / 4) * t ^ 2 * Real.exp (-t) := by
              rw [(hSymm_hd1 x₂ hx₂_open).deriv]
              have hm1 : symmStep x₂ * (1 - symmStep x₂) ≤ 5 * Real.exp (-t) := by
                have hle_s : symmStep x₂ * (1 - symmStep x₂) ≤ symmStep x₂ := by
                  have hid : symmStep x₂ - symmStep x₂ * (1 - symmStep x₂) = (symmStep x₂) ^ 2 := by ring
                  linarith [sq_nonneg (symmStep x₂)]
                exact le_trans hle_s hs2_exp
              calc symmStep x₂ * (1 - symmStep x₂) * p_st x₂
                  ≤ (5 * Real.exp (-t)) * ((5 / 4) * t ^ 2) :=
                    mul_le_mul hm1 hp_t2 (by dsimp only [p_st]; positivity) (by positivity)
                _ = (25 / 4) * t ^ 2 * Real.exp (-t) := by ring
            have hd2_exp : deriv (deriv symmStep) x₂ ≤ 9 * t ^ 4 * Real.exp (-t) := by
              have ht2_16 : (x₂ ^ 2)⁻¹ + 16 / 9 ≤ (5 / 4) * t ^ 2 := by
                have hinv_eq : (x₂ ^ 2)⁻¹ = t ^ 2 := by dsimp only [t]; rw [inv_pow]
                rw [hinv_eq]; linarith [ht2_ge400]
              calc deriv (deriv symmStep) x₂
                  ≤ deriv symmStep x₂ * ((x₂ ^ 2)⁻¹ + 16 / 9) := hd2_ub
                _ ≤ ((25 / 4) * t ^ 2 * Real.exp (-t)) * ((5 / 4) * t ^ 2) :=
                    mul_le_mul hd1_exp ht2_16 (by positivity) (by positivity)
                _ = (125 / 16) * (t ^ 4 * Real.exp (-t)) := by ring
                _ ≤ 9 * t ^ 4 * Real.exp (-t) := by
                    have ht4_nn : 0 ≤ t ^ 4 * Real.exp (-t) :=
                      mul_nonneg (pow_nonneg (by linarith) 4) (le_of_lt (Real.exp_pos _))
                    linarith
            let t4_20 : ℝ := 1 / 2500
            have ht4_le : t ^ 4 * Real.exp (-t) ≤ t4_20 := by
              let qf : ℝ → ℝ := fun r => r ^ 4 * Real.exp (-r)
              have hqf_hd : ∀ r : ℝ, HasDerivAt qf ((4 * r ^ 3 - r ^ 4) * Real.exp (-r)) r := by
                intro r
                have h1 : HasDerivAt (fun z : ℝ => z ^ 4) (4 * r ^ 3) r := by
                  refine ((hasDerivAt_id r).pow 4).congr_deriv ?_
                  dsimp only [id]; ring
                have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-r)) r := by
                  refine ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).congr_deriv ?_
                  ring
                refine (h1.mul h2).congr_deriv ?_
                ring
              have hqf_diff : Differentiable ℝ qf := fun r => (hqf_hd r).differentiableAt
              have hanti : AntitoneOn qf (Set.Ici 20) := by
                apply antitoneOn_of_deriv_nonpos (convex_Ici 20) hqf_diff.continuous.continuousOn hqf_diff.differentiableOn
                intro r hr
                rw [(hqf_hd r).deriv]
                have hr20 : 20 ≤ r := interior_subset hr
                have hr3 : 0 ≤ r ^ 3 := pow_nonneg (by linarith) 3
                have hfac : 4 * r ^ 3 - r ^ 4 = -(r ^ 3 * (r - 4)) := by ring
                rw [hfac]
                exact mul_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (mul_nonneg hr3 (by linarith)))
                  (le_of_lt (Real.exp_pos _))
              have hle20 : qf t ≤ qf 20 := hanti (Set.mem_Ici.mpr le_rfl) ht_ge20 ht_ge20
              dsimp only [qf] at hle20
              have hexp20 : Real.exp (-20 : ℝ) ≤ (400000000 : ℝ)⁻¹ := by
                rw [Real.exp_neg]
                apply inv_anti₀ (by positivity)
                have h4 : (53 : ℝ) ≤ (Real.exp 1) ^ 4 :=
                  le_trans hpow271_4 (by gcongr; linarith [Real.exp_one_gt_d9])
                calc (400000000 : ℝ) ≤ (53 : ℝ) ^ 5 := by norm_num
                  _ ≤ ((Real.exp 1) ^ 4) ^ 5 := pow_le_pow_left₀ (by norm_num) h4 5
                  _ = (Real.exp 1) ^ 20 := by ring
                  _ = Real.exp 20 := by symm; simpa using Real.exp_nat_mul 1 20
              calc t ^ 4 * Real.exp (-t) ≤ (20 : ℝ) ^ 4 * Real.exp (-20 : ℝ) := hle20
                _ ≤ (20 : ℝ) ^ 4 * (400000000 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hexp20 (by norm_num)
                _ = t4_20 := by dsimp only [t4_20]; norm_num
            have ht2_le : t ^ 2 * Real.exp (-t) ≤ t4_20 / 400 := by
              have h400 : 400 * (t ^ 2 * Real.exp (-t)) ≤ t ^ 4 * Real.exp (-t) := by
                have hnn : 0 ≤ t ^ 2 * Real.exp (-t) :=
                  mul_nonneg (sq_nonneg t) (le_of_lt (Real.exp_pos _))
                calc 400 * (t ^ 2 * Real.exp (-t)) ≤ t ^ 2 * (t ^ 2 * Real.exp (-t)) :=
                      mul_le_mul_of_nonneg_right ht2_ge400 hnn
                  _ = t ^ 4 * Real.exp (-t) := by ring
              rw [le_div_iff₀ (by norm_num)]
              linarith
            have hgp_ub1 : gp ≤ 1 / 2 := by dsimp only [gp]; linarith [hSymm_nonneg x₁]
            have hv1_ub1 : deriv v_fn θ ≤ (600 / 314) * 7 * (t4_20 / 400) := by
              rw [hv1_eq, mul_assoc]
              have h1 : 6 / Real.pi ≤ 600 / 314 := by
                calc 6 / Real.pi ≤ 6 / (314 / 100) :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi_lo)
                  _ = 600 / 314 := by norm_num
              have h2 : deriv symmStep x₂ ≤ 7 * (t4_20 / 400) := by
                have ht2_nn : 0 ≤ t ^ 2 * Real.exp (-t) :=
                  mul_nonneg (sq_nonneg t) (le_of_lt (Real.exp_pos _))
                calc deriv symmStep x₂ ≤ (25 / 4) * (t ^ 2 * Real.exp (-t)) := by linarith [hd1_exp]
                  _ ≤ 7 * (t ^ 2 * Real.exp (-t)) := by linarith
                  _ ≤ 7 * (t4_20 / 400) := by linarith [ht2_le]
              exact mul_le_mul h1 h2 (hSymm_deriv_bounds x₂).1 (by norm_num)
            have hv2_ub1 : deriv (deriv v_fn) θ ≤ (240000 / 314 ^ 2) * 9 * t4_20 := by
              rw [hv2_eq, mul_assoc]
              have h1 : 24 / Real.pi ^ 2 ≤ 240000 / 314 ^ 2 := by
                calc 24 / Real.pi ^ 2 ≤ 24 / (314 / 100) ^ 2 :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                        (pow_le_pow_left₀ (by norm_num) (le_of_lt hpi_lo) 2)
                  _ = 240000 / 314 ^ 2 := by norm_num
              have h2 : deriv (deriv symmStep) x₂ ≤ 9 * t4_20 := by linarith [hd2_exp, ht4_le]
              exact mul_le_mul h1 h2 (le_of_lt hd2_pos) (by norm_num)
            have hS3_ge1 : (23 / 174 : ℝ) ^ 3 ≤ S ^ 3 :=
              pow_le_pow_left₀ (by norm_num) hS_ge1 3
            have hnum1 : (1 / 2 : ℝ) * ((240000 / 314 ^ 2) * 9 * t4_20) +
                ((600 / 314) * 7 * (t4_20 / 400)) * (800 / 314) ≤ (13 / 2) * (23 / 174) ^ 3 := by
              dsimp only [t4_20]; norm_num
            calc gp * deriv (deriv v_fn) θ + deriv v_fn θ * neg_gpp
                ≤ (1 / 2) * ((240000 / 314 ^ 2) * 9 * t4_20) +
                  ((600 / 314) * 7 * (t4_20 / 400)) * (800 / 314) := by
                  have hm1 := mul_le_mul hgp_ub1 hv2_ub1 (le_of_lt hv2_pos) (by norm_num)
                  have hm2 := mul_le_mul hv1_ub1 hneg_gpp_glob hneg_gpp_nonneg (by dsimp only [t4_20]; positivity)
                  linarith
              _ ≤ (13 / 2) * (23 / 174) ^ 3 := hnum1
              _ ≤ (13 / 2) * S ^ 3 := mul_le_mul_of_nonneg_left hS3_ge1 (by norm_num)
          · 
            rcases le_or_gt x₂ (1 / 16) with hp2 | hp2
            · exact hYoungSub (1 / 20) (1 / 16) 1000000 (7 / 32) 28 3
                ⟨le_of_lt hp1, hp2⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by dsimp only [h_st]; norm_num)
                (calc (1000000 : ℝ) ^ 2 ≤ (53 : ℝ) ^ 7 := by norm_num
                  _ ≤ ((271 / 100 : ℝ) ^ 4) ^ 7 := pow_le_pow_left₀ (by norm_num) hpow271_4 7
                  _ = (271 / 100 : ℝ) ^ 28 := by ring)
                (by dsimp only [h_st]; norm_num) (by norm_num) (by norm_num)
            · 
              rcases le_or_gt x₂ (5 / 64) with hp3 | hp3
              · exact hYoungSub (1 / 16) (5 / 64) 20000 (7 / 32) 20 3
                  ⟨le_of_lt hp2, hp3⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by dsimp only [h_st]; norm_num)
                  (calc (20000 : ℝ) ^ 2 ≤ (53 : ℝ) ^ 5 := by norm_num
                    _ ≤ ((271 / 100 : ℝ) ^ 4) ^ 5 := pow_le_pow_left₀ (by norm_num) hpow271_4 5
                    _ = (271 / 100 : ℝ) ^ 20 := by ring)
                  (by dsimp only [h_st]; norm_num) (by norm_num) (by norm_num)
              · 
                rcases le_or_gt x₂ (3 / 32) with hp4 | hp4
                · exact hYoungSub (5 / 64) (3 / 32) 12978 (1 / 8) 19 4
                    ⟨le_of_lt hp3, hp4⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                    (by dsimp only [h_st]; norm_num) (by norm_num)
                    (by dsimp only [h_st]; norm_num) (by norm_num) (by norm_num)
                · have hgp_from_a : ∀ (a₂ eh1_hi : ℝ) (m1 : ℕ),
                      a₂ ≤ x₂ → (1 / 2 + 2 * a₂) ∈ Set.Ioo (0 : ℝ) 1 → 0 < eh1_hi →
                      h_st (1 / 2 + 2 * a₂) ≤ -((m1 : ℝ) / 2) →
                      1 ≤ eh1_hi ^ 2 * (271 / 100 : ℝ) ^ m1 →
                      gp ≤ (1 / 2) * (1 - (1 + eh1_hi)⁻¹) := by
                    intro a₂ eh1_hi m1 ha_le ha1_open heh1 hm1 hpow1
                    have hs1_ge : (1 + eh1_hi)⁻¹ ≤ symmStep x₁ := by
                      calc (1 + eh1_hi)⁻¹ ≤ symmStep (1 / 2 + 2 * a₂) := by
                            rw [hSymm_open_eq _ ha1_open]
                            set E1 := Real.exp (h_st (1 / 2 + 2 * a₂))
                            set En1 := Real.exp (-h_st (1 / 2 + 2 * a₂))
                            have hE1_pos : 0 < E1 := Real.exp_pos _
                            have hEn1_pos : 0 < En1 := Real.exp_pos _
                            have hprod1 : E1 * En1 = 1 := by
                              dsimp only [E1, En1]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                            have hEn1_lo : (271 / 100 : ℝ) ^ m1 ≤ En1 ^ 2 := by
                              calc (271 / 100 : ℝ) ^ m1 ≤ (Real.exp 1) ^ m1 := by gcongr; linarith [Real.exp_one_gt_d9]
                                _ = Real.exp (m1 : ℝ) := by symm; simpa using Real.exp_nat_mul 1 m1
                                _ ≤ Real.exp (2 * (-h_st (1 / 2 + 2 * a₂))) := Real.exp_le_exp.mpr (by linarith)
                                _ = En1 ^ 2 := by dsimp only [En1]; symm; simpa using (Real.exp_nat_mul (-h_st (1 / 2 + 2 * a₂)) 2).symm
                            have h1 : E1 ^ 2 * En1 ^ 2 ≤ eh1_hi ^ 2 * En1 ^ 2 := by
                              calc E1 ^ 2 * En1 ^ 2 = (E1 * En1) ^ 2 := by ring
                                _ = 1 := by rw [hprod1]; norm_num
                                _ ≤ eh1_hi ^ 2 * (271 / 100 : ℝ) ^ m1 := hpow1
                                _ ≤ eh1_hi ^ 2 * En1 ^ 2 := mul_le_mul_of_nonneg_left hEn1_lo (sq_nonneg _)
                            have h2 : E1 ^ 2 ≤ eh1_hi ^ 2 :=
                              le_of_mul_le_mul_right h1 (pow_pos hEn1_pos 2)
                            have h3 : E1 ≤ eh1_hi := hle_of_sq (le_of_lt heh1) h2
                            exact inv_anti₀ (by positivity) (by linarith)
                        _ ≤ symmStep x₁ := hSymm_mono (by linarith [hx₁_eq, ha_le])
                    dsimp only [gp]; linarith
                  
                  rcases le_or_gt x₂ (7 / 64) with hp5 | hp5
                  · exact hWMonoSub (3 / 32) (7 / 64) (709315 / 32) (46545 / 16)
                      ((1 / 2) * (1 - (1 + (15 / 64 : ℝ))⁻¹)) (800 / 314) 20 16
                      ⟨le_of_lt hp4, hp5⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by norm_num) (by norm_num)
                      (by dsimp only [h_st]; norm_num) (by norm_num)
                      (by dsimp only [h_st]; norm_num) (by norm_num)
                      (hgp_from_a (3 / 32) (15 / 64) 3 (le_of_lt hp4) (by norm_num) (by norm_num)
                        (by dsimp only [h_st]; norm_num) (by norm_num))
                      hneg_gpp_glob (by norm_num)
                  · 
                    rcases le_or_gt x₂ (1 / 8) with hp6 | hp6
                    · exact hWMonoSub (7 / 64) (1 / 8) (19765 / 4) (41733 / 64)
                        ((1 / 2) * (1 - (1 + (9 / 64 : ℝ))⁻¹)) (800 / 314) 17 13
                        ⟨le_of_lt hp5, hp6⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num)
                        (by dsimp only [h_st]; norm_num) (by norm_num)
                        (by dsimp only [h_st]; norm_num) (by norm_num)
                        (hgp_from_a (7 / 64) (9 / 64) 4 (le_of_lt hp5) (by norm_num) (by norm_num)
                          (by dsimp only [h_st]; norm_num) (by norm_num))
                        hneg_gpp_glob (by norm_num)
                    · 
                      rcases le_or_gt x₂ (5 / 32) with hp7 | hp7
                      · exact hWMonoSub (1 / 8) (5 / 32) (2203 / 2) (4677 / 32)
                          ((1 / 2) * (1 - (1 + (3 / 32 : ℝ))⁻¹)) (800 / 314) 14 10
                          ⟨le_of_lt hp6, hp7⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                          (by norm_num) (by norm_num)
                          (by dsimp only [h_st]; norm_num) (by norm_num)
                          (by dsimp only [h_st]; norm_num) (by norm_num)
                          (hgp_from_a (1 / 8) (3 / 32) 5 (le_of_lt hp6) (by norm_num) (by norm_num)
                            (by dsimp only [h_st]; norm_num) (by norm_num))
                          hneg_gpp_glob (by norm_num)
                      · 
                        rcases le_or_gt x₂ (3 / 16) with hp8 | hp8
                        · exact hWMonoSub (5 / 32) (3 / 16) (15715 / 64) (3451 / 64)
                            ((1 / 2) * (1 - (1 + (1 / 32 : ℝ))⁻¹)) (800 / 314) 11 8
                            ⟨le_of_lt hp7, hp8⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                            (by norm_num) (by norm_num)
                            (by dsimp only [h_st]; norm_num) (by norm_num)
                            (by dsimp only [h_st]; norm_num) (by norm_num)
                            (hgp_from_a (5 / 32) (1 / 32) 8 (le_of_lt hp7) (by norm_num) (by norm_num)
                              (by dsimp only [h_st]; norm_num) (by norm_num))
                            hneg_gpp_glob (by norm_num)
                        · 
                          have hs18_hi : symmStep (1 / 8) ≤ (1 + (41733 / 64 : ℝ))⁻¹ :=
                            (hPosExp (1 / 8) (41733 / 64) (2203 / 2) 13 14
                              (by norm_num) (by norm_num) (by norm_num)
                              (by dsimp only [h_st]; norm_num) (by dsimp only [h_st]; norm_num)
                              (by norm_num) (by norm_num)).2
                          have hgpp_9 : neg_gpp ≤ (400 / 314) * (1 + (41733 / 64 : ℝ))⁻¹ * (64 + 64 / 49) := by
                            dsimp only [neg_gpp]
                            have hz1_mem : 1 - x₁ ∈ Set.Icc (0 : ℝ) (1 / 8) :=
                              ⟨by linarith [hx₁_eq, hx₂_le4], by linarith [hx₁_eq, hp8]⟩
                            have hd1_le : deriv symmStep x₁ ≤ deriv symmStep (1 / 8) := by
                              rw [← hSymm_deriv_symm x₁]
                              exact hSymm_deriv_mono_eighth hz1_mem ⟨by norm_num, le_rfl⟩ hz1_mem.2
                            have hd18_le : deriv symmStep (1 / 8) ≤ (1 + (41733 / 64 : ℝ))⁻¹ * (64 + 64 / 49) := by
                              rw [(hSymm_hd1 (1 / 8) (by norm_num)).deriv]
                              have hp18 : p_st (1 / 8) = 64 + 64 / 49 := by dsimp only [p_st]; norm_num
                              rw [hp18]
                              have h1 : symmStep (1 / 8) * (1 - symmStep (1 / 8)) ≤ (1 + (41733 / 64 : ℝ))⁻¹ := by
                                have hle_s : symmStep (1 / 8) * (1 - symmStep (1 / 8)) ≤ symmStep (1 / 8) := by
                                  have hid : symmStep (1 / 8) - symmStep (1 / 8) * (1 - symmStep (1 / 8)) =
                                      (symmStep (1 / 8)) ^ 2 := by ring
                                  linarith [sq_nonneg (symmStep (1 / 8))]
                                exact le_trans hle_s hs18_hi
                              exact mul_le_mul_of_nonneg_right h1 (by norm_num)
                            have h4pi : 4 / Real.pi ≤ 400 / 314 := by
                              calc 4 / Real.pi ≤ 4 / (314 / 100) :=
                                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hpi_lo)
                                _ = 400 / 314 := by norm_num
                            calc (4 / Real.pi) * deriv symmStep x₁
                                ≤ (400 / 314) * ((1 + (41733 / 64 : ℝ))⁻¹ * (64 + 64 / 49)) :=
                                  mul_le_mul h4pi (le_trans hd1_le hd18_le) (hSymm_deriv_bounds x₁).1 (by norm_num)
                              _ = (400 / 314) * (1 + (41733 / 64 : ℝ))⁻¹ * (64 + 64 / 49) := by ring
                          exact hWMonoSub (3 / 16) (1 / 4) (2889 / 32) (773 / 64)
                            ((1 / 2) * (1 - (1 + (1 / 64 : ℝ))⁻¹))
                            ((400 / 314) * (1 + (41733 / 64 : ℝ))⁻¹ * (64 + 64 / 49)) 9 5
                            ⟨le_of_lt hp8, hx₂_le4⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                            (by norm_num) (by norm_num)
                            (by dsimp only [h_st]; norm_num) (by norm_num)
                            (by dsimp only [h_st]; norm_num) (by norm_num)
                            (hgp_from_a (3 / 16) (1 / 64) 13 (le_of_lt hp8) (by norm_num) (by norm_num)
                              (by dsimp only [h_st]; norm_num) (by norm_num))
                            hgpp_9 (by norm_num)
    intro θ hθ
    rcases le_or_gt θ (3 * Real.pi / 4) with hle | hgt
    · have h := hHalf (θ - Real.pi / 2) ⟨by linarith [hθ.1], by linarith [hle]⟩
      dsimp only at h
      rw [show Real.pi / 2 + (θ - Real.pi / 2) = θ by ring] at h
      exact h
    · let s := Real.pi - θ
      have hs : s ∈ Set.Icc 0 (Real.pi / 4) :=
        ⟨by dsimp only [s]; linarith [hθ.2], by dsimp only [s]; linarith [hgt]⟩
      have h := hHalf s hs
      dsimp only at h
      have h_refl_pt : Real.pi / 2 + s = 3 * Real.pi / 2 - θ := by dsimp only [s]; ring
      rw [h_refl_pt, hu1_refl θ, hu2_refl θ, hv1_refl θ, hv2_refl θ] at h
      dsimp only [u_fn, v_fn] at h ⊢
      have hsq_eq : (-deriv (fun t => (frame6Gamma1Sheared t).1) θ) ^ 2 +
          (deriv (fun t => (frame6Gamma1Sheared t).2) θ) ^ 2 =
          (deriv (fun t => (frame6Gamma1Sheared t).1) θ) ^ 2 +
          (deriv (fun t => (frame6Gamma1Sheared t).2) θ) ^ 2 := by ring
      have hw_eq : (-deriv (fun t => (frame6Gamma1Sheared t).1) θ) *
          (-deriv (deriv (fun t => (frame6Gamma1Sheared t).2)) θ) -
          (deriv (fun t => (frame6Gamma1Sheared t).2) θ) *
          (deriv (deriv (fun t => (frame6Gamma1Sheared t).1)) θ) =
          deriv (fun t => (frame6Gamma1Sheared t).1) θ *
          deriv (deriv (fun t => (frame6Gamma1Sheared t).2)) θ -
          deriv (fun t => (frame6Gamma1Sheared t).2) θ *
          deriv (deriv (fun t => (frame6Gamma1Sheared t).1)) θ := by ring
      rw [hsq_eq, hw_eq] at h
      exact h
  
  have hPillar4 :
      ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ →
      (∀ θ ∈ Set.Icc a b,
        let u₁ := deriv (fun t => (γ t).1) θ
        let v₁ := deriv (fun t => (γ t).2) θ
        let u₂ := deriv (deriv (fun t => (γ t).1)) θ
        let v₂ := deriv (deriv (fun t => (γ t).2)) θ
        0 ≤ v₁ ∧ 0 < u₁ ^ 2 + v₁ ^ 2 ∧ 0 ≤ u₁ * v₂ - v₁ * u₂ ∧
          u₁ * v₂ - v₁ * u₂ ≤ (31 / 2 : ℝ) * (Real.sqrt (u₁ ^ 2 + v₁ ^ 2)) ^ 3) →
      Set.InjOn (frame6StripMap γ) (Set.prod (Set.Icc a b) (Set.Ioo (-1 : ℝ) 1)) ∧
      (∀ θ ∈ Set.Icc a b, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        DifferentiableAt ℝ (frame6StripMap γ) (θ, w₁) ∧
        0 < det2Linear (fderiv ℝ (frame6StripMap γ) (θ, w₁))) := by
    clear hPillar1 hPillar2 hPillar3
    intro a b γ hγ hCurv
    let u : ℝ → ℝ := fun t => (γ t).1
    let v : ℝ → ℝ := fun t => (γ t).2
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_fst.comp hγ
    have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_snd.comp hγ
    have hu₁_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv u) := hContDiff_deriv u hu_sm
    have hv₁_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := hContDiff_deriv v hv_sm
    have hγ_deriv : ∀ t : ℝ, deriv γ t = (deriv u t, deriv v t) := by
      intro t
      exact (((hu_sm.differentiable (by simp) t).hasDerivAt).prodMk
        ((hv_sm.differentiable (by simp) t).hasDerivAt)).deriv
    let S : ℝ → ℝ := fun t => Real.sqrt ((deriv u t) ^ 2 + (deriv v t) ^ 2)
    have hStrip_eq : frame6StripMap γ = fun q : ℝ × ℝ =>
        (u q.1 - (1 / 16) * q.2 * (deriv v q.1 / S q.1),
         v q.1 + (1 / 16) * q.2 * (deriv u q.1 / S q.1)) := by
      funext q
      unfold frame6StripMap
      rw [hγ_deriv q.1]
    have hS_jet : ∀ θ ∈ Set.Icc a b,
        0 < S θ ∧
        S θ ^ 2 = (deriv u θ) ^ 2 + (deriv v θ) ^ 2 ∧
        HasDerivAt S ((deriv u θ * deriv (deriv u) θ + deriv v θ * deriv (deriv v) θ) / S θ) θ ∧
        HasDerivAt (fun t => deriv v t / S t)
          (deriv u θ * (deriv u θ * deriv (deriv v) θ - deriv v θ * deriv (deriv u) θ) / S θ ^ 3) θ ∧
        HasDerivAt (fun t => deriv u t / S t)
          (-deriv v θ * (deriv u θ * deriv (deriv v) θ - deriv v θ * deriv (deriv u) θ) / S θ ^ 3) θ := by
      intro θ hθ
      obtain ⟨_, hsq_pos, _, _⟩ := hCurv θ hθ
      have hS_pos : 0 < S θ := Real.sqrt_pos.mpr hsq_pos
      have hS_sq : S θ ^ 2 = (deriv u θ) ^ 2 + (deriv v θ) ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
      have hS_ne : S θ ≠ 0 := ne_of_gt hS_pos
      have hu₁_hd : HasDerivAt (deriv u) (deriv (deriv u) θ) θ :=
        (hu₁_sm.differentiable (by simp) θ).hasDerivAt
      have hv₁_hd : HasDerivAt (deriv v) (deriv (deriv v) θ) θ :=
        (hv₁_sm.differentiable (by simp) θ).hasDerivAt
      have hsum_hd : HasDerivAt (fun t => (deriv u t) ^ 2 + (deriv v t) ^ 2)
          (2 * deriv u θ * deriv (deriv u) θ + 2 * deriv v θ * deriv (deriv v) θ) θ := by
        have h1 := hu₁_hd.pow 2
        have h2 := hv₁_hd.pow 2
        convert h1.add h2 using 1
        ring
      have hS_hd : HasDerivAt S
          ((deriv u θ * deriv (deriv u) θ + deriv v θ * deriv (deriv v) θ) / S θ) θ := by
        have hcomp : HasDerivAt S
            (1 / (2 * S θ) * (2 * deriv u θ * deriv (deriv u) θ + 2 * deriv v θ * deriv (deriv v) θ)) θ :=
          (Real.hasDerivAt_sqrt (ne_of_gt hsq_pos)).comp θ hsum_hd
        refine hcomp.congr_deriv ?_
        field_simp [hS_ne]
      have hvS_hd : HasDerivAt (fun t => deriv v t / S t)
          (deriv u θ * (deriv u θ * deriv (deriv v) θ - deriv v θ * deriv (deriv u) θ) / S θ ^ 3) θ := by
        refine (hv₁_hd.div hS_hd hS_ne).congr_deriv ?_
        field_simp [hS_ne]
        rw [hS_sq]; ring
      have huS_hd : HasDerivAt (fun t => deriv u t / S t)
          (-deriv v θ * (deriv u θ * deriv (deriv v) θ - deriv v θ * deriv (deriv u) θ) / S θ ^ 3) θ := by
        refine (hu₁_hd.div hS_hd hS_ne).congr_deriv ?_
        field_simp [hS_ne]
        rw [hS_sq]; ring
      exact ⟨hS_pos, hS_sq, hS_hd, hvS_hd, huS_hd⟩
    have hDet_part : ∀ θ ∈ Set.Icc a b, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        DifferentiableAt ℝ (frame6StripMap γ) (θ, w₁) ∧
        0 < det2Linear (fderiv ℝ (frame6StripMap γ) (θ, w₁)) := by
      intro θ hθ w₁ hw₁
      obtain ⟨_, _, hW_nonneg, hW_ub⟩ := hCurv θ hθ
      obtain ⟨hS_pos, hS_sq, _, hvS_hd, huS_hd⟩ := hS_jet θ hθ
      let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      have hu_fd := ((hu_sm.differentiable (by simp) θ).hasDerivAt).comp_hasFDerivAt (θ, w₁) π₁.hasFDerivAt
      have hv_fd := ((hv_sm.differentiable (by simp) θ).hasDerivAt).comp_hasFDerivAt (θ, w₁) π₁.hasFDerivAt
      have hvS_fd := hvS_hd.comp_hasFDerivAt (θ, w₁) π₁.hasFDerivAt
      have huS_fd := huS_hd.comp_hasFDerivAt (θ, w₁) π₁.hasFDerivAt
      have hw_fd := (π₂.hasFDerivAt (x := (θ, w₁))).const_mul (1 / 16 : ℝ)
      have hc1_fd := hu_fd.sub (hw_fd.mul hvS_fd)
      have hc2_fd := hv_fd.add (hw_fd.mul huS_fd)
      have hF_fd := hc1_fd.prodMk hc2_fd
      have hStrip_eq' : frame6StripMap γ = fun x =>
          ((u ∘ π₁ - (fun y => 1 / 16 * π₂ y) * ((fun t => deriv v t / S t) ∘ π₁)) x,
           (v ∘ π₁ + (fun y => 1 / 16 * π₂ y) * ((fun t => deriv u t / S t) ∘ π₁)) x) := by
        funext q
        rw [hStrip_eq]
        rfl
      rw [← hStrip_eq'] at hF_fd
      refine ⟨hF_fd.differentiableAt, ?_⟩
      rw [hF_fd.fderiv]
      set W := deriv u θ * deriv (deriv v) θ - deriv v θ * deriv (deriv u) θ
      have hS_ne : S θ ≠ 0 := ne_of_gt hS_pos
      unfold det2Linear
      simp only [π₁, π₂, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
      have hdet_eq :
          (deriv u θ * 1 - (1 / 16 * w₁ * (deriv u θ * W / S θ ^ 3 * 1) + deriv v θ / S θ * (1 / 16 * 0))) *
            (deriv v θ * 0 + (1 / 16 * w₁ * (-deriv v θ * W / S θ ^ 3 * 0) + deriv u θ / S θ * (1 / 16 * 1))) -
          (deriv v θ * 1 + (1 / 16 * w₁ * (-deriv v θ * W / S θ ^ 3 * 1) + deriv u θ / S θ * (1 / 16 * 0))) *
            (deriv u θ * 0 - (1 / 16 * w₁ * (deriv u θ * W / S θ ^ 3 * 0) + deriv v θ / S θ * (1 / 16 * 1))) =
          (S θ ^ 3 - (w₁ / 16) * W) / (16 * S θ ^ 2) := by
        field_simp [hS_ne]
        linear_combination -(S θ ^ 2 * (16 * S θ ^ 3 - w₁ * W)) * hS_sq
      rw [hdet_eq]
      apply div_pos
      · have hw_ub : (w₁ / 16) * W ≤ (1 / 16) * ((31 / 2 : ℝ) * S θ ^ 3) := by
          rcases le_or_gt w₁ 0 with hw0 | hw0
          · have h1 : (w₁ / 16) * W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hW_nonneg
            have h2 : (0 : ℝ) ≤ (1 / 16) * ((31 / 2 : ℝ) * S θ ^ 3) := by positivity
            linarith
          · have h1 : w₁ / 16 ≤ 1 / 16 := by linarith [hw₁.2]
            calc (w₁ / 16) * W ≤ (1 / 16) * W :=
                  mul_le_mul_of_nonneg_right h1 hW_nonneg
              _ ≤ (1 / 16) * ((31 / 2 : ℝ) * S θ ^ 3) :=
                  mul_le_mul_of_nonneg_left hW_ub (by positivity)
        have hS3_pos : 0 < S θ ^ 3 := pow_pos hS_pos 3
        linarith
      · positivity
    refine ⟨?_, hDet_part⟩
    let α : ℝ → ℝ := fun t => Real.pi / 2 - 2 * Real.arctan (deriv u t / (S t + deriv v t))
    have hArctan_mono : Monotone Real.arctan :=
      monotone_of_deriv_nonneg (fun x => (Real.hasDerivAt_arctan x).differentiableAt)
        (fun x => by rw [(Real.hasDerivAt_arctan x).deriv]; positivity)
    have hα_props : ∀ t ∈ Set.Icc a b,
        0 ≤ α t ∧ α t ≤ Real.pi ∧
        Real.cos (α t) = deriv u t / S t ∧
        Real.sin (α t) = deriv v t / S t ∧
        HasDerivAt α ((deriv u t * deriv (deriv v) t - deriv v t * deriv (deriv u) t) / S t ^ 2) t := by
      intro t ht
      obtain ⟨hv_nonneg, _, _, _⟩ := hCurv t ht
      obtain ⟨hS_pos, hS_sq, hS_hd, _, _⟩ := hS_jet t ht
      have hden_pos : 0 < S t + deriv v t := by linarith
      have hden_ne : S t + deriv v t ≠ 0 := ne_of_gt hden_pos
      have hS_ne : S t ≠ 0 := ne_of_gt hS_pos
      let τ := deriv u t / (S t + deriv v t)
      have hτ_le1 : τ ≤ 1 := by
        rw [div_le_one hden_pos]
        have hu_le : deriv u t ≤ S t :=
          hle_of_sq (le_of_lt hS_pos) (by rw [hS_sq]; linarith [sq_nonneg (deriv v t)])
        linarith
      have hτ_ge1 : -1 ≤ τ := by
        rw [le_div_iff₀ hden_pos]
        have hu_ge : -deriv u t ≤ S t :=
          hle_of_sq (le_of_lt hS_pos) (by rw [hS_sq]; linarith [sq_nonneg (deriv v t)])
        linarith
      have hat_le : Real.arctan τ ≤ Real.pi / 4 := by
        rw [← Real.arctan_one]; exact hArctan_mono hτ_le1
      have hat_ge : -(Real.pi / 4) ≤ Real.arctan τ := by
        have hneg1 : -(Real.pi / 4) = Real.arctan (-1) := by rw [Real.arctan_neg, Real.arctan_one]
        rw [hneg1]; exact hArctan_mono hτ_ge1
      have hα_lo : 0 ≤ α t := by dsimp only [α, τ]; linarith
      have hα_hi : α t ≤ Real.pi := by dsimp only [α, τ]; linarith
      have h1_plus_τ2 : 1 + τ ^ 2 = 2 * S t / (S t + deriv v t) := by
        dsimp only [τ]
        field_simp [hden_ne]
        nlinarith [hS_sq]
      have hcos : Real.cos (α t) = deriv u t / S t := by
        dsimp only [α]
        rw [Real.cos_pi_div_two_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
        change 2 * (τ / Real.sqrt (1 + τ ^ 2)) * (1 / Real.sqrt (1 + τ ^ 2)) = deriv u t / S t
        have hpos1 : 0 < 1 + τ ^ 2 := by positivity
        have hsq1 : Real.sqrt (1 + τ ^ 2) * Real.sqrt (1 + τ ^ 2) = 1 + τ ^ 2 :=
          Real.mul_self_sqrt (le_of_lt hpos1)
        calc 2 * (τ / Real.sqrt (1 + τ ^ 2)) * (1 / Real.sqrt (1 + τ ^ 2))
            = 2 * τ / (Real.sqrt (1 + τ ^ 2) * Real.sqrt (1 + τ ^ 2)) := by ring
          _ = 2 * τ / (1 + τ ^ 2) := by rw [hsq1]
          _ = deriv u t / S t := by
              rw [h1_plus_τ2]
              dsimp only [τ]
              field_simp [hden_ne, hS_ne]
      have hsin : Real.sin (α t) = deriv v t / S t := by
        dsimp only [α]
        rw [Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_arctan]
        change 2 * (1 / Real.sqrt (1 + τ ^ 2)) ^ 2 - 1 = deriv v t / S t
        have hpos1 : 0 < 1 + τ ^ 2 := by positivity
        have hsq1 : (Real.sqrt (1 + τ ^ 2)) ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (le_of_lt hpos1)
        calc 2 * (1 / Real.sqrt (1 + τ ^ 2)) ^ 2 - 1
            = 2 / (Real.sqrt (1 + τ ^ 2)) ^ 2 - 1 := by ring
          _ = 2 / (1 + τ ^ 2) - 1 := by rw [hsq1]
          _ = deriv v t / S t := by
              rw [h1_plus_τ2]
              field_simp [hden_ne, hS_ne]
              ring
      have hα_hd : HasDerivAt α
          ((deriv u t * deriv (deriv v) t - deriv v t * deriv (deriv u) t) / S t ^ 2) t := by
        have hu₁_hd := (hu₁_sm.differentiable (by simp) t).hasDerivAt
        have hv₁_hd := (hv₁_sm.differentiable (by simp) t).hasDerivAt
        have hτ_hd := hu₁_hd.div (hS_hd.add hv₁_hd) hden_ne
        have hat_hd := (Real.hasDerivAt_arctan τ).comp t hτ_hd
        have hfull := (hat_hd.const_mul (2 : ℝ)).const_sub (Real.pi / 2)
        refine hfull.congr_deriv ?_
        rw [h1_plus_τ2]
        dsimp only [Pi.add_apply]
        field_simp [hden_ne, hS_ne]
        linear_combination -deriv (deriv u) t * hS_sq
      exact ⟨hα_lo, hα_hi, hcos, hsin, hα_hd⟩
    have hα_contOn : ContinuousOn α (Set.Icc a b) :=
      fun t ht => (hα_props t ht).2.2.2.2.continuousAt.continuousWithinAt
    have hα_mono : MonotoneOn α (Set.Icc a b) := by
      intro t₁ ht₁ t₂ ht₂ hle
      have hderiv_cont : ContinuousOn (fun t =>
          (deriv u t * deriv (deriv v) t - deriv v t * deriv (deriv u) t) / S t ^ 2) (Set.Icc t₁ t₂) := by
        intro t ht
        have htab : t ∈ Set.Icc a b := ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩
        have hS_ne : S t ≠ 0 := ne_of_gt (hS_jet t htab).1
        have hnum_cont : ContinuousAt (fun x =>
            deriv u x * deriv (deriv v) x - deriv v x * deriv (deriv u) x) t :=
          ((hu₁_sm.continuous.mul (hContDiff_deriv _ hv₁_sm).continuous).sub
            (hv₁_sm.continuous.mul (hContDiff_deriv _ hu₁_sm).continuous)).continuousAt
        have hden_cont : ContinuousAt (fun x => S x ^ 2) t :=
          ((Real.continuous_sqrt.comp ((hu₁_sm.continuous.pow 2).add (hv₁_sm.continuous.pow 2))).pow 2).continuousAt
        exact (hnum_cont.div hden_cont (pow_ne_zero 2 hS_ne)).continuousWithinAt
      have hftc : intervalIntegral (fun t =>
          (deriv u t * deriv (deriv v) t - deriv v t * deriv (deriv u) t) / S t ^ 2)
          t₁ t₂ MeasureTheory.volume = α t₂ - α t₁ := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro t ht
          rw [Set.uIcc_of_le hle] at ht
          exact (hα_props t ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩).2.2.2.2
        · exact hderiv_cont.intervalIntegrable_of_Icc hle
      have hint_nonneg : 0 ≤ intervalIntegral (fun t =>
          (deriv u t * deriv (deriv v) t - deriv v t * deriv (deriv u) t) / S t ^ 2)
          t₁ t₂ MeasureTheory.volume := by
        apply intervalIntegral.integral_nonneg hle
        intro t ht
        have htab : t ∈ Set.Icc a b := ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩
        exact div_nonneg (hCurv t htab).2.2.1 (sq_nonneg _)
      linarith
    have hStrict_lt : ∀ θ₁ θ₂ w₁ w₂ : ℝ,
        θ₁ ∈ Set.Icc a b → θ₂ ∈ Set.Icc a b → θ₁ < θ₂ →
        w₁ ∈ Set.Ioo (-1 : ℝ) 1 → w₂ ∈ Set.Ioo (-1 : ℝ) 1 →
        frame6StripMap γ (θ₁, w₁) ≠ frame6StripMap γ (θ₂, w₂) := by
      intro θ₁ θ₂ w₁ w₂ hθ₁ hθ₂ hlt hw₁ hw₂ heq
      have hle : θ₁ ≤ θ₂ := le_of_lt hlt
      let Δα := α θ₂ - α θ₁
      let α_mid := (α θ₁ + α θ₂) / 2
      have hΔ_nonneg : 0 ≤ Δα := sub_nonneg.mpr (hα_mono hθ₁ hθ₂ hle)
      have hΔ_le_pi : Δα ≤ Real.pi := by
        have h1 := (hα_props θ₁ hθ₁).1
        have h2 := (hα_props θ₂ hθ₂).2.1
        dsimp only [Δα]; linarith
      let P : ℝ → ℝ := fun t => u t * Real.cos α_mid + v t * Real.sin α_mid
      have hP_hd : ∀ t ∈ Set.Icc θ₁ θ₂,
          HasDerivAt P (S t * Real.cos (α t - α_mid)) t := by
        intro t ht
        have htab : t ∈ Set.Icc a b := ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩
        obtain ⟨hS_pos, _, _, _, _⟩ := hS_jet t htab
        obtain ⟨_, _, hcos_t, hsin_t, _⟩ := hα_props t htab
        have hu_hd := ((hu_sm.differentiable (by simp) t).hasDerivAt).mul_const (Real.cos α_mid)
        have hv_hd := ((hv_sm.differentiable (by simp) t).hasDerivAt).mul_const (Real.sin α_mid)
        convert hu_hd.add hv_hd using 1
        rw [Real.cos_sub]
        have hdu : deriv u t = S t * Real.cos (α t) := by
          rw [hcos_t]; field_simp [ne_of_gt hS_pos]
        have hdv : deriv v t = S t * Real.sin (α t) := by
          rw [hsin_t]; field_simp [ne_of_gt hS_pos]
        rw [hdu, hdv]
        ring
      have hP_cont : ContinuousOn (fun t => S t * Real.cos (α t - α_mid)) (Set.Icc θ₁ θ₂) := by
        have hS_cont : Continuous S :=
          Real.continuous_sqrt.comp ((hu₁_sm.continuous.pow 2).add (hv₁_sm.continuous.pow 2))
        exact hS_cont.continuousOn.mul
          (Real.continuous_cos.comp_continuousOn
            ((hα_contOn.mono (fun t ht => ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩)).sub
              continuousOn_const))
      have hP_diff : P θ₂ - P θ₁ =
          intervalIntegral (fun t => S t * Real.cos (α t - α_mid)) θ₁ θ₂ MeasureTheory.volume := by
        symm
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro t ht; rw [Set.uIcc_of_le hle] at ht; exact hP_hd t ht
        · exact hP_cont.intervalIntegrable_of_Icc hle
      have hProj_eq : P θ₂ - P θ₁ = ((w₁ + w₂) / 16) * Real.sin (Δα / 2) := by
        rw [hStrip_eq] at heq
        have heq1 := congr_arg Prod.fst heq
        have heq2 := congr_arg Prod.snd heq
        dsimp only at heq1 heq2
        rw [← (hα_props θ₁ hθ₁).2.2.2.1, ← (hα_props θ₂ hθ₂).2.2.2.1] at heq1
        rw [← (hα_props θ₁ hθ₁).2.2.1, ← (hα_props θ₂ hθ₂).2.2.1] at heq2
        have hmid1 : α_mid - α θ₁ = Δα / 2 := by dsimp only [α_mid, Δα]; ring
        have hmid2 : α θ₂ - α_mid = Δα / 2 := by dsimp only [α_mid, Δα]; ring
        have hs1 : -Real.sin (α θ₁) * Real.cos α_mid + Real.cos (α θ₁) * Real.sin α_mid =
            Real.sin (Δα / 2) := by
          rw [← hmid1]
          linarith [Real.sin_sub α_mid (α θ₁)]
        have hs2 : -Real.sin (α θ₂) * Real.cos α_mid + Real.cos (α θ₂) * Real.sin α_mid =
            -Real.sin (Δα / 2) := by
          rw [← hmid2]
          linarith [Real.sin_sub (α θ₂) α_mid]
        dsimp only [P]
        calc u θ₂ * Real.cos α_mid + v θ₂ * Real.sin α_mid -
              (u θ₁ * Real.cos α_mid + v θ₁ * Real.sin α_mid)
            = ((u θ₂ - 1 / 16 * w₂ * Real.sin (α θ₂)) - (u θ₁ - 1 / 16 * w₁ * Real.sin (α θ₁))) * Real.cos α_mid +
              ((v θ₂ + 1 / 16 * w₂ * Real.cos (α θ₂)) - (v θ₁ + 1 / 16 * w₁ * Real.cos (α θ₁))) * Real.sin α_mid +
              (1 / 16) * w₁ * (-Real.sin (α θ₁) * Real.cos α_mid + Real.cos (α θ₁) * Real.sin α_mid) -
              (1 / 16) * w₂ * (-Real.sin (α θ₂) * Real.cos α_mid + Real.cos (α θ₂) * Real.sin α_mid) := by ring
          _ = 0 * Real.cos α_mid + 0 * Real.sin α_mid +
              (1 / 16) * w₁ * Real.sin (Δα / 2) - (1 / 16) * w₂ * (-Real.sin (Δα / 2)) := by
              rw [heq1, heq2, hs1, hs2, sub_self, sub_self]
          _ = ((w₁ + w₂) / 16) * Real.sin (Δα / 2) := by ring
      have hcos_nonneg : ∀ t ∈ Set.Icc θ₁ θ₂, 0 ≤ Real.cos (α t - α_mid) := by
        intro t ht
        have htab : t ∈ Set.Icc a b := ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩
        have hm1 : α θ₁ ≤ α t := hα_mono hθ₁ htab ht.1
        have hm2 : α t ≤ α θ₂ := hα_mono htab hθ₂ ht.2
        apply Real.cos_nonneg_of_mem_Icc
        constructor <;> (dsimp only [α_mid] at *; linarith)
      rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔ_pos
      · have hα_const : ∀ t ∈ Set.Icc θ₁ θ₂, α t - α_mid = 0 := by
          intro t ht
          have htab : t ∈ Set.Icc a b := ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩
          have hm1 : α θ₁ ≤ α t := hα_mono hθ₁ htab ht.1
          have hm2 : α t ≤ α θ₂ := hα_mono htab hθ₂ ht.2
          dsimp only [α_mid, Δα] at *; linarith
        have hP_pos : 0 < P θ₂ - P θ₁ := by
          rw [hP_diff]
          apply intervalIntegral.integral_pos hlt hP_cont
          · intro t ht
            have ht' : t ∈ Set.Icc θ₁ θ₂ := ⟨le_of_lt ht.1, ht.2⟩
            exact mul_nonneg (le_of_lt (hS_jet t ⟨le_trans hθ₁.1 ht'.1, le_trans ht'.2 hθ₂.2⟩).1)
              (hcos_nonneg t ht')
          · refine ⟨θ₁, ⟨le_rfl, hle⟩, ?_⟩
            rw [hα_const θ₁ ⟨le_rfl, hle⟩, Real.cos_zero, mul_one]
            exact (hS_jet θ₁ hθ₁).1
        rw [← hΔ0, zero_div, Real.sin_zero, mul_zero] at hProj_eq
        linarith
      · let κf : ℝ → ℝ := fun t =>
          (deriv u t * deriv (deriv v) t - deriv v t * deriv (deriv u) t) / S t ^ 2
        have hκ_cont : ContinuousOn (fun t => (2 / 31 : ℝ) * κf t * Real.cos (α t - α_mid))
            (Set.Icc θ₁ θ₂) := by
          have h1 : ContinuousOn κf (Set.Icc θ₁ θ₂) := by
            intro t ht
            have htab : t ∈ Set.Icc a b := ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩
            have hS_ne : S t ≠ 0 := ne_of_gt (hS_jet t htab).1
            have hnum_c := ((hu₁_sm.continuous.mul (hContDiff_deriv _ hv₁_sm).continuous).sub
              (hv₁_sm.continuous.mul (hContDiff_deriv _ hu₁_sm).continuous)).continuousAt (x := t)
            have hden_c := ((Real.continuous_sqrt.comp
              ((hu₁_sm.continuous.pow 2).add (hv₁_sm.continuous.pow 2))).pow 2).continuousAt (x := t)
            exact (hnum_c.div hden_c (pow_ne_zero 2 hS_ne)).continuousWithinAt
          exact (continuousOn_const.mul h1).mul
            (Real.continuous_cos.comp_continuousOn
              ((hα_contOn.mono (fun t ht => ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩)).sub
                continuousOn_const))
        have hsin_int : intervalIntegral (fun t => (2 / 31 : ℝ) * κf t * Real.cos (α t - α_mid))
            θ₁ θ₂ MeasureTheory.volume = (4 / 31 : ℝ) * Real.sin (Δα / 2) := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => (2 / 31 : ℝ) * Real.sin (α t - α_mid))
            (f' := fun t => (2 / 31 : ℝ) * κf t * Real.cos (α t - α_mid))
            (a := θ₁) (b := θ₂)
            (fun t ht => by
              rw [Set.uIcc_of_le hle] at ht
              have htab : t ∈ Set.Icc a b := ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩
              have h1 := ((hα_props t htab).2.2.2.2.sub_const α_mid)
              have h2 := (Real.hasDerivAt_sin (α t - α_mid)).comp t h1
              refine (h2.const_mul (2 / 31 : ℝ)).congr_deriv ?_
              dsimp only [κf]
              ring)
            (hκ_cont.intervalIntegrable_of_Icc hle)
          rw [hftc]
          have hm1 : α θ₁ - α_mid = -(Δα / 2) := by dsimp only [α_mid, Δα]; ring
          have hm2 : α θ₂ - α_mid = Δα / 2 := by dsimp only [α_mid, Δα]; ring
          rw [hm1, hm2, Real.sin_neg]
          ring
        have hmono_int : intervalIntegral (fun t => (2 / 31 : ℝ) * κf t * Real.cos (α t - α_mid))
            θ₁ θ₂ MeasureTheory.volume ≤
            intervalIntegral (fun t => S t * Real.cos (α t - α_mid)) θ₁ θ₂ MeasureTheory.volume := by
          apply intervalIntegral.integral_mono_on hle
            (hκ_cont.intervalIntegrable_of_Icc hle)
            (hP_cont.intervalIntegrable_of_Icc hle)
          intro t ht
          have htab : t ∈ Set.Icc a b := ⟨le_trans hθ₁.1 ht.1, le_trans ht.2 hθ₂.2⟩
          obtain ⟨hS_pos, _, _, _, _⟩ := hS_jet t htab
          have hW_ub := (hCurv t htab).2.2.2
          have hκ_le : (2 / 31 : ℝ) * κf t ≤ S t := by
            dsimp only [κf]
            rw [mul_div_assoc', div_le_iff₀ (pow_pos hS_pos 2)]
            linarith [show S t * S t ^ 2 = S t ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right hκ_le (hcos_nonneg t ht)
        have hsin_pos : 0 < Real.sin (Δα / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        have hw_lt : (w₁ + w₂) / 16 < 4 / 31 := by linarith [hw₁.2, hw₂.2]
        have hstrict : ((w₁ + w₂) / 16) * Real.sin (Δα / 2) < (4 / 31 : ℝ) * Real.sin (Δα / 2) :=
          mul_lt_mul_of_pos_right hw_lt hsin_pos
        linarith [hP_diff, hProj_eq, hsin_int, hmono_int]
    intro q₁ hq₁ q₂ hq₂ heq
    rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq1 | hgt
    · exact False.elim (hStrict_lt q₁.1 q₂.1 q₁.2 q₂.2 hq₁.1 hq₂.1 hlt hq₁.2 hq₂.2 heq)
    · ext
      · exact heq1
      · rw [hStrip_eq] at heq
        have heq_fst := congr_arg Prod.fst heq
        have heq_snd := congr_arg Prod.snd heq
        dsimp only at heq_fst heq_snd
        rw [heq1] at heq_fst heq_snd
        obtain ⟨hS_pos, hS_sq, _, _, _⟩ := hS_jet q₂.1 hq₂.1
        have hd1 : (q₁.2 - q₂.2) * (deriv v q₂.1 / S q₂.1) = 0 := by linarith
        have hd2 : (q₁.2 - q₂.2) * (deriv u q₂.1 / S q₂.1) = 0 := by linarith
        have hsq0 : (q₁.2 - q₂.2) ^ 2 = 0 := by
          have hunit : (deriv u q₂.1 / S q₂.1) ^ 2 + (deriv v q₂.1 / S q₂.1) ^ 2 = 1 := by
            have hS_ne : S q₂.1 ≠ 0 := ne_of_gt hS_pos
            field_simp [hS_ne]
            exact hS_sq.symm
          calc (q₁.2 - q₂.2) ^ 2
              = (q₁.2 - q₂.2) ^ 2 * ((deriv u q₂.1 / S q₂.1) ^ 2 + (deriv v q₂.1 / S q₂.1) ^ 2) := by
                rw [hunit, mul_one]
            _ = ((q₁.2 - q₂.2) * (deriv u q₂.1 / S q₂.1)) ^ 2 +
                ((q₁.2 - q₂.2) * (deriv v q₂.1 / S q₂.1)) ^ 2 := by ring
            _ = 0 := by rw [hd1, hd2]; norm_num
        nlinarith
    · exact False.elim (hStrict_lt q₂.1 q₁.1 q₂.2 q₁.2 hq₂.1 hq₁.1 hgt hq₂.2 hq₁.2 heq.symm)
  
  obtain ⟨hS1_sm, hS2_sm, hS1_pos, hS1_0, hS1_1, hS2_pos, hS2_0, hS2_1, hSig_germ⟩ := hPillar1
  obtain ⟨hG1_sm, hG2_sm, hG2_eq, hG2_deriv, hG1_inj, hG2_inj, hG1_0, hG1_1, hG2_0, hG2_1,
    hG1_mem, hG2_mem, hG1_star, hG2_star, hGam_germ, hRec1, hRec2,
    hG1_imm, hG2_imm, hSt1_mem, hSt2_mem⟩ := hPillar2
  obtain ⟨hSt1_inj, hSt1_det⟩ :=
    hPillar4 (Real.pi / 2) Real.pi frame6Gamma1Sheared hG1_sm hPillar3
  have hPillar5 :
      Set.InjOn (frame6StripMap frame6Gamma2Sheared)
        (Set.prod (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) (Set.Ioo (-1 : ℝ) 1)) ∧
      (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
        0 < det2Linear (fderiv ℝ (frame6StripMap frame6Gamma2Sheared) (θ, w₁))) := by
    have hSt2_eq : ∀ q : ℝ × ℝ,
        frame6StripMap frame6Gamma2Sheared q =
          -frame6StripMap frame6Gamma1Sheared (q.1 - Real.pi, q.2) := by
      intro q
      unfold frame6StripMap
      dsimp only
      rw [hG2_eq q.1, hG2_deriv q.1]
      dsimp only [Prod.fst_neg, Prod.snd_neg]
      have hsq : (-(deriv frame6Gamma1Sheared (q.1 - Real.pi)).1) ^ 2 +
          (-(deriv frame6Gamma1Sheared (q.1 - Real.pi)).2) ^ 2 =
          (deriv frame6Gamma1Sheared (q.1 - Real.pi)).1 ^ 2 +
          (deriv frame6Gamma1Sheared (q.1 - Real.pi)).2 ^ 2 := by ring
      rw [hsq]
      ext <;> dsimp only [Prod.fst_neg, Prod.snd_neg] <;> ring
    refine ⟨?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [hSt2_eq q₁, hSt2_eq q₂, neg_inj] at heq
      have hmem1 : (q₁.1 - Real.pi, q₁.2) ∈
          Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1) :=
        ⟨⟨by linarith [hq₁.1.1], by linarith [hq₁.1.2]⟩, hq₁.2⟩
      have hmem2 : (q₂.1 - Real.pi, q₂.2) ∈
          Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1) :=
        ⟨⟨by linarith [hq₂.1.1], by linarith [hq₂.1.2]⟩, hq₂.2⟩
      have heq' := hSt1_inj hmem1 hmem2 heq
      ext
      · have h1 := congr_arg Prod.fst heq'; dsimp only at h1; linarith
      · have h2 := congr_arg Prod.snd heq'; dsimp only at h2; exact h2
    · intro θ hθ w₁ hw₁
      have hθ_sub : θ - Real.pi ∈ Set.Icc (Real.pi / 2) Real.pi :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      obtain ⟨hdiff1, hdet1⟩ := hSt1_det (θ - Real.pi) hθ_sub w₁ hw₁
      let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      have hshift_fd : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - Real.pi, q.2))
          (π₁.prod π₂) (θ, w₁) := by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 - Real.pi) π₁ (θ, w₁) :=
          (π₁.hasFDerivAt (x := (θ, w₁))).sub_const Real.pi
        have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) π₂ (θ, w₁) :=
          π₂.hasFDerivAt (x := (θ, w₁))
        exact h1.prodMk h2
      have hid_eq : π₁.prod π₂ = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        ext ⟨x, y⟩ <;> simp [π₁, π₂]
      rw [hid_eq] at hshift_fd
      have hcomp_fd : HasFDerivAt
          (fun q : ℝ × ℝ => -frame6StripMap frame6Gamma1Sheared (q.1 - Real.pi, q.2))
          (-(fderiv ℝ (frame6StripMap frame6Gamma1Sheared) (θ - Real.pi, w₁)).comp
            (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
          (θ, w₁) :=
        (hdiff1.hasFDerivAt.comp (θ, w₁) hshift_fd).neg
      rw [show frame6StripMap frame6Gamma2Sheared =
            fun q => -frame6StripMap frame6Gamma1Sheared (q.1 - Real.pi, q.2) from funext hSt2_eq,
          hcomp_fd.fderiv, ContinuousLinearMap.comp_id]
      have hdet_neg : ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), det2Linear (-L) = det2Linear L := by
        intro L
        unfold det2Linear
        simp only [ContinuousLinearMap.neg_apply, Prod.fst_neg, Prod.snd_neg]
        ring
      rw [hdet_neg]
      exact hdet1
  exact ⟨hS1_sm, hS2_sm, hS1_pos, hS1_0, hS1_1, hS2_pos, hS2_0, hS2_1, hSig_germ,
    hG1_sm, hG2_sm, hG1_inj, hG2_inj, hG1_0, hG1_1, hG2_0, hG2_1,
    hG1_mem, hG2_mem, hG1_star, hG2_star, hGam_germ, hRec1, hRec2,
    hG1_imm, hG2_imm, hSt1_inj, hPillar5.1, hSt1_mem, hSt2_mem,
    fun θ hθ w₁ hw₁ => (hSt1_det θ hθ w₁ hw₁).2, hPillar5.2⟩


theorem frame6_band_sum_tube_gluing_and_knot (B_init R_in : Knot) (τ₁ : ℝ × (ℝ × ℝ) → R3)
    (hBox_sm : ContDiff ℝ (⊤ : ℕ∞) frame6BetaBoxSheared)
    (hBox_inj : Set.InjOn frame6BetaBoxSheared openBandBox3)
    (hBox_det : ∀ p ∈ openBandBox3,
      let L := fderiv ℝ frame6BetaBoxSheared p
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))))
    (hTau1' : IsFramedTube B_init 0 (frame6Tau1Sheared τ₁))
    (hTau2' : IsFramedTube R_in 0 frame6Tau2Sheared)
    (hDisj12' : Disjoint (frame6Tau1Sheared τ₁ '' Set.prod Set.univ (openDisk2 1))
      (frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 1)))
    (hCol1' : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1), ∀ w ∈ openDisk2 1,
      frame6Tau1Sheared τ₁ (θ, w) =
        frame6BetaBoxSheared (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)))
    (hNonRe1' : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        frame6Tau1Sheared τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          frame6BetaBoxSheared '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))))
    (hCol2' : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta2) ((3 / 2) * frame6Delta2), ∀ w ∈ openDisk2 1,
      frame6Tau2Sheared ((-1 : ℝ) * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * (-1 : ℝ) * w.2)) =
        frame6BetaBoxSheared (-θ / frame6Delta2, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2)))
    (hNonRe2' : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta2) (2 * Real.pi - (3 / 2) * frame6Delta2),
      ∀ w ∈ openDisk2 1,
        frame6Tau2Sheared ((-1 : ℝ) * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2)) ∉
          frame6BetaBoxSheared '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))))
    (hT2_slice : ∀ φ z₂ : ℝ, frame6Tau2Sheared (φ, (1 / 4, z₂)) = frame6Tau2 (φ, (1 / 4, z₂)))
    (hS1_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Sigma1)
    (hS2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Sigma2)
    (hS1_pos : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 θ)
    (hS1_0 : frame6Sigma1 0 = frame6Delta1)
    (hS1_1 : frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1)
    (hS2_pos : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 θ)
    (hS2_0 : frame6Sigma2 Real.pi = frame6Delta2)
    (hS2_1 : frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2)
    (hSig_germ : ∀ s : ℝ, |s| < Real.pi / 512 →
      frame6Sigma1 s = frame6Delta1 + (1 / 2) * frame6Delta1 * s ∧
      frame6Sigma1 (Real.pi / 2 + s) = 2 * Real.pi - frame6Delta1 + (1 / 2) * frame6Delta1 * s ∧
      frame6Sigma2 (Real.pi + s) = frame6Delta2 + (1 / 2) * frame6Delta2 * s ∧
      frame6Sigma2 (3 * Real.pi / 2 + s) = 2 * Real.pi - frame6Delta2 + (1 / 2) * frame6Delta2 * s)
    (hG1_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Gamma1Sheared)
    (hG2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Gamma2Sheared)
    (hG1_0 : frame6Gamma1Sheared (Real.pi / 2) = (-1, -3 / 4))
    (hG1_1 : frame6Gamma1Sheared Real.pi = (-1, 3 / 4))
    (hG2_0 : frame6Gamma2Sheared (3 * Real.pi / 2) = (1, 3 / 4))
    (hG2_1 : frame6Gamma2Sheared (2 * Real.pi) = (1, -3 / 4))
    (hGam_germ : ∀ s : ℝ, |s| < Real.pi / 16 →
      frame6Gamma1Sheared (Real.pi / 2 + s) = (-1 + (1 / 2) * s, -3 / 4) ∧
      frame6Gamma1Sheared (Real.pi + s) = (-1 - (1 / 2) * s, 3 / 4) ∧
      frame6Gamma2Sheared (3 * Real.pi / 2 + s) = (1 - (1 / 2) * s, 3 / 4) ∧
      frame6Gamma2Sheared (2 * Real.pi + s) = (1 + (1 / 2) * s, -3 / 4))
    (hRec1 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
      frame6BoxShear1 (frame6Gamma1Sheared θ).1 (frame6Gamma1Sheared θ).2 = (frame6Gamma1 θ).1)
    (hRec2 : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
      frame6BoxShear1 (frame6Gamma2Sheared θ).1 (frame6Gamma2Sheared θ).2 = (frame6Gamma2 θ).1)
    (hG1_imm : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, deriv frame6Gamma1Sheared θ ≠ (0, 0))
    (hG2_imm : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), deriv frame6Gamma2Sheared θ ≠ (0, 0))
    (hSt1_inj : Set.InjOn (frame6StripMap frame6Gamma1Sheared)
      (Set.prod (Set.Icc (Real.pi / 2) Real.pi) (Set.Ioo (-1 : ℝ) 1)))
    (hSt2_inj : Set.InjOn (frame6StripMap frame6Gamma2Sheared)
      (Set.prod (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) (Set.Ioo (-1 : ℝ) 1)))
    (hSt1_mem : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (frame6StripMap frame6Gamma1Sheared (θ, w₁)).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
      (frame6StripMap frame6Gamma1Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8))
    (hSt2_mem : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      (frame6StripMap frame6Gamma2Sheared (θ, w₁)).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
      (frame6StripMap frame6Gamma2Sheared (θ, w₁)).2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8))
    (hSt1_det : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      0 < det2Linear (fderiv ℝ (frame6StripMap frame6Gamma1Sheared) (θ, w₁)))
    (hSt2_det : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ w₁ ∈ Set.Ioo (-1 : ℝ) 1,
      0 < det2Linear (fderiv ℝ (frame6StripMap frame6Gamma2Sheared) (θ, w₁))) :
    ∃ B_sum : Knot,
      B_sum.curve = frame6BSumCurve B_init ∧
      ContDiff ℝ (⊤ : ℕ∞) (frame6TauSum τ₁) ∧
      (∀ θ w, frame6TauSum τ₁ (θ + 2 * Real.pi, w) = frame6TauSum τ₁ (θ, w)) ∧
      (∀ θ, frame6TauSum τ₁ (θ, (0, 0)) = B_sum.curve θ) ∧
      Set.InjOn (frame6TauSum τ₁) (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
      (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        let L := fderiv ℝ (frame6TauSum τ₁) (θ, w)
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
      (∀ w ∈ openDisk2 1,
        (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
          frame6TauSum τ₁ (θ, w) =
            frame6Tau1Sheared τ₁ (frame6Sigma1 θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
        (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
          let d := deriv frame6Gamma1Sheared θ
          let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
          frame6TauSum τ₁ (θ, w) =
            frame6BetaBoxSheared ((frame6Gamma1Sheared θ).1 - (1 / 16) * w.1 * (d.2 / spd),
              ((frame6Gamma1Sheared θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
        (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
          frame6TauSum τ₁ (θ, w) =
            frame6Tau2Sheared ((-1 : ℝ) * frame6Sigma2 θ,
              (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2))) ∧
        (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
          let d := deriv frame6Gamma2Sheared θ
          let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
          frame6TauSum τ₁ (θ, w) =
            frame6BetaBoxSheared ((frame6Gamma2Sheared θ).1 - (1 / 16) * w.1 * (d.2 / spd),
              ((frame6Gamma2Sheared θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)))) :=
by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
  have hDel2_pos : 0 < frame6Delta2 := by
    unfold frame6Delta2; norm_num
  have hDel2_ne : frame6Delta2 ≠ 0 := ne_of_gt hDel2_pos
  have hDel1_pos : 0 < frame6Delta1 := by
    unfold frame6Delta1 frame6Delta2; positivity
  have hDel1_ne : frame6Delta1 ≠ 0 := ne_of_gt hDel1_pos
  have hDel1_lt : (3 / 2) * frame6Delta1 < Real.pi := by
    unfold frame6Delta1 frame6Delta2; linarith
  have hDel2_lt : (3 / 2) * frame6Delta2 < Real.pi := by
    unfold frame6Delta2; linarith
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    unfold openDisk2; norm_num
  have isOpen_openDisk2 : IsOpen (openDisk2 1) := by
    change IsOpen {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < (1 : ℝ) ^ 2}
    exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  
  have hClamp_sm : ContDiff ℝ (⊤ : ℕ∞) frame6ClampDisk := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => 2 * (w.1 ^ 2 + w.2 ^ 2 - 1)) :=
      contDiff_const.mul (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const)
    have hs_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun w : ℝ × ℝ => 1 - Real.smoothTransition (2 * (w.1 ^ 2 + w.2 ^ 2 - 1))) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp harg)
    exact (hs_sm.mul contDiff_fst).prodMk (hs_sm.mul contDiff_snd)
  have hClamp_id : ∀ w ∈ openDisk2 1, frame6ClampDisk w = w := by
    intro w hw
    have hw' : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
    have hnonpos : 2 * (w.1 ^ 2 + w.2 ^ 2 - 1) ≤ 0 := by linarith
    have hz : Real.smoothTransition (2 * (w.1 ^ 2 + w.2 ^ 2 - 1)) = 0 :=
      Real.smoothTransition.zero_of_nonpos hnonpos
    unfold frame6ClampDisk
    dsimp only
    rw [hz]
    ext <;> ring
  have hClamp_half_mem : ∀ w : ℝ × ℝ,
      ((1 / 2) * (frame6ClampDisk w).1, (1 / 2) * (frame6ClampDisk w).2) ∈ openDisk2 1 := by
    intro w
    set r2 : ℝ := w.1 ^ 2 + w.2 ^ 2
    set t : ℝ := Real.smoothTransition (2 * (r2 - 1))
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
    have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
    have hbd : (frame6ClampDisk w).1 ^ 2 + (frame6ClampDisk w).2 ^ 2 ≤ 3 / 2 := by
      by_cases hr : 3 / 2 ≤ r2
      · have hone : 1 ≤ 2 * (r2 - 1) := by linarith
        have ht_eq : t = 1 := Real.smoothTransition.one_of_one_le hone
        have h1 : (frame6ClampDisk w).1 = 0 := by
          unfold frame6ClampDisk; change (1 - t) * w.1 = 0; rw [ht_eq]; ring
        have h2 : (frame6ClampDisk w).2 = 0 := by
          unfold frame6ClampDisk; change (1 - t) * w.2 = 0; rw [ht_eq]; ring
        rw [h1, h2]; norm_num
      · have hs2 : (1 - t) ^ 2 ≤ 1 := by nlinarith
        have hr0 : 0 ≤ r2 := by dsimp [r2]; positivity
        have heq : (frame6ClampDisk w).1 ^ 2 + (frame6ClampDisk w).2 ^ 2 = (1 - t) ^ 2 * r2 := by
          unfold frame6ClampDisk
          change ((1 - t) * w.1) ^ 2 + ((1 - t) * w.2) ^ 2 = (1 - t) ^ 2 * (w.1 ^ 2 + w.2 ^ 2)
          ring
        rw [heq]; nlinarith
    unfold openDisk2
    change ((1 / 2) * (frame6ClampDisk w).1) ^ 2 + ((1 / 2) * (frame6ClampDisk w).2) ^ 2 < 1 ^ 2
    nlinarith
  
  have hTS_per : ∀ θ w, frame6TauSum τ₁ (θ + 2 * Real.pi, w) = frame6TauSum τ₁ (θ, w) := by
    intro θ w
    have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      rw [add_div, div_self h2pi_ne]
    have hfl : (Int.floor ((θ + 2 * Real.pi) / (2 * Real.pi)) : ℝ) =
        (Int.floor (θ / (2 * Real.pi)) : ℝ) + 1 := by
      rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
    have hu : (θ + 2 * Real.pi) - 2 * Real.pi * (Int.floor ((θ + 2 * Real.pi) / (2 * Real.pi)) : ℝ) =
        θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) := by
      rw [hfl]; ring
    unfold frame6TauSum
    dsimp only
    rw [hu]
  have hTS_per_int : ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ),
      frame6TauSum τ₁ (θ + (k : ℝ) * (2 * Real.pi), w) = frame6TauSum τ₁ (θ, w) := by
    intro k θ w
    have hper_w : Function.Periodic (fun t : ℝ => frame6TauSum τ₁ (t, w)) (2 * Real.pi) :=
      fun t => hTS_per t w
    exact hper_w.int_mul k θ
  have hFloor_Ico : ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
      θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) = θ := by
    intro θ hθ
    have h0 : (0 : ℝ) ≤ θ / (2 * Real.pi) := div_nonneg hθ.1 (le_of_lt h2pi_pos)
    have h1 : θ / (2 * Real.pi) < 1 := (div_lt_one h2pi_pos).mpr hθ.2
    have hf : Int.floor (θ / (2 * Real.pi)) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    rw [hf]; ring
  have hEval_Q1 : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), θ ≤ Real.pi / 2 → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (θ, w) =
        frame6Tau1Sheared τ₁ (frame6Sigma1 θ, ((1 / 2) * (frame6ClampDisk w).1, (1 / 2) * (frame6ClampDisk w).2)) := by
    intro θ hθ h1 w
    unfold frame6TauSum; dsimp only
    rw [hFloor_Ico θ hθ, if_pos h1]
  have hEval_Q2 : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), Real.pi / 2 < θ → θ ≤ Real.pi → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (θ, w) =
        frame6BetaBoxSheared ((frame6StripMap frame6Gamma1Sheared (θ, (frame6ClampDisk w).1)).1,
          ((frame6StripMap frame6Gamma1Sheared (θ, (frame6ClampDisk w).1)).2,
            (1 / 16) * (frame6ClampDisk w).2)) := by
    intro θ hθ hgt1 hle2 w
    unfold frame6TauSum; dsimp only
    rw [hFloor_Ico θ hθ, if_neg (not_le.mpr hgt1), if_pos hle2]
    rfl
  have hEval_Q3 : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), Real.pi < θ → θ ≤ 3 * Real.pi / 2 → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (θ, w) =
        frame6Tau2Sheared (-frame6Sigma2 θ,
          (1 / 4 + (1 / 16) * (frame6ClampDisk w).1, -(1 / 16) * (frame6ClampDisk w).2)) := by
    intro θ hθ hgt2 hle3 w
    have hnot1 : ¬ θ ≤ Real.pi / 2 := by linarith
    unfold frame6TauSum; dsimp only
    rw [hFloor_Ico θ hθ, if_neg hnot1, if_neg (not_le.mpr hgt2), if_pos hle3]
  have hEval_Q4 : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), 3 * Real.pi / 2 < θ → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (θ, w) =
        frame6BetaBoxSheared ((frame6StripMap frame6Gamma2Sheared (θ, (frame6ClampDisk w).1)).1,
          ((frame6StripMap frame6Gamma2Sheared (θ, (frame6ClampDisk w).1)).2,
            (1 / 16) * (frame6ClampDisk w).2)) := by
    intro θ hθ hgt3 w
    have hnot1 : ¬ θ ≤ Real.pi / 2 := by linarith
    have hnot2 : ¬ θ ≤ Real.pi := by linarith
    unfold frame6TauSum; dsimp only
    rw [hFloor_Ico θ hθ, if_neg hnot1, if_neg hnot2, if_neg (not_le.mpr hgt3)]
    rfl
  have hTS_core_fn : ∀ θ, frame6TauSum τ₁ (θ, (0, 0)) = frame6BSumCurve B_init θ := by
    intro θ
    have hwc0 : frame6ClampDisk (0, 0) = (0, 0) := hClamp_id (0, 0) h00_mem
    have hu_lo : 0 ≤ θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) := by
      have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
      linarith
    have hu_hi : θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) < 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      linarith
    unfold frame6TauSum frame6BSumCurve
    dsimp only
    rw [hwc0]
    dsimp only
    split_ifs with h1 h2 h3
    · have hz : ((1 / 2 : ℝ) * 0, (1 / 2 : ℝ) * 0) = ((0 : ℝ), (0 : ℝ)) := by ext <;> norm_num
      rw [hz]
      exact hTau1'.2.2.1 _
    · have hu_mem : θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) ∈
          Set.Icc (Real.pi / 2) Real.pi := ⟨le_of_not_ge h1, h2⟩
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      unfold frame6BetaBoxSheared; dsimp only
      rw [hRec1 _ hu_mem]; rfl
    · have hz : ((1 / 4 : ℝ) + (1 / 16) * 0, -(1 / 16) * (0 : ℝ)) = ((1 / 4 : ℝ), (0 : ℝ)) := by
        ext <;> norm_num
      rw [hz]
      exact hT2_slice _ 0
    · have hu_mem : θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ) ∈
          Set.Icc (3 * Real.pi / 2) (2 * Real.pi) := ⟨le_of_not_ge h3, le_of_lt hu_hi⟩
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      unfold frame6BetaBoxSheared; dsimp only
      rw [hRec2 _ hu_mem]; rfl
  
  have hAffDeriv : ∀ (γ : ℝ → ℝ × ℝ) (θ₀ u₀ v₀ c s : ℝ),
      (∀ t : ℝ, |t| < Real.pi / 16 → γ (θ₀ + t) = (u₀ + c * t, v₀)) →
      |s| < Real.pi / 512 →
      deriv γ (θ₀ + s) = (c, 0) := by
    intro γ θ₀ u₀ v₀ c s hgerm hs
    have hs_lt : |s| < Real.pi / 16 := by linarith
    have hmem : θ₀ + s ∈ Set.Ioo (θ₀ - Real.pi / 16) (θ₀ + Real.pi / 16) := by
      rw [abs_lt] at hs_lt
      exact ⟨by linarith, by linarith⟩
    have hev : γ =ᶠ[nhds (θ₀ + s)] (fun x => (u₀ + c * (x - θ₀), v₀)) := by
      apply Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem)
      intro x hx
      have hxt : |x - θ₀| < Real.pi / 16 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_eq : x = θ₀ + (x - θ₀) := by ring
      conv_lhs => rw [hx_eq]
      exact hgerm (x - θ₀) hxt
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun x => u₀ + c * (x - θ₀)) c (θ₀ + s) := by
      simpa using (((hasDerivAt_id (θ₀ + s)).sub_const θ₀).const_mul c).const_add u₀
    have hd2 : HasDerivAt (fun _ : ℝ => v₀) 0 (θ₀ + s) := hasDerivAt_const (θ₀ + s) v₀
    exact (hd1.prodMk hd2).deriv
  have hStrip_aff_pos : ∀ (γ : ℝ → ℝ × ℝ) (θ u_val v_val q₂ : ℝ),
      γ θ = (u_val, v_val) → deriv γ θ = (1 / 2, 0) →
      frame6StripMap γ (θ, q₂) = (u_val, v_val + (1 / 16) * q₂) := by
    intro γ θ u_val v_val q₂ hγ hd
    unfold frame6StripMap; dsimp only
    rw [hγ, hd]; dsimp only
    have hsq : (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ext <;> ring
  have hStrip_aff_neg : ∀ (γ : ℝ → ℝ × ℝ) (θ u_val v_val q₂ : ℝ),
      γ θ = (u_val, v_val) → deriv γ θ = (-1 / 2, 0) →
      frame6StripMap γ (θ, q₂) = (u_val, v_val - (1 / 16) * q₂) := by
    intro γ θ u_val v_val q₂ hγ hd
    unfold frame6StripMap; dsimp only
    rw [hγ, hd]; dsimp only
    have hsq : (-1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ext <;> ring
  have hSeam0 : ∀ s : ℝ, |s| < Real.pi / 512 → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (s, w) =
        frame6BetaBoxSheared (1 + (1 / 2) * s,
          (-3 / 4 + (1 / 16) * (frame6ClampDisk w).1, (1 / 16) * (frame6ClampDisk w).2)) := by
    intro s hs w
    have hs_abs := abs_lt.mp hs
    by_cases hs0 : 0 ≤ s
    · have hs_Ico : s ∈ Set.Ico 0 (2 * Real.pi) := ⟨hs0, by linarith⟩
      rw [hEval_Q1 s hs_Ico (by linarith) w, (hSig_germ s hs).1]
      have hcol_mem : frame6Delta1 + (1 / 2) * frame6Delta1 * s ∈
          Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1) :=
        ⟨by nlinarith, by nlinarith⟩
      rw [hCol1' _ hcol_mem _ (hClamp_half_mem w)]
      congr 1; ext <;> field_simp [hDel1_ne] <;> ring
    · push_neg at hs0
      have hsh : s = (2 * Real.pi + s) + (-1 : ℤ) * (2 * Real.pi) := by push_cast; ring
      conv_lhs => rw [hsh, hTS_per_int (-1) (2 * Real.pi + s) w]
      have hu_Ico : 2 * Real.pi + s ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
      rw [hEval_Q4 (2 * Real.pi + s) hu_Ico (by linarith) w]
      have hs16 : |s| < Real.pi / 16 := by linarith
      have hd := hAffDeriv frame6Gamma2Sheared (2 * Real.pi) 1 (-3 / 4) (1 / 2) s
        (fun t ht => (hGam_germ t ht).2.2.2) hs
      rw [hStrip_aff_pos frame6Gamma2Sheared (2 * Real.pi + s) (1 + (1 / 2) * s) (-3 / 4)
        (frame6ClampDisk w).1 (hGam_germ s hs16).2.2.2 hd]
  have hSeamPi2 : ∀ s : ℝ, |s| < Real.pi / 512 → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (Real.pi / 2 + s, w) =
        frame6BetaBoxSheared (-1 + (1 / 2) * s,
          (-3 / 4 + (1 / 16) * (frame6ClampDisk w).1, (1 / 16) * (frame6ClampDisk w).2)) := by
    intro s hs w
    have hs_abs := abs_lt.mp hs
    have hu_Ico : Real.pi / 2 + s ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    by_cases hs0 : s ≤ 0
    · rw [hEval_Q1 (Real.pi / 2 + s) hu_Ico (by linarith) w, (hSig_germ s hs).2.1]
      have hsh : 2 * Real.pi - frame6Delta1 + (1 / 2) * frame6Delta1 * s =
          ((-1 + (1 / 2) * s) * frame6Delta1) + 2 * Real.pi := by ring
      rw [hsh, hTau1'.2.1]
      have hcol_mem : (-1 + (1 / 2) * s) * frame6Delta1 ∈
          Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1) :=
        ⟨by nlinarith, by nlinarith⟩
      rw [hCol1' _ hcol_mem _ (hClamp_half_mem w)]
      congr 1; ext <;> field_simp [hDel1_ne] <;> ring
    · push_neg at hs0
      rw [hEval_Q2 (Real.pi / 2 + s) hu_Ico (by linarith) (by linarith) w]
      have hs16 : |s| < Real.pi / 16 := by linarith
      have hd := hAffDeriv frame6Gamma1Sheared (Real.pi / 2) (-1) (-3 / 4) (1 / 2) s
        (fun t ht => (hGam_germ t ht).1) hs
      rw [hStrip_aff_pos frame6Gamma1Sheared (Real.pi / 2 + s) (-1 + (1 / 2) * s) (-3 / 4)
        (frame6ClampDisk w).1 (hGam_germ s hs16).1 hd]
  have hSeamPi : ∀ s : ℝ, |s| < Real.pi / 512 → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (Real.pi + s, w) =
        frame6BetaBoxSheared (-1 - (1 / 2) * s,
          (3 / 4 - (1 / 16) * (frame6ClampDisk w).1, (1 / 16) * (frame6ClampDisk w).2)) := by
    intro s hs w
    have hs_abs := abs_lt.mp hs
    have hu_Ico : Real.pi + s ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    by_cases hs0 : s ≤ 0
    · rw [hEval_Q2 (Real.pi + s) hu_Ico (by linarith) (by linarith) w]
      have hs16 : |s| < Real.pi / 16 := by linarith
      have hgam_eq : ∀ t : ℝ, |t| < Real.pi / 16 →
          frame6Gamma1Sheared (Real.pi + t) = (-1 + (-1 / 2) * t, 3 / 4) := by
        intro t ht
        convert (hGam_germ t ht).2.1 using 2; ring
      have hd := hAffDeriv frame6Gamma1Sheared Real.pi (-1) (3 / 4) (-1 / 2) s hgam_eq hs
      rw [hStrip_aff_neg frame6Gamma1Sheared (Real.pi + s) (-1 - (1 / 2) * s) (3 / 4)
        (frame6ClampDisk w).1 (hGam_germ s hs16).2.1 hd]
    · push_neg at hs0
      rw [hEval_Q3 (Real.pi + s) hu_Ico (by linarith) (by linarith) w, (hSig_germ s hs).2.2.1]
      set θ_col : ℝ := (1 + (1 / 2) * s) * frame6Delta2
      set wh : ℝ × ℝ := ((1 / 2) * (frame6ClampDisk w).1, (1 / 2) * (frame6ClampDisk w).2)
      have hcol_mem : θ_col ∈ Set.Icc (-(3 / 2) * frame6Delta2) ((3 / 2) * frame6Delta2) :=
        ⟨by dsimp [θ_col]; nlinarith, by dsimp [θ_col]; nlinarith⟩
      have harg_eq : (-(frame6Delta2 + (1 / 2) * frame6Delta2 * s),
          (1 / 4 + (1 / 16) * (frame6ClampDisk w).1, -(1 / 16) * (frame6ClampDisk w).2)) =
          ((-1 : ℝ) * θ_col, (1 / 4 + (1 / 8) * wh.1, (1 / 8) * (-1 : ℝ) * wh.2)) := by
        ext <;> dsimp [θ_col, wh] <;> ring
      rw [harg_eq, hCol2' θ_col hcol_mem wh (hClamp_half_mem w)]
      congr 1; ext <;> dsimp [θ_col, wh] <;> field_simp [hDel2_ne] <;> ring
  have hSeam3Pi2 : ∀ s : ℝ, |s| < Real.pi / 512 → ∀ w : ℝ × ℝ,
      frame6TauSum τ₁ (3 * Real.pi / 2 + s, w) =
        frame6BetaBoxSheared (1 - (1 / 2) * s,
          (3 / 4 - (1 / 16) * (frame6ClampDisk w).1, (1 / 16) * (frame6ClampDisk w).2)) := by
    intro s hs w
    have hs_abs := abs_lt.mp hs
    have hu_Ico : 3 * Real.pi / 2 + s ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    by_cases hs0 : s ≤ 0
    · rw [hEval_Q3 (3 * Real.pi / 2 + s) hu_Ico (by linarith) (by linarith) w,
        (hSig_germ s hs).2.2.2]
      set θ_col : ℝ := (-1 + (1 / 2) * s) * frame6Delta2
      set wh : ℝ × ℝ := ((1 / 2) * (frame6ClampDisk w).1, (1 / 2) * (frame6ClampDisk w).2)
      have hcol_mem : θ_col ∈ Set.Icc (-(3 / 2) * frame6Delta2) ((3 / 2) * frame6Delta2) :=
        ⟨by dsimp [θ_col]; nlinarith, by dsimp [θ_col]; nlinarith⟩
      have hper2 : frame6Tau2Sheared (-(2 * Real.pi - frame6Delta2 + (1 / 2) * frame6Delta2 * s),
          (1 / 4 + (1 / 16) * (frame6ClampDisk w).1, -(1 / 16) * (frame6ClampDisk w).2)) =
          frame6Tau2Sheared ((-1 : ℝ) * θ_col,
            (1 / 4 + (1 / 8) * wh.1, (1 / 8) * (-1 : ℝ) * wh.2)) := by
        rw [← hTau2'.2.1]
        congr 1; ext <;> dsimp [θ_col, wh] <;> ring
      rw [hper2, hCol2' θ_col hcol_mem wh (hClamp_half_mem w)]
      congr 1; ext <;> dsimp [θ_col, wh] <;> field_simp [hDel2_ne] <;> ring
    · push_neg at hs0
      rw [hEval_Q4 (3 * Real.pi / 2 + s) hu_Ico (by linarith) w]
      have hs16 : |s| < Real.pi / 16 := by linarith
      have hgam_eq : ∀ t : ℝ, |t| < Real.pi / 16 →
          frame6Gamma2Sheared (3 * Real.pi / 2 + t) = (1 + (-1 / 2) * t, 3 / 4) := by
        intro t ht
        convert (hGam_germ t ht).2.2.1 using 2; ring
      have hd := hAffDeriv frame6Gamma2Sheared (3 * Real.pi / 2) 1 (3 / 4) (-1 / 2) s hgam_eq hs
      rw [hStrip_aff_neg frame6Gamma2Sheared (3 * Real.pi / 2 + s) (1 - (1 / 2) * s) (3 / 4)
        (frame6ClampDisk w).1 (hGam_germ s hs16).2.2.1 hd]
  
  have hStrip_sm : ∀ (γ : ℝ → ℝ × ℝ), ContDiff ℝ (⊤ : ℕ∞) γ →
      ∀ θ₀ w₁ : ℝ, deriv γ θ₀ ≠ (0, 0) →
        ContDiffAt ℝ (⊤ : ℕ∞) (frame6StripMap γ) (θ₀, w₁) := by
    intro γ hsm θ₀ w₁ himm
    have hd_eq : deriv γ = fun θ => fderiv ℝ γ θ 1 := by
      funext θ
      exact ((hsm.differentiable (by simp) θ).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ)).deriv
    have hd_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv γ) := by
      rw [hd_eq]
      exact (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1 : ℝ)).contDiff.comp (hsm.fderiv_right (by simp))
    have hnorm_pos : 0 < (deriv γ θ₀).1 ^ 2 + (deriv γ θ₀).2 ^ 2 := by
      by_contra hle
      have h01 : (deriv γ θ₀).1 = 0 := by nlinarith [sq_nonneg (deriv γ θ₀).1, sq_nonneg (deriv γ θ₀).2]
      have h02 : (deriv γ θ₀).2 = 0 := by nlinarith [sq_nonneg (deriv γ θ₀).1, sq_nonneg (deriv γ θ₀).2]
      exact himm (Prod.ext h01 h02)
    have hnorm_ne : (deriv γ θ₀).1 ^ 2 + (deriv γ θ₀).2 ^ 2 ≠ 0 := ne_of_gt hnorm_pos
    have hd1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (deriv γ q.1).1) :=
      contDiff_fst.comp (hd_sm.comp contDiff_fst)
    have hd2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (deriv γ q.1).2) :=
      contDiff_snd.comp (hd_sm.comp contDiff_fst)
    have hsq_sm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ => (deriv γ q.1).1 ^ 2 + (deriv γ q.1).2 ^ 2) (θ₀, w₁) :=
      ((hd1_sm.pow 2).add (hd2_sm.pow 2)).contDiffAt
    have hspd_sm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ => Real.sqrt ((deriv γ q.1).1 ^ 2 + (deriv γ q.1).2 ^ 2)) (θ₀, w₁) :=
      hsq_sm.sqrt hnorm_ne
    have hspd_ne : Real.sqrt ((deriv γ θ₀).1 ^ 2 + (deriv γ θ₀).2 ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hnorm_pos
    have hdiv2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ => (deriv γ q.1).2 / Real.sqrt ((deriv γ q.1).1 ^ 2 + (deriv γ q.1).2 ^ 2))
        (θ₀, w₁) :=
      hd2_sm.contDiffAt.div hspd_sm hspd_ne
    have hdiv1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ => (deriv γ q.1).1 / Real.sqrt ((deriv γ q.1).1 ^ 2 + (deriv γ q.1).2 ^ 2))
        (θ₀, w₁) :=
      hd1_sm.contDiffAt.div hspd_sm hspd_ne
    have hg1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (γ q.1).1) :=
      contDiff_fst.comp (hsm.comp contDiff_fst)
    have hg2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (γ q.1).2) :=
      contDiff_snd.comp (hsm.comp contDiff_fst)
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ =>
          (γ q.1).1 - (1 / 16) * q.2 * ((deriv γ q.1).2 / Real.sqrt ((deriv γ q.1).1 ^ 2 + (deriv γ q.1).2 ^ 2)))
        (θ₀, w₁) :=
      hg1.contDiffAt.sub (((contDiff_const.mul contDiff_snd).contDiffAt).mul hdiv2)
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ =>
          (γ q.1).2 + (1 / 16) * q.2 * ((deriv γ q.1).1 / Real.sqrt ((deriv γ q.1).1 ^ 2 + (deriv γ q.1).2 ^ 2)))
        (θ₀, w₁) :=
      hg2.contDiffAt.add (((contDiff_const.mul contDiff_snd).contDiffAt).mul hdiv1)
    exact hc1.prodMk hc2
  have hSeam_sm : ∀ (θ₀ u₀ c_u v₀ c_v : ℝ) (w₀ : ℝ × ℝ),
      (∀ s : ℝ, |s| < Real.pi / 512 → ∀ w : ℝ × ℝ,
        frame6TauSum τ₁ (θ₀ + s, w) =
          frame6BetaBoxSheared (u₀ + c_u * s,
            (v₀ + c_v * (frame6ClampDisk w).1, (1 / 16) * (frame6ClampDisk w).2))) →
      ContDiffAt ℝ (⊤ : ℕ∞) (frame6TauSum τ₁) (θ₀, w₀) := by
    intro θ₀ u₀ c_u v₀ c_v w₀ hseam
    let g_sm : ℝ × (ℝ × ℝ) → R3 := fun p =>
      frame6BetaBoxSheared (u₀ + c_u * (p.1 - θ₀),
        (v₀ + c_v * (frame6ClampDisk p.2).1, (1 / 16) * (frame6ClampDisk p.2).2))
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g_sm := by
      have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => u₀ + c_u * (p.1 - θ₀)) :=
        contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))
      have hcl : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => frame6ClampDisk p.2) :=
        hClamp_sm.comp contDiff_snd
      have hc2 : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × (ℝ × ℝ) => v₀ + c_v * (frame6ClampDisk p.2).1) :=
        contDiff_const.add (contDiff_const.mul (contDiff_fst.comp hcl))
      have hc3 : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × (ℝ × ℝ) => (1 / 16 : ℝ) * (frame6ClampDisk p.2).2) :=
        contDiff_const.mul (contDiff_snd.comp hcl)
      exact hBox_sm.comp (hc1.prodMk (hc2.prodMk hc3))
    have hmem : (θ₀, w₀) ∈ Set.prod (Set.Ioo (θ₀ - Real.pi / 512) (θ₀ + Real.pi / 512)) Set.univ :=
      ⟨⟨by linarith, by linarith⟩, trivial⟩
    have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w₀)] g_sm := by
      apply Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
      rintro ⟨θ', w'⟩ ⟨hθ', _⟩
      have hs : |θ' - θ₀| < Real.pi / 512 := abs_lt.mpr ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
      have h_eq : θ' = θ₀ + (θ' - θ₀) := by ring
      conv_lhs => rw [h_eq]
      exact hseam (θ' - θ₀) hs w'
    exact hg_sm.contDiffAt.congr_of_eventuallyEq hev
  have hStripBranch_sm : ∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ →
      (∀ θ ∈ Set.Ioo a b, θ ∈ Set.Ico 0 (2 * Real.pi)) →
      (∀ θ ∈ Set.Ioo a b, ∀ w : ℝ × ℝ,
        frame6TauSum τ₁ (θ, w) =
          frame6BetaBoxSheared ((frame6StripMap γ (θ, (frame6ClampDisk w).1)).1,
            ((frame6StripMap γ (θ, (frame6ClampDisk w).1)).2,
              (1 / 16) * (frame6ClampDisk w).2))) →
      ∀ θ₀ ∈ Set.Ioo a b, deriv γ θ₀ ≠ (0, 0) → ∀ w₀ : ℝ × ℝ,
        ContDiffAt ℝ (⊤ : ℕ∞) (frame6TauSum τ₁) (θ₀, w₀) := by
    intro γ a b hγ _ heval θ₀ hθ₀ himm w₀
    let g_br : ℝ × (ℝ × ℝ) → R3 := fun p =>
      frame6BetaBoxSheared ((frame6StripMap γ (p.1, (frame6ClampDisk p.2).1)).1,
        ((frame6StripMap γ (p.1, (frame6ClampDisk p.2).1)).2,
          (1 / 16) * (frame6ClampDisk p.2).2))
    have hcl : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => frame6ClampDisk p.2) :=
      hClamp_sm.comp contDiff_snd
    have hin2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (p.1, (frame6ClampDisk p.2).1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp hcl)
    have hst : ContDiffAt ℝ (⊤ : ℕ∞)
        ((frame6StripMap γ) ∘ (fun p : ℝ × (ℝ × ℝ) => (p.1, (frame6ClampDisk p.2).1))) (θ₀, w₀) :=
      (hStrip_sm γ hγ θ₀ (frame6ClampDisk w₀).1 himm).comp (θ₀, w₀) hin2.contDiffAt
    have hst1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (Prod.fst ∘ ((frame6StripMap γ) ∘ (fun p : ℝ × (ℝ × ℝ) => (p.1, (frame6ClampDisk p.2).1))))
        (θ₀, w₀) :=
      contDiff_fst.contDiffAt.comp (θ₀, w₀) hst
    have hst2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (Prod.snd ∘ ((frame6StripMap γ) ∘ (fun p : ℝ × (ℝ × ℝ) => (p.1, (frame6ClampDisk p.2).1))))
        (θ₀, w₀) :=
      contDiff_snd.contDiffAt.comp (θ₀, w₀) hst
    have hbox_in : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (ℝ × ℝ) => ((frame6StripMap γ (p.1, (frame6ClampDisk p.2).1)).1,
          ((frame6StripMap γ (p.1, (frame6ClampDisk p.2).1)).2,
            (1 / 16) * (frame6ClampDisk p.2).2))) (θ₀, w₀) :=
      hst1.prodMk (hst2.prodMk ((contDiff_const.mul (contDiff_snd.comp hcl)).contDiffAt))
    have hg_br : ContDiffAt ℝ (⊤ : ℕ∞) g_br (θ₀, w₀) :=
      hBox_sm.contDiffAt.comp (θ₀, w₀) hbox_in
    have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w₀)] g_br := by
      apply Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hθ₀, trivial⟩)
      rintro ⟨θ', w'⟩ ⟨hθ', _⟩
      exact heval θ' hθ' w'
    exact hg_br.congr_of_eventuallyEq hev
  have hTS_sm_Ico : ∀ θ₀ ∈ Set.Ico 0 (2 * Real.pi), ∀ w₀ : ℝ × ℝ,
      ContDiffAt ℝ (⊤ : ℕ∞) (frame6TauSum τ₁) (θ₀, w₀) := by
    intro θ₀ hθ₀ w₀
    rcases eq_or_lt_of_le hθ₀.1 with rfl | hgt0
    · exact hSeam_sm 0 1 (1 / 2) (-3 / 4) (1 / 16) w₀ (fun s hs w => by simpa using hSeam0 s hs w)
    · rcases lt_trichotomy θ₀ (Real.pi / 2) with hlt1 | rfl | hgt1
      · let g1 : ℝ × (ℝ × ℝ) → R3 := fun p =>
          frame6Tau1Sheared τ₁ (frame6Sigma1 p.1,
            ((1 / 2) * (frame6ClampDisk p.2).1, (1 / 2) * (frame6ClampDisk p.2).2))
        have hcl : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => frame6ClampDisk p.2) :=
          hClamp_sm.comp contDiff_snd
        have hg1 : ContDiff ℝ (⊤ : ℕ∞) g1 :=
          hTau1'.1.comp ((hS1_sm.comp contDiff_fst).prodMk
            ((contDiff_const.mul (contDiff_fst.comp hcl)).prodMk
              (contDiff_const.mul (contDiff_snd.comp hcl))))
        have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w₀)] g1 := by
          apply Filter.eventuallyEq_of_mem
            ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hgt0, hlt1⟩, trivial⟩)
          rintro ⟨θ', w'⟩ ⟨hθ', _⟩
          exact hEval_Q1 θ' ⟨le_of_lt hθ'.1, by linarith [hθ'.2]⟩ (le_of_lt hθ'.2) w'
        exact hg1.contDiffAt.congr_of_eventuallyEq hev
      · exact hSeam_sm (Real.pi / 2) (-1) (1 / 2) (-3 / 4) (1 / 16) w₀ hSeamPi2
      · rcases lt_trichotomy θ₀ Real.pi with hlt2 | rfl | hgt2
        · exact hStripBranch_sm frame6Gamma1Sheared (Real.pi / 2) Real.pi hG1_sm
            (fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
            (fun θ hθ w => hEval_Q2 θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1 (le_of_lt hθ.2) w)
            θ₀ ⟨hgt1, hlt2⟩ (hG1_imm θ₀ ⟨le_of_lt hgt1, le_of_lt hlt2⟩) w₀
        · exact hSeam_sm Real.pi (-1) (-1 / 2) (3 / 4) (-1 / 16) w₀
            (fun s hs w => by convert hSeamPi s hs w using 2; ext <;> ring)
        · rcases lt_trichotomy θ₀ (3 * Real.pi / 2) with hlt3 | rfl | hgt3
          · let g3 : ℝ × (ℝ × ℝ) → R3 := fun p =>
              frame6Tau2Sheared (-frame6Sigma2 p.1,
                (1 / 4 + (1 / 16) * (frame6ClampDisk p.2).1, -(1 / 16) * (frame6ClampDisk p.2).2))
            have hcl : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => frame6ClampDisk p.2) :=
              hClamp_sm.comp contDiff_snd
            have hg3 : ContDiff ℝ (⊤ : ℕ∞) g3 :=
              hTau2'.1.comp (((hS2_sm.comp contDiff_fst).neg).prodMk
                ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp hcl))).prodMk
                  (contDiff_const.mul (contDiff_snd.comp hcl))))
            have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w₀)] g3 := by
              apply Filter.eventuallyEq_of_mem
                ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hgt2, hlt3⟩, trivial⟩)
              rintro ⟨θ', w'⟩ ⟨hθ', _⟩
              exact hEval_Q3 θ' ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩ hθ'.1 (le_of_lt hθ'.2) w'
            exact hg3.contDiffAt.congr_of_eventuallyEq hev
          · exact hSeam_sm (3 * Real.pi / 2) 1 (-1 / 2) (3 / 4) (-1 / 16) w₀
              (fun s hs w => by convert hSeam3Pi2 s hs w using 2; ext <;> ring)
          · exact hStripBranch_sm frame6Gamma2Sheared (3 * Real.pi / 2) (2 * Real.pi) hG2_sm
              (fun θ hθ => ⟨by linarith [hθ.1], hθ.2⟩)
              (fun θ hθ w => hEval_Q4 θ ⟨by linarith [hθ.1], hθ.2⟩ hθ.1 w)
              θ₀ ⟨hgt3, hθ₀.2⟩ (hG2_imm θ₀ ⟨le_of_lt hgt3, le_of_lt hθ₀.2⟩) w₀
  have hTS_sm : ContDiff ℝ (⊤ : ℕ∞) (frame6TauSum τ₁) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨θ, w⟩
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ₀ : θ₀ ∈ Set.Ico 0 (2 * Real.pi) := by
      constructor
      · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        dsimp [θ₀, k]; linarith
      · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        dsimp [θ₀, k]; linarith
    have heq_fn : frame6TauSum τ₁ =
        (frame6TauSum τ₁) ∘ (fun p : ℝ × (ℝ × ℝ) => (p.1 - (k : ℝ) * (2 * Real.pi), p.2)) := by
      funext ⟨θ', w'⟩
      change frame6TauSum τ₁ (θ', w') = frame6TauSum τ₁ (θ' - (k : ℝ) * (2 * Real.pi), w')
      have h_add : θ' = (θ' - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
      conv_lhs => rw [h_add]
      exact hTS_per_int k (θ' - (k : ℝ) * (2 * Real.pi)) w'
    rw [heq_fn]
    exact (hTS_sm_Ico θ₀ hθ₀ w).comp (θ, w)
      (((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffAt)
  have hTS_br : ∀ w ∈ openDisk2 1,
      (∀ θ ∈ Set.Icc 0 (Real.pi / 2),
        frame6TauSum τ₁ (θ, w) =
          frame6Tau1Sheared τ₁ (frame6Sigma1 θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        let d := deriv frame6Gamma1Sheared θ
        let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
        frame6TauSum τ₁ (θ, w) =
          frame6BetaBoxSheared ((frame6Gamma1Sheared θ).1 - (1 / 16) * w.1 * (d.2 / spd),
            ((frame6Gamma1Sheared θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
      (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
        frame6TauSum τ₁ (θ, w) =
          frame6Tau2Sheared ((-1 : ℝ) * frame6Sigma2 θ,
            (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2))) ∧
      (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        let d := deriv frame6Gamma2Sheared θ
        let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
        frame6TauSum τ₁ (θ, w) =
          frame6BetaBoxSheared ((frame6Gamma2Sheared θ).1 - (1 / 16) * w.1 * (d.2 / spd),
            ((frame6Gamma2Sheared θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) := by
    intro w hw
    have hwc : frame6ClampDisk w = w := hClamp_id w hw
    have hs0_512 : |(0 : ℝ)| < Real.pi / 512 := by simp; positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro θ hθ
      rw [hEval_Q1 θ ⟨hθ.1, by linarith [hθ.2]⟩ hθ.2 w, hwc]
    · intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · change frame6TauSum τ₁ (Real.pi / 2, w) =
          frame6BetaBoxSheared ((frame6StripMap frame6Gamma1Sheared (Real.pi / 2, w.1)).1,
            ((frame6StripMap frame6Gamma1Sheared (Real.pi / 2, w.1)).2, (1 / 16) * w.2))
        have hd0 : deriv frame6Gamma1Sheared (Real.pi / 2) = (1 / 2, 0) := by
          simpa using hAffDeriv frame6Gamma1Sheared (Real.pi / 2) (-1) (-3 / 4) (1 / 2) 0
            (fun t ht => (hGam_germ t ht).1) hs0_512
        rw [hStrip_aff_pos frame6Gamma1Sheared (Real.pi / 2) (-1) (-3 / 4) w.1 hG1_0 hd0]
        have h0 := hSeamPi2 0 hs0_512 w
        rw [hwc] at h0
        simpa using h0
      · have h2 := hEval_Q2 θ ⟨by linarith, by linarith [hθ.2]⟩ hgt hθ.2 w
        rw [hwc] at h2
        exact h2
    · intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · have h0 := hSeamPi 0 hs0_512 w
        rw [add_zero, hwc] at h0
        rw [h0, hS2_0]
        set wh : ℝ × ℝ := ((1 / 2) * w.1, (1 / 2) * w.2)
        have hwh : wh ∈ openDisk2 1 := by
          have := hClamp_half_mem w; rwa [hwc] at this
        have hcol_mem : frame6Delta2 ∈ Set.Icc (-(3 / 2) * frame6Delta2) ((3 / 2) * frame6Delta2) :=
          ⟨by linarith, by linarith⟩
        have harg : ((-1 : ℝ) * frame6Delta2, (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2)) =
            ((-1 : ℝ) * frame6Delta2, (1 / 4 + (1 / 8) * wh.1, (1 / 8) * (-1 : ℝ) * wh.2)) := by
          ext <;> dsimp [wh] <;> ring
        rw [harg, hCol2' frame6Delta2 hcol_mem wh hwh]
        congr 1; ext <;> dsimp [wh] <;> field_simp [hDel2_ne] <;> ring
      · rw [hEval_Q3 θ ⟨by linarith, by linarith [hθ.2]⟩ hgt hθ.2 w, hwc]
        congr 1; ext <;> ring
    · intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · change frame6TauSum τ₁ (3 * Real.pi / 2, w) =
          frame6BetaBoxSheared ((frame6StripMap frame6Gamma2Sheared (3 * Real.pi / 2, w.1)).1,
            ((frame6StripMap frame6Gamma2Sheared (3 * Real.pi / 2, w.1)).2, (1 / 16) * w.2))
        have hgam_eq : ∀ t : ℝ, |t| < Real.pi / 16 →
            frame6Gamma2Sheared (3 * Real.pi / 2 + t) = (1 + (-1 / 2) * t, 3 / 4) := by
          intro t ht
          convert (hGam_germ t ht).2.2.1 using 2; ring
        have hd0 : deriv frame6Gamma2Sheared (3 * Real.pi / 2) = (-1 / 2, 0) := by
          simpa using hAffDeriv frame6Gamma2Sheared (3 * Real.pi / 2) 1 (3 / 4) (-1 / 2) 0 hgam_eq hs0_512
        rw [hStrip_aff_neg frame6Gamma2Sheared (3 * Real.pi / 2) 1 (3 / 4) w.1 hG2_0 hd0]
        have h0 := hSeam3Pi2 0 hs0_512 w
        rw [hwc] at h0
        simpa using h0
      · rcases lt_or_eq_of_le hθ.2 with hlt | rfl
        · have h4 := hEval_Q4 θ ⟨by linarith, hlt⟩ hgt w
          rw [hwc] at h4
          exact h4
        · change frame6TauSum τ₁ (2 * Real.pi, w) =
            frame6BetaBoxSheared ((frame6StripMap frame6Gamma2Sheared (2 * Real.pi, w.1)).1,
              ((frame6StripMap frame6Gamma2Sheared (2 * Real.pi, w.1)).2, (1 / 16) * w.2))
          have hd0 : deriv frame6Gamma2Sheared (2 * Real.pi) = (1 / 2, 0) := by
            simpa using hAffDeriv frame6Gamma2Sheared (2 * Real.pi) 1 (-3 / 4) (1 / 2) 0
              (fun t ht => (hGam_germ t ht).2.2.2) hs0_512
          rw [hStrip_aff_pos frame6Gamma2Sheared (2 * Real.pi) 1 (-3 / 4) w.1 hG2_1 hd0]
          have hper0 : frame6TauSum τ₁ (2 * Real.pi, w) = frame6TauSum τ₁ (0, w) := by
            simpa using hTS_per 0 w
          rw [hper0]
          have h0 := hSeam0 0 hs0_512 w
          rw [hwc] at h0
          simpa using h0
  
  have hS1_mono : StrictMonoOn frame6Sigma1 (Set.Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hS1_sm.continuous.continuousOn
      (fun x hx => hS1_pos x (interior_subset hx))
  have hS2_mono : StrictMonoOn frame6Sigma2 (Set.Icc Real.pi (3 * Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc Real.pi (3 * Real.pi / 2)) hS2_sm.continuous.continuousOn
      (fun x hx => hS2_pos x (interior_subset hx))
  have hS1_mem : ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
      frame6Sigma1 θ ∈ Set.Icc frame6Delta1 (2 * Real.pi - frame6Delta1) := by
    intro θ hθ
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith⟩
    have h1_mem : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith, le_rfl⟩
    exact ⟨by rw [← hS1_0]; exact hS1_mono.monotoneOn h0_mem hθ hθ.1,
           by rw [← hS1_1]; exact hS1_mono.monotoneOn hθ h1_mem hθ.2⟩
  have hS2_mem : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
      frame6Sigma2 θ ∈ Set.Icc frame6Delta2 (2 * Real.pi - frame6Delta2) := by
    intro θ hθ
    have h0_mem : Real.pi ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨le_rfl, by linarith⟩
    have h1_mem : 3 * Real.pi / 2 ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith, le_rfl⟩
    exact ⟨by rw [← hS2_0]; exact hS2_mono.monotoneOn h0_mem hθ hθ.1,
           by rw [← hS2_1]; exact hS2_mono.monotoneOn hθ h1_mem hθ.2⟩
  have hDisk_coords : ∀ w ∈ openDisk2 1,
      w.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ w.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      ((1 / 2) * w.1, (1 / 2) * w.2) ∈ openDisk2 1 ∧
      (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1 : ℝ) * w.2) ∈ openDisk2 1 := by
    intro w hw
    have hw' : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
    have hw1 : w.1 ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg w.2], by nlinarith [sq_nonneg w.2]⟩
    have hw2 : w.2 ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg w.1], by nlinarith [sq_nonneg w.1]⟩
    refine ⟨hw1, hw2, ?_, ?_⟩
    · unfold openDisk2
      change ((1 / 2) * w.1) ^ 2 + ((1 / 2) * w.2) ^ 2 < 1 ^ 2
      nlinarith
    · unfold openDisk2
      change (1 / 4 + (1 / 16) * w.1) ^ 2 + ((1 / 16) * (-1 : ℝ) * w.2) ^ 2 < 1 ^ 2
      nlinarith [hw1.1, hw1.2, hw2.1, hw2.2]
  let boxClosedSub : Set (ℝ × (ℝ × ℝ)) :=
    Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
      (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))
  have hStripPt_props : ∀ (q : ℝ × ℝ) (w₂ : ℝ),
      (q.1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∨ q.1 ∈ Set.Ioo (1 / 4 : ℝ) 1) →
      q.2 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) →
      w₂ ∈ Set.Ioo (-1 : ℝ) 1 →
      let p : ℝ × (ℝ × ℝ) := (q.1, (q.2, (1 / 16) * w₂))
      p ∈ openBandBox3 ∧ p ∈ boxClosedSub ∧ -1 < p.1 ∧ p.1 < 1 := by
    intro q w₂ hq1 hq2 hw₂
    have h1_lo : -1 < q.1 := by rcases hq1 with h | h <;> linarith [h.1]
    have h1_hi : q.1 < 1 := by rcases hq1 with h | h <;> linarith [h.2]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [hq2.1], by linarith [hq2.2]⟩,
        ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt hq2.1, le_of_lt hq2.2⟩,
        ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩⟩,
      h1_lo, h1_hi⟩
  have hNoR1Box : ∀ θ₁ ∈ Set.Icc 0 (Real.pi / 2), ∀ w₁ ∈ openDisk2 1,
      ∀ p : ℝ × (ℝ × ℝ), p ∈ openBandBox3 → p ∈ boxClosedSub → -1 < p.1 → p.1 < 1 →
        frame6TauSum τ₁ (θ₁, w₁) ≠ frame6BetaBoxSheared p := by
    intro θ₁ hθ₁ w₁ hw₁ p hp_open hp_sub hp_lo hp_hi heq
    rw [(hTS_br w₁ hw₁).1 θ₁ hθ₁] at heq
    have hφ := hS1_mem θ₁ hθ₁
    have hdc := hDisk_coords w₁ hw₁
    by_cases hc1 : frame6Sigma1 θ₁ ≤ (3 / 2) * frame6Delta1
    · rw [hCol1' (frame6Sigma1 θ₁) ⟨by linarith [hφ.1], hc1⟩ _ hdc.2.2.1] at heq
      have hq1_lo : 1 ≤ frame6Sigma1 θ₁ / frame6Delta1 := (one_le_div hDel1_pos).mpr hφ.1
      have hq1_hi : frame6Sigma1 θ₁ / frame6Delta1 ≤ 3 / 2 := (div_le_iff₀ hDel1_pos).mpr (by linarith)
      have hq_open : (frame6Sigma1 θ₁ / frame6Delta1,
          (-3 / 4 + (1 / 8) * ((1 / 2) * w₁.1), (1 / 8) * ((1 / 2) * w₁.2))) ∈ openBandBox3 :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hdc.1.1], by linarith [hdc.1.2]⟩,
         ⟨by linarith [hdc.2.1.1], by linarith [hdc.2.1.2]⟩⟩
      have hqp := hBox_inj hq_open hp_open heq
      have hfst : frame6Sigma1 θ₁ / frame6Delta1 = p.1 := congr_arg Prod.fst hqp
      linarith
    · by_cases hc2 : frame6Sigma1 θ₁ ≤ 2 * Real.pi - (3 / 2) * frame6Delta1
      · exact hNonRe1' (frame6Sigma1 θ₁) ⟨by linarith, hc2⟩ w₁ hw₁ ⟨p, hp_sub, heq.symm⟩
      · set φ' : ℝ := frame6Sigma1 θ₁ - 2 * Real.pi
        have hper1 : frame6Tau1Sheared τ₁ (frame6Sigma1 θ₁, ((1 / 2) * w₁.1, (1 / 2) * w₁.2)) =
            frame6Tau1Sheared τ₁ (φ', ((1 / 2) * w₁.1, (1 / 2) * w₁.2)) := by
          have hsh : frame6Sigma1 θ₁ = φ' + 2 * Real.pi := by dsimp [φ']; ring
          conv_lhs => rw [hsh]
          exact hTau1'.2.1 φ' _
        rw [hper1, hCol1' φ' ⟨by dsimp [φ']; linarith, by dsimp [φ']; linarith [hφ.2]⟩ _ hdc.2.2.1] at heq
        have hq1_lo : -3 / 2 ≤ φ' / frame6Delta1 := (le_div_iff₀ hDel1_pos).mpr (by dsimp [φ']; linarith)
        have hq1_hi : φ' / frame6Delta1 ≤ -1 := (div_le_iff₀ hDel1_pos).mpr (by dsimp [φ']; linarith [hφ.2])
        have hq_open : (φ' / frame6Delta1,
            (-3 / 4 + (1 / 8) * ((1 / 2) * w₁.1), (1 / 8) * ((1 / 2) * w₁.2))) ∈ openBandBox3 :=
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hdc.1.1], by linarith [hdc.1.2]⟩,
           ⟨by linarith [hdc.2.1.1], by linarith [hdc.2.1.2]⟩⟩
        have hqp := hBox_inj hq_open hp_open heq
        have hfst : φ' / frame6Delta1 = p.1 := congr_arg Prod.fst hqp
        linarith
  have hNoR3Box : ∀ θ₃ ∈ Set.Icc Real.pi (3 * Real.pi / 2), ∀ w₃ ∈ openDisk2 1,
      ∀ p : ℝ × (ℝ × ℝ), p ∈ openBandBox3 → p ∈ boxClosedSub → -1 < p.1 → p.1 < 1 →
        frame6TauSum τ₁ (θ₃, w₃) ≠ frame6BetaBoxSheared p := by
    intro θ₃ hθ₃ w₃ hw₃ p hp_open hp_sub hp_lo hp_hi heq
    rw [(hTS_br w₃ hw₃).2.2.1 θ₃ hθ₃] at heq
    have hψ := hS2_mem θ₃ hθ₃
    have hdc := hDisk_coords w₃ hw₃
    set wh : ℝ × ℝ := ((1 / 2) * w₃.1, (1 / 2) * w₃.2)
    by_cases hc1 : frame6Sigma2 θ₃ ≤ (3 / 2) * frame6Delta2
    · have harg : ((-1 : ℝ) * frame6Sigma2 θ₃,
          (1 / 4 + (1 / 16) * w₃.1, (1 / 16) * (-1 : ℝ) * w₃.2)) =
          ((-1 : ℝ) * frame6Sigma2 θ₃,
          (1 / 4 + (1 / 8) * wh.1, (1 / 8) * (-1 : ℝ) * wh.2)) := by
        ext <;> dsimp [wh] <;> ring
      rw [harg, hCol2' (frame6Sigma2 θ₃) ⟨by linarith [hψ.1], hc1⟩ wh hdc.2.2.1] at heq
      have hq1_lo : -3 / 2 ≤ -frame6Sigma2 θ₃ / frame6Delta2 :=
        (le_div_iff₀ hDel2_pos).mpr (by linarith)
      have hq1_hi : -frame6Sigma2 θ₃ / frame6Delta2 ≤ -1 :=
        (div_le_iff₀ hDel2_pos).mpr (by linarith [hψ.1])
      have hq_open : (-frame6Sigma2 θ₃ / frame6Delta2,
          (3 / 4 - (1 / 8) * wh.1, (1 / 8) * wh.2)) ∈ openBandBox3 :=
        ⟨⟨by linarith, by linarith⟩,
         ⟨by dsimp [wh]; linarith [hdc.1.2], by dsimp [wh]; linarith [hdc.1.1]⟩,
         ⟨by dsimp [wh]; linarith [hdc.2.1.1], by dsimp [wh]; linarith [hdc.2.1.2]⟩⟩
      have hqp := hBox_inj hq_open hp_open heq
      have hfst : -frame6Sigma2 θ₃ / frame6Delta2 = p.1 := congr_arg Prod.fst hqp
      linarith
    · by_cases hc2 : frame6Sigma2 θ₃ ≤ 2 * Real.pi - (3 / 2) * frame6Delta2
      · exact hNonRe2' (frame6Sigma2 θ₃) ⟨by linarith, hc2⟩ w₃ hw₃ ⟨p, hp_sub, heq.symm⟩
      · set ψ' : ℝ := frame6Sigma2 θ₃ - 2 * Real.pi
        have hper2 : frame6Tau2Sheared ((-1 : ℝ) * frame6Sigma2 θ₃,
            (1 / 4 + (1 / 16) * w₃.1, (1 / 16) * (-1 : ℝ) * w₃.2)) =
            frame6Tau2Sheared ((-1 : ℝ) * ψ',
              (1 / 4 + (1 / 8) * wh.1, (1 / 8) * (-1 : ℝ) * wh.2)) := by
          rw [← hTau2'.2.1]
          congr 1; ext <;> dsimp [ψ', wh] <;> ring
        rw [hper2, hCol2' ψ' ⟨by dsimp [ψ']; linarith, by dsimp [ψ']; linarith [hψ.2]⟩ wh hdc.2.2.1] at heq
        have hq1_lo : 1 ≤ -ψ' / frame6Delta2 :=
          (one_le_div hDel2_pos).mpr (by dsimp [ψ']; linarith [hψ.2])
        have hq1_hi : -ψ' / frame6Delta2 ≤ 3 / 2 :=
          (div_le_iff₀ hDel2_pos).mpr (by dsimp [ψ']; linarith)
        have hq_open : (-ψ' / frame6Delta2,
            (3 / 4 - (1 / 8) * wh.1, (1 / 8) * wh.2)) ∈ openBandBox3 :=
          ⟨⟨by linarith, by linarith⟩,
           ⟨by dsimp [wh]; linarith [hdc.1.2], by dsimp [wh]; linarith [hdc.1.1]⟩,
           ⟨by dsimp [wh]; linarith [hdc.2.1.1], by dsimp [wh]; linarith [hdc.2.1.2]⟩⟩
        have hqp := hBox_inj hq_open hp_open heq
        have hfst : -ψ' / frame6Delta2 = p.1 := congr_arg Prod.fst hqp
        linarith
  have hNoR1R3 : ∀ θ₁ ∈ Set.Icc 0 (Real.pi / 2), ∀ w₁ ∈ openDisk2 1,
      ∀ θ₃ ∈ Set.Icc Real.pi (3 * Real.pi / 2), ∀ w₃ ∈ openDisk2 1,
        frame6TauSum τ₁ (θ₁, w₁) ≠ frame6TauSum τ₁ (θ₃, w₃) := by
    intro θ₁ hθ₁ w₁ hw₁ θ₃ hθ₃ w₃ hw₃ heq
    rw [(hTS_br w₁ hw₁).1 θ₁ hθ₁, (hTS_br w₃ hw₃).2.2.1 θ₃ hθ₃] at heq
    have hm1 : frame6Tau1Sheared τ₁ (frame6Sigma1 θ₁, ((1 / 2) * w₁.1, (1 / 2) * w₁.2)) ∈
        frame6Tau1Sheared τ₁ '' Set.prod Set.univ (openDisk2 1) :=
      ⟨(frame6Sigma1 θ₁, ((1 / 2) * w₁.1, (1 / 2) * w₁.2)), ⟨trivial, (hDisk_coords w₁ hw₁).2.2.1⟩, rfl⟩
    have hm2 : frame6Tau2Sheared ((-1 : ℝ) * frame6Sigma2 θ₃,
        (1 / 4 + (1 / 16) * w₃.1, (1 / 16) * (-1 : ℝ) * w₃.2)) ∈
        frame6Tau2Sheared '' Set.prod Set.univ (openDisk2 1) :=
      ⟨(_, _), ⟨trivial, (hDisk_coords w₃ hw₃).2.2.2⟩, rfl⟩
    rw [heq] at hm1
    exact Set.disjoint_left.mp hDisj12' hm1 hm2
  have hPart_Ico : ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
      θ ∈ Set.Icc 0 (Real.pi / 2) ∨ θ ∈ Set.Ioo (Real.pi / 2) Real.pi ∨
      θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) ∨ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
    intro θ hθ
    rcases le_or_gt θ (Real.pi / 2) with h1 | h1
    · exact Or.inl ⟨hθ.1, h1⟩
    · rcases lt_or_ge θ Real.pi with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases le_or_gt θ (3 * Real.pi / 2) with h3 | h3
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h3, hθ.2⟩))
  have hR2_box : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ w ∈ openDisk2 1,
      let q := frame6StripMap frame6Gamma1Sheared (θ, w.1)
      let p : ℝ × (ℝ × ℝ) := (q.1, (q.2, (1 / 16) * w.2))
      frame6TauSum τ₁ (θ, w) = frame6BetaBoxSheared p ∧
      q.1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ p ∈ openBandBox3 ∧ p ∈ boxClosedSub ∧ -1 < p.1 ∧ p.1 < 1 := by
    intro θ hθ w hw
    have hdc := hDisk_coords w hw
    have hst := hSt1_mem θ hθ w.1 hdc.1
    have hpr := hStripPt_props _ w.2 (Or.inl hst.1) hst.2 hdc.2.1
    exact ⟨(hTS_br w hw).2.1 θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩, hst.1, hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2⟩
  have hR4_box : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), ∀ w ∈ openDisk2 1,
      let q := frame6StripMap frame6Gamma2Sheared (θ, w.1)
      let p : ℝ × (ℝ × ℝ) := (q.1, (q.2, (1 / 16) * w.2))
      frame6TauSum τ₁ (θ, w) = frame6BetaBoxSheared p ∧
      q.1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧ p ∈ openBandBox3 ∧ p ∈ boxClosedSub ∧ -1 < p.1 ∧ p.1 < 1 := by
    intro θ hθ w hw
    have hdc := hDisk_coords w hw
    have hst := hSt2_mem θ hθ w.1 hdc.1
    have hpr := hStripPt_props _ w.2 (Or.inr hst.1) hst.2 hdc.2.1
    exact ⟨(hTS_br w hw).2.2.2 θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩, hst.1, hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2⟩
  have hTS_inj : Set.InjOn (frame6TauSum τ₁) (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) := by
    rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ heq
    have hdc1 := hDisk_coords w₁ hw₁
    have hdc2 := hDisk_coords w₂ hw₂
    rcases hPart_Ico θ₁ hθ₁ with h1 | h1 | h1 | h1 <;>
      rcases hPart_Ico θ₂ hθ₂ with h2 | h2 | h2 | h2
    · 
      rw [(hTS_br w₁ hw₁).1 θ₁ h1, (hTS_br w₂ hw₂).1 θ₂ h2] at heq
      have hs1_ico : frame6Sigma1 θ₁ ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [(hS1_mem θ₁ h1).1], by linarith [(hS1_mem θ₁ h1).2]⟩
      have hs2_ico : frame6Sigma1 θ₂ ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [(hS1_mem θ₂ h2).1], by linarith [(hS1_mem θ₂ h2).2]⟩
      have hinj := hTau1'.2.2.2.1 ⟨hs1_ico, hdc1.2.2.1⟩ ⟨hs2_ico, hdc2.2.2.1⟩ heq
      have hθ_eq : θ₁ = θ₂ := hS1_mono.injOn h1 h2 (congr_arg Prod.fst hinj)
      have hw_half : ((1 / 2) * w₁.1, (1 / 2) * w₁.2) = ((1 / 2) * w₂.1, (1 / 2) * w₂.2) :=
        congr_arg Prod.snd hinj
      have hw1_eq : w₁.1 = w₂.1 := by have := congr_arg Prod.fst hw_half; linarith
      have hw2_eq : w₁.2 = w₂.2 := by have := congr_arg Prod.snd hw_half; linarith
      exact Prod.ext hθ_eq (Prod.ext hw1_eq hw2_eq)
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR2_box θ₂ h2 w₂ hw₂
      rw [hb] at heq
      exact False.elim (hNoR1Box θ₁ h1 w₁ hw₁ _ ho hs hlo hhi heq)
    · 
      exact False.elim (hNoR1R3 θ₁ h1 w₁ hw₁ θ₂ h2 w₂ hw₂ heq)
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR4_box θ₂ h2 w₂ hw₂
      rw [hb] at heq
      exact False.elim (hNoR1Box θ₁ h1 w₁ hw₁ _ ho hs hlo hhi heq)
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR2_box θ₁ h1 w₁ hw₁
      rw [hb] at heq
      exact False.elim (hNoR1Box θ₂ h2 w₂ hw₂ _ ho hs hlo hhi heq.symm)
    · 
      obtain ⟨hb1, _, ho1, _, _, _⟩ := hR2_box θ₁ h1 w₁ hw₁
      obtain ⟨hb2, _, ho2, _, _, _⟩ := hR2_box θ₂ h2 w₂ hw₂
      rw [hb1, hb2] at heq
      have hp_eq := hBox_inj ho1 ho2 heq
      have hst_eq : frame6StripMap frame6Gamma1Sheared (θ₁, w₁.1) =
          frame6StripMap frame6Gamma1Sheared (θ₂, w₂.1) :=
        Prod.ext (congr_arg (fun x : ℝ × (ℝ × ℝ) => x.1) hp_eq)
          (congr_arg (fun x : ℝ × (ℝ × ℝ) => x.2.1) hp_eq)
      have hq_eq := hSt1_inj ⟨⟨le_of_lt h1.1, le_of_lt h1.2⟩, hdc1.1⟩
        ⟨⟨le_of_lt h2.1, le_of_lt h2.2⟩, hdc2.1⟩ hst_eq
      have hw2_eq : w₁.2 = w₂.2 := by
        have h3 : (1 / 16 : ℝ) * w₁.2 = (1 / 16 : ℝ) * w₂.2 :=
          congr_arg (fun x : ℝ × (ℝ × ℝ) => x.2.2) hp_eq
        linarith
      exact Prod.ext (congr_arg (fun x : ℝ × ℝ => x.1) hq_eq)
        (Prod.ext (congr_arg (fun x : ℝ × ℝ => x.2) hq_eq) hw2_eq)
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR2_box θ₁ h1 w₁ hw₁
      rw [hb] at heq
      exact False.elim (hNoR3Box θ₂ h2 w₂ hw₂ _ ho hs hlo hhi heq.symm)
    · 
      obtain ⟨hb1, hq1, ho1, _, _, _⟩ := hR2_box θ₁ h1 w₁ hw₁
      obtain ⟨hb2, hq2, ho2, _, _, _⟩ := hR4_box θ₂ h2 w₂ hw₂
      rw [hb1, hb2] at heq
      have hfst : (frame6StripMap frame6Gamma1Sheared (θ₁, w₁.1)).1 =
          (frame6StripMap frame6Gamma2Sheared (θ₂, w₂.1)).1 :=
        congr_arg (fun x : ℝ × (ℝ × ℝ) => x.1) (hBox_inj ho1 ho2 heq)
      linarith [hq1.2, hq2.1]
    · 
      exact False.elim (hNoR1R3 θ₂ h2 w₂ hw₂ θ₁ h1 w₁ hw₁ heq.symm)
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR2_box θ₂ h2 w₂ hw₂
      rw [hb] at heq
      exact False.elim (hNoR3Box θ₁ h1 w₁ hw₁ _ ho hs hlo hhi heq)
    · 
      rw [(hTS_br w₁ hw₁).2.2.1 θ₁ h1, (hTS_br w₂ hw₂).2.2.1 θ₂ h2] at heq
      have hper_a : frame6Tau2Sheared ((-1 : ℝ) * frame6Sigma2 θ₁,
          (1 / 4 + (1 / 16) * w₁.1, (1 / 16) * (-1 : ℝ) * w₁.2)) =
          frame6Tau2Sheared (2 * Real.pi - frame6Sigma2 θ₁,
            (1 / 4 + (1 / 16) * w₁.1, (1 / 16) * (-1 : ℝ) * w₁.2)) := by
        rw [← hTau2'.2.1]; congr 1; ext <;> ring
      have hper_b : frame6Tau2Sheared ((-1 : ℝ) * frame6Sigma2 θ₂,
          (1 / 4 + (1 / 16) * w₂.1, (1 / 16) * (-1 : ℝ) * w₂.2)) =
          frame6Tau2Sheared (2 * Real.pi - frame6Sigma2 θ₂,
            (1 / 4 + (1 / 16) * w₂.1, (1 / 16) * (-1 : ℝ) * w₂.2)) := by
        rw [← hTau2'.2.1]; congr 1; ext <;> ring
      rw [hper_a, hper_b] at heq
      have hs1_ico : 2 * Real.pi - frame6Sigma2 θ₁ ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [(hS2_mem θ₁ h1).2], by linarith [(hS2_mem θ₁ h1).1]⟩
      have hs2_ico : 2 * Real.pi - frame6Sigma2 θ₂ ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [(hS2_mem θ₂ h2).2], by linarith [(hS2_mem θ₂ h2).1]⟩
      have hinj := hTau2'.2.2.2.1 ⟨hs1_ico, hdc1.2.2.2⟩ ⟨hs2_ico, hdc2.2.2.2⟩ heq
      have hσ_eq : frame6Sigma2 θ₁ = frame6Sigma2 θ₂ := by
        have := congr_arg Prod.fst hinj; linarith
      have hθ_eq : θ₁ = θ₂ := hS2_mono.injOn h1 h2 hσ_eq
      have hw_z : (1 / 4 + (1 / 16) * w₁.1, (1 / 16) * (-1 : ℝ) * w₁.2) =
          (1 / 4 + (1 / 16) * w₂.1, (1 / 16) * (-1 : ℝ) * w₂.2) := congr_arg Prod.snd hinj
      have hw1_eq : w₁.1 = w₂.1 := by have := congr_arg Prod.fst hw_z; linarith
      have hw2_eq : w₁.2 = w₂.2 := by have := congr_arg Prod.snd hw_z; linarith
      exact Prod.ext hθ_eq (Prod.ext hw1_eq hw2_eq)
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR4_box θ₂ h2 w₂ hw₂
      rw [hb] at heq
      exact False.elim (hNoR3Box θ₁ h1 w₁ hw₁ _ ho hs hlo hhi heq)
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR4_box θ₁ h1 w₁ hw₁
      rw [hb] at heq
      exact False.elim (hNoR1Box θ₂ h2 w₂ hw₂ _ ho hs hlo hhi heq.symm)
    · 
      obtain ⟨hb1, hq1, ho1, _, _, _⟩ := hR4_box θ₁ h1 w₁ hw₁
      obtain ⟨hb2, hq2, ho2, _, _, _⟩ := hR2_box θ₂ h2 w₂ hw₂
      rw [hb1, hb2] at heq
      have hfst : (frame6StripMap frame6Gamma2Sheared (θ₁, w₁.1)).1 =
          (frame6StripMap frame6Gamma1Sheared (θ₂, w₂.1)).1 :=
        congr_arg (fun x : ℝ × (ℝ × ℝ) => x.1) (hBox_inj ho1 ho2 heq)
      linarith [hq1.1, hq2.2]
    · 
      obtain ⟨hb, _, ho, hs, hlo, hhi⟩ := hR4_box θ₁ h1 w₁ hw₁
      rw [hb] at heq
      exact False.elim (hNoR3Box θ₂ h2 w₂ hw₂ _ ho hs hlo hhi heq.symm)
    · 
      obtain ⟨hb1, _, ho1, _, _, _⟩ := hR4_box θ₁ h1 w₁ hw₁
      obtain ⟨hb2, _, ho2, _, _, _⟩ := hR4_box θ₂ h2 w₂ hw₂
      rw [hb1, hb2] at heq
      have hp_eq := hBox_inj ho1 ho2 heq
      have hst_eq : frame6StripMap frame6Gamma2Sheared (θ₁, w₁.1) =
          frame6StripMap frame6Gamma2Sheared (θ₂, w₂.1) :=
        Prod.ext (congr_arg (fun x : ℝ × (ℝ × ℝ) => x.1) hp_eq)
          (congr_arg (fun x : ℝ × (ℝ × ℝ) => x.2.1) hp_eq)
      have hq_eq := hSt2_inj ⟨⟨le_of_lt h1.1, le_of_lt h1.2⟩, hdc1.1⟩
        ⟨⟨le_of_lt h2.1, le_of_lt h2.2⟩, hdc2.1⟩ hst_eq
      have hw2_eq : w₁.2 = w₂.2 := by
        have h3 : (1 / 16 : ℝ) * w₁.2 = (1 / 16 : ℝ) * w₂.2 :=
          congr_arg (fun x : ℝ × (ℝ × ℝ) => x.2.2) hp_eq
        linarith
      exact Prod.ext (congr_arg (fun x : ℝ × ℝ => x.1) hq_eq)
        (Prod.ext (congr_arg (fun x : ℝ × ℝ => x.2) hq_eq) hw2_eq)
  
  let e1 : ℝ × (ℝ × ℝ) := (1, (0, 0))
  let e2 : ℝ × (ℝ × ℝ) := (0, (1, 0))
  let e3 : ℝ × (ℝ × ℝ) := (0, (0, 1))
  let det3Param : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) → ℝ := fun a b c =>
    a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
    a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)
  have hDetMul : ∀ (M : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) (A : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ))),
      det3Vec ((M.comp A) e1) ((M.comp A) e2) ((M.comp A) e3) =
        det3Param (A e1) (A e2) (A e3) * det3Vec (M e1) (M e2) (M e3) := by
    intro M A
    have hexp : ∀ q : ℝ × (ℝ × ℝ), M q = q.1 • M e1 + q.2.1 • M e2 + q.2.2 • M e3 := by
      intro q
      have hq : q = q.1 • e1 + q.2.1 • e2 + q.2.2 • e3 := by
        ext <;> simp [e1, e2, e3]
      conv_lhs => rw [hq]
      simp only [map_add, map_smul]
    change det3Vec (M (A e1)) (M (A e2)) (M (A e3)) =
      det3Param (A e1) (A e2) (A e3) * det3Vec (M e1) (M e2) (M e3)
    rw [hexp (A e1), hexp (A e2), hexp (A e3)]
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [det3Param]
    ring
  have hDiagFDeriv : ∀ (σ : ℝ → ℝ) (θ₀ dσ v₀ c_v c_z : ℝ) (w : ℝ × ℝ),
      HasDerivAt σ dσ θ₀ →
      ∃ A : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)),
        HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => (σ p.1, (v₀ + c_v * p.2.1, c_z * p.2.2))) A (θ₀, w) ∧
        det3Param (A e1) (A e2) (A e3) = dσ * c_v * c_z := by
    intro σ θ₀ dσ v₀ c_v c_z w hσ
    let p1 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let p2 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let p3 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let A1 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.toSpanSingleton ℝ dσ).comp p1
    let A : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) := A1.prod ((c_v • p2).prod (c_z • p3))
    refine ⟨A, ?_, ?_⟩
    · have h1 : HasFDerivAt (σ ∘ p1) A1 (θ₀, w) :=
        hσ.hasFDerivAt.comp (θ₀, w) p1.hasFDerivAt
      have h2_0 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => c_v * p.2.1) (c_v • p2) (θ₀, w) :=
        (c_v • p2).hasFDerivAt
      have h2 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => v₀ + c_v * p.2.1) (c_v • p2) (θ₀, w) :=
        h2_0.const_add v₀
      have h3 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => c_z * p.2.2) (c_z • p3) (θ₀, w) :=
        (c_z • p3).hasFDerivAt
      exact h1.prodMk (h2.prodMk h3)
    · have ha : A e1 = (dσ, (0, 0)) := by ext <;> simp [A, A1, p1, p2, p3, e1]
      have hb : A e2 = (0, (c_v, 0)) := by ext <;> simp [A, A1, p1, p2, p3, e2]
      have hc : A e3 = (0, (0, c_z)) := by ext <;> simp [A, A1, p1, p2, p3, e3]
      rw [ha, hb, hc]; dsimp [det3Param]; ring
  have hSeam_det : ∀ (θ₀ u₀ sgn_u v₀ sgn_v : ℝ) (w : ℝ × ℝ),
      w ∈ openDisk2 1 →
      |u₀| ≤ 1 → |v₀| ≤ 3 / 4 → |sgn_v| ≤ 1 → sgn_u * sgn_v = 1 →
      (∀ s : ℝ, |s| < Real.pi / 512 → ∀ w' : ℝ × ℝ,
        frame6TauSum τ₁ (θ₀ + s, w') =
          frame6BetaBoxSheared (u₀ + (1 / 2) * sgn_u * s,
            (v₀ + (1 / 16) * sgn_v * (frame6ClampDisk w').1,
              (1 / 16) * (frame6ClampDisk w').2))) →
      let L := fderiv ℝ (frame6TauSum τ₁) (θ₀, w)
      0 < det3Vec (L e1) (L e2) (L e3) := by
    intro θ₀ u₀ sgn_u v₀ sgn_v w hw hu₀ hv₀ hsgnv hprod hseam
    let g_in : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
      (u₀ + (1 / 2) * sgn_u * (p.1 - θ₀),
        (v₀ + (1 / 16) * sgn_v * p.2.1, (1 / 16) * p.2.2))
    have hmem : (θ₀, w) ∈ Set.prod (Set.Ioo (θ₀ - Real.pi / 512) (θ₀ + Real.pi / 512)) (openDisk2 1) :=
      ⟨⟨by linarith, by linarith⟩, hw⟩
    have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w)] (frame6BetaBoxSheared ∘ g_in) := by
      apply Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_openDisk2).mem_nhds hmem)
      rintro ⟨θ', w'⟩ ⟨hθ', hw'⟩
      have hs : |θ' - θ₀| < Real.pi / 512 := abs_lt.mpr ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
      have h_eq : θ' = θ₀ + (θ' - θ₀) := by ring
      conv_lhs => rw [h_eq]
      rw [hseam (θ' - θ₀) hs w', hClamp_id w' hw']
      rfl
    have hd_lin : HasDerivAt (fun x : ℝ => u₀ + (1 / 2) * sgn_u * (x - θ₀)) ((1 / 2) * sgn_u) θ₀ := by
      simpa using (((hasDerivAt_id θ₀).sub_const θ₀).const_mul ((1 / 2) * sgn_u)).const_add u₀
    obtain ⟨A, hA_fd, hA_det⟩ :=
      hDiagFDeriv (fun x => u₀ + (1 / 2) * sgn_u * (x - θ₀)) θ₀ ((1 / 2) * sgn_u)
        v₀ ((1 / 16) * sgn_v) (1 / 16) w hd_lin
    let p0 : ℝ × (ℝ × ℝ) := g_in (θ₀, w)
    have hp0_mem : p0 ∈ openBandBox3 := by
      have hdc := hDisk_coords w hw
      have hu_ab := abs_le.mp hu₀
      have hv_ab := abs_le.mp hv₀
      have hsv_ab := abs_le.mp hsgnv
      have hv_bd1 : -1 / 16 ≤ (1 / 16) * sgn_v * w.1 := by nlinarith [hdc.1.1, hdc.1.2]
      have hv_bd2 : (1 / 16) * sgn_v * w.1 ≤ 1 / 16 := by nlinarith [hdc.1.1, hdc.1.2]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [p0, g_in] <;>
        linarith [hdc.2.1.1, hdc.2.1.2]
    let M := fderiv ℝ frame6BetaBoxSheared p0
    have hM_fd : HasFDerivAt frame6BetaBoxSheared M p0 :=
      (hBox_sm.differentiable (by simp) p0).hasFDerivAt
    have hcomp_fd : HasFDerivAt (frame6BetaBoxSheared ∘ g_in) (M.comp A) (θ₀, w) :=
      hM_fd.comp (θ₀, w) hA_fd
    change 0 < det3Vec ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e1)
      ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e2) ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e3)
    rw [hev.fderiv_eq, hcomp_fd.fderiv, hDetMul M A, hA_det]
    have hpos_sc : 0 < ((1 / 2 : ℝ) * sgn_u) * ((1 / 16) * sgn_v) * (1 / 16) := by
      have heq_sc : ((1 / 2 : ℝ) * sgn_u) * ((1 / 16) * sgn_v) * (1 / 16) =
          (1 / 512) * (sgn_u * sgn_v) := by ring
      rw [heq_sc, hprod]; norm_num
    exact mul_pos hpos_sc (hBox_det p0 hp0_mem)
  have hStrip_det : ∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ →
      (∀ θ ∈ Set.Ioo a b, ∀ w' : ℝ × ℝ,
        frame6TauSum τ₁ (θ, w') =
          frame6BetaBoxSheared ((frame6StripMap γ (θ, (frame6ClampDisk w').1)).1,
            ((frame6StripMap γ (θ, (frame6ClampDisk w').1)).2,
              (1 / 16) * (frame6ClampDisk w').2))) →
      ∀ θ₀ ∈ Set.Ioo a b, ∀ w ∈ openDisk2 1,
        deriv γ θ₀ ≠ (0, 0) →
        0 < det2Linear (fderiv ℝ (frame6StripMap γ) (θ₀, w.1)) →
        ((frame6StripMap γ (θ₀, w.1)).1,
          ((frame6StripMap γ (θ₀, w.1)).2, (1 / 16) * w.2)) ∈ openBandBox3 →
        let L := fderiv ℝ (frame6TauSum τ₁) (θ₀, w)
        0 < det3Vec (L e1) (L e2) (L e3) := by
    intro γ a b hγ heval θ₀ hθ₀ w hw himm hdet2 hp0_mem
    let S := frame6StripMap γ
    let g_in : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
      ((S (p.1, p.2.1)).1, ((S (p.1, p.2.1)).2, (1 / 16) * p.2.2))
    have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w)] (frame6BetaBoxSheared ∘ g_in) := by
      apply Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_openDisk2).mem_nhds ⟨hθ₀, hw⟩)
      rintro ⟨θ', w'⟩ ⟨hθ', hw'⟩
      rw [heval θ' hθ' w', hClamp_id w' hw']
      rfl
    have hS_diff : DifferentiableAt ℝ S (θ₀, w.1) :=
      (hStrip_sm γ hγ θ₀ w.1 himm).differentiableAt (by simp)
    let p1 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let p2 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let p3 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let proj12 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ × ℝ := p1.prod p2
    let r1 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let r2 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let r3 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := (1 / 16 : ℝ) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    let reassemble : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × (ℝ × ℝ)) := r1.prod (r2.prod r3)
    let L2 := fderiv ℝ S (θ₀, w.1)
    let A : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) := reassemble.comp ((L2.comp proj12).prod p3)
    have hA_fd : HasFDerivAt g_in A (θ₀, w) := by
      have h1 : HasFDerivAt (S ∘ proj12) (L2.comp proj12) (θ₀, w) :=
        hS_diff.hasFDerivAt.comp (θ₀, w) proj12.hasFDerivAt
      have h2 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => (S (proj12 p), p3 p))
          ((L2.comp proj12).prod p3) (θ₀, w) :=
        h1.prodMk p3.hasFDerivAt
      exact reassemble.hasFDerivAt.comp (θ₀, w) h2
    have hA_det : det3Param (A e1) (A e2) (A e3) = (1 / 16) * det2Linear L2 := by
      have hL20 : L2 (0, 0) = (0, 0) := map_zero L2
      have ha : A e1 = ((L2 (1, 0)).1, ((L2 (1, 0)).2, 0)) := by
        ext <;> simp [A, reassemble, r1, r2, r3, proj12, p1, p2, p3, e1]
      have hb : A e2 = ((L2 (0, 1)).1, ((L2 (0, 1)).2, 0)) := by
        ext <;> simp [A, reassemble, r1, r2, r3, proj12, p1, p2, p3, e2]
      have hc : A e3 = (0, (0, 1 / 16)) := by
        ext <;> simp [A, reassemble, r1, r2, r3, proj12, p1, p2, p3, e3, hL20]
      rw [ha, hb, hc]; dsimp [det3Param, det2Linear]; ring
    let M := fderiv ℝ frame6BetaBoxSheared (g_in (θ₀, w))
    have hM_fd : HasFDerivAt frame6BetaBoxSheared M (g_in (θ₀, w)) :=
      (hBox_sm.differentiable (by simp) (g_in (θ₀, w))).hasFDerivAt
    have hcomp_fd : HasFDerivAt (frame6BetaBoxSheared ∘ g_in) (M.comp A) (θ₀, w) :=
      hM_fd.comp (θ₀, w) hA_fd
    change 0 < det3Vec ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e1)
      ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e2) ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e3)
    rw [hev.fderiv_eq, hcomp_fd.fderiv, hDetMul M A, hA_det]
    exact mul_pos (by linarith) (hBox_det (g_in (θ₀, w)) hp0_mem)
  have hTS_det_Ico : ∀ θ₀ ∈ Set.Ico 0 (2 * Real.pi), ∀ w ∈ openDisk2 1,
      let L := fderiv ℝ (frame6TauSum τ₁) (θ₀, w)
      0 < det3Vec (L e1) (L e2) (L e3) := by
    intro θ₀ hθ₀ w hw
    have hdc := hDisk_coords w hw
    rcases eq_or_lt_of_le hθ₀.1 with rfl | hgt0
    · exact hSeam_det 0 1 1 (-3 / 4) 1 w hw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun s hs w' => by simpa using hSeam0 s hs w')
    · rcases lt_trichotomy θ₀ (Real.pi / 2) with hlt1 | rfl | hgt1
      · let g1_in : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
          (frame6Sigma1 p.1, (0 + (1 / 2) * p.2.1, (1 / 2) * p.2.2))
        have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w)] ((frame6Tau1Sheared τ₁) ∘ g1_in) := by
          apply Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_openDisk2).mem_nhds ⟨⟨hgt0, hlt1⟩, hw⟩)
          rintro ⟨θ', w'⟩ ⟨hθ', hw'⟩
          rw [hEval_Q1 θ' ⟨le_of_lt hθ'.1, by linarith [hθ'.2]⟩ (le_of_lt hθ'.2) w', hClamp_id w' hw']
          change _ = frame6Tau1Sheared τ₁ (frame6Sigma1 θ', (0 + (1 / 2) * w'.1, (1 / 2) * w'.2))
          rw [zero_add]
        have hd_s1 : HasDerivAt frame6Sigma1 (deriv frame6Sigma1 θ₀) θ₀ :=
          (hS1_sm.differentiable (by simp) θ₀).hasDerivAt
        obtain ⟨A, hA_fd, hA_det⟩ := hDiagFDeriv frame6Sigma1 θ₀ (deriv frame6Sigma1 θ₀) 0 (1 / 2) (1 / 2) w hd_s1
        let M := fderiv ℝ (frame6Tau1Sheared τ₁) (g1_in (θ₀, w))
        have hM_fd : HasFDerivAt (frame6Tau1Sheared τ₁) M (g1_in (θ₀, w)) :=
          (hTau1'.1.differentiable (by simp) (g1_in (θ₀, w))).hasFDerivAt
        have hcomp_fd : HasFDerivAt ((frame6Tau1Sheared τ₁) ∘ g1_in) (M.comp A) (θ₀, w) :=
          hM_fd.comp (θ₀, w) hA_fd
        change 0 < det3Vec ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e1)
          ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e2) ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e3)
        rw [hev.fderiv_eq, hcomp_fd.fderiv, hDetMul M A, hA_det]
        have hpos_sc : 0 < deriv frame6Sigma1 θ₀ * (1 / 2) * (1 / 2) := by
          have := hS1_pos θ₀ ⟨le_of_lt hgt0, le_of_lt hlt1⟩; linarith
        have hwh_mem : (0 + (1 / 2) * w.1, (1 / 2) * w.2) ∈ openDisk2 1 := by
          simpa using hdc.2.2.1
        exact mul_pos hpos_sc (hTau1'.2.2.2.2.1 (frame6Sigma1 θ₀) _ hwh_mem)
      · exact hSeam_det (Real.pi / 2) (-1) 1 (-3 / 4) 1 w hw
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun s hs w' => by simpa using hSeamPi2 s hs w')
      · rcases lt_trichotomy θ₀ Real.pi with hlt2 | rfl | hgt2
        · exact hStrip_det frame6Gamma1Sheared (Real.pi / 2) Real.pi hG1_sm
            (fun θ hθ w' => hEval_Q2 θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1 (le_of_lt hθ.2) w')
            θ₀ ⟨hgt1, hlt2⟩ w hw
            (hG1_imm θ₀ ⟨le_of_lt hgt1, le_of_lt hlt2⟩)
            (hSt1_det θ₀ ⟨le_of_lt hgt1, le_of_lt hlt2⟩ w.1 hdc.1)
            (hR2_box θ₀ ⟨hgt1, hlt2⟩ w hw).2.2.1
        · exact hSeam_det Real.pi (-1) (-1) (3 / 4) (-1) w hw
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (fun s hs w' => by convert hSeamPi s hs w' using 2; ext <;> ring)
        · rcases lt_trichotomy θ₀ (3 * Real.pi / 2) with hlt3 | rfl | hgt3
          · let g3_in : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
              (-frame6Sigma2 p.1, (1 / 4 + (1 / 16) * p.2.1, (-1 / 16) * p.2.2))
            have hev : frame6TauSum τ₁ =ᶠ[nhds (θ₀, w)] (frame6Tau2Sheared ∘ g3_in) := by
              apply Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_openDisk2).mem_nhds ⟨⟨hgt2, hlt3⟩, hw⟩)
              rintro ⟨θ', w'⟩ ⟨hθ', hw'⟩
              rw [hEval_Q3 θ' ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩ hθ'.1 (le_of_lt hθ'.2) w',
                hClamp_id w' hw']
              congr 1; ext <;> ring
            have hd_s2 : HasDerivAt (fun x => -frame6Sigma2 x) (-deriv frame6Sigma2 θ₀) θ₀ :=
              ((hS2_sm.differentiable (by simp) θ₀).hasDerivAt).neg
            obtain ⟨A, hA_fd, hA_det⟩ :=
              hDiagFDeriv (fun x => -frame6Sigma2 x) θ₀ (-deriv frame6Sigma2 θ₀)
                (1 / 4) (1 / 16) (-1 / 16) w hd_s2
            let M := fderiv ℝ frame6Tau2Sheared (g3_in (θ₀, w))
            have hM_fd : HasFDerivAt frame6Tau2Sheared M (g3_in (θ₀, w)) :=
              (hTau2'.1.differentiable (by simp) (g3_in (θ₀, w))).hasFDerivAt
            have hcomp_fd : HasFDerivAt (frame6Tau2Sheared ∘ g3_in) (M.comp A) (θ₀, w) :=
              hM_fd.comp (θ₀, w) hA_fd
            change 0 < det3Vec ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e1)
              ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e2) ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) e3)
            rw [hev.fderiv_eq, hcomp_fd.fderiv, hDetMul M A, hA_det]
            have hpos_sc : 0 < (-deriv frame6Sigma2 θ₀) * (1 / 16) * (-1 / 16) := by
              have := hS2_pos θ₀ ⟨le_of_lt hgt2, le_of_lt hlt3⟩; linarith
            have hwz_mem : (1 / 4 + (1 / 16) * w.1, (-1 / 16) * w.2) ∈ openDisk2 1 := by
              convert hdc.2.2.2 using 1; ext <;> ring
            exact mul_pos hpos_sc (hTau2'.2.2.2.2.1 (-frame6Sigma2 θ₀) _ hwz_mem)
          · exact hSeam_det (3 * Real.pi / 2) 1 (-1) (3 / 4) (-1) w hw
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (fun s hs w' => by convert hSeam3Pi2 s hs w' using 2; ext <;> ring)
          · exact hStrip_det frame6Gamma2Sheared (3 * Real.pi / 2) (2 * Real.pi) hG2_sm
              (fun θ hθ w' => hEval_Q4 θ ⟨by linarith [hθ.1], hθ.2⟩ hθ.1 w')
              θ₀ ⟨hgt3, hθ₀.2⟩ w hw
              (hG2_imm θ₀ ⟨le_of_lt hgt3, le_of_lt hθ₀.2⟩)
              (hSt2_det θ₀ ⟨le_of_lt hgt3, le_of_lt hθ₀.2⟩ w.1 hdc.1)
              (hR4_box θ₀ ⟨hgt3, hθ₀.2⟩ w hw).2.2.1
  have hTS_det : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
      let L := fderiv ℝ (frame6TauSum τ₁) (θ, w)
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    intro θ w hw
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ₀ : θ₀ ∈ Set.Ico 0 (2 * Real.pi) := by
      constructor
      · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        dsimp [θ₀, k]; linarith
      · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        dsimp [θ₀, k]; linarith
    let shift : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => p - ((k : ℝ) * (2 * Real.pi), (0, 0))
    have hshift_pt : shift (θ, w) = (θ₀, w) := by
      ext <;> simp [shift, θ₀]
    have heq_fn : frame6TauSum τ₁ = (frame6TauSum τ₁) ∘ shift := by
      funext ⟨θ', w'⟩
      change frame6TauSum τ₁ (θ', w') =
        frame6TauSum τ₁ (θ' - (k : ℝ) * (2 * Real.pi), (w'.1 - 0, w'.2 - 0))
      simp only [sub_zero]
      have h_add : θ' = (θ' - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
      conv_lhs => rw [h_add]
      exact hTS_per_int k (θ' - (k : ℝ) * (2 * Real.pi)) w'
    have hshift_fd : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) (θ, w) :=
      (hasFDerivAt_id (θ, w)).sub_const ((k : ℝ) * (2 * Real.pi), (0, 0))
    have hbase_fd : HasFDerivAt (frame6TauSum τ₁) (fderiv ℝ (frame6TauSum τ₁) (θ₀, w)) (θ₀, w) :=
      (hTS_sm.differentiable (by simp) (θ₀, w)).hasFDerivAt
    have hcomp_fd : HasFDerivAt ((frame6TauSum τ₁) ∘ shift)
        ((fderiv ℝ (frame6TauSum τ₁) (θ₀, w)).comp (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ)))) (θ, w) := by
      apply HasFDerivAt.comp (θ, w) _ hshift_fd
      rw [hshift_pt]; exact hbase_fd
    have hfd_eq : fderiv ℝ (frame6TauSum τ₁) (θ, w) = fderiv ℝ (frame6TauSum τ₁) (θ₀, w) := by
      conv_lhs => rw [heq_fn]
      rw [hcomp_fd.fderiv, ContinuousLinearMap.comp_id]
    dsimp only
    rw [hfd_eq]
    exact hTS_det_Ico θ₀ hθ₀ w hw
  
  have hCurveEq : frame6BSumCurve B_init = fun θ => frame6TauSum τ₁ (θ, (0, 0)) :=
    funext (fun θ => (hTS_core_fn θ).symm)
  have hB_sm : ContDiff ℝ (⊤ : ℕ∞) (frame6BSumCurve B_init) := by
    rw [hCurveEq]
    exact hTS_sm.comp (contDiff_id.prodMk contDiff_const)
  have hB_per : ∀ t, frame6BSumCurve B_init (t + 2 * Real.pi) = frame6BSumCurve B_init t := by
    intro t
    rw [← hTS_core_fn, ← hTS_core_fn]
    exact hTS_per t (0, 0)
  have hB_inj : Set.InjOn (frame6BSumCurve B_init) (Set.Ico 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    rw [← hTS_core_fn, ← hTS_core_fn] at hst
    exact congr_arg Prod.fst (hTS_inj ⟨hs, h00_mem⟩ ⟨ht, h00_mem⟩ hst)
  have hB_imm : ∀ t, deriv (frame6BSumCurve B_init) t ≠ 0 := by
    intro t h0
    have hd : DifferentiableAt ℝ (frame6TauSum τ₁) (t, (0, 0)) :=
      hTS_sm.differentiable (by simp) (t, (0, 0))
    have hc : HasDerivAt (fun θ : ℝ => (θ, ((0 : ℝ), (0 : ℝ)))) (1, (0, 0)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t ((0 : ℝ), (0 : ℝ)))
    have hderiv_eq : deriv (frame6BSumCurve B_init) t =
        (fderiv ℝ (frame6TauSum τ₁) (t, (0, 0))) (1, (0, 0)) := by
      rw [hCurveEq]
      exact (hd.hasFDerivAt.comp_hasDerivAt t hc).deriv
    rw [hderiv_eq] at h0
    have hdet_pos := hTS_det t (0, 0) h00_mem
    dsimp only at hdet_pos
    rw [h0] at hdet_pos
    have hdet_zero : det3Vec 0
        ((fderiv ℝ (frame6TauSum τ₁) (t, (0, 0))) (0, (1, 0)))
        ((fderiv ℝ (frame6TauSum τ₁) (t, (0, 0))) (0, (0, 1))) = 0 := by
      simp [det3Vec]
    linarith
  let B_sum : Knot := {
    curve := frame6BSumCurve B_init
    smooth := hB_sm
    periodic := hB_per
    injOn := hB_inj
    immersion := hB_imm
  }
  exact ⟨B_sum, rfl, hTS_sm, hTS_per, hTS_core_fn, hTS_inj, hTS_det, hTS_br⟩

