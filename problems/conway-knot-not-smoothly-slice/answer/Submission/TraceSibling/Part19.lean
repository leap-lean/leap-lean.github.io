import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part17
import Submission.TraceSibling.Part18

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem frame6_band_sum_self_framing_minus_two (hGauss : RBGGaussHomotopyInv)
    (hUpperZero : ∀ γ₁ γ₂ : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      DisjointUpperDiskBounds γ₁ γ₂ →
      gaussLinking γ₁ γ₂ = 0)
    (B_init R_in B_sum : Knot) (τ₁ : ℝ × (ℝ × ℝ) → R3)
    (hRin : IsInnerRLongitude R_in)
    (hLk : gaussLinking B_init.curve R_in.curve = 1)
    (hTau1 : IsFramedTube B_init 0 τ₁)
    (hDisj12 : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (frame6Tau2 '' Set.prod Set.univ (openDisk2 1)))
    (hBox_sm : ContDiff ℝ (⊤ : ℕ∞) frame6BetaBoxSheared)
    (hBox_inj : Set.InjOn frame6BetaBoxSheared openBandBox3)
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
    (hT1_slice : ∀ θ z₂ : ℝ, z₂ ∈ Set.Ioo (-1 : ℝ) 1 →
      frame6Tau1Sheared τ₁ (θ, (0, z₂)) = τ₁ (θ, (0, z₂)))
    (hT2_slice : ∀ φ z₂ : ℝ, frame6Tau2Sheared (φ, (1 / 4, z₂)) = frame6Tau2 (φ, (1 / 4, z₂)))
    (hS1_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Sigma1)
    (hS2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Sigma2)
    (hS1_pos : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 θ)
    (hS1_0 : frame6Sigma1 0 = frame6Delta1)
    (hS1_1 : frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1)
    (hS2_pos : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 θ)
    (hS2_0 : frame6Sigma2 Real.pi = frame6Delta2)
    (hS2_1 : frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2)
    (hG1_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Gamma1Sheared)
    (hG2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Gamma2Sheared)
    (hG1_0 : frame6Gamma1Sheared (Real.pi / 2) = (-1, -3 / 4))
    (hG1_1 : frame6Gamma1Sheared Real.pi = (-1, 3 / 4))
    (hG2_0 : frame6Gamma2Sheared (3 * Real.pi / 2) = (1, 3 / 4))
    (hG2_1 : frame6Gamma2Sheared (2 * Real.pi) = (1, -3 / 4))
    (hG1_mem : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      (frame6Gamma1Sheared θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
      (frame6Gamma1Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4))
    (hG2_mem : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      (frame6Gamma2Sheared θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
      (frame6Gamma2Sheared θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4))
    (hTS_sm : ContDiff ℝ (⊤ : ℕ∞) (frame6TauSum τ₁))
    (hTS_per : ∀ θ w, frame6TauSum τ₁ (θ + 2 * Real.pi, w) = frame6TauSum τ₁ (θ, w))
    (hTS_core : ∀ θ, frame6TauSum τ₁ (θ, (0, 0)) = B_sum.curve θ)
    (hTS_inj : Set.InjOn (frame6TauSum τ₁) (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)))
    (hTS_br : ∀ w ∈ openDisk2 1,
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
            ((frame6Gamma2Sheared θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)))) :
    gaussLinking B_sum.curve (fun θ => frame6TauSum τ₁ (θ, (1 / 2, 0))) = ((-2 : ℤ) : ℝ) :=
by
  
  
  
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hDel2_pos : (0 : ℝ) < frame6Delta2 := by unfold frame6Delta2; norm_num
  have hDel1_pos : (0 : ℝ) < frame6Delta1 := by unfold frame6Delta1 frame6Delta2; positivity
  obtain ⟨hTau1_sm, hTau1_per, hTau1_core, hTau1_inj, _, hTau1_lk⟩ := hTau1
  let e0 : R3 := BraidClosure.mkR3 1 0 0
  let e1 : R3 := BraidClosure.mkR3 0 1 0
  let e2 : R3 := BraidClosure.mkR3 0 0 1
  let mkR3CLM : ℝ × (ℝ × ℝ) →L[ℝ] R3 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight e0 +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight e1 +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight e2
  have h_mkR3 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z = mkR3CLM (x, (y, z)) := by
    intro x y z
    ext i
    fin_cases i <;> simp [mkR3CLM, e0, e1, e2, BraidClosure.mkR3]
  have hT2_sm : ContDiff ℝ (⊤ : ℕ∞) frame6Tau2 := by
    have heq : frame6Tau2 = fun p : ℝ × (ℝ × ℝ) =>
        mkR3CLM (((3 / 4 + (1 / 16) * p.2.2) * Real.cos p.1),
          ((3 / 4 + (1 / 16) * p.2.2) * Real.sin p.1, (3 / 16) * p.2.1)) := by
      funext p
      exact h_mkR3 _ _ _
    rw [heq]
    have h_rad : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => 3 / 4 + (1 / 16) * p.2.2) :=
      contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
    exact mkR3CLM.contDiff.comp
      ((h_rad.mul (Real.contDiff_cos.comp contDiff_fst)).prodMk
        ((h_rad.mul (Real.contDiff_sin.comp contDiff_fst)).prodMk
          (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))
  have hT2_per : ∀ φ w, frame6Tau2 (φ + 2 * Real.pi, w) = frame6Tau2 (φ, w) := by
    intro φ w
    simp [frame6Tau2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hModShift : ∀ (a s : ℝ),
      ∃ k : ℤ, s - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) := by
    intro a s
    let k : ℤ := Int.floor ((s - a) / (2 * Real.pi))
    refine ⟨k, ?_, ?_⟩
    · have hle := (le_div_iff₀ h2pi_pos).mp (Int.floor_le ((s - a) / (2 * Real.pi)))
      dsimp [k]; linarith
    · have hlt := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one ((s - a) / (2 * Real.pi)))
      dsimp [k]; linarith
  have hPerEval : ∀ {E : Type} (g : ℝ → E),
      (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
      ∀ (k : ℤ) (u : ℝ), g (u + (k : ℝ) * (2 * Real.pi)) = g u := by
    intro E g hg k u
    exact (Function.Periodic.int_mul hg k) u

  
  
  
  let bsKernel : (ℝ → R3) → (ℝ → R3) → ℝ → ℝ → ℝ := fun α β s t =>
    det3Vec (deriv α s) (deriv β t) (α s - β t) / ‖α s - β t‖ ^ 3
  have hDetCont : ∀ {X : Type} [TopologicalSpace X] (u v w : X → R3),
      Continuous u → Continuous v → Continuous w →
      Continuous (fun x => det3Vec (u x) (v x) (w x)) := by
    intro X _ u v w hu hv hw
    have hc : ∀ (f : X → R3) (j : Fin 3), Continuous f → Continuous (fun x => (f x) j) :=
      fun f j hf => (inscribedProjR3 j).continuous.comp hf
    unfold det3Vec
    exact (((hc u 0 hu).mul (((hc v 1 hv).mul (hc w 2 hw)).sub ((hc v 2 hv).mul (hc w 1 hw)))).sub
      ((hc u 1 hu).mul (((hc v 0 hv).mul (hc w 2 hw)).sub ((hc v 2 hv).mul (hc w 0 hw))))).add
      ((hc u 2 hu).mul (((hc v 0 hv).mul (hc w 1 hw)).sub ((hc v 1 hv).mul (hc w 0 hw))))
  have hKernelContOn : ∀ {X : Type} [TopologicalSpace X] (α β : ℝ → R3) (φ : X → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) β → Continuous φ →
      (∀ x : X, ∀ t : ℝ, α (φ x) ≠ β t) →
      Continuous (Function.uncurry (fun (x : X) (t : ℝ) => bsKernel α β (φ x) t)) := by
    intro X _ α β φ hα hβ hφ hDisj
    have hdα : Continuous (fun p : X × ℝ => deriv α (φ p.1)) :=
      (hα.continuous_deriv (by simp)).comp (hφ.comp continuous_fst)
    have hdβ : Continuous (fun p : X × ℝ => deriv β p.2) :=
      (hβ.continuous_deriv (by simp)).comp continuous_snd
    have hdiff : Continuous (fun p : X × ℝ => α (φ p.1) - β p.2) :=
      (hα.continuous.comp (hφ.comp continuous_fst)).sub (hβ.continuous.comp continuous_snd)
    have hnum : Continuous (fun p : X × ℝ =>
        det3Vec (deriv α (φ p.1)) (deriv β p.2) (α (φ p.1) - β p.2)) :=
      hDetCont _ _ _ hdα hdβ hdiff
    have hden : Continuous (fun p : X × ℝ => ‖α (φ p.1) - β p.2‖ ^ 3) :=
      (hdiff.norm).pow 3
    exact hnum.div hden (fun p =>
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hDisj p.1 p.2))))
  have hDerivPer : ∀ (β : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) β →
      (∀ u : ℝ, β (u + 2 * Real.pi) = β u) →
      ∀ u : ℝ, deriv β (u + 2 * Real.pi) = deriv β u := by
    intro β hβ hper u
    have hd1 := (hβ.differentiable (by simp) (u + 2 * Real.pi)).hasDerivAt.scomp u
      ((hasDerivAt_id u).add_const (2 * Real.pi))
    rw [one_smul] at hd1
    have heq : (β ∘ fun x : ℝ => id x + 2 * Real.pi) = β := funext hper
    rw [heq] at hd1
    exact hd1.unique (hβ.differentiable (by simp) u).hasDerivAt
  have hSymm : ∀ (α β : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) β →
      (∀ s t : ℝ, α s ≠ β t) →
      gaussLinking α β = gaussLinking β α := by
    intro α β hα hβ hDisj
    have hK_symm : ∀ s t : ℝ, bsKernel β α t s = bsKernel α β s t := by
      intro s t
      have hdet : ∀ u v w : R3, det3Vec v u (-w) = det3Vec u v w := by
        intro u v w; unfold det3Vec; simp; ring
      have hsub : β t - α s = -(α s - β t) := (neg_sub (α s) (β t)).symm
      dsimp only [bsKernel]
      rw [hsub, hdet, norm_neg]
    have hK_cont : Continuous (Function.uncurry (bsKernel α β)) :=
      hKernelContOn α β id hα hβ continuous_id hDisj
    unfold gaussLinking
    congr 1
    have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt h2pi_pos
    have h_swap :
        intervalIntegral (fun s => intervalIntegral (fun t => bsKernel α β s t) 0 (2 * Real.pi)
          MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (fun t => intervalIntegral (fun s => bsKernel α β s t) 0 (2 * Real.pi)
          MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume := by
      simp only [intervalIntegral.integral_of_le h2pi_le]
      apply MeasureTheory.integral_integral_swap
      have h_int_Icc : MeasureTheory.IntegrableOn (Function.uncurry (bsKernel α β))
          (Set.Icc ((0 : ℝ), (0 : ℝ)) (2 * Real.pi, 2 * Real.pi)) MeasureTheory.volume :=
        hK_cont.integrableOn_Icc
      rw [← Set.Icc_prod_Icc, MeasureTheory.Measure.volume_eq_prod] at h_int_Icc
      have h_sub : Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
          Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
      have h_int_Ioc := h_int_Icc.mono_set h_sub
      rwa [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict] at h_int_Ioc
    change intervalIntegral (fun s => intervalIntegral (fun t => bsKernel α β s t) 0 (2 * Real.pi)
        MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume =
      intervalIntegral (fun t => intervalIntegral (fun s => bsKernel β α t s) 0 (2 * Real.pi)
        MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume
    rw [h_swap]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    exact intervalIntegral.integral_congr (fun s _ => (hK_symm s t).symm)
  have hRev : ∀ (α β : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) β →
      (∀ t : ℝ, β (t + 2 * Real.pi) = β t) →
      (∀ s t : ℝ, α s ≠ β t) →
      gaussLinking α (fun t => β (-t)) = -gaussLinking α β := by
    intro α β hα hβ hβ_per hDisj
    have hd_rev : ∀ t : ℝ, deriv (fun u => β (-u)) t = -deriv β (-t) := by
      intro t
      have hd : HasDerivAt (fun u : ℝ => β (-u)) ((-1 : ℝ) • deriv β (-t)) t :=
        (hβ.differentiable (by simp) (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
      rw [neg_one_smul] at hd
      exact hd.deriv
    have hd_per : ∀ u : ℝ, deriv β (u + 2 * Real.pi) = deriv β u := hDerivPer β hβ hβ_per
    have hdet_neg : ∀ u v w : R3, det3Vec u (-v) w = -det3Vec u v w := by
      intro u v w; unfold det3Vec; simp; ring
    have hInner : ∀ s : ℝ,
        intervalIntegral (fun t => bsKernel α (fun u => β (-u)) s t) 0 (2 * Real.pi)
          MeasureTheory.volume =
        -intervalIntegral (fun u => bsKernel α β s u) 0 (2 * Real.pi) MeasureTheory.volume := by
      intro s
      have hcongr : ∀ t : ℝ, bsKernel α (fun u => β (-u)) s t = -(bsKernel α β s (-t)) := by
        intro t
        dsimp only [bsKernel]
        rw [hd_rev t, hdet_neg, neg_div]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero]
      congr 1
      have hg_per : Function.Periodic (fun u => bsKernel α β s u) (2 * Real.pi) := by
        intro u
        dsimp only [bsKernel]
        rw [hβ_per u, hd_per u]
      have hshift := hg_per.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      simpa using hshift
    unfold gaussLinking
    change (1 / (4 * Real.pi)) *
        intervalIntegral (fun s => intervalIntegral (fun t => bsKernel α (fun u => β (-u)) s t)
          0 (2 * Real.pi) MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume =
      -((1 / (4 * Real.pi)) *
        intervalIntegral (fun s => intervalIntegral (fun u => bsKernel α β s u)
          0 (2 * Real.pi) MeasureTheory.volume) 0 (2 * Real.pi) MeasureTheory.volume)
    simp_rw [hInner]
    rw [intervalIntegral.integral_neg, mul_neg]
  have hHoriz : ∀ (α β : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) β →
      (∃ z₀ : ℝ, (∀ s : ℝ, (α s) 2 = z₀) ∧ (∀ t : ℝ, (β t) 2 = z₀)) →
      gaussLinking α β = 0 := by
    rintro α β hα hβ ⟨z₀, hzα, hzβ⟩
    have hd2_zero : ∀ (γ : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) γ → (∀ u : ℝ, (γ u) 2 = z₀) →
        ∀ u : ℝ, (deriv γ u) 2 = 0 := by
      intro γ hγ hz u
      have hd1 : HasDerivAt (fun x => inscribedProjR3 2 (γ x))
          (inscribedProjR3 2 (deriv γ u)) u :=
        (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt u (hγ.differentiable (by simp) u).hasDerivAt
      have heq : (fun x => inscribedProjR3 2 (γ x)) = fun _ => z₀ := funext hz
      rw [heq] at hd1
      exact hd1.unique (hasDerivAt_const u z₀)
    have hK0 : ∀ s t : ℝ,
        det3Vec (deriv α s) (deriv β t) (α s - β t) / ‖α s - β t‖ ^ 3 = 0 := by
      intro s t
      have ha2 : (deriv α s) 2 = 0 := hd2_zero α hα hzα s
      have hb2 : (deriv β t) 2 = 0 := hd2_zero β hβ hzβ t
      have hsub2 : (α s - β t) 2 = 0 := by
        change inscribedProjR3 2 (α s - β t) = 0
        rw [map_sub]
        change (α s) 2 - (β t) 2 = 0
        rw [hzα s, hzβ t, sub_self]
      have hdet0 : det3Vec (deriv α s) (deriv β t) (α s - β t) = 0 := by
        unfold det3Vec
        rw [ha2, hb2, hsub2]
        ring
      rw [hdet0, zero_div]
    unfold gaussLinking
    simp [hK0]

  
  
  
  have hLiftDisk : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E),
      ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
      (∀ q : ℝ × ℝ, ∃ θ : ℝ, liftCircle g (BraidClosure.mkR3 q.1 q.2 0) = g θ) ∧
      (∀ θ : ℝ, liftCircle g (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = g θ) ∧
      (∀ q₀ : ℝ × ℝ, q₀ ≠ (0, 0) →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => liftCircle g (BraidClosure.mkR3 q.1 q.2 0)) q₀) := by
    intro E _ _ g hg_sm hg_per
    have h_mk0 : ∀ x y : ℝ, (BraidClosure.mkR3 x y 0) 0 = x := fun x y => by
      simp [BraidClosure.mkR3]
    have h_mk1 : ∀ x y : ℝ, (BraidClosure.mkR3 x y 0) 1 = y := fun x y => by
      simp [BraidClosure.mkR3]
    have h_rho : ∀ x y : ℝ, torusRho (BraidClosure.mkR3 x y 0) = Real.sqrt (x ^ 2 + y ^ 2) := by
      intro x y; unfold torusRho; rw [h_mk0, h_mk1]
    refine ⟨?_, ?_, ?_⟩
    · intro q
      unfold liftCircle
      split_ifs <;> exact ⟨_, rfl⟩
    · intro θ
      obtain ⟨k, hk_lo, hk_hi⟩ := hModShift (-(Real.pi / 2)) θ
      set θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ_eq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
      have hcos_eq : Real.cos θ = Real.cos θ₀ := by
        rw [hθ_eq]; exact (Real.cos_periodic.int_mul k) θ₀
      have hsin_eq : Real.sin θ = Real.sin θ₀ := by
        rw [hθ_eq]; exact (Real.sin_periodic.int_mul k) θ₀
      have hg_eq : g θ = g θ₀ := by
        rw [hθ_eq]; exact (Function.Periodic.int_mul hg_per k) θ₀
      rw [hcos_eq, hsin_eq, hg_eq]
      unfold liftCircle
      rw [h_mk0, h_mk1, h_rho, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      by_cases hIcc : θ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
      · have hcos_nn : 0 ≤ Real.cos θ₀ := Real.cos_nonneg_of_mem_Icc hIcc
        rw [if_pos hcos_nn]
        rcases eq_or_lt_of_le hIcc.1 with h_eq_lo | h_gt_lo
        · rw [← h_eq_lo, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
          have : (-1 : ℝ) / (1 + 0) = -1 := by norm_num
          rw [this, Real.arctan_neg, Real.arctan_one]
          ring_nf
        · rcases eq_or_lt_of_le hIcc.2 with h_eq_hi | h_lt_hi
          · rw [h_eq_hi, Real.cos_pi_div_two, Real.sin_pi_div_two]
            have : (1 : ℝ) / (1 + 0) = 1 := by norm_num
            rw [this, Real.arctan_one]
            ring_nf
          · have h_half_lo : -(Real.pi / 2) < θ₀ / 2 := by linarith
            have h_half_hi : θ₀ / 2 < Real.pi / 2 := by linarith
            have hcos_half : 0 < Real.cos (θ₀ / 2) :=
              Real.cos_pos_of_mem_Ioo ⟨h_half_lo, h_half_hi⟩
            have h_arg : Real.sin θ₀ / (1 + Real.cos θ₀) = Real.tan (θ₀ / 2) := by
              have h_sin : Real.sin θ₀ = 2 * Real.sin (θ₀ / 2) * Real.cos (θ₀ / 2) := by
                have h2 : θ₀ = 2 * (θ₀ / 2) := by ring
                conv_lhs => rw [h2]
                exact Real.sin_two_mul (θ₀ / 2)
              have h_cos : 1 + Real.cos θ₀ = 2 * Real.cos (θ₀ / 2) ^ 2 := by
                have h2 : θ₀ = 2 * (θ₀ / 2) := by ring
                conv_lhs => rw [h2]
                linarith [Real.cos_two_mul (θ₀ / 2)]
              rw [h_sin, h_cos, Real.tan_eq_sin_div_cos]
              have hne : Real.cos (θ₀ / 2) ≠ 0 := ne_of_gt hcos_half
              field_simp [hne]
            rw [h_arg, Real.arctan_tan h_half_lo h_half_hi]
            ring_nf
      · have h_gt_pi2 : Real.pi / 2 < θ₀ := by
          by_contra hle
          push_neg at hle
          exact hIcc ⟨hk_lo, hle⟩
        have h_lt_3pi2 : θ₀ < Real.pi + Real.pi / 2 := by linarith [hk_hi]
        have hcos_neg : Real.cos θ₀ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h_gt_pi2 h_lt_3pi2
        rw [if_neg (not_le.mpr hcos_neg)]
        let α : ℝ := Real.pi / 2 - θ₀ / 2
        have hα_lo : -(Real.pi / 2) < α := by dsimp [α]; linarith
        have hα_hi : α < Real.pi / 2 := by dsimp [α]; linarith
        have hcos_α : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨hα_lo, hα_hi⟩
        have h_arg : Real.sin θ₀ / (1 - Real.cos θ₀) = Real.tan α := by
          have h_sin : Real.sin θ₀ = 2 * Real.cos α * Real.sin α := by
            have h2 : θ₀ = 2 * (Real.pi / 2 - α) := by dsimp [α]; ring
            calc Real.sin θ₀ = Real.sin (2 * (Real.pi / 2 - α)) := by rw [h2]
              _ = 2 * Real.sin (Real.pi / 2 - α) * Real.cos (Real.pi / 2 - α) :=
                Real.sin_two_mul (Real.pi / 2 - α)
              _ = 2 * Real.cos α * Real.sin α :=
                congr_arg₂ (fun x y => 2 * x * y)
                  (Real.sin_pi_div_two_sub α) (Real.cos_pi_div_two_sub α)
          have h_cos : 1 - Real.cos θ₀ = 2 * Real.cos α ^ 2 := by
            have h2 : θ₀ = 2 * (Real.pi / 2 - α) := by dsimp [α]; ring
            have hc : Real.cos θ₀ = 2 * Real.sin α ^ 2 - 1 := by
              conv_lhs => rw [h2, Real.cos_two_mul, Real.cos_pi_div_two_sub]
            nlinarith [hc, Real.sin_sq_add_cos_sq α]
          rw [h_sin, h_cos, Real.tan_eq_sin_div_cos]
          have hne : Real.cos α ≠ 0 := ne_of_gt hcos_α
          field_simp [hne]
        rw [h_arg, Real.arctan_tan hα_lo hα_hi]
        have h_fin : Real.pi - 2 * α = θ₀ := by dsimp [α]; ring
        rw [h_fin]
    · intro q₀ hq₀
      have hsq_pos : 0 < q₀.1 ^ 2 + q₀.2 ^ 2 := by
        by_contra hle
        push_neg at hle
        have h1 : q₀.1 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
        have h2 : q₀.2 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
        exact hq₀ (Prod.ext h1 h2)
      have hrho_sm : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) q₀ :=
        ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt (ne_of_gt hsq_pos)
      by_cases hq1_neg : q₀.1 < 0
      · let U_west : Set (ℝ × ℝ) := {q | q.1 < 0}
        have hU_open : IsOpen U_west := isOpen_lt continuous_fst continuous_const
        have h_eq : (fun q : ℝ × ℝ => liftCircle g (BraidClosure.mkR3 q.1 q.2 0)) =ᶠ[nhds q₀]
            (fun q : ℝ × ℝ =>
              g (Real.pi - 2 * Real.arctan (q.2 / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - q.1)))) := by
          filter_upwards [hU_open.mem_nhds hq1_neg] with q hq
          unfold liftCircle
          rw [h_mk0, h_mk1, h_rho, if_neg (not_le.mpr hq)]
        have hden_ne : Real.sqrt (q₀.1 ^ 2 + q₀.2 ^ 2) - q₀.1 ≠ 0 := by
          have := Real.sqrt_nonneg (q₀.1 ^ 2 + q₀.2 ^ 2)
          linarith
        have h_chart : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : ℝ × ℝ =>
              g (Real.pi - 2 * Real.arctan (q.2 / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - q.1)))) q₀ := by
          have h_rat : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun q : ℝ × ℝ => q.2 / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - q.1)) q₀ :=
            contDiffAt_snd.div (hrho_sm.sub contDiffAt_fst) hden_ne
          exact hg_sm.contDiffAt.comp q₀
            (contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp q₀ h_rat)))
        exact h_chart.congr_of_eventuallyEq h_eq
      · push_neg at hq1_neg
        let U_east : Set (ℝ × ℝ) := {q | 0 < q.1} ∪ {q | q.2 ≠ 0}
        have hU_open : IsOpen U_east :=
          (isOpen_lt continuous_const continuous_fst).union
            (isOpen_ne_fun continuous_snd continuous_const)
        have hq₀_mem : q₀ ∈ U_east := by
          rcases eq_or_lt_of_le hq1_neg with h10 | h1pos
          · right
            intro h20
            exact hq₀ (Prod.ext h10.symm h20)
          · exact Or.inl h1pos
        have hden_pos : ∀ q ∈ U_east, 0 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) + q.1 := by
          intro q hq
          have hsr_nn := Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)
          rcases hq with hpos | hne2
          · change 0 < q.1 at hpos; linarith
          · change q.2 ≠ 0 at hne2
            have hsq2 : 0 < q.2 ^ 2 := sq_pos_of_ne_zero hne2
            have hsq_eq : (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
              Real.sq_sqrt (by positivity)
            by_cases h1nn : 0 ≤ q.1
            · nlinarith
            · push_neg at h1nn
              nlinarith
        have h_eq : (fun q : ℝ × ℝ => liftCircle g (BraidClosure.mkR3 q.1 q.2 0)) =ᶠ[nhds q₀]
            (fun q : ℝ × ℝ =>
              g (2 * Real.arctan (q.2 / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) + q.1)))) := by
          filter_upwards [hU_open.mem_nhds hq₀_mem] with q hq
          unfold liftCircle
          rw [h_mk0, h_mk1, h_rho]
          by_cases hq1 : 0 ≤ q.1
          · rw [if_pos hq1]
          · rw [if_neg hq1]
            push_neg at hq1
            have hq2_ne : q.2 ≠ 0 := by
              rcases hq with hpos | hne2
              · change 0 < q.1 at hpos; exfalso; linarith
              · exact hne2
            set r : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
            have hr_plus : 0 < r + q.1 := hden_pos q hq
            have hr_minus : 0 < r - q.1 := by
              have := Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)
              dsimp [r]; linarith
            have hr_prod : (r + q.1) * (r - q.1) = q.2 ^ 2 := by
              have hsq : r ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
              nlinarith
            have h_inv : q.2 / (r - q.1) = (q.2 / (r + q.1))⁻¹ := by
              rw [inv_div]
              have hp1 : r - q.1 ≠ 0 := ne_of_gt hr_minus
              field_simp [hp1, hq2_ne]
              linarith [hr_prod]
            rw [h_inv]
            rcases lt_trichotomy q.2 0 with h2neg | h2zero | h2pos
            · have hx_neg : q.2 / (r + q.1) < 0 := div_neg_of_neg_of_pos h2neg hr_plus
              rw [Real.arctan_inv_of_neg hx_neg]
              have h_ang : Real.pi - 2 * (-(Real.pi / 2) - Real.arctan (q.2 / (r + q.1))) =
                  2 * Real.arctan (q.2 / (r + q.1)) + 2 * Real.pi := by ring
              rw [h_ang, hg_per]
            · exact False.elim (hq2_ne h2zero)
            · have hx_pos : 0 < q.2 / (r + q.1) := div_pos h2pos hr_plus
              rw [Real.arctan_inv_of_pos hx_pos]
              have h_ang : Real.pi - 2 * (Real.pi / 2 - Real.arctan (q.2 / (r + q.1))) =
                  2 * Real.arctan (q.2 / (r + q.1)) := by ring
              rw [h_ang]
        have h_chart : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : ℝ × ℝ =>
              g (2 * Real.arctan (q.2 / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) + q.1)))) q₀ := by
          have h_rat : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun q : ℝ × ℝ => q.2 / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) + q.1)) q₀ :=
            contDiffAt_snd.div (hrho_sm.add contDiffAt_fst) (ne_of_gt (hden_pos q₀ hq₀_mem))
          exact hg_sm.contDiffAt.comp q₀
            (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp q₀ h_rat))
        exact h_chart.congr_of_eventuallyEq h_eq

  let subBox : ℝ → ℝ → Set (ℝ × (ℝ × ℝ)) := fun z_a z_b =>
    Set.prod (Set.Ioo (-9 / 8 : ℝ) (9 / 8))
      (Set.prod (Set.Ioo (-7 / 8 : ℝ) (7 / 8)) (Set.Ioo z_a z_b))
  have hSubBoxZero : ∀ (z_a z_b : ℝ), z_a < z_b →
      ∀ (p_B : ℝ → ℝ × (ℝ × ℝ)),
        ContDiff ℝ (⊤ : ℕ∞) p_B →
        (∀ θ : ℝ, p_B (θ + 2 * Real.pi) = p_B θ) →
        (∀ θ : ℝ, p_B θ ∈ subBox z_a z_b) →
        ∀ (γ_out : ℝ → R3),
          ContDiff ℝ (⊤ : ℕ∞) γ_out →
          (∀ θ : ℝ, γ_out (θ + 2 * Real.pi) = γ_out θ) →
          (∀ θ : ℝ, γ_out θ ∉ frame6BetaBoxSheared '' subBox z_a z_b) →
          gaussLinking (fun θ => frame6BetaBoxSheared (p_B θ)) γ_out = 0 := by
    intro z_a z_b hzab p_B hp_sm hp_per hp_mem γ_out hγ_sm hγ_per hγ_disj
    obtain ⟨hp_rng, hp_cir, hp_cd⟩ := hLiftDisk p_B hp_sm hp_per
    obtain ⟨hγ_rng, hγ_cir, hγ_cd⟩ := hLiftDisk γ_out hγ_sm hγ_per
    let μ : ℝ × ℝ → ℝ := fun q => Real.smoothTransition (2 * (q.1 ^ 2 + q.2 ^ 2) - 1)
    have hμ_sm : ContDiff ℝ (⊤ : ℕ∞) μ :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).sub contDiff_const)
    have hμ_nn : ∀ q : ℝ × ℝ, 0 ≤ μ q := fun q => Real.smoothTransition.nonneg _
    have hμ_le1 : ∀ q : ℝ × ℝ, μ q ≤ 1 := fun q => Real.smoothTransition.le_one _
    let B_in : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < 1 / 2}
    have hBin_open : IsOpen B_in :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hμ_in : ∀ q ∈ B_in, μ q = 0 := by
      intro q hq
      change Real.smoothTransition (2 * (q.1 ^ 2 + q.2 ^ 2) - 1) = 0
      apply Real.smoothTransition.zero_of_nonpos
      change q.1 ^ 2 + q.2 ^ 2 < 1 / 2 at hq
      linarith
    have hμ_cir : ∀ θ : ℝ, μ (Real.cos θ, Real.sin θ) = 1 := by
      intro θ
      change Real.smoothTransition (2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 1) = 1
      apply Real.smoothTransition.one_of_one_le
      rw [Real.cos_sq_add_sin_sq]
      norm_num
    let p_c : ℝ × (ℝ × ℝ) := (0, (0, (z_a + z_b) / 2))
    let P_disk : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q =>
      (1 - μ q) • p_c + μ q • liftCircle p_B (BraidClosure.mkR3 q.1 q.2 0)
    have hP_sm : ContDiff ℝ (⊤ : ℕ∞) P_disk := by
      rw [contDiff_iff_contDiffAt]
      intro q₀
      by_cases hq₀ : q₀ ∈ B_in
      · have heq : P_disk =ᶠ[nhds q₀] fun _ => p_c := by
          filter_upwards [hBin_open.mem_nhds hq₀] with q hq
          dsimp [P_disk]
          rw [hμ_in q hq, sub_zero, one_smul, zero_smul, add_zero]
        exact contDiffAt_const.congr_of_eventuallyEq heq
      · have hne : q₀ ≠ (0, 0) := by
          rintro rfl
          apply hq₀
          change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 / 2
          norm_num
        exact ((contDiffAt_const.sub hμ_sm.contDiffAt).smul contDiffAt_const).add
          (hμ_sm.contDiffAt.smul (hp_cd q₀ hne))
    have hP_mem : ∀ q : ℝ × ℝ, P_disk q ∈ subBox z_a z_b := by
      intro q
      obtain ⟨θ_q, hθ_q⟩ := hp_rng q
      have hm := hp_mem θ_q
      have h0 : 0 ≤ μ q := hμ_nn q
      have h1 : μ q ≤ 1 := hμ_le1 q
      dsimp only [P_disk, p_c, subBox] at hm ⊢
      rw [hθ_q]
      rcases hm with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change -9 / 8 < (1 - μ q) * 0 + μ q * (p_B θ_q).1; nlinarith
      · change (1 - μ q) * 0 + μ q * (p_B θ_q).1 < 9 / 8; nlinarith
      · change -7 / 8 < (1 - μ q) * 0 + μ q * (p_B θ_q).2.1; nlinarith
      · change (1 - μ q) * 0 + μ q * (p_B θ_q).2.1 < 7 / 8; nlinarith
      · change z_a < (1 - μ q) * ((z_a + z_b) / 2) + μ q * (p_B θ_q).2.2; nlinarith
      · change (1 - μ q) * ((z_a + z_b) / 2) + μ q * (p_B θ_q).2.2 < z_b; nlinarith
    let E₁ : ℝ × ℝ → R3 × ℝ := fun q => (frame6BetaBoxSheared (P_disk q), 0)
    let E₂ : ℝ × ℝ → R3 × ℝ := fun q =>
      (μ q • liftCircle γ_out (BraidClosure.mkR3 q.1 q.2 0), 1 - μ q)
    have hE₁_sm : ContDiff ℝ (⊤ : ℕ∞) E₁ :=
      (hBox_sm.comp hP_sm).prodMk contDiff_const
    have hE₂_sm : ContDiff ℝ (⊤ : ℕ∞) E₂ := by
      refine (contDiff_iff_contDiffAt.mpr ?_).prodMk (contDiff_const.sub hμ_sm)
      intro q₀
      by_cases hq₀ : q₀ ∈ B_in
      · have heq : (fun q : ℝ × ℝ => μ q • liftCircle γ_out (BraidClosure.mkR3 q.1 q.2 0)) =ᶠ[nhds q₀]
            fun _ => (0 : R3) := by
          filter_upwards [hBin_open.mem_nhds hq₀] with q hq
          rw [hμ_in q hq, zero_smul]
        exact contDiffAt_const.congr_of_eventuallyEq heq
      · have hne : q₀ ≠ (0, 0) := by
          rintro rfl
          apply hq₀
          change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 / 2
          norm_num
        exact hμ_sm.contDiffAt.smul (hγ_cd q₀ hne)
    apply hUpperZero _ _ (hBox_sm.comp hp_sm) (fun θ => by simp [hp_per θ]) hγ_sm hγ_per
    refine ⟨E₁, E₂, hE₁_sm, hE₂_sm, ?_, ?_, ?_, ?_, ?_⟩
    · intro p _ q _ heq
      have h2 : (0 : ℝ) = 1 - μ q := congr_arg Prod.snd heq
      have hμ1 : μ q = 1 := by linarith
      have h1 : frame6BetaBoxSheared (P_disk p) =
          μ q • liftCircle γ_out (BraidClosure.mkR3 q.1 q.2 0) := congr_arg Prod.fst heq
      rw [hμ1, one_smul] at h1
      obtain ⟨θ_q, hθ_q⟩ := hγ_rng q
      rw [hθ_q] at h1
      exact hγ_disj θ_q ⟨P_disk p, hP_mem p, h1⟩
    · intro _ _; exact le_rfl
    · intro q _; exact sub_nonneg.mpr (hμ_le1 q)
    · intro θ
      dsimp [E₁, P_disk]
      rw [hμ_cir θ, sub_self, zero_smul, one_smul, zero_add, hp_cir θ]
    · intro θ
      dsimp [E₂]
      rw [hμ_cir θ, one_smul, sub_self, hγ_cir θ]

  
  
  
  let brStep : ℝ → ℝ := fun t => symmStep (2 * t - 1 / 2)
  have hSymmStep_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hBrStep_sm : ContDiff ℝ (⊤ : ℕ∞) brStep :=
    hSymmStep_sm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hBrStep_0 : ∀ t : ℝ, t ≤ 1 / 4 → brStep t = 0 := by
    intro t ht
    dsimp [brStep, symmStep]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hBrStep_1 : ∀ t : ℝ, 3 / 4 ≤ t → brStep t = 1 := by
    intro t ht
    dsimp [brStep, symmStep]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hBrStep_mem : ∀ t : ℝ, brStep t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    dsimp [brStep, symmStep]
    have h1 := Real.smoothTransition.nonneg (2 * t - 1 / 2)
    have h2 := Real.smoothTransition.le_one (2 * t - 1 / 2)
    have h3 := Real.smoothTransition.nonneg (1 - (2 * t - 1 / 2))
    have h4 := Real.smoothTransition.le_one (1 - (2 * t - 1 / 2))
    exact ⟨by linarith, by linarith⟩
  have hBrStep_surj : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), brStep x = y := by
    intro y hy
    have hsub : Set.Icc (brStep (1 / 4)) (brStep (3 / 4)) ⊆ brStep '' Set.Icc (1 / 4 : ℝ) (3 / 4) :=
      intermediate_value_Icc (by norm_num) hBrStep_sm.continuous.continuousOn
    rw [hBrStep_0 (1 / 4) le_rfl, hBrStep_1 (3 / 4) le_rfl] at hsub
    exact hsub hy

  obtain ⟨br2D, hBr_sm, hBr_per, hBr_mem, hBr_q0, hBr_q1, hBr_q2, hBr_q3⟩ :
      ∃ br2D : ℝ → ℝ × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) br2D ∧
        (∀ θ : ℝ, br2D (θ + 2 * Real.pi) = br2D θ) ∧
        (∀ θ : ℝ, (br2D θ).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (br2D θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
        (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
          br2D θ = (1 - 2 * brStep (θ / (Real.pi / 2)), -3 / 4)) ∧
        (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
          br2D θ = frame6Gamma1Sheared
            (Real.pi / 2 + (Real.pi / 2) * brStep ((θ - Real.pi / 2) / (Real.pi / 2)))) ∧
        (∀ θ ∈ Set.Ioo Real.pi (3 * Real.pi / 2),
          br2D θ = (-1 + 2 * brStep ((θ - Real.pi) / (Real.pi / 2)), 3 / 4)) ∧
        (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
          br2D θ = frame6Gamma2Sheared
            (3 * Real.pi / 2 + (Real.pi / 2) * brStep ((θ - 3 * Real.pi / 2) / (Real.pi / 2)))) := by
    let uOf : ℝ → ℝ := fun θ => θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)
    let rawBr : ℝ → ℝ × ℝ := fun θ =>
      let u := uOf θ
      if u ≤ Real.pi / 2 then
        (1 - 2 * brStep (u / (Real.pi / 2)), -3 / 4)
      else if u ≤ Real.pi then
        frame6Gamma1Sheared
          (Real.pi / 2 + (Real.pi / 2) * brStep ((u - Real.pi / 2) / (Real.pi / 2)))
      else if u ≤ 3 * Real.pi / 2 then
        (-1 + 2 * brStep ((u - Real.pi) / (Real.pi / 2)), 3 / 4)
      else
        frame6Gamma2Sheared
          (3 * Real.pi / 2 + (Real.pi / 2) * brStep ((u - 3 * Real.pi / 2) / (Real.pi / 2)))
    have hu_per : ∀ θ : ℝ, uOf (θ + 2 * Real.pi) = uOf θ := by
      intro θ
      dsimp [uOf]
      have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        have hne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
        field_simp [hne]
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    have hraw_per : ∀ θ : ℝ, rawBr (θ + 2 * Real.pi) = rawBr θ := by
      intro θ; dsimp only [rawBr]; rw [hu_per θ]
    have hu_Ico : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), uOf θ = θ := by
      intro θ hθ
      have hfl : Int.floor (θ / (2 * Real.pi)) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simp [div_nonneg hθ.1 (le_of_lt h2pi_pos)],
          by simpa using (div_lt_one h2pi_pos).mpr hθ.2⟩
      dsimp [uOf]
      rw [hfl]
      simp
    have hu_bounds : ∀ θ : ℝ, uOf θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro θ
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        dsimp [uOf]; linarith
      · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        dsimp [uOf]; linarith
    have h_q0 : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        rawBr θ = (1 - 2 * brStep (θ / (Real.pi / 2)), -3 / 4) := by
      intro θ hθ
      dsimp only [rawBr]
      rw [hu_Ico θ ⟨le_of_lt hθ.1, by linarith [hθ.2]⟩, if_pos (le_of_lt hθ.2)]
    have h_q1 : ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        rawBr θ = frame6Gamma1Sheared
          (Real.pi / 2 + (Real.pi / 2) * brStep ((θ - Real.pi / 2) / (Real.pi / 2))) := by
      intro θ hθ
      dsimp only [rawBr]
      rw [hu_Ico θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
        if_neg (not_le.mpr hθ.1), if_pos (le_of_lt hθ.2)]
    have h_q2 : ∀ θ ∈ Set.Ioo Real.pi (3 * Real.pi / 2),
        rawBr θ = (-1 + 2 * brStep ((θ - Real.pi) / (Real.pi / 2)), 3 / 4) := by
      intro θ hθ
      dsimp only [rawBr]
      rw [hu_Ico θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
        if_neg (not_le.mpr (by linarith [hθ.1])),
        if_neg (not_le.mpr hθ.1), if_pos (le_of_lt hθ.2)]
    have h_q3 : ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        rawBr θ = frame6Gamma2Sheared
          (3 * Real.pi / 2 + (Real.pi / 2) * brStep ((θ - 3 * Real.pi / 2) / (Real.pi / 2))) := by
      intro θ hθ
      dsimp only [rawBr]
      rw [hu_Ico θ ⟨by linarith [hθ.1], hθ.2⟩,
        if_neg (not_le.mpr (by linarith [hθ.1])),
        if_neg (not_le.mpr (by linarith [hθ.1])),
        if_neg (not_le.mpr hθ.1)]
    have hcd_Ico : ∀ u₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ (⊤ : ℕ∞) rawBr u₀ := by
      intro u₀ hu₀
      have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
      rcases eq_or_lt_of_le hu₀.1 with rfl | hu0_pos
      · 
        have heq : rawBr =ᶠ[nhds 0] fun _ => ((1 : ℝ), (-3 / 4 : ℝ)) := by
          filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 8)) (Real.pi / 8)
            from ⟨by linarith, by linarith⟩)] with θ hθ
          by_cases hnn : 0 ≤ θ
          · dsimp only [rawBr]
            rw [hu_Ico θ ⟨hnn, by linarith [hθ.2]⟩, if_pos (by linarith [hθ.2])]
            have hle : θ / (Real.pi / 2) ≤ 1 / 4 := by
              rw [div_le_iff₀ hpi2_pos]; linarith [hθ.2]
            rw [hBrStep_0 _ hle]; norm_num
          · push_neg at hnn
            rw [← hraw_per θ]
            have hmem3 : θ + 2 * Real.pi ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) :=
              ⟨by linarith [hθ.1], by linarith [hnn]⟩
            rw [h_q3 _ hmem3]
            have hge : 3 / 4 ≤ (θ + 2 * Real.pi - 3 * Real.pi / 2) / (Real.pi / 2) := by
              rw [le_div_iff₀ hpi2_pos]; linarith [hθ.1]
            rw [hBrStep_1 _ hge]
            have : 3 * Real.pi / 2 + Real.pi / 2 * 1 = 2 * Real.pi := by ring
            rw [this, hG2_1]
        exact contDiffAt_const.congr_of_eventuallyEq heq
      · rcases lt_trichotomy u₀ (Real.pi / 2) with hlt1 | rfl | hgt1
        · have heq : rawBr =ᶠ[nhds u₀]
              fun θ => (1 - 2 * brStep (θ / (Real.pi / 2)), (-3 / 4 : ℝ)) := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hu0_pos, hlt1⟩] with θ hθ using h_q0 θ hθ
          exact ((contDiffAt_const.sub (contDiffAt_const.mul
            (hBrStep_sm.contDiffAt.comp u₀ (contDiffAt_id.div_const _)))).prodMk
              contDiffAt_const).congr_of_eventuallyEq heq
        · 
          have heq : rawBr =ᶠ[nhds (Real.pi / 2)] fun _ => ((-1 : ℝ), (-3 / 4 : ℝ)) := by
            filter_upwards [isOpen_Ioo.mem_nhds
              (show Real.pi / 2 ∈ Set.Ioo (3 * Real.pi / 8) (5 * Real.pi / 8)
                from ⟨by linarith, by linarith⟩)] with θ hθ
            rcases lt_or_ge θ (Real.pi / 2) with hlt | hge
            · rw [h_q0 θ ⟨by linarith [hθ.1], hlt⟩]
              have hb : 3 / 4 ≤ θ / (Real.pi / 2) := by
                rw [le_div_iff₀ hpi2_pos]; linarith [hθ.1]
              rw [hBrStep_1 _ hb]; norm_num
            · rcases eq_or_lt_of_le hge with rfl | hgt
              · dsimp only [rawBr]
                rw [hu_Ico (Real.pi / 2) ⟨by linarith, by linarith⟩, if_pos le_rfl,
                  div_self (ne_of_gt hpi2_pos), hBrStep_1 1 (by norm_num)]
                norm_num
              · rw [h_q1 θ ⟨hgt, by linarith [hθ.2]⟩]
                have hb : (θ - Real.pi / 2) / (Real.pi / 2) ≤ 1 / 4 := by
                  rw [div_le_iff₀ hpi2_pos]; linarith [hθ.2]
                rw [hBrStep_0 _ hb, mul_zero, add_zero, hG1_0]
          exact contDiffAt_const.congr_of_eventuallyEq heq
        · rcases lt_trichotomy u₀ Real.pi with hlt2 | rfl | hgt2
          · have heq : rawBr =ᶠ[nhds u₀] fun θ => frame6Gamma1Sheared
                (Real.pi / 2 + (Real.pi / 2) * brStep ((θ - Real.pi / 2) / (Real.pi / 2))) := by
              filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with θ hθ using h_q1 θ hθ
            exact (hG1_sm.contDiffAt.comp u₀ (contDiffAt_const.add (contDiffAt_const.mul
              (hBrStep_sm.contDiffAt.comp u₀
                ((contDiffAt_id.sub contDiffAt_const).div_const _))))).congr_of_eventuallyEq heq
          · 
            have heq : rawBr =ᶠ[nhds Real.pi] fun _ => ((-1 : ℝ), (3 / 4 : ℝ)) := by
              filter_upwards [isOpen_Ioo.mem_nhds
                (show Real.pi ∈ Set.Ioo (7 * Real.pi / 8) (9 * Real.pi / 8)
                  from ⟨by linarith, by linarith⟩)] with θ hθ
              rcases lt_or_ge θ Real.pi with hlt | hge
              · rw [h_q1 θ ⟨by linarith [hθ.1], hlt⟩]
                have hb : 3 / 4 ≤ (θ - Real.pi / 2) / (Real.pi / 2) := by
                  rw [le_div_iff₀ hpi2_pos]; linarith [hθ.1]
                rw [hBrStep_1 _ hb]
                have : Real.pi / 2 + Real.pi / 2 * 1 = Real.pi := by ring
                rw [this, hG1_1]
              · rcases eq_or_lt_of_le hge with rfl | hgt
                · dsimp only [rawBr]
                  rw [hu_Ico Real.pi ⟨by linarith, by linarith⟩,
                    if_neg (not_le.mpr (by linarith)), if_pos le_rfl]
                  have : (Real.pi - Real.pi / 2) / (Real.pi / 2) = 1 := by
                    field_simp [ne_of_gt hpi_pos]; ring
                  rw [this, hBrStep_1 1 (by norm_num)]
                  have hsum : Real.pi / 2 + Real.pi / 2 * 1 = Real.pi := by ring
                  rw [hsum, hG1_1]
                · rw [h_q2 θ ⟨hgt, by linarith [hθ.2]⟩]
                  have hb : (θ - Real.pi) / (Real.pi / 2) ≤ 1 / 4 := by
                    rw [div_le_iff₀ hpi2_pos]; linarith [hθ.2]
                  rw [hBrStep_0 _ hb]; norm_num
            exact contDiffAt_const.congr_of_eventuallyEq heq
          · rcases lt_trichotomy u₀ (3 * Real.pi / 2) with hlt3 | rfl | hgt3
            · have heq : rawBr =ᶠ[nhds u₀]
                  fun θ => (-1 + 2 * brStep ((θ - Real.pi) / (Real.pi / 2)), (3 / 4 : ℝ)) := by
                filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt2, hlt3⟩] with θ hθ using h_q2 θ hθ
              exact ((contDiffAt_const.add (contDiffAt_const.mul
                (hBrStep_sm.contDiffAt.comp u₀
                  ((contDiffAt_id.sub contDiffAt_const).div_const _)))).prodMk
                    contDiffAt_const).congr_of_eventuallyEq heq
            · 
              have heq : rawBr =ᶠ[nhds (3 * Real.pi / 2)] fun _ => ((1 : ℝ), (3 / 4 : ℝ)) := by
                filter_upwards [isOpen_Ioo.mem_nhds
                  (show 3 * Real.pi / 2 ∈ Set.Ioo (11 * Real.pi / 8) (13 * Real.pi / 8)
                    from ⟨by linarith, by linarith⟩)] with θ hθ
                rcases lt_or_ge θ (3 * Real.pi / 2) with hlt | hge
                · rw [h_q2 θ ⟨by linarith [hθ.1], hlt⟩]
                  have hb : 3 / 4 ≤ (θ - Real.pi) / (Real.pi / 2) := by
                    rw [le_div_iff₀ hpi2_pos]; linarith [hθ.1]
                  rw [hBrStep_1 _ hb]; norm_num
                · rcases eq_or_lt_of_le hge with rfl | hgt
                  · dsimp only [rawBr]
                    rw [hu_Ico (3 * Real.pi / 2) ⟨by linarith, by linarith⟩,
                      if_neg (not_le.mpr (by linarith)),
                      if_neg (not_le.mpr (by linarith)), if_pos le_rfl]
                    have : (3 * Real.pi / 2 - Real.pi) / (Real.pi / 2) = 1 := by
                      field_simp [ne_of_gt hpi_pos]; ring
                    rw [this, hBrStep_1 1 (by norm_num)]; norm_num
                  · rw [h_q3 θ ⟨hgt, by linarith [hθ.2]⟩]
                    have hb : (θ - 3 * Real.pi / 2) / (Real.pi / 2) ≤ 1 / 4 := by
                      rw [div_le_iff₀ hpi2_pos]; linarith [hθ.2]
                    rw [hBrStep_0 _ hb, mul_zero, add_zero, hG2_0]
              exact contDiffAt_const.congr_of_eventuallyEq heq
            · have heq : rawBr =ᶠ[nhds u₀] fun θ => frame6Gamma2Sheared
                  (3 * Real.pi / 2 + (Real.pi / 2) *
                    brStep ((θ - 3 * Real.pi / 2) / (Real.pi / 2))) := by
                filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt3, hu₀.2⟩] with θ hθ using h_q3 θ hθ
              exact (hG2_sm.contDiffAt.comp u₀ (contDiffAt_const.add (contDiffAt_const.mul
                (hBrStep_sm.contDiffAt.comp u₀
                  ((contDiffAt_id.sub contDiffAt_const).div_const _))))).congr_of_eventuallyEq heq
    have hraw_sm : ContDiff ℝ (⊤ : ℕ∞) rawBr := by
      rw [contDiff_iff_contDiffAt]
      intro θ₀
      obtain ⟨k, hk⟩ := hModShift 0 θ₀
      rw [zero_add] at hk
      have hcomp : rawBr = fun θ => rawBr (θ - (k : ℝ) * (2 * Real.pi)) := by
        funext θ
        have h_eq : θ = (θ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
        conv_lhs => rw [h_eq]
        exact hPerEval rawBr hraw_per k (θ - (k : ℝ) * (2 * Real.pi))
      rw [hcomp]
      exact (hcd_Ico _ hk).comp θ₀ (contDiffAt_id.sub contDiffAt_const)
    have hG1_Icc : ∀ v ∈ Set.Icc (Real.pi / 2) Real.pi,
        (frame6Gamma1Sheared v).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
        (frame6Gamma1Sheared v).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · rw [hG1_0]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      · rcases eq_or_lt_of_le hv.2 with rfl | hlt
        · rw [hG1_1]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
        · obtain ⟨h1, h2⟩ := hG1_mem v ⟨hgt, hlt⟩
          exact ⟨⟨le_of_lt h1.1, by linarith [h1.2]⟩, h2⟩
    have hG2_Icc : ∀ v ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        (frame6Gamma2Sheared v).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
        (frame6Gamma2Sheared v).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · rw [hG2_0]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      · rcases eq_or_lt_of_le hv.2 with rfl | hlt
        · rw [hG2_1]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
        · obtain ⟨h1, h2⟩ := hG2_mem v ⟨hgt, hlt⟩
          exact ⟨⟨by linarith [h1.1], le_of_lt h1.2⟩, h2⟩
    have hraw_mem : ∀ θ : ℝ,
        (rawBr θ).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (rawBr θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro θ
      dsimp only [rawBr]
      split_ifs with h1 h2 h3
      · have hs := hBrStep_mem (uOf θ / (Real.pi / 2))
        exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ⟨by norm_num, by norm_num⟩⟩
      · have hs := hBrStep_mem ((uOf θ - Real.pi / 2) / (Real.pi / 2))
        exact hG1_Icc _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      · have hs := hBrStep_mem ((uOf θ - Real.pi) / (Real.pi / 2))
        exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by norm_num, by norm_num⟩⟩
      · have hs := hBrStep_mem ((uOf θ - 3 * Real.pi / 2) / (Real.pi / 2))
        exact hG2_Icc _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    exact ⟨rawBr, hraw_sm, hraw_per, hraw_mem, h_q0, h_q1, h_q2, h_q3⟩

  
  have hIoo_congr : ∀ {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ},
      (∀ x ∈ Set.Ioo a b, f x = g x) →
      intervalIntegral f a b MeasureTheory.volume =
        intervalIntegral g a b MeasureTheory.volume := by
    intro a b hab f g hfg
    rcases eq_or_lt_of_le hab with rfl | _
    · simp
    · apply intervalIntegral.integral_congr_ae
      rw [MeasureTheory.ae_iff]
      apply MeasureTheory.measure_mono_null _ (MeasureTheory.measure_singleton b)
      intro x hx
      rw [Set.mem_setOf, Classical.not_imp] at hx
      rw [Set.uIoc_of_le hab, Set.mem_Ioc] at hx
      by_contra hxb
      exact hx.2 (hfg x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hxb⟩)

  have hSplit : ∀ (z₂ : ℝ), z₂ ∈ Set.Ioo (-1 : ℝ) 1 →
      ∀ (β : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) β →
        (∀ s t : ℝ, τ₁ (s, (0, (1 / 2) * z₂)) ≠ β t) →
        (∀ s t : ℝ, frame6Tau2 (-s, (1 / 4, -(1 / 16) * z₂)) ≠ β t) →
        (∀ θ t : ℝ, frame6BetaBoxSheared ((br2D θ).1, ((br2D θ).2, (1 / 16) * z₂)) ≠ β t) →
        gaussLinking (fun θ => frame6TauSum τ₁ (θ, (0, z₂))) β =
          gaussLinking (fun s => τ₁ (s, (0, (1 / 2) * z₂))) β +
          gaussLinking (fun s => frame6Tau2 (-s, (1 / 4, -(1 / 16) * z₂))) β +
          gaussLinking (fun θ =>
            frame6BetaBoxSheared ((br2D θ).1, ((br2D θ).2, (1 / 16) * z₂))) β := by
    intro z₂ hz₂ β hβ_sm hDisj1 hDisj2 hDisjB
    let z₁ : ℝ := (1 / 2) * z₂
    let z_b : ℝ := (1 / 16) * z₂
    have hz₁_Ioo : z₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by dsimp [z₁]; linarith [hz₂.1],
      by dsimp [z₁]; linarith [hz₂.2]⟩
    have hw_z₂ : ((0 : ℝ), z₂) ∈ openDisk2 1 := by
      simp only [openDisk2, Set.mem_setOf]
      nlinarith [hz₂.1, hz₂.2]
    have hw_z₁ : ((0 : ℝ), z₁) ∈ openDisk2 1 := by
      simp only [openDisk2, Set.mem_setOf]
      nlinarith [hz₁_Ioo.1, hz₁_Ioo.2]
    let F_flux : (ℝ → R3) → ℝ → ℝ := fun α s =>
      intervalIntegral (fun t => bsKernel α β s t) 0 (2 * Real.pi) MeasureTheory.volume
    have hFlux_cont : ∀ (α : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) α →
        (∀ s t : ℝ, α s ≠ β t) → Continuous (F_flux α) := by
      intro α hα hDisj
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hKernelContOn α β id hα hβ_sm continuous_id hDisj) 0 (2 * Real.pi)
    have hFlux_Ioo : ∀ {a b : ℝ} (hab : a ≤ b) (γ α : ℝ → R3),
        (∀ θ ∈ Set.Ioo a b, γ θ = α θ) →
        intervalIntegral (F_flux γ) a b MeasureTheory.volume =
          intervalIntegral (F_flux α) a b MeasureTheory.volume := by
      intro a b hab γ α h_eq
      refine hIoo_congr hab (fun θ hθ => ?_)
      have hev : γ =ᶠ[nhds θ] α := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx using h_eq x hx
      dsimp only [F_flux, bsKernel]
      rw [hev.deriv_eq, h_eq θ hθ]
    have hDetSmul1 : ∀ (c : ℝ) (u v w : R3), det3Vec (c • u) v w = c * det3Vec u v w := by
      intro c u v w; unfold det3Vec; simp; ring
    have hFlux_comp_pt : ∀ (α : ℝ → R3) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) φ →
        ∀ θ : ℝ, F_flux (α ∘ φ) θ = deriv φ θ * F_flux α (φ θ) := by
      intro α φ hα hφ θ
      have hd : deriv (α ∘ φ) θ = deriv φ θ • deriv α (φ θ) :=
        ((hα.differentiable (by simp) (φ θ)).hasDerivAt.scomp θ
          (hφ.differentiable (by simp) θ).hasDerivAt).deriv
      dsimp only [F_flux, bsKernel]
      have hpt : ∀ t : ℝ,
          det3Vec (deriv (α ∘ φ) θ) (deriv β t) ((α ∘ φ) θ - β t) / ‖(α ∘ φ) θ - β t‖ ^ 3 =
          deriv φ θ * (det3Vec (deriv α (φ θ)) (deriv β t) (α (φ θ) - β t) /
            ‖α (φ θ) - β t‖ ^ 3) := by
        intro t
        rw [hd, Function.comp_apply, hDetSmul1, mul_div_assoc]
      simp_rw [hpt]
      exact intervalIntegral.integral_const_mul (deriv φ θ) _
    have hFlux_reparam_Icc : ∀ {u_lo u_hi : ℝ} (hu : u_lo ≤ u_hi)
        (α : ℝ → R3) (φ : ℝ → ℝ) (a b : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) φ →
        (∀ u ∈ Set.Icc u_lo u_hi, ∀ t : ℝ, α u ≠ β t) →
        (∀ θ ∈ Set.uIcc a b, φ θ ∈ Set.Icc u_lo u_hi) →
        intervalIntegral (F_flux (α ∘ φ)) a b MeasureTheory.volume =
          intervalIntegral (F_flux α) (φ a) (φ b) MeasureTheory.volume := by
      intro u_lo u_hi hu α φ a b hα hφ hDisjI hφ_mem
      let clampI : ℝ → Set.Icc u_lo u_hi := fun u =>
        ⟨max u_lo (min u_hi u), ⟨le_max_left _ _, max_le hu (min_le_left _ _)⟩⟩
      have hclamp_cont : Continuous clampI :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
      have hF_sub_cont : Continuous (fun s : Set.Icc u_lo u_hi => F_flux α s.1) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hKernelContOn α β Subtype.val hα hβ_sm continuous_subtype_val
            (fun s t => hDisjI s.1 s.2 t)) 0 (2 * Real.pi)
      let f_ext : ℝ → ℝ := fun u => F_flux α (clampI u).1
      have hf_ext_cont : Continuous f_ext := hF_sub_cont.comp hclamp_cont
      have hf_ext_eq : ∀ u ∈ Set.Icc u_lo u_hi, f_ext u = F_flux α u := by
        intro u hu_mem
        dsimp [f_ext, clampI]
        rw [min_eq_right hu_mem.2, max_eq_right hu_mem.1]
      let G : ℝ → ℝ := fun u => intervalIntegral f_ext u_lo u MeasureTheory.volume
      have hG_deriv : ∀ u : ℝ, HasDerivAt G (f_ext u) u := fun u =>
        intervalIntegral.integral_hasDerivAt_right (hf_ext_cont.intervalIntegrable u_lo u)
          (hf_ext_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u))
          hf_ext_cont.continuousAt
      have hGφ_deriv : ∀ θ ∈ Set.uIcc a b,
          HasDerivAt (G ∘ φ) (deriv φ θ * f_ext (φ θ)) θ := by
        intro θ _
        have hd := (hG_deriv (φ θ)).comp θ (hφ.differentiable (by simp) θ).hasDerivAt
        rwa [mul_comm] at hd
      have h_lhs_congr : intervalIntegral (F_flux (α ∘ φ)) a b MeasureTheory.volume =
          intervalIntegral (fun θ => deriv φ θ * f_ext (φ θ)) a b MeasureTheory.volume := by
        refine intervalIntegral.integral_congr (fun θ hθ => ?_)
        change F_flux (α ∘ φ) θ = deriv φ θ * f_ext (φ θ)
        rw [hFlux_comp_pt α φ hα hφ θ, hf_ext_eq (φ θ) (hφ_mem θ hθ)]
      have h_ftc : intervalIntegral (fun θ => deriv φ θ * f_ext (φ θ)) a b MeasureTheory.volume =
          (G ∘ φ) b - (G ∘ φ) a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hGφ_deriv
          (((hφ.continuous_deriv (by simp)).mul (hf_ext_cont.comp hφ.continuous)).intervalIntegrable a b)
      have h_adj : (G ∘ φ) b - (G ∘ φ) a =
          intervalIntegral f_ext (φ a) (φ b) MeasureTheory.volume := by
        dsimp [G, Function.comp]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hf_ext_cont.intervalIntegrable (μ := MeasureTheory.volume) u_lo (φ a))
          (hf_ext_cont.intervalIntegrable (μ := MeasureTheory.volume) (φ a) (φ b))
        linarith
      have hφa : φ a ∈ Set.Icc u_lo u_hi := hφ_mem a Set.left_mem_uIcc
      have hφb : φ b ∈ Set.Icc u_lo u_hi := hφ_mem b Set.right_mem_uIcc
      have h_rhs_congr : intervalIntegral f_ext (φ a) (φ b) MeasureTheory.volume =
          intervalIntegral (F_flux α) (φ a) (φ b) MeasureTheory.volume :=
        intervalIntegral.integral_congr (fun u hu_mem =>
          hf_ext_eq u (Set.uIcc_subset_Icc hφa hφb hu_mem))
      rw [h_lhs_congr, h_ftc, h_adj, h_rhs_congr]
    have hFlux_reparam_global : ∀ (α : ℝ → R3) (φ : ℝ → ℝ) (a b : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) α → ContDiff ℝ (⊤ : ℕ∞) φ →
        (∀ s t : ℝ, α s ≠ β t) →
        intervalIntegral (F_flux (α ∘ φ)) a b MeasureTheory.volume =
          intervalIntegral (F_flux α) (φ a) (φ b) MeasureTheory.volume := by
      intro α φ a b hα hφ hDisj
      obtain ⟨u_lo, u_hi, h_sub⟩ : ∃ u_lo u_hi : ℝ, u_lo ≤ u_hi ∧
          ∀ θ ∈ Set.uIcc a b, φ θ ∈ Set.Icc u_lo u_hi := by
        obtain ⟨u_hi, h_hi⟩ := isCompact_uIcc.bddAbove_image hφ.continuous.continuousOn
        obtain ⟨u_lo, h_lo⟩ := isCompact_uIcc.bddBelow_image hφ.continuous.continuousOn
        have ha_mem : φ a ∈ φ '' Set.uIcc a b := ⟨a, Set.left_mem_uIcc, rfl⟩
        exact ⟨u_lo, u_hi, le_trans (h_lo ha_mem) (h_hi ha_mem),
          fun θ hθ => ⟨h_lo ⟨θ, hθ, rfl⟩, h_hi ⟨θ, hθ, rfl⟩⟩⟩
      exact hFlux_reparam_Icc h_sub.1 α φ a b hα hφ (fun u _ t => hDisj u t) h_sub.2

    let γ : ℝ → R3 := fun θ => frame6TauSum τ₁ (θ, (0, z₂))
    let L₁ : ℝ → R3 := fun s => τ₁ (s, (0, (1 / 2) * z₂))
    let L₂ : ℝ → R3 := fun s => frame6Tau2 (-s, (1 / 4, -(1 / 16) * z₂))
    let Φ_box : ℝ × ℝ → R3 := fun p => frame6BetaBoxSheared (p.1, (p.2, (1 / 16) * z₂))
    let L_band : ℝ → R3 := fun θ => Φ_box (br2D θ)
    let α₀ : ℝ → R3 := fun u => Φ_box (u, -3 / 4)
    let α₁ : ℝ → R3 := fun v => Φ_box (frame6Gamma1Sheared v)
    let α₂ : ℝ → R3 := fun u => Φ_box (u, 3 / 4)
    let α₃ : ℝ → R3 := fun v => Φ_box (frame6Gamma2Sheared v)

    have hγ_sm : ContDiff ℝ (⊤ : ℕ∞) γ := hTS_sm.comp (contDiff_id.prodMk contDiff_const)
    have hL₁_sm : ContDiff ℝ (⊤ : ℕ∞) L₁ := hTau1_sm.comp (contDiff_id.prodMk contDiff_const)
    have hL₂_sm : ContDiff ℝ (⊤ : ℕ∞) L₂ := hT2_sm.comp (contDiff_id.neg.prodMk contDiff_const)
    have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_box :=
      hBox_sm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have hLb_sm : ContDiff ℝ (⊤ : ℕ∞) L_band := hΦ_sm.comp hBr_sm
    have hα₀_sm : ContDiff ℝ (⊤ : ℕ∞) α₀ := hΦ_sm.comp (contDiff_id.prodMk contDiff_const)
    have hα₁_sm : ContDiff ℝ (⊤ : ℕ∞) α₁ := hΦ_sm.comp hG1_sm
    have hα₂_sm : ContDiff ℝ (⊤ : ℕ∞) α₂ := hΦ_sm.comp (contDiff_id.prodMk contDiff_const)
    have hα₃_sm : ContDiff ℝ (⊤ : ℕ∞) α₃ := hΦ_sm.comp hG2_sm

    
    have hα₀_disj : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, α₀ u ≠ β t := by
      intro u hu t
      obtain ⟨x, hx, hbx⟩ := hBrStep_surj ((1 - u) / 2)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      let θ := (Real.pi / 2) * x
      have hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
        ⟨by dsimp [θ]; nlinarith [hx.1], by dsimp [θ]; nlinarith [hx.2]⟩
      have hbr : br2D θ = (u, -3 / 4) := by
        rw [hBr_q0 θ hθ]
        have : θ / (Real.pi / 2) = x := by dsimp [θ]; field_simp [ne_of_gt hpi_pos]
        rw [this, hbx]
        ext <;> simp <;> ring
      have heq : α₀ u = L_band θ := by dsimp [α₀, L_band]; rw [hbr]
      rw [heq]; exact hDisjB θ t
    have hα₁_disj : ∀ v ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ t : ℝ, α₁ v ≠ β t := by
      intro v hv t
      have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
      obtain ⟨x, hx, hbx⟩ := hBrStep_surj ((v - Real.pi / 2) / (Real.pi / 2))
        ⟨div_nonneg (by linarith [hv.1]) (le_of_lt hpi2_pos),
         (div_le_one hpi2_pos).mpr (by linarith [hv.2])⟩
      let θ := Real.pi / 2 + (Real.pi / 2) * x
      have hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi :=
        ⟨by dsimp [θ]; nlinarith [hx.1], by dsimp [θ]; nlinarith [hx.2]⟩
      have hbr : br2D θ = frame6Gamma1Sheared v := by
        rw [hBr_q1 θ hθ]
        have : (θ - Real.pi / 2) / (Real.pi / 2) = x := by
          dsimp [θ]; field_simp [ne_of_gt hpi_pos]; ring
        rw [this, hbx]
        congr 1; field_simp [ne_of_gt hpi_pos]; ring
      have heq : α₁ v = L_band θ := by dsimp [α₁, L_band]; rw [hbr]
      rw [heq]; exact hDisjB θ t
    have hα₂_disj : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, α₂ u ≠ β t := by
      intro u hu t
      obtain ⟨x, hx, hbx⟩ := hBrStep_surj ((u + 1) / 2)
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      let θ := Real.pi + (Real.pi / 2) * x
      have hθ : θ ∈ Set.Ioo Real.pi (3 * Real.pi / 2) :=
        ⟨by dsimp [θ]; nlinarith [hx.1], by dsimp [θ]; nlinarith [hx.2]⟩
      have hbr : br2D θ = (u, 3 / 4) := by
        rw [hBr_q2 θ hθ]
        have : (θ - Real.pi) / (Real.pi / 2) = x := by
          dsimp [θ]; field_simp [ne_of_gt hpi_pos]; ring
        rw [this, hbx]
        ext <;> simp <;> ring
      have heq : α₂ u = L_band θ := by dsimp [α₂, L_band]; rw [hbr]
      rw [heq]; exact hDisjB θ t
    have hα₃_disj : ∀ v ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), ∀ t : ℝ, α₃ v ≠ β t := by
      intro v hv t
      have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
      obtain ⟨x, hx, hbx⟩ := hBrStep_surj ((v - 3 * Real.pi / 2) / (Real.pi / 2))
        ⟨div_nonneg (by linarith [hv.1]) (le_of_lt hpi2_pos),
         (div_le_one hpi2_pos).mpr (by linarith [hv.2])⟩
      let θ := 3 * Real.pi / 2 + (Real.pi / 2) * x
      have hθ : θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) :=
        ⟨by dsimp [θ]; nlinarith [hx.1], by dsimp [θ]; nlinarith [hx.2]⟩
      have hbr : br2D θ = frame6Gamma2Sheared v := by
        rw [hBr_q3 θ hθ]
        have : (θ - 3 * Real.pi / 2) / (Real.pi / 2) = x := by
          dsimp [θ]; field_simp [ne_of_gt hpi_pos]; ring
        rw [this, hbx]
        congr 1; field_simp [ne_of_gt hpi_pos]; ring
      have heq : α₃ v = L_band θ := by dsimp [α₃, L_band]; rw [hbr]
      rw [heq]; exact hDisjB θ t

    
    obtain ⟨hTS_q0, hTS_q1, hTS_q2, hTS_q3⟩ := hTS_br (0, z₂) hw_z₂
    have hγ_q0 : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), γ θ = L₁ (frame6Sigma1 θ) := by
      intro θ hθ
      dsimp [γ, L₁]
      rw [hTS_q0 θ hθ]
      have : ((1 / 2 : ℝ) * 0, (1 / 2 : ℝ) * z₂) = (0, (1 / 2) * z₂) := by ext <;> ring
      rw [this, hT1_slice _ _ hz₁_Ioo]
    have hγ_q1 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, γ θ = α₁ θ := by
      intro θ hθ
      dsimp [γ, α₁, Φ_box]
      rw [hTS_q1 θ hθ]
      congr 1; ext <;> simp
    have hγ_q2 : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), γ θ = L₂ (frame6Sigma2 θ) := by
      intro θ hθ
      dsimp [γ, L₂]
      rw [hTS_q2 θ hθ]
      have : ((-1 : ℝ) * frame6Sigma2 θ,
          (1 / 4 + (1 / 16 : ℝ) * 0, (1 / 16 : ℝ) * (-1 : ℝ) * z₂)) =
          (-frame6Sigma2 θ, (1 / 4, -(1 / 16) * z₂)) := by ext <;> simp <;> ring
      rw [this, hT2_slice]
    have hγ_q3 : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), γ θ = α₃ θ := by
      intro θ hθ
      dsimp [γ, α₃, Φ_box]
      rw [hTS_q3 θ hθ]
      congr 1; ext <;> simp

    
    have hγ_disj : ∀ θ t : ℝ, γ θ ≠ β t := by
      intro θ t
      obtain ⟨k, hk⟩ := hModShift 0 θ
      rw [zero_add] at hk
      set θ₀ := θ - (k : ℝ) * (2 * Real.pi)
      have h_eq : γ θ = γ θ₀ := by
        have hθ : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
        conv_lhs => rw [hθ]
        exact hPerEval γ (fun u => hTS_per u (0, z₂)) k θ₀
      rw [h_eq]
      rcases le_total θ₀ (Real.pi / 2) with h1 | h1
      · rw [hγ_q0 θ₀ ⟨hk.1, h1⟩]; exact hDisj1 _ t
      · rcases le_total θ₀ Real.pi with h2 | h2
        · rw [hγ_q1 θ₀ ⟨h1, h2⟩]; exact hα₁_disj θ₀ ⟨h1, h2⟩ t
        · rcases le_total θ₀ (3 * Real.pi / 2) with h3 | h3
          · rw [hγ_q2 θ₀ ⟨h2, h3⟩]; exact hDisj2 _ t
          · rw [hγ_q3 θ₀ ⟨h3, le_of_lt hk.2⟩]; exact hα₃_disj θ₀ ⟨h3, le_of_lt hk.2⟩ t

    have hFγ_cont : Continuous (F_flux γ) := hFlux_cont γ hγ_sm hγ_disj
    have hFL₁_cont : Continuous (F_flux L₁) := hFlux_cont L₁ hL₁_sm hDisj1
    have hFL₂_cont : Continuous (F_flux L₂) := hFlux_cont L₂ hL₂_sm hDisj2
    have hFLb_cont : Continuous (F_flux L_band) := hFlux_cont L_band hLb_sm hDisjB

    
    have hSplit4 : ∀ (f : ℝ → ℝ), Continuous f →
        intervalIntegral f 0 (2 * Real.pi) MeasureTheory.volume =
          intervalIntegral f 0 (Real.pi / 2) MeasureTheory.volume +
          intervalIntegral f (Real.pi / 2) Real.pi MeasureTheory.volume +
          intervalIntegral f Real.pi (3 * Real.pi / 2) MeasureTheory.volume +
          intervalIntegral f (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume := by
      intro f hf
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
        (hf.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) Real.pi)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
        (hf.intervalIntegrable (μ := MeasureTheory.volume) Real.pi (3 * Real.pi / 2))
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (3 * Real.pi / 2))
        (hf.intervalIntegrable (μ := MeasureTheory.volume) (3 * Real.pi / 2) (2 * Real.pi))
      linarith

    
    have hCollarPer : ∀ (f : ℝ → ℝ) (δ : ℝ), Continuous f →
        Function.Periodic f (2 * Real.pi) →
        intervalIntegral f δ (2 * Real.pi - δ) MeasureTheory.volume =
          intervalIntegral f 0 (2 * Real.pi) MeasureTheory.volume -
          intervalIntegral f (-δ) δ MeasureTheory.volume := by
      intro f δ hf hper
      have hshift : intervalIntegral f (-δ) (2 * Real.pi - δ) MeasureTheory.volume =
          intervalIntegral f 0 (2 * Real.pi) MeasureTheory.volume := by
        have h := hper.intervalIntegral_add_eq (-δ) 0
        have ha : -δ + 2 * Real.pi = 2 * Real.pi - δ := by ring
        have hb : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
        rwa [ha, hb] at h
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
        (hf.intervalIntegrable (μ := MeasureTheory.volume) δ (2 * Real.pi - δ))
      linarith

    have hFL₁_per : Function.Periodic (F_flux L₁) (2 * Real.pi) := by
      have hL₁_per : ∀ u : ℝ, L₁ (u + 2 * Real.pi) = L₁ u := fun u => hTau1_per u (0, (1 / 2) * z₂)
      have hd_per := hDerivPer L₁ hL₁_sm hL₁_per
      intro u; dsimp only [F_flux, bsKernel]; rw [hL₁_per u, hd_per u]
    have hFL₂_per : Function.Periodic (F_flux L₂) (2 * Real.pi) := by
      have hL₂_per : ∀ u : ℝ, L₂ (u + 2 * Real.pi) = L₂ u := by
        intro u
        dsimp [L₂]
        have : -(u + 2 * Real.pi) = (-u - 2 * Real.pi) := by ring
        rw [this, ← hT2_per (-u - 2 * Real.pi) (1 / 4, -(1 / 16) * z₂)]
        congr 1; ext <;> simp <;> ring
      have hd_per := hDerivPer L₂ hL₂_sm hL₂_per
      intro u; dsimp only [F_flux, bsKernel]; rw [hL₂_per u, hd_per u]

    
    have hQ1 : intervalIntegral (F_flux γ) 0 (Real.pi / 2) MeasureTheory.volume =
        intervalIntegral (F_flux L₁) 0 (2 * Real.pi) MeasureTheory.volume +
        intervalIntegral (F_flux L_band) 0 (Real.pi / 2) MeasureTheory.volume := by
      have h1 : intervalIntegral (F_flux γ) 0 (Real.pi / 2) MeasureTheory.volume =
          intervalIntegral (F_flux (L₁ ∘ frame6Sigma1)) 0 (Real.pi / 2) MeasureTheory.volume :=
        hFlux_Ioo (by positivity) γ (L₁ ∘ frame6Sigma1)
          (fun θ hθ => hγ_q0 θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)
      rw [h1, hFlux_reparam_global L₁ frame6Sigma1 0 (Real.pi / 2) hL₁_sm hS1_sm hDisj1,
        hS1_0, hS1_1, hCollarPer (F_flux L₁) frame6Delta1 hFL₁_cont hFL₁_per]
      have h_col1 : intervalIntegral (F_flux L₁) (-frame6Delta1) frame6Delta1 MeasureTheory.volume =
          intervalIntegral (F_flux α₀) (-1) 1 MeasureTheory.volume := by
        let φ₁ : ℝ → ℝ := fun s => s / frame6Delta1
        have h_eq : intervalIntegral (F_flux L₁) (-frame6Delta1) frame6Delta1 MeasureTheory.volume =
            intervalIntegral (F_flux (α₀ ∘ φ₁)) (-frame6Delta1) frame6Delta1 MeasureTheory.volume := by
          refine hFlux_Ioo (by linarith) L₁ (α₀ ∘ φ₁) (fun s hs => ?_)
          dsimp [L₁, α₀, Φ_box, φ₁, z_b]
          rw [← hT1_slice s z₁ hz₁_Ioo,
            hCol1' s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (0, z₁) hw_z₁]
          congr 1; ext <;> simp [z₁] <;> ring
        have hφ₁_mem : ∀ s ∈ Set.uIcc (-frame6Delta1) frame6Delta1, φ₁ s ∈ Set.Icc (-1 : ℝ) 1 := by
          intro s hs
          rw [Set.uIcc_of_le (by linarith)] at hs
          exact ⟨(le_div_iff₀ hDel1_pos).mpr (by linarith [hs.1]),
            (div_le_iff₀ hDel1_pos).mpr (by linarith [hs.2])⟩
        rw [h_eq, hFlux_reparam_Icc (by norm_num) α₀ φ₁ (-frame6Delta1) frame6Delta1
          hα₀_sm (contDiff_id.div_const _) hα₀_disj hφ₁_mem]
        have ha : φ₁ (-frame6Delta1) = -1 := by dsimp [φ₁]; field_simp [ne_of_gt hDel1_pos]
        have hb : φ₁ frame6Delta1 = 1 := by dsimp [φ₁]; field_simp [ne_of_gt hDel1_pos]
        rw [ha, hb]
      have h_br1 : intervalIntegral (F_flux L_band) 0 (Real.pi / 2) MeasureTheory.volume =
          -intervalIntegral (F_flux α₀) (-1) 1 MeasureTheory.volume := by
        let ψ₁ : ℝ → ℝ := fun θ => 1 - 2 * brStep (θ / (Real.pi / 2))
        have h_eq : intervalIntegral (F_flux L_band) 0 (Real.pi / 2) MeasureTheory.volume =
            intervalIntegral (F_flux (α₀ ∘ ψ₁)) 0 (Real.pi / 2) MeasureTheory.volume :=
          hFlux_Ioo (by positivity) L_band (α₀ ∘ ψ₁)
            (fun θ hθ => by dsimp [L_band, α₀, ψ₁]; rw [hBr_q0 θ hθ])
        have hψ₁_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₁ :=
          contDiff_const.sub (contDiff_const.mul (hBrStep_sm.comp (contDiff_id.div_const _)))
        have hψ₁_mem : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2), ψ₁ θ ∈ Set.Icc (-1 : ℝ) 1 := by
          intro θ _
          have hs := hBrStep_mem (θ / (Real.pi / 2))
          exact ⟨by dsimp [ψ₁]; linarith [hs.2], by dsimp [ψ₁]; linarith [hs.1]⟩
        rw [h_eq, hFlux_reparam_Icc (by norm_num) α₀ ψ₁ 0 (Real.pi / 2)
          hα₀_sm hψ₁_sm hα₀_disj hψ₁_mem]
        have ha : ψ₁ 0 = 1 := by
          dsimp [ψ₁]; rw [zero_div, hBrStep_0 0 (by norm_num)]; norm_num
        have hb : ψ₁ (Real.pi / 2) = -1 := by
          dsimp [ψ₁]
          rw [div_self (by positivity), hBrStep_1 1 (by norm_num)]; norm_num
        rw [ha, hb, intervalIntegral.integral_symm]
      linarith

    
    have hQ2 : intervalIntegral (F_flux γ) (Real.pi / 2) Real.pi MeasureTheory.volume =
        intervalIntegral (F_flux L_band) (Real.pi / 2) Real.pi MeasureTheory.volume := by
      have h1 : intervalIntegral (F_flux γ) (Real.pi / 2) Real.pi MeasureTheory.volume =
          intervalIntegral (F_flux α₁) (Real.pi / 2) Real.pi MeasureTheory.volume :=
        hFlux_Ioo (by linarith) γ α₁ (fun θ hθ => hγ_q1 θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)
      let ψ₂ : ℝ → ℝ := fun θ =>
        Real.pi / 2 + (Real.pi / 2) * brStep ((θ - Real.pi / 2) / (Real.pi / 2))
      have h2 : intervalIntegral (F_flux L_band) (Real.pi / 2) Real.pi MeasureTheory.volume =
          intervalIntegral (F_flux (α₁ ∘ ψ₂)) (Real.pi / 2) Real.pi MeasureTheory.volume :=
        hFlux_Ioo (by linarith) L_band (α₁ ∘ ψ₂)
          (fun θ hθ => by dsimp [L_band, α₁, ψ₂]; rw [hBr_q1 θ hθ])
      have hψ₂_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₂ :=
        contDiff_const.add (contDiff_const.mul
          (hBrStep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
      have hψ₂_mem : ∀ θ ∈ Set.uIcc (Real.pi / 2) Real.pi, ψ₂ θ ∈ Set.Icc (Real.pi / 2) Real.pi := by
        intro θ _
        have hs := hBrStep_mem ((θ - Real.pi / 2) / (Real.pi / 2))
        exact ⟨by dsimp [ψ₂]; nlinarith [hs.1], by dsimp [ψ₂]; nlinarith [hs.2]⟩
      rw [h1, h2, hFlux_reparam_Icc (by linarith) α₁ ψ₂ (Real.pi / 2) Real.pi
        hα₁_sm hψ₂_sm hα₁_disj hψ₂_mem]
      have ha : ψ₂ (Real.pi / 2) = Real.pi / 2 := by
        dsimp [ψ₂]; rw [sub_self, zero_div, hBrStep_0 0 (by norm_num)]; ring
      have hb : ψ₂ Real.pi = Real.pi := by
        dsimp [ψ₂]
        have : (Real.pi - Real.pi / 2) / (Real.pi / 2) = 1 := by
          field_simp [ne_of_gt hpi_pos]; ring
        rw [this, hBrStep_1 1 (by norm_num)]; ring
      rw [ha, hb]

    
    have hQ3 : intervalIntegral (F_flux γ) Real.pi (3 * Real.pi / 2) MeasureTheory.volume =
        intervalIntegral (F_flux L₂) 0 (2 * Real.pi) MeasureTheory.volume +
        intervalIntegral (F_flux L_band) Real.pi (3 * Real.pi / 2) MeasureTheory.volume := by
      have h1 : intervalIntegral (F_flux γ) Real.pi (3 * Real.pi / 2) MeasureTheory.volume =
          intervalIntegral (F_flux (L₂ ∘ frame6Sigma2)) Real.pi (3 * Real.pi / 2)
            MeasureTheory.volume :=
        hFlux_Ioo (by linarith) γ (L₂ ∘ frame6Sigma2)
          (fun θ hθ => hγ_q2 θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)
      rw [h1, hFlux_reparam_global L₂ frame6Sigma2 Real.pi (3 * Real.pi / 2)
        hL₂_sm hS2_sm hDisj2, hS2_0, hS2_1,
        hCollarPer (F_flux L₂) frame6Delta2 hFL₂_cont hFL₂_per]
      have h_col2 : intervalIntegral (F_flux L₂) (-frame6Delta2) frame6Delta2 MeasureTheory.volume =
          -intervalIntegral (F_flux α₂) (-1) 1 MeasureTheory.volume := by
        let φ₂ : ℝ → ℝ := fun s => -s / frame6Delta2
        have h_eq : intervalIntegral (F_flux L₂) (-frame6Delta2) frame6Delta2 MeasureTheory.volume =
            intervalIntegral (F_flux (α₂ ∘ φ₂)) (-frame6Delta2) frame6Delta2 MeasureTheory.volume := by
          refine hFlux_Ioo (by linarith) L₂ (α₂ ∘ φ₂) (fun s hs => ?_)
          dsimp [L₂, α₂, Φ_box, φ₂, z_b]
          have hslice := hT2_slice (-s) (-(1 / 16) * z₂)
          have hcol := hCol2' s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (0, z₁) hw_z₁
          have harg : ((-1 : ℝ) * s, (1 / 4 + (1 / 8 : ℝ) * 0, (1 / 8 : ℝ) * (-1 : ℝ) * z₁)) =
              (-s, (1 / 4, -(1 / 16) * z₂)) := by ext <;> simp [z₁] <;> ring
          rw [harg, hslice] at hcol
          rw [hcol]
          congr 1; ext <;> simp [z₁] <;> ring
        have hφ₂_mem : ∀ s ∈ Set.uIcc (-frame6Delta2) frame6Delta2, φ₂ s ∈ Set.Icc (-1 : ℝ) 1 := by
          intro s hs
          rw [Set.uIcc_of_le (by linarith)] at hs
          exact ⟨(le_div_iff₀ hDel2_pos).mpr (by linarith [hs.2]),
            (div_le_iff₀ hDel2_pos).mpr (by linarith [hs.1])⟩
        rw [h_eq, hFlux_reparam_Icc (by norm_num) α₂ φ₂ (-frame6Delta2) frame6Delta2
          hα₂_sm (contDiff_id.neg.div_const _) hα₂_disj hφ₂_mem]
        have ha : φ₂ (-frame6Delta2) = 1 := by dsimp [φ₂]; field_simp [ne_of_gt hDel2_pos]
        have hb : φ₂ frame6Delta2 = -1 := by dsimp [φ₂]; field_simp [ne_of_gt hDel2_pos]
        rw [ha, hb, intervalIntegral.integral_symm]
      have h_br2 : intervalIntegral (F_flux L_band) Real.pi (3 * Real.pi / 2) MeasureTheory.volume =
          intervalIntegral (F_flux α₂) (-1) 1 MeasureTheory.volume := by
        let ψ₃ : ℝ → ℝ := fun θ => -1 + 2 * brStep ((θ - Real.pi) / (Real.pi / 2))
        have h_eq : intervalIntegral (F_flux L_band) Real.pi (3 * Real.pi / 2) MeasureTheory.volume =
            intervalIntegral (F_flux (α₂ ∘ ψ₃)) Real.pi (3 * Real.pi / 2) MeasureTheory.volume :=
          hFlux_Ioo (by linarith) L_band (α₂ ∘ ψ₃)
            (fun θ hθ => by dsimp [L_band, α₂, ψ₃]; rw [hBr_q2 θ hθ])
        have hψ₃_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₃ :=
          contDiff_const.add (contDiff_const.mul
            (hBrStep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
        have hψ₃_mem : ∀ θ ∈ Set.uIcc Real.pi (3 * Real.pi / 2), ψ₃ θ ∈ Set.Icc (-1 : ℝ) 1 := by
          intro θ _
          have hs := hBrStep_mem ((θ - Real.pi) / (Real.pi / 2))
          exact ⟨by dsimp [ψ₃]; linarith [hs.1], by dsimp [ψ₃]; linarith [hs.2]⟩
        rw [h_eq, hFlux_reparam_Icc (by norm_num) α₂ ψ₃ Real.pi (3 * Real.pi / 2)
          hα₂_sm hψ₃_sm hα₂_disj hψ₃_mem]
        have ha : ψ₃ Real.pi = -1 := by
          dsimp [ψ₃]; rw [sub_self, zero_div, hBrStep_0 0 (by norm_num)]; norm_num
        have hb : ψ₃ (3 * Real.pi / 2) = 1 := by
          dsimp [ψ₃]
          have : (3 * Real.pi / 2 - Real.pi) / (Real.pi / 2) = 1 := by
            field_simp [ne_of_gt hpi_pos]; ring
          rw [this, hBrStep_1 1 (by norm_num)]; norm_num
        rw [ha, hb]
      linarith

    
    have hQ4 : intervalIntegral (F_flux γ) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (F_flux L_band) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume := by
      have h1 : intervalIntegral (F_flux γ) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume =
          intervalIntegral (F_flux α₃) (3 * Real.pi / 2) (2 * Real.pi) MeasureTheory.volume :=
        hFlux_Ioo (by linarith) γ α₃ (fun θ hθ => hγ_q3 θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)
      let ψ₄ : ℝ → ℝ := fun θ =>
        3 * Real.pi / 2 + (Real.pi / 2) * brStep ((θ - 3 * Real.pi / 2) / (Real.pi / 2))
      have h2 : intervalIntegral (F_flux L_band) (3 * Real.pi / 2) (2 * Real.pi)
            MeasureTheory.volume =
          intervalIntegral (F_flux (α₃ ∘ ψ₄)) (3 * Real.pi / 2) (2 * Real.pi)
            MeasureTheory.volume :=
        hFlux_Ioo (by linarith) L_band (α₃ ∘ ψ₄)
          (fun θ hθ => by dsimp [L_band, α₃, ψ₄]; rw [hBr_q3 θ hθ])
      have hψ₄_sm : ContDiff ℝ (⊤ : ℕ∞) ψ₄ :=
        contDiff_const.add (contDiff_const.mul
          (hBrStep_sm.comp ((contDiff_id.sub contDiff_const).div_const _)))
      have hψ₄_mem : ∀ θ ∈ Set.uIcc (3 * Real.pi / 2) (2 * Real.pi),
          ψ₄ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi) := by
        intro θ _
        have hs := hBrStep_mem ((θ - 3 * Real.pi / 2) / (Real.pi / 2))
        exact ⟨by dsimp [ψ₄]; nlinarith [hs.1], by dsimp [ψ₄]; nlinarith [hs.2]⟩
      rw [h1, h2, hFlux_reparam_Icc (by linarith) α₃ ψ₄ (3 * Real.pi / 2) (2 * Real.pi)
        hα₃_sm hψ₄_sm hα₃_disj hψ₄_mem]
      have ha : ψ₄ (3 * Real.pi / 2) = 3 * Real.pi / 2 := by
        dsimp [ψ₄]; rw [sub_self, zero_div, hBrStep_0 0 (by norm_num)]; ring
      have hb : ψ₄ (2 * Real.pi) = 2 * Real.pi := by
        dsimp [ψ₄]
        have : (2 * Real.pi - 3 * Real.pi / 2) / (Real.pi / 2) = 1 := by
          field_simp [ne_of_gt hpi_pos]; ring
        rw [this, hBrStep_1 1 (by norm_num)]; ring
      rw [ha, hb]

    have hTot : intervalIntegral (F_flux γ) 0 (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (F_flux L₁) 0 (2 * Real.pi) MeasureTheory.volume +
        intervalIntegral (F_flux L₂) 0 (2 * Real.pi) MeasureTheory.volume +
        intervalIntegral (F_flux L_band) 0 (2 * Real.pi) MeasureTheory.volume := by
      have hA := hSplit4 (F_flux γ) hFγ_cont
      have hB := hSplit4 (F_flux L_band) hFLb_cont
      linarith
    unfold gaussLinking
    dsimp only [F_flux, bsKernel, γ, L₁, L₂, L_band, Φ_box] at hTot
    rw [hTot]
    ring

  
  
  
  
  have hRot : gaussLinking B_sum.curve (fun θ => frame6TauSum τ₁ (θ, (1 / 2, 0))) =
      gaussLinking (fun θ => frame6TauSum τ₁ (θ, (0, 0)))
        (fun θ => frame6TauSum τ₁ (θ, (0, 1 / 2))) := by
    let γ₁ : ℝ × ℝ → R3 := fun p => frame6TauSum τ₁ (p.2, (0, 0))
    let γ₂ : ℝ × ℝ → R3 := fun p =>
      frame6TauSum τ₁ (p.2,
        ((1 / 2) * Real.cos ((Real.pi / 2) * p.1), (1 / 2) * Real.sin ((Real.pi / 2) * p.1)))
    have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := hTS_sm.comp (contDiff_snd.prodMk contDiff_const)
    have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      hTS_sm.comp (contDiff_snd.prodMk
        ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).prodMk
          (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))))
    have h_hom := hGauss γ₁ γ₂ hγ₁_sm (fun u s => hTS_per s (0, 0)) hγ₂_sm
      (fun u t => hTS_per t _) ?_
    · have h0_1 : (fun s => frame6TauSum τ₁ (s, (0, 0))) = B_sum.curve := funext hTS_core
      have h0_2 : (fun t => γ₂ (0, t)) = fun t => frame6TauSum τ₁ (t, (1 / 2, 0)) := by
        funext t; dsimp [γ₂]; simp
      have h1_2 : (fun t => γ₂ (1, t)) = fun t => frame6TauSum τ₁ (t, (0, 1 / 2)) := by
        funext t; dsimp [γ₂]; rw [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      dsimp only [γ₁] at h_hom
      rw [h0_2, h1_2] at h_hom
      rw [← h0_1]
      exact h_hom.symm
    · intro u _ s t heq
      obtain ⟨ks, hks⟩ := hModShift 0 s
      obtain ⟨kt, hkt⟩ := hModShift 0 t
      rw [zero_add] at hks hkt
      set s₀ := s - (ks : ℝ) * (2 * Real.pi)
      set t₀ := t - (kt : ℝ) * (2 * Real.pi)
      let w_u : ℝ × ℝ :=
        ((1 / 2) * Real.cos ((Real.pi / 2) * u), (1 / 2) * Real.sin ((Real.pi / 2) * u))
      have hs_eq : frame6TauSum τ₁ (s, (0, 0)) = frame6TauSum τ₁ (s₀, (0, 0)) := by
        have hs : s = s₀ + (ks : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
        conv_lhs => rw [hs]
        exact hPerEval (fun θ => frame6TauSum τ₁ (θ, (0, 0))) (fun θ => hTS_per θ (0, 0)) ks s₀
      have ht_eq : frame6TauSum τ₁ (t, w_u) = frame6TauSum τ₁ (t₀, w_u) := by
        have ht : t = t₀ + (kt : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
        conv_lhs => rw [ht]
        exact hPerEval (fun θ => frame6TauSum τ₁ (θ, w_u)) (fun θ => hTS_per θ w_u) kt t₀
      change frame6TauSum τ₁ (s, (0, 0)) = frame6TauSum τ₁ (t, w_u) at heq
      rw [hs_eq, ht_eq] at heq
      have hw0 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by simp [openDisk2]
      have hw_sq : w_u.1 ^ 2 + w_u.2 ^ 2 = 1 / 4 := by
        dsimp [w_u]
        nlinarith [Real.cos_sq_add_sin_sq ((Real.pi / 2) * u)]
      have hwu : w_u ∈ openDisk2 1 := by simp [openDisk2, hw_sq]; norm_num
      have hinj := hTS_inj ⟨hks, hw0⟩ ⟨hkt, hwu⟩ heq
      have hw_eq : ((0 : ℝ), (0 : ℝ)) = w_u := congr_arg Prod.snd hinj
      rw [← hw_eq] at hw_sq
      norm_num at hw_sq

  
  have hSub_open : ∀ {z_a z_b : ℝ}, -1 / 2 ≤ z_a → z_b ≤ 1 / 2 →
      subBox z_a z_b ⊆ openBandBox3 := by
    intro z_a z_b hza hzb p hp
    rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hSub_nonRe : ∀ {z_a z_b : ℝ}, -1 / 2 ≤ z_a → z_b ≤ 1 / 2 →
      subBox z_a z_b ⊆ Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    intro z_a z_b hza hzb p hp
    rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

  have hTau1_avoid : ∀ {z₁ z_a z_b : ℝ},
      |z₁| < 1 / 2 → -1 / 2 ≤ z_a → z_b ≤ 1 / 2 →
      (1 / 8) * z₁ ∉ Set.Ioo z_a z_b →
      ∀ s : ℝ, τ₁ (s, (0, z₁)) ∉ frame6BetaBoxSheared '' subBox z_a z_b := by
    intro z₁ z_a z_b hz₁ hza hzb hz_out s hmem
    obtain ⟨k, hk⟩ := hModShift (-(3 / 2) * frame6Delta1) s
    set s₀ := s - (k : ℝ) * (2 * Real.pi)
    have hs_eq : τ₁ (s, (0, z₁)) = τ₁ (s₀, (0, z₁)) := by
      have hs : s = s₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
      conv_lhs => rw [hs]
      exact hPerEval (fun u => τ₁ (u, (0, z₁))) (fun u => hTau1_per u (0, z₁)) k s₀
    have hz₁_abs := abs_lt.mp hz₁
    have hz₁_Ioo : z₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [hs_eq, ← hT1_slice s₀ z₁ hz₁_Ioo] at hmem
    rcases le_or_gt s₀ ((3 / 2) * frame6Delta1) with hcol | hnon
    · have hw : ((0 : ℝ), z₁) ∈ openDisk2 1 := by
        simp only [openDisk2, Set.mem_setOf]; nlinarith [hz₁_abs.1, hz₁_abs.2]
      rw [hCol1' s₀ ⟨hk.1, hcol⟩ (0, z₁) hw] at hmem
      rcases hmem with ⟨p, hp, heq⟩
      have hq_box : (s₀ / frame6Delta1, (-3 / 4 + (1 / 8 : ℝ) * 0, (1 / 8) * z₁)) ∈
          openBandBox3 := by
        refine ⟨⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
        · rw [lt_div_iff₀ hDel1_pos]; linarith [hk.1, hDel1_pos]
        · rw [div_lt_iff₀ hDel1_pos]; linarith [hcol, hDel1_pos]
      have hp_eq := hBox_inj (hSub_open hza hzb hp) hq_box heq
      have hz_eq : p.2.2 = (1 / 8) * z₁ := congr_arg (fun x => x.2.2) hp_eq
      exact hz_out (hz_eq ▸ hp.2.2)
    · have hw2 : ((0 : ℝ), 2 * z₁) ∈ openDisk2 1 := by
        simp only [openDisk2, Set.mem_setOf]; nlinarith [hz₁_abs.1, hz₁_abs.2]
      have hs₀_Icc : s₀ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1) :=
        ⟨le_of_lt hnon, by linarith [hk.2]⟩
      have hnot := hNonRe1' s₀ hs₀_Icc (0, 2 * z₁) hw2
      have harg : ((1 / 2 : ℝ) * 0, (1 / 2 : ℝ) * (2 * z₁)) = (0, z₁) := by ext <;> ring
      rw [harg] at hnot
      exact hnot (Set.image_mono (hSub_nonRe hza hzb) hmem)

  have hTau2_avoid : ∀ {z_c z_a z_b : ℝ},
      |z_c| < 1 / 16 → -1 / 2 ≤ z_a → z_b ≤ 1 / 2 →
      -z_c ∉ Set.Ioo z_a z_b →
      ∀ t : ℝ, frame6Tau2 (-t, (1 / 4, z_c)) ∉ frame6BetaBoxSheared '' subBox z_a z_b := by
    intro z_c z_a z_b hzc hza hzb hz_out t hmem
    obtain ⟨k, hk⟩ := hModShift (-(3 / 2) * frame6Delta2) t
    set t₀ := t - (k : ℝ) * (2 * Real.pi)
    have ht_eq : frame6Tau2 (-t, (1 / 4, z_c)) = frame6Tau2 (-t₀, (1 / 4, z_c)) := by
      have ht : -t = -t₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [t₀]; push_cast; ring
      conv_lhs => rw [ht]
      exact hPerEval (fun φ => frame6Tau2 (φ, (1 / 4, z_c)))
        (fun φ => hT2_per φ (1 / 4, z_c)) (-k) (-t₀)
    have hzc_abs := abs_lt.mp hzc
    rw [ht_eq, ← hT2_slice (-t₀) z_c] at hmem
    rcases le_or_gt t₀ ((3 / 2) * frame6Delta2) with hcol | hnon
    · have hw : ((0 : ℝ), -8 * z_c) ∈ openDisk2 1 := by
        simp only [openDisk2, Set.mem_setOf]; nlinarith [hzc_abs.1, hzc_abs.2]
      have harg : (-t₀, ((1 / 4 : ℝ), z_c)) =
          ((-1 : ℝ) * t₀, (1 / 4 + (1 / 8 : ℝ) * 0, (1 / 8 : ℝ) * (-1 : ℝ) * (-8 * z_c))) := by
        ext <;> simp <;> ring
      rw [harg, hCol2' t₀ ⟨hk.1, hcol⟩ (0, -8 * z_c) hw] at hmem
      rcases hmem with ⟨p, hp, heq⟩
      have hq_box : (-t₀ / frame6Delta2, (3 / 4 - (1 / 8 : ℝ) * 0, (1 / 8 : ℝ) * (-8 * z_c))) ∈
          openBandBox3 := by
        refine ⟨⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
        · rw [lt_div_iff₀ hDel2_pos]; linarith [hcol, hDel2_pos]
        · rw [div_lt_iff₀ hDel2_pos]; linarith [hk.1, hDel2_pos]
      have hp_eq := hBox_inj (hSub_open hza hzb hp) hq_box heq
      have hz_eq : p.2.2 = -z_c := by
        have h := congr_arg (fun x => x.2.2) hp_eq
        dsimp at h; linarith
      exact hz_out (hz_eq ▸ hp.2.2)
    · have hw2 : ((0 : ℝ), -16 * z_c) ∈ openDisk2 1 := by
        simp only [openDisk2, Set.mem_setOf]; nlinarith [hzc_abs.1, hzc_abs.2]
      have ht₀_Icc : t₀ ∈ Set.Icc ((3 / 2) * frame6Delta2) (2 * Real.pi - (3 / 2) * frame6Delta2) :=
        ⟨le_of_lt hnon, by linarith [hk.2]⟩
      have hnot := hNonRe2' t₀ ht₀_Icc (0, -16 * z_c) hw2
      have harg : ((-1 : ℝ) * t₀,
          (1 / 4 + (1 / 16 : ℝ) * 0, (1 / 16 : ℝ) * (-1 : ℝ) * (-16 * z_c))) =
          (-t₀, (1 / 4, z_c)) := by ext <;> simp <;> ring
      rw [harg] at hnot
      exact hnot (Set.image_mono (hSub_nonRe hza hzb) hmem)

  
  have hCrossNe : ∀ (s t : ℝ) (w₁ w₂ : ℝ × ℝ),
      w₁ ∈ openDisk2 1 → w₂ ∈ openDisk2 1 →
      τ₁ (s, w₁) ≠ frame6Tau2 (t, w₂) := by
    intro s t w₁ w₂ hw₁ hw₂ heq
    exact Set.disjoint_left.mp hDisj12 ⟨(s, w₁), ⟨Set.mem_univ _, hw₁⟩, rfl⟩
      ⟨(t, w₂), ⟨Set.mem_univ _, hw₂⟩, heq.symm⟩
  have hRin_eq_T2 : ∀ t : ℝ, R_in.curve t = frame6Tau2 (t, (0, 0)) := by
    intro t
    rw [hRin t]
    unfold frame6Tau2
    congr 1 <;> ring
  have hTau1_diff_w : ∀ (s t : ℝ) (w₁ w₂ : ℝ × ℝ),
      w₁ ∈ openDisk2 1 → w₂ ∈ openDisk2 1 → w₁ ≠ w₂ →
      τ₁ (s, w₁) ≠ τ₁ (t, w₂) := by
    intro s t w₁ w₂ hw₁ hw₂ hne heq
    obtain ⟨ks, hks⟩ := hModShift 0 s
    obtain ⟨kt, hkt⟩ := hModShift 0 t
    rw [zero_add] at hks hkt
    set s₀ := s - (ks : ℝ) * (2 * Real.pi)
    set t₀ := t - (kt : ℝ) * (2 * Real.pi)
    have hs_eq : τ₁ (s, w₁) = τ₁ (s₀, w₁) := by
      have hs : s = s₀ + (ks : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
      conv_lhs => rw [hs]
      exact hPerEval (fun u => τ₁ (u, w₁)) (fun u => hTau1_per u w₁) ks s₀
    have ht_eq : τ₁ (t, w₂) = τ₁ (t₀, w₂) := by
      have ht : t = t₀ + (kt : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
      conv_lhs => rw [ht]
      exact hPerEval (fun u => τ₁ (u, w₂)) (fun u => hTau1_per u w₂) kt t₀
    rw [hs_eq, ht_eq] at heq
    exact hne (congr_arg Prod.snd (hTau1_inj ⟨hks, hw₁⟩ ⟨hkt, hw₂⟩ heq))

  let C₁ : ℝ → R3 := fun s => τ₁ (s, (0, 0))
  let C₂ : ℝ → R3 := fun s => frame6Tau2 (-s, (1 / 4, 0))
  let Γ_band : ℝ → R3 := fun θ => frame6BetaBoxSheared ((br2D θ).1, ((br2D θ).2, 0))
  let C₁' : ℝ → R3 := fun t => τ₁ (t, (0, 1 / 4))
  let C₂' : ℝ → R3 := fun t => frame6Tau2 (-t, (1 / 4, -1 / 32))
  let Γ_band' : ℝ → R3 := fun t => frame6BetaBoxSheared ((br2D t).1, ((br2D t).2, 1 / 32))

  have hLk11 : gaussLinking C₁ C₁' = 0 := by
    let γ₁ : ℝ × ℝ → R3 := fun p => τ₁ (p.2, (0, 0))
    let γ₂ : ℝ × ℝ → R3 := fun p => τ₁ (p.2, ((1 - p.1) * (1 / 2), p.1 * (1 / 4)))
    have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := hTau1_sm.comp (contDiff_snd.prodMk contDiff_const)
    have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      hTau1_sm.comp (contDiff_snd.prodMk
        (((contDiff_const.sub contDiff_fst).mul contDiff_const).prodMk
          (contDiff_fst.mul contDiff_const)))
    have h_hom := hGauss γ₁ γ₂ hγ₁_sm (fun _ s => hTau1_per s (0, 0)) hγ₂_sm
      (fun u t => hTau1_per t _) ?_
    · have h1_2 : (fun t => γ₂ (1, t)) = C₁' := by funext t; dsimp [γ₂, C₁']; norm_num
      have h0_1 : (fun s => γ₁ (0, s)) = B_init.curve := funext hTau1_core
      have h0_2 : (fun t => γ₂ (0, t)) = fun t => τ₁ (t, (1 / 2, 0)) := by
        funext t; dsimp [γ₂]; norm_num
      change gaussLinking (fun s => γ₁ (1, s)) C₁' = 0
      rw [← h1_2, h_hom, h0_1, h0_2, hTau1_lk]
      norm_num
    · intro u hu s t
      have hw0 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by simp [openDisk2]
      have hwu : ((1 - u) * (1 / 2), u * (1 / 4)) ∈ openDisk2 1 := by
        simp only [openDisk2, Set.mem_setOf]; nlinarith [hu.1, hu.2]
      have hne : ((0 : ℝ), (0 : ℝ)) ≠ ((1 - u) * (1 / 2), u * (1 / 4)) := by
        intro heq
        have h1 : (0 : ℝ) = (1 - u) * (1 / 2) := congr_arg Prod.fst heq
        have h2 : (0 : ℝ) = u * (1 / 4) := congr_arg Prod.snd heq
        linarith
      exact hTau1_diff_w s t _ _ hw0 hwu hne

  have hLk12 : gaussLinking C₁ C₂' = -1 := by
    let γ₁ : ℝ × ℝ → R3 := fun p => τ₁ (p.2, (0, 0))
    let γ₂ : ℝ × ℝ → R3 := fun p => frame6Tau2 (-p.2, (p.1 * (1 / 4), -p.1 * (1 / 32)))
    have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := hTau1_sm.comp (contDiff_snd.prodMk contDiff_const)
    have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      hT2_sm.comp (contDiff_snd.neg.prodMk
        ((contDiff_fst.mul contDiff_const).prodMk (contDiff_fst.neg.mul contDiff_const)))
    have hγ₂_per : ∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t) := by
      intro u t
      dsimp [γ₂]
      have : -(t + 2 * Real.pi) = -t - 2 * Real.pi := by ring
      rw [this, ← hT2_per (-t - 2 * Real.pi) _]
      congr 1; ext <;> simp <;> ring
    have h_hom := hGauss γ₁ γ₂ hγ₁_sm (fun _ s => hTau1_per s (0, 0)) hγ₂_sm hγ₂_per ?_
    · have h1_2 : (fun t => γ₂ (1, t)) = C₂' := by funext t; dsimp [γ₂, C₂']; norm_num
      have h0_1 : (fun s => γ₁ (0, s)) = B_init.curve := funext hTau1_core
      have h0_2 : (fun t => γ₂ (0, t)) = fun t => R_in.curve (-t) := by
        funext t; dsimp [γ₂]; simp [hRin_eq_T2 (-t)]
      change gaussLinking (fun s => γ₁ (1, s)) C₂' = -1
      rw [← h1_2, h_hom, h0_1, h0_2,
        hRev B_init.curve R_in.curve B_init.smooth R_in.smooth R_in.periodic ?_, hLk]
      intro s t
      rw [← hTau1_core s, hRin_eq_T2 t]
      exact hCrossNe s t (0, 0) (0, 0) (by simp [openDisk2]) (by simp [openDisk2])
    · intro u hu s t
      exact hCrossNe s (-t) (0, 0) (u * (1 / 4), -u * (1 / 32)) (by simp [openDisk2])
        (by simp only [openDisk2, Set.mem_setOf]; nlinarith [hu.1, hu.2])

  have hLk21 : gaussLinking C₂ C₁' = -1 := by
    let γ₁ : ℝ × ℝ → R3 := fun p => frame6Tau2 (-p.2, (p.1 * (1 / 4), 0))
    let γ₂ : ℝ × ℝ → R3 := fun p => τ₁ (p.2, (0, p.1 * (1 / 4)))
    have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ :=
      hT2_sm.comp (contDiff_snd.neg.prodMk
        ((contDiff_fst.mul contDiff_const).prodMk contDiff_const))
    have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      hTau1_sm.comp (contDiff_snd.prodMk
        (contDiff_const.prodMk (contDiff_fst.mul contDiff_const)))
    have hγ₁_per : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) := by
      intro u s
      dsimp [γ₁]
      have : -(s + 2 * Real.pi) = -s - 2 * Real.pi := by ring
      rw [this, ← hT2_per (-s - 2 * Real.pi) _]
      congr 1; ext <;> simp <;> ring
    have h_hom := hGauss γ₁ γ₂ hγ₁_sm hγ₁_per hγ₂_sm (fun u t => hTau1_per t _) ?_
    · have h1_1 : (fun s => γ₁ (1, s)) = C₂ := by funext s; dsimp [γ₁, C₂]; norm_num
      have h1_2 : (fun t => γ₂ (1, t)) = C₁' := by funext t; dsimp [γ₂, C₁']; norm_num
      have h0_1 : (fun s => γ₁ (0, s)) = fun s => R_in.curve (-s) := by
        funext s; dsimp [γ₁]; simp [hRin_eq_T2 (-s)]
      have h0_2 : (fun t => γ₂ (0, t)) = B_init.curve := by
        funext t; dsimp [γ₂]; simp [hTau1_core t]
      have hNeBR : ∀ s t : ℝ, B_init.curve s ≠ R_in.curve t := by
        intro s t
        rw [← hTau1_core s, hRin_eq_T2 t]
        exact hCrossNe s t (0, 0) (0, 0) (by simp [openDisk2]) (by simp [openDisk2])
      rw [← h1_1, ← h1_2, h_hom, h0_1, h0_2,
        hSymm (fun s => R_in.curve (-s)) B_init.curve (R_in.smooth.comp contDiff_id.neg)
          B_init.smooth (fun s t => (hNeBR t (-s)).symm),
        hRev B_init.curve R_in.curve B_init.smooth R_in.smooth R_in.periodic hNeBR, hLk]
    · intro u hu s t heq
      exact hCrossNe t (-s) (0, u * (1 / 4)) (u * (1 / 4), 0)
        (by simp only [openDisk2, Set.mem_setOf]; nlinarith [hu.1, hu.2])
        (by simp only [openDisk2, Set.mem_setOf]; nlinarith [hu.1, hu.2]) heq.symm

  
  
  
  let U₀ : Set (ℝ × (ℝ × ℝ)) := subBox (-1 / 64) (1 / 64)
  let U_plus : Set (ℝ × (ℝ × ℝ)) := subBox (1 / 64) (3 / 64)

  have hC₁_sm : ContDiff ℝ (⊤ : ℕ∞) C₁ := hTau1_sm.comp (contDiff_id.prodMk contDiff_const)
  have hC₂_sm : ContDiff ℝ (⊤ : ℕ∞) C₂ := hT2_sm.comp (contDiff_id.neg.prodMk contDiff_const)
  have hC₁p_sm : ContDiff ℝ (⊤ : ℕ∞) C₁' := hTau1_sm.comp (contDiff_id.prodMk contDiff_const)
  have hC₂p_sm : ContDiff ℝ (⊤ : ℕ∞) C₂' := hT2_sm.comp (contDiff_id.neg.prodMk contDiff_const)
  let p₀ : ℝ → ℝ × (ℝ × ℝ) := fun θ => ((br2D θ).1, ((br2D θ).2, (0 : ℝ)))
  let p_plus : ℝ → ℝ × (ℝ × ℝ) := fun θ => ((br2D θ).1, ((br2D θ).2, (1 / 32 : ℝ)))
  have hp₀_sm : ContDiff ℝ (⊤ : ℕ∞) p₀ :=
    (contDiff_fst.comp hBr_sm).prodMk ((contDiff_snd.comp hBr_sm).prodMk contDiff_const)
  have hp_plus_sm : ContDiff ℝ (⊤ : ℕ∞) p_plus :=
    (contDiff_fst.comp hBr_sm).prodMk ((contDiff_snd.comp hBr_sm).prodMk contDiff_const)
  have hΓb_sm : ContDiff ℝ (⊤ : ℕ∞) Γ_band := hBox_sm.comp hp₀_sm
  have hΓbp_sm : ContDiff ℝ (⊤ : ℕ∞) Γ_band' := hBox_sm.comp hp_plus_sm

  have hC₂_per : ∀ s : ℝ, C₂ (s + 2 * Real.pi) = C₂ s := by
    intro s; dsimp [C₂]
    have : -(s + 2 * Real.pi) = -s - 2 * Real.pi := by ring
    rw [this, ← hT2_per (-s - 2 * Real.pi) _]; congr 1; ext <;> simp <;> ring
  have hC₂p_per : ∀ t : ℝ, C₂' (t + 2 * Real.pi) = C₂' t := by
    intro t; dsimp [C₂']
    have : -(t + 2 * Real.pi) = -t - 2 * Real.pi := by ring
    rw [this, ← hT2_per (-t - 2 * Real.pi) _]; congr 1; ext <;> simp <;> ring

  have hp₀_mem : ∀ θ : ℝ, p₀ θ ∈ U₀ := by
    intro θ
    obtain ⟨h1, h2⟩ := hBr_mem θ
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by norm_num, by norm_num⟩⟩
  have hp_plus_mem : ∀ θ : ℝ, p_plus θ ∈ U_plus := by
    intro θ
    obtain ⟨h1, h2⟩ := hBr_mem θ
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by norm_num, by norm_num⟩⟩

  have hC₁_av : ∀ s : ℝ, C₁ s ∉ frame6BetaBoxSheared '' U_plus :=
    hTau1_avoid (by norm_num) (by norm_num) (by norm_num) (by simp)
  have hC₁p_av : ∀ t : ℝ, C₁' t ∉ frame6BetaBoxSheared '' U₀ :=
    hTau1_avoid (by norm_num) (by norm_num) (by norm_num)
      (by intro h; simp only [Set.mem_Ioo] at h; linarith)
  have hC₂_av : ∀ s : ℝ, C₂ s ∉ frame6BetaBoxSheared '' U_plus :=
    hTau2_avoid (by norm_num) (by norm_num) (by norm_num) (by simp)
  have hC₂p_av : ∀ t : ℝ, C₂' t ∉ frame6BetaBoxSheared '' U₀ :=
    hTau2_avoid (by norm_num) (by norm_num) (by norm_num)
      (by intro h; simp only [Set.mem_Ioo] at h; linarith)
  have hΓbp_av_U₀ : ∀ t : ℝ, Γ_band' t ∉ frame6BetaBoxSheared '' U₀ := by
    rintro t ⟨q, hq, heq⟩
    have hq_eq := hBox_inj (hSub_open (by norm_num) (by norm_num) hq)
      (hSub_open (by norm_num) (by norm_num) (hp_plus_mem t)) heq
    have hz : q.2.2 = 1 / 32 := congr_arg (fun x => x.2.2) hq_eq
    linarith [hq.2.2.2, hz]

  
  have hLk_b1p : gaussLinking Γ_band C₁' = 0 :=
    hSubBoxZero (-1 / 64) (1 / 64) (by norm_num) p₀ hp₀_sm
      (fun θ => by simp [p₀, hBr_per θ]) hp₀_mem C₁' hC₁p_sm
      (fun t => hTau1_per t (0, 1 / 4)) hC₁p_av
  have hLk_b2p : gaussLinking Γ_band C₂' = 0 :=
    hSubBoxZero (-1 / 64) (1 / 64) (by norm_num) p₀ hp₀_sm
      (fun θ => by simp [p₀, hBr_per θ]) hp₀_mem C₂' hC₂p_sm hC₂p_per hC₂p_av
  have hLk_bbp : gaussLinking Γ_band Γ_band' = 0 :=
    hSubBoxZero (-1 / 64) (1 / 64) (by norm_num) p₀ hp₀_sm
      (fun θ => by simp [p₀, hBr_per θ]) hp₀_mem Γ_band' hΓbp_sm
      (fun t => by simp [Γ_band', hBr_per t]) hΓbp_av_U₀
  have hLk_bp1 : gaussLinking Γ_band' C₁ = 0 :=
    hSubBoxZero (1 / 64) (3 / 64) (by norm_num) p_plus hp_plus_sm
      (fun θ => by simp [p_plus, hBr_per θ]) hp_plus_mem C₁ hC₁_sm
      (fun s => hTau1_per s (0, 0)) hC₁_av
  have hLk_bp2 : gaussLinking Γ_band' C₂ = 0 :=
    hSubBoxZero (1 / 64) (3 / 64) (by norm_num) p_plus hp_plus_sm
      (fun θ => by simp [p_plus, hBr_per θ]) hp_plus_mem C₂ hC₂_sm hC₂_per hC₂_av
  have hLk22 : gaussLinking C₂ C₂' = 0 :=
    hHoriz C₂ C₂' hC₂_sm hC₂p_sm ⟨(3 / 16) * (1 / 4),
      fun _ => by simp [C₂, frame6Tau2, BraidClosure.mkR3],
      fun _ => by simp [C₂', frame6Tau2, BraidClosure.mkR3]⟩

  
  have hNe11 : ∀ s t : ℝ, C₁ s ≠ C₁' t := fun s t =>
    hTau1_diff_w s t (0, 0) (0, 1 / 4) (by simp [openDisk2])
      (by simp [openDisk2]; norm_num) (by intro h; have := congr_arg Prod.snd h; norm_num at this)
  have hNe12 : ∀ s t : ℝ, C₁ s ≠ C₂' t := fun s t =>
    hCrossNe s (-t) (0, 0) (1 / 4, -1 / 32) (by simp [openDisk2])
      (by simp [openDisk2]; norm_num)
  have hNe1b : ∀ s t : ℝ, C₁ s ≠ Γ_band' t := fun s t heq =>
    hC₁_av s ⟨p_plus t, hp_plus_mem t, heq.symm⟩
  have hNe21 : ∀ s t : ℝ, C₂ s ≠ C₁' t := fun s t heq =>
    hCrossNe t (-s) (0, 1 / 4) (1 / 4, 0) (by simp [openDisk2]; norm_num)
      (by simp [openDisk2]; norm_num) heq.symm
  have hNe22 : ∀ s t : ℝ, C₂ s ≠ C₂' t := by
    intro s t heq
    have h0 : (C₂ s) 0 = (C₂' t) 0 := congr_arg (fun v : R3 => v 0) heq
    have h1 : (C₂ s) 1 = (C₂' t) 1 := congr_arg (fun v : R3 => v 1) heq
    simp only [C₂, C₂', frame6Tau2, BraidClosure.mkR3, WithLp.ofLp_toLp] at h0 h1
    change (3 / 4 + (1 / 16 : ℝ) * 0) * Real.cos (-s) =
      (3 / 4 + (1 / 16 : ℝ) * (-1 / 32)) * Real.cos (-t) at h0
    change (3 / 4 + (1 / 16 : ℝ) * 0) * Real.sin (-s) =
      (3 / 4 + (1 / 16 : ℝ) * (-1 / 32)) * Real.sin (-t) at h1
    have hsq : ((3 / 4 + (1 / 16 : ℝ) * 0) * Real.cos (-s)) ^ 2 +
        ((3 / 4 + (1 / 16 : ℝ) * 0) * Real.sin (-s)) ^ 2 =
        ((3 / 4 + (1 / 16 : ℝ) * (-1 / 32)) * Real.cos (-t)) ^ 2 +
        ((3 / 4 + (1 / 16 : ℝ) * (-1 / 32)) * Real.sin (-t)) ^ 2 := by rw [h0, h1]
    nlinarith [Real.cos_sq_add_sin_sq (-s), Real.cos_sq_add_sin_sq (-t), hsq]
  have hNe2b : ∀ s t : ℝ, C₂ s ≠ Γ_band' t := fun s t heq =>
    hC₂_av s ⟨p_plus t, hp_plus_mem t, heq.symm⟩
  have hNeb1 : ∀ s t : ℝ, Γ_band s ≠ C₁' t := fun s t heq =>
    hC₁p_av t ⟨p₀ s, hp₀_mem s, heq⟩
  have hNeb2 : ∀ s t : ℝ, Γ_band s ≠ C₂' t := fun s t heq =>
    hC₂p_av t ⟨p₀ s, hp₀_mem s, heq⟩
  have hNebb : ∀ s t : ℝ, Γ_band s ≠ Γ_band' t := fun s t heq =>
    hΓbp_av_U₀ t ⟨p₀ s, hp₀_mem s, heq⟩

  
  let γ₀ : ℝ → R3 := fun θ => frame6TauSum τ₁ (θ, (0, 0))
  let γ_push : ℝ → R3 := fun θ => frame6TauSum τ₁ (θ, (0, 1 / 2))
  have hγp_sm : ContDiff ℝ (⊤ : ℕ∞) γ_push := hTS_sm.comp (contDiff_id.prodMk contDiff_const)
  have hγp_cases : ∀ t : ℝ,
      (∃ u : ℝ, γ_push t = C₁' u) ∨
      (∃ u : ℝ, γ_push t = C₂' u) ∨
      γ_push t ∈ frame6BetaBoxSheared '' U_plus := by
    intro t
    obtain ⟨k, hk⟩ := hModShift 0 t
    rw [zero_add] at hk
    set t₀ := t - (k : ℝ) * (2 * Real.pi)
    have ht_eq : γ_push t = γ_push t₀ := by
      have ht : t = t₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
      conv_lhs => rw [ht]
      exact hPerEval γ_push (fun θ => hTS_per θ (0, 1 / 2)) k t₀
    rw [ht_eq]
    obtain ⟨hq0, hq1, hq2, hq3⟩ := hTS_br (0, 1 / 2) (by simp [openDisk2]; norm_num)
    rcases le_total t₀ (Real.pi / 2) with h1 | h1
    · left
      refine ⟨frame6Sigma1 t₀, ?_⟩
      dsimp [γ_push, C₁']
      rw [hq0 t₀ ⟨hk.1, h1⟩]
      have : ((1 / 2 : ℝ) * 0, (1 / 2 : ℝ) * (1 / 2)) = (0, 1 / 4) := by ext <;> norm_num
      rw [this, hT1_slice _ (1 / 4) ⟨by norm_num, by norm_num⟩]
    · rcases le_total t₀ Real.pi with h2 | h2
      · right; right
        dsimp [γ_push]
        rw [hq1 t₀ ⟨h1, h2⟩]
        have hg_mem : (frame6Gamma1Sheared t₀).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
            (frame6Gamma1Sheared t₀).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
          rcases eq_or_lt_of_le h1 with heq1 | hgt
          · rw [← heq1, hG1_0]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
          · rcases eq_or_lt_of_le h2 with heq2 | hlt
            · rw [heq2, hG1_1]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
            · obtain ⟨hm1, hm2⟩ := hG1_mem t₀ ⟨hgt, hlt⟩
              exact ⟨⟨le_of_lt hm1.1, by linarith [hm1.2]⟩, hm2⟩
        refine ⟨((frame6Gamma1Sheared t₀).1, ((frame6Gamma1Sheared t₀).2, 1 / 32)),
          ⟨⟨by linarith [hg_mem.1.1], by linarith [hg_mem.1.2]⟩,
           ⟨by linarith [hg_mem.2.1], by linarith [hg_mem.2.2]⟩,
           ⟨by norm_num, by norm_num⟩⟩, ?_⟩
        congr 1; ext <;> simp <;> norm_num
      · rcases le_total t₀ (3 * Real.pi / 2) with h3 | h3
        · right; left
          refine ⟨frame6Sigma2 t₀, ?_⟩
          dsimp [γ_push, C₂']
          rw [hq2 t₀ ⟨h2, h3⟩]
          have : ((-1 : ℝ) * frame6Sigma2 t₀,
              (1 / 4 + (1 / 16 : ℝ) * 0, (1 / 16 : ℝ) * (-1 : ℝ) * (1 / 2))) =
              (-frame6Sigma2 t₀, (1 / 4, -1 / 32)) := by ext <;> norm_num
          rw [this, hT2_slice]
        · right; right
          dsimp [γ_push]
          rw [hq3 t₀ ⟨h3, le_of_lt hk.2⟩]
          have hg_mem : (frame6Gamma2Sheared t₀).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
              (frame6Gamma2Sheared t₀).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
            rcases eq_or_lt_of_le h3 with heq3 | hgt
            · rw [← heq3, hG2_0]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
            · obtain ⟨hm1, hm2⟩ := hG2_mem t₀ ⟨hgt, hk.2⟩
              exact ⟨⟨by linarith [hm1.1], le_of_lt hm1.2⟩, hm2⟩
          refine ⟨((frame6Gamma2Sheared t₀).1, ((frame6Gamma2Sheared t₀).2, 1 / 32)),
            ⟨⟨by linarith [hg_mem.1.1], by linarith [hg_mem.1.2]⟩,
             ⟨by linarith [hg_mem.2.1], by linarith [hg_mem.2.2]⟩,
             ⟨by norm_num, by norm_num⟩⟩, ?_⟩
          congr 1; ext <;> simp <;> norm_num

  have hDisj_C₁_push : ∀ s t : ℝ, C₁ s ≠ γ_push t := by
    intro s t heq
    rcases hγp_cases t with ⟨u, hu⟩ | ⟨u, hu⟩ | hmem
    · exact hNe11 s u (heq.trans hu)
    · exact hNe12 s u (heq.trans hu)
    · exact hC₁_av s (heq ▸ hmem)
  have hDisj_C₂_push : ∀ s t : ℝ, C₂ s ≠ γ_push t := by
    intro s t heq
    rcases hγp_cases t with ⟨u, hu⟩ | ⟨u, hu⟩ | hmem
    · exact hNe21 s u (heq.trans hu)
    · exact hNe22 s u (heq.trans hu)
    · exact hC₂_av s (heq ▸ hmem)
  have hDisj_b_push : ∀ θ t : ℝ, Γ_band θ ≠ γ_push t := by
    intro θ t heq
    rcases hγp_cases t with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨q, hq, hq_eq⟩
    · exact hNeb1 θ u (heq.trans hu)
    · exact hNeb2 θ u (heq.trans hu)
    · have hp_eq := hBox_inj (hSub_open (by norm_num) (by norm_num) (hp₀_mem θ))
        (hSub_open (by norm_num) (by norm_num) hq) (heq.trans hq_eq.symm)
      have hz : (0 : ℝ) = q.2.2 := congr_arg (fun x => x.2.2) hp_eq
      linarith [hq.2.2.1, hz]

  
  have hNorm0_1 : (fun s => τ₁ (s, (0, (1 / 2 : ℝ) * 0))) = C₁ := by
    funext s; dsimp [C₁]; congr 1; ext <;> norm_num
  have hNorm0_2 : (fun s => frame6Tau2 (-s, (1 / 4, -(1 / 16 : ℝ) * 0))) = C₂ := by
    funext s; dsimp [C₂]; congr 1; ext <;> norm_num
  have hNorm0_b : (fun θ =>
      frame6BetaBoxSheared ((br2D θ).1, ((br2D θ).2, (1 / 16 : ℝ) * 0))) = Γ_band := by
    funext θ; dsimp [Γ_band]; congr 1; ext <;> norm_num
  have hNormP_1 : (fun s => τ₁ (s, (0, (1 / 2 : ℝ) * (1 / 2)))) = C₁' := by
    funext s; dsimp [C₁']; congr 1; ext <;> norm_num
  have hNormP_2 : (fun s => frame6Tau2 (-s, (1 / 4, -(1 / 16 : ℝ) * (1 / 2)))) = C₂' := by
    funext s; dsimp [C₂']; congr 1; ext <;> norm_num
  have hNormP_b : (fun θ =>
      frame6BetaBoxSheared ((br2D θ).1, ((br2D θ).2, (1 / 16 : ℝ) * (1 / 2)))) = Γ_band' := by
    funext θ; dsimp [Γ_band']; congr 1; ext <;> norm_num

  have hExp0 : gaussLinking γ₀ γ_push =
      gaussLinking C₁ γ_push + gaussLinking C₂ γ_push + gaussLinking Γ_band γ_push := by
    have h := hSplit 0 ⟨by norm_num, by norm_num⟩ γ_push hγp_sm
      (fun s t => by rw [congr_fun hNorm0_1 s]; exact hDisj_C₁_push s t)
      (fun s t => by rw [congr_fun hNorm0_2 s]; exact hDisj_C₂_push s t)
      (fun θ t => by rw [congr_fun hNorm0_b θ]; exact hDisj_b_push θ t)
    rwa [hNorm0_1, hNorm0_2, hNorm0_b] at h

  have hExp_col : ∀ (A : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) A →
      (∀ s t : ℝ, A s ≠ γ_push t) →
      (∀ s t : ℝ, A s ≠ C₁' t) →
      (∀ s t : ℝ, A s ≠ C₂' t) →
      (∀ s t : ℝ, A s ≠ Γ_band' t) →
      gaussLinking A γ_push =
        gaussLinking A C₁' + gaussLinking A C₂' + gaussLinking A Γ_band' := by
    intro A hA hAp hA1 hA2 hAb
    rw [hSymm A γ_push hA hγp_sm hAp]
    have h := hSplit (1 / 2) ⟨by norm_num, by norm_num⟩ A hA
      (fun s t => by rw [congr_fun hNormP_1 s]; exact (hA1 t s).symm)
      (fun s t => by rw [congr_fun hNormP_2 s]; exact (hA2 t s).symm)
      (fun θ t => by rw [congr_fun hNormP_b θ]; exact (hAb t θ).symm)
    rw [hNormP_1, hNormP_2, hNormP_b] at h
    rw [h,
      hSymm C₁' A hC₁p_sm hA (fun s t => (hA1 t s).symm),
      hSymm C₂' A hC₂p_sm hA (fun s t => (hA2 t s).symm),
      hSymm Γ_band' A hΓbp_sm hA (fun s t => (hAb t s).symm)]

  have hRow1 : gaussLinking C₁ γ_push = -1 := by
    rw [hExp_col C₁ hC₁_sm hDisj_C₁_push hNe11 hNe12 hNe1b,
      hLk11, hLk12, hSymm C₁ Γ_band' hC₁_sm hΓbp_sm hNe1b, hLk_bp1]
    norm_num
  have hRow2 : gaussLinking C₂ γ_push = -1 := by
    rw [hExp_col C₂ hC₂_sm hDisj_C₂_push hNe21 hNe22 hNe2b,
      hLk21, hLk22, hSymm C₂ Γ_band' hC₂_sm hΓbp_sm hNe2b, hLk_bp2]
    norm_num
  have hRow3 : gaussLinking Γ_band γ_push = 0 := by
    rw [hExp_col Γ_band hΓb_sm hDisj_b_push hNeb1 hNeb2 hNebb,
      hLk_b1p, hLk_b2p, hLk_bbp]
    norm_num

  rw [hRot]
  change gaussLinking γ₀ γ_push = ((-2 : ℤ) : ℝ)
  rw [hExp0, hRow1, hRow2, hRow3]
  norm_num


theorem frame6_band_sum_witness_and_framing (hGauss : RBGGaussHomotopyInv)
    (hUpperZero : ∀ γ₁ γ₂ : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      DisjointUpperDiskBounds γ₁ γ₂ →
      gaussLinking γ₁ γ₂ = 0)
    (B_init G₆ R_in : Knot) (τ₁ : ℝ × (ℝ × ℝ) → R3)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hRin : IsInnerRLongitude R_in)
    (hB_rin : Disjoint (Set.range B_init.curve) rInTorus3)
    (hLk : gaussLinking B_init.curve R_in.curve = 1)
    (hTau1 : IsFramedTube B_init 0 τ₁)
    (hDisj12 : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (frame6Tau2 '' Set.prod Set.univ (openDisk2 1)))
    (hDisj1Av : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (rbgTorus3 ∪ Set.range G₆.curve))
    (hCol1 : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        τ₁ (θ, w) = frame6BetaBox (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)))
    (hNonRe1 : ∀ θ ∈ Set.Icc ((3 / 2) * frame6Delta1) (2 * Real.pi - (3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :
    ∃ B_sum : Knot,
      B_sum.curve = frame6BSumCurve B_init ∧
      IsFramedBandSum B_init 0 R_in 0 B_sum (-2) (rbgTorus3 ∪ Set.range G₆.curve) :=
by
  obtain ⟨hBox_sm, hBox_inj, hBox_det, hTau1', hTau2', hDisj12', hDisj1Av', hDisj2Av',
      hDisjBoxAv', hDisjBoxT2', hCol1', hNonRe1', hCol2', hNonRe2', hT1_slice, hT2_slice⟩ :=
    frame6_sheared_box_and_collar_tubes hGauss hUpperZero B_init G₆ R_in τ₁
      hG6 hRin hTau1 hDisj12 hDisj1Av hCol1 hNonRe1
  obtain ⟨hS1_sm, hS2_sm, hS1_pos, hS1_0, hS1_1, hS2_pos, hS2_0, hS2_1, hSig_germ,
      hG1_sm, hG2_sm, hG1_inj, hG2_inj, hG1_0, hG1_1, hG2_0, hG2_1,
      hG1_mem, hG2_mem, hG1_star, hG2_star, hGam_germ, hRec1, hRec2,
      hG1_imm, hG2_imm, hSt1_inj, hSt2_inj, hSt1_mem, hSt2_mem, hSt1_det, hSt2_det⟩ :=
    frame6_sheared_uturn_and_strip_regularity
  obtain ⟨B_sum, hBSum, hTS_sm, hTS_per, hTS_core, hTS_inj, hTS_det, hTS_br⟩ :=
    frame6_band_sum_tube_gluing_and_knot B_init R_in τ₁
      hBox_sm hBox_inj hBox_det hTau1' hTau2' hDisj12' hCol1' hNonRe1' hCol2' hNonRe2' hT2_slice
      hS1_sm hS2_sm hS1_pos hS1_0 hS1_1 hS2_pos hS2_0 hS2_1 hSig_germ
      hG1_sm hG2_sm hG1_0 hG1_1 hG2_0 hG2_1 hGam_germ hRec1 hRec2
      hG1_imm hG2_imm hSt1_inj hSt2_inj hSt1_mem hSt2_mem hSt1_det hSt2_det
  have hTS_lk :
      gaussLinking B_sum.curve (fun θ => frame6TauSum τ₁ (θ, (1 / 2, 0))) = ((-2 : ℤ) : ℝ) :=
    frame6_band_sum_self_framing_minus_two hGauss hUpperZero B_init R_in B_sum τ₁
      hRin hLk hTau1 hDisj12 hBox_sm hBox_inj hCol1' hNonRe1' hCol2' hNonRe2' hT1_slice hT2_slice
      hS1_sm hS2_sm hS1_pos hS1_0 hS1_1 hS2_pos hS2_0 hS2_1
      hG1_sm hG2_sm hG1_0 hG1_1 hG2_0 hG2_1 hG1_mem hG2_mem
      hTS_sm hTS_per hTS_core hTS_inj hTS_br
  have hTauSum : IsFramedTube B_sum (-2) (frame6TauSum τ₁) :=
    ⟨hTS_sm, hTS_per, hTS_core, hTS_inj, hTS_det, hTS_lk⟩
  have hDel1_pos : 0 < frame6Delta1 := by
    unfold frame6Delta1 frame6Delta2
    linarith [Real.pi_gt_three]
  have hDel1_lt : frame6Delta1 < Real.pi / 2 := by
    unfold frame6Delta1 frame6Delta2
    linarith [Real.pi_gt_three]
  have hDel2_pos : 0 < frame6Delta2 := by
    unfold frame6Delta2
    norm_num
  have hDel2_lt : frame6Delta2 < Real.pi / 2 := by
    unfold frame6Delta2
    linarith [Real.pi_gt_three]
  have hTh1 : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hTh2 : Real.pi / 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hTh3 : Real.pi < 3 * Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hTh4 : 3 * Real.pi / 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact ⟨B_sum, hBSum,
    frame6Tau1Sheared τ₁, frame6Tau2Sheared, frame6TauSum τ₁,
    (-1 : ℝ), frame6BetaBoxSheared,
    frame6Delta1, frame6Delta2, Real.pi / 2, Real.pi, 3 * Real.pi / 2,
    frame6Sigma1, frame6Sigma2, frame6Gamma1Sheared, frame6Gamma2Sheared,
    Or.inr rfl, hBox_sm, hBox_inj, hBox_det,
    hDel1_pos, hDel1_lt, hDel2_pos, hDel2_lt,
    hTh1, hTh2, hTh3, hTh4,
    hS1_sm, hS2_sm, hS1_pos, hS1_0, hS1_1, hS2_pos, hS2_0, hS2_1,
    hG1_sm, hG2_sm, hG1_inj, hG2_inj, hG1_0, hG1_1, hG2_0, hG2_1,
    hG1_mem, hG2_mem, hG1_star, hG2_star,
    hTau1', hTau2', hTauSum,
    hDisj12', hDisj1Av', hDisj2Av', hDisjBoxAv', hDisjBoxT2',
    hCol1', hNonRe1', hCol2', hNonRe2', hTS_br⟩


theorem frame6_iso_alpha_reparam_spec : (∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma1 s = Real.pi + f6IsoM1 * (s - Real.pi / 4) ∧
      frame6Sigma2 (Real.pi + s) = Real.pi + f6IsoM2 * (s - Real.pi / 4)) ∧
    (frame6Sigma1 0 = frame6Delta1 ∧
      frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1 ∧
      ∀ u ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 u) ∧
    (frame6Sigma2 Real.pi = frame6Delta2 ∧
      frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2 ∧
      ∀ u ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 u) ∧
    ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp ∧
    (∀ s : ℝ, 0 < deriv f6IsoAlphaSp s) ∧
    (∀ s : ℝ, f6IsoAlphaSp (s + 131) = f6IsoAlphaSp s + 2 * Real.pi) ∧
    (∀ s : ℝ, f6IsoAlphaSp (207 - s) = 5 * Real.pi / 2 - f6IsoAlphaSp s) ∧
    (∀ s ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps),
      f6IsoAlphaSp s = Real.pi / 4 + f6IsoM0 * (s - 38)) ∧
    (∀ s ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps),
      f6IsoAlphaSp s = 5 * Real.pi / 8 + f6IsoMBr * (s - (94 - f6IsoEps))) ∧
    f6IsoAlphaSp (765 / 8) ∈ Set.Ioo (Real.pi + Real.pi / 256) (Real.pi + Real.pi / 8) ∧
    (∀ s ∈ Set.Icc (765 / 8) (891 / 8),
      f6IsoAlphaSp s = 5 * Real.pi / 4 + f6IsoMBot * (s - 207 / 2)) :=
by
  
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_cont : Continuous symmStep := hSymm_smooth.continuous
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
  have hSymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 : (0 : ℝ) ≤ Real.smoothTransition x := Real.smoothTransition.nonneg x
    have h2 : Real.smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
    have h3 : (0 : ℝ) ≤ Real.smoothTransition (1 - x) := Real.smoothTransition.nonneg (1 - x)
    have h4 : Real.smoothTransition (1 - x) ≤ 1 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymm_symm : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    have harg : 1 - (1 - x) = x := by ring
    rw [harg]
    ring
  have hSymm_ramp : ∀ (a w : ℝ), w ≠ 0 →
      (∫ u in a..(a + w), symmStep ((u - a) / w)) = w / 2 := by
    intro a w hw
    let f : ℝ → ℝ := fun u => symmStep ((u - a) / w)
    have hf_cont : Continuous f :=
      hSymm_cont.comp ((continuous_id.sub continuous_const).div_const w)
    have hrefl := @intervalIntegral.integral_comp_sub_left ℝ _ _ a (a + w) f (2 * a + w)
    have hb1 : 2 * a + w - (a + w) = a := by ring
    have hb2 : 2 * a + w - a = a + w := by ring
    rw [hb1, hb2] at hrefl
    have hpt : ∀ u : ℝ, f (2 * a + w - u) = 1 - f u := by
      intro u
      dsimp [f]
      have harg : (2 * a + w - u - a) / w = 1 - (u - a) / w := by
        field_simp [hw]
        ring
      rw [harg, hSymm_symm]
    have hsub : (∫ u in a..(a + w), f (2 * a + w - u)) =
        w - ∫ u in a..(a + w), f u := by
      have hcongr : (∫ u in a..(a + w), f (2 * a + w - u)) =
          ∫ u in a..(a + w), ((1 : ℝ) - f u) :=
        intervalIntegral.integral_congr (fun u _ => hpt u)
      rw [hcongr, intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable a (a + w))
        (hf_cont.intervalIntegrable a (a + w)),
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    change (∫ u in a..(a + w), f u) = w / 2
    linarith [hrefl, hsub]
  
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hh0_pos : (0 : ℝ) < Real.pi / 512 := by positivity
  have hh0_ne : (Real.pi / 512 : ℝ) ≠ 0 := ne_of_gt hh0_pos
  have hBump_cont : Continuous frame6SigmaBump := by
    unfold frame6SigmaBump
    exact (hSymm_cont.comp ((continuous_id.sub continuous_const).div_const (Real.pi / 512))).mul
      (hSymm_cont.comp (((continuous_const.sub continuous_id).sub continuous_const).div_const
        (Real.pi / 512)))
  have hBump_nonneg : ∀ u : ℝ, 0 ≤ frame6SigmaBump u := by
    intro u
    unfold frame6SigmaBump
    exact mul_nonneg (hSymm_bounds _).1 (hSymm_bounds _).1
  have hBump_symm : ∀ u : ℝ, frame6SigmaBump (Real.pi / 2 - u) = frame6SigmaBump u := by
    intro u
    unfold frame6SigmaBump
    have harg : Real.pi / 2 - (Real.pi / 2 - u) - Real.pi / 512 = u - Real.pi / 512 := by ring
    rw [harg, mul_comm]
  have hBump_int1 : (∫ u in (0 : ℝ)..(Real.pi / 512), frame6SigmaBump u) = 0 := by
    have hcongr : Set.EqOn frame6SigmaBump (fun _ => (0 : ℝ))
        (Set.uIcc (0 : ℝ) (Real.pi / 512)) := by
      rw [Set.uIcc_of_le hh0_pos.le]
      intro u hu
      unfold frame6SigmaBump
      have hle : (u - Real.pi / 512) / (Real.pi / 512) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hh0_pos.le
      rw [hSymm_zero _ hle, zero_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp
  have hBump_int2 :
      (∫ u in (Real.pi / 512)..(Real.pi / 256), frame6SigmaBump u) = Real.pi / 1024 := by
    have hle_b : Real.pi / 512 ≤ Real.pi / 256 := by linarith [hpi_pos]
    have hcongr : Set.EqOn frame6SigmaBump
        (fun u => symmStep ((u - Real.pi / 512) / (Real.pi / 512)))
        (Set.uIcc (Real.pi / 512) (Real.pi / 256)) := by
      rw [Set.uIcc_of_le hle_b]
      intro u hu
      unfold frame6SigmaBump
      have hge : 1 ≤ (Real.pi / 2 - u - Real.pi / 512) / (Real.pi / 512) := by
        rw [le_div_iff₀ hh0_pos]
        linarith [hu.2, hpi_pos]
      rw [hSymm_one _ hge, mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    have h256 : (Real.pi / 256 : ℝ) = Real.pi / 512 + Real.pi / 512 := by ring
    rw [h256, hSymm_ramp (Real.pi / 512) (Real.pi / 512) hh0_ne]
    ring
  have hBump_int0_256 :
      (∫ u in (0 : ℝ)..(Real.pi / 256), frame6SigmaBump u) = Real.pi / 1024 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hBump_cont.intervalIntegrable 0 (Real.pi / 512))
      (hBump_cont.intervalIntegrable (Real.pi / 512) (Real.pi / 256)),
      hBump_int1, hBump_int2, zero_add]
  have hBump_int_s : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      intervalIntegral frame6SigmaBump 0 s MeasureTheory.volume = s - 3 * Real.pi / 1024 := by
    intro s hs
    change (∫ u in (0 : ℝ)..s, frame6SigmaBump u) = s - 3 * Real.pi / 1024
    have hmid : (∫ u in (Real.pi / 256)..s, frame6SigmaBump u) = s - Real.pi / 256 := by
      have hcongr : Set.EqOn frame6SigmaBump (fun _ => (1 : ℝ))
          (Set.uIcc (Real.pi / 256) s) := by
        rw [Set.uIcc_of_le hs.1]
        intro u hu
        unfold frame6SigmaBump
        have hge1 : 1 ≤ (u - Real.pi / 512) / (Real.pi / 512) := by
          rw [le_div_iff₀ hh0_pos]
          linarith [hu.1, hpi_pos]
        have hge2 : 1 ≤ (Real.pi / 2 - u - Real.pi / 512) / (Real.pi / 512) := by
          rw [le_div_iff₀ hh0_pos]
          linarith [hu.2, hs.2, hpi_pos]
        rw [hSymm_one _ hge1, hSymm_one _ hge2, mul_one]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hBump_cont.intervalIntegrable 0 (Real.pi / 256))
      (hBump_cont.intervalIntegrable (Real.pi / 256) s),
      hBump_int0_256, hmid]
    ring
  have hBump_tot :
      intervalIntegral frame6SigmaBump 0 (Real.pi / 2) MeasureTheory.volume =
        253 * Real.pi / 512 := by
    change (∫ u in (0 : ℝ)..(Real.pi / 2), frame6SigmaBump u) = 253 * Real.pi / 512
    have hmem_end : (Real.pi / 2 - Real.pi / 256 : ℝ) ∈
        Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256) :=
      ⟨by linarith [hpi_pos], le_rfl⟩
    have hleft : (∫ u in (0 : ℝ)..(Real.pi / 2 - Real.pi / 256), frame6SigmaBump u) =
        (Real.pi / 2 - Real.pi / 256) - 3 * Real.pi / 1024 :=
      hBump_int_s (Real.pi / 2 - Real.pi / 256) hmem_end
    have hright :
        (∫ u in (Real.pi / 2 - Real.pi / 256)..(Real.pi / 2), frame6SigmaBump u) =
          Real.pi / 1024 := by
      have hcongr : (∫ u in (Real.pi / 2 - Real.pi / 256)..(Real.pi / 2), frame6SigmaBump u) =
          ∫ u in (Real.pi / 2 - Real.pi / 256)..(Real.pi / 2),
            frame6SigmaBump (Real.pi / 2 - u) :=
        intervalIntegral.integral_congr (fun u _ => (hBump_symm u).symm)
      rw [hcongr, intervalIntegral.integral_comp_sub_left frame6SigmaBump (Real.pi / 2)]
      have hb1 : Real.pi / 2 - Real.pi / 2 = (0 : ℝ) := by ring
      have hb2 : Real.pi / 2 - (Real.pi / 2 - Real.pi / 256) = Real.pi / 256 := by ring
      rw [hb1, hb2, hBump_int0_256]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hBump_cont.intervalIntegrable 0 (Real.pi / 2 - Real.pi / 256))
      (hBump_cont.intervalIntegrable (Real.pi / 2 - Real.pi / 256) (Real.pi / 2)),
      hleft, hright]
    ring
  have hSigmaAux_aff : ∀ (δ s : ℝ),
      s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256) →
      frame6SigmaAux δ s =
        Real.pi +
          ((1 / 2) * δ +
            (2 * Real.pi - 2 * δ - (1 / 2) * δ * (Real.pi / 2)) / (253 * Real.pi / 512)) *
            (s - Real.pi / 4) := by
    intro δ s hs
    unfold frame6SigmaAux
    dsimp only []
    rw [hBump_tot, hBump_int_s s hs]
    field_simp [hpi_ne]
    ring
  have hSigmaAux_0 : ∀ δ : ℝ, frame6SigmaAux δ 0 = δ := by
    intro δ
    unfold frame6SigmaAux
    dsimp only []
    have h0 : intervalIntegral frame6SigmaBump 0 0 MeasureTheory.volume = 0 :=
      intervalIntegral.integral_same
    rw [h0]
    ring
  have hSigmaAux_end : ∀ δ : ℝ, frame6SigmaAux δ (Real.pi / 2) = 2 * Real.pi - δ := by
    intro δ
    unfold frame6SigmaAux
    dsimp only []
    rw [hBump_tot]
    field_simp [hpi_ne]
    ring
  have hSigmaAux_hasDeriv : ∀ (δ : ℝ), 0 < δ → δ < Real.pi / 4 → ∀ u : ℝ,
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (frame6SigmaAux δ) d u := by
    intro δ hδ_pos hδ_lt u
    let I_tot := intervalIntegral frame6SigmaBump 0 (Real.pi / 2) MeasureTheory.volume
    let C := (2 * Real.pi - 2 * δ - (1 / 2) * δ * (Real.pi / 2)) / I_tot
    have hC_pos : 0 < C := by
      dsimp [C, I_tot]
      rw [hBump_tot]
      apply div_pos
      · nlinarith [Real.pi_gt_three, Real.pi_lt_four, hδ_pos, hδ_lt]
      · positivity
    have hd_lin : HasDerivAt (fun s : ℝ => δ + (1 / 2) * δ * s) ((1 / 2) * δ * 1) u :=
      ((hasDerivAt_id u).const_mul ((1 / 2) * δ)).const_add δ
    have hd_int : HasDerivAt
        (fun s : ℝ => intervalIntegral frame6SigmaBump 0 s MeasureTheory.volume)
        (frame6SigmaBump u) u :=
      intervalIntegral.integral_hasDerivAt_right
        (hBump_cont.intervalIntegrable 0 u)
        (hBump_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u))
        hBump_cont.continuousAt
    refine ⟨(1 / 2) * δ * 1 + C * frame6SigmaBump u, ?_, hd_lin.add (hd_int.const_mul C)⟩
    have hnonneg : 0 ≤ C * frame6SigmaBump u := mul_nonneg hC_pos.le (hBump_nonneg u)
    linarith
  have hDelta1_pos : 0 < frame6Delta1 := by
    unfold frame6Delta1 frame6Delta2; positivity
  have hDelta1_lt : frame6Delta1 < Real.pi / 4 := by
    unfold frame6Delta1 frame6Delta2; linarith [Real.pi_gt_three, Real.pi_lt_four]
  have hDelta2_pos : 0 < frame6Delta2 := by
    unfold frame6Delta2; norm_num
  have hDelta2_lt : frame6Delta2 < Real.pi / 4 := by
    unfold frame6Delta2; linarith [Real.pi_gt_three]
  have hConj1 : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma1 s = Real.pi + f6IsoM1 * (s - Real.pi / 4) ∧
      frame6Sigma2 (Real.pi + s) = Real.pi + f6IsoM2 * (s - Real.pi / 4) := by
    intro s hs
    refine ⟨?_, ?_⟩
    · unfold frame6Sigma1 f6IsoM1
      exact hSigmaAux_aff frame6Delta1 s hs
    · unfold frame6Sigma2 f6IsoM2
      have harg : Real.pi + s - Real.pi = s := by ring
      rw [harg]
      exact hSigmaAux_aff frame6Delta2 s hs
  have hConj2 : frame6Sigma1 0 = frame6Delta1 ∧
      frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1 ∧
      ∀ u ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 u := by
    refine ⟨hSigmaAux_0 frame6Delta1, hSigmaAux_end frame6Delta1, ?_⟩
    intro u _
    obtain ⟨d, hd_pos, hd⟩ := hSigmaAux_hasDeriv frame6Delta1 hDelta1_pos hDelta1_lt u
    have hd1 : HasDerivAt frame6Sigma1 d u := hd
    rw [hd1.deriv]
    exact hd_pos
  have hConj3 : frame6Sigma2 Real.pi = frame6Delta2 ∧
      frame6Sigma2 (3 * Real.pi / 2) = 2 * Real.pi - frame6Delta2 ∧
      ∀ u ∈ Set.Icc Real.pi (3 * Real.pi / 2), 0 < deriv frame6Sigma2 u := by
    refine ⟨?_, ?_, ?_⟩
    · unfold frame6Sigma2
      rw [sub_self]
      exact hSigmaAux_0 frame6Delta2
    · unfold frame6Sigma2
      have harg : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
      rw [harg]
      exact hSigmaAux_end frame6Delta2
    · intro u _
      obtain ⟨d, hd_pos, hd⟩ :=
        hSigmaAux_hasDeriv frame6Delta2 hDelta2_pos hDelta2_lt (u - Real.pi)
      have hd_sub : HasDerivAt (fun x : ℝ => x - Real.pi) (1 - 0) u :=
        (hasDerivAt_id u).sub (hasDerivAt_const u Real.pi)
      have hd2 : HasDerivAt frame6Sigma2 (d * (1 - 0)) u := hd.comp u hd_sub
      rw [hd2.deriv]
      linarith
  
  have hM1_eq : f6IsoM1 = 1303 / 322 - (9 / 7254016) * Real.pi := by
    unfold f6IsoM1 frame6Delta1 frame6Delta2
    field_simp [hpi_ne]
    ring
  have hM1_lo : 4 < f6IsoM1 := by linarith [hM1_eq, Real.pi_gt_three, Real.pi_lt_four]
  have hM1_hi : f6IsoM1 < 41 / 10 := by linarith [hM1_eq, Real.pi_gt_three, Real.pi_lt_four]
  have hM1_ne : f6IsoM1 ≠ 0 := by linarith
  have hM0_pos : 0 < f6IsoM0 := by
    unfold f6IsoM0
    exact div_pos (by positivity) (by linarith)
  have hMBr_eq : f6IsoMBr = (512 / 2049) * Real.pi := by
    unfold f6IsoMBr f6IsoEps
    ring
  have hMBr_pos : 0 < f6IsoMBr := by rw [hMBr_eq]; positivity
  have hMBot_eq : f6IsoMBot = (7688 / 260223) * Real.pi := by
    unfold f6IsoMBot
    rw [hMBr_eq]
    unfold f6IsoEps
    ring
  have hMBot_pos : 0 < f6IsoMBot := by rw [hMBot_eq]; positivity
  have hMBr_sub_M0_pos : 0 < f6IsoMBr - f6IsoM0 := by
    unfold f6IsoM0
    rw [hMBr_eq]
    have h1 : (2 * Real.pi / 112) / f6IsoM1 < (2 * Real.pi / 112) / 4 := by
      have hnum : 0 < 2 * Real.pi / 112 := by positivity
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hnum, hM1_lo]
    linarith [hpi_pos]
  have hMBr_sub_M0_ne : f6IsoMBr - f6IsoM0 ≠ 0 := ne_of_gt hMBr_sub_M0_pos
  have hCCol_denom_pos : 0 < (28672 / 2049 : ℝ) * f6IsoM1 - 1 := by linarith [hM1_lo]
  have hCCol_denom_ne : (28672 / 2049 : ℝ) * f6IsoM1 - 1 ≠ 0 := ne_of_gt hCCol_denom_pos
  have hCCol_eq : f6IsoCCol =
      385023 / 4096 - (21 * f6IsoM1 - 229375 / 4096) / ((28672 / 2049) * f6IsoM1 - 1) := by
    have hfrac :
        (5 * Real.pi / 8 - (f6IsoAlpha0 + f6IsoM0 * (111 - f6IsoEps))) / (f6IsoMBr - f6IsoM0) =
          (21 * f6IsoM1 - 229375 / 4096) / ((28672 / 2049) * f6IsoM1 - 1) := by
      rw [div_eq_div_iff hMBr_sub_M0_ne hCCol_denom_ne]
      unfold f6IsoAlpha0 f6IsoM0
      rw [hMBr_eq]
      unfold f6IsoEps
      field_simp [hM1_ne]
      ring
    unfold f6IsoCCol
    rw [hfrac]
    unfold f6IsoEps
    ring
  have hCCol_lo : 934 / 10 < f6IsoCCol := by
    rw [hCCol_eq]
    have hq : (21 * f6IsoM1 - 229375 / 4096) / ((28672 / 2049) * f6IsoM1 - 1) <
        385023 / 4096 - 934 / 10 := by
      rw [div_lt_iff₀ hCCol_denom_pos]
      linarith [hM1_lo, hM1_hi]
    linarith
  have hCCol_hi : f6IsoCCol < 936 / 10 := by
    rw [hCCol_eq]
    have hq : 385023 / 4096 - 936 / 10 <
        (21 * f6IsoM1 - 229375 / 4096) / ((28672 / 2049) * f6IsoM1 - 1) := by
      rw [lt_div_iff₀ hCCol_denom_pos]
      linarith [hM1_lo, hM1_hi]
    linarith
  have hCCol_cancel :
      (f6IsoMBr - f6IsoM0) * (94 - f6IsoEps - f6IsoCCol) =
        5 * Real.pi / 8 - (f6IsoAlpha0 + f6IsoM0 * (111 - f6IsoEps)) := by
    unfold f6IsoCCol
    have hsub : 94 - f6IsoEps -
        ((94 - f6IsoEps) -
          (5 * Real.pi / 8 - (f6IsoAlpha0 + f6IsoM0 * (111 - f6IsoEps))) /
            (f6IsoMBr - f6IsoM0)) =
        (5 * Real.pi / 8 - (f6IsoAlpha0 + f6IsoM0 * (111 - f6IsoEps))) /
          (f6IsoMBr - f6IsoM0) := by ring
    rw [hsub, mul_div_cancel₀ _ hMBr_sub_M0_ne]
  
  have hFund_smooth : ContDiff ℝ (⊤ : ℕ∞) f6IsoSlopeFund := by
    unfold f6IsoSlopeFund
    have hr1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun u : ℝ => symmStep ((u - (f6IsoCCol - 1 / 4)) / (1 / 2))) :=
      hSymm_smooth.comp ((contDiff_id.sub contDiff_const).div_const (1 / 2))
    have hr2 : ContDiff ℝ (⊤ : ℕ∞)
        (fun u : ℝ => symmStep ((u - 191 / 2) / (1 / 8))) :=
      hSymm_smooth.comp ((contDiff_id.sub contDiff_const).div_const (1 / 8))
    have hr3 : ContDiff ℝ (⊤ : ℕ∞)
        (fun u : ℝ => symmStep ((u - 891 / 8) / (1 / 8))) :=
      hSymm_smooth.comp ((contDiff_id.sub contDiff_const).div_const (1 / 8))
    have hr4 : ContDiff ℝ (⊤ : ℕ∞)
        (fun u : ℝ => symmStep ((u - ((207 - f6IsoCCol) - 1 / 4)) / (1 / 2))) :=
      hSymm_smooth.comp ((contDiff_id.sub contDiff_const).div_const (1 / 2))
    exact ((((contDiff_const.add (contDiff_const.mul hr1)).add (contDiff_const.mul hr2)).add
      (contDiff_const.mul hr3)).add (contDiff_const.mul hr4))
  have hFund_left : ∀ u : ℝ, u ≤ f6IsoCCol - 1 / 4 → f6IsoSlopeFund u = f6IsoM0 := by
    intro u hu
    unfold f6IsoSlopeFund
    dsimp only []
    rw [hSymm_zero _ (by linarith [hu, hCCol_lo]),
        hSymm_zero _ (by linarith [hu, hCCol_hi]),
        hSymm_zero _ (by linarith [hu, hCCol_hi]),
        hSymm_zero _ (by linarith [hu, hCCol_hi])]
    ring
  have hFund_right : ∀ u : ℝ, (207 - f6IsoCCol) + 1 / 4 ≤ u → f6IsoSlopeFund u = f6IsoM0 := by
    intro u hu
    unfold f6IsoSlopeFund
    dsimp only []
    rw [hSymm_one _ (by linarith [hu, hCCol_lo, hCCol_hi]),
        hSymm_one _ (by linarith [hu, hCCol_hi]),
        hSymm_one _ (by linarith [hu, hCCol_hi]),
        hSymm_one _ (by linarith [hu])]
    ring
  have hFund_pos : ∀ u : ℝ, 0 < f6IsoSlopeFund u := by
    intro u
    unfold f6IsoSlopeFund
    dsimp only []
    rcases le_or_gt u 94 with h1 | h1
    · rw [hSymm_zero ((u - 191 / 2) / (1 / 8)) (by linarith),
          hSymm_zero ((u - 891 / 8) / (1 / 8)) (by linarith),
          hSymm_zero ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hCCol_hi])]
      have hb := hSymm_bounds ((u - (f6IsoCCol - 1 / 4)) / (1 / 2))
      nlinarith [hb.1, hb.2, hM0_pos, hMBr_pos]
    · rcases le_or_gt u 100 with h2 | h2
      · rw [hSymm_one ((u - (f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hCCol_hi]),
            hSymm_zero ((u - 891 / 8) / (1 / 8)) (by linarith),
            hSymm_zero ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hCCol_hi])]
        have hb := hSymm_bounds ((u - 191 / 2) / (1 / 8))
        nlinarith [hb.1, hb.2, hMBr_pos, hMBot_pos]
      · rcases le_or_gt u 112 with h3 | h3
        · rw [hSymm_one ((u - (f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hCCol_hi]),
              hSymm_one ((u - 191 / 2) / (1 / 8)) (by linarith),
              hSymm_zero ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hCCol_hi])]
          have hb := hSymm_bounds ((u - 891 / 8) / (1 / 8))
          nlinarith [hb.1, hb.2, hMBot_pos, hMBr_pos]
        · rw [hSymm_one ((u - (f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hCCol_hi]),
              hSymm_one ((u - 191 / 2) / (1 / 8)) (by linarith),
              hSymm_one ((u - 891 / 8) / (1 / 8)) (by linarith)]
          have hb := hSymm_bounds ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2))
          nlinarith [hb.1, hb.2, hMBr_pos, hM0_pos]
  have hFund_symm : ∀ u : ℝ, f6IsoSlopeFund (207 - u) = f6IsoSlopeFund u := by
    intro u
    unfold f6IsoSlopeFund
    dsimp only []
    have ha1 : (207 - u - (f6IsoCCol - 1 / 4)) / (1 / 2) =
        1 - (u - ((207 - f6IsoCCol) - 1 / 4)) / (1 / 2) := by ring
    have ha2 : (207 - u - 191 / 2) / (1 / 8) = 1 - (u - 891 / 8) / (1 / 8) := by ring
    have ha3 : (207 - u - 891 / 8) / (1 / 8) = 1 - (u - 191 / 2) / (1 / 8) := by ring
    have ha4 : (207 - u - ((207 - f6IsoCCol) - 1 / 4)) / (1 / 2) =
        1 - (u - (f6IsoCCol - 1 / 4)) / (1 / 2) := by ring
    rw [ha1, ha2, ha3, ha4, hSymm_symm, hSymm_symm, hSymm_symm, hSymm_symm]
    ring
  
  have hPer_per : Function.Periodic f6IsoSlopePer 131 := by
    intro s
    unfold f6IsoSlopePer
    have harg : (s + 131 + 17) / (131 : ℝ) = (s + 17) / 131 + 1 := by ring
    rw [harg, Int.floor_add_one]
    push_cast
    congr 1
    ring
  have hPer_fund : ∀ s ∈ Set.Ico (-17 : ℝ) 114, f6IsoSlopePer s = f6IsoSlopeFund s := by
    intro s hs
    unfold f6IsoSlopePer
    have hfl : Int.floor ((s + 17) / (131 : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hfl]
    simp
  have hPer_seam : ∀ s ∈ Set.Icc (-171 / 10 : ℝ) (931 / 10), f6IsoSlopePer s = f6IsoM0 := by
    intro s hs
    rcases le_or_gt (-17 : ℝ) s with hge | hlt
    · rw [hPer_fund s ⟨hge, by linarith [hs.2]⟩]
      exact hFund_left s (by linarith [hs.2, hCCol_lo])
    · rw [← hPer_per s, hPer_fund (s + 131) ⟨by linarith [hs.1], by linarith [hlt]⟩]
      exact hFund_right (s + 131) (by linarith [hs.1, hCCol_lo])
  have hPer_smooth : ContDiff ℝ (⊤ : ℕ∞) f6IsoSlopePer := by
    rw [contDiff_iff_contDiffAt]
    intro s₀
    let k : ℤ := Int.floor ((s₀ + 17) / 131)
    let r₀ : ℝ := s₀ - (k : ℝ) * 131
    have hk_le : (k : ℝ) ≤ (s₀ + 17) / 131 := Int.floor_le ((s₀ + 17) / 131)
    have hk_lt : (s₀ + 17) / 131 < (k : ℝ) + 1 := Int.lt_floor_add_one ((s₀ + 17) / 131)
    have hr₀_lo : -17 ≤ r₀ := by
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 131)).mp hk_le
      dsimp [r₀]; linarith
    have hr₀_hi : r₀ < 114 := by
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 131)).mp hk_lt
      dsimp [r₀]; linarith
    have hU_mem : Set.Ioo (s₀ - 1 / 25) (s₀ + 1 / 25) ∈ nhds s₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    rcases le_or_gt r₀ (-1695 / 100) with hcase1 | hcase1
    · have hev : f6IsoSlopePer =ᶠ[nhds s₀] (fun _ => f6IsoM0) := by
        refine Filter.eventually_of_mem hU_mem (fun s hs => ?_)
        have hshift : s = (s - (k : ℝ) * 131) + (k : ℝ) * 131 := by ring
        conv_lhs => rw [hshift]
        rw [hPer_per.int_mul k (s - (k : ℝ) * 131)]
        exact hPer_seam (s - (k : ℝ) * 131)
          ⟨by dsimp [r₀] at hr₀_lo; linarith [hs.1, hr₀_lo],
           by dsimp [r₀] at hcase1; linarith [hs.2, hcase1]⟩
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · rcases lt_or_ge r₀ (11395 / 100) with hcase2 | hcase3
      · have hev : f6IsoSlopePer =ᶠ[nhds s₀] (fun s => f6IsoSlopeFund (s - (k : ℝ) * 131)) := by
          refine Filter.eventually_of_mem hU_mem (fun s hs => ?_)
          have hshift : s = (s - (k : ℝ) * 131) + (k : ℝ) * 131 := by ring
          conv_lhs => rw [hshift]
          rw [hPer_per.int_mul k (s - (k : ℝ) * 131)]
          exact hPer_fund (s - (k : ℝ) * 131)
            ⟨by dsimp [r₀] at hcase1; linarith [hs.1, hcase1],
             by dsimp [r₀] at hcase2; linarith [hs.2, hcase2]⟩
        exact (hFund_smooth.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
      · have hev : f6IsoSlopePer =ᶠ[nhds s₀] (fun _ => f6IsoM0) := by
          refine Filter.eventually_of_mem hU_mem (fun s hs => ?_)
          have hshift : s = (s - ((k + 1 : ℤ) : ℝ) * 131) + ((k + 1 : ℤ) : ℝ) * 131 := by ring
          conv_lhs => rw [hshift]
          rw [hPer_per.int_mul (k + 1) (s - ((k + 1 : ℤ) : ℝ) * 131)]
          have hcast : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          exact hPer_seam (s - ((k + 1 : ℤ) : ℝ) * 131)
            ⟨by rw [hcast]; dsimp [r₀] at hcase3; linarith [hs.1, hcase3],
             by rw [hcast]; dsimp [r₀] at hr₀_hi; linarith [hs.2, hr₀_hi]⟩
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hPer_cont : Continuous f6IsoSlopePer := hPer_smooth.continuous
  have hPer_pos : ∀ s : ℝ, 0 < f6IsoSlopePer s := fun s => hFund_pos _
  have hPer_symm : ∀ s : ℝ, f6IsoSlopePer (207 - s) = f6IsoSlopePer s := by
    intro s
    let k : ℤ := Int.floor ((s + 17) / 131)
    let u : ℝ := s - (k : ℝ) * 131
    have hk_le : (k : ℝ) ≤ (s + 17) / 131 := Int.floor_le ((s + 17) / 131)
    have hk_lt : (s + 17) / 131 < (k : ℝ) + 1 := Int.lt_floor_add_one ((s + 17) / 131)
    have hu_lo : -17 ≤ u := by
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 131)).mp hk_le
      dsimp [u]; linarith
    have hu_hi : u < 114 := by
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 131)).mp hk_lt
      dsimp [u]; linarith
    have hs_eq : f6IsoSlopePer s = f6IsoSlopePer u := by
      have hshift : s = u + (k : ℝ) * 131 := by dsimp [u]; ring
      conv_lhs => rw [hshift]
      exact hPer_per.int_mul k u
    have h207_eq : f6IsoSlopePer (207 - s) = f6IsoSlopePer (207 - u) := by
      have hshift : 207 - s = (207 - u) + ((-k : ℤ) : ℝ) * 131 := by
        dsimp [u]; push_cast; ring
      conv_lhs => rw [hshift]
      exact hPer_per.int_mul (-k) (207 - u)
    rw [hs_eq, h207_eq]
    rcases le_or_gt u 93 with hle93 | hgt93
    · have hu_val : f6IsoSlopePer u = f6IsoM0 :=
        hPer_seam u ⟨by linarith [hu_lo], by linarith [hle93]⟩
      have h207_val : f6IsoSlopePer (207 - u) = f6IsoM0 := by
        have hsh : 207 - u = (76 - u) + 131 := by ring
        rw [hsh, hPer_per (76 - u)]
        exact hPer_seam (76 - u) ⟨by linarith [hle93], by linarith [hu_lo]⟩
      rw [h207_val, hu_val]
    · rw [hPer_fund (207 - u) ⟨by linarith [hu_hi], by linarith [hgt93]⟩,
          hPer_fund u ⟨by linarith [hgt93], hu_hi⟩]
      exact hFund_symm u
  
  have hAlpha_hasDeriv : ∀ s : ℝ, HasDerivAt f6IsoAlphaSp (f6IsoSlopePer s) s := by
    intro s
    have hd_int : HasDerivAt
        (fun x : ℝ => intervalIntegral f6IsoSlopePer (-17) x MeasureTheory.volume)
        (f6IsoSlopePer s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hPer_cont.intervalIntegrable (-17) s)
        (hPer_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
        hPer_cont.continuousAt
    exact hd_int.const_add f6IsoAlpha0
  have hAlpha_deriv_eq : deriv f6IsoAlphaSp = f6IsoSlopePer :=
    funext (fun s => (hAlpha_hasDeriv s).deriv)
  have hAlpha_diff : Differentiable ℝ f6IsoAlphaSp :=
    fun s => (hAlpha_hasDeriv s).differentiableAt
  have hConj4 : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨hAlpha_diff, by rw [hAlpha_deriv_eq]; exact hPer_smooth⟩
  have hConj5 : ∀ s : ℝ, 0 < deriv f6IsoAlphaSp s := by
    intro s
    rw [hAlpha_deriv_eq]
    exact hPer_pos s
  
  have hConj8 : ∀ s ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps),
      f6IsoAlphaSp s = Real.pi / 4 + f6IsoM0 * (s - 38) := by
    intro s hs
    unfold f6IsoAlphaSp
    change f6IsoAlpha0 + (∫ u in (-17 : ℝ)..s, f6IsoSlopePer u) =
      Real.pi / 4 + f6IsoM0 * (s - 38)
    have hm17 : (-17 : ℝ) ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps) := by
      unfold f6IsoEps; constructor <;> norm_num
    have hsub_uIcc : Set.uIcc (-17 : ℝ) s ⊆ Set.Icc (-171 / 10 : ℝ) (931 / 10) := by
      intro u hu
      have hu' := Set.uIcc_subset_Icc hm17 hs hu
      unfold f6IsoEps at hu'
      exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hcongr : Set.EqOn f6IsoSlopePer (fun _ => f6IsoM0) (Set.uIcc (-17 : ℝ) s) :=
      fun u hu => hPer_seam u (hsub_uIcc hu)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    unfold f6IsoAlpha0
    ring
  have hBr_wide : ∀ s ∈ Set.Icc (94 - f6IsoEps) (191 / 2),
      f6IsoAlphaSp s = 5 * Real.pi / 8 + f6IsoMBr * (s - (94 - f6IsoEps)) := by
    intro s hs
    let a1 : ℝ := f6IsoCCol - 1 / 4
    let b1 : ℝ := f6IsoCCol + 1 / 4
    have ha1_gt : -17 < a1 := by dsimp [a1]; linarith [hCCol_lo]
    have hle_ab : a1 ≤ b1 := by dsimp [a1, b1]; linarith
    have hb1_lt : b1 < 94 - f6IsoEps := by
      dsimp [b1]; unfold f6IsoEps; linarith [hCCol_hi]
    have hint1 : (∫ u in (-17 : ℝ)..a1, f6IsoSlopePer u) = (a1 + 17) * f6IsoM0 := by
      have hcongr : Set.EqOn f6IsoSlopePer (fun _ => f6IsoM0) (Set.uIcc (-17 : ℝ) a1) := by
        rw [Set.uIcc_of_le ha1_gt.le]
        intro u hu
        rw [hPer_fund u ⟨hu.1, by dsimp [a1] at hu; linarith [hu.2, hCCol_hi]⟩]
        exact hFund_left u hu.2
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have hint2 : (∫ u in a1..b1, f6IsoSlopePer u) =
        (1 / 2) * f6IsoM0 + (1 / 4) * (f6IsoMBr - f6IsoM0) := by
      have hcongr : Set.EqOn f6IsoSlopePer
          (fun u => f6IsoM0 + (f6IsoMBr - f6IsoM0) * symmStep ((u - a1) / (1 / 2)))
          (Set.uIcc a1 b1) := by
        rw [Set.uIcc_of_le hle_ab]
        intro u hu
        rw [hPer_fund u ⟨by linarith [ha1_gt, hu.1], by dsimp [b1] at hu; linarith [hu.2, hCCol_hi]⟩]
        unfold f6IsoSlopeFund
        dsimp only []
        rw [hSymm_zero ((u - 191 / 2) / (1 / 8)) (by dsimp [b1] at hu; linarith [hu.2, hCCol_hi]),
            hSymm_zero ((u - 891 / 8) / (1 / 8)) (by dsimp [b1] at hu; linarith [hu.2, hCCol_hi]),
            hSymm_zero ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2))
              (by dsimp [b1] at hu; linarith [hu.2, hCCol_hi])]
        dsimp [a1]
        ring
      have hb1_eq : b1 = a1 + 1 / 2 := by dsimp [a1, b1]; ring
      have hramp_cont : Continuous (fun u : ℝ => symmStep ((u - a1) / (1 / 2))) :=
        hSymm_cont.comp ((continuous_id.sub continuous_const).div_const (1 / 2))
      rw [intervalIntegral.integral_congr hcongr, hb1_eq,
          intervalIntegral.integral_add
            (continuous_const.intervalIntegrable a1 (a1 + 1 / 2))
            (( hramp_cont.const_mul (f6IsoMBr - f6IsoM0)).intervalIntegrable a1 (a1 + 1 / 2)),
          intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul,
          hSymm_ramp a1 (1 / 2) (by norm_num)]
      simp only [smul_eq_mul]
      ring
    have hint3 : (∫ u in b1..s, f6IsoSlopePer u) = (s - b1) * f6IsoMBr := by
      have hle_bs : b1 ≤ s := le_trans hb1_lt.le hs.1
      have hcongr : Set.EqOn f6IsoSlopePer (fun _ => f6IsoMBr) (Set.uIcc b1 s) := by
        rw [Set.uIcc_of_le hle_bs]
        intro u hu
        rw [hPer_fund u ⟨by linarith [ha1_gt, hle_ab, hu.1], by linarith [hu.2, hs.2]⟩]
        unfold f6IsoSlopeFund
        dsimp only []
        have hr1_ge : 1 ≤ (u - (f6IsoCCol - 1 / 4)) / (1 / 2) := by
          dsimp [b1] at hu; linarith [hu.1]
        rw [hSymm_one _ hr1_ge,
            hSymm_zero ((u - 191 / 2) / (1 / 8)) (by linarith [hu.2, hs.2]),
            hSymm_zero ((u - 891 / 8) / (1 / 8)) (by linarith [hu.2, hs.2]),
            hSymm_zero ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2))
              (by linarith [hu.2, hs.2, hCCol_hi])]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
    unfold f6IsoAlphaSp
    change f6IsoAlpha0 + (∫ u in (-17 : ℝ)..s, f6IsoSlopePer u) =
      5 * Real.pi / 8 + f6IsoMBr * (s - (94 - f6IsoEps))
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hPer_cont.intervalIntegrable (-17) b1)
          (hPer_cont.intervalIntegrable b1 s),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hPer_cont.intervalIntegrable (-17) a1)
          (hPer_cont.intervalIntegrable a1 b1),
        hint1, hint2, hint3]
    have hpoly :
        f6IsoAlpha0 + ((a1 + 17) * f6IsoM0 + ((1 / 2) * f6IsoM0 + (1 / 4) * (f6IsoMBr - f6IsoM0)) +
          (s - b1) * f6IsoMBr) =
        (f6IsoAlpha0 + f6IsoM0 * (111 - f6IsoEps) +
          (f6IsoMBr - f6IsoM0) * (94 - f6IsoEps - f6IsoCCol)) +
          f6IsoMBr * (s - (94 - f6IsoEps)) := by
      dsimp [a1, b1]
      ring
    rw [hpoly]
    linarith [hCCol_cancel]
  have hConj9 : ∀ s ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps),
      f6IsoAlphaSp s = 5 * Real.pi / 8 + f6IsoMBr * (s - (94 - f6IsoEps)) := by
    intro s hs
    exact hBr_wide s ⟨hs.1, by unfold f6IsoEps at hs; linarith [hs.2]⟩
  have hAlpha_765_eq : f6IsoAlphaSp (765 / 8) = (352981 / 346964) * Real.pi := by
    have h191 : f6IsoAlphaSp (191 / 2) =
        5 * Real.pi / 8 + f6IsoMBr * (191 / 2 - (94 - f6IsoEps)) :=
      hBr_wide (191 / 2) ⟨by unfold f6IsoEps; norm_num, le_rfl⟩
    have hint_r2 : (∫ u in (191 / 2 : ℝ)..(765 / 8), f6IsoSlopePer u) =
        (1 / 8) * f6IsoMBr + (1 / 16) * (f6IsoMBot - f6IsoMBr) := by
      have hcongr : Set.EqOn f6IsoSlopePer
          (fun u => f6IsoMBr + (f6IsoMBot - f6IsoMBr) * symmStep ((u - 191 / 2) / (1 / 8)))
          (Set.uIcc (191 / 2 : ℝ) (765 / 8)) := by
        rw [Set.uIcc_of_le (by norm_num)]
        intro u hu
        rw [hPer_fund u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
        unfold f6IsoSlopeFund
        dsimp only []
        rw [hSymm_one ((u - (f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hu.1, hCCol_hi]),
            hSymm_zero ((u - 891 / 8) / (1 / 8)) (by linarith [hu.2]),
            hSymm_zero ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2))
              (by linarith [hu.2, hCCol_hi])]
        ring
      have h765_add : (765 / 8 : ℝ) = 191 / 2 + 1 / 8 := by norm_num
      have hramp_cont : Continuous (fun u : ℝ => symmStep ((u - 191 / 2) / (1 / 8))) :=
        hSymm_cont.comp ((continuous_id.sub continuous_const).div_const (1 / 8))
      rw [intervalIntegral.integral_congr hcongr, h765_add,
          intervalIntegral.integral_add
            (continuous_const.intervalIntegrable (191 / 2) (191 / 2 + 1 / 8))
            ((hramp_cont.const_mul (f6IsoMBot - f6IsoMBr)).intervalIntegrable
              (191 / 2) (191 / 2 + 1 / 8)),
          intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul,
          hSymm_ramp (191 / 2) (1 / 8) (by norm_num)]
      simp only [smul_eq_mul]
      ring
    have hsplit : f6IsoAlphaSp (765 / 8) =
        f6IsoAlphaSp (191 / 2) + ∫ u in (191 / 2 : ℝ)..(765 / 8), f6IsoSlopePer u := by
      unfold f6IsoAlphaSp
      change f6IsoAlpha0 + (∫ u in (-17 : ℝ)..(765 / 8), f6IsoSlopePer u) =
        (f6IsoAlpha0 + ∫ u in (-17 : ℝ)..(191 / 2), f6IsoSlopePer u) +
          ∫ u in (191 / 2 : ℝ)..(765 / 8), f6IsoSlopePer u
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hPer_cont.intervalIntegrable (-17) (191 / 2))
        (hPer_cont.intervalIntegrable (191 / 2) (765 / 8))]
      ring
    rw [hsplit, h191, hint_r2, hMBr_eq, hMBot_eq]
    unfold f6IsoEps
    ring
  have hConj10 :
      f6IsoAlphaSp (765 / 8) ∈ Set.Ioo (Real.pi + Real.pi / 256) (Real.pi + Real.pi / 8) := by
    rw [hAlpha_765_eq]
    exact ⟨by linarith [hpi_pos], by linarith [hpi_pos]⟩
  have hConj11 : ∀ s ∈ Set.Icc (765 / 8) (891 / 8),
      f6IsoAlphaSp s = 5 * Real.pi / 4 + f6IsoMBot * (s - 207 / 2) := by
    intro s hs
    have hint_bot : (∫ u in (765 / 8 : ℝ)..s, f6IsoSlopePer u) =
        (s - 765 / 8) * f6IsoMBot := by
      have hcongr : Set.EqOn f6IsoSlopePer (fun _ => f6IsoMBot) (Set.uIcc (765 / 8 : ℝ) s) := by
        rw [Set.uIcc_of_le hs.1]
        intro u hu
        rw [hPer_fund u ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩]
        unfold f6IsoSlopeFund
        dsimp only []
        rw [hSymm_one ((u - (f6IsoCCol - 1 / 4)) / (1 / 2)) (by linarith [hu.1, hCCol_hi]),
            hSymm_one ((u - 191 / 2) / (1 / 8)) (by linarith [hu.1]),
            hSymm_zero ((u - 891 / 8) / (1 / 8)) (by linarith [hu.2, hs.2]),
            hSymm_zero ((u - (207 - f6IsoCCol - 1 / 4)) / (1 / 2))
              (by linarith [hu.2, hs.2, hCCol_hi])]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
    have hsplit : f6IsoAlphaSp s =
        f6IsoAlphaSp (765 / 8) + ∫ u in (765 / 8 : ℝ)..s, f6IsoSlopePer u := by
      unfold f6IsoAlphaSp
      change f6IsoAlpha0 + (∫ u in (-17 : ℝ)..s, f6IsoSlopePer u) =
        (f6IsoAlpha0 + ∫ u in (-17 : ℝ)..(765 / 8), f6IsoSlopePer u) +
          ∫ u in (765 / 8 : ℝ)..s, f6IsoSlopePer u
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hPer_cont.intervalIntegrable (-17) (765 / 8))
        (hPer_cont.intervalIntegrable (765 / 8) s)]
      ring
    rw [hsplit, hAlpha_765_eq, hint_bot, hMBot_eq]
    ring
  
  have hConj7 : ∀ s : ℝ, f6IsoAlphaSp (207 - s) = 5 * Real.pi / 2 - f6IsoAlphaSp s := by
    let G : ℝ → ℝ := fun s => f6IsoAlphaSp (207 - s) + f6IsoAlphaSp s
    have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
      intro s
      have hd_ref : HasDerivAt (fun x : ℝ => 207 - x) (0 - 1) s :=
        (hasDerivAt_const s (207 : ℝ)).sub (hasDerivAt_id s)
      have hd1 : HasDerivAt (f6IsoAlphaSp ∘ fun x : ℝ => 207 - x)
          (f6IsoSlopePer (207 - s) * (0 - 1)) s :=
        HasDerivAt.comp s (hAlpha_hasDeriv (207 - s)) hd_ref
      have hd_sum : HasDerivAt G
          (f6IsoSlopePer (207 - s) * (0 - 1) + f6IsoSlopePer s) s :=
        hd1.add (hAlpha_hasDeriv s)
      have hz : f6IsoSlopePer (207 - s) * (0 - 1) + f6IsoSlopePer s = 0 := by
        rw [hPer_symm s]; ring
      rwa [hz] at hd_sum
    have hG_const : ∀ s : ℝ, G s = G (207 / 2) :=
      fun s => is_const_of_deriv_eq_zero
        (fun x => (hG_deriv x).differentiableAt)
        (fun x => (hG_deriv x).deriv)
        s (207 / 2)
    have hmid : f6IsoAlphaSp (207 / 2) = 5 * Real.pi / 4 := by
      have := hConj11 (207 / 2) ⟨by norm_num, by norm_num⟩
      linarith
    intro s
    have hGs := hG_const s
    dsimp [G] at hGs
    have h207_half : (207 : ℝ) - 207 / 2 = 207 / 2 := by norm_num
    rw [h207_half, hmid] at hGs
    linarith
  have hConj6 : ∀ s : ℝ, f6IsoAlphaSp (s + 131) = f6IsoAlphaSp s + 2 * Real.pi := by
    let H : ℝ → ℝ := fun s => f6IsoAlphaSp (s + 131) - f6IsoAlphaSp s
    have hH_deriv : ∀ s : ℝ, HasDerivAt H 0 s := by
      intro s
      have hd_sh : HasDerivAt (fun x : ℝ => x + 131) (1 + 0) s :=
        (hasDerivAt_id s).add (hasDerivAt_const s (131 : ℝ))
      have hd1 : HasDerivAt (f6IsoAlphaSp ∘ fun x : ℝ => x + 131)
          (f6IsoSlopePer (s + 131) * (1 + 0)) s :=
        HasDerivAt.comp s (hAlpha_hasDeriv (s + 131)) hd_sh
      have hd_sub : HasDerivAt H
          (f6IsoSlopePer (s + 131) * (1 + 0) - f6IsoSlopePer s) s :=
        hd1.sub (hAlpha_hasDeriv s)
      have hz : f6IsoSlopePer (s + 131) * (1 + 0) - f6IsoSlopePer s = 0 := by
        rw [hPer_per s]; ring
      rwa [hz] at hd_sub
    have hH_const : ∀ s : ℝ, H s = H (-17) :=
      fun s => is_const_of_deriv_eq_zero
        (fun x => (hH_deriv x).differentiableAt)
        (fun x => (hH_deriv x).deriv)
        s (-17)
    have hm17 : f6IsoAlphaSp (-17) = Real.pi / 4 - 55 * f6IsoM0 := by
      have := hConj8 (-17) (by unfold f6IsoEps; constructor <;> norm_num)
      linarith
    have h93 : f6IsoAlphaSp 93 = Real.pi / 4 + 55 * f6IsoM0 := by
      have := hConj8 93 (by unfold f6IsoEps; constructor <;> norm_num)
      linarith
    have h114 : f6IsoAlphaSp 114 = 9 * Real.pi / 4 - 55 * f6IsoM0 := by
      have hsym93 := hConj7 93
      have harg : (207 : ℝ) - 93 = 114 := by norm_num
      rw [harg, h93] at hsym93
      linarith
    intro s
    have hHs := hH_const s
    dsimp [H] at hHs
    have harg : (-17 : ℝ) + 131 = 114 := by norm_num
    rw [harg, h114, hm17] at hHs
    linarith
  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7, hConj8, hConj9, hConj10, hConj11⟩


theorem frame6_iso_shared_arc_and_poly_avoidance (hRoundSub : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k)
    (hSig1Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma1 s = Real.pi + f6IsoM1 * (s - Real.pi / 4))
    (hAlphaShared : ∀ s ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps),
      f6IsoAlphaSp s = Real.pi / 4 + f6IsoM0 * (s - 38))
    (B_init G₆ B_sum K_poly : Knot)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hG6 : G₆.curve = smoothCornerRound frame6GreenVerts (1 / 1024 : ℝ))
    (hBSum : B_sum.curve = frame6BSumCurve B_init)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    (∀ s ∈ Set.Icc (-17 + f6IsoEps) (93 - f6IsoEps),
      B_sum.curve (f6IsoAlphaSp s) = K_poly.curve (2 * Real.pi * s / 131) ∧
      K_poly.curve (2 * Real.pi * s / 131) ∉ f6IsoActiveEnv) ∧
    Disjoint (Set.range K_poly.curve) (rbgTorus3 ∪ Set.range G₆.curve) :=
by
  
  have hMemHull3 : ∀ (A B C : R3) (w1 w2 w3 : ℝ),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
      w1 • A + w2 • B + w3 • C ∈ convexHull ℝ ({A, B, C} : Set R3) := by
    intro A B C w1 w2 w3 hw1 hw2 hw3 hsum
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (convexHull ℝ ({A, B, C} : Set R3)) := convex_convexHull ℝ _
    by_cases h23 : w2 + w3 = 0
    · have hw2_z : w2 = 0 := by linarith only [hw2, hw3, h23]
      have hw3_z : w3 = 0 := by linarith only [hw2, hw3, h23]
      have hw1_o : w1 = 1 := by linarith only [hsum, h23]
      rw [hw1_o, hw2_z, hw3_z]
      simp only [one_smul, zero_smul, add_zero]
      exact hA
    · have hs_pos : 0 < w2 + w3 := lt_of_le_of_ne (by linarith only [hw2, hw3]) (Ne.symm h23)
      have hM : (w2 / (w2 + w3)) • B + (w3 / (w2 + w3)) • C ∈
          convexHull ℝ ({A, B, C} : Set R3) :=
        hConv hB hC (div_nonneg hw2 hs_pos.le) (div_nonneg hw3 hs_pos.le)
          (by field_simp [h23])
      have hAM : w1 • A + (w2 + w3) • ((w2 / (w2 + w3)) • B + (w3 / (w2 + w3)) • C) ∈
          convexHull ℝ ({A, B, C} : Set R3) :=
        hConv hA hM hw1 hs_pos.le (by linarith only [hsum])
      have heq : w1 • A + (w2 + w3) • ((w2 / (w2 + w3)) • B + (w3 / (w2 + w3)) • C) =
          w1 • A + w2 • B + w3 • C := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23,
            mul_div_cancel₀ _ h23, ← add_assoc]
      rwa [heq] at hAM

  
  have hHalfLe : ∀ (c0 c1 c2 rhs : ℝ),
      Convex ℝ {x : R3 | c0 * x 0 + c1 * x 1 + c2 * x 2 ≤ rhs} := by
    intro c0 c1 c2 rhs x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have h1 : a * (c0 * x 0 + c1 * x 1 + c2 * x 2) ≤ a * rhs := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * (c0 * y 0 + c1 * y 1 + c2 * y 2) ≤ b * rhs := mul_le_mul_of_nonneg_left hy hb
    calc c0 * (a * x 0 + b * y 0) + c1 * (a * x 1 + b * y 1) + c2 * (a * x 2 + b * y 2)
        = a * (c0 * x 0 + c1 * x 1 + c2 * x 2) + b * (c0 * y 0 + c1 * y 1 + c2 * y 2) := by ring
      _ ≤ a * rhs + b * rhs := add_le_add h1 h2
      _ = (a + b) * rhs := by ring
      _ = rhs := by rw [hab, one_mul]

  have hDiskLe : ∀ R : ℝ, Convex ℝ {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ R} := by
    intro R x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hdiff : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hid : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
        (a + b) * (a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2)) -
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    have h1 : a * ((x 0) ^ 2 + (x 1) ^ 2) ≤ a * R := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * ((y 0) ^ 2 + (y 1) ^ 2) ≤ b * R := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * R + b * R = R := by
      calc a * R + b * R = (a + b) * R := by ring
        _ = R := by rw [hab, one_mul]
    rw [hid, hab, one_mul]
    linarith only [hdiff, h1, h2, h3]

  
  have hSmoothAbs : ∀ (ε u : ℝ), 0 < ε →
      (u ≤ -ε → smoothAbs ε u = -u) ∧
      (ε ≤ u → smoothAbs ε u = u) ∧
      (-ε ≤ u → u ≤ ε → -u ≤ smoothAbs ε u ∧ u ≤ smoothAbs ε u ∧ smoothAbs ε u ≤ ε) := by
    have hUnit :
        (∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w) ∧
        (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
        (∀ w : ℝ, -1 ≤ w → w ≤ 1 →
          -w ≤ smoothAbsUnit w ∧ w ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1) := by
      let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
      have hg_eq : ∀ σ : ℝ,
          g σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
        intro σ
        dsimp [g, symmStep]
        have h1 : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
        rw [h1]
        ring
      have hg_cont : Continuous g := by
        have hfun : g = fun σ =>
            Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) :=
          funext hg_eq
        rw [hfun]
        exact (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)).sub
          (Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const 2))
      have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
        fun a b => hg_cont.intervalIntegrable a b
      have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
        intro σ
        rw [hg_eq (-σ), hg_eq σ]
        have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
        have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
        rw [h1, h2]
        ring
      have hg_le_neg1 : ∀ σ : ℝ, σ ≤ -1 → g σ = -1 := by
        intro σ hσ
        rw [hg_eq σ,
          Real.smoothTransition.zero_of_nonpos (by linarith only [hσ] : (σ + 1) / 2 ≤ 0),
          Real.smoothTransition.one_of_one_le (by linarith only [hσ] : (1 : ℝ) ≤ (1 - σ) / 2)]
        norm_num
      have hg_ge_pos1 : ∀ σ : ℝ, 1 ≤ σ → g σ = 1 := by
        intro σ hσ
        have h := hg_le_neg1 (-σ) (by linarith only [hσ])
        rw [hg_odd σ] at h
        linarith only [h]
      have hg_bounds : ∀ σ : ℝ, -1 ≤ g σ ∧ g σ ≤ 1 := by
        intro σ
        rw [hg_eq σ]
        have h1 := Real.smoothTransition.nonneg ((σ + 1) / 2)
        have h2 := Real.smoothTransition.le_one ((σ + 1) / 2)
        have h3 := Real.smoothTransition.nonneg ((1 - σ) / 2)
        have h4 := Real.smoothTransition.le_one ((1 - σ) / 2)
        exact ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
      have hg_nonpos : ∀ σ : ℝ, σ ≤ 0 → g σ ≤ 0 := by
        intro σ hσ
        rw [hg_eq σ]
        have hmono : Real.smoothTransition ((σ + 1) / 2) ≤ Real.smoothTransition ((1 - σ) / 2) :=
          Real.smoothTransition.monotone (by linarith only [hσ])
        linarith only [hmono]
      have hg_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ g σ := by
        intro σ hσ
        have h := hg_nonpos (-σ) (by linarith only [hσ])
        rw [hg_odd σ] at h
        linarith only [h]
      have hg_zero_int : ∫ σ in (-1 : ℝ)..1, g σ = 0 := by
        have hcomp : ∫ σ in (-1 : ℝ)..1, g (-σ) = ∫ σ in (-(1 : ℝ))..(-(-1 : ℝ)), g σ :=
          intervalIntegral.integral_comp_neg g
        rw [neg_neg] at hcomp
        have hneg : (fun σ : ℝ => g (-σ)) = fun σ => -g σ := funext hg_odd
        rw [hneg, intervalIntegral.integral_neg] at hcomp
        linarith only [hcomp]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        unfold smoothAbsUnit
        change 1 + ∫ σ in (-1 : ℝ)..w, g σ = -w
        rw [intervalIntegral.integral_symm w (-1)]
        have hcongr : ∫ σ in w..(-1 : ℝ), g σ = ∫ _ in w..(-1 : ℝ), (-1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro σ hσ
          rw [Set.uIcc_of_le hw] at hσ
          exact hg_le_neg1 σ hσ.2
        rw [hcongr, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      · intro w hw
        unfold smoothAbsUnit
        change 1 + ∫ σ in (-1 : ℝ)..w, g σ = w
        rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 1) (hg_int 1 w),
            hg_zero_int, zero_add]
        have hcongr : ∫ σ in (1 : ℝ)..w, g σ = ∫ _ in (1 : ℝ)..w, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro σ hσ
          rw [Set.uIcc_of_le hw] at hσ
          exact hg_ge_pos1 σ hσ.1
        rw [hcongr, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      · intro w hw1 hw2
        unfold smoothAbsUnit
        change -w ≤ 1 + ∫ σ in (-1 : ℝ)..w, g σ ∧
          w ≤ 1 + ∫ σ in (-1 : ℝ)..w, g σ ∧
          1 + ∫ σ in (-1 : ℝ)..w, g σ ≤ 1
        have h_split : (∫ σ in (-1 : ℝ)..w, g σ) + (∫ σ in w..(1 : ℝ), g σ) = 0 := by
          rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) w) (hg_int w 1)]
          exact hg_zero_int
        have hlo1 : -(w + 1) ≤ ∫ σ in (-1 : ℝ)..w, g σ := by
          have hm := intervalIntegral.integral_mono_on hw1 intervalIntegrable_const (hg_int (-1) w)
            (fun σ _ => (hg_bounds σ).1)
          rw [intervalIntegral.integral_const] at hm
          simp only [smul_eq_mul] at hm
          linarith only [hm]
        have hlo2 : w - 1 ≤ ∫ σ in (-1 : ℝ)..w, g σ := by
          have hm := intervalIntegral.integral_mono_on hw2 (hg_int w 1) intervalIntegrable_const
            (fun σ _ => (hg_bounds σ).2)
          rw [intervalIntegral.integral_const] at hm
          simp only [smul_eq_mul] at hm
          linarith only [hm, h_split]
        have hhi : ∫ σ in (-1 : ℝ)..w, g σ ≤ 0 := by
          rcases le_total w 0 with hw0 | hw0
          · have hm := intervalIntegral.integral_mono_on hw1 (hg_int (-1) w) intervalIntegrable_const
              (fun σ hσ => hg_nonpos σ (le_trans hσ.2 hw0))
            rw [intervalIntegral.integral_const] at hm
            simp only [smul_eq_mul, mul_zero] at hm
            exact hm
          · have hm : 0 ≤ ∫ σ in w..(1 : ℝ), g σ :=
              intervalIntegral.integral_nonneg hw2 (fun σ hσ => hg_nonneg σ (le_trans hw0 hσ.1))
            linarith only [hm, h_split]
        exact ⟨by linarith only [hlo1], by linarith only [hlo2], by linarith only [hhi]⟩
    intro ε u hε
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    have h_sa : smoothAbs ε u = ε * smoothAbsUnit (u / ε) := by
      unfold smoothAbs
      rw [if_neg (not_le.mpr hε)]
    refine ⟨?_, ?_, ?_⟩
    · intro hu
      have hw : u / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith only [hu])
      rw [h_sa, hUnit.1 (u / ε) hw]
      field_simp [hε_ne]
    · intro hu
      have hw : 1 ≤ u / ε := (le_div_iff₀ hε).mpr (by linarith only [hu])
      rw [h_sa, hUnit.2.1 (u / ε) hw]
      field_simp [hε_ne]
    · intro hu1 hu2
      have hw1 : -1 ≤ u / ε := (le_div_iff₀ hε).mpr (by linarith only [hu1])
      have hw2 : u / ε ≤ 1 := (div_le_iff₀ hε).mpr (by linarith only [hu2])
      obtain ⟨hb1, hb2, hb3⟩ := hUnit.2.2 (u / ε) hw1 hw2
      rw [h_sa]
      have hm1 := mul_le_mul_of_nonneg_left hb1 hε.le
      have hm2 := mul_le_mul_of_nonneg_left hb2 hε.le
      have hm3 := mul_le_mul_of_nonneg_left hb3 hε.le
      have he1 : ε * -(u / ε) = -u := by field_simp [hε_ne]
      have he2 : ε * (u / ε) = u := by field_simp [hε_ne]
      rw [he1] at hm1
      rw [he2] at hm2
      rw [mul_one] at hm3
      exact ⟨hm1, hm2, hm3⟩

  
  have hLocalCR : ∀ (V : List R3) (ε s : ℝ),
      V.length ≠ 0 → 0 < ε → ε ≤ 1 / 4 →
      let n : ℕ := V.length
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (n : ℤ)).toNat
      let vp : R3 := V.getD ((idx + n - 1) % n) 0
      let vc : R3 := V.getD (idx % n) 0
      let vn : R3 := V.getD ((idx + 1) % n) 0
      smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) =
        vc + (u / 2) • ((vc - vp) + (vn - vc)) +
          (smoothAbs ε u / 2) • ((vn - vc) - (vc - vp)) ∧
      (u ≤ -ε →
        smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) = vc + u • (vc - vp) ∧
        smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) ∈ convexHull ℝ
          ({(1 - ε) • vc + ε • vp, (1 - ε) • vc + ε • vp, ε • vc + (1 - ε) • vp} : Set R3)) ∧
      (ε ≤ u →
        smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) = vc + u • (vn - vc) ∧
        smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) ∈ convexHull ℝ
          ({(1 - ε) • vc + ε • vn, (1 - ε) • vc + ε • vn, ε • vc + (1 - ε) • vn} : Set R3)) ∧
      (-ε ≤ u → u ≤ ε →
        smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) ∈ convexHull ℝ
          ({(1 - ε) • vc + ε • vp, vc, (1 - ε) • vc + ε • vn} : Set R3)) := by
    intro V ε s hV hε_pos hε_le
    let n : ℕ := V.length
    let evalAt : ℝ → R3 := fun sp =>
      let kp : ℤ := Int.floor (sp + 1 / 2)
      let up : ℝ := sp - (kp : ℝ)
      let idxp : ℕ := (kp % (n : ℤ)).toNat
      let vp0 : R3 := V.getD ((idxp + n - 1) % n) 0
      let vc0 : R3 := V.getD (idxp % n) 0
      let vn0 : R3 := V.getD ((idxp + 1) % n) 0
      vc0 + (up / 2) • ((vc0 - vp0) + (vn0 - vc0)) +
        (smoothAbs ε up / 2) • ((vn0 - vc0) - (vc0 - vp0))
    have hCR_eq : ∀ t : ℝ, smoothCornerRound V ε t = evalAt ((n : ℝ) * t / (2 * Real.pi)) := by
      intro t
      unfold smoothCornerRound
      rw [dif_neg hV]
      dsimp only [evalAt, n]
      rw [← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hV)),
          ← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hV)),
          ← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hV))]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hV
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hs_arg : (n : ℝ) * (2 * Real.pi * s / (n : ℝ)) / (2 * Real.pi) = s := by
      field_simp [hn_ne, hpi_ne]
    have hBase : smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) = evalAt s := by
      rw [hCR_eq, hs_arg]
    let k : ℤ := Int.floor (s + 1 / 2)
    let u : ℝ := s - (k : ℝ)
    let idx : ℕ := (k % (n : ℤ)).toNat
    let vp : R3 := V.getD ((idx + n - 1) % n) 0
    let vc : R3 := V.getD (idx % n) 0
    let vn : R3 := V.getD ((idx + 1) % n) 0
    have hk_le : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hk_lt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp [u]; linarith only [hk_le]
    have hu_hi : u < 1 / 2 := by dsimp [u]; linarith only [hk_lt]
    have h12ε_pos : 0 < 1 - 2 * ε := by linarith only [hε_le]
    have h12ε_ne : 1 - 2 * ε ≠ 0 := ne_of_gt h12ε_pos
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    obtain ⟨hSA_neg, hSA_pos, hSA_mid⟩ := hSmoothAbs ε u hε_pos
    refine ⟨hBase, ?_, ?_, ?_⟩
    · intro hu
      have hsa : smoothAbs ε u = -u := hSA_neg hu
      have heq_lin : smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) = vc + u • (vc - vp) := by
        rw [hBase]
        dsimp only [evalAt]
        change vc + (u / 2) • ((vc - vp) + (vn - vc)) +
            (smoothAbs ε u / 2) • ((vn - vc) - (vc - vp)) = vc + u • (vc - vp)
        rw [hsa]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine ⟨heq_lin, ?_⟩
      rw [heq_lin]
      let α : ℝ := (-u - ε) / (1 - 2 * ε)
      have hα_mul : α * (1 - 2 * ε) = -u - ε := div_mul_cancel₀ (-u - ε) h12ε_ne
      have hα0 : 0 ≤ α := div_nonneg (by linarith only [hu]) h12ε_pos.le
      have h1α0 : 0 ≤ 1 - α := by
        have h : 1 - α = (1 - ε + u) / (1 - 2 * ε) := by
          rw [eq_div_iff h12ε_ne]
          calc (1 - α) * (1 - 2 * ε) = (1 - 2 * ε) - α * (1 - 2 * ε) := by ring
            _ = (1 - 2 * ε) - (-u - ε) := by rw [hα_mul]
            _ = 1 - ε + u := by ring
        rw [h]
        exact div_nonneg (by linarith only [hu_lo, hε_le]) h12ε_pos.le
      have hbary : vc + u • (vc - vp) =
          (1 - α) • ((1 - ε) • vc + ε • vp) +
          (0 : ℝ) • ((1 - ε) • vc + ε • vp) +
          α • (ε • vc + (1 - ε) • vp) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc vc i + u * (vc i - vp i)
            = vc i + (-u - ε + ε) * (vp i - vc i) := by ring
          _ = vc i + (α * (1 - 2 * ε) + ε) * (vp i - vc i) := by rw [← hα_mul]
          _ = (1 - α) * ((1 - ε) * vc i + ε * vp i) +
              0 * ((1 - ε) * vc i + ε * vp i) +
              α * (ε * vc i + (1 - ε) * vp i) := by ring
      rw [hbary]
      exact hMemHull3 _ _ _ (1 - α) 0 α h1α0 le_rfl hα0 (by ring)
    · intro hu
      have hsa : smoothAbs ε u = u := hSA_pos hu
      have heq_lin : smoothCornerRound V ε (2 * Real.pi * s / (n : ℝ)) = vc + u • (vn - vc) := by
        rw [hBase]
        dsimp only [evalAt]
        change vc + (u / 2) • ((vc - vp) + (vn - vc)) +
            (smoothAbs ε u / 2) • ((vn - vc) - (vc - vp)) = vc + u • (vn - vc)
        rw [hsa]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine ⟨heq_lin, ?_⟩
      rw [heq_lin]
      let α : ℝ := (u - ε) / (1 - 2 * ε)
      have hα_mul : α * (1 - 2 * ε) = u - ε := div_mul_cancel₀ (u - ε) h12ε_ne
      have hα0 : 0 ≤ α := div_nonneg (by linarith only [hu]) h12ε_pos.le
      have h1α0 : 0 ≤ 1 - α := by
        have h : 1 - α = (1 - ε - u) / (1 - 2 * ε) := by
          rw [eq_div_iff h12ε_ne]
          calc (1 - α) * (1 - 2 * ε) = (1 - 2 * ε) - α * (1 - 2 * ε) := by ring
            _ = (1 - 2 * ε) - (u - ε) := by rw [hα_mul]
            _ = 1 - ε - u := by ring
        rw [h]
        exact div_nonneg (by linarith only [hu_hi, hε_le]) h12ε_pos.le
      have hbary : vc + u • (vn - vc) =
          (1 - α) • ((1 - ε) • vc + ε • vn) +
          (0 : ℝ) • ((1 - ε) • vc + ε • vn) +
          α • (ε • vc + (1 - ε) • vn) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc vc i + u * (vn i - vc i)
            = vc i + (u - ε + ε) * (vn i - vc i) := by ring
          _ = vc i + (α * (1 - 2 * ε) + ε) * (vn i - vc i) := by rw [← hα_mul]
          _ = (1 - α) * ((1 - ε) * vc i + ε * vn i) +
              0 * ((1 - ε) * vc i + ε * vn i) +
              α * (ε * vc i + (1 - ε) * vn i) := by ring
      rw [hbary]
      exact hMemHull3 _ _ _ (1 - α) 0 α h1α0 le_rfl hα0 (by ring)
    · intro hu1 hu2
      obtain ⟨ha1, ha2, ha3⟩ := hSA_mid hu1 hu2
      let a : ℝ := smoothAbs ε u
      let w1 : ℝ := (a - u) / (2 * ε)
      let w2 : ℝ := (ε - a) / ε
      let w3 : ℝ := (a + u) / (2 * ε)
      have hw1 : 0 ≤ w1 := div_nonneg (by dsimp [a]; linarith only [ha2]) (by linarith only [hε_pos])
      have hw2 : 0 ≤ w2 := div_nonneg (by dsimp [a]; linarith only [ha3]) hε_pos.le
      have hw3 : 0 ≤ w3 := div_nonneg (by dsimp [a]; linarith only [ha1]) (by linarith only [hε_pos])
      have hwsum : w1 + w2 + w3 = 1 := by
        dsimp [w1, w2, w3]
        field_simp [hε_ne]
        ring
      rw [hBase]
      dsimp only [evalAt]
      change vc + (u / 2) • ((vc - vp) + (vn - vc)) +
          (a / 2) • ((vn - vc) - (vc - vp)) ∈ _
      have hbary : vc + (u / 2) • ((vc - vp) + (vn - vc)) + (a / 2) • ((vn - vc) - (vc - vp)) =
          w1 • ((1 - ε) • vc + ε • vp) + w2 • vc + w3 • ((1 - ε) • vc + ε • vn) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [w1, w2, w3]
        field_simp [hε_ne]
        ring
      rw [hbary]
      exact hMemHull3 _ _ _ w1 w2 w3 hw1 hw2 hw3 hwsum

  
  have hPlAndCorner : ∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      (∀ p ∈ plPolyImage V, ∃ i < V.length,
        p ∈ convexHull ℝ ({V.getD i 0, V.getD i 0, V.getD ((i + 1) % V.length) 0} : Set R3)) ∧
      (∀ k : Fin V.length,
        cornerTri V ε k = convexHull ℝ
          ({(1 - ε) • V.getD k.val 0 + ε • V.getD ((k.val + V.length - 1) % V.length) 0,
            V.getD k.val 0,
            (1 - ε) • V.getD k.val 0 + ε • V.getD ((k.val + 1) % V.length) 0} : Set R3)) := by
    intro V ε h3 hε_pos hε_le
    let n : ℕ := V.length
    have hn_pos_nat : 0 < n := by omega
    have hV : V.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hPlGetD : ∀ t : ℝ,
        let s : ℝ := t - (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ)
        let k : ℕ := (Int.floor s).toNat
        let α : ℝ := s - (k : ℝ)
        plCurve V t = (1 - α) • V.getD (k % n) 0 + α • V.getD ((k + 1) % n) 0 := by
      intro t
      unfold plCurve
      rw [dif_neg hV]
      dsimp only [n]
      rw [← List.getD_eq_getElem V 0 (Nat.mod_lt _ hn_pos_nat),
          ← List.getD_eq_getElem V 0 (Nat.mod_lt _ hn_pos_nat)]
    have hPlSubN : ∀ t : ℝ, plCurve V (t - (n : ℝ)) = plCurve V t := by
      intro t
      rw [hPlGetD (t - (n : ℝ)), hPlGetD t]
      have hdiv : (t - (n : ℝ)) / (n : ℝ) = t / (n : ℝ) + ((-1 : ℤ) : ℝ) := by
        push_cast; field_simp [hn_ne]; ring
      have hfl : Int.floor ((t - (n : ℝ)) / (n : ℝ)) = Int.floor (t / (n : ℝ)) - 1 := by
        rw [hdiv, Int.floor_add_intCast]; omega
      have hs_eq : (t - (n : ℝ)) - (n : ℝ) * (Int.floor ((t - (n : ℝ)) / (n : ℝ)) : ℝ) =
          t - (n : ℝ) * (Int.floor (t / (n : ℝ)) : ℝ) := by
        rw [hfl]; push_cast; ring
      rw [hs_eq]
    have hPlUnit : ∀ (m : ℕ), m < n → ∀ (α : ℝ), 0 ≤ α → α < 1 →
        plCurve V ((m : ℝ) + α) = (1 - α) • V.getD m 0 + α • V.getD ((m + 1) % n) 0 := by
      intro m hm α hα0 hα1
      rw [hPlGetD ((m : ℝ) + α)]
      have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have ht_nonneg : 0 ≤ (m : ℝ) + α := by linarith only [hm_nonneg, hα0]
      have ht_lt : (m : ℝ) + α < (n : ℝ) := by linarith only [hm_le, hα1]
      have hfl_div : Int.floor (((m : ℝ) + α) / (n : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simp [div_nonneg ht_nonneg hn_pos.le],
               by simp [(div_lt_one hn_pos).mpr ht_lt]⟩
      have hs_eq : ((m : ℝ) + α) - (n : ℝ) * (Int.floor (((m : ℝ) + α) / (n : ℝ)) : ℝ) =
          (m : ℝ) + α := by
        rw [hfl_div]; simp
      have hfl_s : Int.floor ((m : ℝ) + α) = (m : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith only [hα0], by push_cast; linarith only [hα1]⟩
      rw [hs_eq, hfl_s, Int.toNat_natCast, Nat.mod_eq_of_lt hm]
      have hsub : (m : ℝ) + α - (m : ℝ) = α := by ring
      rw [hsub]
    refine ⟨?_, ?_⟩
    · rintro p ⟨t, ht, rfl⟩
      have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht.1
      have hfl_lt : Int.floor t < (n : ℤ) := Int.floor_lt.mpr ht.2
      let i : ℕ := (Int.floor t).toNat
      have hi_cast : (i : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
      have hi_lt : i < n := by omega
      have hi_real : (i : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hi_cast
      let α : ℝ := t - (i : ℝ)
      have hα0 : 0 ≤ α := by
        dsimp [α]; rw [hi_real]; linarith only [Int.floor_le t]
      have hα1 : α < 1 := by
        dsimp [α]; rw [hi_real]; linarith only [Int.lt_floor_add_one t]
      have ht_decomp : t = (i : ℝ) + α := by dsimp [α]; ring
      refine ⟨i, hi_lt, ?_⟩
      rw [ht_decomp, hPlUnit i hi_lt α hα0 hα1]
      have hbary : (1 - α) • V.getD i 0 + α • V.getD ((i + 1) % n) 0 =
          (1 - α) • V.getD i 0 + (0 : ℝ) • V.getD i 0 + α • V.getD ((i + 1) % n) 0 := by
        rw [zero_smul, add_zero]
      rw [hbary]
      exact hMemHull3 _ _ _ (1 - α) 0 α (by linarith only [hα1]) le_rfl hα0 (by ring)
    · intro k
      unfold cornerTri
      have hk_get : V[k.val]'k.isLt = V.getD k.val 0 :=
        (List.getD_eq_getElem V 0 k.isLt).symm
      have h_plus : plCurve V ((k.val : ℝ) + ε) =
          (1 - ε) • V.getD k.val 0 + ε • V.getD ((k.val + 1) % n) 0 :=
        hPlUnit k.val k.isLt ε hε_pos.le (by linarith only [hε_le])
      have h_minus : plCurve V ((k.val : ℝ) - ε) =
          (1 - ε) • V.getD k.val 0 + ε • V.getD ((k.val + n - 1) % n) 0 := by
        rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
        · rw [hk0]; push_cast
          have harg : (0 : ℝ) - ε = (((n - 1 : ℕ) : ℝ) + (1 - ε)) - (n : ℝ) := by
            rw [Nat.cast_sub (show 1 ≤ n by omega)]; push_cast; ring
          rw [harg, hPlSubN,
              hPlUnit (n - 1) (by omega) (1 - ε) (by linarith only [hε_le]) (by linarith only [hε_pos])]
          have hm1 : (0 + n - 1) % n = n - 1 := by
            have h0n : 0 + n - 1 = n - 1 := by omega
            rw [h0n, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
          have hm2 : (n - 1 + 1) % n = 0 := by
            have h : n - 1 + 1 = n := by omega
            rw [h, Nat.mod_self]
          have hc : (1 : ℝ) - (1 - ε) = ε := by ring
          rw [hm1, hm2, hc, add_comm]
        · let m : ℕ := k.val - 1
          have hm_lt : m < n := by omega
          have harg : (k.val : ℝ) - ε = (m : ℝ) + (1 - ε) := by
            have hm_eq : k.val = m + 1 := by omega
            rw [hm_eq]; push_cast; ring
          rw [harg, hPlUnit m hm_lt (1 - ε) (by linarith only [hε_le]) (by linarith only [hε_pos])]
          have hm1 : (k.val + n - 1) % n = m := by
            have h : k.val + n - 1 = m + n := by omega
            rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
          have hm2 : (m + 1) % n = k.val := by
            have h : m + 1 = k.val := by omega
            rw [h, Nat.mod_eq_of_lt k.isLt]
          have hc : (1 : ℝ) - (1 - ε) = ε := by ring
          rw [hm1, hm2, hc, add_comm]
      rw [hk_get, h_plus, h_minus]

  
  let ZPt := ℤ × ℤ × ℤ
  let ZTri := ZPt × ZPt × ZPt
  let q20ToR3 : ZPt → R3 := fun q =>
    BraidClosure.mkR3 ((q.1 : ℝ) / 1048576) ((q.2.1 : ℝ) / 1048576) ((q.2.2 : ℝ) / 1048576)
  let hull3 : ZTri → Set R3 := fun t =>
    convexHull ℝ ({q20ToR3 t.1, q20ToR3 t.2.1, q20ToR3 t.2.2} : Set R3)

  have hHull3Int : ∀ (t : ZTri) (a0 a1 a2 rhsZ : ℤ),
      a0 * t.1.1 + a1 * t.1.2.1 + a2 * t.1.2.2 ≤ rhsZ →
      a0 * t.2.1.1 + a1 * t.2.1.2.1 + a2 * t.2.1.2.2 ≤ rhsZ →
      a0 * t.2.2.1 + a1 * t.2.2.2.1 + a2 * t.2.2.2.2 ≤ rhsZ →
      ∀ p ∈ hull3 t,
        (a0 : ℝ) * p 0 + (a1 : ℝ) * p 1 + (a2 : ℝ) * p 2 ≤ (rhsZ : ℝ) / 1048576 := by
    intro t a0 a1 a2 rhsZ h1 h2 h3 p hp
    have hpt : ∀ q : ZPt, a0 * q.1 + a1 * q.2.1 + a2 * q.2.2 ≤ rhsZ →
        (a0 : ℝ) * (q20ToR3 q) 0 + (a1 : ℝ) * (q20ToR3 q) 1 + (a2 : ℝ) * (q20ToR3 q) 2 ≤
          (rhsZ : ℝ) / 1048576 := by
      intro q hq
      change (a0 : ℝ) * ((q.1 : ℝ) / 1048576) + (a1 : ℝ) * ((q.2.1 : ℝ) / 1048576) +
          (a2 : ℝ) * ((q.2.2 : ℝ) / 1048576) ≤ (rhsZ : ℝ) / 1048576
      have hcast : ((a0 * q.1 + a1 * q.2.1 + a2 * q.2.2 : ℤ) : ℝ) ≤ (rhsZ : ℝ) := by
        exact_mod_cast hq
      have hdiv := div_le_div_of_nonneg_right hcast (by norm_num : (0 : ℝ) ≤ 1048576)
      push_cast at hdiv
      linarith only [hdiv]
    have hsub : ({q20ToR3 t.1, q20ToR3 t.2.1, q20ToR3 t.2.2} : Set R3) ⊆
        {x : R3 | (a0 : ℝ) * x 0 + (a1 : ℝ) * x 1 + (a2 : ℝ) * x 2 ≤ (rhsZ : ℝ) / 1048576} := by
      rintro x (rfl | rfl | rfl)
      · exact hpt t.1 h1
      · exact hpt t.2.1 h2
      · exact hpt t.2.2 h3
    exact convexHull_min hsub (hHalfLe (a0 : ℝ) (a1 : ℝ) (a2 : ℝ) ((rhsZ : ℝ) / 1048576)) hp

  have hHull3Disk : ∀ (t : ZTri) (cZ rhsZ : ℤ),
      0 < cZ →
      cZ * (t.1.1 ^ 2 + t.1.2.1 ^ 2) ≤ rhsZ →
      cZ * (t.2.1.1 ^ 2 + t.2.1.2.1 ^ 2) ≤ rhsZ →
      cZ * (t.2.2.1 ^ 2 + t.2.2.2.1 ^ 2) ≤ rhsZ →
      ∀ p ∈ hull3 t,
        (cZ : ℝ) * 1099511627776 * ((p 0) ^ 2 + (p 1) ^ 2) ≤ (rhsZ : ℝ) := by
    intro t cZ rhsZ hcZ h1 h2 h3 p hp
    let R : ℝ := (rhsZ : ℝ) / ((cZ : ℝ) * 1099511627776)
    have hc_pos : (0 : ℝ) < (cZ : ℝ) := by exact_mod_cast hcZ
    have hden_pos : (0 : ℝ) < (cZ : ℝ) * 1099511627776 := by positivity
    have hpt : ∀ q : ZPt, cZ * (q.1 ^ 2 + q.2.1 ^ 2) ≤ rhsZ →
        ((q20ToR3 q) 0) ^ 2 + ((q20ToR3 q) 1) ^ 2 ≤ R := by
      intro q hq
      change ((q.1 : ℝ) / 1048576) ^ 2 + ((q.2.1 : ℝ) / 1048576) ^ 2 ≤ R
      dsimp [R]
      rw [le_div_iff₀ hden_pos]
      have hcast : ((cZ * (q.1 ^ 2 + q.2.1 ^ 2) : ℤ) : ℝ) ≤ (rhsZ : ℝ) := by
        exact_mod_cast hq
      push_cast at hcast
      have heq : (((q.1 : ℝ) / 1048576) ^ 2 + ((q.2.1 : ℝ) / 1048576) ^ 2) *
          ((cZ : ℝ) * 1099511627776) = (cZ : ℝ) * ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2) := by ring
      rw [heq]
      exact hcast
    have hsub : ({q20ToR3 t.1, q20ToR3 t.2.1, q20ToR3 t.2.2} : Set R3) ⊆
        {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ R} := by
      rintro x (rfl | rfl | rfl)
      · exact hpt t.1 h1
      · exact hpt t.2.1 h2
      · exact hpt t.2.2 h3
    have hmem : (p 0) ^ 2 + (p 1) ^ 2 ≤ R := convexHull_min hsub (hDiskLe R) hp
    dsimp [R] at hmem
    have hm := (le_div_iff₀ hden_pos).mp hmem
    linarith only [hm]

  let allTri : (ZPt → Bool) → ZTri → Bool := fun f t => f t.1 && f t.2.1 && f t.2.2
  have hAnd3 : ∀ {b1 b2 b3 : Bool}, (b1 && b2 && b3) = true →
      b1 = true ∧ b2 = true ∧ b3 = true := by
    intro b1 b2 b3 h
    rcases Bool.and_eq_true_iff.mp h with ⟨h12, h3⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
    exact ⟨h1, h2, h3⟩

  let checkCovA : ZPt → ZTri → Bool := fun v t =>
    let d1 := v.1 * t.1.1 + v.2.1 * t.1.2.1 + v.2.2 * (t.1.2.2 - 344064)
    let d2 := v.1 * t.2.1.1 + v.2.1 * t.2.1.2.1 + v.2.2 * (t.2.1.2.2 - 344064)
    let d3 := v.1 * t.2.2.1 + v.2.1 * t.2.2.2.1 + v.2.2 * (t.2.2.2.2 - 344064)
    let m := min d1 (min d2 d3)
    decide (0 ≤ v.2.2 ∧ 0 < v.1 ^ 2 + v.2.1 ^ 2 ∧ 0 < m ∧
      5 * (v.1 ^ 2 + v.2.1 ^ 2) * 1099511627776 ≤ 8 * m ^ 2)

  let sepBoxC : ZTri → Bool := fun t =>
    allTri (fun q => decide (q.2.2 ≤ 344064)) t ||
    allTri (fun q => decide (344116 ≤ q.2.2)) t ||
    allTri (fun q => decide (q.1 ≤ 782335)) t ||
    allTri (fun q => decide (790529 ≤ q.1)) t ||
    allTri (fun q => decide (q.2.1 ≤ 45055)) t ||
    allTri (fun q => decide (53249 ≤ q.2.1)) t

  let sepBoxB : ZTri → Bool := fun t =>
    allTri (fun q => decide (q.2.2 ≤ 344063)) t ||
    allTri (fun q => decide (344065 ≤ q.2.2)) t ||
    allTri (fun q => decide (q.1 ≤ 786417)) t ||
    allTri (fun q => decide (786433 ≤ q.1)) t ||
    allTri (fun q => decide (q.2.1 ≤ 49151)) t ||
    allTri (fun q => decide (81974 ≤ q.2.1)) t

  let sepBoxA : ZTri → Bool := fun t =>
    allTri (fun q => decide (q.2.2 ≤ 49151)) t ||
    allTri (fun q => decide (344064 ≤ q.2.2)) t ||
    allTri (fun q => decide (q.1 ^ 2 + q.2.1 ^ 2 ≤ 549755813888)) t ||
    allTri (fun q => decide (-524288 ≤ q.2.1 ∧ q.2.1 ≤ 524288 ∧ q.1 ≤ 524288 ∧
      -q.1 - 6 * (q.2.2 - 344064) ≤ 524288)) t ||
    checkCovA (1, -1, 0) t || checkCovA (-1, 1, 0) t || checkCovA (1, 1, 2) t

  let sepEnv : ZTri → Bool := fun t => sepBoxA t && sepBoxB t && sepBoxC t

  have hSepEnvSound : ∀ (t : ZTri), sepEnv t = true → ∀ p ∈ hull3 t, p ∉ f6IsoActiveEnv := by
    intro t hsep p hp henv
    rcases Bool.and_eq_true_iff.mp hsep with ⟨hAB, hC⟩
    rcases Bool.and_eq_true_iff.mp hAB with ⟨hA, hB⟩
    unfold f6IsoActiveEnv at henv
    rcases henv with hBoxA | hBoxB | hBoxC
    · 
      rcases hBoxA with ⟨hA_z1, hA_z2, hA_r1, hA_r2⟩
      have hCovA : ∀ v : ZPt, checkCovA v t = true → False := by
        intro v hv
        obtain ⟨hvz, hvn, hm_pos, hm_sq⟩ := of_decide_eq_true hv
        let d1 : ℤ := v.1 * t.1.1 + v.2.1 * t.1.2.1 + v.2.2 * (t.1.2.2 - 344064)
        let d2 : ℤ := v.1 * t.2.1.1 + v.2.1 * t.2.1.2.1 + v.2.2 * (t.2.1.2.2 - 344064)
        let d3 : ℤ := v.1 * t.2.2.1 + v.2.1 * t.2.2.2.1 + v.2.2 * (t.2.2.2.2 - 344064)
        let m : ℤ := min d1 (min d2 d3)
        have hd1 : m ≤ d1 := min_le_left _ _
        have hd2 : m ≤ d2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hd3 : m ≤ d3 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hlin := hHull3Int t (-v.1) (-v.2.1) (-v.2.2) (-m - 344064 * v.2.2)
          (by dsimp [d1] at hd1; linarith only [hd1])
          (by dsimp [d2] at hd2; linarith only [hd2])
          (by dsimp [d3] at hd3; linarith only [hd3]) p hp
        push_cast at hlin
        have hvz_r : (0 : ℝ) ≤ (v.2.2 : ℝ) := by exact_mod_cast hvz
        have h_zterm : (v.2.2 : ℝ) * (p 2 - 84 / 256) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hvz_r (by linarith only [hA_z2])
        have h_phi : (m : ℝ) / 1048576 ≤ (v.1 : ℝ) * p 0 + (v.2.1 : ℝ) * p 1 := by
          have hrew : (- (m : ℝ) - 344064 * (v.2.2 : ℝ)) / 1048576 =
              -(m : ℝ) / 1048576 - (v.2.2 : ℝ) * (84 / 256) := by ring
          rw [hrew] at hlin
          linarith only [hlin, h_zterm]
        have hm_r_pos : (0 : ℝ) < (m : ℝ) / 1048576 := by
          have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          positivity
        have h_sq1 : ((m : ℝ) / 1048576) ^ 2 ≤ ((v.1 : ℝ) * p 0 + (v.2.1 : ℝ) * p 1) ^ 2 := by
          have hm1 := mul_self_le_mul_self hm_r_pos.le h_phi
          nlinarith only [hm1]
        have h_lag : ((v.1 : ℝ) * p 0 + (v.2.1 : ℝ) * p 1) ^ 2 ≤
            ((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) := by
          have hid : ((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) -
              ((v.1 : ℝ) * p 0 + (v.2.1 : ℝ) * p 1) ^ 2 =
              ((v.1 : ℝ) * p 1 - (v.2.1 : ℝ) * p 0) ^ 2 := by ring
          have hnn := sq_nonneg ((v.1 : ℝ) * p 1 - (v.2.1 : ℝ) * p 0)
          linarith only [hid, hnn]
        have hvn_r : (0 : ℝ) < (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 := by exact_mod_cast hvn
        have hm_sq_r : 5 * ((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2) * 1099511627776 ≤ 8 * (m : ℝ) ^ 2 := by
          exact_mod_cast hm_sq
        have h_up : ((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) <
            ((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2) * (5 / 8) :=
          mul_lt_mul_of_pos_left hA_r2 hvn_r
        have h_id_m : 8 * ((m : ℝ) / 1048576) ^ 2 * 1099511627776 = 8 * (m : ℝ) ^ 2 := by ring
        linarith only [h_sq1, h_lag, hm_sq_r, h_up, h_id_m]
      rcases Bool.or_eq_true_iff.mp hA with hA123456 | hA7
      · rcases Bool.or_eq_true_iff.mp hA123456 with hA12345 | hA6
        · rcases Bool.or_eq_true_iff.mp hA12345 with hA1234 | hA5
          · rcases Bool.or_eq_true_iff.mp hA1234 with hA123 | hA4
            · rcases Bool.or_eq_true_iff.mp hA123 with hA12 | hA3
              · rcases Bool.or_eq_true_iff.mp hA12 with hA1 | hA2
                · obtain ⟨d1, d2, d3⟩ := hAnd3 hA1
                  have q1 := of_decide_eq_true d1
                  have q2 := of_decide_eq_true d2
                  have q3 := of_decide_eq_true d3
                  have hz := hHull3Int t 0 0 1 49151 (by omega) (by omega) (by omega) p hp
                  norm_num at hz; linarith only [hz, hA_z1]
                · obtain ⟨d1, d2, d3⟩ := hAnd3 hA2
                  have q1 := of_decide_eq_true d1
                  have q2 := of_decide_eq_true d2
                  have q3 := of_decide_eq_true d3
                  have hz := hHull3Int t 0 0 (-1) (-344064) (by omega) (by omega) (by omega) p hp
                  norm_num at hz; linarith only [hz, hA_z2]
              · obtain ⟨d1, d2, d3⟩ := hAnd3 hA3
                have q1 := of_decide_eq_true d1
                have q2 := of_decide_eq_true d2
                have q3 := of_decide_eq_true d3
                have hr := hHull3Disk t 1 549755813888 (by decide)
                  (by linarith only [q1]) (by linarith only [q2]) (by linarith only [q3]) p hp
                norm_num at hr; linarith only [hr, hA_r1]
            · obtain ⟨d1, d2, d3⟩ := hAnd3 hA4
              have q1 := of_decide_eq_true d1
              have q2 := of_decide_eq_true d2
              have q3 := of_decide_eq_true d3
              have hy_lo := hHull3Int t 0 (-1) 0 524288
                (by linarith only [q1.1]) (by linarith only [q2.1]) (by linarith only [q3.1]) p hp
              have hy_hi := hHull3Int t 0 1 0 524288
                (by linarith only [q1.2.1]) (by linarith only [q2.2.1]) (by linarith only [q3.2.1]) p hp
              have hx_hi := hHull3Int t 1 0 0 524288
                (by linarith only [q1.2.2.1]) (by linarith only [q2.2.2.1]) (by linarith only [q3.2.2.1]) p hp
              have h_tilt := hHull3Int t (-1) 0 (-6) (-1540096)
                (by linarith only [q1.2.2.2]) (by linarith only [q2.2.2.2]) (by linarith only [q3.2.2.2]) p hp
              norm_num at hy_lo hy_hi hx_hi h_tilt
              have hx_lo : -(1 / 2 : ℝ) ≤ p 0 := by linarith only [h_tilt, hA_z2]
              have hx_sq : (p 0) ^ 2 ≤ 1 / 4 := by
                have hm := mul_nonpos_of_nonneg_of_nonpos
                  (by linarith only [hx_lo] : 0 ≤ p 0 + 1 / 2)
                  (by linarith only [hx_hi] : p 0 - 1 / 2 ≤ 0)
                have hid : (p 0 + 1 / 2) * (p 0 - 1 / 2) = (p 0) ^ 2 - 1 / 4 := by ring
                linarith only [hm, hid]
              have hy_sq : (p 1) ^ 2 ≤ 1 / 4 := by
                have hm := mul_nonpos_of_nonneg_of_nonpos
                  (by linarith only [hy_lo] : 0 ≤ p 1 + 1 / 2)
                  (by linarith only [hy_hi] : p 1 - 1 / 2 ≤ 0)
                have hid : (p 1 + 1 / 2) * (p 1 - 1 / 2) = (p 1) ^ 2 - 1 / 4 := by ring
                linarith only [hm, hid]
              linarith only [hx_sq, hy_sq, hA_r1]
          · exact hCovA (1, -1, 0) hA5
        · exact hCovA (-1, 1, 0) hA6
      · exact hCovA (1, 1, 2) hA7
    · 
      unfold f6IsoEps at hBoxB
      rcases hBoxB with ⟨hB_z, hB_x1, hB_x2, hB_y1, hB_y2⟩
      rcases Bool.or_eq_true_iff.mp hB with hB12345 | hB6
      · rcases Bool.or_eq_true_iff.mp hB12345 with hB1234 | hB5
        · rcases Bool.or_eq_true_iff.mp hB1234 with hB123 | hB4
          · rcases Bool.or_eq_true_iff.mp hB123 with hB12 | hB3
            · rcases Bool.or_eq_true_iff.mp hB12 with hB1 | hB2
              · obtain ⟨d1, d2, d3⟩ := hAnd3 hB1
                have q1 := of_decide_eq_true d1
                have q2 := of_decide_eq_true d2
                have q3 := of_decide_eq_true d3
                have hz := hHull3Int t 0 0 1 344063 (by omega) (by omega) (by omega) p hp
                norm_num at hz; linarith only [hz, hB_z]
              · obtain ⟨d1, d2, d3⟩ := hAnd3 hB2
                have q1 := of_decide_eq_true d1
                have q2 := of_decide_eq_true d2
                have q3 := of_decide_eq_true d3
                have hz := hHull3Int t 0 0 (-1) (-344065) (by omega) (by omega) (by omega) p hp
                norm_num at hz; linarith only [hz, hB_z]
            · obtain ⟨d1, d2, d3⟩ := hAnd3 hB3
              have q1 := of_decide_eq_true d1
              have q2 := of_decide_eq_true d2
              have q3 := of_decide_eq_true d3
              have hx := hHull3Int t 1 0 0 786417 (by omega) (by omega) (by omega) p hp
              norm_num at hx hB_x1; linarith only [hx, hB_x1]
          · obtain ⟨d1, d2, d3⟩ := hAnd3 hB4
            have q1 := of_decide_eq_true d1
            have q2 := of_decide_eq_true d2
            have q3 := of_decide_eq_true d3
            have hx := hHull3Int t (-1) 0 0 (-786433) (by omega) (by omega) (by omega) p hp
            norm_num at hx; linarith only [hx, hB_x2]
        · obtain ⟨d1, d2, d3⟩ := hAnd3 hB5
          have q1 := of_decide_eq_true d1
          have q2 := of_decide_eq_true d2
          have q3 := of_decide_eq_true d3
          have hy := hHull3Int t 0 1 0 49151 (by omega) (by omega) (by omega) p hp
          norm_num at hy; linarith only [hy, hB_y1]
      · obtain ⟨d1, d2, d3⟩ := hAnd3 hB6
        have q1 := of_decide_eq_true d1
        have q2 := of_decide_eq_true d2
        have q3 := of_decide_eq_true d3
        have hy := hHull3Int t 0 (-1) 0 (-81974) (by omega) (by omega) (by omega) p hp
        norm_num at hy hB_y2; linarith only [hy, hB_y2]
    · 
      unfold f6IsoEps at hBoxC
      rcases hBoxC with ⟨hC_z1, hC_z2, hC_x1, hC_x2, hC_y1, hC_y2⟩
      rcases Bool.or_eq_true_iff.mp hC with hC12345 | hC6
      · rcases Bool.or_eq_true_iff.mp hC12345 with hC1234 | hC5
        · rcases Bool.or_eq_true_iff.mp hC1234 with hC123 | hC4
          · rcases Bool.or_eq_true_iff.mp hC123 with hC12 | hC3
            · rcases Bool.or_eq_true_iff.mp hC12 with hC1 | hC2
              · obtain ⟨d1, d2, d3⟩ := hAnd3 hC1
                have q1 := of_decide_eq_true d1
                have q2 := of_decide_eq_true d2
                have q3 := of_decide_eq_true d3
                have hz := hHull3Int t 0 0 1 344064 (by omega) (by omega) (by omega) p hp
                norm_num at hz; linarith only [hz, hC_z1]
              · obtain ⟨d1, d2, d3⟩ := hAnd3 hC2
                have q1 := of_decide_eq_true d1
                have q2 := of_decide_eq_true d2
                have q3 := of_decide_eq_true d3
                have hz := hHull3Int t 0 0 (-1) (-344116) (by omega) (by omega) (by omega) p hp
                norm_num at hz hC_z2; linarith only [hz, hC_z2]
            · obtain ⟨d1, d2, d3⟩ := hAnd3 hC3
              have q1 := of_decide_eq_true d1
              have q2 := of_decide_eq_true d2
              have q3 := of_decide_eq_true d3
              have hx := hHull3Int t 1 0 0 782335 (by omega) (by omega) (by omega) p hp
              norm_num at hx; linarith only [hx, hC_x1]
          · obtain ⟨d1, d2, d3⟩ := hAnd3 hC4
            have q1 := of_decide_eq_true d1
            have q2 := of_decide_eq_true d2
            have q3 := of_decide_eq_true d3
            have hx := hHull3Int t (-1) 0 0 (-790529) (by omega) (by omega) (by omega) p hp
            norm_num at hx; linarith only [hx, hC_x2]
        · obtain ⟨d1, d2, d3⟩ := hAnd3 hC5
          have q1 := of_decide_eq_true d1
          have q2 := of_decide_eq_true d2
          have q3 := of_decide_eq_true d3
          have hy := hHull3Int t 0 1 0 45055 (by omega) (by omega) (by omega) p hp
          norm_num at hy; linarith only [hy, hC_y1]
      · obtain ⟨d1, d2, d3⟩ := hAnd3 hC6
        have q1 := of_decide_eq_true d1
        have q2 := of_decide_eq_true d2
        have q3 := of_decide_eq_true d3
        have hy := hHull3Int t 0 (-1) 0 (-53249) (by omega) (by omega) (by omega) p hp
        norm_num at hy; linarith only [hy, hC_y2]

  let checkCovT : (ℤ × ℤ) → ZTri → Bool := fun v t =>
    let d1 := v.1 * t.1.1 + v.2 * t.1.2.1
    let d2 := v.1 * t.2.1.1 + v.2 * t.2.1.2.1
    let d3 := v.1 * t.2.2.1 + v.2 * t.2.2.2.1
    let m := min d1 (min d2 d3)
    decide (0 < v.1 ^ 2 + v.2 ^ 2 ∧ 0 < m ∧
      81 * (v.1 ^ 2 + v.2 ^ 2) * 1099511627776 < 64 * m ^ 2)

  let torusSep : ZTri → Bool := fun t =>
    allTri (fun q => decide (65537 ≤ q.2.2)) t ||
    allTri (fun q => decide (q.2.2 ≤ -65537)) t ||
    allTri (fun q => decide (64 * (q.1 ^ 2 + q.2.1 ^ 2) ≤ 49 * 1099511627776 - 1)) t ||
    checkCovT (1, -1) t || checkCovT (-1, 1) t || checkCovT (-1, 0) t

  have hTorusSound : ∀ (t : ZTri), torusSep t = true → Disjoint (hull3 t) rbgTorus3 := by
    intro t htor
    rw [Set.disjoint_left]
    intro p hp hmem
    unfold rbgTorus3 at hmem
    rcases hmem with ⟨hT_in, hT_out, hT_z⟩
    rcases abs_le.mp hT_z with ⟨hT_zlo, hT_zhi⟩
    have hCovT : ∀ v : ℤ × ℤ, checkCovT v t = true → False := by
      intro v hv
      obtain ⟨hvn, hm_pos, hm_sq⟩ := of_decide_eq_true hv
      let d1 : ℤ := v.1 * t.1.1 + v.2 * t.1.2.1
      let d2 : ℤ := v.1 * t.2.1.1 + v.2 * t.2.1.2.1
      let d3 : ℤ := v.1 * t.2.2.1 + v.2 * t.2.2.2.1
      let m : ℤ := min d1 (min d2 d3)
      have hd1 : m ≤ d1 := min_le_left _ _
      have hd2 : m ≤ d2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hd3 : m ≤ d3 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hlin := hHull3Int t (-v.1) (-v.2) 0 (-m)
        (by dsimp [d1] at hd1; linarith only [hd1])
        (by dsimp [d2] at hd2; linarith only [hd2])
        (by dsimp [d3] at hd3; linarith only [hd3]) p hp
      push_cast at hlin
      have h_phi : (m : ℝ) / 1048576 ≤ (v.1 : ℝ) * p 0 + (v.2 : ℝ) * p 1 := by
        linarith only [hlin]
      have hm_r_pos : (0 : ℝ) < (m : ℝ) / 1048576 := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        positivity
      have h_sq1 : ((m : ℝ) / 1048576) ^ 2 ≤ ((v.1 : ℝ) * p 0 + (v.2 : ℝ) * p 1) ^ 2 := by
        have hm1 := mul_self_le_mul_self hm_r_pos.le h_phi
        nlinarith only [hm1]
      have h_lag : ((v.1 : ℝ) * p 0 + (v.2 : ℝ) * p 1) ^ 2 ≤
          ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) := by
        have hid : ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) -
            ((v.1 : ℝ) * p 0 + (v.2 : ℝ) * p 1) ^ 2 =
            ((v.1 : ℝ) * p 1 - (v.2 : ℝ) * p 0) ^ 2 := by ring
        have hnn := sq_nonneg ((v.1 : ℝ) * p 1 - (v.2 : ℝ) * p 0)
        linarith only [hid, hnn]
      have hvn_r : (0 : ℝ) < (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by exact_mod_cast hvn
      have hm_sq_r : 81 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * 1099511627776 < 64 * (m : ℝ) ^ 2 := by
        exact_mod_cast hm_sq
      norm_num at hT_out
      have h_up : ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) ≤
          ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (81 / 64) :=
        mul_le_mul_of_nonneg_left hT_out hvn_r.le
      have h_id_m : 64 * ((m : ℝ) / 1048576) ^ 2 * 1099511627776 = 64 * (m : ℝ) ^ 2 := by ring
      linarith only [h_sq1, h_lag, hm_sq_r, h_up, h_id_m]
    rcases Bool.or_eq_true_iff.mp htor with hT12345 | hT6
    · rcases Bool.or_eq_true_iff.mp hT12345 with hT1234 | hT5
      · rcases Bool.or_eq_true_iff.mp hT1234 with hT123 | hT4
        · rcases Bool.or_eq_true_iff.mp hT123 with hT12 | hT3
          · rcases Bool.or_eq_true_iff.mp hT12 with hT1 | hT2
            · obtain ⟨d1, d2, d3⟩ := hAnd3 hT1
              have q1 := of_decide_eq_true d1
              have q2 := of_decide_eq_true d2
              have q3 := of_decide_eq_true d3
              have hz := hHull3Int t 0 0 (-1) (-65537) (by omega) (by omega) (by omega) p hp
              norm_num at hz; linarith only [hz, hT_zhi]
            · obtain ⟨d1, d2, d3⟩ := hAnd3 hT2
              have q1 := of_decide_eq_true d1
              have q2 := of_decide_eq_true d2
              have q3 := of_decide_eq_true d3
              have hz := hHull3Int t 0 0 1 (-65537) (by omega) (by omega) (by omega) p hp
              norm_num at hz; linarith only [hz, hT_zlo]
          · obtain ⟨d1, d2, d3⟩ := hAnd3 hT3
            have q1 := of_decide_eq_true d1
            have q2 := of_decide_eq_true d2
            have q3 := of_decide_eq_true d3
            have hr := hHull3Disk t 64 (49 * 1099511627776 - 1) (by decide) q1 q2 q3 p hp
            norm_num at hr hT_in
            linarith only [hr, hT_in]
        · exact hCovT (1, -1) hT4
      · exact hCovT (-1, 1) hT5
    · exact hCovT (-1, 0) hT6

  let dirSep : (ZPt → ℤ) → ZTri → ZTri → Bool := fun pr a b =>
    let m := max (pr a.1) (max (pr a.2.1) (pr a.2.2))
    allTri (fun q => decide (m + 1 ≤ pr q)) b

  let bboxSep : ZTri → ZTri → Bool := fun a b =>
    dirSep (fun q => q.1) a b || dirSep (fun q => q.1) b a ||
    dirSep (fun q => q.2.1) a b || dirSep (fun q => q.2.1) b a ||
    dirSep (fun q => q.2.2) a b || dirSep (fun q => q.2.2) b a

  have hBboxSound : ∀ (a b : ZTri), bboxSep a b = true → Disjoint (hull3 a) (hull3 b) := by
    have hX : ∀ (a b : ZTri), dirSep (fun q => q.1) a b = true → Disjoint (hull3 a) (hull3 b) := by
      intro a b h
      let m := max a.1.1 (max a.2.1.1 a.2.2.1)
      have ha1 : a.1.1 ≤ m := le_max_left _ _
      have ha2 : a.2.1.1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have ha3 : a.2.2.1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨d1, d2, d3⟩ := hAnd3 h
      have hb1 : m + 1 ≤ b.1.1 := of_decide_eq_true d1
      have hb2 : m + 1 ≤ b.2.1.1 := of_decide_eq_true d2
      have hb3 : m + 1 ≤ b.2.2.1 := of_decide_eq_true d3
      rw [Set.disjoint_left]
      intro p hpa hpb
      have hle := hHull3Int a 1 0 0 m (by linarith only [ha1]) (by linarith only [ha2])
        (by linarith only [ha3]) p hpa
      have hge := hHull3Int b (-1) 0 0 (-(m + 1)) (by linarith only [hb1])
        (by linarith only [hb2]) (by linarith only [hb3]) p hpb
      push_cast at hle hge
      have hgap : (m : ℝ) / 1048576 < ((m : ℝ) + 1) / 1048576 := by linarith
      have hrew : -((m : ℝ) + 1) / 1048576 = -(((m : ℝ) + 1) / 1048576) := by ring
      rw [hrew] at hge
      linarith only [hle, hge, hgap]
    have hY : ∀ (a b : ZTri), dirSep (fun q => q.2.1) a b = true → Disjoint (hull3 a) (hull3 b) := by
      intro a b h
      let m := max a.1.2.1 (max a.2.1.2.1 a.2.2.2.1)
      have ha1 : a.1.2.1 ≤ m := le_max_left _ _
      have ha2 : a.2.1.2.1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have ha3 : a.2.2.2.1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨d1, d2, d3⟩ := hAnd3 h
      have hb1 : m + 1 ≤ b.1.2.1 := of_decide_eq_true d1
      have hb2 : m + 1 ≤ b.2.1.2.1 := of_decide_eq_true d2
      have hb3 : m + 1 ≤ b.2.2.2.1 := of_decide_eq_true d3
      rw [Set.disjoint_left]
      intro p hpa hpb
      have hle := hHull3Int a 0 1 0 m (by linarith only [ha1]) (by linarith only [ha2])
        (by linarith only [ha3]) p hpa
      have hge := hHull3Int b 0 (-1) 0 (-(m + 1)) (by linarith only [hb1])
        (by linarith only [hb2]) (by linarith only [hb3]) p hpb
      push_cast at hle hge
      have hgap : (m : ℝ) / 1048576 < ((m : ℝ) + 1) / 1048576 := by linarith
      have hrew : -((m : ℝ) + 1) / 1048576 = -(((m : ℝ) + 1) / 1048576) := by ring
      rw [hrew] at hge
      linarith only [hle, hge, hgap]
    have hZ : ∀ (a b : ZTri), dirSep (fun q => q.2.2) a b = true → Disjoint (hull3 a) (hull3 b) := by
      intro a b h
      let m := max a.1.2.2 (max a.2.1.2.2 a.2.2.2.2)
      have ha1 : a.1.2.2 ≤ m := le_max_left _ _
      have ha2 : a.2.1.2.2 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have ha3 : a.2.2.2.2 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨d1, d2, d3⟩ := hAnd3 h
      have hb1 : m + 1 ≤ b.1.2.2 := of_decide_eq_true d1
      have hb2 : m + 1 ≤ b.2.1.2.2 := of_decide_eq_true d2
      have hb3 : m + 1 ≤ b.2.2.2.2 := of_decide_eq_true d3
      rw [Set.disjoint_left]
      intro p hpa hpb
      have hle := hHull3Int a 0 0 1 m (by linarith only [ha1]) (by linarith only [ha2])
        (by linarith only [ha3]) p hpa
      have hge := hHull3Int b 0 0 (-1) (-(m + 1)) (by linarith only [hb1])
        (by linarith only [hb2]) (by linarith only [hb3]) p hpb
      push_cast at hle hge
      have hgap : (m : ℝ) / 1048576 < ((m : ℝ) + 1) / 1048576 := by linarith
      have hrew : -((m : ℝ) + 1) / 1048576 = -(((m : ℝ) + 1) / 1048576) := by ring
      rw [hrew] at hge
      linarith only [hle, hge, hgap]
    intro a b h
    rcases Bool.or_eq_true_iff.mp h with h12345 | h6
    · rcases Bool.or_eq_true_iff.mp h12345 with h1234 | h5
      · rcases Bool.or_eq_true_iff.mp h1234 with h123 | h4
        · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · exact hX a b h1
            · exact (hX b a h2).symm
          · exact hY a b h3
        · exact (hY b a h4).symm
      · exact hZ a b h5
    · exact (hZ b a h6).symm

  
  let addZ : ZPt → ZPt → ZPt := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  let scaleZ : ℤ → ZPt → ZPt := fun c a => (c * a.1, c * a.2.1, c * a.2.2)

  have hQ256_id : ∀ q : ZPt, q256ToR3 q = q20ToR3 (scaleZ 4096 q) := by
    intro q; ext i; fin_cases i <;>
      simp [q256ToR3, q20ToR3, scaleZ, BraidClosure.mkR3] <;> push_cast <;> ring
  have hQ256_mix1 : ∀ a b : ZPt,
      (1 - (1 / 4096 : ℝ)) • q256ToR3 a + (1 / 4096 : ℝ) • q256ToR3 b =
        q20ToR3 (addZ (scaleZ 4095 a) b) := by
    intro a b; ext i; fin_cases i <;>
      simp [q256ToR3, q20ToR3, addZ, scaleZ, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> push_cast <;> ring
  have hQ256_mix2 : ∀ a b : ZPt,
      (1 / 4096 : ℝ) • q256ToR3 a + (1 - (1 / 4096 : ℝ)) • q256ToR3 b =
        q20ToR3 (addZ a (scaleZ 4095 b)) := by
    intro a b; ext i; fin_cases i <;>
      simp [q256ToR3, q20ToR3, addZ, scaleZ, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> push_cast <;> ring
  have hQ64_id : ∀ q : ZPt, q64ToR3 q = q20ToR3 (scaleZ 16384 q) := by
    intro q; ext i; fin_cases i <;>
      simp [q64ToR3, q20ToR3, scaleZ, BraidClosure.mkR3] <;> push_cast <;> ring
  have hQ64_mix : ∀ a b : ZPt,
      (1 - (1 / 1024 : ℝ)) • q64ToR3 a + (1 / 1024 : ℝ) • q64ToR3 b =
        q20ToR3 (addZ (scaleZ 16368 a) (scaleZ 16 b)) := by
    intro a b; ext i; fin_cases i <;>
      simp [q64ToR3, q20ToR3, addZ, scaleZ, BraidClosure.mkR3,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> push_cast <;> ring

  have hMapGetD : ∀ (L : List ZPt) (f : ZPt → R3) (m : ℕ),
      m < L.length → (L.map f).getD m 0 = f (L.getD m (0, 0, 0)) := by
    intro L f m hm
    have hm' : m < (L.map f).length := by rw [List.length_map]; exact hm
    rw [List.getD_eq_getElem (L.map f) 0 hm', List.getElem_map,
        ← List.getD_eq_getElem L (0, 0, 0) hm]

  
  have hBSumSharedEval : ∀ s ∈ Set.Icc (-17 + f6IsoEps) (93 - f6IsoEps),
      B_sum.curve (f6IsoAlphaSp s) =
        smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) (2 * Real.pi * (s + 18) / 112) := by
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hM1_eq : f6IsoM1 = 1303 / 322 - 9 / 7254016 * Real.pi := by
      unfold f6IsoM1 frame6Delta1 frame6Delta2
      field_simp [hpi_ne]
      ring
    have hM1_gt4 : 4 < f6IsoM1 := by linarith only [hM1_eq, hpi_lt4]
    have hM1_pos : 0 < f6IsoM1 := by linarith only [hM1_gt4]
    have hM1_ne : f6IsoM1 ≠ 0 := ne_of_gt hM1_pos
    have hM0_pos : 0 < f6IsoM0 := by
      unfold f6IsoM0; positivity
    have hM0_lt : f6IsoM0 < Real.pi / 224 := by
      unfold f6IsoM0
      rw [div_lt_iff₀ hM1_pos]
      have h4 : (Real.pi / 224) * 4 < (Real.pi / 224) * f6IsoM1 :=
        mul_lt_mul_of_pos_left hM1_gt4 (by positivity)
      linarith only [h4]
    intro s hs
    have hs_wide : s ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps) := by
      unfold f6IsoEps at hs ⊢
      exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hα : f6IsoAlphaSp s = Real.pi / 4 + f6IsoM0 * (s - 38) := hAlphaShared s hs_wide
    have hs_sub_lo : -55 < s - 38 := by unfold f6IsoEps at hs; linarith only [hs.1]
    have hs_sub_hi : s - 38 < 55 := by unfold f6IsoEps at hs; linarith only [hs.2]
    have h_shift_lo : -(63 / 256) * Real.pi < f6IsoM0 * (s - 38) := by
      have h1 : f6IsoM0 * (-55) < f6IsoM0 * (s - 38) :=
        mul_lt_mul_of_pos_left hs_sub_lo hM0_pos
      have h2 : (Real.pi / 224) * (-55) < f6IsoM0 * (-55) := by
        have := mul_lt_mul_of_pos_right hM0_lt (by norm_num : (0 : ℝ) < 55)
        linarith only [this]
      linarith only [h1, h2, hpi_pos]
    have h_shift_hi : f6IsoM0 * (s - 38) < (63 / 256) * Real.pi := by
      have h1 : f6IsoM0 * (s - 38) < f6IsoM0 * 55 :=
        mul_lt_mul_of_pos_left hs_sub_hi hM0_pos
      have h2 : f6IsoM0 * 55 < (Real.pi / 224) * 55 :=
        mul_lt_mul_of_pos_right hM0_lt (by norm_num : (0 : ℝ) < 55)
      linarith only [h1, h2, hpi_pos]
    let θB : ℝ := f6IsoAlphaSp s
    have hθB_mem : θB ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256) := by
      dsimp [θB]; rw [hα]
      exact ⟨by linarith only [h_shift_lo], by linarith only [h_shift_hi]⟩
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hθB_nonneg : 0 ≤ θB := by linarith only [hθB_mem.1, hpi_pos]
    have hθB_le_pi2 : θB ≤ Real.pi / 2 := by linarith only [hθB_mem.2, hpi_pos]
    have hθB_lt_2pi : θB < 2 * Real.pi := by linarith only [hθB_le_pi2, hpi_pos]
    have hfl0 : Int.floor (θB / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [div_nonneg hθB_nonneg h2pi_pos.le],
             by simp [(div_lt_one h2pi_pos).mpr hθB_lt_2pi]⟩
    rw [hBSum]
    change frame6BSumCurve B_init θB = _
    unfold frame6BSumCurve
    dsimp only []
    rw [hfl0]
    simp only [Int.cast_zero, mul_zero, sub_zero, if_pos hθB_le_pi2]
    rw [hB6, hSig1Aff θB hθB_mem]
    have hsig_arg : Real.pi + f6IsoM1 * (θB - Real.pi / 4) = 2 * Real.pi * (s + 18) / 112 := by
      dsimp [θB]
      rw [hα]
      unfold f6IsoM0
      field_simp [hM1_ne]
      ring
    rw [hsig_arg]

  
  let bsAt : ℕ → ZPt := fun i => frame6BandSumQ256.getD (i % 131) (0, 0, 0)
  let b6At : ℕ → ZPt := fun i => frame6BlueQ256.getD (i % 112) (0, 0, 0)
  let g6At : ℕ → ZPt := fun i => frame6GreenQ64.getD (i % 4) (0, 0, 0)
  let inTruncBS : ℕ → ZTri := fun i =>
    let qc := bsAt i
    let qp := bsAt (i + 130)
    let p1 := addZ (scaleZ 4095 qc) qp
    let p2 := addZ qc (scaleZ 4095 qp)
    (p1, p1, p2)
  let outTruncBS : ℕ → ZTri := fun i =>
    let qc := bsAt i
    let qn := bsAt (i + 1)
    let p1 := addZ (scaleZ 4095 qc) qn
    let p2 := addZ qc (scaleZ 4095 qn)
    (p1, p1, p2)
  let cornerBS : ℕ → ZTri := fun i =>
    let qc := bsAt i
    let qp := bsAt (i + 130)
    let qn := bsAt (i + 1)
    (addZ (scaleZ 4095 qc) qp, scaleZ 4096 qc, addZ (scaleZ 4095 qc) qn)
  let edgeBS : ℕ → ZTri := fun i =>
    let qc := bsAt i
    let qn := bsAt (i + 1)
    (scaleZ 4096 qc, scaleZ 4096 qc, scaleZ 4096 qn)
  let edgeG6 : ℕ → ZTri := fun j =>
    let gc := g6At j
    let gn := g6At (j + 1)
    (scaleZ 16384 gc, scaleZ 16384 gc, scaleZ 16384 gn)
  let cornerG6 : ℕ → ZTri := fun j =>
    let gc := g6At j
    let gp := g6At (j + 3)
    let gn := g6At (j + 1)
    (addZ (scaleZ 16368 gc) (scaleZ 16 gp),
     scaleZ 16384 gc,
     addZ (scaleZ 16368 gc) (scaleZ 16 gn))
  let g6All8 : List ZTri :=
    [edgeG6 0, cornerG6 0, edgeG6 1, cornerG6 1,
     edgeG6 2, cornerG6 2, edgeG6 3, cornerG6 3]

  have hLengths :
      frame6BandSumQ256.length = 131 ∧
      frame6BlueQ256.length = 112 ∧
      frame6GreenQ64.length = 4 := ⟨rfl, rfl, rfl⟩

  have hEndMatch :
      ((-17 : ℤ) % 131).toNat = 114 ∧
      ((-17 + 18 : ℤ) % 112).toNat = 1 ∧
      bsAt 114 = b6At 1 ∧ bsAt 115 = b6At 2 ∧
      ((93 : ℤ) % 131).toNat = 93 ∧
      ((93 + 18 : ℤ) % 112).toNat = 111 ∧
      bsAt 92 = b6At 110 ∧ bsAt 93 = b6At 111 := by decide

  have hIntMatch :
      (List.range 109).all (fun m =>
        let ik := (((m : ℤ) - 16) % 131).toNat
        let ib := m + 2
        decide (bsAt (ik + 130) = b6At (ib + 111) ∧
                bsAt ik = b6At ib ∧
                bsAt (ik + 1) = b6At (ib + 1))) = true := by decide

  have hCertShared :
      sepEnv (outTruncBS 114) = true ∧
      sepEnv (inTruncBS 93) = true ∧
      (List.range 109).all (fun m =>
        let ik := (((m : ℤ) - 16) % 131).toNat
        sepEnv (inTruncBS ik) && sepEnv (outTruncBS ik) && sepEnv (cornerBS ik)) = true := by decide

  have hCertPoly :
      (List.range 131).all (fun i =>
        let e := edgeBS i
        let c := cornerBS i
        torusSep e && torusSep c &&
          g6All8.all (fun g => bboxSep e g && bboxSep c g)) = true := by decide

  have hLenBS : frame6BandSumVerts.length = 131 := by
    unfold frame6BandSumVerts; rw [List.length_map, hLengths.1]
  have hLenB6 : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map, hLengths.2.1]
  have hLenG6 : frame6GreenVerts.length = 4 := by
    unfold frame6GreenVerts; rw [List.length_map, hLengths.2.2]

  have hGetBS : ∀ i : ℕ, frame6BandSumVerts.getD (i % 131) 0 = q256ToR3 (bsAt i) := by
    intro i
    unfold frame6BandSumVerts
    rw [hMapGetD frame6BandSumQ256 q256ToR3 (i % 131) (by rw [hLengths.1]; exact Nat.mod_lt _ (by decide))]
  have hGetB6 : ∀ i : ℕ, frame6BlueVerts.getD (i % 112) 0 = q256ToR3 (b6At i) := by
    intro i
    unfold frame6BlueVerts
    rw [hMapGetD frame6BlueQ256 q256ToR3 (i % 112) (by rw [hLengths.2.1]; exact Nat.mod_lt _ (by decide))]
  have hGetG6 : ∀ j : ℕ, frame6GreenVerts.getD (j % 4) 0 = q64ToR3 (g6At j) := by
    intro j
    unfold frame6GreenVerts
    rw [hMapGetD frame6GreenQ64 q64ToR3 (j % 4) (by rw [hLengths.2.2]; exact Nat.mod_lt _ (by decide))]

  have hInTruncHull : ∀ i : ℕ,
      convexHull ℝ ({(1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt i) + (1 / 4096 : ℝ) • q256ToR3 (bsAt (i + 130)),
                     (1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt i) + (1 / 4096 : ℝ) • q256ToR3 (bsAt (i + 130)),
                     (1 / 4096 : ℝ) • q256ToR3 (bsAt i) + (1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt (i + 130))} : Set R3) =
        hull3 (inTruncBS i) := by
    intro i; dsimp [hull3, inTruncBS]; rw [hQ256_mix1, hQ256_mix2]
  have hOutTruncHull : ∀ i : ℕ,
      convexHull ℝ ({(1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt i) + (1 / 4096 : ℝ) • q256ToR3 (bsAt (i + 1)),
                     (1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt i) + (1 / 4096 : ℝ) • q256ToR3 (bsAt (i + 1)),
                     (1 / 4096 : ℝ) • q256ToR3 (bsAt i) + (1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt (i + 1))} : Set R3) =
        hull3 (outTruncBS i) := by
    intro i; dsimp [hull3, outTruncBS]; rw [hQ256_mix1, hQ256_mix2]
  have hCornerBSHull : ∀ i : ℕ,
      convexHull ℝ ({(1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt i) + (1 / 4096 : ℝ) • q256ToR3 (bsAt (i + 130)),
                     q256ToR3 (bsAt i),
                     (1 - (1 / 4096 : ℝ)) • q256ToR3 (bsAt i) + (1 / 4096 : ℝ) • q256ToR3 (bsAt (i + 1))} : Set R3) =
        hull3 (cornerBS i) := by
    intro i; dsimp [hull3, cornerBS]; rw [hQ256_mix1, hQ256_mix1, hQ256_id]

  refine ⟨?_, ?_⟩
  · 
    intro s hs
    rw [hBSumSharedEval s hs, hKPoly]
    have hBS_ne : frame6BandSumVerts.length ≠ 0 := by rw [hLenBS]; decide
    have hB6_ne : frame6BlueVerts.length ≠ 0 := by rw [hLenB6]; decide
    have hLocK := hLocalCR frame6BandSumVerts (1 / 4096) s hBS_ne (by norm_num) (by norm_num)
    have hLocB := hLocalCR frame6BlueVerts (1 / 4096) (s + 18) hB6_ne (by norm_num) (by norm_num)
    have h131_r : ((131 : ℕ) : ℝ) = 131 := by norm_num
    have h131_z : ((131 : ℕ) : ℤ) = 131 := rfl
    have h112_r : ((112 : ℕ) : ℝ) = 112 := by norm_num
    have h112_z : ((112 : ℕ) : ℤ) = 112 := rfl
    rw [hLenBS] at hLocK
    rw [hLenB6] at hLocB
    dsimp only [] at hLocK hLocB
    rw [h131_r, h131_z] at hLocK
    rw [h112_r, h112_z] at hLocB
    set k : ℤ := Int.floor (s + 1 / 2) with hk_def
    set u : ℝ := s - (k : ℝ) with hu_def
    have hk_le : (k : ℝ) ≤ s + 1 / 2 := by rw [hk_def]; exact Int.floor_le (s + 1 / 2)
    have hk_lt : s + 1 / 2 < (k : ℝ) + 1 := by rw [hk_def]; exact Int.lt_floor_add_one (s + 1 / 2)
    have hs_lo : (-17 : ℝ) + 1 / 4096 ≤ s := by unfold f6IsoEps at hs; exact hs.1
    have hs_hi : s ≤ 93 - 1 / 4096 := by unfold f6IsoEps at hs; exact hs.2
    have hk_gt_z : (-18 : ℤ) < k := by
      have : (-18 : ℝ) < (k : ℝ) := by linarith only [hk_lt, hs_lo]
      exact_mod_cast this
    have hk_lt_z : k < (94 : ℤ) := by
      have : (k : ℝ) < (94 : ℝ) := by linarith only [hk_le, hs_hi]
      exact_mod_cast this
    have hk18 : Int.floor ((s + 18) + 1 / 2) = k + 18 := by
      have harg : (s + 18) + 1 / 2 = (s + 1 / 2) + ((18 : ℤ) : ℝ) := by push_cast; ring
      rw [harg, Int.floor_add_intCast, ← hk_def]
    have hu18 : (s + 18) - ((k + 18 : ℤ) : ℝ) = u := by
      rw [hu_def]; push_cast; ring
    rw [hk18, hu18] at hLocB
    by_cases hk_left : k = -17
    · 
      have hu_ge : (1 / 4096 : ℝ) ≤ u := by
        rw [hu_def, hk_left]; push_cast; linarith only [hs_lo]
      obtain ⟨hK_eq, hK_hull⟩ := hLocK.2.2.1 hu_ge
      obtain ⟨hB_eq, _⟩ := hLocB.2.2.1 hu_ge
      rw [hk_left, hEndMatch.1] at hK_eq hK_hull
      rw [hk_left, hEndMatch.2.1] at hB_eq
      rw [hGetBS 114, hGetBS 115] at hK_eq hK_hull
      rw [hGetB6 1, hGetB6 2] at hB_eq
      rw [hOutTruncHull 114] at hK_hull
      refine ⟨?_, hSepEnvSound (outTruncBS 114) hCertShared.1 _ hK_hull⟩
      rw [hB_eq, hK_eq, hEndMatch.2.2.1, hEndMatch.2.2.2.1]
    · by_cases hk_right : k = 93
      · 
        have hu_le : u ≤ -(1 / 4096 : ℝ) := by
          rw [hu_def, hk_right]; push_cast; linarith only [hs_hi]
        obtain ⟨hK_eq, hK_hull⟩ := hLocK.2.1 hu_le
        obtain ⟨hB_eq, _⟩ := hLocB.2.1 hu_le
        rw [hk_right, hEndMatch.2.2.2.2.1] at hK_eq hK_hull
        rw [hk_right, hEndMatch.2.2.2.2.2.1] at hB_eq
        rw [hGetBS 93, hGetBS (93 + 130)] at hK_eq hK_hull
        rw [hGetB6 111, hGetB6 (111 + 111)] at hB_eq
        rw [hInTruncHull 93] at hK_hull
        have hbs92 : bsAt (93 + 130) = bsAt 92 := by decide
        have hb6_110 : b6At (111 + 111) = b6At 110 := by decide
        refine ⟨?_, hSepEnvSound (inTruncBS 93) hCertShared.2.1 _ hK_hull⟩
        rw [hB_eq, hK_eq, hbs92, hb6_110, hEndMatch.2.2.2.2.2.2.1, hEndMatch.2.2.2.2.2.2.2]
      · 
        have hk_ge16 : -16 ≤ k := by omega
        have hk_le92 : k ≤ 92 := by omega
        let m : ℕ := (k + 16).toNat
        have hm_cast : (m : ℤ) = k + 16 := Int.toNat_of_nonneg (by omega)
        have hm_lt : m < 109 := by omega
        have hk_eq_m : k = (m : ℤ) - 16 := by omega
        have hk18_eq_m : ((k + 18) % 112).toNat = m + 2 := by
          have h1 : k + 18 = ((m + 2 : ℕ) : ℤ) := by omega
          have h2 : (((m + 2 : ℕ) : ℤ) % 112).toNat = m + 2 := by
            have hlt : ((m + 2 : ℕ) : ℤ) < 112 := by omega
            have hnn : (0 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by omega
            rw [Int.emod_eq_of_lt hnn hlt, Int.toNat_natCast]
          rw [h1, h2]
        let ik : ℕ := (((m : ℤ) - 16) % 131).toNat
        let ib : ℕ := m + 2
        have hik_eq : (k % 131).toNat = ik := by rw [hk_eq_m]
        have hm_mem : m ∈ List.range 109 := List.mem_range.mpr hm_lt
        have hMatchM := of_decide_eq_true ((List.all_eq_true.mp hIntMatch) m hm_mem)
        have hCertM := (List.all_eq_true.mp hCertShared.2.2) m hm_mem
        rcases Bool.and_eq_true_iff.mp hCertM with ⟨hCert12, hCert3⟩
        rcases Bool.and_eq_true_iff.mp hCert12 with ⟨hCert1, hCert2⟩
        have hm_prev : bsAt (ik + 130) = b6At (ib + 111) := hMatchM.1
        have hm_curr : bsAt ik = b6At ib := hMatchM.2.1
        have hm_next : bsAt (ik + 1) = b6At (ib + 1) := hMatchM.2.2
        have hkp : ik + 131 - 1 = ik + 130 := by omega
        have hbp : ib + 112 - 1 = ib + 111 := by omega
        have hK_base := hLocK.1
        have hB_base := hLocB.1
        rw [hik_eq, hkp, hGetBS (ik + 130), hGetBS ik, hGetBS (ik + 1)] at hK_base
        rw [hk18_eq_m, hbp, hGetB6 (ib + 111), hGetB6 ib, hGetB6 (ib + 1)] at hB_base
        have heq_curve :
            smoothCornerRound frame6BlueVerts (1 / 4096) (2 * Real.pi * (s + 18) / 112) =
              smoothCornerRound frame6BandSumVerts (1 / 4096) (2 * Real.pi * s / 131) := by
          rw [hB_base, hK_base, ← hm_prev, ← hm_curr, ← hm_next]
        refine ⟨heq_curve, ?_⟩
        by_cases hu_neg : u ≤ -(1 / 4096 : ℝ)
        · have hK_hull := (hLocK.2.1 hu_neg).2
          rw [hik_eq, hkp, hGetBS ik, hGetBS (ik + 130), hInTruncHull ik] at hK_hull
          exact hSepEnvSound (inTruncBS ik) hCert1 _ hK_hull
        · by_cases hu_pos : (1 / 4096 : ℝ) ≤ u
          · have hK_hull := (hLocK.2.2.1 hu_pos).2
            rw [hik_eq, hGetBS ik, hGetBS (ik + 1), hOutTruncHull ik] at hK_hull
            exact hSepEnvSound (outTruncBS ik) hCert2 _ hK_hull
          · have hK_hull := hLocK.2.2.2 (by linarith only [hu_neg]) (by linarith only [hu_pos])
            rw [hik_eq, hkp, hGetBS ik, hGetBS (ik + 130), hGetBS (ik + 1), hCornerBSHull ik] at hK_hull
            exact hSepEnvSound (cornerBS ik) hCert3 _ hK_hull

  · 
    have hEnclK : ∀ p ∈ Set.range K_poly.curve,
        ∃ i < 131, p ∈ hull3 (edgeBS i) ∨ p ∈ hull3 (cornerBS i) := by
      intro p hp
      rw [hKPoly] at hp
      have hSub := hRoundSub frame6BandSumVerts (1 / 4096) (by rw [hLenBS]; decide)
        (by norm_num) (by norm_num) hp
      obtain ⟨hPlBS, hCorBS⟩ := hPlAndCorner frame6BandSumVerts (1 / 4096)
        (by rw [hLenBS]; decide) (by norm_num) (by norm_num)
      rcases hSub with hp_pl | hp_cor
      · obtain ⟨i, hi, hp_h⟩ := hPlBS p hp_pl
        rw [hLenBS] at hi hp_h
        have hi_mod : frame6BandSumVerts.getD i 0 = q256ToR3 (bsAt i) := by
          have h := hGetBS i
          rwa [Nat.mod_eq_of_lt hi] at h
        rw [hi_mod, hGetBS (i + 1)] at hp_h
        have hedge : convexHull ℝ ({q256ToR3 (bsAt i), q256ToR3 (bsAt i), q256ToR3 (bsAt (i + 1))} : Set R3) =
            hull3 (edgeBS i) := by
          dsimp [hull3, edgeBS]; rw [hQ256_id, hQ256_id]
        rw [hedge] at hp_h
        exact ⟨i, hi, Or.inl hp_h⟩
      · rcases Set.mem_iUnion.mp hp_cor with ⟨k, hk_mem⟩
        rw [hCorBS k] at hk_mem
        let kv : ℕ := k.val
        have hkv : k.val = kv := rfl
        have hk_lt : kv < 131 := by
          have h : kv < frame6BandSumVerts.length := k.isLt
          rwa [hLenBS] at h
        rw [hkv, hLenBS] at hk_mem
        have hk_mod : frame6BandSumVerts.getD kv 0 = q256ToR3 (bsAt kv) := by
          have h := hGetBS kv
          rwa [Nat.mod_eq_of_lt hk_lt] at h
        have hkp : (kv + 131 - 1) % 131 = (kv + 130) % 131 := rfl
        rw [hk_mod, hkp, hGetBS (kv + 130), hGetBS (kv + 1), hCornerBSHull kv] at hk_mem
        exact ⟨kv, hk_lt, Or.inr hk_mem⟩

    have hEnclG : ∀ q ∈ Set.range G₆.curve, ∃ g ∈ g6All8, q ∈ hull3 g := by
      intro q hq
      rw [hG6] at hq
      have hSub := hRoundSub frame6GreenVerts (1 / 1024) (by rw [hLenG6]; decide)
        (by norm_num) (by norm_num) hq
      obtain ⟨hPlG, hCorG⟩ := hPlAndCorner frame6GreenVerts (1 / 1024)
        (by rw [hLenG6]; decide) (by norm_num) (by norm_num)
      have hEdgeG : ∀ j < 4,
          convexHull ℝ ({frame6GreenVerts.getD j 0, frame6GreenVerts.getD j 0,
                         frame6GreenVerts.getD ((j + 1) % 4) 0} : Set R3) = hull3 (edgeG6 j) := by
        intro j hj
        have hj_mod : frame6GreenVerts.getD j 0 = q64ToR3 (g6At j) := by
          have h := hGetG6 j; rwa [Nat.mod_eq_of_lt hj] at h
        rw [hj_mod, hGetG6 (j + 1)]
        dsimp [hull3, edgeG6]; rw [hQ64_id, hQ64_id]
      have hCornerG : ∀ j < 4,
          convexHull ℝ
            ({(1 - (1 / 1024 : ℝ)) • frame6GreenVerts.getD j 0 + (1 / 1024 : ℝ) • frame6GreenVerts.getD ((j + 4 - 1) % 4) 0,
              frame6GreenVerts.getD j 0,
              (1 - (1 / 1024 : ℝ)) • frame6GreenVerts.getD j 0 + (1 / 1024 : ℝ) • frame6GreenVerts.getD ((j + 1) % 4) 0} : Set R3) =
            hull3 (cornerG6 j) := by
        intro j hj
        have hj_mod : frame6GreenVerts.getD j 0 = q64ToR3 (g6At j) := by
          have h := hGetG6 j; rwa [Nat.mod_eq_of_lt hj] at h
        have hjp : (j + 4 - 1) % 4 = (j + 3) % 4 := rfl
        rw [hj_mod, hjp, hGetG6 (j + 3), hGetG6 (j + 1)]
        dsimp [hull3, cornerG6]; rw [hQ64_mix, hQ64_mix, hQ64_id]
      have hMemEdgeG : ∀ j < 4, edgeG6 j ∈ g6All8 := by
        intro j hj; interval_cases j <;> simp [g6All8]
      have hMemCorG : ∀ j < 4, cornerG6 j ∈ g6All8 := by
        intro j hj; interval_cases j <;> simp [g6All8]
      rcases hSub with hq_pl | hq_cor
      · obtain ⟨j, hj, hq_h⟩ := hPlG q hq_pl
        rw [hLenG6] at hj hq_h
        rw [hEdgeG j hj] at hq_h
        exact ⟨edgeG6 j, hMemEdgeG j hj, hq_h⟩
      · rcases Set.mem_iUnion.mp hq_cor with ⟨k, hk_mem⟩
        rw [hCorG k] at hk_mem
        let kv : ℕ := k.val
        have hkv : k.val = kv := rfl
        have hj : kv < 4 := by
          have h : kv < frame6GreenVerts.length := k.isLt
          rwa [hLenG6] at h
        rw [hkv, hLenG6, hCornerG kv hj] at hk_mem
        exact ⟨cornerG6 kv, hMemCorG kv hj, hk_mem⟩

    rw [Set.disjoint_left]
    intro p hp hobs
    obtain ⟨i, hi, hp_h⟩ := hEnclK p hp
    have hCertI := (List.all_eq_true.mp hCertPoly) i (List.mem_range.mpr hi)
    dsimp only [] at hCertI
    rcases Bool.and_eq_true_iff.mp hCertI with ⟨hTorEC, hG6EC⟩
    rcases Bool.and_eq_true_iff.mp hTorEC with ⟨hTorE, hTorC⟩
    rcases hobs with hp_tor | hp_g6
    · rcases hp_h with hp_e | hp_c
      · exact Set.disjoint_left.mp (hTorusSound (edgeBS i) hTorE) hp_e hp_tor
      · exact Set.disjoint_left.mp (hTorusSound (cornerBS i) hTorC) hp_c hp_tor
    · obtain ⟨g, hg_mem, hp_g⟩ := hEnclG p hp_g6
      have hBG := (List.all_eq_true.mp hG6EC) g hg_mem
      rcases Bool.and_eq_true_iff.mp hBG with ⟨hBE, hBC⟩
      rcases hp_h with hp_e | hp_c
      · exact Set.disjoint_left.mp (hBboxSound (edgeBS i) g hBE) hp_e hp_g
      · exact Set.disjoint_left.mp (hBboxSound (cornerBS i) g hBC) hp_c hp_g


theorem frame6_iso_corners_93_114_spec (hSig1Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma1 s = Real.pi + f6IsoM1 * (s - Real.pi / 4))
    (hAlphaDiff : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp)
    (hAlphaPer : ∀ s : ℝ, f6IsoAlphaSp (s + 131) = f6IsoAlphaSp s + 2 * Real.pi)
    (hAlphaShared : ∀ s ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps),
      f6IsoAlphaSp s = Real.pi / 4 + f6IsoM0 * (s - 38))
    (B_init B_sum K_poly : Knot)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hBSum : B_sum.curve = frame6BSumCurve B_init)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ s ∈ Set.Ico (93 - f6IsoEps) (93 + f6IsoEps) ∪ Set.Ioc (114 - f6IsoEps) (114 + f6IsoEps),
        deriv (f6IsoFamily B_sum K_poly t) (2 * Real.pi * s / 131) ≠ 0) ∧
      Set.InjOn (fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131))
        (Set.Ioo (93 - f6IsoEps) (93 + f6IsoEps)) ∧
      Set.InjOn (fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131))
        (Set.Ioo (114 - f6IsoEps) (114 + f6IsoEps)) ∧
      (∀ s ∈ Set.Ioo (93 - f6IsoEps) (93 + f6IsoEps),
        let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
        84 / 256 < p 2 ∧ p 2 < (84 + 52 * f6IsoEps) / 256 ∧
          191 / 256 ≤ p 0 ∧ p 0 ≤ 193 / 256 ∧
          11 / 256 ≤ p 1 ∧ p 1 ≤ 13 / 256) ∧
      (∀ s ∈ Set.Ioo (114 - f6IsoEps) (114 + f6IsoEps),
        let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
        p 2 = 84 / 256 ∧
          (192 - 15 * f6IsoEps) / 256 < p 0 ∧ p 0 < 192 / 256 ∧
          12 / 256 ≤ p 1 ∧ p 1 ≤ (20 + 53 * f6IsoEps) / 256) :=
by
  
  let εr : ℝ := f6IsoEps
  have hε_eq : εr = 1 / 4096 := rfl
  have hε_pos : (0 : ℝ) < εr := by rw [hε_eq]; norm_num
  have hε_ne : εr ≠ 0 := ne_of_gt hε_pos

  have hSymm_bd : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩

  let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hg_eq : ∀ σ : ℝ,
      g σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
    intro σ
    dsimp [g, symmStep]
    have h1 : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
    rw [h1]
    ring
  have hg_cont : Continuous g := by
    have hfun : g = fun σ =>
        Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) :=
      funext hg_eq
    rw [hfun]
    exact (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)).sub
      (Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const 2))
  have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
    intro σ
    rw [hg_eq (-σ), hg_eq σ]
    have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
    have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
    rw [h1, h2]
    ring
  have hg_zero_int : ∫ σ in (-1 : ℝ)..1, g σ = 0 := by
    have hcomp : ∫ σ in (-1 : ℝ)..1, g (-σ) = ∫ σ in (-(1 : ℝ))..(-(-1 : ℝ)), g σ :=
      intervalIntegral.integral_comp_neg g
    rw [neg_neg] at hcomp
    have hneg : (fun σ : ℝ => g (-σ)) = fun σ => -g σ := funext hg_odd
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    linarith only [hcomp]
  have hg_sub_neg : ∀ σ : ℝ, σ < 1 → g σ - 1 < 0 := by
    intro σ hσ
    rw [hg_eq σ]
    have hle := Real.smoothTransition.le_one ((σ + 1) / 2)
    have hpos : 0 < Real.smoothTransition ((1 - σ) / 2) :=
      Real.smoothTransition.pos_of_pos (by linarith only [hσ])
    linarith only [hle, hpos]
  have hg_add_pos : ∀ σ : ℝ, -1 < σ → 0 < 1 + g σ := by
    intro σ hσ
    rw [hg_eq σ]
    have hpos : 0 < Real.smoothTransition ((σ + 1) / 2) :=
      Real.smoothTransition.pos_of_pos (by linarith only [hσ])
    have hle := Real.smoothTransition.le_one ((1 - σ) / 2)
    linarith only [hpos, hle]

  have hSAU_neg1 : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    change 1 + ∫ σ in (-1 : ℝ)..(-1 : ℝ), g σ = 1
    rw [intervalIntegral.integral_same, add_zero]
  have hSAU_pos1 : smoothAbsUnit 1 = 1 := by
    unfold smoothAbsUnit
    change 1 + ∫ σ in (-1 : ℝ)..1, g σ = 1
    rw [hg_zero_int, add_zero]
  have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (g w) w := by
    intro w
    have hint : HasDerivAt (fun u => ∫ σ in (-1 : ℝ)..u, g σ) (g w) w :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (-1) w)
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
        hg_cont.continuousAt
    change HasDerivAt (fun u => 1 + ∫ σ in (-1 : ℝ)..u, g σ) (g w) w
    exact hint.const_add 1

  have hSA_eq : ∀ u : ℝ, smoothAbs εr u = εr * smoothAbsUnit (u / εr) := by
    intro u
    unfold smoothAbs
    rw [if_neg (not_le.mpr hε_pos)]
  have hSA_neg_eps : smoothAbs εr (-εr) = εr := by
    rw [hSA_eq (-εr)]
    have hd : -εr / εr = -1 := by field_simp [hε_ne]
    rw [hd, hSAU_neg1, mul_one]
  have hSA_pos_eps : smoothAbs εr εr = εr := by
    rw [hSA_eq εr, div_self hε_ne, hSAU_pos1, mul_one]
  have hSA_deriv : ∀ u : ℝ, HasDerivAt (smoothAbs εr) (g (u / εr)) u := by
    intro u
    have hfun : smoothAbs εr = fun x => εr * smoothAbsUnit (x / εr) := funext hSA_eq
    rw [hfun]
    have hdiv0 := (hasDerivAt_id u).div_const εr
    have hid_fn : (fun x : ℝ => id x / εr) = (fun x : ℝ => x / εr) := rfl
    rw [hid_fn] at hdiv0
    have hcomp := HasDerivAt.comp u (hSAU_deriv (u / εr)) hdiv0
    have hfn : (smoothAbsUnit ∘ fun x : ℝ => x / εr) = (fun x => smoothAbsUnit (x / εr)) := rfl
    rw [hfn] at hcomp
    have hmul : HasDerivAt (fun x => εr * smoothAbsUnit (x / εr))
        (εr * (g (u / εr) * (1 / εr))) u := hcomp.const_mul εr
    have hval : εr * (g (u / εr) * (1 / εr)) = g (u / εr) := by field_simp [hε_ne]
    rwa [hval] at hmul

  let hm : ℝ → ℝ := fun u => smoothAbs εr u - u
  let hp : ℝ → ℝ := fun u => u + smoothAbs εr u
  have hhm_deriv : ∀ u : ℝ, HasDerivAt hm (g (u / εr) - 1) u :=
    fun u => (hSA_deriv u).sub (hasDerivAt_id u)
  have hhp_deriv : ∀ u : ℝ, HasDerivAt hp (1 + g (u / εr)) u :=
    fun u => (hasDerivAt_id u).add (hSA_deriv u)
  have hhm_cont : Continuous hm :=
    continuous_iff_continuousAt.mpr (fun u => (hhm_deriv u).continuousAt)
  have hhp_cont : Continuous hp :=
    continuous_iff_continuousAt.mpr (fun u => (hhp_deriv u).continuousAt)
  have hhm_neg : ∀ u : ℝ, u < εr → g (u / εr) - 1 < 0 := by
    intro u hu
    exact hg_sub_neg (u / εr) ((div_lt_one hε_pos).mpr hu)
  have hhp_pos : ∀ u : ℝ, -εr < u → 0 < 1 + g (u / εr) := by
    intro u hu
    have hlt : -1 < u / εr := by
      rw [lt_div_iff₀ hε_pos]
      linarith only [hu]
    exact hg_add_pos (u / εr) hlt
  have hhm_anti : StrictAntiOn hm (Set.Icc (-εr) εr) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (-εr) εr) hhm_cont.continuousOn
    rw [interior_Icc]
    intro u hu
    rw [(hhm_deriv u).deriv]
    exact hhm_neg u hu.2
  have hhp_mono : StrictMonoOn hp (Set.Icc (-εr) εr) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-εr) εr) hhp_cont.continuousOn
    rw [interior_Icc]
    intro u hu
    rw [(hhp_deriv u).deriv]
    exact hhp_pos u hu.1
  have hhm_left : hm (-εr) = 2 * εr := by
    dsimp [hm]; rw [hSA_neg_eps]; ring
  have hhm_right : hm εr = 0 := by
    dsimp [hm]; rw [hSA_pos_eps]; ring
  have hhp_left : hp (-εr) = 0 := by
    dsimp [hp]; rw [hSA_neg_eps]; ring
  have hhp_right : hp εr = 2 * εr := by
    dsimp [hp]; rw [hSA_pos_eps]; ring
  have hhm_oo : ∀ u ∈ Set.Ioo (-εr) εr, 0 < hm u ∧ hm u < 2 * εr := by
    intro u hu
    have h_le : -εr ≤ εr := by linarith only [hε_pos]
    have hu_mem : u ∈ Set.Icc (-εr) εr := ⟨hu.1.le, hu.2.le⟩
    have hl_mem : -εr ∈ Set.Icc (-εr) εr := ⟨le_rfl, h_le⟩
    have hr_mem : εr ∈ Set.Icc (-εr) εr := ⟨h_le, le_rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hhm_right]; exact hhm_anti hu_mem hr_mem hu.2
    · rw [← hhm_left]; exact hhm_anti hl_mem hu_mem hu.1
  have hhp_oo : ∀ u ∈ Set.Ioo (-εr) εr, 0 < hp u ∧ hp u < 2 * εr := by
    intro u hu
    have h_le : -εr ≤ εr := by linarith only [hε_pos]
    have hu_mem : u ∈ Set.Icc (-εr) εr := ⟨hu.1.le, hu.2.le⟩
    have hl_mem : -εr ∈ Set.Icc (-εr) εr := ⟨le_rfl, h_le⟩
    have hr_mem : εr ∈ Set.Icc (-εr) εr := ⟨h_le, le_rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hhp_left]; exact hhp_mono hl_mem hu_mem hu.1
    · rw [← hhp_right]; exact hhp_mono hu_mem hr_mem hu.2

  
  have hSingleCR : ∀ (V : List R3) (n : ℕ), V.length = n → n ≠ 0 →
      ∀ (k : ℤ) (u : ℝ), -(1 / 2 : ℝ) ≤ u → u < 1 / 2 →
      let idx : ℕ := (k % (n : ℤ)).toNat
      let vp : R3 := V.getD ((idx + n - 1) % n) 0
      let vc : R3 := V.getD (idx % n) 0
      let vn : R3 := V.getD ((idx + 1) % n) 0
      smoothCornerRound V εr (2 * Real.pi * ((k : ℝ) + u) / (n : ℝ)) =
        vc - (hm u / 2) • (vc - vp) + (hp u / 2) • (vn - vc) := by
    intro V n hn hn_ne k u hu1 hu2
    subst hn
    dsimp only []
    set m : ℕ := V.length
    let evalAt : ℝ → R3 := fun s =>
      let kp : ℤ := Int.floor (s + 1 / 2)
      let up : ℝ := s - (kp : ℝ)
      let idxp : ℕ := (kp % (m : ℤ)).toNat
      let vp0 : R3 := V.getD ((idxp + m - 1) % m) 0
      let vc0 : R3 := V.getD (idxp % m) 0
      let vn0 : R3 := V.getD ((idxp + 1) % m) 0
      vc0 + (up / 2) • ((vc0 - vp0) + (vn0 - vc0)) +
        (smoothAbs εr up / 2) • ((vn0 - vc0) - (vc0 - vp0))
    have hCR_eq : ∀ θ : ℝ, smoothCornerRound V εr θ = evalAt ((m : ℝ) * θ / (2 * Real.pi)) := by
      intro θ
      unfold smoothCornerRound
      rw [dif_neg hn_ne]
      dsimp only [evalAt, m]
      rw [← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)),
          ← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)),
          ← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne))]
    have hm_ne_r : (m : ℝ) ≠ 0 := by exact_mod_cast hn_ne
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hs_arg : (m : ℝ) * (2 * Real.pi * ((k : ℝ) + u) / (m : ℝ)) / (2 * Real.pi) =
        (k : ℝ) + u := by
      field_simp [hm_ne_r, hpi_ne]
    rw [hCR_eq, hs_arg]
    have hfl0 : Int.floor (u + 1 / 2) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by norm_num; linarith only [hu1], by norm_num; linarith only [hu2]⟩
    have hfl_k : Int.floor (((k : ℝ) + u) + 1 / 2) = k := by
      have hrew : ((k : ℝ) + u) + 1 / 2 = (u + 1 / 2) + (k : ℝ) := by ring
      rw [hrew, Int.floor_add_intCast, hfl0, zero_add]
    have hu_sub : ((k : ℝ) + u) - (k : ℝ) = u := by ring
    dsimp only [evalAt]
    rw [hfl_k, hu_sub]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hm, hp]
    ring

  have hBSumExt : ∀ s' ∈ Set.Icc (-17 - 2 * εr) (93 + 2 * εr),
      B_sum.curve (f6IsoAlphaSp s') =
        smoothCornerRound frame6BlueVerts εr (2 * Real.pi * (s' + 18) / 112) := by
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hM1_eq : f6IsoM1 = 1303 / 322 - 9 / 7254016 * Real.pi := by
      unfold f6IsoM1 frame6Delta1 frame6Delta2
      field_simp [hpi_ne]
      ring
    have hM1_gt4 : 4 < f6IsoM1 := by linarith only [hM1_eq, hpi_lt4]
    have hM1_pos : 0 < f6IsoM1 := by linarith only [hM1_gt4]
    have hM1_ne : f6IsoM1 ≠ 0 := ne_of_gt hM1_pos
    have hM0_pos : 0 < f6IsoM0 := by unfold f6IsoM0; positivity
    have hM0_lt : f6IsoM0 < Real.pi / 224 := by
      unfold f6IsoM0
      rw [div_lt_iff₀ hM1_pos]
      have h4 : (Real.pi / 224) * 4 < (Real.pi / 224) * f6IsoM1 :=
        mul_lt_mul_of_pos_left hM1_gt4 (by positivity)
      linarith only [h4]
    intro s' hs'
    have hα : f6IsoAlphaSp s' = Real.pi / 4 + f6IsoM0 * (s' - 38) := hAlphaShared s' hs'
    have hs_lo : -(112641 / 2048 : ℝ) ≤ s' - 38 := by
      have h := hs'.1; rw [hε_eq] at h; linarith only [h]
    have hs_hi : s' - 38 ≤ (112641 / 2048 : ℝ) := by
      have h := hs'.2; rw [hε_eq] at h; linarith only [h]
    have h_shift_lo : -(63 / 256) * Real.pi < f6IsoM0 * (s' - 38) := by
      have h1 : f6IsoM0 * (-(112641 / 2048 : ℝ)) ≤ f6IsoM0 * (s' - 38) :=
        mul_le_mul_of_nonneg_left hs_lo hM0_pos.le
      have h2 : f6IsoM0 * (112641 / 2048 : ℝ) < (Real.pi / 224) * (112641 / 2048 : ℝ) :=
        mul_lt_mul_of_pos_right hM0_lt (by norm_num)
      linarith only [h1, h2, hpi_pos]
    have h_shift_hi : f6IsoM0 * (s' - 38) < (63 / 256) * Real.pi := by
      have h1 : f6IsoM0 * (s' - 38) ≤ f6IsoM0 * (112641 / 2048 : ℝ) :=
        mul_le_mul_of_nonneg_left hs_hi hM0_pos.le
      have h2 : f6IsoM0 * (112641 / 2048 : ℝ) < (Real.pi / 224) * (112641 / 2048 : ℝ) :=
        mul_lt_mul_of_pos_right hM0_lt (by norm_num)
      linarith only [h1, h2, hpi_pos]
    let θB : ℝ := f6IsoAlphaSp s'
    have hθB_mem : θB ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256) := by
      dsimp [θB]; rw [hα]
      exact ⟨by linarith only [h_shift_lo], by linarith only [h_shift_hi]⟩
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hθB_nonneg : 0 ≤ θB := by linarith only [hθB_mem.1, hpi_pos]
    have hθB_le_pi2 : θB ≤ Real.pi / 2 := by linarith only [hθB_mem.2, hpi_pos]
    have hθB_lt_2pi : θB < 2 * Real.pi := by linarith only [hθB_le_pi2, hpi_pos]
    have hfl0 : Int.floor (θB / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [div_nonneg hθB_nonneg h2pi_pos.le],
             by simp [(div_lt_one h2pi_pos).mpr hθB_lt_2pi]⟩
    rw [hBSum]
    change frame6BSumCurve B_init θB = _
    unfold frame6BSumCurve
    dsimp only []
    rw [hfl0]
    simp only [Int.cast_zero, mul_zero, sub_zero, if_pos hθB_le_pi2]
    rw [hB6, hSig1Aff θB hθB_mem, ← hε_eq]
    have hsig_arg : Real.pi + f6IsoM1 * (θB - Real.pi / 4) = 2 * Real.pi * (s' + 18) / 112 := by
      dsimp [θB]
      rw [hα]
      unfold f6IsoM0
      field_simp [hM1_ne]
      ring
    rw [hsig_arg]

  have hBSum114 : ∀ u ∈ Set.Icc (-2 * εr) (2 * εr),
      B_sum.curve (f6IsoAlphaSp (114 + u)) =
        smoothCornerRound frame6BlueVerts εr (2 * Real.pi * (1 + u) / 112) := by
    intro u hu
    have hshift : (114 + u : ℝ) = (-17 + u) + 131 := by ring
    rw [hshift, hAlphaPer (-17 + u), B_sum.periodic]
    have hmem : -17 + u ∈ Set.Icc (-17 - 2 * εr) (93 + 2 * εr) :=
      ⟨by linarith only [hu.1], by rw [hε_eq] at hu ⊢; linarith only [hu.2]⟩
    rw [hBSumExt (-17 + u) hmem]
    have harg : -17 + u + 18 = 1 + u := by ring
    rw [harg]

  
  let ZPt := ℤ × ℤ × ℤ
  have hMapGetD : ∀ (L : List ZPt) (f : ZPt → R3) (m : ℕ),
      m < L.length → (L.map f).getD m 0 = f (L.getD m (0, 0, 0)) := by
    intro L f m hm
    have hm' : m < (L.map f).length := by rw [List.length_map]; exact hm
    rw [List.getD_eq_getElem (L.map f) 0 hm', List.getElem_map,
        ← List.getD_eq_getElem L (0, 0, 0) hm]

  let bsAt : ℕ → ZPt := fun i => frame6BandSumQ256.getD (i % 131) (0, 0, 0)
  let b6At : ℕ → ZPt := fun i => frame6BlueQ256.getD (i % 112) (0, 0, 0)

  have hLengths : frame6BandSumQ256.length = 131 ∧ frame6BlueQ256.length = 112 := ⟨rfl, rfl⟩
  have hLenBS : frame6BandSumVerts.length = 131 := by
    unfold frame6BandSumVerts; rw [List.length_map, hLengths.1]
  have hLenB6 : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map, hLengths.2]

  have hGetBS : ∀ i : ℕ, frame6BandSumVerts.getD (i % 131) 0 = q256ToR3 (bsAt i) := by
    intro i
    unfold frame6BandSumVerts
    rw [hMapGetD frame6BandSumQ256 q256ToR3 (i % 131)
      (by rw [hLengths.1]; exact Nat.mod_lt _ (by decide))]
  have hGetB6 : ∀ i : ℕ, frame6BlueVerts.getD (i % 112) 0 = q256ToR3 (b6At i) := by
    intro i
    unfold frame6BlueVerts
    rw [hMapGetD frame6BlueQ256 q256ToR3 (i % 112)
      (by rw [hLengths.2]; exact Nat.mod_lt _ (by decide))]

  have hVertsCert :
      b6At 110 = (193, 12, 136) ∧
      b6At 111 = (192, 12, 84) ∧
      b6At 0 = (192, 16, 84) ∧
      b6At 1 = (192, 20, 84) ∧
      b6At 2 = (177, 73, 84) ∧
      bsAt 92 = (193, 12, 136) ∧
      bsAt 93 = (192, 12, 84) ∧
      bsAt 94 = (192, 15, 84) ∧
      bsAt 113 = (192, 17, 84) ∧
      bsAt 114 = (192, 20, 84) ∧
      bsAt 115 = (177, 73, 84) := by decide

  obtain ⟨hb6_110, hb6_111, hb6_0, hb6_1, hb6_2,
    hbs_92, hbs_93, hbs_94, hbs_113, hbs_114, hbs_115⟩ := hVertsCert

  have hq256_0 : ∀ q : ZPt, (q256ToR3 q) 0 = (q.1 : ℝ) / 256 := fun _ => rfl
  have hq256_1 : ∀ q : ZPt, (q256ToR3 q) 1 = (q.2.1 : ℝ) / 256 := fun _ => rfl
  have hq256_2 : ∀ q : ZPt, (q256ToR3 q) 2 = (q.2.2 : ℝ) / 256 := fun _ => rfl

  have hAlphaEval : ∀ s : ℝ, f6IsoAlpha (2 * Real.pi * s / 131) = f6IsoAlphaSp s := by
    intro s
    unfold f6IsoAlpha
    have harg : 131 * (2 * Real.pi * s / 131) / (2 * Real.pi) = s := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [harg]

  have hCoord93 : ∀ (t s : ℝ), s ∈ Set.Ioo (93 - 2 * εr) (93 + 2 * εr) →
      let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
      p 0 = 192 / 256 + hm (s - 93) / 512 ∧
      p 1 = 12 / 256 + (4 - symmStep t) * hp (s - 93) / 512 ∧
      p 2 = 84 / 256 + 52 * hm (s - 93) / 512 := by
    intro t s hs
    dsimp only []
    set u : ℝ := s - 93
    have hu1 : -(1 / 2 : ℝ) ≤ u := by
      have h := hs.1; rw [hε_eq] at h; dsimp [u]; linarith only [h]
    have hu2 : u < 1 / 2 := by
      have h := hs.2; rw [hε_eq] at h; dsimp [u]; linarith only [h]
    have hs_ext : s ∈ Set.Icc (-17 - 2 * εr) (93 + 2 * εr) :=
      ⟨by have h := hs.1; rw [hε_eq] at h ⊢; linarith only [h], hs.2.le⟩
    have hB_eval : B_sum.curve (f6IsoAlphaSp s) =
        q256ToR3 (192, 12, 84) - (hm u / 2) • (q256ToR3 (192, 12, 84) - q256ToR3 (193, 12, 136)) +
          (hp u / 2) • (q256ToR3 (192, 16, 84) - q256ToR3 (192, 12, 84)) := by
      rw [hBSumExt s hs_ext]
      have harg : 2 * Real.pi * (s + 18) / 112 =
          2 * Real.pi * (((111 : ℤ) : ℝ) + u) / ((112 : ℕ) : ℝ) := by
        dsimp [u]; push_cast; ring
      rw [harg, hSingleCR frame6BlueVerts 112 hLenB6 (by decide) 111 u hu1 hu2]
      have hidx : ((111 : ℤ) % (112 : ℤ)).toNat = 111 := by decide
      rw [show ((112 : ℕ) : ℤ) = 112 from rfl, hidx,
          hGetB6 (111 + 112 - 1), hGetB6 111, hGetB6 (111 + 1)]
      have hm1 : b6At (111 + 112 - 1) = b6At 110 := rfl
      have hm2 : b6At (111 + 1) = b6At 0 := rfl
      rw [hm1, hm2, hb6_110, hb6_111, hb6_0]
    have hK_eval : K_poly.curve (2 * Real.pi * s / 131) =
        q256ToR3 (192, 12, 84) - (hm u / 2) • (q256ToR3 (192, 12, 84) - q256ToR3 (193, 12, 136)) +
          (hp u / 2) • (q256ToR3 (192, 15, 84) - q256ToR3 (192, 12, 84)) := by
      rw [hKPoly, ← hε_eq]
      have harg : 2 * Real.pi * s / 131 =
          2 * Real.pi * (((93 : ℤ) : ℝ) + u) / ((131 : ℕ) : ℝ) := by
        dsimp [u]; push_cast; ring
      rw [harg, hSingleCR frame6BandSumVerts 131 hLenBS (by decide) 93 u hu1 hu2]
      have hidx : ((93 : ℤ) % (131 : ℤ)).toNat = 93 := by decide
      rw [show ((131 : ℕ) : ℤ) = 131 from rfl, hidx,
          hGetBS (93 + 131 - 1), hGetBS 93, hGetBS (93 + 1)]
      have hm1 : bsAt (93 + 131 - 1) = bsAt 92 := rfl
      have hm2 : bsAt (93 + 1) = bsAt 94 := rfl
      rw [hm1, hm2, hbs_92, hbs_93, hbs_94]
    have hG_eq : f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131) =
        (1 - symmStep t) • B_sum.curve (f6IsoAlphaSp s) +
          (symmStep t) • K_poly.curve (2 * Real.pi * s / 131) := by
      unfold f6IsoFamily
      rw [hAlphaEval s]
    rw [hG_eq, hB_eval, hK_eval]
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq256_0]
      push_cast; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq256_1]
      push_cast; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq256_2]
      push_cast; ring

  have hCoord114 : ∀ (t s : ℝ), s ∈ Set.Ioo (114 - 2 * εr) (114 + 2 * εr) →
      let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
      p 0 = 192 / 256 - 15 * hp (s - 114) / 512 ∧
      p 1 = 20 / 256 + (-(4 - symmStep t) * hm (s - 114) + 53 * hp (s - 114)) / 512 ∧
      p 2 = 84 / 256 := by
    intro t s hs
    dsimp only []
    set u : ℝ := s - 114
    have hu1 : -(1 / 2 : ℝ) ≤ u := by
      have h := hs.1; rw [hε_eq] at h; dsimp [u]; linarith only [h]
    have hu2 : u < 1 / 2 := by
      have h := hs.2; rw [hε_eq] at h; dsimp [u]; linarith only [h]
    have hu_mem : u ∈ Set.Icc (-2 * εr) (2 * εr) :=
      ⟨by dsimp [u]; linarith only [hs.1], by dsimp [u]; linarith only [hs.2]⟩
    have hB_eval : B_sum.curve (f6IsoAlphaSp s) =
        q256ToR3 (192, 20, 84) - (hm u / 2) • (q256ToR3 (192, 20, 84) - q256ToR3 (192, 16, 84)) +
          (hp u / 2) • (q256ToR3 (177, 73, 84) - q256ToR3 (192, 20, 84)) := by
      have hs_u : s = 114 + u := by dsimp [u]; ring
      rw [hs_u, hBSum114 u hu_mem]
      have harg : 2 * Real.pi * (1 + u) / 112 =
          2 * Real.pi * (((1 : ℤ) : ℝ) + u) / ((112 : ℕ) : ℝ) := by
        push_cast; ring
      rw [harg, hSingleCR frame6BlueVerts 112 hLenB6 (by decide) 1 u hu1 hu2]
      have hidx : ((1 : ℤ) % (112 : ℤ)).toNat = 1 := by decide
      rw [show ((112 : ℕ) : ℤ) = 112 from rfl, hidx,
          hGetB6 (1 + 112 - 1), hGetB6 1, hGetB6 (1 + 1)]
      have hm1 : b6At (1 + 112 - 1) = b6At 0 := rfl
      have hm2 : b6At (1 + 1) = b6At 2 := rfl
      rw [hm1, hm2, hb6_0, hb6_1, hb6_2]
    have hK_eval : K_poly.curve (2 * Real.pi * s / 131) =
        q256ToR3 (192, 20, 84) - (hm u / 2) • (q256ToR3 (192, 20, 84) - q256ToR3 (192, 17, 84)) +
          (hp u / 2) • (q256ToR3 (177, 73, 84) - q256ToR3 (192, 20, 84)) := by
      rw [hKPoly, ← hε_eq]
      have harg : 2 * Real.pi * s / 131 =
          2 * Real.pi * (((114 : ℤ) : ℝ) + u) / ((131 : ℕ) : ℝ) := by
        dsimp [u]; push_cast; ring
      rw [harg, hSingleCR frame6BandSumVerts 131 hLenBS (by decide) 114 u hu1 hu2]
      have hidx : ((114 : ℤ) % (131 : ℤ)).toNat = 114 := by decide
      rw [show ((131 : ℕ) : ℤ) = 131 from rfl, hidx,
          hGetBS (114 + 131 - 1), hGetBS 114, hGetBS (114 + 1)]
      have hm1 : bsAt (114 + 131 - 1) = bsAt 113 := rfl
      have hm2 : bsAt (114 + 1) = bsAt 115 := rfl
      rw [hm1, hm2, hbs_113, hbs_114, hbs_115]
    have hG_eq : f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131) =
        (1 - symmStep t) • B_sum.curve (f6IsoAlphaSp s) +
          (symmStep t) • K_poly.curve (2 * Real.pi * s / 131) := by
      unfold f6IsoFamily
      rw [hAlphaEval s]
    rw [hG_eq, hB_eval, hK_eval]
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq256_0]
      push_cast; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq256_1]
      push_cast; ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq256_2]
      push_cast; ring

  
  have hLinSmooth : ∀ (f₁ f₂ : ℝ → R3) (α : ℝ → ℝ) (c : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f₁ → ContDiff ℝ (⊤ : ℕ∞) f₂ → ContDiff ℝ (⊤ : ℕ∞) α →
      Differentiable ℝ (fun θ => (1 - c) • f₁ (α θ) + c • f₂ θ) := by
    intro f₁ f₂ α c hf₁ hf₂ hα
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => (1 - c) • f₁ (α θ) + c • f₂ θ) :=
      ((hf₁.comp hα).const_smul (1 - c)).add (hf₂.const_smul c)
    exact hsm.differentiable (by simp)
  have hAlpha_smooth : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlpha := by
    unfold f6IsoAlpha
    exact hAlphaDiff.comp ((contDiff_const.mul contDiff_id).div_const (2 * Real.pi))

  intro t _
  let F : ℝ → R3 := f6IsoFamily B_sum K_poly t
  have hF_diff : Differentiable ℝ F :=
    hLinSmooth B_sum.curve K_poly.curve f6IsoAlpha (symmStep t)
      B_sum.smooth K_poly.smooth hAlpha_smooth

  have hImmOfCoord : ∀ (s : ℝ) (j : Fin 3) (d : ℝ),
      d ≠ 0 →
      HasDerivAt (fun w => F (2 * Real.pi * w / 131) j) d s →
      deriv F (2 * Real.pi * s / 131) ≠ 0 := by
    intro s j d hd_ne hd h0
    let θOfS : ℝ → ℝ := fun w => 2 * Real.pi * w / 131
    have hdF : HasDerivAt F 0 (θOfS s) := h0 ▸ (hF_diff (θOfS s)).hasDerivAt
    have hθ : HasDerivAt θOfS (2 * Real.pi / 131) s := by
      have h1 : HasDerivAt (fun w : ℝ => 2 * Real.pi * w) (2 * Real.pi * 1) s :=
        (hasDerivAt_id s).const_mul (2 * Real.pi)
      simpa [θOfS, mul_one] using h1.div_const 131
    have hdG := HasDerivAt.scomp s hdF hθ
    have hdGj := (inscribedProjR3 j).hasFDerivAt.comp_hasDerivAt s hdG
    have hfun : ((inscribedProjR3 j) ∘ (F ∘ θOfS)) = (fun w => F (θOfS w) j) := by
      funext w; rfl
    have hval : (inscribedProjR3 j) ((2 * Real.pi / 131) • (0 : R3)) = 0 := by
      rw [smul_zero, map_zero]
    rw [hfun, hval] at hdGj
    exact hd_ne (hd.unique hdGj)

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    intro s hs
    rcases hs with hs | hs
    · have hs1 : 93 - 2 * εr < s := by linarith only [hs.1, hε_pos]
      have hs2 : s < 93 + 2 * εr := by linarith only [hs.2, hε_pos]
      have hev : (fun w => F (2 * Real.pi * w / 131) 2) =ᶠ[nhds s]
          (fun w => 84 / 256 + 52 * hm (w - 93) / 512) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs1 hs2) (fun w hw => (hCoord93 t w hw).2.2)
      have hd_rhs : HasDerivAt (fun w => 84 / 256 + 52 * hm (w - 93) / 512)
          (52 * (g ((s - 93) / εr) - 1) / 512) s := by
        have hsub : HasDerivAt (fun w : ℝ => w - 93) 1 s := (hasDerivAt_id s).sub_const 93
        have hcomp := HasDerivAt.comp s (hhm_deriv (s - 93)) hsub
        have hfn : (hm ∘ fun w : ℝ => w - 93) = (fun w => hm (w - 93)) := rfl
        rw [hfn, mul_one] at hcomp
        exact ((hcomp.const_mul 52).div_const 512).const_add (84 / 256)
      have hd_lhs : HasDerivAt (fun w => F (2 * Real.pi * w / 131) 2)
          (52 * (g ((s - 93) / εr) - 1) / 512) s := hev.hasDerivAt_iff.mpr hd_rhs
      have hd_neg : 52 * (g ((s - 93) / εr) - 1) / 512 < 0 := by
        have h := hhm_neg (s - 93) (by linarith only [hs.2])
        linarith only [h]
      exact hImmOfCoord s 2 _ (ne_of_lt hd_neg) hd_lhs
    · have hs1 : 114 - 2 * εr < s := by linarith only [hs.1, hε_pos]
      have hs2 : s < 114 + 2 * εr := by linarith only [hs.2, hε_pos]
      have hev : (fun w => F (2 * Real.pi * w / 131) 0) =ᶠ[nhds s]
          (fun w => 192 / 256 + (-15) * hp (w - 114) / 512) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs1 hs2) (fun w hw => by
          have hx := (hCoord114 t w hw).1
          linarith only [hx])
      have hd_rhs : HasDerivAt (fun w => 192 / 256 + (-15) * hp (w - 114) / 512)
          ((-15) * (1 + g ((s - 114) / εr)) / 512) s := by
        have hsub : HasDerivAt (fun w : ℝ => w - 114) 1 s := (hasDerivAt_id s).sub_const 114
        have hcomp := HasDerivAt.comp s (hhp_deriv (s - 114)) hsub
        have hfn : (hp ∘ fun w : ℝ => w - 114) = (fun w => hp (w - 114)) := rfl
        rw [hfn, mul_one] at hcomp
        exact ((hcomp.const_mul (-15)).div_const 512).const_add (192 / 256)
      have hd_lhs : HasDerivAt (fun w => F (2 * Real.pi * w / 131) 0)
          ((-15) * (1 + g ((s - 114) / εr)) / 512) s := hev.hasDerivAt_iff.mpr hd_rhs
      have hd_neg : (-15) * (1 + g ((s - 114) / εr)) / 512 < 0 := by
        have h := hhp_pos (s - 114) (by linarith only [hs.1])
        linarith only [h]
      exact hImmOfCoord s 0 _ (ne_of_lt hd_neg) hd_lhs
  · 
    intro s₁ hs₁ s₂ hs₂ heq
    have hw₁ : s₁ ∈ Set.Ioo (93 - 2 * εr) (93 + 2 * εr) :=
      ⟨by linarith only [hs₁.1, hε_pos], by linarith only [hs₁.2, hε_pos]⟩
    have hw₂ : s₂ ∈ Set.Ioo (93 - 2 * εr) (93 + 2 * εr) :=
      ⟨by linarith only [hs₂.1, hε_pos], by linarith only [hs₂.2, hε_pos]⟩
    have hz : F (2 * Real.pi * s₁ / 131) 2 = F (2 * Real.pi * s₂ / 131) 2 :=
      congr_arg (fun v : R3 => v 2) heq
    rw [(hCoord93 t s₁ hw₁).2.2, (hCoord93 t s₂ hw₂).2.2] at hz
    have hhm_eq : hm (s₁ - 93) = hm (s₂ - 93) := by linarith only [hz]
    have hu₁ : s₁ - 93 ∈ Set.Icc (-εr) εr :=
      ⟨by linarith only [hs₁.1], by linarith only [hs₁.2]⟩
    have hu₂ : s₂ - 93 ∈ Set.Icc (-εr) εr :=
      ⟨by linarith only [hs₂.1], by linarith only [hs₂.2]⟩
    have hsub_eq : s₁ - 93 = s₂ - 93 := hhm_anti.injOn hu₁ hu₂ hhm_eq
    linarith only [hsub_eq]
  · 
    intro s₁ hs₁ s₂ hs₂ heq
    have hw₁ : s₁ ∈ Set.Ioo (114 - 2 * εr) (114 + 2 * εr) :=
      ⟨by linarith only [hs₁.1, hε_pos], by linarith only [hs₁.2, hε_pos]⟩
    have hw₂ : s₂ ∈ Set.Ioo (114 - 2 * εr) (114 + 2 * εr) :=
      ⟨by linarith only [hs₂.1, hε_pos], by linarith only [hs₂.2, hε_pos]⟩
    have hx : F (2 * Real.pi * s₁ / 131) 0 = F (2 * Real.pi * s₂ / 131) 0 :=
      congr_arg (fun v : R3 => v 0) heq
    rw [(hCoord114 t s₁ hw₁).1, (hCoord114 t s₂ hw₂).1] at hx
    have hhp_eq : hp (s₁ - 114) = hp (s₂ - 114) := by linarith only [hx]
    have hu₁ : s₁ - 114 ∈ Set.Icc (-εr) εr :=
      ⟨by linarith only [hs₁.1], by linarith only [hs₁.2]⟩
    have hu₂ : s₂ - 114 ∈ Set.Icc (-εr) εr :=
      ⟨by linarith only [hs₂.1], by linarith only [hs₂.2]⟩
    have hsub_eq : s₁ - 114 = s₂ - 114 := hhp_mono.injOn hu₁ hu₂ hhp_eq
    linarith only [hsub_eq]
  · 
    intro s hs
    dsimp only []
    have hw : s ∈ Set.Ioo (93 - 2 * εr) (93 + 2 * εr) :=
      ⟨by linarith only [hs.1, hε_pos], by linarith only [hs.2, hε_pos]⟩
    obtain ⟨hx_eq, hy_eq, hz_eq⟩ := hCoord93 t s hw
    have hu : s - 93 ∈ Set.Ioo (-εr) εr :=
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    obtain ⟨hhm1, hhm2⟩ := hhm_oo (s - 93) hu
    obtain ⟨hhp1, hhp2⟩ := hhp_oo (s - 93) hu
    obtain ⟨hlam0, hlam1⟩ := hSymm_bd t
    have hy_lo_mul : 0 ≤ (4 - symmStep t) * hp (s - 93) :=
      mul_nonneg (by linarith only [hlam1]) hhp1.le
    have hy_hi_mul : (4 - symmStep t) * hp (s - 93) ≤ 8 * εr := by
      have h1 : (4 - symmStep t) * hp (s - 93) ≤ 4 * hp (s - 93) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlam0]) hhp1.le
      linarith only [h1, hhp2]
    rw [hx_eq, hy_eq, hz_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [hhm1]
    · change 84 / 256 + 52 * hm (s - 93) / 512 < (84 + 52 * εr) / 256
      linarith only [hhm2]
    · linarith only [hhm1]
    · linarith only [hhm2, hε_eq]
    · linarith only [hy_lo_mul]
    · linarith only [hy_hi_mul, hε_eq]
  · 
    intro s hs
    dsimp only []
    have hw : s ∈ Set.Ioo (114 - 2 * εr) (114 + 2 * εr) :=
      ⟨by linarith only [hs.1, hε_pos], by linarith only [hs.2, hε_pos]⟩
    obtain ⟨hx_eq, hy_eq, hz_eq⟩ := hCoord114 t s hw
    have hu : s - 114 ∈ Set.Ioo (-εr) εr :=
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    obtain ⟨hhm1, hhm2⟩ := hhm_oo (s - 114) hu
    obtain ⟨hhp1, hhp2⟩ := hhp_oo (s - 114) hu
    obtain ⟨hlam0, hlam1⟩ := hSymm_bd t
    have h_term_pos : 0 ≤ (4 - symmStep t) * hm (s - 114) :=
      mul_nonneg (by linarith only [hlam1]) hhm1.le
    have h_term_hi : (4 - symmStep t) * hm (s - 114) ≤ 8 * εr := by
      have h1 : (4 - symmStep t) * hm (s - 114) ≤ 4 * hm (s - 114) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlam0]) hhm1.le
      linarith only [h1, hhm2]
    rw [hx_eq, hy_eq, hz_eq]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · change (192 - 15 * εr) / 256 < 192 / 256 - 15 * hp (s - 114) / 512
      linarith only [hhp2]
    · linarith only [hhp1]
    · linarith only [h_term_hi, hhp1, hε_eq]
    · change 20 / 256 + (-(4 - symmStep t) * hm (s - 114) + 53 * hp (s - 114)) / 512 ≤
        (20 + 53 * εr) / 256
      linarith only [h_term_pos, hhp2]


theorem frame6_iso_horizontal_collars_spec (hSig1Aff : ∀ s ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256),
      frame6Sigma1 s = Real.pi + f6IsoM1 * (s - Real.pi / 4))
    (hSig1Mono : frame6Sigma1 0 = frame6Delta1 ∧
      frame6Sigma1 (Real.pi / 2) = 2 * Real.pi - frame6Delta1 ∧
      ∀ u ∈ Set.Icc 0 (Real.pi / 2), 0 < deriv frame6Sigma1 u)
    (hAlphaDiff : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlphaSp)
    (hAlphaDerivPos : ∀ s : ℝ, 0 < deriv f6IsoAlphaSp s)
    (hAlphaSymm : ∀ s : ℝ, f6IsoAlphaSp (207 - s) = 5 * Real.pi / 2 - f6IsoAlphaSp s)
    (hAlphaShared : ∀ s ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps),
      f6IsoAlphaSp s = Real.pi / 4 + f6IsoM0 * (s - 38))
    (hAlphaBr1 : ∀ s ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps),
      f6IsoAlphaSp s = 5 * Real.pi / 8 + f6IsoMBr * (s - (94 - f6IsoEps)))
    (B_init B_sum K_poly : Knot)
    (hB6 : B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
    (hBSum : B_sum.curve = frame6BSumCurve B_init)
    (hKPoly : K_poly.curve = smoothCornerRound frame6BandSumVerts (1 / 4096 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ s ∈ Set.Icc (93 + f6IsoEps) (94 - f6IsoEps) ∪ Set.Icc (113 + f6IsoEps) (114 - f6IsoEps),
        deriv (f6IsoFamily B_sum K_poly t) (2 * Real.pi * s / 131) ≠ 0) ∧
      Set.InjOn (fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131))
        (Set.Icc (93 + f6IsoEps) (94 - f6IsoEps)) ∧
      Set.InjOn (fun s => f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131))
        (Set.Icc (113 + f6IsoEps) (114 - f6IsoEps)) ∧
      (∀ s ∈ Set.Icc (93 + f6IsoEps) (94 - f6IsoEps),
        let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
        p 0 = 192 / 256 ∧ 12 / 256 < p 1 ∧ p 1 < 16 / 256 ∧ p 2 = 84 / 256) ∧
      (∀ s ∈ Set.Icc (113 + f6IsoEps) (114 - f6IsoEps),
        let p := f6IsoFamily B_sum K_poly t (2 * Real.pi * s / 131)
        p 0 = 192 / 256 ∧ 16 / 256 < p 1 ∧ p 1 < 20 / 256 ∧ p 2 = 84 / 256) :=
by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hEps_eq : f6IsoEps = 1 / 4096 := rfl

  
  have hDerivIcc : ∀ (f g : ℝ → ℝ), Differentiable ℝ f →
      ∀ (a b u g' : ℝ), a < b → u ∈ Set.Icc a b →
        (∀ x ∈ Set.Icc a b, f x = g x) → HasDerivAt g g' u → deriv f u = g' := by
    intro f g hf a b u g' hab hu heq hg
    have hw1 : HasDerivWithinAt f (deriv f u) (Set.Icc a b) u :=
      (hf u).hasDerivAt.hasDerivWithinAt
    have hw2 : HasDerivWithinAt f g' (Set.Icc a b) u :=
      hg.hasDerivWithinAt.congr (fun x hx => heq x hx) (heq u hu)
    exact UniqueDiffWithinAt.eq_deriv (Set.Icc a b) (uniqueDiffOn_Icc hab u hu) hw1 hw2

  
  have hConvIoo : ∀ (lam lo hi a b : ℝ), 0 ≤ lam → lam ≤ 1 →
      lo < a → a < hi → lo < b → b < hi →
      lo < (1 - lam) * a + lam * b ∧ (1 - lam) * a + lam * b < hi := by
    intro lam lo hi a b h0 h1 ha1 ha2 hb1 hb2
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · exact ⟨by linarith only [ha1], by linarith only [ha2]⟩
    · have h1m : 0 ≤ 1 - lam := by linarith only [h1]
      have hlo1 : (1 - lam) * lo ≤ (1 - lam) * a := mul_le_mul_of_nonneg_left ha1.le h1m
      have hlo2 : lam * lo < lam * b := mul_lt_mul_of_pos_left hb1 hpos
      have hhi1 : (1 - lam) * a ≤ (1 - lam) * hi := mul_le_mul_of_nonneg_left ha2.le h1m
      have hhi2 : lam * b < lam * hi := mul_lt_mul_of_pos_left hb2 hpos
      have hid1 : (1 - lam) * lo + lam * lo = lo := by ring
      have hid2 : (1 - lam) * hi + lam * hi = hi := by ring
      exact ⟨by linarith only [hlo1, hlo2, hid1], by linarith only [hhi1, hhi2, hid2]⟩

  
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_cont : Continuous symmStep := hSymm_smooth.continuous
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
  have hSymm_half : symmStep (1 / 2) = 1 / 2 := by
    unfold symmStep
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub]
    ring
  have hSymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩
  have hSymm_mono : Monotone symmStep := by
    intro x y hxy
    unfold symmStep
    have h1 : Real.smoothTransition x ≤ Real.smoothTransition y :=
      Real.smoothTransition.monotone hxy
    have h2 : Real.smoothTransition (1 - y) ≤ Real.smoothTransition (1 - x) :=
      Real.smoothTransition.monotone (by linarith)
    linarith

  have hSmoothAbs4096 :
      (∀ u : ℝ, u ≤ -(1 / 4096 : ℝ) → smoothAbs (1 / 4096 : ℝ) u = -u) ∧
      (∀ u : ℝ, (1 / 4096 : ℝ) ≤ u → smoothAbs (1 / 4096 : ℝ) u = u) := by
    let g_abs : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hg_eq : ∀ σ : ℝ,
        g_abs σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
      intro σ
      dsimp [g_abs, symmStep]
      have h1 : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
      rw [h1]
      ring
    have hg_cont : Continuous g_abs := by
      have hfun : g_abs = fun σ =>
          Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) :=
        funext hg_eq
      rw [hfun]
      exact (Real.smoothTransition.continuous.comp
          ((continuous_id.add continuous_const).div_const 2)).sub
        (Real.smoothTransition.continuous.comp
          ((continuous_const.sub continuous_id).div_const 2))
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g_abs MeasureTheory.volume a b :=
      fun a b => hg_cont.intervalIntegrable a b
    have hg_odd : ∀ σ : ℝ, g_abs (-σ) = -g_abs σ := by
      intro σ
      rw [hg_eq (-σ), hg_eq σ]
      have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
      have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
      rw [h1, h2]
      ring
    have hg_le_neg1 : ∀ σ : ℝ, σ ≤ -1 → g_abs σ = -1 := by
      intro σ hσ
      dsimp [g_abs]
      rw [hSymm_zero _ (by linarith)]
      norm_num
    have hg_ge_pos1 : ∀ σ : ℝ, 1 ≤ σ → g_abs σ = 1 := by
      intro σ hσ
      dsimp [g_abs]
      rw [hSymm_one _ (by linarith)]
      norm_num
    have hg_zero_int : ∫ σ in (-1 : ℝ)..1, g_abs σ = 0 := by
      have hcomp : ∫ σ in (-1 : ℝ)..1, g_abs (-σ) = ∫ σ in (-(1 : ℝ))..(-(-1 : ℝ)), g_abs σ :=
        intervalIntegral.integral_comp_neg g_abs
      rw [neg_neg] at hcomp
      have hneg : (fun σ : ℝ => g_abs (-σ)) = fun σ => -g_abs σ := funext hg_odd
      rw [hneg, intervalIntegral.integral_neg] at hcomp
      linarith
    have hUnit_neg : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      unfold smoothAbsUnit
      change 1 + ∫ σ in (-1 : ℝ)..w, g_abs σ = -w
      rw [intervalIntegral.integral_symm w (-1)]
      have hcongr : ∫ σ in w..(-1 : ℝ), g_abs σ = ∫ _ in w..(-1 : ℝ), (-1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hg_le_neg1 σ hσ.2
      rw [hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have hUnit_pos : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      unfold smoothAbsUnit
      change 1 + ∫ σ in (-1 : ℝ)..w, g_abs σ = w
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 1) (hg_int 1 w),
          hg_zero_int, zero_add]
      have hcongr : ∫ σ in (1 : ℝ)..w, g_abs σ = ∫ _ in (1 : ℝ)..w, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hg_ge_pos1 σ hσ.1
      rw [hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    refine ⟨?_, ?_⟩
    · intro u hu
      unfold smoothAbs
      rw [if_neg (by norm_num : ¬ ((1 / 4096 : ℝ) ≤ 0)),
          hUnit_neg (u / (1 / 4096 : ℝ)) (by linarith)]
      ring
    · intro u hu
      unfold smoothAbs
      rw [if_neg (by norm_num : ¬ ((1 / 4096 : ℝ) ≤ 0)),
          hUnit_pos (u / (1 / 4096 : ℝ)) (by linarith)]
      ring

  
  have hLocalCR : ∀ (V : List R3) (s : ℝ),
      V.length ≠ 0 →
      let n : ℕ := V.length
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (n : ℤ)).toNat
      let vp : R3 := V.getD ((idx + n - 1) % n) 0
      let vc : R3 := V.getD (idx % n) 0
      let vn : R3 := V.getD ((idx + 1) % n) 0
      smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * s / (n : ℝ)) =
        vc + (u / 2) • ((vc - vp) + (vn - vc)) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) • ((vn - vc) - (vc - vp)) ∧
      (u ≤ -(1 / 4096 : ℝ) →
        smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * s / (n : ℝ)) = vc + u • (vc - vp)) ∧
      ((1 / 4096 : ℝ) ≤ u →
        smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * s / (n : ℝ)) = vc + u • (vn - vc)) := by
    intro V s hV
    let n : ℕ := V.length
    let evalAt : ℝ → R3 := fun sp =>
      let kp : ℤ := Int.floor (sp + 1 / 2)
      let up : ℝ := sp - (kp : ℝ)
      let idxp : ℕ := (kp % (n : ℤ)).toNat
      let vp0 : R3 := V.getD ((idxp + n - 1) % n) 0
      let vc0 : R3 := V.getD (idxp % n) 0
      let vn0 : R3 := V.getD ((idxp + 1) % n) 0
      vc0 + (up / 2) • ((vc0 - vp0) + (vn0 - vc0)) +
        (smoothAbs (1 / 4096 : ℝ) up / 2) • ((vn0 - vc0) - (vc0 - vp0))
    have hCR_eq : ∀ t : ℝ,
        smoothCornerRound V (1 / 4096 : ℝ) t = evalAt ((n : ℝ) * t / (2 * Real.pi)) := by
      intro t
      unfold smoothCornerRound
      rw [dif_neg hV]
      dsimp only [evalAt, n]
      rw [← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hV)),
          ← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hV)),
          ← List.getD_eq_getElem V 0 (Nat.mod_lt _ (Nat.pos_of_ne_zero hV))]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hV
    have hs_arg : (n : ℝ) * (2 * Real.pi * s / (n : ℝ)) / (2 * Real.pi) = s := by
      field_simp [hn_ne, hpi_ne]
    let k : ℤ := Int.floor (s + 1 / 2)
    let u : ℝ := s - (k : ℝ)
    let idx : ℕ := (k % (n : ℤ)).toNat
    let vp : R3 := V.getD ((idx + n - 1) % n) 0
    let vc : R3 := V.getD (idx % n) 0
    let vn : R3 := V.getD ((idx + 1) % n) 0
    have hBase : smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * s / (n : ℝ)) =
        vc + (u / 2) • ((vc - vp) + (vn - vc)) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) • ((vn - vc) - (vc - vp)) := by
      rw [hCR_eq, hs_arg]
    refine ⟨hBase, ?_, ?_⟩
    · intro hu
      rw [hBase, hSmoothAbs4096.1 u hu]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro hu
      rw [hBase, hSmoothAbs4096.2 u hu]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hMapGetD : ∀ (L : List (ℤ × ℤ × ℤ)) (f : (ℤ × ℤ × ℤ) → R3) (m : ℕ),
      m < L.length → (L.map f).getD m 0 = f (L.getD m (0, 0, 0)) := by
    intro L f m hm
    have hm' : m < (L.map f).length := by rw [List.length_map]; exact hm
    rw [List.getD_eq_getElem (L.map f) 0 hm', List.getElem_map,
        ← List.getD_eq_getElem L (0, 0, 0) hm]

  have hBlueQLen : frame6BlueQ256.length = 112 := rfl
  have hBlueLen : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map, hBlueQLen]
  have hBlueV111 : frame6BlueVerts.getD 111 0 = q256ToR3 (192, 12, 84) := by
    unfold frame6BlueVerts
    rw [hMapGetD frame6BlueQ256 q256ToR3 111 (by rw [hBlueQLen]; decide)]
    rfl
  have hBlueV0 : frame6BlueVerts.getD 0 0 = q256ToR3 (192, 16, 84) := by
    unfold frame6BlueVerts
    rw [hMapGetD frame6BlueQ256 q256ToR3 0 (by rw [hBlueQLen]; decide)]
    rfl
  have hBlueV1 : frame6BlueVerts.getD 1 0 = q256ToR3 (192, 20, 84) := by
    unfold frame6BlueVerts
    rw [hMapGetD frame6BlueQ256 q256ToR3 1 (by rw [hBlueQLen]; decide)]
    rfl

  have hBInit_param : ∀ s ∈ Set.Icc (111 + f6IsoEps) (113 - f6IsoEps),
      smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) (2 * Real.pi * s / 112) =
        BraidClosure.mkR3 (192 / 256) ((16 + 4 * (s - 112)) / 256) (84 / 256) := by
    intro s hs
    have hs_lo : (111 : ℝ) + 1 / 4096 ≤ s := by rw [← hEps_eq]; exact hs.1
    have hs_hi : s ≤ (113 : ℝ) - 1 / 4096 := by rw [← hEps_eq]; exact hs.2
    have hLoc := hLocalCR frame6BlueVerts s (by rw [hBlueLen]; decide)
    have h112_r : ((112 : ℕ) : ℝ) = 112 := by norm_num
    have h112_z : ((112 : ℕ) : ℤ) = 112 := rfl
    rw [hBlueLen] at hLoc
    dsimp only [] at hLoc
    rw [h112_r, h112_z] at hLoc
    rcases lt_or_ge s (111 + 1 / 2) with h1 | h1
    · have hk : Int.floor (s + 1 / 2) = 111 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hidx : ((111 : ℤ) % 112).toNat = 111 := by decide
      have heq := hLoc.2.2 (by rw [hk]; push_cast; linarith)
      rw [hk, hidx] at heq
      have hm1 : (111 % 112 : ℕ) = 111 := rfl
      have hm2 : ((111 + 1) % 112 : ℕ) = 0 := rfl
      rw [hm1, hm2, hBlueV111, hBlueV0] at heq
      rw [heq]
      push_cast
      ext i; fin_cases i <;>
        simp [q256ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul] <;> ring
    · rcases lt_or_ge s (112 + 1 / 2) with h2 | h2
      · have hk : Int.floor (s + 1 / 2) = 112 := by
          rw [Int.floor_eq_iff]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hidx : ((112 : ℤ) % 112).toNat = 0 := by decide
        have heq := hLoc.1
        rw [hk, hidx] at heq
        have hm0 : ((0 + 112 - 1) % 112 : ℕ) = 111 := rfl
        have hm1 : (0 % 112 : ℕ) = 0 := rfl
        have hm2 : ((0 + 1) % 112 : ℕ) = 1 := rfl
        rw [hm0, hm1, hm2, hBlueV111, hBlueV0, hBlueV1] at heq
        have hcol : (q256ToR3 (192, 20, 84) - q256ToR3 (192, 16, 84)) -
            (q256ToR3 (192, 16, 84) - q256ToR3 (192, 12, 84)) = 0 := by
          ext i; fin_cases i <;>
            simp [q256ToR3, BraidClosure.mkR3, PiLp.sub_apply] <;> ring
        rw [hcol, smul_zero, add_zero] at heq
        rw [heq]
        push_cast
        ext i; fin_cases i <;>
          simp [q256ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply,
                PiLp.smul_apply, smul_eq_mul] <;> ring
      · have hk : Int.floor (s + 1 / 2) = 113 := by
          rw [Int.floor_eq_iff]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hidx : ((113 : ℤ) % 112).toNat = 1 := by decide
        have heq := hLoc.2.1 (by rw [hk]; push_cast; linarith)
        rw [hk, hidx] at heq
        have hm1 : (1 % 112 : ℕ) = 1 := rfl
        have hm0 : ((1 + 112 - 1) % 112 : ℕ) = 0 := rfl
        rw [hm1, hm0, hBlueV1, hBlueV0] at heq
        rw [heq]
        push_cast
        ext i; fin_cases i <;>
          simp [q256ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply,
                PiLp.smul_apply, smul_eq_mul] <;> ring

  have hBInit_left : ∀ θ ∈ Set.Icc (2 * Real.pi * (111 + f6IsoEps) / 112) (2 * Real.pi),
      B_init.curve θ =
        BraidClosure.mkR3 (192 / 256) (1 / 16 + 7 * (θ - 2 * Real.pi) / (8 * Real.pi)) (84 / 256) := by
    intro θ hθ
    let s : ℝ := 112 * θ / (2 * Real.pi)
    have hs_lo : 111 + f6IsoEps ≤ s := by
      dsimp [s]
      rw [le_div_iff₀ h2pi_pos]
      linarith [hθ.1]
    have hs_hi : s ≤ 113 - f6IsoEps := by
      have hs112 : s ≤ 112 := by
        dsimp [s]
        rw [div_le_iff₀ h2pi_pos]
        linarith [hθ.2]
      linarith [hs112, hEps_eq]
    have hθ_eq : θ = 2 * Real.pi * s / 112 := by
      dsimp [s]; field_simp [h2pi_ne]
    rw [hB6]
    conv_lhs => rw [hθ_eq]
    rw [hBInit_param s ⟨hs_lo, hs_hi⟩]
    refine congr_arg (fun y => BraidClosure.mkR3 (192 / 256) y (84 / 256)) ?_
    dsimp [s]
    field_simp [hpi_ne]
    ring

  have hBInit_right : ∀ θ ∈ Set.Icc 0 (2 * Real.pi * (1 - f6IsoEps) / 112),
      B_init.curve θ =
        BraidClosure.mkR3 (192 / 256) (1 / 16 + 7 * θ / (8 * Real.pi)) (84 / 256) := by
    intro θ hθ
    rw [← B_init.periodic θ, hB6]
    let s : ℝ := 112 * θ / (2 * Real.pi) + 112
    have hs_lo : 111 + f6IsoEps ≤ s := by
      have h0 : 0 ≤ 112 * θ / (2 * Real.pi) :=
        div_nonneg (mul_nonneg (by norm_num) hθ.1) h2pi_pos.le
      dsimp [s]
      linarith [h0, hEps_eq]
    have hs_hi : s ≤ 113 - f6IsoEps := by
      have h1 : 112 * θ / (2 * Real.pi) ≤ 1 - f6IsoEps := by
        rw [div_le_iff₀ h2pi_pos]
        linarith [hθ.2]
      dsimp [s]
      linarith [h1]
    have hθ_eq : θ + 2 * Real.pi = 2 * Real.pi * s / 112 := by
      dsimp [s]; field_simp [h2pi_ne]
    rw [hθ_eq, hBInit_param s ⟨hs_lo, hs_hi⟩]
    refine congr_arg (fun y => BraidClosure.mkR3 (192 / 256) y (84 / 256)) ?_
    dsimp [s]
    field_simp [hpi_ne]
    ring

  
  let f_G : ℝ → ℝ := fun u =>
    (1 / 2 : ℝ) *
      ((1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) -
       (1 - symmStep ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8))))
  have hfG_cont : Continuous f_G := by
    dsimp [f_G]
    exact continuous_const.mul
      ((continuous_const.sub
          (hSymm_cont.comp ((continuous_id.sub continuous_const).div_const (Real.pi / 8)))).sub
       (continuous_const.sub
          (hSymm_cont.comp
            (((continuous_const.sub continuous_id).sub continuous_const).div_const (Real.pi / 8)))))
  have hUTurnG_deriv : ∀ s : ℝ, HasDerivAt frame6UTurnG (f_G s) s := by
    intro s
    unfold frame6UTurnG
    exact intervalIntegral.integral_hasDerivAt_right
      (hfG_cont.intervalIntegrable 0 s)
      (hfG_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
      hfG_cont.continuousAt
  have hUTurnG_0 : frame6UTurnG 0 = 0 := by
    unfold frame6UTurnG
    exact intervalIntegral.integral_same
  have hfG_skew : ∀ u : ℝ, f_G (Real.pi / 2 - u) = -f_G u := by
    intro u
    dsimp [f_G]
    have harg : Real.pi / 2 - (Real.pi / 2 - u) - Real.pi / 16 = u - Real.pi / 16 := by ring
    rw [harg]
    ring
  have hUTurnG_pi2 : frame6UTurnG (Real.pi / 2) = 0 := by
    change (∫ u in (0 : ℝ)..(Real.pi / 2), f_G u) = 0
    have hcomp : (∫ u in (0 : ℝ)..(Real.pi / 2), f_G (Real.pi / 2 - u)) =
        ∫ u in (Real.pi / 2 - Real.pi / 2)..(Real.pi / 2 - 0), f_G u :=
      intervalIntegral.integral_comp_sub_left f_G (Real.pi / 2)
    have hb1 : Real.pi / 2 - Real.pi / 2 = (0 : ℝ) := by ring
    have hb2 : Real.pi / 2 - 0 = Real.pi / 2 := by ring
    rw [hb1, hb2] at hcomp
    have hneg : (fun u : ℝ => f_G (Real.pi / 2 - u)) = fun u => -f_G u := funext hfG_skew
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    linarith
  have hUTurnG_symm : ∀ s : ℝ, frame6UTurnG (Real.pi / 2 - s) = frame6UTurnG s := by
    intro s
    change (∫ u in (0 : ℝ)..(Real.pi / 2 - s), f_G u) = ∫ u in (0 : ℝ)..s, f_G u
    have hi1 : IntervalIntegrable f_G MeasureTheory.volume 0 (Real.pi / 2 - s) :=
      hfG_cont.intervalIntegrable 0 (Real.pi / 2 - s)
    have hi2 : IntervalIntegrable f_G MeasureTheory.volume (Real.pi / 2 - s) (Real.pi / 2) :=
      hfG_cont.intervalIntegrable (Real.pi / 2 - s) (Real.pi / 2)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have htot : (∫ u in (0 : ℝ)..(Real.pi / 2), f_G u) = 0 := hUTurnG_pi2
    have hcomp : (∫ u in (Real.pi / 2 - s)..(Real.pi / 2), f_G (Real.pi / 2 - u)) =
        ∫ u in (Real.pi / 2 - Real.pi / 2)..(Real.pi / 2 - (Real.pi / 2 - s)), f_G u :=
      intervalIntegral.integral_comp_sub_left f_G (Real.pi / 2)
    have hb1 : Real.pi / 2 - Real.pi / 2 = (0 : ℝ) := by ring
    have hb2 : Real.pi / 2 - (Real.pi / 2 - s) = s := by ring
    rw [hb1, hb2] at hcomp
    have hneg : (fun u : ℝ => f_G (Real.pi / 2 - u)) = fun u => -f_G u := funext hfG_skew
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    linarith only [hadj, htot, hcomp]
  have hfG_left_bounds : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 8),
      1 / 4 ≤ f_G s ∧ f_G s ≤ 1 / 2 := by
    intro s hs
    have hpi8_pos : (0 : ℝ) < Real.pi / 8 := by positivity
    dsimp [f_G]
    have hge1 : 1 ≤ (Real.pi / 2 - s - Real.pi / 16) / (Real.pi / 8) := by
      rw [le_div_iff₀ hpi8_pos]
      linarith [hs.2, hpi_pos]
    rw [hSymm_one _ hge1]
    have hle_half : (s - Real.pi / 16) / (Real.pi / 8) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpi8_pos]
      linarith [hs.2]
    have hm_hi : symmStep ((s - Real.pi / 16) / (Real.pi / 8)) ≤ 1 / 2 := by
      calc symmStep ((s - Real.pi / 16) / (Real.pi / 8))
          ≤ symmStep (1 / 2) := hSymm_mono hle_half
        _ = 1 / 2 := hSymm_half
    have hm_lo : 0 ≤ symmStep ((s - Real.pi / 16) / (Real.pi / 8)) :=
      (hSymm_bounds _).1
    exact ⟨by linarith, by linarith⟩
  have hfG_right_neg : ∀ s ∈ Set.Icc (3 * Real.pi / 8) (Real.pi / 2), f_G s < 0 := by
    intro s hs
    have hmem : Real.pi / 2 - s ∈ Set.Icc (0 : ℝ) (Real.pi / 8) :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hpos := (hfG_left_bounds (Real.pi / 2 - s) hmem).1
    have hsk := hfG_skew (Real.pi / 2 - s)
    have harg : Real.pi / 2 - (Real.pi / 2 - s) = s := by ring
    rw [harg] at hsk
    linarith
  have hUTurnG_pi8_lt1 : frame6UTurnG (Real.pi / 8) < 1 := by
    change (∫ u in (0 : ℝ)..(Real.pi / 8), f_G u) < 1
    have hle : (0 : ℝ) ≤ Real.pi / 8 := by positivity
    have hi1 : IntervalIntegrable f_G MeasureTheory.volume 0 (Real.pi / 8) :=
      hfG_cont.intervalIntegrable 0 (Real.pi / 8)
    have hi2 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) MeasureTheory.volume 0 (Real.pi / 8) :=
      intervalIntegrable_const
    have hm := intervalIntegral.integral_mono_on hle hi1 hi2
      (fun u hu => (hfG_left_bounds u hu).2)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    linarith [hm, Real.pi_lt_four]
  have hUTurnG_3pi8_lt1 : frame6UTurnG (3 * Real.pi / 8) < 1 := by
    have harg : (3 * Real.pi / 8 : ℝ) = Real.pi / 2 - Real.pi / 8 := by ring
    rw [harg, hUTurnG_symm]
    exact hUTurnG_pi8_lt1

  have hBeta_col : ∀ x_u : ℝ,
      frame6BetaBox (x_u, (-3 / 4, 0)) =
        BraidClosure.mkR3 (192 / 256) (1 / 16 + (3 / 4) * frame6Delta2 * x_u) (84 / 256) := by
    intro x_u
    unfold frame6BetaBox
    dsimp only []
    have hchi : symmStep (-3 / 4 + 1 / 2) = 0 := hSymm_zero (-3 / 4 + 1 / 2) (by norm_num)
    rw [hchi]
    ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring

  have hBeta_arm1 : ∀ u ∈ Set.Icc (Real.pi / 2) (5 * Real.pi / 8),
      frame6BetaBox ((frame6Gamma1 u).1, ((frame6Gamma1 u).2, 0)) =
        BraidClosure.mkR3 (192 / 256)
          (1 / 16 + (3 / 4) * frame6Delta2 * (-1 + frame6UTurnG (u - Real.pi / 2))) (84 / 256) := by
    intro u hu
    have hpi4_pos : (0 : ℝ) < Real.pi / 4 := by positivity
    have hy : frame6UTurnY (u - Real.pi / 2) = -3 / 4 := by
      unfold frame6UTurnY
      have hle0 : (u - Real.pi / 2 - Real.pi / 8) / (Real.pi / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hpi4_pos.le
      rw [hSymm_zero _ hle0]
      norm_num
    have hg1 : ((frame6Gamma1 u).1, ((frame6Gamma1 u).2, (0 : ℝ))) =
        (-1 + frame6UTurnG (u - Real.pi / 2), (-3 / 4, 0)) := by
      unfold frame6Gamma1
      dsimp only []
      rw [hy]
    rw [hg1, hBeta_col]

  have hBeta_arm2 : ∀ u ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi),
      frame6BetaBox ((frame6Gamma2 u).1, ((frame6Gamma2 u).2, 0)) =
        BraidClosure.mkR3 (192 / 256)
          (1 / 16 + (3 / 4) * frame6Delta2 * (1 - frame6UTurnG (u - 3 * Real.pi / 2))) (84 / 256) := by
    intro u hu
    have hpi4_pos : (0 : ℝ) < Real.pi / 4 := by positivity
    have hy : frame6UTurnY (u - 3 * Real.pi / 2) = 3 / 4 := by
      unfold frame6UTurnY
      have hge1 : 1 ≤ (u - 3 * Real.pi / 2 - Real.pi / 8) / (Real.pi / 4) := by
        rw [le_div_iff₀ hpi4_pos]
        linarith [hu.1]
      rw [hSymm_one _ hge1]
      norm_num
    have hg2 : ((frame6Gamma2 u).1, ((frame6Gamma2 u).2, (0 : ℝ))) =
        (1 - frame6UTurnG (u - 3 * Real.pi / 2), (-3 / 4, 0)) := by
      unfold frame6Gamma2
      dsimp only []
      rw [hy]
      norm_num
    rw [hg2, hBeta_col]

  
  have hBSQLen : frame6BandSumQ256.length = 131 := rfl
  have hBSLen : frame6BandSumVerts.length = 131 := by
    unfold frame6BandSumVerts; rw [List.length_map, hBSQLen]
  have hBSV93 : frame6BandSumVerts.getD 93 0 = q256ToR3 (192, 12, 84) := by
    unfold frame6BandSumVerts
    rw [hMapGetD frame6BandSumQ256 q256ToR3 93 (by rw [hBSQLen]; decide)]
    rfl
  have hBSV94 : frame6BandSumVerts.getD 94 0 = q256ToR3 (192, 15, 84) := by
    unfold frame6BandSumVerts
    rw [hMapGetD frame6BandSumQ256 q256ToR3 94 (by rw [hBSQLen]; decide)]
    rfl
  have hBSV113 : frame6BandSumVerts.getD 113 0 = q256ToR3 (192, 17, 84) := by
    unfold frame6BandSumVerts
    rw [hMapGetD frame6BandSumQ256 q256ToR3 113 (by rw [hBSQLen]; decide)]
    rfl
  have hBSV114 : frame6BandSumVerts.getD 114 0 = q256ToR3 (192, 20, 84) := by
    unfold frame6BandSumVerts
    rw [hMapGetD frame6BandSumQ256 q256ToR3 114 (by rw [hBSQLen]; decide)]
    rfl

  have hKPoly_col1 : ∀ s ∈ Set.Icc (93 + f6IsoEps) (94 - f6IsoEps),
      K_poly.curve (2 * Real.pi * s / 131) =
        BraidClosure.mkR3 (192 / 256) ((12 + 3 * (s - 93)) / 256) (84 / 256) := by
    intro s hs
    rw [hKPoly]
    have hs_lo : (93 : ℝ) + 1 / 4096 ≤ s := by rw [← hEps_eq]; exact hs.1
    have hs_hi : s ≤ (94 : ℝ) - 1 / 4096 := by rw [← hEps_eq]; exact hs.2
    have hLoc := hLocalCR frame6BandSumVerts s (by rw [hBSLen]; decide)
    have h131_r : ((131 : ℕ) : ℝ) = 131 := by norm_num
    have h131_z : ((131 : ℕ) : ℤ) = 131 := rfl
    rw [hBSLen] at hLoc
    dsimp only [] at hLoc
    rw [h131_r, h131_z] at hLoc
    rcases lt_or_ge s (93 + 1 / 2) with hlt | hge
    · have hk : Int.floor (s + 1 / 2) = 93 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hidx : ((93 : ℤ) % 131).toNat = 93 := by decide
      have heq := hLoc.2.2 (by rw [hk]; push_cast; linarith)
      rw [hk, hidx] at heq
      have hm1 : (93 % 131 : ℕ) = 93 := rfl
      have hm2 : ((93 + 1) % 131 : ℕ) = 94 := rfl
      rw [hm1, hm2, hBSV93, hBSV94] at heq
      rw [heq]
      push_cast
      ext i; fin_cases i <;>
        simp [q256ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul] <;> ring
    · have hk : Int.floor (s + 1 / 2) = 94 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hidx : ((94 : ℤ) % 131).toNat = 94 := by decide
      have heq := hLoc.2.1 (by rw [hk]; push_cast; linarith)
      rw [hk, hidx] at heq
      have hm1 : (94 % 131 : ℕ) = 94 := rfl
      have hm0 : ((94 + 131 - 1) % 131 : ℕ) = 93 := rfl
      rw [hm1, hm0, hBSV94, hBSV93] at heq
      rw [heq]
      push_cast
      ext i; fin_cases i <;>
        simp [q256ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul] <;> ring

  have hKPoly_col2 : ∀ s ∈ Set.Icc (113 + f6IsoEps) (114 - f6IsoEps),
      K_poly.curve (2 * Real.pi * s / 131) =
        BraidClosure.mkR3 (192 / 256) ((17 + 3 * (s - 113)) / 256) (84 / 256) := by
    intro s hs
    rw [hKPoly]
    have hs_lo : (113 : ℝ) + 1 / 4096 ≤ s := by rw [← hEps_eq]; exact hs.1
    have hs_hi : s ≤ (114 : ℝ) - 1 / 4096 := by rw [← hEps_eq]; exact hs.2
    have hLoc := hLocalCR frame6BandSumVerts s (by rw [hBSLen]; decide)
    have h131_r : ((131 : ℕ) : ℝ) = 131 := by norm_num
    have h131_z : ((131 : ℕ) : ℤ) = 131 := rfl
    rw [hBSLen] at hLoc
    dsimp only [] at hLoc
    rw [h131_r, h131_z] at hLoc
    rcases lt_or_ge s (113 + 1 / 2) with hlt | hge
    · have hk : Int.floor (s + 1 / 2) = 113 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hidx : ((113 : ℤ) % 131).toNat = 113 := by decide
      have heq := hLoc.2.2 (by rw [hk]; push_cast; linarith)
      rw [hk, hidx] at heq
      have hm1 : (113 % 131 : ℕ) = 113 := rfl
      have hm2 : ((113 + 1) % 131 : ℕ) = 114 := rfl
      rw [hm1, hm2, hBSV113, hBSV114] at heq
      rw [heq]
      push_cast
      ext i; fin_cases i <;>
        simp [q256ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul] <;> ring
    · have hk : Int.floor (s + 1 / 2) = 114 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hidx : ((114 : ℤ) % 131).toNat = 114 := by decide
      have heq := hLoc.2.1 (by rw [hk]; push_cast; linarith)
      rw [hk, hidx] at heq
      have hm1 : (114 % 131 : ℕ) = 114 := rfl
      have hm0 : ((114 + 131 - 1) % 131 : ℕ) = 113 := rfl
      rw [hm1, hm0, hBSV114, hBSV113] at heq
      rw [heq]
      push_cast
      ext i; fin_cases i <;>
        simp [q256ToR3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul] <;> ring

  
  have hM1_eq : f6IsoM1 = 1303 / 322 - (9 / 7254016) * Real.pi := by
    unfold f6IsoM1 frame6Delta1 frame6Delta2
    field_simp [hpi_ne]
    ring
  have hM1_gt4 : 4 < f6IsoM1 := by linarith [hM1_eq, Real.pi_lt_four]
  have hM1_pos : 0 < f6IsoM1 := by linarith [hM1_gt4]
  have hM1_ne : f6IsoM1 ≠ 0 := ne_of_gt hM1_pos
  have hM0_pos : 0 < f6IsoM0 := by
    unfold f6IsoM0; positivity
  have hM0_lt : f6IsoM0 < Real.pi / 224 := by
    unfold f6IsoM0
    have h1 : (2 * Real.pi / 112) / f6IsoM1 < (2 * Real.pi / 112) / 4 :=
      div_lt_div_of_pos_left (by positivity) (by norm_num) hM1_gt4
    linarith only [h1]

  let θ_lo : ℝ := f6IsoAlphaSp (93 + f6IsoEps)
  let u_hi : ℝ := Real.pi / 2 - θ_lo
  have hθ_lo_eq : θ_lo = Real.pi / 4 + f6IsoM0 * (55 + f6IsoEps) := by
    dsimp [θ_lo]
    have hmem : (93 + f6IsoEps : ℝ) ∈ Set.Icc (-17 - 2 * f6IsoEps) (93 + 2 * f6IsoEps) := by
      rw [hEps_eq]; constructor <;> norm_num
    rw [hAlphaShared (93 + f6IsoEps) hmem]
    ring
  have h_shift_pos : 0 < f6IsoM0 * (55 + f6IsoEps) :=
    mul_pos hM0_pos (by rw [hEps_eq]; norm_num)
  have h_shift_lt : f6IsoM0 * (55 + f6IsoEps) < (63 / 256) * Real.pi := by
    have h55_pos : (0 : ℝ) < 55 + f6IsoEps := by rw [hEps_eq]; norm_num
    have h1 : f6IsoM0 * (55 + f6IsoEps) < (Real.pi / 224) * (55 + f6IsoEps) :=
      mul_lt_mul_of_pos_right hM0_lt h55_pos
    rw [hEps_eq] at h1 ⊢
    linarith [h1, hpi_pos]
  have hθ_lo_gt : Real.pi / 4 < θ_lo := by linarith [hθ_lo_eq, h_shift_pos]
  have hθ_lo_lt : θ_lo < Real.pi / 2 - Real.pi / 256 := by linarith [hθ_lo_eq, h_shift_lt]
  have hu_hi_gt : Real.pi / 256 < u_hi := by dsimp [u_hi]; linarith [hθ_lo_lt]
  have hu_hi_lt : u_hi < Real.pi / 4 := by dsimp [u_hi]; linarith [hθ_lo_gt]
  have hSig1_θlo : frame6Sigma1 θ_lo = 2 * Real.pi * (111 + f6IsoEps) / 112 := by
    have hmem : θ_lo ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256) :=
      ⟨by linarith [hθ_lo_gt, hpi_pos], le_of_lt hθ_lo_lt⟩
    rw [hSig1Aff θ_lo hmem, hθ_lo_eq]
    unfold f6IsoM0
    field_simp [hM1_ne]
    ring
  have hSig1_uhi : frame6Sigma1 u_hi = 2 * Real.pi * (1 - f6IsoEps) / 112 := by
    have hmem : u_hi ∈ Set.Icc (Real.pi / 256) (Real.pi / 2 - Real.pi / 256) :=
      ⟨le_of_lt hu_hi_gt, by linarith [hu_hi_lt, hpi_pos]⟩
    rw [hSig1Aff u_hi hmem]
    dsimp [u_hi]
    rw [hθ_lo_eq]
    unfold f6IsoM0
    field_simp [hM1_ne]
    ring

  have hAlpha_94 : f6IsoAlphaSp (94 - f6IsoEps) = 5 * Real.pi / 8 := by
    have hmem : (94 - f6IsoEps : ℝ) ∈ Set.Icc (94 - f6IsoEps) (95 + f6IsoEps) :=
      ⟨le_rfl, by rw [hEps_eq]; norm_num⟩
    rw [hAlphaBr1 (94 - f6IsoEps) hmem, sub_self, mul_zero, add_zero]
  have hAlpha_113 : f6IsoAlphaSp (113 + f6IsoEps) = 15 * Real.pi / 8 := by
    have harg : (113 + f6IsoEps : ℝ) = 207 - (94 - f6IsoEps) := by ring
    rw [harg, hAlphaSymm (94 - f6IsoEps), hAlpha_94]
    ring
  have hAlpha_114 : f6IsoAlphaSp (114 - f6IsoEps) = 2 * Real.pi + u_hi := by
    have harg : (114 - f6IsoEps : ℝ) = 207 - (93 + f6IsoEps) := by ring
    rw [harg, hAlphaSymm (93 + f6IsoEps)]
    dsimp [u_hi, θ_lo]
    ring
  have hAlpha_mono : Monotone f6IsoAlphaSp :=
    (strictMono_of_deriv_pos hAlphaDerivPos).monotone
  have hAlpha_map1 : ∀ s ∈ Set.Icc (93 + f6IsoEps) (94 - f6IsoEps),
      f6IsoAlphaSp s ∈ Set.Icc θ_lo (5 * Real.pi / 8) := by
    intro s hs
    exact ⟨hAlpha_mono hs.1, hAlpha_94 ▸ hAlpha_mono hs.2⟩
  have hAlpha_map2 : ∀ s ∈ Set.Icc (113 + f6IsoEps) (114 - f6IsoEps),
      f6IsoAlphaSp s ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi + u_hi) := by
    intro s hs
    exact ⟨hAlpha_113 ▸ hAlpha_mono hs.1, hAlpha_114 ▸ hAlpha_mono hs.2⟩

  have hDiffSig1 : ∀ u ∈ Set.Icc 0 (Real.pi / 2), DifferentiableAt ℝ frame6Sigma1 u := by
    intro u hu
    by_contra hnd
    have hz : deriv frame6Sigma1 u = 0 := deriv_zero_of_not_differentiableAt hnd
    linarith [hSig1Mono.2.2 u hu, hz]
  have hSig1StrictMono : StrictMonoOn frame6Sigma1 (Set.Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun u hu => (hDiffSig1 u hu).continuousAt.continuousWithinAt)
      (fun u hu => hSig1Mono.2.2 u (interior_subset hu))
  have hSig1MonoOn : MonotoneOn frame6Sigma1 (Set.Icc 0 (Real.pi / 2)) :=
    hSig1StrictMono.monotoneOn

  have hDelta2_pos : (0 : ℝ) < frame6Delta2 := by unfold frame6Delta2; norm_num
  have hDelta1_pos : (0 : ℝ) < frame6Delta1 := by
    unfold frame6Delta1; positivity
  have hDelta_rel : 7 * frame6Delta1 / (8 * Real.pi) = (3 / 4) * frame6Delta2 := by
    unfold frame6Delta1
    field_simp [hpi_ne]
    ring

  let b₁ : ℝ → ℝ := fun u => inscribedProjR3 1 (B_sum.curve u)
  have hb₁_smooth : ContDiff ℝ (⊤ : ℕ∞) b₁ :=
    (inscribedProjR3 1).contDiff.comp B_sum.smooth
  have hb₁_diff : Differentiable ℝ b₁ := hb₁_smooth.differentiable (by simp)
  have hb₁_cont : Continuous b₁ := hb₁_smooth.continuous

  
  have hBSum_p1 : ∀ u ∈ Set.Icc θ_lo (Real.pi / 2),
      B_sum.curve u =
        BraidClosure.mkR3 (192 / 256)
          (1 / 16 + 7 * (frame6Sigma1 u - 2 * Real.pi) / (8 * Real.pi)) (84 / 256) := by
    intro u hu
    have hu_nonneg : 0 ≤ u := by linarith [hu.1, hθ_lo_gt, hpi_pos]
    have hu_lt_2pi : u < 2 * Real.pi := by linarith [hu.2, hpi_pos]
    have hfl0 : Int.floor (u / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [div_nonneg hu_nonneg h2pi_pos.le],
             by simp [(div_lt_one h2pi_pos).mpr hu_lt_2pi]⟩
    rw [hBSum]
    unfold frame6BSumCurve
    dsimp only []
    rw [hfl0]
    simp only [Int.cast_zero, mul_zero, sub_zero, if_pos hu.2]
    have hθlo_Icc : θ_lo ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨by linarith [hθ_lo_gt, hpi_pos], by linarith [hθ_lo_lt, hpi_pos]⟩
    have hu_Icc : u ∈ Set.Icc 0 (Real.pi / 2) := ⟨hu_nonneg, hu.2⟩
    have hpi2_Icc : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
    have hsig_lo : 2 * Real.pi * (111 + f6IsoEps) / 112 ≤ frame6Sigma1 u := by
      rw [← hSig1_θlo]
      exact hSig1MonoOn hθlo_Icc hu_Icc hu.1
    have hsig_hi : frame6Sigma1 u ≤ 2 * Real.pi := by
      have hle := hSig1MonoOn hu_Icc hpi2_Icc hu.2
      rw [hSig1Mono.2.1] at hle
      linarith [hle, hDelta1_pos]
    exact hBInit_left (frame6Sigma1 u) ⟨hsig_lo, hsig_hi⟩

  have hBSum_at_pi2 :
      B_sum.curve (Real.pi / 2) =
        BraidClosure.mkR3 (192 / 256) (1 / 16 - (3 / 4) * frame6Delta2) (84 / 256) := by
    have hmem : Real.pi / 2 ∈ Set.Icc θ_lo (Real.pi / 2) :=
      ⟨by linarith [hθ_lo_lt, hpi_pos], le_rfl⟩
    rw [hBSum_p1 (Real.pi / 2) hmem, hSig1Mono.2.1]
    refine congr_arg (fun y => BraidClosure.mkR3 (192 / 256) y (84 / 256)) ?_
    have hsub : 1 / 16 + 7 * (2 * Real.pi - frame6Delta1 - 2 * Real.pi) / (8 * Real.pi) =
        1 / 16 - 7 * frame6Delta1 / (8 * Real.pi) := by ring
    rw [hsub, hDelta_rel]

  
  have hBSum_p2 : ∀ u ∈ Set.Icc (Real.pi / 2) (5 * Real.pi / 8),
      B_sum.curve u =
        BraidClosure.mkR3 (192 / 256)
          (1 / 16 + (3 / 4) * frame6Delta2 * (-1 + frame6UTurnG (u - Real.pi / 2))) (84 / 256) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [hBSum_at_pi2, sub_self, hUTurnG_0]
      exact congr_arg (fun y => BraidClosure.mkR3 (192 / 256) y (84 / 256)) (by ring)
    · have hu_nonneg : 0 ≤ u := by linarith [hu.1, hpi_pos]
      have hu_lt_2pi : u < 2 * Real.pi := by linarith [hu.2, hpi_pos]
      have hfl0 : Int.floor (u / (2 * Real.pi)) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simp [div_nonneg hu_nonneg h2pi_pos.le],
               by simp [(div_lt_one h2pi_pos).mpr hu_lt_2pi]⟩
      have hu_le_pi : u ≤ Real.pi := by linarith [hu.2, hpi_pos]
      rw [hBSum]
      unfold frame6BSumCurve
      dsimp only []
      rw [hfl0]
      simp only [Int.cast_zero, mul_zero, sub_zero, if_neg (not_le.mpr hgt), if_pos hu_le_pi]
      exact hBeta_arm1 u hu

  
  have hBSum_col1 : ∀ u ∈ Set.Icc θ_lo (5 * Real.pi / 8),
      (B_sum.curve u) 0 = 192 / 256 ∧
      12 / 256 < b₁ u ∧ b₁ u < 16 / 256 ∧
      (B_sum.curve u) 2 = 84 / 256 ∧
      0 < deriv b₁ u := by
    have hθlo_lt_pi2 : θ_lo < Real.pi / 2 := by linarith [hθ_lo_lt, hpi_pos]
    have hpi2_lt_5pi8 : Real.pi / 2 < 5 * Real.pi / 8 := by linarith [hpi_pos]
    have hb1_deriv_pos : ∀ u ∈ Set.Icc θ_lo (5 * Real.pi / 8), 0 < deriv b₁ u := by
      intro u hu
      rcases le_or_gt u (Real.pi / 2) with hle | hgt
      · have hu1 : u ∈ Set.Icc θ_lo (Real.pi / 2) := ⟨hu.1, hle⟩
        have hu0 : u ∈ Set.Icc 0 (Real.pi / 2) :=
          ⟨by linarith [hu.1, hθ_lo_gt, hpi_pos], hle⟩
        let g₁ : ℝ → ℝ := fun w => 1 / 16 + (7 / (8 * Real.pi)) * (frame6Sigma1 w - 2 * Real.pi)
        have heq1 : ∀ x ∈ Set.Icc θ_lo (Real.pi / 2), b₁ x = g₁ x := by
          intro x hx
          change (B_sum.curve x) 1 = g₁ x
          rw [hBSum_p1 x hx]
          change 1 / 16 + 7 * (frame6Sigma1 x - 2 * Real.pi) / (8 * Real.pi) = g₁ x
          dsimp [g₁]; ring
        have hd_g1 : HasDerivAt g₁ ((7 / (8 * Real.pi)) * deriv frame6Sigma1 u) u :=
          (((hDiffSig1 u hu0).hasDerivAt.sub_const (2 * Real.pi)).const_mul
            (7 / (8 * Real.pi))).const_add (1 / 16)
        rw [hDerivIcc b₁ g₁ hb₁_diff θ_lo (Real.pi / 2) u _ hθlo_lt_pi2 hu1 heq1 hd_g1]
        exact mul_pos (by positivity) (hSig1Mono.2.2 u hu0)
      · have hu2 : u ∈ Set.Icc (Real.pi / 2) (5 * Real.pi / 8) := ⟨le_of_lt hgt, hu.2⟩
        let g₂ : ℝ → ℝ := fun w =>
          1 / 16 + (3 / 4) * frame6Delta2 * (-1 + frame6UTurnG (w - Real.pi / 2))
        have heq2 : ∀ x ∈ Set.Icc (Real.pi / 2) (5 * Real.pi / 8), b₁ x = g₂ x := by
          intro x hx
          change (B_sum.curve x) 1 = g₂ x
          rw [hBSum_p2 x hx]; rfl
        have hd_sub : HasDerivAt (fun w : ℝ => w - Real.pi / 2) 1 u :=
          (hasDerivAt_id u).sub_const (Real.pi / 2)
        have hd_G : HasDerivAt (frame6UTurnG ∘ fun w : ℝ => w - Real.pi / 2)
            (f_G (u - Real.pi / 2) * 1) u :=
          HasDerivAt.comp u (hUTurnG_deriv (u - Real.pi / 2)) hd_sub
        have hd_G' : HasDerivAt (fun w : ℝ => frame6UTurnG (w - Real.pi / 2))
            (f_G (u - Real.pi / 2) * 1) u := hd_G
        have hd_g2 : HasDerivAt g₂ ((3 / 4) * frame6Delta2 * (f_G (u - Real.pi / 2) * 1)) u :=
          ((hd_G'.const_add (-1)).const_mul ((3 / 4) * frame6Delta2)).const_add (1 / 16)
        rw [hDerivIcc b₁ g₂ hb₁_diff (Real.pi / 2) (5 * Real.pi / 8) u _ hpi2_lt_5pi8 hu2 heq2 hd_g2]
        have hf_pos : 0 < f_G (u - Real.pi / 2) := by
          have hb := (hfG_left_bounds (u - Real.pi / 2) ⟨by linarith [hu2.1], by linarith [hu2.2]⟩).1
          linarith only [hb]
        positivity
    have hb1_mono : MonotoneOn b₁ (Set.Icc θ_lo (5 * Real.pi / 8)) :=
      (strictMonoOn_of_deriv_pos (convex_Icc θ_lo (5 * Real.pi / 8)) hb₁_cont.continuousOn
        (fun x hx => hb1_deriv_pos x (interior_subset hx))).monotoneOn
    have hb1_lo : 12 / 256 < b₁ θ_lo := by
      change 12 / 256 < (B_sum.curve θ_lo) 1
      rw [hBSum_p1 θ_lo ⟨le_rfl, le_of_lt hθlo_lt_pi2⟩, hSig1_θlo]
      change (12 / 256 : ℝ) <
        1 / 16 + 7 * (2 * Real.pi * (111 + f6IsoEps) / 112 - 2 * Real.pi) / (8 * Real.pi)
      have hval : 1 / 16 + 7 * (2 * Real.pi * (111 + f6IsoEps) / 112 - 2 * Real.pi) / (8 * Real.pi) =
          (12 + 4 * f6IsoEps) / 256 := by
        field_simp [hpi_ne]; ring
      rw [hval, hEps_eq]; norm_num
    have hb1_hi : b₁ (5 * Real.pi / 8) < 16 / 256 := by
      change (B_sum.curve (5 * Real.pi / 8)) 1 < 16 / 256
      rw [hBSum_p2 (5 * Real.pi / 8) ⟨le_of_lt hpi2_lt_5pi8, le_rfl⟩]
      change 1 / 16 + (3 / 4) * frame6Delta2 * (-1 + frame6UTurnG (5 * Real.pi / 8 - Real.pi / 2)) <
        16 / 256
      have harg : (5 * Real.pi / 8 : ℝ) - Real.pi / 2 = Real.pi / 8 := by ring
      rw [harg]
      have hneg_t : (3 / 4) * frame6Delta2 * (-1 + frame6UTurnG (Real.pi / 8)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith only [hUTurnG_pi8_lt1])
      linarith only [hneg_t]
    have h_end_lo : θ_lo ∈ Set.Icc θ_lo (5 * Real.pi / 8) :=
      ⟨le_rfl, le_of_lt (lt_trans hθlo_lt_pi2 hpi2_lt_5pi8)⟩
    have h_end_hi : 5 * Real.pi / 8 ∈ Set.Icc θ_lo (5 * Real.pi / 8) :=
      ⟨le_of_lt (lt_trans hθlo_lt_pi2 hpi2_lt_5pi8), le_rfl⟩
    intro u hu
    have hxz : (B_sum.curve u) 0 = 192 / 256 ∧ (B_sum.curve u) 2 = 84 / 256 := by
      rcases le_or_gt u (Real.pi / 2) with hle | hgt
      · rw [hBSum_p1 u ⟨hu.1, hle⟩]; exact ⟨rfl, rfl⟩
      · rw [hBSum_p2 u ⟨le_of_lt hgt, hu.2⟩]; exact ⟨rfl, rfl⟩
    exact ⟨hxz.1, lt_of_lt_of_le hb1_lo (hb1_mono h_end_lo hu hu.1),
      lt_of_le_of_lt (hb1_mono hu h_end_hi hu.2) hb1_hi, hxz.2, hb1_deriv_pos u hu⟩

  
  have hBSum_p4 : ∀ u ∈ Set.Icc (2 * Real.pi) (2 * Real.pi + u_hi),
      B_sum.curve u =
        BraidClosure.mkR3 (192 / 256)
          (1 / 16 + 7 * frame6Sigma1 (u - 2 * Real.pi) / (8 * Real.pi)) (84 / 256) := by
    intro u hu
    let v : ℝ := u - 2 * Real.pi
    have hv_lo : 0 ≤ v := by dsimp [v]; linarith [hu.1]
    have hv_hi : v ≤ u_hi := by dsimp [v]; linarith [hu.2]
    have hv_le_pi2 : v ≤ Real.pi / 2 := by linarith [hv_hi, hu_hi_lt, hpi_pos]
    have hv_lt_2pi : v < 2 * Real.pi := by linarith [hv_le_pi2, hpi_pos]
    have hu_eq : u = v + 2 * Real.pi := by dsimp [v]; ring
    conv_lhs => rw [hu_eq, B_sum.periodic v]
    have hfl0 : Int.floor (v / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [div_nonneg hv_lo h2pi_pos.le],
             by simp [(div_lt_one h2pi_pos).mpr hv_lt_2pi]⟩
    rw [hBSum]
    unfold frame6BSumCurve
    dsimp only []
    rw [hfl0]
    simp only [Int.cast_zero, mul_zero, sub_zero, if_pos hv_le_pi2]
    have h0_Icc : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
    have hv_Icc : v ∈ Set.Icc 0 (Real.pi / 2) := ⟨hv_lo, hv_le_pi2⟩
    have huhi_Icc : u_hi ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨by linarith [hu_hi_gt, hpi_pos], by linarith [hu_hi_lt, hpi_pos]⟩
    have hsig_lo : 0 ≤ frame6Sigma1 v := by
      have hle := hSig1MonoOn h0_Icc hv_Icc hv_lo
      rw [hSig1Mono.1] at hle
      linarith [hle, hDelta1_pos]
    have hsig_hi : frame6Sigma1 v ≤ 2 * Real.pi * (1 - f6IsoEps) / 112 := by
      rw [← hSig1_uhi]
      exact hSig1MonoOn hv_Icc huhi_Icc hv_hi
    exact hBInit_right (frame6Sigma1 v) ⟨hsig_lo, hsig_hi⟩

  have hBSum_at_2pi :
      B_sum.curve (2 * Real.pi) =
        BraidClosure.mkR3 (192 / 256) (1 / 16 + (3 / 4) * frame6Delta2) (84 / 256) := by
    have hmem : 2 * Real.pi ∈ Set.Icc (2 * Real.pi) (2 * Real.pi + u_hi) :=
      ⟨le_rfl, by linarith [hu_hi_gt, hpi_pos]⟩
    rw [hBSum_p4 (2 * Real.pi) hmem, sub_self, hSig1Mono.1, hDelta_rel]

  
  have hBSum_p3 : ∀ u ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi),
      B_sum.curve u =
        BraidClosure.mkR3 (192 / 256)
          (1 / 16 + (3 / 4) * frame6Delta2 * (1 - frame6UTurnG (u - 3 * Real.pi / 2))) (84 / 256) := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · have harg : 2 * Real.pi - 3 * Real.pi / 2 = Real.pi / 2 := by ring
      rw [hBSum_at_2pi, harg, hUTurnG_pi2]
      exact congr_arg (fun y => BraidClosure.mkR3 (192 / 256) y (84 / 256)) (by ring)
    · have hu_nonneg : 0 ≤ u := by linarith [hu.1, hpi_pos]
      have hfl0 : Int.floor (u / (2 * Real.pi)) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simp [div_nonneg hu_nonneg h2pi_pos.le],
               by simp [(div_lt_one h2pi_pos).mpr hlt]⟩
      have hnot1 : ¬ (u ≤ Real.pi / 2) := by linarith [hu.1, hpi_pos]
      have hnot2 : ¬ (u ≤ Real.pi) := by linarith [hu.1, hpi_pos]
      have hnot3 : ¬ (u ≤ 3 * Real.pi / 2) := by linarith [hu.1, hpi_pos]
      rw [hBSum]
      unfold frame6BSumCurve
      dsimp only []
      rw [hfl0]
      simp only [Int.cast_zero, mul_zero, sub_zero, if_neg hnot1, if_neg hnot2, if_neg hnot3]
      exact hBeta_arm2 u hu

  
  have hBSum_col2 : ∀ u ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi + u_hi),
      (B_sum.curve u) 0 = 192 / 256 ∧
      16 / 256 < b₁ u ∧ b₁ u < 20 / 256 ∧
      (B_sum.curve u) 2 = 84 / 256 ∧
      0 < deriv b₁ u := by
    have h15_lt_2pi : 15 * Real.pi / 8 < 2 * Real.pi := by linarith [hpi_pos]
    have h2pi_lt_end : 2 * Real.pi < 2 * Real.pi + u_hi := by linarith [hu_hi_gt, hpi_pos]
    have hb1_deriv_pos2 : ∀ u ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi + u_hi), 0 < deriv b₁ u := by
      intro u hu
      rcases le_or_gt u (2 * Real.pi) with hle | hgt
      · have hu3 : u ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi) := ⟨hu.1, hle⟩
        let g₃ : ℝ → ℝ := fun w =>
          1 / 16 + (3 / 4) * frame6Delta2 * (1 - frame6UTurnG (w - 3 * Real.pi / 2))
        have heq3 : ∀ x ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi), b₁ x = g₃ x := by
          intro x hx
          change (B_sum.curve x) 1 = g₃ x
          rw [hBSum_p3 x hx]; rfl
        have hd_sub3 : HasDerivAt (fun w : ℝ => w - 3 * Real.pi / 2) 1 u :=
          (hasDerivAt_id u).sub_const (3 * Real.pi / 2)
        have hd_G3 : HasDerivAt (frame6UTurnG ∘ fun w : ℝ => w - 3 * Real.pi / 2)
            (f_G (u - 3 * Real.pi / 2) * 1) u :=
          HasDerivAt.comp u (hUTurnG_deriv (u - 3 * Real.pi / 2)) hd_sub3
        have hd_G3' : HasDerivAt (fun w : ℝ => frame6UTurnG (w - 3 * Real.pi / 2))
            (f_G (u - 3 * Real.pi / 2) * 1) u := hd_G3
        have hd_g3 : HasDerivAt g₃
            ((3 / 4) * frame6Delta2 * (0 - f_G (u - 3 * Real.pi / 2) * 1)) u :=
          (((hasDerivAt_const u (1 : ℝ)).sub hd_G3').const_mul
            ((3 / 4) * frame6Delta2)).const_add (1 / 16)
        rw [hDerivIcc b₁ g₃ hb₁_diff (15 * Real.pi / 8) (2 * Real.pi) u _ h15_lt_2pi hu3 heq3 hd_g3]
        have hf_neg : f_G (u - 3 * Real.pi / 2) < 0 :=
          hfG_right_neg (u - 3 * Real.pi / 2) ⟨by linarith [hu3.1], by linarith [hu3.2]⟩
        exact mul_pos (by positivity) (by linarith only [hf_neg])
      · have hu4 : u ∈ Set.Icc (2 * Real.pi) (2 * Real.pi + u_hi) := ⟨le_of_lt hgt, hu.2⟩
        have hv0 : u - 2 * Real.pi ∈ Set.Icc 0 (Real.pi / 2) :=
          ⟨by linarith [hu4.1], by linarith [hu4.2, hu_hi_lt, hpi_pos]⟩
        let g₄ : ℝ → ℝ := fun w => 1 / 16 + (7 / (8 * Real.pi)) * frame6Sigma1 (w - 2 * Real.pi)
        have heq4 : ∀ x ∈ Set.Icc (2 * Real.pi) (2 * Real.pi + u_hi), b₁ x = g₄ x := by
          intro x hx
          change (B_sum.curve x) 1 = g₄ x
          rw [hBSum_p4 x hx]
          change 1 / 16 + 7 * frame6Sigma1 (x - 2 * Real.pi) / (8 * Real.pi) = g₄ x
          dsimp [g₄]; ring
        have hd_sub4 : HasDerivAt (fun w : ℝ => w - 2 * Real.pi) 1 u :=
          (hasDerivAt_id u).sub_const (2 * Real.pi)
        have hd_sig4 : HasDerivAt (fun w : ℝ => frame6Sigma1 (w - 2 * Real.pi))
            (deriv frame6Sigma1 (u - 2 * Real.pi) * 1) u :=
          (hDiffSig1 (u - 2 * Real.pi) hv0).hasDerivAt.comp u hd_sub4
        have hd_g4 : HasDerivAt g₄
            ((7 / (8 * Real.pi)) * (deriv frame6Sigma1 (u - 2 * Real.pi) * 1)) u :=
          (hd_sig4.const_mul (7 / (8 * Real.pi))).const_add (1 / 16)
        rw [hDerivIcc b₁ g₄ hb₁_diff (2 * Real.pi) (2 * Real.pi + u_hi) u _ h2pi_lt_end hu4 heq4 hd_g4]
        have hpos := hSig1Mono.2.2 (u - 2 * Real.pi) hv0
        positivity
    have hb1_mono2 : MonotoneOn b₁ (Set.Icc (15 * Real.pi / 8) (2 * Real.pi + u_hi)) :=
      (strictMonoOn_of_deriv_pos (convex_Icc (15 * Real.pi / 8) (2 * Real.pi + u_hi))
        hb₁_cont.continuousOn (fun x hx => hb1_deriv_pos2 x (interior_subset hx))).monotoneOn
    have hb1_lo2 : 16 / 256 < b₁ (15 * Real.pi / 8) := by
      change 16 / 256 < (B_sum.curve (15 * Real.pi / 8)) 1
      rw [hBSum_p3 (15 * Real.pi / 8) ⟨le_rfl, le_of_lt h15_lt_2pi⟩]
      change (16 / 256 : ℝ) <
        1 / 16 + (3 / 4) * frame6Delta2 * (1 - frame6UTurnG (15 * Real.pi / 8 - 3 * Real.pi / 2))
      have harg : (15 * Real.pi / 8 : ℝ) - 3 * Real.pi / 2 = 3 * Real.pi / 8 := by ring
      rw [harg]
      have hpos_t : 0 < (3 / 4) * frame6Delta2 * (1 - frame6UTurnG (3 * Real.pi / 8)) :=
        mul_pos (by positivity) (by linarith only [hUTurnG_3pi8_lt1])
      linarith only [hpos_t]
    have hb1_hi2 : b₁ (2 * Real.pi + u_hi) < 20 / 256 := by
      change (B_sum.curve (2 * Real.pi + u_hi)) 1 < 20 / 256
      rw [hBSum_p4 (2 * Real.pi + u_hi) ⟨le_of_lt h2pi_lt_end, le_rfl⟩]
      change 1 / 16 + 7 * frame6Sigma1 (2 * Real.pi + u_hi - 2 * Real.pi) / (8 * Real.pi) < 20 / 256
      have harg : 2 * Real.pi + u_hi - 2 * Real.pi = u_hi := by ring
      rw [harg, hSig1_uhi]
      have hval : 1 / 16 + 7 * (2 * Real.pi * (1 - f6IsoEps) / 112) / (8 * Real.pi) =
          (20 - 4 * f6IsoEps) / 256 := by
        field_simp [hpi_ne]; ring
      rw [hval, hEps_eq]; norm_num
    have h_end_lo2 : 15 * Real.pi / 8 ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi + u_hi) :=
      ⟨le_rfl, le_of_lt (lt_trans h15_lt_2pi h2pi_lt_end)⟩
    have h_end_hi2 : 2 * Real.pi + u_hi ∈ Set.Icc (15 * Real.pi / 8) (2 * Real.pi + u_hi) :=
      ⟨le_of_lt (lt_trans h15_lt_2pi h2pi_lt_end), le_rfl⟩
    intro u hu
    have hxz : (B_sum.curve u) 0 = 192 / 256 ∧ (B_sum.curve u) 2 = 84 / 256 := by
      rcases le_or_gt u (2 * Real.pi) with hle | hgt
      · rw [hBSum_p3 u ⟨hu.1, hle⟩]; exact ⟨rfl, rfl⟩
      · rw [hBSum_p4 u ⟨le_of_lt hgt, hu.2⟩]; exact ⟨rfl, rfl⟩
    exact ⟨hxz.1, lt_of_lt_of_le hb1_lo2 (hb1_mono2 h_end_lo2 hu hu.1),
      lt_of_le_of_lt (hb1_mono2 hu h_end_hi2 hu.2) hb1_hi2, hxz.2, hb1_deriv_pos2 u hu⟩

  
  let θOfS : ℝ → ℝ := fun s => 2 * Real.pi * s / 131
  have hAlpha_θOfS : ∀ s : ℝ, f6IsoAlpha (θOfS s) = f6IsoAlphaSp s := by
    intro s
    unfold f6IsoAlpha
    dsimp [θOfS]
    have harg : 131 * (2 * Real.pi * s / 131) / (2 * Real.pi) = s := by
      field_simp [hpi_ne]
    rw [harg]
  have hAlpha_smooth : ContDiff ℝ (⊤ : ℕ∞) f6IsoAlpha := by
    unfold f6IsoAlpha
    exact hAlphaDiff.comp ((contDiff_const.mul contDiff_id).div_const (2 * Real.pi))
  have hAlphaSp_diff : Differentiable ℝ f6IsoAlphaSp := hAlphaDiff.differentiable (by simp)

  let k₁ : ℝ → ℝ := fun s => inscribedProjR3 1 (K_poly.curve (θOfS s))
  have hk₁_smooth : ContDiff ℝ (⊤ : ℕ∞) k₁ :=
    (inscribedProjR3 1).contDiff.comp
      (K_poly.smooth.comp ((contDiff_const.mul contDiff_id).div_const 131))
  have hk₁_diff : Differentiable ℝ k₁ := hk₁_smooth.differentiable (by simp)
  have hk₁_deriv :
      ∀ s ∈ Set.Icc (93 + f6IsoEps) (94 - f6IsoEps) ∪ Set.Icc (113 + f6IsoEps) (114 - f6IsoEps),
        deriv k₁ s = 3 / 256 := by
    intro s hs
    rcases hs with hs1 | hs2
    · have hab : 93 + f6IsoEps < 94 - f6IsoEps := by rw [hEps_eq]; norm_num
      let g_k1 : ℝ → ℝ := fun w => (3 / 256) * w + (12 - 3 * 93) / 256
      have heq : ∀ x ∈ Set.Icc (93 + f6IsoEps) (94 - f6IsoEps), k₁ x = g_k1 x := by
        intro x hx
        change (K_poly.curve (2 * Real.pi * x / 131)) 1 = g_k1 x
        rw [hKPoly_col1 x hx]
        change (12 + 3 * (x - 93)) / 256 = g_k1 x
        dsimp [g_k1]; ring
      have hd : HasDerivAt g_k1 ((3 / 256 : ℝ) * 1) s :=
        ((hasDerivAt_id s).const_mul (3 / 256)).add_const _
      rw [hDerivIcc k₁ g_k1 hk₁_diff _ _ s _ hab hs1 heq hd]
      ring
    · have hab : 113 + f6IsoEps < 114 - f6IsoEps := by rw [hEps_eq]; norm_num
      let g_k2 : ℝ → ℝ := fun w => (3 / 256) * w + (17 - 3 * 113) / 256
      have heq : ∀ x ∈ Set.Icc (113 + f6IsoEps) (114 - f6IsoEps), k₁ x = g_k2 x := by
        intro x hx
        change (K_poly.curve (2 * Real.pi * x / 131)) 1 = g_k2 x
        rw [hKPoly_col2 x hx]
        change (17 + 3 * (x - 113)) / 256 = g_k2 x
        dsimp [g_k2]; ring
      have hd : HasDerivAt g_k2 ((3 / 256 : ℝ) * 1) s :=
        ((hasDerivAt_id s).const_mul (3 / 256)).add_const _
      rw [hDerivIcc k₁ g_k2 hk₁_diff _ _ s _ hab hs2 heq hd]
      ring

  intro t _ht
  let lam : ℝ := symmStep t
  have hlam : 0 ≤ lam ∧ lam ≤ 1 := hSymm_bounds t
  let F : ℝ → R3 := f6IsoFamily B_sum K_poly t
  let G : ℝ → R3 := fun s => F (θOfS s)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun θ => (1 - symmStep t) • B_sum.curve (f6IsoAlpha θ) + (symmStep t) • K_poly.curve θ)
    exact ((B_sum.smooth.comp hAlpha_smooth).const_smul (1 - symmStep t)).add
      (K_poly.smooth.const_smul (symmStep t))
  have hG_eq : ∀ s : ℝ, G s = (1 - lam) • B_sum.curve (f6IsoAlphaSp s) + lam • K_poly.curve (θOfS s) := by
    intro s
    dsimp [G, F, f6IsoFamily, lam]
    rw [hAlpha_θOfS s]

  let y_G : ℝ → ℝ := fun s => (G s) 1
  have hyG_eq : ∀ s : ℝ, y_G s = (1 - lam) * b₁ (f6IsoAlphaSp s) + lam * k₁ s := by
    intro s
    dsimp [y_G]
    rw [hG_eq s]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rfl
  have hyG_cont : Continuous y_G := by
    rw [funext hyG_eq]
    exact ((continuous_const.mul (hb₁_cont.comp hAlphaDiff.continuous)).add
      (continuous_const.mul hk₁_smooth.continuous))
  have hyG_deriv_pos :
      ∀ s ∈ Set.Icc (93 + f6IsoEps) (94 - f6IsoEps) ∪ Set.Icc (113 + f6IsoEps) (114 - f6IsoEps),
        0 < deriv y_G s := by
    intro s hs
    have hdb1_pos : 0 < deriv b₁ (f6IsoAlphaSp s) := by
      rcases hs with hs1 | hs2
      · exact (hBSum_col1 (f6IsoAlphaSp s) (hAlpha_map1 s hs1)).2.2.2.2
      · exact (hBSum_col2 (f6IsoAlphaSp s) (hAlpha_map2 s hs2)).2.2.2.2
    have hdα_pos : 0 < deriv f6IsoAlphaSp s := hAlphaDerivPos s
    have hdk1 : deriv k₁ s = 3 / 256 := hk₁_deriv s hs
    have hd_comp : HasDerivAt (fun u => b₁ (f6IsoAlphaSp u))
        (deriv b₁ (f6IsoAlphaSp s) * deriv f6IsoAlphaSp s) s :=
      (hb₁_diff (f6IsoAlphaSp s)).hasDerivAt.comp s (hAlphaSp_diff s).hasDerivAt
    have hd_yG : HasDerivAt y_G
        ((1 - lam) * (deriv b₁ (f6IsoAlphaSp s) * deriv f6IsoAlphaSp s) + lam * deriv k₁ s) s := by
      rw [funext hyG_eq]
      exact (hd_comp.const_mul (1 - lam)).add ((hk₁_diff s).hasDerivAt.const_mul lam)
    rw [hd_yG.deriv, hdk1]
    have hprod_pos : 0 < deriv b₁ (f6IsoAlphaSp s) * deriv f6IsoAlphaSp s :=
      mul_pos hdb1_pos hdα_pos
    rcases le_or_gt lam (1 / 2) with hle | hgt
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (by linarith only [hle]) hprod_pos)
        (mul_nonneg hlam.1 (by norm_num))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith only [hlam.2]) hprod_pos.le)
        (mul_pos (by linarith only [hgt]) (by norm_num))

  have hMonoY1 : StrictMonoOn y_G (Set.Icc (93 + f6IsoEps) (94 - f6IsoEps)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hyG_cont.continuousOn
      (fun s hs => hyG_deriv_pos s (Or.inl (interior_subset hs)))
  have hMonoY2 : StrictMonoOn y_G (Set.Icc (113 + f6IsoEps) (114 - f6IsoEps)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hyG_cont.continuousOn
      (fun s hs => hyG_deriv_pos s (Or.inr (interior_subset hs)))

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    intro s hs hderiv0
    have hF_diff : DifferentiableAt ℝ F (θOfS s) :=
      hF_smooth.differentiable (by simp) (θOfS s)
    have hd_f1 : HasDerivAt (fun θ => inscribedProjR3 1 (F θ))
        (inscribedProjR3 1 (deriv F (θOfS s))) (θOfS s) :=
      (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt (θOfS s) hF_diff.hasDerivAt
    have hd_θ : HasDerivAt θOfS (2 * Real.pi * 1 / 131) s :=
      ((hasDerivAt_id s).const_mul (2 * Real.pi)).div_const 131
    have hd_yG : HasDerivAt y_G
        (inscribedProjR3 1 (deriv F (θOfS s)) * (2 * Real.pi * 1 / 131)) s :=
      hd_f1.comp s hd_θ
    have hzero : deriv y_G s = 0 := by
      rw [hd_yG.deriv]
      change inscribedProjR3 1 (deriv (f6IsoFamily B_sum K_poly t) (2 * Real.pi * s / 131)) *
          (2 * Real.pi * 1 / 131) = 0
      rw [hderiv0, map_zero, zero_mul]
    linarith only [hyG_deriv_pos s hs, hzero]
  · 
    intro s₁ hs₁ s₂ hs₂ heq
    exact hMonoY1.injOn hs₁ hs₂ (congr_arg (fun v : R3 => v 1) heq)
  · 
    intro s₁ hs₁ s₂ hs₂ heq
    exact hMonoY2.injOn hs₁ hs₂ (congr_arg (fun v : R3 => v 1) heq)
  · 
    intro s hs
    dsimp only []
    change (G s) 0 = 192 / 256 ∧ 12 / 256 < (G s) 1 ∧ (G s) 1 < 16 / 256 ∧ (G s) 2 = 84 / 256
    obtain ⟨hBx, hBy1, hBy2, hBz, _⟩ := hBSum_col1 (f6IsoAlphaSp s) (hAlpha_map1 s hs)
    have hK := hKPoly_col1 s hs
    rw [hG_eq s]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hBx, hBz, hK]
    change (1 - lam) * (192 / 256) + lam * (192 / 256) = 192 / 256 ∧
      12 / 256 < (1 - lam) * b₁ (f6IsoAlphaSp s) + lam * ((12 + 3 * (s - 93)) / 256) ∧
      (1 - lam) * b₁ (f6IsoAlphaSp s) + lam * ((12 + 3 * (s - 93)) / 256) < 16 / 256 ∧
      (1 - lam) * (84 / 256) + lam * (84 / 256) = 84 / 256
    have hs_lo : (93 : ℝ) + 1 / 4096 ≤ s := by rw [← hEps_eq]; exact hs.1
    have hs_hi : s ≤ (94 : ℝ) - 1 / 4096 := by rw [← hEps_eq]; exact hs.2
    have hKy1 : 12 / 256 < (12 + 3 * (s - 93)) / 256 := by linarith only [hs_lo]
    have hKy2 : (12 + 3 * (s - 93)) / 256 < 16 / 256 := by linarith only [hs_hi]
    have hconv := hConvIoo lam (12 / 256) (16 / 256)
      (b₁ (f6IsoAlphaSp s)) ((12 + 3 * (s - 93)) / 256)
      hlam.1 hlam.2 hBy1 hBy2 hKy1 hKy2
    exact ⟨by ring, hconv.1, hconv.2, by ring⟩
  · 
    intro s hs
    dsimp only []
    change (G s) 0 = 192 / 256 ∧ 16 / 256 < (G s) 1 ∧ (G s) 1 < 20 / 256 ∧ (G s) 2 = 84 / 256
    obtain ⟨hBx, hBy1, hBy2, hBz, _⟩ := hBSum_col2 (f6IsoAlphaSp s) (hAlpha_map2 s hs)
    have hK := hKPoly_col2 s hs
    rw [hG_eq s]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hBx, hBz, hK]
    change (1 - lam) * (192 / 256) + lam * (192 / 256) = 192 / 256 ∧
      16 / 256 < (1 - lam) * b₁ (f6IsoAlphaSp s) + lam * ((17 + 3 * (s - 113)) / 256) ∧
      (1 - lam) * b₁ (f6IsoAlphaSp s) + lam * ((17 + 3 * (s - 113)) / 256) < 20 / 256 ∧
      (1 - lam) * (84 / 256) + lam * (84 / 256) = 84 / 256
    have hs_lo : (113 : ℝ) + 1 / 4096 ≤ s := by rw [← hEps_eq]; exact hs.1
    have hs_hi : s ≤ (114 : ℝ) - 1 / 4096 := by rw [← hEps_eq]; exact hs.2
    have hKy1 : 16 / 256 < (17 + 3 * (s - 113)) / 256 := by linarith only [hs_lo]
    have hKy2 : (17 + 3 * (s - 113)) / 256 < 20 / 256 := by linarith only [hs_hi]
    have hconv := hConvIoo lam (16 / 256) (20 / 256)
      (b₁ (f6IsoAlphaSp s)) ((17 + 3 * (s - 113)) / 256)
      hlam.1 hlam.2 hBy1 hBy2 hKy1 hKy2
    exact ⟨by ring, hconv.1, hconv.2, by ring⟩

