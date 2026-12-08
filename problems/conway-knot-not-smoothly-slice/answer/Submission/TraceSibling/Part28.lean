import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part27

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem frame10_gauss_linking_zero (B₁₀ G₁₀ : Knot)
    (hChk10 : IsFrame10Checkpoint B₁₀ G₁₀) :
    gaussLinking G₁₀.curve B₁₀.curve = 0 :=
by
  
  have hSmoothTrans : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((hSmoothTrans.add contDiff_const).sub
      (hSmoothTrans.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm0 : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
      sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm1 : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      sub_self, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hSymmSym : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    have h1 : 1 - (1 - x) = x := by ring
    rw [h1]
    ring
  have hSymmIcc : ∀ x : ℝ, symmStep x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold symmStep
    have h0a : 0 ≤ Real.smoothTransition x := Real.smoothTransition.nonneg x
    have h1a : Real.smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
    have h0b : 0 ≤ Real.smoothTransition (1 - x) := Real.smoothTransition.nonneg (1 - x)
    have h1b : Real.smoothTransition (1 - x) ≤ 1 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith

  
  
  
  have hGauss : RBGGaussHomotopyInv := by
    intro γ₁ γ₂ hγ₁ hPer₁ hγ₂ hPer₂ hDisj
    have hSwapInt : ∀ (a b c d : ℝ) (_ : a ≤ b) (_ : c ≤ d) (f : ℝ → ℝ → ℝ),
        Continuous (Function.uncurry f) →
        (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
      intro a b c d _ hcd f hf
      simp only [intervalIntegral.integral_of_le hcd]
      rw [MeasureTheory.intervalIntegral_integral_swap]
      rw [MeasureTheory.Measure.prod_restrict]
      have hComp : IsCompact (Set.uIcc a b ×ˢ Set.Icc c d) := isCompact_uIcc.prod isCompact_Icc
      have hIntOn : MeasureTheory.IntegrableOn (Function.uncurry f) (Set.uIcc a b ×ˢ Set.Icc c d) :=
        hf.continuousOn.integrableOn_compact hComp
      exact hIntOn.mono_set (Set.prod_mono Set.uIoc_subset_uIcc (fun _ hx => ⟨le_of_lt hx.1, hx.2⟩))
    have hPartials : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
        (∀ u θ : ℝ, f (u, θ + 2 * Real.pi) = f (u, θ)) →
        ∃ fu fs fsu : ℝ × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) fu ∧
          ContDiff ℝ (⊤ : ℕ∞) fs ∧
          Continuous fsu ∧
          (∀ u θ : ℝ, HasDerivAt (fun u' => f (u', θ)) (fu (u, θ)) u) ∧
          (∀ u θ : ℝ, HasDerivAt (fun θ' => f (u, θ')) (fs (u, θ)) θ) ∧
          (∀ u θ : ℝ, HasDerivAt (fun u' => fs (u', θ)) (fsu (u, θ)) u) ∧
          (∀ u θ : ℝ, HasDerivAt (fun θ' => fu (u, θ')) (fsu (u, θ)) θ) ∧
          (∀ u θ : ℝ, fu (u, θ + 2 * Real.pi) = fu (u, θ)) ∧
          (∀ u θ : ℝ, fs (u, θ + 2 * Real.pi) = fs (u, θ)) := by
      intro f hf hPer
      have hDir1 : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
          ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ g p (1, 0)) ∧
          (∀ u θ : ℝ, HasDerivAt (fun u' => g (u', θ)) (fderiv ℝ g (u, θ) (1, 0)) u) := by
        intro g hg
        have hg' : ContDiff ℝ ((⊤ : ℕ∞) + 1) g := by simpa using hg
        refine ⟨(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hg'.fderiv_right le_rfl), ?_⟩
        intro u θ
        have hgd : DifferentiableAt ℝ g (u, θ) := (hg.differentiable (by decide)).differentiableAt
        have hpair : HasDerivAt (fun u' : ℝ => (u', θ)) (1, 0) u :=
          (hasDerivAt_id u).prodMk (hasDerivAt_const u θ)
        exact hgd.hasFDerivAt.comp_hasDerivAt u hpair
      have hDir2 : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
          ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ g p (0, 1)) ∧
          (∀ u θ : ℝ, HasDerivAt (fun θ' => g (u, θ')) (fderiv ℝ g (u, θ) (0, 1)) θ) := by
        intro g hg
        have hg' : ContDiff ℝ ((⊤ : ℕ∞) + 1) g := by simpa using hg
        refine ⟨(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hg'.fderiv_right le_rfl), ?_⟩
        intro u θ
        have hgd : DifferentiableAt ℝ g (u, θ) := (hg.differentiable (by decide)).differentiableAt
        have hpair : HasDerivAt (fun θ' : ℝ => (u, θ')) (0, 1) θ :=
          (hasDerivAt_const θ u).prodMk (hasDerivAt_id θ)
        exact hgd.hasFDerivAt.comp_hasDerivAt θ hpair
      obtain ⟨hfu_sm, hfu_hd⟩ := hDir1 f hf
      obtain ⟨hfs_sm, hfs_hd⟩ := hDir2 f hf
      let fu : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p (1, 0)
      let fs : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p (0, 1)
      obtain ⟨hfsu_sm, hfsu_hd⟩ := hDir1 fs hfs_sm
      obtain ⟨hfus_sm, hfus_hd⟩ := hDir2 fu hfu_sm
      let fsu : ℝ × ℝ → ℝ := fun p => fderiv ℝ fs p (1, 0)
      have hClairaut : ∀ u θ : ℝ, fderiv ℝ fu (u, θ) (0, 1) = fsu (u, θ) := by
        intro u θ
        have hCLM1 : HasFDerivAt (fun p => fderiv ℝ f p (1, 0))
            ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) (u, θ))) (u, θ) := by
          have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (u, θ) := by
            have hf' : ContDiff ℝ ((⊤ : ℕ∞) + 1) f := by simpa using hf
            exact ((hf'.fderiv_right le_rfl).differentiable (by decide)).differentiableAt
          exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (u, θ) hf2.hasFDerivAt
        have hCLM2 : HasFDerivAt (fun p => fderiv ℝ f p (0, 1))
            ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) (u, θ))) (u, θ) := by
          have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (u, θ) := by
            have hf' : ContDiff ℝ ((⊤ : ℕ∞) + 1) f := by simpa using hf
            exact ((hf'.fderiv_right le_rfl).differentiable (by decide)).differentiableAt
          exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (u, θ) hf2.hasFDerivAt
        change fderiv ℝ (fun p => fderiv ℝ f p (1, 0)) (u, θ) (0, 1) =
          fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) (u, θ) (1, 0)
        rw [hCLM1.fderiv, hCLM2.fderiv]
        change fderiv ℝ (fderiv ℝ f) (u, θ) (0, 1) (1, 0) =
          fderiv ℝ (fderiv ℝ f) (u, θ) (1, 0) (0, 1)
        exact ((hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0))
      refine ⟨fu, fs, fsu, hfu_sm, hfs_sm, hfsu_sm.continuous, hfu_hd, hfs_hd, hfsu_hd, ?_, ?_, ?_⟩
      · intro u θ
        rw [← hClairaut u θ]
        exact hfus_hd u θ
      · intro u θ
        have h1 := (hfu_hd u (θ + 2 * Real.pi)).deriv
        have h2 := (hfu_hd u θ).deriv
        have hfn : (fun u' => f (u', θ + 2 * Real.pi)) = (fun u' => f (u', θ)) := by
          funext u'; exact hPer u' θ
        dsimp only [fu]
        rw [← h1, hfn, h2]
      · intro u θ
        have hshift : HasDerivAt (fun θ' => θ' + 2 * Real.pi) 1 θ :=
          (hasDerivAt_id θ).add_const (2 * Real.pi)
        have hcomp : HasDerivAt (fun θ' => f (u, θ' + 2 * Real.pi)) (fs (u, θ + 2 * Real.pi) * 1) θ :=
          HasDerivAt.comp θ (h₂ := fun y => f (u, y)) (hfs_hd u (θ + 2 * Real.pi)) hshift
        rw [mul_one] at hcomp
        have hfn : (fun θ' => f (u, θ' + 2 * Real.pi)) = (fun θ' => f (u, θ')) := by
          funext θ'; exact hPer u θ'
        rw [hfn] at hcomp
        exact hcomp.unique (hfs_hd u θ)

    let Γ₁ : ℝ × ℝ → R3 := fun p => γ₁ (symmStep p.1, p.2)
    let Γ₂ : ℝ × ℝ → R3 := fun p => γ₂ (symmStep p.1, p.2)
    have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁ :=
      hγ₁.comp ((hSymmSmooth.comp contDiff_fst).prodMk contDiff_snd)
    have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂ :=
      hγ₂.comp ((hSymmSmooth.comp contDiff_fst).prodMk contDiff_snd)
    have hΓ_ne : ∀ u s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) :=
      fun u s t => hDisj (symmStep u) (hSymmIcc u) s t

    obtain ⟨A0u, A0s, A0su, hA0u_sm, hA0s_sm, hA0su_c, hA0_u, hA0_s, hA0s_u, hA0u_s, hA0u_per, hA0s_per⟩ :=
      hPartials (fun p => Γ₁ p 0) ((inscribedProjR3 0).contDiff.comp hΓ₁_sm) (fun u s => congrArg (fun x : R3 => x 0) (hPer₁ (symmStep u) s))
    obtain ⟨A1u, A1s, A1su, hA1u_sm, hA1s_sm, hA1su_c, hA1_u, hA1_s, hA1s_u, hA1u_s, hA1u_per, hA1s_per⟩ :=
      hPartials (fun p => Γ₁ p 1) ((inscribedProjR3 1).contDiff.comp hΓ₁_sm) (fun u s => congrArg (fun x : R3 => x 1) (hPer₁ (symmStep u) s))
    obtain ⟨A2u, A2s, A2su, hA2u_sm, hA2s_sm, hA2su_c, hA2_u, hA2_s, hA2s_u, hA2u_s, hA2u_per, hA2s_per⟩ :=
      hPartials (fun p => Γ₁ p 2) ((inscribedProjR3 2).contDiff.comp hΓ₁_sm) (fun u s => congrArg (fun x : R3 => x 2) (hPer₁ (symmStep u) s))

    obtain ⟨B0u, B0t, B0tu, hB0u_sm, hB0t_sm, hB0tu_c, hB0_u, hB0_t, hB0t_u, hB0u_t, hB0u_per, hB0t_per⟩ :=
      hPartials (fun p => Γ₂ p 0) ((inscribedProjR3 0).contDiff.comp hΓ₂_sm) (fun u t => congrArg (fun x : R3 => x 0) (hPer₂ (symmStep u) t))
    obtain ⟨B1u, B1t, B1tu, hB1u_sm, hB1t_sm, hB1tu_c, hB1_u, hB1_t, hB1t_u, hB1u_t, hB1u_per, hB1t_per⟩ :=
      hPartials (fun p => Γ₂ p 1) ((inscribedProjR3 1).contDiff.comp hΓ₂_sm) (fun u t => congrArg (fun x : R3 => x 1) (hPer₂ (symmStep u) t))
    obtain ⟨B2u, B2t, B2tu, hB2u_sm, hB2t_sm, hB2tu_c, hB2_u, hB2_t, hB2t_u, hB2u_t, hB2u_per, hB2t_per⟩ :=
      hPartials (fun p => Γ₂ p 2) ((inscribedProjR3 2).contDiff.comp hΓ₂_sm) (fun u t => congrArg (fun x : R3 => x 2) (hPer₂ (symmStep u) t))

    let detS : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y z =>
      x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) -
      x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1) +
      x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)
    let dotS : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

    have hDetCont : ∀ {X : Type} [TopologicalSpace X]
        (a b c : X → ℝ × ℝ × ℝ), Continuous a → Continuous b → Continuous c →
        Continuous (fun x => detS (a x) (b x) (c x)) := by
      intro X _ a b c ha hb hc
      have ha0 := continuous_fst.comp ha
      have ha1 := (continuous_fst.comp continuous_snd).comp ha
      have ha2 := (continuous_snd.comp continuous_snd).comp ha
      have hb0 := continuous_fst.comp hb
      have hb1 := (continuous_fst.comp continuous_snd).comp hb
      have hb2 := (continuous_snd.comp continuous_snd).comp hb
      have hc0 := continuous_fst.comp hc
      have hc1 := (continuous_fst.comp continuous_snd).comp hc
      have hc2 := (continuous_snd.comp continuous_snd).comp hc
      exact ((ha0.mul ((hb1.mul hc2).sub (hb2.mul hc1))).sub
        (ha1.mul ((hb0.mul hc2).sub (hb2.mul hc0)))).add
        (ha2.mul ((hb0.mul hc1).sub (hb1.mul hc0)))
    have hDotCont : ∀ {X : Type} [TopologicalSpace X]
        (a b : X → ℝ × ℝ × ℝ), Continuous a → Continuous b →
        Continuous (fun x => dotS (a x) (b x)) := by
      intro X _ a b ha hb
      exact (((continuous_fst.comp ha).mul (continuous_fst.comp hb)).add
        (((continuous_fst.comp continuous_snd).comp ha).mul
          ((continuous_fst.comp continuous_snd).comp hb))).add
        (((continuous_snd.comp continuous_snd).comp ha).mul
          ((continuous_snd.comp continuous_snd).comp hb))

    let rVec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (Γ₁ (q.1, q.2.1) 0 - Γ₂ (q.1, q.2.2) 0,
       Γ₁ (q.1, q.2.1) 1 - Γ₂ (q.1, q.2.2) 1,
       Γ₁ (q.1, q.2.1) 2 - Γ₂ (q.1, q.2.2) 2)
    let v1Vec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (A0s (q.1, q.2.1), A1s (q.1, q.2.1), A2s (q.1, q.2.1))
    let v2Vec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (B0t (q.1, q.2.2), B1t (q.1, q.2.2), B2t (q.1, q.2.2))
    let wVec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (A0u (q.1, q.2.1) - B0u (q.1, q.2.2),
       A1u (q.1, q.2.1) - B1u (q.1, q.2.2),
       A2u (q.1, q.2.1) - B2u (q.1, q.2.2))
    let aSuVec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (A0su (q.1, q.2.1), A1su (q.1, q.2.1), A2su (q.1, q.2.1))
    let bTuVec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (B0tu (q.1, q.2.2), B1tu (q.1, q.2.2), B2tu (q.1, q.2.2))
    let negV2Vec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (-B0t (q.1, q.2.2), -B1t (q.1, q.2.2), -B2t (q.1, q.2.2))
    let negBTuVec : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
      (-B0tu (q.1, q.2.2), -B1tu (q.1, q.2.2), -B2tu (q.1, q.2.2))

    have hNormSq : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      intro x
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]

    let Qfn : ℝ × (ℝ × ℝ) → ℝ := fun q => dotS (rVec q) (rVec q)
    let Nfn : ℝ × (ℝ × ℝ) → ℝ := fun q => Real.sqrt (Qfn q)

    have hQ_eq : ∀ u s t : ℝ, Qfn (u, (s, t)) = ‖Γ₁ (u, s) - Γ₂ (u, t)‖ ^ 2 := by
      intro u s t
      rw [hNormSq]
      simp only [Qfn, dotS, rVec, PiLp.sub_apply]
      ring
    have hQ_pos : ∀ q : ℝ × (ℝ × ℝ), 0 < Qfn q := by
      intro ⟨u, s, t⟩
      rw [hQ_eq u s t]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hΓ_ne u s t)))
    have hN_pos : ∀ q : ℝ × (ℝ × ℝ), 0 < Nfn q :=
      fun q => Real.sqrt_pos.mpr (hQ_pos q)

    have hp12 : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hp13 : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)

    have hr_c : Continuous rVec := by
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
      · exact (((inscribedProjR3 0).continuous.comp (hΓ₁_sm.continuous.comp hp12)).sub
          ((inscribedProjR3 0).continuous.comp (hΓ₂_sm.continuous.comp hp13)))
      · exact (((inscribedProjR3 1).continuous.comp (hΓ₁_sm.continuous.comp hp12)).sub
          ((inscribedProjR3 1).continuous.comp (hΓ₂_sm.continuous.comp hp13)))
      · exact (((inscribedProjR3 2).continuous.comp (hΓ₁_sm.continuous.comp hp12)).sub
          ((inscribedProjR3 2).continuous.comp (hΓ₂_sm.continuous.comp hp13)))
    have hv1_c : Continuous v1Vec :=
      (hA0s_sm.continuous.comp hp12).prodMk
        ((hA1s_sm.continuous.comp hp12).prodMk (hA2s_sm.continuous.comp hp12))
    have hv2_c : Continuous v2Vec :=
      (hB0t_sm.continuous.comp hp13).prodMk
        ((hB1t_sm.continuous.comp hp13).prodMk (hB2t_sm.continuous.comp hp13))
    have hw_c : Continuous wVec :=
      ((hA0u_sm.continuous.comp hp12).sub (hB0u_sm.continuous.comp hp13)).prodMk
        (((hA1u_sm.continuous.comp hp12).sub (hB1u_sm.continuous.comp hp13)).prodMk
          ((hA2u_sm.continuous.comp hp12).sub (hB2u_sm.continuous.comp hp13)))
    have haSu_c : Continuous aSuVec :=
      (hA0su_c.comp hp12).prodMk ((hA1su_c.comp hp12).prodMk (hA2su_c.comp hp12))
    have hbTu_c : Continuous bTuVec :=
      (hB0tu_c.comp hp13).prodMk ((hB1tu_c.comp hp13).prodMk (hB2tu_c.comp hp13))
    have hnegV2_c : Continuous negV2Vec :=
      (hB0t_sm.continuous.comp hp13).neg.prodMk
        ((hB1t_sm.continuous.comp hp13).neg.prodMk (hB2t_sm.continuous.comp hp13).neg)
    have hnegBTu_c : Continuous negBTuVec :=
      (hB0tu_c.comp hp13).neg.prodMk
        ((hB1tu_c.comp hp13).neg.prodMk (hB2tu_c.comp hp13).neg)

    have hQ_c : Continuous Qfn := hDotCont rVec rVec hr_c hr_c
    have hN_c : Continuous Nfn := Real.continuous_sqrt.comp hQ_c

    let Kfn : ℝ × (ℝ × ℝ) → ℝ := fun q => detS (v1Vec q) (v2Vec q) (rVec q) / (Nfn q) ^ 3
    let Gfn : ℝ × (ℝ × ℝ) → ℝ := fun q => detS (wVec q) (v2Vec q) (rVec q) / (Nfn q) ^ 3
    let Hfn : ℝ × (ℝ × ℝ) → ℝ := fun q => detS (v1Vec q) (wVec q) (rVec q) / (Nfn q) ^ 3

    let Ku : ℝ × (ℝ × ℝ) → ℝ := fun q =>
      (Qfn q * (detS (aSuVec q) (v2Vec q) (rVec q) +
                detS (v1Vec q) (bTuVec q) (rVec q) +
                detS (v1Vec q) (v2Vec q) (wVec q)) -
        3 * dotS (rVec q) (wVec q) * detS (v1Vec q) (v2Vec q) (rVec q)) / (Nfn q) ^ 5
    let Gs : ℝ × (ℝ × ℝ) → ℝ := fun q =>
      (Qfn q * (detS (aSuVec q) (v2Vec q) (rVec q) +
                detS (wVec q) (v2Vec q) (v1Vec q)) -
        3 * dotS (rVec q) (v1Vec q) * detS (wVec q) (v2Vec q) (rVec q)) / (Nfn q) ^ 5
    let Ht : ℝ × (ℝ × ℝ) → ℝ := fun q =>
      (Qfn q * (detS (v1Vec q) (negBTuVec q) (rVec q) +
                detS (v1Vec q) (wVec q) (negV2Vec q)) -
        3 * dotS (rVec q) (negV2Vec q) * detS (v1Vec q) (wVec q) (rVec q)) / (Nfn q) ^ 5

    have hKu_c : Continuous Ku := by
      refine Continuous.div ?_ (hN_c.pow 5) (fun q => pow_ne_zero 5 (ne_of_gt (hN_pos q)))
      exact (hQ_c.mul (((hDetCont _ _ _ haSu_c hv2_c hr_c).add
        (hDetCont _ _ _ hv1_c hbTu_c hr_c)).add (hDetCont _ _ _ hv1_c hv2_c hw_c))).sub
        ((continuous_const.mul (hDotCont _ _ hr_c hw_c)).mul (hDetCont _ _ _ hv1_c hv2_c hr_c))
    have hGs_c : Continuous Gs := by
      refine Continuous.div ?_ (hN_c.pow 5) (fun q => pow_ne_zero 5 (ne_of_gt (hN_pos q)))
      exact (hQ_c.mul ((hDetCont _ _ _ haSu_c hv2_c hr_c).add
        (hDetCont _ _ _ hw_c hv2_c hv1_c))).sub
        ((continuous_const.mul (hDotCont _ _ hr_c hv1_c)).mul (hDetCont _ _ _ hw_c hv2_c hr_c))
    have hHt_c : Continuous Ht := by
      refine Continuous.div ?_ (hN_c.pow 5) (fun q => pow_ne_zero 5 (ne_of_gt (hN_pos q)))
      exact (hQ_c.mul ((hDetCont _ _ _ hv1_c hnegBTu_c hr_c).add
        (hDetCont _ _ _ hv1_c hw_c hnegV2_c))).sub
        ((continuous_const.mul (hDotCont _ _ hr_c hnegV2_c)).mul (hDetCont _ _ _ hv1_c hw_c hr_c))

    have hQuotDeriv : ∀ (a b r : ℝ → ℝ × ℝ × ℝ) (a' b' r' : ℝ × ℝ × ℝ) (x : ℝ),
        0 < dotS (r x) (r x) →
        HasDerivAt (fun τ => (a τ).1) a'.1 x →
        HasDerivAt (fun τ => (a τ).2.1) a'.2.1 x →
        HasDerivAt (fun τ => (a τ).2.2) a'.2.2 x →
        HasDerivAt (fun τ => (b τ).1) b'.1 x →
        HasDerivAt (fun τ => (b τ).2.1) b'.2.1 x →
        HasDerivAt (fun τ => (b τ).2.2) b'.2.2 x →
        HasDerivAt (fun τ => (r τ).1) r'.1 x →
        HasDerivAt (fun τ => (r τ).2.1) r'.2.1 x →
        HasDerivAt (fun τ => (r τ).2.2) r'.2.2 x →
        HasDerivAt (fun τ => detS (a τ) (b τ) (r τ) / (Real.sqrt (dotS (r τ) (r τ))) ^ 3)
          ((dotS (r x) (r x) * (detS a' (b x) (r x) + detS (a x) b' (r x) + detS (a x) (b x) r') -
            3 * dotS (r x) r' * detS (a x) (b x) (r x)) /
              (Real.sqrt (dotS (r x) (r x))) ^ 5) x := by
      intro a b r a' b' r' x hQpos ha0 ha1 ha2 hb0 hb1 hb2 hr0 hr1 hr2
      have hNum : HasDerivAt (fun τ => detS (a τ) (b τ) (r τ))
          (detS a' (b x) (r x) + detS (a x) b' (r x) + detS (a x) (b x) r') x := by
        dsimp only [detS]
        have h_t1 := ha0.mul ((hb1.mul hr2).sub (hb2.mul hr1))
        have h_t2 := ha1.mul ((hb0.mul hr2).sub (hb2.mul hr0))
        have h_t3 := ha2.mul ((hb0.mul hr1).sub (hb1.mul hr0))
        convert (h_t1.sub h_t2).add h_t3 using 1
        simp only [Pi.mul_apply, Pi.sub_apply]
        ring
      have hQ_hd : HasDerivAt (fun τ => dotS (r τ) (r τ)) (2 * dotS (r x) r') x := by
        dsimp only [dotS]
        convert ((hr0.mul hr0).add (hr1.mul hr1)).add (hr2.mul hr2) using 1
        ring
      have hNpos : 0 < Real.sqrt (dotS (r x) (r x)) := Real.sqrt_pos.mpr hQpos
      have hN_hd : HasDerivAt (fun τ => Real.sqrt (dotS (r τ) (r τ)))
          ((2 * dotS (r x) r') / (2 * Real.sqrt (dotS (r x) (r x)))) x :=
        hQ_hd.sqrt (ne_of_gt hQpos)
      have hDen : HasDerivAt (fun τ => (Real.sqrt (dotS (r τ) (r τ))) ^ 3)
          ((↑(3 : ℕ)) * (Real.sqrt (dotS (r x) (r x))) ^ (3 - 1) *
            ((2 * dotS (r x) r') / (2 * Real.sqrt (dotS (r x) (r x))))) x :=
        hN_hd.pow 3
      have hDiv := hNum.div hDen (pow_ne_zero 3 (ne_of_gt hNpos))
      convert hDiv using 1
      set N := Real.sqrt (dotS (r x) (r x))
      have hN2 : dotS (r x) (r x) = N ^ 2 := (Real.sq_sqrt (le_of_lt hQpos)).symm
      have hN_ne : N ≠ 0 := ne_of_gt hNpos
      rw [hN2]
      push_cast
      field_simp [hN_ne]

    have hK_hd : ∀ u s t : ℝ, HasDerivAt (fun u' => Kfn (u', (s, t))) (Ku (u, (s, t))) u := by
      intro u s t
      exact hQuotDeriv
        (fun u' => v1Vec (u', (s, t))) (fun u' => v2Vec (u', (s, t))) (fun u' => rVec (u', (s, t)))
        (aSuVec (u, (s, t))) (bTuVec (u, (s, t))) (wVec (u, (s, t))) u (hQ_pos (u, (s, t)))
        (hA0s_u u s) (hA1s_u u s) (hA2s_u u s)
        (hB0t_u u t) (hB1t_u u t) (hB2t_u u t)
        ((hA0_u u s).sub (hB0_u u t)) ((hA1_u u s).sub (hB1_u u t)) ((hA2_u u s).sub (hB2_u u t))

    have hG_hd : ∀ u s t : ℝ, HasDerivAt (fun s' => Gfn (u, (s', t))) (Gs (u, (s, t))) s := by
      intro u s t
      have hRaw := hQuotDeriv
        (fun s' => wVec (u, (s', t))) (fun s' => v2Vec (u, (s', t))) (fun s' => rVec (u, (s', t)))
        (aSuVec (u, (s, t))) (0, 0, 0) (v1Vec (u, (s, t))) s (hQ_pos (u, (s, t)))
        ((hA0u_s u s).sub_const (B0u (u, t))) ((hA1u_s u s).sub_const (B1u (u, t))) ((hA2u_s u s).sub_const (B2u (u, t)))
        (hasDerivAt_const s (B0t (u, t))) (hasDerivAt_const s (B1t (u, t))) (hasDerivAt_const s (B2t (u, t)))
        ((hA0_s u s).sub_const (Γ₂ (u, t) 0)) ((hA1_s u s).sub_const (Γ₂ (u, t) 1)) ((hA2_s u s).sub_const (Γ₂ (u, t) 2))
      convert hRaw using 1
      dsimp only [Gs, detS]
      ring

    have hH_hd : ∀ u s t : ℝ, HasDerivAt (fun t' => Hfn (u, (s, t'))) (Ht (u, (s, t))) t := by
      intro u s t
      have h0 : ∀ {f : ℝ → ℝ} {f' : ℝ} (c : ℝ), HasDerivAt f f' t →
          HasDerivAt (fun t' => c - f t') (-f') t := by
        intro f f' c hf
        convert (hasDerivAt_const t c).sub hf using 1
        simp
      have hRaw := hQuotDeriv
        (fun t' => v1Vec (u, (s, t'))) (fun t' => wVec (u, (s, t'))) (fun t' => rVec (u, (s, t')))
        (0, 0, 0) (negBTuVec (u, (s, t))) (negV2Vec (u, (s, t))) t (hQ_pos (u, (s, t)))
        (hasDerivAt_const t (A0s (u, s))) (hasDerivAt_const t (A1s (u, s))) (hasDerivAt_const t (A2s (u, s)))
        (h0 (A0u (u, s)) (hB0u_t u t)) (h0 (A1u (u, s)) (hB1u_t u t)) (h0 (A2u (u, s)) (hB2u_t u t))
        (h0 (Γ₁ (u, s) 0) (hB0_t u t)) (h0 (Γ₁ (u, s) 1) (hB1_t u t)) (h0 (Γ₁ (u, s) 2) (hB2_t u t))
      convert hRaw using 1
      dsimp only [Ht, detS]
      ring

    have hDivId : ∀ q : ℝ × (ℝ × ℝ), Ku q = Gs q - Ht q := by
      intro q
      dsimp only [Ku, Gs, Ht, Qfn, dotS, detS, negBTuVec, negV2Vec]
      have hN5_ne : (Nfn q) ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt (hN_pos q))
      field_simp [hN5_ne]
      ring

    have hG_per : ∀ u t : ℝ, Gfn (u, (2 * Real.pi, t)) = Gfn (u, (0, t)) := by
      intro u t
      have hpG1 : Γ₁ (u, 2 * Real.pi) = Γ₁ (u, 0) := by
        simpa [Γ₁] using hPer₁ (symmStep u) 0
      have hpA0u : A0u (u, 2 * Real.pi) = A0u (u, 0) := by simpa using hA0u_per u 0
      have hpA1u : A1u (u, 2 * Real.pi) = A1u (u, 0) := by simpa using hA1u_per u 0
      have hpA2u : A2u (u, 2 * Real.pi) = A2u (u, 0) := by simpa using hA2u_per u 0
      dsimp only [Gfn, Nfn, Qfn, wVec, v2Vec, rVec]
      rw [hpG1, hpA0u, hpA1u, hpA2u]

    have hH_per : ∀ u s : ℝ, Hfn (u, (s, 2 * Real.pi)) = Hfn (u, (s, 0)) := by
      intro u s
      have hpG2 : Γ₂ (u, 2 * Real.pi) = Γ₂ (u, 0) := by
        simpa [Γ₂] using hPer₂ (symmStep u) 0
      have hpB0u : B0u (u, 2 * Real.pi) = B0u (u, 0) := by simpa using hB0u_per u 0
      have hpB1u : B1u (u, 2 * Real.pi) = B1u (u, 0) := by simpa using hB1u_per u 0
      have hpB2u : B2u (u, 2 * Real.pi) = B2u (u, 0) := by simpa using hB2u_per u 0
      dsimp only [Hfn, Nfn, Qfn, v1Vec, wVec, rVec]
      rw [hpG2, hpB0u, hpB1u, hpB2u]

    have hGs_int0 : ∀ u t : ℝ, (∫ s in (0 : ℝ)..(2 * Real.pi), Gs (u, (s, t))) = 0 := by
      intro u t
      have hCont : Continuous (fun s : ℝ => Gs (u, (s, t))) :=
        hGs_c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hG_hd u s t) (hCont.intervalIntegrable _ _), hG_per u t, sub_self]

    have hHt_int0 : ∀ u s : ℝ, (∫ t in (0 : ℝ)..(2 * Real.pi), Ht (u, (s, t))) = 0 := by
      intro u s
      have hCont : Continuous (fun t : ℝ => Ht (u, (s, t))) :=
        hHt_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hH_hd u s t) (hCont.intervalIntegrable _ _), hH_per u s, sub_self]

    have hK_c : Continuous Kfn := by
      refine Continuous.div (hDetCont _ _ _ hv1_c hv2_c hr_c) (hN_c.pow 3)
        (fun q => pow_ne_zero 3 (ne_of_gt (hN_pos q)))

    have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos

    have hDoubleEq :
        (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), Kfn (1, (s, t))) =
        (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), Kfn (0, (s, t))) := by
      have hDiff0 :
          (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
            (Kfn (1, (s, t)) - Kfn (0, (s, t)))) = 0 := by
        have hFTC_u : ∀ s t : ℝ,
            Kfn (1, (s, t)) - Kfn (0, (s, t)) = ∫ u in (0 : ℝ)..1, Ku (u, (s, t)) := by
          intro s t
          have hCont : Continuous (fun u : ℝ => Ku (u, (s, t))) :=
            hKu_c.comp (continuous_id.prodMk continuous_const)
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u _ => hK_hd u s t) (hCont.intervalIntegrable _ _)).symm
        simp_rw [hFTC_u]
        have hSwap1 : ∀ s : ℝ,
            (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..1, Ku (u, (s, t))) =
            (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi), Ku (u, (s, t))) := by
          intro s
          apply hSwapInt 0 (2 * Real.pi) 0 1 h2pi_nonneg zero_le_one
          exact hKu_c.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
        simp_rw [hSwap1]
        have hInner_c : Continuous (Function.uncurry (fun s u : ℝ =>
            ∫ t in (0 : ℝ)..(2 * Real.pi), Ku (u, (s, t)))) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun p : ℝ × ℝ => fun t : ℝ => Ku (p.2, (p.1, t)))
          exact hKu_c.comp ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        rw [hSwapInt 0 (2 * Real.pi) 0 1 h2pi_nonneg zero_le_one _ hInner_c]
        have hU0 : ∀ u : ℝ,
            (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), Ku (u, (s, t))) = 0 := by
          intro u
          simp_rw [hDivId]
          have hSubT : ∀ s : ℝ,
              (∫ t in (0 : ℝ)..(2 * Real.pi), (Gs (u, (s, t)) - Ht (u, (s, t)))) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), Gs (u, (s, t))) -
              (∫ t in (0 : ℝ)..(2 * Real.pi), Ht (u, (s, t))) := by
            intro s
            apply intervalIntegral.integral_sub
            · exact (hGs_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
            · exact (hHt_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
          simp_rw [hSubT, hHt_int0, sub_zero]
          rw [hSwapInt 0 (2 * Real.pi) 0 (2 * Real.pi) h2pi_nonneg h2pi_nonneg]
          · simp_rw [hGs_int0, intervalIntegral.integral_zero]
          · exact hGs_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
        simp_rw [hU0, intervalIntegral.integral_zero]
      have hSplit1 : ∀ s : ℝ,
          (∫ t in (0 : ℝ)..(2 * Real.pi), (Kfn (1, (s, t)) - Kfn (0, (s, t)))) =
          (∫ t in (0 : ℝ)..(2 * Real.pi), Kfn (1, (s, t))) -
          (∫ t in (0 : ℝ)..(2 * Real.pi), Kfn (0, (s, t))) := by
        intro s
        apply intervalIntegral.integral_sub
        · exact (hK_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
        · exact (hK_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      simp_rw [hSplit1] at hDiff0
      have hK1_c : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..(2 * Real.pi), Kfn (1, (s, t))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t : ℝ => Kfn (1, (s, t)))
          (hK_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) 0 (2 * Real.pi)
      have hK0_c : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..(2 * Real.pi), Kfn (0, (s, t))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t : ℝ => Kfn (0, (s, t)))
          (hK_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) 0 (2 * Real.pi)
      rw [intervalIntegral.integral_sub (hK1_c.intervalIntegrable _ _) (hK0_c.intervalIntegrable _ _)] at hDiff0
      exact sub_eq_zero.mp hDiff0

    have hDerivCoord : ∀ (η : ℝ → R3) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (θ : ℝ) (c : Fin 3),
        (deriv η θ) c = deriv (fun θ' => η θ' c) θ := by
      intro η hη θ c
      have hd : DifferentiableAt ℝ η θ := (hη.differentiable (by decide)).differentiableAt
      exact (((inscribedProjR3 c).hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt).deriv).symm

    have hMatchEndpoint : ∀ (u₀ : ℝ), symmStep u₀ = u₀ →
        ∀ s t : ℝ,
          det3Vec (deriv (fun s' => γ₁ (u₀, s')) s) (deriv (fun t' => γ₂ (u₀, t')) t)
            (γ₁ (u₀, s) - γ₂ (u₀, t)) / ‖γ₁ (u₀, s) - γ₂ (u₀, t)‖ ^ 3 =
          Kfn (u₀, (s, t)) := by
      intro u₀ hu₀ s t
      have hη1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s' => Γ₁ (u₀, s')) :=
        hΓ₁_sm.comp (contDiff_const.prodMk contDiff_id)
      have hη2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t' => Γ₂ (u₀, t')) :=
        hΓ₂_sm.comp (contDiff_const.prodMk contDiff_id)
      have hΓ1_eq : (fun s' => Γ₁ (u₀, s')) = (fun s' => γ₁ (u₀, s')) := by
        funext s'; simp [Γ₁, hu₀]
      have hΓ2_eq : (fun t' => Γ₂ (u₀, t')) = (fun t' => γ₂ (u₀, t')) := by
        funext t'; simp [Γ₂, hu₀]
      have hd10 : (deriv (fun s' => γ₁ (u₀, s')) s) 0 = A0s (u₀, s) := by
        rw [← hΓ1_eq, hDerivCoord _ hη1_sm s 0]; exact (hA0_s u₀ s).deriv
      have hd11 : (deriv (fun s' => γ₁ (u₀, s')) s) 1 = A1s (u₀, s) := by
        rw [← hΓ1_eq, hDerivCoord _ hη1_sm s 1]; exact (hA1_s u₀ s).deriv
      have hd12 : (deriv (fun s' => γ₁ (u₀, s')) s) 2 = A2s (u₀, s) := by
        rw [← hΓ1_eq, hDerivCoord _ hη1_sm s 2]; exact (hA2_s u₀ s).deriv
      have hd20 : (deriv (fun t' => γ₂ (u₀, t')) t) 0 = B0t (u₀, t) := by
        rw [← hΓ2_eq, hDerivCoord _ hη2_sm t 0]; exact (hB0_t u₀ t).deriv
      have hd21 : (deriv (fun t' => γ₂ (u₀, t')) t) 1 = B1t (u₀, t) := by
        rw [← hΓ2_eq, hDerivCoord _ hη2_sm t 1]; exact (hB1_t u₀ t).deriv
      have hd22 : (deriv (fun t' => γ₂ (u₀, t')) t) 2 = B2t (u₀, t) := by
        rw [← hΓ2_eq, hDerivCoord _ hη2_sm t 2]; exact (hB2_t u₀ t).deriv
      have hN_eq : Nfn (u₀, (s, t)) = ‖γ₁ (u₀, s) - γ₂ (u₀, t)‖ := by
        dsimp only [Nfn]
        rw [hQ_eq u₀ s t]
        simp only [Γ₁, Γ₂, hu₀]
        exact Real.sqrt_sq (norm_nonneg _)
      dsimp only [Kfn, det3Vec, detS, v1Vec, v2Vec, rVec, Γ₁, Γ₂]
      rw [hd10, hd11, hd12, hd20, hd21, hd22, hN_eq]
      simp only [hu₀, PiLp.sub_apply]

    unfold gaussLinking
    simp_rw [hMatchEndpoint 1 hSymm1, hMatchEndpoint 0 hSymm0]
    rw [hDoubleEq]

  
  
  
  let gStep : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hgStep_sm : ContDiff ℝ (⊤ : ℕ∞) gStep :=
    ((contDiff_const.mul (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const)
  have hgStep_odd : ∀ σ : ℝ, gStep (-σ) = -gStep σ := by
    intro σ
    dsimp only [gStep]
    have harg : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
    rw [harg, hSymmSym]
    ring
  have hgStep_int0 : (∫ σ in (-1 : ℝ)..1, gStep σ) = 0 := by
    have h1 : (∫ σ in (-1 : ℝ)..1, gStep (-σ)) = ∫ σ in (-1 : ℝ)..1, gStep σ := by
      simp
    have h2 : (∫ σ in (-1 : ℝ)..1, gStep (-σ)) = -(∫ σ in (-1 : ℝ)..1, gStep σ) := by
      simp_rw [hgStep_odd]
      exact intervalIntegral.integral_neg
    linarith

  have hSAU_hd : ∀ w : ℝ, HasDerivAt smoothAbsUnit (gStep w) w := by
    intro w
    unfold smoothAbsUnit
    have hInt := intervalIntegral.integral_hasDerivAt_right
      (hgStep_sm.continuous.intervalIntegrable (-1) w)
      (hgStep_sm.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hgStep_sm.continuous.continuousAt
    convert (hasDerivAt_const w (1 : ℝ)).add hInt using 1
    simp

  have hSAU_sm : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    induction m with
    | zero =>
        rw [Nat.cast_zero, contDiff_zero]
        exact Differentiable.continuous (fun w => (hSAU_hd w).differentiableAt)
    | succ m ih =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨fun w => (hSAU_hd w).differentiableAt, ⟨fun htop => by simp at htop, ?_⟩⟩
        have hderiv_eq : deriv smoothAbsUnit = gStep := funext (fun w => (hSAU_hd w).deriv)
        rw [hderiv_eq]
        exact hgStep_sm.of_le (by simp)

  have hNotLe1024 : ¬ ((1 / 1024 : ℝ) ≤ 0) := by norm_num

  have hSA_sm : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs (1 / 1024 : ℝ)) := by
    have hfn : smoothAbs (1 / 1024 : ℝ) = fun y => (1 / 1024 : ℝ) * smoothAbsUnit (y / (1 / 1024 : ℝ)) := by
      funext y; unfold smoothAbs; simp only [hNotLe1024, ↓reduceIte]
    rw [hfn]
    exact contDiff_const.mul (hSAU_sm.comp (contDiff_id.div_const _))

  have hSAU_ge1 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
    intro w hw
    unfold smoothAbsUnit
    change 1 + (∫ σ in (-1 : ℝ)..w, gStep σ) = w
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgStep_sm.continuous.intervalIntegrable (-1) 1)
      (hgStep_sm.continuous.intervalIntegrable 1 w), hgStep_int0, zero_add]
    have hEq1 : Set.EqOn gStep (fun _ => (1 : ℝ)) (Set.uIcc 1 w) := by
      rw [Set.uIcc_of_le hw]
      intro σ hσ
      dsimp only [gStep]
      unfold symmStep
      have hge : 1 ≤ (σ + 1) / 2 := by linarith [hσ.1]
      have hle : 1 - (σ + 1) / 2 ≤ 0 := by linarith [hσ.1]
      rw [Real.smoothTransition.one_of_one_le hge, Real.smoothTransition.zero_of_nonpos hle]
      norm_num
    rw [intervalIntegral.integral_congr hEq1, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    ring

  have hSAU_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    intro w
    unfold smoothAbsUnit
    congr 1
    change (∫ σ in (-1 : ℝ)..(-w), gStep σ) = ∫ σ in (-1 : ℝ)..w, gStep σ
    have hcomp : (∫ σ in w..1, gStep (-σ)) = ∫ σ in (-1 : ℝ)..(-w), gStep σ := by
      simp
    rw [← hcomp]
    simp_rw [hgStep_odd]
    rw [intervalIntegral.integral_neg]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hgStep_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) w)
      (hgStep_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) w 1)
    linarith

  have hSAU_le_neg1 : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
    intro w hw
    rw [← hSAU_even w, hSAU_ge1 (-w) (by linarith)]

  have hSA_pos : ∀ y : ℝ, 1 / 1024 ≤ y → smoothAbs (1 / 1024 : ℝ) y = y := by
    intro y hy
    unfold smoothAbs
    simp only [hNotLe1024, ↓reduceIte]
    rw [hSAU_ge1 (y / (1 / 1024 : ℝ)) (by linarith)]
    ring

  have hSA_neg : ∀ y : ℝ, y ≤ -(1 / 1024 : ℝ) → smoothAbs (1 / 1024 : ℝ) y = -y := by
    intro y hy
    unfold smoothAbs
    simp only [hNotLe1024, ↓reduceIte]
    rw [hSAU_le_neg1 (y / (1 / 1024 : ℝ)) (by linarith)]
    ring

  have hSA_err : ∀ y : ℝ, abs (smoothAbs (1 / 1024 : ℝ) y - |y|) ≤ 1 / 1024 := by
    have hSAU_nonneg_err : ∀ w : ℝ, 0 ≤ w → 0 ≤ smoothAbsUnit w - w ∧ smoothAbsUnit w - w ≤ 1 := by
      intro w hw
      by_cases hw1 : 1 ≤ w
      · rw [hSAU_ge1 w hw1]; constructor <;> norm_num
      · push_neg at hw1
        have hw_le : w ≤ 1 := le_of_lt hw1
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hgStep_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) w)
          (hgStep_sm.continuous.intervalIntegrable (μ := MeasureTheory.volume) w 1)
        have hrepr : smoothAbsUnit w = 1 - ∫ σ in w..1, gStep σ := by
          unfold smoothAbsUnit
          change 1 + (∫ σ in (-1 : ℝ)..w, gStep σ) = 1 - ∫ σ in w..1, gStep σ
          linarith
        have hSymmMono : Monotone symmStep := by
          intro a b hab
          unfold symmStep
          have h1 : Real.smoothTransition a ≤ Real.smoothTransition b :=
            Real.smoothTransition.monotone hab
          have h2 : Real.smoothTransition (1 - b) ≤ Real.smoothTransition (1 - a) :=
            Real.smoothTransition.monotone (by linarith)
          linarith
        have hSymmHalf : symmStep (1 / 2) = 1 / 2 := by
          have h := hSymmSym (1 / 2)
          norm_num at h
          linarith
        have hg_lo : ∀ σ ∈ Set.Icc w 1, 0 ≤ gStep σ := by
          intro σ hσ
          have hge : (1 / 2 : ℝ) ≤ (σ + 1) / 2 := by linarith [hw, hσ.1]
          have hm := hSymmMono hge
          rw [hSymmHalf] at hm
          dsimp only [gStep]
          linarith
        have hg_hi : ∀ σ ∈ Set.Icc w 1, 0 ≤ 1 - gStep σ := by
          intro σ _
          have hle1 : symmStep ((σ + 1) / 2) ≤ 1 := (hSymmIcc ((σ + 1) / 2)).2
          dsimp only [gStep]
          linarith
        have hint_lo : 0 ≤ ∫ σ in w..1, gStep σ :=
          intervalIntegral.integral_nonneg hw_le hg_lo
        have hint_hi : 0 ≤ ∫ σ in w..1, (1 - gStep σ) :=
          intervalIntegral.integral_nonneg hw_le hg_hi
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hgStep_sm.continuous.intervalIntegrable _ _), intervalIntegral.integral_const] at hint_hi
        simp only [smul_eq_mul, mul_one] at hint_hi
        rw [hrepr]
        constructor <;> linarith
    have hSAU_abs : ∀ w : ℝ, abs (smoothAbsUnit w - |w|) ≤ 1 := by
      intro w
      rcases le_or_gt 0 w with hw | hw
      · obtain ⟨h0, h1⟩ := hSAU_nonneg_err w hw
        rw [abs_of_nonneg hw, abs_of_nonneg h0]
        exact h1
      · obtain ⟨h0, h1⟩ := hSAU_nonneg_err (-w) (by linarith)
        rw [← hSAU_even w, ← abs_neg w, abs_of_pos (by linarith : 0 < -w), abs_of_nonneg h0]
        exact h1
    intro y
    unfold smoothAbs
    simp only [hNotLe1024, ↓reduceIte]
    set w := y / (1 / 1024 : ℝ)
    have hy_eq : y = (1 / 1024 : ℝ) * w := by dsimp [w]; ring
    have habs_y : |y| = (1 / 1024 : ℝ) * |w| := by
      rw [hy_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024)]
    rw [habs_y, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024)]
    linarith [hSAU_abs w]

  
  
  
  let lerpPoly : List R3 → List R3 → ℝ → List R3 :=
    fun V₀ V₁ u => List.zipWith (fun a b => (1 - u) • a + u • b) V₀ V₁

  have hLerp0 : ∀ (V₀ V₁ : List R3), V₀.length = V₁.length → lerpPoly V₀ V₁ 0 = V₀ := by
    intro V₀
    induction V₀ with
    | nil =>
        intro V₁ hlen
        cases V₁ <;> simp [lerpPoly] at hlen ⊢
    | cons a as ih =>
        intro V₁ hlen
        cases V₁ with
        | nil => simp at hlen
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have ih' := ih bs hlen
            dsimp only [lerpPoly] at ih' ⊢
            rw [List.zipWith_cons_cons]
            simp only [sub_zero, one_smul, zero_smul, add_zero] at ih' ⊢
            exact congrArg (a :: ·) ih'

  have hLerp1 : ∀ (V₀ V₁ : List R3), V₀.length = V₁.length → lerpPoly V₀ V₁ 1 = V₁ := by
    intro V₀
    induction V₀ with
    | nil =>
        intro V₁ hlen
        cases V₁ <;> simp [lerpPoly] at hlen ⊢
    | cons a as ih =>
        intro V₁ hlen
        cases V₁ with
        | nil => simp at hlen
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have ih' := ih bs hlen
            dsimp only [lerpPoly] at ih' ⊢
            rw [List.zipWith_cons_cons]
            simp only [sub_self, zero_smul, one_smul, zero_add] at ih' ⊢
            exact congrArg (b :: ·) ih'

  have hLerpSmoothAndPer : ∀ (V₀ V₁ : List R3), 1 ≤ V₀.length → V₀.length = V₁.length →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => smoothCornerRound (lerpPoly V₀ V₁ p.1) (1 / 1024 : ℝ) p.2) ∧
      (∀ u θ : ℝ, smoothCornerRound (lerpPoly V₀ V₁ u) (1 / 1024 : ℝ) (θ + 2 * Real.pi) =
        smoothCornerRound (lerpPoly V₀ V₁ u) (1 / 1024 : ℝ) θ) := by
    intro V₀ V₁ hn_pos hlen_eq
    set n := V₀.length
    have hn_ne : n ≠ 0 := by omega
    have hn_zpos : (0 : ℤ) < (n : ℤ) := by omega
    have hLenU : ∀ u : ℝ, (lerpPoly V₀ V₁ u).length = n := by
      intro u
      dsimp only [lerpPoly]
      rw [List.length_zipWith, ← hlen_eq]
      exact min_self n
    have hIdxLt : ∀ m : ℤ, (m % (n : ℤ)).toNat < n := by
      intro m
      have h0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
      have h1 : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_zpos
      omega
    have hVertU : ∀ (i : ℕ) (hi : i < n) (u : ℝ) (hiu : i < (lerpPoly V₀ V₁ u).length),
        (lerpPoly V₀ V₁ u)[i]'hiu = (1 - u) • (V₀[i]'hi) + u • (V₁[i]'(hlen_eq ▸ hi)) := by
      intro i hi u hiu
      simp [lerpPoly, List.getElem_zipWith]
    have hVertSmooth : ∀ (i : ℕ) (hi : i < n),
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (1 - p.1) • (V₀[i]'hi) + p.1 • (V₁[i]'(hlen_eq ▸ hi))) := by
      intro i hi
      exact ((contDiff_const.sub contDiff_fst).smul contDiff_const).add
        (contDiff_fst.smul contDiff_const)

    let sFn : ℝ → ℝ := fun θ => (n : ℝ) * θ / (2 * Real.pi)
    have hs_sm : ContDiff ℝ (⊤ : ℕ∞) sFn := (contDiff_const.mul contDiff_id).div_const _
    let F_branch : ℤ → ℝ × ℝ → R3 := fun m p =>
      let r : ℕ := (m % (n : ℤ)).toNat
      let ip : ℕ := (r + n - 1) % n
      let ic : ℕ := r % n
      let inx : ℕ := (r + 1) % n
      let vp : R3 := (1 - p.1) • (V₀[ip]'(Nat.mod_lt _ hn_pos)) + p.1 • (V₁[ip]'(hlen_eq ▸ Nat.mod_lt _ hn_pos))
      let vc : R3 := (1 - p.1) • (V₀[ic]'(Nat.mod_lt _ hn_pos)) + p.1 • (V₁[ic]'(hlen_eq ▸ Nat.mod_lt _ hn_pos))
      let vn : R3 := (1 - p.1) • (V₀[inx]'(Nat.mod_lt _ hn_pos)) + p.1 • (V₁[inx]'(hlen_eq ▸ Nat.mod_lt _ hn_pos))
      let din : R3 := vc - vp
      let dout : R3 := vn - vc
      let y : ℝ := sFn p.2 - (m : ℝ)
      vc + (y / 2) • (din + dout) + (smoothAbs (1 / 1024 : ℝ) y / 2) • (dout - din)

    have hF_sm : ∀ m : ℤ, ContDiff ℝ (⊤ : ℕ∞) (F_branch m) := by
      intro m
      dsimp only [F_branch]
      have hy : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => sFn p.2 - (m : ℝ)) :=
        (hs_sm.comp contDiff_snd).sub contDiff_const
      have hvp := hVertSmooth (((m % (n : ℤ)).toNat + n - 1) % n) (Nat.mod_lt _ hn_pos)
      have hvc := hVertSmooth (((m % (n : ℤ)).toNat) % n) (Nat.mod_lt _ hn_pos)
      have hvn := hVertSmooth (((m % (n : ℤ)).toNat + 1) % n) (Nat.mod_lt _ hn_pos)
      exact (hvc.add ((hy.div_const 2).smul ((hvc.sub hvp).add (hvn.sub hvc)))).add
        (((hSA_sm.comp hy).div_const 2).smul ((hvn.sub hvc).sub (hvc.sub hvp)))

    have hSCR_eq_branch : ∀ u θ : ℝ,
        smoothCornerRound (lerpPoly V₀ V₁ u) (1 / 1024 : ℝ) θ =
          F_branch (Int.floor (sFn θ + 1 / 2)) (u, θ) := by
      intro u θ
      unfold smoothCornerRound
      rw [dif_neg (by rw [hLenU u]; exact hn_ne)]
      have hlen_u : (lerpPoly V₀ V₁ u).length = n := hLenU u
      have hs_eq : ((lerpPoly V₀ V₁ u).length : ℝ) * θ / (2 * Real.pi) = sFn θ := by
        rw [hlen_u]
      set k := Int.floor (((lerpPoly V₀ V₁ u).length : ℝ) * θ / (2 * Real.pi) + 1 / 2)
      have hk_eq : k = Int.floor (sFn θ + 1 / 2) := by
        dsimp only [k]
        rw [hs_eq]
      set r_u := (k % ((lerpPoly V₀ V₁ u).length : ℤ)).toNat
      have hr_eq : r_u = (Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat := by
        dsimp only [r_u]
        rw [hk_eq, hlen_u]
      have hip : (r_u + (lerpPoly V₀ V₁ u).length - 1) % (lerpPoly V₀ V₁ u).length =
          (((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + n - 1) % n) := by
        rw [hr_eq, hlen_u]
      have hic : r_u % (lerpPoly V₀ V₁ u).length =
          ((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat % n) := by
        rw [hr_eq, hlen_u]
      have hinx : (r_u + 1) % (lerpPoly V₀ V₁ u).length =
          (((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + 1) % n) := by
        rw [hr_eq, hlen_u]
      dsimp only [F_branch]
      have hvp_eq : (lerpPoly V₀ V₁ u)[(r_u + (lerpPoly V₀ V₁ u).length - 1) % (lerpPoly V₀ V₁ u).length]'(Nat.mod_lt _ (by omega)) =
          (1 - u) • (V₀[((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + n - 1) % n]'(Nat.mod_lt _ hn_pos)) +
            u • (V₁[((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + n - 1) % n]'(hlen_eq ▸ Nat.mod_lt _ hn_pos)) := by
        have h_idx := hip
        have h_get := hVertU (((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + n - 1) % n)
          (Nat.mod_lt _ hn_pos) u (by rw [hlen_u]; exact Nat.mod_lt _ hn_pos)
        convert h_get using 2
      have hvc_eq : (lerpPoly V₀ V₁ u)[r_u % (lerpPoly V₀ V₁ u).length]'(Nat.mod_lt _ (by omega)) =
          (1 - u) • (V₀[(Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat % n]'(Nat.mod_lt _ hn_pos)) +
            u • (V₁[(Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat % n]'(hlen_eq ▸ Nat.mod_lt _ hn_pos)) := by
        have h_idx := hic
        have h_get := hVertU ((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat % n)
          (Nat.mod_lt _ hn_pos) u (by rw [hlen_u]; exact Nat.mod_lt _ hn_pos)
        convert h_get using 2
      have hvn_eq : (lerpPoly V₀ V₁ u)[(r_u + 1) % (lerpPoly V₀ V₁ u).length]'(Nat.mod_lt _ (by omega)) =
          (1 - u) • (V₀[((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + 1) % n]'(Nat.mod_lt _ hn_pos)) +
            u • (V₁[((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + 1) % n]'(hlen_eq ▸ Nat.mod_lt _ hn_pos)) := by
        have h_idx := hinx
        have h_get := hVertU (((Int.floor (sFn θ + 1 / 2) % (n : ℤ)).toNat + 1) % n)
          (Nat.mod_lt _ hn_pos) u (by rw [hlen_u]; exact Nat.mod_lt _ hn_pos)
        convert h_get using 2
      rw [hvp_eq, hvc_eq, hvn_eq]
      simp only [hs_eq]

    have hAdjAgree : ∀ (m : ℤ) (u θ : ℝ),
        (m : ℝ) + 1 / 4 < sFn θ → sFn θ < (m : ℝ) + 3 / 4 →
        F_branch (m + 1) (u, θ) = F_branch m (u, θ) := by
      intro m u θ hlo hhi
      set r := (m % (n : ℤ)).toNat
      have hr_lt : r < n := hIdxLt m
      have hr_mod : r % n = r := Nat.mod_eq_of_lt hr_lt
      have hr1_eq : ((m + 1) % (n : ℤ)).toNat = (r + 1) % n := by
        have h0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
        have h1 : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_zpos
        have hr_z : (r : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg h0
        have hadd : (m + 1) % (n : ℤ) = ((r : ℤ) + 1) % (n : ℤ) := by
          have hrr : (r : ℤ) % (n : ℤ) = m % (n : ℤ) := by
            rw [hr_z]
            exact Int.emod_emod_of_dvd m (dvd_refl (n : ℤ))
          calc (m + 1) % (n : ℤ)
              = (m % (n : ℤ) + 1 % (n : ℤ)) % (n : ℤ) := Int.add_emod m 1 (n : ℤ)
            _ = ((r : ℤ) % (n : ℤ) + 1 % (n : ℤ)) % (n : ℤ) := by rw [hrr]
            _ = ((r : ℤ) + 1) % (n : ℤ) := (Int.add_emod (r : ℤ) 1 (n : ℤ)).symm
        rw [hadd]
        have hcast : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, ← Int.natCast_emod]
        exact Int.toNat_natCast _
      have hip1_eq : (((m + 1) % (n : ℤ)).toNat + n - 1) % n = r % n := by
        rw [hr1_eq, hr_mod]
        by_cases hlast : r + 1 < n
        · rw [Nat.mod_eq_of_lt hlast]
          have hsub : r + 1 + n - 1 = r + n := by omega
          rw [hsub, Nat.add_mod_right, hr_mod]
        · have hreq : r + 1 = n := by omega
          rw [hreq, Nat.mod_self]
          have hsub : 0 + n - 1 = r := by omega
          rw [hsub, hr_mod]
      have hic1_eq : ((m + 1) % (n : ℤ)).toNat % n = (r + 1) % n := by
        rw [hr1_eq, Nat.mod_mod]
      have hy_pos : 1 / 1024 ≤ sFn θ - (m : ℝ) := by linarith
      have hy1_neg : sFn θ - ((m + 1 : ℤ) : ℝ) ≤ -(1 / 1024 : ℝ) := by push_cast; linarith
      dsimp only [F_branch]
      rw [hSA_pos _ hy_pos, hSA_neg _ hy1_neg]
      have hvc_eq :
          (1 - u) • (V₀[((m + 1) % (n : ℤ)).toNat % n]'(Nat.mod_lt _ hn_pos)) +
            u • (V₁[((m + 1) % (n : ℤ)).toNat % n]'(hlen_eq ▸ Nat.mod_lt _ hn_pos)) =
          (1 - u) • (V₀[(r + 1) % n]'(Nat.mod_lt _ hn_pos)) +
            u • (V₁[(r + 1) % n]'(hlen_eq ▸ Nat.mod_lt _ hn_pos)) := by
        congr 2 <;> simp only [hic1_eq]
      have hvp_eq :
          (1 - u) • (V₀[(((m + 1) % (n : ℤ)).toNat + n - 1) % n]'(Nat.mod_lt _ hn_pos)) +
            u • (V₁[(((m + 1) % (n : ℤ)).toNat + n - 1) % n]'(hlen_eq ▸ Nat.mod_lt _ hn_pos)) =
          (1 - u) • (V₀[r % n]'(Nat.mod_lt _ hn_pos)) +
            u • (V₁[r % n]'(hlen_eq ▸ Nat.mod_lt _ hn_pos)) := by
        congr 2 <;> simp only [hip1_eq]
      rw [hvc_eq, hvp_eq]
      push_cast
      ext c
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    refine ⟨?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro p₀
      let m₀ : ℤ := Int.floor (sFn p₀.2 + 1 / 2)
      let W : Set (ℝ × ℝ) := {p | (m₀ : ℝ) - 3 / 4 < sFn p.2 ∧ sFn p.2 < (m₀ : ℝ) + 3 / 4}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const (hs_sm.continuous.comp continuous_snd)).inter
          (isOpen_lt (hs_sm.continuous.comp continuous_snd) continuous_const)
      have hp₀_W : p₀ ∈ W := by
        have h1 : (m₀ : ℝ) ≤ sFn p₀.2 + 1 / 2 := Int.floor_le _
        have h2 : sFn p₀.2 + 1 / 2 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by linarith, by linarith⟩
      have hEqOn : ∀ p ∈ W,
          smoothCornerRound (lerpPoly V₀ V₁ p.1) (1 / 1024 : ℝ) p.2 = F_branch m₀ p := by
        intro ⟨u, θ⟩ ⟨hW1, hW2⟩
        dsimp only at hW1 hW2
        rw [hSCR_eq_branch u θ]
        set k := Int.floor (sFn θ + 1 / 2)
        have hk_lo : (k : ℝ) ≤ sFn θ + 1 / 2 := Int.floor_le _
        have hk_hi : sFn θ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hk_cases : k = m₀ - 1 ∨ k = m₀ ∨ k = m₀ + 1 := by
          have hlt1 : ((m₀ - 2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
          have hlt2 : (k : ℝ) < ((m₀ + 2 : ℤ) : ℝ) := by push_cast; linarith
          have hz1 : m₀ - 2 < k := Int.cast_lt.mp hlt1
          have hz2 : k < m₀ + 2 := Int.cast_lt.mp hlt2
          omega
        rcases hk_cases with hk_eq | hk_eq | hk_eq
        · rw [hk_eq]
          have hk_r : (k : ℝ) = (m₀ : ℝ) - 1 := by
            have hc := congrArg (Int.cast (R := ℝ)) hk_eq
            push_cast at hc
            exact hc
          have hm' : m₀ = (m₀ - 1) + 1 := by omega
          conv_rhs => rw [hm']
          exact (hAdjAgree (m₀ - 1) u θ (by push_cast; linarith) (by push_cast; linarith)).symm
        · rw [hk_eq]
        · rw [hk_eq]
          have hk_r : (k : ℝ) = (m₀ : ℝ) + 1 := by
            have hc := congrArg (Int.cast (R := ℝ)) hk_eq
            push_cast at hc
            exact hc
          exact hAdjAgree m₀ u θ (by push_cast; linarith) hW2
      exact (hF_sm m₀).contDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hp₀_W) hEqOn)
    · intro u θ
      rw [hSCR_eq_branch u (θ + 2 * Real.pi), hSCR_eq_branch u θ]
      have hs_per : sFn (θ + 2 * Real.pi) = sFn θ + (n : ℝ) := by
        dsimp only [sFn]
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos
        field_simp [hpi]
      have hk_per : Int.floor (sFn (θ + 2 * Real.pi) + 1 / 2) =
          Int.floor (sFn θ + 1 / 2) + (n : ℤ) := by
        rw [hs_per]
        have h_re : sFn θ + (n : ℝ) + 1 / 2 = (sFn θ + 1 / 2) + ((n : ℤ) : ℝ) := by
          push_cast; ring
        rw [h_re, Int.floor_add_intCast]
      dsimp only [F_branch]
      rw [hk_per, Int.add_emod_right, hs_per]
      have hy_per : sFn θ + (n : ℝ) - ((Int.floor (sFn θ + 1 / 2) + (n : ℤ) : ℤ) : ℝ) =
          sFn θ - (Int.floor (sFn θ + 1 / 2) : ℝ) := by
        push_cast; ring
      rw [hy_per]

  have hConstZero : ∀ (γ : ℝ → R3) (n : ℕ) (p₀ : R3), 1 ≤ n →
      gaussLinking γ (smoothCornerRound (List.replicate n p₀) (1 / 1024 : ℝ)) = 0 := by
    intro γ n p₀ hn
    have hConstCurve : smoothCornerRound (List.replicate n p₀) (1 / 1024 : ℝ) = fun _ => p₀ := by
      funext t
      unfold smoothCornerRound
      have hlen : (List.replicate n p₀).length = n := List.length_replicate
      rw [dif_neg (by rw [hlen]; omega)]
      simp only [List.getElem_replicate, sub_self, add_zero, smul_zero]
    rw [hConstCurve]
    unfold gaussLinking
    have h0 : ∀ s t : ℝ,
        det3Vec (deriv γ s) (deriv (fun _ : ℝ => p₀) t) (γ s - p₀) / ‖γ s - p₀‖ ^ 3 = 0 := by
      intro s t
      rw [deriv_const]
      unfold det3Vec
      simp
    simp_rw [h0, intervalIntegral.integral_zero, mul_zero]

  
  
  
  have hEdgeApprox : ∀ (V : List R3), 1 ≤ V.length → (∀ v ∈ V, ∀ c : Fin 3, |v c| ≤ 2) →
      ∀ (t : ℝ), ∃ (i : Fin V.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ c : Fin 3,
          |smoothCornerRound V (1 / 1024 : ℝ) t c -
            ((1 - α) * (V[i.val]'i.isLt) c +
              α * (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) c)| ≤ 1 / 256 := by
    intro V hV hBdd t
    set n := V.length
    have hn_ne : n ≠ 0 := by omega
    have hn_zpos : (0 : ℤ) < (n : ℤ) := by omega
    let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let y : ℝ := s - (k : ℝ)
    have hk_lo : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le _
    have hk_hi : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hy_lo : -(1 / 2 : ℝ) ≤ y := by dsimp [y]; linarith
    have hy_hi : y < 1 / 2 := by dsimp [y]; linarith
    let r : ℕ := (k % (n : ℤ)).toNat
    have hr_lt : r < n := by
      have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      have h1 : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_zpos
      omega
    have hr_mod : r % n = r := Nat.mod_eq_of_lt hr_lt
    have hSCR_expand : ∀ c : Fin 3,
        smoothCornerRound V (1 / 1024 : ℝ) t c =
          (V[r]'hr_lt) c +
            (y / 2) * (((V[r]'hr_lt) c - (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) c) +
              ((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - (V[r]'hr_lt) c)) +
            (smoothAbs (1 / 1024 : ℝ) y / 2) *
              (((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - (V[r]'hr_lt) c) -
                ((V[r]'hr_lt) c - (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) c)) := by
      intro c
      unfold smoothCornerRound
      rw [dif_neg hn_ne]
      have hvc : V[r % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) = V[r]'hr_lt := by
        congr 1
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hvc]
    have h2ndDiff : ∀ c : Fin 3,
        |(V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - 2 * (V[r]'hr_lt) c +
          (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) c| ≤ 8 := by
      intro c
      have hb_p := abs_le.mp (hBdd (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) (List.getElem_mem _) c)
      have hb_c := abs_le.mp (hBdd (V[r]'hr_lt) (List.getElem_mem _) c)
      have hb_n := abs_le.mp (hBdd (V[(r + 1) % n]'(Nat.mod_lt _ hV)) (List.getElem_mem _) c)
      rw [abs_le]
      constructor <;> linarith
    rcases le_or_gt 0 y with hy0 | hy0
    · refine ⟨⟨r, hr_lt⟩, y, ⟨hy0, by linarith⟩, ?_⟩
      intro c
      rw [hSCR_expand c]
      have hAlg :
          (V[r]'hr_lt) c +
            (y / 2) * (((V[r]'hr_lt) c - (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) c) +
              ((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - (V[r]'hr_lt) c)) +
            (smoothAbs (1 / 1024 : ℝ) y / 2) *
              (((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - (V[r]'hr_lt) c) -
                ((V[r]'hr_lt) c - (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) c)) -
            ((1 - y) * (V[r]'hr_lt) c + y * (V[(r + 1) % n]'(Nat.mod_lt _ hV)) c) =
          ((smoothAbs (1 / 1024 : ℝ) y - |y|) / 2) *
            ((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - 2 * (V[r]'hr_lt) c +
              (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) c) := by
        rw [abs_of_nonneg hy0]; ring
      dsimp only
      rw [hAlg, abs_mul]
      have h1 : abs ((smoothAbs (1 / 1024 : ℝ) y - |y|) / 2) ≤ 1 / 2048 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hSA_err y]
      have h2 := h2ndDiff c
      nlinarith [abs_nonneg ((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - 2 * (V[r]'hr_lt) c +
        (V[(r + n - 1) % n]'(Nat.mod_lt _ hV)) c)]
    · let ip : ℕ := (r + n - 1) % n
      have hip_lt : ip < n := Nat.mod_lt _ hV
      have hip_next : (ip + 1) % n = r := by
        dsimp only [ip]
        rw [Nat.mod_add_mod]
        have hsub : r + n - 1 + 1 = r + n := by omega
        rw [hsub, Nat.add_mod_right, hr_mod]
      refine ⟨⟨ip, hip_lt⟩, 1 + y, ⟨by linarith, by linarith⟩, ?_⟩
      intro c
      rw [hSCR_expand c]
      have hvn_idx : V[(ip + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hip_lt)) = V[r]'hr_lt := by
        congr 1
      dsimp only
      rw [hvn_idx]
      have hAlg :
          (V[r]'hr_lt) c +
            (y / 2) * (((V[r]'hr_lt) c - (V[ip]'hip_lt) c) +
              ((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - (V[r]'hr_lt) c)) +
            (smoothAbs (1 / 1024 : ℝ) y / 2) *
              (((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - (V[r]'hr_lt) c) -
                ((V[r]'hr_lt) c - (V[ip]'hip_lt) c)) -
            ((1 - (1 + y)) * (V[ip]'hip_lt) c + (1 + y) * (V[r]'hr_lt) c) =
          ((smoothAbs (1 / 1024 : ℝ) y - |y|) / 2) *
            ((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - 2 * (V[r]'hr_lt) c + (V[ip]'hip_lt) c) := by
        rw [abs_of_neg hy0]; ring
      rw [hAlg, abs_mul]
      have h1 : abs ((smoothAbs (1 / 1024 : ℝ) y - |y|) / 2) ≤ 1 / 2048 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hSA_err y]
      have h2 := h2ndDiff c
      nlinarith [abs_nonneg ((V[(r + 1) % n]'(Nat.mod_lt _ hV)) c - 2 * (V[r]'hr_lt) c + (V[ip]'hip_lt) c)]

  
  
  
  have hTenStep : ∃ (B_seq G_seq : ℕ → List R3),
      B_seq 0 = frame10BlueVerts ∧
      G_seq 0 = frame10GreenVerts ∧
      B_seq 10 = List.replicate 23 (q64ToR3 (0, 0, 16)) ∧
      (∀ k : ℕ, k ≤ 10 →
        (B_seq k).length = 23 ∧
        (G_seq k).length = 58 ∧
        (∀ v ∈ B_seq k, ∀ c : Fin 3, |v c| ≤ 2) ∧
        (∀ v ∈ G_seq k, ∀ c : Fin 3, |v c| ≤ 2)) ∧
      (∀ k : ℕ, k < 10 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
        let Bu := lerpPoly (B_seq k) (B_seq (k + 1)) u
        let Gu := lerpPoly (G_seq k) (G_seq (k + 1)) u
        ∀ (i : Fin Bu.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (j : Fin Gu.length) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (x y : R3),
          (∀ c : Fin 3, |x c - ((1 - α) * (Bu[i.val]'i.isLt) c +
            α * (Bu[(i.val + 1) % Bu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) c)| ≤ 1 / 256) →
          (∀ c : Fin 3, |y c - ((1 - β) * (Gu[j.val]'j.isLt) c +
            β * (Gu[(j.val + 1) % Gu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) c)| ≤ 1 / 256) →
          x ≠ y) := by
    let natToQ64 := f10glz_natToQ64
    let natToR3 : ℕ × ℕ × ℕ → R3 := fun p => q64ToR3 (natToQ64 p)
    let inBoxNat := f10glz_inBoxNat
    let polyEdgePairs := @f10glz_polyEdgePairs
    let natSep4 := f10glz_natSep4
    let sepQuadQuad6Nat := f10glz_sepQuadQuad6Nat
    let sepStep6NatBool := f10glz_sepStep6NatBool

    have hNatData : ∃ (B_natSeq G_natSeq : ℕ → List (ℕ × ℕ × ℕ)),
        (B_natSeq 0).map f10glz_natToQ64 = frame10BlueQ64 ∧
        (G_natSeq 0).map f10glz_natToQ64 = frame10GreenQ64 ∧
        B_natSeq 10 = List.replicate 23 (256, 256, 272) ∧
        (List.range 11).all (fun k =>
          (B_natSeq k).length == 23 && (G_natSeq k).length == 58 &&
          (B_natSeq k).all f10glz_inBoxNat && (G_natSeq k).all f10glz_inBoxNat) = true ∧
        (List.range 10).all (fun k =>
          f10glz_sepStep6NatBool (B_natSeq k) (B_natSeq (k + 1)) (G_natSeq k) (G_natSeq (k + 1))) = true :=
      ⟨f10glz_B_natSeq, f10glz_G_natSeq, by decide, by decide, rfl, by decide, by decide⟩

    obtain ⟨B_natSeq, G_natSeq, hInitB, hInitG, hEndB, hMetaCert, hSepCert⟩ := hNatData

    have hNatCoord0 : ∀ p : ℕ × ℕ × ℕ, (natToR3 p) 0 = ((p.1 : ℝ) - 256) / 64 := by
      intro p; simp [natToR3, natToQ64, f10glz_natToQ64, q64ToR3, BraidClosure.mkR3]
    have hNatCoord1 : ∀ p : ℕ × ℕ × ℕ, (natToR3 p) 1 = ((p.2.1 : ℝ) - 256) / 64 := by
      intro p; simp [natToR3, natToQ64, f10glz_natToQ64, q64ToR3, BraidClosure.mkR3]
    have hNatCoord2 : ∀ p : ℕ × ℕ × ℕ, (natToR3 p) 2 = ((p.2.2 : ℝ) - 256) / 64 := by
      intro p; simp [natToR3, natToQ64, f10glz_natToQ64, q64ToR3, BraidClosure.mkR3]

    have hInBoxBounds : ∀ p : ℕ × ℕ × ℕ, inBoxNat p = true →
        (128 ≤ p.1 ∧ p.1 ≤ 384 ∧ 128 ≤ p.2.1 ∧ p.2.1 ≤ 384 ∧ 128 ≤ p.2.2 ∧ p.2.2 ≤ 384) ∧
        (∀ c : Fin 3, |(natToR3 p) c| ≤ 2) := by
      intro p hp
      dsimp only [inBoxNat, f10glz_inBoxNat] at hp
      simp only [Bool.and_eq_true, Nat.ble_eq] at hp
      rcases hp with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
      intro c
      fin_cases c
      · change |(natToR3 p) 0| ≤ 2
        rw [hNatCoord0 p, abs_le]
        have h1r : (128 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
        have h2r : (p.1 : ℝ) ≤ 384 := by exact_mod_cast h2
        constructor <;> linarith
      · change |(natToR3 p) 1| ≤ 2
        rw [hNatCoord1 p, abs_le]
        have h3r : (128 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast h3
        have h4r : (p.2.1 : ℝ) ≤ 384 := by exact_mod_cast h4
        constructor <;> linarith
      · change |(natToR3 p) 2| ≤ 2
        rw [hNatCoord2 p, abs_le]
        have h5r : (128 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast h5
        have h6r : (p.2.2 : ℝ) ≤ 384 := by exact_mod_cast h6
        constructor <;> linarith

    have hPolyEdgeGet : ∀ {α : Type} (L : List α) (idx : ℕ) (hidx : idx < L.length),
        ∃ hi_e : idx < (f10glz_polyEdgePairs L).length,
          (f10glz_polyEdgePairs L)[idx]'hi_e =
            (L[idx]'hidx, L[(idx + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))) := by
      intro α L idx hidx
      cases L with
      | nil => simp at hidx
      | cons hd tl =>
          dsimp only [f10glz_polyEdgePairs]
          have hi_e : idx < (List.zip (hd :: tl) (tl ++ [hd])).length := by
            simp at hidx ⊢
            omega
          refine ⟨hi_e, ?_⟩
          rw [List.getElem_zip]
          congr 1
          by_cases hlast : idx + 1 < (hd :: tl).length
          · have hrhs : (hd :: tl)[(idx + 1) % (hd :: tl).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                (hd :: tl)[idx + 1]'hlast := by
              congr 1
              exact Nat.mod_eq_of_lt hlast
            rw [hrhs]
            have hlt_tl : idx < tl.length := by simp only [List.length_cons] at hlast; omega
            rw [List.getElem_append_left hlt_tl]
            rfl
          · have heq : idx = tl.length := by simp at hidx hlast; omega
            subst heq
            have hrhs : (hd :: tl)[(tl.length + 1) % (hd :: tl).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
                (hd :: tl)[0]'(by simp) := by
              congr 1
              simp [Nat.mod_self]
            rw [hrhs]
            simp

    have hFormContra : ∀ (w0 w1 w2 C : ℝ) (gap : ℕ)
        (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
        (p0 p1 p2 p3 q0 q1 q2 q3 : ℕ × ℕ × ℕ)
        (u α β : ℝ) (x : R3),
        2 * (|w0| + |w1| + |w2|) < 4 * (gap : ℝ) →
        natSep4 a0 a1 a2 a3 b0 b1 b2 b3 gap = true →
        u ∈ Set.Icc (0 : ℝ) 1 →
        α ∈ Set.Icc (0 : ℝ) 1 →
        β ∈ Set.Icc (0 : ℝ) 1 →
        (a0 : ℝ) = 64 * (w0 * (natToR3 p0) 0 + w1 * (natToR3 p0) 1 + w2 * (natToR3 p0) 2) + C →
        (a1 : ℝ) = 64 * (w0 * (natToR3 p1) 0 + w1 * (natToR3 p1) 1 + w2 * (natToR3 p1) 2) + C →
        (a2 : ℝ) = 64 * (w0 * (natToR3 p2) 0 + w1 * (natToR3 p2) 1 + w2 * (natToR3 p2) 2) + C →
        (a3 : ℝ) = 64 * (w0 * (natToR3 p3) 0 + w1 * (natToR3 p3) 1 + w2 * (natToR3 p3) 2) + C →
        (b0 : ℝ) = 64 * (w0 * (natToR3 q0) 0 + w1 * (natToR3 q0) 1 + w2 * (natToR3 q0) 2) + C →
        (b1 : ℝ) = 64 * (w0 * (natToR3 q1) 0 + w1 * (natToR3 q1) 1 + w2 * (natToR3 q1) 2) + C →
        (b2 : ℝ) = 64 * (w0 * (natToR3 q2) 0 + w1 * (natToR3 q2) 1 + w2 * (natToR3 q2) 2) + C →
        (b3 : ℝ) = 64 * (w0 * (natToR3 q3) 0 + w1 * (natToR3 q3) 1 + w2 * (natToR3 q3) 2) + C →
        (∀ c : Fin 3, |x c - ((1 - α) * ((1 - u) * (natToR3 p0) c + u * (natToR3 p2) c) +
          α * ((1 - u) * (natToR3 p1) c + u * (natToR3 p3) c))| ≤ 1 / 256) →
        (∀ c : Fin 3, |x c - ((1 - β) * ((1 - u) * (natToR3 q0) c + u * (natToR3 q2) c) +
          β * ((1 - u) * (natToR3 q1) c + u * (natToR3 q3) c))| ≤ 1 / 256) →
        False := by
      intro w0 w1 w2 C gap a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 u α β x
        hL1 hSep hu hα hβ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hxB hxG
      let eB : Fin 3 → ℝ := fun c =>
        (1 - α) * ((1 - u) * (natToR3 p0) c + u * (natToR3 p2) c) +
          α * ((1 - u) * (natToR3 p1) c + u * (natToR3 p3) c)
      let eG : Fin 3 → ℝ := fun c =>
        (1 - β) * ((1 - u) * (natToR3 q0) c + u * (natToR3 q2) c) +
          β * ((1 - u) * (natToR3 q1) c + u * (natToR3 q3) c)
      let ΦB : ℝ := w0 * eB 0 + w1 * eB 1 + w2 * eB 2
      let ΦG : ℝ := w0 * eG 0 + w1 * eG 1 + w2 * eG 2
      let Φx : ℝ := w0 * x 0 + w1 * x 1 + w2 * x 2
      have hCombA : 64 * ΦB + C =
          ((1 - α) * (1 - u)) * (a0 : ℝ) + (α * (1 - u)) * (a1 : ℝ) +
          ((1 - α) * u) * (a2 : ℝ) + (α * u) * (a3 : ℝ) := by
        rw [ha0, ha1, ha2, ha3]
        dsimp only [ΦB, eB]
        ring
      have hCombB : 64 * ΦG + C =
          ((1 - β) * (1 - u)) * (b0 : ℝ) + (β * (1 - u)) * (b1 : ℝ) +
          ((1 - β) * u) * (b2 : ℝ) + (β * u) * (b3 : ℝ) := by
        rw [hb0, hb1, hb2, hb3]
        dsimp only [ΦG, eG]
        ring
      let maxA : ℕ := max (max a0 a1) (max a2 a3)
      let minA : ℕ := min (min a0 a1) (min a2 a3)
      let maxB : ℕ := max (max b0 b1) (max b2 b3)
      let minB : ℕ := min (min b0 b1) (min b2 b3)
      have hA_lo : (minA : ℝ) ≤ 64 * ΦB + C := by
        have hm0 : (minA : ℝ) ≤ a0 := by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
        have hm1 : (minA : ℝ) ≤ a1 := by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
        have hm2 : (minA : ℝ) ≤ a2 := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
        have hm3 : (minA : ℝ) ≤ a3 := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
        have hw00 : 0 ≤ (1 - α) * (1 - u) := mul_nonneg (by linarith [hα.2]) (by linarith [hu.2])
        have hw10 : 0 ≤ α * (1 - u) := mul_nonneg hα.1 (by linarith [hu.2])
        have hw01 : 0 ≤ (1 - α) * u := mul_nonneg (by linarith [hα.2]) hu.1
        have hw11 : 0 ≤ α * u := mul_nonneg hα.1 hu.1
        have hsum : (1 - α) * (1 - u) + α * (1 - u) + (1 - α) * u + α * u = 1 := by ring
        rw [hCombA]
        nlinarith
      have hA_hi : 64 * ΦB + C ≤ (maxA : ℝ) := by
        have hm0 : (a0 : ℝ) ≤ maxA := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
        have hm1 : (a1 : ℝ) ≤ maxA := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
        have hm2 : (a2 : ℝ) ≤ maxA := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
        have hm3 : (a3 : ℝ) ≤ maxA := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
        have hw00 : 0 ≤ (1 - α) * (1 - u) := mul_nonneg (by linarith [hα.2]) (by linarith [hu.2])
        have hw10 : 0 ≤ α * (1 - u) := mul_nonneg hα.1 (by linarith [hu.2])
        have hw01 : 0 ≤ (1 - α) * u := mul_nonneg (by linarith [hα.2]) hu.1
        have hw11 : 0 ≤ α * u := mul_nonneg hα.1 hu.1
        have hsum : (1 - α) * (1 - u) + α * (1 - u) + (1 - α) * u + α * u = 1 := by ring
        rw [hCombA]
        nlinarith
      have hB_lo : (minB : ℝ) ≤ 64 * ΦG + C := by
        have hm0 : (minB : ℝ) ≤ b0 := by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
        have hm1 : (minB : ℝ) ≤ b1 := by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
        have hm2 : (minB : ℝ) ≤ b2 := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
        have hm3 : (minB : ℝ) ≤ b3 := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
        have hw00 : 0 ≤ (1 - β) * (1 - u) := mul_nonneg (by linarith [hβ.2]) (by linarith [hu.2])
        have hw10 : 0 ≤ β * (1 - u) := mul_nonneg hβ.1 (by linarith [hu.2])
        have hw01 : 0 ≤ (1 - β) * u := mul_nonneg (by linarith [hβ.2]) hu.1
        have hw11 : 0 ≤ β * u := mul_nonneg hβ.1 hu.1
        have hsum : (1 - β) * (1 - u) + β * (1 - u) + (1 - β) * u + β * u = 1 := by ring
        rw [hCombB]
        nlinarith
      have hB_hi : 64 * ΦG + C ≤ (maxB : ℝ) := by
        have hm0 : (b0 : ℝ) ≤ maxB := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
        have hm1 : (b1 : ℝ) ≤ maxB := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
        have hm2 : (b2 : ℝ) ≤ maxB := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
        have hm3 : (b3 : ℝ) ≤ maxB := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
        have hw00 : 0 ≤ (1 - β) * (1 - u) := mul_nonneg (by linarith [hβ.2]) (by linarith [hu.2])
        have hw10 : 0 ≤ β * (1 - u) := mul_nonneg hβ.1 (by linarith [hu.2])
        have hw01 : 0 ≤ (1 - β) * u := mul_nonneg (by linarith [hβ.2]) hu.1
        have hw11 : 0 ≤ β * u := mul_nonneg hβ.1 hu.1
        have hsum : (1 - β) * (1 - u) + β * (1 - u) + (1 - β) * u + β * u = 1 := by ring
        rw [hCombB]
        nlinarith
      have hErrB : |Φx - ΦB| ≤ (|w0| + |w1| + |w2|) / 256 := by
        have heq : Φx - ΦB = w0 * (x 0 - eB 0) + w1 * (x 1 - eB 1) + w2 * (x 2 - eB 2) := by
          dsimp only [Φx, ΦB]; ring
        rw [heq]
        have htri1 := abs_add_le (w0 * (x 0 - eB 0) + w1 * (x 1 - eB 1)) (w2 * (x 2 - eB 2))
        have htri2 := abs_add_le (w0 * (x 0 - eB 0)) (w1 * (x 1 - eB 1))
        rw [abs_mul, abs_mul] at htri2
        rw [abs_mul] at htri1
        have hd0 : |w0| * |x 0 - eB 0| ≤ |w0| * (1 / 256) :=
          mul_le_mul_of_nonneg_left (hxB 0) (abs_nonneg _)
        have hd1 : |w1| * |x 1 - eB 1| ≤ |w1| * (1 / 256) :=
          mul_le_mul_of_nonneg_left (hxB 1) (abs_nonneg _)
        have hd2 : |w2| * |x 2 - eB 2| ≤ |w2| * (1 / 256) :=
          mul_le_mul_of_nonneg_left (hxB 2) (abs_nonneg _)
        linarith
      have hErrG : |Φx - ΦG| ≤ (|w0| + |w1| + |w2|) / 256 := by
        have heq : Φx - ΦG = w0 * (x 0 - eG 0) + w1 * (x 1 - eG 1) + w2 * (x 2 - eG 2) := by
          dsimp only [Φx, ΦG]; ring
        rw [heq]
        have htri1 := abs_add_le (w0 * (x 0 - eG 0) + w1 * (x 1 - eG 1)) (w2 * (x 2 - eG 2))
        have htri2 := abs_add_le (w0 * (x 0 - eG 0)) (w1 * (x 1 - eG 1))
        rw [abs_mul, abs_mul] at htri2
        rw [abs_mul] at htri1
        have hd0 : |w0| * |x 0 - eG 0| ≤ |w0| * (1 / 256) :=
          mul_le_mul_of_nonneg_left (hxG 0) (abs_nonneg _)
        have hd1 : |w1| * |x 1 - eG 1| ≤ |w1| * (1 / 256) :=
          mul_le_mul_of_nonneg_left (hxG 1) (abs_nonneg _)
        have hd2 : |w2| * |x 2 - eG 2| ≤ |w2| * (1 / 256) :=
          mul_le_mul_of_nonneg_left (hxG 2) (abs_nonneg _)
        linarith
      have hbB := abs_le.mp hErrB
      have hbG := abs_le.mp hErrG
      dsimp only [natSep4, f10glz_natSep4] at hSep
      simp only [Bool.or_eq_true, Nat.ble_eq] at hSep
      rcases hSep with hAB | hBA
      · have hAB_r : (maxA : ℝ) + (gap : ℝ) ≤ (minB : ℝ) := by exact_mod_cast hAB
        linarith
      · have hBA_r : (maxB : ℝ) + (gap : ℝ) ≤ (minA : ℝ) := by exact_mod_cast hBA
        linarith

    let B_seq : ℕ → List R3 := fun k => (B_natSeq k).map natToR3
    let G_seq : ℕ → List R3 := fun k => (G_natSeq k).map natToR3
    refine ⟨B_seq, G_seq, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [B_seq, frame10BlueVerts]
      rw [← hInitB, List.map_map]
      rfl
    · dsimp only [G_seq, frame10GreenVerts]
      rw [← hInitG, List.map_map]
      rfl
    · dsimp only [B_seq]
      rw [hEndB, List.map_replicate]
      congr 1
    · intro k hk
      have hk_mem : k ∈ List.range 11 := List.mem_range.mpr (by omega)
      have hk_ok := List.all_eq_true.mp hMetaCert k hk_mem
      simp only [Bool.and_eq_true, beq_iff_eq] at hk_ok
      rcases hk_ok with ⟨⟨⟨hLenB, hLenG⟩, hBoxB⟩, hBoxG⟩
      refine ⟨by simp [B_seq, hLenB], by simp [G_seq, hLenG], ?_, ?_⟩
      · intro v hv c
        rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
        exact (hInBoxBounds p (List.all_eq_true.mp hBoxB p hp)).2 c
      · intro v hv c
        rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
        exact (hInBoxBounds p (List.all_eq_true.mp hBoxG p hp)).2 c
    · intro k hk u hu Bu Gu ⟨iv, hiv⟩ α hα ⟨jv, hjv⟩ β hβ x y hx hy hxy
      subst hxy
      have hk0_ok := List.all_eq_true.mp hMetaCert k (List.mem_range.mpr (by omega))
      have hk1_ok := List.all_eq_true.mp hMetaCert (k + 1) (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true, beq_iff_eq] at hk0_ok hk1_ok
      rcases hk0_ok with ⟨⟨⟨hLenBa, hLenGa⟩, hBoxBa⟩, hBoxGa⟩
      rcases hk1_ok with ⟨⟨⟨hLenBb, hLenGb⟩, hBoxBb⟩, hBoxGb⟩
      have hStepOk := List.all_eq_true.mp hSepCert k (List.mem_range.mpr hk)

      set Ba := B_natSeq k
      set Bb := B_natSeq (k + 1)
      set Ga := G_natSeq k
      set Gb := G_natSeq (k + 1)
      have hLenBu : Bu.length = 23 := by
        dsimp only [Bu, B_seq, lerpPoly]
        rw [List.length_zipWith, List.length_map, List.length_map]
        change min Ba.length Bb.length = 23
        rw [hLenBa, hLenBb, min_self]
      have hLenGu : Gu.length = 58 := by
        dsimp only [Gu, G_seq, lerpPoly]
        rw [List.length_zipWith, List.length_map, List.length_map]
        change min Ga.length Gb.length = 58
        rw [hLenGa, hLenGb, min_self]
      have hi23 : iv < 23 := hLenBu ▸ hiv
      have hj58 : jv < 58 := hLenGu ▸ hjv

      let p0 := Ba[iv]'(hLenBa.symm ▸ hi23)
      let p1 := Ba[(iv + 1) % 23]'(hLenBa.symm ▸ Nat.mod_lt _ (by decide))
      let p2 := Bb[iv]'(hLenBb.symm ▸ hi23)
      let p3 := Bb[(iv + 1) % 23]'(hLenBb.symm ▸ Nat.mod_lt _ (by decide))
      let q0 := Ga[jv]'(hLenGa.symm ▸ hj58)
      let q1 := Ga[(jv + 1) % 58]'(hLenGa.symm ▸ Nat.mod_lt _ (by decide))
      let q2 := Gb[jv]'(hLenGb.symm ▸ hj58)
      let q3 := Gb[(jv + 1) % 58]'(hLenGb.symm ▸ Nat.mod_lt _ (by decide))

      obtain ⟨hi_ea, hea_eq⟩ := hPolyEdgeGet Ba iv (hLenBa.symm ▸ hi23)
      obtain ⟨hi_eb, heb_eq⟩ := hPolyEdgeGet Bb iv (hLenBb.symm ▸ hi23)
      obtain ⟨hj_ga, hga_eq⟩ := hPolyEdgeGet Ga jv (hLenGa.symm ▸ hj58)
      obtain ⟨hj_gb, hgb_eq⟩ := hPolyEdgeGet Gb jv (hLenGb.symm ▸ hj58)

      have heb_mem : ((p0, p1), (p2, p3)) ∈ List.zip (f10glz_polyEdgePairs Ba) (f10glz_polyEdgePairs Bb) := by
        have hiz : iv < (List.zip (f10glz_polyEdgePairs Ba) (f10glz_polyEdgePairs Bb)).length := by
          rw [List.length_zip]; exact lt_min hi_ea hi_eb
        have hget : (List.zip (f10glz_polyEdgePairs Ba) (f10glz_polyEdgePairs Bb))[iv]'hiz = ((p0, p1), (p2, p3)) := by
          rw [List.getElem_zip, hea_eq, heb_eq]
          dsimp only [p0, p1, p2, p3]
          congr 2 <;> [congr 1; congr 1] <;> simp [hLenBa, hLenBb]
        rw [← hget]
        exact List.getElem_mem hiz

      have heg_mem : ((q0, q1), (q2, q3)) ∈ List.zip (f10glz_polyEdgePairs Ga) (f10glz_polyEdgePairs Gb) := by
        have hjz : jv < (List.zip (f10glz_polyEdgePairs Ga) (f10glz_polyEdgePairs Gb)).length := by
          rw [List.length_zip]; exact lt_min hj_ga hj_gb
        have hget : (List.zip (f10glz_polyEdgePairs Ga) (f10glz_polyEdgePairs Gb))[jv]'hjz = ((q0, q1), (q2, q3)) := by
          rw [List.getElem_zip, hga_eq, hgb_eq]
          dsimp only [q0, q1, q2, q3]
          congr 2 <;> [congr 1; congr 1] <;> simp [hLenGa, hLenGb]
        rw [← hget]
        exact List.getElem_mem hjz

      have hQuadOk : sepQuadQuad6Nat p0 p1 p2 p3 q0 q1 q2 q3 = true := by
        dsimp only [f10glz_sepStep6NatBool] at hStepOk
        have h1 := List.all_eq_true.mp hStepOk _ heb_mem
        exact List.all_eq_true.mp h1 _ heg_mem

      have hBu0 : ∀ c : Fin 3, (Bu[iv]'hiv) c =
          (1 - u) * (natToR3 p0) c + u * (natToR3 p2) c := by
        intro c
        have hget : Bu[iv]'hiv = (1 - u) • natToR3 p0 + u • natToR3 p2 := by
          dsimp only [Bu, B_seq, lerpPoly, p0, p2, Ba, Bb]
          simp only [List.getElem_zipWith, List.getElem_map]
        rw [hget]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hBu1 : ∀ c : Fin 3,
          (Bu[(iv + 1) % Bu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))) c =
          (1 - u) * (natToR3 p1) c + u * (natToR3 p3) c := by
        intro c
        have hget : Bu[(iv + 1) % Bu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)) =
            (1 - u) • natToR3 p1 + u • natToR3 p3 := by
          have hget0 : Bu[(iv + 1) % Bu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)) =
              Bu[(iv + 1) % 23]'(by rw [hLenBu]; exact Nat.mod_lt _ (by decide)) := by
            congr 1
            rw [hLenBu]
          rw [hget0]
          dsimp only [Bu, B_seq, lerpPoly, p1, p3, Ba, Bb]
          simp only [List.getElem_zipWith, List.getElem_map]
        rw [hget]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hGu0 : ∀ c : Fin 3, (Gu[jv]'hjv) c =
          (1 - u) * (natToR3 q0) c + u * (natToR3 q2) c := by
        intro c
        have hget : Gu[jv]'hjv = (1 - u) • natToR3 q0 + u • natToR3 q2 := by
          dsimp only [Gu, G_seq, lerpPoly, q0, q2, Ga, Gb]
          simp only [List.getElem_zipWith, List.getElem_map]
        rw [hget]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hGu1 : ∀ c : Fin 3,
          (Gu[(jv + 1) % Gu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv))) c =
          (1 - u) * (natToR3 q1) c + u * (natToR3 q3) c := by
        intro c
        have hget : Gu[(jv + 1) % Gu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) =
            (1 - u) • natToR3 q1 + u • natToR3 q3 := by
          have hget0 : Gu[(jv + 1) % Gu.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) =
              Gu[(jv + 1) % 58]'(by rw [hLenGu]; exact Nat.mod_lt _ (by decide)) := by
            congr 1
            rw [hLenGu]
          rw [hget0]
          dsimp only [Gu, G_seq, lerpPoly, q1, q3, Ga, Gb]
          simp only [List.getElem_zipWith, List.getElem_map]
        rw [hget]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

      have hx' : ∀ c : Fin 3, |x c - ((1 - α) * ((1 - u) * (natToR3 p0) c + u * (natToR3 p2) c) +
          α * ((1 - u) * (natToR3 p1) c + u * (natToR3 p3) c))| ≤ 1 / 256 := by
        intro c; simpa only [hBu0 c, hBu1 c] using hx c
      have hy' : ∀ c : Fin 3, |x c - ((1 - β) * ((1 - u) * (natToR3 q0) c + u * (natToR3 q2) c) +
          β * ((1 - u) * (natToR3 q1) c + u * (natToR3 q3) c))| ≤ 1 / 256 := by
        intro c; simpa only [hGu0 c, hGu1 c] using hy c

      have hp0_b := (hInBoxBounds p0 (List.all_eq_true.mp hBoxBa p0 (List.getElem_mem _))).1
      have hp1_b := (hInBoxBounds p1 (List.all_eq_true.mp hBoxBa p1 (List.getElem_mem _))).1
      have hp2_b := (hInBoxBounds p2 (List.all_eq_true.mp hBoxBb p2 (List.getElem_mem _))).1
      have hp3_b := (hInBoxBounds p3 (List.all_eq_true.mp hBoxBb p3 (List.getElem_mem _))).1
      have hq0_b := (hInBoxBounds q0 (List.all_eq_true.mp hBoxGa q0 (List.getElem_mem _))).1
      have hq1_b := (hInBoxBounds q1 (List.all_eq_true.mp hBoxGa q1 (List.getElem_mem _))).1
      have hq2_b := (hInBoxBounds q2 (List.all_eq_true.mp hBoxGb q2 (List.getElem_mem _))).1
      have hq3_b := (hInBoxBounds q3 (List.all_eq_true.mp hBoxGb q3 (List.getElem_mem _))).1

      have hf0 : ∀ r : ℕ × ℕ × ℕ,
          (r.1 : ℝ) = 64 * (1 * (natToR3 r) 0 + 0 * (natToR3 r) 1 + 0 * (natToR3 r) 2) + 256 := by
        intro r; rw [hNatCoord0 r]; ring
      have hf1 : ∀ r : ℕ × ℕ × ℕ,
          (r.2.1 : ℝ) = 64 * (0 * (natToR3 r) 0 + 1 * (natToR3 r) 1 + 0 * (natToR3 r) 2) + 256 := by
        intro r; rw [hNatCoord1 r]; ring
      have hf2 : ∀ r : ℕ × ℕ × ℕ,
          (r.2.2 : ℝ) = 64 * (0 * (natToR3 r) 0 + 0 * (natToR3 r) 1 + 1 * (natToR3 r) 2) + 256 := by
        intro r; rw [hNatCoord2 r]; ring
      have hf3 : ∀ r : ℕ × ℕ × ℕ,
          ((r.1 + r.2.1 : ℕ) : ℝ) = 64 * (1 * (natToR3 r) 0 + 1 * (natToR3 r) 1 + 0 * (natToR3 r) 2) + 512 := by
        intro r; push_cast; rw [hNatCoord0 r, hNatCoord1 r]; ring
      have hf4 : ∀ r : ℕ × ℕ × ℕ, r.2.1 ≤ 384 →
          ((r.1 + 512 - r.2.1 : ℕ) : ℝ) =
            64 * (1 * (natToR3 r) 0 + (-1) * (natToR3 r) 1 + 0 * (natToR3 r) 2) + 512 := by
        intro r hr
        rw [Nat.cast_sub (by omega : r.2.1 ≤ r.1 + 512)]
        push_cast
        rw [hNatCoord0 r, hNatCoord1 r]
        ring
      have hf5 : ∀ r : ℕ × ℕ × ℕ, r.2.2 ≤ 384 →
          ((r.1 + r.2.1 + 512 - r.2.2 : ℕ) : ℝ) =
            64 * (1 * (natToR3 r) 0 + 1 * (natToR3 r) 1 + (-1) * (natToR3 r) 2) + 768 := by
        intro r hr
        rw [Nat.cast_sub (by omega : r.2.2 ≤ r.1 + r.2.1 + 512)]
        push_cast
        rw [hNatCoord0 r, hNatCoord1 r, hNatCoord2 r]
        ring

      dsimp only [sepQuadQuad6Nat, f10glz_sepQuadQuad6Nat] at hQuadOk
      simp only [Bool.or_eq_true] at hQuadOk
      rcases hQuadOk with ((((hc0 | hc1) | hc2) | hc3) | hc4) | hc5
      · exact hFormContra 1 0 0 256 1 _ _ _ _ _ _ _ _ p0 p1 p2 p3 q0 q1 q2 q3 u α β x
          (by norm_num) hc0 hu hα hβ
          (hf0 p0) (hf0 p1) (hf0 p2) (hf0 p3) (hf0 q0) (hf0 q1) (hf0 q2) (hf0 q3) hx' hy'
      · exact hFormContra 0 1 0 256 1 _ _ _ _ _ _ _ _ p0 p1 p2 p3 q0 q1 q2 q3 u α β x
          (by norm_num) hc1 hu hα hβ
          (hf1 p0) (hf1 p1) (hf1 p2) (hf1 p3) (hf1 q0) (hf1 q1) (hf1 q2) (hf1 q3) hx' hy'
      · exact hFormContra 0 0 1 256 1 _ _ _ _ _ _ _ _ p0 p1 p2 p3 q0 q1 q2 q3 u α β x
          (by norm_num) hc2 hu hα hβ
          (hf2 p0) (hf2 p1) (hf2 p2) (hf2 p3) (hf2 q0) (hf2 q1) (hf2 q2) (hf2 q3) hx' hy'
      · exact hFormContra 1 1 0 512 2 _ _ _ _ _ _ _ _ p0 p1 p2 p3 q0 q1 q2 q3 u α β x
          (by norm_num) hc3 hu hα hβ
          (hf3 p0) (hf3 p1) (hf3 p2) (hf3 p3) (hf3 q0) (hf3 q1) (hf3 q2) (hf3 q3) hx' hy'
      · exact hFormContra 1 (-1) 0 512 2 _ _ _ _ _ _ _ _ p0 p1 p2 p3 q0 q1 q2 q3 u α β x
          (by norm_num) hc4 hu hα hβ
          (hf4 p0 hp0_b.2.2.2.1) (hf4 p1 hp1_b.2.2.2.1) (hf4 p2 hp2_b.2.2.2.1) (hf4 p3 hp3_b.2.2.2.1)
          (hf4 q0 hq0_b.2.2.2.1) (hf4 q1 hq1_b.2.2.2.1) (hf4 q2 hq2_b.2.2.2.1) (hf4 q3 hq3_b.2.2.2.1)
          hx' hy'
      · exact hFormContra 1 1 (-1) 768 2 _ _ _ _ _ _ _ _ p0 p1 p2 p3 q0 q1 q2 q3 u α β x
          (by norm_num) hc5 hu hα hβ
          (hf5 p0 hp0_b.2.2.2.2.2) (hf5 p1 hp1_b.2.2.2.2.2) (hf5 p2 hp2_b.2.2.2.2.2) (hf5 p3 hp3_b.2.2.2.2.2)
          (hf5 q0 hq0_b.2.2.2.2.2) (hf5 q1 hq1_b.2.2.2.2.2) (hf5 q2 hq2_b.2.2.2.2.2) (hf5 q3 hq3_b.2.2.2.2.2)
          hx' hy'

  
  
  
  obtain ⟨B_seq, G_seq, hB0, hG0, hB10_end, hMeta, hSep⟩ := hTenStep

  have hLerpMem : ∀ (L₁ L₂ : List R3) (u : ℝ) (w : R3),
      w ∈ lerpPoly L₁ L₂ u → ∃ a ∈ L₁, ∃ b ∈ L₂, w = (1 - u) • a + u • b := by
    intro L₁
    induction L₁ with
    | nil => intro L₂ u w hw; simp [lerpPoly] at hw
    | cons a as ih =>
        intro L₂ u w hw
        cases L₂ with
        | nil => simp [lerpPoly] at hw
        | cons b bs =>
            simp only [lerpPoly, List.zipWith_cons_cons, List.mem_cons] at hw
            rcases hw with rfl | hrest
            · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
            · obtain ⟨a', ha', b', hb', rfl⟩ := ih bs u w hrest
              exact ⟨a', List.mem_cons_of_mem a ha', b', List.mem_cons_of_mem b hb', rfl⟩

  have hLerpBox : ∀ (L₁ L₂ : List R3) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      (∀ v ∈ L₁, ∀ c : Fin 3, |v c| ≤ 2) →
      (∀ v ∈ L₂, ∀ c : Fin 3, |v c| ≤ 2) →
      ∀ w ∈ lerpPoly L₁ L₂ u, ∀ c : Fin 3, |w c| ≤ 2 := by
    intro L₁ L₂ u hu h1 h2 w hw c
    obtain ⟨a, ha, b, hb, rfl⟩ := hLerpMem L₁ L₂ u w hw
    have ha_c := abs_le.mp (h1 a ha c)
    have hb_c := abs_le.mp (h2 b hb c)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith [hu.1, hu.2]

  have hStepEq : ∀ k : ℕ, k < 10 →
      gaussLinking (smoothCornerRound (G_seq (k + 1)) (1 / 1024 : ℝ))
          (smoothCornerRound (B_seq (k + 1)) (1 / 1024 : ℝ)) =
        gaussLinking (smoothCornerRound (G_seq k) (1 / 1024 : ℝ))
          (smoothCornerRound (B_seq k) (1 / 1024 : ℝ)) := by
    intro k hk
    obtain ⟨hLenBk, hLenGk, hBoxBk, hBoxGk⟩ := hMeta k (by omega)
    obtain ⟨hLenBk1, hLenGk1, hBoxBk1, hBoxGk1⟩ := hMeta (k + 1) (by omega)
    have hLenG_eq : (G_seq k).length = (G_seq (k + 1)).length := by omega
    have hLenB_eq : (B_seq k).length = (B_seq (k + 1)).length := by omega
    obtain ⟨hSmG, hPerG⟩ := hLerpSmoothAndPer (G_seq k) (G_seq (k + 1)) (by omega) hLenG_eq
    obtain ⟨hSmB, hPerB⟩ := hLerpSmoothAndPer (B_seq k) (B_seq (k + 1)) (by omega) hLenB_eq
    let γ₁ : ℝ × ℝ → R3 := fun p => smoothCornerRound (lerpPoly (G_seq k) (G_seq (k + 1)) p.1) (1 / 1024 : ℝ) p.2
    let γ₂ : ℝ × ℝ → R3 := fun p => smoothCornerRound (lerpPoly (B_seq k) (B_seq (k + 1)) p.1) (1 / 1024 : ℝ) p.2
    have hDisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂ (u, t) := by
      intro u hu s t
      have hLenBu : 1 ≤ (lerpPoly (B_seq k) (B_seq (k + 1)) u).length := by
        simp [lerpPoly, List.length_zipWith, hLenBk, hLenBk1]
      have hLenGu : 1 ≤ (lerpPoly (G_seq k) (G_seq (k + 1)) u).length := by
        simp [lerpPoly, List.length_zipWith, hLenGk, hLenGk1]
      obtain ⟨i, α, hα, hx⟩ := hEdgeApprox (lerpPoly (B_seq k) (B_seq (k + 1)) u) hLenBu
        (hLerpBox (B_seq k) (B_seq (k + 1)) u hu hBoxBk hBoxBk1) t
      obtain ⟨j, β, hβ, hy⟩ := hEdgeApprox (lerpPoly (G_seq k) (G_seq (k + 1)) u) hLenGu
        (hLerpBox (G_seq k) (G_seq (k + 1)) u hu hBoxGk hBoxGk1) s
      exact (hSep k hk u hu i α hα j β hβ (γ₂ (u, t)) (γ₁ (u, s)) hx hy).symm
    have hInv := hGauss γ₁ γ₂ hSmG hPerG hSmB hPerB hDisj
    dsimp only [γ₁, γ₂] at hInv
    rw [hLerp1 (G_seq k) (G_seq (k + 1)) hLenG_eq,
        hLerp1 (B_seq k) (B_seq (k + 1)) hLenB_eq,
        hLerp0 (G_seq k) (G_seq (k + 1)) hLenG_eq,
        hLerp0 (B_seq k) (B_seq (k + 1)) hLenB_eq] at hInv
    exact hInv

  have hChain10 : ∀ m : ℕ, m ≤ 10 →
      gaussLinking (smoothCornerRound (G_seq 0) (1 / 1024 : ℝ))
          (smoothCornerRound (B_seq 0) (1 / 1024 : ℝ)) =
        gaussLinking (smoothCornerRound (G_seq m) (1 / 1024 : ℝ))
          (smoothCornerRound (B_seq m) (1 / 1024 : ℝ)) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [ih (by omega), (hStepEq m (by omega)).symm]

  have hFinal := hChain10 10 (by decide)
  rw [hG0, hB0, ← hChk10.2, ← hChk10.1, hB10_end] at hFinal
  rw [hFinal]
  exact hConstZero (smoothCornerRound (G_seq 10) (1 / 1024 : ℝ)) 23 (q64ToR3 (0, 0, 16)) (by decide)


theorem frame8_slide2_and_swave_to_frame10 (hAvoidIso : AvoidPLChainIsoProp)
    (hBand : GeneralBandSumStepProp)
    (B₈ G₈ : Knot) (hChk8 : IsFrame8Checkpoint B₈ G₈) :
    ∃ B₁₀ G₁₀ : Knot,
      IsFrame10Checkpoint B₁₀ G₁₀ ∧
      RBGAnnulusChain B₈ (-2) G₈ 0 B₁₀ 0 G₁₀ 0 ∧
      gaussLinking G₁₀.curve B₁₀.curve = 0 :=
by
  have hChain_trans : ∀ {B₁ G₁ B₂ G₂ B₃ G₃ : Knot} {b₁ g₁ b₂ g₂ b₃ g₃ : ℤ},
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
      RBGAnnulusChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃ →
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃ := by
    intro B₁ G₁ B₂ G₂ B₃ G₃ b₁ g₁ b₂ g₂ b₃ g₃ h₁ h₂
    induction h₁ with
    | refl => exact h₂
    | step _ _ _ _ _ _ _ _ _ _ _ _ hStep _ ih =>
        exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (ih h₂)
  have hSliceSmooth : ∀ (f : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun (_ : ℝ) (θ : ℝ) => f θ)) →
      ContDiff ℝ (⊤ : ℕ∞) f := by
    intro f hf
    have hPair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
      (contDiff_const (c := (0 : ℝ))).prodMk contDiff_id
    exact hf.comp hPair
  have hMkConstKnot : ∀ (n : ℕ) (L : List R3),
      L.length = n →
      IsSimplePoly L →
      ValidRoundingRadius L (1 / 1024 : ℝ) →
      ∃ K : Knot, K.curve = smoothCornerRound L (1 / 1024 : ℝ) := by
    intro n L hLen0 hSimp hValid
    have hFam : IsSmoothKnotFamily
        (fun _ θ => smoothCornerRound L (1 / 1024 : ℝ) θ) :=
      parametric_corner_round_knot_family n (fun _ => L) (fun _ => (1 / 1024 : ℝ))
        (fun _ => hLen0)
        (fun _ => contDiff_const)
        contDiff_const
        (fun _ => by constructor <;> norm_num)
        (fun _ _ => hSimp)
        (fun _ _ => hValid)
    rcases hFam with ⟨hUncurry, hPer, hInj, hImm⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨{
      curve := smoothCornerRound L (1 / 1024 : ℝ)
      smooth := hSliceSmooth (smoothCornerRound L (1 / 1024 : ℝ)) hUncurry
      periodic := hPer 0 h0
      injOn := hInj 0 h0
      immersion := hImm 0 h0
    }, rfl⟩
  rcases frame8_to_b8prep_avoid_chain with ⟨hSimp_prep, hValid_prep, hStep1_fn⟩
  rcases b8after_swave_to_frame10_chain with
    ⟨hSimp_after, hValid_after, hSimp_b10, hValid_b10, hSimp_g10, hValid_g10, hChain3_fn⟩
  have hLen_prep : b8PrepVerts.length = 28 := by
    change (b8PrepQ64.map q64ToR3).length = 28
    rw [List.length_map]
    decide
  have hLen_after : b8AfterSlideVerts.length = 47 := by
    change (b8AfterSlideQ64.map q64ToR3).length = 47
    rw [List.length_map]
    decide
  have hLen_b10 : frame10BlueVerts.length = 23 := by
    change (frame10BlueQ64.map q64ToR3).length = 23
    rw [List.length_map]
    decide
  have hLen_g10 : frame10GreenVerts.length = 58 := by
    change (frame10GreenQ64.map q64ToR3).length = 58
    rw [List.length_map]
    decide
  obtain ⟨B₈_prep, hB8_prep⟩ := hMkConstKnot 28 b8PrepVerts hLen_prep hSimp_prep hValid_prep
  obtain ⟨B_after, hB_after⟩ := hMkConstKnot 47 b8AfterSlideVerts hLen_after hSimp_after hValid_after
  obtain ⟨B₁₀, hB10⟩ := hMkConstKnot 23 frame10BlueVerts hLen_b10 hSimp_b10 hValid_b10
  obtain ⟨G₁₀, hG10⟩ := hMkConstKnot 58 frame10GreenVerts hLen_g10 hSimp_g10 hValid_g10
  have hChk10 : IsFrame10Checkpoint B₁₀ G₁₀ := ⟨hB10, hG10⟩
  have hStep1 : RBGAnnulusStep B₈ (-2) G₈ 0 B₈_prep (-2) G₈ 0 :=
    hStep1_fn hAvoidIso B₈ G₈ B₈_prep hChk8 hB8_prep
  have hChain2 : RBGAnnulusChain B₈_prep (-2) G₈ 0 B_after 0 G₈ 0 :=
    b8prep_slide2_to_b8after hAvoidIso hBand B₈_prep G₈ B_after
      hSimp_prep hValid_prep hSimp_after hValid_after hB8_prep hChk8.2 hB_after
  have hChain3 : RBGAnnulusChain B_after 0 G₈ 0 B₁₀ 0 G₁₀ 0 :=
    hChain3_fn hAvoidIso B_after G₈ B₁₀ G₁₀ hB_after hChk8.2 hChk10
  have hChain_total : RBGAnnulusChain B₈ (-2) G₈ 0 B₁₀ 0 G₁₀ 0 :=
    RBGAnnulusChain.step B₈ (-2) G₈ 0 B₈_prep (-2) G₈ 0 B₁₀ 0 G₁₀ 0
      hStep1 (hChain_trans hChain2 hChain3)
  have hLk10 : gaussLinking G₁₀.curve B₁₀.curve = 0 :=
    frame10_gauss_linking_zero B₁₀ G₁₀ hChk10
  exact ⟨B₁₀, G₁₀, hChk10, hChain_total, hLk10⟩


theorem ambient_isotopy_preserves_zero_gauss_linking (hGauss : RBGGaussHomotopyInv)
    (B₁ G₁ B₂ G₂ : Knot)
    (hDisj : Disjoint (Set.range B₁.curve) (Set.range G₁.curve))
    (Ψ : AmbientIsotopy)
    (hB : Ψ.H 1 '' Set.range B₁.curve = Set.range B₂.curve)
    (hG : Ψ.H 1 '' Set.range G₁.curve = Set.range G₂.curve)
    (hLk : gaussLinking G₁.curve B₁.curve = 0) :
    gaussLinking G₂.curve B₂.curve = 0 :=
by
  let P : ℝ := 2 * Real.pi
  have hP_pos : 0 < P := Real.two_pi_pos
  have h_top_succ : ((⊤ : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 := by simp
  have h_contDiff_deriv_R3 : ∀ {f : ℝ → R3},
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    intro f hf
    rw [h_top_succ] at hf
    exact (contDiff_succ_iff_deriv.mp hf).2.2
  have h_contDiff_deriv_R : ∀ {f : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    intro f hf
    rw [h_top_succ] at hf
    exact (contDiff_succ_iff_deriv.mp hf).2.2
  
  have hH1_sm : ContDiff ℝ (⊤ : ℕ∞) (Ψ.H 1) :=
    Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hHinv1_sm : ContDiff ℝ (⊤ : ℕ∞) (Ψ.Hinv 1) :=
    Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have h_mk_push : ∀ K : Knot, ∃ K_push : Knot, K_push.curve = fun θ => Ψ.H 1 (K.curve θ) := by
    intro K
    refine ⟨{
      curve := fun θ => Ψ.H 1 (K.curve θ)
      smooth := hH1_sm.comp K.smooth
      periodic := fun t => congrArg (Ψ.H 1) (K.periodic t)
      injOn := by
        intro s hs t ht hst
        have hsub : K.curve s = K.curve t := by
          have h1 := congrArg (Ψ.Hinv 1) hst
          rw [Ψ.inv_left 1, Ψ.inv_left 1] at h1
          exact h1
        exact K.injOn hs ht hsub
      immersion := by
        intro t h0
        let γ : ℝ → R3 := fun s => Ψ.H 1 (K.curve s)
        have hγ_diff : DifferentiableAt ℝ γ t :=
          ((hH1_sm.comp K.smooth).differentiable (by decide)).differentiableAt
        have hφ_inv_diff : DifferentiableAt ℝ (Ψ.Hinv 1) (γ t) :=
          (hHinv1_sm.differentiable (by decide)).differentiableAt
        have hComp : HasDerivAt ((Ψ.Hinv 1) ∘ γ)
            (fderiv ℝ (Ψ.Hinv 1) (γ t) (deriv γ t)) t :=
          HasFDerivAt.comp_hasDerivAt t hφ_inv_diff.hasFDerivAt hγ_diff.hasDerivAt
        have hEqFn : (Ψ.Hinv 1) ∘ γ = K.curve :=
          funext fun s => Ψ.inv_left 1 (K.curve s)
        rw [hEqFn] at hComp
        have hDerivK : deriv K.curve t = fderiv ℝ (Ψ.Hinv 1) (γ t) (deriv γ t) :=
          hComp.deriv
        change deriv γ t = 0 at h0
        rw [h0, ContinuousLinearMap.map_zero] at hDerivK
        exact K.immersion t hDerivK
    }, rfl⟩
  obtain ⟨B_push, hBp_eq⟩ := h_mk_push B₁
  obtain ⟨G_push, hGp_eq⟩ := h_mk_push G₁
  have hDisj_push : Disjoint (Set.range B_push.curve) (Set.range G_push.curve) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    rw [hBp_eq, hGp_eq] at hs
    have h1 := congrArg (Ψ.Hinv 1) hs
    rw [Ψ.inv_left 1, Ψ.inv_left 1] at h1
    exact Set.disjoint_left.mp hDisj ⟨t, rfl⟩ ⟨s, h1⟩
  have hLk_push : gaussLinking G_push.curve B_push.curve = gaussLinking G₁.curve B₁.curve := by
    let Γ₁ : ℝ × ℝ → R3 := fun p => Ψ.H p.1 (G₁.curve p.2)
    let Γ₂ : ℝ × ℝ → R3 := fun p => Ψ.H p.1 (B₁.curve p.2)
    have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁ :=
      Ψ.smooth.comp (contDiff_fst.prodMk (G₁.smooth.comp contDiff_snd))
    have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂ :=
      Ψ.smooth.comp (contDiff_fst.prodMk (B₁.smooth.comp contDiff_snd))
    have hΓ₁_per : ∀ u s : ℝ, Γ₁ (u, s + 2 * Real.pi) = Γ₁ (u, s) :=
      fun u s => congrArg (Ψ.H u) (G₁.periodic s)
    have hΓ₂_per : ∀ u t : ℝ, Γ₂ (u, t + 2 * Real.pi) = Γ₂ (u, t) :=
      fun u t => congrArg (Ψ.H u) (B₁.periodic t)
    have hΓ_ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) := by
      intro u _ s t heq
      have h1 := congrArg (Ψ.Hinv u) heq
      dsimp [Γ₁, Γ₂] at h1
      rw [Ψ.inv_left u, Ψ.inv_left u] at h1
      exact Set.disjoint_left.mp hDisj ⟨t, rfl⟩ ⟨s, h1⟩
    have h_inv := hGauss Γ₁ Γ₂ hΓ₁_sm hΓ₁_per hΓ₂_sm hΓ₂_per hΓ_ne
    have h0G : (fun s => Γ₁ (0, s)) = G₁.curve := by
      funext s; dsimp [Γ₁]; rw [Ψ.start]; rfl
    have h0B : (fun t => Γ₂ (0, t)) = B₁.curve := by
      funext t; dsimp [Γ₂]; rw [Ψ.start]; rfl
    rw [hGp_eq, hBp_eq]
    simpa [Γ₁, Γ₂, h0G, h0B] using h_inv
  
  have h_exists_coord : ∀ v : R3, v ≠ 0 → ∃ i : Fin 3, v i ≠ 0 := by
    intro v hv
    by_contra! hall
    apply hv
    exact PiLp.ext hall
  let dot3 : R3 → R3 → ℝ := fun u v => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  have h_dot3_sm : ∀ {f₁ f₂ : ℝ → R3},
      ContDiff ℝ (⊤ : ℕ∞) f₁ → ContDiff ℝ (⊤ : ℕ∞) f₂ →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => dot3 (f₁ x) (f₂ x)) := by
    intro f₁ f₂ hf₁ hf₂
    have hc : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => f₁ x j * f₂ x j) :=
      fun j =>
        ((inscribedProjR3 j).contDiff.comp hf₁).mul ((inscribedProjR3 j).contDiff.comp hf₂)
    exact ((hc 0).add (hc 1)).add (hc 2)
  have h_dot3_self_pos : ∀ v : R3, v ≠ 0 → 0 < dot3 v v := by
    intro v hv
    obtain ⟨i, hi⟩ := h_exists_coord v hv
    fin_cases i
    · dsimp [dot3] at hi ⊢
      nlinarith [mul_self_pos.mpr hi, mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    · dsimp [dot3] at hi ⊢
      nlinarith [mul_self_pos.mpr hi, mul_self_nonneg (v 0), mul_self_nonneg (v 2)]
    · dsimp [dot3] at hi ⊢
      nlinarith [mul_self_pos.mpr hi, mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  have h_omega_smul : ∀ (c : ℝ) (v : R3), v ≠ 0 → dot3 (c • v) v / dot3 v v = c := by
    intro c v hv
    have hpos : dot3 v v ≠ 0 := ne_of_gt (h_dot3_self_pos v hv)
    have hnum : dot3 (c • v) v = c * dot3 v v := by
      change (c * v 0) * v 0 + (c * v 1) * v 1 + (c * v 2) * v 2 =
        c * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)
      ring
    rw [hnum, mul_div_cancel_right₀ c hpos]
  have h_reparam : ∀ (J K : Knot),
      Set.range J.curve = Set.range K.curve →
      ∃ (σ : ℝ → ℝ) (sgn : ℝ),
        (sgn = 1 ∨ sgn = -1) ∧
        ContDiff ℝ (⊤ : ℕ∞) σ ∧
        (∀ θ : ℝ, J.curve (σ θ) = K.curve θ) ∧
        (∀ θ : ℝ, σ (θ + P) = σ θ + sgn * P) := by
    intro J K h_range
    let modP : ℝ → ℝ := fun s => s - (Int.floor (s / P) : ℝ) * P
    have h_modP_mem : ∀ s : ℝ, modP s ∈ Set.Ico (0 : ℝ) P := by
      intro s
      constructor
      · have hle : (Int.floor (s / P) : ℝ) ≤ s / P := Int.floor_le _
        have hmul : (Int.floor (s / P) : ℝ) * P ≤ s := (le_div_iff₀ hP_pos).mp hle
        dsimp [modP]; linarith
      · have hlt : s / P < (Int.floor (s / P) : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : s < ((Int.floor (s / P) : ℝ) + 1) * P := (div_lt_iff₀ hP_pos).mp hlt
        dsimp [modP]; linarith
    have hJ_per : Function.Periodic J.curve P := J.periodic
    have hJ_modP : ∀ s : ℝ, J.curve (modP s) = J.curve s :=
      fun s => hJ_per.sub_int_mul_eq (Int.floor (s / P))
    have hJ_eq_iff : ∀ s₁ s₂ : ℝ,
        J.curve s₁ = J.curve s₂ ↔ ∃ k : ℤ, s₁ - s₂ = (k : ℝ) * P := by
      intro s₁ s₂
      constructor
      · intro heq
        have hm : J.curve (modP s₁) = J.curve (modP s₂) := by
          rw [hJ_modP, hJ_modP, heq]
        have h_eq_mod : modP s₁ = modP s₂ := J.injOn (h_modP_mem s₁) (h_modP_mem s₂) hm
        refine ⟨Int.floor (s₁ / P) - Int.floor (s₂ / P), ?_⟩
        dsimp [modP] at h_eq_mod
        push_cast
        linarith
      · rintro ⟨k, hk⟩
        have hs₁ : s₁ = s₂ + (k : ℝ) * P := by linarith
        rw [hs₁]
        exact (hJ_per.int_mul k) s₂
    have hs_ex : ∀ θ : ℝ, ∃ s : ℝ, J.curve s = K.curve θ := by
      intro θ
      rw [← Set.mem_range, h_range]
      exact ⟨θ, rfl⟩
    let s₀ : ℝ → ℝ := fun θ => modP (Classical.choose (hs_ex θ))
    have hs₀_mem : ∀ θ : ℝ, s₀ θ ∈ Set.Ico (0 : ℝ) P := fun _ => h_modP_mem _
    have hs₀_eq : ∀ θ : ℝ, J.curve (s₀ θ) = K.curve θ := by
      intro θ
      dsimp [s₀]
      rw [hJ_modP, Classical.choose_spec (hs_ex θ)]
    have hs₀_per : ∀ θ : ℝ, s₀ (θ + P) = s₀ θ := by
      intro θ
      exact J.injOn (hs₀_mem (θ + P)) (hs₀_mem θ) (by rw [hs₀_eq, K.periodic, hs₀_eq])
    have hJ'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv J.curve) := h_contDiff_deriv_R3 J.smooth
    have hK'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv K.curve) := h_contDiff_deriv_R3 K.smooth
    have hJ'_per : Function.Periodic (deriv J.curve) P := by
      intro s
      rw [← deriv_comp_add_const J.curve P s]
      have hfn : (fun x => J.curve (x + P)) = J.curve := funext J.periodic
      rw [hfn]
    have hK'_per : Function.Periodic (deriv K.curve) P := by
      intro s
      rw [← deriv_comp_add_const K.curve P s]
      have hfn : (fun x => K.curve (x + P)) = K.curve := funext K.periodic
      rw [hfn]
    
    have h_loc_lift : ∀ θ₀ : ℝ, ∃ ε₀ > 0, ∃ s_loc : ℝ → ℝ,
        ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
          ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ ∧
          J.curve (s_loc θ) = K.curve θ ∧
          ∃ k : ℤ, s_loc θ - s₀ θ = (k : ℝ) * P := by
      intro θ₀
      let s_star : ℝ := s₀ θ₀
      obtain ⟨i, hi_ne⟩ := h_exists_coord (deriv J.curve s_star) (J.immersion s_star)
      let π_i : R3 →L[ℝ] ℝ := inscribedProjR3 i
      let g : ℝ → ℝ := fun s => π_i (J.curve s)
      have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := π_i.contDiff.comp J.smooth
      have hg_hd : ∀ s : ℝ, HasDerivAt g ((deriv J.curve s) i) s := by
        intro s
        have hJ_hd : HasDerivAt J.curve (deriv J.curve s) s :=
          ((J.smooth.differentiable (by decide)).differentiableAt).hasDerivAt
        exact HasFDerivAt.comp_hasDerivAt s π_i.hasFDerivAt hJ_hd
      let c_star : ℝ := (deriv J.curve s_star) i
      let e_star : ℝ ≃L[ℝ] ℝ :=
        ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c_star hi_ne)
      have he_eq : (e_star : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ c_star := by
        ext
        simp [e_star]
      have hg_hf : HasFDerivAt g (e_star : ℝ →L[ℝ] ℝ) s_star := by
        rw [he_eq]
        exact (hg_hd s_star).hasFDerivAt
      have hn_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
      let φ : OpenPartialHomeomorph ℝ ℝ :=
        ContDiffAt.toOpenPartialHomeomorph g hg_sm.contDiffAt hg_hf hn_ne
      have hφ_coe : (φ : ℝ → ℝ) = g :=
        ContDiffAt.toOpenPartialHomeomorph_coe hg_sm.contDiffAt hg_hf hn_ne
      have hs_star_src : s_star ∈ φ.source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source hg_sm.contDiffAt hg_hf hn_ne
      let O_s : Set ℝ := φ.source ∩ {s : ℝ | (deriv J.curve s) i ≠ 0}
      have hO_s_open : IsOpen O_s :=
        φ.open_source.inter
          (isOpen_ne_fun (π_i.contDiff.comp hJ'_sm).continuous continuous_const)
      have hs_star_Os : s_star ∈ O_s := ⟨hs_star_src, hi_ne⟩
      obtain ⟨δ_raw, hδ_raw_pos, hδ_raw_sub⟩ := Metric.isOpen_iff.mp hO_s_open s_star hs_star_Os
      let δ₀ : ℝ := min δ_raw (Real.pi / 4)
      have hδ₀_pos : 0 < δ₀ := lt_min hδ_raw_pos (by linarith [Real.pi_pos])
      have hδ₀_le : δ₀ ≤ Real.pi / 4 := min_le_right _ _
      let U_s : Set ℝ := Set.Ioo (s_star - δ₀) (s_star + δ₀)
      have hUs_sub : U_s ⊆ O_s := by
        intro s hs
        apply hδ_raw_sub
        rw [Real.ball_eq_Ioo]
        have hle : δ₀ ≤ δ_raw := min_le_left _ _
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_star_Us : s_star ∈ U_s := ⟨by linarith, by linarith⟩
      
      let C_far : Set ℝ := Set.Icc (s_star + δ₀) (s_star + P - δ₀)
      have hC_far_nonempty : C_far.Nonempty :=
        Set.nonempty_Icc.mpr (by dsimp [P]; linarith [Real.pi_pos])
      let f_dist : ℝ → ℝ := fun s => ‖J.curve s - K.curve θ₀‖
      have hf_dist_cont : Continuous f_dist :=
        (J.smooth.continuous.sub continuous_const).norm
      obtain ⟨s_min, hs_min_mem, hs_min_le⟩ :=
        isCompact_Icc.exists_isMinOn hC_far_nonempty hf_dist_cont.continuousOn
      let η₀ : ℝ := f_dist s_min
      have hη₀_pos : 0 < η₀ := by
        have h_nonneg : 0 ≤ η₀ := norm_nonneg _
        rcases eq_or_lt_of_le h_nonneg with h0 | hpos
        · exfalso
          have h_eqJ : J.curve s_min = J.curve s_star := by
            have hsub0 : J.curve s_min - K.curve θ₀ = 0 := norm_eq_zero.mp h0.symm
            rw [sub_eq_zero.mp hsub0, ← hs₀_eq θ₀]
          obtain ⟨k, hk⟩ := (hJ_eq_iff s_min s_star).mp h_eqJ
          have hlo : δ₀ ≤ (k : ℝ) * P := by linarith [hs_min_mem.1]
          have hhi : (k : ℝ) * P ≤ P - δ₀ := by linarith [hs_min_mem.2]
          have hk_pos : ¬ k ≤ 0 := by
            intro hkle
            have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hkle
            have hmul : (k : ℝ) * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkR (le_of_lt hP_pos)
            linarith
          have hk_lt1 : ¬ 1 ≤ k := by
            intro hkge
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge
            have hmul : P ≤ (k : ℝ) * P := by nlinarith
            linarith
          omega
        · exact hpos
      
      let W_y : Set ℝ := φ.target ∩ φ.symm ⁻¹' U_s
      have hW_y_open : IsOpen W_y :=
        φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_Ioo
      have hy₀_mem : π_i (K.curve θ₀) ∈ W_y := by
        have h_eq_y : π_i (K.curve θ₀) = φ s_star := by
          rw [hφ_coe]
          dsimp [g, s_star]
          rw [hs₀_eq θ₀]
        rw [h_eq_y]
        exact ⟨φ.map_source hs_star_src,
          by rw [Set.mem_preimage, φ.left_inv hs_star_src]; exact hs_star_Us⟩
      let O_θ : Set ℝ :=
        {θ : ℝ | π_i (K.curve θ) ∈ W_y} ∩ {θ : ℝ | ‖K.curve θ - K.curve θ₀‖ < η₀}
      have hO_θ_open : IsOpen O_θ :=
        (hW_y_open.preimage (π_i.contDiff.comp K.smooth).continuous).inter
          (isOpen_lt (K.smooth.continuous.sub continuous_const).norm continuous_const)
      have hθ₀_Oθ : θ₀ ∈ O_θ := ⟨hy₀_mem, by simp [hη₀_pos]⟩
      obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hO_θ_open θ₀ hθ₀_Oθ
      let s_loc : ℝ → ℝ := fun θ => φ.symm (π_i (K.curve θ))
      refine ⟨ε₀, hε₀_pos, s_loc, ?_⟩
      intro θ hθ
      have hθ_O : θ ∈ O_θ := by
        apply hε₀_sub
        rw [Real.ball_eq_Ioo]
        exact hθ
      rcases hθ_O with ⟨⟨hy_tgt, hy_Us⟩, h_close⟩
      have hs_loc_Os : s_loc θ ∈ O_s := hUs_sub hy_Us
      have h_symm_sm : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm (π_i (K.curve θ)) := by
        apply φ.contDiffAt_symm_deriv hs_loc_Os.2 hy_tgt
        · rw [hφ_coe]; exact hg_hd (s_loc θ)
        · rw [hφ_coe]; exact hg_sm.contDiffAt
      have hs_loc_sm : ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ :=
        h_symm_sm.comp θ ((π_i.contDiff.comp K.smooth).contDiffAt)
      
      let m_d : ℤ := Int.floor ((s₀ θ - s_star) / P)
      let d : ℝ := modP (s₀ θ - s_star)
      have hd_mem : d ∈ Set.Ico (0 : ℝ) P := h_modP_mem (s₀ θ - s_star)
      have hd_shift : (s_star + d) - s₀ θ = ((-m_d : ℤ) : ℝ) * P := by
        dsimp [d, modP, m_d]
        push_cast
        ring
      have hJ_sd : J.curve (s_star + d) = K.curve θ := by
        rw [(hJ_eq_iff (s_star + d) (s₀ θ)).mpr ⟨-m_d, hd_shift⟩, hs₀_eq θ]
      have h_not_far : ¬ (δ₀ ≤ d ∧ d ≤ P - δ₀) := by
        rintro ⟨hd1, hd2⟩
        have h_in_far : s_star + d ∈ C_far := ⟨by linarith, by linarith⟩
        have h_ge : η₀ ≤ f_dist (s_star + d) := hs_min_le h_in_far
        have h_lt : f_dist (s_star + d) < η₀ := by
          dsimp [f_dist]
          rw [hJ_sd]
          exact h_close
        linarith
      have h_near_ex : ∃ s_near : ℝ,
          s_near ∈ U_s ∧ J.curve s_near = K.curve θ ∧
          ∃ k : ℤ, s_near - s₀ θ = (k : ℝ) * P := by
        by_cases hd_lt : d < δ₀
        · refine ⟨s_star + d, ⟨by linarith [hd_mem.1], by linarith⟩, hJ_sd, ⟨-m_d, hd_shift⟩⟩
        · have hd_gt : P - δ₀ < d := by
            by_contra h_le
            exact h_not_far ⟨not_lt.mp hd_lt, not_lt.mp h_le⟩
          refine ⟨s_star + d - P, ⟨by linarith, by linarith [hd_mem.2]⟩, ?_, ⟨-m_d - 1, ?_⟩⟩
          · rw [(hJ_eq_iff (s_star + d - P) (s_star + d)).mpr ⟨-1, by push_cast; ring⟩, hJ_sd]
          · push_cast; linarith [hd_shift]
      obtain ⟨s_near, hs_near_Us, hs_near_eq, k_near, hk_near⟩ := h_near_ex
      have hs_near_src : s_near ∈ φ.source := (hUs_sub hs_near_Us).1
      have hφ_near : φ s_near = π_i (K.curve θ) := by
        rw [hφ_coe]
        dsimp [g]
        rw [hs_near_eq]
      have hs_loc_eq_near : s_loc θ = s_near := by
        dsimp [s_loc]
        rw [← hφ_near, φ.left_inv hs_near_src]
      refine ⟨hs_loc_sm, ?_, k_near, ?_⟩
      · rw [hs_loc_eq_near]; exact hs_near_eq
      · rw [hs_loc_eq_near]; exact hk_near
    
    let V : ℝ → R3 := fun θ => deriv J.curve (s₀ θ)
    have hV_ne : ∀ θ : ℝ, V θ ≠ 0 := fun θ => J.immersion (s₀ θ)
    have hV_per : ∀ θ : ℝ, V (θ + P) = V θ := by
      intro θ; dsimp [V]; rw [hs₀_per θ]
    have hV_sm : ContDiff ℝ (⊤ : ℕ∞) V := by
      rw [contDiff_iff_contDiffAt]
      intro θ₀
      obtain ⟨ε₀, hε₀_pos, s_loc, hs_loc⟩ := h_loc_lift θ₀
      have hθ₀_mem : θ₀ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) := ⟨by linarith, by linarith⟩
      have h_comp_sm : ContDiffAt ℝ (⊤ : ℕ∞) (deriv J.curve ∘ s_loc) θ₀ :=
        hJ'_sm.contDiffAt.comp θ₀ (hs_loc θ₀ hθ₀_mem).1
      apply h_comp_sm.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (show θ₀ - ε₀ < θ₀ by linarith)
        (show θ₀ < θ₀ + ε₀ by linarith)] with θ hθ
      obtain ⟨_, _, k, hk⟩ := hs_loc θ hθ
      have hs_shift : s_loc θ = s₀ θ + (k : ℝ) * P := by linarith
      dsimp [V, Function.comp]
      rw [hs_shift]
      exact ((hJ'_per.int_mul k) (s₀ θ)).symm
    let ω : ℝ → ℝ := fun θ => dot3 (deriv K.curve θ) (V θ) / dot3 (V θ) (V θ)
    have hω_sm : ContDiff ℝ (⊤ : ℕ∞) ω :=
      (h_dot3_sm hK'_sm hV_sm).div (h_dot3_sm hV_sm hV_sm)
        (fun θ => ne_of_gt (h_dot3_self_pos (V θ) (hV_ne θ)))
    have hω_per : ∀ θ : ℝ, ω (θ + P) = ω θ := by
      intro θ
      dsimp [ω]
      rw [hK'_per θ, hV_per θ]
    
    have h_loc_deriv : ∀ (θ₀ ε₀ : ℝ) (s_loc : ℝ → ℝ),
        (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
          ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ ∧
          J.curve (s_loc θ) = K.curve θ ∧
          ∃ k : ℤ, s_loc θ - s₀ θ = (k : ℝ) * P) →
        ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
          HasDerivAt s_loc (ω θ) θ ∧ deriv K.curve θ = deriv s_loc θ • V θ := by
      intro θ₀ ε₀ s_loc hs_loc θ hθ
      obtain ⟨hs_sm, _, k, hk⟩ := hs_loc θ hθ
      have hs_hd : HasDerivAt s_loc (deriv s_loc θ) θ :=
        ((hs_sm.differentiableAt (by simp)).hasDerivAt)
      have hs_shift : s_loc θ = s₀ θ + (k : ℝ) * P := by linarith
      have hV_eq : deriv J.curve (s_loc θ) = V θ := by
        dsimp [V]; rw [hs_shift]; exact (hJ'_per.int_mul k) (s₀ θ)
      have hJ_hd : HasDerivAt J.curve (V θ) (s_loc θ) := by
        rw [← hV_eq]
        exact ((J.smooth.differentiable (by decide)).differentiableAt).hasDerivAt
      have hcomp_hd : HasDerivAt (J.curve ∘ s_loc) (deriv s_loc θ • V θ) θ :=
        HasDerivAt.scomp θ hJ_hd hs_hd
      have hev : (J.curve ∘ s_loc) =ᶠ[nhds θ] K.curve := by
        filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
        exact (hs_loc x hx).2.1
      have hK_hd : HasDerivAt K.curve (deriv s_loc θ • V θ) θ :=
        (Filter.EventuallyEq.hasDerivAt_iff hev).mp hcomp_hd
      have hK_deriv_eq : deriv K.curve θ = deriv s_loc θ • V θ := hK_hd.deriv
      have hω_eq : ω θ = deriv s_loc θ := by
        dsimp [ω]
        rw [hK_deriv_eq, h_omega_smul (deriv s_loc θ) (V θ) (hV_ne θ)]
      rw [hω_eq]
      exact ⟨hs_hd, hK_deriv_eq⟩
    have hω_ne : ∀ θ₀ : ℝ, ω θ₀ ≠ 0 := by
      intro θ₀
      obtain ⟨ε₀, hε₀_pos, s_loc, hs_loc⟩ := h_loc_lift θ₀
      have hθ₀_mem : θ₀ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) := ⟨by linarith, by linarith⟩
      obtain ⟨hs_hd, hK_deriv_eq⟩ := h_loc_deriv θ₀ ε₀ s_loc hs_loc θ₀ hθ₀_mem
      intro h0
      have hd0 : deriv s_loc θ₀ = 0 := by rw [hs_hd.deriv, h0]
      rw [hd0, zero_smul] at hK_deriv_eq
      exact K.immersion θ₀ hK_deriv_eq
    let σ : ℝ → ℝ := fun θ => s₀ 0 + ∫ u in (0 : ℝ)..θ, ω u
    have hσ_hasDeriv : ∀ θ : ℝ, HasDerivAt σ (ω θ) θ := by
      intro θ
      have hint := intervalIntegral.integral_hasDerivAt_right
        (hω_sm.continuous.intervalIntegrable 0 θ)
        (hω_sm.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
        hω_sm.continuous.continuousAt
      simpa [σ] using hint.const_add (s₀ 0)
    have hσ_sm : ContDiff ℝ (⊤ : ℕ∞) σ := by
      rw [h_top_succ]
      refine contDiff_succ_iff_deriv.mpr ⟨fun θ => (hσ_hasDeriv θ).differentiableAt, ?_, ?_⟩
      · intro h_contra
        simp at h_contra
      · rw [show deriv σ = ω from funext fun θ => (hσ_hasDeriv θ).deriv]
        exact hω_sm
    
    let E : Set ℝ := {θ : ℝ | J.curve (σ θ) = K.curve θ}
    have hE_closed : IsClosed E :=
      isClosed_eq (J.smooth.continuous.comp hσ_sm.continuous) K.smooth.continuous
    have hE_zero : (0 : ℝ) ∈ E := by
      change J.curve (σ 0) = K.curve 0
      dsimp [σ]
      rw [intervalIntegral.integral_same, add_zero]
      exact hs₀_eq 0
    have hE_open : IsOpen E := by
      rw [Metric.isOpen_iff]
      intro θ₀ hθ₀_E
      obtain ⟨ε₀, hε₀_pos, s_loc, hs_loc⟩ := h_loc_lift θ₀
      refine ⟨ε₀, hε₀_pos, ?_⟩
      intro θ hθ_ball
      rw [Real.ball_eq_Ioo] at hθ_ball
      let I₀ : Set ℝ := Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀)
      have hθ₀_I : θ₀ ∈ I₀ := ⟨by linarith, by linarith⟩
      have h_diff_hd := fun x (hx : x ∈ I₀) =>
        (hσ_hasDeriv x).sub ((h_loc_deriv θ₀ ε₀ s_loc hs_loc x hx).1)
      have h_diff_on : DifferentiableOn ℝ (σ - s_loc) I₀ :=
        fun x hx => (h_diff_hd x hx).differentiableAt.differentiableWithinAt
      have h_deriv_zero : Set.EqOn (deriv (σ - s_loc)) 0 I₀ := by
        intro x hx
        rw [(h_diff_hd x hx).deriv, sub_self]
        rfl
      have h_const : σ θ - s_loc θ = σ θ₀ - s_loc θ₀ :=
        IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
          h_diff_on h_deriv_zero hθ_ball hθ₀_I
      have hJ_θ₀ : J.curve (σ θ₀) = J.curve (s_loc θ₀) := by
        change J.curve (σ θ₀) = K.curve θ₀ at hθ₀_E
        rw [hθ₀_E, ← (hs_loc θ₀ hθ₀_I).2.1]
      obtain ⟨k₀, hk₀⟩ := (hJ_eq_iff (σ θ₀) (s_loc θ₀)).mp hJ_θ₀
      have hJ_θ : J.curve (σ θ) = J.curve (s_loc θ) :=
        (hJ_eq_iff (σ θ) (s_loc θ)).mpr ⟨k₀, by linarith⟩
      change J.curve (σ θ) = K.curve θ
      rw [hJ_θ, (hs_loc θ hθ_ball).2.1]
    have hE_univ : E = Set.univ :=
      IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨0, hE_zero⟩
    have hσ_curve : ∀ θ : ℝ, J.curve (σ θ) = K.curve θ := by
      intro θ
      have hmem : θ ∈ E := by rw [hE_univ]; trivial
      exact hmem
    
    have hσ_deriv_eq : deriv σ = ω := funext fun θ => (hσ_hasDeriv θ).deriv
    have hσ_diff : Differentiable ℝ σ := fun x => (hσ_hasDeriv x).differentiableAt
    let σ_shift : ℝ → ℝ := fun θ => σ (θ + P)
    have hσ_shift_diff : Differentiable ℝ σ_shift :=
      hσ_diff.comp (differentiable_id.add_const P)
    let Δ : ℝ → ℝ := σ_shift - σ
    have hΔ_diff : Differentiable ℝ Δ := hσ_shift_diff.sub hσ_diff
    have hΔ_deriv : ∀ θ : ℝ, deriv Δ θ = 0 := by
      intro θ
      have hsub := deriv_sub (hσ_shift_diff.differentiableAt (x := θ))
        (hσ_diff.differentiableAt (x := θ))
      change deriv Δ θ = deriv (fun x => σ (x + P)) θ - deriv σ θ at hsub
      rw [hsub, deriv_comp_add_const σ P θ, hσ_deriv_eq, hω_per θ, sub_self]
    have hΔ_const : ∀ θ : ℝ, σ (θ + P) - σ θ = σ P - σ 0 := by
      intro θ
      have h := is_const_of_deriv_eq_zero hΔ_diff hΔ_deriv θ 0
      dsimp [Δ, σ_shift] at h
      rwa [zero_add] at h
    have hJ_P0 : J.curve (σ P) = J.curve (σ 0) := by
      rw [hσ_curve P, hσ_curve 0]
      simpa [P] using K.periodic 0
    obtain ⟨m_per, hm_per⟩ := (hJ_eq_iff (σ P) (σ 0)).mp hJ_P0
    have hω_same_sign : ∀ a b : ℝ, ¬ (ω a < 0 ∧ 0 < ω b) := by
      rintro a b ⟨ha, hb⟩
      rcases le_total a b with hab | hba
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab hω_sm.continuous.continuousOn
          ⟨le_of_lt ha, le_of_lt hb⟩
        exact hω_ne c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hba hω_sm.continuous.continuousOn
          ⟨le_of_lt ha, le_of_lt hb⟩
        exact hω_ne c hc
    rcases lt_or_gt_of_ne (hω_ne 0) with hω0_neg | hω0_pos
    · 
      have hω_neg : ∀ θ : ℝ, ω θ < 0 := by
        intro θ
        rcases lt_or_gt_of_ne (hω_ne θ) with hneg | hpos
        · exact hneg
        · exact False.elim (hω_same_sign 0 θ ⟨hω0_neg, hpos⟩)
      have hσ_anti : StrictAnti σ :=
        strictAnti_of_deriv_neg (by rw [hσ_deriv_eq]; exact hω_neg)
      have hσP_lt : σ P < σ 0 := hσ_anti hP_pos
      have hm_neg : m_per ≤ -1 := by
        have hmul_neg : (m_per : ℝ) * P < 0 := by linarith [hm_per]
        have h_not_nonneg : ¬ 0 ≤ m_per := by
          intro h0
          have hmR : (0 : ℝ) ≤ (m_per : ℝ) := by exact_mod_cast h0
          linarith [mul_nonneg hmR (le_of_lt hP_pos)]
        omega
      have hm_ge : -1 ≤ m_per := by
        by_contra h_lt
        have hm_le2 : m_per ≤ -2 := by omega
        have hmR : (m_per : ℝ) ≤ -2 := by exact_mod_cast hm_le2
        have hσP_hi : σ P < σ 0 - P := by nlinarith [hm_per, hP_pos]
        have h_target_mem : σ 0 - P ∈ Set.Icc (σ P) (σ 0) :=
          ⟨le_of_lt hσP_hi, by linarith [hP_pos]⟩
        obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
          intermediate_value_Icc' (le_of_lt hP_pos) hσ_sm.continuous.continuousOn h_target_mem
        have hθ₁_gt0 : 0 < θ₁ := by
          rcases eq_or_lt_of_le hθ₁_mem.1 with rfl | hgt
          · linarith [hP_pos]
          · exact hgt
        have hθ₁_ltP : θ₁ < P := by
          rcases eq_or_lt_of_le hθ₁_mem.2 with rfl | hlt
          · linarith
          · exact hlt
        have hK_eq : K.curve θ₁ = K.curve 0 := by
          rw [← hσ_curve θ₁, hθ₁_eq, ← hσ_curve 0]
          exact (hJ_eq_iff (σ 0 - P) (σ 0)).mpr ⟨-1, by push_cast; ring⟩
        have h0_eq : θ₁ = 0 :=
          K.injOn ⟨le_of_lt hθ₁_gt0, hθ₁_ltP⟩ ⟨le_rfl, hP_pos⟩ hK_eq
        linarith
      have hm_eq : m_per = -1 := by omega
      refine ⟨σ, -1, Or.inr rfl, hσ_sm, hσ_curve, ?_⟩
      intro θ
      have hd := hΔ_const θ
      rw [hm_eq] at hm_per
      push_cast at hm_per
      linarith
    · 
      have hω_pos : ∀ θ : ℝ, 0 < ω θ := by
        intro θ
        rcases lt_or_gt_of_ne (hω_ne θ) with hneg | hpos
        · exact False.elim (hω_same_sign θ 0 ⟨hneg, hω0_pos⟩)
        · exact hpos
      have hσ_mono : StrictMono σ :=
        strictMono_of_deriv_pos (by rw [hσ_deriv_eq]; exact hω_pos)
      have hσ0_lt : σ 0 < σ P := hσ_mono hP_pos
      have hm_pos : 1 ≤ m_per := by
        have hmul_pos : 0 < (m_per : ℝ) * P := by linarith [hm_per]
        have h_not_nonpos : ¬ m_per ≤ 0 := by
          intro h0
          have hmR : (m_per : ℝ) ≤ 0 := Int.cast_nonpos.mpr h0
          linarith [mul_nonpos_of_nonpos_of_nonneg hmR (le_of_lt hP_pos)]
        omega
      have hm_le : m_per ≤ 1 := by
        by_contra h_gt
        have hm_ge2 : 2 ≤ m_per := by omega
        have hmR : (2 : ℝ) ≤ (m_per : ℝ) := by exact_mod_cast hm_ge2
        have hσP_lo : σ 0 + P < σ P := by nlinarith [hm_per, hP_pos]
        have h_target_mem : σ 0 + P ∈ Set.Icc (σ 0) (σ P) :=
          ⟨by linarith [hP_pos], le_of_lt hσP_lo⟩
        obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
          intermediate_value_Icc (le_of_lt hP_pos) hσ_sm.continuous.continuousOn h_target_mem
        have hθ₁_gt0 : 0 < θ₁ := by
          rcases eq_or_lt_of_le hθ₁_mem.1 with rfl | hgt
          · linarith [hP_pos]
          · exact hgt
        have hθ₁_ltP : θ₁ < P := by
          rcases eq_or_lt_of_le hθ₁_mem.2 with rfl | hlt
          · linarith
          · exact hlt
        have hK_eq : K.curve θ₁ = K.curve 0 := by
          rw [← hσ_curve θ₁, hθ₁_eq, ← hσ_curve 0]
          exact (hJ_eq_iff (σ 0 + P) (σ 0)).mpr ⟨1, by push_cast; ring⟩
        have h0_eq : θ₁ = 0 :=
          K.injOn ⟨le_of_lt hθ₁_gt0, hθ₁_ltP⟩ ⟨le_rfl, hP_pos⟩ hK_eq
        linarith
      have hm_eq : m_per = 1 := by omega
      refine ⟨σ, 1, Or.inl rfl, hσ_sm, hσ_curve, ?_⟩
      intro θ
      have hd := hΔ_const θ
      rw [hm_eq] at hm_per
      push_cast at hm_per
      linarith
  
  have h_sub_signed : ∀ (g : ℝ → ℝ) (σ : ℝ → ℝ) (sgn : ℝ),
      Continuous g → Function.Periodic g P →
      ContDiff ℝ (⊤ : ℕ∞) σ → (sgn = 1 ∨ sgn = -1) →
      σ P = σ 0 + sgn * P →
      (∫ x in (0 : ℝ)..P, g (σ x) * deriv σ x) = sgn * (∫ y in (0 : ℝ)..P, g y) := by
    intro g σ sgn hg_cont hg_per hσ_sm hsgn hσ_P
    have hσ'_cont : Continuous (deriv σ) := (h_contDiff_deriv_R hσ_sm).continuous
    have hσ_hd : ∀ x ∈ Set.uIcc (0 : ℝ) P, HasDerivAt σ (deriv σ x) x :=
      fun x _ => ((hσ_sm.differentiable (by decide)).differentiableAt).hasDerivAt
    have h_comp := intervalIntegral.integral_comp_mul_deriv hσ_hd hσ'_cont.continuousOn hg_cont
    change (∫ x in (0 : ℝ)..P, g (σ x) * deriv σ x) = ∫ y in σ 0..σ P, g y at h_comp
    rw [h_comp]
    rcases hsgn with rfl | rfl
    · have hP1 : σ P = σ 0 + P := by linarith
      rw [hP1, hg_per.intervalIntegral_add_eq (σ 0) 0, zero_add, one_mul]
    · let c : ℝ := σ 0 - P
      have h0_eq : σ 0 = c + P := by dsimp [c]; ring
      have hP_eq : σ P = c := by dsimp [c]; linarith
      rw [h0_eq, hP_eq, intervalIntegral.integral_symm c (c + P),
        hg_per.intervalIntegral_add_eq c 0, zero_add]
      ring
  have h_det3_cont : ∀ {f₁ f₂ f₃ : ℝ × ℝ → R3},
      Continuous f₁ → Continuous f₂ → Continuous f₃ →
      Continuous (fun x => det3Vec (f₁ x) (f₂ x) (f₃ x)) := by
    intro f₁ f₂ f₃ h₁ h₂ h₃
    have c1 : ∀ j : Fin 3, Continuous (fun x => f₁ x j) :=
      fun j => (inscribedProjR3 j).continuous.comp h₁
    have c2 : ∀ j : Fin 3, Continuous (fun x => f₂ x j) :=
      fun j => (inscribedProjR3 j).continuous.comp h₂
    have c3 : ∀ j : Fin 3, Continuous (fun x => f₃ x j) :=
      fun j => (inscribedProjR3 j).continuous.comp h₃
    unfold det3Vec
    exact (((c1 0).mul (((c2 1).mul (c3 2)).sub ((c2 2).mul (c3 1)))).sub
      ((c1 1).mul (((c2 0).mul (c3 2)).sub ((c2 2).mul (c3 0))))).add
      ((c1 2).mul (((c2 0).mul (c3 1)).sub ((c2 1).mul (c3 0))))
  have h_det3_smul : ∀ (a b : ℝ) (u v w : R3),
      det3Vec (a • u) (b • v) w = a * b * det3Vec u v w := by
    intro a b u v w
    unfold det3Vec
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have h_signed_lk : ∀ (γ₁ γ₂ δ₁ δ₂ : ℝ → R3) (σ₁ σ₂ : ℝ → ℝ) (sgn₁ sgn₂ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ → (∀ s : ℝ, γ₁ (s + P) = γ₁ s) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ → (∀ t : ℝ, γ₂ (t + P) = γ₂ t) →
      Disjoint (Set.range γ₁) (Set.range γ₂) →
      (sgn₁ = 1 ∨ sgn₁ = -1) → (sgn₂ = 1 ∨ sgn₂ = -1) →
      ContDiff ℝ (⊤ : ℕ∞) σ₁ → ContDiff ℝ (⊤ : ℕ∞) σ₂ →
      (∀ s : ℝ, γ₁ (σ₁ s) = δ₁ s) → (∀ t : ℝ, γ₂ (σ₂ t) = δ₂ t) →
      (∀ s : ℝ, σ₁ (s + P) = σ₁ s + sgn₁ * P) →
      (∀ t : ℝ, σ₂ (t + P) = σ₂ t + sgn₂ * P) →
      gaussLinking δ₁ δ₂ = sgn₁ * sgn₂ * gaussLinking γ₁ γ₂ := by
    intro γ₁ γ₂ δ₁ δ₂ σ₁ σ₂ sgn₁ sgn₂ hγ₁_sm hγ₁_per hγ₂_sm hγ₂_per hDisj_γ
      hsgn₁ hsgn₂ hσ₁_sm hσ₂_sm hδ₁ hδ₂ hσ₁_per hσ₂_per
    have hγ₁'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv γ₁) := h_contDiff_deriv_R3 hγ₁_sm
    have hγ₂'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv γ₂) := h_contDiff_deriv_R3 hγ₂_sm
    have hγ₁'_per : ∀ s : ℝ, deriv γ₁ (s + P) = deriv γ₁ s := by
      intro s
      rw [← deriv_comp_add_const γ₁ P s]
      have hfn : (fun x => γ₁ (x + P)) = γ₁ := funext hγ₁_per
      rw [hfn]
    have hγ₂'_per : ∀ t : ℝ, deriv γ₂ (t + P) = deriv γ₂ t := by
      intro t
      rw [← deriv_comp_add_const γ₂ P t]
      have hfn : (fun x => γ₂ (x + P)) = γ₂ := funext hγ₂_per
      rw [hfn]
    have h_ker_pack : ∃ ker : ℝ → ℝ → ℝ,
        (∀ s t : ℝ, ker s t =
          det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3) ∧
        Continuous (Function.uncurry ker) ∧
        (∀ s t : ℝ, ker (s + P) t = ker s t) ∧
        (∀ s t : ℝ, ker s (t + P) = ker s t) := by
      refine ⟨fun s t => det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3,
        fun _ _ => rfl, ?_, ?_, ?_⟩
      · have hdiff_cont : Continuous (fun p : ℝ × ℝ => γ₁ p.1 - γ₂ p.2) :=
          (hγ₁_sm.continuous.comp continuous_fst).sub (hγ₂_sm.continuous.comp continuous_snd)
        have hnum_cont : Continuous (fun p : ℝ × ℝ =>
            det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)) :=
          h_det3_cont (f₁ := fun p => deriv γ₁ p.1) (f₂ := fun p => deriv γ₂ p.2)
            (hγ₁'_sm.continuous.comp continuous_fst)
            (hγ₂'_sm.continuous.comp continuous_snd) hdiff_cont
        have hden_cont : Continuous (fun p : ℝ × ℝ => ‖γ₁ p.1 - γ₂ p.2‖ ^ 3) :=
          hdiff_cont.norm.pow 3
        have hden_ne : ∀ p : ℝ × ℝ, ‖γ₁ p.1 - γ₂ p.2‖ ^ 3 ≠ 0 := by
          intro p
          apply pow_ne_zero 3
          rw [norm_ne_zero_iff, sub_ne_zero]
          intro heq
          exact Set.disjoint_left.mp hDisj_γ ⟨p.1, rfl⟩ ⟨p.2, heq.symm⟩
        exact hnum_cont.div hden_cont hden_ne
      · intro s t; simp only [hγ₁_per, hγ₁'_per]
      · intro s t; simp only [hγ₂_per, hγ₂'_per]
    obtain ⟨ker, hker_eq, hker_cont, hker_per1, hker_per2⟩ := h_ker_pack
    have hδ₁_deriv : ∀ s : ℝ, deriv δ₁ s = deriv σ₁ s • deriv γ₁ (σ₁ s) := by
      intro s
      have h_fn : δ₁ = γ₁ ∘ σ₁ := funext fun x => (hδ₁ x).symm
      rw [h_fn]
      exact (HasDerivAt.scomp s
        (((hγ₁_sm.differentiable (by decide)).differentiableAt).hasDerivAt)
        (((hσ₁_sm.differentiable (by decide)).differentiableAt).hasDerivAt)).deriv
    have hδ₂_deriv : ∀ t : ℝ, deriv δ₂ t = deriv σ₂ t • deriv γ₂ (σ₂ t) := by
      intro t
      have h_fn : δ₂ = γ₂ ∘ σ₂ := funext fun x => (hδ₂ x).symm
      rw [h_fn]
      exact (HasDerivAt.scomp t
        (((hγ₂_sm.differentiable (by decide)).differentiableAt).hasDerivAt)
        (((hσ₂_sm.differentiable (by decide)).differentiableAt).hasDerivAt)).deriv
    have h_integrand_δ : ∀ s t : ℝ,
        det3Vec (deriv δ₁ s) (deriv δ₂ t) (δ₁ s - δ₂ t) / ‖δ₁ s - δ₂ t‖ ^ 3 =
          deriv σ₁ s * (ker (σ₁ s) (σ₂ t) * deriv σ₂ t) := by
      intro s t
      rw [hδ₁_deriv s, hδ₂_deriv t, ← hδ₁ s, ← hδ₂ t,
        h_det3_smul (deriv σ₁ s) (deriv σ₂ t), hker_eq (σ₁ s) (σ₂ t)]
      ring
    let I₁ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..P, ker x y
    have hI₁_cont : Continuous I₁ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hker_cont 0 P
    have hI₁_per : Function.Periodic I₁ P := by
      intro x
      dsimp [I₁]
      simp only [hker_per1]
    have h_inner : ∀ s : ℝ,
        (∫ t in (0 : ℝ)..P,
          det3Vec (deriv δ₁ s) (deriv δ₂ t) (δ₁ s - δ₂ t) / ‖δ₁ s - δ₂ t‖ ^ 3) =
          sgn₂ * (I₁ (σ₁ s) * deriv σ₁ s) := by
      intro s
      simp_rw [h_integrand_δ s]
      rw [intervalIntegral.integral_const_mul]
      have hg2_cont : Continuous (fun y => ker (σ₁ s) y) :=
        hker_cont.comp (continuous_const.prodMk continuous_id)
      have hg2_per : Function.Periodic (fun y => ker (σ₁ s) y) P :=
        fun y => hker_per2 (σ₁ s) y
      have hσ₂_P : σ₂ P = σ₂ 0 + sgn₂ * P := by simpa using hσ₂_per 0
      rw [h_sub_signed (fun y => ker (σ₁ s) y) σ₂ sgn₂ hg2_cont hg2_per hσ₂_sm hsgn₂ hσ₂_P]
      dsimp [I₁]
      ring
    have hσ₁_P : σ₁ P = σ₁ 0 + sgn₁ * P := by simpa using hσ₁_per 0
    have h_outer :
        (∫ s in (0 : ℝ)..P,
          (∫ t in (0 : ℝ)..P,
            det3Vec (deriv δ₁ s) (deriv δ₂ t) (δ₁ s - δ₂ t) / ‖δ₁ s - δ₂ t‖ ^ 3)) =
          sgn₁ * sgn₂ * (∫ x in (0 : ℝ)..P, I₁ x) := by
      simp_rw [h_inner]
      rw [intervalIntegral.integral_const_mul,
        h_sub_signed I₁ σ₁ sgn₁ hI₁_cont hI₁_per hσ₁_sm hsgn₁ hσ₁_P]
      ring
    have h_orig :
        gaussLinking γ₁ γ₂ = (1 / (4 * Real.pi)) * (∫ x in (0 : ℝ)..P, I₁ x) := by
      unfold gaussLinking
      dsimp [I₁, P]
      simp_rw [hker_eq]
    change (1 / (4 * Real.pi)) *
        (∫ s in (0 : ℝ)..P,
          (∫ t in (0 : ℝ)..P,
            det3Vec (deriv δ₁ s) (deriv δ₂ t) (δ₁ s - δ₂ t) / ‖δ₁ s - δ₂ t‖ ^ 3)) =
      sgn₁ * sgn₂ * gaussLinking γ₁ γ₂
    rw [h_outer, h_orig]
    ring
  
  have hRangeB : Set.range B_push.curve = Set.range B₂.curve := by
    rw [hBp_eq, show (fun θ => Ψ.H 1 (B₁.curve θ)) = (Ψ.H 1) ∘ B₁.curve from rfl, Set.range_comp]
    exact hB
  have hRangeG : Set.range G_push.curve = Set.range G₂.curve := by
    rw [hGp_eq, show (fun θ => Ψ.H 1 (G₁.curve θ)) = (Ψ.H 1) ∘ G₁.curve from rfl, Set.range_comp]
    exact hG
  obtain ⟨σ_B, sgn_B, hsgn_B, hσB_sm, hσB_eq, hσB_per⟩ := h_reparam B_push B₂ hRangeB
  obtain ⟨σ_G, sgn_G, hsgn_G, hσG_sm, hσG_eq, hσG_per⟩ := h_reparam G_push G₂ hRangeG
  have h_final := h_signed_lk G_push.curve B_push.curve G₂.curve B₂.curve
    σ_G σ_B sgn_G sgn_B
    G_push.smooth G_push.periodic B_push.smooth B_push.periodic
    hDisj_push.symm hsgn_G hsgn_B hσG_sm hσB_sm hσG_eq hσB_eq hσG_per hσB_per
  rw [h_final, hLk_push, hLk, mul_zero]


theorem frame10_riser_alignment_avoid_chains : IsSimplePoly frame10BlueVtVerts ∧
    ValidRoundingRadius frame10BlueVtVerts (1 / 65536 : ℝ) ∧
    IsSimplePoly frame10GreenW0Verts ∧
    ValidRoundingRadius frame10GreenW0Verts (1 / 65536 : ℝ) ∧
    ∀ (hAvoidIso : AvoidPLChainIsoProp) (B₁₀ G₁₀ B_vt G₀ : Knot),
      IsFrame10Checkpoint B₁₀ G₁₀ →
      B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) →
      G₀.curve = smoothCornerRound frame10GreenW0Verts (1 / 65536 : ℝ) →
      Disjoint (Set.range B₁₀.curve) (Set.range G₁₀.curve) ∧
      (∃ Ψ_B : AmbientIsotopy,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ_B.H t x = x) ∧
        Ψ_B.H 1 '' Set.range B₁₀.curve = Set.range B_vt.curve ∧
        Ψ_B.H 1 '' Set.range G₁₀.curve = Set.range G₁₀.curve) ∧
      (∃ Ψ_G : AmbientIsotopy,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ_G.H t x = x) ∧
        Ψ_G.H 1 '' Set.range B_vt.curve = Set.range B_vt.curve ∧
        Ψ_G.H 1 '' Set.range G₁₀.curve = Set.range G₀.curve) :=
by
  
  
  
  
  let scaleToR3 (s : ℝ) (p : ℤ × ℤ × ℤ) : R3 :=
    BraidClosure.mkR3 ((p.1 : ℝ) / s) ((p.2.1 : ℝ) / s) ((p.2.2 : ℝ) / s)
  let listHull (s : ℝ) (S : List (ℤ × ℤ × ℤ)) : Set R3 :=
    convexHull ℝ (scaleToR3 s '' {p | p ∈ S})
  let linForm (w : ℤ × ℤ × ℤ) (x : R3) : ℝ :=
    (w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2
  have hQ64_eq : q64ToR3 = scaleToR3 64 := rfl
  have hQ1024_eq : q1024ToR3 = scaleToR3 1024 := rfl
  have hQ4096_eq : q4096ToR3 = scaleToR3 4096 := rfl
  have hCornerTri_congr : ∀ {V₁ V₂ : List R3} (hV : V₁ = V₂) {ε₁ ε₂ : ℝ} (hε : ε₁ = ε₂)
      (k : Fin V₁.length),
      cornerTri V₁ ε₁ k = cornerTri V₂ ε₂ ⟨k.val, hV ▸ k.isLt⟩ := by
    rintro V₁ _ rfl ε₁ _ rfl k
    rfl
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hScale_mul : ∀ (s : ℝ) (c : ℤ), (c : ℝ) ≠ 0 → ∀ (q : ℤ × ℤ × ℤ),
      scaleToR3 s q = scaleToR3 (s * (c : ℝ)) (f10raScale c q) := by
    intro s c hc q
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · dsimp [scaleToR3, f10raScale, BraidClosure.mkR3]
        push_cast
        rw [mul_comm (c : ℝ), mul_div_mul_right _ s hc]
  have hLiftHull : ∀ (s t : ℝ) (c : ℤ), (c : ℝ) ≠ 0 → s * (c : ℝ) = t →
      ∀ (S : List (ℤ × ℤ × ℤ)), listHull s S ⊆ listHull t (S.map (f10raScale c)) := by
    intro s t c hc hst S
    apply convexHull_mono
    rintro x ⟨p, hp, rfl⟩
    rw [hScale_mul s c hc p, hst]
    exact ⟨f10raScale c p, List.mem_map_of_mem hp, rfl⟩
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
      linForm w (scaleToR3 s p) = (f10raDot w p : ℝ) / s := by
    intro w p s
    dsimp [linForm, scaleToR3, f10raDot]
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
  have hSepOneDir_sound : ∀ (s : ℝ), 0 < s →
      ∀ (w : ℤ × ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ × ℤ)),
      f10raSepOneDir w S₁ S₂ = true → Disjoint (listHull s S₁) (listHull s S₂) := by
    intro s hs w S₁ S₂ hsep
    rcases S₁ with _ | ⟨p₀, ps⟩
    · dsimp [listHull]
      have hemp : (scaleToR3 s '' {p : ℤ × ℤ × ℤ | p ∈ ([] : List (ℤ × ℤ × ℤ))}) = ∅ := by
        ext x; simp
      rw [hemp, convexHull_empty]
      exact disjoint_bot_left
    · dsimp [f10raSepOneDir] at hsep
      let m : ℤ := (ps.map (f10raDot w)).foldr max (f10raDot w p₀)
      have hS₂ : ∀ q ∈ S₂, m < f10raDot w q :=
        fun q hq => of_decide_eq_true (List.all_eq_true.mp hsep q hq)
      have hSub₁ : listHull s (p₀ :: ps) ⊆ {x : R3 | linForm w x ≤ (m : ℝ) / s} := by
        apply convexHull_min
        · rintro x ⟨p, hp, rfl⟩
          change linForm w (scaleToR3 s p) ≤ (m : ℝ) / s
          rw [hLinForm_scale]
          have hpm : f10raDot w p ≤ m := by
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
      f10raSepByBank bank S₁ S₂ = true → Disjoint (listHull s S₁) (listHull s S₂) := by
    intro s hs bank S₁ S₂ hsep
    rcases List.any_eq_true.mp hsep with ⟨w, _, hw⟩
    rcases Bool.or_eq_true_iff.mp hw with h1 | h2
    · exact hSepOneDir_sound s hs w S₁ S₂ h1
    · exact (hSepOneDir_sound s hs w S₂ S₁ h2).symm

  have hMapVert_getD : ∀ (s : ℝ) (Q : List (ℤ × ℤ × ℤ)) (j : ℕ)
      (hj : j < (Q.map (scaleToR3 s)).length),
      (Q.map (scaleToR3 s))[j]'hj = scaleToR3 s (Q.getD j (0, 0, 0)) := by
    intro s Q j hj
    have hjQ : j < Q.length := by simpa using hj
    rw [List.getElem_map, List.getD_eq_getElem Q (0, 0, 0) hjQ]
  have hBlend : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (q₁ q₂ : ℤ × ℤ × ℤ) (r : ℤ),
      (1 - (r : ℝ) / (D : ℝ)) • scaleToR3 s q₁ + ((r : ℝ) / (D : ℝ)) • scaleToR3 s q₂ =
        scaleToR3 (s * (D : ℝ)) (f10raAdd (f10raScale ((D : ℤ) - r) q₁) (f10raScale r q₂)) := by
    intro s hs D hD q₁ q₂ r
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [scaleToR3, f10raAdd, f10raScale, BraidClosure.mkR3]
        push_cast
        field_simp [hs_ne, hD_ne]
  have hPlCurve_frac : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ (m : ℕ), m < Q.length → ∀ (r : ℤ), 0 ≤ r → r < (D : ℤ) →
      plCurve (Q.map (scaleToR3 s)) ((m : ℝ) + (r : ℝ) / (D : ℝ)) =
        scaleToR3 (s * (D : ℝ)) (f10raAdd (f10raScale ((D : ℤ) - r) (Q.getD m (0, 0, 0)))
          (f10raScale r (Q.getD ((m + 1) % Q.length) (0, 0, 0)))) := by
    intro s hs D hD Q hLen m hm r hr0 hr1
    let n : ℕ := Q.length
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hVLen : (Q.map (scaleToR3 s)).length = n := List.length_map _
    have hVNe : (Q.map (scaleToR3 s)).length ≠ 0 := by omega
    have hr_lo : (0 : ℝ) ≤ (r : ℝ) / (D : ℝ) :=
      div_nonneg (by exact_mod_cast hr0) (le_of_lt hD_pos)
    have hr_hi : (r : ℝ) / (D : ℝ) < 1 :=
      (div_lt_one hD_pos).mpr (by exact_mod_cast hr1)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
    have hfl_div :
        Int.floor (((m : ℝ) + (r : ℝ) / (D : ℝ)) / ((Q.map (scaleToR3 s)).length : ℝ)) = 0 := by
      rw [hVLen, Int.floor_eq_iff]
      push_cast
      constructor
      · exact div_nonneg (by linarith) (le_of_lt hn_pos)
      · rw [zero_add, div_lt_one hn_pos]; linarith
    have hfl_s : Int.floor ((m : ℝ) + (r : ℝ) / (D : ℝ)) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold plCurve
    simp only [hVNe, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left]
    rw [hMapVert_getD, hMapVert_getD, hVLen, Nat.mod_eq_of_lt hm]
    exact hBlend s hs D hD _ _ r
  have hPlCurve_sub : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ (m : ℕ), m < Q.length →
      plCurve (Q.map (scaleToR3 s)) ((m : ℝ) - 1 / (D : ℝ)) =
        scaleToR3 (s * (D : ℝ)) (f10raAdd (f10raScale ((D : ℤ) - 1) (Q.getD m (0, 0, 0)))
          (Q.getD ((m + Q.length - 1) % Q.length) (0, 0, 0))) := by
    intro s hs D hD Q hLen m hm
    let n : ℕ := Q.length
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    have hEps_pos : (0 : ℝ) < 1 / (D : ℝ) := one_div_pos.mpr hD_pos
    have hEps_le : 1 / (D : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD)
    by_cases hm0 : m = 0
    · subst hm0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLen
      have hVLen : (Q.map (scaleToR3 s)).length = n := List.length_map _
      have hVNe : (Q.map (scaleToR3 s)).length ≠ 0 := by omega
      have hfl_div :
          Int.floor (((0 : ℝ) - 1 / (D : ℝ)) / ((Q.map (scaleToR3 s)).length : ℝ)) = -1 := by
        rw [hVLen, Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ hn_pos]; linarith
        · rw [div_lt_iff₀ hn_pos]; linarith
      let s0 : ℝ := ((0 : ℝ) - 1 / (D : ℝ)) - ((Q.map (scaleToR3 s)).length : ℝ) * ((-1 : ℤ) : ℝ)
      have hs0_eq : s0 = ((n - 1 : ℕ) : ℝ) + (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) := by
        dsimp [s0]
        rw [hVLen, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        field_simp [hD_ne]
        ring
      have hDm1_lo : (0 : ℝ) ≤ (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) :=
        div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (D : ℤ) - 1 by omega)) (le_of_lt hD_pos)
      have hDm1_hi : (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) < 1 :=
        (div_lt_one hD_pos).mpr (by exact_mod_cast (show (D : ℤ) - 1 < (D : ℤ) by omega))
      have hfl_s : Int.floor s0 = ((n - 1 : ℕ) : ℤ) := by
        rw [hs0_eq, Int.floor_eq_iff]
        push_cast at hDm1_lo hDm1_hi ⊢
        constructor <;> linarith
      have htoNat : (Int.floor s0).toNat = n - 1 := by
        rw [hfl_s, Int.toNat_natCast]
      have halpha : s0 - (((n - 1 : ℕ) : ℝ)) = (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) := by
        rw [hs0_eq]; ring
      simp only [Nat.cast_zero]
      unfold plCurve
      simp only [hVNe, ↓reduceDIte, hfl_div]
      change (1 - (s0 - (((Int.floor s0).toNat : ℕ) : ℝ))) •
          (Q.map (scaleToR3 s))[(Int.floor s0).toNat % (Q.map (scaleToR3 s)).length]'_ +
        (s0 - (((Int.floor s0).toNat : ℕ) : ℝ)) •
          (Q.map (scaleToR3 s))[((Int.floor s0).toNat + 1) % (Q.map (scaleToR3 s)).length]'_ = _
      rw [hMapVert_getD, hMapVert_getD]
      simp only [htoNat, halpha, hVLen]
      have hmod_prev : (n - 1) % n = (0 + n - 1) % n := by simp
      have hmod_curr : (n - 1 + 1) % n = 0 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      rw [hmod_prev, hmod_curr, hBlend s hs D hD _ _ ((D : ℤ) - 1)]
      congr 1
      dsimp [f10raAdd, f10raScale, n]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · have hm1 : 1 ≤ m := by omega
      have harg : (m : ℝ) - 1 / (D : ℝ) =
          ((m - 1 : ℕ) : ℝ) + (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) := by
        rw [Nat.cast_sub hm1]
        push_cast
        field_simp [hD_ne]
        ring
      rw [harg, hPlCurve_frac s hs D hD Q hLen (m - 1) (by omega)
        ((D : ℤ) - 1) (by omega) (by omega)]
      have hmod_curr : (m - 1 + 1) % n = m := by
        rw [Nat.sub_add_cancel hm1]
        exact Nat.mod_eq_of_lt hm
      have hmod_prev : m - 1 = (m + n - 1) % n := by
        have heq : m + n - 1 = n + (m - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : m - 1 < n)]
      change scaleToR3 (s * (D : ℝ))
        (f10raAdd (f10raScale ((D : ℤ) - ((D : ℤ) - 1)) (Q.getD (m - 1) (0, 0, 0)))
          (f10raScale ((D : ℤ) - 1) (Q.getD ((m - 1 + 1) % n) (0, 0, 0)))) = _
      rw [hmod_curr, ← hmod_prev]
      congr 1
      dsimp [f10raAdd, f10raScale, n]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

  have hEdge_sub_hull : ∀ (s : ℝ) (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ i : Fin (Q.map (scaleToR3 s)).length,
      segment ℝ ((Q.map (scaleToR3 s))[i.val]'i.isLt)
        ((Q.map (scaleToR3 s))[(i.val + 1) % (Q.map (scaleToR3 s)).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
      listHull s (f10raEdgePts Q i.val) := by
    intro s Q _ i
    have hmod_eq : (i.val + 1) % (Q.map (scaleToR3 s)).length = (i.val + 1) % Q.length :=
      congrArg ((i.val + 1) % ·) (List.length_map _)
    apply segment_subset_convexHull
    · rw [hMapVert_getD]; exact ⟨_, by simp [f10raEdgePts], rfl⟩
    · rw [hMapVert_getD, hmod_eq]; exact ⟨_, by simp [f10raEdgePts], rfl⟩

  have hCorner_sub_hull : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ k : Fin (Q.map (scaleToR3 s)).length,
      cornerTri (Q.map (scaleToR3 s)) (1 / (D : ℝ)) k ⊆
        listHull (s * (D : ℝ)) (f10raCornerPts (D : ℤ) Q k.val) := by
    intro s hs D hD Q hLen k
    have hkQ : k.val < Q.length := by simpa using k.isLt
    have hD_ne : ((D : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (show (D : ℤ) ≠ 0 by omega)
    apply convexHull_mono
    rintro x (rfl | rfl | rfl)
    · rw [hPlCurve_sub s hs D hD Q hLen k.val hkQ]
      exact ⟨_, by simp [f10raCornerPts], rfl⟩
    · rw [hMapVert_getD s Q k.val k.isLt, hScale_mul s (D : ℤ) hD_ne]
      simpa [f10raCornerPts] using
        (show scaleToR3 (s * ((D : ℤ) : ℝ)) (f10raScale (D : ℤ) (Q.getD k.val (0, 0, 0))) ∈
            scaleToR3 (s * (D : ℝ)) '' {p | p ∈ f10raCornerPts (D : ℤ) Q k.val} from
          ⟨_, by simp [f10raCornerPts], by push_cast; rfl⟩)
    · have h1 : (k.val : ℝ) + (1 / (D : ℝ)) = (k.val : ℝ) + ((1 : ℤ) : ℝ) / (D : ℝ) := by
        push_cast; rfl
      rw [h1, hPlCurve_frac s hs D hD Q hLen k.val hkQ 1 (by omega) (by omega)]
      refine ⟨_, ?_, rfl⟩
      simp [f10raCornerPts, f10raScale]

  have hTrunc_sub_hull : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ k : Fin (Q.map (scaleToR3 s)).length,
      truncSeg (Q.map (scaleToR3 s)) (1 / (D : ℝ)) k ⊆
        listHull (s * (D : ℝ)) (f10raTruncPts (D : ℤ) Q k.val) := by
    intro s hs D hD Q hLen k
    have hkQ : k.val < Q.length := by simpa using k.isLt
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    unfold truncSeg
    apply segment_subset_convexHull
    · have h1 : (k.val : ℝ) + (1 / (D : ℝ)) = (k.val : ℝ) + ((1 : ℤ) : ℝ) / (D : ℝ) := by
        push_cast; rfl
      rw [h1, hPlCurve_frac s hs D hD Q hLen k.val hkQ 1 (by omega) (by omega)]
      refine ⟨_, ?_, rfl⟩
      simp [f10raTruncPts, f10raScale]
    · have h2 : (k.val : ℝ) + 1 - (1 / (D : ℝ)) =
          (k.val : ℝ) + (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) := by
        push_cast; field_simp [hD_ne]; ring
      rw [h2, hPlCurve_frac s hs D hD Q hLen k.val hkQ ((D : ℤ) - 1) (by omega) (by omega)]
      have hSub1 : (D : ℤ) - ((D : ℤ) - 1) = 1 := by omega
      refine ⟨_, ?_, rfl⟩
      simp [f10raTruncPts, hSub1, f10raScale]

  have hG0_clean_eq : frame10GreenWkQ1024 0 = f10raGreenW0Q1024 := by decide

  
  
  
  have hStep2 :
      ValidRoundingRadius frame10BlueVerts (1 / 1024 : ℝ) ∧
      ValidRoundingRadius frame10BlueVtVerts (1 / 65536 : ℝ) ∧
      ValidRoundingRadius frame10GreenVerts (1 / 1024 : ℝ) ∧
      ValidRoundingRadius frame10GreenW0Verts (1 / 65536 : ℝ) := by
    have hValid_sound : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
        ∀ (bank : List (ℤ × ℤ × ℤ)) (Q : List (ℤ × ℤ × ℤ)),
        f10raCheckValidRadius bank (D : ℤ) Q = true →
        ValidRoundingRadius (Q.map (scaleToR3 s)) (1 / (D : ℝ)) := by
      intro s hs D hD bank Q hChk
      dsimp [f10raCheckValidRadius] at hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hLenB, hRest⟩
      rcases Bool.and_eq_true_iff.mp hRest with ⟨hCC, hCT⟩
      have hLen : 3 ≤ Q.length := of_decide_eq_true hLenB
      have hLenV : 3 ≤ (Q.map (scaleToR3 s)).length := by simpa using hLen
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hsD_pos : 0 < s * (D : ℝ) := mul_pos hs hD_pos
      have hEps_pos : (0 : ℝ) < 1 / (D : ℝ) := one_div_pos.mpr hD_pos
      have hEps_le : 1 / (D : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD)
      let corners := (List.range Q.length).map (fun m => (m, f10raCornerPts (D : ℤ) Q m))
      let truncs := (List.range Q.length).map (fun m => (m, f10raTruncPts (D : ℤ) Q m))
      have hCC_lt : ∀ (i j : Fin (Q.map (scaleToR3 s)).length), i.val < j.val →
          Disjoint (cornerTri (Q.map (scaleToR3 s)) (1 / (D : ℝ)) i)
            (cornerTri (Q.map (scaleToR3 s)) (1 / (D : ℝ)) j) := by
        intro i j hij
        have hiQ : i.val < Q.length := by simpa using i.isLt
        have hjQ : j.val < Q.length := by simpa using j.isLt
        have hMemI : (i.val, f10raCornerPts (D : ℤ) Q i.val) ∈ corners :=
          List.mem_map_of_mem (List.mem_range.mpr hiQ)
        have hMemJ : (j.val, f10raCornerPts (D : ℤ) Q j.val) ∈ corners :=
          List.mem_map_of_mem (List.mem_range.mpr hjQ)
        have hPair := List.all_eq_true.mp (List.all_eq_true.mp hCC _ hMemI) _ hMemJ
        have hSep : f10raSepByBank bank (f10raCornerPts (D : ℤ) Q i.val)
            (f10raCornerPts (D : ℤ) Q j.val) = true := by
          rcases Bool.or_eq_true_iff.mp hPair with hNotLt | hS
          · rw [decide_eq_true hij] at hNotLt
            cases hNotLt
          · exact hS
        exact Disjoint.mono
          (hCorner_sub_hull s hs D hD Q hLen i)
          (hCorner_sub_hull s hs D hD Q hLen j)
          (hSepSound (s * (D : ℝ)) hsD_pos bank _ _ hSep)
      refine ⟨hLenV, hEps_pos, hEps_le, ?_, ?_⟩
      · intro i j hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact hCC_lt i j hlt
        · exact absurd (Fin.ext heq) hij
        · exact (hCC_lt j i hgt).symm
      · intro k j hjk hmod
        have hkQ : k.val < Q.length := by simpa using k.isLt
        have hjQ : j.val < Q.length := by simpa using j.isLt
        have hmod' : (j.val + 1) % Q.length ≠ k.val := by
          rwa [← congrArg ((j.val + 1) % ·) (List.length_map (scaleToR3 s))]
        have hMemK : (k.val, f10raCornerPts (D : ℤ) Q k.val) ∈ corners :=
          List.mem_map_of_mem (List.mem_range.mpr hkQ)
        have hMemJ : (j.val, f10raTruncPts (D : ℤ) Q j.val) ∈ truncs :=
          List.mem_map_of_mem (List.mem_range.mpr hjQ)
        have hPair := List.all_eq_true.mp (List.all_eq_true.mp hCT _ hMemK) _ hMemJ
        have hSep : f10raSepByBank bank (f10raCornerPts (D : ℤ) Q k.val)
            (f10raTruncPts (D : ℤ) Q j.val) = true := by
          rcases Bool.or_eq_true_iff.mp hPair with h12 | hS
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · exact absurd (beq_iff_eq.mp h1) hjk
            · exact absurd (beq_iff_eq.mp h2) hmod'
          · exact hS
        exact Disjoint.mono
          (hCorner_sub_hull s hs D hD Q hLen k)
          (hTrunc_sub_hull s hs D hD Q hLen j)
          (hSepSound (s * (D : ℝ)) hsD_pos bank _ _ hSep)

    have hC1 : f10raCheckValidRadius f10raCov3 1024 frame10BlueQ64 = true := by decide
    have hC2 : f10raCheckValidRadius f10raCov3 65536 frame10BlueVtQ4096 = true := by decide
    have hC3 : f10raCheckValidRadius f10raCov7 1024 frame10GreenQ64 = true := by decide
    have hC4 : f10raCheckValidRadius f10raCov7 65536 f10raGreenW0Q1024 = true := by decide
    have hV1 : ValidRoundingRadius frame10BlueVerts (1 / 1024 : ℝ) := by
      unfold frame10BlueVerts; rw [hQ64_eq]
      simpa using hValid_sound 64 (by norm_num) 1024 (by omega) f10raCov3 frame10BlueQ64 hC1
    have hV2 : ValidRoundingRadius frame10BlueVtVerts (1 / 65536 : ℝ) := by
      unfold frame10BlueVtVerts; rw [hQ4096_eq]
      simpa using hValid_sound 4096 (by norm_num) 65536 (by omega) f10raCov3 frame10BlueVtQ4096 hC2
    have hV3 : ValidRoundingRadius frame10GreenVerts (1 / 1024 : ℝ) := by
      unfold frame10GreenVerts; rw [hQ64_eq]
      simpa using hValid_sound 64 (by norm_num) 1024 (by omega) f10raCov7 frame10GreenQ64 hC3
    have hV4 : ValidRoundingRadius frame10GreenW0Verts (1 / 65536 : ℝ) := by
      unfold frame10GreenW0Verts; rw [hG0_clean_eq, hQ1024_eq]
      simpa using hValid_sound 1024 (by norm_num) 65536 (by omega) f10raCov7 f10raGreenW0Q1024 hC4
    exact ⟨hV1, hV2, hV3, hV4⟩
  rcases hStep2 with ⟨hValidB10, hValidBvt, hValidG10, hValidG0⟩

  
  
  
  
  have hAvoidTorus28_sound : ∀ S : List (ℤ × ℤ × ℤ),
      f10raAvoidTorus28 S = true → Disjoint (listHull 268435456 S) rbgTorus3 := by
    intro S hAv
    dsimp [f10raAvoidTorus28] at hAv
    rcases Bool.or_eq_true_iff.mp hAv with h1_7 | h8
    · rcases Bool.or_eq_true_iff.mp h1_7 with h1_6 | h7
      · rcases Bool.or_eq_true_iff.mp h1_6 with h1_5 | h6
        · rcases Bool.or_eq_true_iff.mp h1_5 with h1_4 | h5
          · rcases Bool.or_eq_true_iff.mp h1_4 with h1_3 | h4
            · rcases Bool.or_eq_true_iff.mp h1_3 with h1_2 | h3
              · rcases Bool.or_eq_true_iff.mp h1_2 with h1 | h2
                · have hSub : listHull 268435456 S ⊆ {x : R3 | (1 / 16 : ℝ) < linForm (0, 0, 1) x} := by
                    apply convexHull_min
                    · rintro x ⟨p, hp, rfl⟩
                      have hpz : (16777216 : ℝ) < (p.2.2 : ℝ) := by
                        exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h1 p hp)
                      change (1 / 16 : ℝ) < linForm (0, 0, 1) (scaleToR3 268435456 p)
                      rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                    · exact convex_halfSpace_gt (hLinForm_linear (0, 0, 1)) (1 / 16)
                  refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
                  have hz_gt : (1 / 16 : ℝ) < x 2 := by
                    have := hSub hxS; dsimp [linForm] at this; linarith
                  linarith [(abs_le.mp hxT.2.2).2]
                · have hSub : listHull 268435456 S ⊆ {x : R3 | linForm (0, 0, 1) x < -(1 / 16 : ℝ)} := by
                    apply convexHull_min
                    · rintro x ⟨p, hp, rfl⟩
                      have hpz : (p.2.2 : ℝ) < -16777216 := by
                        exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h2 p hp)
                      change linForm (0, 0, 1) (scaleToR3 268435456 p) < -(1 / 16 : ℝ)
                      rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                    · exact convex_halfSpace_lt (hLinForm_linear (0, 0, 1)) (-(1 / 16))
                  refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
                  have hz_lt : x 2 < -(1 / 16 : ℝ) := by
                    have := hSub hxS; dsimp [linForm] at this; linarith
                  linarith [(abs_le.mp hxT.2.2).1]
              · have hSub : listHull 268435456 S ⊆ {x : R3 | linForm (1, 0, 0) x < -(9 / 8 : ℝ)} := by
                  apply convexHull_min
                  · rintro x ⟨p, hp, rfl⟩
                    have hpx : (p.1 : ℝ) < -301989888 := by
                      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h3 p hp)
                    change linForm (1, 0, 0) (scaleToR3 268435456 p) < -(9 / 8 : ℝ)
                    rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                  · exact convex_halfSpace_lt (hLinForm_linear (1, 0, 0)) (-(9 / 8))
                refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
                have hx0_lt : x 0 < -(9 / 8 : ℝ) := by
                  have := hSub hxS; dsimp [linForm] at this; linarith
                have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
                nlinarith [sq_nonneg (x 1)]
            · have hSub : listHull 268435456 S ⊆ {x : R3 | (9 / 8 : ℝ) < linForm (1, 0, 0) x} := by
                apply convexHull_min
                · rintro x ⟨p, hp, rfl⟩
                  have hpx : (301989888 : ℝ) < (p.1 : ℝ) := by
                    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h4 p hp)
                  change (9 / 8 : ℝ) < linForm (1, 0, 0) (scaleToR3 268435456 p)
                  rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                · exact convex_halfSpace_gt (hLinForm_linear (1, 0, 0)) (9 / 8)
              refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
              have hx0_gt : (9 / 8 : ℝ) < x 0 := by
                have := hSub hxS; dsimp [linForm] at this; linarith
              have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
              nlinarith [sq_nonneg (x 1)]
          · have hSub : listHull 268435456 S ⊆ {x : R3 | (13 / 8 : ℝ) < linForm (1, -1, 0) x} := by
              apply convexHull_min
              · rintro x ⟨p, hp, rfl⟩
                have hpd : (436207616 : ℤ) < p.1 - p.2.1 :=
                  of_decide_eq_true (List.all_eq_true.mp h5 p hp)
                have hpdR : (436207616 : ℝ) < (p.1 : ℝ) - (p.2.1 : ℝ) := by exact_mod_cast hpd
                change (13 / 8 : ℝ) < linForm (1, -1, 0) (scaleToR3 268435456 p)
                rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
              · exact convex_halfSpace_gt (hLinForm_linear (1, -1, 0)) (13 / 8)
            refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
            have hdiff_gt : (13 / 8 : ℝ) < x 0 - x 1 := by
              have := hSub hxS; dsimp [linForm] at this; linarith
            have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
            nlinarith [sq_nonneg (x 0 + x 1)]
        · have hSub : listHull 268435456 S ⊆ {x : R3 | (13 / 8 : ℝ) < linForm (-1, 1, 0) x} := by
            apply convexHull_min
            · rintro x ⟨p, hp, rfl⟩
              have hpd : (436207616 : ℤ) < p.2.1 - p.1 :=
                of_decide_eq_true (List.all_eq_true.mp h6 p hp)
              have hpdR : (436207616 : ℝ) < (p.2.1 : ℝ) - (p.1 : ℝ) := by exact_mod_cast hpd
              change (13 / 8 : ℝ) < linForm (-1, 1, 0) (scaleToR3 268435456 p)
              rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
            · exact convex_halfSpace_gt (hLinForm_linear (-1, 1, 0)) (13 / 8)
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hdiff_gt : (13 / 8 : ℝ) < x 1 - x 0 := by
            have := hSub hxS; dsimp [linForm] at this; linarith
          have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
          nlinarith [sq_nonneg (x 0 + x 1)]
      · have hSub : listHull 268435456 S ⊆
            ({x : R3 | -(42 / 64 : ℝ) ≤ linForm (1, 0, 0) x} ∩
             {x : R3 | linForm (1, 0, 0) x ≤ (42 / 64 : ℝ)}) ∩
            ({x : R3 | -(37 / 64 : ℝ) ≤ linForm (0, 1, 0) x} ∩
             {x : R3 | linForm (0, 1, 0) x ≤ (37 / 64 : ℝ)}) := by
          apply convexHull_min
          · rintro x ⟨p, hp, rfl⟩
            obtain ⟨hx1, hx2, hy1, hy2⟩ := of_decide_eq_true (List.all_eq_true.mp h7 p hp)
            have hpx1 : (-176160768 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx1
            have hpx2 : (p.1 : ℝ) ≤ 176160768 := by exact_mod_cast hx2
            have hpy1 : (-155189248 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast hy1
            have hpy2 : (p.2.1 : ℝ) ≤ 155189248 := by exact_mod_cast hy2
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
            · change -(42 / 64 : ℝ) ≤ linForm (1, 0, 0) (scaleToR3 268435456 p)
              rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
            · change linForm (1, 0, 0) (scaleToR3 268435456 p) ≤ (42 / 64 : ℝ)
              rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
            · change -(37 / 64 : ℝ) ≤ linForm (0, 1, 0) (scaleToR3 268435456 p)
              rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
            · change linForm (0, 1, 0) (scaleToR3 268435456 p) ≤ (37 / 64 : ℝ)
              rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · exact ((convex_halfSpace_ge (hLinForm_linear (1, 0, 0)) _).inter
              (convex_halfSpace_le (hLinForm_linear (1, 0, 0)) _)).inter
              ((convex_halfSpace_ge (hLinForm_linear (0, 1, 0)) _).inter
              (convex_halfSpace_le (hLinForm_linear (0, 1, 0)) _))
        refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
        rcases hSub hxS with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
        dsimp [linForm] at hx0a hx0b hx1a hx1b
        have hr_ge : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
        nlinarith
    · have hSub : listHull 268435456 S ⊆
          ({x : R3 | -(24 / 64 : ℝ) ≤ linForm (1, 0, 0) x} ∩
           {x : R3 | linForm (1, 0, 0) x ≤ (24 / 64 : ℝ)}) ∩
          ({x : R3 | -(50 / 64 : ℝ) ≤ linForm (0, 1, 0) x} ∩
           {x : R3 | linForm (0, 1, 0) x ≤ (50 / 64 : ℝ)}) := by
        apply convexHull_min
        · rintro x ⟨p, hp, rfl⟩
          obtain ⟨hx1, hx2, hy1, hy2⟩ := of_decide_eq_true (List.all_eq_true.mp h8 p hp)
          have hpx1 : (-100663296 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx1
          have hpx2 : (p.1 : ℝ) ≤ 100663296 := by exact_mod_cast hx2
          have hpy1 : (-209715200 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast hy1
          have hpy2 : (p.2.1 : ℝ) ≤ 209715200 := by exact_mod_cast hy2
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · change -(24 / 64 : ℝ) ≤ linForm (1, 0, 0) (scaleToR3 268435456 p)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · change linForm (1, 0, 0) (scaleToR3 268435456 p) ≤ (24 / 64 : ℝ)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · change -(50 / 64 : ℝ) ≤ linForm (0, 1, 0) (scaleToR3 268435456 p)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · change linForm (0, 1, 0) (scaleToR3 268435456 p) ≤ (50 / 64 : ℝ)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
        · exact ((convex_halfSpace_ge (hLinForm_linear (1, 0, 0)) _).inter
            (convex_halfSpace_le (hLinForm_linear (1, 0, 0)) _)).inter
            ((convex_halfSpace_ge (hLinForm_linear (0, 1, 0)) _).inter
            (convex_halfSpace_le (hLinForm_linear (0, 1, 0)) _))
      refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
      rcases hSub hxS with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      dsimp [linForm] at hx0a hx0b hx1a hx1b
      have hr_ge : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
      nlinarith

  have hSimple_sound : ∀ (s : ℝ), 0 < s → ∀ Q : List (ℤ × ℤ × ℤ),
      f10raCheckSimple Q = true → IsSimplePoly (Q.map (scaleToR3 s)) := by
    intro s hs Q hChk
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hScale_inj : ∀ q₁ q₂ : ℤ × ℤ × ℤ, scaleToR3 s q₁ = scaleToR3 s q₂ → q₁ = q₂ := by
      intro q₁ q₂ hEq
      have h0 : (scaleToR3 s q₁) 0 = (scaleToR3 s q₂) 0 := congrArg (fun v : R3 => v 0) hEq
      have h1 : (scaleToR3 s q₁) 1 = (scaleToR3 s q₂) 1 := congrArg (fun v : R3 => v 1) hEq
      have h2 : (scaleToR3 s q₁) 2 = (scaleToR3 s q₂) 2 := congrArg (fun v : R3 => v 2) hEq
      dsimp [scaleToR3, BraidClosure.mkR3] at h0 h1 h2
      have i0 : q₁.1 = q₂.1 := by exact_mod_cast (div_left_inj' hs_ne).mp h0
      have i1 : q₁.2.1 = q₂.2.1 := by exact_mod_cast (div_left_inj' hs_ne).mp h1
      have i2 : q₁.2.2 = q₂.2.2 := by exact_mod_cast (div_left_inj' hs_ne).mp h2
      exact Prod.ext i0 (Prod.ext i1 i2)
    have hAdjTurn_sound : ∀ (q₀ q₁ q₂ : ℤ × ℤ × ℤ),
        q₀ ≠ q₁ →
        (f10raCross (f10raSub q₁ q₀) (f10raSub q₂ q₁) ≠ (0, 0, 0) ∨
          0 < f10raDot (f10raSub q₁ q₀) (f10raSub q₂ q₁)) →
        segment ℝ (scaleToR3 s q₀) (scaleToR3 s q₁) ∩
          segment ℝ (scaleToR3 s q₁) (scaleToR3 s q₂) ⊆ {scaleToR3 s q₁} := by
      intro q₀ q₁ q₂ hne hturn x ⟨hx₁, hx₂⟩
      rw [segment_eq_image] at hx₁ hx₂
      rcases hx₁ with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      rcases hx₂ with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
      let u : ℤ × ℤ × ℤ := f10raSub q₁ q₀
      let v : ℤ × ℤ × ℤ := f10raSub q₂ q₁
      have hc0 : (1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ) = 0 := by
        have h0 := congrArg (fun w : R3 => w 0) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        dsimp [scaleToR3, BraidClosure.mkR3] at h0
        have hId : (1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ) =
            (((1 - β) * ((q₁.1 : ℝ) / s) + β * ((q₂.1 : ℝ) / s)) -
             ((1 - α) * ((q₀.1 : ℝ) / s) + α * ((q₁.1 : ℝ) / s))) * s := by
          dsimp [u, v, f10raSub]; push_cast; field_simp [hs_ne]; ring
        rw [h0, sub_self, zero_mul] at hId
        exact hId
      have hc1 : (1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ) = 0 := by
        have h1 := congrArg (fun w : R3 => w 1) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
        dsimp [scaleToR3, BraidClosure.mkR3] at h1
        have hId : (1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ) =
            (((1 - β) * ((q₁.2.1 : ℝ) / s) + β * ((q₂.2.1 : ℝ) / s)) -
             ((1 - α) * ((q₀.2.1 : ℝ) / s) + α * ((q₁.2.1 : ℝ) / s))) * s := by
          dsimp [u, v, f10raSub]; push_cast; field_simp [hs_ne]; ring
        rw [h1, sub_self, zero_mul] at hId
        exact hId
      have hc2 : (1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ) = 0 := by
        have h2 := congrArg (fun w : R3 => w 2) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        dsimp [scaleToR3, BraidClosure.mkR3] at h2
        have hId : (1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ) =
            (((1 - β) * ((q₁.2.2 : ℝ) / s) + β * ((q₂.2.2 : ℝ) / s)) -
             ((1 - α) * ((q₀.2.2 : ℝ) / s) + α * ((q₁.2.2 : ℝ) / s))) * s := by
          dsimp [u, v, f10raSub]; push_cast; field_simp [hs_ne]; ring
        rw [h2, sub_self, zero_mul] at hId
        exact hId
      have hα_eq1 : α = 1 := by
        rcases hturn with hCr | hDt
        · let cr : ℤ × ℤ × ℤ := f10raCross u v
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
            dsimp [cr, f10raCross]; push_cast; ring
          rw [hc0, hc1, hc2] at hId
          have h0_mul : (1 - α) * ((cr.1 : ℝ) ^ 2 + (cr.2.1 : ℝ) ^ 2 + (cr.2.2 : ℝ) ^ 2) = 0 := by
            linarith
          rcases mul_eq_zero.mp h0_mul with h1a | hsq <;> linarith
        · have huSq_pos : (0 : ℝ) < (u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2 := by
            have huZ_pos : (0 : ℤ) < u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 := by
              by_contra hle
              have h0z : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              have h1z : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              have h2z : u.2.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              dsimp [u, f10raSub] at h0z h1z h2z
              exact hne (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
            exact_mod_cast huZ_pos
          have hDtR : (0 : ℝ) < (u.1 : ℝ) * (v.1 : ℝ) + (u.2.1 : ℝ) * (v.2.1 : ℝ) +
              (u.2.2 : ℝ) * (v.2.2 : ℝ) := by
            dsimp [f10raDot] at hDt; exact_mod_cast hDt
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

    dsimp [f10raCheckSimple] at hChk
    rcases Bool.and_eq_true_iff.mp hChk with ⟨hLenB, hRest⟩
    rcases Bool.and_eq_true_iff.mp hRest with ⟨hAdjB, hNonAdjB⟩
    have hLen : 3 ≤ Q.length := of_decide_eq_true hLenB
    have hLenV : 3 ≤ (Q.map (scaleToR3 s)).length := by simpa using hLen
    rw [(pl_curve_iff_segment_simple (Q.map (scaleToR3 s)) hLenV).2.1]
    refine ⟨hLenV, ?_, ?_, ?_⟩
    · intro i
      have hiQ : i.val < Q.length := by simpa using i.isLt
      have hRow := List.all_eq_true.mp hAdjB i.val (List.mem_range.mpr hiQ)
      rcases Bool.and_eq_true_iff.mp hRow with ⟨hneB, _⟩
      have hneZ : Q.getD i.val (0, 0, 0) ≠ Q.getD ((i.val + 1) % Q.length) (0, 0, 0) :=
        bne_iff_ne.mp hneB
      have hmod1 : (i.val + 1) % (Q.map (scaleToR3 s)).length = (i.val + 1) % Q.length :=
        congrArg ((i.val + 1) % ·) (List.length_map _)
      rw [hMapVert_getD, hMapVert_getD, hmod1]
      intro hEq
      exact hneZ (hScale_inj _ _ hEq)
    · intro i
      have hiQ : i.val < Q.length := by simpa using i.isLt
      have hRow := List.all_eq_true.mp hAdjB i.val (List.mem_range.mpr hiQ)
      rcases Bool.and_eq_true_iff.mp hRow with ⟨hneB, hturnB⟩
      have hneZ : Q.getD i.val (0, 0, 0) ≠ Q.getD ((i.val + 1) % Q.length) (0, 0, 0) :=
        bne_iff_ne.mp hneB
      have hturn :
          f10raCross (f10raSub (Q.getD ((i.val + 1) % Q.length) (0, 0, 0)) (Q.getD i.val (0, 0, 0)))
            (f10raSub (Q.getD ((i.val + 2) % Q.length) (0, 0, 0))
              (Q.getD ((i.val + 1) % Q.length) (0, 0, 0))) ≠ (0, 0, 0) ∨
          0 < f10raDot (f10raSub (Q.getD ((i.val + 1) % Q.length) (0, 0, 0)) (Q.getD i.val (0, 0, 0)))
            (f10raSub (Q.getD ((i.val + 2) % Q.length) (0, 0, 0))
              (Q.getD ((i.val + 1) % Q.length) (0, 0, 0))) := by
        rcases Bool.or_eq_true_iff.mp hturnB with hL | hR
        · left; exact bne_iff_ne.mp hL
        · right; exact of_decide_eq_true hR
      have hmod1 : (i.val + 1) % (Q.map (scaleToR3 s)).length = (i.val + 1) % Q.length :=
        congrArg ((i.val + 1) % ·) (List.length_map _)
      have hmod2 : (i.val + 2) % (Q.map (scaleToR3 s)).length = (i.val + 2) % Q.length :=
        congrArg ((i.val + 2) % ·) (List.length_map _)
      rw [hMapVert_getD, hMapVert_getD, hMapVert_getD, hmod1, hmod2]
      exact hAdjTurn_sound _ _ _ hneZ hturn
    · intro i j hij hij1 hji1
      have hiQ : i.val < Q.length := by simpa using i.isLt
      have hjQ : j.val < Q.length := by simpa using j.isLt
      have hij1' : (i.val + 1) % Q.length ≠ j.val := by
        rwa [← congrArg ((i.val + 1) % ·) (List.length_map (scaleToR3 s))]
      have hji1' : (j.val + 1) % Q.length ≠ i.val := by
        rwa [← congrArg ((j.val + 1) % ·) (List.length_map (scaleToR3 s))]
      let eI := [Q.getD i.val (0, 0, 0), Q.getD ((i.val + 1) % Q.length) (0, 0, 0)]
      let eJ := [Q.getD j.val (0, 0, 0), Q.getD ((j.val + 1) % Q.length) (0, 0, 0)]
      let edges := (List.range Q.length).map (fun m =>
        (m, [Q.getD m (0, 0, 0), Q.getD ((m + 1) % Q.length) (0, 0, 0)]))
      have hMemI : (i.val, eI) ∈ edges := List.mem_map_of_mem (List.mem_range.mpr hiQ)
      have hMemJ : (j.val, eJ) ∈ edges := List.mem_map_of_mem (List.mem_range.mpr hjQ)
      have hPair := List.all_eq_true.mp (List.all_eq_true.mp hNonAdjB (i.val, eI) hMemI) (j.val, eJ) hMemJ
      have hSep : f10raSepByBank f10raCov7 eI eJ = true := by
        rcases Bool.or_eq_true_iff.mp hPair with h123 | hS
        · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · exact absurd (beq_iff_eq.mp h1) hij
            · exact absurd (beq_iff_eq.mp h2) hij1'
          · exact absurd (beq_iff_eq.mp h3) hji1'
        · exact hS
      exact Disjoint.mono (hEdge_sub_hull s Q hLen i) (hEdge_sub_hull s Q hLen j)
        (hSepSound s hs f10raCov7 eI eJ hSep)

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
      intro hm; dsimp [V₂]
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
    have hIdxA₁ : ∀ hm : L₁.length < V₁.length, V₁[L₁.length]'hm = A := by
      intro hm; dsimp [V₁]
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
    have hIdxB₂ : ∀ hm : L₁.length + 1 < V₂.length, V₂[L₁.length + 1]'hm = B := by
      intro hm; dsimp [V₂]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
      have hsub : L₁.length + 1 - L₁.length = 1 := by omega
      simp [hsub]
    have hIdxC₂ : ∀ hm : L₁.length + 2 < V₂.length, V₂[L₁.length + 2]'hm = C := by
      intro hm; dsimp [V₂]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 2)]
      have hsub : L₁.length + 2 - L₁.length = 2 := by omega
      simp [hsub]
    have hIdxC₁ : ∀ hm : L₁.length + 1 < V₁.length, V₁[L₁.length + 1]'hm = C := by
      intro hm; dsimp [V₁]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
      have hsub : L₁.length + 1 - L₁.length = 1 := by omega
      simp [hsub]
    have hTailGet : ∀ (m : ℕ) (hm₂ : m + 1 < V₂.length) (hm₁ : m < V₁.length),
        L₁.length + 1 ≤ m → V₂[m + 1]'hm₂ = V₁[m]'hm₁ := by
      intro m hm₂ hm₁ hm_ge
      by_cases hm_eq : m = L₁.length + 1
      · subst hm_eq
        exact (hIdxC₂ hm₂).trans (hIdxC₁ hm₁).symm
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
            simp only [hmod₂]; exact hIdxB₂ (by omega)
          rw [hv0, hv1] at hjSeg
          exact segment_subset_convexHull (by simp) (by simp) hjSeg
        · have hjB : jv = L₁.length + 1 := by omega
          subst hjB
          have hv0 : V₂[L₁.length + 1]'hjv = B := hIdxB₂ hjv
          have hv1 : V₂[(L₁.length + 1 + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) = C := by
            have h2 : (L₁.length + 1 + 1) % V₂.length = L₁.length + 2 := hmod₂
            simp only [h2]; exact hIdxC₂ (by omega)
          rw [hv0, hv1] at hjSeg
          exact segment_subset_convexHull (by simp) (by simp) hjSeg
      · left
        have hi : jv - 1 < V₁.length := by omega
        refine Set.mem_iUnion.mpr ⟨⟨jv - 1, hi⟩, ?_⟩
        change x ∈ segment ℝ (V₁[jv - 1]'hi)
          (V₁[(jv - 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
        have hv0 : V₂[jv]'hjv = V₁[jv - 1]'hi := by
          have hj_eq : (jv - 1) + 1 = jv := by omega
          simpa only [hj_eq] using hTailGet (jv - 1) (by omega) hi (by omega)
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

  have hStepExpand : ∀ (env : Set R3) (L₁ L₂ : List R3) (A B C : R3),
      1 ≤ L₁.length →
      IsSimplePoly (L₁ ++ [A, C] ++ L₂) →
      Disjoint (plPolyImage (L₁ ++ [A, C] ++ L₂)) env →
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      Disjoint (convexHull ℝ ({A, B, C} : Set R3)) env →
      IsSimplePoly (L₁ ++ [A, B, C] ++ L₂) ∧
      Disjoint (plPolyImage (L₁ ++ [A, B, C] ++ L₂)) env ∧
      AvoidPLStep env (L₁ ++ [A, C] ++ L₂) (L₁ ++ [A, B, C] ++ L₂) := by
    intro env L₁ L₂ A B C hL₁ hSimp₁ hDisj₁ hNonCol hEmpty hTriAvoid
    let V₁ : List R3 := L₁ ++ [A, C] ++ L₂
    let V₂ : List R3 := L₁ ++ [A, B, C] ++ L₂
    have hk₁ : L₁.length ≤ V₁.length := by simp [V₁]
    have hRot₁_eq : V₁.drop L₁.length ++ V₁.take L₁.length = A :: C :: (L₂ ++ L₁) := by
      have hV₁_assoc : V₁ = L₁ ++ ([A, C] ++ L₂) := by simp [V₁]
      rw [hV₁_assoc, List.drop_left' rfl, List.take_left' rfl]; simp
    have hRot₁ := (pl_cyclic_and_reverse_delta_equiv V₁ hSimp₁).2 L₁.length hk₁
    have hSimpHead : IsSimplePoly (A :: C :: (L₂ ++ L₁)) := by
      rw [← hRot₁_eq]; exact hRot₁.2.2.1
    have hImgHead : plPolyImage (A :: C :: (L₂ ++ L₁)) = plPolyImage V₁ := by
      rw [← hRot₁_eq]; exact hRot₁.2.2.2.1
    obtain ⟨_, _, _, _, hFam⟩ :=
      head_triangle_expand_uniform_valid_radius A B C (L₂ ++ L₁) hSimpHead hNonCol
        (by rw [hImgHead]; exact hEmpty)
    have hSimpW : IsSimplePoly (A :: B :: C :: (L₂ ++ L₁)) := by
      simpa using (hFam 1 ⟨zero_le_one, le_rfl⟩).1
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
    have hDisj₂ : Disjoint (plPolyImage V₂) env :=
      Disjoint.mono_left hSub₂ (Set.disjoint_union_left.mpr ⟨hDisj₁, hTriAvoid⟩)
    have hExpand : AvoidElementaryExpand env V₁ V₂ :=
      ⟨L₁, A, B, C, L₂, rfl, rfl, hNonCol, hEmpty, hTriAvoid⟩
    exact ⟨hSimp₂, hDisj₂,
      ⟨hSimp₁, hSimp₂, hDisj₁, hDisj₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hExpand))))⟩⟩

  have hCertMove_sound : ∀ (s : ℝ), 0 < s → ∀ (c28 : ℤ), (c28 : ℝ) ≠ 0 →
      s * (c28 : ℝ) = 268435456 →
      ∀ (env : Set R3) (obs28 : List (List (ℤ × ℤ × ℤ))),
      (∀ S : List (ℤ × ℤ × ℤ),
        (f10raAvoidTorus28 S && obs28.all (fun G => f10raSepByBank f10raCov7 S G)) = true →
        Disjoint (listHull 268435456 S) env) →
      ∀ (Q : List (ℤ × ℤ × ℤ)) (mv : ℕ × (ℤ × ℤ × ℤ)),
      IsSimplePoly (Q.map (scaleToR3 s)) →
      Disjoint (plPolyImage (Q.map (scaleToR3 s))) env →
      f10raCertifyMove c28 obs28 Q mv = true →
      IsSimplePoly ((f10raApplyMove Q mv).map (scaleToR3 s)) ∧
      Disjoint (plPolyImage ((f10raApplyMove Q mv).map (scaleToR3 s))) env ∧
      AvoidPLStep env (Q.map (scaleToR3 s)) ((f10raApplyMove Q mv).map (scaleToR3 s)) := by
    intro s hs c28 hc28 hsc env obs28 hObsSound Q mv hSimpQ hDisjQ hCert
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hNonCol_of_cross : ∀ qA qB qC : ℤ × ℤ × ℤ,
        f10raCross (f10raSub qB qA) (f10raSub qC qA) ≠ (0, 0, 0) →
        ¬ Collinear ℝ ({scaleToR3 s qA, scaleToR3 s qB, scaleToR3 s qC} : Set R3) := by
      intro qA qB qC hCr hCol
      rw [collinear_iff_of_mem (Set.mem_insert (scaleToR3 s qA) _)] at hCol
      rcases hCol with ⟨v, hv⟩
      obtain ⟨rB, hrB⟩ := hv (scaleToR3 s qB) (by simp)
      obtain ⟨rC, hrC⟩ := hv (scaleToR3 s qC) (by simp)
      rw [vadd_eq_add] at hrB hrC
      have hdB : ∀ i : Fin 3, (scaleToR3 s qB) i - (scaleToR3 s qA) i = rB * v i := by
        intro i
        have hi := congrArg (fun x : R3 => x i) hrB
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        linarith
      have hdC : ∀ i : Fin 3, (scaleToR3 s qC) i - (scaleToR3 s qA) i = rC * v i := by
        intro i
        have hi := congrArg (fun x : R3 => x i) hrC
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        linarith
      have hB0 := hdB 0; have hB1 := hdB 1; have hB2 := hdB 2
      have hC0 := hdC 0; have hC1 := hdC 1; have hC2 := hdC 2
      dsimp [scaleToR3, BraidClosure.mkR3] at hB0 hB1 hB2 hC0 hC1 hC2
      have hCr0 : ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).1 : ℝ) =
          (((qB.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s) * ((qC.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s) -
           ((qB.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s) * ((qC.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s)) *
            (s * s) := by
        dsimp [f10raCross, f10raSub]; push_cast; field_simp [hs_ne]
      rw [hB1, hB2, hC1, hC2] at hCr0
      have hCr1 : ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.1 : ℝ) =
          (((qB.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s) * ((qC.1 : ℝ) / s - (qA.1 : ℝ) / s) -
           ((qB.1 : ℝ) / s - (qA.1 : ℝ) / s) * ((qC.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s)) *
            (s * s) := by
        dsimp [f10raCross, f10raSub]; push_cast; field_simp [hs_ne]
      rw [hB0, hB2, hC0, hC2] at hCr1
      have hCr2 : ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.2 : ℝ) =
          (((qB.1 : ℝ) / s - (qA.1 : ℝ) / s) * ((qC.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s) -
           ((qB.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s) * ((qC.1 : ℝ) / s - (qA.1 : ℝ) / s)) *
            (s * s) := by
        dsimp [f10raCross, f10raSub]; push_cast; field_simp [hs_ne]
      rw [hB0, hB1, hC0, hC1] at hCr2
      have z0 : (f10raCross (f10raSub qB qA) (f10raSub qC qA)).1 = 0 := by
        exact_mod_cast (by ring_nf at hCr0; exact hCr0 :
          ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).1 : ℝ) = 0)
      have z1 : (f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.1 = 0 := by
        exact_mod_cast (by ring_nf at hCr1; exact hCr1 :
          ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.1 : ℝ) = 0)
      have z2 : (f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.2 = 0 := by
        exact_mod_cast (by ring_nf at hCr2; exact hCr2 :
          ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.2 : ℝ) = 0)
      exact hCr (Prod.ext z0 (Prod.ext z1 z2))
    have hRayPinch_sound : ∀ (w qOther qEnd : ℤ × ℤ × ℤ) (S_tri : Set R3),
        f10raDot w qOther < f10raDot w qEnd →
        (∀ y ∈ S_tri, linForm w (scaleToR3 s qEnd) ≤ linForm w y) →
        ∀ x ∈ segment ℝ (scaleToR3 s qOther) (scaleToR3 s qEnd),
          x ∈ convexHull ℝ S_tri → x = scaleToR3 s qEnd := by
      intro w qOther qEnd S_tri hlt hTri x hxSeg hxHull
      have hGe : linForm w (scaleToR3 s qEnd) ≤ linForm w x :=
        convexHull_min hTri (convex_halfSpace_ge (hLinForm_linear w) _) hxHull
      rw [segment_eq_image] at hxSeg
      rcases hxSeg with ⟨θ, ⟨_, hθ1⟩, rfl⟩
      have hLin : linForm w ((1 - θ) • scaleToR3 s qOther + θ • scaleToR3 s qEnd) =
          (1 - θ) * linForm w (scaleToR3 s qOther) + θ * linForm w (scaleToR3 s qEnd) := by
        rw [(hLinForm_linear w).map_add, (hLinForm_linear w).map_smul, (hLinForm_linear w).map_smul]
        rfl
      have hLtR : linForm w (scaleToR3 s qOther) < linForm w (scaleToR3 s qEnd) := by
        rw [hLinForm_scale, hLinForm_scale]
        exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hs
      rw [hLin] at hGe
      have hθ_eq1 : θ = 1 := by
        by_contra hne1
        have hlt1 : θ < 1 := lt_of_le_of_ne hθ1 hne1
        have hpos : 0 < (1 - θ) * (linForm w (scaleToR3 s qEnd) - linForm w (scaleToR3 s qOther)) :=
          mul_pos (by linarith) (by linarith)
        linarith
      rw [hθ_eq1]; simp

    let ia := mv.1
    let qB := mv.2
    let n := Q.length
    dsimp [f10raCertifyMove] at hCert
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
    let A := scaleToR3 s qA
    let B := scaleToR3 s qB
    let C := scaleToR3 s qC
    let L₁ := (Q.take ia).map (scaleToR3 s)
    let L₂ := (Q.drop (ia + 2)).map (scaleToR3 s)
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
    have hV₁_eq : Q.map (scaleToR3 s) = L₁ ++ [A, C] ++ L₂ := by
      conv_lhs => rw [hQ_split]
      simp [L₁, L₂, A, C, List.map_append]
    have hV₂_eq : (f10raApplyMove Q mv).map (scaleToR3 s) = L₁ ++ [A, B, C] ++ L₂ := by
      dsimp [f10raApplyMove, L₁, L₂, A, B, C, ia, qB, qA, qC]
      simp [List.map_append]
    have hL₁_len : 1 ≤ L₁.length := by
      dsimp [L₁]; rw [List.length_map, List.length_take_of_le (by omega)]; exact hia1
    have hNonCol : ¬ Collinear ℝ ({A, B, C} : Set R3) :=
      hNonCol_of_cross qA qB qC (bne_iff_ne.mp hCrB)
    have hTriAvoid : Disjoint (convexHull ℝ ({A, B, C} : Set R3)) env := by
      have hSub0 : convexHull ℝ ({A, B, C} : Set R3) ⊆ listHull s [qA, qB, qC] := by
        apply convexHull_mono
        rintro x (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
      have hSub : convexHull ℝ ({A, B, C} : Set R3) ⊆
          listHull 268435456 [f10raScale c28 qA, f10raScale c28 qB, f10raScale c28 qC] :=
        hSub0.trans (hLiftHull s 268435456 c28 hc28 hsc [qA, qB, qC])
      exact Disjoint.mono_left hSub (hObsSound _ hEnvB)
    have hEmpty :
        plPolyImage (Q.map (scaleToR3 s)) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [(pl_curve_iff_segment_simple (Q.map (scaleToR3 s)) hSimpQ.1).1]
      apply Set.Subset.antisymm
      · rintro x ⟨hxU, hxTri⟩
        rcases Set.mem_iUnion.mp hxU with ⟨j, hxSeg⟩
        have hjQ : j.val < n := by simpa [n] using j.isLt
        have hmod_j : (j.val + 1) % (Q.map (scaleToR3 s)).length = (j.val + 1) % n :=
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
              · dsimp only [A, B]; rw [hLinForm_scale, hLinForm_scale]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hw2) (le_of_lt hs)
              · dsimp only [A, C]; rw [hLinForm_scale, hLinForm_scale]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hw3) (le_of_lt hs)
            rw [hRayPinch_sound w qPrev qA {A, B, C} hw1 hTriGe x hxSeg hxTri]
            exact left_mem_segment ℝ A C
          · by_cases hj_next : j.val = ia + 1
            · have hmod : (j.val + 1) % n = (ia + 2) % n := by rw [hj_next]
              rw [hmod, hj_next, segment_symm] at hxSeg
              rcases List.any_eq_true.mp hNextB with ⟨w, _, hwB⟩
              obtain ⟨hw1, hw2, hw3⟩ := of_decide_eq_true hwB
              have hTriGe : ∀ y ∈ ({A, B, C} : Set R3), linForm w C ≤ linForm w y := by
                rintro y (rfl | rfl | rfl)
                · dsimp only [A, C]; rw [hLinForm_scale, hLinForm_scale]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hw2) (le_of_lt hs)
                · dsimp only [B, C]; rw [hLinForm_scale, hLinForm_scale]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hw3) (le_of_lt hs)
                · exact le_rfl
              rw [hRayPinch_sound w qNext qC {A, B, C} hw1 hTriGe x hxSeg hxTri]
              exact right_mem_segment ℝ A C
            · let eJ := [Q.getD j.val (0, 0, 0), Q.getD ((j.val + 1) % n) (0, 0, 0)]
              let qEdges := (List.range n).map (fun m =>
                (m, [Q.getD m (0, 0, 0), Q.getD ((m + 1) % n) (0, 0, 0)]))
              have hMemJ : (j.val, eJ) ∈ qEdges := List.mem_map_of_mem (List.mem_range.mpr hjQ)
              have hRow := List.all_eq_true.mp hEdgesB (j.val, eJ) hMemJ
              have hSep : f10raSepByBank f10raCov7 eJ [qA, qB, qC] = true := by
                rcases Bool.or_eq_true_iff.mp hRow with h123 | hS
                · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
                  · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                    · exact absurd (beq_iff_eq.mp h1) hj_prev
                    · exact absurd (beq_iff_eq.mp h2) hj_ia
                  · exact absurd (beq_iff_eq.mp h3) hj_next
                · exact hS
              have hSegSub : x ∈ listHull s eJ := by
                have hSeg0 : x ∈ segment ℝ ((Q.map (scaleToR3 s))[j.val]'j.isLt)
                    ((Q.map (scaleToR3 s))[(j.val + 1) % (Q.map (scaleToR3 s)).length]'(
                      Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
                  rwa [hMapVert_getD, hMapVert_getD, hmod_j]
                exact hEdge_sub_hull s Q hn3 j hSeg0
              have hTriSub : x ∈ listHull s [qA, qB, qC] := by
                refine convexHull_mono ?_ hxTri
                rintro y (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
              exact False.elim (Set.disjoint_left.mp
                (hSepSound s hs f10raCov7 eJ [qA, qB, qC] hSep) hSegSub hTriSub)
      · intro x hxAC
        refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hxAC⟩
        have hia_fin : ia < (Q.map (scaleToR3 s)).length := by rw [List.length_map]; omega
        refine Set.mem_iUnion.mpr ⟨⟨ia, hia_fin⟩, ?_⟩
        have hmod_ia : (ia + 1) % (Q.map (scaleToR3 s)).length = ia + 1 := by
          rw [List.length_map]; exact Nat.mod_eq_of_lt hia_lt
        change x ∈ segment ℝ ((Q.map (scaleToR3 s))[ia]'hia_fin)
          ((Q.map (scaleToR3 s))[(ia + 1) % (Q.map (scaleToR3 s)).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hia_fin)))
        rw [hMapVert_getD, hMapVert_getD, hmod_ia]
        exact hxAC
    rw [hV₁_eq] at hSimpQ hDisjQ hEmpty ⊢
    rw [hV₂_eq]
    exact hStepExpand env L₁ L₂ A B C hL₁_len hSimpQ hDisjQ hNonCol hEmpty hTriAvoid

  have hFoldChain_sound : ∀ (s : ℝ), 0 < s → ∀ (c28 : ℤ), (c28 : ℝ) ≠ 0 →
      s * (c28 : ℝ) = 268435456 →
      ∀ (env : Set R3) (obs28 : List (List (ℤ × ℤ × ℤ))),
      (∀ S : List (ℤ × ℤ × ℤ),
        (f10raAvoidTorus28 S && obs28.all (fun G => f10raSepByBank f10raCov7 S G)) = true →
        Disjoint (listHull 268435456 S) env) →
      ∀ (mvs : List (ℕ × (ℤ × ℤ × ℤ))) (Q₀ : List (ℤ × ℤ × ℤ)) (ok₀ : Bool),
      (mvs.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
        (acc.1 && f10raCertifyMove c28 obs28 acc.2 mv, f10raApplyMove acc.2 mv)) (ok₀, Q₀)).1 = true →
      IsSimplePoly (Q₀.map (scaleToR3 s)) →
      Disjoint (plPolyImage (Q₀.map (scaleToR3 s))) env →
      IsSimplePoly ((mvs.foldl f10raApplyMove Q₀).map (scaleToR3 s)) ∧
      Disjoint (plPolyImage ((mvs.foldl f10raApplyMove Q₀).map (scaleToR3 s))) env ∧
      Relation.ReflTransGen (AvoidPLStep env)
        (Q₀.map (scaleToR3 s)) ((mvs.foldl f10raApplyMove Q₀).map (scaleToR3 s)) := by
    intro s hs c28 hc28 hsc env obs28 hObsSound mvs
    induction mvs with
    | nil =>
      intro Q₀ _ _ hSimp₀ hDisj₀
      exact ⟨hSimp₀, hDisj₀, Relation.ReflTransGen.refl⟩
    | cons mv rest ih =>
      intro Q₀ ok₀ hFold hSimp₀ hDisj₀
      dsimp [List.foldl] at hFold ⊢
      have hFirstTrue : (ok₀ && f10raCertifyMove c28 obs28 Q₀ mv) = true := by
        by_contra hFalse
        have hEqF : (ok₀ && f10raCertifyMove c28 obs28 Q₀ mv) = false :=
          Bool.eq_false_iff.mpr hFalse
        rw [hEqF] at hFold
        have hAllFalse : ∀ (ms : List (ℕ × (ℤ × ℤ × ℤ))) (Q : List (ℤ × ℤ × ℤ)),
            (ms.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) m =>
              (acc.1 && f10raCertifyMove c28 obs28 acc.2 m, f10raApplyMove acc.2 m)) (false, Q)).1 = false := by
          intro ms
          induction ms with
          | nil => intro _; rfl
          | cons m ms' ih' => intro Q; exact ih' (f10raApplyMove Q m)
        rw [hAllFalse] at hFold
        cases hFold
      have hCert : f10raCertifyMove c28 obs28 Q₀ mv = true := (Bool.and_eq_true_iff.mp hFirstTrue).2
      obtain ⟨hSimp₁, hDisj₁, hStep⟩ :=
        hCertMove_sound s hs c28 hc28 hsc env obs28 hObsSound Q₀ mv hSimp₀ hDisj₀ hCert
      obtain ⟨hSimpEnd, hDisjEnd, hRestChain⟩ := ih (f10raApplyMove Q₀ mv) _ hFold hSimp₁ hDisj₁
      exact ⟨hSimpEnd, hDisjEnd, Relation.ReflTransGen.head hStep hRestChain⟩

  have hStepSubdiv : ∀ (s : ℝ), 0 < s → ∀ (env : Set R3)
      (Q : List (ℤ × ℤ × ℤ)) (ia : ℕ) (qM : ℤ × ℤ × ℤ),
      IsSimplePoly (Q.map (scaleToR3 s)) →
      Disjoint (plPolyImage (Q.map (scaleToR3 s))) env →
      1 ≤ ia → ia + 1 < Q.length →
      f10raScale 2 qM = f10raAdd (Q.getD ia (0, 0, 0)) (Q.getD (ia + 1) (0, 0, 0)) →
      f10raCheckSimple (f10raApplyMove Q (ia, qM)) = true →
      IsSimplePoly ((f10raApplyMove Q (ia, qM)).map (scaleToR3 s)) ∧
      Disjoint (plPolyImage ((f10raApplyMove Q (ia, qM)).map (scaleToR3 s))) env ∧
      AvoidPLStep env (Q.map (scaleToR3 s)) ((f10raApplyMove Q (ia, qM)).map (scaleToR3 s)) := by
    intro s hs env Q ia qM hSimp₁ hDisj₁ hia1 hia_lt hMidZ hChk₂
    have hs_ne : s ≠ 0 := ne_of_gt hs
    let qA := Q.getD ia (0, 0, 0)
    let qC := Q.getD (ia + 1) (0, 0, 0)
    let A := scaleToR3 s qA
    let C := scaleToR3 s qC
    let M := scaleToR3 s qM
    let L₁ := (Q.take ia).map (scaleToR3 s)
    let L₂ := (Q.drop (ia + 2)).map (scaleToR3 s)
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
    have hV₁_eq : Q.map (scaleToR3 s) = L₁ ++ [A, C] ++ L₂ := by
      conv_lhs => rw [hQ_split]
      simp [L₁, L₂, A, C, List.map_append]
    have hV₂_eq : (f10raApplyMove Q (ia, qM)).map (scaleToR3 s) = L₁ ++ [A, M, C] ++ L₂ := by
      dsimp [f10raApplyMove, L₁, L₂, A, M, C, qA, qC]
      simp [List.map_append]
    have hM_eq : M = (1 / 2 : ℝ) • (A + C) := by
      have hz0 : 2 * qM.1 = qA.1 + qC.1 := congrArg Prod.fst hMidZ
      have hz1 : 2 * qM.2.1 = qA.2.1 + qC.2.1 := congrArg (Prod.fst ∘ Prod.snd) hMidZ
      have hz2 : 2 * qM.2.2 = qA.2.2 + qC.2.2 := congrArg (Prod.snd ∘ Prod.snd) hMidZ
      have hr0 : (2 : ℝ) * (qM.1 : ℝ) = (qA.1 : ℝ) + (qC.1 : ℝ) := by exact_mod_cast hz0
      have hr1 : (2 : ℝ) * (qM.2.1 : ℝ) = (qA.2.1 : ℝ) + (qC.2.1 : ℝ) := by exact_mod_cast hz1
      have hr2 : (2 : ℝ) * (qM.2.2 : ℝ) = (qA.2.2 : ℝ) + (qC.2.2 : ℝ) := by exact_mod_cast hz2
      apply PiLp.ext
      intro i
      fin_cases i <;>
        · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
          dsimp [M, A, C, scaleToR3, BraidClosure.mkR3]
          field_simp [hs_ne]
          linarith
    have hSimp₂ : IsSimplePoly ((f10raApplyMove Q (ia, qM)).map (scaleToR3 s)) :=
      hSimple_sound s hs _ hChk₂
    have hL₁_len : 1 ≤ L₁.length := by
      dsimp [L₁]; rw [List.length_map, List.length_take_of_le (by omega)]; exact hia1
    have hM_seg : M ∈ segment ℝ A C := by
      rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hM_eq]
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hHull_sub_seg : convexHull ℝ ({A, M, C} : Set R3) ⊆ segment ℝ A C := by
      apply convexHull_min _ (convex_segment A C)
      rintro y (rfl | rfl | rfl)
      · exact left_mem_segment ℝ A C
      · exact hM_seg
      · exact right_mem_segment ℝ A C
    have hSeg_sub_V₁ : segment ℝ A C ⊆ plEdgeUnion (Q.map (scaleToR3 s)) := by
      intro x hxAC
      have hia_fin : ia < (Q.map (scaleToR3 s)).length := by rw [List.length_map]; omega
      refine Set.mem_iUnion.mpr ⟨⟨ia, hia_fin⟩, ?_⟩
      have hmod_ia : (ia + 1) % (Q.map (scaleToR3 s)).length = ia + 1 := by
        rw [List.length_map]; exact Nat.mod_eq_of_lt hia_lt
      change x ∈ segment ℝ ((Q.map (scaleToR3 s))[ia]'hia_fin)
        ((Q.map (scaleToR3 s))[(ia + 1) % (Q.map (scaleToR3 s)).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hia_fin)))
      rw [hMapVert_getD, hMapVert_getD, hmod_ia]
      exact hxAC
    have hImgSub :
        plPolyImage ((f10raApplyMove Q (ia, qM)).map (scaleToR3 s)) ⊆
          plPolyImage (Q.map (scaleToR3 s)) := by
      rw [(pl_curve_iff_segment_simple _ hSimp₂.1).1, (pl_curve_iff_segment_simple _ hSimp₁.1).1]
      intro x hx
      rw [hV₂_eq] at hx
      have hx' := hEdgeUnion_expand L₁ L₂ A M C hL₁_len hx
      rw [← hV₁_eq] at hx'
      rcases hx' with hL | hR
      · exact hL
      · exact hSeg_sub_V₁ (hHull_sub_seg hR)
    have hDisj₂ : Disjoint (plPolyImage ((f10raApplyMove Q (ia, qM)).map (scaleToR3 s))) env :=
      Disjoint.mono_left hImgSub hDisj₁
    have hSubdiv : AvoidCollinearSubdiv (Q.map (scaleToR3 s))
        ((f10raApplyMove Q (ia, qM)).map (scaleToR3 s)) :=
      ⟨L₁, A, C, L₂, hV₁_eq, by rw [← hM_eq]; exact hV₂_eq⟩
    exact ⟨hSimp₂, hDisj₂,
      ⟨hSimp₁, hSimp₂, hDisj₁, hDisj₂, Or.inr (Or.inr (Or.inl hSubdiv))⟩⟩

  have hTake_snoc : ∀ {α : Type} (k : ℕ) (L : List α) (hk : k < L.length),
      L.take k ++ [L[k]'hk] = L.take (k + 1) := by
    intro α k
    induction k with
    | zero =>
      intro L hk
      rcases L with _ | ⟨v, vs⟩
      · simp at hk
      · simp
    | succ k ih =>
      intro L hk
      rcases L with _ | ⟨v, vs⟩
      · simp at hk
      · simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
        congr 1
        exact ih vs (by simpa using hk)
  have hRot_eq_drop_take : ∀ {α : Type} (k : ℕ) (L : List α),
      k ≤ L.length → (f10raRot1^[k]) L = L.drop k ++ L.take k := by
    intro α k
    induction k with
    | zero =>
      intro L _; simp
    | succ k ih =>
      intro L hk
      rw [Function.iterate_succ_apply', ih L (by omega : k ≤ L.length)]
      have hk_lt : k < L.length := by omega
      have hd : L.drop k = L[k]'hk_lt :: L.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
      rw [hd, List.cons_append]
      dsimp [f10raRot1]
      rw [List.append_assoc, hTake_snoc k L hk_lt]
  have hRot_map : ∀ {α β : Type} (f : α → β) (k : ℕ) (L : List α),
      ((f10raRot1^[k]) L).map f = (f10raRot1^[k]) (L.map f) := by
    intro α β f k
    induction k with
    | zero => intro L; rfl
    | succ k ih =>
      intro L
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih L]
      rcases (f10raRot1^[k]) L with _ | ⟨v, vs⟩ <;> simp [f10raRot1]
  have hStepRot1 : ∀ (env : Set R3) (V : List R3),
      IsSimplePoly V → Disjoint (plPolyImage V) env →
      IsSimplePoly (f10raRot1 V) ∧ Disjoint (plPolyImage (f10raRot1 V)) env ∧
        AvoidPLStep env V (f10raRot1 V) := by
    intro env V hSimp hDisj
    rcases V with _ | ⟨v, vs⟩
    · have h3 := hSimp.1; simp at h3
    · have h1 : 1 ≤ (v :: vs).length := by simp
      have hCyc := (pl_cyclic_and_reverse_delta_equiv (v :: vs) hSimp).2 1 h1
      have hSimp' : IsSimplePoly (f10raRot1 (v :: vs)) := hCyc.2.2.1
      have hImg' : plPolyImage (f10raRot1 (v :: vs)) = plPolyImage (v :: vs) := hCyc.2.2.2.1
      have hDisj' : Disjoint (plPolyImage (f10raRot1 (v :: vs))) env := by
        rw [hImg']; exact hDisj
      exact ⟨hSimp', hDisj', ⟨hSimp, hSimp', hDisj, hDisj', Or.inl ⟨v, vs, rfl, rfl⟩⟩⟩
  have hRotIter : ∀ (env : Set R3) (k : ℕ) (V : List R3),
      IsSimplePoly V → Disjoint (plPolyImage V) env →
      IsSimplePoly ((f10raRot1^[k]) V) ∧
      Disjoint (plPolyImage ((f10raRot1^[k]) V)) env ∧
      Relation.ReflTransGen (AvoidPLStep env) V ((f10raRot1^[k]) V) := by
    intro env k
    induction k with
    | zero =>
      intro V hSimp hDisj
      exact ⟨hSimp, hDisj, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro V hSimp hDisj
      obtain ⟨hSimp_k, hDisj_k, hChain_k⟩ := ih V hSimp hDisj
      obtain ⟨hSimp_s, hDisj_s, hStep_s⟩ := hStepRot1 env ((f10raRot1^[k]) V) hSimp_k hDisj_k
      rw [Function.iterate_succ_apply']
      exact ⟨hSimp_s, hDisj_s, Relation.ReflTransGen.tail hChain_k hStep_s⟩

  
  
  
  let env_B : Set R3 :=
    rbgTorus3 ∪
      (plPolyImage frame10GreenVerts ∪
        ⋃ j : Fin frame10GreenVerts.length, cornerTri frame10GreenVerts (1 / 1024 : ℝ) j)
  have hStep3 :
      IsSimplePoly frame10BlueVerts ∧
      IsSimplePoly frame10BlueVtVerts ∧
      Disjoint (plPolyImage frame10BlueVerts) env_B ∧
      (∀ k : Fin frame10BlueVerts.length,
        Disjoint (cornerTri frame10BlueVerts (1 / 1024 : ℝ) k) env_B) ∧
      (∀ k : Fin frame10BlueVtVerts.length,
        Disjoint (cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) k) env_B) ∧
      Relation.ReflTransGen (AvoidPLStep env_B) frame10BlueVerts frame10BlueVtVerts := by
    have hB10_eq4096 : frame10BlueVerts = f10raQB10_4096.map (scaleToR3 4096) := by
      unfold frame10BlueVerts f10raQB10_4096
      rw [hQ64_eq, List.map_map]
      congr 1; funext q
      have h := hScale_mul 64 64 (by norm_num) q
      norm_num at h
      exact h
    have hLenG10_Q : frame10GreenQ64.length = 58 := by decide
    have hLenG10 : frame10GreenVerts.length = 58 := by
      change (frame10GreenQ64.map q64ToR3).length = 58
      rw [List.length_map, hLenG10_Q]
    have hLenB10_Q : frame10BlueQ64.length = 23 := by decide
    have hLenB10 : frame10BlueVerts.length = 23 := by
      change (frame10BlueQ64.map q64ToR3).length = 23
      rw [List.length_map, hLenB10_Q]
    have hLenBvt_Q : frame10BlueVtQ4096.length = 28 := by decide
    have hLenBvt : frame10BlueVtVerts.length = 28 := by
      change (frame10BlueVtQ4096.map q4096ToR3).length = 28
      rw [List.length_map, hLenBvt_Q]

    have hAvoidEnvB_sound : ∀ S : List (ℤ × ℤ × ℤ),
        (f10raAvoidTorus28 S && f10raGAll28.all (fun G => f10raSepByBank f10raCov7 S G)) = true →
        Disjoint (listHull 268435456 S) env_B := by
      intro S hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hTor, hGrn⟩
      refine Set.disjoint_union_right.mpr ⟨hAvoidTorus28_sound S hTor, ?_⟩
      refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · rw [(pl_curve_iff_segment_simple frame10GreenVerts (by omega)).1]
        unfold plEdgeUnion
        refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj58 : j.val < 58 := by omega
        have hMem : (f10raEdgePts frame10GreenQ64 j.val).map (f10raScale 4194304) ∈ f10raGAll28 :=
          List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_range.mpr hj58)))
        have hSep := List.all_eq_true.mp hGrn _ hMem
        have hSub : segment ℝ (frame10GreenVerts[j.val]'j.isLt)
            (frame10GreenVerts[(j.val + 1) % frame10GreenVerts.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
            listHull 268435456 ((f10raEdgePts frame10GreenQ64 j.val).map (f10raScale 4194304)) :=
          (hEdge_sub_hull 64 frame10GreenQ64 (by omega) j).trans
            (hLiftHull 64 268435456 4194304 (by norm_num) (by norm_num) _)
        exact Disjoint.mono_right hSub (hSepSound 268435456 (by norm_num) f10raCov7 S _ hSep)
      · refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj58 : j.val < 58 := by omega
        have hMem : (f10raCornerPts 1024 frame10GreenQ64 j.val).map (f10raScale 4096) ∈ f10raGAll28 :=
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem (List.mem_range.mpr hj58)))
        have hSep := List.all_eq_true.mp hGrn _ hMem
        have hSub0 : cornerTri frame10GreenVerts (1 / (1024 : ℕ)) j ⊆
            listHull (64 * (1024 : ℝ)) (f10raCornerPts 1024 frame10GreenQ64 j.val) :=
          hCorner_sub_hull 64 (by norm_num) 1024 (by omega) frame10GreenQ64 (by omega) j
        have hSub : cornerTri frame10GreenVerts (1 / 1024 : ℝ) j ⊆
            listHull 268435456 ((f10raCornerPts 1024 frame10GreenQ64 j.val).map (f10raScale 4096)) := by
          simpa using hSub0.trans
            (hLiftHull (64 * (1024 : ℝ)) 268435456 4096 (by norm_num) (by norm_num) _)
        exact Disjoint.mono_right hSub (hSepSound 268435456 (by norm_num) f10raCov7 S _ hSep)

    have hSimpB10_cert : f10raCheckSimple f10raQB10_4096 = true := by decide
    have hSimpB10_4096 : IsSimplePoly (f10raQB10_4096.map (scaleToR3 4096)) :=
      hSimple_sound 4096 (by norm_num) f10raQB10_4096 hSimpB10_cert
    have hSimpB10 : IsSimplePoly frame10BlueVerts := by rwa [hB10_eq4096]

    have hAvoidB1_cert :
        (((List.range 23).map (fun i => (f10raEdgePts frame10BlueQ64 i).map (f10raScale 4194304))).all
          (fun S => f10raAvoidTorus28 S && f10raGAll28.all (fun G => f10raSepByBank f10raCov7 S G))) = true := by
      decide
    have hAvoidB2_cert :
        (((List.range 23).map (fun k => (f10raCornerPts 1024 frame10BlueQ64 k).map (f10raScale 4096))).all
          (fun S => f10raAvoidTorus28 S && f10raGAll28.all (fun G => f10raSepByBank f10raCov7 S G))) = true := by
      decide
    have hAvoidB3_cert :
        (((List.range 28).map (fun k => f10raCornerPts 65536 frame10BlueVtQ4096 k)).all
          (fun S => f10raAvoidTorus28 S && f10raGAll28.all (fun G => f10raSepByBank f10raCov7 S G))) = true := by
      decide

    have hDisjB10_env : Disjoint (plPolyImage frame10BlueVerts) env_B := by
      rw [(pl_curve_iff_segment_simple frame10BlueVerts hSimpB10.1).1]
      unfold plEdgeUnion
      refine Set.disjoint_iUnion_left.mpr (fun i => ?_)
      have hi23 : i.val < 23 := by omega
      have hRow := List.all_eq_true.mp hAvoidB1_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hi23))
      have hSub : segment ℝ (frame10BlueVerts[i.val]'i.isLt)
          (frame10BlueVerts[(i.val + 1) % frame10BlueVerts.length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
          listHull 268435456 ((f10raEdgePts frame10BlueQ64 i.val).map (f10raScale 4194304)) :=
        (hEdge_sub_hull 64 frame10BlueQ64 (by omega) i).trans
          (hLiftHull 64 268435456 4194304 (by norm_num) (by norm_num) _)
      exact Disjoint.mono_left hSub (hAvoidEnvB_sound _ hRow)
    have hCornerB10_env : ∀ k : Fin frame10BlueVerts.length,
        Disjoint (cornerTri frame10BlueVerts (1 / 1024 : ℝ) k) env_B := by
      intro k
      have hk23 : k.val < 23 := by omega
      have hRow := List.all_eq_true.mp hAvoidB2_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hk23))
      have hSub0 : cornerTri frame10BlueVerts (1 / (1024 : ℕ)) k ⊆
          listHull (64 * (1024 : ℝ)) (f10raCornerPts 1024 frame10BlueQ64 k.val) :=
        hCorner_sub_hull 64 (by norm_num) 1024 (by omega) frame10BlueQ64 (by omega) k
      have hSub : cornerTri frame10BlueVerts (1 / 1024 : ℝ) k ⊆
          listHull 268435456 ((f10raCornerPts 1024 frame10BlueQ64 k.val).map (f10raScale 4096)) := by
        simpa using hSub0.trans
          (hLiftHull (64 * (1024 : ℝ)) 268435456 4096 (by norm_num) (by norm_num) _)
      exact Disjoint.mono_left hSub (hAvoidEnvB_sound _ hRow)
    have hCornerBvt_env : ∀ k : Fin frame10BlueVtVerts.length,
        Disjoint (cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) k) env_B := by
      intro k
      have hk28 : k.val < 28 := by omega
      have hRow := List.all_eq_true.mp hAvoidB3_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hk28))
      have hSub0 : cornerTri (frame10BlueVtQ4096.map (scaleToR3 4096)) (1 / (65536 : ℕ)) k ⊆
          listHull (4096 * (65536 : ℝ)) (f10raCornerPts 65536 frame10BlueVtQ4096 k.val) :=
        hCorner_sub_hull 4096 (by norm_num) 65536 (by omega) frame10BlueVtQ4096 (by omega) k
      have hSub : cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) k ⊆
          listHull 268435456 (f10raCornerPts 65536 frame10BlueVtQ4096 k.val) := by
        unfold frame10BlueVtVerts; rw [hQ4096_eq]
        norm_num at hSub0; exact hSub0
      exact Disjoint.mono_left hSub (hAvoidEnvB_sound _ hRow)

    have hMovesB2_cert :
        (f10raMvsB2.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
          (acc.1 && f10raCertifyMove 65536 f10raGAll28 acc.2 mv, f10raApplyMove acc.2 mv))
          (true, f10raQB10_4096)).1 = true := by decide
    have hDisjB10_4096 : Disjoint (plPolyImage (f10raQB10_4096.map (scaleToR3 4096))) env_B := by
      rwa [← hB10_eq4096]
    obtain ⟨hSimp_exp2, hDisj_exp2, hChain_exp2⟩ :=
      hFoldChain_sound 4096 (by norm_num) 65536 (by norm_num) (by norm_num)
        env_B f10raGAll28 hAvoidEnvB_sound f10raMvsB2 f10raQB10_4096 true
        hMovesB2_cert hSimpB10_4096 hDisjB10_4096

    have hSub1_facts :
        (1 ≤ 2 ∧ 2 + 1 < f10raQB_exp2.length) ∧
        f10raScale 2 (-2470, -896, 0) =
          f10raAdd (f10raQB_exp2.getD 2 (0, 0, 0)) (f10raQB_exp2.getD 3 (0, 0, 0)) ∧
        f10raCheckSimple f10raQB_sub1 = true := by decide
    obtain ⟨hSimp_sub1, hDisj_sub1, hStep_sub1⟩ :=
      hStepSubdiv 4096 (by norm_num) env_B f10raQB_exp2 2 (-2470, -896, 0)
        hSimp_exp2 hDisj_exp2 hSub1_facts.1.1 hSub1_facts.1.2 hSub1_facts.2.1 hSub1_facts.2.2

    have hSub2_facts :
        (1 ≤ 2 ∧ 2 + 1 < f10raQB_sub1.length) ∧
        f10raScale 2 (-2473, -892, -320) =
          f10raAdd (f10raQB_sub1.getD 2 (0, 0, 0)) (f10raQB_sub1.getD 3 (0, 0, 0)) ∧
        f10raCheckSimple f10raQB_sub2 = true := by decide
    obtain ⟨hSimp_sub2, hDisj_sub2, hStep_sub2⟩ :=
      hStepSubdiv 4096 (by norm_num) env_B f10raQB_sub1 2 (-2473, -892, -320)
        hSimp_sub1 hDisj_sub1 hSub2_facts.1.1 hSub2_facts.1.2 hSub2_facts.2.1 hSub2_facts.2.2

    have hSub3_facts :
        (1 ≤ 4 ∧ 4 + 1 < f10raQB_sub2.length) ∧
        f10raScale 2 (-2467, -900, 320) =
          f10raAdd (f10raQB_sub2.getD 4 (0, 0, 0)) (f10raQB_sub2.getD 5 (0, 0, 0)) ∧
        f10raCheckSimple f10raQB_sub3 = true := by decide
    obtain ⟨hSimp_sub3, hDisj_sub3, hStep_sub3⟩ :=
      hStepSubdiv 4096 (by norm_num) env_B f10raQB_sub2 4 (-2467, -900, 320)
        hSimp_sub2 hDisj_sub2 hSub3_facts.1.1 hSub3_facts.1.2 hSub3_facts.2.1 hSub3_facts.2.2

    have hRotB4_len : 4 ≤ f10raQB_sub3.length := by decide
    have hRotB4_end : f10raQB_sub3.drop 4 ++ f10raQB_sub3.take 4 = frame10BlueVtQ4096 := by decide
    obtain ⟨hSimp_rot4, _, hChain_rot4⟩ :=
      hRotIter env_B 4 (f10raQB_sub3.map (scaleToR3 4096)) hSimp_sub3 hDisj_sub3
    have hRot4_eq_vt : (f10raRot1^[4]) (f10raQB_sub3.map (scaleToR3 4096)) = frame10BlueVtVerts := by
      rw [← hRot_map (scaleToR3 4096) 4 f10raQB_sub3,
        hRot_eq_drop_take 4 f10raQB_sub3 hRotB4_len, hRotB4_end]
      unfold frame10BlueVtVerts; rw [hQ4096_eq]
    have hSimpBvt : IsSimplePoly frame10BlueVtVerts := by rwa [← hRot4_eq_vt]
    have hChainB_4096 :
        Relation.ReflTransGen (AvoidPLStep env_B)
          (f10raQB10_4096.map (scaleToR3 4096)) frame10BlueVtVerts := by
      rw [← hRot4_eq_vt]
      exact (((hChain_exp2.tail hStep_sub1).tail hStep_sub2).tail hStep_sub3).trans hChain_rot4
    have hChainB_env : Relation.ReflTransGen (AvoidPLStep env_B) frame10BlueVerts frame10BlueVtVerts := by
      rwa [hB10_eq4096]
    exact ⟨hSimpB10, hSimpBvt, hDisjB10_env, hCornerB10_env, hCornerBvt_env, hChainB_env⟩
  rcases hStep3 with ⟨hSimpB10, hSimpBvt, hDisjB10_env, hCornerB10_env, hCornerBvt_env, hChainB_env⟩

  
  
  
  let env_G : Set R3 :=
    rbgTorus3 ∪
      (plPolyImage frame10BlueVtVerts ∪
        ⋃ j : Fin frame10BlueVtVerts.length, cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) j)
  have hStep4 :
      IsSimplePoly frame10GreenVerts ∧
      IsSimplePoly frame10GreenW0Verts ∧
      Disjoint (plPolyImage frame10GreenVerts) env_G ∧
      (∀ k : Fin frame10GreenVerts.length,
        Disjoint (cornerTri frame10GreenVerts (1 / 1024 : ℝ) k) env_G) ∧
      (∀ k : Fin frame10GreenW0Verts.length,
        Disjoint (cornerTri frame10GreenW0Verts (1 / 65536 : ℝ) k) env_G) ∧
      Relation.ReflTransGen (AvoidPLStep env_G) frame10GreenVerts frame10GreenW0Verts := by
    have hG10_eq1024 : frame10GreenVerts = frame10GreenQ1024.map (scaleToR3 1024) := by
      unfold frame10GreenVerts frame10GreenQ1024
      rw [hQ64_eq, List.map_map]
      congr 1; funext q
      have h := hScale_mul 64 16 (by norm_num) q
      norm_num at h
      exact h
    have hLenBvt_Q : frame10BlueVtQ4096.length = 28 := by decide
    have hLenBvt : frame10BlueVtVerts.length = 28 := by
      change (frame10BlueVtQ4096.map q4096ToR3).length = 28
      rw [List.length_map, hLenBvt_Q]
    have hLenG10_Q : frame10GreenQ64.length = 58 := by decide
    have hLenG10 : frame10GreenVerts.length = 58 := by
      change (frame10GreenQ64.map q64ToR3).length = 58
      rw [List.length_map, hLenG10_Q]
    have hLenG0_Q : f10raGreenW0Q1024.length = 68 := by decide
    have hLenG0 : frame10GreenW0Verts.length = 68 := by
      unfold frame10GreenW0Verts
      rw [hG0_clean_eq, List.length_map, hLenG0_Q]

    have hAvoidEnvG_sound : ∀ S : List (ℤ × ℤ × ℤ),
        (f10raAvoidTorus28 S && f10raBvtAll28.all (fun B => f10raSepByBank f10raCov7 S B)) = true →
        Disjoint (listHull 268435456 S) env_G := by
      intro S hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hTor, hBvt⟩
      refine Set.disjoint_union_right.mpr ⟨hAvoidTorus28_sound S hTor, ?_⟩
      refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · rw [(pl_curve_iff_segment_simple frame10BlueVtVerts (by omega)).1]
        unfold plEdgeUnion
        refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj28 : j.val < 28 := by omega
        have hMem : (f10raEdgePts frame10BlueVtQ4096 j.val).map (f10raScale 65536) ∈ f10raBvtAll28 :=
          List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_range.mpr hj28)))
        have hSep := List.all_eq_true.mp hBvt _ hMem
        have hSub : segment ℝ (frame10BlueVtVerts[j.val]'j.isLt)
            (frame10BlueVtVerts[(j.val + 1) % frame10BlueVtVerts.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
            listHull 268435456 ((f10raEdgePts frame10BlueVtQ4096 j.val).map (f10raScale 65536)) :=
          (hEdge_sub_hull 4096 frame10BlueVtQ4096 (by omega) j).trans
            (hLiftHull 4096 268435456 65536 (by norm_num) (by norm_num) _)
        exact Disjoint.mono_right hSub (hSepSound 268435456 (by norm_num) f10raCov7 S _ hSep)
      · refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj28 : j.val < 28 := by omega
        have hMem : f10raCornerPts 65536 frame10BlueVtQ4096 j.val ∈ f10raBvtAll28 :=
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem (List.mem_range.mpr hj28)))
        have hSep := List.all_eq_true.mp hBvt _ hMem
        have hSub0 : cornerTri (frame10BlueVtQ4096.map (scaleToR3 4096)) (1 / (65536 : ℕ)) j ⊆
            listHull (4096 * (65536 : ℝ)) (f10raCornerPts 65536 frame10BlueVtQ4096 j.val) :=
          hCorner_sub_hull 4096 (by norm_num) 65536 (by omega) frame10BlueVtQ4096 (by omega) j
        have hSub : cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) j ⊆
            listHull 268435456 (f10raCornerPts 65536 frame10BlueVtQ4096 j.val) := by
          unfold frame10BlueVtVerts; rw [hQ4096_eq]
          norm_num at hSub0; exact hSub0
        exact Disjoint.mono_right hSub (hSepSound 268435456 (by norm_num) f10raCov7 S _ hSep)

    have hSimpG10_cert : f10raCheckSimple frame10GreenQ1024 = true := by decide
    have hSimpG10_1024 : IsSimplePoly (frame10GreenQ1024.map (scaleToR3 1024)) :=
      hSimple_sound 1024 (by norm_num) frame10GreenQ1024 hSimpG10_cert
    have hSimpG10 : IsSimplePoly frame10GreenVerts := by rwa [hG10_eq1024]

    have hAvoidG1_cert :
        (((List.range 58).map (fun i => (f10raEdgePts frame10GreenQ64 i).map (f10raScale 4194304))).all
          (fun S => f10raAvoidTorus28 S && f10raBvtAll28.all (fun B => f10raSepByBank f10raCov7 S B))) = true := by
      decide
    have hAvoidG2_cert :
        (((List.range 58).map (fun k => (f10raCornerPts 1024 frame10GreenQ64 k).map (f10raScale 4096))).all
          (fun S => f10raAvoidTorus28 S && f10raBvtAll28.all (fun B => f10raSepByBank f10raCov7 S B))) = true := by
      decide
    have hAvoidG3_cert :
        (((List.range 68).map (fun k => (f10raCornerPts 65536 f10raGreenW0Q1024 k).map (f10raScale 4))).all
          (fun S => f10raAvoidTorus28 S && f10raBvtAll28.all (fun B => f10raSepByBank f10raCov7 S B))) = true := by
      decide

    have hDisjG10_env : Disjoint (plPolyImage frame10GreenVerts) env_G := by
      rw [(pl_curve_iff_segment_simple frame10GreenVerts hSimpG10.1).1]
      unfold plEdgeUnion
      refine Set.disjoint_iUnion_left.mpr (fun i => ?_)
      have hi58 : i.val < 58 := by omega
      have hRow := List.all_eq_true.mp hAvoidG1_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hi58))
      have hSub : segment ℝ (frame10GreenVerts[i.val]'i.isLt)
          (frame10GreenVerts[(i.val + 1) % frame10GreenVerts.length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
          listHull 268435456 ((f10raEdgePts frame10GreenQ64 i.val).map (f10raScale 4194304)) :=
        (hEdge_sub_hull 64 frame10GreenQ64 (by omega) i).trans
          (hLiftHull 64 268435456 4194304 (by norm_num) (by norm_num) _)
      exact Disjoint.mono_left hSub (hAvoidEnvG_sound _ hRow)
    have hCornerG10_env : ∀ k : Fin frame10GreenVerts.length,
        Disjoint (cornerTri frame10GreenVerts (1 / 1024 : ℝ) k) env_G := by
      intro k
      have hk58 : k.val < 58 := by omega
      have hRow := List.all_eq_true.mp hAvoidG2_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hk58))
      have hSub0 : cornerTri frame10GreenVerts (1 / (1024 : ℕ)) k ⊆
          listHull (64 * (1024 : ℝ)) (f10raCornerPts 1024 frame10GreenQ64 k.val) :=
        hCorner_sub_hull 64 (by norm_num) 1024 (by omega) frame10GreenQ64 (by omega) k
      have hSub : cornerTri frame10GreenVerts (1 / 1024 : ℝ) k ⊆
          listHull 268435456 ((f10raCornerPts 1024 frame10GreenQ64 k.val).map (f10raScale 4096)) := by
        simpa using hSub0.trans
          (hLiftHull (64 * (1024 : ℝ)) 268435456 4096 (by norm_num) (by norm_num) _)
      exact Disjoint.mono_left hSub (hAvoidEnvG_sound _ hRow)
    have hCornerG0_env : ∀ k : Fin frame10GreenW0Verts.length,
        Disjoint (cornerTri frame10GreenW0Verts (1 / 65536 : ℝ) k) env_G := by
      intro k
      have hk68 : k.val < 68 := by omega
      have hRow := List.all_eq_true.mp hAvoidG3_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hk68))
      have hG0_list_eq : frame10GreenW0Verts = f10raGreenW0Q1024.map (scaleToR3 1024) := by
        unfold frame10GreenW0Verts; rw [hG0_clean_eq, hQ1024_eq]
      have hEps_eq : (1 / 65536 : ℝ) = 1 / ((65536 : ℕ) : ℝ) := by norm_num
      have hTri_eq := hCornerTri_congr hG0_list_eq hEps_eq k
      have hSub0 : cornerTri (f10raGreenW0Q1024.map (scaleToR3 1024)) (1 / (65536 : ℕ))
          ⟨k.val, hG0_list_eq ▸ k.isLt⟩ ⊆
          listHull (1024 * (65536 : ℝ)) (f10raCornerPts 65536 f10raGreenW0Q1024 k.val) :=
        hCorner_sub_hull 1024 (by norm_num) 65536 (by omega) f10raGreenW0Q1024 (by omega) _
      have hSub : cornerTri frame10GreenW0Verts (1 / 65536 : ℝ) k ⊆
          listHull 268435456 ((f10raCornerPts 65536 f10raGreenW0Q1024 k.val).map (f10raScale 4)) := by
        rw [hTri_eq]
        exact hSub0.trans (hLiftHull (1024 * (65536 : ℝ)) 268435456 4 (by norm_num) (by norm_num) _)
      exact Disjoint.mono_left hSub (hAvoidEnvG_sound _ hRow)

    have hMovesG8_cert :
        (f10raMvsG8.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
          (acc.1 && f10raCertifyMove 262144 f10raBvtAll28 acc.2 mv, f10raApplyMove acc.2 mv))
          (true, frame10GreenQ1024)).1 = true := by decide
    have hDisjG10_1024 : Disjoint (plPolyImage (frame10GreenQ1024.map (scaleToR3 1024))) env_G := by
      rwa [← hG10_eq1024]
    obtain ⟨hSimp_g8, hDisj_g8, hChain_g8⟩ :=
      hFoldChain_sound 1024 (by norm_num) 262144 (by norm_num) (by norm_num)
        env_G f10raBvtAll28 hAvoidEnvG_sound f10raMvsG8 frame10GreenQ1024 true
        hMovesG8_cert hSimpG10_1024 hDisjG10_1024

    obtain ⟨hSimp_rot1_raw, hDisj_rot1_raw, hStep_rot1_raw⟩ :=
      hStepRot1 env_G (f10raQG_after8.map (scaleToR3 1024)) hSimp_g8 hDisj_g8
    have hRot1_map_eq :
        (f10raQG_rot1.map (scaleToR3 1024)) = f10raRot1 (f10raQG_after8.map (scaleToR3 1024)) :=
      hRot_map (scaleToR3 1024) 1 f10raQG_after8
    have hSimp_rot1 : IsSimplePoly (f10raQG_rot1.map (scaleToR3 1024)) := by
      rwa [hRot1_map_eq]
    have hDisj_rot1 : Disjoint (plPolyImage (f10raQG_rot1.map (scaleToR3 1024))) env_G := by
      rwa [hRot1_map_eq]
    have hStep_rot1 :
        AvoidPLStep env_G (f10raQG_after8.map (scaleToR3 1024)) (f10raQG_rot1.map (scaleToR3 1024)) := by
      rwa [hRot1_map_eq]

    have hMovesG2_cert :
        (f10raMvsG2.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
          (acc.1 && f10raCertifyMove 262144 f10raBvtAll28 acc.2 mv, f10raApplyMove acc.2 mv))
          (true, f10raQG_rot1)).1 = true := by decide
    obtain ⟨hSimp_g10, hDisj_g10, hChain_g2⟩ :=
      hFoldChain_sound 1024 (by norm_num) 262144 (by norm_num) (by norm_num)
        env_G f10raBvtAll28 hAvoidEnvG_sound f10raMvsG2 f10raQG_rot1 true
        hMovesG2_cert hSimp_rot1 hDisj_rot1

    have hRotG67_len : 67 ≤ f10raQG_after10.length := by decide
    have hRotG67_end : f10raQG_after10.drop 67 ++ f10raQG_after10.take 67 = f10raGreenW0Q1024 := by decide
    obtain ⟨hSimp_rot67, _, hChain_rot67⟩ :=
      hRotIter env_G 67 (f10raQG_after10.map (scaleToR3 1024)) hSimp_g10 hDisj_g10
    have hRot67_eq_w0 : (f10raRot1^[67]) (f10raQG_after10.map (scaleToR3 1024)) = frame10GreenW0Verts := by
      rw [← hRot_map (scaleToR3 1024) 67 f10raQG_after10,
        hRot_eq_drop_take 67 f10raQG_after10 hRotG67_len, hRotG67_end, ← hG0_clean_eq]
      unfold frame10GreenW0Verts; rw [hQ1024_eq]
    have hSimpG0 : IsSimplePoly frame10GreenW0Verts := by rwa [← hRot67_eq_w0]
    have hChainG_1024 :
        Relation.ReflTransGen (AvoidPLStep env_G)
          (frame10GreenQ1024.map (scaleToR3 1024)) frame10GreenW0Verts := by
      rw [← hRot67_eq_w0]
      exact ((hChain_g8.tail hStep_rot1).trans hChain_g2).trans hChain_rot67
    have hChainG_env :
        Relation.ReflTransGen (AvoidPLStep env_G) frame10GreenVerts frame10GreenW0Verts := by
      rwa [hG10_eq1024]
    exact ⟨hSimpG10, hSimpG0, hDisjG10_env, hCornerG10_env, hCornerG0_env, hChainG_env⟩
  rcases hStep4 with ⟨hSimpG10, hSimpG0, hDisjG10_env, hCornerG10_env, hCornerG0_env, hChainG_env⟩

  
  
  
  refine ⟨hSimpBvt, hValidBvt, hSimpG0, hValidG0, ?_⟩
  intro hAvoidIso B₁₀ G₁₀ B_vt G₀ hChk10 hBvt_eq hG0_eq
  have hClosed_torus : IsClosed rbgTorus3 := by
    have hc : ∀ i : Fin 3, Continuous (fun x : R3 => x i) := fun i => PiLp.continuous_apply 2 _ i
    have hr2 : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((hc 0).pow 2).add ((hc 1).pow 2)
    exact (isClosed_le continuous_const hr2).inter
      ((isClosed_le hr2 continuous_const).inter (isClosed_le (hc 2).abs continuous_const))
  have hClosed_knot : ∀ K : Knot, IsClosed (Set.range K.curve) := by
    intro K
    have hRange : Set.range K.curve = K.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · rintro y ⟨θ, rfl⟩
        have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        let k : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have hPer : Function.Periodic K.curve (2 * Real.pi) := K.periodic
        refine ⟨θ₀, ?_, hPer.sub_int_mul_eq k⟩
        constructor
        · have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp (Int.floor_le _)
          linarith
        · have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) :=
            (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
          linarith
      · rintro y ⟨θ, _, rfl⟩
        exact ⟨θ, rfl⟩
    rw [hRange]
    exact (isCompact_Icc.image K.smooth.continuous).isClosed

  have hChain_mono : ∀ {E₁ E₂ : Set R3}, E₁ ⊆ E₂ →
      ∀ {U₁ U₂ : List R3},
      Relation.ReflTransGen (AvoidPLStep E₂) U₁ U₂ →
      Relation.ReflTransGen (AvoidPLStep E₁) U₁ U₂ := by
    intro E₁ E₂ hSub U₁ U₂ hRel
    have hStep_mono : ∀ {W₁ W₂ : List R3}, AvoidPLStep E₂ W₁ W₂ → AvoidPLStep E₁ W₁ W₂ := by
      rintro W₁ W₂ ⟨hs1, hs2, hd1, hd2, hkind⟩
      refine ⟨hs1, hs2, Disjoint.mono_right hSub hd1, Disjoint.mono_right hSub hd2, ?_⟩
      rcases hkind with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · rcases h5 with ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, hdt⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, Disjoint.mono_right hSub hdt⟩))))
      · rcases h6 with ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, hdt⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, Disjoint.mono_right hSub hdt⟩))))
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih => exact Relation.ReflTransGen.tail ih (hStep_mono hStep)

  have hRangeB10 : Set.range B₁₀.curve ⊆
      plPolyImage frame10BlueVerts ∪
        ⋃ k : Fin frame10BlueVerts.length, cornerTri frame10BlueVerts (1 / 1024 : ℝ) k := by
    rw [hChk10.1]
    exact corner_round_avoidance_and_radius_tools.1 frame10BlueVerts (1 / 1024 : ℝ)
      hValidB10.1 (by norm_num) (by norm_num)
  have hRangeG10 : Set.range G₁₀.curve ⊆
      plPolyImage frame10GreenVerts ∪
        ⋃ j : Fin frame10GreenVerts.length, cornerTri frame10GreenVerts (1 / 1024 : ℝ) j := by
    rw [hChk10.2]
    exact corner_round_avoidance_and_radius_tools.1 frame10GreenVerts (1 / 1024 : ℝ)
      hValidG10.1 (by norm_num) (by norm_num)
  have hRangeBvt : Set.range B_vt.curve ⊆
      plPolyImage frame10BlueVtVerts ∪
        ⋃ j : Fin frame10BlueVtVerts.length, cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) j := by
    rw [hBvt_eq]
    exact corner_round_avoidance_and_radius_tools.1 frame10BlueVtVerts (1 / 65536 : ℝ)
      hValidBvt.1 (by norm_num) (by norm_num)

  have hDisjB10_full_env : Disjoint (Set.range B₁₀.curve) env_B :=
    Disjoint.mono_left hRangeB10
      (Set.disjoint_union_left.mpr ⟨hDisjB10_env, Set.disjoint_iUnion_left.mpr hCornerB10_env⟩)
  have hDisj10 : Disjoint (Set.range B₁₀.curve) (Set.range G₁₀.curve) :=
    Disjoint.mono_right (fun x hx => Or.inr (hRangeG10 hx)) hDisjB10_full_env

  let avoid_B : Set R3 := rbgTorus3 ∪ Set.range G₁₀.curve
  have hSub_B : avoid_B ⊆ env_B := Set.union_subset_union_right rbgTorus3 hRangeG10
  let P_B10 : PLKnot := ⟨frame10BlueVerts, hSimpB10.1⟩
  let P_Bvt : PLKnot := ⟨frame10BlueVtVerts, hSimpBvt.1⟩
  obtain ⟨Ψ_B, hFixB, hImgB1⟩ :=
    hAvoidIso avoid_B (hClosed_torus.union (hClosed_knot G₁₀))
      P_B10 P_Bvt
      (fun s t hs ht hEq => hSimpB10.2 s hs t ht hEq)
      (fun s t hs ht hEq => hSimpBvt.2 s hs t ht hEq)
      (Disjoint.mono_right hSub_B hDisjB10_env)
      (hChain_mono hSub_B hChainB_env)
      (1 / 1024 : ℝ) (1 / 65536 : ℝ) hValidB10 hValidBvt
      (fun k => Disjoint.mono_right hSub_B (hCornerB10_env k))
      (fun k => Disjoint.mono_right hSub_B (hCornerBvt_env k))
      B₁₀ B_vt hChk10.1 hBvt_eq
  have hFixB_torus : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ_B.H t x = x :=
    fun t ht x hx => hFixB t ht x (Or.inl hx)
  have hImgG1 : Ψ_B.H 1 '' Set.range G₁₀.curve = Set.range G₁₀.curve := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hFixB 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]
      exact hx
    · intro x hx
      exact ⟨x, hx, hFixB 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)⟩

  let avoid_G : Set R3 := rbgTorus3 ∪ Set.range B_vt.curve
  have hSub_G : avoid_G ⊆ env_G := Set.union_subset_union_right rbgTorus3 hRangeBvt
  let P_G10 : PLKnot := ⟨frame10GreenVerts, hSimpG10.1⟩
  let P_G0 : PLKnot := ⟨frame10GreenW0Verts, hSimpG0.1⟩
  obtain ⟨Ψ_G, hFixG, hImgG2⟩ :=
    hAvoidIso avoid_G (hClosed_torus.union (hClosed_knot B_vt))
      P_G10 P_G0
      (fun s t hs ht hEq => hSimpG10.2 s hs t ht hEq)
      (fun s t hs ht hEq => hSimpG0.2 s hs t ht hEq)
      (Disjoint.mono_right hSub_G hDisjG10_env)
      (hChain_mono hSub_G hChainG_env)
      (1 / 1024 : ℝ) (1 / 65536 : ℝ) hValidG10 hValidG0
      (fun k => Disjoint.mono_right hSub_G (hCornerG10_env k))
      (fun k => Disjoint.mono_right hSub_G (hCornerG0_env k))
      G₁₀ G₀ hChk10.2 hG0_eq
  have hFixG_torus : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ_G.H t x = x :=
    fun t ht x hx => hFixG t ht x (Or.inl hx)
  have hImgB2 : Ψ_G.H 1 '' Set.range B_vt.curve = Set.range B_vt.curve := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hFixG 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]
      exact hx
    · intro x hx
      exact ⟨x, hx, hFixG 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)⟩

  exact ⟨hDisj10, ⟨Ψ_B, hFixB_torus, hImgB1, hImgG1⟩, ⟨Ψ_G, hFixG_torus, hImgB2, hImgG2⟩⟩


theorem smooth_corner_round_general_spline_calculus (V W : List R3) (ε : ℝ)
    (hLenV : 3 ≤ V.length) (hLenW : W.length = V.length)
    (hEpsPos : 0 < ε) (hEpsLe : ε ≤ 1 / 4) :
    (∀ u θ : ℝ,
      smoothCornerRound (List.zipWith (fun v m => v + u • m) V W) ε θ =
        smoothCornerRound V ε θ + u • smoothCornerRound W ε θ) ∧
    ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound W ε) ∧
    (∀ θ : ℝ, smoothCornerRound W ε (θ + 2 * Real.pi) = smoothCornerRound W ε θ) ∧
    ((∀ v ∈ W, v 2 = 0) → ∀ θ : ℝ, (smoothCornerRound W ε θ) 2 = 0) ∧
    (∀ θ : ℝ,
      smoothCornerRound (V.map (fun v => BraidClosure.mkR3 (v 0) (v 1) 0)) ε θ =
        BraidClosure.mkR3 ((smoothCornerRound V ε θ) 0) ((smoothCornerRound V ε θ) 1) 0) ∧
    (∀ (k : ℤ) (θ : ℝ),
      let n : ℕ := V.length
      let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
      s ∈ Set.Icc ((k : ℝ) - 1 + ε) ((k : ℝ) + 1 - ε) →
      let u_k : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (n : ℤ)).toNat
      let v_prev : R3 := V[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega))
      let v_curr : R3 := V[idx % n]'(Nat.mod_lt _ (by omega))
      let v_next : R3 := V[(idx + 1) % n]'(Nat.mod_lt _ (by omega))
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      let w_prev : R3 := W[(idx + n - 1) % n]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega))
      let w_curr : R3 := W[idx % n]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega))
      let w_next : R3 := W[(idx + 1) % n]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega))
      smoothCornerRound V ε θ =
        v_curr + (u_k / 2) • (d_in + d_out) + (smoothAbs ε u_k / 2) • (d_out - d_in) ∧
      (∃ α ∈ Set.Icc (0 : ℝ) 1,
        deriv (smoothCornerRound V ε) θ =
          ((n : ℝ) / (2 * Real.pi)) • ((1 - α) • d_in + α • d_out) ∧
        (u_k ≤ -ε → α = 0) ∧
        (ε ≤ u_k → α = 1)) ∧
      smoothCornerRound W ε θ ∈ convexHull ℝ ({w_prev, w_curr, w_next} : Set R3) ∧
      (u_k ≤ -ε → smoothCornerRound W ε θ ∈ segment ℝ w_prev w_curr) ∧
      (ε ≤ u_k → smoothCornerRound W ε θ ∈ segment ℝ w_curr w_next) ∧
      (|u_k| ≤ 1 / 4 →
        smoothCornerRound W ε θ ∈ convexHull ℝ
          ({(3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_prev,
            w_curr,
            (3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_next} : Set R3))) ∧
    (∀ θ : ℝ,
      let n : ℕ := V.length
      let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : Fin n := ⟨(k % (n : ℤ)).toNat % n, Nat.mod_lt _ (by omega)⟩
      (|u| ≤ ε → smoothCornerRound V ε θ ∈ cornerTri V ε idx) ∧
      (ε ≤ u → smoothCornerRound V ε θ ∈ truncSeg V ε idx) ∧
      (u ≤ -ε →
        smoothCornerRound V ε θ ∈
          truncSeg V ε ⟨(idx.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩)) :=
by
  
  have hn_pos : 0 < V.length := by omega
  have hn_ne : V.length ≠ 0 := by omega
  have hn_real_pos : (0 : ℝ) < (V.length : ℝ) := by exact_mod_cast hn_pos
  have hn_real_ne : (V.length : ℝ) ≠ 0 := ne_of_gt hn_real_pos
  have hn_int_pos : (0 : ℤ) < (V.length : ℤ) := by exact_mod_cast hn_pos
  have hLenW3 : 3 ≤ W.length := by omega
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
  have hEpsNe : ε ≠ 0 := ne_of_gt hEpsPos
  have hGetEq : ∀ {L : List R3} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a b ha hb rfl
    rfl
  have hSCR_len : ∀ {m : ℕ} (hm_pos : 0 < m) (L : List R3) (hL : L.length = m) (e θ : ℝ),
      let s : ℝ := (m : ℝ) * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (m : ℤ)).toNat
      let v_prev : R3 := L[(idx + m - 1) % m]'(by rw [hL]; exact Nat.mod_lt _ hm_pos)
      let v_curr : R3 := L[idx % m]'(by rw [hL]; exact Nat.mod_lt _ hm_pos)
      let v_next : R3 := L[(idx + 1) % m]'(by rw [hL]; exact Nat.mod_lt _ hm_pos)
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      smoothCornerRound L e θ =
        v_curr + (u / 2) • (d_in + d_out) + (smoothAbs e u / 2) • (d_out - d_in) := by
    intro m hm_pos L hL e θ
    subst hL
    unfold smoothCornerRound
    simp only [Nat.ne_of_gt hm_pos, ↓reduceDIte]

  
  have hConj1 : ∀ u θ : ℝ,
      smoothCornerRound (List.zipWith (fun v m => v + u • m) V W) ε θ =
        smoothCornerRound V ε θ + u • smoothCornerRound W ε θ := by
    intro u θ
    let Z : List R3 := List.zipWith (fun v m => v + u • m) V W
    have hLenZ : Z.length = V.length := by
      simp [Z, List.length_zipWith, hLenW]
    rw [hSCR_len hn_pos Z hLenZ ε θ,
        hSCR_len hn_pos V rfl ε θ,
        hSCR_len hn_pos W hLenW ε θ]
    set s := (V.length : ℝ) * θ / (2 * Real.pi)
    set k := Int.floor (s + 1 / 2)
    set idx := (k % (V.length : ℤ)).toNat
    have hz_prev : Z[(idx + V.length - 1) % V.length]'(by rw [hLenZ]; exact Nat.mod_lt _ hn_pos) =
        V[(idx + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) +
          u • W[(idx + V.length - 1) % V.length]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos) := by
      simp [Z, List.getElem_zipWith]
    have hz_curr : Z[idx % V.length]'(by rw [hLenZ]; exact Nat.mod_lt _ hn_pos) =
        V[idx % V.length]'(Nat.mod_lt _ hn_pos) +
          u • W[idx % V.length]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos) := by
      simp [Z, List.getElem_zipWith]
    have hz_next : Z[(idx + 1) % V.length]'(by rw [hLenZ]; exact Nat.mod_lt _ hn_pos) =
        V[(idx + 1) % V.length]'(Nat.mod_lt _ hn_pos) +
          u • W[(idx + 1) % V.length]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos) := by
      simp [Z, List.getElem_zipWith]
    rw [hz_prev, hz_curr, hz_next]
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hConj4 : (∀ v ∈ W, v 2 = 0) → ∀ θ : ℝ, (smoothCornerRound W ε θ) 2 = 0 := by
    intro hWZ θ
    rw [hSCR_len hn_pos W hLenW ε θ]
    dsimp only
    set s := (V.length : ℝ) * θ / (2 * Real.pi)
    set k := Int.floor (s + 1 / 2)
    set idx := (k % (V.length : ℤ)).toNat
    have hw1 : (W[(idx + V.length - 1) % V.length]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos)) 2 = 0 :=
      hWZ _ (List.getElem_mem _)
    have hw2 : (W[idx % V.length]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos)) 2 = 0 :=
      hWZ _ (List.getElem_mem _)
    have hw3 : (W[(idx + 1) % V.length]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos)) 2 = 0 :=
      hWZ _ (List.getElem_mem _)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw1, hw2, hw3]
    ring

  have hConj5 : ∀ θ : ℝ,
      smoothCornerRound (V.map (fun v => BraidClosure.mkR3 (v 0) (v 1) 0)) ε θ =
        BraidClosure.mkR3 ((smoothCornerRound V ε θ) 0) ((smoothCornerRound V ε θ) 1) 0 := by
    intro θ
    let π₀ : R3 → R3 := fun v => BraidClosure.mkR3 (v 0) (v 1) 0
    change smoothCornerRound (V.map π₀) ε θ =
      BraidClosure.mkR3 ((smoothCornerRound V ε θ) 0) ((smoothCornerRound V ε θ) 1) 0
    have hLenMap : (V.map π₀).length = V.length := List.length_map _
    rw [hSCR_len hn_pos (V.map π₀) hLenMap ε θ, hSCR_len hn_pos V rfl ε θ]
    dsimp only
    set s := (V.length : ℝ) * θ / (2 * Real.pi)
    set k := Int.floor (s + 1 / 2)
    set idx := (k % (V.length : ℤ)).toNat
    have hm1 : (V.map π₀)[(idx + V.length - 1) % V.length]'(by rw [hLenMap]; exact Nat.mod_lt _ hn_pos) =
        π₀ (V[(idx + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      simp [List.getElem_map]
    have hm2 : (V.map π₀)[idx % V.length]'(by rw [hLenMap]; exact Nat.mod_lt _ hn_pos) =
        π₀ (V[idx % V.length]'(Nat.mod_lt _ hn_pos)) := by
      simp [List.getElem_map]
    have hm3 : (V.map π₀)[(idx + 1) % V.length]'(by rw [hLenMap]; exact Nat.mod_lt _ hn_pos) =
        π₀ (V[(idx + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      simp [List.getElem_map]
    rw [hm1, hm2, hm3]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [π₀, BraidClosure.mkR3]

  
  have hTransSmooth : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((hTransSmooth.add contDiff_const).sub
      (hTransSmooth.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymmIcc : ∀ x : ℝ, symmStep x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold symmStep
    have h0a : 0 ≤ Real.smoothTransition x := Real.smoothTransition.nonneg x
    have h1a : Real.smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
    have h0b : 0 ≤ Real.smoothTransition (1 - x) := Real.smoothTransition.nonneg (1 - x)
    have h1b : Real.smoothTransition (1 - x) ≤ 1 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymmZero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - x)]
    ring
  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith : 1 - x ≤ 0)]
    ring
  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    have hsub : 1 - (1 - x) = x := by ring
    rw [hsub]
    ring
  have hSymmHalf : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith : 1 - x ≤ x)
    linarith

  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    dsimp [ψ]
    exact (contDiff_const.mul (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
      contDiff_const
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    simpa [ψ] using (intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable (-1) w)
      (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hψ_cont.continuousAt).const_add (1 : ℝ)
  have hUnitDiff : Differentiable ℝ smoothAbsUnit := fun w => (hUnitDeriv w).differentiableAt
  have hUnitDerivEq : deriv smoothAbsUnit = ψ := by
    funext w
    exact (hUnitDeriv w).deriv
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

  
  have hψ_odd : ∀ w : ℝ, ψ (-w) = -ψ w := by
    intro w
    dsimp [ψ]
    have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
    rw [harg, hSymmRefl]
    ring
  have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let f_ev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hf_deriv : ∀ w : ℝ, HasDerivAt f_ev 0 w := by
      intro w
      have h1 : HasDerivAt (fun x : ℝ => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
        (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
      have h2 : HasDerivAt f_ev (ψ (-w) * (-1) - ψ w) w := h1.sub (hUnitDeriv w)
      have hz : ψ (-w) * (-1) - ψ w = 0 := by rw [hψ_odd w]; ring
      rwa [hz] at h2
    have hf_diff : Differentiable ℝ f_ev := fun w => (hf_deriv w).differentiableAt
    have hf_zero : ∀ w : ℝ, deriv f_ev w = 0 := fun w => (hf_deriv w).deriv
    intro w
    have hconst : f_ev w = f_ev 0 := is_const_of_deriv_eq_zero hf_diff hf_zero w 0
    have hf0 : f_ev 0 = 0 := by simp [f_ev]
    linarith
  have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]
  have hUnitOne : smoothAbsUnit 1 = 1 := by
    have h := hUnitEven 1
    rw [hUnitNegOne] at h
    exact h.symm
  let g_lin : ℝ → ℝ := fun w => w - smoothAbsUnit w
  have hg_deriv : ∀ w : ℝ, HasDerivAt g_lin (1 - ψ w) w :=
    fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
  have hg_mono : Monotone g_lin := by
    apply monotone_of_hasDerivAt_nonneg hg_deriv
    intro w
    have hle1 : symmStep ((w + 1) / 2) ≤ 1 := (hSymmIcc ((w + 1) / 2)).2
    dsimp [ψ]
    linarith
  have hg_anti : AntitoneOn g_lin (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact (continuous_id.sub hUnitDiff.continuous).continuousOn
    · exact (differentiable_id.sub hUnitDiff).differentiableOn
    · intro x hx
      have hx1 : 1 ≤ x := interior_subset hx
      rw [(hg_deriv x).deriv]
      dsimp [ψ]
      rw [hSymmOne ((x + 1) / 2) (by linarith)]
      norm_num
  have hg1 : g_lin 1 = 0 := by
    dsimp [g_lin]
    rw [hUnitOne, sub_self]
  have hUnitPosBranch : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
    intro w hw
    have hlo : g_lin 1 ≤ g_lin w := hg_mono hw
    have hhi : g_lin w ≤ g_lin 1 := hg_anti (le_rfl : (1 : ℝ) ≤ 1) hw hw
    have h0 : g_lin w = 0 := by linarith
    dsimp [g_lin] at h0
    linarith
  have hUnitNegBranch : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
    intro w hw
    rw [← hUnitEven w]
    exact hUnitPosBranch (-w) (by linarith)
  have hUnitGeSelf : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
    intro w
    rcases le_or_gt w 1 with hw | hw
    · have hle : g_lin w ≤ g_lin 1 := hg_mono hw
      dsimp [g_lin] at hle
      linarith
    · rw [hUnitPosBranch w (le_of_lt hw)]
  have hUnitLower : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
    intro w
    refine abs_le.mpr ⟨?_, hUnitGeSelf w⟩
    have hneg := hUnitGeSelf (-w)
    rw [hUnitEven w] at hneg
    linarith
  have hUnitMonoPos : MonotoneOn smoothAbsUnit (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hUnitDiff.continuous.continuousOn
    · exact hUnitDiff.differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [hUnitDerivEq]
      dsimp [ψ]
      have hhalf : 1 / 2 ≤ symmStep ((x + 1) / 2) := hSymmHalf ((x + 1) / 2) (by linarith)
      linarith
  have hUnitUpper : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    intro w hw
    have habs_eq : smoothAbsUnit |w| = smoothAbsUnit w := by
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0]
      · rw [abs_of_neg hw0, hUnitEven w]
    rw [← habs_eq, ← hUnitOne]
    exact hUnitMonoPos (abs_nonneg w) (by norm_num : (0 : ℝ) ≤ 1) hw

  have hAbsVal : ∀ u : ℝ, smoothAbs ε u = ε * smoothAbsUnit (u / ε) := by
    intro u
    unfold smoothAbs
    simp only [not_le_of_gt hEpsPos, ↓reduceIte]
  have hAbsPos : ∀ u : ℝ, ε ≤ u → smoothAbs ε u = u := by
    intro u hu
    rw [hAbsVal u]
    have h1 : 1 ≤ u / ε := (one_le_div hEpsPos).mpr hu
    rw [hUnitPosBranch (u / ε) h1]
    field_simp
  have hAbsNeg : ∀ u : ℝ, u ≤ -ε → smoothAbs ε u = -u := by
    intro u hu
    rw [hAbsVal u]
    have h1 : u / ε ≤ -1 := (div_le_iff₀ hEpsPos).mpr (by linarith)
    rw [hUnitNegBranch (u / ε) h1]
    field_simp
  have hAbsLower : ∀ u : ℝ, |u| ≤ smoothAbs ε u := by
    intro u
    rw [hAbsVal u]
    have h1 : |u / ε| ≤ smoothAbsUnit (u / ε) := hUnitLower (u / ε)
    have h2 : ε * |u / ε| ≤ ε * smoothAbsUnit (u / ε) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hEpsPos)
    have h3 : ε * |u / ε| = |u| := by
      rw [abs_div, abs_of_pos hEpsPos]
      field_simp
    linarith
  have hAbsUpper : ∀ u : ℝ, |u| ≤ ε → smoothAbs ε u ≤ ε := by
    intro u hu
    rw [hAbsVal u]
    have h1 : |u / ε| ≤ 1 := by
      rw [abs_div, abs_of_pos hEpsPos]
      exact (div_le_one hEpsPos).mpr hu
    have h2 : smoothAbsUnit (u / ε) ≤ 1 := hUnitUpper (u / ε) h1
    nlinarith
  have hAbsMax : ∀ u : ℝ, smoothAbs ε u ≤ max |u| ε := by
    intro u
    rcases le_or_gt |u| ε with hle | hgt
    · exact le_trans (hAbsUpper u hle) (le_max_right |u| ε)
    · rcases lt_abs.mp hgt with hpos | hneg
      · rw [hAbsPos u (le_of_lt hpos)]
        exact le_trans (le_abs_self u) (le_max_left |u| ε)
      · have hu_neg : u < -ε := by linarith
        rw [hAbsNeg u (le_of_lt hu_neg)]
        exact le_trans (neg_le_abs u) (le_max_left |u| ε)
  have hAbsDeriv : ∀ u : ℝ, HasDerivAt (smoothAbs ε) (2 * symmStep ((u + ε) / (2 * ε)) - 1) u := by
    intro u
    have hfn : smoothAbs ε = fun x => ε * smoothAbsUnit (x / ε) := by
      funext x
      exact hAbsVal x
    rw [hfn]
    have hcomp : HasDerivAt (fun x => ε * smoothAbsUnit (x / ε))
        (ε * (ψ (u / ε) * (1 / ε))) u := by
      have hd1 : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) u := by
        simpa [one_div] using (hasDerivAt_id u).div_const ε
      exact ((hUnitDeriv (u / ε)).comp u hd1).const_mul ε
    have hval : ε * (ψ (u / ε) * (1 / ε)) = 2 * symmStep ((u + ε) / (2 * ε)) - 1 := by
      dsimp [ψ]
      have harg : (u / ε + 1) / 2 = (u + ε) / (2 * ε) := by field_simp
      rw [harg]
      field_simp
    rwa [hval] at hcomp

  
  have hPlEval : ∀ {L : List R3} (hm_pos : 0 < L.length) (t s : ℝ),
      t - (L.length : ℝ) * (Int.floor (t / (L.length : ℝ)) : ℝ) = s →
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      plCurve L t =
        (1 - α) • L[k % L.length]'(Nat.mod_lt _ hm_pos) +
          α • L[(k + 1) % L.length]'(Nat.mod_lt _ hm_pos) := by
    rintro L hm_pos t s rfl
    unfold plCurve
    simp only [Nat.ne_of_gt hm_pos, ↓reduceDIte]

  have hPlPer : ∀ {L : List R3}, 3 ≤ L.length → ∀ (x : ℝ) (q : ℤ),
      plCurve L (x + (q : ℝ) * (L.length : ℝ)) = plCurve L x := by
    intro L hL3 x q
    have hm_pos : 0 < L.length := by omega
    have hm_ne : L.length ≠ 0 := by omega
    have hm_real_ne : (L.length : ℝ) ≠ 0 := by
      exact_mod_cast hm_ne
    have hdiv : (x + (q : ℝ) * (L.length : ℝ)) / (L.length : ℝ) =
        x / (L.length : ℝ) + (q : ℝ) := by
      field_simp
    let s0 : ℝ := x - (L.length : ℝ) * (Int.floor (x / (L.length : ℝ)) : ℝ)
    have hs_eq : (x + (q : ℝ) * (L.length : ℝ)) -
        (L.length : ℝ) * (Int.floor ((x + (q : ℝ) * (L.length : ℝ)) / (L.length : ℝ)) : ℝ) =
        s0 := by
      dsimp [s0]
      rw [hdiv, Int.floor_add_intCast]
      push_cast
      ring
    rw [hPlEval hm_pos (x + (q : ℝ) * (L.length : ℝ)) s0 hs_eq,
        hPlEval hm_pos x s0 rfl]

  have hPlEdge : ∀ {L : List R3} (hL3 : 3 ≤ L.length) (r : ℕ) (hr : r < L.length)
      (α : ℝ), 0 ≤ α → α < 1 →
      plCurve L ((r : ℝ) + α) =
        (1 - α) • L[r]'hr + α • L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro L hL3 r hr α hα0 hα1
    have hm_pos : 0 < L.length := by omega
    have hm_real_pos : (0 : ℝ) < (L.length : ℝ) := by exact_mod_cast hm_pos
    have hr_le : (r : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    have hdiv0 : 0 ≤ ((r : ℝ) + α) / (L.length : ℝ) :=
      div_nonneg (by positivity) (le_of_lt hm_real_pos)
    have hdiv1 : ((r : ℝ) + α) / (L.length : ℝ) < 1 :=
      (div_lt_one hm_real_pos).mpr (by linarith)
    have hfl_div : Int.floor (((r : ℝ) + α) / (L.length : ℝ)) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hdiv0, by simpa using hdiv1⟩
    have hs_eq : ((r : ℝ) + α) -
        (L.length : ℝ) * (Int.floor (((r : ℝ) + α) / (L.length : ℝ)) : ℝ) = (r : ℝ) + α := by
      rw [hfl_div]
      simp
    rw [hPlEval hm_pos ((r : ℝ) + α) ((r : ℝ) + α) hs_eq]
    have hfl_s : Int.floor ((r : ℝ) + α) = (r : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hk_eq : (Int.floor ((r : ℝ) + α)).toNat = r := by
      rw [hfl_s, Int.toNat_natCast]
    have hα_eq : (r : ℝ) + α - (((Int.floor ((r : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
      rw [hk_eq]
      ring
    have hmod : (Int.floor ((r : ℝ) + α)).toNat % L.length = r := by
      rw [hk_eq]
      exact Nat.mod_eq_of_lt hr
    have hmod1 : ((Int.floor ((r : ℝ) + α)).toNat + 1) % L.length = (r + 1) % L.length := by
      rw [hk_eq]
    rw [hα_eq, hGetEq _ hr hmod, hGetEq _ (Nat.mod_lt _ hm_pos) hmod1]

  have hPlNat : ∀ {L : List R3} (hL3 : 3 ≤ L.length) (r : ℕ) (hr : r < L.length),
      plCurve L (r : ℝ) = L[r]'hr := by
    intro L hL3 r hr
    have h0 := hPlEdge hL3 r hr 0 le_rfl zero_lt_one
    simpa using h0

  have hPlNatSucc : ∀ {L : List R3} (hL3 : 3 ≤ L.length) (r : ℕ) (hr : r < L.length),
      plCurve L ((r : ℝ) + 1) = L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro L hL3 r hr
    have hm_pos : 0 < L.length := by omega
    by_cases hlt : r + 1 < L.length
    · have hcast : (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, hPlNat hL3 (r + 1) hlt]
      exact hGetEq hlt (Nat.mod_lt _ hm_pos) (Nat.mod_eq_of_lt hlt).symm
    · have heq : r + 1 = L.length := by omega
      have hcast : (r : ℝ) + 1 = 0 + ((1 : ℤ) : ℝ) * (L.length : ℝ) := by
        have h1 : ((r + 1 : ℕ) : ℝ) = (L.length : ℝ) := by exact_mod_cast heq
        push_cast at h1 ⊢
        linarith
      rw [hcast, hPlPer hL3 0 1, show ((0 : ℝ)) = ((0 : ℕ) : ℝ) by norm_num, hPlNat hL3 0 hm_pos]
      have hmod : (r + 1) % L.length = 0 := by rw [heq, Nat.mod_self]
      exact hGetEq hm_pos (Nat.mod_lt _ hm_pos) hmod.symm

  have hPlNatPred : ∀ {L : List R3} (hL3 : 3 ≤ L.length) (r : ℕ) (hr : r < L.length),
      plCurve L ((r : ℝ) - 1) = L[(r + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro L hL3 r hr
    have hm_pos : 0 < L.length := by omega
    by_cases hr0 : r = 0
    · subst hr0
      have hcast : ((0 : ℕ) : ℝ) - 1 =
          ((L.length - 1 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) * (L.length : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ L.length)]
        push_cast
        ring
      rw [hcast, hPlPer hL3 ((L.length - 1 : ℕ) : ℝ) (-1),
          hPlNat hL3 (L.length - 1) (by omega)]
      have hmod : (0 + L.length - 1) % L.length = L.length - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      exact hGetEq (by omega) (Nat.mod_lt _ hm_pos) hmod.symm
    · have hr1 : 1 ≤ r := by omega
      have hcast : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hr1]
        norm_num
      rw [hcast, hPlNat hL3 (r - 1) (by omega)]
      have hmod : (r + L.length - 1) % L.length = r - 1 := by
        have hadd : r + L.length - 1 = (r - 1) + L.length := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hGetEq (by omega) (Nat.mod_lt _ hm_pos) hmod.symm

  have hPlInt : ∀ {L : List R3} (hL3 : 3 ≤ L.length) (k : ℤ),
      let m : ℕ := L.length
      let idx : ℕ := (k % (m : ℤ)).toNat
      plCurve L (k : ℝ) = L[idx % m]'(Nat.mod_lt _ (by omega)) ∧
      plCurve L ((k : ℝ) + 1) = L[(idx + 1) % m]'(Nat.mod_lt _ (by omega)) ∧
      plCurve L ((k : ℝ) - 1) = L[(idx + m - 1) % m]'(Nat.mod_lt _ (by omega)) := by
    intro L hL3 k
    dsimp only
    set m : ℕ := L.length
    have hm_pos : 0 < m := by omega
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    set idx : ℕ := (k % (m : ℤ)).toNat
    have hmod_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hm_int_pos)
    have hmod_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
    have hidx_cast : (idx : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hidx_lt : idx < m := by exact_mod_cast (hidx_cast.trans_lt hmod_lt)
    let q : ℤ := k / (m : ℤ)
    have hk_int : k = (idx : ℤ) + q * (m : ℤ) := by
      have hdiv := Int.ediv_mul_add_emod k (m : ℤ)
      linarith
    have hk_real : (k : ℝ) = (idx : ℝ) + (q : ℝ) * (m : ℝ) := by
      have h1 : (k : ℝ) = (((idx : ℤ) + q * (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hk_int
      push_cast at h1
      exact h1
    refine ⟨?_, ?_, ?_⟩
    · rw [hk_real, hPlPer hL3 (idx : ℝ) q, hPlNat hL3 idx hidx_lt]
      exact hGetEq hidx_lt (Nat.mod_lt _ hm_pos) (Nat.mod_eq_of_lt hidx_lt).symm
    · have hk1 : (k : ℝ) + 1 = ((idx : ℝ) + 1) + (q : ℝ) * (m : ℝ) := by rw [hk_real]; ring
      rw [hk1, hPlPer hL3 ((idx : ℝ) + 1) q, hPlNatSucc hL3 idx hidx_lt]
    · have hk_sub : (k : ℝ) - 1 = ((idx : ℝ) - 1) + (q : ℝ) * (m : ℝ) := by rw [hk_real]; ring
      rw [hk_sub, hPlPer hL3 ((idx : ℝ) - 1) q, hPlNatPred hL3 idx hidx_lt]

  have hPlPlusEps : ∀ (r : Fin V.length),
      plCurve V ((r.val : ℝ) + ε) =
        (1 - ε) • V[r.val]'r.isLt + ε • V[(r.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) := by
    intro r
    exact hPlEdge hLenV r.val r.isLt ε (le_of_lt hEpsPos) (by linarith)

  have hPlMinusEps : ∀ (r : Fin V.length),
      plCurve V ((r.val : ℝ) - ε) =
        ε • V[(r.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) +
          (1 - ε) • V[r.val]'r.isLt := by
    intro r
    set p : ℕ := (r.val + V.length - 1) % V.length
    have hp : p < V.length := Nat.mod_lt _ hn_pos
    have h1_sub : 1 - (1 - ε) = ε := by ring
    by_cases hr0 : r.val = 0
    · have hp_eq : p = V.length - 1 := by
        dsimp [p]
        rw [hr0, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have hp_succ : (p + 1) % V.length = r.val := by
        rw [hp_eq, hr0, Nat.sub_add_cancel (by omega : 1 ≤ V.length), Nat.mod_self]
      have hcast : (r.val : ℝ) - ε =
          ((p : ℝ) + (1 - ε)) + ((-1 : ℤ) : ℝ) * (V.length : ℝ) := by
        rw [hr0, hp_eq, Nat.cast_sub (by omega : 1 ≤ V.length)]
        push_cast
        ring
      rw [hcast, hPlPer hLenV ((p : ℝ) + (1 - ε)) (-1),
          hPlEdge hLenV p hp (1 - ε) (by linarith) (by linarith), h1_sub]
      rw [hGetEq (Nat.mod_lt _ hn_pos) r.isLt hp_succ]
    · have hr1 : 1 ≤ r.val := by omega
      have hp_eq : p = r.val - 1 := by
        dsimp [p]
        have hadd : r.val + V.length - 1 = (r.val - 1) + V.length := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hp_succ : (p + 1) % V.length = r.val := by
        rw [hp_eq, Nat.sub_add_cancel hr1, Nat.mod_eq_of_lt r.isLt]
      have hcast : (r.val : ℝ) - ε = (p : ℝ) + (1 - ε) := by
        rw [hp_eq, Nat.cast_sub hr1]
        push_cast
        ring
      rw [hcast, hPlEdge hLenV p hp (1 - ε) (by linarith) (by linarith), h1_sub]
      rw [hGetEq (Nat.mod_lt _ hn_pos) r.isLt hp_succ]

  
  let sOf : ℝ → ℝ := fun θ => (V.length : ℝ) * θ / (2 * Real.pi)
  let localCorner : List R3 → ℤ → ℝ → R3 := fun L k θ =>
    let u_k : ℝ := sOf θ - (k : ℝ)
    let v_prev : R3 := plCurve L ((k : ℝ) - 1)
    let v_curr : R3 := plCurve L (k : ℝ)
    let v_next : R3 := plCurve L ((k : ℝ) + 1)
    let d_in : R3 := v_curr - v_prev
    let d_out : R3 := v_next - v_curr
    v_curr + (u_k / 2) • (d_in + d_out) + (smoothAbs ε u_k / 2) • (d_out - d_in)

  have hsOf_smooth : ContDiff ℝ (⊤ : ℕ∞) sOf :=
    (contDiff_const.mul contDiff_id).div_const (2 * Real.pi)
  have hsOf_cont : Continuous sOf := hsOf_smooth.continuous
  have hAbsSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε) := by
    have hfn : smoothAbs ε = fun x => ε * smoothAbsUnit (x / ε) := by
      funext x
      exact hAbsVal x
    rw [hfn]
    exact contDiff_const.mul (hUnitSmooth.comp (contDiff_id.div_const ε))
  have hSmoothLocal : ∀ (L : List R3) (k : ℤ), ContDiff ℝ (⊤ : ℕ∞) (localCorner L k) := by
    intro L k
    dsimp [localCorner]
    have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ => sOf θ - (k : ℝ)) :=
      hsOf_smooth.sub contDiff_const
    exact (contDiff_const.add ((hu_smooth.div_const 2).smul contDiff_const)).add
      (((hAbsSmooth.comp hu_smooth).div_const 2).smul contDiff_const)

  have hSCR_local : ∀ (L : List R3), L.length = V.length → ∀ θ : ℝ,
      smoothCornerRound L ε θ = localCorner L (Int.floor (sOf θ + 1 / 2)) θ := by
    intro L hL θ
    have hL3 : 3 ≤ L.length := by omega
    rw [hSCR_len hn_pos L hL ε θ]
    dsimp only [localCorner, sOf]
    set k : ℤ := Int.floor ((V.length : ℝ) * θ / (2 * Real.pi) + 1 / 2)
    obtain ⟨hInt0, hInt1, hIntPrev⟩ := hPlInt hL3 k
    have hv_p : L[((k % (V.length : ℤ)).toNat + V.length - 1) % V.length]'(by
        rw [hL]; exact Nat.mod_lt _ hn_pos) = plCurve L ((k : ℝ) - 1) := by
      rw [hIntPrev]
      exact hGetEq _ _ (by rw [hL])
    have hv_c : L[(k % (V.length : ℤ)).toNat % V.length]'(by
        rw [hL]; exact Nat.mod_lt _ hn_pos) = plCurve L (k : ℝ) := by
      rw [hInt0]
      exact hGetEq _ _ (by rw [hL])
    have hv_n : L[((k % (V.length : ℤ)).toNat + 1) % V.length]'(by
        rw [hL]; exact Nat.mod_lt _ hn_pos) = plCurve L ((k : ℝ) + 1) := by
      rw [hInt1]
      exact hGetEq _ _ (by rw [hL])
    rw [hv_p, hv_c, hv_n]

  have hConj3 : ∀ θ : ℝ, smoothCornerRound W ε (θ + 2 * Real.pi) = smoothCornerRound W ε θ := by
    intro θ
    rw [hSCR_local W hLenW (θ + 2 * Real.pi), hSCR_local W hLenW θ]
    have hs_shift : sOf (θ + 2 * Real.pi) = sOf θ + (V.length : ℝ) := by
      dsimp [sOf]
      field_simp
    have hk_shift : Int.floor (sOf (θ + 2 * Real.pi) + 1 / 2) =
        Int.floor (sOf θ + 1 / 2) + (V.length : ℤ) := by
      have harg : sOf (θ + 2 * Real.pi) + 1 / 2 =
          (sOf θ + 1 / 2) + ((V.length : ℤ) : ℝ) := by
        rw [hs_shift]
        push_cast
        ring
      rw [harg, Int.floor_add_intCast]
    dsimp only [localCorner]
    rw [hk_shift, hs_shift]
    set k0 := Int.floor (sOf θ + 1 / 2)
    have hu_eq : sOf θ + (V.length : ℝ) - ((k0 + (V.length : ℤ) : ℤ) : ℝ) = sOf θ - (k0 : ℝ) := by
      push_cast
      ring
    have hLenWR : (W.length : ℝ) = (V.length : ℝ) := by exact_mod_cast hLenW
    have hp_prev : plCurve W (((k0 + (V.length : ℤ) : ℤ) : ℝ) - 1) = plCurve W ((k0 : ℝ) - 1) := by
      have harg : ((k0 + (V.length : ℤ) : ℤ) : ℝ) - 1 =
          ((k0 : ℝ) - 1) + ((1 : ℤ) : ℝ) * (W.length : ℝ) := by
        rw [hLenWR]
        push_cast
        ring
      rw [harg, hPlPer hLenW3 ((k0 : ℝ) - 1) 1]
    have hp_curr : plCurve W ((k0 + (V.length : ℤ) : ℤ) : ℝ) = plCurve W (k0 : ℝ) := by
      have harg : ((k0 + (V.length : ℤ) : ℤ) : ℝ) =
          (k0 : ℝ) + ((1 : ℤ) : ℝ) * (W.length : ℝ) := by
        rw [hLenWR]
        push_cast
        ring
      rw [harg, hPlPer hLenW3 (k0 : ℝ) 1]
    have hp_next : plCurve W (((k0 + (V.length : ℤ) : ℤ) : ℝ) + 1) = plCurve W ((k0 : ℝ) + 1) := by
      have harg : ((k0 + (V.length : ℤ) : ℤ) : ℝ) + 1 =
          ((k0 : ℝ) + 1) + ((1 : ℤ) : ℝ) * (W.length : ℝ) := by
        rw [hLenWR]
        push_cast
        ring
      rw [harg, hPlPer hLenW3 ((k0 : ℝ) + 1) 1]
    rw [hu_eq, hp_prev, hp_curr, hp_next]

  have hFloorTri : ∀ (k : ℤ) (θ : ℝ),
      sOf θ ∈ Set.Icc ((k : ℝ) - 1 + ε) ((k : ℝ) + 1 - ε) →
      let m : ℤ := Int.floor (sOf θ + 1 / 2)
      m = k - 1 ∨ m = k ∨ m = k + 1 := by
    intro k θ hs
    dsimp only
    set m : ℤ := Int.floor (sOf θ + 1 / 2)
    have hm_lo : (m : ℝ) ≤ sOf θ + 1 / 2 := Int.floor_le (sOf θ + 1 / 2)
    have hm_hi : sOf θ + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (sOf θ + 1 / 2)
    have hlt_upper : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [hs.2]
    have hlt_lower : ((k - 2 : ℤ) : ℝ) < (m : ℝ) := by
      push_cast
      linarith [hs.1]
    have h1 : m < k + 2 := Int.cast_lt.mp hlt_upper
    have h2 : k - 2 < m := Int.cast_lt.mp hlt_lower
    omega

  have hWideEq : ∀ (L : List R3), L.length = V.length → ∀ (k : ℤ) (θ : ℝ),
      sOf θ ∈ Set.Icc ((k : ℝ) - 1 + ε) ((k : ℝ) + 1 - ε) →
      smoothCornerRound L ε θ = localCorner L k θ := by
    intro L hL k θ hs
    rw [hSCR_local L hL θ]
    set m : ℤ := Int.floor (sOf θ + 1 / 2)
    have hm_lo : (m : ℝ) ≤ sOf θ + 1 / 2 := Int.floor_le (sOf θ + 1 / 2)
    have hm_hi : sOf θ + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (sOf θ + 1 / 2)
    rcases hFloorTri k θ hs with hm | hm | hm
    · 
      have hm' : m = k - 1 := hm
      change localCorner L m θ = localCorner L k θ
      rw [hm']
      dsimp only [localCorner]
      have hm_real : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
      have h_uk_neg : sOf θ - (k : ℝ) ≤ -ε := by
        have h1 : (m : ℝ) = (k : ℝ) - 1 := by rw [hm', hm_real]
        linarith
      have h_um_pos : ε ≤ sOf θ - ((k - 1 : ℤ) : ℝ) := by
        rw [hm_real]
        linarith [hs.1]
      rw [hAbsPos _ h_um_pos, hAbsNeg _ h_uk_neg]
      have hc0 : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
      rw [hc0, hm_real]
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · 
      have hm' : m = k := hm
      change localCorner L m θ = localCorner L k θ
      rw [hm']
    · 
      have hm' : m = k + 1 := hm
      change localCorner L m θ = localCorner L k θ
      rw [hm']
      dsimp only [localCorner]
      have hm_real : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have h_uk_pos : ε ≤ sOf θ - (k : ℝ) := by
        have h1 : (m : ℝ) = (k : ℝ) + 1 := by rw [hm', hm_real]
        linarith
      have h_um_neg : sOf θ - ((k + 1 : ℤ) : ℝ) ≤ -ε := by
        rw [hm_real]
        linarith [hs.2]
      rw [hAbsNeg _ h_um_neg, hAbsPos _ h_uk_pos]
      have hc0 : ((k + 1 : ℤ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hc0, hm_real]
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hEvEqFloor : ∀ (L : List R3), L.length = V.length → ∀ θ₀ : ℝ,
      smoothCornerRound L ε =ᶠ[nhds θ₀] localCorner L (Int.floor (sOf θ₀ + 1 / 2)) := by
    intro L hL θ₀
    set k₀ : ℤ := Int.floor (sOf θ₀ + 1 / 2)
    let U : Set ℝ := {θ : ℝ | (k₀ : ℝ) - 3 / 4 < sOf θ} ∩ {θ : ℝ | sOf θ < (k₀ : ℝ) + 3 / 4}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hsOf_cont).inter (isOpen_lt hsOf_cont continuous_const)
    have hθ₀_mem : θ₀ ∈ U := by
      have hlo : (k₀ : ℝ) ≤ sOf θ₀ + 1 / 2 := Int.floor_le (sOf θ₀ + 1 / 2)
      have hhi : sOf θ₀ + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (sOf θ₀ + 1 / 2)
      refine ⟨?_, ?_⟩
      · change (k₀ : ℝ) - 3 / 4 < sOf θ₀
        linarith
      · change sOf θ₀ < (k₀ : ℝ) + 3 / 4
        linarith
    apply Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ₀_mem)
    intro θ hθ
    have hθ1 : (k₀ : ℝ) - 3 / 4 < sOf θ := hθ.1
    have hθ2 : sOf θ < (k₀ : ℝ) + 3 / 4 := hθ.2
    exact hWideEq L hL k₀ θ ⟨by linarith, by linarith⟩

  have hConj2 : ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound W ε) := by
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    exact (hSmoothLocal W (Int.floor (sOf θ₀ + 1 / 2))).contDiffAt.congr_of_eventuallyEq
      (hEvEqFloor W hLenW θ₀)

  
  have hLocalDeriv : ∀ (m : ℤ) (θ : ℝ),
      let τ : ℝ := symmStep ((sOf θ - (m : ℝ) + ε) / (2 * ε))
      let d_in_m : R3 := plCurve V (m : ℝ) - plCurve V ((m : ℝ) - 1)
      let d_out_m : R3 := plCurve V ((m : ℝ) + 1) - plCurve V (m : ℝ)
      HasDerivAt (localCorner V m)
        (((V.length : ℝ) / (2 * Real.pi)) • ((1 - τ) • d_in_m + τ • d_out_m)) θ := by
    intro m θ
    dsimp only [localCorner]
    set ω : ℝ := (V.length : ℝ) / (2 * Real.pi)
    set u_m : ℝ := sOf θ - (m : ℝ)
    set τ : ℝ := symmStep ((u_m + ε) / (2 * ε))
    set d_in_m : R3 := plCurve V (m : ℝ) - plCurve V ((m : ℝ) - 1)
    set d_out_m : R3 := plCurve V ((m : ℝ) + 1) - plCurve V (m : ℝ)
    have hs_deriv : HasDerivAt sOf ω θ := by
      dsimp [sOf, ω]
      have h1 : HasDerivAt (fun x : ℝ => (V.length : ℝ) * x) ((V.length : ℝ) * 1) θ :=
        (hasDerivAt_id θ).const_mul (V.length : ℝ)
      simpa [mul_one, div_eq_mul_inv] using h1.div_const (2 * Real.pi)
    have hu_deriv : HasDerivAt (fun x : ℝ => sOf x - (m : ℝ)) ω θ :=
      hs_deriv.sub_const (m : ℝ)
    have hc1 : HasDerivAt (fun x : ℝ => (sOf x - (m : ℝ)) / 2) (ω / 2) θ :=
      hu_deriv.div_const 2
    have hc2 : HasDerivAt (fun x : ℝ => smoothAbs ε (sOf x - (m : ℝ)) / 2)
        (((2 * τ - 1) * ω) / 2) θ := by
      have hcomp := (hAbsDeriv (sOf θ - (m : ℝ))).comp θ hu_deriv
      simpa [Function.comp, τ, u_m] using hcomp.div_const 2
    have hsum : HasDerivAt (localCorner V m)
        (0 + (ω / 2) • (d_in_m + d_out_m) + (((2 * τ - 1) * ω) / 2) • (d_out_m - d_in_m)) θ := by
      dsimp [localCorner]
      exact ((hasDerivAt_const θ (plCurve V (m : ℝ))).add (hc1.smul_const (d_in_m + d_out_m))).add
        (hc2.smul_const (d_out_m - d_in_m))
    have hvec_eq :
        (0 : R3) + (ω / 2) • (d_in_m + d_out_m) + (((2 * τ - 1) * ω) / 2) • (d_out_m - d_in_m) =
          ω • ((1 - τ) • d_in_m + τ • d_out_m) := by
      apply PiLp.ext
      intro i
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [hvec_eq] at hsum

  have hDerivFloor : ∀ θ : ℝ,
      let m : ℤ := Int.floor (sOf θ + 1 / 2)
      let τ : ℝ := symmStep ((sOf θ - (m : ℝ) + ε) / (2 * ε))
      deriv (smoothCornerRound V ε) θ =
        ((V.length : ℝ) / (2 * Real.pi)) •
          ((1 - τ) • (plCurve V (m : ℝ) - plCurve V ((m : ℝ) - 1)) +
            τ • (plCurve V ((m : ℝ) + 1) - plCurve V (m : ℝ))) := by
    intro θ
    dsimp only
    set m : ℤ := Int.floor (sOf θ + 1 / 2)
    exact ((hLocalDeriv m θ).congr_of_eventuallyEq (hEvEqFloor V rfl θ)).deriv

  
  have hBaryExpand : ∀ (u σ : ℝ) (a b c : R3),
      b + (u / 2) • ((b - a) + (c - b)) + (σ / 2) • ((c - b) - (b - a)) =
        ((σ - u) / 2) • a + (1 - σ) • b + ((σ + u) / 2) • c := by
    intro u σ a b c
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hConj6 : ∀ (k : ℤ) (θ : ℝ),
      let n : ℕ := V.length
      let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
      s ∈ Set.Icc ((k : ℝ) - 1 + ε) ((k : ℝ) + 1 - ε) →
      let u_k : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (n : ℤ)).toNat
      let v_prev : R3 := V[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega))
      let v_curr : R3 := V[idx % n]'(Nat.mod_lt _ (by omega))
      let v_next : R3 := V[(idx + 1) % n]'(Nat.mod_lt _ (by omega))
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      let w_prev : R3 := W[(idx + n - 1) % n]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega))
      let w_curr : R3 := W[idx % n]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega))
      let w_next : R3 := W[(idx + 1) % n]'(by rw [hLenW]; exact Nat.mod_lt _ (by omega))
      smoothCornerRound V ε θ =
        v_curr + (u_k / 2) • (d_in + d_out) + (smoothAbs ε u_k / 2) • (d_out - d_in) ∧
      (∃ α ∈ Set.Icc (0 : ℝ) 1,
        deriv (smoothCornerRound V ε) θ =
          ((n : ℝ) / (2 * Real.pi)) • ((1 - α) • d_in + α • d_out) ∧
        (u_k ≤ -ε → α = 0) ∧
        (ε ≤ u_k → α = 1)) ∧
      smoothCornerRound W ε θ ∈ convexHull ℝ ({w_prev, w_curr, w_next} : Set R3) ∧
      (u_k ≤ -ε → smoothCornerRound W ε θ ∈ segment ℝ w_prev w_curr) ∧
      (ε ≤ u_k → smoothCornerRound W ε θ ∈ segment ℝ w_curr w_next) ∧
      (|u_k| ≤ 1 / 4 →
        smoothCornerRound W ε θ ∈ convexHull ℝ
          ({(3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_prev,
            w_curr,
            (3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_next} : Set R3)) := by
    intro k θ
    dsimp only
    intro hs
    set n : ℕ := V.length
    set s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
    have hs_eq : sOf θ = s := rfl
    have hs' : sOf θ ∈ Set.Icc ((k : ℝ) - 1 + ε) ((k : ℝ) + 1 - ε) := hs
    set u_k : ℝ := s - (k : ℝ)
    set idx : ℕ := (k % (n : ℤ)).toNat
    set v_prev : R3 := V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos)
    set v_curr : R3 := V[idx % n]'(Nat.mod_lt _ hn_pos)
    set v_next : R3 := V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos)
    set d_in : R3 := v_curr - v_prev
    set d_out : R3 := v_next - v_curr
    set w_prev : R3 := W[(idx + n - 1) % n]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos)
    set w_curr : R3 := W[idx % n]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos)
    set w_next : R3 := W[(idx + 1) % n]'(by rw [hLenW]; exact Nat.mod_lt _ hn_pos)
    obtain ⟨hVp0, hVp1, hVpPrev⟩ := hPlInt hLenV k
    obtain ⟨hWp0, hWp1, hWpPrev⟩ := hPlInt hLenW3 k
    have hWp0' : plCurve W (k : ℝ) = w_curr := by
      rw [hWp0]
      exact hGetEq _ _ (by rw [hLenW])
    have hWp1' : plCurve W ((k : ℝ) + 1) = w_next := by
      rw [hWp1]
      exact hGetEq _ _ (by rw [hLenW])
    have hWpPrev' : plCurve W ((k : ℝ) - 1) = w_prev := by
      rw [hWpPrev]
      exact hGetEq _ _ (by rw [hLenW])

    have h6a : smoothCornerRound V ε θ =
        v_curr + (u_k / 2) • (d_in + d_out) + (smoothAbs ε u_k / 2) • (d_out - d_in) := by
      rw [hWideEq V rfl k θ hs']
      dsimp only [localCorner]
      rw [hs_eq, hVpPrev, hVp0, hVp1]

    have hW_bary : smoothCornerRound W ε θ =
        ((smoothAbs ε u_k - u_k) / 2) • w_prev + (1 - smoothAbs ε u_k) • w_curr +
          ((smoothAbs ε u_k + u_k) / 2) • w_next := by
      rw [hWideEq W hLenW k θ hs']
      dsimp only [localCorner]
      rw [hs_eq, hWpPrev', hWp0', hWp1']
      exact hBaryExpand u_k (smoothAbs ε u_k) w_prev w_curr w_next

    refine ⟨h6a, ?_, ?_, ?_, ?_, ?_⟩
    · 
      let α : ℝ := symmStep ((u_k + ε) / (2 * ε))
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := hSymmIcc _
      have hα_neg : u_k ≤ -ε → α = 0 := by
        intro huk
        dsimp [α]
        apply hSymmZero
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hα_pos : ε ≤ u_k → α = 1 := by
        intro huk
        dsimp [α]
        apply hSymmOne
        exact (one_le_div (by positivity)).mpr (by linarith)
      refine ⟨α, hα_mem, ?_, hα_neg, hα_pos⟩
      rw [hDerivFloor θ]
      set m : ℤ := Int.floor (sOf θ + 1 / 2)
      have hm_lo : (m : ℝ) ≤ sOf θ + 1 / 2 := Int.floor_le (sOf θ + 1 / 2)
      have hm_hi : sOf θ + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (sOf θ + 1 / 2)
      rcases hFloorTri k θ hs' with hm | hm | hm
      · 
        have hm' : m = k - 1 := hm
        rw [hm']
        have hm_real : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
        have huk_le : u_k ≤ -ε := by
          have h1 : (m : ℝ) = (k : ℝ) - 1 := by rw [hm', hm_real]
          dsimp [u_k]
          rw [← hs_eq]
          linarith
        have hτ1 : symmStep ((sOf θ - ((k - 1 : ℤ) : ℝ) + ε) / (2 * ε)) = 1 := by
          apply hSymmOne
          rw [hm_real]
          exact (one_le_div (by positivity)).mpr (by linarith [hs'.1])
        have hc0 : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
        rw [hτ1, hα_neg huk_le, hc0, hm_real, hVp0, hVpPrev]
        simp [d_in, v_curr, v_prev, idx, n]
      · 
        have hm' : m = k := hm
        rw [hm', hs_eq, hVp0, hVpPrev, hVp1]
      · 
        have hm' : m = k + 1 := hm
        rw [hm']
        have hm_real : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have huk_ge : ε ≤ u_k := by
          have h1 : (m : ℝ) = (k : ℝ) + 1 := by rw [hm', hm_real]
          dsimp [u_k]
          rw [← hs_eq]
          linarith
        have hτ0 : symmStep ((sOf θ - ((k + 1 : ℤ) : ℝ) + ε) / (2 * ε)) = 0 := by
          apply hSymmZero
          rw [hm_real]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs'.2]) (by positivity)
        have hc0 : ((k + 1 : ℤ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        rw [hτ0, hα_pos huk_ge, hc0, hm_real, hVp1, hVp0]
        simp [d_out, v_next, v_curr, idx, n]
    · 
      set σ : ℝ := smoothAbs ε u_k
      have habs_uk : |u_k| ≤ 1 - ε :=
        abs_le.mpr ⟨by dsimp [u_k]; linarith [hs.1], by dsimp [u_k]; linarith [hs.2]⟩
      have hσ_lo : |u_k| ≤ σ := hAbsLower u_k
      have hσ_hi : σ ≤ 1 - ε := le_trans (hAbsMax u_k) (max_le habs_uk (by linarith))
      have huk_bounds := abs_le.mp hσ_lo
      let c : Fin 3 → ℝ := ![(σ - u_k) / 2, 1 - σ, (σ + u_k) / 2]
      let z : Fin 3 → R3 := ![w_prev, w_curr, w_next]
      apply mem_convexHull_of_exists_fintype c z
      · intro i
        fin_cases i <;> dsimp [c] <;> linarith
      · rw [Fin.sum_univ_three]
        dsimp [c]
        ring
      · intro i
        fin_cases i <;> simp [z]
      · rw [Fin.sum_univ_three]
        dsimp [c, z]
        exact hW_bary.symm
    · 
      intro huk
      have hσ : smoothAbs ε u_k = -u_k := hAbsNeg u_k huk
      have hW_seg : smoothCornerRound W ε θ = (-u_k) • w_prev + (1 + u_k) • w_curr := by
        rw [hW_bary, hσ]
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine ⟨-u_k, 1 + u_k, by linarith, by dsimp [u_k]; linarith [hs.1], by ring, hW_seg.symm⟩
    · 
      intro huk
      have hσ : smoothAbs ε u_k = u_k := hAbsPos u_k huk
      have hW_seg : smoothCornerRound W ε θ = (1 - u_k) • w_curr + u_k • w_next := by
        rw [hW_bary, hσ]
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine ⟨1 - u_k, u_k, by dsimp [u_k]; linarith [hs.2], by linarith, by ring, hW_seg.symm⟩
    · 
      intro huk_qtr
      set σ : ℝ := smoothAbs ε u_k
      have hσ_lo : |u_k| ≤ σ := hAbsLower u_k
      have hσ_qtr : σ ≤ 1 / 4 := le_trans (hAbsMax u_k) (max_le huk_qtr hEpsLe)
      have huk_bounds := abs_le.mp hσ_lo
      let μ : Fin 3 → ℝ := ![2 * (σ - u_k), 1 - 4 * σ, 2 * (σ + u_k)]
      let P : Fin 3 → R3 := ![(3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_prev,
                               w_curr,
                               (3 / 4 : ℝ) • w_curr + (1 / 4 : ℝ) • w_next]
      apply mem_convexHull_of_exists_fintype μ P
      · intro i
        fin_cases i <;> dsimp [μ] <;> linarith
      · rw [Fin.sum_univ_three]
        dsimp [μ]
        ring
      · intro i
        fin_cases i <;> simp [P]
      · rw [Fin.sum_univ_three, hW_bary]
        dsimp [μ, P]
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring

  
  have hMemTruncSeg : ∀ (j : Fin V.length) (t : ℝ),
      ε ≤ t → t ≤ 1 - ε →
      (1 - t) • V[j.val]'j.isLt + t • V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) ∈
        truncSeg V ε j := by
    intro j t ht_lo ht_hi
    unfold truncSeg
    have hA : plCurve V ((j.val : ℝ) + ε) =
        (1 - ε) • V[j.val]'j.isLt + ε • V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) :=
      hPlEdge hLenV j.val j.isLt ε (le_of_lt hEpsPos) (by linarith)
    have hB : plCurve V ((j.val : ℝ) + 1 - ε) =
        ε • V[j.val]'j.isLt + (1 - ε) • V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) := by
      have harg : (j.val : ℝ) + 1 - ε = (j.val : ℝ) + (1 - ε) := by ring
      have h1sub : 1 - (1 - ε) = ε := by ring
      rw [harg, hPlEdge hLenV j.val j.isLt (1 - ε) (by linarith) (by linarith), h1sub]
    have hdenom_pos : 0 < 1 - 2 * ε := by linarith
    have hdenom_ne : 1 - 2 * ε ≠ 0 := ne_of_gt hdenom_pos
    let τ : ℝ := (t - ε) / (1 - 2 * ε)
    have hτ0 : 0 ≤ τ := div_nonneg (by linarith) (le_of_lt hdenom_pos)
    have h1τ : 1 - τ = ((1 - ε) - t) / (1 - 2 * ε) := by
      dsimp [τ]
      rw [one_sub_div hdenom_ne]
      congr 1
      ring
    have h1τ0 : 0 ≤ 1 - τ := by
      rw [h1τ]
      exact div_nonneg (by linarith) (le_of_lt hdenom_pos)
    have hc_j : (1 - τ) * (1 - ε) + τ * ε = 1 - t := by
      rw [h1τ]
      dsimp [τ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdenom_ne]
      ring
    have hc_next : (1 - τ) * ε + τ * (1 - ε) = t := by
      rw [h1τ]
      dsimp [τ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdenom_ne]
      ring
    refine ⟨1 - τ, τ, h1τ0, hτ0, by ring, ?_⟩
    rw [hA, hB]
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (V[j.val]'j.isLt) i * hc_j +
      (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) i * hc_next

  have hConj7 : ∀ θ : ℝ,
      let n : ℕ := V.length
      let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : Fin n := ⟨(k % (n : ℤ)).toNat % n, Nat.mod_lt _ (by omega)⟩
      (|u| ≤ ε → smoothCornerRound V ε θ ∈ cornerTri V ε idx) ∧
      (ε ≤ u → smoothCornerRound V ε θ ∈ truncSeg V ε idx) ∧
      (u ≤ -ε →
        smoothCornerRound V ε θ ∈
          truncSeg V ε ⟨(idx.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro θ
    dsimp only
    set n : ℕ := V.length
    set s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
    set k : ℤ := Int.floor (s + 1 / 2)
    set u : ℝ := s - (k : ℝ)
    set idx_raw : ℕ := (k % (n : ℤ)).toNat
    let idx : Fin n := ⟨idx_raw % n, Nat.mod_lt _ hn_pos⟩
    have hmod_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_int_pos)
    have hmod_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_int_pos
    have hraw_lt : idx_raw < n := by
      have h1 : (idx_raw : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      exact_mod_cast (h1.trans_lt hmod_lt)
    have hidx_val : idx.val = idx_raw := Nat.mod_eq_of_lt hraw_lt
    have hk_lo : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hk_hi : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp [u]; linarith
    have hu_hi : u < 1 / 2 := by dsimp [u]; linarith
    set σ : ℝ := smoothAbs ε u
    have hV_bary : smoothCornerRound V ε θ =
        ((σ - u) / 2) • V[(idx.val + n - 1) % n]'(Nat.mod_lt _ hn_pos) +
          (1 - σ) • V[idx.val]'idx.isLt +
          ((σ + u) / 2) • V[(idx.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      rw [hSCR_len hn_pos V rfl ε θ]
      have hp : V[(idx_raw + n - 1) % n]'(Nat.mod_lt _ hn_pos) =
          V[(idx.val + n - 1) % n]'(Nat.mod_lt _ hn_pos) :=
        hGetEq _ _ (by rw [hidx_val])
      have hc : V[idx_raw % n]'(Nat.mod_lt _ hn_pos) = V[idx.val]'idx.isLt :=
        hGetEq _ _ (by rw [hidx_val, Nat.mod_eq_of_lt hraw_lt])
      have hn1 : V[(idx_raw + 1) % n]'(Nat.mod_lt _ hn_pos) =
          V[(idx.val + 1) % n]'(Nat.mod_lt _ hn_pos) :=
        hGetEq _ _ (by rw [hidx_val])
      rw [hp, hc, hn1]
      exact hBaryExpand u σ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · 
      intro hu_abs
      unfold cornerTri
      have hσ_lo : |u| ≤ σ := hAbsLower u
      have hσ_hi : σ ≤ ε := hAbsUpper u hu_abs
      have hu_bds := abs_le.mp hσ_lo
      let w : Fin 3 → ℝ := ![(σ - u) / (2 * ε), 1 - σ / ε, (σ + u) / (2 * ε)]
      let z : Fin 3 → R3 := ![plCurve V ((idx.val : ℝ) - ε),
                              V[idx.val]'idx.isLt,
                              plCurve V ((idx.val : ℝ) + ε)]
      apply mem_convexHull_of_exists_fintype w z
      · intro i
        fin_cases i
        · dsimp [w]
          exact div_nonneg (by linarith) (by positivity)
        · dsimp [w]
          have hle1 : σ / ε ≤ 1 := (div_le_one hEpsPos).mpr hσ_hi
          linarith
        · dsimp [w]
          exact div_nonneg (by linarith) (by positivity)
      · rw [Fin.sum_univ_three]
        dsimp [w]
        field_simp
        ring
      · intro i
        fin_cases i <;> simp [z, idx, n]
      · rw [Fin.sum_univ_three, hV_bary]
        dsimp [w, z]
        rw [hPlMinusEps idx, hPlPlusEps idx]
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
    · 
      intro hu_ge
      have hσ : σ = u := hAbsPos u hu_ge
      have hV_lin : smoothCornerRound V ε θ =
          (1 - u) • V[idx.val]'idx.isLt +
            u • V[(idx.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [hV_bary, hσ]
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hV_lin]
      exact hMemTruncSeg idx u hu_ge (by linarith)
    · 
      intro hu_le
      let j : Fin n := ⟨(idx.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
      have hj_succ : (j.val + 1) % n = idx.val := by
        dsimp [j]
        by_cases h0 : idx.val = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
              Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        · have hadd : idx.val + n - 1 = (idx.val - 1) + n := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : idx.val - 1 < n),
              Nat.sub_add_cancel (by omega : 1 ≤ idx.val), Nat.mod_eq_of_lt idx.isLt]
      have hσ : σ = -u := hAbsNeg u hu_le
      let t : ℝ := 1 + u
      have hV_lin : smoothCornerRound V ε θ =
          (1 - t) • V[j.val]'j.isLt + t • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [hV_bary, hσ, hGetEq (Nat.mod_lt _ hn_pos) idx.isLt hj_succ]
        dsimp [j, t]
        apply PiLp.ext
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hV_lin]
      exact hMemTruncSeg j t (by dsimp [t]; linarith) (by dsimp [t]; linarith)

  
  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7⟩


theorem blue_miter_planar_swept_simplicity_and_valid_radius : (∀ u ∈ Set.Icc (0 : ℝ) (5 / 16384),
      let V_flat_u := (miterOffsetVerts u).map (fun v => BraidClosure.mkR3 (v 0) (v 1) 0)
      IsSimplePoly V_flat_u ∧
      ValidRoundingRadius V_flat_u (1 / 65536 : ℝ) ∧
      IsSimplePoly (miterOffsetVerts u) ∧
      ValidRoundingRadius (miterOffsetVerts u) (1 / 65536 : ℝ)) ∧
    (∀ u₁ ∈ Set.Icc (0 : ℝ) (5 / 16384), ∀ u₂ ∈ Set.Icc (0 : ℝ) (5 / 16384),
      (∀ (i : Fin (miterOffsetVerts u₁).length) (j : Fin (miterOffsetVerts u₂).length),
        i.val ≠ j.val →
        Disjoint (cornerTri (miterOffsetVerts u₁) (1 / 65536 : ℝ) i)
                 (cornerTri (miterOffsetVerts u₂) (1 / 65536 : ℝ) j)) ∧
      (∀ (k : Fin (miterOffsetVerts u₁).length) (j : Fin (miterOffsetVerts u₂).length),
        j.val ≠ k.val →
        (j.val + 1) % 28 ≠ k.val →
        Disjoint (cornerTri (miterOffsetVerts u₁) (1 / 65536 : ℝ) k)
                 (truncSeg (miterOffsetVerts u₂) (1 / 65536 : ℝ) j)) ∧
      (∀ (i : Fin (miterOffsetVerts u₁).length) (j : Fin (miterOffsetVerts u₂).length),
        i.val ≠ j.val →
        (i.val + 1) % 28 ≠ j.val →
        (j.val + 1) % 28 ≠ i.val →
        Disjoint (truncSeg (miterOffsetVerts u₁) (1 / 65536 : ℝ) i)
                 (truncSeg (miterOffsetVerts u₂) (1 / 65536 : ℝ) j))) :=
by
  have hCert : bmpsCheckAll = true := by decide
  have hCertUnp := hCert
  unfold bmpsCheckAll at hCertUnp
  dsimp only at hCertUnp
  simp only [Bool.and_eq_true] at hCertUnp
  rcases hCertUnp with ⟨⟨⟨hCertCC, hCertCE⟩, hCertEE⟩, hCertFwd⟩
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  let lin2 : (ℤ × ℤ) → R3 → ℝ := fun w x => (w.1 : ℝ) * x 0 + (w.2 : ℝ) * x 1
  have hLin2_linear : ∀ w : ℤ × ℤ, IsLinearMap ℝ (lin2 w) := by
    intro w
    refine ⟨?_, ?_⟩
    · intro x y
      dsimp only [lin2]
      simp only [PiLp.add_apply]
      ring
    · intro c x
      dsimp only [lin2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  have hLin2_comb : ∀ (w : ℤ × ℤ) (a b : ℝ) (x y : R3),
      lin2 w (a • x + b • y) = a * lin2 w x + b * lin2 w y := by
    intro w a b x y
    dsimp only [lin2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  let IsSweptXYPoly : List R3 → Prop := fun L =>
    L.length = 28 ∧
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∀ (r : ℕ) (hr : r < L.length),
      (L[r]'hr) 0 =
        ((1 - lam) * ((bmpsQ0.getD r (0, 0)).1 : ℝ) +
          lam * ((bmpsQ1.getD r (0, 0)).1 : ℝ)) / 16384 ∧
      (L[r]'hr) 1 =
        ((1 - lam) * ((bmpsQ0.getD r (0, 0)).2 : ℝ) +
          lam * ((bmpsQ1.getD r (0, 0)).2 : ℝ)) / 16384
  have hLenQ : frame10BlueVtQ4096.length = 28 := by decide
  have hLenM5 : blueMiterInt5.length = 28 := by decide
  have hLenB : frame10BlueVtVerts.length = 28 := by simp [frame10BlueVtVerts, hLenQ]
  have hLenM : blueMiterVecs.length = 28 := by simp [blueMiterVecs, hLenM5]
  have hLenQ0 : bmpsQ0.length = 28 := by simp [bmpsQ0, hLenQ]
  have hLenQ1 : bmpsQ1.length = 28 := by simp [bmpsQ1, List.length_zipWith, hLenQ, hLenM5]
  have hLenU : ∀ u : ℝ, (miterOffsetVerts u).length = 28 := by
    intro u
    simp [miterOffsetVerts, List.length_zipWith, hLenB, hLenM]
  have hSwept_miter : ∀ u ∈ Set.Icc (0 : ℝ) (5 / 16384), IsSweptXYPoly (miterOffsetVerts u) := by
    intro u hu
    refine ⟨hLenU u, (16384 / 5 : ℝ) * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    intro r hr
    have hrQ : r < frame10BlueVtQ4096.length := by rw [hLenU u] at hr; omega
    have hrM5 : r < blueMiterInt5.length := by rw [hLenU u] at hr; omega
    have hrQ0 : r < bmpsQ0.length := by rw [hLenU u] at hr; omega
    have hrQ1 : r < bmpsQ1.length := by rw [hLenU u] at hr; omega
    have hGet0 : bmpsQ0.getD r (0, 0) =
        (4 * (frame10BlueVtQ4096[r]'hrQ).1, 4 * (frame10BlueVtQ4096[r]'hrQ).2.1) := by
      rw [List.getD_eq_getElem _ _ hrQ0]
      simp [bmpsQ0]
    have hGet1 : bmpsQ1.getD r (0, 0) =
        (4 * (frame10BlueVtQ4096[r]'hrQ).1 + (blueMiterInt5[r]'hrM5).1,
         4 * (frame10BlueVtQ4096[r]'hrQ).2.1 + (blueMiterInt5[r]'hrM5).2.1) := by
      rw [List.getD_eq_getElem _ _ hrQ1]
      simp [bmpsQ1]
    have hVert : (miterOffsetVerts u)[r]'hr =
        q4096ToR3 (frame10BlueVtQ4096[r]'hrQ) +
          u • ((1 / 5 : ℝ) • z3ToR3 (blueMiterInt5[r]'hrM5)) := by
      simp [miterOffsetVerts, frame10BlueVtVerts, blueMiterVecs]
    rw [hVert, hGet0, hGet1]
    constructor
    · simp only [q4096ToR3, z3ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0]
      push_cast
      ring
    · simp only [q4096ToR3, z3ToR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1]
      push_cast
      ring
  have hSwept_flat : ∀ (L : List R3), IsSweptXYPoly L →
      IsSweptXYPoly (L.map (fun v => BraidClosure.mkR3 (v 0) (v 1) 0)) := by
    intro L ⟨hLen, lam, hlam, hCoord⟩
    refine ⟨by simp [hLen], lam, hlam, ?_⟩
    intro r hr
    have hrL : r < L.length := by simpa using hr
    simp only [List.getElem_map, hMkR3_0, hMkR3_1]
    exact hCoord r hrL
  have hLin2_vert : ∀ (L : List R3) (lam : ℝ),
      L.length = 28 →
      (∀ (r : ℕ) (hr : r < L.length),
        (L[r]'hr) 0 =
          ((1 - lam) * ((bmpsQ0.getD r (0, 0)).1 : ℝ) +
            lam * ((bmpsQ1.getD r (0, 0)).1 : ℝ)) / 16384 ∧
        (L[r]'hr) 1 =
          ((1 - lam) * ((bmpsQ0.getD r (0, 0)).2 : ℝ) +
            lam * ((bmpsQ1.getD r (0, 0)).2 : ℝ)) / 16384) →
      ∀ (r : ℕ) (hr : r < L.length) (w : ℤ × ℤ),
        lin2 w (L[r]'hr) =
          ((1 - lam) * (bmpsDot w (bmpsQ0.getD r (0, 0)) : ℝ) +
            lam * (bmpsDot w (bmpsQ1.getD r (0, 0)) : ℝ)) / 16384 := by
    intro L lam _ hCoord r hr w
    rcases hCoord r hr with ⟨hc0, hc1⟩
    dsimp only [lin2, bmpsDot]
    rw [hc0, hc1]
    push_cast
    ring
  have hGetEq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl
  have hPlPer : ∀ (L : List R3), L.length = 28 →
      ∀ (x : ℝ) (q : ℤ), plCurve L (x + (q : ℝ) * 28) = plCurve L x := by
    intro L hLen x q
    have hNe : L.length ≠ 0 := by omega
    have hLenR : (L.length : ℝ) = 28 := by exact_mod_cast hLen
    unfold plCurve
    simp only [hNe, ↓reduceDIte, hLenR]
    have hDiv : (x + (q : ℝ) * 28) / 28 = x / 28 + (q : ℝ) := by ring
    have hFl : Int.floor ((x + (q : ℝ) * 28) / 28) = Int.floor (x / 28) + q := by
      rw [hDiv, Int.floor_add_intCast]
    have hsEq : x + (q : ℝ) * 28 - 28 * (Int.floor ((x + (q : ℝ) * 28) / 28) : ℝ) =
        x - 28 * (Int.floor (x / 28) : ℝ) := by
      rw [hFl]
      push_cast
      ring
    simp only [hsEq]
  have hPlEdge : ∀ (L : List R3) (hLen : L.length = 28) (m : ℕ) (hm : m < 28) (δ : ℝ),
      0 ≤ δ → δ < 1 →
      plCurve L ((m : ℝ) + δ) =
        (1 - δ) • (L[m]'(by omega)) + δ • (L[(m + 1) % 28]'(by omega)) := by
    intro L hLen m hm δ hδ0 hδ1
    have hNe : L.length ≠ 0 := by omega
    have hLenR : (L.length : ℝ) = 28 := by exact_mod_cast hLen
    have hmR_lo : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmR_hi : (m : ℝ) ≤ 27 := by exact_mod_cast (show m ≤ 27 by omega)
    have hFlDiv : Int.floor (((m : ℝ) + δ) / 28) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      constructor <;> linarith
    have hsEq : (m : ℝ) + δ - 28 * (Int.floor (((m : ℝ) + δ) / 28) : ℝ) = (m : ℝ) + δ := by
      rw [hFlDiv]
      norm_num
    have hFlS : Int.floor ((m : ℝ) + δ) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold plCurve
    simp only [hNe, ↓reduceDIte, hLenR, hsEq, hFlS, Int.toNat_natCast, add_sub_cancel_left]
    have h0 : L[m % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe)) = L[m]'(by omega) :=
      hGetEq L _ _ _ _ (by rw [hLen]; exact Nat.mod_eq_of_lt hm)
    have h1 : L[(m + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hNe)) =
        L[(m + 1) % 28]'(by omega) :=
      hGetEq L _ _ _ _ (by rw [hLen])
    rw [h0, h1]
  have hPlMinusEps : ∀ (L : List R3) (hLen : L.length = 28) (k : ℕ) (hk : k < 28),
      plCurve L ((k : ℝ) - (1 / 65536 : ℝ)) =
        (65535 / 65536 : ℝ) • (L[k]'(by omega)) +
          (1 / 65536 : ℝ) • (L[(k + 27) % 28]'(by omega)) := by
    intro L hLen k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hArg : ((0 : ℕ) : ℝ) - (1 / 65536 : ℝ) =
          (((27 : ℕ) : ℝ) + (65535 / 65536 : ℝ)) + ((-1 : ℤ) : ℝ) * 28 := by norm_num
      rw [hArg, hPlPer L hLen _ (-1),
        hPlEdge L hLen 27 (by omega) (65535 / 65536) (by norm_num) (by norm_num)]
      have hSub : (1 : ℝ) - 65535 / 65536 = 1 / 65536 := by norm_num
      have hIdx0 : L[(27 + 1) % 28]'(by omega) = L[0]'(by omega) :=
        hGetEq L _ _ _ _ (by omega)
      have hIdx27 : L[27]'(by omega) = L[(0 + 27) % 28]'(by omega) :=
        hGetEq L _ _ _ _ (by omega)
      rw [hSub, hIdx0, hIdx27]
      abel
    · have hk1 : 1 ≤ k := by omega
      have hArg : (k : ℝ) - (1 / 65536 : ℝ) = ((k - 1 : ℕ) : ℝ) + (65535 / 65536 : ℝ) := by
        rw [Nat.cast_sub hk1]
        norm_num
        ring
      rw [hArg, hPlEdge L hLen (k - 1) (by omega) (65535 / 65536) (by norm_num) (by norm_num)]
      have hSub : (1 : ℝ) - 65535 / 65536 = 1 / 65536 := by norm_num
      have hIdxK : L[(k - 1 + 1) % 28]'(by omega) = L[k]'(by omega) :=
        hGetEq L _ _ _ _ (by omega)
      have hIdxPrev : L[k - 1]'(by omega) = L[(k + 27) % 28]'(by omega) :=
        hGetEq L _ _ _ _ (by omega)
      rw [hSub, hIdxK, hIdxPrev]
      abel
  have hMemSeg : ∀ (a b : R3) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      (1 - δ) • a + δ • b ∈ segment ℝ a b := by
    intro a b δ h0 h1
    exact ⟨1 - δ, δ, by linarith, h0, by ring, rfl⟩
  have hTrunc_sub_seg : ∀ (L : List R3) (hLen : L.length = 28) (j : Fin L.length),
      truncSeg L (1 / 65536 : ℝ) j ⊆
        segment ℝ (L[j.val]'j.isLt) (L[(j.val + 1) % 28]'(by omega)) := by
    intro L hLen j
    have hj28 : j.val < 28 := by omega
    unfold truncSeg
    apply (convex_segment _ _).segment_subset
    · rw [hPlEdge L hLen j.val hj28 (1 / 65536) (by norm_num) (by norm_num)]
      exact hMemSeg _ _ (1 / 65536) (by norm_num) (by norm_num)
    · have hArg : (j.val : ℝ) + 1 - (1 / 65536 : ℝ) = (j.val : ℝ) + (65535 / 65536 : ℝ) := by
        ring
      rw [hArg, hPlEdge L hLen j.val hj28 (65535 / 65536) (by norm_num) (by norm_num)]
      exact hMemSeg _ _ (65535 / 65536) (by norm_num) (by norm_num)
  let PlanarGen30 : List (ℤ × ℤ) → Set R3 → Prop := fun S X =>
    ∀ (w : ℤ × ℤ) (m : ℤ),
      ((∀ p ∈ S, bmpsDot w p ≤ m) → ∀ x ∈ X, lin2 w x ≤ (m : ℝ) / 1073741824) ∧
      ((∀ p ∈ S, m < bmpsDot w p) → ∀ x ∈ X, (m : ℝ) / 1073741824 < lin2 w x)
  have hPtGen : ∀ (S : List (ℤ × ℤ)) (P₀ P₁ : ℤ × ℤ) (lam : ℝ) (y : R3),
      P₀ ∈ S → P₁ ∈ S → lam ∈ Set.Icc (0 : ℝ) 1 →
      (∀ w : ℤ × ℤ,
        lin2 w y = ((1 - lam) * (bmpsDot w P₀ : ℝ) + lam * (bmpsDot w P₁ : ℝ)) / 1073741824) →
      PlanarGen30 S {y} := by
    intro S P₀ P₁ lam y hP₀ hP₁ hlam hEval w m
    constructor
    · intro hLe x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have h0R : (bmpsDot w P₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hLe P₀ hP₀
      have h1R : (bmpsDot w P₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hLe P₁ hP₁
      rw [hEval w]
      nlinarith [hlam.1, hlam.2]
    · intro hGt x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have h0Z : m + 1 ≤ bmpsDot w P₀ := by have := hGt P₀ hP₀; omega
      have h1Z : m + 1 ≤ bmpsDot w P₁ := by have := hGt P₁ hP₁; omega
      have h0R : (m : ℝ) + 1 ≤ (bmpsDot w P₀ : ℝ) := by exact_mod_cast h0Z
      have h1R : (m : ℝ) + 1 ≤ (bmpsDot w P₁ : ℝ) := by exact_mod_cast h1Z
      rw [hEval w]
      nlinarith [hlam.1, hlam.2]
  have hSegGen : ∀ (S : List (ℤ × ℤ)) (a b : R3),
      PlanarGen30 S {a} → PlanarGen30 S {b} → PlanarGen30 S (segment ℝ a b) := by
    intro S a b ha hb w m
    constructor
    · intro hLe
      have hConv : Convex ℝ {x : R3 | lin2 w x ≤ (m : ℝ) / 1073741824} :=
        convex_halfSpace_le (hLin2_linear w) ((m : ℝ) / 1073741824)
      exact hConv.segment_subset ((ha w m).1 hLe a rfl) ((hb w m).1 hLe b rfl)
    · intro hGt
      have hConv : Convex ℝ {x : R3 | (m : ℝ) / 1073741824 < lin2 w x} :=
        convex_halfSpace_gt (hLin2_linear w) ((m : ℝ) / 1073741824)
      exact hConv.segment_subset ((ha w m).2 hGt a rfl) ((hb w m).2 hGt b rfl)
  have hHull3Gen : ∀ (S : List (ℤ × ℤ)) (a b c : R3),
      PlanarGen30 S {a} → PlanarGen30 S {b} → PlanarGen30 S {c} →
      PlanarGen30 S (convexHull ℝ ({a, b, c} : Set R3)) := by
    intro S a b c ha hb hc w m
    constructor
    · intro hLe
      have hConv : Convex ℝ {x : R3 | lin2 w x ≤ (m : ℝ) / 1073741824} :=
        convex_halfSpace_le (hLin2_linear w) ((m : ℝ) / 1073741824)
      apply convexHull_min _ hConv
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact (ha w m).1 hLe _ rfl
      · exact (hb w m).1 hLe _ rfl
      · exact (hc w m).1 hLe _ rfl
    · intro hGt
      have hConv : Convex ℝ {x : R3 | (m : ℝ) / 1073741824 < lin2 w x} :=
        convex_halfSpace_gt (hLin2_linear w) ((m : ℝ) / 1073741824)
      apply convexHull_min _ hConv
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact (ha w m).2 hGt _ rfl
      · exact (hb w m).2 hGt _ rfl
      · exact (hc w m).2 hGt _ rfl
  have hEdgeGen : ∀ (L : List R3) (hL : IsSweptXYPoly L) (i : Fin L.length),
      PlanarGen30 (bmpsSweptEdgePts i.val)
        (segment ℝ (L[i.val]'i.isLt) (L[(i.val + 1) % 28]'(by have := hL.1; omega))) := by
    intro L hL i
    rcases hL with ⟨hLen, lam, hlam, hCoord⟩
    apply hSegGen
    · apply hPtGen _
        (bmpsScale 65536 (bmpsQ0.getD i.val (0, 0)))
        (bmpsScale 65536 (bmpsQ1.getD i.val (0, 0)))
        lam _ (by simp [bmpsSweptEdgePts]) (by simp [bmpsSweptEdgePts]) hlam
      intro w
      rw [hLin2_vert L lam hLen hCoord i.val i.isLt w]
      dsimp only [bmpsScale, bmpsDot]
      push_cast
      ring
    · apply hPtGen _
        (bmpsScale 65536 (bmpsQ0.getD ((i.val + 1) % 28) (0, 0)))
        (bmpsScale 65536 (bmpsQ1.getD ((i.val + 1) % 28) (0, 0)))
        lam _ (by simp [bmpsSweptEdgePts]) (by simp [bmpsSweptEdgePts]) hlam
      intro w
      rw [hLin2_vert L lam hLen hCoord ((i.val + 1) % 28) (by omega) w]
      dsimp only [bmpsScale, bmpsDot]
      push_cast
      ring
  have hCornerGen : ∀ (L : List R3) (hL : IsSweptXYPoly L) (k : Fin L.length),
      PlanarGen30 (bmpsSweptCornerPts k.val) (cornerTri L (1 / 65536 : ℝ) k) := by
    intro L hL k
    rcases hL with ⟨hLen, lam, hlam, hCoord⟩
    have hk28 : k.val < 28 := by omega
    unfold cornerTri
    rw [hPlMinusEps L hLen k.val hk28,
        hPlEdge L hLen k.val hk28 (1 / 65536) (by norm_num) (by norm_num)]
    have hSub : (1 : ℝ) - 1 / 65536 = 65535 / 65536 := by norm_num
    rw [hSub]
    apply hHull3Gen
    · apply hPtGen _
        (bmpsAdd (bmpsScale 65535 (bmpsQ0.getD k.val (0, 0))) (bmpsQ0.getD ((k.val + 27) % 28) (0, 0)))
        (bmpsAdd (bmpsScale 65535 (bmpsQ1.getD k.val (0, 0))) (bmpsQ1.getD ((k.val + 27) % 28) (0, 0)))
        lam _ (by simp [bmpsSweptCornerPts]) (by simp [bmpsSweptCornerPts]) hlam
      intro w
      rw [hLin2_comb, hLin2_vert L lam hLen hCoord k.val (by omega) w,
          hLin2_vert L lam hLen hCoord ((k.val + 27) % 28) (by omega) w]
      dsimp only [bmpsAdd, bmpsScale, bmpsDot]
      push_cast
      ring
    · apply hPtGen _
        (bmpsScale 65536 (bmpsQ0.getD k.val (0, 0)))
        (bmpsScale 65536 (bmpsQ1.getD k.val (0, 0)))
        lam _ (by simp [bmpsSweptCornerPts]) (by simp [bmpsSweptCornerPts]) hlam
      intro w
      rw [hLin2_vert L lam hLen hCoord k.val k.isLt w]
      dsimp only [bmpsScale, bmpsDot]
      push_cast
      ring
    · apply hPtGen _
        (bmpsAdd (bmpsScale 65535 (bmpsQ0.getD k.val (0, 0))) (bmpsQ0.getD ((k.val + 1) % 28) (0, 0)))
        (bmpsAdd (bmpsScale 65535 (bmpsQ1.getD k.val (0, 0))) (bmpsQ1.getD ((k.val + 1) % 28) (0, 0)))
        lam _ (by simp [bmpsSweptCornerPts]) (by simp [bmpsSweptCornerPts]) hlam
      intro w
      rw [hLin2_comb, hLin2_vert L lam hLen hCoord k.val (by omega) w,
          hLin2_vert L lam hLen hCoord ((k.val + 1) % 28) (by omega) w]
      dsimp only [bmpsAdd, bmpsScale, bmpsDot]
      push_cast
      ring
  have hFoldrMax_init : ∀ (zs : List ℤ) (init : ℤ), init ≤ zs.foldr max init := by
    intro zs init
    induction zs with
    | nil => exact le_rfl
    | cons z rest ih => exact le_trans ih (le_max_right z _)
  have hFoldrMax_mem : ∀ (zs : List ℤ) (init z : ℤ), z ∈ zs → z ≤ zs.foldr max init := by
    intro zs init z hz
    induction zs with
    | nil => cases hz
    | cons a rest ih =>
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · exact le_max_left z _
        · exact le_trans (ih hmem) (le_max_right a _)
  have hSepOneDir : ∀ (w : ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ)) (X₁ X₂ : Set R3),
      PlanarGen30 S₁ X₁ → PlanarGen30 S₂ X₂ →
      bmpsSepOneDir w S₁ S₂ = true → Disjoint X₁ X₂ := by
    intro w S₁ S₂ X₁ X₂ hG₁ hG₂ hSep
    rcases S₁ with _ | ⟨p₀, ps⟩
    · simp [bmpsSepOneDir] at hSep
    · dsimp only [bmpsSepOneDir] at hSep
      set m : ℤ := (ps.map (bmpsDot w)).foldr max (bmpsDot w p₀)
      have hAll₁ : ∀ p ∈ (p₀ :: ps), bmpsDot w p ≤ m := by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hps
        · exact hFoldrMax_init _ _
        · exact hFoldrMax_mem _ _ _ (List.mem_map.mpr ⟨p, hps, rfl⟩)
      have hAll₂ : ∀ q ∈ S₂, m < bmpsDot w q := by
        intro q hq
        exact of_decide_eq_true (List.all_eq_true.mp hSep q hq)
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (hG₁ w m).1 hAll₁ x hx₁
      have h2 := (hG₂ w m).2 hAll₂ x hx₂
      linarith
  have hSepGen : ∀ (S₁ S₂ : List (ℤ × ℤ)) (X₁ X₂ : Set R3),
      PlanarGen30 S₁ X₁ → PlanarGen30 S₂ X₂ →
      bmpsSepByBank bmpsBankSep S₁ S₂ = true → Disjoint X₁ X₂ := by
    intro S₁ S₂ X₁ X₂ hG₁ hG₂ hBank
    unfold bmpsSepByBank at hBank
    rcases List.any_eq_true.mp hBank with ⟨w, _, hw⟩
    rcases Bool.or_eq_true_iff.mp hw with h12 | h21
    · exact hSepOneDir w S₁ S₂ X₁ X₂ hG₁ hG₂ h12
    · exact (hSepOneDir w S₂ S₁ X₂ X₁ hG₂ hG₁ h21).symm
  have hDisjCC_lt : ∀ (L₁ L₂ : List R3) (hL₁ : IsSweptXYPoly L₁) (hL₂ : IsSweptXYPoly L₂)
      (i : Fin L₁.length) (j : Fin L₂.length),
      i.val < j.val →
      Disjoint (cornerTri L₁ (1 / 65536 : ℝ) i) (cornerTri L₂ (1 / 65536 : ℝ) j) := by
    intro L₁ L₂ hL₁ hL₂ i j hij
    have hi28 : i.val < 28 := by have := hL₁.1; omega
    have hj28 : j.val < 28 := by have := hL₂.1; omega
    have hci := List.all_eq_true.mp hCertCC (i.val, bmpsSweptCornerPts i.val)
      (List.mem_map.mpr ⟨i.val, List.mem_range.mpr hi28, rfl⟩)
    have hcj := List.all_eq_true.mp hci (j.val, bmpsSweptCornerPts j.val)
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj28, rfl⟩)
    simp only [hij, decide_true, Bool.not_true, Bool.false_or] at hcj
    exact hSepGen _ _ _ _ (hCornerGen L₁ hL₁ i) (hCornerGen L₂ hL₂ j) hcj
  have hDisjCC : ∀ (L₁ L₂ : List R3) (hL₁ : IsSweptXYPoly L₁) (hL₂ : IsSweptXYPoly L₂)
      (i : Fin L₁.length) (j : Fin L₂.length),
      i.val ≠ j.val →
      Disjoint (cornerTri L₁ (1 / 65536 : ℝ) i) (cornerTri L₂ (1 / 65536 : ℝ) j) := by
    intro L₁ L₂ hL₁ hL₂ i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hDisjCC_lt L₁ L₂ hL₁ hL₂ i j hlt
    · exact absurd heq hij
    · exact (hDisjCC_lt L₂ L₁ hL₂ hL₁ j i hgt).symm
  have hDisjCT : ∀ (L₁ L₂ : List R3) (hL₁ : IsSweptXYPoly L₁) (hL₂ : IsSweptXYPoly L₂)
      (k : Fin L₁.length) (j : Fin L₂.length),
      j.val ≠ k.val → (j.val + 1) % 28 ≠ k.val →
      Disjoint (cornerTri L₁ (1 / 65536 : ℝ) k) (truncSeg L₂ (1 / 65536 : ℝ) j) := by
    intro L₁ L₂ hL₁ hL₂ k j hjk hjk1
    have hk28 : k.val < 28 := by have := hL₁.1; omega
    have hj28 : j.val < 28 := by have := hL₂.1; omega
    have hck := List.all_eq_true.mp hCertCE (k.val, bmpsSweptCornerPts k.val)
      (List.mem_map.mpr ⟨k.val, List.mem_range.mpr hk28, rfl⟩)
    have hej := List.all_eq_true.mp hck (j.val, bmpsSweptEdgePts j.val)
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj28, rfl⟩)
    have hb1 : (j.val == k.val) = false := beq_false_of_ne hjk
    have hb2 : ((j.val + 1) % 28 == k.val) = false := beq_false_of_ne hjk1
    dsimp only at hej
    rw [hb1, hb2] at hej
    simp only [Bool.false_or] at hej
    exact Disjoint.mono_right (hTrunc_sub_seg L₂ hL₂.1 j)
      (hSepGen _ _ _ _ (hCornerGen L₁ hL₁ k) (hEdgeGen L₂ hL₂ j) hej)
  have hDisjEE_lt : ∀ (L₁ L₂ : List R3) (hL₁ : IsSweptXYPoly L₁) (hL₂ : IsSweptXYPoly L₂)
      (i : Fin L₁.length) (j : Fin L₂.length),
      i.val < j.val → (i.val + 1) % 28 ≠ j.val → (j.val + 1) % 28 ≠ i.val →
      Disjoint
        (segment ℝ (L₁[i.val]'i.isLt) (L₁[(i.val + 1) % 28]'(by have := hL₁.1; omega)))
        (segment ℝ (L₂[j.val]'j.isLt) (L₂[(j.val + 1) % 28]'(by have := hL₂.1; omega))) := by
    intro L₁ L₂ hL₁ hL₂ i j hij hij1 hji1
    have hi28 : i.val < 28 := by have := hL₁.1; omega
    have hj28 : j.val < 28 := by have := hL₂.1; omega
    have hei := List.all_eq_true.mp hCertEE (i.val, bmpsSweptEdgePts i.val)
      (List.mem_map.mpr ⟨i.val, List.mem_range.mpr hi28, rfl⟩)
    have hej := List.all_eq_true.mp hei (j.val, bmpsSweptEdgePts j.val)
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj28, rfl⟩)
    have hb1 : ((i.val + 1) % 28 == j.val) = false := beq_false_of_ne hij1
    have hb2 : ((j.val + 1) % 28 == i.val) = false := beq_false_of_ne hji1
    dsimp only at hej
    simp only [hij, decide_true, Bool.not_true, hb1, hb2, Bool.false_or] at hej
    exact hSepGen _ _ _ _ (hEdgeGen L₁ hL₁ i) (hEdgeGen L₂ hL₂ j) hej
  have hDisjEE : ∀ (L₁ L₂ : List R3) (hL₁ : IsSweptXYPoly L₁) (hL₂ : IsSweptXYPoly L₂)
      (i : Fin L₁.length) (j : Fin L₂.length),
      i.val ≠ j.val → (i.val + 1) % 28 ≠ j.val → (j.val + 1) % 28 ≠ i.val →
      Disjoint
        (segment ℝ (L₁[i.val]'i.isLt) (L₁[(i.val + 1) % 28]'(by have := hL₁.1; omega)))
        (segment ℝ (L₂[j.val]'j.isLt) (L₂[(j.val + 1) % 28]'(by have := hL₂.1; omega))) := by
    intro L₁ L₂ hL₁ hL₂ i j hij hij1 hji1
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hDisjEE_lt L₁ L₂ hL₁ hL₂ i j hlt hij1 hji1
    · exact absurd heq hij
    · exact (hDisjEE_lt L₂ L₁ hL₂ hL₁ j i hgt hji1 hij1).symm
  have hDisjTT : ∀ (L₁ L₂ : List R3) (hL₁ : IsSweptXYPoly L₁) (hL₂ : IsSweptXYPoly L₂)
      (i : Fin L₁.length) (j : Fin L₂.length),
      i.val ≠ j.val → (i.val + 1) % 28 ≠ j.val → (j.val + 1) % 28 ≠ i.val →
      Disjoint (truncSeg L₁ (1 / 65536 : ℝ) i) (truncSeg L₂ (1 / 65536 : ℝ) j) := by
    intro L₁ L₂ hL₁ hL₂ i j hij hij1 hji1
    exact Disjoint.mono (hTrunc_sub_seg L₁ hL₁.1 i) (hTrunc_sub_seg L₂ hL₂.1 j)
      (hDisjEE L₁ L₂ hL₁ hL₂ i j hij hij1 hji1)
  have hValidSwept : ∀ (L : List R3), IsSweptXYPoly L →
      ValidRoundingRadius L (1 / 65536 : ℝ) := by
    intro L hL
    refine ⟨by have := hL.1; omega, by norm_num, by norm_num, ?_, ?_⟩
    · intro i j hij
      exact hDisjCC L L hL hL i j (fun h => hij (Fin.ext h))
    · intro k j hjk hjk1
      have hjk1' : (j.val + 1) % 28 ≠ k.val := by rwa [← hL.1]
      exact hDisjCT L L hL hL k j hjk hjk1'
  have hFwdPos : ∀ (L : List R3) (hL : IsSweptXYPoly L) (i : ℕ) (hi : i < 28),
      ∃ w : ℤ × ℤ,
        lin2 w (L[i]'(by have := hL.1; omega)) <
          lin2 w (L[(i + 1) % 28]'(by have := hL.1; omega)) ∧
        lin2 w (L[(i + 1) % 28]'(by have := hL.1; omega)) <
          lin2 w (L[(i + 2) % 28]'(by have := hL.1; omega)) := by
    intro L hL i hi
    rcases hL with ⟨hLen, lam, hlam, hCoord⟩
    have hTurn := List.all_eq_true.mp hCertFwd i (List.mem_range.mpr hi)
    unfold bmpsFwdTurnOk at hTurn
    dsimp only at hTurn
    rcases List.any_eq_true.mp hTurn with ⟨w, _, hw⟩
    rcases of_decide_eq_true hw with ⟨hd0_in, hd0_out, hd1_in, hd1_out⟩
    set v0_in := bmpsSub (bmpsQ0.getD ((i + 1) % 28) (0, 0)) (bmpsQ0.getD i (0, 0))
    set v0_out := bmpsSub (bmpsQ0.getD ((i + 2) % 28) (0, 0)) (bmpsQ0.getD ((i + 1) % 28) (0, 0))
    set v1_in := bmpsSub (bmpsQ1.getD ((i + 1) % 28) (0, 0)) (bmpsQ1.getD i (0, 0))
    set v1_out := bmpsSub (bmpsQ1.getD ((i + 2) % 28) (0, 0)) (bmpsQ1.getD ((i + 1) % 28) (0, 0))
    have hz0_in : (1 : ℝ) ≤ (bmpsDot w v0_in : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ bmpsDot w v0_in by omega)
    have hz0_out : (1 : ℝ) ≤ (bmpsDot w v0_out : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ bmpsDot w v0_out by omega)
    have hz1_in : (1 : ℝ) ≤ (bmpsDot w v1_in : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ bmpsDot w v1_in by omega)
    have hz1_out : (1 : ℝ) ≤ (bmpsDot w v1_out : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ bmpsDot w v1_out by omega)
    refine ⟨w, ?_, ?_⟩
    · have hDiff : lin2 w (L[(i + 1) % 28]'(by omega)) - lin2 w (L[i]'(by omega)) =
          ((1 - lam) * (bmpsDot w v0_in : ℝ) + lam * (bmpsDot w v1_in : ℝ)) / 16384 := by
        rw [hLin2_vert L lam hLen hCoord ((i + 1) % 28) (by omega) w,
            hLin2_vert L lam hLen hCoord i (by omega) w]
        dsimp only [v0_in, v1_in, bmpsSub, bmpsDot]
        push_cast
        ring
      nlinarith [hlam.1, hlam.2, hDiff, hz0_in, hz1_in]
    · have hDiff : lin2 w (L[(i + 2) % 28]'(by omega)) - lin2 w (L[(i + 1) % 28]'(by omega)) =
          ((1 - lam) * (bmpsDot w v0_out : ℝ) + lam * (bmpsDot w v1_out : ℝ)) / 16384 := by
        rw [hLin2_vert L lam hLen hCoord ((i + 2) % 28) (by omega) w,
            hLin2_vert L lam hLen hCoord ((i + 1) % 28) (by omega) w]
        dsimp only [v0_out, v1_out, bmpsSub, bmpsDot]
        push_cast
        ring
      nlinarith [hlam.1, hlam.2, hDiff, hz0_out, hz1_out]
  have hSimpleSwept : ∀ (L : List R3), IsSweptXYPoly L → IsSimplePoly L := by
    intro L hL
    have hLen : L.length = 28 := hL.1
    have hLenR : (L.length : ℝ) = 28 := by exact_mod_cast hLen
    refine ⟨by omega, ?_⟩
    intro s hs t ht hEq
    rw [hLenR] at hs ht
    let i : ℕ := (Int.floor s).toNat
    let j : ℕ := (Int.floor t).toNat
    let α : ℝ := s - (i : ℝ)
    let β : ℝ := t - (j : ℝ)
    have hfls0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hflt0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht.1
    have hiR : (i : ℝ) = (Int.floor s : ℝ) := by
      dsimp [i]; exact_mod_cast Int.toNat_of_nonneg hfls0
    have hjR : (j : ℝ) = (Int.floor t : ℝ) := by
      dsimp [j]; exact_mod_cast Int.toNat_of_nonneg hflt0
    have hi28 : i < 28 := by
      have hle : (i : ℝ) ≤ s := by rw [hiR]; exact Int.floor_le s
      have hlt : (i : ℝ) < 28 := lt_of_le_of_lt hle hs.2
      exact_mod_cast hlt
    have hj28 : j < 28 := by
      have hle : (j : ℝ) ≤ t := by rw [hjR]; exact Int.floor_le t
      have hlt : (j : ℝ) < 28 := lt_of_le_of_lt hle ht.2
      exact_mod_cast hlt
    have hα0 : 0 ≤ α := by dsimp [α]; linarith [Int.floor_le s, hiR]
    have hα1 : α < 1 := by dsimp [α]; linarith [Int.lt_floor_add_one s, hiR]
    have hβ0 : 0 ≤ β := by dsimp [β]; linarith [Int.floor_le t, hjR]
    have hβ1 : β < 1 := by dsimp [β]; linarith [Int.lt_floor_add_one t, hjR]
    have hs_decomp : s = (i : ℝ) + α := by dsimp [α]; ring
    have ht_decomp : t = (j : ℝ) + β := by dsimp [β]; ring
    rw [hs_decomp, ht_decomp, hPlEdge L hLen i hi28 α hα0 hα1,
        hPlEdge L hLen j hj28 β hβ0 hβ1] at hEq
    by_cases hij : i = j
    · obtain ⟨w, hw1, _⟩ := hFwdPos L hL i hi28
      have hj0 : L[j]'(by omega) = L[i]'(by omega) := hGetEq L _ _ _ _ hij.symm
      have hj1 : L[(j + 1) % 28]'(by omega) = L[(i + 1) % 28]'(by omega) :=
        hGetEq L _ _ _ _ (by omega)
      rw [hj0, hj1] at hEq
      have hL_eq := congrArg (lin2 w) hEq
      rw [hLin2_comb, hLin2_comb] at hL_eq
      have hαβ : α = β := by nlinarith
      have hijR : (i : ℝ) = (j : ℝ) := by exact_mod_cast hij
      rw [hs_decomp, ht_decomp, hijR, hαβ]
    · by_cases hij1 : (i + 1) % 28 = j
      · obtain ⟨w, hw1, hw2⟩ := hFwdPos L hL i hi28
        have hL_eq := congrArg (lin2 w) hEq
        rw [hLin2_comb, hLin2_comb] at hL_eq
        have hj0 : L[(i + 1) % 28]'(by omega) = L[j]'(by omega) :=
          hGetEq L _ _ _ _ hij1
        have hj1 : L[(j + 1) % 28]'(by omega) = L[(i + 2) % 28]'(by omega) :=
          hGetEq L _ _ _ _ (by omega)
        rw [hj0] at hw1 hw2 hL_eq
        rw [← hj1] at hw2
        exfalso
        nlinarith [hα0, hα1, hβ0, hβ1, hw1, hw2, hL_eq]
      · by_cases hji1 : (j + 1) % 28 = i
        · obtain ⟨w, hw1, hw2⟩ := hFwdPos L hL j hj28
          have hL_eq := congrArg (lin2 w) hEq
          rw [hLin2_comb, hLin2_comb] at hL_eq
          have hi0 : L[(j + 1) % 28]'(by omega) = L[i]'(by omega) :=
            hGetEq L _ _ _ _ hji1
          have hi1 : L[(i + 1) % 28]'(by omega) = L[(j + 2) % 28]'(by omega) :=
            hGetEq L _ _ _ _ (by omega)
          rw [hi0] at hw1 hw2 hL_eq
          rw [← hi1] at hw2
          exfalso
          nlinarith [hα0, hα1, hβ0, hβ1, hw1, hw2, hL_eq]
        · exfalso
          have hMem1 : (1 - α) • (L[i]'(by omega)) + α • (L[(i + 1) % 28]'(by omega)) ∈
              segment ℝ (L[i]'(by omega)) (L[(i + 1) % 28]'(by omega)) :=
            hMemSeg _ _ α hα0 (le_of_lt hα1)
          have hMem2 : (1 - β) • (L[j]'(by omega)) + β • (L[(j + 1) % 28]'(by omega)) ∈
              segment ℝ (L[j]'(by omega)) (L[(j + 1) % 28]'(by omega)) :=
            hMemSeg _ _ β hβ0 (le_of_lt hβ1)
          rw [hEq] at hMem1
          exact Set.disjoint_left.mp
            (hDisjEE L L hL hL ⟨i, by omega⟩ ⟨j, by omega⟩ hij hij1 hji1) hMem1 hMem2
  refine ⟨?_, ?_⟩
  · intro u hu
    dsimp only
    have hU : IsSweptXYPoly (miterOffsetVerts u) := hSwept_miter u hu
    have hFlat : IsSweptXYPoly ((miterOffsetVerts u).map (fun v => BraidClosure.mkR3 (v 0) (v 1) 0)) :=
      hSwept_flat _ hU
    exact ⟨hSimpleSwept _ hFlat, hValidSwept _ hFlat, hSimpleSwept _ hU, hValidSwept _ hU⟩
  · intro u₁ hu₁ u₂ hu₂
    have hU₁ : IsSweptXYPoly (miterOffsetVerts u₁) := hSwept_miter u₁ hu₁
    have hU₂ : IsSweptXYPoly (miterOffsetVerts u₂) := hSwept_miter u₂ hu₂
    exact ⟨hDisjCC _ _ hU₁ hU₂, hDisjCT _ _ hU₁ hU₂, hDisjTT _ _ hU₁ hU₂⟩

