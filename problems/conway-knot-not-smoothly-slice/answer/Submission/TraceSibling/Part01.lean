import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01
import Submission.Shared.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zero_trace_of_ambient_isotopy (K₁ K₂ : Knot)
    (h_iso : ∃ Φ : AmbientIsotopy, Φ.H 1 '' Set.range K₁.curve = Set.range K₂.curve)
    (h_trace : ZeroTraceEmbedsInR4 K₁) :
    ZeroTraceEmbedsInR4 K₂ :=
by
  have h_s2_s3 : ∀ (K₁ : Knot) (Φ : AmbientIsotopy),
      ZeroTraceEmbedsInR4 K₁ →
      ∃ K_push : Knot,
        (∀ θ : ℝ, K_push.curve θ = Φ.H 1 (K₁.curve θ)) ∧
        ZeroTraceEmbedsInR4 K_push := by
    intro K₁ Φ h_trace
    
    have h_gauss_homotopy : ∀ (γ₁ γ₂ : ℝ × ℝ → R3),
        ContDiff ℝ (⊤ : ℕ∞) γ₁ →
        (∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s)) →
        ContDiff ℝ (⊤ : ℕ∞) γ₂ →
        (∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t)) →
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂ (u, t)) →
        gaussLinking (fun s => γ₁ (1, s)) (fun t => γ₂ (1, t)) =
          gaussLinking (fun s => γ₁ (0, s)) (fun t => γ₂ (0, t)) := by
      intro γ₁ γ₂ hγ₁_smooth hγ₁_per hγ₂_smooth hγ₂_per h_disj
      
      have h_norm_sq : ∀ v : R3, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        intro v
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have h_norm_sqrt : ∀ v : R3, ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        intro v
        rw [← h_norm_sq v, Real.sqrt_sq (norm_nonneg v)]
      have h_quot_deriv : ∀ (a b r : ℝ → R3) (a' b' r' : R3) (x : ℝ),
          HasDerivAt a a' x → HasDerivAt b b' x → HasDerivAt r r' x → r x ≠ 0 →
          HasDerivAt (fun y => det3Vec (a y) (b y) (r y) / ‖r y‖ ^ 3)
            (((det3Vec a' (b x) (r x) + det3Vec (a x) b' (r x) + det3Vec (a x) (b x) r') *
                (r x 0 ^ 2 + r x 1 ^ 2 + r x 2 ^ 2) -
              det3Vec (a x) (b x) (r x) *
                (3 * (r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2))) / ‖r x‖ ^ 5) x := by
        intro a b r a' b' r' x ha hb hr hrx
        have hc : ∀ (f : ℝ → R3) (f' : R3), HasDerivAt f f' x →
            ∀ i : Fin 3, HasDerivAt (fun y => f y i) (f' i) x := by
          intro f f' hf i
          exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt x hf
        have ha0 := hc a a' ha 0; have ha1 := hc a a' ha 1; have ha2 := hc a a' ha 2
        have hb0 := hc b b' hb 0; have hb1 := hc b b' hb 1; have hb2 := hc b b' hb 2
        have hr0 := hc r r' hr 0; have hr1 := hc r r' hr 1; have hr2 := hc r r' hr 2
        have hN : HasDerivAt (fun y => det3Vec (a y) (b y) (r y))
            (det3Vec a' (b x) (r x) + det3Vec (a x) b' (r x) + det3Vec (a x) (b x) r') x := by
          unfold det3Vec
          convert ((ha0.mul ((hb1.mul hr2).sub (hb2.mul hr1))).sub
            (ha1.mul ((hb0.mul hr2).sub (hb2.mul hr0)))).add
            (ha2.mul ((hb0.mul hr1).sub (hb1.mul hr0))) using 1
          dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
          ring
        have hS_pos : 0 < ‖r x‖ := norm_pos_iff.mpr hrx
        have hS_ne : r x 0 ^ 2 + r x 1 ^ 2 + r x 2 ^ 2 ≠ 0 := by
          rw [← h_norm_sq (r x)]; exact pow_ne_zero 2 (ne_of_gt hS_pos)
        have hS_deriv : HasDerivAt (fun y => r y 0 ^ 2 + r y 1 ^ 2 + r y 2 ^ 2)
            (2 * (r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2)) x := by
          convert ((hr0.pow 2).add (hr1.pow 2)).add (hr2.pow 2) using 1
          dsimp only [Pi.pow_apply, Pi.add_apply]
          ring
        have h_norm_deriv : HasDerivAt (fun y => ‖r y‖)
            ((r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2) / ‖r x‖) x := by
          have h_eq : (fun y => ‖r y‖) = (fun y => Real.sqrt (r y 0 ^ 2 + r y 1 ^ 2 + r y 2 ^ 2)) :=
            funext fun y => h_norm_sqrt (r y)
          rw [h_eq]
          convert hS_deriv.sqrt hS_ne using 1
          rw [← h_norm_sqrt (r x)]
          have hne : ‖r x‖ ≠ 0 := ne_of_gt hS_pos
          field_simp
        have hD_deriv : HasDerivAt (fun y => ‖r y‖ ^ 3)
            (3 * ‖r x‖ * (r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2)) x := by
          convert h_norm_deriv.pow 3 using 1
          have hne : ‖r x‖ ≠ 0 := ne_of_gt hS_pos
          push_cast
          field_simp
        have hD_ne : ‖r x‖ ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hS_pos)
        convert hN.div hD_deriv hD_ne using 1
        have hne : ‖r x‖ ≠ 0 := ne_of_gt hS_pos
        have hsq : r x 0 ^ 2 + r x 1 ^ 2 + r x 2 ^ 2 = ‖r x‖ ^ 2 := (h_norm_sq (r x)).symm
        rw [hsq]
        field_simp
      
      have h_fields : ∃ (K K_u F₁ F₁_s F₂ F₂_t : ℝ × ℝ × ℝ → ℝ),
          Continuous K ∧ Continuous K_u ∧ Continuous F₁_s ∧ Continuous F₂_t ∧
          (∀ s t : ℝ, K (0, s, t) =
            det3Vec (deriv (fun σ => γ₁ (0, σ)) s) (deriv (fun τ => γ₂ (0, τ)) t)
              (γ₁ (0, s) - γ₂ (0, t)) / ‖γ₁ (0, s) - γ₂ (0, t)‖ ^ 3) ∧
          (∀ s t : ℝ, K (1, s, t) =
            det3Vec (deriv (fun σ => γ₁ (1, σ)) s) (deriv (fun τ => γ₂ (1, τ)) t)
              (γ₁ (1, s) - γ₂ (1, t)) / ‖γ₁ (1, s) - γ₂ (1, t)‖ ^ 3) ∧
          (∀ u s t : ℝ, HasDerivAt (fun μ => K (μ, s, t)) (K_u (u, s, t)) u) ∧
          (∀ u s t : ℝ, HasDerivAt (fun σ => F₁ (u, σ, t)) (F₁_s (u, s, t)) s) ∧
          (∀ u s t : ℝ, HasDerivAt (fun τ => F₂ (u, s, τ)) (F₂_t (u, s, t)) t) ∧
          (∀ u t : ℝ, F₁ (u, 2 * Real.pi, t) = F₁ (u, 0, t)) ∧
          (∀ u s : ℝ, F₂ (u, s, 2 * Real.pi) = F₂ (u, s, 0)) ∧
          (∀ u s t : ℝ, K_u (u, s, t) = F₁_s (u, s, t) - F₂_t (u, s, t)) := by
        let χ : ℝ → ℝ := Real.smoothTransition
        have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := Real.smoothTransition.contDiff
        have hχ0 : χ 0 = 0 := Real.smoothTransition.zero_of_nonpos (le_refl 0)
        have hχ1 : χ 1 = 1 := Real.smoothTransition.one_of_one_le (le_refl 1)
        have hχ_mem : ∀ u : ℝ, χ u ∈ Set.Icc (0 : ℝ) 1 :=
          fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
        
        have h_clamped : ∀ (γ : ℝ × ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) γ →
            (∀ u x : ℝ, γ (u, x + 2 * Real.pi) = γ (u, x)) →
            ∃ (g d1 d2 d12 : ℝ × ℝ → R3),
              ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) d1 ∧
              ContDiff ℝ (⊤ : ℕ∞) d2 ∧ Continuous d12 ∧
              (∀ x : ℝ, g (0, x) = γ (0, x) ∧ g (1, x) = γ (1, x)) ∧
              (∀ x : ℝ, d2 (0, x) = deriv (fun y => γ (0, y)) x ∧
                        d2 (1, x) = deriv (fun y => γ (1, y)) x) ∧
              (∀ u x : ℝ, g (u, x) = γ (χ u, x)) ∧
              (∀ u x : ℝ, g (u, x + 2 * Real.pi) = g (u, x) ∧
                          d1 (u, x + 2 * Real.pi) = d1 (u, x) ∧
                          d2 (u, x + 2 * Real.pi) = d2 (u, x)) ∧
              (∀ u x : ℝ, HasDerivAt (fun μ => g (μ, x)) (d1 (u, x)) u ∧
                          HasDerivAt (fun y => g (u, y)) (d2 (u, x)) x ∧
                          HasDerivAt (fun μ => d2 (μ, x)) (d12 (u, x)) u ∧
                          HasDerivAt (fun y => d1 (u, y)) (d12 (u, x)) x) := by
          intro γ hγ hγ_p
          let g : ℝ × ℝ → R3 := fun p => γ (χ p.1, p.2)
          have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
            hγ.comp ((hχ_smooth.comp contDiff_fst).prodMk contDiff_snd)
          let gf : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] R3 := fderiv ℝ g
          have hgf : ContDiff ℝ (⊤ : ℕ∞) gf := hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          let e10 : ((ℝ × ℝ) →L[ℝ] R3) →L[ℝ] R3 := ContinuousLinearMap.apply ℝ R3 ((1 : ℝ), (0 : ℝ))
          let e01 : ((ℝ × ℝ) →L[ℝ] R3) →L[ℝ] R3 := ContinuousLinearMap.apply ℝ R3 ((0 : ℝ), (1 : ℝ))
          let d1 : ℝ × ℝ → R3 := fun p => e10 (gf p)
          let d2 : ℝ × ℝ → R3 := fun p => e01 (gf p)
          have hd1 : ContDiff ℝ (⊤ : ℕ∞) d1 := e10.contDiff.comp hgf
          have hd2 : ContDiff ℝ (⊤ : ℕ∞) d2 := e01.contDiff.comp hgf
          let d12 : ℝ × ℝ → R3 := fun p => fderiv ℝ gf p (1, 0) (0, 1)
          have hd12_cont : Continuous d12 := by
            have hgf' : Continuous (fderiv ℝ gf) := hgf.continuous_fderiv (by simp)
            exact e01.continuous.comp
              ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] R3) (1, 0)).continuous.comp hgf')
          have hg_d1 : ∀ u x : ℝ, HasDerivAt (fun μ => g (μ, x)) (d1 (u, x)) u := by
            intro u x
            have hp : HasDerivAt (fun μ : ℝ => (μ, x)) (1, 0) u :=
              (hasDerivAt_id' u).prodMk (hasDerivAt_const u x)
            exact HasFDerivAt.comp_hasDerivAt (l := g) u
              (hg.differentiable (by simp) (u, x)).hasFDerivAt hp
          have hg_d2 : ∀ u x : ℝ, HasDerivAt (fun y => g (u, y)) (d2 (u, x)) x := by
            intro u x
            have hp : HasDerivAt (fun y : ℝ => (u, y)) (0, 1) x :=
              (hasDerivAt_const x u).prodMk (hasDerivAt_id' x)
            exact HasFDerivAt.comp_hasDerivAt (l := g) x
              (hg.differentiable (by simp) (u, x)).hasFDerivAt hp
          have hd2_u : ∀ u x : ℝ, HasDerivAt (fun μ => d2 (μ, x)) (d12 (u, x)) u := by
            intro u x
            have h1 : HasFDerivAt d2 (e01.comp (fderiv ℝ gf (u, x))) (u, x) :=
              e01.hasFDerivAt.comp (u, x) (hgf.differentiable (by simp) (u, x)).hasFDerivAt
            have hp : HasDerivAt (fun μ : ℝ => (μ, x)) (1, 0) u :=
              (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
            exact HasFDerivAt.comp_hasDerivAt u h1 hp
          have hd1_x : ∀ u x : ℝ, HasDerivAt (fun y => d1 (u, y)) (d12 (u, x)) x := by
            intro u x
            have h_symm : fderiv ℝ gf (u, x) (0, 1) (1, 0) = d12 (u, x) := by
              have hg2 : ContDiffAt ℝ (2 : WithTop ℕ∞) g (u, x) :=
                (hg.of_le (by simp)).contDiffAt
              exact (hg2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
            rw [← h_symm]
            have h1 : HasFDerivAt d1 (e10.comp (fderiv ℝ gf (u, x))) (u, x) :=
              e10.hasFDerivAt.comp (u, x) (hgf.differentiable (by simp) (u, x)).hasFDerivAt
            have hp : HasDerivAt (fun y : ℝ => (u, y)) (0, 1) x :=
              (hasDerivAt_const x u).prodMk (hasDerivAt_id x)
            exact HasFDerivAt.comp_hasDerivAt x h1 hp
          have h_per_all : ∀ u x : ℝ, g (u, x + 2 * Real.pi) = g (u, x) ∧
              d1 (u, x + 2 * Real.pi) = d1 (u, x) ∧ d2 (u, x + 2 * Real.pi) = d2 (u, x) := by
            intro u x
            have hg_p : ∀ q : ℝ × ℝ, g (q + (0, 2 * Real.pi)) = g q := by
              rintro ⟨μ, y⟩; simp [g, hγ_p]
            have hT : HasFDerivAt (fun q : ℝ × ℝ => q + (0, 2 * Real.pi))
                (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, x) :=
              (hasFDerivAt_id (u, x)).add_const ((0 : ℝ), 2 * Real.pi)
            have hgf_eq : gf (u, x + 2 * Real.pi) = gf (u, x) := by
              have hcomp : g ∘ (fun q : ℝ × ℝ => q + (0, 2 * Real.pi)) = g := funext hg_p
              have hf1 := ((hg.differentiable (by simp) ((u, x) + (0, 2 * Real.pi))).hasFDerivAt.comp
                (u, x) hT).fderiv
              rw [hcomp] at hf1
              simpa [gf] using hf1.symm
            exact ⟨hγ_p (χ u) x, congrArg e10 hgf_eq, congrArg e01 hgf_eq⟩
          refine ⟨g, d1, d2, d12, hg, hd1, hd2, hd12_cont, ?_, ?_, fun u x => rfl, h_per_all,
            fun u x => ⟨hg_d1 u x, hg_d2 u x, hd2_u u x, hd1_x u x⟩⟩
          · intro x; exact ⟨by simp [g, hχ0], by simp [g, hχ1]⟩
          · intro x
            have hd0 : HasDerivAt (fun y => γ (0, y)) (d2 (0, x)) x := by
              have h := hg_d2 0 x; simp [g, hχ0] at h; exact h
            have hd1' : HasDerivAt (fun y => γ (1, y)) (d2 (1, x)) x := by
              have h := hg_d2 1 x; simp [g, hχ1] at h; exact h
            exact ⟨hd0.deriv.symm, hd1'.deriv.symm⟩
        obtain ⟨g₁, V₁, A, A_u, hg₁, hV₁, hA, hAu_cont, hg₁_end, hA_end, hg₁_val, hg₁_per, hg₁_d⟩ :=
          h_clamped γ₁ hγ₁_smooth hγ₁_per
        obtain ⟨g₂, V₂, B, B_u, hg₂, hV₂, hB, hBu_cont, hg₂_end, hB_end, hg₂_val, hg₂_per, hg₂_d⟩ :=
          h_clamped γ₂ hγ₂_smooth hγ₂_per
        have hR_ne : ∀ u s t : ℝ, g₁ (u, s) - g₂ (u, t) ≠ 0 := by
          intro u s t
          rw [hg₁_val, hg₂_val, sub_ne_zero]
          exact h_disj (χ u) (hχ_mem u) s t
        let R : ℝ × ℝ × ℝ → R3 := fun q => g₁ (q.1, q.2.1) - g₂ (q.1, q.2.2)
        let W : ℝ × ℝ × ℝ → R3 := fun q => V₁ (q.1, q.2.1) - V₂ (q.1, q.2.2)
        let K : ℝ × ℝ × ℝ → ℝ := fun q =>
          det3Vec (A (q.1, q.2.1)) (B (q.1, q.2.2)) (R q) / ‖R q‖ ^ 3
        let F₁ : ℝ × ℝ × ℝ → ℝ := fun q =>
          det3Vec (W q) (B (q.1, q.2.2)) (R q) / ‖R q‖ ^ 3
        let F₂ : ℝ × ℝ × ℝ → ℝ := fun q =>
          det3Vec (A (q.1, q.2.1)) (W q) (R q) / ‖R q‖ ^ 3
        let K_u : ℝ × ℝ × ℝ → ℝ := fun q =>
          let r := R q; let a := A (q.1, q.2.1); let b := B (q.1, q.2.2)
          let w := W q; let au := A_u (q.1, q.2.1); let bu := B_u (q.1, q.2.2)
          (((det3Vec au b r + det3Vec a bu r + det3Vec a b w) * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) -
            det3Vec a b r * (3 * (r 0 * w 0 + r 1 * w 1 + r 2 * w 2))) / ‖r‖ ^ 5)
        let F₁_s : ℝ × ℝ × ℝ → ℝ := fun q =>
          let r := R q; let a := A (q.1, q.2.1); let b := B (q.1, q.2.2)
          let w := W q; let au := A_u (q.1, q.2.1)
          (((det3Vec au b r + det3Vec w (0 : R3) r + det3Vec w b a) * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) -
            det3Vec w b r * (3 * (r 0 * a 0 + r 1 * a 1 + r 2 * a 2))) / ‖r‖ ^ 5)
        let F₂_t : ℝ × ℝ × ℝ → ℝ := fun q =>
          let r := R q; let a := A (q.1, q.2.1); let b := B (q.1, q.2.2)
          let w := W q; let bu := B_u (q.1, q.2.2)
          (((det3Vec (0 : R3) w r + det3Vec a (-bu) r + det3Vec a w (-b)) *
              (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) -
            det3Vec a w r * (3 * (r 0 * (-b) 0 + r 1 * (-b) 1 + r 2 * (-b) 2))) / ‖r‖ ^ 5)
        have h_det_cont : ∀ (f₁ f₂ f₃ : ℝ × ℝ × ℝ → R3),
            Continuous f₁ → Continuous f₂ → Continuous f₃ →
            Continuous (fun q => det3Vec (f₁ q) (f₂ q) (f₃ q)) := by
          intro f₁ f₂ f₃ c₁ c₂ c₃
          have cp : ∀ (f : ℝ × ℝ × ℝ → R3) (i : Fin 3), Continuous f → Continuous (fun q => f q i) :=
            fun f i cf => (EuclideanSpace.proj i).continuous.comp cf
          unfold det3Vec
          continuity
        have hR_cont : Continuous R :=
          (hg₁.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
            (hg₂.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
        have hW_cont : Continuous W :=
          (hV₁.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
            (hV₂.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
        have hA_cont : Continuous (fun q : ℝ × ℝ × ℝ => A (q.1, q.2.1)) :=
          hA.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        have hB_cont : Continuous (fun q : ℝ × ℝ × ℝ => B (q.1, q.2.2)) :=
          hB.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        have hAu_q : Continuous (fun q : ℝ × ℝ × ℝ => A_u (q.1, q.2.1)) :=
          hAu_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        have hBu_q : Continuous (fun q : ℝ × ℝ × ℝ => B_u (q.1, q.2.2)) :=
          hBu_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        have hR_pow_ne : ∀ (n : ℕ) (q : ℝ × ℝ × ℝ), ‖R q‖ ^ n ≠ 0 :=
          fun n q => pow_ne_zero n (norm_ne_zero_iff.mpr (hR_ne q.1 q.2.1 q.2.2))
        have hR_coord : ∀ i : Fin 3, Continuous (fun q => R q i) :=
          fun i => (EuclideanSpace.proj i).continuous.comp hR_cont
        have hW_coord : ∀ i : Fin 3, Continuous (fun q => W q i) :=
          fun i => (EuclideanSpace.proj i).continuous.comp hW_cont
        have hA_coord : ∀ i : Fin 3, Continuous (fun q : ℝ × ℝ × ℝ => A (q.1, q.2.1) i) :=
          fun i => (EuclideanSpace.proj i).continuous.comp hA_cont
        have hB_coord : ∀ i : Fin 3, Continuous (fun q : ℝ × ℝ × ℝ => (-B (q.1, q.2.2)) i) :=
          fun i => (EuclideanSpace.proj i).continuous.comp hB_cont.neg
        have hK_cont : Continuous K :=
          (h_det_cont _ _ _ hA_cont hB_cont hR_cont).div (hR_cont.norm.pow 3) (hR_pow_ne 3)
        have hS_q : Continuous (fun q => R q 0 ^ 2 + R q 1 ^ 2 + R q 2 ^ 2) :=
          (((hR_coord 0).pow 2).add ((hR_coord 1).pow 2)).add ((hR_coord 2).pow 2)
        have hKu_cont : Continuous K_u := by
          refine Continuous.div ?_ (hR_cont.norm.pow 5) (hR_pow_ne 5)
          refine Continuous.sub (Continuous.mul ?_ hS_q) (Continuous.mul ?_ ?_)
          · exact ((h_det_cont _ _ _ hAu_q hB_cont hR_cont).add
              (h_det_cont _ _ _ hA_cont hBu_q hR_cont)).add
              (h_det_cont _ _ _ hA_cont hB_cont hW_cont)
          · exact h_det_cont _ _ _ hA_cont hB_cont hR_cont
          · exact continuous_const.mul ((((hR_coord 0).mul (hW_coord 0)).add
              ((hR_coord 1).mul (hW_coord 1))).add ((hR_coord 2).mul (hW_coord 2)))
        have hF1s_cont : Continuous F₁_s := by
          refine Continuous.div ?_ (hR_cont.norm.pow 5) (hR_pow_ne 5)
          refine Continuous.sub (Continuous.mul ?_ hS_q) (Continuous.mul ?_ ?_)
          · exact ((h_det_cont _ _ _ hAu_q hB_cont hR_cont).add
              (h_det_cont _ _ _ hW_cont continuous_const hR_cont)).add
              (h_det_cont _ _ _ hW_cont hB_cont hA_cont)
          · exact h_det_cont _ _ _ hW_cont hB_cont hR_cont
          · exact continuous_const.mul ((((hR_coord 0).mul (hA_coord 0)).add
              ((hR_coord 1).mul (hA_coord 1))).add ((hR_coord 2).mul (hA_coord 2)))
        have hF2t_cont : Continuous F₂_t := by
          refine Continuous.div ?_ (hR_cont.norm.pow 5) (hR_pow_ne 5)
          refine Continuous.sub (Continuous.mul ?_ hS_q) (Continuous.mul ?_ ?_)
          · exact ((h_det_cont _ _ _ continuous_const hW_cont hR_cont).add
              (h_det_cont _ _ _ hA_cont hBu_q.neg hR_cont)).add
              (h_det_cont _ _ _ hA_cont hW_cont hB_cont.neg)
          · exact h_det_cont _ _ _ hA_cont hW_cont hR_cont
          · exact continuous_const.mul ((((hR_coord 0).mul (hB_coord 0)).add
              ((hR_coord 1).mul (hB_coord 1))).add ((hR_coord 2).mul (hB_coord 2)))
        refine ⟨K, K_u, F₁, F₁_s, F₂, F₂_t, hK_cont, hKu_cont, hF1s_cont, hF2t_cont,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s t
          simp only [K, R, (hg₁_end s).1, (hg₂_end t).1, (hA_end s).1, (hB_end t).1]
        · intro s t
          simp only [K, R, (hg₁_end s).2, (hg₂_end t).2, (hA_end s).2, (hB_end t).2]
        · intro u s t
          exact h_quot_deriv (fun μ => A (μ, s)) (fun μ => B (μ, t)) (fun μ => g₁ (μ, s) - g₂ (μ, t))
            (A_u (u, s)) (B_u (u, t)) (W (u, s, t)) u
            (hg₁_d u s).2.2.1 (hg₂_d u t).2.2.1 ((hg₁_d u s).1.sub (hg₂_d u t).1) (hR_ne u s t)
        · intro u s t
          simpa [F₁, F₁_s, W, R] using h_quot_deriv (fun σ => V₁ (u, σ) - V₂ (u, t))
            (fun _ => B (u, t)) (fun σ => g₁ (u, σ) - g₂ (u, t))
            (A_u (u, s)) 0 (A (u, s)) s
            ((hg₁_d u s).2.2.2.sub_const (V₂ (u, t))) (hasDerivAt_const s (B (u, t)))
            ((hg₁_d u s).2.1.sub_const (g₂ (u, t))) (hR_ne u s t)
        · intro u s t
          have hW_t : HasDerivAt (fun τ => V₁ (u, s) - V₂ (u, τ)) (-B_u (u, t)) t :=
            (hg₂_d u t).2.2.2.const_sub (V₁ (u, s))
          have hR_t : HasDerivAt (fun τ => g₁ (u, s) - g₂ (u, τ)) (-B (u, t)) t :=
            (hg₂_d u t).2.1.const_sub (g₁ (u, s))
          exact h_quot_deriv (fun _ => A (u, s)) (fun τ => V₁ (u, s) - V₂ (u, τ))
            (fun τ => g₁ (u, s) - g₂ (u, τ)) 0 (-B_u (u, t)) (-B (u, t)) t
            (hasDerivAt_const t (A (u, s))) hW_t hR_t (hR_ne u s t)
        · intro u t
          have hp := hg₁_per u 0
          simp only [zero_add] at hp
          simp only [F₁, W, R, hp.1, hp.2.1]
        · intro u s
          have hp := hg₂_per u 0
          simp only [zero_add] at hp
          simp only [F₂, W, R, hp.1, hp.2.1]
        · intro u s t
          dsimp only [K_u, F₁_s, F₂_t]
          set r := R (u, s, t)
          set a := A (u, s)
          set b := B (u, t)
          set w := W (u, s, t)
          set au := A_u (u, s)
          set bu := B_u (u, t)
          have hD5 : ‖r‖ ^ 5 ≠ 0 := hR_pow_ne 5 (u, s, t)
          rw [← sub_div]
          congr 1
          simp only [det3Vec, PiLp.zero_apply, PiLp.neg_apply]
          ring
      obtain ⟨K, K_u, F₁, F₁_s, F₂, F₂_t, hK_cont, hKu_cont, hF1s_cont, hF2t_cont,
        hK0, hK1, hK_deriv, hF1_deriv, hF2_deriv, hF1_per, hF2_per, h_div⟩ := h_fields
      
      have h_swap : ∀ (a b c d : ℝ), a ≤ b → c ≤ d → ∀ (f : ℝ → ℝ → ℝ),
          Continuous (Function.uncurry f) →
          (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
        intro a b c d hab hcd f hf
        simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
        have h_int : MeasureTheory.IntegrableOn (Function.uncurry f) (Set.Ioc a b ×ˢ Set.Ioc c d)
            (MeasureTheory.volume.prod MeasureTheory.volume) := by
          apply (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
        rw [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict] at h_int
        exact MeasureTheory.integral_integral_swap h_int
      have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hF1_int_zero : ∀ u t : ℝ, (∫ s in (0 : ℝ)..(2 * Real.pi), F₁_s (u, s, t)) = 0 := by
        intro u t
        have hc : Continuous (fun s => F₁_s (u, s, t)) :=
          hF1s_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF1_deriv u s t)
          (hc.intervalIntegrable _ _), hF1_per u t, sub_self]
      have hF2_int_zero : ∀ u s : ℝ, (∫ t in (0 : ℝ)..(2 * Real.pi), F₂_t (u, s, t)) = 0 := by
        intro u s
        have hc : Continuous (fun t => F₂_t (u, s, t)) :=
          hF2t_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF2_deriv u s t)
          (hc.intervalIntegrable _ _), hF2_per u s, sub_self]
      have hK_diff : ∀ s t : ℝ, K (1, s, t) - K (0, s, t) = ∫ u in (0 : ℝ)..1, K_u (u, s, t) := by
        intro s t
        have hc : Continuous (fun u => K_u (u, s, t)) :=
          hKu_cont.comp (continuous_id.prodMk continuous_const)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hK_deriv u s t)
          (hc.intervalIntegrable _ _)).symm
      have h_inner_cont : ∀ u : ℝ, Continuous (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), K (u, s, t)) := by
        intro u
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => K (u, s, t))
          (hK_cont.comp (continuous_const.prodMk continuous_id)) 0 (2 * Real.pi)
      have h_double_eq :
          (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K (1, s, t)) -
          (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K (0, s, t)) = 0 := by
        rw [← intervalIntegral.integral_sub ((h_inner_cont 1).intervalIntegrable _ _)
          ((h_inner_cont 0).intervalIntegrable _ _)]
        have h_in_sub : ∀ s : ℝ,
            (∫ t in (0 : ℝ)..(2 * Real.pi), K (1, s, t)) -
              (∫ t in (0 : ℝ)..(2 * Real.pi), K (0, s, t)) =
            ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, s, t) := by
          intro s
          have hc1 : Continuous (fun t => K (1, s, t)) :=
            hK_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          have hc0 : Continuous (fun t => K (0, s, t)) :=
            hK_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc0.intervalIntegrable _ _)]
          simp_rw [hK_diff s]
          exact h_swap 0 (2 * Real.pi) 0 1 h2pi_nonneg zero_le_one (fun t u => K_u (u, s, t))
            (hKu_cont.comp ((continuous_snd).prodMk (continuous_const.prodMk continuous_fst)))
        simp_rw [h_in_sub]
        have h_inner_Ku_cont : Continuous (Function.uncurry
            (fun s u => ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, s, t))) := by
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (su : ℝ × ℝ) t => K_u (su.2, su.1, t))
            (hKu_cont.comp ((continuous_snd.comp continuous_fst).prodMk
              ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
            0 (2 * Real.pi)
        rw [h_swap 0 (2 * Real.pi) 0 1 h2pi_nonneg zero_le_one _ h_inner_Ku_cont]
        have h_u_zero : ∀ u : ℝ,
            (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, s, t)) = 0 := by
          intro u
          simp_rw [h_div]
          have h_in_split : ∀ s : ℝ,
              (∫ t in (0 : ℝ)..(2 * Real.pi), (F₁_s (u, s, t) - F₂_t (u, s, t))) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), F₁_s (u, s, t)) -
                (∫ t in (0 : ℝ)..(2 * Real.pi), F₂_t (u, s, t)) := by
            intro s
            have hc1 : Continuous (fun t => F₁_s (u, s, t)) :=
              hF1s_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
            have hc2 : Continuous (fun t => F₂_t (u, s, t)) :=
              hF2t_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
            exact intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
          simp_rw [h_in_split, hF2_int_zero u, sub_zero]
          rw [h_swap 0 (2 * Real.pi) 0 (2 * Real.pi) h2pi_nonneg h2pi_nonneg (fun s t => F₁_s (u, s, t))
            (hF1s_cont.comp (continuous_const.prodMk continuous_id))]
          simp_rw [hF1_int_zero u, intervalIntegral.integral_zero]
        simp_rw [h_u_zero, intervalIntegral.integral_zero]
      unfold gaussLinking
      congr 1
      simp_rw [← hK1, ← hK0]
      exact sub_eq_zero.mp h_double_eq
    
    rcases h_trace with ⟨τ₁, f₀, f₂, ⟨hτ₁_smooth, hτ₁_per, hτ₁_core, hτ₁_inj, hτ₁_det, h_lk₁⟩,
      ⟨hf₀_smooth, hf₀_inj, hf₀_bij⟩, hf₂, h_glue, h_quot⟩
    have hH_smooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Φ.H t) :=
      fun t => Φ.smooth.comp (contDiff_const.prodMk contDiff_id)
    have hHinv_smooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Φ.Hinv t) :=
      fun t => Φ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have hH_diff : ∀ t : ℝ, Differentiable ℝ (Φ.H t) :=
      fun t => (hH_smooth t).differentiable (by simp)
    have hHinv_diff : ∀ t : ℝ, Differentiable ℝ (Φ.Hinv t) :=
      fun t => (hHinv_smooth t).differentiable (by simp)
    have h_fderiv_left : ∀ (t : ℝ) (x : R3),
        (fderiv ℝ (Φ.Hinv t) (Φ.H t x)).comp (fderiv ℝ (Φ.H t) x) = ContinuousLinearMap.id ℝ R3 := by
      intro t x
      rw [← fderiv_comp x (hHinv_diff t (Φ.H t x)) (hH_diff t x)]
      have h_eq : (Φ.Hinv t) ∘ (Φ.H t) = id := funext (Φ.inv_left t)
      rw [h_eq, fderiv_id]
    have h_fderiv_right : ∀ (t : ℝ) (y : R3),
        (fderiv ℝ (Φ.H t) (Φ.Hinv t y)).comp (fderiv ℝ (Φ.Hinv t) y) = ContinuousLinearMap.id ℝ R3 := by
      intro t y
      rw [← fderiv_comp y (hH_diff t (Φ.Hinv t y)) (hHinv_diff t y)]
      have h_eq : (Φ.H t) ∘ (Φ.Hinv t) = id := funext (Φ.inv_right t)
      rw [h_eq, fderiv_id]
    have hH_fderiv_inj : ∀ (t : ℝ) (x : R3), Function.Injective (fderiv ℝ (Φ.H t) x) := by
      intro t x u v huv
      have := congrArg (fderiv ℝ (Φ.Hinv t) (Φ.H t x)) huv
      simpa using (congrArg (fun L => L u) (h_fderiv_left t x)).symm.trans
        (this.trans (congrArg (fun L => L v) (h_fderiv_left t x)))
    
    let e₀ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then 1 else 0)
    let e₁ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 1 then 1 else 0)
    let e₂ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then 1 else 0)
    have h_det_id : det3Vec e₀ e₁ e₂ = 1 := by
      simp [det3Vec, e₀, e₁, e₂]
    have h_det_mul : ∀ (A : R3 →L[ℝ] R3) (u v w : R3),
        det3Vec (A u) (A v) (A w) = det3Vec (A e₀) (A e₁) (A e₂) * det3Vec u v w := by
      intro A u v w
      have h_decomp : ∀ z : R3, z = z 0 • e₀ + z 1 • e₁ + z 2 • e₂ := by
        intro z; ext k; fin_cases k <;> simp [e₀, e₁, e₂]
      have hA_coord : ∀ (z : R3) (k : Fin 3),
          (A z) k = z 0 * (A e₀) k + z 1 * (A e₁) k + z 2 * (A e₂) k := by
        intro z k
        have hz : A z = z 0 • A e₀ + z 1 • A e₁ + z 2 • A e₂ := by
          conv_lhs => rw [h_decomp z]
          simp [map_add, map_smul]
        rw [hz]; simp [PiLp.add_apply, PiLp.smul_apply]
      simp only [det3Vec, hA_coord u, hA_coord v, hA_coord w]
      ring
    have hJ1_pos : ∀ x : R3,
        0 < det3Vec (fderiv ℝ (Φ.H 1) x e₀) (fderiv ℝ (Φ.H 1) x e₁) (fderiv ℝ (Φ.H 1) x e₂) := by
      intro x
      let J : ℝ → ℝ := fun t =>
        det3Vec (fderiv ℝ (Φ.H t) x e₀) (fderiv ℝ (Φ.H t) x e₁) (fderiv ℝ (Φ.H t) x e₂)
      have hJ_ne : ∀ t : ℝ, J t ≠ 0 := by
        intro t h0
        let A := fderiv ℝ (Φ.H t) x
        let B := fderiv ℝ (Φ.Hinv t) (Φ.H t x)
        have hBA : ∀ z : R3, B (A z) = z := fun z =>
          congrArg (fun L => L z) (h_fderiv_left t x)
        have h1 : (1 : ℝ) = det3Vec (B e₀) (B e₁) (B e₂) * J t := by
          calc (1 : ℝ) = det3Vec e₀ e₁ e₂ := h_det_id.symm
            _ = det3Vec (B (A e₀)) (B (A e₁)) (B (A e₂)) := by simp [hBA]
            _ = det3Vec (B e₀) (B e₁) (B e₂) * J t := h_det_mul B (A e₀) (A e₁) (A e₂)
        rw [h0, mul_zero] at h1
        exact one_ne_zero h1
      have hJ0 : J 0 = 1 := by
        simp [J, Φ.start, h_det_id]
      have hJ_cont : Continuous J := by
        have hv_cont : ∀ (v : R3) (k : Fin 3), Continuous (fun t : ℝ => fderiv ℝ (Φ.H t) x v k) := by
          intro v k
          have h_eq : ∀ t : ℝ, fderiv ℝ (Φ.H t) x v =
              fderiv ℝ (Function.uncurry Φ.H) (t, x) (0, v) := by
            intro t
            have hf := ((Φ.smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp x
              ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
            exact congrArg (fun L => L v) hf
          simp_rw [h_eq]
          exact (EuclideanSpace.proj k).continuous.comp
            ((ContinuousLinearMap.apply ℝ R3 (0, v)).continuous.comp
              (Φ.smooth.continuous_fderiv (by simp) |>.comp (continuous_id.prodMk continuous_const)))
        unfold J det3Vec
        exact (((hv_cont e₀ 0).mul (((hv_cont e₁ 1).mul (hv_cont e₂ 2)).sub
          ((hv_cont e₁ 2).mul (hv_cont e₂ 1)))).sub
          ((hv_cont e₀ 1).mul (((hv_cont e₁ 0).mul (hv_cont e₂ 2)).sub
            ((hv_cont e₁ 2).mul (hv_cont e₂ 0))))).add
          ((hv_cont e₀ 2).mul (((hv_cont e₁ 0).mul (hv_cont e₂ 1)).sub
            ((hv_cont e₁ 1).mul (hv_cont e₂ 0))))
      by_contra h_not_pos
      rw [not_lt] at h_not_pos
      have hJ1_lt : J 1 < 0 := lt_of_le_of_ne h_not_pos (hJ_ne 1)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (J 1) (J 0) := ⟨le_of_lt hJ1_lt, by linarith⟩
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' zero_le_one hJ_cont.continuousOn h0_mem
      exact hJ_ne t₀ ht₀
    
    let K_push : Knot := {
      curve := fun θ => Φ.H 1 (K₁.curve θ)
      smooth := (hH_smooth 1).comp K₁.smooth
      periodic := fun t => by simp [K₁.periodic t]
      injOn := by
        intro t₁ ht₁ t₂ ht₂ heq
        apply K₁.injOn ht₁ ht₂
        have := congrArg (Φ.Hinv 1) heq
        simpa [Φ.inv_left] using this
      immersion := by
        intro t h0
        have h_eq : deriv ((Φ.H 1) ∘ K₁.curve) t =
            fderiv ℝ (Φ.H 1) (K₁.curve t) (deriv K₁.curve t) :=
          fderiv_comp_deriv t (hH_diff 1 (K₁.curve t)) (K₁.smooth.differentiable (by simp) t)
        change deriv ((Φ.H 1) ∘ K₁.curve) t = 0 at h0
        rw [h_eq] at h0
        apply K₁.immersion t
        exact hH_fderiv_inj 1 (K₁.curve t) (by rw [h0, map_zero])
    }
    refine ⟨K_push, fun _ => rfl, ?_⟩
    
    let τ_push : ℝ × (ℝ × ℝ) → R3 := fun p => Φ.H 1 (τ₁ p)
    let Ψ₄ : R3 × ℝ → R3 × ℝ := fun q => (Φ.Hinv 1 q.1, q.2)
    let Ψ₄_inv : R3 × ℝ → R3 × ℝ := fun q => (Φ.H 1 q.1, q.2)
    let f₀_push : R3 × ℝ → R3 × ℝ := fun q => f₀ (Ψ₄ q)
    have hΨ₄_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ₄ :=
      ((hHinv_smooth 1).comp contDiff_fst).prodMk contDiff_snd
    have hΨ₄_inv_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ₄_inv :=
      ((hH_smooth 1).comp contDiff_fst).prodMk contDiff_snd
    have hΨ₄_left : ∀ q : R3 × ℝ, Ψ₄_inv (Ψ₄ q) = q :=
      fun ⟨x, s⟩ => by simp [Ψ₄, Ψ₄_inv, Φ.inv_right]
    have hΨ₄_right : ∀ q : R3 × ℝ, Ψ₄ (Ψ₄_inv q) = q :=
      fun ⟨x, s⟩ => by simp [Ψ₄, Ψ₄_inv, Φ.inv_left]
    refine ⟨τ_push, f₀_push, f₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hf₂, ?_, ?_⟩
    · exact (hH_smooth 1).comp hτ₁_smooth
    · intro θ w; simp [τ_push, hτ₁_per θ w]
    · intro θ; simp [τ_push, K_push, hτ₁_core θ]
    · intro p₁ hp₁ p₂ hp₂ heq
      apply hτ₁_inj hp₁ hp₂
      have := congrArg (Φ.Hinv 1) heq
      simpa [τ_push, Φ.inv_left] using this
    · intro θ w hw
      have hL : fderiv ℝ τ_push (θ, w) =
          (fderiv ℝ (Φ.H 1) (τ₁ (θ, w))).comp (fderiv ℝ τ₁ (θ, w)) :=
        fderiv_comp (θ, w) (hH_diff 1 (τ₁ (θ, w))) (hτ₁_smooth.differentiable (by simp) (θ, w))
      dsimp only
      rw [hL]
      simp only [ContinuousLinearMap.comp_apply]
      rw [h_det_mul]
      exact mul_pos (hJ1_pos (τ₁ (θ, w))) (hτ₁_det θ w hw)
    · 
      let γ₁ : ℝ × ℝ → R3 := fun p => Φ.H p.1 (K₁.curve p.2)
      let γ₂ : ℝ × ℝ → R3 := fun p => Φ.H p.1 (τ₁ (p.2, (1 / 2, 0)))
      have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ :=
        Φ.smooth.comp (contDiff_fst.prodMk (K₁.smooth.comp contDiff_snd))
      have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
        Φ.smooth.comp (contDiff_fst.prodMk
          (hτ₁_smooth.comp (contDiff_snd.prodMk contDiff_const)))
      have hγ₁_p : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) :=
        fun u s => by simp [γ₁, K₁.periodic s]
      have hγ₂_p : ∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t) :=
        fun u t => by dsimp only [γ₂]; rw [hτ₁_per t (1 / 2, 0)]
      have hτ₁_int_per : ∀ (x : ℝ) (w : ℝ × ℝ) (k : ℤ),
          τ₁ (x + (k : ℝ) * (2 * Real.pi), w) = τ₁ (x, w) := by
        intro x w k
        have hp : Function.Periodic (fun θ => τ₁ (θ, w)) (2 * Real.pi) := fun θ => hτ₁_per θ w
        exact hp.int_mul k x
      have h_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂ (u, t) := by
        intro u _ s t heq
        have h1 : K₁.curve s = τ₁ (t, (1 / 2, 0)) := by
          have := congrArg (Φ.Hinv u) heq
          simpa [γ₁, γ₂, Φ.inv_left] using this
        rw [← hτ₁_core s] at h1
        let P : ℝ := 2 * Real.pi
        have hP : 0 < P := by positivity
        let ks : ℤ := Int.floor (s / P)
        let kt : ℤ := Int.floor (t / P)
        let s₀ : ℝ := s - (ks : ℝ) * P
        let t₀ : ℝ := t - (kt : ℝ) * P
        have hs₀_mem : s₀ ∈ Set.Ico 0 P := by
          refine ⟨?_, ?_⟩
          · have := (le_div_iff₀ hP).mp (Int.floor_le (s / P)); linarith
          · have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s / P)); linarith
        have ht₀_mem : t₀ ∈ Set.Ico 0 P := by
          refine ⟨?_, ?_⟩
          · have := (le_div_iff₀ hP).mp (Int.floor_le (t / P)); linarith
          · have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P)); linarith
        have hs_eq : τ₁ (s₀, (0, 0)) = τ₁ (s, (0, 0)) := by
          have := hτ₁_int_per s₀ (0, 0) ks
          have hsum : s₀ + (ks : ℝ) * P = s := by linarith
          rw [hsum] at this; exact this.symm
        have ht_eq : τ₁ (t₀, (1 / 2, 0)) = τ₁ (t, (1 / 2, 0)) := by
          have := hτ₁_int_per t₀ (1 / 2, 0) kt
          have hsum : t₀ + (kt : ℝ) * P = t := by linarith
          rw [hsum] at this; exact this.symm
        have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by unfold openDisk2; norm_num
        have h12_in : ((1 / 2 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by unfold openDisk2; norm_num
        have hinj := hτ₁_inj ⟨hs₀_mem, h0_in⟩ ⟨ht₀_mem, h12_in⟩ (hs_eq.trans (h1.trans ht_eq.symm))
        have hw_eq : ((0 : ℝ), (0 : ℝ)) = (1 / 2, 0) := congrArg Prod.snd hinj
        norm_num at hw_eq
      have h_eq := h_gauss_homotopy γ₁ γ₂ hγ₁_sm hγ₁_p hγ₂_sm hγ₂_p h_disj
      have h0_g1 : (fun s => γ₁ (0, s)) = K₁.curve := by ext s; simp [γ₁, Φ.start]
      have h0_g2 : (fun t => γ₂ (0, t)) = (fun θ => τ₁ (θ, (1 / 2, 0))) := by ext t; simp [γ₂, Φ.start]
      rw [h0_g1, h0_g2, h_lk₁] at h_eq
      exact h_eq
    · exact hf₀_smooth.comp hΨ₄_smooth.contDiffOn (fun q hq => hq)
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 : Ψ₄ q₁ = Ψ₄ q₂ := @hf₀_inj (Ψ₄ q₁) hq₁ (Ψ₄ q₂) hq₂ heq
      calc q₁ = Ψ₄_inv (Ψ₄ q₁) := (hΨ₄_left q₁).symm
        _ = Ψ₄_inv (Ψ₄ q₂) := congrArg Ψ₄_inv h1
        _ = q₂ := hΨ₄_left q₂
    · intro q hq
      have hΨ_diff : DifferentiableAt ℝ Ψ₄ q := hΨ₄_smooth.differentiable (by simp) q
      have hΨ_inv_diff : DifferentiableAt ℝ Ψ₄_inv (Ψ₄ q) :=
        hΨ₄_inv_smooth.differentiable (by simp) (Ψ₄ q)
      have hf₀_d := (hf₀_bij (Ψ₄ q) hq).1
      refine ⟨hf₀_d.comp q hΨ_diff, ?_⟩
      have h_comp : fderiv ℝ f₀_push q = (fderiv ℝ f₀ (Ψ₄ q)).comp (fderiv ℝ Ψ₄ q) :=
        fderiv_comp q hf₀_d hΨ_diff
      rw [h_comp]
      apply Function.Bijective.comp (hf₀_bij (Ψ₄ q) hq).2
      have hL1 : (fderiv ℝ Ψ₄_inv (Ψ₄ q)).comp (fderiv ℝ Ψ₄ q) = ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        rw [← fderiv_comp q hΨ_inv_diff hΨ_diff]
        have heq : Ψ₄_inv ∘ Ψ₄ = id := funext hΨ₄_left
        rw [heq, fderiv_id]
      have hL2 : (fderiv ℝ Ψ₄ q).comp (fderiv ℝ Ψ₄_inv (Ψ₄ q)) = ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        have hq_eq : q = Ψ₄_inv (Ψ₄ q) := (hΨ₄_left q).symm
        conv_lhs => arg 1; rw [hq_eq]
        rw [← fderiv_comp (Ψ₄ q) (hΨ₄_smooth.differentiable (by simp) (Ψ₄_inv (Ψ₄ q))) hΨ_inv_diff]
        have heq : Ψ₄ ∘ Ψ₄_inv = id := funext hΨ₄_right
        rw [heq, fderiv_id]
      refine ⟨fun u v huv => ?_, fun y => ⟨fderiv ℝ Ψ₄_inv (Ψ₄ q) y, ?_⟩⟩
      · have := congrArg (fderiv ℝ Ψ₄_inv (Ψ₄ q)) huv
        simpa using (congrArg (fun L => L u) hL1).symm.trans (this.trans (congrArg (fun L => L v) hL1))
      · exact congrArg (fun L => L y) hL2
    · intro θ r hr w hw
      rw [h_glue θ r hr w hw]
      simp [f₀_push, Ψ₄, τ_push, Φ.inv_left]
    · intro q hq p hp heq
      exact h_quot (Ψ₄ q) hq p hp heq
  have h_s4_s5 : ∀ (J K : Knot),
      Set.range J.curve = Set.range K.curve →
      ZeroTraceEmbedsInR4 J →
      ZeroTraceEmbedsInR4 K := by
    intro J K h_range h_trace
    let P : ℝ := 2 * Real.pi
    have hP : 0 < P := by positivity
    let projR3 : Fin 3 → (R3 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
    
    have h_curve_deriv_smooth : ∀ (f : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) f →
        ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
      intro f hf
      let app1 : (ℝ →L[ℝ] R3) →L[ℝ] R3 := ContinuousLinearMap.apply ℝ R3 1
      have heq : deriv f = fun x => app1 (fderiv ℝ f x) :=
        funext fun x => ((hf.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv
      rw [heq]
      exact app1.contDiff.comp (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have h_deriv_per : ∀ (f : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) f →
        Function.Periodic f P → Function.Periodic (deriv f) P := by
      intro f hf hper x
      have hp : HasDerivAt (fun y : ℝ => y + P) 1 x := (hasDerivAt_id' x).add_const P
      have hd : HasDerivAt (fun y => f (y + P)) (deriv f (x + P)) x :=
        ((hf.differentiable (by simp) (x + P)).hasDerivAt.scomp x hp).congr_deriv (one_smul ℝ _)
      have hfun : (fun y => f (y + P)) = f := funext hper
      rw [hfun] at hd
      exact hd.deriv.symm
    let modP : ℝ → ℝ := fun s => s - (Int.floor (s / P) : ℝ) * P
    have hmodP_mem : ∀ s : ℝ, modP s ∈ Set.Ico 0 P := by
      intro s
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hP).mp (Int.floor_le (s / P)); linarith
      · have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s / P)); linarith
    have hmodP_add : ∀ s : ℝ, modP s + (Int.floor (s / P) : ℝ) * P = s := by
      intro s; dsimp [modP]; ring
    
    have h_reparam : ∃ (σ : ℝ → ℝ) (sgn : ℝ),
        (sgn = 1 ∨ sgn = -1) ∧
        ContDiff ℝ (⊤ : ℕ∞) σ ∧
        (∀ θ : ℝ, J.curve (σ θ) = K.curve θ) ∧
        (∀ θ : ℝ, σ (θ + P) = σ θ + sgn * P) ∧
        (∀ θ : ℝ, 0 < sgn * deriv σ θ) := by
      have hJ_per : Function.Periodic J.curve P := J.periodic
      have hK_per : Function.Periodic K.curve P := K.periodic
      have hJd_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv J.curve) := h_curve_deriv_smooth J.curve J.smooth
      have hKd_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv K.curve) := h_curve_deriv_smooth K.curve K.smooth
      have hJd_per : Function.Periodic (deriv J.curve) P := h_deriv_per J.curve J.smooth hJ_per
      have hKd_per : Function.Periodic (deriv K.curve) P := h_deriv_per K.curve K.smooth hK_per
      have hJ_modP : ∀ s : ℝ, J.curve (modP s) = J.curve s := by
        intro s
        have := hJ_per.int_mul (Int.floor (s / P)) (modP s)
        rw [hmodP_add s] at this
        exact this.symm
      have hJ_eq_iff : ∀ s₁ s₂ : ℝ, J.curve s₁ = J.curve s₂ ↔ ∃ k : ℤ, s₁ - s₂ = (k : ℝ) * P := by
        intro s₁ s₂
        constructor
        · intro heq
          have hm : modP s₁ = modP s₂ := J.injOn (hmodP_mem s₁) (hmodP_mem s₂)
            ((hJ_modP s₁).trans (heq.trans (hJ_modP s₂).symm))
          refine ⟨Int.floor (s₁ / P) - Int.floor (s₂ / P), ?_⟩
          push_cast
          have h1 := hmodP_add s₁; have h2 := hmodP_add s₂
          linarith
        · rintro ⟨k, hk⟩
          have hs : s₁ = s₂ + (k : ℝ) * P := by linarith
          rw [hs]; exact hJ_per.int_mul k s₂
      have h_ex : ∀ θ : ℝ, ∃ s : ℝ, J.curve s = K.curve θ := by
        intro θ
        have hmem : K.curve θ ∈ Set.range J.curve := by rw [h_range]; exact ⟨θ, rfl⟩
        exact hmem
      let s₀ : ℝ → ℝ := fun θ => modP (Classical.choose (h_ex θ))
      have hs₀_mem : ∀ θ : ℝ, s₀ θ ∈ Set.Ico 0 P := fun θ => hmodP_mem _
      have hs₀_eq : ∀ θ : ℝ, J.curve (s₀ θ) = K.curve θ :=
        fun θ => (hJ_modP _).trans (Classical.choose_spec (h_ex θ))
      have hs₀_per : ∀ θ : ℝ, s₀ (θ + P) = s₀ θ := by
        intro θ
        exact J.injOn (hs₀_mem (θ + P)) (hs₀_mem θ)
          ((hs₀_eq (θ + P)).trans ((K.periodic θ).trans (hs₀_eq θ).symm))
      
      have h_loc : ∀ θ₀ : ℝ, ∃ (ε₀ : ℝ) (s_loc : ℝ → ℝ),
          0 < ε₀ ∧
          ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
            ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ ∧
            J.curve (s_loc θ) = K.curve θ ∧
            ∃ k : ℤ, s_loc θ - s₀ θ = (k : ℝ) * P := by
        intro θ₀
        let s_star : ℝ := s₀ θ₀
        have hv_ne : deriv J.curve s_star ≠ 0 := J.immersion s_star
        have ⟨i, hi_ne⟩ : ∃ i : Fin 3, deriv J.curve s_star i ≠ 0 := by
          by_contra h; push Not at h; apply hv_ne; ext k; simp [h k]
        let g : ℝ → ℝ := fun s => projR3 i (J.curve s)
        have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := (projR3 i).contDiff.comp J.smooth
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (deriv J.curve s i) s :=
          fun s => (projR3 i).hasFDerivAt.comp_hasDerivAt s
            (J.smooth.differentiable (by simp) s).hasDerivAt
        let f' : ℝ ≃L[ℝ] ℝ :=
          ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv J.curve s_star i) hi_ne)
        have hf' : HasFDerivAt g (f' : ℝ →L[ℝ] ℝ) s_star := by
          have hd := hasDerivAt_iff_hasFDerivAt.mp (hg_deriv s_star)
          convert hd using 1
          ext
          simp [f', ContinuousLinearEquiv.unitsEquivAut]
        let φ : OpenPartialHomeomorph ℝ ℝ :=
          hg_smooth.contDiffAt.toOpenPartialHomeomorph g hf' (by simp)
        have hφ_coe : (φ : ℝ → ℝ) = g := rfl
        have hs_star_src : s_star ∈ φ.source :=
          hg_smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp)
        let S_good : Set ℝ := φ.source ∩ {s : ℝ | deriv J.curve s i ≠ 0}
        have hS_open : IsOpen S_good :=
          φ.open_source.inter
            (isOpen_ne.preimage ((projR3 i).continuous.comp hJd_smooth.continuous))
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hS_open s_star ⟨hs_star_src, hi_ne⟩
        let δ₀ : ℝ := min r₁ (Real.pi / 4)
        have hδ₀_pos : 0 < δ₀ := lt_min hr₁_pos (by positivity)
        have hδ₀_le_r₁ : δ₀ ≤ r₁ := min_le_left _ _
        have hδ₀_le_pi4 : δ₀ ≤ Real.pi / 4 := min_le_right _ _
        let U_s : Set ℝ := Set.Ioo (s_star - δ₀) (s_star + δ₀)
        have hU_sub : U_s ⊆ S_good := by
          intro s hs
          apply hr₁_sub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        let C_far : Set ℝ := Set.Icc (s_star + δ₀) (s_star + P - δ₀)
        have hC_ne : C_far.Nonempty := Set.nonempty_Icc.mpr (by dsimp [P]; linarith [Real.pi_pos])
        obtain ⟨s_m, hs_m_mem, hs_m_min⟩ := isCompact_Icc.exists_isMinOn hC_ne
          ((J.smooth.continuous.sub continuous_const).norm.continuousOn)
        let η₀ : ℝ := ‖J.curve s_m - K.curve θ₀‖
        have hη₀_pos : 0 < η₀ := by
          by_contra h_le; rw [not_lt] at h_le
          have h_eq0 : ‖J.curve s_m - K.curve θ₀‖ = 0 := le_antisymm h_le (norm_nonneg _)
          have hJ_eq : J.curve s_m = J.curve s_star :=
            (sub_eq_zero.mp (norm_eq_zero.mp h_eq0)).trans (hs₀_eq θ₀).symm
          obtain ⟨k, hk⟩ := (hJ_eq_iff s_m s_star).mp hJ_eq
          have hlo : 0 < (k : ℝ) * P := by linarith [hs_m_mem.1]
          have hhi : (k : ℝ) * P < 1 * P := by linarith [hs_m_mem.2]
          have hk_pos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_left hlo (le_of_lt hP)
          have hk_lt1 : (k : ℝ) < (1 : ℝ) := lt_of_mul_lt_mul_right hhi (le_of_lt hP)
          have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
          have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt1
          omega
        let W_y : Set ℝ := φ.target ∩ φ.symm ⁻¹' U_s
        have hWy_open : IsOpen W_y :=
          φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_Ioo
        have hy₀_mem : K.curve θ₀ i ∈ W_y := by
          have hy_eq : K.curve θ₀ i = φ s_star := by
            rw [hφ_coe]; dsimp [g, projR3]; rw [hs₀_eq θ₀]
          rw [hy_eq]
          refine ⟨φ.map_source hs_star_src, ?_⟩
          change φ.symm (φ s_star) ∈ U_s
          rw [φ.left_inv hs_star_src]
          exact ⟨by linarith, by linarith⟩
        let V_θ : Set ℝ := {θ : ℝ | K.curve θ i ∈ W_y} ∩ {θ : ℝ | ‖K.curve θ - K.curve θ₀‖ < η₀}
        have hV_open : IsOpen V_θ :=
          (hWy_open.preimage ((projR3 i).continuous.comp K.smooth.continuous)).inter
            (isOpen_lt ((K.smooth.continuous.sub continuous_const).norm) continuous_const)
        have hθ₀_V : θ₀ ∈ V_θ := ⟨hy₀_mem, by simp [hη₀_pos]⟩
        obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.isOpen_iff.mp hV_open θ₀ hθ₀_V
        let s_loc : ℝ → ℝ := fun θ => φ.symm (projR3 i (K.curve θ))
        refine ⟨ε₀, s_loc, hε₀_pos, ?_⟩
        intro θ hθ
        have hθ_V : θ ∈ V_θ := by
          apply hε₀_sub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rcases hθ_V with ⟨⟨hy_tgt, hsloc_U⟩, hdist_lt⟩
        change ‖K.curve θ - K.curve θ₀‖ < η₀ at hdist_lt
        have hsloc_good : s_loc θ ∈ S_good := hU_sub hsloc_U
        have hsymm_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm (projR3 i (K.curve θ)) := by
          apply φ.contDiffAt_symm_deriv hsloc_good.2 hy_tgt
          · rw [hφ_coe]; exact hg_deriv (s_loc θ)
          · rw [hφ_coe]; exact hg_smooth.contDiffAt
        have hsloc_cd : ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ :=
          hsymm_cd.comp θ (((projR3 i).contDiff.comp K.smooth).contDiffAt)
        
        let d : ℝ := modP (s₀ θ - s_star)
        let m : ℤ := Int.floor ((s₀ θ - s_star) / P)
        have hd_mem : d ∈ Set.Ico 0 P := hmodP_mem _
        have hd_eq : s_star + d = s₀ θ + ((-m : ℤ) : ℝ) * P := by
          have := hmodP_add (s₀ θ - s_star)
          dsimp [d, m] at this ⊢
          push_cast
          linarith
        have hJ_sd : J.curve (s_star + d) = K.curve θ := by
          rw [hd_eq, hJ_per.int_mul (-m) (s₀ θ), hs₀_eq θ]
        have h_not_far : s_star + d ∉ C_far := by
          intro hmem
          have hmin : η₀ ≤ ‖J.curve (s_star + d) - K.curve θ₀‖ := hs_m_min hmem
          rw [hJ_sd] at hmin
          linarith
        have hd_cases : d < δ₀ ∨ P - δ₀ < d := by
          by_contra h_neither; push Not at h_neither
          apply h_not_far
          exact ⟨by linarith [h_neither.1], by linarith [h_neither.2]⟩
        rcases hd_cases with hd_lo | hd_hi
        · have hs'_U : s_star + d ∈ U_s := ⟨by linarith [hd_mem.1], by linarith⟩
          have hs'_src : s_star + d ∈ φ.source := (hU_sub hs'_U).1
          have hφ_eq : φ (s_star + d) = projR3 i (K.curve θ) := by
            rw [hφ_coe]; dsimp [g]; rw [hJ_sd]
          have hsloc_val : s_loc θ = s_star + d := by
            dsimp [s_loc]; rw [← hφ_eq, φ.left_inv hs'_src]
          refine ⟨hsloc_cd, ?_, -m, ?_⟩
          · rw [hsloc_val, hJ_sd]
          · rw [hsloc_val]; linarith [hd_eq]
        · have hs'_U : s_star + d - P ∈ U_s := ⟨by linarith, by linarith [hd_mem.2]⟩
          have hs'_src : s_star + d - P ∈ φ.source := (hU_sub hs'_U).1
          have hJ_s' : J.curve (s_star + d - P) = K.curve θ := by
            have := hJ_per.int_mul (-1) (s_star + d)
            push_cast at this
            have he : s_star + d + -1 * P = s_star + d - P := by ring
            rw [he] at this
            exact this.trans hJ_sd
          have hφ_eq : φ (s_star + d - P) = projR3 i (K.curve θ) := by
            rw [hφ_coe]; dsimp [g]; rw [hJ_s']
          have hsloc_val : s_loc θ = s_star + d - P := by
            dsimp [s_loc]; rw [← hφ_eq, φ.left_inv hs'_src]
          refine ⟨hsloc_cd, ?_, -m - 1, ?_⟩
          · rw [hsloc_val, hJ_s']
          · rw [hsloc_val]; push_cast; linarith [hd_eq]
      
      let V : ℝ → R3 := fun θ => deriv J.curve (s₀ θ)
      have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V := by
        rw [contDiff_iff_contDiffAt]
        intro θ₀
        obtain ⟨ε₀, s_loc, hε₀_pos, hsloc⟩ := h_loc θ₀
        have h_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => deriv J.curve (s_loc θ)) θ₀ :=
          hJd_smooth.contDiffAt.comp θ₀ (hsloc θ₀ ⟨by linarith, by linarith⟩).1
        apply h_cd.congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - ε₀ < θ₀) (by linarith : θ₀ < θ₀ + ε₀)]
          with θ hθ
        obtain ⟨k, hk⟩ := (hsloc θ hθ).2.2
        have hs_eq : s_loc θ = s₀ θ + (k : ℝ) * P := by linarith
        dsimp [V]
        rw [hs_eq, hJd_per.int_mul k (s₀ θ)]
      have hV_ne : ∀ θ : ℝ, V θ ≠ 0 := fun θ => J.immersion (s₀ θ)
      have hV_per : Function.Periodic V P := fun θ => by dsimp [V]; rw [hs₀_per θ]
      have h_inner_eq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
        intro u v
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [mul_comm]
      have h_norm_sq : ∀ v : R3, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        intro v
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      let ω : ℝ → ℝ := fun θ => inner ℝ (deriv K.curve θ) (V θ) / ‖V θ‖ ^ 2
      have hV_sq_ne : ∀ θ : ℝ, ‖V θ‖ ^ 2 ≠ 0 :=
        fun θ => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hV_ne θ))
      have hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω := by
        have h_eq : ω = fun θ =>
            (deriv K.curve θ 0 * V θ 0 + deriv K.curve θ 1 * V θ 1 + deriv K.curve θ 2 * V θ 2) /
            (V θ 0 ^ 2 + V θ 1 ^ 2 + V θ 2 ^ 2) := by
          ext θ; dsimp [ω]; rw [h_inner_eq, h_norm_sq]
        rw [h_eq]
        have hk : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun θ => deriv K.curve θ i) :=
          fun i => (projR3 i).contDiff.comp hKd_smooth
        have hv : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun θ => V θ i) :=
          fun i => (projR3 i).contDiff.comp hV_smooth
        refine ContDiff.div ?_ ?_ (fun θ => by rw [← h_norm_sq]; exact hV_sq_ne θ)
        · exact (((hk 0).mul (hv 0)).add ((hk 1).mul (hv 1))).add ((hk 2).mul (hv 2))
        · exact (((hv 0).pow 2).add ((hv 1).pow 2)).add ((hv 2).pow 2)
      have hω_per : Function.Periodic ω P := by
        intro θ; dsimp [ω]; rw [hKd_per θ, hV_per θ]
      
      have hsloc_deriv_ω : ∀ (θ₀ : ℝ) (ε₀ : ℝ) (s_loc : ℝ → ℝ),
          (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
            ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ ∧
            J.curve (s_loc θ) = K.curve θ ∧
            ∃ k : ℤ, s_loc θ - s₀ θ = (k : ℝ) * P) →
          ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), HasDerivAt s_loc (ω θ) θ ∧ ω θ ≠ 0 := by
        intro θ₀ ε₀ s_loc hsloc θ hθ
        have hcd := (hsloc θ hθ).1
        have hd_sloc : HasDerivAt s_loc (deriv s_loc θ) θ :=
          (hcd.differentiableAt (by simp)).hasDerivAt
        have hd_comp1 : HasDerivAt (fun x => J.curve (s_loc x))
            (deriv s_loc θ • deriv J.curve (s_loc θ)) θ :=
          (J.smooth.differentiable (by simp) (s_loc θ)).hasDerivAt.scomp θ hd_sloc
        have hd_comp2 : HasDerivAt (fun x => J.curve (s_loc x)) (deriv K.curve θ) θ := by
          apply (K.smooth.differentiable (by simp) θ).hasDerivAt.congr_of_eventuallyEq
          filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
          exact (hsloc x hx).2.1
        have h_vel_eq : deriv K.curve θ = deriv s_loc θ • V θ := by
          obtain ⟨k, hk⟩ := (hsloc θ hθ).2.2
          have hs_eq : s_loc θ = s₀ θ + (k : ℝ) * P := by linarith
          have hV_eq : deriv J.curve (s_loc θ) = V θ := by
            dsimp [V]; rw [hs_eq, hJd_per.int_mul k (s₀ θ)]
          rw [← hV_eq]
          exact hd_comp2.unique hd_comp1
        have h_ds_eq : deriv s_loc θ = ω θ := by
          dsimp [ω]
          rw [h_vel_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
          exact (mul_div_cancel_right₀ (deriv s_loc θ) (hV_sq_ne θ)).symm
        rw [h_ds_eq] at hd_sloc h_vel_eq
        refine ⟨hd_sloc, ?_⟩
        intro h0
        rw [h0, zero_smul] at h_vel_eq
        exact K.immersion θ h_vel_eq
      have hω_ne : ∀ θ : ℝ, ω θ ≠ 0 := by
        intro θ
        obtain ⟨ε₀, s_loc, hε₀_pos, hsloc⟩ := h_loc θ
        exact (hsloc_deriv_ω θ ε₀ s_loc hsloc θ ⟨by linarith, by linarith⟩).2
      
      let σ : ℝ → ℝ := fun θ => s₀ 0 + ∫ u in (0 : ℝ)..θ, ω u
      have hσ_deriv : ∀ θ : ℝ, HasDerivAt σ (ω θ) θ := by
        intro θ
        simpa [σ] using (intervalIntegral.integral_hasDerivAt_right
          (hω_smooth.continuous.intervalIntegrable 0 θ)
          (hω_smooth.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
          hω_smooth.continuous.continuousAt).const_add (s₀ 0)
      have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ := by
        have h_top : ((⊤ : ℕ∞) : WithTop ℕ∞) = (⊤ : ℕ∞) + 1 := by simp
        rw [h_top, contDiff_succ_iff_deriv]
        refine ⟨fun θ => (hσ_deriv θ).differentiableAt, by simp, ?_⟩
        have heq : deriv σ = ω := funext fun θ => (hσ_deriv θ).deriv
        rwa [heq]
      
      have hσ_curve : ∀ θ : ℝ, J.curve (σ θ) = K.curve θ := by
        let E : Set ℝ := {θ : ℝ | J.curve (σ θ) = K.curve θ}
        have h0_E : (0 : ℝ) ∈ E := by
          dsimp [E, σ]; rw [intervalIntegral.integral_same, add_zero]; exact hs₀_eq 0
        have hE_closed : IsClosed E :=
          isClosed_eq (J.smooth.continuous.comp hσ_smooth.continuous) K.smooth.continuous
        have hE_open : IsOpen E := by
          rw [isOpen_iff_mem_nhds]
          intro θ₀ hθ₀_E
          obtain ⟨ε₀, s_loc, hε₀_pos, hsloc⟩ := h_loc θ₀
          filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - ε₀ < θ₀) (by linarith : θ₀ < θ₀ + ε₀)]
            with θ hθ
          have hθ₀_Ioo : θ₀ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) := ⟨by linarith, by linarith⟩
          have h_diff_const : σ θ - s_loc θ = σ θ₀ - s_loc θ₀ := by
            let φ_d : ℝ → ℝ := fun x => σ x - s_loc x
            have hφ_d : ∀ x ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), HasDerivAt φ_d 0 x := by
              intro x hx
              convert (hσ_deriv x).sub (hsloc_deriv_ω θ₀ ε₀ s_loc hsloc x hx).1 using 1
              ring
            rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
            · have hIcc : Set.Icc θ θ₀ ⊆ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) :=
                fun x hx => ⟨by linarith [hθ.1, hx.1], by linarith [hθ₀_Ioo.2, hx.2]⟩
              obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ_d (fun _ => 0) hlt
                (fun x hx => (hφ_d x (hIcc hx)).continuousAt.continuousWithinAt)
                (fun x hx => hφ_d x (hIcc (Set.Ioo_subset_Icc_self hx)))
              have hsub : φ_d θ₀ - φ_d θ = 0 :=
                (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith)
              linarith
            · rfl
            · have hIcc : Set.Icc θ₀ θ ⊆ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) :=
                fun x hx => ⟨by linarith [hθ₀_Ioo.1, hx.1], by linarith [hθ.2, hx.2]⟩
              obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ_d (fun _ => 0) hgt
                (fun x hx => (hφ_d x (hIcc hx)).continuousAt.continuousWithinAt)
                (fun x hx => hφ_d x (hIcc (Set.Ioo_subset_Icc_self hx)))
              have hsub : φ_d θ - φ_d θ₀ = 0 :=
                (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith)
              linarith
          have hJ_θ₀ : J.curve (σ θ₀) = J.curve (s_loc θ₀) :=
            hθ₀_E.trans (hsloc θ₀ hθ₀_Ioo).2.1.symm
          obtain ⟨k, hk⟩ := (hJ_eq_iff (σ θ₀) (s_loc θ₀)).mp hJ_θ₀
          have hσ_eq : σ θ = s_loc θ + (k : ℝ) * P := by linarith
          dsimp [E]
          rw [hσ_eq, hJ_per.int_mul k (s_loc θ)]
          exact (hsloc θ hθ).2.1
        have h_univ : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨0, h0_E⟩
        intro θ
        exact Set.eq_univ_iff_forall.mp h_univ θ
      
      have h_shift_const : ∀ θ : ℝ, σ (θ + P) - σ θ = σ P - σ 0 := by
        let Δ : ℝ → ℝ := fun x => σ (x + P) - σ x
        have hΔ : ∀ x : ℝ, HasDerivAt Δ 0 x := by
          intro x
          have hp : HasDerivAt (fun y : ℝ => y + P) 1 x := (hasDerivAt_id' x).add_const P
          have hd0 := (hσ_deriv (x + P)).scomp x hp
          have hd1 : HasDerivAt (fun y => σ (y + P)) (ω (x + P)) x :=
            hd0.congr_deriv (one_smul ℝ _)
          rw [hω_per x] at hd1
          exact (hd1.sub (hσ_deriv x)).congr_deriv (sub_self _)
        intro θ
        have := is_const_of_deriv_eq_zero (fun x => (hΔ x).differentiableAt)
          (fun x => (hΔ x).deriv) θ 0
        simpa [Δ] using this
      obtain ⟨m_per, hm_per⟩ : ∃ m : ℤ, σ P - σ 0 = (m : ℝ) * P := by
        apply (hJ_eq_iff (σ P) (σ 0)).mp
        rw [hσ_curve P, hσ_curve 0]
        simpa [P] using K.periodic 0
      
      rcases lt_or_gt_of_ne (hω_ne 0) with hω0_neg | hω0_pos
      · have hω_neg : ∀ θ : ℝ, ω θ < 0 := by
          intro θ
          by_contra h_ge; rw [not_lt] at h_ge
          have h_gt : 0 < ω θ := lt_of_le_of_ne h_ge (hω_ne θ).symm
          rcases le_total 0 θ with h0θ | hθ0
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0θ hω_smooth.continuous.continuousOn
              ⟨le_of_lt hω0_neg, le_of_lt h_gt⟩
            exact hω_ne c hc
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hθ0 hω_smooth.continuous.continuousOn
              ⟨le_of_lt hω0_neg, le_of_lt h_gt⟩
            exact hω_ne c hc
        have h_anti : StrictAnti σ := strictAnti_of_deriv_neg
          (fun θ => by rw [(hσ_deriv θ).deriv]; exact hω_neg θ)
        have hm_lt0 : m_per < 0 := by
          have hlt : σ P - σ 0 < 0 := sub_neg.mpr (h_anti hP)
          rw [hm_per] at hlt
          have : (m_per : ℝ) < 0 := neg_of_mul_neg_left hlt (le_of_lt hP)
          exact_mod_cast this
        have hm_eq : m_per = -1 := by
          by_contra hne
          have hm_le2 : m_per ≤ -2 := by omega
          have h_val_lt : σ P < σ 0 - P := by
            have : (m_per : ℝ) ≤ -2 := by exact_mod_cast hm_le2
            nlinarith [hm_per, hP]
          have h_mem : σ 0 - P ∈ Set.Icc (σ P) (σ 0) := ⟨le_of_lt h_val_lt, by linarith⟩
          obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc' (le_of_lt hP)
            hσ_smooth.continuous.continuousOn h_mem
          have ht_ne0 : t ≠ 0 := by intro h0; subst h0; linarith
          have ht_neP : t ≠ P := by intro h1; subst h1; linarith
          have ht_Ico : t ∈ Set.Ico 0 P := ⟨ht_Icc.1, lt_of_le_of_ne ht_Icc.2 ht_neP⟩
          have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 P := ⟨le_refl 0, hP⟩
          have hK_eq : K.curve t = K.curve 0 := by
            rw [← hσ_curve t, ← hσ_curve 0, ht_eq]
            have := hJ_per.int_mul (-1) (σ 0)
            push_cast at this
            have he : σ 0 + -1 * P = σ 0 - P := by ring
            rwa [he] at this
          exact ht_ne0 (K.injOn ht_Ico h0_Ico hK_eq)
        refine ⟨σ, -1, Or.inr rfl, hσ_smooth, hσ_curve, ?_, ?_⟩
        · intro θ
          have := h_shift_const θ
          rw [hm_per, hm_eq] at this
          push_cast at this
          linarith
        · intro θ
          rw [(hσ_deriv θ).deriv]
          linarith [hω_neg θ]
      · have hω_pos : ∀ θ : ℝ, 0 < ω θ := by
          intro θ
          by_contra h_le; rw [not_lt] at h_le
          have h_lt : ω θ < 0 := lt_of_le_of_ne h_le (hω_ne θ)
          rcases le_total 0 θ with h0θ | hθ0
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0θ hω_smooth.continuous.continuousOn
              ⟨le_of_lt h_lt, le_of_lt hω0_pos⟩
            exact hω_ne c hc
          · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hθ0 hω_smooth.continuous.continuousOn
              ⟨le_of_lt h_lt, le_of_lt hω0_pos⟩
            exact hω_ne c hc
        have h_mono : StrictMono σ := strictMono_of_deriv_pos
          (fun θ => by rw [(hσ_deriv θ).deriv]; exact hω_pos θ)
        have hm_gt0 : 0 < m_per := by
          have hgt : 0 < σ P - σ 0 := sub_pos.mpr (h_mono hP)
          rw [hm_per] at hgt
          have : (0 : ℝ) < (m_per : ℝ) := pos_of_mul_pos_left hgt (le_of_lt hP)
          exact_mod_cast this
        have hm_eq : m_per = 1 := by
          by_contra hne
          have hm_ge2 : 2 ≤ m_per := by omega
          have h_val_gt : σ 0 + P < σ P := by
            have : (2 : ℝ) ≤ (m_per : ℝ) := by exact_mod_cast hm_ge2
            nlinarith [hm_per, hP]
          have h_mem : σ 0 + P ∈ Set.Icc (σ 0) (σ P) := ⟨by linarith, le_of_lt h_val_gt⟩
          obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (le_of_lt hP)
            hσ_smooth.continuous.continuousOn h_mem
          have ht_ne0 : t ≠ 0 := by intro h0; subst h0; linarith
          have ht_neP : t ≠ P := by intro h1; subst h1; linarith
          have ht_Ico : t ∈ Set.Ico 0 P := ⟨ht_Icc.1, lt_of_le_of_ne ht_Icc.2 ht_neP⟩
          have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 P := ⟨le_refl 0, hP⟩
          have hK_eq : K.curve t = K.curve 0 := by
            rw [← hσ_curve t, ← hσ_curve 0, ht_eq, hJ_per (σ 0)]
          exact ht_ne0 (K.injOn ht_Ico h0_Ico hK_eq)
        refine ⟨σ, 1, Or.inl rfl, hσ_smooth, hσ_curve, ?_, ?_⟩
        · intro θ
          have := h_shift_const θ
          rw [hm_per, hm_eq] at this
          push_cast at this
          linarith
        · intro θ
          rw [(hσ_deriv θ).deriv]
          linarith [hω_pos θ]
    
    have h_pos_reparam : ∀ (J₀ K₀ : Knot) (σ₀ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) σ₀ →
        (∀ θ : ℝ, J₀.curve (σ₀ θ) = K₀.curve θ) →
        (∀ θ : ℝ, σ₀ (θ + P) = σ₀ θ + P) →
        (∀ θ : ℝ, 0 < deriv σ₀ θ) →
        ZeroTraceEmbedsInR4 J₀ →
        ZeroTraceEmbedsInR4 K₀ := by
      intro J₀ K₀ σ₀ hσ₀_smooth hσ₀_curve hσ₀_per hσ₀_deriv hJ₀_trace
      rcases hJ₀_trace with ⟨τ, f₀, f₂, ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩,
        hf₀, ⟨hf₂_smooth, hf₂_inj, hf₂_bij⟩, h_glue, h_quot⟩
      
      have h_polar_rec : ∀ z : ℝ × ℝ,
          polarRadius z * Real.cos (polarAngle z) = z.1 ∧
          polarRadius z * Real.sin (polarAngle z) = z.2 := by
        intro z
        by_cases hz : z = (0, 0)
        · subst hz; simp [polarRadius]
        · have hr_sq : z.1 ^ 2 + z.2 ^ 2 > 0 := by
            by_contra h_le
            apply hz
            ext <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
          have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hr_sq
          have hr2 : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (le_of_lt hr_sq)
          unfold polarAngle
          split_ifs with h1 h2 h3
          · rw [Real.cos_arctan, Real.sin_arctan]
            have hsq : 1 + (z.2 / z.1) ^ 2 = (polarRadius z / z.1) ^ 2 := by
              field_simp [ne_of_gt h1]; linarith
            rw [hsq, Real.sqrt_sq (by positivity)]
            constructor <;> field_simp [ne_of_gt h1, ne_of_gt hr_pos]
          · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
            have hsq : 1 + (z.1 / z.2) ^ 2 = (polarRadius z / z.2) ^ 2 := by
              field_simp [ne_of_gt h2]; linarith
            rw [hsq, Real.sqrt_sq (by positivity)]
            constructor <;> field_simp [ne_of_gt h2, ne_of_gt hr_pos]
          · rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
            have hsq : 1 + (z.2 / z.1) ^ 2 = (polarRadius z / (-z.1)) ^ 2 := by
              field_simp [ne_of_lt h3]; linarith
            have hdiv_nn : 0 ≤ polarRadius z / (-z.1) := div_nonneg (le_of_lt hr_pos) (by linarith)
            rw [hsq, Real.sqrt_sq hdiv_nn]
            constructor <;> field_simp [ne_of_lt h3, ne_of_gt hr_pos]
          · have hz1 : z.1 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
            have hz2 : z.2 < 0 := lt_of_le_of_ne (not_lt.mp h2) (fun h => hz (Prod.ext hz1 h))
            have hr_val : polarRadius z = -z.2 := by
              dsimp [polarRadius]; rw [hz1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
                abs_of_neg hz2]
            simp [hz1, hr_val]
      have h_angle_diff : ∀ α β : ℝ,
          Real.cos α = Real.cos β → Real.sin α = Real.sin β →
          ∃ k : ℤ, α = β + (k : ℝ) * P := by
        intro α β hcos hsin
        have hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I]
          simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        refine ⟨k, ?_⟩
        have hk' : ((α : ℝ) : ℂ) * Complex.I = ((β + (k : ℝ) * P : ℝ) : ℂ) * Complex.I := by
          dsimp [P]; push_cast; linear_combination hk
        exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hk')
      have h_polar_smooth : ∀ (G : ℝ × ℝ → ℝ × ℝ),
          ContDiff ℝ (⊤ : ℕ∞) G →
          (∀ r θ : ℝ, G (r, θ + P) = G (r, θ)) →
          ∀ z : ℝ × ℝ, z ≠ (0, 0) →
          ContDiffAt ℝ (⊤ : ℕ∞) (fun w => G (polarRadius w, polarAngle w)) z := by
        intro G hG hG_per z hz
        have hG_int : ∀ (r θ : ℝ) (k : ℤ), G (r, θ + (k : ℝ) * P) = G (r, θ) := by
          intro r θ k
          have hp : Function.Periodic (fun t => G (r, t)) P := fun t => hG_per r t
          exact hp.int_mul k θ
        have hr_cd : ∀ w : ℝ × ℝ, w ≠ (0, 0) → ContDiffAt ℝ (⊤ : ℕ∞) polarRadius w := by
          intro w hw
          have hpos : w.1 ^ 2 + w.2 ^ 2 ≠ 0 := by
            intro h0
            apply hw
            exact Prod.ext (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
              (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
          exact ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hpos
        by_cases hz1_pos : 0 < z.1
        · have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun w : ℝ × ℝ => G (polarRadius w, Real.arctan (w.2 / w.1))) z :=
            hG.contDiffAt.comp z ((hr_cd z hz).prodMk
              (Real.contDiff_arctan.contDiffAt.comp z (contDiffAt_snd.div contDiffAt_fst (ne_of_gt hz1_pos))))
          apply hcd.congr_of_eventuallyEq
          filter_upwards [isOpen_lt continuous_const continuous_fst |>.mem_nhds hz1_pos] with w hw
          have hw_pos : 0 < w.1 := hw
          simp [polarAngle, hw_pos]
        · by_cases hz2_pos : 0 < z.2
          · have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
                (fun w : ℝ × ℝ => G (polarRadius w, Real.pi / 2 - Real.arctan (w.1 / w.2))) z :=
              hG.contDiffAt.comp z ((hr_cd z hz).prodMk
                (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z
                  (contDiffAt_fst.div contDiffAt_snd (ne_of_gt hz2_pos)))))
            apply hcd.congr_of_eventuallyEq
            filter_upwards [isOpen_lt continuous_const continuous_snd |>.mem_nhds hz2_pos] with w hw
            have hw_pos : 0 < w.2 := hw
            have h_ang : polarAngle w = Real.pi / 2 - Real.arctan (w.1 / w.2) := by
              unfold polarAngle
              split_ifs with h1
              · have := Real.arctan_inv_of_pos (div_pos h1 hw_pos)
                rwa [inv_div] at this
              · rfl
            simp [h_ang]
          · by_cases hz1_neg : z.1 < 0
            · have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun w : ℝ × ℝ => G (polarRadius w, Real.pi + Real.arctan (w.2 / w.1))) z :=
                hG.contDiffAt.comp z ((hr_cd z hz).prodMk
                  (contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp z
                    (contDiffAt_snd.div contDiffAt_fst (ne_of_lt hz1_neg)))))
              apply hcd.congr_of_eventuallyEq
              filter_upwards [isOpen_lt continuous_fst continuous_const |>.mem_nhds hz1_neg] with w hw
              have hw_neg : w.1 < 0 := hw
              have h_ang : polarAngle w = Real.pi + Real.arctan (w.2 / w.1) := by
                unfold polarAngle
                have hn1 : ¬ (0 < w.1) := not_lt.mpr (le_of_lt hw_neg)
                simp only [hn1, hw_neg, ↓reduceIte]
                split_ifs with h2
                · have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hw_neg h2)
                  rw [inv_div] at this
                  linarith
                · rfl
              simp [h_ang]
            · have hz1_0 : z.1 = 0 := le_antisymm (not_lt.mp hz1_pos) (not_lt.mp hz1_neg)
              have hz2_neg : z.2 < 0 :=
                lt_of_le_of_ne (not_lt.mp hz2_pos) (fun h => hz (Prod.ext hz1_0 h))
              have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun w : ℝ × ℝ => G (polarRadius w, -(Real.pi / 2) - Real.arctan (w.1 / w.2))) z :=
                hG.contDiffAt.comp z ((hr_cd z hz).prodMk
                  (contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z
                    (contDiffAt_fst.div contDiffAt_snd (ne_of_lt hz2_neg)))))
              apply hcd.congr_of_eventuallyEq
              filter_upwards [isOpen_lt continuous_snd continuous_const |>.mem_nhds hz2_neg] with w hw
              have hw_neg : w.2 < 0 := hw
              have hn2 : ¬ (0 < w.2) := not_lt.mpr (le_of_lt hw_neg)
              unfold polarAngle
              by_cases h1 : 0 < w.1
              · simp only [h1, ↓reduceIte]
                have := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg h1 hw_neg)
                rw [inv_div] at this
                simp [this]
              · simp only [h1, hn2, ↓reduceIte]
                by_cases h3 : w.1 < 0
                · simp only [h3, ↓reduceIte]
                  have := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg h3 hw_neg)
                  rw [inv_div] at this
                  have heq : Real.pi + (Real.pi / 2 - Real.arctan (w.1 / w.2)) =
                      (-(Real.pi / 2) - Real.arctan (w.1 / w.2)) + (1 : ℤ) * P := by
                    dsimp [P]; push_cast; ring
                  rw [this, heq, hG_int]
                · simp only [h3, ↓reduceIte]
      
      let α : ℝ → ℝ := fun θ => σ₀ θ - θ
      have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α := hσ₀_smooth.sub contDiff_id
      have hα_per : Function.Periodic α P := fun θ => by dsimp [α]; linarith [hσ₀_per θ]
      let β : ℝ → ℝ := fun u => Real.smoothTransition (4 * u - 1)
      have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      have hβ_zero : ∀ u : ℝ, u ≤ 1 / 4 → β u = 0 :=
        fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith)
      have hβ_one : ∀ u : ℝ, 1 / 2 ≤ u → β u = 1 :=
        fun u hu => Real.smoothTransition.one_of_one_le (by linarith)
      have hβ_bounds : ∀ u : ℝ, 0 ≤ β u ∧ β u ≤ 1 :=
        fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      let F_shear : ℝ × ℝ → ℝ × ℝ := fun p =>
        (p.1 * Real.cos (p.2 + β (p.1 ^ 2) * α p.2),
         p.1 * Real.sin (p.2 + β (p.1 ^ 2) * α p.2))
      have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_shear := by
        have hang : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 + β (p.1 ^ 2) * α p.2) :=
          contDiff_snd.add ((hβ_smooth.comp (contDiff_fst.pow 2)).mul (hα_smooth.comp contDiff_snd))
        exact (contDiff_fst.mul (Real.contDiff_cos.comp hang)).prodMk
          (contDiff_fst.mul (Real.contDiff_sin.comp hang))
      have hF_per : ∀ r θ : ℝ, F_shear (r, θ + P) = F_shear (r, θ) := by
        intro r θ
        dsimp [F_shear]
        rw [hα_per θ]
        have he : θ + P + β (r ^ 2) * α θ = (θ + β (r ^ 2) * α θ) + 2 * Real.pi := by dsimp [P]; ring
        rw [he, Real.cos_add_two_pi, Real.sin_add_two_pi]
      let shear2 : ℝ × ℝ → ℝ × ℝ := fun z => F_shear (polarRadius z, polarAngle z)
      have hS_id : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 / 4 → shear2 z = z := by
        intro z hz
        have hr2 : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hb0 : β (polarRadius z ^ 2) = 0 := hβ_zero _ (by linarith)
        dsimp [shear2, F_shear]
        rw [hb0, zero_mul, add_zero]
        exact Prod.ext (h_polar_rec z).1 (h_polar_rec z).2
      have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) shear2 := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hz : z.1 ^ 2 + z.2 ^ 2 < 1 / 4
        · apply contDiffAt_id.congr_of_eventuallyEq
          filter_upwards [isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
            continuous_const |>.mem_nhds hz] with w hw
          exact hS_id w hw
        · have hne : z ≠ (0, 0) := by
            intro h0; subst h0; norm_num at hz
          exact h_polar_smooth F_shear hF_smooth hF_per z hne
      have hS_norm : ∀ z : ℝ × ℝ, (shear2 z).1 ^ 2 + (shear2 z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
        intro z
        dsimp [shear2, F_shear]
        have hcs := Real.cos_sq_add_sin_sq (polarAngle z + β (polarRadius z ^ 2) * α (polarAngle z))
        have hr2 : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
        calc (polarRadius z * Real.cos _) ^ 2 + (polarRadius z * Real.sin _) ^ 2
            = polarRadius z ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
          _ = z.1 ^ 2 + z.2 ^ 2 := by rw [hcs, mul_one, hr2]
      have hS_polar : ∀ r θ : ℝ, 0 < r → shear2 (r * Real.cos θ, r * Real.sin θ) = F_shear (r, θ) := by
        intro r θ hr
        let z := (r * Real.cos θ, r * Real.sin θ)
        have hr_eq : polarRadius z = r := by
          dsimp [polarRadius, z]
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [this, Real.sqrt_sq (le_of_lt hr)]
        have hrec := h_polar_rec z
        rw [hr_eq] at hrec
        have hcos : Real.cos (polarAngle z) = Real.cos θ := mul_left_cancel₀ (ne_of_gt hr) hrec.1
        have hsin : Real.sin (polarAngle z) = Real.sin θ := mul_left_cancel₀ (ne_of_gt hr) hrec.2
        obtain ⟨k, hk⟩ := h_angle_diff (polarAngle z) θ hcos hsin
        have hp : Function.Periodic (fun t => F_shear (r, t)) P := fun t => hF_per r t
        change F_shear (polarRadius z, polarAngle z) = F_shear (r, θ)
        rw [hr_eq, hk]
        exact hp.int_mul k θ
      have hS_inj : Function.Injective shear2 := by
        intro z₁ z₂ heq
        have hnorm_eq : z₁.1 ^ 2 + z₁.2 ^ 2 = z₂.1 ^ 2 + z₂.2 ^ 2 := by
          rw [← hS_norm z₁, ← hS_norm z₂, heq]
        have hr_eq : polarRadius z₁ = polarRadius z₂ := by dsimp [polarRadius]; rw [hnorm_eq]
        let r := polarRadius z₁
        by_cases hr0 : r = 0
        · have h1 : z₁ = (0, 0) := by
            have hrec := h_polar_rec z₁
            dsimp [r] at hr0
            rw [hr0, zero_mul, zero_mul] at hrec
            exact Prod.ext hrec.1.symm hrec.2.symm
          have h2 : z₂ = (0, 0) := by
            have hrec := h_polar_rec z₂
            dsimp [r] at hr0
            rw [← hr_eq, hr0, zero_mul, zero_mul] at hrec
            exact Prod.ext hrec.1.symm hrec.2.symm
          rw [h1, h2]
        · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
          let ψ : ℝ → ℝ := fun θ => θ + β (r ^ 2) * α θ
          have hψ_mono : StrictMono ψ := by
            apply strictMono_of_deriv_pos
            intro θ
            have hd : HasDerivAt ψ (1 + β (r ^ 2) * (deriv σ₀ θ - 1)) θ := by
              have hdσ : HasDerivAt σ₀ (deriv σ₀ θ) θ :=
                (hσ₀_smooth.differentiable (by simp) θ).hasDerivAt
              exact (hasDerivAt_id' θ).add ((hdσ.sub (hasDerivAt_id' θ)).const_mul (β (r ^ 2)))
            rw [hd.deriv]
            rcases hβ_bounds (r ^ 2) with ⟨hb0, hb1⟩
            have hσp := hσ₀_deriv θ
            nlinarith [mul_nonneg hb0 (le_of_lt hσp)]
          have hψ_per : ∀ (θ : ℝ) (k : ℤ), ψ (θ + (k : ℝ) * P) = ψ θ + (k : ℝ) * P := by
            intro θ k
            dsimp [ψ]
            rw [hα_per.int_mul k θ]
            ring
          have heq1 := congrArg Prod.fst heq
          have heq2 := congrArg Prod.snd heq
          dsimp [shear2, F_shear] at heq1 heq2
          rw [← hr_eq] at heq1 heq2
          have hcos : Real.cos (ψ (polarAngle z₁)) = Real.cos (ψ (polarAngle z₂)) :=
            mul_left_cancel₀ (ne_of_gt hr_pos) heq1
          have hsin : Real.sin (ψ (polarAngle z₁)) = Real.sin (ψ (polarAngle z₂)) :=
            mul_left_cancel₀ (ne_of_gt hr_pos) heq2
          obtain ⟨k, hk⟩ := h_angle_diff _ _ hcos hsin
          rw [← hψ_per (polarAngle z₂) k] at hk
          have hang_eq : polarAngle z₁ = polarAngle z₂ + (k : ℝ) * P := hψ_mono.injective hk
          have hrec1 := h_polar_rec z₁; have hrec2 := h_polar_rec z₂
          rw [← hr_eq] at hrec2
          have hcos_per : Function.Periodic Real.cos P := Real.cos_add_two_pi
          have hsin_per : Function.Periodic Real.sin P := Real.sin_add_two_pi
          have hc_eq : Real.cos (polarAngle z₁) = Real.cos (polarAngle z₂) := by
            rw [hang_eq]; exact hcos_per.int_mul k (polarAngle z₂)
          have hs_eq : Real.sin (polarAngle z₁) = Real.sin (polarAngle z₂) := by
            rw [hang_eq]; exact hsin_per.int_mul k (polarAngle z₂)
          exact Prod.ext (by linarith [hrec1.1, hrec2.1, congrArg (r * ·) hc_eq])
            (by linarith [hrec1.2, hrec2.2, congrArg (r * ·) hs_eq])
      
      have hS_fderiv_bij : ∀ z : ℝ × ℝ, Function.Bijective (fderiv ℝ shear2 z) := by
        let Φ_pol : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
        have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_pol :=
          (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
            (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
        have hΦ_bij : ∀ r θ : ℝ, 0 < r → Function.Bijective (fderiv ℝ Φ_pol (r, θ)) := by
          intro r θ hr
          have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.cos p.2)
              (Real.cos θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (r * (-Real.sin θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
            have hc0 := (Real.hasDerivAt_cos θ).hasFDerivAt.comp (r, θ)
              (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
            have hc : HasFDerivAt (fun p : ℝ × ℝ => Real.cos p.2)
                ((-Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
              hc0.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ => by simp; ring)
            exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hc).congr_fderiv
              (ContinuousLinearMap.ext fun ⟨dx, dy⟩ => by simp; ring)
          have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.sin p.2)
              (Real.sin θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (r * Real.cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
            have hs0 := (Real.hasDerivAt_sin θ).hasFDerivAt.comp (r, θ)
              (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
            have hs : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.2)
                (Real.cos θ • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
              hs0.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ => by simp; ring)
            exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hs).congr_fderiv
              (ContinuousLinearMap.ext fun ⟨dx, dy⟩ => by simp; ring)
          have hf := (h1.prodMk h2).fderiv
          rw [hf]
          let L_pol : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
            (Real.cos θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (r * (-Real.sin θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (Real.sin θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (r * Real.cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          change Function.Bijective L_pol
          let inv : ℝ × ℝ → ℝ × ℝ := fun v =>
            (v.1 * Real.cos θ + v.2 * Real.sin θ, (-v.1 * Real.sin θ + v.2 * Real.cos θ) / r)
          have hcs := Real.cos_sq_add_sin_sq θ
          have hcs' : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [hcs]
          have hr_ne : r ≠ 0 := ne_of_gt hr
          refine ⟨fun u w huw => ?_, fun y => ⟨inv y, ?_⟩⟩
          · have h_l : ∀ p : ℝ × ℝ, inv (L_pol p) = p := by
              rintro ⟨a, b⟩
              ext
              · simp [inv, L_pol]; linear_combination a * hcs
              · simp [inv, L_pol]; field_simp; linear_combination r * b * hcs
            have := congrArg inv huw
            rwa [h_l u, h_l w] at this
          · rcases y with ⟨y₁, y₂⟩
            ext
            · simp [inv, L_pol]; field_simp; ring_nf; rw [hcs']; ring
            · simp [inv, L_pol]; field_simp; ring_nf; rw [hcs']; ring
        intro z
        by_cases hz : z.1 ^ 2 + z.2 ^ 2 < 1 / 4
        · have hev : shear2 =ᶠ[nhds z] id := by
            filter_upwards [isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
              continuous_const |>.mem_nhds hz] with w hw
            exact hS_id w hw
          rw [hev.fderiv_eq, fderiv_id]
          exact Function.bijective_id
        · have hr_sq : 1 / 4 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hz
          let r₀ := polarRadius z
          let θ₀ := polarAngle z
          have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
          have hΦ_z : Φ_pol (r₀, θ₀) = z := Prod.ext (h_polar_rec z).1 (h_polar_rec z).2
          let G_pol : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + β (p.1 ^ 2) * α p.2)
          have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G_pol :=
            contDiff_fst.prodMk
              (contDiff_snd.add ((hβ_smooth.comp (contDiff_fst.pow 2)).mul (hα_smooth.comp contDiff_snd)))
          have hev : (shear2 ∘ Φ_pol) =ᶠ[nhds (r₀, θ₀)] (Φ_pol ∘ G_pol) := by
            filter_upwards [isOpen_lt continuous_const continuous_fst |>.mem_nhds hr₀_pos] with p hp
            exact hS_polar p.1 p.2 hp
          have h_comp1 : fderiv ℝ (shear2 ∘ Φ_pol) (r₀, θ₀) =
              (fderiv ℝ shear2 z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) := by
            rw [← hΦ_z]
            exact fderiv_comp (r₀, θ₀) (hS_smooth.differentiable (by simp) _)
              (hΦ_smooth.differentiable (by simp) _)
          have h_comp2 : fderiv ℝ (Φ_pol ∘ G_pol) (r₀, θ₀) =
              (fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀)) :=
            fderiv_comp (r₀, θ₀) (hΦ_smooth.differentiable (by simp) _)
              (hG_smooth.differentiable (by simp) _)
          have h_eq_L : (fderiv ℝ shear2 z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) =
              (fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀)) := by
            rw [← h_comp1, ← h_comp2, hev.fderiv_eq]
          have hG_bij : Function.Bijective (fderiv ℝ G_pol (r₀, θ₀)) := by
            let g₁ : ℝ → ℝ := fun r => β (r ^ 2)
            have hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁ := hβ_smooth.comp (contDiff_id.pow 2)
            have hd1 : HasFDerivAt (fun p : ℝ × ℝ => g₁ p.1)
                (deriv g₁ r₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) := by
              have h0 := ((hg₁.differentiable (by simp) r₀).hasDerivAt.hasFDerivAt).comp (r₀, θ₀)
                (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
              exact h0.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dθ⟩ => by simp; ring)
            have hd2 : HasFDerivAt (fun p : ℝ × ℝ => α p.2)
                ((deriv σ₀ θ₀ - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
              have hdα : HasDerivAt α (deriv σ₀ θ₀ - 1) θ₀ :=
                ((hσ₀_smooth.differentiable (by simp) θ₀).hasDerivAt).sub (hasDerivAt_id' θ₀)
              have h0 := hdα.hasFDerivAt.comp (r₀, θ₀) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
              exact h0.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dθ⟩ => by simp; ring)
            let c_r : ℝ := deriv g₁ r₀ * α θ₀
            let c_θ : ℝ := 1 + g₁ r₀ * (deriv σ₀ θ₀ - 1)
            have hc_θ_pos : 0 < c_θ := by
              dsimp [c_θ, g₁]
              rcases hβ_bounds (r₀ ^ 2) with ⟨hb0, hb1⟩
              have hσp := hσ₀_deriv θ₀
              nlinarith [mul_nonneg hb0 (le_of_lt hσp)]
            have hfG : HasFDerivAt G_pol
                ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
                  (c_r • ContinuousLinearMap.fst ℝ ℝ ℝ + c_θ • ContinuousLinearMap.snd ℝ ℝ ℝ))
                (r₀, θ₀) := by
              refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk ?_
              exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add (hd1.mul hd2)).congr_fderiv
                (ContinuousLinearMap.ext fun ⟨dr, dθ⟩ => by simp [c_r, c_θ]; ring)
            rw [hfG.fderiv]
            let L_G : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
              (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
                (c_r • ContinuousLinearMap.fst ℝ ℝ ℝ + c_θ • ContinuousLinearMap.snd ℝ ℝ ℝ)
            change Function.Bijective L_G
            let invG : ℝ × ℝ → ℝ × ℝ := fun u => (u.1, (u.2 - c_r * u.1) / c_θ)
            have hc_ne : c_θ ≠ 0 := ne_of_gt hc_θ_pos
            refine ⟨fun u w huw => ?_, fun y => ⟨invG y, ?_⟩⟩
            · have hl : ∀ p : ℝ × ℝ, invG (L_G p) = p := by
                rintro ⟨a, b⟩
                ext
                · rfl
                · simp [invG, L_G, hc_ne]
              have := congrArg invG huw
              rwa [hl u, hl w] at this
            · rcases y with ⟨y₁, y₂⟩
              ext
              · rfl
              · simp [invG, L_G]; field_simp; ring
          have h_rhs_bij : Function.Bijective
              ((fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀))) :=
            (hΦ_bij r₀ (θ₀ + β (r₀ ^ 2) * α θ₀) hr₀_pos).comp hG_bij
          have h_lhs_2_bij : Function.Bijective (fderiv ℝ Φ_pol (r₀, θ₀)) := hΦ_bij r₀ θ₀ hr₀_pos
          refine ⟨fun u₁ u₂ hu => ?_, fun y => ?_⟩
          · obtain ⟨x₁, rfl⟩ := h_lhs_2_bij.2 u₁
            obtain ⟨x₂, rfl⟩ := h_lhs_2_bij.2 u₂
            have h_app : ((fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀))) x₁ =
                ((fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀))) x₂ := by
              rw [← h_eq_L]; exact hu
            rw [h_rhs_bij.1 h_app]
          · obtain ⟨x, hx⟩ := h_rhs_bij.2 y
            refine ⟨fderiv ℝ Φ_pol (r₀, θ₀) x, ?_⟩
            have := congrArg (fun L => L x) h_eq_L
            exact this.trans hx
      
      let τ' : ℝ × (ℝ × ℝ) → R3 := fun p => τ (σ₀ p.1, p.2)
      let shear4 : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (shear2 p.1, p.2)
      let f₂' : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => f₂ (shear4 p)
      have hσ₀_mono : StrictMono σ₀ := strictMono_of_deriv_pos hσ₀_deriv
      have hτ_int_per : ∀ (x : ℝ) (w : ℝ × ℝ) (k : ℤ), τ (x + (k : ℝ) * P, w) = τ (x, w) := by
        intro x w k
        have hp : Function.Periodic (fun t => τ (t, w)) P := fun t => hτ_per t w
        exact hp.int_mul k x
      refine ⟨τ', f₀, f₂', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hf₀, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact hτ_smooth.comp ((hσ₀_smooth.comp contDiff_fst).prodMk contDiff_snd)
      · intro θ w
        change τ (σ₀ (θ + P), w) = τ (σ₀ θ, w)
        rw [hσ₀_per θ, hτ_per (σ₀ θ) w]
      · intro θ; dsimp [τ']; rw [hτ_core (σ₀ θ), hσ₀_curve θ]
      · rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ heq
        dsimp [τ'] at heq
        let s₁ := modP (σ₀ θ₁); let s₂ := modP (σ₀ θ₂)
        have hs₁_eq : τ (s₁, w₁) = τ (σ₀ θ₁, w₁) := by
          have := hτ_int_per s₁ w₁ (Int.floor (σ₀ θ₁ / P))
          rw [hmodP_add] at this; exact this.symm
        have hs₂_eq : τ (s₂, w₂) = τ (σ₀ θ₂, w₂) := by
          have := hτ_int_per s₂ w₂ (Int.floor (σ₀ θ₂ / P))
          rw [hmodP_add] at this; exact this.symm
        have hinj := @hτ_inj (s₁, w₁) ⟨hmodP_mem _, hw₁⟩ (s₂, w₂) ⟨hmodP_mem _, hw₂⟩
          (hs₁_eq.trans (heq.trans hs₂_eq.symm))
        have hw_eq : w₁ = w₂ := congrArg Prod.snd hinj
        have hs_eq : s₁ = s₂ := congrArg Prod.fst hinj
        let k : ℤ := Int.floor (σ₀ θ₁ / P) - Int.floor (σ₀ θ₂ / P)
        have hk_diff : σ₀ θ₁ - σ₀ θ₂ = (k : ℝ) * P := by
          dsimp [k]; push_cast
          have h1 := hmodP_add (σ₀ θ₁); have h2 := hmodP_add (σ₀ θ₂)
          dsimp [s₁, s₂] at hs_eq
          linarith
        have h_lt1 : σ₀ θ₁ - σ₀ θ₂ < 1 * P := by
          have h1 : σ₀ θ₁ < σ₀ P := hσ₀_mono hθ₁.2
          have h2 : σ₀ 0 ≤ σ₀ θ₂ := hσ₀_mono.monotone hθ₂.1
          have h3 : σ₀ P = σ₀ 0 + P := by simpa using hσ₀_per 0
          linarith
        have h_gt1 : (-1 : ℝ) * P < σ₀ θ₁ - σ₀ θ₂ := by
          have h1 : σ₀ θ₂ < σ₀ P := hσ₀_mono hθ₂.2
          have h2 : σ₀ 0 ≤ σ₀ θ₁ := hσ₀_mono.monotone hθ₁.1
          have h3 : σ₀ P = σ₀ 0 + P := by simpa using hσ₀_per 0
          linarith
        rw [hk_diff] at h_lt1 h_gt1
        have hk_u : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h_lt1 (le_of_lt hP)
        have hk_l : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right h_gt1 (le_of_lt hP)
        have hk0 : k = 0 := by omega
        rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk_diff
        exact Prod.ext (hσ₀_mono.injective hk_diff) hw_eq
      · intro θ w hw
        let G_τ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (σ₀ p.1, p.2)
        have hGτ_fderiv : HasFDerivAt G_τ
            ((deriv σ₀ θ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (θ, w) := by
          refine (?_ : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => σ₀ p.1) _ (θ, w)).prodMk
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
          have h0 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => σ₀ p.1) _ (θ, w) :=
            ((hσ₀_smooth.differentiable (by simp) θ).hasDerivAt.hasFDerivAt).comp (θ, w)
              (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
          exact h0.congr_fderiv (ContinuousLinearMap.ext fun ⟨dθ, dw⟩ => by simp; ring)
        have hL : fderiv ℝ τ' (θ, w) =
            (fderiv ℝ τ (σ₀ θ, w)).comp (fderiv ℝ G_τ (θ, w)) :=
          fderiv_comp (θ, w) (hτ_smooth.differentiable (by simp) _) hGτ_fderiv.differentiableAt
        have hv1 : fderiv ℝ G_τ (θ, w) (1, (0, 0)) = deriv σ₀ θ • (1, (0, 0)) := by
          rw [hGτ_fderiv.fderiv]; ext <;> simp
        have hv2 : fderiv ℝ G_τ (θ, w) (0, (1, 0)) = (0, (1, 0)) := by
          rw [hGτ_fderiv.fderiv]; ext <;> simp
        have hv3 : fderiv ℝ G_τ (θ, w) (0, (0, 1)) = (0, (0, 1)) := by
          rw [hGτ_fderiv.fderiv]; ext <;> simp
        dsimp only
        rw [hL]
        simp only [ContinuousLinearMap.comp_apply, hv1, hv2, hv3, map_smul]
        have h_scale : ∀ (c : ℝ) (u v x : R3),
            det3Vec (c • u) v x = c * det3Vec u v x := by
          intro c u v x; simp [det3Vec]; ring
        rw [h_scale]
        exact mul_pos (hσ₀_deriv θ) (hτ_det (σ₀ θ) w hw)
      · 
        let β_J : ℝ → R3 := fun t => τ (t, (1 / 2, 0))
        have hβJ_smooth : ContDiff ℝ (⊤ : ℕ∞) β_J :=
          hτ_smooth.comp (contDiff_id.prodMk contDiff_const)
        have hβJ_per : Function.Periodic β_J P := fun t => hτ_per t (1 / 2, 0)
        have hJ_disj : ∀ s t : ℝ, J₀.curve s ≠ β_J t := by
          intro s t heq
          rw [← hτ_core s] at heq
          have hs1 : τ (modP s, (0, 0)) = τ (s, (0, 0)) := by
            have := hτ_int_per (modP s) (0, 0) (Int.floor (s / P)); rw [hmodP_add] at this; exact this.symm
          have ht1 : τ (modP t, (1 / 2, 0)) = τ (t, (1 / 2, 0)) := by
            have := hτ_int_per (modP t) (1 / 2, 0) (Int.floor (t / P)); rw [hmodP_add] at this; exact this.symm
          have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by unfold openDisk2; norm_num
          have h12_in : ((1 / 2 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by unfold openDisk2; norm_num
          have hinj := hτ_inj ⟨hmodP_mem s, h0_in⟩ ⟨hmodP_mem t, h12_in⟩
            (hs1.trans (heq.trans ht1.symm))
          have hw_eq : ((0 : ℝ), (0 : ℝ)) = (1 / 2, 0) := congrArg Prod.snd hinj
          norm_num at hw_eq
        let ker : ℝ × ℝ → ℝ := fun p =>
          det3Vec (deriv J₀.curve p.1) (deriv β_J p.2) (J₀.curve p.1 - β_J p.2) /
            ‖J₀.curve p.1 - β_J p.2‖ ^ 3
        have hker_cont : Continuous ker := by
          have hJd_c : Continuous (fun p : ℝ × ℝ => deriv J₀.curve p.1) :=
            (h_curve_deriv_smooth J₀.curve J₀.smooth).continuous.comp continuous_fst
          have hβd_c : Continuous (fun p : ℝ × ℝ => deriv β_J p.2) :=
            (h_curve_deriv_smooth β_J hβJ_smooth).continuous.comp continuous_snd
          have hR_c : Continuous (fun p : ℝ × ℝ => J₀.curve p.1 - β_J p.2) :=
            (J₀.smooth.continuous.comp continuous_fst).sub
              (hβJ_smooth.continuous.comp continuous_snd)
          have h_det_c : Continuous (fun p : ℝ × ℝ =>
              det3Vec (deriv J₀.curve p.1) (deriv β_J p.2) (J₀.curve p.1 - β_J p.2)) := by
            have c1 : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => deriv J₀.curve p.1 i) :=
              fun i => (projR3 i).continuous.comp hJd_c
            have c2 : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => deriv β_J p.2 i) :=
              fun i => (projR3 i).continuous.comp hβd_c
            have c3 : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => (J₀.curve p.1 - β_J p.2) i) :=
              fun i => (projR3 i).continuous.comp hR_c
            unfold det3Vec
            exact (((c1 0).mul (((c2 1).mul (c3 2)).sub ((c2 2).mul (c3 1)))).sub
              ((c1 1).mul (((c2 0).mul (c3 2)).sub ((c2 2).mul (c3 0))))).add
              ((c1 2).mul (((c2 0).mul (c3 1)).sub ((c2 1).mul (c3 0))))
          exact h_det_c.div (hR_c.norm.pow 3)
            (fun p => pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hJ_disj p.1 p.2))))
        have hJd_per := h_deriv_per J₀.curve J₀.smooth J₀.periodic
        have hβd_per := h_deriv_per β_J hβJ_smooth hβJ_per
        have hker_per_t : ∀ s : ℝ, Function.Periodic (fun t => ker (s, t)) P := by
          intro s t; dsimp [ker]; rw [hβd_per t, hβJ_per t]
        have hker_per_s : ∀ t : ℝ, Function.Periodic (fun s => ker (s, t)) P := by
          intro t s; dsimp [ker]; rw [hJd_per s, J₀.periodic s]
        have hdK : ∀ s : ℝ, deriv K₀.curve s = deriv σ₀ s • deriv J₀.curve (σ₀ s) := by
          intro s
          have heq : K₀.curve = fun x => J₀.curve (σ₀ x) := funext fun x => (hσ₀_curve x).symm
          rw [heq]
          exact ((J₀.smooth.differentiable (by simp) (σ₀ s)).hasDerivAt.scomp s
            (hσ₀_smooth.differentiable (by simp) s).hasDerivAt).deriv
        have hdβ : ∀ t : ℝ, deriv (fun θ => τ' (θ, (1 / 2, 0))) t = deriv σ₀ t • deriv β_J (σ₀ t) := by
          intro t
          exact ((hβJ_smooth.differentiable (by simp) (σ₀ t)).hasDerivAt.scomp t
            (hσ₀_smooth.differentiable (by simp) t).hasDerivAt).deriv
        have hσ_hd : ∀ x : ℝ, HasDerivAt σ₀ (deriv σ₀ x) x :=
          fun x => (hσ₀_smooth.differentiable (by simp) x).hasDerivAt
        have hσ'_cont : Continuous (deriv σ₀) := by
          let app1R : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
          have heq : deriv σ₀ = fun x => app1R (fderiv ℝ σ₀ x) :=
            funext fun x => ((hσ₀_smooth.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv
          rw [heq]
          exact app1R.continuous.comp (hσ₀_smooth.continuous_fderiv (by simp))
        have hσ_P0 : σ₀ P = σ₀ 0 + P := by simpa using hσ₀_per 0
        have h_inner_eq : ∀ s : ℝ,
            (∫ t in (0 : ℝ)..P,
              det3Vec (deriv K₀.curve s) (deriv (fun θ => τ' (θ, (1 / 2, 0))) t)
                (K₀.curve s - τ' (t, (1 / 2, 0))) / ‖K₀.curve s - τ' (t, (1 / 2, 0))‖ ^ 3) =
            deriv σ₀ s * ∫ u in (0 : ℝ)..P, ker (σ₀ s, u) := by
          intro s
          have h_pt : ∀ t : ℝ,
              det3Vec (deriv K₀.curve s) (deriv (fun θ => τ' (θ, (1 / 2, 0))) t)
                (K₀.curve s - τ' (t, (1 / 2, 0))) / ‖K₀.curve s - τ' (t, (1 / 2, 0))‖ ^ 3 =
              deriv σ₀ s * (ker (σ₀ s, σ₀ t) * deriv σ₀ t) := by
            intro t
            rw [hdK s, hdβ t, ← hσ₀_curve s]
            dsimp [ker, τ', β_J]
            simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
            ring
          simp_rw [h_pt, intervalIntegral.integral_const_mul]
          congr 1
          have hcomp1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := P)
            (f := σ₀) (f' := deriv σ₀) (g := fun u => ker (σ₀ s, u))
            (fun x _ => hσ_hd x) hσ'_cont.continuousOn
            (hker_cont.comp (continuous_const.prodMk continuous_id))
          dsimp only [Function.comp_apply] at hcomp1
          rw [hcomp1, hσ_P0]
          simpa using (hker_per_t (σ₀ s)).intervalIntegral_add_eq (σ₀ 0) 0
        have h_outer :
            (∫ s in (0 : ℝ)..P, ∫ t in (0 : ℝ)..P,
              det3Vec (deriv K₀.curve s) (deriv (fun θ => τ' (θ, (1 / 2, 0))) t)
                (K₀.curve s - τ' (t, (1 / 2, 0))) / ‖K₀.curve s - τ' (t, (1 / 2, 0))‖ ^ 3) =
            ∫ x in (0 : ℝ)..P, ∫ u in (0 : ℝ)..P, ker (x, u) := by
          simp_rw [h_inner_eq]
          let I_in : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..P, ker (x, u)
          have hI_cont : Continuous I_in :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun x u => ker (x, u)) hker_cont 0 P
          have hI_per : Function.Periodic I_in P := by
            intro x; dsimp [I_in]; simp_rw [hker_per_s _ x]
          have h_comm : ∀ s : ℝ, deriv σ₀ s * I_in (σ₀ s) = I_in (σ₀ s) * deriv σ₀ s :=
            fun s => mul_comm _ _
          change (∫ s in (0 : ℝ)..P, deriv σ₀ s * I_in (σ₀ s)) = ∫ x in (0 : ℝ)..P, I_in x
          simp_rw [h_comm]
          have hcomp2 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := P)
            (f := σ₀) (f' := deriv σ₀) (g := I_in)
            (fun x _ => hσ_hd x) hσ'_cont.continuousOn hI_cont
          dsimp only [Function.comp_apply] at hcomp2
          rw [hcomp2, hσ_P0]
          simpa using hI_per.intervalIntegral_add_eq (σ₀ 0) 0
        refine Eq.trans ?_ hτ_lk
        unfold gaussLinking
        dsimp [P] at h_outer
        rw [h_outer]
      · have hS4_smooth : ContDiff ℝ (⊤ : ℕ∞) shear4 :=
          (hS_smooth.comp contDiff_fst).prodMk contDiff_snd
        refine hf₂_smooth.comp hS4_smooth.contDiffOn ?_
        rintro ⟨z, w⟩ ⟨hz, hw⟩
        refine ⟨?_, hw⟩
        change (shear2 z).1 ^ 2 + (shear2 z).2 ^ 2 < 2 ^ 2
        rw [hS_norm z]; exact hz
      · rintro ⟨z₁, w₁⟩ ⟨hz₁, hw₁⟩ ⟨z₂, w₂⟩ ⟨hz₂, hw₂⟩ heq
        have hm1 : shear4 (z₁, w₁) ∈ handle2 :=
          ⟨by change (shear2 z₁).1 ^ 2 + (shear2 z₁).2 ^ 2 < 2 ^ 2; rw [hS_norm z₁]; exact hz₁, hw₁⟩
        have hm2 : shear4 (z₂, w₂) ∈ handle2 :=
          ⟨by change (shear2 z₂).1 ^ 2 + (shear2 z₂).2 ^ 2 < 2 ^ 2; rw [hS_norm z₂]; exact hz₂, hw₂⟩
        have h1 : shear4 (z₁, w₁) = shear4 (z₂, w₂) := @hf₂_inj _ hm1 _ hm2 heq
        rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
        exact Prod.ext (hS_inj h1a) h1b
      · rintro ⟨z, w⟩ ⟨hz, hw⟩
        have hSz_mem : (shear2 z, w) ∈ handle2 :=
          ⟨by change (shear2 z).1 ^ 2 + (shear2 z).2 ^ 2 < 2 ^ 2; rw [hS_norm z]; exact hz, hw⟩
        have hdS4 : HasFDerivAt shear4
            (((fderiv ℝ shear2 z).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
              (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) (z, w) :=
          ((hS_smooth.differentiable (by simp) z).hasFDerivAt.comp (z, w)
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt).prodMk
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
        refine ⟨(hf₂_bij _ hSz_mem).1.comp (z, w) hdS4.differentiableAt, ?_⟩
        have hf₂'_eq : fderiv ℝ f₂' (z, w) =
            (fderiv ℝ f₂ (shear2 z, w)).comp (fderiv ℝ shear4 (z, w)) :=
          fderiv_comp (z, w) (hf₂_bij _ hSz_mem).1 hdS4.differentiableAt
        rw [hf₂'_eq, hdS4.fderiv]
        apply Function.Bijective.comp (hf₂_bij _ hSz_mem).2
        rcases hS_fderiv_bij z with ⟨hinj_z, hsurj_z⟩
        refine ⟨fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ hu => ?_, fun ⟨y₁, y₂⟩ => ?_⟩
        · rcases Prod.mk.inj hu with ⟨hua, hub⟩
          exact Prod.ext (hinj_z hua) hub
        · obtain ⟨x₁, rfl⟩ := hsurj_z y₁
          exact ⟨(x₁, y₂), rfl⟩
      · intro θ r hr w hw
        have hr_pos : 0 < r := by linarith [hr.1]
        have hb1 : β (r ^ 2) = 1 := hβ_one (r ^ 2) (by nlinarith [hr.1])
        have hS_eq : shear2 (r * Real.cos θ, r * Real.sin θ) =
            (r * Real.cos (σ₀ θ), r * Real.sin (σ₀ θ)) := by
          rw [hS_polar r θ hr_pos]
          dsimp [F_shear, α]
          rw [hb1, one_mul, add_sub_cancel]
        dsimp [f₂', shear4, τ']
        rw [hS_eq, h_glue (σ₀ θ) r hr w hw]
      · intro q hq ⟨z, w⟩ ⟨hz, hw⟩ heq
        have hSz_mem : (shear2 z, w) ∈ handle2 :=
          ⟨by change (shear2 z).1 ^ 2 + (shear2 z).2 ^ 2 < 2 ^ 2; rw [hS_norm z]; exact hz, hw⟩
        have h1 := h_quot q hq (shear2 z, w) hSz_mem heq
        dsimp at h1 ⊢
        rwa [hS_norm z] at h1
    
    obtain ⟨σ, sgn, hsgn, hσ_smooth, hσ_curve, hσ_per, hσ_deriv⟩ := h_reparam
    rcases hsgn with rfl | rfl
    · exact h_pos_reparam J K σ hσ_smooth hσ_curve
        (fun θ => by simpa using hσ_per θ) (fun θ => by simpa using hσ_deriv θ) h_trace
    · 
      let ρ_inv : ℝ → ℝ := fun t => if t = 0 then 0 else P - t
      have hρ_mem : ∀ t ∈ Set.Ico 0 P, ρ_inv t ∈ Set.Ico 0 P := by
        intro t ht; dsimp [ρ_inv]
        split_ifs with h0
        · exact ⟨le_refl 0, hP⟩
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
          exact ⟨by linarith [ht.2], by linarith⟩
      have hρ_idem : ∀ t ∈ Set.Ico 0 P, ρ_inv (ρ_inv t) = t := by
        intro t ht; dsimp [ρ_inv]
        split_ifs with h0 h1
        · exact h0.symm
        · exfalso; exact h1 rfl
        · exfalso; linarith [ht.2]
        · ring
      let J_rev : Knot := {
        curve := fun θ => J.curve (-θ)
        smooth := J.smooth.comp contDiff_neg
        periodic := fun t => by
          have := J.periodic (-(t + P))
          dsimp [P] at this
          have he : -(t + 2 * Real.pi) + 2 * Real.pi = -t := by ring
          rw [he] at this
          exact this.symm
        injOn := by
          intro t₁ ht₁ t₂ ht₂ heq
          have hJ_ρ : ∀ t : ℝ, J.curve (ρ_inv t) = J.curve (-t) := by
            intro t; dsimp [ρ_inv]
            split_ifs with h0
            · subst h0; simp
            · have he : P - t = -t + 2 * Real.pi := by dsimp [P]; ring
              rw [he, J.periodic (-t)]
          have h1 : ρ_inv t₁ = ρ_inv t₂ := J.injOn (hρ_mem t₁ ht₁) (hρ_mem t₂ ht₂)
            ((hJ_ρ t₁).trans (heq.trans (hJ_ρ t₂).symm))
          calc t₁ = ρ_inv (ρ_inv t₁) := (hρ_idem t₁ ht₁).symm
            _ = ρ_inv (ρ_inv t₂) := congrArg ρ_inv h1
            _ = t₂ := hρ_idem t₂ ht₂
        immersion := by
          intro t
          have hd : HasDerivAt (fun θ => J.curve (-θ)) (-deriv J.curve (-t)) t :=
            ((J.smooth.differentiable (by simp) (-t)).hasDerivAt.scomp t
              (hasDerivAt_id' t).neg).congr_deriv (neg_one_smul ℝ _)
          rw [hd.deriv]
          exact neg_ne_zero.mpr (J.immersion (-t))
      }
      have hJ_rev_trace : ZeroTraceEmbedsInR4 J_rev := by
        rcases h_trace with ⟨τ, f₀, f₂, ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩,
          hf₀, ⟨hf₂_smooth, hf₂_inj, hf₂_bij⟩, h_glue, h_quot⟩
        let R_τ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
          (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
              (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        let R_two : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
          ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
              (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))))).prod
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
              (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))))))
        let τ_rev : ℝ × (ℝ × ℝ) → R3 := fun p => τ (R_τ p)
        let f₂_rev : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => f₂ (R_two p)
        have hR₂_idem : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), R_two (R_two p) = p := by
          rintro ⟨⟨z₁, z₂⟩, ⟨w₁, w₂⟩⟩; simp [R_two]
        have hR₂_mem : ∀ p ∈ handle2, R_two p ∈ handle2 := by
          rintro ⟨⟨z₁, z₂⟩, ⟨w₁, w₂⟩⟩ ⟨hz, hw⟩
          exact ⟨by unfold openDisk2 at hz ⊢; simpa [R_two] using hz,
            by unfold openDisk2 at hw ⊢; simpa [R_two] using hw⟩
        refine ⟨τ_rev, f₀, f₂_rev, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hf₀, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · exact hτ_smooth.comp R_τ.contDiff
        · intro θ ⟨w₁, w₂⟩
          change τ (-(θ + 2 * Real.pi), (w₁, -w₂)) = τ (-θ, (w₁, -w₂))
          have := hτ_per (-(θ + 2 * Real.pi)) (w₁, -w₂)
          have he : -(θ + 2 * Real.pi) + 2 * Real.pi = -θ := by ring
          rw [he] at this
          exact this.symm
        · intro θ
          change τ (-θ, (0, -0)) = J.curve (-θ)
          rw [neg_zero, hτ_core (-θ)]
        · rintro ⟨θ₁, w₁, w₂⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, u₁, u₂⟩ ⟨hθ₂, hw₂⟩ heq
          change τ (-θ₁, (w₁, -w₂)) = τ (-θ₂, (u₁, -u₂)) at heq
          have hτ_ρ : ∀ (t : ℝ) (v : ℝ × ℝ), τ (ρ_inv t, v) = τ (-t, v) := by
            intro t v; dsimp [ρ_inv]
            split_ifs with h0
            · subst h0; simp
            · have he : P - t = -t + 2 * Real.pi := by dsimp [P]; ring
              rw [he, hτ_per]
          have hw₁' : (w₁, -w₂) ∈ openDisk2 1 := by unfold openDisk2 at hw₁ ⊢; simpa using hw₁
          have hw₂' : (u₁, -u₂) ∈ openDisk2 1 := by unfold openDisk2 at hw₂ ⊢; simpa using hw₂
          have hinj := hτ_inj ⟨hρ_mem θ₁ hθ₁, hw₁'⟩ ⟨hρ_mem θ₂ hθ₂, hw₂'⟩
            ((hτ_ρ θ₁ _).trans (heq.trans (hτ_ρ θ₂ _).symm))
          have hθ_eq : θ₁ = θ₂ := by
            calc θ₁ = ρ_inv (ρ_inv θ₁) := (hρ_idem θ₁ hθ₁).symm
              _ = ρ_inv (ρ_inv θ₂) := congrArg ρ_inv (congrArg Prod.fst hinj)
              _ = θ₂ := hρ_idem θ₂ hθ₂
          have hw_eq := Prod.mk.inj (congrArg Prod.snd hinj)
          exact Prod.ext hθ_eq (Prod.ext hw_eq.1 (neg_inj.mp hw_eq.2))
        · intro θ w hw
          have hL : fderiv ℝ τ_rev (θ, w) = (fderiv ℝ τ (R_τ (θ, w))).comp R_τ := by
            change fderiv ℝ (τ ∘ R_τ) (θ, w) = _
            rw [fderiv_comp (θ, w) (hτ_smooth.differentiable (by simp) _) R_τ.differentiableAt,
              R_τ.fderiv]
          dsimp only
          rw [hL]
          have he1 : R_τ (1, (0, 0)) = -(1, (0, 0)) := by simp [R_τ]
          have he2 : R_τ (0, (1, 0)) = (0, (1, 0)) := by simp [R_τ]
          have he3 : R_τ (0, (0, 1)) = -(0, (0, 1)) := by simp [R_τ]
          simp only [ContinuousLinearMap.comp_apply, he1, he2, he3, map_neg]
          have h_sign : ∀ u v x : R3, det3Vec (-u) v (-x) = det3Vec u v x := by
            intro u v x; simp [det3Vec]; ring
          rw [h_sign]
          have hw' : (w.1, -w.2) ∈ openDisk2 1 := by unfold openDisk2 at hw ⊢; simpa using hw
          exact hτ_det (-θ) (w.1, -w.2) hw'
        · 
          let β_J : ℝ → R3 := fun t => τ (t, (1 / 2, 0))
          have hβJ_smooth : ContDiff ℝ (⊤ : ℕ∞) β_J :=
            hτ_smooth.comp (contDiff_id.prodMk contDiff_const)
          have hβJ_per : Function.Periodic β_J P := fun t => hτ_per t (1 / 2, 0)
          have hβ_rev_eq : (fun θ => τ_rev (θ, (1 / 2, 0))) = (fun θ => β_J (-θ)) := by
            ext θ; simp [τ_rev, R_τ, β_J]
          rw [hβ_rev_eq]
          have hdJ : ∀ s : ℝ, deriv J_rev.curve s = -deriv J.curve (-s) :=
            fun s => (((J.smooth.differentiable (by simp) (-s)).hasDerivAt.scomp s
              (hasDerivAt_id' s).neg).congr_deriv (neg_one_smul ℝ _)).deriv
          have hdβ : ∀ t : ℝ, deriv (fun θ => β_J (-θ)) t = -deriv β_J (-t) :=
            fun t => (((hβJ_smooth.differentiable (by simp) (-t)).hasDerivAt.scomp t
              (hasDerivAt_id' t).neg).congr_deriv (neg_one_smul ℝ _)).deriv
          have hJd_per := h_deriv_per J.curve J.smooth J.periodic
          have hβd_per := h_deriv_per β_J hβJ_smooth hβJ_per
          let ker : ℝ → ℝ → ℝ := fun s t =>
            det3Vec (deriv J.curve s) (deriv β_J t) (J.curve s - β_J t) /
              ‖J.curve s - β_J t‖ ^ 3
          have h_pt : ∀ s t : ℝ,
              det3Vec (deriv J_rev.curve s) (deriv (fun θ => β_J (-θ)) t)
                (J_rev.curve s - β_J (-t)) / ‖J_rev.curve s - β_J (-t)‖ ^ 3 =
              ker (P - s) (P - t) := by
            intro s t
            rw [hdJ s, hdβ t]
            have hs_p : P - s = -s + P := by ring
            have ht_p : P - t = -t + P := by ring
            dsimp [ker, J_rev]
            rw [hs_p, ht_p, hJd_per (-s), hβd_per (-t), J.periodic (-s), hβJ_per (-t)]
            congr 1
            simp [det3Vec]; ring
          refine Eq.trans ?_ hτ_lk
          unfold gaussLinking
          congr 1
          dsimp [P] at h_pt
          simp_rw [h_pt]
          have h_in : ∀ s : ℝ,
              (∫ t in (0 : ℝ)..(2 * Real.pi), ker (2 * Real.pi - s) (2 * Real.pi - t)) =
              ∫ t in (0 : ℝ)..(2 * Real.pi), ker (2 * Real.pi - s) t := by
            intro s
            rw [intervalIntegral.integral_comp_sub_left (fun t => ker (2 * Real.pi - s) t) (2 * Real.pi),
              sub_self, sub_zero]
          simp_rw [h_in]
          rw [intervalIntegral.integral_comp_sub_left
            (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), ker s t) (2 * Real.pi), sub_self, sub_zero]
        · exact hf₂_smooth.comp R_two.contDiff.contDiffOn hR₂_mem
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : R_two p₁ = R_two p₂ :=
            @hf₂_inj (R_two p₁) (hR₂_mem p₁ hp₁) (R_two p₂) (hR₂_mem p₂ hp₂) heq
          calc p₁ = R_two (R_two p₁) := (hR₂_idem p₁).symm
            _ = R_two (R_two p₂) := congrArg R_two h1
            _ = p₂ := hR₂_idem p₂
        · intro p hp
          refine ⟨(hf₂_bij (R_two p) (hR₂_mem p hp)).1.comp p R_two.differentiableAt, ?_⟩
          have hf₂_rev_eq : fderiv ℝ f₂_rev p = (fderiv ℝ f₂ (R_two p)).comp R_two := by
            change fderiv ℝ (f₂ ∘ R_two) p = _
            rw [fderiv_comp p (hf₂_bij (R_two p) (hR₂_mem p hp)).1 R_two.differentiableAt,
              R_two.fderiv]
          rw [hf₂_rev_eq]
          apply Function.Bijective.comp (hf₂_bij (R_two p) (hR₂_mem p hp)).2
          refine ⟨fun u₁ u₂ hu => ?_, fun y => ⟨R_two y, hR₂_idem y⟩⟩
          calc u₁ = R_two (R_two u₁) := (hR₂_idem u₁).symm
            _ = R_two (R_two u₂) := congrArg R_two hu
            _ = u₂ := hR₂_idem u₂
        · intro θ r hr ⟨w₁, w₂⟩ hw
          have hw' : (w₁, -w₂) ∈ openDisk2 (1 / 2) := by unfold openDisk2 at hw ⊢; simpa using hw
          change f₂ ((r * Real.cos θ, -(r * Real.sin θ)), (w₁, -w₂)) =
            f₀ (τ (-θ, (w₁, -w₂)), 1 - r)
          have hcs : (r * Real.cos θ, -(r * Real.sin θ)) =
              (r * Real.cos (-θ), r * Real.sin (-θ)) := by
            simp [Real.cos_neg, Real.sin_neg]
          rw [hcs, h_glue (-θ) r hr (w₁, -w₂) hw']
        · intro q hq ⟨⟨z₁, z₂⟩, ⟨w₁, w₂⟩⟩ hp heq
          have h1 := h_quot q hq _ (hR₂_mem _ hp) heq
          simpa [R_two] using h1
      
      let σ_pos : ℝ → ℝ := fun θ => -σ θ
      have hσ_pos_deriv : ∀ θ : ℝ, 0 < deriv σ_pos θ := by
        intro θ
        have hd : HasDerivAt σ_pos (-deriv σ θ) θ :=
          (hσ_smooth.differentiable (by simp) θ).hasDerivAt.neg
        rw [hd.deriv]
        have := hσ_deriv θ
        linarith
      exact h_pos_reparam J_rev K σ_pos hσ_smooth.neg
        (fun θ => by dsimp [J_rev, σ_pos]; rw [neg_neg, hσ_curve θ])
        (fun θ => by dsimp [σ_pos]; linarith [hσ_per θ])
        hσ_pos_deriv hJ_rev_trace
  
  rcases h_iso with ⟨Φ, h_range_iso⟩
  obtain ⟨K_push, hK_push_curve, h_trace_push⟩ := h_s2_s3 K₁ Φ h_trace
  have h_range_push : Set.range K_push.curve = Set.range K₂.curve := by
    have h_eq : K_push.curve = (Φ.H 1) ∘ K₁.curve := funext hK_push_curve
    rw [h_eq, Set.range_comp, h_range_iso]
  exact h_s4_s5 K_push K₂ h_range_push h_trace_push


theorem conway_reflectZ_projection_and_trace (C₀ : Knot)
    (hC₀_proj : ProjectsDirectlyTo C₀ conwayDiagram)
    (hC₀_trace : ZeroTraceEmbedsInR4 C₀) :
    ∃ C_star : Knot,
      ProjectsDirectlyTo C_star mirrorConwayDiagram ∧
      ZeroTraceEmbedsInR4 C_star :=
by
  have h_ref_0 : ∀ p : R3, (reflectZ p) 0 = p 0 := fun _ => rfl
  have h_ref_1 : ∀ p : R3, (reflectZ p) 1 = p 1 := fun _ => rfl
  have h_ref_2 : ∀ p : R3, (reflectZ p) 2 = -(p 2) := fun _ => rfl
  have h_neg_coord : ∀ (y : R3) (i : Fin 3), (-y) i = -(y i) := fun _ _ => rfl
  have h_ref_inv : ∀ p : R3, reflectZ (reflectZ p) = p := by
    intro p
    ext i
    fin_cases i <;> simp [reflectZ]
  have h_ref_add : ∀ p q : R3, reflectZ (p + q) = reflectZ p + reflectZ q := by
    intro p q
    ext i
    (fin_cases i <;> simp [reflectZ]); ring
  have h_ref_smul : ∀ (c : ℝ) (p : R3), reflectZ (c • p) = c • reflectZ p := by
    intro c p
    ext i
    fin_cases i <;> simp [reflectZ]
  have h_ref_norm : ∀ p : R3, ‖reflectZ p‖ = ‖p‖ := by
    intro p
    have hsq : ‖reflectZ p‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      change ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖-(p 2)‖ ^ 2 = ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2
      rw [norm_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let reflectZ_lie : R3 ≃ₗᵢ[ℝ] R3 :=
    { toFun := reflectZ
      map_add' := h_ref_add
      map_smul' := h_ref_smul
      invFun := reflectZ
      left_inv := h_ref_inv
      right_inv := h_ref_inv
      norm_map' := h_ref_norm }
  let reflectZ_cle : R3 ≃L[ℝ] R3 := reflectZ_lie.toContinuousLinearEquiv
  have h_ref_deriv : ∀ (γ : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) γ →
      ∀ t : ℝ, deriv (fun s => reflectZ (γ s)) t = reflectZ (deriv γ t) := by
    intro γ hγ t
    have hd : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by decide) t).hasDerivAt
    have hcomp : HasDerivAt (fun s => reflectZ_cle (γ s)) (reflectZ_cle (deriv γ t)) t :=
      reflectZ_cle.hasFDerivAt.comp_hasDerivAt t hd
    exact hcomp.deriv
  let C_star : Knot :=
    { curve := fun θ => reflectZ (C₀.curve θ)
      smooth := by
        change ContDiff ℝ (⊤ : ℕ∞) (⇑reflectZ_lie ∘ C₀.curve)
        exact reflectZ_lie.contDiff.comp C₀.smooth
      periodic := fun t => congrArg reflectZ (C₀.periodic t)
      injOn := by
        change Set.InjOn (⇑reflectZ_lie ∘ C₀.curve) (Set.Ico 0 (2 * Real.pi))
        exact reflectZ_lie.injective.comp_injOn C₀.injOn
      immersion := by
        intro t
        rw [h_ref_deriv C₀.curve C₀.smooth t]
        change reflectZ_lie (deriv C₀.curve t) ≠ 0
        exact (map_ne_zero_iff reflectZ_lie reflectZ_lie.injective).mpr (C₀.immersion t) }
  have h_xy_comp : projXY ∘ C_star.curve = projXY ∘ C₀.curve := by
    funext t
    rfl
  have h_mirror_lookup : ∀ (i : ℕ) (hm : i < mirrorConwayDiagram.length)
      (hc : i < conwayDiagram.length),
      (mirrorConwayDiagram[i]'hm).1 = crossingOverIn (conwayDiagram[i]'hc) ∧
      crossingOverIn (mirrorConwayDiagram[i]'hm) = (conwayDiagram[i]'hc).1 ∧
      crossingIsPos (mirrorConwayDiagram[i]'hm) = !crossingIsPos (conwayDiagram[i]'hc) := by
    intro i hm _
    have hi : i < 11 := hm
    interval_cases i <;> exact ⟨rfl, rfl, rfl⟩
  have hC_star_proj : ProjectsDirectlyTo C_star mirrorConwayDiagram := by
    rcases hC₀_proj with ⟨_, hImmXY, τ_proj, hMono, hPer, hOpenInj, hOpenTau, hCross⟩
    refine ⟨by decide, ?_, τ_proj, hMono, hPer, ?_, ?_, ?_⟩
    · simpa only [h_xy_comp] using hImmXY
    · intro j k s hs t ht hxy
      exact hOpenInj j k s hs t ht hxy
    · intro j k s hs
      exact hOpenTau j k s hs
    · intro r
      have hc : r.val < conwayDiagram.length := r.isLt
      obtain ⟨hl1, hl2, hl3⟩ := h_mirror_lookup r.val r.isLt hc
      obtain ⟨hXY_eq, hZ_lt, hDist, hSign⟩ := hCross ⟨r.val, hc⟩
      dsimp only at hXY_eq hZ_lt hDist hSign ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · change projXY (C₀.curve (τ_proj ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))) =
          projXY (C₀.curve (τ_proj (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)))
        rw [hl1, hl2]
        exact hXY_eq.symm
      · change -projZ (C₀.curve (τ_proj ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))) <
          -projZ (C₀.curve (τ_proj (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)))
        rw [hl1, hl2]
        exact neg_lt_neg hZ_lt
      · intro r' hr'
        have hc' : r'.val < conwayDiagram.length := r'.isLt
        have hr₀' : (⟨r'.val, hc'⟩ : Fin conwayDiagram.length) ≠ ⟨r.val, hc⟩ :=
          fun h => hr' (Fin.ext (congrArg Fin.val h))
        have hl1' := (h_mirror_lookup r'.val r'.isLt hc').1
        have hXY_eq' := (hCross ⟨r'.val, hc'⟩).1
        have hDist' := hDist ⟨r'.val, hc'⟩ hr₀'
        dsimp only at hXY_eq' hDist'
        change projXY (C₀.curve (τ_proj ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))) ≠
          projXY (C₀.curve (τ_proj ((mirrorConwayDiagram[r'.val]'r'.isLt).1 : ℤ)))
        rw [hl1, hl1', ← hXY_eq, ← hXY_eq']
        exact hDist'
      · rw [h_xy_comp, hl1, hl2, hl3]
        cases hpos : crossingIsPos (conwayDiagram[r.val]'hc)
        · simp only [hpos, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hSign ⊢
          linarith
        · simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSign ⊢
          linarith
  have h_det3_even : ∀ u v m : R3,
      det3Vec (reflectZ u) (reflectZ v) (-reflectZ m) = det3Vec u v m := by
    intro u v m
    simp only [det3Vec, h_neg_coord, h_ref_0, h_ref_1, h_ref_2]
    ring
  have h_det3_odd : ∀ a b c : R3,
      det3Vec (reflectZ a) (reflectZ b) (reflectZ c) = -det3Vec a b c := by
    intro a b c
    simp only [det3Vec, h_ref_0, h_ref_1, h_ref_2]
    ring
  let negR_cle : ℝ ≃L[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
  let flipW_cle : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr negR_cle
  let tauDom_cle : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr flipW_cle
  let f0Dom_cle : (R3 × ℝ) ≃L[ℝ] (R3 × ℝ) :=
    reflectZ_cle.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let f2Dom_cle : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr flipW_cle
  have h_flipW_disk : ∀ (R : ℝ) (w : ℝ × ℝ), w ∈ openDisk2 R → flipW_cle w ∈ openDisk2 R := by
    intro R w hw
    change w.1 ^ 2 + (-w.2) ^ 2 < R ^ 2
    rw [neg_sq]
    exact hw
  have hC_star_trace : ZeroTraceEmbedsInR4 C_star := by
    rcases hC₀_trace with ⟨τ, f₀, f₂, hTube, hf₀, hf₂, hGlue, hQuot⟩
    rcases hTube with ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩
    let τ_star : ℝ × (ℝ × ℝ) → R3 := ⇑reflectZ_cle ∘ (τ ∘ ⇑tauDom_cle)
    let f₀_star : R3 × ℝ → R3 × ℝ := f₀ ∘ ⇑f0Dom_cle
    let f₂_star : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := f₂ ∘ ⇑f2Dom_cle
    have hMaps0 : Set.MapsTo f0Dom_cle lowerHalf4 lowerHalf4 := fun _ hq => hq
    have hMaps2 : Set.MapsTo f2Dom_cle handle2 handle2 :=
      fun p hp => ⟨hp.1, h_flipW_disk (1 / 2) p.2 hp.2⟩
    refine ⟨τ_star, f₀_star, f₂_star, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨reflectZ_cle.contDiff.comp (hτ_smooth.comp tauDom_cle.contDiff),
        fun θ w => congrArg reflectZ (hτ_per θ (flipW_cle w)), ?_, ?_, ?_, ?_⟩
      · intro θ
        have h00 : tauDom_cle (θ, (0, 0)) = (θ, (0, 0)) := by
          change (θ, ((0 : ℝ), -(0 : ℝ))) = (θ, (0, 0))
          norm_num
        change reflectZ (τ (tauDom_cle (θ, (0, 0)))) = reflectZ (C₀.curve θ)
        rw [h00, hτ_core θ]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : tauDom_cle p₁ ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨hp₁.1, h_flipW_disk 1 p₁.2 hp₁.2⟩
        have hp₂' : tauDom_cle p₂ ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨hp₂.1, h_flipW_disk 1 p₂.2 hp₂.2⟩
        exact tauDom_cle.injective (hτ_inj hp₁' hp₂' (reflectZ_cle.injective heq))
      · intro θ w hw
        dsimp only
        have hw' : flipW_cle w ∈ openDisk2 1 := h_flipW_disk 1 w hw
        have hpos₀ : 0 < det3Vec
            (fderiv ℝ τ (tauDom_cle (θ, w)) (1, (0, 0)))
            (fderiv ℝ τ (tauDom_cle (θ, w)) (0, (1, 0)))
            (fderiv ℝ τ (tauDom_cle (θ, w)) (0, (0, 1))) := hτ_det θ (flipW_cle w) hw'
        have hfderiv : fderiv ℝ τ_star (θ, w) =
            (reflectZ_cle : R3 →L[ℝ] R3).comp
              ((fderiv ℝ τ (tauDom_cle (θ, w))).comp
                (tauDom_cle : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)))) := by
          dsimp only [τ_star]
          rw [reflectZ_cle.comp_fderiv, tauDom_cle.comp_right_fderiv]
        have hb1 : tauDom_cle (1, (0, 0)) = (1, (0, 0)) := by
          change ((1 : ℝ), ((0 : ℝ), -(0 : ℝ))) = (1, (0, 0))
          norm_num
        have hb2 : tauDom_cle (0, (1, 0)) = (0, (1, 0)) := by
          change ((0 : ℝ), ((1 : ℝ), -(0 : ℝ))) = (0, (1, 0))
          norm_num
        have hb3 : tauDom_cle (0, (0, 1)) = -((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
          change ((0 : ℝ), ((0 : ℝ), -(1 : ℝ))) = -((0 : ℝ), ((0 : ℝ), (1 : ℝ)))
          ext <;> norm_num
        rw [hfderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hb1, hb2, hb3,
          map_neg]
        change 0 < det3Vec
          (reflectZ (fderiv ℝ τ (tauDom_cle (θ, w)) (1, (0, 0))))
          (reflectZ (fderiv ℝ τ (tauDom_cle (θ, w)) (0, (1, 0))))
          (-reflectZ (fderiv ℝ τ (tauDom_cle (θ, w)) (0, (0, 1))))
        rw [h_det3_even]
        exact hpos₀
      · let γ₁ : ℝ → R3 := C₀.curve
        let γ₂ : ℝ → R3 := fun θ => τ (θ, (1 / 2, 0))
        have hγ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
          hτ_smooth.comp (contDiff_id.prodMk contDiff_const)
        have hγ₂_star : (fun θ => τ_star (θ, (1 / 2, 0))) = fun θ => reflectZ (γ₂ θ) := by
          funext θ
          have hhalf : tauDom_cle (θ, (1 / 2, 0)) = (θ, (1 / 2, 0)) := by
            change (θ, ((1 / 2 : ℝ), -(0 : ℝ))) = (θ, (1 / 2, 0))
            norm_num
          change reflectZ (τ (tauDom_cle (θ, (1 / 2, 0)))) = reflectZ (γ₂ θ)
          rw [hhalf]
        rw [hγ₂_star]
        have h_integrand : ∀ s t : ℝ,
            det3Vec (deriv C_star.curve s) (deriv (fun θ => reflectZ (γ₂ θ)) t)
              (C_star.curve s - reflectZ (γ₂ t)) /
              ‖C_star.curve s - reflectZ (γ₂ t)‖ ^ 3 =
            -(det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3) := by
          intro s t
          have hd1 : deriv C_star.curve s = reflectZ (deriv γ₁ s) :=
            h_ref_deriv γ₁ C₀.smooth s
          have hd2 : deriv (fun θ => reflectZ (γ₂ θ)) t = reflectZ (deriv γ₂ t) :=
            h_ref_deriv γ₂ hγ₂_smooth t
          have hsub : C_star.curve s - reflectZ (γ₂ t) = reflectZ (γ₁ s - γ₂ t) :=
            (map_sub reflectZ_lie (γ₁ s) (γ₂ t)).symm
          rw [hd1, hd2, hsub, h_ref_norm, h_det3_odd, neg_div]
        have h_lk_neg : gaussLinking C_star.curve (fun θ => reflectZ (γ₂ θ)) =
            -gaussLinking γ₁ γ₂ := by
          unfold gaussLinking
          simp_rw [h_integrand, intervalIntegral.integral_neg]
          ring
        rw [h_lk_neg, hτ_lk, neg_zero]
    · refine ⟨hf₀.1.comp f0Dom_cle.contDiff.contDiffOn hMaps0, ?_, ?_⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        exact f0Dom_cle.injective (hf₀.2.1 (hMaps0 hq₁) (hMaps0 hq₂) heq)
      · intro q hq
        have hq' := hf₀.2.2 (f0Dom_cle q) (hMaps0 hq)
        refine ⟨(f0Dom_cle.comp_right_differentiableAt_iff).mpr hq'.1, ?_⟩
        dsimp only [f₀_star]
        rw [f0Dom_cle.comp_right_fderiv]
        exact hq'.2.comp f0Dom_cle.bijective
    · refine ⟨hf₂.1.comp f2Dom_cle.contDiff.contDiffOn hMaps2, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact f2Dom_cle.injective (hf₂.2.1 (hMaps2 hp₁) (hMaps2 hp₂) heq)
      · intro p hp
        have hp' := hf₂.2.2 (f2Dom_cle p) (hMaps2 hp)
        refine ⟨(f2Dom_cle.comp_right_differentiableAt_iff).mpr hp'.1, ?_⟩
        dsimp only [f₂_star]
        rw [f2Dom_cle.comp_right_fderiv]
        exact hp'.2.comp f2Dom_cle.bijective
    · intro θ r hr w hw
      have hw' : flipW_cle w ∈ openDisk2 (1 / 2) := h_flipW_disk (1 / 2) w hw
      change f₂ ((r * Real.cos θ, r * Real.sin θ), flipW_cle w) =
        f₀ (reflectZ (reflectZ (τ (θ, flipW_cle w))), 1 - r)
      rw [h_ref_inv]
      exact hGlue θ r hr (flipW_cle w) hw'
    · intro q hq p hp heq
      exact hQuot (f0Dom_cle q) (hMaps0 hq) (f2Dom_cle p) (hMaps2 hp) heq
  exact ⟨C_star, hC_star_proj, hC_star_trace⟩


theorem spherical_mobius_east_ray_align (K : Knot)
    (hK_proj : ProjectsDirectlyTo K mirrorConwayDiagram) :
    ∃ K_al : Knot,
      SmoothlyAmbIsotopicSet (Set.range K.curve) (Set.range K_al.curve) ∧
      IsEastRayAlignedMirrorKnot K_al :=
by
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hProjR3_eval : ∀ (j : Fin 3) (v : R3), inscribedProjR3 j v = v j := fun _ _ => rfl
  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMkR3_smooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f₀ f₁ f₂ : E → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) f₀ → ContDiff ℝ (⊤ : ℕ∞) f₁ → ContDiff ℝ (⊤ : ℕ∞) f₂ →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro E _ _ f₀ f₁ f₂ hf₀ hf₁ hf₂
    let g : E → (Fin 3 → ℝ) := fun x i =>
      if i.val = 0 then f₀ x else if i.val = 1 then f₁ x else f₂ x
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
      rw [contDiff_pi]
      intro i
      fin_cases i <;> simp [g, hf₀, hf₁, hf₂]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hg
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
    }, Set.image_id A⟩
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
  have hSymmStep_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)
  have hSymmStep_zero : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero,
      Real.smoothTransition.one_of_one_le le_rfl]
    norm_num
  have hSymmStep_one : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le le_rfl, sub_self,
      Real.smoothTransition.zero_of_nonpos le_rfl]
    norm_num
  have hSymmStep_bounds : ∀ t : ℝ, 0 ≤ symmStep t ∧ symmStep t ≤ 1 := by
    intro t
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    have h3 := Real.smoothTransition.nonneg (1 - t)
    have h4 := Real.smoothTransition.le_one (1 - t)
    exact ⟨by linarith, by linarith⟩
  have hPer_int : ∀ {α : Type} (g : ℝ → α),
      (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
      ∀ (θ : ℝ) (m : ℤ), g (θ + (m : ℝ) * (2 * Real.pi)) = g θ := by
    intro α g hg
    have hnat : ∀ (k : ℕ) (θ : ℝ), g (θ + (k : ℝ) * (2 * Real.pi)) = g θ := by
      intro k
      induction k with
      | zero => intro θ; simp
      | succ k ih =>
          intro θ
          have heq : θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              (θ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [heq, hg, ih]
    intro θ m
    cases m with
    | ofNat k => simpa using hnat k θ
    | negSucc k =>
        have h1 := hnat (k + 1) (θ + (Int.negSucc k : ℝ) * (2 * Real.pi))
        have heq : (θ + (Int.negSucc k : ℝ) * (2 * Real.pi)) +
            ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ := by push_cast; ring
        rw [heq] at h1
        exact h1.symm
  
  have h_s1 : ∀ Γ : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ → SmoothlyAmbIsotopicSet (Set.range (Γ 0)) (Set.range (Γ 1)) := by
    rintro Γ ⟨hΓ_smooth, hΓ_per, hΓ_inj, hΓ_imm⟩
    have hLocal : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        ∃ δ : ℝ, 0 < δ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
            SmoothlyAmbIsotopicSet (Set.range (Γ t₀)) (Set.range (Γ t)) := by
      intro t₀ ht₀
      let K₀ : Knot := {
        curve := Γ t₀
        smooth := hΓ_smooth.comp (contDiff_const.prodMk contDiff_id)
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
      let c₀ : ℝ → R3 := fun θ => BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
      have hc₀_src : ∀ θ : ℝ, c₀ θ ∈ Φ.source := by
        intro θ
        rw [hΦ_src]
        change 1 / 4 < (c₀ θ) 0 ^ 2 + (c₀ θ) 1 ^ 2 ∧
          (Real.sqrt ((c₀ θ) 0 ^ 2 + (c₀ θ) 1 ^ 2) - 1) ^ 2 + (c₀ θ) 2 ^ 2 < r₀ ^ 2
        rw [hMkR3_0, hMkR3_1, hMkR3_2, Real.cos_sq_add_sin_sq, Real.sqrt_one, sub_self]
        exact ⟨by norm_num, by norm_num; positivity⟩
      have hΓt₀_tgt : ∀ θ : ℝ, Γ t₀ θ ∈ Φ.target := by
        intro θ
        change K₀.curve θ ∈ Φ.target
        rw [← hΦ_core θ]
        exact Φ.map_source (hc₀_src θ)
      have hΓt₀_symm : ∀ θ : ℝ, Φ.symm (Γ t₀ θ) = c₀ θ := by
        intro θ
        change Φ.symm (K₀.curve θ) = c₀ θ
        rw [← hΦ_core θ]
        exact Φ.left_inv (hc₀_src θ)
      let W : Set (ℝ × ℝ) := (Function.uncurry Γ) ⁻¹' Φ.target
      have hW_open : IsOpen W := Φ.open_target.preimage hΓ_smooth.continuous
      let u_map : ℝ × ℝ → R3 := fun x => Φ.symm (Γ x.1 x.2)
      have hu_diff : ContDiffOn ℝ (⊤ : ℕ∞) u_map W := by
        change ContDiffOn ℝ (⊤ : ℕ∞) (Φ.symm ∘ Function.uncurry Γ) W
        exact hΦ_symm_diff.comp hΓ_smooth.contDiffOn (fun _ hx => hx)
      let u0 : ℝ × ℝ → ℝ := (inscribedProjR3 0) ∘ u_map
      let u1 : ℝ × ℝ → ℝ := (inscribedProjR3 1) ∘ u_map
      let u2 : ℝ × ℝ → ℝ := (inscribedProjR3 2) ∘ u_map
      have hu0_diff : ContDiffOn ℝ (⊤ : ℕ∞) u0 W := (inscribedProjR3 0).contDiff.comp_contDiffOn hu_diff
      have hu1_diff : ContDiffOn ℝ (⊤ : ℕ∞) u1 W := (inscribedProjR3 1).contDiff.comp_contDiffOn hu_diff
      have hu2_diff : ContDiffOn ℝ (⊤ : ℕ∞) u2 W := (inscribedProjR3 2).contDiff.comp_contDiffOn hu_diff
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
        refine contDiff_snd.contDiffOn.add ?_
        refine Real.contDiff_arctan.comp_contDiffOn ?_
        exact (hq_diff.mono Set.inter_subset_left).div (hp_diff.mono Set.inter_subset_left)
          (fun x hx => by have hpx : (1 / 2 : ℝ) < p_fn x := hx.2; linarith)
      let d_θ : ℝ × ℝ → ℝ := fun x => (fderiv ℝ Φ_angle x) (0, 1)
      have hd_θ_cont : ContinuousOn d_θ W' := by
        have hf_cont : ContinuousOn (fderiv ℝ Φ_angle) W' :=
          hΦ_angle_diff.continuousOn_fderiv_of_isOpen hW'_open (by simp)
        exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn hf_cont
      have hd_θ_deriv : ∀ t θ : ℝ, (t, θ) ∈ W' →
          HasDerivAt (fun s => Φ_angle (t, s)) (d_θ (t, θ)) θ := by
        intro t θ hmem
        have hdiff : DifferentiableAt ℝ Φ_angle (t, θ) :=
          (hΦ_angle_diff.contDiffAt (hW'_open.mem_nhds hmem)).differentiableAt (by simp)
        have hpath : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) θ :=
          (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
        exact hdiff.hasFDerivAt.comp_hasDerivAt θ hpath
      have ht₀_vals : ∀ θ : ℝ,
          (t₀, θ) ∈ W' ∧ p_fn (t₀, θ) = 1 ∧ q_fn (t₀, θ) = 0 ∧ u2 (t₀, θ) = 0 := by
        intro θ
        have hW₀ : (t₀, θ) ∈ W := hΓt₀_tgt θ
        have hu_eq : u_map (t₀, θ) = c₀ θ := hΓt₀_symm θ
        have hp₀ : p_fn (t₀, θ) = 1 := by
          simp only [p_fn, u0, u1, Function.comp_apply, hProjR3_eval, hu_eq, c₀, hMkR3_0, hMkR3_1]
          linear_combination Real.cos_sq_add_sin_sq θ
        have hq₀ : q_fn (t₀, θ) = 0 := by
          simp only [q_fn, u0, u1, Function.comp_apply, hProjR3_eval, hu_eq, c₀, hMkR3_0, hMkR3_1]
          ring
        have hu2₀ : u2 (t₀, θ) = 0 := by
          simp only [u2, Function.comp_apply, hProjR3_eval, hu_eq, c₀, hMkR3_2]
        exact ⟨⟨hW₀, by change (1 / 2 : ℝ) < p_fn (t₀, θ); rw [hp₀]; norm_num⟩, hp₀, hq₀, hu2₀⟩
      have hd_θ_t₀ : ∀ θ : ℝ, d_θ (t₀, θ) = 1 := by
        intro θ
        have h1 := hd_θ_deriv t₀ θ (ht₀_vals θ).1
        have hfun : (fun s => Φ_angle (t₀, s)) = id := by
          funext s
          rcases ht₀_vals s with ⟨_, hp₀, hq₀, _⟩
          simp [Φ_angle, hp₀, hq₀]
        rw [hfun] at h1
        exact h1.unique (hasDerivAt_id θ)
      let r_b : ℝ := min (1 / 4) (δ_sec / 2)
      have hr_b_pos : 0 < r_b := by positivity
      let g_chk : ℝ × ℝ → ℝ := fun x =>
        max (max |p_fn x - 1| |q_fn x|) |u2 x|
      have hg_chk_cont : ContinuousOn g_chk W' := by
        have h1 : ContinuousOn (fun x => |p_fn x - 1|) W' :=
          continuous_abs.comp_continuousOn ((hp_diff.mono Set.inter_subset_left).continuousOn.sub continuousOn_const)
        have h2 : ContinuousOn (fun x => |q_fn x|) W' :=
          continuous_abs.comp_continuousOn (hq_diff.mono Set.inter_subset_left).continuousOn
        have h3 : ContinuousOn (fun x => |u2 x|) W' :=
          continuous_abs.comp_continuousOn (hu2_diff.mono Set.inter_subset_left).continuousOn
        exact (h1.sup h2).sup h3
      let Ω₁ : Set (ℝ × ℝ) := W' ∩ g_chk ⁻¹' Set.Iio r_b
      have hΩ₁_open : IsOpen Ω₁ := hg_chk_cont.isOpen_inter_preimage hW'_open isOpen_Iio
      let Ω₂ : Set (ℝ × ℝ) := W' ∩ d_θ ⁻¹' Set.Ioi (1 / 2 : ℝ)
      have hΩ₂_open : IsOpen Ω₂ := hd_θ_cont.isOpen_inter_preimage hW'_open isOpen_Ioi
      let Ω : Set (ℝ × ℝ) := Ω₁ ∩ Ω₂
      have hΩ_open : IsOpen Ω := hΩ₁_open.inter hΩ₂_open
      have ht₀_in_Ω : ∀ θ : ℝ, (t₀, θ) ∈ Ω := by
        intro θ
        rcases ht₀_vals θ with ⟨hm, hp₀, hq₀, hu2₀⟩
        refine ⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩
        · change max (max |p_fn (t₀, θ) - 1| |q_fn (t₀, θ)|) |u2 (t₀, θ)| < r_b
          rw [hp₀, hq₀, hu2₀, sub_self, abs_zero, max_self, max_self]
          exact hr_b_pos
        · change (1 / 2 : ℝ) < d_θ (t₀, θ)
          rw [hd_θ_t₀ θ]
          norm_num
      have hex_δ : ∃ δ : ℝ, 0 < δ ∧
          ∀ t : ℝ, |t - t₀| < δ → ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (t, θ) ∈ Ω := by
        by_contra h_no
        push Not at h_no
        have hseq : ∀ n : ℕ, ∃ p : ℝ × ℝ,
            |p.1 - t₀| < 1 / ((n : ℝ) + 1) ∧ p.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ p ∉ Ω := by
          intro n
          obtain ⟨t, ht, θ, hθ, hnΩ⟩ := h_no (1 / ((n : ℝ) + 1)) (by positivity)
          exact ⟨(t, θ), ht, hθ, hnΩ⟩
        choose seq hseq_t hseq_θ hseq_nΩ using hseq
        obtain ⟨θ_lim, _, φ, hφ_mono, hθ_tend⟩ :=
          isCompact_Icc.tendsto_subseq (fun n => hseq_θ n)
        have ht_tend : Filter.Tendsto (fun n => (seq (φ n)).1) Filter.atTop (nhds t₀) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn => ?_⟩
          have hφn : n ≤ φ n := hφ_mono.id_le n
          have hN_le : N ≤ φ n := le_trans hn hφn
          have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
          calc dist (seq (φ n)).1 t₀
              = |(seq (φ n)).1 - t₀| := Real.dist_eq _ _
            _ < 1 / ((φ n : ℝ) + 1) := hseq_t (φ n)
            _ ≤ 1 / ((N : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hN_le 1)
            _ < ε := by
                rw [div_lt_iff₀ (by positivity)]
                have := (div_lt_iff₀ hε).mp hN
                linarith
        have hp_tend : Filter.Tendsto (seq ∘ φ) Filter.atTop (nhds (t₀, θ_lim)) :=
          ht_tend.prodMk_nhds hθ_tend
        have hev : ∀ᶠ n in Filter.atTop, (seq ∘ φ) n ∈ Ω :=
          hp_tend.eventually (hΩ_open.mem_nhds (ht₀_in_Ω θ_lim))
        obtain ⟨n, hn⟩ := hev.exists
        exact hseq_nΩ (φ n) hn
      obtain ⟨δ, hδ_pos, hδ_Ω⟩ := hex_δ
      refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
      have hu_per : ∀ θ : ℝ, u_map (t, θ + 2 * Real.pi) = u_map (t, θ) := by
        intro θ
        simp only [u_map, hΓ_per t ht θ]
      have hp_per : ∀ θ : ℝ, p_fn (t, θ + 2 * Real.pi) = p_fn (t, θ) := by
        intro θ
        simp only [p_fn, u0, u1, Function.comp_apply, hu_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hq_per : ∀ θ : ℝ, q_fn (t, θ + 2 * Real.pi) = q_fn (t, θ) := by
        intro θ
        simp only [q_fn, u0, u1, Function.comp_apply, hu_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hW'_all : ∀ θ : ℝ, (t, θ) ∈ W' ∧
          |p_fn (t, θ) - 1| < r_b ∧ |q_fn (t, θ)| < r_b ∧ |u2 (t, θ)| < r_b := by
        intro θ
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        let m : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
        have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
          have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          exact ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
        have hshift : θ₀ + (m : ℝ) * (2 * Real.pi) = θ := by dsimp [θ₀]; ring
        have hΓ_eq : Γ t θ = Γ t θ₀ := by
          rw [← hshift]
          exact hPer_int (Γ t) (hΓ_per t ht) θ₀ m
        have hp_eq : p_fn (t, θ) = p_fn (t, θ₀) := by
          rw [← hshift]
          exact hPer_int (fun s => p_fn (t, s)) hp_per θ₀ m
        have hq_eq : q_fn (t, θ) = q_fn (t, θ₀) := by
          rw [← hshift]
          exact hPer_int (fun s => q_fn (t, s)) hq_per θ₀ m
        have hu2_eq : u2 (t, θ) = u2 (t, θ₀) := by
          rw [← hshift]
          exact hPer_int (fun s => u2 (t, s))
            (fun s => by simp only [u2, Function.comp_apply, hu_per s]) θ₀ m
        have hmem₀ : (t, θ₀) ∈ Ω := hδ_Ω t hdist θ₀ hθ₀_Icc
        have hW'₀ : (t, θ₀) ∈ W' := hmem₀.1.1
        have hg₀ : g_chk (t, θ₀) < r_b := hmem₀.1.2
        have hW_θ : (t, θ) ∈ W := by
          change Γ t θ ∈ Φ.target
          rw [hΓ_eq]
          exact hW'₀.1
        have hp_gt : (1 / 2 : ℝ) < p_fn (t, θ) := by
          rw [hp_eq]
          exact hW'₀.2
        have hmax1 : max |p_fn (t, θ₀) - 1| |q_fn (t, θ₀)| < r_b :=
          lt_of_le_of_lt (le_max_left _ _) hg₀
        exact ⟨⟨hW_θ, hp_gt⟩,
          by rw [hp_eq]; exact lt_of_le_of_lt (le_max_left _ _) hmax1,
          by rw [hq_eq]; exact lt_of_le_of_lt (le_max_right _ _) hmax1,
          by rw [hu2_eq]; exact lt_of_le_of_lt (le_max_right _ _) hg₀⟩
      let f_t : ℝ → ℝ := fun θ => Φ_angle (t, θ)
      have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f_t :=
        hΦ_angle_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun θ => (hW'_all θ).1)
      have hf_per : ∀ θ : ℝ, f_t (θ + 2 * Real.pi) = f_t θ + 2 * Real.pi := by
        intro θ
        simp only [f_t, Φ_angle, hp_per θ, hq_per θ]
        ring
      have hf_deriv_pos : ∀ θ : ℝ, 1 / 2 < deriv f_t θ := by
        intro θ
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        let m : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
        have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
          have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          exact ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
        have hmem₀ : (t, θ₀) ∈ Ω := hδ_Ω t hdist θ₀ hθ₀_Icc
        have hd₀ : 1 / 2 < d_θ (t, θ₀) := hmem₀.2.2
        have hderiv₀ : HasDerivAt f_t (d_θ (t, θ₀)) θ₀ := hd_θ_deriv t θ₀ hmem₀.1.1
        have hfun_shift : ∀ s : ℝ, f_t (s + (m : ℝ) * (2 * Real.pi)) = f_t s + (m : ℝ) * (2 * Real.pi) := by
          have hnat : ∀ (k : ℕ) (s : ℝ), f_t (s + (k : ℝ) * (2 * Real.pi)) = f_t s + (k : ℝ) * (2 * Real.pi) := by
            intro k
            induction k with
            | zero => intro s; simp
            | succ k ih =>
                intro s
                have heq : s + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
                    (s + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
                rw [heq, hf_per, ih]; push_cast; ring
          intro s
          cases m with
          | ofNat k => simpa using hnat k s
          | negSucc k =>
              have h1 := hnat (k + 1) (s + (Int.negSucc k : ℝ) * (2 * Real.pi))
              have heq : (s + (Int.negSucc k : ℝ) * (2 * Real.pi)) +
                  ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = s := by push_cast; ring
              rw [heq] at h1
              push_cast at h1 ⊢
              linarith
        have h_comp : HasDerivAt (fun s => f_t (s + (m : ℝ) * (2 * Real.pi))) (d_θ (t, θ₀)) θ₀ := by
          rw [show (fun s => f_t (s + (m : ℝ) * (2 * Real.pi))) =
              (fun s => f_t s + (m : ℝ) * (2 * Real.pi)) from funext hfun_shift]
          simpa using hderiv₀.add_const ((m : ℝ) * (2 * Real.pi))
        have h_comp2 : HasDerivAt (fun s => f_t (s + (m : ℝ) * (2 * Real.pi)))
            (deriv f_t (θ₀ + (m : ℝ) * (2 * Real.pi))) θ₀ := by
          have hdiff_ft : HasDerivAt f_t (deriv f_t (θ₀ + (m : ℝ) * (2 * Real.pi)))
              (θ₀ + (m : ℝ) * (2 * Real.pi)) :=
            (hf_smooth.differentiable (by simp) _).hasDerivAt
          have hc := hdiff_ft.comp θ₀ ((hasDerivAt_id θ₀).add_const ((m : ℝ) * (2 * Real.pi)))
          change HasDerivAt (fun s => f_t (s + (m : ℝ) * (2 * Real.pi)))
            (deriv f_t (θ₀ + (m : ℝ) * (2 * Real.pi)) * 1) θ₀ at hc
          rwa [mul_one] at hc
        have heq_d : deriv f_t (θ₀ + (m : ℝ) * (2 * Real.pi)) = d_θ (t, θ₀) :=
          h_comp2.unique h_comp
        have hshift : θ₀ + (m : ℝ) * (2 * Real.pi) = θ := by dsimp [θ₀]; ring
        rw [hshift] at heq_d
        linarith
      have hf_mono : StrictMono f_t :=
        strictMono_of_deriv_pos (fun θ => by linarith [hf_deriv_pos θ])
      have hf_surj : Function.Surjective f_t := by
        intro y
        have ha : f_t (y - Real.pi) ≤ y := by
          dsimp [f_t, Φ_angle]
          linarith [Real.pi_pos, Real.arctan_lt_pi_div_two (q_fn (t, y - Real.pi) / p_fn (t, y - Real.pi))]
        have hb : y ≤ f_t (y + Real.pi) := by
          dsimp [f_t, Φ_angle]
          linarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan (q_fn (t, y + Real.pi) / p_fn (t, y + Real.pi))]
        have hab : y - Real.pi ≤ y + Real.pi := by linarith [Real.pi_pos]
        obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hf_smooth.continuous.continuousOn ⟨ha, hb⟩
        exact ⟨x, hx⟩
      let e : ℝ ≃ₜ ℝ := (hf_mono.orderIsoOfSurjective f_t hf_surj).toHomeomorph
      have he_coe : (e : ℝ → ℝ) = f_t := rfl
      have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) e.symm := by
        refine e.contDiff_symm_deriv (f' := deriv f_t) (fun x => ?_) (fun x => ?_) ?_
        · linarith [hf_deriv_pos x]
        · rw [he_coe]
          exact (hf_smooth.differentiable (by simp) x).hasDerivAt
        · rw [he_coe]
          exact hf_smooth
      let σ : ℝ → ℝ := e.symm
      have hσ_right : ∀ ψ : ℝ, f_t (σ ψ) = ψ := e.apply_symm_apply
      have hσ_left : ∀ θ : ℝ, σ (f_t θ) = θ := e.symm_apply_apply
      have hσ_per : ∀ ψ : ℝ, σ (ψ + 2 * Real.pi) = σ ψ + 2 * Real.pi := by
        intro ψ
        apply hf_mono.injective
        rw [hσ_right, hf_per, hσ_right]
      let ρ_sq : ℝ → ℝ := fun θ => p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2
      have hρ_sq_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_sq := by
        have hp_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => p_fn (t, θ)) :=
          (hp_diff.mono Set.inter_subset_left).comp_contDiff
            (contDiff_const.prodMk contDiff_id) (fun θ => (hW'_all θ).1)
        have hq_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => q_fn (t, θ)) :=
          (hq_diff.mono Set.inter_subset_left).comp_contDiff
            (contDiff_const.prodMk contDiff_id) (fun θ => (hW'_all θ).1)
        exact (hp_sm.pow 2).add (hq_sm.pow 2)
      have hρ_sq_pos : ∀ θ : ℝ, 0 < ρ_sq θ := by
        intro θ
        have hp_gt : (1 / 2 : ℝ) < p_fn (t, θ) := (hW'_all θ).1.2
        dsimp [ρ_sq]
        nlinarith
      let ρ_fn : ℝ → ℝ := fun θ => Real.sqrt (ρ_sq θ)
      have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_fn :=
        hρ_sq_smooth.sqrt (fun θ => ne_of_gt (hρ_sq_pos θ))
      let ξ : ℝ → ℝ × ℝ := fun ψ => (ρ_fn (σ ψ) - 1, u2 (t, σ ψ))
      have hξ_smooth : ContDiff ℝ (⊤ : ℕ∞) ξ := by
        have hu2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => u2 (t, θ)) :=
          (hu2_diff.mono Set.inter_subset_left).comp_contDiff
            (contDiff_const.prodMk contDiff_id) (fun θ => (hW'_all θ).1)
        exact ((hρ_smooth.comp hσ_smooth).sub contDiff_const).prodMk (hu2_sm.comp hσ_smooth)
      have hξ_per : ∀ ψ : ℝ, ξ (ψ + 2 * Real.pi) = ξ ψ := by
        intro ψ
        dsimp only [ξ, ρ_fn, ρ_sq]
        rw [hσ_per ψ, hp_per, hq_per]
        congr 1
        simp [u2, hu_per]
      have hξ_bounds : ∀ ψ : ℝ, |(ξ ψ).1| ≤ δ_sec ∧ |(ξ ψ).2| ≤ δ_sec := by
        intro ψ
        rcases hW'_all (σ ψ) with ⟨⟨_, hp_gt⟩, hp_b, hq_b, hu2_b⟩
        have hp_gt' : (1 / 2 : ℝ) < p_fn (t, σ ψ) := hp_gt
        have hrb_le : r_b ≤ δ_sec / 2 := min_le_right _ _
        refine ⟨?_, ?_⟩
        · dsimp only [ξ, ρ_fn, ρ_sq]
          have hP_pos : 0 ≤ p_fn (t, σ ψ) := by linarith
          have h_lo : p_fn (t, σ ψ) ≤ Real.sqrt (p_fn (t, σ ψ) ^ 2 + q_fn (t, σ ψ) ^ 2) := by
            calc p_fn (t, σ ψ) = Real.sqrt (p_fn (t, σ ψ) ^ 2) := (Real.sqrt_sq hP_pos).symm
              _ ≤ Real.sqrt (p_fn (t, σ ψ) ^ 2 + q_fn (t, σ ψ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          have h_hi : Real.sqrt (p_fn (t, σ ψ) ^ 2 + q_fn (t, σ ψ) ^ 2) ≤
              p_fn (t, σ ψ) + |q_fn (t, σ ψ)| := by
            have hsum_nonneg : 0 ≤ p_fn (t, σ ψ) + |q_fn (t, σ ψ)| := by positivity
            calc Real.sqrt (p_fn (t, σ ψ) ^ 2 + q_fn (t, σ ψ) ^ 2)
                ≤ Real.sqrt ((p_fn (t, σ ψ) + |q_fn (t, σ ψ)|) ^ 2) := by
                    refine Real.sqrt_le_sqrt ?_
                    have hq2 : |q_fn (t, σ ψ)| ^ 2 = q_fn (t, σ ψ) ^ 2 := sq_abs _
                    have hprod : 0 ≤ p_fn (t, σ ψ) * |q_fn (t, σ ψ)| := mul_nonneg hP_pos (abs_nonneg _)
                    nlinarith
              _ = p_fn (t, σ ψ) + |q_fn (t, σ ψ)| := Real.sqrt_sq hsum_nonneg
          rw [abs_le]
          rw [abs_lt] at hp_b
          exact ⟨by linarith, by linarith⟩
        · dsimp only [ξ]
          linarith
      have hSec_pt : ∀ θ : ℝ, torusSectionPoint ξ (f_t θ) = u_map (t, θ) := by
        intro θ
        have hp_gt : (1 / 2 : ℝ) < p_fn (t, θ) := (hW'_all θ).1.2
        have hp_pos : 0 < p_fn (t, θ) := by linarith
        let r_qp : ℝ := q_fn (t, θ) / p_fn (t, θ)
        have hS_pos : 0 < Real.sqrt (1 + r_qp ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        have hρ_eq : ρ_fn θ = p_fn (t, θ) * Real.sqrt (1 + r_qp ^ 2) := by
          dsimp only [ρ_fn, ρ_sq, r_qp]
          have h_alg : p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2 =
              p_fn (t, θ) ^ 2 * (1 + (q_fn (t, θ) / p_fn (t, θ)) ^ 2) := by
            field_simp [ne_of_gt hp_pos]
          rw [h_alg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hp_pos)]
        have hcos_ft : Real.cos (f_t θ) =
            (Real.cos θ - r_qp * Real.sin θ) / Real.sqrt (1 + r_qp ^ 2) := by
          dsimp only [f_t, Φ_angle]
          rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]
          change Real.cos θ * (1 / Real.sqrt (1 + r_qp ^ 2)) -
            Real.sin θ * (r_qp / Real.sqrt (1 + r_qp ^ 2)) = _
          ring
        have hsin_ft : Real.sin (f_t θ) =
            (Real.sin θ + r_qp * Real.cos θ) / Real.sqrt (1 + r_qp ^ 2) := by
          dsimp only [f_t, Φ_angle]
          rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan]
          change Real.sin θ * (1 / Real.sqrt (1 + r_qp ^ 2)) +
            Real.cos θ * (r_qp / Real.sqrt (1 + r_qp ^ 2)) = _
          ring
        have hpq_u0 : p_fn (t, θ) * Real.cos θ - q_fn (t, θ) * Real.sin θ = u_map (t, θ) 0 := by
          simp only [p_fn, q_fn, u0, u1, Function.comp_apply, hProjR3_eval]
          linear_combination (u_map (t, θ) 0) * Real.cos_sq_add_sin_sq θ
        have hpq_u1 : p_fn (t, θ) * Real.sin θ + q_fn (t, θ) * Real.cos θ = u_map (t, θ) 1 := by
          simp only [p_fn, q_fn, u0, u1, Function.comp_apply, hProjR3_eval]
          linear_combination (u_map (t, θ) 1) * Real.cos_sq_add_sin_sq θ
        apply hR3_ext
        · simp only [torusSectionPoint, hMkR3_0, ξ, hσ_left θ, add_sub_cancel, hρ_eq, hcos_ft]
          have hS_ne : Real.sqrt (1 + r_qp ^ 2) ≠ 0 := ne_of_gt hS_pos
          dsimp only [r_qp] at hS_ne ⊢
          rw [← hpq_u0]
          field_simp [ne_of_gt hp_pos, hS_ne]
        · simp only [torusSectionPoint, hMkR3_1, ξ, hσ_left θ, add_sub_cancel, hρ_eq, hsin_ft]
          have hS_ne : Real.sqrt (1 + r_qp ^ 2) ≠ 0 := ne_of_gt hS_pos
          dsimp only [r_qp] at hS_ne ⊢
          rw [← hpq_u1]
          field_simp [ne_of_gt hp_pos, hS_ne]
        · simp only [torusSectionPoint, hMkR3_2, ξ, hσ_left θ, u2, Function.comp_apply, hProjR3_eval]
      have hSec_set : Φ '' torusSectionSet ξ = Set.range (Γ t) := by
        ext y
        constructor
        · rintro ⟨z, ⟨ψ, rfl⟩, rfl⟩
          refine ⟨σ ψ, ?_⟩
          have h1 := hSec_pt (σ ψ)
          rw [hσ_right ψ] at h1
          rw [h1]
          exact (Φ.right_inv (hW'_all (σ ψ)).1.1).symm
        · rintro ⟨θ, rfl⟩
          refine ⟨u_map (t, θ), ⟨f_t θ, hSec_pt θ⟩, Φ.right_inv (hW'_all θ).1.1⟩
      have hIso := hSecIso ξ hξ_smooth hξ_per hξ_bounds
      rwa [hCore_eq, hSec_set] at hIso
    
    choose δ_fn hδ_pos hδ_iso using fun (t₀ : Set.Icc (0 : ℝ) 1) => hLocal t₀.1 t₀.2
    let U₁ : Set ℝ := ⋃ (t₀ : Set.Icc (0 : ℝ) 1)
      (_ : SmoothlyAmbIsotopicSet (Set.range (Γ 0)) (Set.range (Γ t₀.1))),
      Metric.ball t₀.1 (δ_fn t₀)
    let U₂ : Set ℝ := ⋃ (t₀ : Set.Icc (0 : ℝ) 1)
      (_ : ¬ SmoothlyAmbIsotopicSet (Set.range (Γ 0)) (Set.range (Γ t₀.1))),
      Metric.ball t₀.1 (δ_fn t₀)
    have hU₁_open : IsOpen U₁ := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hU₂_open : IsOpen U₂ := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hSub : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
      intro x hx
      let tx : Set.Icc (0 : ℝ) 1 := ⟨x, hx⟩
      have hball : x ∈ Metric.ball tx.1 (δ_fn tx) := Metric.mem_ball_self (hδ_pos tx)
      by_cases h0x : SmoothlyAmbIsotopicSet (Set.range (Γ 0)) (Set.range (Γ x))
      · exact Or.inl (Set.mem_iUnion.mpr ⟨tx, Set.mem_iUnion.mpr ⟨h0x, hball⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨tx, Set.mem_iUnion.mpr ⟨h0x, hball⟩⟩)
    have hDisj : Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx h1 h2
      rcases Set.mem_iUnion.mp h1 with ⟨t₁, h1'⟩
      rcases Set.mem_iUnion.mp h1' with ⟨ht₁_iso, hx_b1⟩
      rcases Set.mem_iUnion.mp h2 with ⟨t₂, h2'⟩
      rcases Set.mem_iUnion.mp h2' with ⟨ht₂_niso, hx_b2⟩
      have hx1 : SmoothlyAmbIsotopicSet (Set.range (Γ t₁.1)) (Set.range (Γ x)) :=
        hδ_iso t₁ x hx (by simpa [Real.dist_eq] using Metric.mem_ball.mp hx_b1)
      have hx2 : SmoothlyAmbIsotopicSet (Set.range (Γ t₂.1)) (Set.range (Γ x)) :=
        hδ_iso t₂ x hx (by simpa [Real.dist_eq] using Metric.mem_ball.mp hx_b2)
      exact ht₂_niso (hSmooth_trans ht₁_iso (hSmooth_trans hx1 (hSmooth_symm hx2)))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_U₁ : (0 : ℝ) ∈ U₁ := by
      let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, h0_mem⟩
      exact Set.mem_iUnion.mpr ⟨t0, Set.mem_iUnion.mpr
        ⟨hSmooth_refl _, Metric.mem_ball_self (hδ_pos t0)⟩⟩
    rcases (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc)
        U₁ U₂ hU₁_open hU₂_open hSub hDisj with hIn1 | hIn2
    · have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      rcases Set.mem_iUnion.mp (hIn1 h1_mem) with ⟨t₁, h1'⟩
      rcases Set.mem_iUnion.mp h1' with ⟨ht₁_iso, h1_b1⟩
      exact hSmooth_trans ht₁_iso
        (hδ_iso t₁ 1 h1_mem (by simpa [Real.dist_eq] using Metric.mem_ball.mp h1_b1))
    · exfalso
      have h0_U₂ : (0 : ℝ) ∈ U₂ := hIn2 h0_mem
      have h0_inter : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) := ⟨h0_mem, h0_U₁, h0_U₂⟩
      rw [hDisj] at h0_inter
      exact h0_inter
  
  have h_s2 : ∀ (J₀ : Knot) (D : PlanarDiagram) (τ : ℤ → ℝ),
      ProjectsDirectlyWith J₀ D τ →
      ∀ (U : Set (ℝ × ℝ)), IsOpen U → (∀ θ : ℝ, projXY (J₀.curve θ) ∈ U) →
      ∀ (ψ ψ_u ψ_v : ℝ × ℝ → ℝ × ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) ψ U →
        Set.InjOn ψ U →
        (∀ p ∈ U, HasDerivAt (fun x => ψ (x, p.2)) (ψ_u p) p.1) →
        (∀ p ∈ U, HasDerivAt (fun y => ψ (p.1, y)) (ψ_v p) p.2) →
        (∀ p ∈ U, 0 < (ψ_u p).1 * (ψ_v p).2 - (ψ_u p).2 * (ψ_v p).1) →
      ∀ (c_z : ℝ), 0 < c_z →
      ∃ K' : Knot,
        (∀ θ : ℝ, K'.curve θ = BraidClosure.mkR3
          (ψ (projXY (J₀.curve θ))).1 (ψ (projXY (J₀.curve θ))).2 (c_z * projZ (J₀.curve θ))) ∧
        ProjectsDirectlyWith K' D τ ∧
        (∀ t : ℝ,
          let p := projXY (J₀.curve t)
          let w := deriv (projXY ∘ J₀.curve) t
          deriv (projXY ∘ K'.curve) t =
            (w.1 * (ψ_u p).1 + w.2 * (ψ_v p).1, w.1 * (ψ_u p).2 + w.2 * (ψ_v p).2)) := by
    intro J₀ D τ hProj U hU_open hInU ψ ψ_u ψ_v hψ_smooth hψ_inj hψ_u hψ_v hψ_det c_z hc_z
    let P_xy : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
    have hP_xy_eq : (P_xy : R3 → ℝ × ℝ) = projXY := rfl
    let γ₀ : ℝ → ℝ × ℝ := projXY ∘ J₀.curve
    have hγ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₀ := P_xy.contDiff.comp J₀.smooth
    let ψ_γ : ℝ → ℝ × ℝ := ψ ∘ γ₀
    have hψ_γ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_γ :=
      hψ_smooth.comp_contDiff hγ₀_smooth (fun θ => hInU θ)
    let γ' : ℝ → R3 := fun θ =>
      BraidClosure.mkR3 (ψ_γ θ).1 (ψ_γ θ).2 (c_z * projZ (J₀.curve θ))
    have hγ'_smooth : ContDiff ℝ (⊤ : ℕ∞) γ' :=
      hMkR3_smooth (f₀ := fun θ => (ψ_γ θ).1) (f₁ := fun θ => (ψ_γ θ).2)
        (f₂ := fun θ => c_z * projZ (J₀.curve θ))
        (contDiff_fst.comp hψ_γ_smooth) (contDiff_snd.comp hψ_γ_smooth)
        (contDiff_const.mul ((inscribedProjR3 2).contDiff.comp J₀.smooth))
    have hprojXY_γ' : projXY ∘ γ' = ψ_γ := by
      funext θ
      simp [projXY, γ', hMkR3_0, hMkR3_1]
    have hL_eval : ∀ p ∈ U, ∀ w : ℝ × ℝ,
        (fderiv ℝ ψ p) w =
          (w.1 * (ψ_u p).1 + w.2 * (ψ_v p).1, w.1 * (ψ_u p).2 + w.2 * (ψ_v p).2) := by
      intro p hp w
      have hdiff : DifferentiableAt ℝ ψ p :=
        (hψ_smooth.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)
      have hfd := hdiff.hasFDerivAt
      have hu_comp : HasDerivAt (fun x => ψ (x, p.2)) ((fderiv ℝ ψ p) (1, 0)) p.1 := by
        have hpath : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        have hfd' : HasFDerivAt ψ (fderiv ℝ ψ p) (p.1, p.2) := by simpa using hfd
        exact hfd'.comp_hasDerivAt p.1 hpath
      have hv_comp : HasDerivAt (fun y => ψ (p.1, y)) ((fderiv ℝ ψ p) (0, 1)) p.2 := by
        have hpath : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        have hfd' : HasFDerivAt ψ (fderiv ℝ ψ p) (p.1, p.2) := by simpa using hfd
        exact hfd'.comp_hasDerivAt p.2 hpath
      have he1 : (fderiv ℝ ψ p) (1, 0) = ψ_u p := hu_comp.unique (hψ_u p hp)
      have he2 : (fderiv ℝ ψ p) (0, 1) = ψ_v p := hv_comp.unique (hψ_v p hp)
      have hw_split : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      nth_rw 1 [hw_split]
      rw [map_add, map_smul, map_smul, he1, he2]
      ext <;> simp
    have hVel : ∀ t : ℝ,
        let p := projXY (J₀.curve t)
        let w := deriv (projXY ∘ J₀.curve) t
        deriv (projXY ∘ γ') t =
          (w.1 * (ψ_u p).1 + w.2 * (ψ_v p).1, w.1 * (ψ_u p).2 + w.2 * (ψ_v p).2) := by
      intro t
      rw [hprojXY_γ']
      have hdiff_ψ : DifferentiableAt ℝ ψ (γ₀ t) :=
        (hψ_smooth.contDiffAt (hU_open.mem_nhds (hInU t))).differentiableAt (by simp)
      have hdiff_γ₀ : HasDerivAt γ₀ (deriv γ₀ t) t :=
        (hγ₀_smooth.differentiable (by simp) t).hasDerivAt
      have hcomp := hdiff_ψ.hasFDerivAt.comp_hasDerivAt t hdiff_γ₀
      rw [hcomp.deriv]
      exact hL_eval (γ₀ t) (hInU t) (deriv γ₀ t)
    have hVel_ne : ∀ t : ℝ, deriv (projXY ∘ γ') t ≠ 0 := by
      intro t hzero
      rw [hVel t] at hzero
      let p := projXY (J₀.curve t)
      let w := deriv (projXY ∘ J₀.curve) t
      have hdet : 0 < (ψ_u p).1 * (ψ_v p).2 - (ψ_u p).2 * (ψ_v p).1 := hψ_det p (hInU t)
      have hz1 : w.1 * (ψ_u p).1 + w.2 * (ψ_v p).1 = 0 := congrArg Prod.fst hzero
      have hz2 : w.1 * (ψ_u p).2 + w.2 * (ψ_v p).2 = 0 := congrArg Prod.snd hzero
      have hw1 : w.1 = 0 := by
        have hc : ((ψ_u p).1 * (ψ_v p).2 - (ψ_u p).2 * (ψ_v p).1) * w.1 =
            (ψ_v p).2 * (w.1 * (ψ_u p).1 + w.2 * (ψ_v p).1) -
            (ψ_v p).1 * (w.1 * (ψ_u p).2 + w.2 * (ψ_v p).2) := by ring
        rw [hz1, hz2] at hc
        nlinarith
      have hw2 : w.2 = 0 := by
        have hc : ((ψ_u p).1 * (ψ_v p).2 - (ψ_u p).2 * (ψ_v p).1) * w.2 =
            (ψ_u p).1 * (w.1 * (ψ_u p).2 + w.2 * (ψ_v p).2) -
            (ψ_u p).2 * (w.1 * (ψ_u p).1 + w.2 * (ψ_v p).1) := by ring
        rw [hz1, hz2] at hc
        nlinarith
      exact hProj.2.1 t (Prod.ext hw1 hw2)
    let K' : Knot := {
      curve := γ'
      smooth := hγ'_smooth
      periodic := fun t => by simp [γ', ψ_γ, γ₀, J₀.periodic t]
      injOn := by
        intro s hs t ht heq
        have hxy : ψ (γ₀ s) = ψ (γ₀ t) := by
          have := congrArg projXY heq
          simpa [projXY, γ', ψ_γ, hMkR3_0, hMkR3_1] using this
        have hγ₀_eq : γ₀ s = γ₀ t := hψ_inj (hInU s) (hInU t) hxy
        have hz_eq : c_z * projZ (J₀.curve s) = c_z * projZ (J₀.curve t) := by
          have := congrArg (fun v : R3 => v 2) heq
          simpa [γ', hMkR3_2] using this
        have hz_eq' : J₀.curve s 2 = J₀.curve t 2 :=
          mul_left_cancel₀ (ne_of_gt hc_z) hz_eq
        apply J₀.injOn hs ht
        exact hR3_ext (congrArg Prod.fst hγ₀_eq) (congrArg Prod.snd hγ₀_eq) hz_eq'
      immersion := by
        intro t h0
        have hd_γ' : HasDerivAt γ' 0 t := by
          rw [← h0]
          exact (hγ'_smooth.differentiable (by simp) t).hasDerivAt
        have hd_xy : HasDerivAt (projXY ∘ γ') (P_xy 0) t := by
          rw [← hP_xy_eq]
          exact P_xy.hasFDerivAt.comp_hasDerivAt t hd_γ'
        rw [map_zero] at hd_xy
        exact hVel_ne t hd_xy.deriv
    }
    refine ⟨K', fun _ => rfl, ?_, hVel⟩
    rcases hProj with ⟨hSingle, _, hτ_mono, hτ_per, hOpenInj, hOpenTau, hCross⟩
    have hψ_iff : ∀ a b : ℝ, projXY (K'.curve a) = projXY (K'.curve b) ↔
        projXY (J₀.curve a) = projXY (J₀.curve b) := by
      intro a b
      change ψ (γ₀ a) = ψ (γ₀ b) ↔ γ₀ a = γ₀ b
      exact ⟨fun h => hψ_inj (hInU a) (hInU b) h, fun h => congrArg ψ h⟩
    refine ⟨hSingle, hVel_ne, hτ_mono, hτ_per, ?_, ?_, ?_⟩
    · intro j k s hs t ht heq
      exact hOpenInj j k s hs t ht ((hψ_iff s t).mp heq)
    · intro j k s hs heq
      exact hOpenTau j k s hs ((hψ_iff s (τ k)).mp heq)
    · intro r
      rcases hCross r with ⟨hxy_eq, hz_lt, hdist_r, hdet_sign⟩
      let c := D[r.val]'r.isLt
      let u := τ (c.1 : ℤ)
      let o := τ (crossingOverIn c : ℤ)
      refine ⟨(hψ_iff u o).mpr hxy_eq, ?_, ?_, ?_⟩
      · change c_z * projZ (J₀.curve u) < c_z * projZ (J₀.curve o)
        exact mul_lt_mul_of_pos_left hz_lt hc_z
      · intro r' hr' heq
        exact hdist_r r' hr' ((hψ_iff u _).mp heq)
      · have hvo : deriv (projXY ∘ K'.curve) o =
            ((deriv (projXY ∘ J₀.curve) o).1 * (ψ_u (projXY (J₀.curve u))).1 +
             (deriv (projXY ∘ J₀.curve) o).2 * (ψ_v (projXY (J₀.curve u))).1,
             (deriv (projXY ∘ J₀.curve) o).1 * (ψ_u (projXY (J₀.curve u))).2 +
             (deriv (projXY ∘ J₀.curve) o).2 * (ψ_v (projXY (J₀.curve u))).2) := by
          have h1 := hVel o
          dsimp only at h1
          rwa [← hxy_eq] at h1
        have hvu := hVel u
        dsimp only at hvu hdet_sign ⊢
        rw [hvo, hvu]
        have hdet_mul :
            (((deriv (projXY ∘ J₀.curve) o).1 * (ψ_u (projXY (J₀.curve u))).1 +
              (deriv (projXY ∘ J₀.curve) o).2 * (ψ_v (projXY (J₀.curve u))).1) *
             ((deriv (projXY ∘ J₀.curve) u).1 * (ψ_u (projXY (J₀.curve u))).2 +
              (deriv (projXY ∘ J₀.curve) u).2 * (ψ_v (projXY (J₀.curve u))).2) -
             ((deriv (projXY ∘ J₀.curve) o).1 * (ψ_u (projXY (J₀.curve u))).2 +
              (deriv (projXY ∘ J₀.curve) o).2 * (ψ_v (projXY (J₀.curve u))).2) *
             ((deriv (projXY ∘ J₀.curve) u).1 * (ψ_u (projXY (J₀.curve u))).1 +
              (deriv (projXY ∘ J₀.curve) u).2 * (ψ_v (projXY (J₀.curve u))).1)) =
            ((ψ_u (projXY (J₀.curve u))).1 * (ψ_v (projXY (J₀.curve u))).2 -
             (ψ_u (projXY (J₀.curve u))).2 * (ψ_v (projXY (J₀.curve u))).1) *
            ((deriv (projXY ∘ J₀.curve) o).1 * (deriv (projXY ∘ J₀.curve) u).2 -
             (deriv (projXY ∘ J₀.curve) o).2 * (deriv (projXY ∘ J₀.curve) u).1) := by ring
        rw [hdet_mul]
        have hΔ : 0 < (ψ_u (projXY (J₀.curve u))).1 * (ψ_v (projXY (J₀.curve u))).2 -
            (ψ_u (projXY (J₀.curve u))).2 * (ψ_v (projXY (J₀.curve u))).1 :=
          hψ_det _ (hInU u)
        split_ifs with hpos <;> simp only [hpos, ↓reduceIte] at hdet_sign
        · exact mul_pos hΔ hdet_sign
        · exact mul_neg_of_pos_of_neg hΔ hdet_sign
  
  have h_s3 : ∀ (K₁ K₂ : Knot),
      (∀ θ : ℝ, projXY (K₁.curve θ) ≠ (0, 0)) →
      (∀ θ : ℝ, |projZ (K₁.curve θ)| < 1 / 2) →
      (∀ θ : ℝ, K₂.curve θ = BraidClosure.mkR3
        (4 * (K₁.curve θ 0) / ((K₁.curve θ 0) ^ 2 + (K₁.curve θ 1) ^ 2))
        (-4 * (K₁.curve θ 1) / ((K₁.curve θ 0) ^ 2 + (K₁.curve θ 1) ^ 2))
        (K₁.curve θ 2)) →
      ∃ Γ₁ Γ₂ : ℝ → ℝ → R3,
        IsSmoothKnotFamily Γ₁ ∧
        IsSmoothKnotFamily Γ₂ ∧
        Set.range (Γ₁ 0) = Set.range K₁.curve ∧
        Set.range (Γ₂ 0) = Set.range K₂.curve ∧
        SmoothlyAmbIsotopicSet (Set.range (Γ₁ 1)) (Set.range (Γ₂ 1)) := by
    have h_vel_norm : ∀ (s u v h du dv dh : ℝ),
        let D := 4 + s ^ 2 * (u ^ 2 + v ^ 2)
        let dD := s ^ 2 * (2 * u * du + 2 * v * dv)
        let w0 := (4 * (-s * dh * u + (1 - s * h) * du) * D -
                   (4 * (1 - s * h) * u) * dD) / D ^ 2
        let w1 := (4 * (-s * dh * v + (1 - s * h) * dv) * D -
                   (4 * (1 - s * h) * v) * dD) / D ^ 2
        let w2 := ((2 * s * (2 * u * du + 2 * v * dv) + dh * (4 - s ^ 2 * (u ^ 2 + v ^ 2)) -
                    h * s ^ 2 * (2 * u * du + 2 * v * dv)) * D -
                   (2 * s * (u ^ 2 + v ^ 2) + h * (4 - s ^ 2 * (u ^ 2 + v ^ 2))) * dD) / D ^ 2
        w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = (4 * (1 - s * h) / D) ^ 2 * (du ^ 2 + dv ^ 2) + dh ^ 2 := by
      intro s u v h du dv dh
      have hD : 4 + s ^ 2 * (u ^ 2 + v ^ 2) ≠ 0 := by positivity
      dsimp only
      field_simp
      ring
    have h_sph_inj : ∀ (s u₁ v₁ h₁ u₂ v₂ h₂ : ℝ),
        0 < s → s ≤ 1 → |h₁| < 1 / 2 → |h₂| < 1 / 2 →
        let D₁ := 4 + s ^ 2 * (u₁ ^ 2 + v₁ ^ 2)
        let D₂ := 4 + s ^ 2 * (u₂ ^ 2 + v₂ ^ 2)
        4 * (1 - s * h₁) * u₁ / D₁ = 4 * (1 - s * h₂) * u₂ / D₂ →
        4 * (1 - s * h₁) * v₁ / D₁ = 4 * (1 - s * h₂) * v₂ / D₂ →
        (2 * s * (u₁ ^ 2 + v₁ ^ 2) + h₁ * (4 - s ^ 2 * (u₁ ^ 2 + v₁ ^ 2))) / D₁ - s =
          (2 * s * (u₂ ^ 2 + v₂ ^ 2) + h₂ * (4 - s ^ 2 * (u₂ ^ 2 + v₂ ^ 2))) / D₂ - s →
        u₁ = u₂ ∧ v₁ = v₂ ∧ h₁ = h₂ := by
      intro s u₁ v₁ h₁ u₂ v₂ h₂ hs_pos hs_le hh₁ hh₂ D₁ D₂ hX hY hZ
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have h_rad : ∀ u v h : ℝ,
          let D := 4 + s ^ 2 * (u ^ 2 + v ^ 2)
          (4 * (1 - s * h) * u / D) ^ 2 + (4 * (1 - s * h) * v / D) ^ 2 +
          (((2 * s * (u ^ 2 + v ^ 2) + h * (4 - s ^ 2 * (u ^ 2 + v ^ 2))) / D - s) + s - 1 / s) ^ 2 =
            (1 / s - h) ^ 2 := by
        intro u v h
        have hD : 4 + s ^ 2 * (u ^ 2 + v ^ 2) ≠ 0 := by positivity
        dsimp only
        field_simp
        ring
      have hsq_eq : (1 / s - h₁) ^ 2 = (1 / s - h₂) ^ 2 := by
        rw [← h_rad u₁ v₁ h₁, ← h_rad u₂ v₂ h₂, hX, hY, hZ]
      have h1_pos : 0 < 1 - s * h₁ := by
        have := abs_lt.mp hh₁
        nlinarith
      have h2_pos : 0 < 1 - s * h₂ := by
        have := abs_lt.mp hh₂
        nlinarith
      have hr1_pos : 0 < 1 / s - h₁ := by
        rw [show 1 / s - h₁ = (1 - s * h₁) / s by field_simp]
        positivity
      have hr2_pos : 0 < 1 / s - h₂ := by
        rw [show 1 / s - h₂ = (1 - s * h₂) / s by field_simp]
        positivity
      have hh_eq : h₁ = h₂ := by nlinarith
      subst hh_eq
      have hD₁_pos : 0 < 4 + s ^ 2 * (u₁ ^ 2 + v₁ ^ 2) := by positivity
      have hD₂_pos : 0 < 4 + s ^ 2 * (u₂ ^ 2 + v₂ ^ 2) := by positivity
      have hR_eq : u₁ ^ 2 + v₁ ^ 2 = u₂ ^ 2 + v₂ ^ 2 := by
        have hZ' : (2 * s * (u₁ ^ 2 + v₁ ^ 2) + h₁ * (4 - s ^ 2 * (u₁ ^ 2 + v₁ ^ 2))) /
            (4 + s ^ 2 * (u₁ ^ 2 + v₁ ^ 2)) =
            (2 * s * (u₂ ^ 2 + v₂ ^ 2) + h₁ * (4 - s ^ 2 * (u₂ ^ 2 + v₂ ^ 2))) /
            (4 + s ^ 2 * (u₂ ^ 2 + v₂ ^ 2)) := by linarith
        rw [div_eq_div_iff (ne_of_gt hD₁_pos) (ne_of_gt hD₂_pos)] at hZ'
        have h_fac : 8 * s * (1 - s * h₁) * ((u₁ ^ 2 + v₁ ^ 2) - (u₂ ^ 2 + v₂ ^ 2)) = 0 := by
          linarith
        have hc_pos : 0 < 8 * s * (1 - s * h₁) := by positivity
        nlinarith
      change 4 * (1 - s * h₁) * u₁ / (4 + s ^ 2 * (u₁ ^ 2 + v₁ ^ 2)) =
        4 * (1 - s * h₁) * u₂ / (4 + s ^ 2 * (u₂ ^ 2 + v₂ ^ 2)) at hX
      change 4 * (1 - s * h₁) * v₁ / (4 + s ^ 2 * (u₁ ^ 2 + v₁ ^ 2)) =
        4 * (1 - s * h₁) * v₂ / (4 + s ^ 2 * (u₂ ^ 2 + v₂ ^ 2)) at hY
      rw [hR_eq] at hX hY
      rw [div_left_inj' (ne_of_gt hD₂_pos)] at hX hY
      have hc4_ne : 4 * (1 - s * h₁) ≠ 0 := by positivity
      exact ⟨mul_left_cancel₀ hc4_ne hX, mul_left_cancel₀ hc4_ne hY, rfl⟩
    obtain ⟨Γ_wrap, hΓ_wrap⟩ : ∃ Γ_wrap : Knot → ℝ → ℝ → R3,
        ∀ (J : Knot) (t θ : ℝ), Γ_wrap J t θ =
          let s := symmStep t
          let u := J.curve θ 0
          let v := J.curve θ 1
          let h := J.curve θ 2
          let D := 4 + s ^ 2 * (u ^ 2 + v ^ 2)
          BraidClosure.mkR3
            (4 * (1 - s * h) * u / D)
            (4 * (1 - s * h) * v / D)
            ((2 * s * (u ^ 2 + v ^ 2) + h * (4 - s ^ 2 * (u ^ 2 + v ^ 2))) / D - s) :=
      ⟨fun J t θ =>
        let s := symmStep t
        let u := J.curve θ 0
        let v := J.curve θ 1
        let h := J.curve θ 2
        let D := 4 + s ^ 2 * (u ^ 2 + v ^ 2)
        BraidClosure.mkR3
          (4 * (1 - s * h) * u / D)
          (4 * (1 - s * h) * v / D)
          ((2 * s * (u ^ 2 + v ^ 2) + h * (4 - s ^ 2 * (u ^ 2 + v ^ 2))) / D - s),
       fun _ _ _ => rfl⟩
    have hWrap : ∀ J : Knot, (∀ θ : ℝ, |projZ (J.curve θ)| < 1 / 2) →
        IsSmoothKnotFamily (Γ_wrap J) ∧ (∀ θ : ℝ, Γ_wrap J 0 θ = J.curve θ) := by
      intro J hJz
      have hΓ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (Γ_wrap J)) := by
        let s_p : ℝ × ℝ → ℝ := symmStep ∘ Prod.fst
        let u_p : ℝ × ℝ → ℝ := (inscribedProjR3 0) ∘ J.curve ∘ Prod.snd
        let v_p : ℝ × ℝ → ℝ := (inscribedProjR3 1) ∘ J.curve ∘ Prod.snd
        let h_p : ℝ × ℝ → ℝ := (inscribedProjR3 2) ∘ J.curve ∘ Prod.snd
        have hs_sm : ContDiff ℝ (⊤ : ℕ∞) s_p := hSymmStep_smooth.comp contDiff_fst
        have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u_p :=
          (inscribedProjR3 0).contDiff.comp (J.smooth.comp contDiff_snd)
        have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v_p :=
          (inscribedProjR3 1).contDiff.comp (J.smooth.comp contDiff_snd)
        have hh_sm : ContDiff ℝ (⊤ : ℕ∞) h_p :=
          (inscribedProjR3 2).contDiff.comp (J.smooth.comp contDiff_snd)
        let D_p : ℝ × ℝ → ℝ := fun p => 4 + (s_p p) ^ 2 * ((u_p p) ^ 2 + (v_p p) ^ 2)
        have hD_sm : ContDiff ℝ (⊤ : ℕ∞) D_p :=
          contDiff_const.add ((hs_sm.pow 2).mul ((hu_sm.pow 2).add (hv_sm.pow 2)))
        have hD_ne : ∀ p : ℝ × ℝ, D_p p ≠ 0 := fun p => by dsimp [D_p]; positivity
        have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun p => 4 * (1 - s_p p * h_p p) * u_p p / D_p p) :=
          ((contDiff_const.mul (contDiff_const.sub (hs_sm.mul hh_sm))).mul hu_sm).div hD_sm hD_ne
        have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun p => 4 * (1 - s_p p * h_p p) * v_p p / D_p p) :=
          ((contDiff_const.mul (contDiff_const.sub (hs_sm.mul hh_sm))).mul hv_sm).div hD_sm hD_ne
        have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun p =>
            (2 * s_p p * ((u_p p) ^ 2 + (v_p p) ^ 2) +
             h_p p * (4 - (s_p p) ^ 2 * ((u_p p) ^ 2 + (v_p p) ^ 2))) / D_p p - s_p p) :=
          ((((contDiff_const.mul hs_sm).mul ((hu_sm.pow 2).add (hv_sm.pow 2))).add
            (hh_sm.mul (contDiff_const.sub ((hs_sm.pow 2).mul
              ((hu_sm.pow 2).add (hv_sm.pow 2)))))).div hD_sm hD_ne).sub hs_sm
        have h_eq_fn : Function.uncurry (Γ_wrap J) = fun p => BraidClosure.mkR3
            (4 * (1 - s_p p * h_p p) * u_p p / D_p p)
            (4 * (1 - s_p p * h_p p) * v_p p / D_p p)
            ((2 * s_p p * ((u_p p) ^ 2 + (v_p p) ^ 2) +
              h_p p * (4 - (s_p p) ^ 2 * ((u_p p) ^ 2 + (v_p p) ^ 2))) / D_p p - s_p p) := by
          funext ⟨t, θ⟩
          exact hΓ_wrap J t θ
        rw [h_eq_fn]
        exact hMkR3_smooth hc0 hc1 hc2
      have hΓ_zero : ∀ θ : ℝ, Γ_wrap J 0 θ = J.curve θ := by
        intro θ
        rw [hΓ_wrap J 0 θ]
        apply hR3_ext <;> simp [hSymmStep_zero, hMkR3_0, hMkR3_1, hMkR3_2]
      refine ⟨⟨hΓ_smooth, ?_, ?_, ?_⟩, hΓ_zero⟩
      · intro t _ θ
        rw [hΓ_wrap, hΓ_wrap, J.periodic θ]
      · intro t _ θ₁ hθ₁ θ₂ hθ₂ heq
        let s := symmStep t
        rcases hSymmStep_bounds t with ⟨hs0, hs1⟩
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · have h_at0 : ∀ θ : ℝ, Γ_wrap J t θ = J.curve θ := by
            intro θ
            rw [hΓ_wrap J t θ]
            apply hR3_ext <;> simp [← hs_zero, hMkR3_0, hMkR3_1, hMkR3_2]
          rw [h_at0 θ₁, h_at0 θ₂] at heq
          exact J.injOn hθ₁ hθ₂ heq
        · rw [hΓ_wrap J t θ₁, hΓ_wrap J t θ₂] at heq
          have h0 := congrArg (fun v : R3 => v 0) heq
          have h1 := congrArg (fun v : R3 => v 1) heq
          have h2 := congrArg (fun v : R3 => v 2) heq
          simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
          rcases h_sph_inj s (J.curve θ₁ 0) (J.curve θ₁ 1) (J.curve θ₁ 2)
              (J.curve θ₂ 0) (J.curve θ₂ 1) (J.curve θ₂ 2)
              hs_pos hs1 (hJz θ₁) (hJz θ₂) h0 h1 h2 with ⟨hu, hv, hh⟩
          exact J.injOn hθ₁ hθ₂ (hR3_ext hu hv hh)
      · intro t _ θ h_zero
        let s := symmStep t
        rcases hSymmStep_bounds t with ⟨hs0, hs1⟩
        have hJ_diff : HasDerivAt J.curve (deriv J.curve θ) θ :=
          (J.smooth.differentiable (by simp) θ).hasDerivAt
        have hu_d : HasDerivAt (fun x => J.curve x 0) (deriv J.curve θ 0) θ :=
          (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt θ hJ_diff
        have hv_d : HasDerivAt (fun x => J.curve x 1) (deriv J.curve θ 1) θ :=
          (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt θ hJ_diff
        have hh_d : HasDerivAt (fun x => J.curve x 2) (deriv J.curve θ 2) θ :=
          (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt θ hJ_diff
        let u := J.curve θ 0
        let v := J.curve θ 1
        let h := J.curve θ 2
        let du := deriv J.curve θ 0
        let dv := deriv J.curve θ 1
        let dh := deriv J.curve θ 2
        have hr2_d : HasDerivAt (fun x => (J.curve x 0) ^ 2 + (J.curve x 1) ^ 2)
            (2 * u * du + 2 * v * dv) θ := by
          convert (hu_d.pow 2).add (hv_d.pow 2) using 1
          dsimp [u, v, du, dv]; ring
        let D := 4 + s ^ 2 * (u ^ 2 + v ^ 2)
        let dD := s ^ 2 * (2 * u * du + 2 * v * dv)
        have hD_ne : D ≠ 0 := by dsimp [D]; positivity
        have hD_d : HasDerivAt (fun x => 4 + s ^ 2 * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2))
            dD θ := by
          convert (hasDerivAt_const θ (4 : ℝ)).add (hr2_d.const_mul (s ^ 2)) using 1
          dsimp [dD]; ring
        have h1sh_d : HasDerivAt (fun x => 1 - s * J.curve x 2) (-s * dh) θ := by
          convert (hasDerivAt_const θ (1 : ℝ)).sub (hh_d.const_mul s) using 1
          dsimp [dh]; ring
        have hc0_d : HasDerivAt (fun x => Γ_wrap J t x 0)
            ((4 * (-s * dh * u + (1 - s * h) * du) * D -
              (4 * (1 - s * h) * u) * dD) / D ^ 2) θ := by
          have hnum : HasDerivAt (fun x => 4 * (1 - s * J.curve x 2) * J.curve x 0)
              (4 * (-s * dh * u + (1 - s * h) * du)) θ := by
            convert ((h1sh_d.const_mul 4).mul hu_d) using 1
            dsimp [u, h, du, dh]; ring
          have hfn : (fun x => Γ_wrap J t x 0) =
              (fun x => (4 * (1 - s * J.curve x 2) * J.curve x 0) /
                (4 + s ^ 2 * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2))) := by
            funext x; rw [hΓ_wrap J t x, hMkR3_0]
          rw [hfn]
          exact hnum.div hD_d hD_ne
        have hc1_d : HasDerivAt (fun x => Γ_wrap J t x 1)
            ((4 * (-s * dh * v + (1 - s * h) * dv) * D -
              (4 * (1 - s * h) * v) * dD) / D ^ 2) θ := by
          have hnum : HasDerivAt (fun x => 4 * (1 - s * J.curve x 2) * J.curve x 1)
              (4 * (-s * dh * v + (1 - s * h) * dv)) θ := by
            convert ((h1sh_d.const_mul 4).mul hv_d) using 1
            dsimp [v, h, dv, dh]; ring
          have hfn : (fun x => Γ_wrap J t x 1) =
              (fun x => (4 * (1 - s * J.curve x 2) * J.curve x 1) /
                (4 + s ^ 2 * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2))) := by
            funext x; rw [hΓ_wrap J t x, hMkR3_1]
          rw [hfn]
          exact hnum.div hD_d hD_ne
        have hc2_d : HasDerivAt (fun x => Γ_wrap J t x 2)
            (((2 * s * (2 * u * du + 2 * v * dv) + dh * (4 - s ^ 2 * (u ^ 2 + v ^ 2)) -
               h * s ^ 2 * (2 * u * du + 2 * v * dv)) * D -
              (2 * s * (u ^ 2 + v ^ 2) + h * (4 - s ^ 2 * (u ^ 2 + v ^ 2))) * dD) / D ^ 2) θ := by
          have hsub_d : HasDerivAt (fun x => 4 - s ^ 2 * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2))
              (-s ^ 2 * (2 * u * du + 2 * v * dv)) θ := by
            convert (hasDerivAt_const θ (4 : ℝ)).sub (hr2_d.const_mul (s ^ 2)) using 1
            ring
          have hnum : HasDerivAt (fun x =>
              2 * s * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2) +
              J.curve x 2 * (4 - s ^ 2 * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2)))
              (2 * s * (2 * u * du + 2 * v * dv) + dh * (4 - s ^ 2 * (u ^ 2 + v ^ 2)) -
               h * s ^ 2 * (2 * u * du + 2 * v * dv)) θ := by
            convert (hr2_d.const_mul (2 * s)).add (hh_d.mul hsub_d) using 1
            dsimp [u, v, h, dh]; ring
          have hfn : (fun x => Γ_wrap J t x 2) =
              (fun x => (2 * s * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2) +
                J.curve x 2 * (4 - s ^ 2 * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2))) /
                (4 + s ^ 2 * ((J.curve x 0) ^ 2 + (J.curve x 1) ^ 2)) - s) := by
            funext x; rw [hΓ_wrap J t x, hMkR3_2]
          rw [hfn]
          convert (hnum.div hD_d hD_ne).sub (hasDerivAt_const θ s) using 1
          ring
        have hΓt_zero : HasDerivAt (Γ_wrap J t) 0 θ := by
          rw [← h_zero]
          have hΓt_sm : ContDiff ℝ (⊤ : ℕ∞) (Γ_wrap J t) :=
            hΓ_smooth.comp (contDiff_const.prodMk contDiff_id)
          exact (hΓt_sm.differentiable (by simp) θ).hasDerivAt
        have hw0 : (4 * (-s * dh * u + (1 - s * h) * du) * D -
            (4 * (1 - s * h) * u) * dD) / D ^ 2 = 0 := by
          have h0 : HasDerivAt (fun x => Γ_wrap J t x 0) 0 θ := by
            have hc := (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt θ hΓt_zero
            rwa [map_zero] at hc
          exact hc0_d.unique h0
        have hw1 : (4 * (-s * dh * v + (1 - s * h) * dv) * D -
            (4 * (1 - s * h) * v) * dD) / D ^ 2 = 0 := by
          have h1 : HasDerivAt (fun x => Γ_wrap J t x 1) 0 θ := by
            have hc := (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt θ hΓt_zero
            rwa [map_zero] at hc
          exact hc1_d.unique h1
        have hw2 : ((2 * s * (2 * u * du + 2 * v * dv) + dh * (4 - s ^ 2 * (u ^ 2 + v ^ 2)) -
            h * s ^ 2 * (2 * u * du + 2 * v * dv)) * D -
            (2 * s * (u ^ 2 + v ^ 2) + h * (4 - s ^ 2 * (u ^ 2 + v ^ 2))) * dD) / D ^ 2 = 0 := by
          have h2 : HasDerivAt (fun x => Γ_wrap J t x 2) 0 θ := by
            have hc := (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt θ hΓt_zero
            rwa [map_zero] at hc
          exact hc2_d.unique h2
        have hid := h_vel_norm s u v h du dv dh
        dsimp only at hid
        rw [hw0, hw1, hw2] at hid
        have h1sh_pos : 0 < 1 - s * h := by
          have := abs_lt.mp (hJz θ)
          change - (1 / 2) < h ∧ h < 1 / 2 at this
          nlinarith
        have hfac_pos : 0 < (4 * (1 - s * h) / (4 + s ^ 2 * (u ^ 2 + v ^ 2))) ^ 2 := by
          have : 0 < 4 + s ^ 2 * (u ^ 2 + v ^ 2) := by positivity
          positivity
        have h_nonneg1 : 0 ≤ (4 * (1 - s * h) / (4 + s ^ 2 * (u ^ 2 + v ^ 2))) ^ 2 *
            (du ^ 2 + dv ^ 2) := mul_nonneg (le_of_lt hfac_pos) (by positivity)
        have hdh2 : dh ^ 2 = 0 := by linarith [sq_nonneg dh]
        have hdh : dh = 0 := by nlinarith
        have hsum_uv : du ^ 2 + dv ^ 2 = 0 := by nlinarith
        have hdu : du = 0 := by nlinarith
        have hdv : dv = 0 := by nlinarith
        exact J.immersion θ (hR3_ext hdu hdv hdh)
    intro K₁ K₂ hK₁_ne hK₁_z hK₂_eq
    have hK₂_z : ∀ θ : ℝ, |projZ (K₂.curve θ)| < 1 / 2 := by
      intro θ
      rw [projZ, hK₂_eq θ, hMkR3_2]
      exact hK₁_z θ
    rcases hWrap K₁ hK₁_z with ⟨hΓ₁_fam, hΓ₁_zero⟩
    rcases hWrap K₂ hK₂_z with ⟨hΓ₂_fam, hΓ₂_zero⟩
    refine ⟨Γ_wrap K₁, Γ_wrap K₂, hΓ₁_fam, hΓ₂_fam, ?_, ?_, ?_⟩
    · ext y; simp [hΓ₁_zero]
    · ext y; simp [hΓ₂_zero]
    · let Φ_rot : AmbientIsotopy := {
        H := fun t p =>
          let α := Real.pi * symmStep t
          BraidClosure.mkR3 (p 0)
            (Real.cos α * p 1 - Real.sin α * p 2)
            (Real.sin α * p 1 + Real.cos α * p 2)
        Hinv := fun t q =>
          let α := Real.pi * symmStep t
          BraidClosure.mkR3 (q 0)
            (Real.cos α * q 1 + Real.sin α * q 2)
            (-Real.sin α * q 1 + Real.cos α * q 2)
        smooth := by
          let α_p : ℝ × R3 → ℝ := fun x => Real.pi * symmStep x.1
          have hα : ContDiff ℝ (⊤ : ℕ∞) α_p :=
            contDiff_const.mul (hSymmStep_smooth.comp contDiff_fst)
          have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 0) :=
            (inscribedProjR3 0).contDiff.comp contDiff_snd
          have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 1) :=
            (inscribedProjR3 1).contDiff.comp contDiff_snd
          have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 2) :=
            (inscribedProjR3 2).contDiff.comp contDiff_snd
          change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => BraidClosure.mkR3 (x.2 0)
            (Real.cos (α_p x) * x.2 1 - Real.sin (α_p x) * x.2 2)
            (Real.sin (α_p x) * x.2 1 + Real.cos (α_p x) * x.2 2))
          exact hMkR3_smooth hp0
            (((Real.contDiff_cos.comp hα).mul hp1).sub ((Real.contDiff_sin.comp hα).mul hp2))
            (((Real.contDiff_sin.comp hα).mul hp1).add ((Real.contDiff_cos.comp hα).mul hp2))
        smooth_inv := by
          let α_p : ℝ × R3 → ℝ := fun x => Real.pi * symmStep x.1
          have hα : ContDiff ℝ (⊤ : ℕ∞) α_p :=
            contDiff_const.mul (hSymmStep_smooth.comp contDiff_fst)
          have hq0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 0) :=
            (inscribedProjR3 0).contDiff.comp contDiff_snd
          have hq1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 1) :=
            (inscribedProjR3 1).contDiff.comp contDiff_snd
          have hq2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 2) :=
            (inscribedProjR3 2).contDiff.comp contDiff_snd
          change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => BraidClosure.mkR3 (x.2 0)
            (Real.cos (α_p x) * x.2 1 + Real.sin (α_p x) * x.2 2)
            (-Real.sin (α_p x) * x.2 1 + Real.cos (α_p x) * x.2 2))
          exact hMkR3_smooth hq0
            (((Real.contDiff_cos.comp hα).mul hq1).add ((Real.contDiff_sin.comp hα).mul hq2))
            (((Real.contDiff_sin.comp hα).neg.mul hq1).add ((Real.contDiff_cos.comp hα).mul hq2))
        inv_left := fun t x => by
          apply hR3_ext <;> simp only [hMkR3_0, hMkR3_1, hMkR3_2]
          · linear_combination (x 1) * Real.cos_sq_add_sin_sq (Real.pi * symmStep t)
          · linear_combination (x 2) * Real.cos_sq_add_sin_sq (Real.pi * symmStep t)
        inv_right := fun t x => by
          apply hR3_ext <;> simp only [hMkR3_0, hMkR3_1, hMkR3_2]
          · linear_combination (x 1) * Real.cos_sq_add_sin_sq (Real.pi * symmStep t)
          · linear_combination (x 2) * Real.cos_sq_add_sin_sq (Real.pi * symmStep t)
        start := by
          funext x
          apply hR3_ext <;> simp [hSymmStep_zero, hMkR3_0, hMkR3_1, hMkR3_2]
      }
      refine ⟨Φ_rot, ?_⟩
      rw [← Set.range_comp']
      congr 1
      funext θ
      have hr2_pos : 0 < (K₁.curve θ 0) ^ 2 + (K₁.curve θ 1) ^ 2 := by
        by_contra hle
        have h0 : K₁.curve θ 0 = 0 := by nlinarith
        have h1 : K₁.curve θ 1 = 0 := by nlinarith
        exact hK₁_ne θ (Prod.ext h0 h1)
      have hr2_ne : (K₁.curve θ 0) ^ 2 + (K₁.curve θ 1) ^ 2 ≠ 0 := ne_of_gt hr2_pos
      have hD₁_ne : 4 + 1 ^ 2 * ((K₁.curve θ 0) ^ 2 + (K₁.curve θ 1) ^ 2) ≠ 0 := by positivity
      have hD₂_ne : 4 + 1 ^ 2 * ((4 * (K₁.curve θ 0) / ((K₁.curve θ 0) ^ 2 + (K₁.curve θ 1) ^ 2)) ^ 2 +
          (-4 * (K₁.curve θ 1) / ((K₁.curve θ 0) ^ 2 + (K₁.curve θ 1) ^ 2)) ^ 2) ≠ 0 := by positivity
      change Φ_rot.H 1 (Γ_wrap K₁ 1 θ) = Γ_wrap K₂ 1 θ
      rw [hΓ_wrap K₁ 1 θ, hΓ_wrap K₂ 1 θ]
      apply hR3_ext <;>
        simp only [Φ_rot, hSymmStep_one, mul_one, Real.cos_pi, Real.sin_pi,
          hK₂_eq θ, hMkR3_0, hMkR3_1, hMkR3_2]
      · field_simp; ring
      · field_simp; ring
      · field_simp; ring
  
  have hMid_preimage : ∀ (J : Knot) (τ : ℤ → ℝ),
      ProjectsDirectlyWith J mirrorConwayDiagram τ →
      ∀ s : ℝ, projXY (J.curve s) = projXY (J.curve ((τ 1 + τ 2) / 2)) →
        ∃ m : ℤ, (τ 1 + τ 2) / 2 - s = (m : ℝ) * (2 * Real.pi) := by
    intro J τ hProj s hs_eq
    rcases hProj with ⟨_, _, hτ_mono, hτ_per, hOpenInj, hOpenTau, _⟩
    have hLen : (2 * mirrorConwayDiagram.length : ℕ) = 22 := rfl
    rw [hLen] at hτ_per
    have hτ_int : ∀ (m : ℤ), τ (22 * m) = τ 0 + (m : ℝ) * (2 * Real.pi) := by
      have hnat : ∀ (k : ℕ) (base : ℤ),
          τ (base + 22 * (k : ℤ)) = τ base + (k : ℝ) * (2 * Real.pi) := by
        intro k
        induction k with
        | zero => intro base; simp
        | succ k ih =>
            intro base
            have heq : base + 22 * ((k + 1 : ℕ) : ℤ) = (base + 22 * (k : ℤ)) + (22 : ℕ) := by
              push_cast; ring
            rw [heq, hτ_per, ih]; push_cast; ring
      intro m
      cases m with
      | ofNat k => simpa using hnat k 0
      | negSucc k =>
          have h1 := hnat (k + 1) (22 * Int.negSucc k)
          have heq : 22 * Int.negSucc k + 22 * ((k + 1 : ℕ) : ℤ) = 0 := by omega
          rw [heq] at h1
          push_cast at h1 ⊢
          linarith
    have h_step : ∀ (n : ℕ) (a : ℤ), τ a ≤ s → s < τ (a + (n : ℤ)) →
        ∃ k : ℤ, τ k ≤ s ∧ s < τ (k + 1) := by
      intro n
      induction n with
      | zero =>
          intro a hlo hhi
          simp at hhi
          linarith
      | succ n ih =>
          intro a hlo hhi
          by_cases hlt : s < τ (a + (n : ℤ))
          · exact ih a hlo hlt
          · refine ⟨a + (n : ℤ), not_lt.mp hlt, ?_⟩
            simpa [add_assoc] using hhi
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m₀ : ℤ := Int.floor ((s - τ 0) / (2 * Real.pi))
    have hm₀_lo : τ (22 * m₀) ≤ s := by
      rw [hτ_int m₀]
      have := (le_div_iff₀ h2pi).mp (Int.floor_le ((s - τ 0) / (2 * Real.pi)))
      linarith
    have hm₀_hi : s < τ (22 * m₀ + (22 : ℕ)) := by
      have h1 : 22 * m₀ + (22 : ℕ) = 22 * (m₀ + 1) := by push_cast; ring
      rw [h1, hτ_int (m₀ + 1)]
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s - τ 0) / (2 * Real.pi)))
      push_cast
      linarith
    obtain ⟨k, hk_lo, hk_hi⟩ := h_step 22 (22 * m₀) hm₀_lo hm₀_hi
    have hτ12 : τ 1 < τ 2 := hτ_mono (by omega)
    let t_mid := (τ 1 + τ 2) / 2
    have ht_mid_Ioo : t_mid ∈ Set.Ioo (τ 1) (τ 2) := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
    rcases eq_or_lt_of_le hk_lo with rfl | hk_gt
    · exfalso
      exact hOpenTau 1 k t_mid ht_mid_Ioo hs_eq.symm
    · exact hOpenInj 1 k t_mid ht_mid_Ioo s ⟨hk_gt, hk_hi⟩ hs_eq.symm
  
  rcases hK_proj with ⟨hSingle0, hImmXY0, τ, hτ_mono, hτ_per, hOpenInj0, hOpenTau0, hCross0⟩
  have hProj0 : ProjectsDirectlyWith K mirrorConwayDiagram τ :=
    ⟨hSingle0, hImmXY0, hτ_mono, hτ_per, hOpenInj0, hOpenTau0, hCross0⟩
  let t_mid : ℝ := (τ 1 + τ 2) / 2
  let P_xy : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
  let γ : ℝ → ℝ × ℝ := projXY ∘ K.curve
  have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ := P_xy.contDiff.comp K.smooth
  let v : ℝ × ℝ := deriv γ t_mid
  have hv_ne : v ≠ 0 := hImmXY0 t_mid
  have hv_sq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hle
    have hv1 : v.1 = 0 := by nlinarith
    have hv2 : v.2 = 0 := by nlinarith
    exact hv_ne (Prod.ext hv1 hv2)
  let S₀ : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hS₀_pos : 0 < S₀ := Real.sqrt_pos.mpr hv_sq_pos
  have hS₀_ne : S₀ ≠ 0 := ne_of_gt hS₀_pos
  have hS₀_sq : S₀ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (le_of_lt hv_sq_pos)
  let n_L : ℝ × ℝ := (-v.2 / S₀, v.1 / S₀)
  have h_s4 : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ lam ∈ Set.Ioc (0 : ℝ) ε₀, ∀ θ : ℝ,
        projXY (K.curve θ) ≠
          ((projXY (K.curve t_mid)).1 + lam * n_L.1, (projXY (K.curve t_mid)).2 + lam * n_L.2) := by
    let p₀ : ℝ × ℝ := γ t_mid
    let T_vec : ℝ × ℝ := (v.1 / S₀, v.2 / S₀)
    let f_T : ℝ → ℝ := fun t => ((γ t).1 - p₀.1) * T_vec.1 + ((γ t).2 - p₀.2) * T_vec.2
    have hf_T_smooth : ContDiff ℝ (⊤ : ℕ∞) f_T :=
      (((contDiff_fst.comp hγ_smooth).sub contDiff_const).mul contDiff_const).add
        (((contDiff_snd.comp hγ_smooth).sub contDiff_const).mul contDiff_const)
    have hf_T_deriv_mid : deriv f_T t_mid = S₀ := by
      have hγ_d : HasDerivAt γ v t_mid := (hγ_smooth.differentiable (by simp) t_mid).hasDerivAt
      have h1 : HasDerivAt (fun t => (γ t).1) v.1 t_mid :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_mid hγ_d
      have h2 : HasDerivAt (fun t => (γ t).2) v.2 t_mid :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_mid hγ_d
      have hf_d : HasDerivAt f_T (v.1 * T_vec.1 + v.2 * T_vec.2) t_mid :=
        ((h1.sub_const p₀.1).mul_const T_vec.1).add ((h2.sub_const p₀.2).mul_const T_vec.2)
      rw [hf_d.deriv]
      dsimp [T_vec]
      field_simp
      linarith [hS₀_sq]
    have hf_T_deriv_cont : Continuous (deriv f_T) := hf_T_smooth.continuous_deriv (by simp)
    obtain ⟨δ_raw, hδ_raw_pos, hδ_raw⟩ :=
      Metric.continuousAt_iff.mp hf_T_deriv_cont.continuousAt (S₀ / 2) (by positivity)
    let δ₀ : ℝ := min (δ_raw / 2) (Real.pi / 4)
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
    have hδ₀_deriv : ∀ t ∈ Set.Icc (t_mid - δ₀) (t_mid + δ₀), 0 < deriv f_T t := by
      intro t ht
      have hdist : dist t t_mid < δ_raw := by
        rw [Real.dist_eq, abs_lt]
        have : δ₀ ≤ δ_raw / 2 := min_le_left _ _
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlt := hδ_raw hdist
      rw [Real.dist_eq, hf_T_deriv_mid, abs_lt] at hlt
      linarith
    have hf_T_mono : StrictMonoOn f_T (Set.Icc (t_mid - δ₀) (t_mid + δ₀)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hf_T_smooth.continuous.continuousOn
        (fun t ht => hδ₀_deriv t (interior_subset ht))
    let I_far : Set ℝ := Set.Icc (t_mid + δ₀) (t_mid + 2 * Real.pi - δ₀)
    have hδ₀_pi : δ₀ ≤ Real.pi / 4 := min_le_right _ _
    have hI_far_ne : I_far.Nonempty :=
      Set.nonempty_Icc.mpr (by linarith [Real.pi_pos])
    let g_sq : ℝ → ℝ := fun s => ((γ s).1 - p₀.1) ^ 2 + ((γ s).2 - p₀.2) ^ 2
    have hg_sq_cont : Continuous g_sq :=
      (((continuous_fst.comp hγ_smooth.continuous).sub continuous_const).pow 2).add
        (((continuous_snd.comp hγ_smooth.continuous).sub continuous_const).pow 2)
    obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
      isCompact_Icc.exists_isMinOn hI_far_ne hg_sq_cont.continuousOn
    have hg_sq_pos : 0 < g_sq s_min := by
      by_contra hle
      have h1 : (γ s_min).1 = p₀.1 := by dsimp [g_sq] at hle; nlinarith
      have h2 : (γ s_min).2 = p₀.2 := by dsimp [g_sq] at hle; nlinarith
      obtain ⟨m, hm⟩ := hMid_preimage K τ hProj0 s_min (Prod.ext h1 h2)
      change t_mid - s_min = (m : ℝ) * (2 * Real.pi) at hm
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hm1 : (0 : ℝ) < -(m : ℝ) * (2 * Real.pi) := by
        have : t_mid + δ₀ ≤ s_min := hs_min_mem.1
        linarith
      have hm2 : -(m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        have : s_min ≤ t_mid + 2 * Real.pi - δ₀ := hs_min_mem.2
        linarith
      have hz1 : (0 : ℤ) < -m := by
        have : (0 : ℝ) < ((-m : ℤ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast this
      have hz2 : -m < (1 : ℤ) := by
        have : ((-m : ℤ) : ℝ) < (1 : ℝ) := by push_cast; nlinarith
        exact_mod_cast this
      omega
    let ε₀ : ℝ := Real.sqrt (g_sq s_min) / 2
    have hε₀_pos : 0 < ε₀ := by positivity
    refine ⟨ε₀, hε₀_pos, fun lam ⟨hlam_pos, hlam_le⟩ θ h_hit => ?_⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := -Int.floor ((θ - (t_mid - δ₀)) / (2 * Real.pi))
    let θ' : ℝ := θ + (m : ℝ) * (2 * Real.pi)
    have hθ'_eq : γ θ' = γ θ := by
      dsimp [γ, θ']
      rw [hPer_int K.curve K.periodic θ m]
    have hθ'_lo : t_mid - δ₀ ≤ θ' := by
      have := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - (t_mid - δ₀)) / (2 * Real.pi)))
      dsimp [θ', m]; push_cast; linarith
    have hθ'_hi : θ' < t_mid + 2 * Real.pi - δ₀ := by
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ - (t_mid - δ₀)) / (2 * Real.pi)))
      dsimp [θ', m]; push_cast; linarith
    have h_hit' : γ θ' = (p₀.1 + lam * n_L.1, p₀.2 + lam * n_L.2) := by
      rw [hθ'_eq]; exact h_hit
    by_cases h_near : θ' ≤ t_mid + δ₀
    · have hθ'_Icc : θ' ∈ Set.Icc (t_mid - δ₀) (t_mid + δ₀) := ⟨hθ'_lo, h_near⟩
      have ht_mid_Icc : t_mid ∈ Set.Icc (t_mid - δ₀) (t_mid + δ₀) :=
        ⟨by linarith, by linarith⟩
      have hf_eq : f_T θ' = f_T t_mid := by
        dsimp [f_T]
        rw [h_hit']
        dsimp [p₀, n_L, T_vec]
        ring
      have h_same : θ' = t_mid := hf_T_mono.injOn hθ'_Icc ht_mid_Icc hf_eq
      rw [h_same] at h_hit'
      have hn1 : lam * n_L.1 = 0 := by
        have := congrArg Prod.fst h_hit'; dsimp [p₀] at this; linarith
      have hn2 : lam * n_L.2 = 0 := by
        have := congrArg Prod.snd h_hit'; dsimp [p₀] at this; linarith
      have hn_norm : (lam * n_L.1) ^ 2 + (lam * n_L.2) ^ 2 = lam ^ 2 := by
        dsimp [n_L]
        field_simp
        nlinarith [hS₀_sq]
      rw [hn1, hn2] at hn_norm
      nlinarith
    · have hθ'_far : θ' ∈ I_far := ⟨le_of_lt (not_le.mp h_near), le_of_lt hθ'_hi⟩
      have hmin_le : g_sq s_min ≤ g_sq θ' := hs_min hθ'_far
      have hg_val : g_sq θ' = lam ^ 2 := by
        dsimp [g_sq]
        rw [h_hit']
        dsimp [n_L]
        field_simp
        nlinarith [hS₀_sq]
      have hε_sq : ε₀ ^ 2 = g_sq s_min / 4 := by
        dsimp [ε₀]
        rw [div_pow, Real.sq_sqrt (le_of_lt hg_sq_pos)]
        norm_num
      nlinarith
  obtain ⟨ε₀, hε₀_pos, hSeg⟩ := h_s4
  have hε₀_ne : ε₀ ≠ 0 := ne_of_gt hε₀_pos
  
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    Set.nonempty_Icc.mpr (by positivity)
  obtain ⟨θ_max, _, hθ_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
    (continuous_abs.comp ((inscribedProjR3 2).continuous.comp K.smooth.continuous)).continuousOn
  let M₀ : ℝ := |projZ (K.curve θ_max)|
  have hM₀_nonneg : 0 ≤ M₀ := abs_nonneg _
  have hM₀_bound : ∀ θ : ℝ, |projZ (K.curve θ)| ≤ M₀ := by
    intro θ
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := -Int.floor (θ / (2 * Real.pi))
    let θ' : ℝ := θ + (m : ℝ) * (2 * Real.pi)
    have hθ'_Icc : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      exact ⟨by dsimp [θ', m]; push_cast; linarith, by dsimp [θ', m]; push_cast; linarith⟩
    have heq : K.curve θ' = K.curve θ := hPer_int K.curve K.periodic θ m
    rw [← heq]
    exact hθ_max hθ'_Icc
  let c_z : ℝ := 1 / (4 * (M₀ + 1))
  have hc_z_pos : 0 < c_z := by positivity
  let q_star : ℝ × ℝ := ((γ t_mid).1 + ε₀ * n_L.1, (γ t_mid).2 + ε₀ * n_L.2)
  let ψ₁ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - q_star.1, p.2 - q_star.2)
  obtain ⟨K₁, hK₁_eq, hProj1, hDeriv1⟩ :=
    h_s2 K mirrorConwayDiagram τ hProj0 Set.univ isOpen_univ (fun _ => trivial)
      ψ₁ (fun _ => (1, 0)) (fun _ => (0, 1))
      ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      (fun p₁ _ p₂ _ h => Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h]))
      (fun p _ => ((hasDerivAt_id p.1).sub_const q_star.1).prodMk (hasDerivAt_const p.1 (p.2 - q_star.2)))
      (fun p _ => (hasDerivAt_const p.2 (p.1 - q_star.1)).prodMk ((hasDerivAt_id p.2).sub_const q_star.2))
      (fun _ _ => by norm_num)
      c_z hc_z_pos
  have hIso01 : SmoothlyAmbIsotopicSet (Set.range K.curve) (Set.range K₁.curve) := by
    let scale_z : ℝ → ℝ := fun t => (1 - symmStep t) + symmStep t * c_z
    have hscale_sm : ContDiff ℝ (⊤ : ℕ∞) scale_z :=
      (contDiff_const.sub hSymmStep_smooth).add (hSymmStep_smooth.mul contDiff_const)
    have hscale_pos : ∀ t : ℝ, 0 < scale_z t := by
      intro t
      rcases hSymmStep_bounds t with ⟨hs0, hs1⟩
      dsimp [scale_z]
      by_cases hcz1 : c_z ≤ 1
      · nlinarith
      · nlinarith
    refine ⟨{
      H := fun t p => BraidClosure.mkR3
        (p 0 - symmStep t * q_star.1)
        (p 1 - symmStep t * q_star.2)
        (scale_z t * p 2)
      Hinv := fun t q => BraidClosure.mkR3
        (q 0 + symmStep t * q_star.1)
        (q 1 + symmStep t * q_star.2)
        ((scale_z t)⁻¹ * q 2)
      smooth := hMkR3_smooth
        (((inscribedProjR3 0).contDiff.comp contDiff_snd).sub
          ((hSymmStep_smooth.comp contDiff_fst).mul contDiff_const))
        (((inscribedProjR3 1).contDiff.comp contDiff_snd).sub
          ((hSymmStep_smooth.comp contDiff_fst).mul contDiff_const))
        ((hscale_sm.comp contDiff_fst).mul ((inscribedProjR3 2).contDiff.comp contDiff_snd))
      smooth_inv := hMkR3_smooth
        (((inscribedProjR3 0).contDiff.comp contDiff_snd).add
          ((hSymmStep_smooth.comp contDiff_fst).mul contDiff_const))
        (((inscribedProjR3 1).contDiff.comp contDiff_snd).add
          ((hSymmStep_smooth.comp contDiff_fst).mul contDiff_const))
        (((hscale_sm.comp contDiff_fst).inv (fun x => ne_of_gt (hscale_pos x.1))).mul
          ((inscribedProjR3 2).contDiff.comp contDiff_snd))
      inv_left := fun t x => by
        have hne : scale_z t ≠ 0 := ne_of_gt (hscale_pos t)
        apply hR3_ext <;> simp [hMkR3_0, hMkR3_1, hMkR3_2, hne]
      inv_right := fun t x => by
        have hne : scale_z t ≠ 0 := ne_of_gt (hscale_pos t)
        apply hR3_ext <;> simp [hMkR3_0, hMkR3_1, hMkR3_2, hne]
      start := by
        funext x
        apply hR3_ext <;> simp [scale_z, hSymmStep_zero, hMkR3_0, hMkR3_1, hMkR3_2]
    }, ?_⟩
    rw [← Set.range_comp']
    congr 1
    funext θ
    apply hR3_ext <;>
      simp [scale_z, hSymmStep_one, hK₁_eq θ, ψ₁, projXY, projZ,
        hMkR3_0, hMkR3_1, hMkR3_2]
  
  have hK₁_ne : ∀ θ : ℝ, projXY (K₁.curve θ) ≠ (0, 0) := by
    intro θ h0
    have hxy : projXY (K.curve θ) = q_star := by
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only [projXY, hK₁_eq θ, ψ₁, hMkR3_0, hMkR3_1] at h1 h2
      change (K.curve θ 0, K.curve θ 1) = q_star
      exact Prod.ext (by linarith) (by linarith)
    exact hSeg ε₀ ⟨hε₀_pos, le_rfl⟩ θ hxy
  have hK₁_z : ∀ θ : ℝ, |projZ (K₁.curve θ)| < 1 / 2 := by
    intro θ
    rw [projZ, hK₁_eq θ, hMkR3_2, abs_mul, abs_of_pos hc_z_pos]
    have hb := hM₀_bound θ
    dsimp [c_z]
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    linarith
  let U_μ : Set (ℝ × ℝ) := ({(0, 0)} : Set (ℝ × ℝ))ᶜ
  have hU_μ_open : IsOpen U_μ := isOpen_compl_singleton
  have hU_μ_r2 : ∀ p ∈ U_μ, 0 < p.1 ^ 2 + p.2 ^ 2 := by
    intro p hp
    by_contra hle
    have hp1 : p.1 = 0 := by nlinarith
    have hp2 : p.2 = 0 := by nlinarith
    exact hp (Prod.ext hp1 hp2)
  let μ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (4 * p.1 / (p.1 ^ 2 + p.2 ^ 2), -4 * p.2 / (p.1 ^ 2 + p.2 ^ 2))
  let μ_u : ℝ × ℝ → ℝ × ℝ := fun p =>
    (4 * (p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2,
     8 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2)
  let μ_v : ℝ × ℝ → ℝ × ℝ := fun p =>
    (-8 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2,
     4 * (p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2)
  have hμ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) μ U_μ := by
    have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) U_μ :=
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn
    have hne : ∀ p ∈ U_μ, p.1 ^ 2 + p.2 ^ 2 ≠ 0 := fun p hp => ne_of_gt (hU_μ_r2 p hp)
    exact (((contDiff_const.mul contDiff_fst).contDiffOn).div hr2 hne).prodMk
      (((contDiff_const.mul contDiff_snd).contDiffOn).div hr2 hne)
  have hμ_inv : ∀ p ∈ U_μ, μ (μ p) = p := by
    intro p hp
    have hr_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (hU_μ_r2 p hp)
    have hμr_pos : 0 < (4 * p.1 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 +
        (-4 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
      have h_eq : (4 * p.1 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 +
          (-4 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 = 16 / (p.1 ^ 2 + p.2 ^ 2) := by
        field_simp; ring
      rw [h_eq]
      have := hU_μ_r2 p hp
      positivity
    have hμr_ne : (4 * p.1 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 +
        (-4 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 ≠ 0 := ne_of_gt hμr_pos
    ext <;> dsimp [μ] <;> field_simp
  have hμ_inj : Set.InjOn μ U_μ := by
    intro p hp q hq heq
    rw [← hμ_inv p hp, ← hμ_inv q hq, heq]
  have hμ_du : ∀ p ∈ U_μ, HasDerivAt (fun x => μ (x, p.2)) (μ_u p) p.1 := by
    intro p hp
    have hr_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (hU_μ_r2 p hp)
    have hd_den : HasDerivAt (fun x : ℝ => x ^ 2 + p.2 ^ 2) (2 * p.1) p.1 :=
      (((hasDerivAt_id p.1).pow 2).add_const (p.2 ^ 2)).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun x : ℝ => 4 * x / (x ^ 2 + p.2 ^ 2)) (μ_u p).1 p.1 :=
      ((((hasDerivAt_id p.1).const_mul 4).div hd_den hr_ne)).congr_deriv (by simp [μ_u]; ring)
    have hd2 : HasDerivAt (fun x : ℝ => -4 * p.2 / (x ^ 2 + p.2 ^ 2)) (μ_u p).2 p.1 :=
      (((hasDerivAt_const p.1 (-4 * p.2)).div hd_den hr_ne)).congr_deriv (by simp [μ_u]; ring)
    exact hd1.prodMk hd2
  have hμ_dv : ∀ p ∈ U_μ, HasDerivAt (fun y => μ (p.1, y)) (μ_v p) p.2 := by
    intro p hp
    have hr_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt (hU_μ_r2 p hp)
    have hd_den : HasDerivAt (fun y : ℝ => p.1 ^ 2 + y ^ 2) (2 * p.2) p.2 :=
      ((hasDerivAt_const p.2 (p.1 ^ 2)).add ((hasDerivAt_id p.2).pow 2)).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun y : ℝ => 4 * p.1 / (p.1 ^ 2 + y ^ 2)) (μ_v p).1 p.2 :=
      (((hasDerivAt_const p.2 (4 * p.1)).div hd_den hr_ne)).congr_deriv (by simp [μ_v]; ring)
    have hd2 : HasDerivAt (fun y : ℝ => -4 * y / (p.1 ^ 2 + y ^ 2)) (μ_v p).2 p.2 :=
      ((((hasDerivAt_id p.2).const_mul (-4)).div hd_den hr_ne)).congr_deriv (by simp [μ_v]; ring)
    exact hd1.prodMk hd2
  have hμ_det : ∀ p ∈ U_μ, 0 < (μ_u p).1 * (μ_v p).2 - (μ_u p).2 * (μ_v p).1 := by
    intro p hp
    have hr_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := hU_μ_r2 p hp
    have hr_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := ne_of_gt hr_pos
    have h_eq : (μ_u p).1 * (μ_v p).2 - (μ_u p).2 * (μ_v p).1 =
        16 / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
      dsimp [μ_u, μ_v]
      field_simp
      ring
    rw [h_eq]
    positivity
  obtain ⟨K₂, hK₂_eq, hProj2, hDeriv2⟩ :=
    h_s2 K₁ mirrorConwayDiagram τ hProj1 U_μ hU_μ_open (fun θ => hK₁_ne θ)
      μ μ_u μ_v hμ_smooth hμ_inj hμ_du hμ_dv hμ_det 1 one_pos
  obtain ⟨Γ₁, Γ₂, hΓ₁_fam, hΓ₂_fam, hΓ₁_r, hΓ₂_r, hMid_iso⟩ :=
    h_s3 K₁ K₂ hK₁_ne hK₁_z (fun θ => by
      rw [hK₂_eq θ, one_mul]
      rfl)
  have hIso12 : SmoothlyAmbIsotopicSet (Set.range K₁.curve) (Set.range K₂.curve) := by
    have h1 := h_s1 Γ₁ hΓ₁_fam
    have h2 := h_s1 Γ₂ hΓ₂_fam
    rw [hΓ₁_r] at h1
    rw [hΓ₂_r] at h2
    exact hSmooth_trans h1 (hSmooth_trans hMid_iso (hSmooth_symm h2))
  
  have hv2_div_le : -1 ≤ v.2 / S₀ ∧ v.2 / S₀ ≤ 1 := by
    have habs : |v.2| ≤ S₀ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hS₀_pos)]
      exact Real.sqrt_le_sqrt (by linarith [hS₀_sq, sq_nonneg v.1])
    rw [abs_le] at habs
    exact ⟨(le_div_iff₀ hS₀_pos).mpr (by linarith), (div_le_iff₀ hS₀_pos).mpr (by linarith)⟩
  let α₀ : ℝ := if 0 ≤ v.1 then Real.arccos (v.2 / S₀) else -Real.arccos (v.2 / S₀)
  have hcos_α₀ : Real.cos α₀ = v.2 / S₀ := by
    dsimp [α₀]
    split_ifs
    · exact Real.cos_arccos hv2_div_le.1 hv2_div_le.2
    · rw [Real.cos_neg, Real.cos_arccos hv2_div_le.1 hv2_div_le.2]
  have hsin_α₀ : Real.sin α₀ = v.1 / S₀ := by
    have hsqrt_eq : Real.sqrt (1 - (v.2 / S₀) ^ 2) = |v.1| / S₀ := by
      have h_alg : 1 - (v.2 / S₀) ^ 2 = (v.1 / S₀) ^ 2 := by
        field_simp
        linarith [hS₀_sq]
      rw [h_alg, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hS₀_pos]
    dsimp [α₀]
    split_ifs with hv1_nonneg
    · rw [Real.sin_arccos, hsqrt_eq, abs_of_nonneg hv1_nonneg]
    · rw [Real.sin_neg, Real.sin_arccos, hsqrt_eq, abs_of_neg (not_le.mp hv1_nonneg)]
      ring
  let ψ₃ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (Real.cos α₀ * p.1 + Real.sin α₀ * p.2 - 4 / ε₀,
     -Real.sin α₀ * p.1 + Real.cos α₀ * p.2)
  have hψ₃_inj : Set.InjOn ψ₃ Set.univ := by
    intro p _ q _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [ψ₃] at h1 h2
    have hpq1 : p.1 = q.1 := by
      linear_combination Real.cos α₀ * h1 - Real.sin α₀ * h2 -
        (p.1 - q.1) * Real.cos_sq_add_sin_sq α₀
    have hpq2 : p.2 = q.2 := by
      linear_combination Real.sin α₀ * h1 + Real.cos α₀ * h2 -
        (p.2 - q.2) * Real.cos_sq_add_sin_sq α₀
    exact Prod.ext hpq1 hpq2
  obtain ⟨K_al, hKal_eq, hProjAl, hDerivAl⟩ :=
    h_s2 K₂ mirrorConwayDiagram τ hProj2 Set.univ isOpen_univ (fun _ => trivial)
      ψ₃ (fun _ => (Real.cos α₀, -Real.sin α₀)) (fun _ => (Real.sin α₀, Real.cos α₀))
      ((((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).sub contDiff_const).prodMk
        (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)))).contDiffOn
      hψ₃_inj
      (fun p _ =>
        ((((((hasDerivAt_id p.1).const_mul (Real.cos α₀)).add_const
          (Real.sin α₀ * p.2)).sub_const (4 / ε₀)).congr_deriv (by ring))).prodMk
        ((((hasDerivAt_id p.1).const_mul (-Real.sin α₀)).add_const
          (Real.cos α₀ * p.2)).congr_deriv (by ring)))
      (fun p _ =>
        (((((hasDerivAt_const p.2 (Real.cos α₀ * p.1)).add
          ((hasDerivAt_id p.2).const_mul (Real.sin α₀))).sub_const (4 / ε₀)).congr_deriv (by ring))).prodMk
        (((hasDerivAt_const p.2 (-Real.sin α₀ * p.1)).add
          ((hasDerivAt_id p.2).const_mul (Real.cos α₀))).congr_deriv (by ring)))
      (fun _ _ => by
        have : Real.cos α₀ * Real.cos α₀ - (-Real.sin α₀) * Real.sin α₀ = 1 := by
          linear_combination Real.cos_sq_add_sin_sq α₀
        linarith)
      1 one_pos
  have hIso23 : SmoothlyAmbIsotopicSet (Set.range K₂.curve) (Set.range K_al.curve) := by
    refine ⟨{
      H := fun t p =>
        let β := symmStep t * α₀
        let dx := symmStep t * (4 / ε₀)
        BraidClosure.mkR3
          (Real.cos β * p 0 + Real.sin β * p 1 - dx)
          (-Real.sin β * p 0 + Real.cos β * p 1)
          (p 2)
      Hinv := fun t q =>
        let β := symmStep t * α₀
        let dx := symmStep t * (4 / ε₀)
        BraidClosure.mkR3
          (Real.cos β * (q 0 + dx) - Real.sin β * q 1)
          (Real.sin β * (q 0 + dx) + Real.cos β * q 1)
          (q 2)
      smooth := by
        let β_p : ℝ × R3 → ℝ := fun x => symmStep x.1 * α₀
        let dx_p : ℝ × R3 → ℝ := fun x => symmStep x.1 * (4 / ε₀)
        have hβ : ContDiff ℝ (⊤ : ℕ∞) β_p := (hSymmStep_smooth.comp contDiff_fst).mul contDiff_const
        have hdx : ContDiff ℝ (⊤ : ℕ∞) dx_p := (hSymmStep_smooth.comp contDiff_fst).mul contDiff_const
        have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 0) :=
          (inscribedProjR3 0).contDiff.comp contDiff_snd
        have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 1) :=
          (inscribedProjR3 1).contDiff.comp contDiff_snd
        have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 2) :=
          (inscribedProjR3 2).contDiff.comp contDiff_snd
        change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => BraidClosure.mkR3
          (Real.cos (β_p x) * x.2 0 + Real.sin (β_p x) * x.2 1 - dx_p x)
          (-Real.sin (β_p x) * x.2 0 + Real.cos (β_p x) * x.2 1)
          (x.2 2))
        exact hMkR3_smooth
          ((((Real.contDiff_cos.comp hβ).mul hp0).add ((Real.contDiff_sin.comp hβ).mul hp1)).sub hdx)
          (((Real.contDiff_sin.comp hβ).neg.mul hp0).add ((Real.contDiff_cos.comp hβ).mul hp1))
          hp2
      smooth_inv := by
        let β_p : ℝ × R3 → ℝ := fun x => symmStep x.1 * α₀
        let dx_p : ℝ × R3 → ℝ := fun x => symmStep x.1 * (4 / ε₀)
        have hβ : ContDiff ℝ (⊤ : ℕ∞) β_p := (hSymmStep_smooth.comp contDiff_fst).mul contDiff_const
        have hdx : ContDiff ℝ (⊤ : ℕ∞) dx_p := (hSymmStep_smooth.comp contDiff_fst).mul contDiff_const
        have hq0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 0) :=
          (inscribedProjR3 0).contDiff.comp contDiff_snd
        have hq1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 1) :=
          (inscribedProjR3 1).contDiff.comp contDiff_snd
        have hq2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => x.2 2) :=
          (inscribedProjR3 2).contDiff.comp contDiff_snd
        change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × R3 => BraidClosure.mkR3
          (Real.cos (β_p x) * (x.2 0 + dx_p x) - Real.sin (β_p x) * x.2 1)
          (Real.sin (β_p x) * (x.2 0 + dx_p x) + Real.cos (β_p x) * x.2 1)
          (x.2 2))
        exact hMkR3_smooth
          (((Real.contDiff_cos.comp hβ).mul (hq0.add hdx)).sub ((Real.contDiff_sin.comp hβ).mul hq1))
          (((Real.contDiff_sin.comp hβ).mul (hq0.add hdx)).add ((Real.contDiff_cos.comp hβ).mul hq1))
          hq2
      inv_left := fun t x => by
        apply hR3_ext <;> simp only [hMkR3_0, hMkR3_1, hMkR3_2]
        · linear_combination (x 0) * Real.cos_sq_add_sin_sq (symmStep t * α₀)
        · linear_combination (x 1) * Real.cos_sq_add_sin_sq (symmStep t * α₀)
      inv_right := fun t x => by
        apply hR3_ext <;> simp only [hMkR3_0, hMkR3_1, hMkR3_2]
        · linear_combination (x 0 + symmStep t * (4 / ε₀)) * Real.cos_sq_add_sin_sq (symmStep t * α₀)
        · linear_combination (x 1) * Real.cos_sq_add_sin_sq (symmStep t * α₀)
      start := by
        funext x
        apply hR3_ext <;> simp [hSymmStep_zero, hMkR3_0, hMkR3_1, hMkR3_2]
    }, ?_⟩
    rw [← Set.range_comp']
    congr 1
    funext θ
    apply hR3_ext <;>
      simp [hSymmStep_one, hKal_eq θ, ψ₃, projXY, projZ,
        hMkR3_0, hMkR3_1, hMkR3_2]
  
  have hp₁_mid : projXY (K₁.curve t_mid) = (ε₀ * v.2 / S₀, -ε₀ * v.1 / S₀) := by
    simp only [projXY, hK₁_eq t_mid, ψ₁, q_star, γ, n_L, Function.comp_apply, hMkR3_0, hMkR3_1]
    ext <;> ring
  have hp₁_r2 : (projXY (K₁.curve t_mid)).1 ^ 2 + (projXY (K₁.curve t_mid)).2 ^ 2 = ε₀ ^ 2 := by
    rw [hp₁_mid]
    dsimp only
    field_simp
    rw [hS₀_sq]
    ring
  have hp₂_mid : projXY (K₂.curve t_mid) = (4 * v.2 / (ε₀ * S₀), 4 * v.1 / (ε₀ * S₀)) := by
    simp only [projXY, hK₂_eq t_mid, hMkR3_0, hMkR3_1]
    change μ (projXY (K₁.curve t_mid)) = _
    dsimp only [μ]
    rw [hp₁_r2, hp₁_mid]
    ext <;> dsimp only <;> field_simp
  have hKal_mid : projXY (K_al.curve t_mid) = (0, 0) := by
    simp only [projXY, hKal_eq t_mid, hMkR3_0, hMkR3_1]
    change ψ₃ (projXY (K₂.curve t_mid)) = (0, 0)
    rw [hp₂_mid]
    dsimp only [ψ₃]
    rw [hcos_α₀, hsin_α₀]
    ext <;> dsimp only <;> field_simp
    · rw [hS₀_sq]; ring
    · ring
  have hKal_vel_mid : (deriv (projXY ∘ K_al.curve) t_mid).2 < 0 := by
    have hd1 : deriv (projXY ∘ K₁.curve) t_mid = v := by
      have h := hDeriv1 t_mid
      dsimp only at h
      rw [h]
      ext <;> dsimp [v, γ] <;> ring
    have hd2 : deriv (projXY ∘ K₂.curve) t_mid = (4 * v.1 / ε₀ ^ 2, -4 * v.2 / ε₀ ^ 2) := by
      have h := hDeriv2 t_mid
      dsimp only at h
      rw [h, hd1]
      dsimp only [μ_u, μ_v]
      rw [hp₁_r2, hp₁_mid]
      ext <;> dsimp only <;> field_simp <;> rw [hS₀_sq] <;> ring
    have hdal := hDerivAl t_mid
    dsimp only at hdal
    rw [hdal, hd2, hcos_α₀, hsin_α₀]
    have h_val : (4 * v.1 / ε₀ ^ 2) * -(v.1 / S₀) + (-4 * v.2 / ε₀ ^ 2) * (v.2 / S₀) =
        -(4 * S₀ / ε₀ ^ 2) := by
      field_simp
      rw [hS₀_sq]
      ring
    dsimp only
    rw [h_val]
    have : 0 < 4 * S₀ / ε₀ ^ 2 := by positivity
    linarith
  have hKal_east : ∀ x : ℝ, 0 < x → ∀ θ : ℝ, projXY (K_al.curve θ) ≠ (x, 0) := by
    intro x hx_pos θ h_eq
    have hψ₃_eq : ψ₃ (projXY (K₂.curve θ)) = (x, 0) := by
      simpa [projXY, hKal_eq θ, hMkR3_0, hMkR3_1] using h_eq
    let R_x : ℝ := x + 4 / ε₀
    have hRx_gt : 4 / ε₀ < R_x := by dsimp [R_x]; linarith
    have hRx_pos : 0 < R_x := lt_trans (by positivity) hRx_gt
    have hRx_ne : R_x ≠ 0 := ne_of_gt hRx_pos
    have hK₂_pt : projXY (K₂.curve θ) = (R_x * v.2 / S₀, R_x * v.1 / S₀) := by
      apply hψ₃_inj (trivial : _ ∈ Set.univ) (trivial : _ ∈ Set.univ)
      rw [hψ₃_eq]
      dsimp only [ψ₃, R_x]
      rw [hcos_α₀, hsin_α₀]
      ext <;> dsimp only <;> field_simp
      · rw [hS₀_sq]; ring
      · ring
    have hμ_pt : μ (projXY (K₁.curve θ)) = (R_x * v.2 / S₀, R_x * v.1 / S₀) := by
      simpa [projXY, hK₂_eq θ, hMkR3_0, hMkR3_1] using hK₂_pt
    have hK₁_pt : projXY (K₁.curve θ) = (4 * v.2 / (R_x * S₀), -4 * v.1 / (R_x * S₀)) := by
      have hinv := hμ_inv (projXY (K₁.curve θ)) (hK₁_ne θ)
      rw [hμ_pt] at hinv
      rw [← hinv]
      have hden : (R_x * v.2 / S₀) ^ 2 + (R_x * v.1 / S₀) ^ 2 = R_x ^ 2 := by
        field_simp
        rw [hS₀_sq]
        ring
      dsimp only [μ]
      rw [hden]
      ext <;> dsimp only <;> field_simp
    let lam : ℝ := ε₀ - 4 / R_x
    have hlam_pos : 0 < lam := by
      dsimp [lam]
      have : 4 / R_x < ε₀ := (div_lt_iff₀ hRx_pos).mpr (by
        have := (div_lt_iff₀ hε₀_pos).mp hRx_gt
        linarith)
      linarith
    have hlam_le : lam ≤ ε₀ := by
      dsimp [lam]
      have : 0 < 4 / R_x := by positivity
      linarith
    have hK_pt : projXY (K.curve θ) =
        ((projXY (K.curve t_mid)).1 + lam * n_L.1, (projXY (K.curve t_mid)).2 + lam * n_L.2) := by
      have h1 := congrArg Prod.fst hK₁_pt
      have h2 := congrArg Prod.snd hK₁_pt
      simp only [projXY, hK₁_eq θ, ψ₁, q_star, γ, n_L, Function.comp_apply,
        hMkR3_0, hMkR3_1] at h1 h2 ⊢
      dsimp [lam]
      ext <;> dsimp only
      · have h_alg : (4 * v.2 / (R_x * S₀)) + (K.curve t_mid 0 + ε₀ * (-v.2 / S₀)) =
            K.curve t_mid 0 + (ε₀ - 4 / R_x) * (-v.2 / S₀) := by field_simp; ring
        linarith
      · have h_alg : (-4 * v.1 / (R_x * S₀)) + (K.curve t_mid 1 + ε₀ * (v.1 / S₀)) =
            K.curve t_mid 1 + (ε₀ - 4 / R_x) * (v.1 / S₀) := by field_simp; ring
        linarith
    exact hSeg lam ⟨hlam_pos, hlam_le⟩ θ hK_pt
  
  have hAligned : IsEastRayAlignedMirrorKnot K_al := by
    let γ_al : ℝ → ℝ × ℝ := projXY ∘ K_al.curve
    have hγ_al_smooth : ContDiff ℝ (⊤ : ℕ∞) γ_al := P_xy.contDiff.comp K_al.smooth
    have hτ12 : τ 1 < τ 2 := hτ_mono (by omega)
    let v_neg : ℝ := -(deriv γ_al t_mid).2
    have hv_neg_pos : 0 < v_neg := by dsimp [v_neg, γ_al]; linarith [hKal_vel_mid]
    have hdy_cont : Continuous (fun t => (deriv γ_al t).2) :=
      continuous_snd.comp (hγ_al_smooth.continuous_deriv (by simp))
    obtain ⟨δ_y, hδ_y_pos, hδ_y⟩ :=
      Metric.continuousAt_iff.mp hdy_cont.continuousAt (v_neg / 2) (by positivity)
    let δ₁ : ℝ := min (min (δ_y / 2) ((τ 2 - τ 1) / 8)) (Real.pi / 4)
    have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
    have hδ₁_dy : ∀ t ∈ Set.Icc (t_mid - δ₁) (t_mid + δ₁), (deriv γ_al t).2 < 0 := by
      intro t ht
      have hdist : dist t t_mid < δ_y := by
        rw [Real.dist_eq, abs_lt]
        have : δ₁ ≤ δ_y / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlt := hδ_y hdist
      rw [Real.dist_eq, abs_lt] at hlt
      dsimp [v_neg] at hlt
      linarith
    have hy_deriv : ∀ t : ℝ, deriv (fun s => (γ_al s).2) t = (deriv γ_al t).2 := by
      intro t
      have hd : HasDerivAt γ_al (deriv γ_al t) t :=
        (hγ_al_smooth.differentiable (by simp) t).hasDerivAt
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).deriv
    have hy_anti : StrictAntiOn (fun s => (γ_al s).2) (Set.Icc (t_mid - δ₁) (t_mid + δ₁)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (continuous_snd.comp hγ_al_smooth.continuous).continuousOn
        (fun t ht => by rw [hy_deriv t]; exact hδ₁_dy t (interior_subset ht))
    let J_far : Set ℝ := Set.Icc (t_mid + δ₁) (t_mid + 2 * Real.pi - δ₁)
    have hδ₁_pi : δ₁ ≤ Real.pi / 4 := min_le_right _ _
    have hJ_far_ne : J_far.Nonempty := Set.nonempty_Icc.mpr (by linarith [Real.pi_pos])
    let h_ray : ℝ → ℝ := fun u => (max (0 : ℝ) (-(γ_al u).1)) ^ 2 + ((γ_al u).2) ^ 2
    have hh_ray_cont : Continuous h_ray :=
      ((continuous_const.max (continuous_fst.comp hγ_al_smooth.continuous).neg).pow 2).add
        ((continuous_snd.comp hγ_al_smooth.continuous).pow 2)
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      isCompact_Icc.exists_isMinOn hJ_far_ne hh_ray_cont.continuousOn
    have hc_min_pos : 0 < h_ray u_min := by
      by_contra hle
      have hmax0 : max (0 : ℝ) (-(γ_al u_min).1) = 0 := by
        have hnn : 0 ≤ max (0 : ℝ) (-(γ_al u_min).1) := le_max_left _ _
        dsimp [h_ray] at hle
        nlinarith
      have hy0 : (γ_al u_min).2 = 0 := by dsimp [h_ray] at hle; nlinarith
      have hx_nonneg : 0 ≤ (γ_al u_min).1 := by
        have : -(γ_al u_min).1 ≤ 0 := by
          rw [← hmax0]; exact le_max_right _ _
        linarith
      rcases eq_or_lt_of_le hx_nonneg with hx0 | hx_pos
      · have h00 : projXY (K_al.curve u_min) = projXY (K_al.curve t_mid) := by
          rw [hKal_mid]
          exact Prod.ext hx0.symm hy0
        obtain ⟨m, hm⟩ := hMid_preimage K_al τ hProjAl u_min h00
        change t_mid - u_min = (m : ℝ) * (2 * Real.pi) at hm
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hm1 : (0 : ℝ) < -(m : ℝ) * (2 * Real.pi) := by
          have : t_mid + δ₁ ≤ u_min := hu_min_mem.1
          linarith
        have hm2 : -(m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
          have : u_min ≤ t_mid + 2 * Real.pi - δ₁ := hu_min_mem.2
          linarith
        have hz1 : (0 : ℤ) < -m := by
          have : (0 : ℝ) < ((-m : ℤ) : ℝ) := by push_cast; nlinarith
          exact_mod_cast this
        have hz2 : -m < (1 : ℤ) := by
          have : ((-m : ℤ) : ℝ) < (1 : ℝ) := by push_cast; nlinarith
          exact_mod_cast this
        omega
      · exact hKal_east (γ_al u_min).1 hx_pos u_min (Prod.ext rfl hy0)
    let r_loc : ℝ := Real.sqrt (h_ray u_min) / 2
    have hr_loc_pos : 0 < r_loc := by positivity
    have hx_cont : Continuous (fun t => (γ_al t).1) :=
      continuous_fst.comp hγ_al_smooth.continuous
    obtain ⟨δ_x, hδ_x_pos, hδ_x⟩ :=
      Metric.continuousAt_iff.mp (hx_cont.continuousAt (x := t_mid)) (r_loc / 2) (by positivity)
    let δ_arc : ℝ := min δ₁ (δ_x / 2)
    have hδ_arc_pos : 0 < δ_arc := lt_min hδ₁_pos (by positivity)
    have hδ_arc_le : δ_arc ≤ δ₁ := min_le_left _ _
    have hδ₁_tau : δ₁ ≤ (τ 2 - τ 1) / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hy_mid0 : (γ_al t_mid).2 = 0 := congrArg Prod.snd hKal_mid
    have hx_mid0 : (γ_al t_mid).1 = 0 := congrArg Prod.fst hKal_mid
    have hy_top_pos : 0 < (γ_al (t_mid - δ_arc)).2 := by
      rw [← hy_mid0]
      exact hy_anti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hy_bot_neg : (γ_al (t_mid + δ_arc)).2 < 0 := by
      rw [← hy_mid0]
      exact hy_anti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    let η_strip : ℝ := min (min r_loc (γ_al (t_mid - δ_arc)).2) (-(γ_al (t_mid + δ_arc)).2) / 4
    have hη_pos : 0 < η_strip :=
      div_pos (lt_min (lt_min hr_loc_pos hy_top_pos) (by linarith)) (by norm_num)
    refine ⟨τ, δ_arc, η_strip, r_loc, hProjAl, hδ_arc_pos, hη_pos, hr_loc_pos,
      by change τ 1 + 2 * δ_arc < t_mid; dsimp [t_mid]; linarith,
      by change t_mid + 2 * δ_arc < τ 2; dsimp [t_mid]; linarith,
      hKal_mid, ?_, ?_, ?_, ?_⟩
    · intro t ht
      change t ∈ Set.Icc (t_mid - δ_arc) (t_mid + δ_arc) at ht
      refine ⟨hδ₁_dy t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      have hdist : dist t t_mid < δ_x := by
        rw [Real.dist_eq, abs_lt]
        have : δ_arc ≤ δ_x / 2 := min_le_right _ _
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlt := hδ_x hdist
      rwa [Real.dist_eq, hx_mid0, sub_zero] at hlt
    · have : η_strip ≤ -(γ_al (t_mid + δ_arc)).2 / 4 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      change (γ_al (t_mid + δ_arc)).2 < -2 * η_strip
      linarith
    · have : η_strip ≤ (γ_al (t_mid - δ_arc)).2 / 4 :=
        div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
      change 2 * η_strip < (γ_al (t_mid - δ_arc)).2
      linarith
    · intro s _ hs_y hs_x
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let m : ℤ := -Int.floor ((s - (t_mid - δ₁)) / (2 * Real.pi))
      let s' : ℝ := s + (m : ℝ) * (2 * Real.pi)
      refine ⟨m, ?_⟩
      have hs'_eq : γ_al s' = γ_al s := by
        dsimp [γ_al, s']
        rw [hPer_int K_al.curve K_al.periodic s m]
      have hs'_lo : t_mid - δ₁ ≤ s' := by
        have := (le_div_iff₀ h2pi).mp (Int.floor_le ((s - (t_mid - δ₁)) / (2 * Real.pi)))
        dsimp [s', m]; push_cast; linarith
      have hs'_hi : s' < t_mid + 2 * Real.pi - δ₁ := by
        have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s - (t_mid - δ₁)) / (2 * Real.pi)))
        dsimp [s', m]; push_cast; linarith
      have hs'_not_far : s' < t_mid + δ₁ := by
        by_contra hge
        have hmem_far : s' ∈ J_far := ⟨not_lt.mp hge, le_of_lt hs'_hi⟩
        have hmin_le : h_ray u_min ≤ h_ray s' := hu_min hmem_far
        have hmax_le : max (0 : ℝ) (-(γ_al s').1) ≤ r_loc := by
          rw [hs'_eq]
          exact max_le (le_of_lt hr_loc_pos) (by change -r_loc ≤ (γ_al s).1 at hs_x; linarith)
        have hmax_sq : (max (0 : ℝ) (-(γ_al s').1)) ^ 2 ≤ h_ray u_min / 4 := by
          have hnn : 0 ≤ max (0 : ℝ) (-(γ_al s').1) := le_max_left _ _
          have hr_sq : r_loc ^ 2 = h_ray u_min / 4 := by
            dsimp [r_loc]
            rw [div_pow, Real.sq_sqrt (le_of_lt hc_min_pos)]
            norm_num
          nlinarith
        have hη_r : 2 * η_strip ≤ r_loc / 2 := by
          have : η_strip ≤ r_loc / 4 :=
            div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
          linarith
        have hy_abs : |(γ_al s').2| ≤ r_loc / 2 := by
          rw [hs'_eq, abs_le]
          rcases hs_y with ⟨hy1, hy2⟩
          change -2 * η_strip ≤ (γ_al s).2 at hy1
          change (γ_al s).2 ≤ 2 * η_strip at hy2
          exact ⟨by linarith, by linarith⟩
        have hy_sq : ((γ_al s').2) ^ 2 ≤ h_ray u_min / 16 := by
          have hsq : ((γ_al s').2) ^ 2 ≤ (r_loc / 2) ^ 2 := by
            rw [← sq_abs]
            have := abs_nonneg (γ_al s').2
            nlinarith
          have hr_sq : (r_loc / 2) ^ 2 = h_ray u_min / 16 := by
            dsimp [r_loc]
            rw [div_div, div_pow, Real.sq_sqrt (le_of_lt hc_min_pos)]
            norm_num
          linarith
        dsimp [h_ray] at hmin_le
        linarith
      have hs'_Icc : s' ∈ Set.Icc (t_mid - δ₁) (t_mid + δ₁) := ⟨hs'_lo, le_of_lt hs'_not_far⟩
      have h_gt_lo : t_mid - δ_arc < s' := by
        by_contra hle
        have h_ge_y : (γ_al (t_mid - δ_arc)).2 ≤ (γ_al s').2 := by
          rcases eq_or_lt_of_le (not_lt.mp hle) with heq_s | hlt
          · rw [heq_s]
          · exact le_of_lt (hy_anti hs'_Icc ⟨by linarith, by linarith⟩ hlt)
        rw [hs'_eq] at h_ge_y
        have : η_strip ≤ (γ_al (t_mid - δ_arc)).2 / 4 :=
          div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
        have hy2 : (γ_al s).2 ≤ 2 * η_strip := hs_y.2
        linarith
      have h_lt_hi : s' < t_mid + δ_arc := by
        by_contra hge
        have h_le_y : (γ_al s').2 ≤ (γ_al (t_mid + δ_arc)).2 := by
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq_s | hlt
          · rw [heq_s]
          · exact le_of_lt (hy_anti ⟨by linarith, by linarith⟩ hs'_Icc hlt)
        rw [hs'_eq] at h_le_y
        have : η_strip ≤ -(γ_al (t_mid + δ_arc)).2 / 4 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hy1 : -2 * η_strip ≤ (γ_al s).2 := hs_y.1
        linarith
      exact ⟨h_gt_lo, h_lt_hi⟩
  exact ⟨K_al, hSmooth_trans hIso01 (hSmooth_trans hIso12 hIso23), hAligned⟩


theorem shifted_inscribed_simple_and_valid_radius (K : Knot) :
    ∃ N₁ : ℕ, 3 ≤ N₁ ∧
      ∀ N : ℕ, N₁ ≤ N → ∀ θ₀ : ℝ,
        IsSimplePoly (shiftedInscribedVertices K θ₀ N) ∧
        ValidRoundingRadius (shiftedInscribedVertices K θ₀ N) (1 / 4 : ℝ) :=
by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  
  have hPerZ_of : ∀ (g : ℝ → R3), (∀ t, g (t + 2 * Real.pi) = g t) →
      ∀ (q : ℤ) (t : ℝ), g (t + (q : ℝ) * (2 * Real.pi)) = g t := by
    intro g hg q
    induction q using Int.induction_on with
    | zero =>
      intro t
      simp
    | succ n ih =>
      intro t
      have hsplit : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [hsplit, hg, ih]
    | pred n ih =>
      intro t
      have hsplit : (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      calc g (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
          = g ((t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi) := (hg _).symm
        _ = g (t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) := by rw [hsplit]
        _ = g t := ih t
  have hDerivPer_of : ∀ (g : ℝ → R3), (∀ t, g (t + 2 * Real.pi) = g t) →
      ∀ t, deriv g (t + 2 * Real.pi) = deriv g t := by
    intro g hg t
    have hfun : (fun s => g (s + 2 * Real.pi)) = g := by funext s; exact hg s
    calc deriv g (t + 2 * Real.pi)
        = deriv (fun s => g (s + 2 * Real.pi)) t := (deriv_comp_add_const g (2 * Real.pi) t).symm
      _ = deriv g t := by rw [hfun]
  have hPerK : ∀ (q : ℤ) (t : ℝ), K.curve (t + (q : ℝ) * (2 * Real.pi)) = K.curve t :=
    hPerZ_of K.curve K.periodic
  have hPerD1 : ∀ t, deriv K.curve (t + 2 * Real.pi) = deriv K.curve t :=
    hDerivPer_of K.curve K.periodic
  have hPerD : ∀ (q : ℤ) (t : ℝ), deriv K.curve (t + (q : ℝ) * (2 * Real.pi)) = deriv K.curve t :=
    hPerZ_of (deriv K.curve) hPerD1
  have hPerDD1 : ∀ t, deriv (deriv K.curve) (t + 2 * Real.pi) = deriv (deriv K.curve) t :=
    hDerivPer_of (deriv K.curve) hPerD1
  have hPerDD : ∀ (q : ℤ) (t : ℝ),
      deriv (deriv K.curve) (t + (q : ℝ) * (2 * Real.pi)) = deriv (deriv K.curve) t :=
    hPerZ_of (deriv (deriv K.curve)) hPerDD1
  have hMod2pi : ∀ u : ℝ,
      let q := Int.floor (u / (2 * Real.pi))
      let u₀ := u - (q : ℝ) * (2 * Real.pi)
      0 ≤ u₀ ∧ u₀ < 2 * Real.pi ∧ u = u₀ + (q : ℝ) * (2 * Real.pi) := by
    intro u
    dsimp only
    set q := Int.floor (u / (2 * Real.pi))
    have hle : (q : ℝ) * (2 * Real.pi) ≤ u := by
      have h1 : (q : ℝ) ≤ u / (2 * Real.pi) := Int.floor_le _
      exact (le_div_iff₀ h2pi_pos).mp h1
    have hlt : u < ((q : ℝ) + 1) * (2 * Real.pi) := by
      have h2 : u / (2 * Real.pi) < (q : ℝ) + 1 := Int.lt_floor_add_one _
      exact (div_lt_iff₀ h2pi_pos).mp h2
    refine ⟨by linarith, by linarith, by ring⟩
  
  have hCD2 : ContDiff ℝ 2 K.curve := K.smooth.of_le (by decide)
  have hCD1_D : ContDiff ℝ 1 (deriv K.curve) :=
    (K.smooth.of_le (by decide : (1 + 1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).deriv'
  have hDiffK : Differentiable ℝ K.curve := hCD2.differentiable (by decide)
  have hDiffD : Differentiable ℝ (deriv K.curve) := hCD1_D.differentiable (by decide)
  have hContK : Continuous K.curve := hCD2.continuous
  have hContD : Continuous (deriv K.curve) := hCD1_D.continuous
  have hContDD : Continuous (deriv (deriv K.curve)) := hCD1_D.continuous_deriv le_rfl
  let I : Set ℝ := Set.Icc 0 (2 * Real.pi)
  have hI_nonempty : I.Nonempty := ⟨0, le_rfl, le_of_lt h2pi_pos⟩
  obtain ⟨θ_min, _, hMinD⟩ :=
    isCompact_Icc.exists_isMinOn hI_nonempty (continuous_norm.comp hContD).continuousOn
  rw [isMinOn_iff] at hMinD
  let v_min : ℝ := ‖deriv K.curve θ_min‖
  have hv_min_pos : 0 < v_min := norm_pos_iff.mpr (K.immersion θ_min)
  have hv_min_le : ∀ u : ℝ, v_min ≤ ‖deriv K.curve u‖ := by
    intro u
    obtain ⟨hu0, hu2pi, hu_eq⟩ := hMod2pi u
    set q := Int.floor (u / (2 * Real.pi))
    set u₀ := u - (q : ℝ) * (2 * Real.pi)
    have hEqD : deriv K.curve u = deriv K.curve u₀ := by
      rw [hu_eq, hPerD q u₀]
    rw [hEqD]
    exact hMinD u₀ ⟨hu0, le_of_lt hu2pi⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hContD.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hContDD.continuousOn
  let v_max : ℝ := max 1 M₁
  let C₂ : ℝ := max 1 M₂
  have hv_max_ge1 : 1 ≤ v_max := le_max_left 1 M₁
  have hC₂_ge1 : 1 ≤ C₂ := le_max_left 1 M₂
  have hC₂_pos : 0 < C₂ := by linarith
  have hv_max_ge : ∀ u : ℝ, ‖deriv K.curve u‖ ≤ v_max := by
    intro u
    obtain ⟨hu0, hu2pi, hu_eq⟩ := hMod2pi u
    set q := Int.floor (u / (2 * Real.pi))
    set u₀ := u - (q : ℝ) * (2 * Real.pi)
    have hEqD : deriv K.curve u = deriv K.curve u₀ := by
      rw [hu_eq, hPerD q u₀]
    rw [hEqD]
    exact le_trans (hM₁ u₀ ⟨hu0, le_of_lt hu2pi⟩) (le_max_right 1 M₁)
  have hDD_le : ∀ u : ℝ, ‖deriv (deriv K.curve) u‖ ≤ C₂ := by
    intro u
    obtain ⟨hu0, hu2pi, hu_eq⟩ := hMod2pi u
    set q := Int.floor (u / (2 * Real.pi))
    set u₀ := u - (q : ℝ) * (2 * Real.pi)
    have hEqDD : deriv (deriv K.curve) u = deriv (deriv K.curve) u₀ := by
      rw [hu_eq, hPerDD q u₀]
    rw [hEqDD]
    exact le_trans (hM₂ u₀ ⟨hu0, le_of_lt hu2pi⟩) (le_max_right 1 M₂)
  
  have hLipD : ∀ a b : ℝ, ‖deriv K.curve a - deriv K.curve b‖ ≤ C₂ * |a - b| := by
    intro a b
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (fun x _ => hDiffD x) (fun x _ => hDD_le x)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa only [Real.norm_eq_abs] using h
  have hTaylor : ∀ u u₀ : ℝ,
      ‖K.curve u - K.curve u₀ - (u - u₀) • deriv K.curve u₀‖ ≤ C₂ * (u - u₀) ^ 2 := by
    intro u u₀
    let g : ℝ → R3 := fun ξ => K.curve ξ - (ξ - u₀) • deriv K.curve u₀
    have hg_deriv : ∀ ξ : ℝ, HasDerivAt g (deriv K.curve ξ - deriv K.curve u₀) ξ := by
      intro ξ
      have h1 : HasDerivAt K.curve (deriv K.curve ξ) ξ := (hDiffK ξ).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s - u₀) • deriv K.curve u₀)
          ((1 : ℝ) • deriv K.curve u₀) ξ :=
        ((hasDerivAt_id ξ).sub_const u₀).smul_const (deriv K.curve u₀)
      rw [one_smul] at h2
      exact h1.sub h2
    have hg_bound : ∀ ξ ∈ Set.uIcc u₀ u, ‖deriv g ξ‖ ≤ C₂ * |u - u₀| := by
      intro ξ hξ
      rw [(hg_deriv ξ).deriv]
      have habs : |ξ - u₀| ≤ |u - u₀| := by
        rw [Set.mem_uIcc] at hξ
        rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
      exact le_trans (hLipD ξ u₀) (mul_le_mul_of_nonneg_left habs (le_of_lt hC₂_pos))
    have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.uIcc u₀ u)
      (fun ξ _ => (hg_deriv ξ).differentiableAt)
      hg_bound
      (convex_uIcc u₀ u)
      Set.left_mem_uIcc
      Set.right_mem_uIcc
    have hgu : g u - g u₀ = K.curve u - K.curve u₀ - (u - u₀) • deriv K.curve u₀ := by
      dsimp only [g]
      rw [sub_self, zero_smul, sub_zero]
      abel
    rw [hgu, Real.norm_eq_abs] at hMVT
    calc ‖K.curve u - K.curve u₀ - (u - u₀) • deriv K.curve u₀‖
        ≤ C₂ * |u - u₀| * |u - u₀| := hMVT
      _ = C₂ * |u - u₀| ^ 2 := by ring
      _ = C₂ * (u - u₀) ^ 2 := by rw [sq_abs]
  have hMidChord : ∀ a h τ : ℝ, 0 ≤ h → 0 ≤ τ → τ ≤ 1 →
      ‖(1 - τ) • K.curve a + τ • K.curve (a + h) - K.curve (a + τ * h)‖ ≤
        (1 / 4) * C₂ * h ^ 2 := by
    intro a h τ hh hτ0 hτ1
    let u₀ : ℝ := a + τ * h
    let eA : R3 := K.curve a - K.curve u₀ - (a - u₀) • deriv K.curve u₀
    let eB : R3 := K.curve (a + h) - K.curve u₀ - (a + h - u₀) • deriv K.curve u₀
    have hvec : (1 - τ) • K.curve a + τ • K.curve (a + h) - K.curve u₀ =
        (1 - τ) • eA + τ • eB := by
      dsimp only [eA, eB, u₀]
      module
    have heA : ‖eA‖ ≤ C₂ * (τ * h) ^ 2 := by
      have hT := hTaylor a u₀
      have hdiff : (a - u₀) ^ 2 = (τ * h) ^ 2 := by dsimp only [u₀]; ring
      rw [hdiff] at hT
      exact hT
    have heB : ‖eB‖ ≤ C₂ * ((1 - τ) * h) ^ 2 := by
      have hT := hTaylor (a + h) u₀
      have hdiff : (a + h - u₀) ^ 2 = ((1 - τ) * h) ^ 2 := by dsimp only [u₀]; ring
      rw [hdiff] at hT
      exact hT
    have h1τ : 0 ≤ 1 - τ := by linarith
    have hquad : τ * (1 - τ) ≤ 1 / 4 := by nlinarith [sq_nonneg (τ - 1 / 2)]
    have hCh2 : 0 ≤ C₂ * h ^ 2 := by positivity
    rw [hvec]
    calc ‖(1 - τ) • eA + τ • eB‖
        ≤ ‖(1 - τ) • eA‖ + ‖τ • eB‖ := norm_add_le _ _
      _ = (1 - τ) * ‖eA‖ + τ * ‖eB‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1τ, Real.norm_of_nonneg hτ0]
      _ ≤ (1 - τ) * (C₂ * (τ * h) ^ 2) + τ * (C₂ * ((1 - τ) * h) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left heA h1τ) (mul_le_mul_of_nonneg_left heB hτ0)
      _ = (τ * (1 - τ)) * (C₂ * h ^ 2) := by ring
      _ ≤ (1 / 4) * (C₂ * h ^ 2) := mul_le_mul_of_nonneg_right hquad hCh2
      _ = (1 / 4) * C₂ * h ^ 2 := by ring
  
  let δ_ch : ℝ := min 1 (v_min / (8 * C₂))
  have hδ_pos : 0 < δ_ch := by positivity
  have hδ_le1 : δ_ch ≤ 1 := min_le_left _ _
  have hδ_le_v : δ_ch ≤ v_min / (8 * C₂) := min_le_right _ _
  let S_far : Set (ℝ × ℝ) :=
    (I ×ˢ I) ∩ {p : ℝ × ℝ | δ_ch ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ 2 * Real.pi - δ_ch}
  have hS_compact : IsCompact S_far := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    have hcont_diff : Continuous (fun p : ℝ × ℝ => |p.1 - p.2|) :=
      continuous_abs.comp (continuous_fst.sub continuous_snd)
    exact (isClosed_le continuous_const hcont_diff).inter
      (isClosed_le hcont_diff continuous_const)
  have hS_nonempty : S_far.Nonempty := by
    refine ⟨(0, Real.pi), ⟨⟨le_rfl, le_of_lt h2pi_pos⟩, ⟨by positivity, ?_⟩⟩, ?_, ?_⟩
    · linarith [Real.pi_gt_three]
    · rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    · rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
  have hContDist : Continuous (fun p : ℝ × ℝ => ‖K.curve p.1 - K.curve p.2‖) :=
    continuous_norm.comp ((hContK.comp continuous_fst).sub (hContK.comp continuous_snd))
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    hS_compact.exists_isMinOn hS_nonempty hContDist.continuousOn
  rw [isMinOn_iff] at hp_min
  let m_ch : ℝ := ‖K.curve p_min.1 - K.curve p_min.2‖
  have hm_ch_pos : 0 < m_ch := by
    rw [norm_pos_iff, sub_ne_zero]
    intro hEq
    rcases hp_min_mem with ⟨⟨⟨ha0, ha2pi⟩, ⟨hb0, hb2pi⟩⟩, hlo, hhi⟩
    let a' : ℝ := if p_min.1 = 2 * Real.pi then 0 else p_min.1
    let b' : ℝ := if p_min.2 = 2 * Real.pi then 0 else p_min.2
    have ha'_mem : a' ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [a']
      split_ifs with h1
      · exact ⟨le_rfl, h2pi_pos⟩
      · exact ⟨ha0, lt_of_le_of_ne ha2pi h1⟩
    have hb'_mem : b' ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [b']
      split_ifs with h2
      · exact ⟨le_rfl, h2pi_pos⟩
      · exact ⟨hb0, lt_of_le_of_ne hb2pi h2⟩
    have hK2pi : K.curve (2 * Real.pi) = K.curve 0 := by
      have h0 := K.periodic 0
      simpa using h0
    have ha'_eq : K.curve a' = K.curve p_min.1 := by
      dsimp only [a']
      split_ifs with h1
      · rw [h1, hK2pi]
      · rfl
    have hb'_eq : K.curve b' = K.curve p_min.2 := by
      dsimp only [b']
      split_ifs with h2
      · rw [h2, hK2pi]
      · rfl
    have hab' : a' = b' := K.injOn ha'_mem hb'_mem (by rw [ha'_eq, hb'_eq, hEq])
    dsimp only [a', b'] at hab'
    by_cases h1 : p_min.1 = 2 * Real.pi <;> by_cases h2 : p_min.2 = 2 * Real.pi
    · rw [h1, h2, sub_self, abs_zero] at hlo
      linarith
    · simp only [h1, h2, ↓reduceIte] at hab'
      rw [h1, ← hab', sub_zero, abs_of_pos h2pi_pos] at hhi
      linarith
    · simp only [h1, h2, ↓reduceIte] at hab'
      rw [hab', h2, zero_sub, abs_neg, abs_of_pos h2pi_pos] at hhi
      linarith
    · simp only [h1, h2, ↓reduceIte] at hab'
      rw [hab', sub_self, abs_zero] at hlo
      linarith
  have hChordDichot : ∀ u v c : ℝ, 0 < c → c ≤ |v - u| → |v - u| ≤ 2 * Real.pi - c →
      m_ch ≤ ‖K.curve v - K.curve u‖ ∨
        ((7 / 8) * ‖deriv K.curve u‖ * c ≤ ‖K.curve v - K.curve u‖ ∧
         ‖deriv K.curve v‖ ≤ (9 / 8) * ‖deriv K.curve u‖) := by
    intro u v c hc hclo hchi
    obtain ⟨hu0_nonneg, hu0_lt, hu_eq⟩ := hMod2pi u
    obtain ⟨hv0_nonneg, hv0_lt, hv_eq⟩ := hMod2pi v
    set qu := Int.floor (u / (2 * Real.pi))
    set u₀ := u - (qu : ℝ) * (2 * Real.pi)
    set qv := Int.floor (v / (2 * Real.pi))
    set v₀ := v - (qv : ℝ) * (2 * Real.pi)
    have hKu : K.curve u = K.curve u₀ := by rw [hu_eq, hPerK qu u₀]
    have hKv : K.curve v = K.curve v₀ := by rw [hv_eq, hPerK qv v₀]
    have hDu : deriv K.curve u = deriv K.curve u₀ := by rw [hu_eq, hPerD qu u₀]
    have hDv : deriv K.curve v = deriv K.curve v₀ := by rw [hv_eq, hPerD qv v₀]
    let q : ℤ := qu - qv
    have hv0u0_eq : v₀ - u₀ = (v - u) + (q : ℝ) * (2 * Real.pi) := by
      dsimp only [u₀, v₀, q]
      push_cast
      ring
    have hv0u0_strip : c ≤ |v₀ - u₀| ∧ |v₀ - u₀| ≤ 2 * Real.pi - c := by
      by_cases hvu : 0 ≤ v - u
      · rw [abs_of_nonneg hvu] at hclo hchi
        have hq_le0 : ¬ (1 ≤ q) := by
          intro hq1
          have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          have hmul : 2 * Real.pi ≤ (q : ℝ) * (2 * Real.pi) := by nlinarith
          linarith
        have hq_ge_m1 : ¬ (q ≤ -2) := by
          intro hqm2
          have hqr : (q : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hqm2
          have hmul : (q : ℝ) * (2 * Real.pi) ≤ -4 * Real.pi := by nlinarith
          linarith
        have hq_cases : q = 0 ∨ q = -1 := by omega
        rcases hq_cases with hq0 | hqm1
        · have hd : v₀ - u₀ = v - u := by rw [hv0u0_eq, hq0]; simp
          rw [hd, abs_of_nonneg hvu]
          exact ⟨hclo, hchi⟩
        · have hd : v₀ - u₀ = (v - u) - 2 * Real.pi := by
            rw [hv0u0_eq, hqm1]; push_cast; ring
          rw [hd, abs_of_nonpos (by linarith)]
          exact ⟨by linarith, by linarith⟩
      · have hvu' : v - u < 0 := lt_of_not_ge hvu
        rw [abs_of_neg hvu'] at hclo hchi
        have hq_lt2 : ¬ (2 ≤ q) := by
          intro hq2
          have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          have hmul : 4 * Real.pi ≤ (q : ℝ) * (2 * Real.pi) := by nlinarith
          linarith
        have hq_gt_m1 : ¬ (q ≤ -1) := by
          intro hqm1
          have hqr : (q : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hqm1
          have hmul : (q : ℝ) * (2 * Real.pi) ≤ -2 * Real.pi := by nlinarith
          linarith
        have hq_cases : q = 0 ∨ q = 1 := by omega
        rcases hq_cases with hq0 | hq1
        · have hd : v₀ - u₀ = v - u := by rw [hv0u0_eq, hq0]; simp
          rw [hd, abs_of_neg hvu']
          exact ⟨hclo, hchi⟩
        · have hd : v₀ - u₀ = (v - u) + 2 * Real.pi := by
            rw [hv0u0_eq, hq1]; push_cast; ring
          rw [hd, abs_of_nonneg (by linarith)]
          exact ⟨by linarith, by linarith⟩
    by_cases hfar : δ_ch ≤ |v₀ - u₀| ∧ |v₀ - u₀| ≤ 2 * Real.pi - δ_ch
    · left
      rw [hKv, hKu]
      exact hp_min (v₀, u₀) ⟨⟨⟨hv0_nonneg, le_of_lt hv0_lt⟩, ⟨hu0_nonneg, le_of_lt hu0_lt⟩⟩, hfar⟩
    · right
      have hnear_ex : ∃ v' : ℝ, K.curve v' = K.curve v₀ ∧ deriv K.curve v' = deriv K.curve v₀ ∧
          c ≤ |v' - u₀| ∧ |v' - u₀| ≤ δ_ch := by
        by_cases hlt_δ : |v₀ - u₀| < δ_ch
        · exact ⟨v₀, rfl, rfl, hv0u0_strip.1, le_of_lt hlt_δ⟩
        · have hgt_2pi : 2 * Real.pi - δ_ch < |v₀ - u₀| := by
            by_contra hle
            exact hfar ⟨not_lt.mp hlt_δ, not_lt.mp hle⟩
          by_cases hpos : 0 ≤ v₀ - u₀
          · refine ⟨v₀ + ((-1 : ℤ) : ℝ) * (2 * Real.pi), hPerK (-1) v₀, hPerD (-1) v₀, ?_, ?_⟩
            · rw [abs_of_nonneg hpos] at hgt_2pi hv0u0_strip
              have hd : v₀ + ((-1 : ℤ) : ℝ) * (2 * Real.pi) - u₀ = (v₀ - u₀) - 2 * Real.pi := by
                push_cast; ring
              rw [hd, abs_of_nonpos (by linarith)]
              linarith
            · rw [abs_of_nonneg hpos] at hgt_2pi hv0u0_strip
              have hd : v₀ + ((-1 : ℤ) : ℝ) * (2 * Real.pi) - u₀ = (v₀ - u₀) - 2 * Real.pi := by
                push_cast; ring
              rw [hd, abs_of_nonpos (by linarith)]
              linarith
          · have hpos' : v₀ - u₀ < 0 := lt_of_not_ge hpos
            refine ⟨v₀ + ((1 : ℤ) : ℝ) * (2 * Real.pi), hPerK 1 v₀, hPerD 1 v₀, ?_, ?_⟩
            · rw [abs_of_neg hpos'] at hgt_2pi hv0u0_strip
              have hd : v₀ + ((1 : ℤ) : ℝ) * (2 * Real.pi) - u₀ = (v₀ - u₀) + 2 * Real.pi := by
                push_cast; ring
              rw [hd, abs_of_nonneg (by linarith)]
              linarith
            · rw [abs_of_neg hpos'] at hgt_2pi hv0u0_strip
              have hd : v₀ + ((1 : ℤ) : ℝ) * (2 * Real.pi) - u₀ = (v₀ - u₀) + 2 * Real.pi := by
                push_cast; ring
              rw [hd, abs_of_nonneg (by linarith)]
              linarith
      obtain ⟨v', hKv', hDv', hd_ge_c, hd_le_δ⟩ := hnear_ex
      set d : ℝ := |v' - u₀|
      have hd_nonneg : 0 ≤ d := abs_nonneg _
      have hCd_le : C₂ * d ≤ (1 / 8) * ‖deriv K.curve u‖ := by
        have h1 : C₂ * d ≤ C₂ * (v_min / (8 * C₂)) :=
          mul_le_mul_of_nonneg_left (le_trans hd_le_δ hδ_le_v) (le_of_lt hC₂_pos)
        have h2 : C₂ * (v_min / (8 * C₂)) = (1 / 8) * v_min := by
          field_simp [ne_of_gt hC₂_pos]
        have h3 : v_min ≤ ‖deriv K.curve u‖ := hv_min_le u
        linarith
      let err : R3 := K.curve v' - K.curve u₀ - (v' - u₀) • deriv K.curve u₀
      have herr : ‖err‖ ≤ (1 / 8) * ‖deriv K.curve u‖ * d := by
        calc ‖err‖
            ≤ C₂ * (v' - u₀) ^ 2 := hTaylor v' u₀
          _ = (C₂ * d) * d := by dsimp only [d]; rw [← sq_abs]; ring
          _ ≤ ((1 / 8) * ‖deriv K.curve u‖) * d :=
              mul_le_mul_of_nonneg_right hCd_le hd_nonneg
          _ = (1 / 8) * ‖deriv K.curve u‖ * d := by ring
      have hlin_split : (v' - u₀) • deriv K.curve u₀ =
          (K.curve v' - K.curve u₀) - err := by
        dsimp only [err]
        abel
      have hlin_norm : d * ‖deriv K.curve u‖ ≤
          ‖K.curve v - K.curve u‖ + (1 / 8) * ‖deriv K.curve u‖ * d := by
        have hnorm_eq : ‖(v' - u₀) • deriv K.curve u₀‖ = d * ‖deriv K.curve u‖ := by
          rw [norm_smul, Real.norm_eq_abs, ← hDu]
        rw [← hnorm_eq, hlin_split, hKv, hKu, ← hKv']
        exact le_trans (norm_sub_le _ _) (add_le_add le_rfl herr)
      have hDu_nonneg : 0 ≤ ‖deriv K.curve u‖ := norm_nonneg _
      have hchord_lo : (7 / 8) * ‖deriv K.curve u‖ * c ≤ ‖K.curve v - K.curve u‖ := by
        have h78d : (7 / 8) * ‖deriv K.curve u‖ * d ≤ ‖K.curve v - K.curve u‖ := by linarith
        have hcd : (7 / 8) * ‖deriv K.curve u‖ * c ≤ (7 / 8) * ‖deriv K.curve u‖ * d :=
          mul_le_mul_of_nonneg_left hd_ge_c (by positivity)
        exact le_trans hcd h78d
      have hspeed_hi : ‖deriv K.curve v‖ ≤ (9 / 8) * ‖deriv K.curve u‖ := by
        rw [hDv, ← hDv']
        have hsub : deriv K.curve v' = deriv K.curve u₀ + (deriv K.curve v' - deriv K.curve u₀) := by
          abel
        rw [hsub]
        calc ‖deriv K.curve u₀ + (deriv K.curve v' - deriv K.curve u₀)‖
            ≤ ‖deriv K.curve u₀‖ + ‖deriv K.curve v' - deriv K.curve u₀‖ := norm_add_le _ _
          _ ≤ ‖deriv K.curve u₀‖ + C₂ * d := add_le_add le_rfl (hLipD v' u₀)
          _ = ‖deriv K.curve u‖ + C₂ * d := by rw [hDu]
          _ ≤ (9 / 8) * ‖deriv K.curve u‖ := by linarith
      exact ⟨hchord_lo, hspeed_hi⟩
  
  obtain ⟨M, hM⟩ := exists_nat_gt (max (16 * Real.pi * C₂ / v_min) (8 * Real.pi * v_max / m_ch))
  refine ⟨max 6 M, by omega, ?_⟩
  intro N hN θ₀
  have hN6 : 6 ≤ N := le_trans (le_max_left 6 M) hN
  have hMN : M ≤ N := le_trans (le_max_right 6 M) hN
  have hN_pos : 0 < N := by omega
  have hN_ne : N ≠ 0 := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hMN_real : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
  let h : ℝ := 2 * Real.pi / (N : ℝ)
  have hh_pos : 0 < h := div_pos h2pi_pos hNr_pos
  have hh_nonneg : 0 ≤ h := le_of_lt hh_pos
  have hNh : (N : ℝ) * h = 2 * Real.pi := by
    dsimp only [h]
    exact mul_div_cancel₀ _ hNr_ne
  have hC₂h : C₂ * h ≤ (1 / 8) * v_min := by
    have h1 : 16 * Real.pi * C₂ / v_min < (N : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hM hMN_real)
    have h2 : 16 * Real.pi * C₂ < (N : ℝ) * v_min := (div_lt_iff₀ hv_min_pos).mp h1
    rw [show C₂ * h = (2 * Real.pi * C₂) / (N : ℝ) by dsimp only [h]; ring, div_le_iff₀ hNr_pos]
    linarith
  have h4vh : 4 * v_max * h ≤ m_ch := by
    have h1 : 8 * Real.pi * v_max / m_ch < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM hMN_real)
    have h2 : 8 * Real.pi * v_max < (N : ℝ) * m_ch := (div_lt_iff₀ hm_ch_pos).mp h1
    rw [show 4 * v_max * h = (8 * Real.pi * v_max) / (N : ℝ) by dsimp only [h]; ring,
      div_le_iff₀ hNr_pos]
    linarith
  let V : List R3 := shiftedInscribedVertices K θ₀ N
  let f : ℝ → R3 := fun t => K.curve (θ₀ + t)
  let D : ℝ → R3 := fun t => deriv K.curve (θ₀ + t)
  have hV_len : V.length = N := by
    dsimp only [V, shiftedInscribedVertices]
    exact List.length_ofFn
  have hV_len3 : 3 ≤ V.length := by omega
  have hV_ne : V.length ≠ 0 := by omega
  have hV_get : ∀ (r : ℕ) (hr : r < V.length), V[r]'hr = f ((r : ℝ) * h) := by
    intro r hr
    let fn : Fin N → R3 := fun m => K.curve (θ₀ + 2 * Real.pi * (m.val : ℝ) / (N : ℝ))
    have hr' : r < (List.ofFn fn).length := hr
    change (List.ofFn fn)[r]'hr' = K.curve (θ₀ + (r : ℝ) * (2 * Real.pi / (N : ℝ)))
    rw [List.getElem_ofFn]
    dsimp only [fn]
    congr 1
    ring
  
  have hPlEq_Ico : ∀ (m₀ : ℤ) (τ₀ : ℝ), 0 ≤ τ₀ → τ₀ < 1 →
      plCurve V ((m₀ : ℝ) + τ₀) =
        (1 - τ₀) • f ((m₀ : ℝ) * h) + τ₀ • f (((m₀ : ℝ) + 1) * h) := by
    intro m₀ τ₀ hτ0 hτ1
    have hNz_pos : (0 : ℤ) < (N : ℤ) := by omega
    have hNz_ne : (N : ℤ) ≠ 0 := by omega
    let q : ℤ := m₀ / (N : ℤ)
    let r : ℤ := m₀ % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m₀ hNz_ne
    have hrN : r < (N : ℤ) := Int.emod_lt_of_pos m₀ hNz_pos
    have hdiv_mod : (N : ℤ) * q + r = m₀ := Int.mul_ediv_add_emod m₀ (N : ℤ)
    let rN : ℕ := r.toNat
    have hrN_int : (rN : ℤ) = r := Int.toNat_of_nonneg hr0
    have hrN_lt : rN < N := by omega
    have hm₀_real : (m₀ : ℝ) = (N : ℝ) * (q : ℝ) + (rN : ℝ) := by
      have hz : m₀ = (N : ℤ) * q + (rN : ℤ) := by omega
      exact_mod_cast hz
    have hfloor1 : Int.floor (((m₀ : ℝ) + τ₀) / (V.length : ℝ)) = q := by
      rw [hV_len, Int.floor_eq_iff]
      have hrN_le : (rN : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show rN + 1 ≤ N by omega)
      have hrN_nonneg : (0 : ℝ) ≤ (rN : ℝ) := Nat.cast_nonneg rN
      constructor
      · rw [le_div_iff₀ hNr_pos, hm₀_real]
        linarith
      · rw [div_lt_iff₀ hNr_pos, hm₀_real]
        linarith
    let s : ℝ := ((m₀ : ℝ) + τ₀) - (V.length : ℝ) * Int.floor (((m₀ : ℝ) + τ₀) / (V.length : ℝ))
    have hs_eq : s = (rN : ℝ) + τ₀ := by
      dsimp only [s]
      rw [hfloor1, hV_len, hm₀_real]
      ring
    have hfloor2 : Int.floor s = (rN : ℤ) := by
      rw [hs_eq, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have htoNat : (Int.floor s).toNat = rN := by
      rw [hfloor2, Int.toNat_natCast]
    have hα_eq : s - (((Int.floor s).toNat : ℕ) : ℝ) = τ₀ := by
      rw [htoNat, hs_eq]
      ring
    have hpl_raw : plCurve V ((m₀ : ℝ) + τ₀) =
        (1 - (s - (((Int.floor s).toNat : ℕ) : ℝ))) •
          V[(Int.floor s).toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne)) +
        (s - (((Int.floor s).toNat : ℕ) : ℝ)) •
          V[((Int.floor s).toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV_ne)) := by
      simp only [plCurve, hV_ne, ↓reduceDIte]
      rfl
    have hv0 : ∀ (k : ℕ), k = rN → ∀ (hk : k % V.length < V.length),
        V[k % V.length]'hk = f ((m₀ : ℝ) * h) := by
      intro k hk_eq hk
      subst hk_eq
      have hmod : rN % V.length = rN := by rw [hV_len]; exact Nat.mod_eq_of_lt hrN_lt
      have hget : V[rN % V.length]'hk = f (((rN % V.length : ℕ) : ℝ) * h) := hV_get _ hk
      rw [hget, hmod]
      dsimp only [f]
      have harg : θ₀ + (m₀ : ℝ) * h = (θ₀ + (rN : ℝ) * h) + (q : ℝ) * (2 * Real.pi) := by
        rw [hm₀_real, ← hNh]
        ring
      rw [harg, hPerK q _]
    have hv1 : ∀ (k : ℕ), k = rN → ∀ (hk : (k + 1) % V.length < V.length),
        V[(k + 1) % V.length]'hk = f (((m₀ : ℝ) + 1) * h) := by
      intro k hk_eq hk
      subst hk_eq
      have hget : V[(rN + 1) % V.length]'hk = f ((((rN + 1) % V.length : ℕ) : ℝ) * h) :=
        hV_get _ hk
      rw [hget]
      by_cases hlt1 : rN + 1 < N
      · have hmod : (rN + 1) % V.length = rN + 1 := by
          rw [hV_len]; exact Nat.mod_eq_of_lt hlt1
        rw [hmod]
        dsimp only [f]
        have harg : θ₀ + ((m₀ : ℝ) + 1) * h =
            (θ₀ + ((rN + 1 : ℕ) : ℝ) * h) + (q : ℝ) * (2 * Real.pi) := by
          rw [hm₀_real, ← hNh]
          push_cast
          ring
        rw [harg, hPerK q _]
      · have heqN : rN + 1 = N := by omega
        have hmod : (rN + 1) % V.length = 0 := by rw [hV_len, heqN, Nat.mod_self]
        rw [hmod]
        dsimp only [f]
        have harg : θ₀ + ((m₀ : ℝ) + 1) * h =
            (θ₀ + ((0 : ℕ) : ℝ) * h) + ((q + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
          have hrN_r : (rN : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heqN
          rw [hm₀_real, ← hNh]
          push_cast
          linear_combination h * hrN_r
        rw [harg, hPerK (q + 1) _]
    rw [hpl_raw, hα_eq, hv0 _ htoNat _, hv1 _ htoNat _]
  have hPlEq : ∀ (m : ℤ) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
      plCurve V ((m : ℝ) + τ) =
        (1 - τ) • f ((m : ℝ) * h) + τ • f (((m : ℝ) + 1) * h) := by
    intro m τ hτ0 hτ1
    rcases lt_or_eq_of_le hτ1 with hlt | rfl
    · exact hPlEq_Ico m τ hτ0 hlt
    · have hcast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) + 0 := by push_cast; ring
      rw [hcast, hPlEq_Ico (m + 1) 0 le_rfl zero_lt_one]
      push_cast
      simp
  
  have hChordLo : ∀ α β : ℝ, h ≤ |β - α| → |β - α| ≤ 2 * Real.pi - h →
      (7 / 8) * ‖D α‖ * h ≤ ‖f β - f α‖ := by
    intro α β hlo hhi
    have hd1 : |((θ₀ + β) - (θ₀ + α))| = |β - α| := by ring_nf
    rcases hChordDichot (θ₀ + α) (θ₀ + β) h hh_pos (by rwa [hd1]) (by rwa [hd1]) with hfar | hnear
    · have hDle : ‖D α‖ ≤ v_max := hv_max_ge (θ₀ + α)
      have h78 : (7 / 8) * ‖D α‖ * h ≤ 4 * v_max * h := by
        have h1 : (7 / 8) * ‖D α‖ ≤ 4 * v_max := by linarith [norm_nonneg (D α)]
        exact mul_le_mul_of_nonneg_right h1 hh_nonneg
      exact le_trans h78 (le_trans h4vh hfar)
    · exact hnear.1
  have hEdgeFwdErr : ∀ m : ℝ,
      ‖f ((m + 1) * h) - f (m * h) - h • D (m * h)‖ ≤ (1 / 8) * ‖D (m * h)‖ * h := by
    intro m
    have hT := hTaylor (θ₀ + (m + 1) * h) (θ₀ + m * h)
    have hdiff : (θ₀ + (m + 1) * h) - (θ₀ + m * h) = h := by ring
    rw [hdiff] at hT
    have hv : v_min ≤ ‖D (m * h)‖ := hv_min_le (θ₀ + m * h)
    calc ‖f ((m + 1) * h) - f (m * h) - h • D (m * h)‖
        ≤ C₂ * h ^ 2 := hT
      _ = (C₂ * h) * h := by ring
      _ ≤ ((1 / 8) * v_min) * h := mul_le_mul_of_nonneg_right hC₂h hh_nonneg
      _ ≤ ((1 / 8) * ‖D (m * h)‖) * h :=
          mul_le_mul_of_nonneg_right (by linarith) hh_nonneg
      _ = (1 / 8) * ‖D (m * h)‖ * h := by ring
  have hEdgeBwdErr : ∀ m : ℝ,
      ‖f (m * h) - f ((m - 1) * h) - h • D (m * h)‖ ≤ (1 / 8) * ‖D (m * h)‖ * h := by
    intro m
    have hT := hTaylor (θ₀ + (m - 1) * h) (θ₀ + m * h)
    have hdiff : (θ₀ + (m - 1) * h) - (θ₀ + m * h) = -h := by ring
    rw [hdiff] at hT
    have hneg : f (m * h) - f ((m - 1) * h) - h • D (m * h) =
        -(f ((m - 1) * h) - f (m * h) - (-h) • D (m * h)) := by module
    have hv : v_min ≤ ‖D (m * h)‖ := hv_min_le (θ₀ + m * h)
    rw [hneg, norm_neg]
    calc ‖f ((m - 1) * h) - f (m * h) - (-h) • D (m * h)‖
        ≤ C₂ * (-h) ^ 2 := hT
      _ = (C₂ * h) * h := by ring
      _ ≤ ((1 / 8) * v_min) * h := mul_le_mul_of_nonneg_right hC₂h hh_nonneg
      _ ≤ ((1 / 8) * ‖D (m * h)‖) * h :=
          mul_le_mul_of_nonneg_right (by linarith) hh_nonneg
      _ = (1 / 8) * ‖D (m * h)‖ * h := by ring
  have hEdgeFwdNorm : ∀ m : ℝ,
      (7 / 8) * ‖D (m * h)‖ * h ≤ ‖f ((m + 1) * h) - f (m * h)‖ ∧
      ‖f ((m + 1) * h) - f (m * h)‖ ≤ (9 / 8) * ‖D (m * h)‖ * h := by
    intro m
    let e := f ((m + 1) * h) - f (m * h) - h • D (m * h)
    have he : ‖e‖ ≤ (1 / 8) * ‖D (m * h)‖ * h := hEdgeFwdErr m
    have h1 : h • D (m * h) = (f ((m + 1) * h) - f (m * h)) - e := by dsimp only [e]; abel
    have h2 : f ((m + 1) * h) - f (m * h) = h • D (m * h) + e := by dsimp only [e]; abel
    have hnormD : ‖h • D (m * h)‖ = h * ‖D (m * h)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh_nonneg]
    have hlo : h * ‖D (m * h)‖ ≤ ‖f ((m + 1) * h) - f (m * h)‖ + ‖e‖ := by
      rw [← hnormD, h1]; exact norm_sub_le _ _
    have hhi : ‖f ((m + 1) * h) - f (m * h)‖ ≤ h * ‖D (m * h)‖ + ‖e‖ := by
      rw [← hnormD, h2]
      exact norm_add_le _ _
    exact ⟨by linarith, by linarith⟩
  have hEdgeBwdUpper : ∀ m : ℝ,
      ‖f (m * h) - f ((m - 1) * h)‖ ≤ (9 / 8) * ‖D (m * h)‖ * h := by
    intro m
    let e := f (m * h) - f ((m - 1) * h) - h • D (m * h)
    have he : ‖e‖ ≤ (1 / 8) * ‖D (m * h)‖ * h := hEdgeBwdErr m
    have h2 : f (m * h) - f ((m - 1) * h) = h • D (m * h) + e := by dsimp only [e]; abel
    have hnormD : ‖h • D (m * h)‖ = h * ‖D (m * h)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hh_nonneg]
    calc ‖f (m * h) - f ((m - 1) * h)‖
        = ‖h • D (m * h) + e‖ := by rw [h2]
      _ ≤ ‖h • D (m * h)‖ + ‖e‖ := norm_add_le _ _
      _ = h * ‖D (m * h)‖ + ‖e‖ := by rw [hnormD]
      _ ≤ (9 / 8) * ‖D (m * h)‖ * h := by linarith
  have hAdjNoCol : ∀ (m α β : ℝ), 0 ≤ α → α < 1 → 0 ≤ β → β < 1 →
      (1 - α) • f ((m - 1) * h) + α • f (m * h) ≠
        (1 - β) • f (m * h) + β • f ((m + 1) * h) := by
    intro m α β hα0 hα1 hβ0 _ hEq
    let e1 : R3 := f (m * h) - f ((m - 1) * h) - h • D (m * h)
    let e2 : R3 := f ((m + 1) * h) - f (m * h) - h • D (m * h)
    have hrel : ((1 - α + β) * h) • D (m * h) = -((1 - α) • e1 + β • e2) := by
      have hsub : ((1 - β) • f (m * h) + β • f ((m + 1) * h)) -
          ((1 - α) • f ((m - 1) * h) + α • f (m * h)) = 0 := sub_eq_zero.mpr hEq.symm
      calc ((1 - α + β) * h) • D (m * h)
          = (((1 - β) • f (m * h) + β • f ((m + 1) * h)) -
              ((1 - α) • f ((m - 1) * h) + α • f (m * h))) -
            ((1 - α) • e1 + β • e2) := by dsimp only [e1, e2]; module
        _ = 0 - ((1 - α) • e1 + β • e2) := by rw [hsub]
        _ = -((1 - α) • e1 + β • e2) := zero_sub _
    have hc_pos : 0 < 1 - α + β := by linarith
    have hch_pos : 0 < (1 - α + β) * h := mul_pos hc_pos hh_pos
    have hD_pos : 0 < ‖D (m * h)‖ := lt_of_lt_of_le hv_min_pos (hv_min_le (θ₀ + m * h))
    have hlhs : ‖((1 - α + β) * h) • D (m * h)‖ = (1 - α + β) * h * ‖D (m * h)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hch_pos)]
    have hrhs : ‖-((1 - α) • e1 + β • e2)‖ ≤ (1 / 8) * ((1 - α + β) * h * ‖D (m * h)‖) := by
      rw [norm_neg]
      have h1α : 0 ≤ 1 - α := by linarith
      calc ‖(1 - α) • e1 + β • e2‖
          ≤ ‖(1 - α) • e1‖ + ‖β • e2‖ := norm_add_le _ _
        _ = (1 - α) * ‖e1‖ + β * ‖e2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α, Real.norm_of_nonneg hβ0]
        _ ≤ (1 - α) * ((1 / 8) * ‖D (m * h)‖ * h) + β * ((1 / 8) * ‖D (m * h)‖ * h) :=
            add_le_add (mul_le_mul_of_nonneg_left (hEdgeBwdErr m) h1α)
              (mul_le_mul_of_nonneg_left (hEdgeFwdErr m) hβ0)
        _ = (1 / 8) * ((1 - α + β) * h * ‖D (m * h)‖) := by ring
    rw [hrel] at hlhs
    have hpos_prod : 0 < (1 - α + β) * h * ‖D (m * h)‖ := mul_pos hch_pos hD_pos
    linarith
  have hSimple : IsSimplePoly V := by
    refine ⟨hV_len3, ?_⟩
    intro s hs t ht hEq
    rw [hV_len] at hs ht
    rcases hs with ⟨hs0, hsN⟩
    rcases ht with ⟨ht0, htN⟩
    let i : ℤ := Int.floor s
    let j : ℤ := Int.floor t
    let α : ℝ := s - (i : ℝ)
    let β : ℝ := t - (j : ℝ)
    have hi0 : 0 ≤ i := Int.floor_nonneg.mpr hs0
    have hiN : i < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hsN)
    have hj0 : 0 ≤ j := Int.floor_nonneg.mpr ht0
    have hjN : j < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htN)
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le s)
    have hα1 : α < 1 := by dsimp only [α]; linarith [Int.lt_floor_add_one s]
    have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le t)
    have hβ1 : β < 1 := by dsimp only [β]; linarith [Int.lt_floor_add_one t]
    have hs_eq : s = (i : ℝ) + α := by dsimp only [α]; ring
    have ht_eq : t = (j : ℝ) + β := by dsimp only [β]; ring
    have hpls : plCurve V s =
        (1 - α) • f ((i : ℝ) * h) + α • f (((i : ℝ) + 1) * h) := by
      rw [hs_eq]; exact hPlEq i α hα0 (le_of_lt hα1)
    have hplt : plCurve V t =
        (1 - β) • f ((j : ℝ) * h) + β • f (((j : ℝ) + 1) * h) := by
      rw [ht_eq]; exact hPlEq j β hβ0 (le_of_lt hβ1)
    by_cases hij : i = j
    · rw [hij] at hpls hs_eq
      rw [hpls, hplt] at hEq
      have hsmul : (α - β) • (f (((j : ℝ) + 1) * h) - f ((j : ℝ) * h)) = 0 := by
        calc (α - β) • (f (((j : ℝ) + 1) * h) - f ((j : ℝ) * h))
            = ((1 - α) • f ((j : ℝ) * h) + α • f (((j : ℝ) + 1) * h)) -
              ((1 - β) • f ((j : ℝ) * h) + β • f (((j : ℝ) + 1) * h)) := by module
          _ = 0 := sub_eq_zero.mpr hEq
      have hedge_ne : f (((j : ℝ) + 1) * h) - f ((j : ℝ) * h) ≠ 0 := by
        rw [← norm_pos_iff]
        have hlo := (hEdgeFwdNorm (j : ℝ)).1
        have hDpos : 0 < ‖D ((j : ℝ) * h)‖ :=
          lt_of_lt_of_le hv_min_pos (hv_min_le (θ₀ + (j : ℝ) * h))
        have : 0 < (7 / 8) * ‖D ((j : ℝ) * h)‖ * h := by positivity
        linarith
      rcases smul_eq_zero.mp hsmul with hαβ | hcontr
      · rw [hs_eq, ht_eq, sub_eq_zero.mp hαβ]
      · exact absurd hcontr hedge_ne
    · by_cases hadj1 : j = i + 1 ∨ (i = (N : ℤ) - 1 ∧ j = 0)
      · exfalso
        have hrhs_adj : (1 - β) • f ((j : ℝ) * h) + β • f (((j : ℝ) + 1) * h) =
            (1 - β) • f (((i : ℝ) + 1) * h) + β • f ((((i : ℝ) + 1) + 1) * h) := by
          rcases hadj1 with hj_eq | ⟨hi_last, hj_zero⟩
          · rw [hj_eq]; push_cast; rfl
          · rw [hi_last, hj_zero]
            push_cast
            have hf0 : f (((N : ℝ) - 1 + 1) * h) = f ((0 : ℝ) * h) := by
              dsimp only [f]
              have harg : θ₀ + ((N : ℝ) - 1 + 1) * h = (θ₀ + (0 : ℝ) * h) + 2 * Real.pi := by
                rw [← hNh]; ring
              rw [harg, K.periodic]
            have hf1 : f ((((N : ℝ) - 1 + 1) + 1) * h) = f (((0 : ℝ) + 1) * h) := by
              dsimp only [f]
              have harg : θ₀ + (((N : ℝ) - 1 + 1) + 1) * h =
                  (θ₀ + ((0 : ℝ) + 1) * h) + 2 * Real.pi := by
                rw [← hNh]; ring
              rw [harg, K.periodic]
            rw [hf0, hf1]
        have hlhs_adj : (1 - α) • f ((i : ℝ) * h) + α • f (((i : ℝ) + 1) * h) =
            (1 - α) • f ((((i : ℝ) + 1) - 1) * h) + α • f (((i : ℝ) + 1) * h) := by
          ring_nf
        rw [hpls, hplt, hlhs_adj, hrhs_adj] at hEq
        exact hAdjNoCol ((i : ℝ) + 1) α β hα0 hα1 hβ0 hβ1 hEq
      · by_cases hadj2 : i = j + 1 ∨ (j = (N : ℤ) - 1 ∧ i = 0)
        · exfalso
          have hrhs_adj : (1 - α) • f ((i : ℝ) * h) + α • f (((i : ℝ) + 1) * h) =
              (1 - α) • f (((j : ℝ) + 1) * h) + α • f ((((j : ℝ) + 1) + 1) * h) := by
            rcases hadj2 with hi_eq | ⟨hj_last, hi_zero⟩
            · rw [hi_eq]; push_cast; rfl
            · rw [hj_last, hi_zero]
              push_cast
              have hf0 : f (((N : ℝ) - 1 + 1) * h) = f ((0 : ℝ) * h) := by
                dsimp only [f]
                have harg : θ₀ + ((N : ℝ) - 1 + 1) * h = (θ₀ + (0 : ℝ) * h) + 2 * Real.pi := by
                  rw [← hNh]; ring
                rw [harg, K.periodic]
              have hf1 : f ((((N : ℝ) - 1 + 1) + 1) * h) = f (((0 : ℝ) + 1) * h) := by
                dsimp only [f]
                have harg : θ₀ + (((N : ℝ) - 1 + 1) + 1) * h =
                    (θ₀ + ((0 : ℝ) + 1) * h) + 2 * Real.pi := by
                  rw [← hNh]; ring
                rw [harg, K.periodic]
              rw [hf0, hf1]
          have hlhs_adj : (1 - β) • f ((j : ℝ) * h) + β • f (((j : ℝ) + 1) * h) =
              (1 - β) • f ((((j : ℝ) + 1) - 1) * h) + β • f (((j : ℝ) + 1) * h) := by
            ring_nf
          have hEqSymm := hEq.symm
          rw [hpls, hplt, hlhs_adj, hrhs_adj] at hEqSymm
          exact hAdjNoCol ((j : ℝ) + 1) β α hβ0 hβ1 hα0 hα1 hEqSymm
        · exfalso
          have hsep_int : (i + 2 ≤ j ∧ j + 2 ≤ i + (N : ℤ)) ∨
              (j + 2 ≤ i ∧ i + 2 ≤ j + (N : ℤ)) := by omega
          have hts_bounds : 1 ≤ |t - s| ∧ |t - s| ≤ (N : ℝ) - 1 := by
            rcases hsep_int with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hr1 : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h1
              have hr2 : (j : ℝ) + 2 ≤ (i : ℝ) + (N : ℝ) := by exact_mod_cast h2
              have hpos : 0 ≤ t - s := by linarith
              rw [abs_of_nonneg hpos]
              exact ⟨by linarith, by linarith⟩
            · have hr1 : (j : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast h1
              have hr2 : (i : ℝ) + 2 ≤ (j : ℝ) + (N : ℝ) := by exact_mod_cast h2
              have hneg : t - s ≤ 0 := by linarith
              rw [abs_of_nonpos hneg]
              exact ⟨by linarith, by linarith⟩
          have habs_h : |t * h - s * h| = |t - s| * h := by
            rw [show t * h - s * h = (t - s) * h by ring, abs_mul, abs_of_pos hh_pos]
          have hh_lo : h ≤ |t * h - s * h| := by
            rw [habs_h]
            nlinarith [hts_bounds.1]
          have hh_hi : |t * h - s * h| ≤ 2 * Real.pi - h := by
            rw [habs_h]
            have hmul := mul_le_mul_of_nonneg_right hts_bounds.2 hh_nonneg
            linarith [hNh]
          have hch_lo : (7 / 8) * v_min * h ≤ ‖f (t * h) - f (s * h)‖ := by
            have h1 := hChordLo (s * h) (t * h) hh_lo hh_hi
            have h2 : v_min ≤ ‖D (s * h)‖ := hv_min_le (θ₀ + s * h)
            have h3 : (7 / 8) * v_min * h ≤ (7 / 8) * ‖D (s * h)‖ * h :=
              mul_le_mul_of_nonneg_right (by linarith) hh_nonneg
            exact le_trans h3 h1
          have hmid_s : ‖plCurve V s - f (s * h)‖ ≤ (1 / 4) * C₂ * h ^ 2 := by
            rw [hpls]
            have harg_s : f (((i : ℝ) + 1) * h) = K.curve ((θ₀ + (i : ℝ) * h) + h) := by
              dsimp only [f]; congr 1; ring
            have harg_sh : f (s * h) = K.curve ((θ₀ + (i : ℝ) * h) + α * h) := by
              dsimp only [f]; rw [hs_eq]; congr 1; ring
            rw [harg_s, harg_sh]
            exact hMidChord (θ₀ + (i : ℝ) * h) h α hh_nonneg hα0 (le_of_lt hα1)
          have hmid_t : ‖plCurve V t - f (t * h)‖ ≤ (1 / 4) * C₂ * h ^ 2 := by
            rw [hplt]
            have harg_t : f (((j : ℝ) + 1) * h) = K.curve ((θ₀ + (j : ℝ) * h) + h) := by
              dsimp only [f]; congr 1; ring
            have harg_th : f (t * h) = K.curve ((θ₀ + (j : ℝ) * h) + β * h) := by
              dsimp only [f]; rw [ht_eq]; congr 1; ring
            rw [harg_t, harg_th]
            exact hMidChord (θ₀ + (j : ℝ) * h) h β hh_nonneg hβ0 (le_of_lt hβ1)
          have hch_hi : ‖f (t * h) - f (s * h)‖ ≤ (1 / 16) * v_min * h := by
            have hsplit : f (t * h) - f (s * h) =
                (plCurve V s - f (s * h)) - (plCurve V t - f (t * h)) := by
              rw [hEq]; abel
            rw [hsplit]
            calc ‖(plCurve V s - f (s * h)) - (plCurve V t - f (t * h))‖
                ≤ ‖plCurve V s - f (s * h)‖ + ‖plCurve V t - f (t * h)‖ := norm_sub_le _ _
              _ ≤ (1 / 4) * C₂ * h ^ 2 + (1 / 4) * C₂ * h ^ 2 := add_le_add hmid_s hmid_t
              _ = (1 / 2) * (C₂ * h) * h := by ring
              _ ≤ (1 / 2) * ((1 / 8) * v_min) * h :=
                  mul_le_mul_of_nonneg_right (by linarith) hh_nonneg
              _ = (1 / 16) * v_min * h := by ring
          have hvpos_h : 0 < v_min * h := mul_pos hv_min_pos hh_pos
          linarith
  
  have hCornerBall : ∀ k : Fin V.length,
      cornerTri V (1 / 4 : ℝ) k ⊆
        Metric.closedBall (f ((k.val : ℝ) * h)) ((9 / 32) * ‖D ((k.val : ℝ) * h)‖ * h) := by
    intro k
    set ck : R3 := f ((k.val : ℝ) * h)
    set rk : ℝ := (9 / 32) * ‖D ((k.val : ℝ) * h)‖ * h
    have hrk_nonneg : 0 ≤ rk := by positivity
    refine convexHull_min ?_ (convex_closedBall ck rk)
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · have hcast : (k.val : ℝ) - (1 / 4 : ℝ) = (((k.val : ℤ) - 1 : ℤ) : ℝ) + (3 / 4 : ℝ) := by
        push_cast; ring
      have hpl := hPlEq ((k.val : ℤ) - 1) (3 / 4) (by norm_num) (by norm_num)
      rw [hcast, hpl]
      have hm1 : (((k.val : ℤ) - 1 : ℤ) : ℝ) = (k.val : ℝ) - 1 := by push_cast; ring
      have hm0 : (((k.val : ℤ) - 1 : ℤ) : ℝ) + 1 = (k.val : ℝ) := by push_cast; ring
      rw [hm0, hm1]
      have hsub : ((1 - (3 / 4 : ℝ)) • f (((k.val : ℝ) - 1) * h) +
          (3 / 4 : ℝ) • f ((k.val : ℝ) * h)) - ck =
          -(1 / 4 : ℝ) • (f ((k.val : ℝ) * h) - f (((k.val : ℝ) - 1) * h)) := by
        dsimp only [ck]; module
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have habs : |-(1 / 4 : ℝ)| = 1 / 4 := by norm_num
      rw [habs]
      have hbwd := hEdgeBwdUpper (k.val : ℝ)
      dsimp only [rk]
      linarith
    · rw [hV_get k.val k.isLt]
      dsimp only [ck]
      rw [sub_self, norm_zero]
      exact hrk_nonneg
    · have hcast : (k.val : ℝ) + (1 / 4 : ℝ) = ((k.val : ℤ) : ℝ) + (1 / 4 : ℝ) := by
        push_cast; ring
      have hpl := hPlEq (k.val : ℤ) (1 / 4) (by norm_num) (by norm_num)
      rw [hcast, hpl]
      have hm0 : ((k.val : ℤ) : ℝ) = (k.val : ℝ) := by push_cast; rfl
      rw [hm0]
      have hsub : ((1 - (1 / 4 : ℝ)) • f ((k.val : ℝ) * h) +
          (1 / 4 : ℝ) • f (((k.val : ℝ) + 1) * h)) - ck =
          (1 / 4 : ℝ) • (f (((k.val : ℝ) + 1) * h) - f ((k.val : ℝ) * h)) := by
        dsimp only [ck]; module
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have habs : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
      rw [habs]
      have hfwd := (hEdgeFwdNorm (k.val : ℝ)).2
      dsimp only [rk]
      linarith
  have hValid : ValidRoundingRadius V (1 / 4 : ℝ) := by
    refine ⟨hV_len3, by norm_num, by norm_num, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hbi := hCornerBall i hxi
      have hbj := hCornerBall j hxj
      rw [Metric.mem_closedBall, dist_eq_norm] at hbi hbj
      have hdist_ij : ‖f ((j.val : ℝ) * h) - f ((i.val : ℝ) * h)‖ ≤
          (9 / 32) * (‖D ((i.val : ℝ) * h)‖ + ‖D ((j.val : ℝ) * h)‖) * h := by
        have hsplit : f ((j.val : ℝ) * h) - f ((i.val : ℝ) * h) =
            (x - f ((i.val : ℝ) * h)) - (x - f ((j.val : ℝ) * h)) := by abel
        rw [hsplit]
        calc ‖(x - f ((i.val : ℝ) * h)) - (x - f ((j.val : ℝ) * h))‖
            ≤ ‖x - f ((i.val : ℝ) * h)‖ + ‖x - f ((j.val : ℝ) * h)‖ := norm_sub_le _ _
          _ ≤ (9 / 32) * ‖D ((i.val : ℝ) * h)‖ * h +
              (9 / 32) * ‖D ((j.val : ℝ) * h)‖ * h := add_le_add hbi hbj
          _ = (9 / 32) * (‖D ((i.val : ℝ) * h)‖ + ‖D ((j.val : ℝ) * h)‖) * h := by ring
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hi_ltN : i.val < N := by rw [← hV_len]; exact i.isLt
      have hj_ltN : j.val < N := by rw [← hV_len]; exact j.isLt
      have hji_bounds : 1 ≤ |(j.val : ℝ) - (i.val : ℝ)| ∧
          |(j.val : ℝ) - (i.val : ℝ)| ≤ (N : ℝ) - 1 := by
        rcases lt_or_gt_of_ne hij_val with hlt | hgt
        · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          have h2 : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj_ltN
          have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
          rw [abs_of_nonneg (by linarith)]
          exact ⟨by linarith, by linarith⟩
        · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
          have h2 : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hi_ltN
          have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          rw [abs_of_nonpos (by linarith)]
          exact ⟨by linarith, by linarith⟩
      have habs_h : |((θ₀ + (j.val : ℝ) * h) - (θ₀ + (i.val : ℝ) * h))| =
          |(j.val : ℝ) - (i.val : ℝ)| * h := by
        rw [show (θ₀ + (j.val : ℝ) * h) - (θ₀ + (i.val : ℝ) * h) =
            ((j.val : ℝ) - (i.val : ℝ)) * h by ring, abs_mul, abs_of_pos hh_pos]
      have hh_lo : h ≤ |((θ₀ + (j.val : ℝ) * h) - (θ₀ + (i.val : ℝ) * h))| := by
        rw [habs_h]; nlinarith [hji_bounds.1]
      have hh_hi : |((θ₀ + (j.val : ℝ) * h) - (θ₀ + (i.val : ℝ) * h))| ≤ 2 * Real.pi - h := by
        rw [habs_h]
        have hmul := mul_le_mul_of_nonneg_right hji_bounds.2 hh_nonneg
        linarith [hNh]
      rcases hChordDichot (θ₀ + (i.val : ℝ) * h) (θ₀ + (j.val : ℝ) * h) h
          hh_pos hh_lo hh_hi with hfar | ⟨hnear_lo, hnear_spd⟩
      · have hDi : ‖D ((i.val : ℝ) * h)‖ ≤ v_max := hv_max_ge (θ₀ + (i.val : ℝ) * h)
        have hDj : ‖D ((j.val : ℝ) * h)‖ ≤ v_max := hv_max_ge (θ₀ + (j.val : ℝ) * h)
        have hup : ‖f ((j.val : ℝ) * h) - f ((i.val : ℝ) * h)‖ ≤ (9 / 16) * v_max * h := by
          have hsum : (9 / 32) * (‖D ((i.val : ℝ) * h)‖ + ‖D ((j.val : ℝ) * h)‖) ≤
              (9 / 16) * v_max := by linarith
          calc ‖f ((j.val : ℝ) * h) - f ((i.val : ℝ) * h)‖
              ≤ (9 / 32) * (‖D ((i.val : ℝ) * h)‖ + ‖D ((j.val : ℝ) * h)‖) * h := hdist_ij
            _ ≤ ((9 / 16) * v_max) * h := mul_le_mul_of_nonneg_right hsum hh_nonneg
            _ = (9 / 16) * v_max * h := by ring
        have hvmax_h_pos : 0 < v_max * h := by positivity
        linarith
      · have hDi_pos : 0 < ‖D ((i.val : ℝ) * h)‖ :=
          lt_of_lt_of_le hv_min_pos (hv_min_le (θ₀ + (i.val : ℝ) * h))
        have hDih_pos : 0 < ‖D ((i.val : ℝ) * h)‖ * h := mul_pos hDi_pos hh_pos
        have hup : ‖f ((j.val : ℝ) * h) - f ((i.val : ℝ) * h)‖ ≤
            (153 / 256) * (‖D ((i.val : ℝ) * h)‖ * h) := by
          have hsum : (9 / 32) * (‖D ((i.val : ℝ) * h)‖ + ‖D ((j.val : ℝ) * h)‖) ≤
              (153 / 256) * ‖D ((i.val : ℝ) * h)‖ := by linarith
          calc ‖f ((j.val : ℝ) * h) - f ((i.val : ℝ) * h)‖
              ≤ (9 / 32) * (‖D ((i.val : ℝ) * h)‖ + ‖D ((j.val : ℝ) * h)‖) * h := hdist_ij
            _ ≤ ((153 / 256) * ‖D ((i.val : ℝ) * h)‖) * h :=
                mul_le_mul_of_nonneg_right hsum hh_nonneg
            _ = (153 / 256) * (‖D ((i.val : ℝ) * h)‖ * h) := by ring
        linarith
    · intro k j hjk hj1k
      rw [Set.disjoint_left]
      intro x hxk hxj
      have hbk := hCornerBall k hxk
      rw [Metric.mem_closedBall, dist_eq_norm] at hbk
      dsimp only [truncSeg] at hxj
      rw [segment_eq_image] at hxj
      rcases hxj with ⟨b, ⟨hb0, hb1⟩, rfl⟩
      have hp1 : plCurve V ((j.val : ℝ) + (1 / 4 : ℝ)) =
          (3 / 4 : ℝ) • f ((j.val : ℝ) * h) +
            (1 / 4 : ℝ) • f (((j.val : ℝ) + 1) * h) := by
        have hcast : (j.val : ℝ) + (1 / 4 : ℝ) = ((j.val : ℤ) : ℝ) + (1 / 4 : ℝ) := by
          push_cast; rfl
        rw [hcast, hPlEq (j.val : ℤ) (1 / 4) (by norm_num) (by norm_num)]
        push_cast
        norm_num
      have hp2 : plCurve V ((j.val : ℝ) + 1 - (1 / 4 : ℝ)) =
          (1 / 4 : ℝ) • f ((j.val : ℝ) * h) +
            (3 / 4 : ℝ) • f (((j.val : ℝ) + 1) * h) := by
        have hcast : (j.val : ℝ) + 1 - (1 / 4 : ℝ) = ((j.val : ℤ) : ℝ) + (3 / 4 : ℝ) := by
          push_cast; ring
        rw [hcast, hPlEq (j.val : ℤ) (3 / 4) (by norm_num) (by norm_num)]
        push_cast
        norm_num
      let τ : ℝ := (1 / 4 : ℝ) + (1 / 2 : ℝ) * b
      have hτ_lo : 1 / 4 ≤ τ := by dsimp only [τ]; linarith
      have hτ_hi : τ ≤ 3 / 4 := by dsimp only [τ]; linarith
      have hx_eq : (1 - b) • plCurve V ((j.val : ℝ) + (1 / 4 : ℝ)) +
          b • plCurve V ((j.val : ℝ) + 1 - (1 / 4 : ℝ)) =
          (1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h) := by
        rw [hp1, hp2]
        dsimp only [τ]
        module
      let sx : ℝ := (j.val : ℝ) + τ
      have hmid_x : ‖((1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h)) -
          f (sx * h)‖ ≤ (1 / 32) * ‖D ((k.val : ℝ) * h)‖ * h := by
        have harg1 : f (((j.val : ℝ) + 1) * h) = K.curve ((θ₀ + (j.val : ℝ) * h) + h) := by
          dsimp only [f]; congr 1; ring
        have harg2 : f (sx * h) = K.curve ((θ₀ + (j.val : ℝ) * h) + τ * h) := by
          dsimp only [f, sx]; congr 1; ring
        rw [harg1, harg2]
        have hm := hMidChord (θ₀ + (j.val : ℝ) * h) h τ hh_nonneg (by linarith) (by linarith)
        have hv : v_min ≤ ‖D ((k.val : ℝ) * h)‖ := hv_min_le (θ₀ + (k.val : ℝ) * h)
        calc ‖(1 - τ) • f ((j.val : ℝ) * h) +
              τ • K.curve ((θ₀ + (j.val : ℝ) * h) + h) -
              K.curve ((θ₀ + (j.val : ℝ) * h) + τ * h)‖
            ≤ (1 / 4) * C₂ * h ^ 2 := hm
          _ = (1 / 4) * (C₂ * h) * h := by ring
          _ ≤ (1 / 4) * ((1 / 8) * v_min) * h :=
              mul_le_mul_of_nonneg_right (by linarith) hh_nonneg
          _ ≤ (1 / 4) * ((1 / 8) * ‖D ((k.val : ℝ) * h)‖) * h :=
              mul_le_mul_of_nonneg_right (by linarith) hh_nonneg
          _ = (1 / 32) * ‖D ((k.val : ℝ) * h)‖ * h := by ring
      dsimp only at hbk
      rw [hx_eq] at hbk
      have hdist_xk : ‖f (sx * h) - f ((k.val : ℝ) * h)‖ ≤
          (10 / 32) * ‖D ((k.val : ℝ) * h)‖ * h := by
        have hsplit : f (sx * h) - f ((k.val : ℝ) * h) =
            (((1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h)) -
              f ((k.val : ℝ) * h)) -
            (((1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h)) -
              f (sx * h)) := by abel
        rw [hsplit]
        calc ‖(((1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h)) -
              f ((k.val : ℝ) * h)) -
              (((1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h)) -
              f (sx * h))‖
            ≤ ‖((1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h)) -
                f ((k.val : ℝ) * h)‖ +
              ‖((1 - τ) • f ((j.val : ℝ) * h) + τ • f (((j.val : ℝ) + 1) * h)) -
                f (sx * h)‖ := norm_sub_le _ _
          _ ≤ (9 / 32) * ‖D ((k.val : ℝ) * h)‖ * h +
              (1 / 32) * ‖D ((k.val : ℝ) * h)‖ * h := add_le_add hbk hmid_x
          _ = (10 / 32) * ‖D ((k.val : ℝ) * h)‖ * h := by ring
      have hk_ltN : k.val < N := by rw [← hV_len]; exact k.isLt
      have hj_ltN : j.val < N := by rw [← hV_len]; exact j.isLt
      have hsx_bounds : 1 ≤ |sx - (k.val : ℝ)| ∧ |sx - (k.val : ℝ)| ≤ (N : ℝ) - 1 := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hj1_lt : j.val + 1 < V.length := by omega
          have hmod_eq : (j.val + 1) % V.length = j.val + 1 := Nat.mod_eq_of_lt hj1_lt
          have hj1_ne : j.val + 1 ≠ k.val := by rwa [hmod_eq] at hj1k
          have hj2_le : j.val + 2 ≤ k.val := by omega
          have hr1 : (j.val : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast hj2_le
          have hr2 : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk_ltN
          have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hneg : sx - (k.val : ℝ) ≤ 0 := by dsimp only [sx]; linarith
          rw [abs_of_nonpos hneg]
          dsimp only [sx]
          exact ⟨by linarith, by linarith⟩
        · have hnot_wrap : ¬ (j.val = N - 1 ∧ k.val = 0) := by
            rintro ⟨hj_last, hk_zero⟩
            apply hj1k
            have hj1_eq : j.val + 1 = V.length := by omega
            rw [hj1_eq, hk_zero, Nat.mod_self]
          have hsep : k.val + 1 ≤ j.val ∧ j.val + 2 ≤ k.val + N := by omega
          have hr1 : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hsep.1
          have hr2 : (j.val : ℝ) + 2 ≤ (k.val : ℝ) + (N : ℝ) := by exact_mod_cast hsep.2
          have hpos : 0 ≤ sx - (k.val : ℝ) := by dsimp only [sx]; linarith
          rw [abs_of_nonneg hpos]
          dsimp only [sx]
          exact ⟨by linarith, by linarith⟩
      have habs_h : |sx * h - (k.val : ℝ) * h| = |sx - (k.val : ℝ)| * h := by
        rw [show sx * h - (k.val : ℝ) * h = (sx - (k.val : ℝ)) * h by ring,
          abs_mul, abs_of_pos hh_pos]
      have hh_lo : h ≤ |sx * h - (k.val : ℝ) * h| := by
        rw [habs_h]; nlinarith [hsx_bounds.1]
      have hh_hi : |sx * h - (k.val : ℝ) * h| ≤ 2 * Real.pi - h := by
        rw [habs_h]
        have hmul := mul_le_mul_of_nonneg_right hsx_bounds.2 hh_nonneg
        linarith [hNh]
      have hch_lo := hChordLo ((k.val : ℝ) * h) (sx * h) hh_lo hh_hi
      have hDk_pos : 0 < ‖D ((k.val : ℝ) * h)‖ :=
        lt_of_lt_of_le hv_min_pos (hv_min_le (θ₀ + (k.val : ℝ) * h))
      have hDkh_pos : 0 < ‖D ((k.val : ℝ) * h)‖ * h := mul_pos hDk_pos hh_pos
      linarith
  exact ⟨hSimple, hValid⟩

