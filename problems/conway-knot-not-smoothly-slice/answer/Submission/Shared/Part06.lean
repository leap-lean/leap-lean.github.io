import ChallengeDeps
import Mathlib
import Submission.Defs.Shared.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem vertical_collar_of_smoothly_slice (K : Knot) (hK : K.SmoothlySlice) :
    HasVerticalCollarSliceDisk K :=
by
  have h_per_int : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + k * (2 * Real.pi)) = f θ := by
    intro α f hf θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h_eq : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h_eq, hf, ih]
    | pred n ih =>
      rw [Int.cast_neg, Int.cast_natCast] at ih
      have h_step : (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          θ + -(n : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hf (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)), h_step, ih]
  have h_cos_sin_period : ∀ (α θ : ℝ),
      Real.cos α = Real.cos θ → Real.sin α = Real.sin θ →
      ∃ k : ℤ, α = θ + k * (2 * Real.pi) := by
    intro α θ hc hs
    have hexp : Complex.exp (α * Complex.I) = Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    refine ⟨k, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hk' : (α : ℂ) * Complex.I = ((θ + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ hI hk'
  have h_s12 : ∃ (D₀' : ℝ × ℝ → R3 × ℝ) (σ' : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) D₀' ∧
      Set.InjOn D₀' disk2 ∧
      (∀ p ∈ disk2, Function.Injective (fderiv ℝ D₀' p)) ∧
      (∀ p ∈ openDisk2 1, 0 < (D₀' p).2) ∧
      (∀ p ∈ circle1, (D₀' p).2 = 0) ∧
      (∀ θ : ℝ, D₀' (Real.cos (σ' θ), Real.sin (σ' θ)) = (K.curve θ, 0)) ∧
      (∀ θ : ℝ, 8 ≤ deriv (fun s : ℝ => (D₀' ((1 - s) * Real.cos θ, (1 - s) * Real.sin θ)).2) 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) σ' ∧
      (∀ θ : ℝ, σ' (θ + 2 * Real.pi) = σ' θ + 2 * Real.pi) ∧
      (∀ θ : ℝ, 0 < deriv σ' θ) := by
    
    have h_s1 : ∃ D₀ : ℝ × ℝ → R3 × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) D₀ ∧
        Set.InjOn D₀ disk2 ∧
        (∀ p ∈ disk2, Function.Injective (fderiv ℝ D₀ p)) ∧
        (∀ p ∈ openDisk2 1, 0 < (D₀ p).2) ∧
        (∀ p ∈ circle1, (D₀ p).2 = 0) ∧
        (fun p => (D₀ p).1) '' circle1 = Set.range K.curve ∧
        (∀ θ : ℝ, 8 ≤ deriv (fun s : ℝ => (D₀ ((1 - s) * Real.cos θ, (1 - s) * Real.sin θ)).2) 0) := by
      rcases hK with ⟨D, hD_smooth, hD_inj, hD_nonneg, hD_zero_iff, hD_imm, hD_bdry⟩
      have hdisk_closed : IsClosed disk2 :=
        isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hdisk_sub : disk2 ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
        intro p hp
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        dsimp [disk2] at hp
        exact max_le (abs_le.mpr ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩)
                     (abs_le.mpr ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩)
      have hdisk_compact : IsCompact disk2 :=
        (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hdisk_closed hdisk_sub
      have hc₀_ex : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p ∈ disk2, ∀ v : ℝ × ℝ, c₀ * ‖v‖ ≤ ‖fderiv ℝ D p v‖ := by
        let S : Set (ℝ × ℝ) := Metric.sphere 0 1
        have hKS_compact : IsCompact (disk2 ×ˢ S) := hdisk_compact.prod (isCompact_sphere 0 1)
        have hKS_ne : (disk2 ×ˢ S).Nonempty := by
          refine ⟨((0, 0), (1, 0)), ?_, ?_⟩
          · dsimp [disk2]; norm_num
          · rw [Metric.mem_sphere, dist_zero_right, Prod.norm_def]; norm_num
        let fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pv => ‖fderiv ℝ D pv.1 pv.2‖
        have hfn_cont : Continuous fn :=
          (((hD_smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd).norm
        obtain ⟨⟨p₀, v₀⟩, ⟨hp₀, hv₀⟩, hmin⟩ := hKS_compact.exists_isMinOn hKS_ne hfn_cont.continuousOn
        have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀
        have hv₀_ne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
        have hc₀_pos : 0 < fn (p₀, v₀) := by
          dsimp [fn]
          rw [norm_pos_iff]
          intro hzero
          rw [← (fderiv ℝ D p₀).map_zero] at hzero
          exact hv₀_ne (hD_imm p₀ hp₀ hzero)
        refine ⟨fn (p₀, v₀), hc₀_pos, ?_⟩
        intro p hp v
        by_cases hv : v = 0
        · subst hv; simp
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : ℝ × ℝ := ‖v‖⁻¹ • v
          have hu_mem : u ∈ S := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ (ne_of_gt hv_pos)]
          have hle : fn (p₀, v₀) ≤ fn (p, u) := isMinOn_iff.mp hmin (p, u) ⟨hp, hu_mem⟩
          dsimp [fn, u] at hle
          rw [(fderiv ℝ D p).map_smul, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hv_pos)] at hle
          have := mul_le_mul_of_nonneg_left hle (le_of_lt hv_pos)
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), one_mul, mul_comm] at this
      obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := hc₀_ex
      have hclip_ex : ∃ c_lip : ℝ, 0 < c_lip ∧
          ∀ x ∈ disk2, ∀ y ∈ disk2, c_lip * ‖x - y‖ ≤ ‖D x - D y‖ := by
        have hloc : ∀ p ∈ disk2, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
            (c₀ / 2) * ‖x - y‖ ≤ ‖D x - D y‖ := by
          intro p hp
          have hstr : HasStrictFDerivAt D (fderiv ℝ D p) p :=
            hD_smooth.contDiffAt.hasStrictFDerivAt (by simp)
          have ho := (hasStrictFDerivAt_iff_isLittleO.mp hstr).def (half_pos hc₀_pos)
          rw [Metric.eventually_nhds_iff] at ho
          obtain ⟨r, hr_pos, hr_ball⟩ := ho
          refine ⟨r, hr_pos, ?_⟩
          intro x hx y hy
          have hdist : dist (x, y) (p, p) < r := by
            rw [Prod.dist_eq]
            exact max_lt hx hy
          have hbound : ‖D x - D y - fderiv ℝ D p (x - y)‖ ≤ (c₀ / 2) * ‖x - y‖ := by
            simpa using hr_ball hdist
          have hlow : c₀ * ‖x - y‖ ≤ ‖fderiv ℝ D p (x - y)‖ := hc₀_bound p hp (x - y)
          have htri : ‖fderiv ℝ D p (x - y)‖ ≤
              ‖D x - D y‖ + ‖D x - D y - fderiv ℝ D p (x - y)‖ := by
            calc ‖fderiv ℝ D p (x - y)‖
              _ = ‖(D x - D y) - (D x - D y - fderiv ℝ D p (x - y))‖ := by abel_nf
              _ ≤ ‖D x - D y‖ + ‖D x - D y - fderiv ℝ D p (x - y)‖ := norm_sub_le _ _
          linarith
        choose r_loc hr_pos hr_lip using hloc
        have hU_ex : ∃ U : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsOpen U ∧
            (∀ x ∈ disk2, (x, x) ∈ U) ∧
            (∀ x y, (x, y) ∈ U → (c₀ / 2) * ‖x - y‖ ≤ ‖D x - D y‖) := by
          refine ⟨⋃ p : ℝ × ℝ, ⋃ (hp : p ∈ disk2),
              Metric.ball p (r_loc p hp) ×ˢ Metric.ball p (r_loc p hp),
            isOpen_iUnion fun p => isOpen_iUnion fun hp => Metric.isOpen_ball.prod Metric.isOpen_ball,
            ?_, ?_⟩
          · intro x hx
            exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx,
              Metric.mem_ball_self (hr_pos x hx), Metric.mem_ball_self (hr_pos x hx)⟩⟩
          · intro x y hxy
            rcases Set.mem_iUnion.mp hxy with ⟨p, hpU⟩
            rcases Set.mem_iUnion.mp hpU with ⟨hp, hxp, hyp⟩
            exact hr_lip p hp x hxp y hyp
        obtain ⟨U, hU_open, hU_diag, hU_lip⟩ := hU_ex
        have hK_ex : ∃ K_far : Set ((ℝ × ℝ) × (ℝ × ℝ)),
            IsCompact K_far ∧ (∀ q, q ∈ K_far ↔ q ∈ disk2 ×ˢ disk2 ∧ q ∉ U) :=
          ⟨(disk2 ×ˢ disk2) ∩ Uᶜ, (hdisk_compact.prod hdisk_compact).inter_right hU_open.isClosed_compl,
           fun _ => Iff.rfl⟩
        obtain ⟨K_far, hK_compact, hK_mem⟩ := hK_ex
        by_cases hKne : K_far.Nonempty
        · let qfn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => ‖D q.1 - D q.2‖ / ‖q.1 - q.2‖
          have hne_diag : ∀ q ∈ K_far, q.1 ≠ q.2 := by
            intro q hq heq
            rcases (hK_mem q).mp hq with ⟨⟨hq1, _⟩, hnotU⟩
            have hqq : q = (q.1, q.1) := Prod.ext rfl heq.symm
            rw [hqq] at hnotU
            exact hnotU (hU_diag q.1 hq1)
          have hqfn_cont : ContinuousOn qfn K_far := by
            have hnum : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ‖D q.1 - D q.2‖) K_far :=
              (((hD_smooth.continuous.comp continuous_fst).sub
                (hD_smooth.continuous.comp continuous_snd)).norm).continuousOn
            have hden : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ‖q.1 - q.2‖) K_far :=
              ((continuous_fst.sub continuous_snd).norm).continuousOn
            exact hnum.div hden fun q hq => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_diag q hq))
          obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hK_compact.exists_isMinOn hKne hqfn_cont
          have hq₀_pos : 0 < qfn q₀ := by
            dsimp [qfn]
            have hxy : q₀.1 ≠ q₀.2 := hne_diag q₀ hq₀_mem
            rcases (hK_mem q₀).mp hq₀_mem with ⟨⟨hq1, hq2⟩, _⟩
            have hDxy : D q₀.1 ≠ D q₀.2 := fun he => hxy (hD_inj hq1 hq2 he)
            exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hDxy))
                          (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
          refine ⟨min (c₀ / 2) (qfn q₀), lt_min (half_pos hc₀_pos) hq₀_pos, ?_⟩
          intro x hx y hy
          by_cases hxyU : (x, y) ∈ U
          · calc min (c₀ / 2) (qfn q₀) * ‖x - y‖
              _ ≤ (c₀ / 2) * ‖x - y‖ :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
              _ ≤ ‖D x - D y‖ := hU_lip x y hxyU
          · have hmemK : (x, y) ∈ K_far := (hK_mem (x, y)).mpr ⟨⟨hx, hy⟩, hxyU⟩
            have hxy_ne : x ≠ y := hne_diag (x, y) hmemK
            have hnpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)
            have hle : qfn q₀ ≤ qfn (x, y) := isMinOn_iff.mp hq₀_min (x, y) hmemK
            have hle' : qfn q₀ * ‖x - y‖ ≤ ‖D x - D y‖ := (le_div_iff₀ hnpos).mp hle
            calc min (c₀ / 2) (qfn q₀) * ‖x - y‖
              _ ≤ qfn q₀ * ‖x - y‖ :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
              _ ≤ ‖D x - D y‖ := hle'
        · refine ⟨c₀ / 2, half_pos hc₀_pos, ?_⟩
          intro x hx y hy
          have hxyU : (x, y) ∈ U := by
            by_contra hnot
            exact hKne ⟨(x, y), (hK_mem (x, y)).mpr ⟨⟨hx, hy⟩, hnot⟩⟩
          exact hU_lip x y hxyU
      obtain ⟨c_lip, hclip_pos, hclip_bound⟩ := hclip_ex
      let ε : ℝ := min c₀ c_lip / 8
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have h4ε_c0 : 4 * ε ≤ c₀ / 2 := by
        dsimp [ε]
        have : min c₀ c_lip ≤ c₀ := min_le_left _ _
        linarith
      have h4ε_clip : 4 * ε ≤ c_lip / 2 := by
        dsimp [ε]
        have : min c₀ c_lip ≤ c_lip := min_le_right _ _
        linarith
      let q : ℝ × ℝ → ℝ := fun p => 1 - p.1 ^ 2 - p.2 ^ 2
      let D₀ : ℝ × ℝ → R3 × ℝ := fun p => ((D p).1, (4 / ε) * ((D p).2 + ε * q p))
      have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q :=
        (contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)
      have hD₀_smooth : ContDiff ℝ (⊤ : ℕ∞) D₀ :=
        hD_smooth.fst.prodMk (contDiff_const.mul (hD_smooth.snd.add (contDiff_const.mul hq_smooth)))
      refine ⟨D₀, hD₀_smooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · 
        intro x hx y hy heq
        have hfst : (D x).1 = (D y).1 := by simpa [D₀] using congrArg Prod.fst heq
        have hsnd : (4 / ε) * ((D x).2 + ε * q x) = (4 / ε) * ((D y).2 + ε * q y) := by
          simpa [D₀] using congrArg Prod.snd heq
        have h4ε_ne : (4 / ε : ℝ) ≠ 0 := ne_of_gt (by positivity)
        have hsnd' : (D x).2 + ε * q x = (D y).2 + ε * q y := mul_left_cancel₀ h4ε_ne hsnd
        have hD_diff : D x - D y = ((0 : R3), -ε * (q x - q y)) := by
          ext1
          · simp [hfst]
          · dsimp; linarith
        have hx_norm := hdisk_sub hx
        have hy_norm := hdisk_sub hy
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hx_norm hy_norm
        have hx1 : |x.1| ≤ 1 := le_trans (le_max_left _ _) hx_norm
        have hx2 : |x.2| ≤ 1 := le_trans (le_max_right _ _) hx_norm
        have hy1 : |y.1| ≤ 1 := le_trans (le_max_left _ _) hy_norm
        have hy2 : |y.2| ≤ 1 := le_trans (le_max_right _ _) hy_norm
        have hq_lip : |q x - q y| ≤ 4 * ‖x - y‖ := by
          have hid : q x - q y = -(x.1 + y.1) * (x.1 - y.1) - (x.2 + y.2) * (x.2 - y.2) := by
            dsimp [q]; ring
          have hd1 : |x.1 - y.1| ≤ ‖x - y‖ := le_max_left _ _
          have hd2 : |x.2 - y.2| ≤ ‖x - y‖ := le_max_right _ _
          have hs1 : |x.1 + y.1| ≤ 2 := by linarith [abs_add_le x.1 y.1]
          have hs2 : |x.2 + y.2| ≤ 2 := by linarith [abs_add_le x.2 y.2]
          calc |q x - q y|
            _ = |-(x.1 + y.1) * (x.1 - y.1) + -(x.2 + y.2) * (x.2 - y.2)| := by
                rw [hid]; ring_nf
            _ ≤ |-(x.1 + y.1) * (x.1 - y.1)| + |-(x.2 + y.2) * (x.2 - y.2)| := abs_add_le _ _
            _ = |x.1 + y.1| * |x.1 - y.1| + |x.2 + y.2| * |x.2 - y.2| := by
                rw [abs_mul, abs_mul, abs_neg, abs_neg]
            _ ≤ 2 * ‖x - y‖ + 2 * ‖x - y‖ := by nlinarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2 - y.2)]
            _ = 4 * ‖x - y‖ := by ring
        have hnormD : ‖D x - D y‖ ≤ 4 * ε * ‖x - y‖ := by
          rw [hD_diff, Prod.norm_def]
          simp only [norm_zero, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hε_pos]
          rw [max_eq_right (by positivity)]
          nlinarith
        have hlow := hclip_bound x hx y hy
        have h0 : ‖x - y‖ ≤ 0 := by nlinarith
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
      · 
        intro p hp v₁ v₂ hv
        have hsub : fderiv ℝ D₀ p (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
        set v := v₁ - v₂
        have hD_at : HasFDerivAt D (fderiv ℝ D p) p :=
          (hD_smooth.differentiable (by simp) p).hasFDerivAt
        have hq_at : HasFDerivAt q
            ((-2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
             (-2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
          have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2)
              ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
            ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2).congr_fderiv (by ext; simp; ring)
          have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ 2)
              ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
            ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2).congr_fderiv (by ext; simp; ring)
          exact (((hasFDerivAt_const (1 : ℝ) p).sub h1).sub h2).congr_fderiv
            (ContinuousLinearMap.ext fun w => by simp; ring)
        have hfst_at : HasFDerivAt (fun z => (D z).1)
            ((ContinuousLinearMap.fst ℝ R3 ℝ).comp (fderiv ℝ D p)) p :=
          hasFDerivAt_fst.comp p hD_at
        have hsnd_at : HasFDerivAt (fun z => (4 / ε) * ((D z).2 + ε * q z))
            ((4 / ε) • ((ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ D p) +
              ε • ((-2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                   (-2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
          (((hasFDerivAt_snd.comp p hD_at).add (hq_at.const_mul ε)).const_mul (4 / ε)).congr_fderiv
            (ContinuousLinearMap.ext fun w => by simp)
        rw [(hfst_at.prodMk hsnd_at).fderiv] at hsub
        have hfst0 : (fderiv ℝ D p v).1 = 0 := by simpa using congrArg Prod.fst hsub
        have hsnd0 : (4 / ε) * ((fderiv ℝ D p v).2 + ε * (-2 * p.1 * v.1 + -2 * p.2 * v.2)) = 0 := by
          have h := congrArg Prod.snd hsub
          simp only [ContinuousLinearMap.prod_apply, smul_apply, add_apply,
            ContinuousLinearMap.comp_apply, smul_eq_mul, Prod.snd_zero] at h
          exact h
        have h4ε_ne : (4 / ε : ℝ) ≠ 0 := ne_of_gt (by positivity)
        have hsnd0' : (fderiv ℝ D p v).2 = ε * (2 * p.1 * v.1 + 2 * p.2 * v.2) := by
          have := (mul_eq_zero.mp hsnd0).resolve_left h4ε_ne
          linarith
        have hp_norm := hdisk_sub hp
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp_norm
        have hp1 : |p.1| ≤ 1 := le_trans (le_max_left _ _) hp_norm
        have hp2 : |p.2| ≤ 1 := le_trans (le_max_right _ _) hp_norm
        have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
        have hv2 : |v.2| ≤ ‖v‖ := le_trans (le_max_right _ _) le_rfl
        have hlin_bd : |2 * p.1 * v.1 + 2 * p.2 * v.2| ≤ 4 * ‖v‖ := by
          calc |2 * p.1 * v.1 + 2 * p.2 * v.2|
            _ ≤ |2 * p.1 * v.1| + |2 * p.2 * v.2| := abs_add_le _ _
            _ = 2 * |p.1| * |v.1| + 2 * |p.2| * |v.2| := by
                simp only [abs_mul, Nat.abs_ofNat]
            _ ≤ 2 * 1 * ‖v‖ + 2 * 1 * ‖v‖ := by nlinarith [abs_nonneg v.1, abs_nonneg v.2]
            _ = 4 * ‖v‖ := by ring
        have hnorm_fd : ‖fderiv ℝ D p v‖ ≤ 4 * ε * ‖v‖ := by
          rw [Prod.norm_def, hfst0, hsnd0', norm_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos,
              max_eq_right (by positivity)]
          nlinarith
        have hlow := hc₀_bound p hp v
        have hv0 : ‖v‖ ≤ 0 := by nlinarith
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hv0)
      · 
        intro p hp
        dsimp [openDisk2] at hp
        have hp_disk : p ∈ disk2 := by dsimp [disk2]; linarith
        have hd_nonneg := hD_nonneg p hp_disk
        have hq_pos : 0 < q p := by dsimp [q]; linarith
        dsimp [D₀]
        have hsum_pos : 0 < (D p).2 + ε * q p := by nlinarith
        exact mul_pos (by positivity) hsum_pos
      · 
        intro p hp
        have hp_disk : p ∈ disk2 := by dsimp [disk2]; dsimp [circle1] at hp; linarith
        have hd0 : (D p).2 = 0 := (hD_zero_iff p hp_disk).mpr hp
        have hq0 : q p = 0 := by dsimp [q]; dsimp [circle1] at hp; linarith
        dsimp [D₀]
        rw [hd0, hq0]; ring
      · 
        exact hD_bdry
      · 
        intro θ
        let ray : ℝ → ℝ × ℝ := fun s => ((1 - s) * Real.cos θ, (1 - s) * Real.sin θ)
        let φ : ℝ → ℝ := fun s => (D (ray s)).2
        have hray_smooth : ContDiff ℝ (⊤ : ℕ∞) ray :=
          ((contDiff_const.sub contDiff_id).mul contDiff_const).prodMk
          ((contDiff_const.sub contDiff_id).mul contDiff_const)
        have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := hD_smooth.snd.comp hray_smooth
        have hφ_deriv : HasDerivAt φ (deriv φ 0) 0 :=
          (hφ_smooth.differentiable (by simp) 0).hasDerivAt
        have hray0_circ : ray 0 ∈ circle1 := by
          dsimp [ray, circle1]; simp [Real.cos_sq_add_sin_sq]
        have hray0_disk : ray 0 ∈ disk2 := by
          dsimp [disk2]; dsimp [circle1] at hray0_circ; linarith
        have hφ0 : φ 0 = 0 := (hD_zero_iff (ray 0) hray0_disk).mpr hray0_circ
        have hφ_deriv_nonneg : 0 ≤ deriv φ 0 := by
          have htend := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
          have hsub : Set.Ioo (0 : ℝ) 1 ⊆ ({0}ᶜ : Set ℝ) := fun s hs h0 => ne_of_gt hs.1 h0
          have htend' := htend.mono_left (nhdsWithin_mono 0 hsub)
          have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
            exact ⟨le_rfl, by norm_num⟩
          refine ge_of_tendsto htend' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [slope_def_field, hφ0, sub_zero, sub_zero]
          have hray_disk : ray s ∈ disk2 := by
            dsimp [ray, disk2]
            have hsq : ((1 - s) * Real.cos θ) ^ 2 + ((1 - s) * Real.sin θ) ^ 2 = (1 - s) ^ 2 := by
              calc ((1 - s) * Real.cos θ) ^ 2 + ((1 - s) * Real.sin θ) ^ 2
                _ = (1 - s) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = (1 - s) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            rw [hsq]
            rcases hs with ⟨hs0, hs1⟩
            nlinarith
          exact div_nonneg (hD_nonneg (ray s) hray_disk) (le_of_lt hs.1)
        have h_eq_fn : (fun s : ℝ => (D₀ (ray s)).2) =
            (fun s : ℝ => (4 / ε) * φ s + (8 * s - 4 * s ^ 2)) := by
          ext s
          dsimp [D₀, φ, q, ray]
          have hcs := Real.cos_sq_add_sin_sq θ
          have hsq : ((1 - s) * Real.cos θ) ^ 2 + ((1 - s) * Real.sin θ) ^ 2 = (1 - s) ^ 2 := by
            linear_combination (1 - s) ^ 2 * hcs
          have h4ε_ne : ε ≠ 0 := ne_of_gt hε_pos
          field_simp [h4ε_ne]
          linear_combination 4 * ε * (-hsq)
        change 8 ≤ deriv (fun s : ℝ => (D₀ (ray s)).2) 0
        rw [h_eq_fn]
        have hpoly_deriv : HasDerivAt (fun s : ℝ => 8 * s - 4 * s ^ 2) 8 0 := by
          have h1 : HasDerivAt (fun s : ℝ => 8 * s) 8 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul 8
          have h2 : HasDerivAt (fun s : ℝ => 4 * s ^ 2) 0 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 4
          exact (h1.sub h2).congr_deriv (by ring)
        have htot_deriv : HasDerivAt (fun s : ℝ => (4 / ε) * φ s + (8 * s - 4 * s ^ 2))
            ((4 / ε) * deriv φ 0 + 8) 0 :=
          (hφ_deriv.const_mul (4 / ε)).add hpoly_deriv
        rw [htot_deriv.deriv]
        have h4ε_pos : 0 < 4 / ε := by positivity
        nlinarith
    obtain ⟨D₀, hD₀_smooth, hD₀_inj, hD₀_imm, hD₀_pos, hD₀_zero, hD₀_bdry, hD₀_slope⟩ := h_s1
    
    let J₀_curve : ℝ → R3 := fun θ => (D₀ (Real.cos θ, Real.sin θ)).1
    have hJ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) J₀_curve :=
      hD₀_smooth.fst.comp (Real.contDiff_cos.prodMk Real.contDiff_sin)
    have hJ₀_per : ∀ θ, J₀_curve (θ + 2 * Real.pi) = J₀_curve θ := by
      intro θ; dsimp [J₀_curve]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hJ₀_inj : Set.InjOn J₀_curve (Set.Ico 0 (2 * Real.pi)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have hc₁ : (Real.cos θ₁, Real.sin θ₁) ∈ circle1 := Real.cos_sq_add_sin_sq θ₁
      have hc₂ : (Real.cos θ₂, Real.sin θ₂) ∈ circle1 := Real.cos_sq_add_sin_sq θ₂
      have hd₁ : (Real.cos θ₁, Real.sin θ₁) ∈ disk2 := by dsimp [disk2]; dsimp [circle1] at hc₁; linarith
      have hd₂ : (Real.cos θ₂, Real.sin θ₂) ∈ disk2 := by dsimp [disk2]; dsimp [circle1] at hc₂; linarith
      have hD_eq : D₀ (Real.cos θ₁, Real.sin θ₁) = D₀ (Real.cos θ₂, Real.sin θ₂) :=
        Prod.ext heq (by rw [hD₀_zero _ hc₁, hD₀_zero _ hc₂])
      have hcs_eq := hD₀_inj hd₁ hd₂ hD_eq
      obtain ⟨k, hk⟩ := h_cos_sin_period θ₁ θ₂ (congrArg Prod.fst hcs_eq) (congrArg Prod.snd hcs_eq)
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hkle (le_of_lt h2pi_pos)
          linarith [hθ₁.1, hθ₂.2]
        · exact hkne rfl
        · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          have : 1 * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hkge (le_of_lt h2pi_pos)
          linarith [hθ₁.2, hθ₂.1]
      rw [hk, hk0]; ring
    have hJ₀_imm : ∀ θ, deriv J₀_curve θ ≠ 0 := by
      intro θ hzero
      let c : ℝ → ℝ × ℝ := fun s => (Real.cos s, Real.sin s)
      have hc_deriv : HasDerivAt c (-Real.sin θ, Real.cos θ) θ :=
        (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
      have hcomp_deriv : HasDerivAt (fun s => D₀ (c s))
          (fderiv ℝ D₀ (c θ) (-Real.sin θ, Real.cos θ)) θ :=
        (hD₀_smooth.differentiable (by simp) (c θ)).hasFDerivAt.comp_hasDerivAt θ hc_deriv
      have hfst_deriv : HasDerivAt J₀_curve (fderiv ℝ D₀ (c θ) (-Real.sin θ, Real.cos θ)).1 θ :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := R3) (F := ℝ)).comp_hasDerivAt θ hcomp_deriv
      have hsnd_zero : (fun s => (D₀ (c s)).2) = fun _ => 0 := by
        ext s; exact hD₀_zero (c s) (Real.cos_sq_add_sin_sq s)
      have hsnd_deriv : HasDerivAt (fun s => (D₀ (c s)).2)
          (fderiv ℝ D₀ (c θ) (-Real.sin θ, Real.cos θ)).2 θ :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := R3) (F := ℝ)).comp_hasDerivAt θ hcomp_deriv
      have hsnd0 : (fderiv ℝ D₀ (c θ) (-Real.sin θ, Real.cos θ)).2 = 0 := by
        have := hsnd_deriv.deriv
        rw [hsnd_zero, deriv_const] at this
        exact this.symm
      have hfst0 : (fderiv ℝ D₀ (c θ) (-Real.sin θ, Real.cos θ)).1 = 0 := by
        rw [← hfst_deriv.deriv, hzero]
      have hfd0 : fderiv ℝ D₀ (c θ) (-Real.sin θ, Real.cos θ) = fderiv ℝ D₀ (c θ) 0 := by
        rw [map_zero]; exact Prod.ext hfst0 hsnd0
      have hc_disk : c θ ∈ disk2 := by
        dsimp [c, disk2]; linarith [Real.cos_sq_add_sin_sq θ]
      have hvec0 := hD₀_imm (c θ) hc_disk hfd0
      have hsin0 : Real.sin θ = 0 := by have := congrArg Prod.fst hvec0; dsimp at this; linarith
      have hcos0 : Real.cos θ = 0 := congrArg Prod.snd hvec0
      have hcs := Real.cos_sq_add_sin_sq θ
      rw [hsin0, hcos0] at hcs; norm_num at hcs
    let J₀ : Knot := ⟨J₀_curve, hJ₀_smooth, hJ₀_per, hJ₀_inj, hJ₀_imm⟩
    have hJ₀_range : Set.range J₀.curve = Set.range K.curve := by
      rw [← hD₀_bdry]
      ext x
      constructor
      · rintro ⟨θ, rfl⟩
        exact ⟨(Real.cos θ, Real.sin θ), Real.cos_sq_add_sin_sq θ, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        dsimp [circle1] at hp
        by_cases hp1 : p.1 = -1
        · have hp2 : p.2 = 0 := by nlinarith
          refine ⟨Real.pi, ?_⟩
          dsimp [J₀, J₀_curve]
          have hpt : (Real.cos Real.pi, Real.sin Real.pi) = p := by
            ext <;> simp [hp1, hp2]
          rw [hpt]
        · have h1p : 0 < 1 + p.1 := by
            by_contra hle
            have hle' : p.1 ≤ -1 := by linarith
            have hge' : -1 ≤ p.1 := by nlinarith [sq_nonneg p.2]
            exact hp1 (le_antisymm hle' hge')
          let u : ℝ := p.2 / (1 + p.1)
          refine ⟨2 * Real.arctan u, ?_⟩
          have h1p_ne : 1 + p.1 ≠ 0 := ne_of_gt h1p
          have hrad_pos : 0 < 1 + u ^ 2 := by positivity
          have hcos : Real.cos (2 * Real.arctan u) = p.1 := by
            rw [Real.cos_two_mul, Real.cos_arctan, one_div, inv_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
            dsimp [u]
            field_simp [h1p_ne]
            linear_combination (-1 - p.1) * hp
          have hsin : Real.sin (2 * Real.arctan u) = p.2 := by
            rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
            have hmul : (u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2)) = u / (1 + u ^ 2) := by
              rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (le_of_lt hrad_pos)]
            rw [show 2 * (u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2)) =
                2 * ((u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2))) by ring, hmul]
            dsimp [u]
            field_simp [h1p_ne]
            linear_combination p.2 * (-hp)
          dsimp [J₀, J₀_curve]
          rw [show (Real.cos (2 * Real.arctan u), Real.sin (2 * Real.arctan u)) = p from
              Prod.ext hcos hsin]
    
    have h_s2 : ∃ (σ : ℝ → ℝ) (sgn : ℝ),
        (sgn = 1 ∨ sgn = -1) ∧
        ContDiff ℝ (⊤ : ℕ∞) σ ∧
        (∀ θ : ℝ, J₀.curve (σ θ) = K.curve θ) ∧
        (∀ θ : ℝ, σ (θ + 2 * Real.pi) = σ θ + sgn * (2 * Real.pi)) ∧
        (∀ θ : ℝ, 0 < sgn * deriv σ θ) := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      let red : ℝ → ℝ := fun s => s - (Int.floor (s / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
      have hred_mem : ∀ s : ℝ, red s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        intro s; dsimp [red]
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (s / (2 * Real.pi))) (le_of_lt h2pi_pos)
        have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (s / (2 * Real.pi))) h2pi_pos
        rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at h1 h2
        constructor <;> linarith
      have hred_J : ∀ s : ℝ, J₀.curve (red s) = J₀.curve s := by
        intro s
        have hadd : red s + (Int.floor (s / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = s := by
          dsimp [red]; ring
        conv_rhs => rw [← hadd]
        exact (h_per_int J₀.curve J₀.periodic (red s) _).symm
      have hJ_eq_iff : ∀ s₁ s₂ : ℝ, J₀.curve s₁ = J₀.curve s₂ ↔
          ∃ k : ℤ, s₁ = s₂ + k * (2 * Real.pi) := by
        intro s₁ s₂
        constructor
        · intro heq
          have hreq : J₀.curve (red s₁) = J₀.curve (red s₂) := by rw [hred_J, hred_J, heq]
          have hred_eq := J₀.injOn (hred_mem s₁) (hred_mem s₂) hreq
          refine ⟨Int.floor (s₁ / (2 * Real.pi)) - Int.floor (s₂ / (2 * Real.pi)), ?_⟩
          dsimp [red] at hred_eq; push_cast; linarith
        · rintro ⟨k, rfl⟩
          exact h_per_int J₀.curve J₀.periodic s₂ k
      have hJ_deriv_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv J₀.curve) := by
        refine contDiff_infty.mpr fun n => ?_
        have hf : ContDiff ℝ n (fun s => fderiv ℝ J₀.curve s 1) :=
          ((contDiff_infty.mp J₀.smooth (n + 1)).fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const
        have heq : (fun s => fderiv ℝ J₀.curve s 1) = deriv J₀.curve := by
          funext s
          rw [((J₀.smooth.differentiable (by simp) s).hasDerivAt).hasFDerivAt.fderiv]
          simp
        rwa [heq] at hf
      have hK_deriv_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv K.curve) := by
        refine contDiff_infty.mpr fun n => ?_
        have hf : ContDiff ℝ n (fun s => fderiv ℝ K.curve s 1) :=
          ((contDiff_infty.mp K.smooth (n + 1)).fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const
        have heq : (fun s => fderiv ℝ K.curve s 1) = deriv K.curve := by
          funext s
          rw [((K.smooth.differentiable (by simp) s).hasDerivAt).hasFDerivAt.fderiv]
          simp
        rwa [heq] at hf
      have hJ_deriv_per : ∀ s : ℝ, deriv J₀.curve (s + 2 * Real.pi) = deriv J₀.curve s := by
        intro s
        rw [← deriv_comp_add_const J₀.curve (2 * Real.pi) s, show (fun t => J₀.curve (t + 2 * Real.pi)) = J₀.curve from funext J₀.periodic]
      have hK_deriv_per : ∀ s : ℝ, deriv K.curve (s + 2 * Real.pi) = deriv K.curve s := by
        intro s
        rw [← deriv_comp_add_const K.curve (2 * Real.pi) s, show (fun t => K.curve (t + 2 * Real.pi)) = K.curve from funext K.periodic]
      have hs₀_ex : ∀ θ : ℝ, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), J₀.curve s = K.curve θ := by
        intro θ
        have hmem : K.curve θ ∈ Set.range J₀.curve := by rw [hJ₀_range]; exact ⟨θ, rfl⟩
        obtain ⟨s, hs⟩ := hmem
        exact ⟨red s, hred_mem s, by rw [hred_J, hs]⟩
      choose s₀ hs₀_mem hs₀_eq using hs₀_ex
      have hs₀_per : ∀ θ : ℝ, s₀ (θ + 2 * Real.pi) = s₀ θ := by
        intro θ
        apply J₀.injOn (hs₀_mem _) (hs₀_mem _)
        rw [hs₀_eq, hs₀_eq, K.periodic]
      
      have h_loc_lift : ∀ θ₀ : ℝ, ∃ (ε₀ : ℝ) (s_loc : ℝ → ℝ),
          0 < ε₀ ∧
          ContDiffOn ℝ (⊤ : ℕ∞) s_loc (Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀)) ∧
          ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
            J₀.curve (s_loc θ) = K.curve θ ∧
            ∃ k : ℤ, s_loc θ = s₀ θ + k * (2 * Real.pi) := by
        intro θ₀
        let s_star := s₀ θ₀
        let v_star := deriv J₀.curve s_star
        have hv_ne : v_star ≠ 0 := J₀.immersion s_star
        have hi_ex : ∃ i : Fin 3, inscribedProjR3 i v_star ≠ 0 := by
          by_contra hall
          apply hv_ne
          ext i
          by_contra hne
          exact hall ⟨i, hne⟩
        obtain ⟨i, hi_ne⟩ := hi_ex
        let g : ℝ → ℝ := fun s => inscribedProjR3 i (J₀.curve s)
        have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := (inscribedProjR3 i).contDiff.comp J₀.smooth
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (inscribedProjR3 i (deriv J₀.curve s)) s := by
          intro s
          exact (inscribedProjR3 i).hasFDerivAt.comp_hasDerivAt s
            ((J₀.smooth.differentiable (by simp) s).hasDerivAt)
        let a₀ : ℝ := inscribedProjR3 i v_star
        let e_lin : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a₀ hi_ne)
        have hg_fderiv : HasFDerivAt g (e_lin : ℝ →L[ℝ] ℝ) s_star := by
          refine (hg_deriv s_star).hasFDerivAt.congr_fderiv ?_
          ext
          simp [e_lin, a₀, v_star]
        let φ := (hg_smooth.contDiffAt (x := s_star)).toOpenPartialHomeomorph g hg_fderiv (by simp)
        have hφ_coe : (φ : ℝ → ℝ) = g :=
          ContDiffAt.toOpenPartialHomeomorph_coe (hg_smooth.contDiffAt) hg_fderiv (by simp)
        have hs_in_src : s_star ∈ φ.source :=
          ContDiffAt.mem_toOpenPartialHomeomorph_source (hg_smooth.contDiffAt) hg_fderiv (by simp)
        have h_dg_cont : Continuous (fun s => inscribedProjR3 i (deriv J₀.curve s)) :=
          (inscribedProjR3 i).continuous.comp hJ_deriv_smooth.continuous
        have h_nhds_s : φ.source ∩ {s | inscribedProjR3 i (deriv J₀.curve s) ≠ 0} ∈ nhds s_star :=
          Filter.inter_mem (φ.open_source.mem_nhds hs_in_src)
            ((isOpen_ne.preimage h_dg_cont).mem_nhds hi_ne)
        rw [Metric.mem_nhds_iff] at h_nhds_s
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := h_nhds_s
        let δ₀ : ℝ := min (r₁ / 2) (Real.pi / 4)
        have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₁_pos) (by positivity)
        have hδ₀_le_pi4 : δ₀ ≤ Real.pi / 4 := min_le_right _ _
        let U_s : Set ℝ := Set.Ioo (s_star - δ₀) (s_star + δ₀)
        have hU_sub_ball : U_s ⊆ Metric.ball s_star r₁ := by
          intro s hs
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          have : δ₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
          constructor <;> linarith [hs.1, hs.2]
        have hU_sub_src : U_s ⊆ φ.source := fun s hs => (hr₁_sub (hU_sub_ball hs)).1
        have hU_deriv_ne : ∀ s ∈ U_s, inscribedProjR3 i (deriv J₀.curve s) ≠ 0 :=
          fun s hs => (hr₁_sub (hU_sub_ball hs)).2
        let C_far : Set ℝ := Set.Icc (s_star + δ₀) (s_star + 2 * Real.pi - δ₀)
        have hC_ne : C_far.Nonempty := ⟨s_star + δ₀, le_rfl, by linarith [Real.pi_pos]⟩
        have hC_dist_cont : ContinuousOn (fun s => ‖J₀.curve s - K.curve θ₀‖) C_far :=
          ((J₀.smooth.continuous.sub continuous_const).norm).continuousOn
        obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn hC_ne hC_dist_cont
        have hη₀_pos : 0 < ‖J₀.curve s_min - K.curve θ₀‖ := by
          rw [norm_pos_iff, sub_ne_zero, ← hs₀_eq θ₀]
          intro heq
          obtain ⟨k, hk⟩ := (hJ_eq_iff s_min s_star).mp heq
          rcases le_or_gt k 0 with hk0 | hk1
          · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0) (le_of_lt h2pi_pos)
            linarith [hs_min_mem.1]
          · have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
            linarith [hs_min_mem.2]
        set η₀ := ‖J₀.curve s_min - K.curve θ₀‖
        let W_y : Set ℝ := φ '' U_s
        have hW_open : IsOpen W_y := φ.isOpen_image_of_subset_source isOpen_Ioo hU_sub_src
        have hy₀_mem : inscribedProjR3 i (K.curve θ₀) ∈ W_y := by
          refine ⟨s_star, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hφ_coe]
          dsimp [g, s_star]
          rw [hs₀_eq θ₀]
        have h_nhds_θ : {θ : ℝ | ‖K.curve θ - K.curve θ₀‖ < η₀ ∧
            inscribedProjR3 i (K.curve θ) ∈ W_y} ∈ nhds θ₀ := by
          refine Filter.inter_mem ?_ ?_
          · exact (isOpen_lt ((K.smooth.continuous.sub continuous_const).norm) continuous_const).mem_nhds
              (by simp [hη₀_pos])
          · exact (hW_open.preimage ((inscribedProjR3 i).continuous.comp K.smooth.continuous)).mem_nhds hy₀_mem
        rw [Metric.mem_nhds_iff] at h_nhds_θ
        obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := h_nhds_θ
        let s_loc : ℝ → ℝ := fun θ => φ.symm (inscribedProjR3 i (K.curve θ))
        have hI_sub : Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) ⊆ Metric.ball θ₀ ε₀ := by
          intro θ hθ
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [hθ.1, hθ.2]
        refine ⟨ε₀, s_loc, hε₀_pos, ?_, ?_⟩
        · 
          intro θ hθ
          apply ContDiffAt.contDiffWithinAt
          obtain ⟨_, hyW⟩ := hε₀_ball (hI_sub hθ)
          rcases hyW with ⟨s', hs'U, hs'eq⟩
          have hs'src : s' ∈ φ.source := hU_sub_src hs'U
          have hy_tgt : inscribedProjR3 i (K.curve θ) ∈ φ.target := by
            rw [← hs'eq]; exact φ.map_source hs'src
          have hsymm_eq : φ.symm (inscribedProjR3 i (K.curve θ)) = s' := by
            rw [← hs'eq]; exact φ.left_inv hs'src
          have hderiv_at_symm : HasDerivAt φ (inscribedProjR3 i (deriv J₀.curve s'))
              (φ.symm (inscribedProjR3 i (K.curve θ))) := by
            rw [hφ_coe, hsymm_eq]; exact hg_deriv s'
          have hcd_at_symm : ContDiffAt ℝ (⊤ : ℕ∞) φ (φ.symm (inscribedProjR3 i (K.curve θ))) := by
            rw [hφ_coe]; exact hg_smooth.contDiffAt
          have hsymm_smooth : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm (inscribedProjR3 i (K.curve θ)) :=
            φ.contDiffAt_symm_deriv (hU_deriv_ne s' hs'U) hy_tgt hderiv_at_symm hcd_at_symm
          exact hsymm_smooth.comp θ (((inscribedProjR3 i).contDiff.comp K.smooth).contDiffAt)
        · 
          intro θ hθ
          obtain ⟨hK_close, hyW⟩ := hε₀_ball (hI_sub hθ)
          rcases hyW with ⟨s', hs'U, hs'eq⟩
          have hs'src : s' ∈ φ.source := hU_sub_src hs'U
          have h_sloc_eq : s_loc θ = s' := by
            dsimp [s_loc]; rw [← hs'eq]; exact φ.left_inv hs'src
          let m : ℤ := Int.floor ((s₀ θ - (s_star - Real.pi)) / (2 * Real.pi))
          let s_hat : ℝ := s₀ θ - (m : ℝ) * (2 * Real.pi)
          have hshat_mem : s_hat ∈ Set.Ico (s_star - Real.pi) (s_star + Real.pi) := by
            dsimp [s_hat]
            have h1 := mul_le_mul_of_nonneg_right
              (Int.floor_le ((s₀ θ - (s_star - Real.pi)) / (2 * Real.pi))) (le_of_lt h2pi_pos)
            have h2 := mul_lt_mul_of_pos_right
              (Int.lt_floor_add_one ((s₀ θ - (s_star - Real.pi)) / (2 * Real.pi))) h2pi_pos
            rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at h1 h2
            constructor <;> linarith
          have hJ_shat : J₀.curve s_hat = K.curve θ := by
            have : s_hat = s₀ θ + (-m : ℤ) * (2 * Real.pi) := by dsimp [s_hat]; push_cast; ring
            rw [this, h_per_int J₀.curve J₀.periodic (s₀ θ) (-m), hs₀_eq]
          have hshat_U : s_hat ∈ U_s := by
            dsimp [U_s]
            constructor
            · by_contra hle
              have hle' : s_hat ≤ s_star - δ₀ := not_lt.mp hle
              have hmemC : s_hat + 2 * Real.pi ∈ C_far := by
                dsimp [C_far]; constructor <;> linarith [hshat_mem.1, Real.pi_pos]
              have hfar : η₀ ≤ ‖J₀.curve (s_hat + 2 * Real.pi) - K.curve θ₀‖ :=
                isMinOn_iff.mp hs_min _ hmemC
              rw [J₀.periodic, hJ_shat] at hfar
              linarith
            · by_contra hge
              have hge' : s_star + δ₀ ≤ s_hat := not_lt.mp hge
              have hmemC : s_hat ∈ C_far := by
                dsimp [C_far]; constructor <;> linarith [hshat_mem.2, Real.pi_pos]
              have hfar : η₀ ≤ ‖J₀.curve s_hat - K.curve θ₀‖ :=
                isMinOn_iff.mp hs_min _ hmemC
              rw [hJ_shat] at hfar
              linarith
          have hφ_eq : φ s_hat = φ s' := by
            rw [hs'eq, hφ_coe]
            dsimp [g]
            rw [hJ_shat]
          have h_eq_shat : s_hat = s' := φ.injOn (hU_sub_src hshat_U) hs'src hφ_eq
          rw [h_sloc_eq, ← h_eq_shat]
          refine ⟨hJ_shat, -m, ?_⟩
          dsimp [s_hat]; push_cast; ring
      
      let V : ℝ → R3 := fun θ => deriv J₀.curve (s₀ θ)
      have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V := by
        rw [contDiff_iff_contDiffAt]
        intro θ₀
        obtain ⟨ε₀, s_loc, hε₀_pos, hsloc_cd, hsloc_spec⟩ := h_loc_lift θ₀
        have hI_nhds : Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) ∈ nhds θ₀ :=
          isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
        have hev : V =ᶠ[nhds θ₀] (fun θ => deriv J₀.curve (s_loc θ)) := by
          filter_upwards [hI_nhds] with θ hθ
          obtain ⟨_, k, hk⟩ := hsloc_spec θ hθ
          dsimp [V]
          rw [hk, h_per_int (deriv J₀.curve) hJ_deriv_per (s₀ θ) k]
        have hsloc_at : ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ₀ :=
          (hsloc_cd θ₀ ⟨by linarith, by linarith⟩).contDiffAt hI_nhds
        exact (hJ_deriv_smooth.contDiffAt.comp θ₀ hsloc_at).congr_of_eventuallyEq hev
      have hV_per : ∀ θ : ℝ, V (θ + 2 * Real.pi) = V θ := by
        intro θ; dsimp [V]; rw [hs₀_per]
      have hV_ne : ∀ θ : ℝ, V θ ≠ 0 := fun θ => J₀.immersion (s₀ θ)
      let ω : ℝ → ℝ := fun θ => inner ℝ (deriv K.curve θ) (V θ) / inner ℝ (V θ) (V θ)
      have hV_inner_pos : ∀ θ : ℝ, 0 < inner ℝ (V θ) (V θ) := by
        intro θ; rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (hV_ne θ)) 2
      have hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω :=
        (hK_deriv_smooth.inner ℝ hV_smooth).div (hV_smooth.inner ℝ hV_smooth)
          (fun θ => ne_of_gt (hV_inner_pos θ))
      have hω_per : ∀ θ : ℝ, ω (θ + 2 * Real.pi) = ω θ := by
        intro θ; dsimp [ω]; rw [hK_deriv_per, hV_per]
      
      have hsloc_deriv_ω : ∀ θ₀ : ℝ, ∀ (ε₀ : ℝ) (s_loc : ℝ → ℝ),
          0 < ε₀ →
          ContDiffOn ℝ (⊤ : ℕ∞) s_loc (Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀)) →
          (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
            J₀.curve (s_loc θ) = K.curve θ ∧
            ∃ k : ℤ, s_loc θ = s₀ θ + k * (2 * Real.pi)) →
          ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), HasDerivAt s_loc (ω θ) θ := by
        intro θ₀ ε₀ s_loc hε₀ hsloc_cd hsloc_spec θ hθ
        have hI_nhds : Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) ∈ nhds θ := isOpen_Ioo.mem_nhds hθ
        have hsloc_diff : DifferentiableAt ℝ s_loc θ :=
          ((hsloc_cd θ hθ).contDiffAt hI_nhds).differentiableAt (by simp)
        have hsloc_hd : HasDerivAt s_loc (deriv s_loc θ) θ := hsloc_diff.hasDerivAt
        have hJ_hd : HasDerivAt J₀.curve (V θ) (s_loc θ) := by
          obtain ⟨_, k, hk⟩ := hsloc_spec θ hθ
          have : deriv J₀.curve (s_loc θ) = V θ := by
            dsimp [V]; rw [hk, h_per_int (deriv J₀.curve) hJ_deriv_per (s₀ θ) k]
          rw [← this]
          exact (J₀.smooth.differentiable (by simp) (s_loc θ)).hasDerivAt
        have hcomp_hd : HasDerivAt (fun u => J₀.curve (s_loc u)) (deriv s_loc θ • V θ) θ :=
          hJ_hd.scomp θ hsloc_hd
        have hev_K : (fun u => J₀.curve (s_loc u)) =ᶠ[nhds θ] K.curve := by
          filter_upwards [hI_nhds] with u hu using (hsloc_spec u hu).1
        have hK_hd : HasDerivAt K.curve (deriv K.curve θ) θ :=
          (K.smooth.differentiable (by simp) θ).hasDerivAt
        have hvec_eq : deriv s_loc θ • V θ = deriv K.curve θ :=
          (hcomp_hd.congr_of_eventuallyEq hev_K.symm).unique hK_hd
        have h_eq_ω : deriv s_loc θ = ω θ := by
          dsimp [ω]
          rw [← hvec_eq, inner_smul_left, RCLike.conj_to_real,
              mul_div_cancel_right₀ _ (ne_of_gt (hV_inner_pos θ))]
        rwa [← h_eq_ω]
      have hω_ne : ∀ θ : ℝ, ω θ ≠ 0 := by
        intro θ₀
        obtain ⟨ε₀, s_loc, hε₀_pos, hsloc_cd, hsloc_spec⟩ := h_loc_lift θ₀
        have hmem : θ₀ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀) := ⟨by linarith, by linarith⟩
        have hhd := hsloc_deriv_ω θ₀ ε₀ s_loc hε₀_pos hsloc_cd hsloc_spec θ₀ hmem
        obtain ⟨_, k, hk⟩ := hsloc_spec θ₀ hmem
        have hJ_hd : HasDerivAt J₀.curve (V θ₀) (s_loc θ₀) := by
          have : deriv J₀.curve (s_loc θ₀) = V θ₀ := by
            dsimp [V]; rw [hk, h_per_int (deriv J₀.curve) hJ_deriv_per (s₀ θ₀) k]
          rw [← this]
          exact (J₀.smooth.differentiable (by simp) _).hasDerivAt
        have hev_K : (fun u => J₀.curve (s_loc u)) =ᶠ[nhds θ₀] K.curve := by
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with u hu using (hsloc_spec u hu).1
        have hK_eq : ω θ₀ • V θ₀ = deriv K.curve θ₀ :=
          ((hJ_hd.scomp θ₀ hhd).congr_of_eventuallyEq hev_K.symm).unique
            ((K.smooth.differentiable (by simp) θ₀).hasDerivAt)
        intro h0
        rw [h0, zero_smul] at hK_eq
        exact K.immersion θ₀ hK_eq.symm
      
      let σ : ℝ → ℝ := fun θ => s₀ 0 + intervalIntegral ω 0 θ MeasureTheory.volume
      have hσ_hd : ∀ θ : ℝ, HasDerivAt σ (ω θ) θ := by
        intro θ
        have hint := intervalIntegral.integral_hasDerivAt_right
          (hω_smooth.continuous.intervalIntegrable 0 θ)
          (hω_smooth.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
          hω_smooth.continuous.continuousAt
        exact ((hasDerivAt_const θ (s₀ 0)).add hint).congr_deriv (zero_add _)
      have hσ_deriv : deriv σ = ω := funext fun θ => (hσ_hd θ).deriv
      have hσ_diff : Differentiable ℝ σ := fun θ => (hσ_hd θ).differentiableAt
      have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ := by
        refine contDiff_infty.mpr fun n => ?_
        induction n with
        | zero => exact contDiff_zero.mpr hσ_diff.continuous
        | succ k _ =>
          push_cast
          rw [contDiff_succ_iff_deriv]
          refine ⟨hσ_diff, by simp, ?_⟩
          rw [hσ_deriv]
          exact hω_smooth.of_le (by simp)
      
      have hσ_eq : ∀ θ : ℝ, J₀.curve (σ θ) = K.curve θ := by
        let E : Set ℝ := {θ | J₀.curve (σ θ) = K.curve θ}
        have h0_E : (0 : ℝ) ∈ E := by
          dsimp [E, σ]
          rw [intervalIntegral.integral_same, add_zero, hs₀_eq]
        have hE_closed : IsClosed E :=
          isClosed_eq (J₀.smooth.continuous.comp hσ_smooth.continuous) K.smooth.continuous
        have hE_open : IsOpen E := by
          rw [isOpen_iff_mem_nhds]
          intro θ₀ hθ₀
          obtain ⟨ε₀, s_loc, hε₀_pos, hsloc_cd, hsloc_spec⟩ := h_loc_lift θ₀
          let I₀ := Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀)
          have hθ₀_I : θ₀ ∈ I₀ := ⟨by linarith, by linarith⟩
          have hdiff_zero : ∀ θ ∈ I₀, HasDerivAt (fun u => σ u - s_loc u) 0 θ := by
            intro θ hθ
            exact ((hσ_hd θ).sub (hsloc_deriv_ω θ₀ ε₀ s_loc hε₀_pos hsloc_cd hsloc_spec θ hθ)).congr_deriv (sub_self _)
          have hconst : ∀ θ ∈ I₀, σ θ - s_loc θ = σ θ₀ - s_loc θ₀ := by
            intro θ hθ
            have hcd : ContinuousOn (fun u => σ u - s_loc u) I₀ :=
              fun u hu => (hdiff_zero u hu).continuousAt.continuousWithinAt
            have hdd : DifferentiableOn ℝ (fun u => σ u - s_loc u) (interior I₀) := by
              rw [isOpen_Ioo.interior_eq]
              exact fun u hu => (hdiff_zero u hu).differentiableAt.differentiableWithinAt
            have hm1 : MonotoneOn (fun u => σ u - s_loc u) I₀ := by
              refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hcd hdd ?_
              rw [isOpen_Ioo.interior_eq]
              intro u hu; rw [(hdiff_zero u hu).deriv]
            have hm2 : MonotoneOn (fun u => -(σ u - s_loc u)) I₀ := by
              refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hcd.neg hdd.neg ?_
              rw [isOpen_Ioo.interior_eq]
              intro u hu
              have hneg : HasDerivAt (fun x => -(σ x - s_loc x)) (-0) u := (hdiff_zero u hu).neg
              rw [hneg.deriv, neg_zero]
            rcases le_total θ θ₀ with hle | hge
            · exact le_antisymm (hm1 hθ hθ₀_I hle) (neg_le_neg_iff.mp (hm2 hθ hθ₀_I hle))
            · exact le_antisymm (neg_le_neg_iff.mp (hm2 hθ₀_I hθ hge)) (hm1 hθ₀_I hθ hge)
          have hk₀ : ∃ k : ℤ, σ θ₀ = s_loc θ₀ + k * (2 * Real.pi) := by
            rw [← hJ_eq_iff]
            rw [(hsloc_spec θ₀ hθ₀_I).1]
            exact hθ₀
          obtain ⟨k₀, hk₀_eq⟩ := hk₀
          filter_upwards [isOpen_Ioo.mem_nhds hθ₀_I] with θ hθ
          have h_shift : σ θ = s_loc θ + k₀ * (2 * Real.pi) := by
            have hc := hconst θ hθ
            linarith
          dsimp [E]
          rw [h_shift, h_per_int J₀.curve J₀.periodic (s_loc θ) k₀, (hsloc_spec θ hθ).1]
        have hE_univ : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨0, h0_E⟩
        intro θ
        have : θ ∈ E := by rw [hE_univ]; trivial
        exact this
      
      have h_shift_const : ∀ θ : ℝ, σ (θ + 2 * Real.pi) - σ θ = σ (2 * Real.pi) - σ 0 := by
        let δf : ℝ → ℝ := fun u => σ (u + 2 * Real.pi) - σ u
        have hδ_hd : ∀ u : ℝ, HasDerivAt δf 0 u := by
          intro u
          have h1_in : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 u :=
            (hasDerivAt_id u).add_const (2 * Real.pi)
          have h1 : HasDerivAt (fun t => σ (t + 2 * Real.pi)) (ω (u + 2 * Real.pi)) u := by
            change HasDerivAt (σ ∘ fun t : ℝ => t + 2 * Real.pi) (ω (u + 2 * Real.pi)) u
            exact (HasDerivAt.comp u (hσ_hd (u + 2 * Real.pi)) h1_in).congr_deriv (mul_one _)
          rw [hω_per] at h1
          exact (h1.sub (hσ_hd u)).congr_deriv (sub_self _)
        have hδ_diff : Differentiable ℝ δf := fun u => (hδ_hd u).differentiableAt
        have hδ_d0 : ∀ u : ℝ, deriv δf u = 0 := fun u => (hδ_hd u).deriv
        intro θ
        simpa [δf] using is_const_of_deriv_eq_zero hδ_diff hδ_d0 θ 0
      have hm_ex : ∃ m : ℤ, σ (2 * Real.pi) = σ 0 + m * (2 * Real.pi) := by
        rw [← hJ_eq_iff, hσ_eq, hσ_eq]
        simpa using K.periodic 0
      obtain ⟨m, hm_eq⟩ := hm_ex
      rcases lt_or_gt_of_ne (hω_ne 0) with hneg0 | hpos0
      · 
        have hω_neg : ∀ θ : ℝ, ω θ < 0 := by
          intro θ
          by_contra hge
          have hgt : 0 < ω θ := lt_of_le_of_ne (not_lt.mp hge) (hω_ne θ).symm
          rcases le_total 0 θ with hle | hle
          · obtain ⟨c, _, hc0⟩ := intermediate_value_Icc hle hω_smooth.continuous.continuousOn
              ⟨le_of_lt hneg0, le_of_lt hgt⟩
            exact hω_ne c hc0
          · obtain ⟨c, _, hc0⟩ := intermediate_value_Icc' hle hω_smooth.continuous.continuousOn
              ⟨le_of_lt hneg0, le_of_lt hgt⟩
            exact hω_ne c hc0
        have hσ_anti : StrictAnti σ := by
          apply strictAnti_of_deriv_neg
          intro θ; rw [hσ_deriv]; exact hω_neg θ
        have hm_neg1 : m = -1 := by
          have hlt : σ (2 * Real.pi) < σ 0 := hσ_anti h2pi_pos
          have hm_lt0 : m < 0 := by
            by_contra hge0
            have : 0 ≤ (m : ℝ) * (2 * Real.pi) :=
              mul_nonneg (by exact_mod_cast not_lt.mp hge0) (le_of_lt h2pi_pos)
            linarith
          by_contra hm_ne
          have hm_le2 : m ≤ -2 := by omega
          have h_mid : σ (2 * Real.pi) < σ 0 - 2 * Real.pi ∧ σ 0 - 2 * Real.pi < σ 0 := by
            have : (m : ℝ) * (2 * Real.pi) ≤ (-2 : ℝ) * (2 * Real.pi) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le2) (le_of_lt h2pi_pos)
            constructor <;> linarith
          obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (le_of_lt h2pi_pos)
            hσ_smooth.continuous.continuousOn ⟨le_of_lt h_mid.1, le_of_lt h_mid.2⟩
          have hc_ne0 : c ≠ 0 := by intro rfl; linarith [h_mid.2]
          have hc_ne2pi : c ≠ 2 * Real.pi := by intro h2p; rw [h2p] at hc_eq; linarith [h_mid.1]
          have hc_Ico : c ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
            ⟨hc_mem.1, lt_of_le_of_ne hc_mem.2 hc_ne2pi⟩
          have h0_Ico : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, h2pi_pos⟩
          have hK_eq : K.curve c = K.curve 0 := by
            rw [← hσ_eq c, ← hσ_eq 0, hc_eq]
            have : σ 0 - 2 * Real.pi = σ 0 + (-1 : ℤ) * (2 * Real.pi) := by push_cast; ring
            rw [this]
            exact h_per_int J₀.curve J₀.periodic (σ 0) (-1)
          exact hc_ne0 (K.injOn hc_Ico h0_Ico hK_eq)
        refine ⟨σ, -1, Or.inr rfl, hσ_smooth, hσ_eq, ?_, ?_⟩
        · intro θ
          have hc := h_shift_const θ
          rw [hm_eq, hm_neg1] at hc
          push_cast at hc
          linarith
        · intro θ
          rw [hσ_deriv]
          linarith [hω_neg θ]
      · 
        have hω_pos : ∀ θ : ℝ, 0 < ω θ := by
          intro θ
          by_contra hle
          have hlt : ω θ < 0 := lt_of_le_of_ne (not_lt.mp hle) (hω_ne θ)
          rcases le_total 0 θ with hle0 | hle0
          · obtain ⟨c, _, hc0⟩ := intermediate_value_Icc' hle0 hω_smooth.continuous.continuousOn
              ⟨le_of_lt hlt, le_of_lt hpos0⟩
            exact hω_ne c hc0
          · obtain ⟨c, _, hc0⟩ := intermediate_value_Icc hle0 hω_smooth.continuous.continuousOn
              ⟨le_of_lt hlt, le_of_lt hpos0⟩
            exact hω_ne c hc0
        have hσ_mono : StrictMono σ := by
          apply strictMono_of_deriv_pos
          intro θ; rw [hσ_deriv]; exact hω_pos θ
        have hm_pos1 : m = 1 := by
          have hgt : σ 0 < σ (2 * Real.pi) := hσ_mono h2pi_pos
          have hm_gt0 : 0 < m := by
            by_contra hle0
            have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.mp hle0) (le_of_lt h2pi_pos)
            linarith
          by_contra hm_ne
          have hm_ge2 : 2 ≤ m := by omega
          have h_mid : σ 0 < σ 0 + 2 * Real.pi ∧ σ 0 + 2 * Real.pi < σ (2 * Real.pi) := by
            have : (2 : ℝ) * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge2) (le_of_lt h2pi_pos)
            constructor <;> linarith
          obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc (le_of_lt h2pi_pos)
            hσ_smooth.continuous.continuousOn ⟨le_of_lt h_mid.1, le_of_lt h_mid.2⟩
          have hc_ne0 : c ≠ 0 := by intro rfl; linarith [h_mid.1]
          have hc_ne2pi : c ≠ 2 * Real.pi := by intro h2p; rw [h2p] at hc_eq; linarith [h_mid.2]
          have hc_Ico : c ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
            ⟨hc_mem.1, lt_of_le_of_ne hc_mem.2 hc_ne2pi⟩
          have h0_Ico : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, h2pi_pos⟩
          have hK_eq : K.curve c = K.curve 0 := by
            rw [← hσ_eq c, ← hσ_eq 0, hc_eq, J₀.periodic]
          exact hc_ne0 (K.injOn hc_Ico h0_Ico hK_eq)
        refine ⟨σ, 1, Or.inl rfl, hσ_smooth, hσ_eq, ?_, ?_⟩
        · intro θ
          have hc := h_shift_const θ
          rw [hm_eq, hm_pos1] at hc
          push_cast at hc
          linarith
        · intro θ
          rw [hσ_deriv, one_mul]
          exact hω_pos θ
    obtain ⟨σ, sgn, hsgn, hσ_smooth, hσ_eq, hσ_per, hσ_pos⟩ := h_s2
    
    rcases hsgn with rfl | rfl
    · refine ⟨D₀, σ, hD₀_smooth, hD₀_inj, hD₀_imm, hD₀_pos, hD₀_zero, ?_, hD₀_slope,
        hσ_smooth, ?_, ?_⟩
      · intro θ
        have hc : (Real.cos (σ θ), Real.sin (σ θ)) ∈ circle1 := Real.cos_sq_add_sin_sq (σ θ)
        exact Prod.ext (hσ_eq θ) (hD₀_zero _ hc)
      · intro θ; simpa using hσ_per θ
      · intro θ; simpa using hσ_pos θ
    · let refl : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
      have hrefl_smooth : ContDiff ℝ (⊤ : ℕ∞) refl := contDiff_fst.prodMk contDiff_snd.neg
      have hrefl_inv : ∀ p, refl (refl p) = p := fun p => by ext <;> simp [refl]
      have hrefl_sq : ∀ p : ℝ × ℝ, (refl p).1 ^ 2 + (refl p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
        fun p => by dsimp [refl]; ring
      refine ⟨D₀ ∘ refl, fun θ => -σ θ, hD₀_smooth.comp hrefl_smooth, ?_, ?_, ?_, ?_, ?_, ?_,
        hσ_smooth.neg, ?_, ?_⟩
      · intro x hx y hy heq
        have hx' : refl x ∈ disk2 := by dsimp [disk2]; rw [hrefl_sq]; exact hx
        have hy' : refl y ∈ disk2 := by dsimp [disk2]; rw [hrefl_sq]; exact hy
        have hr := hD₀_inj hx' hy' heq
        rw [← hrefl_inv x, ← hrefl_inv y, hr]
      · intro p hp
        have hp' : refl p ∈ disk2 := by dsimp [disk2]; rw [hrefl_sq]; exact hp
        have hD_diff : DifferentiableAt ℝ D₀ (refl p) := hD₀_smooth.differentiable (by simp) _
        let L_refl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
        have hrefl_fd : HasFDerivAt refl L_refl p :=
          hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
        rw [fderiv_comp p hD_diff hrefl_fd.differentiableAt, hrefl_fd.fderiv]
        intro v₁ v₂ hv
        have hl := hD₀_imm (refl p) hp' hv
        have h1 : v₁.1 = v₂.1 := by simpa [L_refl] using congrArg Prod.fst hl
        have h2 : -v₁.2 = -v₂.2 := by simpa [L_refl] using congrArg Prod.snd hl
        exact Prod.ext h1 (neg_inj.mp h2)
      · intro p hp
        apply hD₀_pos (refl p)
        dsimp [openDisk2] at hp ⊢
        rw [hrefl_sq]; exact hp
      · intro p hp
        apply hD₀_zero (refl p)
        dsimp [circle1] at hp ⊢
        rw [hrefl_sq]; exact hp
      · intro θ
        dsimp [Function.comp, refl]
        rw [Real.cos_neg, Real.sin_neg, neg_neg]
        have hc : (Real.cos (σ θ), Real.sin (σ θ)) ∈ circle1 := Real.cos_sq_add_sin_sq (σ θ)
        exact Prod.ext (hσ_eq θ) (hD₀_zero _ hc)
      · intro θ
        have heq_fn : (fun s : ℝ => ((D₀ ∘ refl) ((1 - s) * Real.cos θ, (1 - s) * Real.sin θ)).2) =
            (fun s : ℝ => (D₀ ((1 - s) * Real.cos (-θ), (1 - s) * Real.sin (-θ))).2) := by
          ext s
          dsimp [Function.comp, refl]
          rw [Real.cos_neg, Real.sin_neg]
          ring_nf
        rw [heq_fn]
        exact hD₀_slope (-θ)
      · intro θ
        have hp := hσ_per θ
        linarith
      · intro θ
        have hp := hσ_pos θ
        have hd : deriv (fun u => -σ u) θ = -deriv σ θ := deriv.neg
        rw [hd]
        linarith
  obtain ⟨D₀', σ', hD₀_smooth, hD₀_inj, hD₀_imm, hD₀_pos, hD₀_zero, hD₀_bdry, hD₀_slope,
          hσ'_smooth, hσ'_per, hσ'_pos⟩ := h_s12
  clear hK
  have h_polar_cos_sin : ∀ z : ℝ × ℝ,
      (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z
    rcases eq_or_ne z (0, 0) with rfl | hz
    · simp [polarRadius]
    have hr_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      exact hz (Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
                         (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hr_sq
    unfold polarAngle
    split_ifs with hxpos hypos hxneg
    · rw [Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
        have hx_ne : z.1 ≠ 0 := ne_of_gt hxpos
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.1 ^ 2 := by field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hxpos)]; rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hxpos]
    · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
        have hy_ne : z.2 ≠ 0 := ne_of_gt hypos
        have h_inside : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 := by field_simp; ring
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hypos)]; rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hypos]
    · rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
      have hx_neg_pos : 0 < -z.1 := neg_pos.mpr hxneg
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
        have hx_ne : z.1 ≠ 0 := ne_of_lt hxneg
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / (-z.1) ^ 2 := by field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hx_neg_pos)]; rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_lt hxneg]
    · have hx0 : z.1 = 0 := le_antisymm (not_lt.mp hxpos) (not_lt.mp hxneg)
      have hyneg : z.2 < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hypos) with hlt | hy0
        · exact hlt
        · exfalso; exact hz (Prod.ext hx0 hy0)
      have hr_val : polarRadius z = -z.2 := by
        unfold polarRadius
        rw [hx0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hyneg]
      rw [hx0, zero_div, Real.arctan_zero, sub_zero, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_two, Real.sin_pi_div_two, hr_val]
      ext <;> simp [hx0]
  have h_polar_smooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ℝ × ℝ → E),
      ContDiff ℝ (⊤ : ℕ∞) F →
      (∀ r θ, F (r, θ + 2 * Real.pi) = F (r, θ)) →
      ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => F (polarRadius z, polarAngle z)) z₀ := by
    intro E _ _ F hF hF_per z₀ hz₀
    have h_rad : ∀ z : ℝ × ℝ, z ≠ (0, 0) → ContDiffAt ℝ (⊤ : ℕ∞) polarRadius z := by
      intro z hz
      have hsq : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by
        intro h0
        exact hz (Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
                           (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
      exact ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hsq
    by_cases hxpos : 0 < z₀.1
    · have h_nhds : {z : ℝ × ℝ | 0 < z.1} ∈ nhds z₀ :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hxpos
      have h_eq : (fun z => F (polarRadius z, polarAngle z)) =ᶠ[nhds z₀]
          (fun z => F (polarRadius z, Real.arctan (z.2 / z.1))) := by
        filter_upwards [h_nhds] with z hz
        simp only [polarAngle, hz, ↓reduceIte]
      refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
      exact hF.contDiffAt.comp z₀ ((h_rad z₀ hz₀).prodMk
        ((contDiffAt_snd.div contDiffAt_fst (ne_of_gt hxpos)).arctan))
    · by_cases hypos : 0 < z₀.2
      · have h_nhds : {z : ℝ × ℝ | 0 < z.2} ∈ nhds z₀ :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds hypos
        have h_eq : (fun z => F (polarRadius z, polarAngle z)) =ᶠ[nhds z₀]
            (fun z => F (polarRadius z, Real.pi / 2 - Real.arctan (z.1 / z.2))) := by
          filter_upwards [h_nhds] with z hz
          dsimp [polarAngle]
          split_ifs with hx
          · have hq : 0 < z.1 / z.2 := div_pos hx hz
            rw [← inv_div z.1 z.2, Real.arctan_inv_of_pos hq]
          · rfl
        refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
        exact hF.contDiffAt.comp z₀ ((h_rad z₀ hz₀).prodMk
          (contDiffAt_const.sub ((contDiffAt_fst.div contDiffAt_snd (ne_of_gt hypos)).arctan)))
      · by_cases hxneg : z₀.1 < 0
        · have h_nhds : {z : ℝ × ℝ | z.1 < 0} ∈ nhds z₀ :=
            (isOpen_lt continuous_fst continuous_const).mem_nhds hxneg
          have h_eq : (fun z => F (polarRadius z, polarAngle z)) =ᶠ[nhds z₀]
              (fun z => F (polarRadius z, Real.pi + Real.arctan (z.2 / z.1))) := by
            filter_upwards [h_nhds] with z hz
            have hnotpos : ¬ (0 < z.1) := not_lt.mpr (le_of_lt hz)
            by_cases hy : 0 < z.2
            · simp only [polarAngle, hnotpos, hy, ↓reduceIte]
              have hq : z.1 / z.2 < 0 := div_neg_of_neg_of_pos hz hy
              have harc := Real.arctan_inv_of_neg hq
              rw [inv_div] at harc
              have h_ang : Real.pi / 2 - Real.arctan (z.1 / z.2) =
                  Real.pi + Real.arctan (z.2 / z.1) := by linarith
              rw [h_ang]
            · simp only [polarAngle, hnotpos, hy, hz, ↓reduceIte]
          refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
          exact hF.contDiffAt.comp z₀ ((h_rad z₀ hz₀).prodMk
            (contDiffAt_const.add ((contDiffAt_snd.div contDiffAt_fst (ne_of_lt hxneg)).arctan)))
        · have hyneg : z₀.2 < 0 := by
            have hx0 : z₀.1 = 0 := le_antisymm (not_lt.mp hxpos) (not_lt.mp hxneg)
            rcases lt_or_eq_of_le (not_lt.mp hypos) with hlt | hy0
            · exact hlt
            · exfalso; exact hz₀ (Prod.ext hx0 hy0)
          have h_nhds : {z : ℝ × ℝ | z.2 < 0} ∈ nhds z₀ :=
            (isOpen_lt continuous_snd continuous_const).mem_nhds hyneg
          have h_eq : (fun z => F (polarRadius z, polarAngle z)) =ᶠ[nhds z₀]
              (fun z => F (polarRadius z, -(Real.pi / 2) - Real.arctan (z.1 / z.2))) := by
            filter_upwards [h_nhds] with z hz
            have hnothy : ¬ (0 < z.2) := not_lt.mpr (le_of_lt hz)
            by_cases hx : 0 < z.1
            · simp only [polarAngle, hx, ↓reduceIte]
              have hq : z.1 / z.2 < 0 := div_neg_of_pos_of_neg hx hz
              have harc := Real.arctan_inv_of_neg hq
              rw [inv_div] at harc
              rw [harc]
            · by_cases hxn : z.1 < 0
              · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
                have hq : 0 < z.1 / z.2 := div_pos_of_neg_of_neg hxn hz
                have harc := Real.arctan_inv_of_pos hq
                rw [inv_div] at harc
                have h_ang : Real.pi + Real.arctan (z.2 / z.1) =
                    (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + 2 * Real.pi := by linarith
                rw [h_ang, hF_per]
              · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
          refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
          exact hF.contDiffAt.comp z₀ ((h_rad z₀ hz₀).prodMk
            (contDiffAt_const.sub ((contDiffAt_fst.div contDiffAt_snd (ne_of_lt hyneg)).arctan)))
  have h_polar_eval_gen : ∀ {α : Type} (F : ℝ × ℝ → α),
      (∀ r θ, F (r, θ + 2 * Real.pi) = F (r, θ)) →
      ∀ r θ : ℝ, 0 < r →
      F (polarRadius (r * Real.cos θ, r * Real.sin θ),
         polarAngle (r * Real.cos θ, r * Real.sin θ)) = F (r, θ) := by
    intro α F hF_per r θ hr_pos
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    have hrad : polarRadius (r * Real.cos θ, r * Real.sin θ) = r := by
      unfold polarRadius; rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
    have hp := h_polar_cos_sin (r * Real.cos θ, r * Real.sin θ)
    rw [hrad] at hp
    have hcos : Real.cos (polarAngle (r * Real.cos θ, r * Real.sin θ)) = Real.cos θ :=
      mul_left_cancel₀ (ne_of_gt hr_pos) (Prod.ext_iff.mp hp).1
    have hsin : Real.sin (polarAngle (r * Real.cos θ, r * Real.sin θ)) = Real.sin θ :=
      mul_left_cancel₀ (ne_of_gt hr_pos) (Prod.ext_iff.mp hp).2
    obtain ⟨k, hk⟩ := h_cos_sin_period _ θ hcos hsin
    rw [hrad, hk]
    exact h_per_int (fun s => F (r, s)) (hF_per r) θ k
  let Φ_pol : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
  have hΦ_pol_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_pol :=
    (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
  have hΦ_pol_bij : ∀ r₀ θ₀ : ℝ, 0 < r₀ → Function.Bijective (fderiv ℝ Φ_pol (r₀, θ₀)) := by
    intro r₀ θ₀ hr₀_pos
    have hfst_at : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) :=
      hasFDerivAt_fst
    have hsnd_at : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) :=
      hasFDerivAt_snd
    have happly : ∀ w : ℝ × ℝ,
        fderiv ℝ Φ_pol (r₀, θ₀) w =
          (w.1 * Real.cos θ₀ - r₀ * Real.sin θ₀ * w.2,
           w.1 * Real.sin θ₀ + r₀ * Real.cos θ₀ * w.2) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
          ((Real.cos θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r₀ * (-Real.sin θ₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
        have hc := (Real.hasDerivAt_cos θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
        exact (hfst_at.mul hc).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
          ((Real.sin θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r₀ * Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
        have hs := (Real.hasDerivAt_sin θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
        exact (hfst_at.mul hs).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
      intro w
      rw [(h1.prodMk h2).fderiv]
      ext <;> simp <;> ring
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun v => (v.1 * Real.cos θ₀ + v.2 * Real.sin θ₀,
                      (-v.1 * Real.sin θ₀ + v.2 * Real.cos θ₀) / r₀), ?_, ?_⟩
    · intro w
      rw [happly]
      have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      have hcs := Real.cos_sq_add_sin_sq θ₀
      ext <;> dsimp
      · linear_combination w.1 * hcs
      · field_simp [hr_ne]; linear_combination r₀ * w.2 * hcs
    · intro v
      rw [happly]
      have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      have hcs := Real.cos_sq_add_sin_sq θ₀
      ext <;> dsimp
      · field_simp [hr_ne]; linear_combination v.1 * hcs
      · field_simp [hr_ne]; linear_combination v.2 * hcs
  
  have h_s3 : ∃ D₁ : ℝ × ℝ → R3 × ℝ,
      ContDiff ℝ (⊤ : ℕ∞) D₁ ∧
      Set.InjOn D₁ disk2 ∧
      (∀ p ∈ disk2, Function.Injective (fderiv ℝ D₁ p)) ∧
      (∀ p ∈ openDisk2 1, 0 < (D₁ p).2) ∧
      (∀ θ : ℝ, D₁ (Real.cos θ, Real.sin θ) = (K.curve θ, 0)) ∧
      (∀ θ : ℝ, 8 ≤ deriv (fun s : ℝ => (D₁ ((1 - s) * Real.cos θ, (1 - s) * Real.sin θ)).2) 0) := by
    let α_ang : ℝ → ℝ := fun θ => σ' θ - θ
    have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α_ang := hσ'_smooth.sub contDiff_id
    have hα_per : ∀ θ : ℝ, α_ang (θ + 2 * Real.pi) = α_ang θ := by
      intro θ; dsimp [α_ang]; linarith [hσ'_per θ]
    let β_ang : ℝ → ℝ := fun u => Real.smoothTransition ((u - 1 / 4) / (1 / 4))
    have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β_ang :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (1 / 4))
    have hβ_zero : ∀ u : ℝ, u ≤ 1 / 4 → β_ang u = 0 :=
      fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith)
    have hβ_one : ∀ u : ℝ, 1 / 2 ≤ u → β_ang u = 1 :=
      fun u hu => Real.smoothTransition.one_of_one_le (by linarith)
    have hβ_mem : ∀ u : ℝ, 0 ≤ β_ang u ∧ β_ang u ≤ 1 :=
      fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    let Ψ_ang : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + β_ang (q.1 ^ 2) * α_ang q.2)
    let F_ang : ℝ × ℝ → ℝ × ℝ := fun q => Φ_pol (Ψ_ang q)
    have hΨ_ang_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ_ang :=
      contDiff_fst.prodMk (contDiff_snd.add
        ((hβ_smooth.comp (contDiff_fst.pow 2)).mul (hα_smooth.comp contDiff_snd)))
    have hF_ang_smooth : ContDiff ℝ (⊤ : ℕ∞) F_ang := hΦ_pol_smooth.comp hΨ_ang_smooth
    have hF_ang_per : ∀ r θ : ℝ, F_ang (r, θ + 2 * Real.pi) = F_ang (r, θ) := by
      intro r θ
      dsimp [F_ang, Φ_pol, Ψ_ang]
      rw [hα_per]
      have h_sh : θ + 2 * Real.pi + β_ang (r ^ 2) * α_ang θ =
          (θ + β_ang (r ^ 2) * α_ang θ) + 2 * Real.pi := by ring
      rw [h_sh, Real.cos_add_two_pi, Real.sin_add_two_pi]
    let Phi_ang : ℝ × ℝ → ℝ × ℝ := fun z =>
      if z.1 ^ 2 + z.2 ^ 2 < (3 / 8 : ℝ) ^ 2 then z else F_ang (polarRadius z, polarAngle z)
    have hPhi_ang_inner : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 / 4 → Phi_ang z = z := by
      intro z hz
      dsimp [Phi_ang]
      split_ifs with hcut
      · rfl
      · have hsq_nn : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := by positivity
        have hr_sq : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt hsq_nn
        dsimp [F_ang, Ψ_ang, Φ_pol]
        rw [hβ_zero _ (by linarith), zero_mul, add_zero]
        exact h_polar_cos_sin z
    have hPhi_ang_outer : ∀ z : ℝ × ℝ, 1 / 16 < z.1 ^ 2 + z.2 ^ 2 →
        Phi_ang z = F_ang (polarRadius z, polarAngle z) := by
      intro z hz
      dsimp [Phi_ang]
      split_ifs with hcut
      · have hlt : z.1 ^ 2 + z.2 ^ 2 < 1 / 4 := by linarith
        have hr_sq : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
        dsimp [F_ang, Ψ_ang, Φ_pol]
        rw [hβ_zero _ (by linarith), zero_mul, add_zero]
        exact (h_polar_cos_sin z).symm
      · rfl
    have hPhi_ang_smooth : ContDiff ℝ (⊤ : ℕ∞) Phi_ang := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      by_cases hlt : z₀.1 ^ 2 + z₀.2 ^ 2 < 1 / 4
      · have h_nhds : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 / 4} ∈ nhds z₀ :=
          (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
        have hev : Phi_ang =ᶠ[nhds z₀] id := by
          filter_upwards [h_nhds] with z hz using hPhi_ang_inner z hz
        exact contDiffAt_id.congr_of_eventuallyEq hev
      · have hgt : 1 / 16 < z₀.1 ^ 2 + z₀.2 ^ 2 := by linarith [not_lt.mp hlt]
        have hz₀_ne : z₀ ≠ (0, 0) := by intro h0; subst h0; norm_num at hgt
        have h_nhds : {z : ℝ × ℝ | 1 / 16 < z.1 ^ 2 + z.2 ^ 2} ∈ nhds z₀ :=
          (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mem_nhds hgt
        have hev : Phi_ang =ᶠ[nhds z₀] (fun z => F_ang (polarRadius z, polarAngle z)) := by
          filter_upwards [h_nhds] with z hz using hPhi_ang_outer z hz
        exact (h_polar_smooth F_ang hF_ang_smooth hF_ang_per z₀ hz₀_ne).congr_of_eventuallyEq hev
    have hPhi_ang_norm : ∀ z : ℝ × ℝ, (Phi_ang z).1 ^ 2 + (Phi_ang z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      intro z
      dsimp [Phi_ang]
      split_ifs with hcut
      · rfl
      · dsimp [F_ang, Φ_pol, Ψ_ang]
        have hcs : (polarRadius z * Real.cos (polarAngle z + β_ang (polarRadius z ^ 2) * α_ang (polarAngle z))) ^ 2 +
            (polarRadius z * Real.sin (polarAngle z + β_ang (polarRadius z ^ 2) * α_ang (polarAngle z))) ^ 2 =
            polarRadius z ^ 2 := by
          linear_combination polarRadius z ^ 2 *
            Real.cos_sq_add_sin_sq (polarAngle z + β_ang (polarRadius z ^ 2) * α_ang (polarAngle z))
        rw [hcs]
        exact Real.sq_sqrt (by positivity)
    have hPhi_ang_ray : ∀ r : ℝ, 3 / 4 < r → ∀ θ : ℝ,
        Phi_ang (r * Real.cos θ, r * Real.sin θ) = (r * Real.cos (σ' θ), r * Real.sin (σ' θ)) := by
      intro r hr θ
      have hr_pos : 0 < r := by linarith
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
      have hgt : 1 / 16 < (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by rw [hsq]; nlinarith
      rw [hPhi_ang_outer _ hgt, h_polar_eval_gen F_ang hF_ang_per r θ hr_pos]
      dsimp [F_ang, Φ_pol, Ψ_ang, α_ang]
      rw [hβ_one (r ^ 2) (by nlinarith)]
      ring_nf
    have hPhi_ang_inj : Function.Injective Phi_ang := by
      intro z₁ z₂ heq
      have hsq_eq : z₁.1 ^ 2 + z₁.2 ^ 2 = z₂.1 ^ 2 + z₂.2 ^ 2 := by
        rw [← hPhi_ang_norm z₁, ← hPhi_ang_norm z₂, heq]
      by_cases hlt : z₁.1 ^ 2 + z₁.2 ^ 2 < 1 / 4
      · have hlt₂ : z₂.1 ^ 2 + z₂.2 ^ 2 < 1 / 4 := by linarith
        rwa [hPhi_ang_inner z₁ hlt, hPhi_ang_inner z₂ hlt₂] at heq
      · have hge₁ : 1 / 4 ≤ z₁.1 ^ 2 + z₁.2 ^ 2 := not_lt.mp hlt
        have hgt₁ : 1 / 16 < z₁.1 ^ 2 + z₁.2 ^ 2 := by linarith
        have hgt₂ : 1 / 16 < z₂.1 ^ 2 + z₂.2 ^ 2 := by linarith
        rw [hPhi_ang_outer z₁ hgt₁, hPhi_ang_outer z₂ hgt₂] at heq
        have hr_eq : polarRadius z₁ = polarRadius z₂ := by unfold polarRadius; rw [hsq_eq]
        set r := polarRadius z₂
        have hr_pos : 0 < r := by
          dsimp [r]; unfold polarRadius; exact Real.sqrt_pos.mpr (by linarith)
        rw [hr_eq] at heq
        let b := β_ang (r ^ 2)
        have hb := hβ_mem (r ^ 2)
        let ψ_b : ℝ → ℝ := fun θ => θ + b * α_ang θ
        have hψ_mono : StrictMono ψ_b := by
          apply strictMono_of_deriv_pos
          intro θ
          have hhd : HasDerivAt ψ_b (1 + b * (deriv σ' θ - 1)) θ := by
            dsimp [ψ_b, α_ang]
            exact (hasDerivAt_id θ).add
              ((((hσ'_smooth.differentiable (by simp) θ).hasDerivAt).sub (hasDerivAt_id θ)).const_mul b)
          rw [hhd.deriv]
          dsimp [b]
          rcases eq_or_lt_of_le hb.1 with hb0 | hb_pos
          · rw [← hb0]; norm_num
          · have := mul_pos hb_pos (hσ'_pos θ)
            linarith [hb.2]
        have hcos : Real.cos (ψ_b (polarAngle z₁)) = Real.cos (ψ_b (polarAngle z₂)) :=
          mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg Prod.fst heq)
        have hsin : Real.sin (ψ_b (polarAngle z₁)) = Real.sin (ψ_b (polarAngle z₂)) :=
          mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg Prod.snd heq)
        obtain ⟨k, hk⟩ := h_cos_sin_period _ _ hcos hsin
        have hψ_shift : ψ_b (polarAngle z₂ + k * (2 * Real.pi)) = ψ_b (polarAngle z₂) + k * (2 * Real.pi) := by
          dsimp [ψ_b]
          rw [h_per_int α_ang hα_per (polarAngle z₂) k]
          ring
        rw [← hψ_shift] at hk
        have hθ_eq : polarAngle z₁ = polarAngle z₂ + k * (2 * Real.pi) := hψ_mono.injective hk
        rw [← h_polar_cos_sin z₁, ← h_polar_cos_sin z₂, hr_eq, hθ_eq,
            h_per_int Real.cos Real.cos_add_two_pi _ k,
            h_per_int Real.sin Real.sin_add_two_pi _ k]
    have hPhi_ang_imm : ∀ z : ℝ × ℝ, Function.Injective (fderiv ℝ Phi_ang z) := by
      intro z
      by_cases hlt : z.1 ^ 2 + z.2 ^ 2 < 1 / 4
      · have h_nhds : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 4} ∈ nhds z :=
          (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
        have hev : Phi_ang =ᶠ[nhds z] id := by
          filter_upwards [h_nhds] with w hw using hPhi_ang_inner w hw
        rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_id]
        intro v₁ v₂ hv; simpa using hv
      · have hge : 1 / 4 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hlt
        let r₀ := polarRadius z
        let θ₀ := polarAngle z
        have hr₀_ge : 1 / 2 ≤ r₀ := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
        have hr₀_pos : 0 < r₀ := by linarith
        have hΦ_pt : Φ_pol (r₀, θ₀) = z := h_polar_cos_sin z
        have h_comp_ev : (Phi_ang ∘ Φ_pol) =ᶠ[nhds (r₀, θ₀)] F_ang := by
          have h_open : {q : ℝ × ℝ | 1 / 4 < q.1} ∈ nhds (r₀, θ₀) :=
            (isOpen_lt continuous_const continuous_fst).mem_nhds (by dsimp; linarith)
          filter_upwards [h_open] with q hq
          have hq_pos : 0 < q.1 := by linarith
          have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
            linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
          have hgt : 1 / 16 < (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 := by
            rw [hsq]; nlinarith
          dsimp [Function.comp, Φ_pol]
          rw [hPhi_ang_outer _ hgt]
          exact h_polar_eval_gen F_ang hF_ang_per q.1 q.2 hq_pos
        have h_fd_eq : (fderiv ℝ Phi_ang z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) =
            (fderiv ℝ Φ_pol (Ψ_ang (r₀, θ₀))).comp (fderiv ℝ Ψ_ang (r₀, θ₀)) := by
          have hc1 : fderiv ℝ (Phi_ang ∘ Φ_pol) (r₀, θ₀) =
              (fderiv ℝ Phi_ang z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) := by
            rw [← hΦ_pt]
            exact fderiv_comp (r₀, θ₀)
              (by rw [hΦ_pt]; exact hPhi_ang_smooth.differentiable (by simp) z)
              (hΦ_pol_smooth.differentiable (by simp) _)
          have hc2 : fderiv ℝ F_ang (r₀, θ₀) =
              (fderiv ℝ Φ_pol (Ψ_ang (r₀, θ₀))).comp (fderiv ℝ Ψ_ang (r₀, θ₀)) :=
            fderiv_comp (r₀, θ₀) (hΦ_pol_smooth.differentiable (by simp) _)
              (hΨ_ang_smooth.differentiable (by simp) _)
          rw [← hc1, ← hc2]
          exact Filter.EventuallyEq.fderiv_eq h_comp_ev
        have hΨ_inj : Function.Injective (fderiv ℝ Ψ_ang (r₀, θ₀)) := by
          intro w₁ w₂ hw
          have hsub : fderiv ℝ Ψ_ang (r₀, θ₀) (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
          set u := w₁ - w₂
          have hΨ_diff : DifferentiableAt ℝ Ψ_ang (r₀, θ₀) := hΨ_ang_smooth.differentiable (by simp) _
          have hfst_u : (fderiv ℝ Ψ_ang (r₀, θ₀) u).1 = u.1 := by
            have hc := hasFDerivAt_fst.comp (r₀, θ₀) hΨ_diff.hasFDerivAt
            have hid : HasFDerivAt (fun q : ℝ × ℝ => (Ψ_ang q).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) :=
              hasFDerivAt_fst
            simpa using ContinuousLinearMap.ext_iff.mp (hc.unique hid) u
          rw [hsub] at hfst_u
          have hu1 : u.1 = 0 := hfst_u.symm
          have hu_eq : u = u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [hu1]
          have h_dir : HasDerivAt (fun s => (Ψ_ang (r₀, s)).2)
              ((fderiv ℝ Ψ_ang (r₀, θ₀) (0, 1)).2) θ₀ :=
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt θ₀
              (hΨ_diff.hasFDerivAt.comp_hasDerivAt θ₀ ((hasDerivAt_const θ₀ r₀).prodMk (hasDerivAt_id θ₀)))
          have h_dir_val : HasDerivAt (fun s => (Ψ_ang (r₀, s)).2)
              (1 + β_ang (r₀ ^ 2) * (deriv σ' θ₀ - 1)) θ₀ := by
            dsimp [Ψ_ang, α_ang]
            exact (hasDerivAt_id θ₀).add
              ((((hσ'_smooth.differentiable (by simp) θ₀).hasDerivAt).sub (hasDerivAt_id θ₀)).const_mul _)
          have h_d_pos : 0 < (fderiv ℝ Ψ_ang (r₀, θ₀) (0, 1)).2 := by
            rw [h_dir.unique h_dir_val]
            have hb := hβ_mem (r₀ ^ 2)
            rcases eq_or_lt_of_le hb.1 with hb0 | hb_pos
            · rw [← hb0]; norm_num
            · have := mul_pos hb_pos (hσ'_pos θ₀)
              linarith [hb.2]
          have hsnd0 : u.2 * (fderiv ℝ Ψ_ang (r₀, θ₀) (0, 1)).2 = 0 := by
            have := congrArg Prod.snd hsub
            rw [hu_eq, map_smul] at this
            simpa using this
          have hu2 : u.2 = 0 := (mul_eq_zero.mp hsnd0).resolve_right (ne_of_gt h_d_pos)
          exact sub_eq_zero.mp (Prod.ext hu1 hu2)
        have hF_inj : Function.Injective ((fderiv ℝ Φ_pol (Ψ_ang (r₀, θ₀))).comp (fderiv ℝ Ψ_ang (r₀, θ₀))) :=
          (hΦ_pol_bij r₀ _ hr₀_pos).injective.comp hΨ_inj
        intro v₁ v₂ hv
        obtain ⟨w₁, rfl⟩ := (hΦ_pol_bij r₀ θ₀ hr₀_pos).surjective v₁
        obtain ⟨w₂, rfl⟩ := (hΦ_pol_bij r₀ θ₀ hr₀_pos).surjective v₂
        have hw : (fderiv ℝ Phi_ang z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) w₁ =
                  (fderiv ℝ Phi_ang z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) w₂ := by simpa using hv
        rw [h_fd_eq] at hw
        rw [hF_inj hw]
    refine ⟨D₀' ∘ Phi_ang, hD₀_smooth.comp hPhi_ang_smooth, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy heq
      have hx' : Phi_ang x ∈ disk2 := by dsimp [disk2]; rw [hPhi_ang_norm]; exact hx
      have hy' : Phi_ang y ∈ disk2 := by dsimp [disk2]; rw [hPhi_ang_norm]; exact hy
      exact hPhi_ang_inj (hD₀_inj hx' hy' heq)
    · intro p hp
      have hp' : Phi_ang p ∈ disk2 := by dsimp [disk2]; rw [hPhi_ang_norm]; exact hp
      rw [fderiv_comp p (hD₀_smooth.differentiable (by simp) _) (hPhi_ang_smooth.differentiable (by simp) _)]
      exact (hD₀_imm _ hp').comp (hPhi_ang_imm p)
    · intro p hp
      apply hD₀_pos
      dsimp [openDisk2] at hp ⊢
      rw [hPhi_ang_norm]; exact hp
    · intro θ
      dsimp [Function.comp]
      have hr := hPhi_ang_ray 1 (by norm_num) θ
      simp only [one_mul] at hr
      rw [hr, hD₀_bdry]
    · intro θ
      have hev : (fun s : ℝ => ((D₀' ∘ Phi_ang) ((1 - s) * Real.cos θ, (1 - s) * Real.sin θ)).2) =ᶠ[nhds 0]
          (fun s : ℝ => (D₀' ((1 - s) * Real.cos (σ' θ), (1 - s) * Real.sin (σ' θ))).2) := by
        have h_open : Set.Ioo (-1 / 4 : ℝ) (1 / 4) ∈ nhds (0 : ℝ) :=
          isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
        filter_upwards [h_open] with s hs
        dsimp [Function.comp]
        rw [hPhi_ang_ray (1 - s) (by linarith [hs.2]) θ]
      rw [Filter.EventuallyEq.deriv_eq hev]
      exact hD₀_slope (σ' θ)
  obtain ⟨D₁, hD₁_smooth, hD₁_inj, hD₁_imm, hD₁_pos, hD₁_bdry, hD₁_slope⟩ := h_s3
  clear hD₀_smooth hD₀_inj hD₀_imm hD₀_pos hD₀_zero hD₀_bdry hD₀_slope hσ'_smooth hσ'_per hσ'_pos D₀' σ'
  
  have h_s4 : ∃ (D₂ : ℝ × ℝ → R3 × ℝ) (γ : ℝ × ℝ → R3) (δ₁ : ℝ),
      0 < δ₁ ∧ δ₁ < 1 / 4 ∧
      ContDiff ℝ (⊤ : ℕ∞) D₂ ∧
      Set.InjOn D₂ disk2 ∧
      (∀ p ∈ disk2, Function.Injective (fderiv ℝ D₂ p)) ∧
      (∀ p ∈ openDisk2 1, 0 < (D₂ p).2) ∧
      ContDiff ℝ (⊤ : ℕ∞) γ ∧
      (∀ u θ : ℝ, γ (u, θ + 2 * Real.pi) = γ (u, θ)) ∧
      (∀ θ : ℝ, γ (0, θ) = K.curve θ) ∧
      (∀ u ∈ Set.Ico (0 : ℝ) δ₁, Set.InjOn (fun θ => γ (u, θ)) (Set.Ico 0 (2 * Real.pi))) ∧
      (∀ u ∈ Set.Ico (0 : ℝ) δ₁, ∀ θ : ℝ, deriv (fun s => γ (u, s)) θ ≠ 0) ∧
      (∀ t ∈ Set.Ioo (-δ₁) δ₁, ∀ θ : ℝ,
        D₂ ((1 - t) * Real.cos θ, (1 - t) * Real.sin θ) = (γ (t, θ), t)) := by
    let h_rad : ℝ × ℝ → ℝ := fun q => (D₁ ((1 - q.1) * Real.cos q.2, (1 - q.1) * Real.sin q.2)).2
    have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h_rad :=
      hD₁_smooth.snd.comp
        (((contDiff_const.sub contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
         ((contDiff_const.sub contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)))
    have hh_per : ∀ s θ : ℝ, h_rad (s, θ + 2 * Real.pi) = h_rad (s, θ) := by
      intro s θ; dsimp [h_rad]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hh_zero : ∀ θ : ℝ, h_rad (0, θ) = 0 := by
      intro θ; dsimp [h_rad]; simp [hD₁_bdry]
    let g_rad : ℝ × ℝ → ℝ := fun q => fderiv ℝ h_rad q (1, 0)
    have hg_cont : Continuous g_rad :=
      (hh_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have hh_s_hd : ∀ s θ : ℝ, HasDerivAt (fun u => h_rad (u, θ)) (g_rad (s, θ)) s := by
      intro s θ
      exact (hh_smooth.differentiable (by simp) (s, θ)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s θ))
    have hg_per : ∀ s θ : ℝ, g_rad (s, θ + 2 * Real.pi) = g_rad (s, θ) := by
      intro s θ
      rw [← (hh_s_hd s (θ + 2 * Real.pi)).deriv, ← (hh_s_hd s θ).deriv]
      congr 1; ext u; exact hh_per u θ
    have hg_zero_ge8 : ∀ θ : ℝ, 8 ≤ g_rad (0, θ) := by
      intro θ
      rw [← (hh_s_hd 0 θ).deriv]
      exact hD₁_slope θ
    have hδs_ex : ∃ δ_s : ℝ, 0 < δ_s ∧ δ_s ≤ 1 / 8 ∧
        ∀ s ∈ Set.Icc (-δ_s) δ_s, ∀ θ : ℝ, 4 ≤ g_rad (s, θ) := by
      let Q : Set (ℝ × ℝ) := Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc 0 (2 * Real.pi)
      have hQ_uc : UniformContinuousOn g_rad Q :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hQ_uc
      obtain ⟨δ₀, hδ₀_pos, hδ₀_uc⟩ := hQ_uc 4 (by norm_num)
      let δ_s : ℝ := min (δ₀ / 2) (1 / 8)
      have hδs_pos : 0 < δ_s := lt_min (half_pos hδ₀_pos) (by norm_num)
      refine ⟨δ_s, hδs_pos, min_le_right _ _, ?_⟩
      intro s hs θ
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ_r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθr_mem : θ_r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp [θ_r]
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) (le_of_lt h2pi_pos)
        have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2pi_pos
        rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hs_mem : s ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
        ⟨by linarith [hs.1, min_le_right (δ₀ / 2) (1 / 8 : ℝ)],
         by linarith [hs.2, min_le_right (δ₀ / 2) (1 / 8 : ℝ)]⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
      have hdist : dist (s, θ_r) (0, θ_r) < δ₀ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
        have habs : |s| ≤ δ_s := abs_le.mpr hs
        have hlt : δ_s < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
        exact max_lt (lt_of_le_of_lt habs hlt) hδ₀_pos
      have hdiff := hδ₀_uc (s, θ_r) ⟨hs_mem, hθr_mem⟩ (0, θ_r) ⟨h0_mem, hθr_mem⟩ hdist
      rw [Real.dist_eq] at hdiff
      have hg_eq : g_rad (s, θ) = g_rad (s, θ_r) := by
        have : θ = θ_r + (k : ℝ) * (2 * Real.pi) := by dsimp [θ_r]; ring
        rw [this]; exact h_per_int (fun u => g_rad (s, u)) (hg_per s) θ_r k
      rw [hg_eq]
      linarith [hg_zero_ge8 θ_r, (abs_lt.mp hdiff).1]
    obtain ⟨δ_s, hδs_pos, hδs_le, hg_ge4⟩ := hδs_ex
    have hh_mono : ∀ θ : ℝ, StrictMonoOn (fun s => h_rad (s, θ)) (Set.Icc (-δ_s) δ_s) := by
      intro θ
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun s _ => (hh_s_hd s θ).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro s hs
      rw [(hh_s_hd s θ).deriv]
      have := hg_ge4 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩ θ
      linarith
    have hh_sub4_mono : ∀ θ : ℝ, MonotoneOn (fun s => h_rad (s, θ) - 4 * s) (Set.Icc (-δ_s) δ_s) := by
      intro θ
      have hhd : ∀ s : ℝ, HasDerivAt (fun u => h_rad (u, θ) - 4 * u) (g_rad (s, θ) - 4) s :=
        fun s => (hh_s_hd s θ).sub (((hasDerivAt_id s).const_mul 4).congr_deriv (mul_one 4))
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s _ => (hhd s).continuousAt.continuousWithinAt)
        (fun s _ => (hhd s).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro s hs
      rw [(hhd s).deriv]
      linarith [hg_ge4 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩ θ]
    have hσ_rad_ex : ∀ t ∈ Set.Ioo (-4 * δ_s) (4 * δ_s), ∀ θ : ℝ,
        ∃ s ∈ Set.Ioo (-δ_s) δ_s, h_rad (s, θ) = t := by
      intro t ht θ
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ_s) δ_s := ⟨by linarith, by linarith⟩
      have hlo_mem : -δ_s ∈ Set.Icc (-δ_s) δ_s := ⟨le_rfl, by linarith⟩
      have hhi_mem : δ_s ∈ Set.Icc (-δ_s) δ_s := ⟨by linarith, le_rfl⟩
      have hlo_le : h_rad (-δ_s, θ) ≤ -4 * δ_s := by
        have := hh_sub4_mono θ hlo_mem h0_mem (by linarith)
        dsimp at this; rw [hh_zero] at this; linarith
      have hhi_ge : 4 * δ_s ≤ h_rad (δ_s, θ) := by
        have := hh_sub4_mono θ h0_mem hhi_mem (by linarith)
        dsimp at this; rw [hh_zero] at this; linarith
      have ht_mem_Icc : t ∈ Set.Icc (h_rad (-δ_s, θ)) (h_rad (δ_s, θ)) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (by linarith : -δ_s ≤ δ_s)
        (fun u _ => (hh_s_hd u θ).continuousAt.continuousWithinAt) ht_mem_Icc
      dsimp at hs_eq
      have hs_ne_lo : s ≠ -δ_s := by intro rfl; linarith [ht.1]
      have hs_ne_hi : s ≠ δ_s := by intro rfl; linarith [ht.2]
      exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 hs_ne_lo.symm, lt_of_le_of_ne hs_mem.2 hs_ne_hi⟩, hs_eq⟩
    let σ_rad : ℝ × ℝ → ℝ := fun q =>
      if hq : q.1 ∈ Set.Ioo (-4 * δ_s) (4 * δ_s) then Classical.choose (hσ_rad_ex q.1 hq q.2) else 0
    have hσ_rad_spec : ∀ t ∈ Set.Ioo (-4 * δ_s) (4 * δ_s), ∀ θ : ℝ,
        σ_rad (t, θ) ∈ Set.Ioo (-δ_s) δ_s ∧ h_rad (σ_rad (t, θ), θ) = t := by
      intro t ht θ
      dsimp [σ_rad]; simp only [ht, ↓reduceDIte]
      exact Classical.choose_spec (hσ_rad_ex t ht θ)
    have hσ_rad_unique : ∀ t ∈ Set.Ioo (-4 * δ_s) (4 * δ_s), ∀ θ s : ℝ,
        s ∈ Set.Ioo (-δ_s) δ_s → h_rad (s, θ) = t → s = σ_rad (t, θ) := by
      intro t ht θ s hs heq
      obtain ⟨hmem, hval⟩ := hσ_rad_spec t ht θ
      exact (hh_mono θ).injOn ⟨le_of_lt hs.1, le_of_lt hs.2⟩ ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
        (heq.trans hval.symm)
    have hσ_rad_zero : ∀ θ : ℝ, σ_rad (0, θ) = 0 := by
      intro θ
      exact (hσ_rad_unique 0 ⟨by linarith, by linarith⟩ θ 0 ⟨by linarith, by linarith⟩ (hh_zero θ)).symm
    have hσ_rad_per : ∀ t ∈ Set.Ioo (-4 * δ_s) (4 * δ_s), ∀ θ : ℝ,
        σ_rad (t, θ + 2 * Real.pi) = σ_rad (t, θ) := by
      intro t ht θ
      obtain ⟨hmem, hval⟩ := hσ_rad_spec t ht θ
      exact (hσ_rad_unique t ht (θ + 2 * Real.pi) (σ_rad (t, θ)) hmem (by rw [hh_per, hval])).symm
    have hσ_rad_pos_le : ∀ t ∈ Set.Ioo (0 : ℝ) (4 * δ_s), ∀ θ : ℝ,
        0 < σ_rad (t, θ) ∧ σ_rad (t, θ) ≤ t / 4 := by
      intro t ht θ
      obtain ⟨hmem, hval⟩ := hσ_rad_spec t ⟨by linarith [ht.1], ht.2⟩ θ
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (-δ_s) δ_s := ⟨by linarith, by linarith⟩
      have hs_Icc : σ_rad (t, θ) ∈ Set.Icc (-δ_s) δ_s := ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
      have hs_pos : 0 < σ_rad (t, θ) := by
        by_contra hle
        have := (hh_mono θ).monotoneOn hs_Icc h0_Icc (not_lt.mp hle)
        rw [hval, hh_zero] at this; linarith [ht.1]
      have h_sub := hh_sub4_mono θ h0_Icc hs_Icc (le_of_lt hs_pos)
      dsimp at h_sub; rw [hh_zero, hval] at h_sub
      exact ⟨hs_pos, by linarith⟩
    
    let Ψ_ift : ℝ × ℝ → ℝ × ℝ := fun q => (h_rad q, q.2)
    have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ_ift := hh_smooth.prodMk contDiff_snd
    have hσ_rad_smooth : ∀ t₀ ∈ Set.Ioo (-4 * δ_s) (4 * δ_s), ∀ θ₀ : ℝ,
        ContDiffAt ℝ (⊤ : ℕ∞) σ_rad (t₀, θ₀) := by
      intro t₀ ht₀ θ₀
      obtain ⟨hs₀_mem, hs₀_val⟩ := hσ_rad_spec t₀ ht₀ θ₀
      set s₀ := σ_rad (t₀, θ₀)
      let a := fderiv ℝ h_rad (s₀, θ₀) (1, 0)
      let b := fderiv ℝ h_rad (s₀, θ₀) (0, 1)
      have ha_ge4 : 4 ≤ a := hg_ge4 s₀ ⟨le_of_lt hs₀_mem.1, le_of_lt hs₀_mem.2⟩ θ₀
      have ha_ne : a ≠ 0 := ne_of_gt (by linarith)
      let L_fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)
      let L_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)
      let e_ift : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        ContinuousLinearEquiv.equivOfInverse L_fwd L_inv
          (fun w => by ext <;> simp [L_fwd, L_inv] <;> field_simp [ha_ne] <;> ring)
          (fun v => by ext <;> simp [L_fwd, L_inv] <;> field_simp [ha_ne] <;> ring)
      have hΨ_fd : HasFDerivAt Ψ_ift (e_ift : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s₀, θ₀) := by
        have hh_fd : HasFDerivAt h_rad
            (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (s₀, θ₀) := by
          refine ((hh_smooth.differentiable (by simp) (s₀, θ₀)).hasFDerivAt).congr_fderiv ?_
          refine ContinuousLinearMap.ext fun w => ?_
          have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          conv_lhs => rw [hw]
          rw [map_add, map_smul, map_smul]
          simp [a, b]; ring
        exact hh_fd.prodMk hasFDerivAt_snd
      let ψ := (hΨ_smooth.contDiffAt (x := (s₀, θ₀))).toOpenPartialHomeomorph Ψ_ift hΨ_fd (by simp)
      have hψ_coe : (ψ : ℝ × ℝ → ℝ × ℝ) = Ψ_ift :=
        ContDiffAt.toOpenPartialHomeomorph_coe hΨ_smooth.contDiffAt hΨ_fd (by simp)
      have hq₀_src : (s₀, θ₀) ∈ ψ.source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source hΨ_smooth.contDiffAt hΨ_fd (by simp)
      let V_src := ψ.source ∩ (Set.Ioo (-δ_s) δ_s ×ˢ Set.univ)
      have hV_open : IsOpen V_src := ψ.open_source.inter (isOpen_Ioo.prod isOpen_univ)
      have hq₀_V : (s₀, θ₀) ∈ V_src := ⟨hq₀_src, hs₀_mem, trivial⟩
      let W_tgt := ψ '' V_src
      have hW_open : IsOpen W_tgt := ψ.isOpen_image_of_subset_source hV_open Set.inter_subset_left
      have hp₀_W : (t₀, θ₀) ∈ W_tgt := by
        refine ⟨(s₀, θ₀), hq₀_V, ?_⟩
        rw [hψ_coe]; dsimp [Ψ_ift]; rw [hs₀_val]
      have h_nhds : W_tgt ∩ (Set.Ioo (-4 * δ_s) (4 * δ_s) ×ˢ Set.univ) ∈ nhds (t₀, θ₀) :=
        Filter.inter_mem (hW_open.mem_nhds hp₀_W)
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)
      have hev : σ_rad =ᶠ[nhds (t₀, θ₀)] (fun p => (ψ.symm p).1) := by
        filter_upwards [h_nhds] with p ⟨hpW, hpI⟩
        rcases hpW with ⟨q, ⟨hq_src, hq_s, _⟩, hq_eq⟩
        have hsymm : ψ.symm p = q := by rw [← hq_eq]; exact ψ.left_inv hq_src
        rw [hψ_coe] at hq_eq
        dsimp [Ψ_ift] at hq_eq
        have hθ_eq : q.2 = p.2 := by simpa using congrArg Prod.snd hq_eq
        have ht_eq : h_rad (q.1, p.2) = p.1 := by
          rw [← hθ_eq]
          simpa using congrArg Prod.fst hq_eq
        have hs_eq : q.1 = σ_rad (p.1, p.2) := hσ_rad_unique p.1 hpI.1 p.2 q.1 hq_s ht_eq
        rw [hsymm, hs_eq]
      have hp₀_tgt : (t₀, θ₀) ∈ ψ.target := by
        have : ψ (s₀, θ₀) = (t₀, θ₀) := by rw [hψ_coe]; dsimp [Ψ_ift]; rw [hs₀_val]
        rw [← this]; exact ψ.map_source hq₀_src
      have hsymm_q₀ : ψ.symm (t₀, θ₀) = (s₀, θ₀) := by
        have : ψ (s₀, θ₀) = (t₀, θ₀) := by rw [hψ_coe]; dsimp [Ψ_ift]; rw [hs₀_val]
        rw [← this]; exact ψ.left_inv hq₀_src
      have hψ_symm_cd : ContDiffAt ℝ (⊤ : ℕ∞) ψ.symm (t₀, θ₀) := by
        refine ψ.contDiffAt_symm (f₀' := e_ift) hp₀_tgt ?_ ?_
        · rw [hψ_coe, hsymm_q₀]; exact hΨ_fd
        · rw [hψ_coe]; exact hΨ_smooth.contDiffAt
      exact (contDiffAt_fst.comp (t₀, θ₀) hψ_symm_cd).congr_of_eventuallyEq hev
    have hσ_rad_deriv_pos : ∀ t ∈ Set.Ioo (-4 * δ_s) (4 * δ_s), ∀ θ : ℝ,
        0 < deriv (fun u => σ_rad (u, θ)) t := by
      intro t ht θ
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => σ_rad (u, θ)) t :=
        (hσ_rad_smooth t ht θ).comp t (contDiffAt_id.prodMk contDiffAt_const)
      have hhd_σ : HasDerivAt (fun u => σ_rad (u, θ)) (deriv (fun u => σ_rad (u, θ)) t) t :=
        (hcd.differentiableAt (by simp)).hasDerivAt
      have hcomp_hd : HasDerivAt (fun u => h_rad (σ_rad (u, θ), θ))
          (g_rad (σ_rad (t, θ), θ) * deriv (fun u => σ_rad (u, θ)) t) t := by
        have hin : HasDerivAt (fun u => (σ_rad (u, θ), θ)) (deriv (fun u => σ_rad (u, θ)) t, 0) t :=
          hhd_σ.prodMk (hasDerivAt_const t θ)
        have hout := (hh_smooth.differentiable (by simp) (σ_rad (t, θ), θ)).hasFDerivAt.comp_hasDerivAt t hin
        refine hout.congr_deriv ?_
        have hw : (deriv (fun u => σ_rad (u, θ)) t, (0 : ℝ)) =
            deriv (fun u => σ_rad (u, θ)) t • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        rw [hw, map_smul]; dsimp [g_rad]; ring
      have hev_id : (fun u => h_rad (σ_rad (u, θ), θ)) =ᶠ[nhds t] id := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using (hσ_rad_spec u hu θ).2
      have hmul1 : g_rad (σ_rad (t, θ), θ) * deriv (fun u => σ_rad (u, θ)) t = 1 :=
        (hcomp_hd.congr_of_eventuallyEq hev_id.symm).unique (hasDerivAt_id t)
      obtain ⟨hmem, _⟩ := hσ_rad_spec t ht θ
      have hg4 := hg_ge4 (σ_rad (t, θ)) ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩ θ
      nlinarith
    
    let δ₁ : ℝ := min δ_s (1 / 12) / 2
    have hδ₁_pos : 0 < δ₁ := half_pos (lt_min hδs_pos (by norm_num))
    have hδ₁_le_24 : δ₁ ≤ 1 / 24 := by
      dsimp [δ₁]; have : min δ_s (1 / 12) ≤ 1 / 12 := min_le_right _ _; linarith
    have hδ₁_lt_4 : δ₁ < 1 / 4 := by linarith
    have h72_lt_4δs : (7 / 2 : ℝ) * δ₁ < 4 * δ_s := by
      dsimp [δ₁]; have : min δ_s (1 / 12) ≤ δ_s := min_le_left _ _; linarith
    let χ_wide : ℝ → ℝ := fun u =>
      Real.smoothTransition ((u + (7 / 2) * δ₁) / δ₁) *
      (1 - Real.smoothTransition ((u - (5 / 2) * δ₁) / δ₁))
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_wide :=
      (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const δ₁)).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).div_const δ₁)))
    have hχ_clamp : ∀ u : ℝ, χ_wide u * u ∈ Set.Ioo (-4 * δ_s) (4 * δ_s) := by
      intro u
      by_cases hlo : u ≤ -(7 / 2) * δ₁
      · have h0 : Real.smoothTransition ((u + (7 / 2) * δ₁) / δ₁) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ₁_pos))
        dsimp [χ_wide]; rw [h0, zero_mul, zero_mul]
        exact ⟨by linarith, by linarith⟩
      · by_cases hhi : (7 / 2) * δ₁ ≤ u
        · have h1 : Real.smoothTransition ((u - (5 / 2) * δ₁) / δ₁) = 1 :=
            Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ₁_pos).mpr (by linarith))
          dsimp [χ_wide]; rw [h1, sub_self, mul_zero, zero_mul]
          exact ⟨by linarith, by linarith⟩
        · have hc_nn : 0 ≤ χ_wide u :=
            mul_nonneg (Real.smoothTransition.nonneg _)
              (sub_nonneg.mpr (Real.smoothTransition.le_one _))
          have hc_le1 : χ_wide u ≤ 1 := by
            have h1 := Real.smoothTransition.le_one ((u + (7 / 2) * δ₁) / δ₁)
            have h2 := Real.smoothTransition.nonneg ((u - (5 / 2) * δ₁) / δ₁)
            have h3 := Real.smoothTransition.le_one ((u - (5 / 2) * δ₁) / δ₁)
            dsimp [χ_wide]; nlinarith
          have habs : |χ_wide u * u| < 4 * δ_s := by
            rw [abs_mul, abs_of_nonneg hc_nn]
            have hu_abs : |u| < (7 / 2) * δ₁ := abs_lt.mpr ⟨by linarith [not_le.mp hlo], not_le.mp hhi⟩
            nlinarith [abs_nonneg u]
          rcases abs_lt.mp habs with ⟨hab1, hab2⟩
          exact ⟨by linarith, hab2⟩
    have hχ_one : ∀ u ∈ Set.Icc (-(5 / 2) * δ₁) ((5 / 2) * δ₁), χ_wide u = 1 := by
      intro u hu
      have h1 : Real.smoothTransition ((u + (7 / 2) * δ₁) / δ₁) = 1 :=
        Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ₁_pos).mpr (by linarith [hu.1]))
      have h0 : Real.smoothTransition ((u - (5 / 2) * δ₁) / δ₁) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (le_of_lt hδ₁_pos))
      dsimp [χ_wide]; rw [h1, h0]; ring
    let σ_tilde : ℝ × ℝ → ℝ := fun q => σ_rad (χ_wide q.1 * q.1, q.2)
    have hσ_tilde_smooth : ContDiff ℝ (⊤ : ℕ∞) σ_tilde := by
      rw [contDiff_iff_contDiffAt]
      intro q₀
      exact (hσ_rad_smooth _ (hχ_clamp q₀.1) q₀.2).comp q₀
        (((hχ_smooth.comp contDiff_fst).mul contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
    have hσ_tilde_per : ∀ u θ : ℝ, σ_tilde (u, θ + 2 * Real.pi) = σ_tilde (u, θ) :=
      fun u θ => hσ_rad_per (χ_wide u * u) (hχ_clamp u) θ
    have hσ_tilde_eq : ∀ u ∈ Set.Icc (-(5 / 2) * δ₁) ((5 / 2) * δ₁), ∀ θ : ℝ,
        σ_tilde (u, θ) = σ_rad (u, θ) := by
      intro u hu θ; dsimp [σ_tilde]; rw [hχ_one u hu, one_mul]
    let γ : ℝ × ℝ → R3 := fun q =>
      (D₁ ((1 - σ_tilde q) * Real.cos q.2, (1 - σ_tilde q) * Real.sin q.2)).1
    have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ :=
      hD₁_smooth.fst.comp
        (((contDiff_const.sub hσ_tilde_smooth).mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
         ((contDiff_const.sub hσ_tilde_smooth).mul (Real.contDiff_sin.comp contDiff_snd)))
    have hγ_per : ∀ u θ : ℝ, γ (u, θ + 2 * Real.pi) = γ (u, θ) := by
      intro u θ; dsimp [γ]; rw [hσ_tilde_per, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hγ_zero : ∀ θ : ℝ, γ (0, θ) = K.curve θ := by
      intro θ
      dsimp [γ]
      rw [hσ_tilde_eq 0 ⟨by linarith, by linarith⟩ θ, hσ_rad_zero]
      simp [hD₁_bdry]
    let τ_rad : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ₁) / δ₁)
    have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_rad :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ₁)
    have hτ_mono : Monotone τ_rad :=
      Real.smoothTransition.monotone.comp fun a b hab =>
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ₁_pos)
    have hτ_zero : ∀ t : ℝ, t ≤ δ₁ → τ_rad t = 0 :=
      fun t ht => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ₁_pos))
    have hτ_one : ∀ t : ℝ, 2 * δ₁ ≤ t → τ_rad t = 1 :=
      fun t ht => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ₁_pos).mpr (by linarith))
    let S_rad : ℝ × ℝ → ℝ := fun q => τ_rad q.1 * q.1 + (1 - τ_rad q.1) * σ_tilde q
    have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S_rad :=
      ((hτ_smooth.comp contDiff_fst).mul contDiff_fst).add
        ((contDiff_const.sub (hτ_smooth.comp contDiff_fst)).mul hσ_tilde_smooth)
    have hS_per : ∀ t θ : ℝ, S_rad (t, θ + 2 * Real.pi) = S_rad (t, θ) := by
      intro t θ; dsimp [S_rad]; rw [hσ_tilde_per]
    have hS_ge_2δ₁ : ∀ t θ : ℝ, 2 * δ₁ ≤ t → S_rad (t, θ) = t := by
      intro t θ ht; dsimp [S_rad]; rw [hτ_one t ht]; ring
    have hS_collar : ∀ t ∈ Set.Icc (-2 * δ₁) δ₁, ∀ θ : ℝ, S_rad (t, θ) = σ_rad (t, θ) := by
      intro t ht θ
      dsimp [S_rad]
      rw [hτ_zero t ht.2, hσ_tilde_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩ θ]
      ring
    have hS_zero : ∀ θ : ℝ, S_rad (0, θ) = 0 := by
      intro θ; rw [hS_collar 0 ⟨by linarith, by linarith⟩ θ, hσ_rad_zero]
    have hS_deriv_pos : ∀ θ t : ℝ, -2 * δ₁ < t → 0 < deriv (fun u => S_rad (u, θ)) t := by
      intro θ t ht
      have hτ_hd : HasDerivAt τ_rad (deriv τ_rad t) t :=
        (hτ_smooth.differentiable (by simp) t).hasDerivAt
      have hσt_smooth_1d : ContDiff ℝ (⊤ : ℕ∞) (fun u => σ_tilde (u, θ)) :=
        hσ_tilde_smooth.comp (contDiff_id.prodMk contDiff_const)
      have hσt_hd : HasDerivAt (fun u => σ_tilde (u, θ))
          (deriv (fun u => σ_tilde (u, θ)) t) t :=
        (hσt_smooth_1d.differentiable (by simp) t).hasDerivAt
      have hS_hd : HasDerivAt (fun u => S_rad (u, θ))
          (τ_rad t + (1 - τ_rad t) * deriv (fun u => σ_tilde (u, θ)) t +
           deriv τ_rad t * (t - σ_tilde (t, θ))) t := by
        have h1 := hτ_hd.mul (hasDerivAt_id t)
        have h2 := ((hasDerivAt_const t (1 : ℝ)).sub hτ_hd).mul hσt_hd
        exact (h1.add h2).congr_deriv (by dsimp; ring)
      rw [hS_hd.deriv]
      have h_term3 : 0 ≤ deriv τ_rad t * (t - σ_tilde (t, θ)) := by
        by_cases hlt1 : t < δ₁
        · have hev0 : τ_rad =ᶠ[nhds t] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt1] with u hu
            exact hτ_zero u (le_of_lt hu)
          rw [Filter.EventuallyEq.deriv_eq hev0, deriv_const, zero_mul]
        · by_cases hgt2 : 2 * δ₁ < t
          · have hev1 : τ_rad =ᶠ[nhds t] fun _ => 1 := by
              filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt2] with u hu
              exact hτ_one u (le_of_lt hu)
            rw [Filter.EventuallyEq.deriv_eq hev1, deriv_const, zero_mul]
          · have ht_mem : t ∈ Set.Icc δ₁ (2 * δ₁) := ⟨not_lt.mp hlt1, not_lt.mp hgt2⟩
            rw [hσ_tilde_eq t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ θ]
            have hle := (hσ_rad_pos_le t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ θ).2
            exact mul_nonneg hτ_mono.deriv_nonneg (by linarith [ht_mem.1])
      have h_term12 : 0 < τ_rad t + (1 - τ_rad t) * deriv (fun u => σ_tilde (u, θ)) t := by
        by_cases hge2 : 2 * δ₁ ≤ t
        · rw [hτ_one t hge2]; ring_nf; norm_num
        · have ht_lt2 : t < 2 * δ₁ := not_le.mp hge2
          have hev_eq : (fun u => σ_tilde (u, θ)) =ᶠ[nhds t] (fun u => σ_rad (u, θ)) := by
            have h_open : Set.Ioo (-(5 / 2) * δ₁) ((5 / 2) * δ₁) ∈ nhds t :=
              isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
            filter_upwards [h_open] with u hu using hσ_tilde_eq u ⟨le_of_lt hu.1, le_of_lt hu.2⟩ θ
          rw [Filter.EventuallyEq.deriv_eq hev_eq]
          have hd_pos := hσ_rad_deriv_pos t ⟨by linarith, by linarith⟩ θ
          have hτ0 : 0 ≤ τ_rad t := Real.smoothTransition.nonneg _
          have hτ1 : τ_rad t ≤ 1 := Real.smoothTransition.le_one _
          rcases eq_or_lt_of_le hτ1 with h1 | hlt1
          · rw [h1]; linarith
          · nlinarith
      linarith
    have hS_mono : ∀ θ : ℝ, StrictMonoOn (fun u => S_rad (u, θ)) (Set.Ici (-δ₁)) := by
      intro θ
      have hS_1d_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun u => S_rad (u, θ)) :=
        hS_smooth.comp (contDiff_id.prodMk contDiff_const)
      refine strictMonoOn_of_deriv_pos (convex_Ici _) hS_1d_smooth.continuous.continuousOn ?_
      intro u hu
      have hu' : -δ₁ ≤ u := interior_subset hu
      exact hS_deriv_pos θ u (by linarith)
    
    let Ψ_rad : ℝ × ℝ → ℝ × ℝ := fun q => (1 - S_rad (1 - q.1, q.2), q.2)
    let F_rad : ℝ × ℝ → ℝ × ℝ := fun q => Φ_pol (Ψ_rad q)
    have hΨ_rad_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ_rad :=
      (contDiff_const.sub (hS_smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))).prodMk
        contDiff_snd
    have hF_rad_smooth : ContDiff ℝ (⊤ : ℕ∞) F_rad := hΦ_pol_smooth.comp hΨ_rad_smooth
    have hF_rad_per : ∀ r θ : ℝ, F_rad (r, θ + 2 * Real.pi) = F_rad (r, θ) := by
      intro r θ
      dsimp [F_rad, Φ_pol, Ψ_rad]
      rw [hS_per, Real.cos_add_two_pi, Real.sin_add_two_pi]
    let Φ_rad : ℝ × ℝ → ℝ × ℝ := fun z =>
      if z.1 ^ 2 + z.2 ^ 2 < (1 - (5 / 2) * δ₁) ^ 2 then z else F_rad (polarRadius z, polarAngle z)
    have hΦ_rad_id : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ (1 - 2 * δ₁) ^ 2 → Φ_rad z = z := by
      intro z hz
      dsimp [Φ_rad]
      split_ifs with hcut
      · rfl
      · have hr_le : polarRadius z ≤ 1 - 2 * δ₁ :=
          (Real.sqrt_le_iff.mpr ⟨by linarith, hz⟩)
        dsimp [F_rad, Φ_pol, Ψ_rad]
        rw [hS_ge_2δ₁ _ _ (by linarith)]
        ring_nf
        exact h_polar_cos_sin z
    have hΦ_rad_outer : ∀ z : ℝ × ℝ, (1 - 3 * δ₁) ^ 2 < z.1 ^ 2 + z.2 ^ 2 →
        Φ_rad z = F_rad (polarRadius z, polarAngle z) := by
      intro z hz
      dsimp [Φ_rad]
      split_ifs with hcut
      · have hle : z.1 ^ 2 + z.2 ^ 2 ≤ (1 - 2 * δ₁) ^ 2 := by nlinarith
        have hr_le : polarRadius z ≤ 1 - 2 * δ₁ := Real.sqrt_le_iff.mpr ⟨by linarith, hle⟩
        dsimp [F_rad, Φ_pol, Ψ_rad]
        rw [hS_ge_2δ₁ _ _ (by linarith)]
        ring_nf
        exact (h_polar_cos_sin z).symm
      · rfl
    have hΦ_rad_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_rad := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      by_cases hlt : z₀.1 ^ 2 + z₀.2 ^ 2 < (1 - 2 * δ₁) ^ 2
      · have h_nhds : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 - 2 * δ₁) ^ 2} ∈ nhds z₀ :=
          (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
        have hev : Φ_rad =ᶠ[nhds z₀] id := by
          filter_upwards [h_nhds] with z hz using hΦ_rad_id z (le_of_lt hz)
        exact contDiffAt_id.congr_of_eventuallyEq hev
      · have hge : (1 - 2 * δ₁) ^ 2 ≤ z₀.1 ^ 2 + z₀.2 ^ 2 := not_lt.mp hlt
        have hgt : (1 - 3 * δ₁) ^ 2 < z₀.1 ^ 2 + z₀.2 ^ 2 := by nlinarith
        have hz₀_ne : z₀ ≠ (0, 0) := by
          intro h0; subst h0
          have : 0 < (1 - 3 * δ₁) ^ 2 := sq_pos_of_pos (by linarith)
          linarith
        have h_nhds : {z : ℝ × ℝ | (1 - 3 * δ₁) ^ 2 < z.1 ^ 2 + z.2 ^ 2} ∈ nhds z₀ :=
          (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mem_nhds hgt
        have hev : Φ_rad =ᶠ[nhds z₀] (fun z => F_rad (polarRadius z, polarAngle z)) := by
          filter_upwards [h_nhds] with z hz using hΦ_rad_outer z hz
        exact (h_polar_smooth F_rad hF_rad_smooth hF_rad_per z₀ hz₀_ne).congr_of_eventuallyEq hev
    have hΦ_rad_norm_outer : ∀ z : ℝ × ℝ, (1 - 2 * δ₁) ^ 2 < z.1 ^ 2 + z.2 ^ 2 → z ∈ disk2 →
        0 < 1 - S_rad (1 - polarRadius z, polarAngle z) ∧
        1 - S_rad (1 - polarRadius z, polarAngle z) ≤ 1 ∧
        (1 - 2 * δ₁) ^ 2 < (Φ_rad z).1 ^ 2 + (Φ_rad z).2 ^ 2 ∧
        (Φ_rad z).1 ^ 2 + (Φ_rad z).2 ^ 2 = (1 - S_rad (1 - polarRadius z, polarAngle z)) ^ 2 := by
      intro z hgt hzd
      have hr_gt : 1 - 2 * δ₁ < polarRadius z := (Real.lt_sqrt (by linarith)).mpr hgt
      have hr_le1 : polarRadius z ≤ 1 := Real.sqrt_le_one.mpr hzd
      set t := 1 - polarRadius z
      set θ := polarAngle z
      have ht_nn : 0 ≤ t := by linarith
      have ht_lt : t < 2 * δ₁ := by linarith
      have hS_lt : S_rad (t, θ) < 2 * δ₁ := by
        calc S_rad (t, θ)
          _ < S_rad (2 * δ₁, θ) := hS_mono θ (by dsimp [Set.Ici]; linarith) (by dsimp [Set.Ici]; linarith) ht_lt
          _ = 2 * δ₁ := hS_ge_2δ₁ (2 * δ₁) θ le_rfl
      have hS_nn : 0 ≤ S_rad (t, θ) := by
        rcases eq_or_lt_of_le ht_nn with h0 | hpos
        · rw [← h0, hS_zero]
        · exact le_of_lt (by rw [← hS_zero θ]; exact hS_mono θ (by dsimp [Set.Ici]; linarith) (by dsimp [Set.Ici]; linarith) hpos)
      have hgt3 : (1 - 3 * δ₁) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith
      have hsq_eq : (Φ_rad z).1 ^ 2 + (Φ_rad z).2 ^ 2 = (1 - S_rad (t, θ)) ^ 2 := by
        rw [hΦ_rad_outer z hgt3]
        dsimp [F_rad, Φ_pol, Ψ_rad]
        linear_combination (1 - S_rad (t, θ)) ^ 2 * Real.cos_sq_add_sin_sq θ
      exact ⟨by linarith, by linarith, by rw [hsq_eq]; nlinarith, hsq_eq⟩
    have hΦ_rad_disk : ∀ z ∈ disk2, Φ_rad z ∈ disk2 := by
      intro z hz
      by_cases hle : z.1 ^ 2 + z.2 ^ 2 ≤ (1 - 2 * δ₁) ^ 2
      · rw [hΦ_rad_id z hle]; exact hz
      · obtain ⟨hpos, hle1, _, hsq⟩ := hΦ_rad_norm_outer z (not_le.mp hle) hz
        dsimp [disk2]; rw [hsq]; nlinarith
    have hΦ_rad_open1 : ∀ z ∈ openDisk2 1, Φ_rad z ∈ openDisk2 1 := by
      intro z hz
      by_cases hle : z.1 ^ 2 + z.2 ^ 2 ≤ (1 - 2 * δ₁) ^ 2
      · rw [hΦ_rad_id z hle]; exact hz
      · have hgt : (1 - 2 * δ₁) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hle
        have hzd : z ∈ disk2 := by dsimp [disk2]; dsimp [openDisk2] at hz; linarith
        obtain ⟨hpos, _, _, hsq⟩ := hΦ_rad_norm_outer z hgt hzd
        have hr_lt1 : polarRadius z < 1 := (Real.sqrt_lt' zero_lt_one).mpr hz
        have hS_pos : 0 < S_rad (1 - polarRadius z, polarAngle z) := by
          rw [← hS_zero (polarAngle z)]
          exact hS_mono (polarAngle z) (by dsimp [Set.Ici]; linarith) (by dsimp [Set.Ici]; linarith) (by linarith)
        dsimp [openDisk2]; rw [hsq]; nlinarith
    have hΦ_rad_inj : Set.InjOn Φ_rad disk2 := by
      intro z₁ hz₁ z₂ hz₂ heq
      by_cases h1 : z₁.1 ^ 2 + z₁.2 ^ 2 ≤ (1 - 2 * δ₁) ^ 2
      · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 ≤ (1 - 2 * δ₁) ^ 2
        · rwa [hΦ_rad_id z₁ h1, hΦ_rad_id z₂ h2] at heq
        · exfalso
          obtain ⟨_, _, hgt_out, _⟩ := hΦ_rad_norm_outer z₂ (not_le.mp h2) hz₂
          rw [← heq, hΦ_rad_id z₁ h1] at hgt_out
          linarith
      · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 ≤ (1 - 2 * δ₁) ^ 2
        · exfalso
          obtain ⟨_, _, hgt_out, _⟩ := hΦ_rad_norm_outer z₁ (not_le.mp h1) hz₁
          rw [heq, hΦ_rad_id z₂ h2] at hgt_out
          linarith
        · have hgt1 : (1 - 2 * δ₁) ^ 2 < z₁.1 ^ 2 + z₁.2 ^ 2 := not_le.mp h1
          have hgt2 : (1 - 2 * δ₁) ^ 2 < z₂.1 ^ 2 + z₂.2 ^ 2 := not_le.mp h2
          obtain ⟨hR1_pos, _, _, hsq1⟩ := hΦ_rad_norm_outer z₁ hgt1 hz₁
          obtain ⟨hR2_pos, _, _, hsq2⟩ := hΦ_rad_norm_outer z₂ hgt2 hz₂
          have hR_sq : (1 - S_rad (1 - polarRadius z₁, polarAngle z₁)) ^ 2 =
                       (1 - S_rad (1 - polarRadius z₂, polarAngle z₂)) ^ 2 := by
            rw [← hsq1, ← hsq2, heq]
          have hR_eq : 1 - S_rad (1 - polarRadius z₁, polarAngle z₁) =
                       1 - S_rad (1 - polarRadius z₂, polarAngle z₂) := by nlinarith
          rw [hΦ_rad_outer z₁ (by nlinarith), hΦ_rad_outer z₂ (by nlinarith)] at heq
          dsimp [F_rad, Φ_pol, Ψ_rad] at heq
          rw [hR_eq] at heq
          set R₂ := 1 - S_rad (1 - polarRadius z₂, polarAngle z₂)
          have hcos : Real.cos (polarAngle z₁) = Real.cos (polarAngle z₂) :=
            mul_left_cancel₀ (ne_of_gt hR2_pos) (congrArg Prod.fst heq)
          have hsin : Real.sin (polarAngle z₁) = Real.sin (polarAngle z₂) :=
            mul_left_cancel₀ (ne_of_gt hR2_pos) (congrArg Prod.snd heq)
          obtain ⟨k, hk⟩ := h_cos_sin_period _ _ hcos hsin
          have hS_eq : S_rad (1 - polarRadius z₁, polarAngle z₂) =
                       S_rad (1 - polarRadius z₂, polarAngle z₂) := by
            have hper : S_rad (1 - polarRadius z₁, polarAngle z₁) =
                        S_rad (1 - polarRadius z₁, polarAngle z₂) := by
              rw [hk]; exact h_per_int (fun s => S_rad (1 - polarRadius z₁, s))
                (hS_per (1 - polarRadius z₁)) (polarAngle z₂) k
            linarith
          have hr1_le1 : polarRadius z₁ ≤ 1 := Real.sqrt_le_one.mpr hz₁
          have hr2_le1 : polarRadius z₂ ≤ 1 := Real.sqrt_le_one.mpr hz₂
          have ht_eq : 1 - polarRadius z₁ = 1 - polarRadius z₂ :=
            (hS_mono (polarAngle z₂)).injOn
              (by dsimp [Set.Ici]; linarith) (by dsimp [Set.Ici]; linarith) hS_eq
          have hr_eq : polarRadius z₁ = polarRadius z₂ := by linarith
          rw [← h_polar_cos_sin z₁, ← h_polar_cos_sin z₂, hr_eq, hcos, hsin]
    have hΦ_rad_imm : ∀ z ∈ disk2, Function.Injective (fderiv ℝ Φ_rad z) := by
      intro z hz
      by_cases hlt : z.1 ^ 2 + z.2 ^ 2 < (1 - 2 * δ₁) ^ 2
      · have h_nhds : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < (1 - 2 * δ₁) ^ 2} ∈ nhds z :=
          (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
        have hev : Φ_rad =ᶠ[nhds z] id := by
          filter_upwards [h_nhds] with w hw using hΦ_rad_id w (le_of_lt hw)
        rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_id]
        intro v₁ v₂ hv; simpa using hv
      · have hge : (1 - 2 * δ₁) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hlt
        let r₀ := polarRadius z
        let θ₀ := polarAngle z
        have hr₀_ge : 1 - 2 * δ₁ ≤ r₀ :=
          (Real.le_sqrt (by linarith) (by positivity)).mpr hge
        have hr₀_le1 : r₀ ≤ 1 := Real.sqrt_le_one.mpr hz
        have hr₀_pos : 0 < r₀ := by linarith
        have hΦ_pt : Φ_pol (r₀, θ₀) = z := h_polar_cos_sin z
        have h_comp_ev : (Φ_rad ∘ Φ_pol) =ᶠ[nhds (r₀, θ₀)] F_rad := by
          have h_open : {q : ℝ × ℝ | 1 - 3 * δ₁ < q.1} ∈ nhds (r₀, θ₀) :=
            (isOpen_lt continuous_const continuous_fst).mem_nhds (by dsimp; linarith)
          filter_upwards [h_open] with q hq
          have hq_pos : 0 < q.1 := by linarith
          have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
            linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
          have hgt : (1 - 3 * δ₁) ^ 2 < (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 := by
            rw [hsq]; nlinarith
          dsimp [Function.comp, Φ_pol]
          rw [hΦ_rad_outer _ hgt]
          exact h_polar_eval_gen F_rad hF_rad_per q.1 q.2 hq_pos
        have h_fd_eq : (fderiv ℝ Φ_rad z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) =
            (fderiv ℝ Φ_pol (Ψ_rad (r₀, θ₀))).comp (fderiv ℝ Ψ_rad (r₀, θ₀)) := by
          have hc1 : fderiv ℝ (Φ_rad ∘ Φ_pol) (r₀, θ₀) =
              (fderiv ℝ Φ_rad z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) := by
            rw [← hΦ_pt]
            exact fderiv_comp (r₀, θ₀)
              (by rw [hΦ_pt]; exact hΦ_rad_smooth.differentiable (by simp) z)
              (hΦ_pol_smooth.differentiable (by simp) _)
          have hc2 : fderiv ℝ F_rad (r₀, θ₀) =
              (fderiv ℝ Φ_pol (Ψ_rad (r₀, θ₀))).comp (fderiv ℝ Ψ_rad (r₀, θ₀)) :=
            fderiv_comp (r₀, θ₀) (hΦ_pol_smooth.differentiable (by simp) _)
              (hΨ_rad_smooth.differentiable (by simp) _)
          rw [← hc1, ← hc2]
          exact Filter.EventuallyEq.fderiv_eq h_comp_ev
        have hR₀_pos : 0 < (Ψ_rad (r₀, θ₀)).1 := by
          dsimp [Ψ_rad]
          have ht_nn : 0 ≤ 1 - r₀ := by linarith
          have ht_le : 1 - r₀ ≤ 2 * δ₁ := by linarith
          have hS_le : S_rad (1 - r₀, θ₀) ≤ 2 * δ₁ := by
            rcases eq_or_lt_of_le ht_le with heq | hlt'
            · rw [heq, hS_ge_2δ₁ _ _ le_rfl]
            · exact le_of_lt (by calc S_rad (1 - r₀, θ₀)
                _ < S_rad (2 * δ₁, θ₀) := hS_mono θ₀ (by dsimp [Set.Ici]; linarith) (by dsimp [Set.Ici]; linarith) hlt'
                _ = 2 * δ₁ := hS_ge_2δ₁ _ _ le_rfl)
          linarith
        have hΨ_inj : Function.Injective (fderiv ℝ Ψ_rad (r₀, θ₀)) := by
          intro w₁ w₂ hw
          have hsub : fderiv ℝ Ψ_rad (r₀, θ₀) (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
          set u := w₁ - w₂
          have hΨ_diff : DifferentiableAt ℝ Ψ_rad (r₀, θ₀) := hΨ_rad_smooth.differentiable (by simp) _
          have hsnd_u : (fderiv ℝ Ψ_rad (r₀, θ₀) u).2 = u.2 := by
            have hc := hasFDerivAt_snd.comp (r₀, θ₀) hΨ_diff.hasFDerivAt
            have hid : HasFDerivAt (fun q : ℝ × ℝ => (Ψ_rad q).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) :=
              hasFDerivAt_snd
            simpa using ContinuousLinearMap.ext_iff.mp (hc.unique hid) u
          rw [hsub] at hsnd_u
          have hu2 : u.2 = 0 := hsnd_u.symm
          have hu_eq : u = u.1 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [hu2]
          have h_dir : HasDerivAt (fun r => (Ψ_rad (r, θ₀)).1)
              ((fderiv ℝ Ψ_rad (r₀, θ₀) (1, 0)).1) r₀ :=
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt r₀
              (hΨ_diff.hasFDerivAt.comp_hasDerivAt r₀ ((hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ θ₀)))
          have hS_1d_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t => S_rad (t, θ₀)) :=
            hS_smooth.comp (contDiff_id.prodMk contDiff_const)
          have hS_hd_at : HasDerivAt (fun t => S_rad (t, θ₀))
              (deriv (fun t => S_rad (t, θ₀)) (1 - r₀)) (1 - r₀) :=
            (hS_1d_smooth.differentiable (by simp) (1 - r₀)).hasDerivAt
          have h_dir_val : HasDerivAt (fun r => 1 - S_rad (1 - r, θ₀))
              (deriv (fun t => S_rad (t, θ₀)) (1 - r₀)) r₀ := by
            have hc := hS_hd_at.comp r₀ ((hasDerivAt_const r₀ (1 : ℝ)).sub (hasDerivAt_id r₀))
            exact ((hasDerivAt_const r₀ (1 : ℝ)).sub hc).congr_deriv (by ring)
          have h_d_pos : 0 < (fderiv ℝ Ψ_rad (r₀, θ₀) (1, 0)).1 := by
            rw [h_dir.unique h_dir_val]
            exact hS_deriv_pos θ₀ (1 - r₀) (by linarith)
          have hfst0 : u.1 * (fderiv ℝ Ψ_rad (r₀, θ₀) (1, 0)).1 = 0 := by
            have := congrArg Prod.fst hsub
            rw [hu_eq, map_smul] at this
            simpa using this
          have hu1 : u.1 = 0 := (mul_eq_zero.mp hfst0).resolve_right (ne_of_gt h_d_pos)
          exact sub_eq_zero.mp (Prod.ext hu1 hu2)
        have hF_inj : Function.Injective ((fderiv ℝ Φ_pol (Ψ_rad (r₀, θ₀))).comp (fderiv ℝ Ψ_rad (r₀, θ₀))) :=
          (hΦ_pol_bij _ _ hR₀_pos).injective.comp hΨ_inj
        intro v₁ v₂ hv
        obtain ⟨w₁, rfl⟩ := (hΦ_pol_bij r₀ θ₀ hr₀_pos).surjective v₁
        obtain ⟨w₂, rfl⟩ := (hΦ_pol_bij r₀ θ₀ hr₀_pos).surjective v₂
        have hw : (fderiv ℝ Φ_rad z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) w₁ =
                  (fderiv ℝ Φ_rad z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) w₂ := by simpa using hv
        rw [h_fd_eq] at hw
        rw [hF_inj hw]
    
    let D₂ : ℝ × ℝ → R3 × ℝ := D₁ ∘ Φ_rad
    refine ⟨D₂, γ, δ₁, hδ₁_pos, hδ₁_lt_4, hD₁_smooth.comp hΦ_rad_smooth, ?_, ?_, ?_,
            hγ_smooth, hγ_per, hγ_zero, ?_, ?_, ?_⟩
    · intro x hx y hy heq
      exact hΦ_rad_inj hx hy (hD₁_inj (hΦ_rad_disk x hx) (hΦ_rad_disk y hy) heq)
    · intro p hp
      rw [fderiv_comp p (hD₁_smooth.differentiable (by simp) _) (hΦ_rad_smooth.differentiable (by simp) _)]
      exact (hD₁_imm _ (hΦ_rad_disk p hp)).comp (hΦ_rad_imm p hp)
    · intro p hp
      exact hD₁_pos _ (hΦ_rad_open1 p hp)
    · 
      intro u hu θ₁ hθ₁ θ₂ hθ₂ heq
      have hu_4δs : u ∈ Set.Ioo (-4 * δ_s) (4 * δ_s) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_wide : u ∈ Set.Icc (-(5 / 2) * δ₁) ((5 / 2) * δ₁) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      let α_u : ℝ → ℝ × ℝ := fun θ => ((1 - σ_rad (u, θ)) * Real.cos θ, (1 - σ_rad (u, θ)) * Real.sin θ)
      have hα_disk : ∀ θ : ℝ, α_u θ ∈ disk2 ∧ 0 < 1 - σ_rad (u, θ) := by
        intro θ
        obtain ⟨hmem, _⟩ := hσ_rad_spec u hu_4δs θ
        have hnonneg : 0 ≤ σ_rad (u, θ) := by
          rcases eq_or_lt_of_le hu.1 with rfl | hpos
          · rw [hσ_rad_zero]
          · exact le_of_lt (hσ_rad_pos_le u ⟨hpos, by linarith [hu.2]⟩ θ).1
        have hr_pos : 0 < 1 - σ_rad (u, θ) := by linarith [hmem.2]
        have hr_le1 : 1 - σ_rad (u, θ) ≤ 1 := by linarith
        refine ⟨?_, hr_pos⟩
        dsimp [α_u, disk2]
        have hsq : ((1 - σ_rad (u, θ)) * Real.cos θ) ^ 2 + ((1 - σ_rad (u, θ)) * Real.sin θ) ^ 2 =
            (1 - σ_rad (u, θ)) ^ 2 := by
          linear_combination (1 - σ_rad (u, θ)) ^ 2 * Real.cos_sq_add_sin_sq θ
        rw [hsq]; nlinarith
      have hD₁_α : ∀ θ : ℝ, D₁ (α_u θ) = (γ (u, θ), u) := by
        intro θ
        refine Prod.ext ?_ ?_
        · dsimp [γ, α_u]; rw [hσ_tilde_eq u hu_wide θ]
        · exact (hσ_rad_spec u hu_4δs θ).2
      have hα_eq : α_u θ₁ = α_u θ₂ := by
        dsimp at heq
        apply hD₁_inj (hα_disk θ₁).1 (hα_disk θ₂).1
        rw [hD₁_α, hD₁_α, heq]
      have hsq_eq : ((α_u θ₁).1 ^ 2 + (α_u θ₁).2 ^ 2) = ((α_u θ₂).1 ^ 2 + (α_u θ₂).2 ^ 2) := by
        rw [hα_eq]
      have hsq1 : (α_u θ₁).1 ^ 2 + (α_u θ₁).2 ^ 2 = (1 - σ_rad (u, θ₁)) ^ 2 := by
        dsimp [α_u]; linear_combination (1 - σ_rad (u, θ₁)) ^ 2 * Real.cos_sq_add_sin_sq θ₁
      have hsq2 : (α_u θ₂).1 ^ 2 + (α_u θ₂).2 ^ 2 = (1 - σ_rad (u, θ₂)) ^ 2 := by
        dsimp [α_u]; linear_combination (1 - σ_rad (u, θ₂)) ^ 2 * Real.cos_sq_add_sin_sq θ₂
      rw [hsq1, hsq2] at hsq_eq
      have hr_eq : 1 - σ_rad (u, θ₁) = 1 - σ_rad (u, θ₂) := by
        nlinarith [(hα_disk θ₁).2, (hα_disk θ₂).2]
      have hcos : Real.cos θ₁ = Real.cos θ₂ := by
        have := congrArg Prod.fst hα_eq
        dsimp [α_u] at this; rw [hr_eq] at this
        exact mul_left_cancel₀ (ne_of_gt (hα_disk θ₂).2) this
      have hsin : Real.sin θ₁ = Real.sin θ₂ := by
        have := congrArg Prod.snd hα_eq
        dsimp [α_u] at this; rw [hr_eq] at this
        exact mul_left_cancel₀ (ne_of_gt (hα_disk θ₂).2) this
      obtain ⟨k, hk⟩ := h_cos_sin_period θ₁ θ₂ hcos hsin
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · have : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_sub_one_of_lt hlt) (le_of_lt h2pi_pos)
          linarith [hθ₁.1, hθ₂.2]
        · exact hkne rfl
        · have : 1 * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) (le_of_lt h2pi_pos)
          linarith [hθ₁.2, hθ₂.1]
      rw [hk, hk0]; ring
    · 
      intro u hu θ₀ hzero
      have hu_4δs : u ∈ Set.Ioo (-4 * δ_s) (4 * δ_s) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_wide : u ∈ Set.Icc (-(5 / 2) * δ₁) ((5 / 2) * δ₁) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      let ρ_u : ℝ → ℝ := fun θ => 1 - σ_tilde (u, θ)
      have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_u :=
        contDiff_const.sub (hσ_tilde_smooth.comp (contDiff_const.prodMk contDiff_id))
      have hρ_eq : ∀ θ : ℝ, ρ_u θ = 1 - σ_rad (u, θ) := by
        intro θ; dsimp [ρ_u]; rw [hσ_tilde_eq u hu_wide θ]
      let α_u : ℝ → ℝ × ℝ := fun θ => Φ_pol (ρ_u θ, θ)
      have hρ_pos : 0 < ρ_u θ₀ := by
        rw [hρ_eq]; obtain ⟨hmem, _⟩ := hσ_rad_spec u hu_4δs θ₀; linarith [hmem.2]
      have hα_disk : α_u θ₀ ∈ disk2 := by
        dsimp [α_u, Φ_pol, disk2]
        rw [hρ_eq]
        obtain ⟨hmem, _⟩ := hσ_rad_spec u hu_4δs θ₀
        have hnonneg : 0 ≤ σ_rad (u, θ₀) := by
          rcases eq_or_lt_of_le hu.1 with rfl | hpos
          · rw [hσ_rad_zero]
          · exact le_of_lt (hσ_rad_pos_le u ⟨hpos, by linarith [hu.2]⟩ θ₀).1
        have hsq : ((1 - σ_rad (u, θ₀)) * Real.cos θ₀) ^ 2 + ((1 - σ_rad (u, θ₀)) * Real.sin θ₀) ^ 2 =
            (1 - σ_rad (u, θ₀)) ^ 2 := by
          linear_combination (1 - σ_rad (u, θ₀)) ^ 2 * Real.cos_sq_add_sin_sq θ₀
        rw [hsq]; nlinarith [hmem.2]
      have hα_hd : HasDerivAt α_u (fderiv ℝ Φ_pol (ρ_u θ₀, θ₀) (deriv ρ_u θ₀, 1)) θ₀ :=
        (hΦ_pol_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ₀
          (((hρ_smooth.differentiable (by simp) θ₀).hasDerivAt).prodMk (hasDerivAt_id θ₀))
      have hvec_ne : fderiv ℝ Φ_pol (ρ_u θ₀, θ₀) (deriv ρ_u θ₀, 1) ≠ 0 := by
        intro h0
        rw [← (fderiv ℝ Φ_pol (ρ_u θ₀, θ₀)).map_zero] at h0
        have := congrArg Prod.snd ((hΦ_pol_bij (ρ_u θ₀) θ₀ hρ_pos).injective h0)
        norm_num at this
      have hD₁_α : ∀ θ : ℝ, D₁ (α_u θ) = (γ (u, θ), u) := by
        intro θ
        refine Prod.ext rfl ?_
        dsimp [α_u, Φ_pol]; rw [hρ_eq]; exact (hσ_rad_spec u hu_4δs θ).2
      have hcomp_hd : HasDerivAt (fun θ => D₁ (α_u θ))
          (fderiv ℝ D₁ (α_u θ₀) (fderiv ℝ Φ_pol (ρ_u θ₀, θ₀) (deriv ρ_u θ₀, 1))) θ₀ :=
        (hD₁_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ₀ hα_hd
      have hrhs_hd : HasDerivAt (fun θ => (γ (u, θ), u))
          (deriv (fun s => γ (u, s)) θ₀, 0) θ₀ :=
        (((hγ_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ₀).hasDerivAt).prodMk
          (hasDerivAt_const θ₀ u)
      have heq_fn : (fun θ => D₁ (α_u θ)) = (fun θ => (γ (u, θ), u)) := funext hD₁_α
      rw [heq_fn] at hcomp_hd
      have hfd_val := hcomp_hd.unique hrhs_hd
      rw [hzero] at hfd_val
      have hfd0 : fderiv ℝ D₁ (α_u θ₀) (fderiv ℝ Φ_pol (ρ_u θ₀, θ₀) (deriv ρ_u θ₀, 1)) =
          fderiv ℝ D₁ (α_u θ₀) 0 := by rw [map_zero]; exact hfd_val
      exact hvec_ne (hD₁_imm (α_u θ₀) hα_disk hfd0)
    · 
      intro t ht θ
      have hr_gt : 1 - 3 * δ₁ < 1 - t := by linarith [ht.2]
      have hr_pos : 0 < 1 - t := by linarith [ht.2]
      have hsq : ((1 - t) * Real.cos θ) ^ 2 + ((1 - t) * Real.sin θ) ^ 2 = (1 - t) ^ 2 := by
        linear_combination (1 - t) ^ 2 * Real.cos_sq_add_sin_sq θ
      have hgt3 : (1 - 3 * δ₁) ^ 2 < ((1 - t) * Real.cos θ) ^ 2 + ((1 - t) * Real.sin θ) ^ 2 := by
        rw [hsq]; nlinarith
      dsimp [D₂, Function.comp]
      rw [hΦ_rad_outer _ hgt3, h_polar_eval_gen F_rad hF_rad_per (1 - t) θ hr_pos]
      dsimp [F_rad, Φ_pol, Ψ_rad]
      have hsub : 1 - (1 - t) = t := by ring
      rw [hsub, hS_collar t ⟨by linarith [ht.1], le_of_lt ht.2⟩ θ]
      refine Prod.ext ?_ ?_
      · dsimp [γ]; rw [hσ_tilde_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩ θ]
      · exact (hσ_rad_spec t ⟨by linarith [ht.1], by linarith [ht.2]⟩ θ).2
  obtain ⟨D₂, γ, δ₁, hδ₁_pos, hδ₁_lt_4, hD₂_smooth, hD₂_inj, hD₂_imm, hD₂_pos,
          hγ_smooth, hγ_per, hγ_zero, hγ_inj, hγ_imm, hD₂_collar⟩ := h_s4
  clear hD₁_smooth hD₁_inj hD₁_imm hD₁_pos hD₁_bdry hD₁_slope D₁
  
  let K_in : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ (1 - δ₁) ^ 2}
  have hKin_compact : IsCompact K_in := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    dsimp [K_in] at hz
    have hle1 : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := by nlinarith
    exact max_le (abs_le.mpr ⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩)
                 (abs_le.mpr ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩)
  have hKin_ne : K_in.Nonempty := ⟨(0, 0), by dsimp [K_in]; nlinarith⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := hKin_compact.exists_isMinOn hKin_ne hD₂_smooth.snd.continuous.continuousOn
  have hm₁_pos : 0 < (D₂ z_min).2 := by
    apply hD₂_pos
    dsimp [openDisk2]; dsimp [K_in] at hz_min_mem; nlinarith
  set m₁ := (D₂ z_min).2
  let δ₂ : ℝ := min δ₁ m₁ / 2
  have hδ₂_pos : 0 < δ₂ := half_pos (lt_min hδ₁_pos hm₁_pos)
  have hδ₂_lt_δ₁ : δ₂ < δ₁ := by dsimp [δ₂]; have := min_le_left δ₁ m₁; linarith
  let δ : ℝ := δ₂ / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_half : δ < 1 / 2 := by
    have : δ₂ ≤ δ₁ / 2 := by dsimp [δ₂]; have := min_le_left δ₁ m₁; linarith
    dsimp [δ]; linarith
  have h2δ₂_le_m₁ : 2 * δ₂ ≤ m₁ := by dsimp [δ₂]; have := min_le_right δ₁ m₁; linarith
  have hδ₂_le_half_δ₁ : δ₂ ≤ δ₁ / 2 := by dsimp [δ₂]; have := min_le_left δ₁ m₁; linarith
  let μ_col : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ₂ / 3) / (δ₂ / 3))
  have hμ_smooth : ContDiff ℝ (⊤ : ℕ∞) μ_col :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (δ₂ / 3))
  have hμ_zero : ∀ t : ℝ, t ≤ δ₂ / 3 → μ_col t = 0 :=
    fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hμ_one : ∀ t : ℝ, 2 * δ₂ / 3 ≤ t → μ_col t = 1 :=
    fun t ht => Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith))
  let F_collar : ℝ × ℝ → R3 × ℝ := fun q => (γ (μ_col (1 - q.1) * (1 - q.1), q.2), 1 - q.1)
  have hFc_smooth : ContDiff ℝ (⊤ : ℕ∞) F_collar := by
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => μ_col (1 - q.1) * (1 - q.1)) :=
      (hμ_smooth.comp (contDiff_const.sub contDiff_fst)).mul (contDiff_const.sub contDiff_fst)
    exact (hγ_smooth.comp (hu.prodMk contDiff_snd)).prodMk (contDiff_const.sub contDiff_fst)
  have hFc_per : ∀ r θ : ℝ, F_collar (r, θ + 2 * Real.pi) = F_collar (r, θ) := by
    intro r θ; dsimp [F_collar]; rw [hγ_per]
  let R_cut : ℝ := 1 - (5 / 6) * δ₂
  let R_split : ℝ := 1 - (3 / 4) * δ₂
  let D_vert : ℝ × ℝ → R3 × ℝ := fun z =>
    if z.1 ^ 2 + z.2 ^ 2 < R_cut ^ 2 then D₂ z else F_collar (polarRadius z, polarAngle z)
  have h_overlap : ∀ z : ℝ × ℝ,
      (1 - δ₂) ^ 2 < z.1 ^ 2 + z.2 ^ 2 →
      z.1 ^ 2 + z.2 ^ 2 < (1 - 2 * δ₂ / 3) ^ 2 →
      D₂ z = F_collar (polarRadius z, polarAngle z) := by
    intro z hlo hhi
    set r := polarRadius z
    set θ := polarAngle z
    have hr_gt : 1 - δ₂ < r := (Real.lt_sqrt (by linarith)).mpr hlo
    have hr_lt : r < 1 - 2 * δ₂ / 3 := (Real.sqrt_lt' (by linarith)).mpr hhi
    have ht_mem : 1 - r ∈ Set.Ioo (-δ₁) δ₁ := ⟨by linarith, by linarith⟩
    have hμ1 : μ_col (1 - r) = 1 := hμ_one (1 - r) (by linarith)
    have h_pol : z = ((1 - (1 - r)) * Real.cos θ, (1 - (1 - r)) * Real.sin θ) := by
      have hp := (h_polar_cos_sin z).symm
      dsimp [r, θ]
      conv_lhs => rw [hp]
      ext <;> dsimp <;> ring
    conv_lhs => rw [h_pol]
    rw [hD₂_collar (1 - r) ht_mem θ]
    dsimp [F_collar]; rw [hμ1, one_mul]
  have hDv_inner : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < (1 - 2 * δ₂ / 3) ^ 2 → D_vert z = D₂ z := by
    intro z hz
    dsimp [D_vert]
    split_ifs with hcut
    · rfl
    · have hge : R_cut ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hcut
      exact (h_overlap z (by dsimp [R_cut] at hge; nlinarith) hz).symm
  have hDv_outer : ∀ z : ℝ × ℝ, (1 - δ₂) ^ 2 < z.1 ^ 2 + z.2 ^ 2 →
      D_vert z = F_collar (polarRadius z, polarAngle z) := by
    intro z hz
    dsimp [D_vert]
    split_ifs with hcut
    · exact h_overlap z hz (by dsimp [R_cut] at hcut; nlinarith)
    · rfl
  refine ⟨D_vert, δ, hδ_pos, hδ_lt_half, ?_, ?_, ?_, ?_, ?_⟩
  · 
    rw [contDiff_iff_contDiffAt]
    intro z₀
    by_cases hlt : z₀.1 ^ 2 + z₀.2 ^ 2 < (1 - 2 * δ₂ / 3) ^ 2
    · have h_nhds : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 - 2 * δ₂ / 3) ^ 2} ∈ nhds z₀ :=
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
      have hev : D_vert =ᶠ[nhds z₀] D₂ := by
        filter_upwards [h_nhds] with z hz using hDv_inner z hz
      exact hD₂_smooth.contDiffAt.congr_of_eventuallyEq hev
    · have hge : (1 - 2 * δ₂ / 3) ^ 2 ≤ z₀.1 ^ 2 + z₀.2 ^ 2 := not_lt.mp hlt
      have hgt : (1 - δ₂) ^ 2 < z₀.1 ^ 2 + z₀.2 ^ 2 := by nlinarith
      have hz₀_ne : z₀ ≠ (0, 0) := by
        intro h0; subst h0
        have : 0 < (1 - δ₂) ^ 2 := sq_pos_of_pos (by linarith)
        linarith
      have h_nhds : {z : ℝ × ℝ | (1 - δ₂) ^ 2 < z.1 ^ 2 + z.2 ^ 2} ∈ nhds z₀ :=
        (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mem_nhds hgt
      have hev : D_vert =ᶠ[nhds z₀] (fun z => F_collar (polarRadius z, polarAngle z)) := by
        filter_upwards [h_nhds] with z hz using hDv_outer z hz
      exact (h_polar_smooth F_collar hFc_smooth hFc_per z₀ hz₀_ne).congr_of_eventuallyEq hev
  · 
    have h_gt_split : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < R_split ^ 2 →
        (3 / 4) * δ₂ < (D_vert z).2 := by
      intro z hz
      rw [hDv_inner z (by dsimp [R_split] at hz; nlinarith)]
      by_cases hKin : z.1 ^ 2 + z.2 ^ 2 ≤ (1 - δ₁) ^ 2
      · have hm : m₁ ≤ (D₂ z).2 := isMinOn_iff.mp hz_min z hKin
        linarith
      · have hgt_in : (1 - δ₁) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hKin
        have hr_gt : 1 - δ₁ < polarRadius z := (Real.lt_sqrt (by linarith)).mpr hgt_in
        have hr_lt : polarRadius z < R_split := (Real.sqrt_lt' (by dsimp [R_split]; linarith)).mpr hz
        conv_rhs => rw [← h_polar_cos_sin z]
        have h1mr : polarRadius z = 1 - (1 - polarRadius z) := by ring
        conv_rhs => rw [h1mr]
        rw [hD₂_collar (1 - polarRadius z) ⟨by dsimp [R_split] at hr_lt; linarith, by linarith⟩ (polarAngle z)]
        dsimp [R_split] at hr_lt; dsimp; linarith
    have h_le_split : ∀ z : ℝ × ℝ, R_split ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 →
        (D_vert z).2 ≤ (3 / 4) * δ₂ := by
      intro z hz
      rw [hDv_outer z (by dsimp [R_split] at hz; nlinarith)]
      dsimp [F_collar]
      have hr_ge : R_split ≤ polarRadius z :=
        (Real.le_sqrt (by dsimp [R_split]; linarith) (by positivity)).mpr hz
      dsimp [R_split] at hr_ge; linarith
    intro z₁ hz₁ z₂ hz₂ heq
    by_cases h1 : z₁.1 ^ 2 + z₁.2 ^ 2 < R_split ^ 2
    · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 < R_split ^ 2
      · rw [hDv_inner z₁ (by dsimp [R_split] at h1; nlinarith),
            hDv_inner z₂ (by dsimp [R_split] at h2; nlinarith)] at heq
        exact hD₂_inj (by dsimp [disk2]; dsimp [R_split] at h1; nlinarith)
                      (by dsimp [disk2]; dsimp [R_split] at h2; nlinarith) heq
      · exfalso
        have := h_gt_split z₁ h1
        have := h_le_split z₂ (not_lt.mp h2)
        rw [heq] at *; linarith
    · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 < R_split ^ 2
      · exfalso
        have := h_le_split z₁ (not_lt.mp h1)
        have := h_gt_split z₂ h2
        rw [heq] at *; linarith
      · have hge1 : R_split ^ 2 ≤ z₁.1 ^ 2 + z₁.2 ^ 2 := not_lt.mp h1
        have hge2 : R_split ^ 2 ≤ z₂.1 ^ 2 + z₂.2 ^ 2 := not_lt.mp h2
        rw [hDv_outer z₁ (by dsimp [R_split] at hge1; nlinarith),
            hDv_outer z₂ (by dsimp [R_split] at hge2; nlinarith)] at heq
        have hsnd := congrArg Prod.snd heq
        dsimp [F_collar] at hsnd
        have hr_eq : polarRadius z₁ = polarRadius z₂ := by linarith
        have hfst := congrArg Prod.fst heq
        dsimp [F_collar] at hfst
        rw [hr_eq] at hfst
        set u_star := μ_col (1 - polarRadius z₂) * (1 - polarRadius z₂)
        have hr2_ge : R_split ≤ polarRadius z₂ :=
          (Real.le_sqrt (by dsimp [R_split]; linarith) (by positivity)).mpr hge2
        have hu_mem : u_star ∈ Set.Ico (0 : ℝ) δ₁ := by
          dsimp [u_star]
          by_cases hle0 : 1 - polarRadius z₂ ≤ δ₂ / 3
          · rw [hμ_zero _ hle0, zero_mul]; exact ⟨le_rfl, hδ₁_pos⟩
          · have hgt0 : δ₂ / 3 < 1 - polarRadius z₂ := not_le.mp hle0
            have hle_sp : 1 - polarRadius z₂ ≤ (3 / 4) * δ₂ := by dsimp [R_split] at hr2_ge; linarith
            have hμ0 : 0 ≤ μ_col (1 - polarRadius z₂) := Real.smoothTransition.nonneg _
            have hμ1 : μ_col (1 - polarRadius z₂) ≤ 1 := Real.smoothTransition.le_one _
            exact ⟨mul_nonneg hμ0 (by linarith), by nlinarith⟩
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        let red (θ : ℝ) : ℝ := θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
        have hred_mem : ∀ θ : ℝ, red θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
          intro θ; dsimp [red]
          have hfl1 := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) (le_of_lt h2pi_pos)
          have hfl2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2pi_pos
          rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hfl1 hfl2
          exact ⟨by linarith, by linarith⟩
        have hred_γ : ∀ θ : ℝ, γ (u_star, red θ) = γ (u_star, θ) := by
          intro θ
          have hadd : red θ + (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = θ := by
            dsimp [red]; ring
          conv_rhs => rw [← hadd]
          exact (h_per_int (fun s => γ (u_star, s)) (hγ_per u_star) (red θ) _).symm
        have hred_eq : red (polarAngle z₁) = red (polarAngle z₂) :=
          hγ_inj u_star hu_mem (hred_mem _) (hred_mem _) (by dsimp; rw [hred_γ, hred_γ, hfst])
        have hm : ∃ m : ℤ, polarAngle z₁ = polarAngle z₂ + m * (2 * Real.pi) := by
          refine ⟨Int.floor (polarAngle z₁ / (2 * Real.pi)) - Int.floor (polarAngle z₂ / (2 * Real.pi)), ?_⟩
          dsimp [red] at hred_eq; push_cast; linarith
        obtain ⟨m, hm_eq⟩ := hm
        rw [← h_polar_cos_sin z₁, ← h_polar_cos_sin z₂, hr_eq, hm_eq,
            h_per_int Real.cos Real.cos_add_two_pi _ m,
            h_per_int Real.sin Real.sin_add_two_pi _ m]
  · 
    intro z hz
    by_cases hlt : z.1 ^ 2 + z.2 ^ 2 < (1 - 2 * δ₂ / 3) ^ 2
    · have h_nhds : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < (1 - 2 * δ₂ / 3) ^ 2} ∈ nhds z :=
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
      have hev : D_vert =ᶠ[nhds z] D₂ := by
        filter_upwards [h_nhds] with w hw using hDv_inner w hw
      rw [Filter.EventuallyEq.fderiv_eq hev]
      exact hD₂_imm z (by dsimp [disk2]; nlinarith)
    · have hge : (1 - 2 * δ₂ / 3) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hlt
      let r₀ := polarRadius z
      let θ₀ := polarAngle z
      have hr₀_ge : 1 - 2 * δ₂ / 3 ≤ r₀ :=
        (Real.le_sqrt (by linarith) (by positivity)).mpr hge
      have hr₀_pos : 0 < r₀ := by linarith
      have hΦ_pt : Φ_pol (r₀, θ₀) = z := h_polar_cos_sin z
      have hDv_diff : DifferentiableAt ℝ D_vert z := by
        have hgt : (1 - δ₂) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith
        have hz_ne : z ≠ (0, 0) := by
          intro h0; subst h0
          have : 0 < (1 - δ₂) ^ 2 := sq_pos_of_pos (by linarith)
          linarith
        have h_nhds : {w : ℝ × ℝ | (1 - δ₂) ^ 2 < w.1 ^ 2 + w.2 ^ 2} ∈ nhds z :=
          (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mem_nhds hgt
        have hev : D_vert =ᶠ[nhds z] (fun w => F_collar (polarRadius w, polarAngle w)) := by
          filter_upwards [h_nhds] with w hw using hDv_outer w hw
        exact ((h_polar_smooth F_collar hFc_smooth hFc_per z hz_ne).congr_of_eventuallyEq hev).differentiableAt (by simp)
      have h_comp_ev : (D_vert ∘ Φ_pol) =ᶠ[nhds (r₀, θ₀)] F_collar := by
        have h_open : {q : ℝ × ℝ | 1 - δ₂ < q.1} ∈ nhds (r₀, θ₀) :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds (by dsimp; linarith)
        filter_upwards [h_open] with q hq
        have hq_pos : 0 < q.1 := by linarith
        have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
          linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
        have hgt : (1 - δ₂) ^ 2 < (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 := by
          rw [hsq]; nlinarith
        dsimp [Function.comp, Φ_pol]
        rw [hDv_outer _ hgt]
        exact h_polar_eval_gen F_collar hFc_per q.1 q.2 hq_pos
      have h_fd_eq : (fderiv ℝ D_vert z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) =
          fderiv ℝ F_collar (r₀, θ₀) := by
        have hc : fderiv ℝ (D_vert ∘ Φ_pol) (r₀, θ₀) =
            (fderiv ℝ D_vert z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) := by
          rw [← hΦ_pt]
          exact fderiv_comp (r₀, θ₀) (by rw [hΦ_pt]; exact hDv_diff)
            (hΦ_pol_smooth.differentiable (by simp) _)
        rw [← hc]
        exact Filter.EventuallyEq.fderiv_eq h_comp_ev
      have hFc_inj : Function.Injective (fderiv ℝ F_collar (r₀, θ₀)) := by
        intro w₁ w₂ hw
        have hsub : fderiv ℝ F_collar (r₀, θ₀) (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
        set u := w₁ - w₂
        have hFc_diff : DifferentiableAt ℝ F_collar (r₀, θ₀) := hFc_smooth.differentiable (by simp) _
        have hsnd_u : (fderiv ℝ F_collar (r₀, θ₀) u).2 = -u.1 := by
          have hc := (hasFDerivAt_snd (𝕜 := ℝ) (E := R3) (F := ℝ)).comp (r₀, θ₀) hFc_diff.hasFDerivAt
          have hid : HasFDerivAt (fun q : ℝ × ℝ => 1 - q.1)
              (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) (r₀, θ₀) :=
            ((hasFDerivAt_const (1 : ℝ) (r₀, θ₀)).sub hasFDerivAt_fst).congr_fderiv
              (ContinuousLinearMap.ext fun w => by simp)
          simpa using ContinuousLinearMap.ext_iff.mp (hc.unique hid) u
        rw [hsub] at hsnd_u
        have hu1 : u.1 = 0 := by dsimp at hsnd_u; linarith
        have hu_eq : u = u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [hu1]
        set u_star := μ_col (1 - r₀) * (1 - r₀)
        have hu_mem : u_star ∈ Set.Ico (0 : ℝ) δ₁ := by
          dsimp [u_star]
          by_cases hle0 : 1 - r₀ ≤ δ₂ / 3
          · rw [hμ_zero _ hle0, zero_mul]; exact ⟨le_rfl, hδ₁_pos⟩
          · have hμ0 : 0 ≤ μ_col (1 - r₀) := Real.smoothTransition.nonneg _
            have hμ1 : μ_col (1 - r₀) ≤ 1 := Real.smoothTransition.le_one _
            exact ⟨by nlinarith [not_le.mp hle0], by nlinarith⟩
        have h_dir : HasDerivAt (fun s => γ (u_star, s))
            ((fderiv ℝ F_collar (r₀, θ₀) (0, 1)).1) θ₀ :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := R3) (F := ℝ)).comp_hasDerivAt θ₀
            (hFc_diff.hasFDerivAt.comp_hasDerivAt θ₀ ((hasDerivAt_const θ₀ r₀).prodMk (hasDerivAt_id θ₀)))
        have h_imm_ne : (fderiv ℝ F_collar (r₀, θ₀) (0, 1)).1 ≠ 0 := by
          rw [← h_dir.deriv]; exact hγ_imm u_star hu_mem θ₀
        have hfst0 : u.2 • (fderiv ℝ F_collar (r₀, θ₀) (0, 1)).1 = 0 := by
          have := congrArg Prod.fst hsub
          rw [hu_eq, map_smul] at this
          simpa using this
        have hu2 : u.2 = 0 := (smul_eq_zero.mp hfst0).resolve_right h_imm_ne
        exact sub_eq_zero.mp (Prod.ext hu1 hu2)
      intro v₁ v₂ hv
      obtain ⟨w₁, rfl⟩ := (hΦ_pol_bij r₀ θ₀ hr₀_pos).surjective v₁
      obtain ⟨w₂, rfl⟩ := (hΦ_pol_bij r₀ θ₀ hr₀_pos).surjective v₂
      have hw : fderiv ℝ F_collar (r₀, θ₀) w₁ = fderiv ℝ F_collar (r₀, θ₀) w₂ := by
        rw [← h_fd_eq]; simpa using hv
      rw [hFc_inj hw]
  · 
    intro z hz
    by_cases hlt : z.1 ^ 2 + z.2 ^ 2 < R_split ^ 2
    · rw [hDv_inner z (by dsimp [R_split] at hlt; nlinarith)]
      exact hD₂_pos z hz
    · have hge : R_split ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hlt
      rw [hDv_outer z (by dsimp [R_split] at hge; nlinarith)]
      dsimp [F_collar]
      have hr_lt1 : polarRadius z < 1 := (Real.sqrt_lt' zero_lt_one).mpr hz
      linarith
  · 
    intro r hr θ
    have hr_pos : 0 < r := by linarith [hr.1]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    have hgt : (1 - δ₂) ^ 2 < (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
      rw [hsq]; dsimp [δ] at hr; nlinarith [hr.1]
    rw [hDv_outer _ hgt, h_polar_eval_gen F_collar hFc_per r θ hr_pos]
    dsimp [F_collar]
    rw [hμ_zero (1 - r) (by dsimp [δ] at hr; linarith [hr.1]), zero_mul, hγ_zero]


theorem gauss_linking_zero_of_disjoint_upper_disks (γ₁ γ₂ : ℝ → R3)
    (hγ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₁)
    (hγ₁_per : ∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ)
    (hγ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂)
    (hγ₂_per : ∀ θ, γ₂ (θ + 2 * Real.pi) = γ₂ θ)
    (h_disks : DisjointUpperDiskBounds γ₁ γ₂) :
    gaussLinking γ₁ γ₂ = 0 :=
by
  let _ := hγ₁_per
  let _ := hγ₂_per
  
  let normSqP4 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun u => u.1.1 ^ 2 + u.1.2 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2
  let innerP4 : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun u v => u.1.1 * v.1.1 + u.1.2 * v.1.2 + u.2.1 * v.2.1 + u.2.2 * v.2.2
  let fst3 : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × ℝ) :=
    fun u => (u.1, u.2.1)
  let det3P : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → ℝ :=
    fun a b c =>
      a.1.1 * (b.1.2 * c.2 - b.2 * c.1.2) -
      a.1.2 * (b.1.1 * c.2 - b.2 * c.1.1) +
      a.2 * (b.1.1 * c.1.2 - b.1.2 * c.1.1)
  obtain ⟨det4P, hdet4P_def⟩ :
      ∃ det4P : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) →
                ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ,
        det4P = fun a b c d =>
          - a.2.2 * det3P (fst3 b) (fst3 c) (fst3 d)
          + b.2.2 * det3P (fst3 a) (fst3 c) (fst3 d)
          - c.2.2 * det3P (fst3 a) (fst3 b) (fst3 d)
          + d.2.2 * det3P (fst3 a) (fst3 b) (fst3 c) := ⟨_, rfl⟩

  have hderiv_fst : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] {g : ℝ → A × B} {g' : A × B} {t₀ : ℝ},
      HasDerivAt g g' t₀ → HasDerivAt (fun t => (g t).1) g'.1 t₀ := by
    intro A B _ _ _ _ g g' t₀ hg
    let fst_clm : A × B →L[ℝ] A := ContinuousLinearMap.fst ℝ A B
    exact fst_clm.hasFDerivAt.comp_hasDerivAt t₀ hg
  have hderiv_snd : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] {g : ℝ → A × B} {g' : A × B} {t₀ : ℝ},
      HasDerivAt g g' t₀ → HasDerivAt (fun t => (g t).2) g'.2 t₀ := by
    intro A B _ _ _ _ g g' t₀ hg
    let snd_clm : A × B →L[ℝ] B := ContinuousLinearMap.snd ℝ A B
    exact snd_clm.hasFDerivAt.comp_hasDerivAt t₀ hg

  have det4_swap12 : ∀ a b c d, det4P b a c d = - det4P a b c d := by
    intro a b c d; rw [hdet4P_def]; dsimp only [det3P, fst3]; ring
  have det4_swap23 : ∀ a b c d, det4P a c b d = - det4P a b c d := by
    intro a b c d; rw [hdet4P_def]; dsimp only [det3P, fst3]; ring
  have det4_swap34 : ∀ a b c d, det4P a b d c = - det4P a b c d := by
    intro a b c d; rw [hdet4P_def]; dsimp only [det3P, fst3]; ring
  have det4_zero2 : ∀ a c d, det4P a 0 c d = 0 := by
    intro a c d; rw [hdet4P_def]; simp [det3P, fst3]
  have det4_zero4 : ∀ a b c, det4P a b c 0 = 0 := by
    intro a b c; rw [hdet4P_def]; simp [det3P, fst3]
  have cramer_gram : ∀ u v1 v2 v3 v4,
      normSqP4 u * det4P v1 v2 v3 v4 =
        innerP4 u v1 * det4P u v2 v3 v4 +
        innerP4 u v2 * det4P v1 u v3 v4 +
        innerP4 u v3 * det4P v1 v2 u v4 +
        innerP4 u v4 * det4P v1 v2 v3 u := by
    intro u v1 v2 v3 v4; rw [hdet4P_def]; dsimp only [normSqP4, innerP4, det3P, fst3]; ring

  have hasDerivAt_normSqP4 : ∀ (f : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (f' : (ℝ × ℝ) × (ℝ × ℝ)) (t₀ : ℝ),
      HasDerivAt f f' t₀ →
      HasDerivAt (fun t => normSqP4 (f t)) (2 * innerP4 (f t₀) f') t₀ := by
    intro f f' t₀ hf
    have hf00 := hderiv_fst (hderiv_fst hf)
    have hf01 := hderiv_snd (hderiv_fst hf)
    have hf10 := hderiv_fst (hderiv_snd hf)
    have hf11 := hderiv_snd (hderiv_snd hf)
    have hsum : HasDerivAt (fun t => normSqP4 (f t)) _ t₀ :=
      (((hf00.pow 2).add (hf01.pow 2)).add (hf10.pow 2)).add (hf11.pow 2)
    exact hsum.congr_deriv (by dsimp only [innerP4]; norm_num; ring)

  have hasDerivAt_det3P : ∀ (a b c : ℝ → (ℝ × ℝ) × ℝ) (a' b' c' : (ℝ × ℝ) × ℝ) (t₀ : ℝ),
      HasDerivAt a a' t₀ → HasDerivAt b b' t₀ → HasDerivAt c c' t₀ →
      HasDerivAt (fun t => det3P (a t) (b t) (c t))
        (det3P a' (b t₀) (c t₀) + det3P (a t₀) b' (c t₀) + det3P (a t₀) (b t₀) c') t₀ := by
    intro a b c a' b' c' t₀ ha hb hc
    have ha0 := hderiv_fst (hderiv_fst ha); have ha1 := hderiv_snd (hderiv_fst ha); have ha2 := hderiv_snd ha
    have hb0 := hderiv_fst (hderiv_fst hb); have hb1 := hderiv_snd (hderiv_fst hb); have hb2 := hderiv_snd hb
    have hc0 := hderiv_fst (hderiv_fst hc); have hc1 := hderiv_snd (hderiv_fst hc); have hc2 := hderiv_snd hc
    have t1 := ha0.mul ((hb1.mul hc2).sub (hb2.mul hc1))
    have t2 := ha1.mul ((hb0.mul hc2).sub (hb2.mul hc0))
    have t3 := ha2.mul ((hb0.mul hc1).sub (hb1.mul hc0))
    have hsum : HasDerivAt (fun t => det3P (a t) (b t) (c t)) _ t₀ := (t1.sub t2).add t3
    exact hsum.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, det3P]; ring)

  have hasDerivAt_det4P : ∀ (a b c d : ℝ → (ℝ × ℝ) × (ℝ × ℝ))
      (a' b' c' d' : (ℝ × ℝ) × (ℝ × ℝ)) (t₀ : ℝ),
      HasDerivAt a a' t₀ → HasDerivAt b b' t₀ → HasDerivAt c c' t₀ → HasDerivAt d d' t₀ →
      HasDerivAt (fun t => det4P (a t) (b t) (c t) (d t))
        (det4P a' (b t₀) (c t₀) (d t₀) + det4P (a t₀) b' (c t₀) (d t₀) +
         det4P (a t₀) (b t₀) c' (d t₀) + det4P (a t₀) (b t₀) (c t₀) d') t₀ := by
    intro a b c d a' b' c' d' t₀ ha hb hc hd
    rw [hdet4P_def]
    have ha3 : HasDerivAt (fun t => fst3 (a t)) (fst3 a') t₀ :=
      (hderiv_fst ha).prodMk (hderiv_fst (hderiv_snd ha))
    have hb3 : HasDerivAt (fun t => fst3 (b t)) (fst3 b') t₀ :=
      (hderiv_fst hb).prodMk (hderiv_fst (hderiv_snd hb))
    have hc3 : HasDerivAt (fun t => fst3 (c t)) (fst3 c') t₀ :=
      (hderiv_fst hc).prodMk (hderiv_fst (hderiv_snd hc))
    have hd3 : HasDerivAt (fun t => fst3 (d t)) (fst3 d') t₀ :=
      (hderiv_fst hd).prodMk (hderiv_fst (hderiv_snd hd))
    have s1 := (hderiv_snd (hderiv_snd ha)).neg.mul (hasDerivAt_det3P _ _ _ _ _ _ t₀ hb3 hc3 hd3)
    have s2 := (hderiv_snd (hderiv_snd hb)).mul (hasDerivAt_det3P _ _ _ _ _ _ t₀ ha3 hc3 hd3)
    have s3 := (hderiv_snd (hderiv_snd hc)).mul (hasDerivAt_det3P _ _ _ _ _ _ t₀ ha3 hb3 hd3)
    have s4 := (hderiv_snd (hderiv_snd hd)).mul (hasDerivAt_det3P _ _ _ _ _ _ t₀ ha3 hb3 hc3)
    have hsum : HasDerivAt (fun t =>
        - (a t).2.2 * det3P (fst3 (b t)) (fst3 (c t)) (fst3 (d t))
        + (b t).2.2 * det3P (fst3 (a t)) (fst3 (c t)) (fst3 (d t))
        - (c t).2.2 * det3P (fst3 (a t)) (fst3 (b t)) (fst3 (d t))
        + (d t).2.2 * det3P (fst3 (a t)) (fst3 (b t)) (fst3 (c t))) _ t₀ :=
      ((s1.add s2).sub s3).add s4
    exact hsum.congr_deriv (by simp only [Pi.neg_apply, det3P, fst3]; ring)

  have contDiff_det3P : ∀ (fa fb fc : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) fa → ContDiff ℝ (⊤ : ℕ∞) fb → ContDiff ℝ (⊤ : ℕ∞) fc →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => det3P (fa x) (fb x) (fc x)) := by
    intro fa fb fc ha hb hc
    have t1 := ha.fst.fst.mul ((hb.fst.snd.mul hc.snd).sub (hb.snd.mul hc.fst.snd))
    have t2 := ha.fst.snd.mul ((hb.fst.fst.mul hc.snd).sub (hb.snd.mul hc.fst.fst))
    have t3 := ha.snd.mul ((hb.fst.fst.mul hc.fst.snd).sub (hb.fst.snd.mul hc.fst.fst))
    exact (t1.sub t2).add t3

  have contDiff_det4P : ∀ (fa fb fc fd : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) fa → ContDiff ℝ (⊤ : ℕ∞) fb →
      ContDiff ℝ (⊤ : ℕ∞) fc → ContDiff ℝ (⊤ : ℕ∞) fd →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => det4P (fa x) (fb x) (fc x) (fd x)) := by
    intro fa fb fc fd ha hb hc hd
    rw [hdet4P_def]
    have ha3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fst3 (fa x)) := ha.fst.prodMk ha.snd.fst
    have hb3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fst3 (fb x)) := hb.fst.prodMk hb.snd.fst
    have hc3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fst3 (fc x)) := hc.fst.prodMk hc.snd.fst
    have hd3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fst3 (fd x)) := hd.fst.prodMk hd.snd.fst
    have s1 := ha.snd.snd.neg.mul (contDiff_det3P _ _ _ hb3 hc3 hd3)
    have s2 := hb.snd.snd.mul (contDiff_det3P _ _ _ ha3 hc3 hd3)
    have s3 := hc.snd.snd.mul (contDiff_det3P _ _ _ ha3 hb3 hd3)
    have s4 := hd.snd.snd.mul (contDiff_det3P _ _ _ ha3 hb3 hc3)
    exact ((s1.add s2).sub s3).add s4

  let e1 : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 0), (0, 0))
  let e2 : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), (0, 0))
  let e3 : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (1, 0))
  let e4 : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (0, 1))
  let pd1 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun U x => fderiv ℝ U x e1
  let pd2 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun U x => fderiv ℝ U x e2
  let pd3 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun U x => fderiv ℝ U x e3
  let pd4 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun U x => fderiv ℝ U x e4
  let pullA1 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun U x => det4P (U x) (pd2 U x) (pd3 U x) (pd4 U x)
  let pullA2 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun U x => - det4P (U x) (pd1 U x) (pd3 U x) (pd4 U x)
  let pullA3 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun U x => det4P (U x) (pd1 U x) (pd2 U x) (pd4 U x)
  let pullA4 : (((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun U x => - det4P (U x) (pd1 U x) (pd2 U x) (pd3 U x)

  have slice1_deriv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ((ℝ × ℝ) × (ℝ × ℝ)) → E) (x : (ℝ × ℝ) × (ℝ × ℝ)), DifferentiableAt ℝ F x →
      HasDerivAt (fun r => F ((r, x.1.2), x.2)) (fderiv ℝ F x e1) x.1.1 := by
    intro E _ _ F x hF
    have hin : HasDerivAt (fun r : ℝ => ((r, x.1.2), (x.2.1, x.2.2))) e1 x.1.1 :=
      ((hasDerivAt_id x.1.1).prodMk (hasDerivAt_const x.1.1 x.1.2)).prodMk
        ((hasDerivAt_const x.1.1 x.2.1).prodMk (hasDerivAt_const x.1.1 x.2.2))
    exact hF.hasFDerivAt.comp_hasDerivAt x.1.1 hin
  have slice2_deriv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ((ℝ × ℝ) × (ℝ × ℝ)) → E) (x : (ℝ × ℝ) × (ℝ × ℝ)), DifferentiableAt ℝ F x →
      HasDerivAt (fun s => F ((x.1.1, s), x.2)) (fderiv ℝ F x e2) x.1.2 := by
    intro E _ _ F x hF
    have hin : HasDerivAt (fun s : ℝ => ((x.1.1, s), (x.2.1, x.2.2))) e2 x.1.2 :=
      ((hasDerivAt_const x.1.2 x.1.1).prodMk (hasDerivAt_id x.1.2)).prodMk
        ((hasDerivAt_const x.1.2 x.2.1).prodMk (hasDerivAt_const x.1.2 x.2.2))
    exact hF.hasFDerivAt.comp_hasDerivAt x.1.2 hin
  have slice3_deriv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ((ℝ × ℝ) × (ℝ × ℝ)) → E) (x : (ℝ × ℝ) × (ℝ × ℝ)), DifferentiableAt ℝ F x →
      HasDerivAt (fun r => F (x.1, (r, x.2.2))) (fderiv ℝ F x e3) x.2.1 := by
    intro E _ _ F x hF
    have hin : HasDerivAt (fun r : ℝ => ((x.1.1, x.1.2), (r, x.2.2))) e3 x.2.1 :=
      ((hasDerivAt_const x.2.1 x.1.1).prodMk (hasDerivAt_const x.2.1 x.1.2)).prodMk
        ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))
    exact hF.hasFDerivAt.comp_hasDerivAt x.2.1 hin
  have slice4_deriv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ((ℝ × ℝ) × (ℝ × ℝ)) → E) (x : (ℝ × ℝ) × (ℝ × ℝ)), DifferentiableAt ℝ F x →
      HasDerivAt (fun t => F (x.1, (x.2.1, t))) (fderiv ℝ F x e4) x.2.2 := by
    intro E _ _ F x hF
    have hin : HasDerivAt (fun t : ℝ => ((x.1.1, x.1.2), (x.2.1, t))) e4 x.2.2 :=
      ((hasDerivAt_const x.2.2 x.1.1).prodMk (hasDerivAt_const x.2.2 x.1.2)).prodMk
        ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2))
    exact hF.hasFDerivAt.comp_hasDerivAt x.2.2 hin

  have swap_int : ∀ (f : ℝ → ℝ → ℝ), Continuous (Function.uncurry f) →
      ∀ {a b c d : ℝ}, a ≤ b → c ≤ d →
      intervalIntegral (fun x => intervalIntegral (fun y => f x y) c d MeasureTheory.volume)
        a b MeasureTheory.volume =
      intervalIntegral (fun y => intervalIntegral (fun x => f x y) a b MeasureTheory.volume)
        c d MeasureTheory.volume := by
    intro f hf a b c d hab hcd
    simp_rw [intervalIntegral.integral_of_le hcd]
    apply MeasureTheory.intervalIntegral_integral_swap
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
    have hint : MeasureTheory.IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)
        MeasureTheory.volume := hf.continuousOn.integrableOn_compact hcomp
    refine hint.mono_set (Set.prod_mono ?_ Set.Ioc_subset_Icc_self)
    rw [Set.uIoc_of_le hab]
    exact Set.Ioc_subset_Icc_self

  
  have unit_sphere_cube_cancel : ∀ (U : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))),
      ContDiff ℝ (⊤ : ℕ∞) U →
      (∀ x, normSqP4 (U x) = 1) →
      (∀ r₁ s r₂ t : ℝ, U ((r₁, s + 2 * Real.pi), (r₂, t)) = U ((r₁, s), (r₂, t))) →
      (∀ r₁ s r₂ t : ℝ, U ((r₁, s), (r₂, t + 2 * Real.pi)) = U ((r₁, s), (r₂, t))) →
      (∀ s r₂ t : ℝ, U ((0, s), (r₂, t)) = U ((0, 0), (r₂, t))) →
      (∀ r₁ s t : ℝ, U ((r₁, s), (0, t)) = U ((r₁, s), (0, 0))) →
      intervalIntegral
        (fun r₂ => intervalIntegral
          (fun s => intervalIntegral
            (fun t => pullA1 U ((1, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume)
        0 1 MeasureTheory.volume +
      intervalIntegral
        (fun r₁ => intervalIntegral
          (fun s => intervalIntegral
            (fun t => pullA3 U ((r₁, s), (1, t))) 0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume)
        0 1 MeasureTheory.volume = 0 := by
    intro U hU hU_unit hU_per_s hU_per_t hU_ax1 hU_ax3
    have hfU : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ U) :=
      hU.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have hpd_smooth : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ U x e) :=
      fun e => (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) × (ℝ × ℝ)) e).contDiff.comp hfU
    have hA1_smooth : ContDiff ℝ (⊤ : ℕ∞) (pullA1 U) :=
      contDiff_det4P U (pd2 U) (pd3 U) (pd4 U) hU (hpd_smooth e2) (hpd_smooth e3) (hpd_smooth e4)
    have hA2_smooth : ContDiff ℝ (⊤ : ℕ∞) (pullA2 U) :=
      (contDiff_det4P U (pd1 U) (pd3 U) (pd4 U) hU (hpd_smooth e1) (hpd_smooth e3) (hpd_smooth e4)).neg
    have hA3_smooth : ContDiff ℝ (⊤ : ℕ∞) (pullA3 U) :=
      contDiff_det4P U (pd1 U) (pd2 U) (pd4 U) hU (hpd_smooth e1) (hpd_smooth e2) (hpd_smooth e4)
    have hA4_smooth : ContDiff ℝ (⊤ : ℕ∞) (pullA4 U) :=
      (contDiff_det4P U (pd1 U) (pd2 U) (pd3 U) hU (hpd_smooth e1) (hpd_smooth e2) (hpd_smooth e3)).neg
    have hpd_fderiv : ∀ e x,
        HasFDerivAt (fun y => fderiv ℝ U y e)
          ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) × (ℝ × ℝ)) e).comp (fderiv ℝ (fderiv ℝ U) x)) x := by
      intro e x
      exact (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) × (ℝ × ℝ)) e).hasFDerivAt.comp x
        (hfU.differentiable (by simp) x).hasFDerivAt
    have h_div : ∀ x,
        fderiv ℝ (pullA1 U) x e1 + fderiv ℝ (pullA2 U) x e2 +
        fderiv ℝ (pullA3 U) x e3 + fderiv ℝ (pullA4 U) x e4 = 0 := by
      intro x
      set D2 := fderiv ℝ (fderiv ℝ U) x
      have hsymm : ∀ a b, (D2 a) b = (D2 b) a := by
        have hs : IsSymmSndFDerivAt ℝ U x :=
          hU.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
        exact fun a b => hs.eq a b
      have hU_diff : DifferentiableAt ℝ U x := hU.differentiable (by simp) x
      have hpd_diff : ∀ e, DifferentiableAt ℝ (fun y => fderiv ℝ U y e) x :=
        fun e => (hpd_fderiv e x).differentiableAt
      have hpd_val : ∀ e a, fderiv ℝ (fun y => fderiv ℝ U y e) x a = (D2 a) e := by
        intro e a
        rw [(hpd_fderiv e x).fderiv]
        rfl
      have hs1_pd2 : HasDerivAt (fun r => pd2 U ((r, x.1.2), x.2)) ((D2 e1) e2) x.1.1 := by
        have h := slice1_deriv (fun y => fderiv ℝ U y e2) x (hpd_diff e2)
        rwa [hpd_val e2 e1] at h
      have hs1_pd3 : HasDerivAt (fun r => pd3 U ((r, x.1.2), x.2)) ((D2 e1) e3) x.1.1 := by
        have h := slice1_deriv (fun y => fderiv ℝ U y e3) x (hpd_diff e3)
        rwa [hpd_val e3 e1] at h
      have hs1_pd4 : HasDerivAt (fun r => pd4 U ((r, x.1.2), x.2)) ((D2 e1) e4) x.1.1 := by
        have h := slice1_deriv (fun y => fderiv ℝ U y e4) x (hpd_diff e4)
        rwa [hpd_val e4 e1] at h
      have hdA1 : fderiv ℝ (pullA1 U) x e1 =
          det4P (pd1 U x) (pd2 U x) (pd3 U x) (pd4 U x) +
          det4P (U x) ((D2 e1) e2) (pd3 U x) (pd4 U x) +
          det4P (U x) (pd2 U x) ((D2 e1) e3) (pd4 U x) +
          det4P (U x) (pd2 U x) (pd3 U x) ((D2 e1) e4) := by
        have lhs := slice1_deriv (pullA1 U) x (hA1_smooth.differentiable (by simp) x)
        have rhs := hasDerivAt_det4P _ _ _ _ _ _ _ _ x.1.1
          (slice1_deriv U x hU_diff) hs1_pd2 hs1_pd3 hs1_pd4
        exact lhs.unique rhs
      have hs2_pd1 : HasDerivAt (fun s => pd1 U ((x.1.1, s), x.2)) ((D2 e2) e1) x.1.2 := by
        have h := slice2_deriv (fun y => fderiv ℝ U y e1) x (hpd_diff e1)
        rwa [hpd_val e1 e2] at h
      have hs2_pd3 : HasDerivAt (fun s => pd3 U ((x.1.1, s), x.2)) ((D2 e2) e3) x.1.2 := by
        have h := slice2_deriv (fun y => fderiv ℝ U y e3) x (hpd_diff e3)
        rwa [hpd_val e3 e2] at h
      have hs2_pd4 : HasDerivAt (fun s => pd4 U ((x.1.1, s), x.2)) ((D2 e2) e4) x.1.2 := by
        have h := slice2_deriv (fun y => fderiv ℝ U y e4) x (hpd_diff e4)
        rwa [hpd_val e4 e2] at h
      have hdA2 : fderiv ℝ (pullA2 U) x e2 =
          -(det4P (pd2 U x) (pd1 U x) (pd3 U x) (pd4 U x) +
            det4P (U x) ((D2 e2) e1) (pd3 U x) (pd4 U x) +
            det4P (U x) (pd1 U x) ((D2 e2) e3) (pd4 U x) +
            det4P (U x) (pd1 U x) (pd3 U x) ((D2 e2) e4)) := by
        have lhs := slice2_deriv (pullA2 U) x (hA2_smooth.differentiable (by simp) x)
        have rhs : HasDerivAt (fun s => pullA2 U ((x.1.1, s), x.2)) _ x.1.2 :=
          (hasDerivAt_det4P _ _ _ _ _ _ _ _ x.1.2
            (slice2_deriv U x hU_diff) hs2_pd1 hs2_pd3 hs2_pd4).neg
        exact lhs.unique rhs
      have hs3_pd1 : HasDerivAt (fun r => pd1 U (x.1, (r, x.2.2))) ((D2 e3) e1) x.2.1 := by
        have h := slice3_deriv (fun y => fderiv ℝ U y e1) x (hpd_diff e1)
        rwa [hpd_val e1 e3] at h
      have hs3_pd2 : HasDerivAt (fun r => pd2 U (x.1, (r, x.2.2))) ((D2 e3) e2) x.2.1 := by
        have h := slice3_deriv (fun y => fderiv ℝ U y e2) x (hpd_diff e2)
        rwa [hpd_val e2 e3] at h
      have hs3_pd4 : HasDerivAt (fun r => pd4 U (x.1, (r, x.2.2))) ((D2 e3) e4) x.2.1 := by
        have h := slice3_deriv (fun y => fderiv ℝ U y e4) x (hpd_diff e4)
        rwa [hpd_val e4 e3] at h
      have hdA3 : fderiv ℝ (pullA3 U) x e3 =
          det4P (pd3 U x) (pd1 U x) (pd2 U x) (pd4 U x) +
          det4P (U x) ((D2 e3) e1) (pd2 U x) (pd4 U x) +
          det4P (U x) (pd1 U x) ((D2 e3) e2) (pd4 U x) +
          det4P (U x) (pd1 U x) (pd2 U x) ((D2 e3) e4) := by
        have lhs := slice3_deriv (pullA3 U) x (hA3_smooth.differentiable (by simp) x)
        have rhs := hasDerivAt_det4P _ _ _ _ _ _ _ _ x.2.1
          (slice3_deriv U x hU_diff) hs3_pd1 hs3_pd2 hs3_pd4
        exact lhs.unique rhs
      have hs4_pd1 : HasDerivAt (fun t => pd1 U (x.1, (x.2.1, t))) ((D2 e4) e1) x.2.2 := by
        have h := slice4_deriv (fun y => fderiv ℝ U y e1) x (hpd_diff e1)
        rwa [hpd_val e1 e4] at h
      have hs4_pd2 : HasDerivAt (fun t => pd2 U (x.1, (x.2.1, t))) ((D2 e4) e2) x.2.2 := by
        have h := slice4_deriv (fun y => fderiv ℝ U y e2) x (hpd_diff e2)
        rwa [hpd_val e2 e4] at h
      have hs4_pd3 : HasDerivAt (fun t => pd3 U (x.1, (x.2.1, t))) ((D2 e4) e3) x.2.2 := by
        have h := slice4_deriv (fun y => fderiv ℝ U y e3) x (hpd_diff e3)
        rwa [hpd_val e3 e4] at h
      have hdA4 : fderiv ℝ (pullA4 U) x e4 =
          -(det4P (pd4 U x) (pd1 U x) (pd2 U x) (pd3 U x) +
            det4P (U x) ((D2 e4) e1) (pd2 U x) (pd3 U x) +
            det4P (U x) (pd1 U x) ((D2 e4) e2) (pd3 U x) +
            det4P (U x) (pd1 U x) (pd2 U x) ((D2 e4) e3)) := by
        have lhs := slice4_deriv (pullA4 U) x (hA4_smooth.differentiable (by simp) x)
        have rhs : HasDerivAt (fun t => pullA4 U (x.1, (x.2.1, t))) _ x.2.2 :=
          (hasDerivAt_det4P _ _ _ _ _ _ _ _ x.2.2
            (slice4_deriv U x hU_diff) hs4_pd1 hs4_pd2 hs4_pd3).neg
        exact lhs.unique rhs
      rw [hdA1, hdA2, hdA3, hdA4,
          hsymm e2 e1, hsymm e3 e1, hsymm e3 e2, hsymm e4 e1, hsymm e4 e2, hsymm e4 e3]
      have h_lead2 : det4P (pd2 U x) (pd1 U x) (pd3 U x) (pd4 U x) =
          - det4P (pd1 U x) (pd2 U x) (pd3 U x) (pd4 U x) := det4_swap12 _ _ _ _
      have h_lead3 : det4P (pd3 U x) (pd1 U x) (pd2 U x) (pd4 U x) =
          det4P (pd1 U x) (pd2 U x) (pd3 U x) (pd4 U x) := by
        rw [det4_swap12, det4_swap23, neg_neg]
      have h_lead4 : det4P (pd4 U x) (pd1 U x) (pd2 U x) (pd3 U x) =
          - det4P (pd1 U x) (pd2 U x) (pd3 U x) (pd4 U x) := by
        rw [det4_swap12, det4_swap23, det4_swap34, neg_neg]
      have hm13 : det4P (U x) ((D2 e1) e3) (pd2 U x) (pd4 U x) =
          - det4P (U x) (pd2 U x) ((D2 e1) e3) (pd4 U x) := det4_swap23 _ _ _ _
      have hm14 : det4P (U x) ((D2 e1) e4) (pd2 U x) (pd3 U x) =
          det4P (U x) (pd2 U x) (pd3 U x) ((D2 e1) e4) := by
        rw [det4_swap23, det4_swap34, neg_neg]
      have hm24 : det4P (U x) (pd1 U x) ((D2 e2) e4) (pd3 U x) =
          - det4P (U x) (pd1 U x) (pd3 U x) ((D2 e2) e4) := det4_swap34 _ _ _ _
      have horth1 : innerP4 (U x) (pd1 U x) = 0 := by
        have h0 : HasDerivAt (fun r => normSqP4 (U ((r, x.1.2), x.2))) 0 x.1.1 := by
          simpa [hU_unit] using hasDerivAt_const x.1.1 (1 : ℝ)
        have h1 := hasDerivAt_normSqP4 _ _ x.1.1 (slice1_deriv U x hU_diff)
        linarith [h1.unique h0]
      have horth2 : innerP4 (U x) (pd2 U x) = 0 := by
        have h0 : HasDerivAt (fun s => normSqP4 (U ((x.1.1, s), x.2))) 0 x.1.2 := by
          simpa [hU_unit] using hasDerivAt_const x.1.2 (1 : ℝ)
        have h1 := hasDerivAt_normSqP4 _ _ x.1.2 (slice2_deriv U x hU_diff)
        linarith [h1.unique h0]
      have horth3 : innerP4 (U x) (pd3 U x) = 0 := by
        have h0 : HasDerivAt (fun r => normSqP4 (U (x.1, (r, x.2.2)))) 0 x.2.1 := by
          simpa [hU_unit] using hasDerivAt_const x.2.1 (1 : ℝ)
        have h1 := hasDerivAt_normSqP4 _ _ x.2.1 (slice3_deriv U x hU_diff)
        linarith [h1.unique h0]
      have horth4 : innerP4 (U x) (pd4 U x) = 0 := by
        have h0 : HasDerivAt (fun t => normSqP4 (U (x.1, (x.2.1, t)))) 0 x.2.2 := by
          simpa [hU_unit] using hasDerivAt_const x.2.2 (1 : ℝ)
        have h1 := hasDerivAt_normSqP4 _ _ x.2.2 (slice4_deriv U x hU_diff)
        linarith [h1.unique h0]
      have hdet0 : det4P (pd1 U x) (pd2 U x) (pd3 U x) (pd4 U x) = 0 := by
        have hcg := cramer_gram (U x) (pd1 U x) (pd2 U x) (pd3 U x) (pd4 U x)
        rw [hU_unit x, one_mul, horth1, horth2, horth3, horth4] at hcg
        linarith
      linarith [h_lead2, h_lead3, h_lead4, hm13, hm14, hm24, hdet0]
    have hA2_per : ∀ r₁ s r₂ t : ℝ,
        pullA2 U ((r₁, s + 2 * Real.pi), (r₂, t)) = pullA2 U ((r₁, s), (r₂, t)) := by
      intro r₁ s r₂ t
      set x' : (ℝ × ℝ) × (ℝ × ℝ) := ((r₁, s + 2 * Real.pi), (r₂, t))
      set x : (ℝ × ℝ) × (ℝ × ℝ) := ((r₁, s), (r₂, t))
      have h1 : pd1 U x' = pd1 U x := by
        dsimp only [pd1]
        rw [← (slice1_deriv U x' (hU.differentiable (by simp) x')).deriv,
            ← (slice1_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x', x, hU_per_s]
      have h3 : pd3 U x' = pd3 U x := by
        dsimp only [pd3]
        rw [← (slice3_deriv U x' (hU.differentiable (by simp) x')).deriv,
            ← (slice3_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x', x, hU_per_s]
      have h4 : pd4 U x' = pd4 U x := by
        dsimp only [pd4]
        rw [← (slice4_deriv U x' (hU.differentiable (by simp) x')).deriv,
            ← (slice4_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x', x, hU_per_s]
      dsimp only [pullA2]
      rw [h1, h3, h4]
      simp only [x', x, hU_per_s]
    have hA4_per : ∀ r₁ s r₂ t : ℝ,
        pullA4 U ((r₁, s), (r₂, t + 2 * Real.pi)) = pullA4 U ((r₁, s), (r₂, t)) := by
      intro r₁ s r₂ t
      set x' : (ℝ × ℝ) × (ℝ × ℝ) := ((r₁, s), (r₂, t + 2 * Real.pi))
      set x : (ℝ × ℝ) × (ℝ × ℝ) := ((r₁, s), (r₂, t))
      have h1 : pd1 U x' = pd1 U x := by
        dsimp only [pd1]
        rw [← (slice1_deriv U x' (hU.differentiable (by simp) x')).deriv,
            ← (slice1_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x', x, hU_per_t]
      have h2 : pd2 U x' = pd2 U x := by
        dsimp only [pd2]
        rw [← (slice2_deriv U x' (hU.differentiable (by simp) x')).deriv,
            ← (slice2_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x', x, hU_per_t]
      have h3 : pd3 U x' = pd3 U x := by
        dsimp only [pd3]
        rw [← (slice3_deriv U x' (hU.differentiable (by simp) x')).deriv,
            ← (slice3_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x', x, hU_per_t]
      dsimp only [pullA4]
      rw [h1, h2, h3]
      simp only [x', x, hU_per_t]
    have hA1_ax : ∀ s r₂ t : ℝ, pullA1 U ((0, s), (r₂, t)) = 0 := by
      intro s r₂ t
      set x : (ℝ × ℝ) × (ℝ × ℝ) := ((0, s), (r₂, t))
      have h2 : pd2 U x = 0 := by
        dsimp only [pd2]
        rw [← (slice2_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x, hU_ax1]
        exact deriv_const s (U ((0, 0), (r₂, t)))
      dsimp only [pullA1]
      rw [h2, det4_zero2]
    have hA3_ax : ∀ r₁ s t : ℝ, pullA3 U ((r₁, s), (0, t)) = 0 := by
      intro r₁ s t
      set x : (ℝ × ℝ) × (ℝ × ℝ) := ((r₁, s), (0, t))
      have h4 : pd4 U x = 0 := by
        dsimp only [pd4]
        rw [← (slice4_deriv U x (hU.differentiable (by simp) x)).deriv]
        simp only [x, hU_ax3]
        exact deriv_const t (U ((r₁, s), (0, 0)))
      dsimp only [pullA3]
      rw [h4, det4_zero4]
    let dA1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => fderiv ℝ (pullA1 U) x e1
    let dA2 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => fderiv ℝ (pullA2 U) x e2
    let dA3 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => fderiv ℝ (pullA3 U) x e3
    let dA4 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => fderiv ℝ (pullA4 U) x e4
    have hdA1_cont : Continuous dA1 :=
      ((ContinuousLinearMap.apply ℝ ℝ e1).contDiff.comp
        (hA1_smooth.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))).continuous
    have hdA2_cont : Continuous dA2 :=
      ((ContinuousLinearMap.apply ℝ ℝ e2).contDiff.comp
        (hA2_smooth.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))).continuous
    have hdA3_cont : Continuous dA3 :=
      ((ContinuousLinearMap.apply ℝ ℝ e3).contDiff.comp
        (hA3_smooth.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))).continuous
    have hdA4_cont : Continuous dA4 :=
      ((ContinuousLinearMap.apply ℝ ℝ e4).contDiff.comp
        (hA4_smooth.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))).continuous
    have int4_cont1 : ∀ (G : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ), Continuous G → ∀ a b : ℝ,
        Continuous (fun p : (ℝ × ℝ) × ℝ =>
          intervalIntegral (fun t => G ((p.1.1, p.1.2), (p.2, t))) a b MeasureTheory.volume) := by
      intro G hG a b
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
      exact hG.comp ((continuous_fst.fst.fst.prodMk continuous_fst.fst.snd).prodMk
        (continuous_fst.snd.prodMk continuous_snd))
    have int4_cont2 : ∀ (G : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ), Continuous G → ∀ a b c d : ℝ,
        Continuous (fun p : ℝ × ℝ =>
          intervalIntegral (fun s =>
            intervalIntegral (fun t => G ((p.1, s), (p.2, t))) a b MeasureTheory.volume)
          c d MeasureTheory.volume) := by
      intro G hG a b c d
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ c d
      exact (int4_cont1 G hG a b).comp
        ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
    have int4_cont3 : ∀ (G : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ), Continuous G → ∀ a b c d e f : ℝ,
        Continuous (fun r₁ : ℝ =>
          intervalIntegral (fun r₂ =>
            intervalIntegral (fun s =>
              intervalIntegral (fun t => G ((r₁, s), (r₂, t))) a b MeasureTheory.volume)
            c d MeasureTheory.volume)
          e f MeasureTheory.volume) := by
      intro G hG a b c d e f
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ e f
      exact (int4_cont2 G hG a b c d).comp (continuous_fst.prodMk continuous_snd)
    let I4 : (((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) → ℝ := fun G =>
      intervalIntegral (fun r₁ =>
        intervalIntegral (fun r₂ =>
          intervalIntegral (fun s =>
            intervalIntegral (fun t => G ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume)
        0 1 MeasureTheory.volume)
      0 1 MeasureTheory.volume
    have hI4_add : ∀ (G H : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ), Continuous G → Continuous H →
        I4 (fun x => G x + H x) = I4 G + I4 H := by
      intro G H hG hH
      dsimp only [I4]
      have h_step1 : ∀ r₁ r₂ s : ℝ,
          intervalIntegral (fun t => G ((r₁, s), (r₂, t)) + H ((r₁, s), (r₂, t)))
            0 (2 * Real.pi) MeasureTheory.volume =
          intervalIntegral (fun t => G ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume +
          intervalIntegral (fun t => H ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume := by
        intro r₁ r₂ s
        apply intervalIntegral.integral_add
        · exact (hG.comp ((continuous_const.prodMk continuous_const).prodMk
            (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
        · exact (hH.comp ((continuous_const.prodMk continuous_const).prodMk
            (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      simp_rw [h_step1]
      have h_step2 : ∀ r₁ r₂ : ℝ,
          intervalIntegral (fun s =>
            intervalIntegral (fun t => G ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume +
            intervalIntegral (fun t => H ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume =
          intervalIntegral (fun s =>
            intervalIntegral (fun t => G ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume +
          intervalIntegral (fun s =>
            intervalIntegral (fun t => H ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
        intro r₁ r₂
        apply intervalIntegral.integral_add
        · exact ((int4_cont1 G hG _ _).comp ((continuous_const.prodMk continuous_id).prodMk
            continuous_const)).intervalIntegrable _ _
        · exact ((int4_cont1 H hH _ _).comp ((continuous_const.prodMk continuous_id).prodMk
            continuous_const)).intervalIntegrable _ _
      simp_rw [h_step2]
      have h_step3 : ∀ r₁ : ℝ,
          intervalIntegral (fun r₂ =>
            intervalIntegral (fun s =>
              intervalIntegral (fun t => G ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume +
            intervalIntegral (fun s =>
              intervalIntegral (fun t => H ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume)
            0 1 MeasureTheory.volume =
          intervalIntegral (fun r₂ =>
            intervalIntegral (fun s =>
              intervalIntegral (fun t => G ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume)
            0 1 MeasureTheory.volume +
          intervalIntegral (fun r₂ =>
            intervalIntegral (fun s =>
              intervalIntegral (fun t => H ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume)
            0 1 MeasureTheory.volume := by
        intro r₁
        apply intervalIntegral.integral_add
        · exact ((int4_cont2 G hG _ _ _ _).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        · exact ((int4_cont2 H hH _ _ _ _).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      simp_rw [h_step3]
      apply intervalIntegral.integral_add
      · exact (int4_cont3 G hG _ _ _ _ _ _).intervalIntegrable _ _
      · exact (int4_cont3 H hH _ _ _ _ _ _).intervalIntegrable _ _
    have h_sum0 : I4 dA1 + I4 dA2 + I4 dA3 + I4 dA4 = 0 := by
      have h12 := hI4_add dA1 dA2 hdA1_cont hdA2_cont
      have h123 := hI4_add (fun x => dA1 x + dA2 x) dA3 (hdA1_cont.add hdA2_cont) hdA3_cont
      have h1234 := hI4_add (fun x => dA1 x + dA2 x + dA3 x) dA4
        ((hdA1_cont.add hdA2_cont).add hdA3_cont) hdA4_cont
      have hzero : I4 (fun x => dA1 x + dA2 x + dA3 x + dA4 x) = 0 := by
        dsimp only [I4, dA1, dA2, dA3, dA4]
        simp_rw [h_div, intervalIntegral.integral_zero]
      linarith
    have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have h_val4 : I4 dA4 = 0 := by
      dsimp only [I4]
      have hin : ∀ r₁ r₂ s : ℝ,
          intervalIntegral (fun t => dA4 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume = 0 := by
        intro r₁ r₂ s
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => pullA4 U ((r₁, s), (r₂, t)))
          (f' := fun t => dA4 ((r₁, s), (r₂, t)))
          (a := 0) (b := 2 * Real.pi)
          (fun t _ => slice4_deriv (pullA4 U) ((r₁, s), (r₂, t))
            (hA4_smooth.differentiable (by simp) _))
          ((hdA4_cont.comp ((continuous_const.prodMk continuous_const).prodMk
            (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        rw [hftc]
        have hp := hA4_per r₁ s r₂ 0
        rw [zero_add] at hp
        linarith
      simp_rw [hin, intervalIntegral.integral_zero]
    have h_val2 : I4 dA2 = 0 := by
      dsimp only [I4]
      have hswap : ∀ r₁ r₂ : ℝ,
          intervalIntegral (fun s =>
            intervalIntegral (fun t => dA2 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume =
          intervalIntegral (fun t =>
            intervalIntegral (fun s => dA2 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
        intro r₁ r₂
        refine swap_int (fun s t => dA2 ((r₁, s), (r₂, t))) ?_ h2pi_nonneg h2pi_nonneg
        exact hdA2_cont.comp ((continuous_const.prodMk continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd))
      simp_rw [hswap]
      have hin : ∀ r₁ r₂ t : ℝ,
          intervalIntegral (fun s => dA2 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume = 0 := by
        intro r₁ r₂ t
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => pullA2 U ((r₁, s), (r₂, t)))
          (f' := fun s => dA2 ((r₁, s), (r₂, t)))
          (a := 0) (b := 2 * Real.pi)
          (fun s _ => slice2_deriv (pullA2 U) ((r₁, s), (r₂, t))
            (hA2_smooth.differentiable (by simp) _))
          ((hdA2_cont.comp ((continuous_const.prodMk continuous_id).prodMk
            (continuous_const.prodMk continuous_const))).intervalIntegrable _ _)
        rw [hftc]
        have hp := hA2_per r₁ 0 r₂ t
        rw [zero_add] at hp
        linarith
      simp_rw [hin, intervalIntegral.integral_zero]
    have h_val3 : I4 dA3 =
        intervalIntegral (fun r₁ =>
          intervalIntegral (fun s =>
            intervalIntegral (fun t => pullA3 U ((r₁, s), (1, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume)
          0 1 MeasureTheory.volume := by
      dsimp only [I4]
      apply congrArg (fun fn => intervalIntegral fn 0 1 MeasureTheory.volume)
      ext r₁
      have hsw1 :
          intervalIntegral (fun r₂ =>
            intervalIntegral (fun s =>
              intervalIntegral (fun t => dA3 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume)
            0 1 MeasureTheory.volume =
          intervalIntegral (fun s =>
            intervalIntegral (fun r₂ =>
              intervalIntegral (fun t => dA3 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 1 MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
        refine swap_int (fun r₂ s =>
          intervalIntegral (fun t => dA3 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
          ?_ zero_le_one h2pi_nonneg
        exact (int4_cont1 dA3 hdA3_cont _ _).comp
          ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
      rw [hsw1]
      apply congrArg (fun fn => intervalIntegral fn 0 (2 * Real.pi) MeasureTheory.volume)
      ext s
      have hsw2 :
          intervalIntegral (fun r₂ =>
            intervalIntegral (fun t => dA3 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 1 MeasureTheory.volume =
          intervalIntegral (fun t =>
            intervalIntegral (fun r₂ => dA3 ((r₁, s), (r₂, t))) 0 1 MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
        refine swap_int (fun r₂ t => dA3 ((r₁, s), (r₂, t))) ?_ zero_le_one h2pi_nonneg
        exact hdA3_cont.comp ((continuous_const.prodMk continuous_const).prodMk
          (continuous_fst.prodMk continuous_snd))
      rw [hsw2]
      apply congrArg (fun fn => intervalIntegral fn 0 (2 * Real.pi) MeasureTheory.volume)
      ext t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r₂ => pullA3 U ((r₁, s), (r₂, t)))
        (f' := fun r₂ => dA3 ((r₁, s), (r₂, t)))
        (a := 0) (b := 1)
        (fun r₂ _ => slice3_deriv (pullA3 U) ((r₁, s), (r₂, t))
          (hA3_smooth.differentiable (by simp) _))
        ((hdA3_cont.comp ((continuous_const.prodMk continuous_const).prodMk
          (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
      rw [hftc, hA3_ax r₁ s t, sub_zero]
    have h_val1 : I4 dA1 =
        intervalIntegral (fun r₂ =>
          intervalIntegral (fun s =>
            intervalIntegral (fun t => pullA1 U ((1, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume)
          0 1 MeasureTheory.volume := by
      dsimp only [I4]
      have hsw0 :
          intervalIntegral (fun r₁ =>
            intervalIntegral (fun r₂ =>
              intervalIntegral (fun s =>
                intervalIntegral (fun t => dA1 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
                0 (2 * Real.pi) MeasureTheory.volume)
              0 1 MeasureTheory.volume)
            0 1 MeasureTheory.volume =
          intervalIntegral (fun r₂ =>
            intervalIntegral (fun r₁ =>
              intervalIntegral (fun s =>
                intervalIntegral (fun t => dA1 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
                0 (2 * Real.pi) MeasureTheory.volume)
              0 1 MeasureTheory.volume)
            0 1 MeasureTheory.volume := by
        refine swap_int (fun r₁ r₂ =>
          intervalIntegral (fun s =>
            intervalIntegral (fun t => dA1 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume)
          ?_ zero_le_one zero_le_one
        exact int4_cont2 dA1 hdA1_cont _ _ _ _
      rw [hsw0]
      apply congrArg (fun fn => intervalIntegral fn 0 1 MeasureTheory.volume)
      ext r₂
      have hsw1 :
          intervalIntegral (fun r₁ =>
            intervalIntegral (fun s =>
              intervalIntegral (fun t => dA1 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume)
            0 1 MeasureTheory.volume =
          intervalIntegral (fun s =>
            intervalIntegral (fun r₁ =>
              intervalIntegral (fun t => dA1 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
              0 1 MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
        refine swap_int (fun r₁ s =>
          intervalIntegral (fun t => dA1 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
          ?_ zero_le_one h2pi_nonneg
        exact (int4_cont1 dA1 hdA1_cont _ _).comp
          ((continuous_fst.prodMk continuous_snd).prodMk continuous_const)
      rw [hsw1]
      apply congrArg (fun fn => intervalIntegral fn 0 (2 * Real.pi) MeasureTheory.volume)
      ext s
      have hsw2 :
          intervalIntegral (fun r₁ =>
            intervalIntegral (fun t => dA1 ((r₁, s), (r₂, t))) 0 (2 * Real.pi) MeasureTheory.volume)
            0 1 MeasureTheory.volume =
          intervalIntegral (fun t =>
            intervalIntegral (fun r₁ => dA1 ((r₁, s), (r₂, t))) 0 1 MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
        refine swap_int (fun r₁ t => dA1 ((r₁, s), (r₂, t))) ?_ zero_le_one h2pi_nonneg
        exact hdA1_cont.comp ((continuous_fst.prodMk continuous_const).prodMk
          (continuous_const.prodMk continuous_snd))
      rw [hsw2]
      apply congrArg (fun fn => intervalIntegral fn 0 (2 * Real.pi) MeasureTheory.volume)
      ext t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r₁ => pullA1 U ((r₁, s), (r₂, t)))
        (f' := fun r₁ => dA1 ((r₁, s), (r₂, t)))
        (a := 0) (b := 1)
        (fun r₁ _ => slice1_deriv (pullA1 U) ((r₁, s), (r₂, t))
          (hA1_smooth.differentiable (by simp) _))
        ((hdA1_cont.comp ((continuous_id.prodMk continuous_const).prodMk
          (continuous_const.prodMk continuous_const))).intervalIntegrable _ _)
      rw [hftc, hA1_ax s r₂ t, sub_zero]
    linarith

  
  have face1_congr : ∀ (U V : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))),
      ContDiff ℝ (⊤ : ℕ∞) U → ContDiff ℝ (⊤ : ℕ∞) V →
      (∀ s r₂ t : ℝ, U ((1, s), (r₂, t)) = V ((1, s), (r₂, t))) →
      ∀ s r₂ t : ℝ, pullA1 U ((1, s), (r₂, t)) = pullA1 V ((1, s), (r₂, t)) := by
    intro U V hU hV hfg s r₂ t
    set x : (ℝ × ℝ) × (ℝ × ℝ) := ((1, s), (r₂, t))
    have h2 : pd2 U x = pd2 V x := by
      dsimp only [pd2]
      rw [← (slice2_deriv U x (hU.differentiable (by simp) x)).deriv,
          ← (slice2_deriv V x (hV.differentiable (by simp) x)).deriv]
      simp only [x, hfg]
    have h3 : pd3 U x = pd3 V x := by
      dsimp only [pd3]
      rw [← (slice3_deriv U x (hU.differentiable (by simp) x)).deriv,
          ← (slice3_deriv V x (hV.differentiable (by simp) x)).deriv]
      simp only [x, hfg]
    have h4 : pd4 U x = pd4 V x := by
      dsimp only [pd4]
      rw [← (slice4_deriv U x (hU.differentiable (by simp) x)).deriv,
          ← (slice4_deriv V x (hV.differentiable (by simp) x)).deriv]
      simp only [x, hfg]
    dsimp only [pullA1]
    rw [h2, h3, h4]
    simp only [x, hfg]

  have face3_congr : ∀ (U V : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))),
      ContDiff ℝ (⊤ : ℕ∞) U → ContDiff ℝ (⊤ : ℕ∞) V →
      (∀ r₁ s t : ℝ, U ((r₁, s), (1, t)) = V ((r₁, s), (1, t))) →
      ∀ r₁ s t : ℝ, pullA3 U ((r₁, s), (1, t)) = pullA3 V ((r₁, s), (1, t)) := by
    intro U V hU hV hfg r₁ s t
    set x : (ℝ × ℝ) × (ℝ × ℝ) := ((r₁, s), (1, t))
    have h1 : pd1 U x = pd1 V x := by
      dsimp only [pd1]
      rw [← (slice1_deriv U x (hU.differentiable (by simp) x)).deriv,
          ← (slice1_deriv V x (hV.differentiable (by simp) x)).deriv]
      simp only [x, hfg]
    have h2 : pd2 U x = pd2 V x := by
      dsimp only [pd2]
      rw [← (slice2_deriv U x (hU.differentiable (by simp) x)).deriv,
          ← (slice2_deriv V x (hV.differentiable (by simp) x)).deriv]
      simp only [x, hfg]
    have h4 : pd4 U x = pd4 V x := by
      dsimp only [pd4]
      rw [← (slice4_deriv U x (hU.differentiable (by simp) x)).deriv,
          ← (slice4_deriv V x (hV.differentiable (by simp) x)).deriv]
      simp only [x, hfg]
    dsimp only [pullA3]
    rw [h1, h2, h4]
    simp only [x, hfg]

  
  obtain ⟨E₁, E₂, hE₁_smooth, hE₂_smooth, h_disj_E, hE₁_nonneg, hE₂_nonneg, hE₁_bdry, hE₂_bdry⟩ :=
    h_disks
  let proj0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : R3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let proj2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  let toP4 : R3 × ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun q => ((proj0 q.1, proj1 q.1), (proj2 q.1, q.2))
  have htoP4_smooth : ContDiff ℝ (⊤ : ℕ∞) toP4 :=
    ((proj0.contDiff.comp contDiff_fst).prodMk (proj1.contDiff.comp contDiff_fst)).prodMk
      ((proj2.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have h_norm_r3 : ∀ w : R3, ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    intro w
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have h_r3_eq : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  let polarSin : ℝ → ℝ → ℝ × ℝ :=
    fun r θ => (Real.sin (Real.pi / 2 * r) * Real.cos θ, Real.sin (Real.pi / 2 * r) * Real.sin θ)
  have hpolar_mem : ∀ r θ : ℝ, polarSin r θ ∈ disk2 := by
    intro r θ
    change (Real.sin (Real.pi / 2 * r) * Real.cos θ) ^ 2 +
           (Real.sin (Real.pi / 2 * r) * Real.sin θ) ^ 2 ≤ 1
    calc (Real.sin (Real.pi / 2 * r) * Real.cos θ) ^ 2 +
           (Real.sin (Real.pi / 2 * r) * Real.sin θ) ^ 2
      _ = Real.sin (Real.pi / 2 * r) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = Real.sin (Real.pi / 2 * r) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 := by
        have h := Real.abs_sin_le_one (Real.pi / 2 * r)
        nlinarith [abs_nonneg (Real.sin (Real.pi / 2 * r)), sq_abs (Real.sin (Real.pi / 2 * r))]
  have hpolar_zero : ∀ θ : ℝ, polarSin 0 θ = (0, 0) := by
    intro θ; simp [polarSin]
  have hpolar_one : ∀ θ : ℝ, polarSin 1 θ = (Real.cos θ, Real.sin θ) := by
    intro θ; simp [polarSin, Real.sin_pi_div_two]
  have hpolar_per : ∀ r θ : ℝ, polarSin r (θ + 2 * Real.pi) = polarSin r θ := by
    intro r θ; simp [polarSin, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpolar_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => polarSin p.1 p.2) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.sin (Real.pi / 2 * p.1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
    exact (hs.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (hs.mul (Real.contDiff_sin.comp contDiff_snd))

  have h_curves_disj : ∀ s t : ℝ, γ₁ s ≠ γ₂ t := by
    intro s t heq
    have hd := h_disj_E (polarSin 1 s) (hpolar_mem 1 s) (polarSin 1 t) (hpolar_mem 1 t)
    rw [hpolar_one, hpolar_one, hE₁_bdry, hE₂_bdry, heq] at hd
    exact hd rfl

  
  let H_diff : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun x => toP4 (E₁ (polarSin x.1.1 x.1.2)) - toP4 (E₂ (polarSin x.2.1 x.2.2))
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H_diff :=
    (htoP4_smooth.comp (hE₁_smooth.comp (hpolar_smooth.comp contDiff_fst))).sub
      (htoP4_smooth.comp (hE₂_smooth.comp (hpolar_smooth.comp contDiff_snd)))
  have hH_pos : ∀ x, 0 < normSqP4 (H_diff x) := by
    intro x
    by_contra hle
    have h00 : (H_diff x).1.1 = 0 := by
      dsimp only [normSqP4] at hle
      nlinarith [sq_nonneg (H_diff x).1.1, sq_nonneg (H_diff x).1.2,
                 sq_nonneg (H_diff x).2.1, sq_nonneg (H_diff x).2.2]
    have h01 : (H_diff x).1.2 = 0 := by
      dsimp only [normSqP4] at hle
      nlinarith [sq_nonneg (H_diff x).1.1, sq_nonneg (H_diff x).1.2,
                 sq_nonneg (H_diff x).2.1, sq_nonneg (H_diff x).2.2]
    have h10 : (H_diff x).2.1 = 0 := by
      dsimp only [normSqP4] at hle
      nlinarith [sq_nonneg (H_diff x).1.1, sq_nonneg (H_diff x).1.2,
                 sq_nonneg (H_diff x).2.1, sq_nonneg (H_diff x).2.2]
    have h11 : (H_diff x).2.2 = 0 := by
      dsimp only [normSqP4] at hle
      nlinarith [sq_nonneg (H_diff x).1.1, sq_nonneg (H_diff x).1.2,
                 sq_nonneg (H_diff x).2.1, sq_nonneg (H_diff x).2.2]
    dsimp only [H_diff, toP4, proj0, proj1, proj2, EuclideanSpace.proj] at h00 h01 h10 h11
    have heq1 : (E₁ (polarSin x.1.1 x.1.2)).1 = (E₂ (polarSin x.2.1 x.2.2)).1 :=
      h_r3_eq _ _ (sub_eq_zero.mp h00) (sub_eq_zero.mp h01) (sub_eq_zero.mp h10)
    have heq2 : (E₁ (polarSin x.1.1 x.1.2)).2 = (E₂ (polarSin x.2.1 x.2.2)).2 :=
      sub_eq_zero.mp h11
    exact h_disj_E _ (hpolar_mem x.1.1 x.1.2) _ (hpolar_mem x.2.1 x.2.2) (Prod.ext heq1 heq2)
  have hnormH_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => normSqP4 (H_diff x)) :=
    (((hH_smooth.fst.fst.pow 2).add (hH_smooth.fst.snd.pow 2)).add
      (hH_smooth.snd.fst.pow 2)).add (hH_smooth.snd.snd.pow 2)
  let invNormH : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => (Real.sqrt (normSqP4 (H_diff x)))⁻¹
  have hinvNormH_smooth : ContDiff ℝ (⊤ : ℕ∞) invNormH :=
    (hnormH_smooth.sqrt (fun x => ne_of_gt (hH_pos x))).inv
      (fun x => ne_of_gt (Real.sqrt_pos.mpr (hH_pos x)))
  obtain ⟨U_main, hU_main_def⟩ :
      ∃ U_main : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ),
        U_main = fun x => invNormH x • H_diff x := ⟨_, rfl⟩
  have hU_main_smooth : ContDiff ℝ (⊤ : ℕ∞) U_main := by
    rw [hU_main_def]; exact hinvNormH_smooth.smul hH_smooth
  have hU_main_unit : ∀ x, normSqP4 (U_main x) = 1 := by
    intro x
    rw [hU_main_def]
    have hpos := hH_pos x
    have hsq : Real.sqrt (normSqP4 (H_diff x)) ^ 2 = normSqP4 (H_diff x) :=
      Real.sq_sqrt (le_of_lt hpos)
    have hcalc : normSqP4 (invNormH x • H_diff x) = invNormH x ^ 2 * normSqP4 (H_diff x) := by
      simp only [normSqP4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hcalc]
    dsimp only [invNormH]
    rw [inv_pow, hsq, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hU_main_per_s : ∀ r₁ s r₂ t : ℝ,
      U_main ((r₁, s + 2 * Real.pi), (r₂, t)) = U_main ((r₁, s), (r₂, t)) := by
    intro r₁ s r₂ t; rw [hU_main_def]; dsimp only [invNormH, H_diff]; rw [hpolar_per]
  have hU_main_per_t : ∀ r₁ s r₂ t : ℝ,
      U_main ((r₁, s), (r₂, t + 2 * Real.pi)) = U_main ((r₁, s), (r₂, t)) := by
    intro r₁ s r₂ t; rw [hU_main_def]; dsimp only [invNormH, H_diff]; rw [hpolar_per]
  have hU_main_ax1 : ∀ s r₂ t : ℝ, U_main ((0, s), (r₂, t)) = U_main ((0, 0), (r₂, t)) := by
    intro s r₂ t; rw [hU_main_def]; dsimp only [invNormH, H_diff]; rw [hpolar_zero, hpolar_zero]
  have hU_main_ax3 : ∀ r₁ s t : ℝ, U_main ((r₁, s), (0, t)) = U_main ((r₁, s), (0, 0)) := by
    intro r₁ s t; rw [hU_main_def]; dsimp only [invNormH, H_diff]; rw [hpolar_zero, hpolar_zero]

  
  let u_s : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun x => U_main ((1, x.1.2), x.2)
  have hu_s_smooth : ContDiff ℝ (⊤ : ℕ∞) u_s :=
    hU_main_smooth.comp ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
  have hu_s_nonpos : ∀ x, (u_s x).2.2 ≤ 0 := by
    intro x
    dsimp only [u_s]
    rw [hU_main_def]
    have hinv_nonneg : 0 ≤ invNormH ((1, x.1.2), x.2) :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hh2 : (H_diff ((1, x.1.2), x.2)).2.2 ≤ 0 := by
      dsimp only [H_diff, toP4]
      rw [hpolar_one, hE₁_bdry]
      have hge := hE₂_nonneg _ (hpolar_mem x.2.1 x.2.2)
      simp only [Prod.snd_sub]
      linarith
    change invNormH ((1, x.1.2), x.2) * (H_diff ((1, x.1.2), x.2)).2.2 ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hinv_nonneg hh2
  let c_s : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => (1 - (u_s x).2.2)⁻¹
  have hc_s_smooth : ContDiff ℝ (⊤ : ℕ∞) c_s :=
    (contDiff_const.sub hu_s_smooth.snd.snd).inv (fun x => by linarith [hu_s_nonpos x])
  let ξ_s0 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => c_s x * (u_s x).1.1
  let ξ_s1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => c_s x * (u_s x).1.2
  let ξ_s2 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => c_s x * (u_s x).2.1
  let ρ_s : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => ξ_s0 x ^ 2 + ξ_s1 x ^ 2 + ξ_s2 x ^ 2
  let den_s : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => 1 + x.1.1 ^ 2 * ρ_s x
  have hden_s_pos : ∀ x, 0 < den_s x := by
    intro x; dsimp only [den_s, ρ_s]; positivity
  obtain ⟨U_south, hU_south_def⟩ :
      ∃ U_south : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ),
        U_south = fun x =>
          (((2 * x.1.1 / den_s x) * ξ_s0 x, (2 * x.1.1 / den_s x) * ξ_s1 x),
           ((2 * x.1.1 / den_s x) * ξ_s2 x, (x.1.1 ^ 2 * ρ_s x - 1) / den_s x)) := ⟨_, rfl⟩
  have hU_south_smooth : ContDiff ℝ (⊤ : ℕ∞) U_south := by
    rw [hU_south_def]
    have hξ0 : ContDiff ℝ (⊤ : ℕ∞) ξ_s0 := hc_s_smooth.mul hu_s_smooth.fst.fst
    have hξ1 : ContDiff ℝ (⊤ : ℕ∞) ξ_s1 := hc_s_smooth.mul hu_s_smooth.fst.snd
    have hξ2 : ContDiff ℝ (⊤ : ℕ∞) ξ_s2 := hc_s_smooth.mul hu_s_smooth.snd.fst
    have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ_s := ((hξ0.pow 2).add (hξ1.pow 2)).add (hξ2.pow 2)
    have hden : ContDiff ℝ (⊤ : ℕ∞) den_s :=
      contDiff_const.add ((contDiff_fst.fst.pow 2).mul hρ)
    have hfac : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => 2 * x.1.1 / den_s x) :=
      (contDiff_const.mul contDiff_fst.fst).div hden (fun x => ne_of_gt (hden_s_pos x))
    have hlast : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1 ^ 2 * ρ_s x - 1) / den_s x) :=
      (((contDiff_fst.fst.pow 2).mul hρ).sub contDiff_const).div hden
        (fun x => ne_of_gt (hden_s_pos x))
    exact ((hfac.mul hξ0).prodMk (hfac.mul hξ1)).prodMk ((hfac.mul hξ2).prodMk hlast)
  have hU_south_unit : ∀ x, normSqP4 (U_south x) = 1 := by
    intro x
    rw [hU_south_def]
    have hne : den_s x ≠ 0 := ne_of_gt (hden_s_pos x)
    dsimp only [normSqP4, den_s, ρ_s] at hne ⊢
    field_simp [hne]
    ring
  have hU_south_per_s : ∀ σ s r₂ t : ℝ,
      U_south ((σ, s + 2 * Real.pi), (r₂, t)) = U_south ((σ, s), (r₂, t)) := by
    intro σ s r₂ t
    rw [hU_south_def]
    dsimp only [den_s, ρ_s, ξ_s0, ξ_s1, ξ_s2, c_s, u_s]
    rw [hU_main_per_s]
  have hU_south_per_t : ∀ σ s r₂ t : ℝ,
      U_south ((σ, s), (r₂, t + 2 * Real.pi)) = U_south ((σ, s), (r₂, t)) := by
    intro σ s r₂ t
    rw [hU_south_def]
    dsimp only [den_s, ρ_s, ξ_s0, ξ_s1, ξ_s2, c_s, u_s]
    rw [hU_main_per_t]
  have hU_south_ax1 : ∀ s r₂ t : ℝ, U_south ((0, s), (r₂, t)) = U_south ((0, 0), (r₂, t)) := by
    intro s r₂ t
    rw [hU_south_def]
    simp [den_s]
  have hU_south_ax3 : ∀ σ s t : ℝ, U_south ((σ, s), (0, t)) = U_south ((σ, s), (0, 0)) := by
    intro σ s t
    rw [hU_south_def]
    dsimp only [den_s, ρ_s, ξ_s0, ξ_s1, ξ_s2, c_s, u_s]
    rw [hU_main_ax3]
  have hU_south_face1 : ∀ s r₂ t : ℝ, U_south ((1, s), (r₂, t)) = U_main ((1, s), (r₂, t)) := by
    intro s r₂ t
    set u := U_main ((1, s), (r₂, t))
    have hu : u.1.1 ^ 2 + u.1.2 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1 := hU_main_unit ((1, s), (r₂, t))
    have h1mu : 0 < 1 - u.2.2 := by
      have := hu_s_nonpos ((1, s), (r₂, t))
      dsimp only [u_s] at this
      linarith
    have h1mu_ne : 1 - u.2.2 ≠ 0 := ne_of_gt h1mu
    have hρ_eq : ρ_s ((1, s), (r₂, t)) = (1 + u.2.2) / (1 - u.2.2) := by
      dsimp only [ρ_s, ξ_s0, ξ_s1, ξ_s2, c_s, u_s]
      change ((1 - u.2.2)⁻¹ * u.1.1) ^ 2 + ((1 - u.2.2)⁻¹ * u.1.2) ^ 2 +
             ((1 - u.2.2)⁻¹ * u.2.1) ^ 2 = (1 + u.2.2) / (1 - u.2.2)
      field_simp [h1mu_ne]
      linear_combination hu
    rw [hU_south_def]
    dsimp only [den_s]
    rw [hρ_eq]
    dsimp only [ξ_s0, ξ_s1, ξ_s2, c_s, u_s]
    change (((2 * 1 / (1 + 1 ^ 2 * ((1 + u.2.2) / (1 - u.2.2)))) * ((1 - u.2.2)⁻¹ * u.1.1),
             (2 * 1 / (1 + 1 ^ 2 * ((1 + u.2.2) / (1 - u.2.2)))) * ((1 - u.2.2)⁻¹ * u.1.2)),
            ((2 * 1 / (1 + 1 ^ 2 * ((1 + u.2.2) / (1 - u.2.2)))) * ((1 - u.2.2)⁻¹ * u.2.1),
             (1 ^ 2 * ((1 + u.2.2) / (1 - u.2.2)) - 1) /
               (1 + 1 ^ 2 * ((1 + u.2.2) / (1 - u.2.2))))) = u
    have hden2 : 1 - u.2.2 + (1 + u.2.2) ≠ 0 := by norm_num
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      (field_simp [h1mu_ne, hden2]; ring)

  
  let u_n : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun x => U_main (x.1, (1, x.2.2))
  have hu_n_smooth : ContDiff ℝ (⊤ : ℕ∞) u_n :=
    hU_main_smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd))
  have hu_n_nonneg : ∀ x, 0 ≤ (u_n x).2.2 := by
    intro x
    dsimp only [u_n]
    rw [hU_main_def]
    have hinv_nonneg : 0 ≤ invNormH (x.1, (1, x.2.2)) :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hh2 : 0 ≤ (H_diff (x.1, (1, x.2.2))).2.2 := by
      dsimp only [H_diff, toP4]
      rw [hpolar_one, hE₂_bdry]
      have hge := hE₁_nonneg _ (hpolar_mem x.1.1 x.1.2)
      simp only [Prod.snd_sub]
      linarith
    change 0 ≤ invNormH (x.1, (1, x.2.2)) * (H_diff (x.1, (1, x.2.2))).2.2
    exact mul_nonneg hinv_nonneg hh2
  let c_n : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => (1 + (u_n x).2.2)⁻¹
  have hc_n_smooth : ContDiff ℝ (⊤ : ℕ∞) c_n :=
    (contDiff_const.add hu_n_smooth.snd.snd).inv (fun x => by linarith [hu_n_nonneg x])
  let ξ_n0 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => c_n x * (u_n x).1.1
  let ξ_n1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => c_n x * (u_n x).1.2
  let ξ_n2 : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => c_n x * (u_n x).2.1
  let ρ_n : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => ξ_n0 x ^ 2 + ξ_n1 x ^ 2 + ξ_n2 x ^ 2
  let den_n : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun x => 1 + x.2.1 ^ 2 * ρ_n x
  have hden_n_pos : ∀ x, 0 < den_n x := by
    intro x; dsimp only [den_n, ρ_n]; positivity
  obtain ⟨U_north, hU_north_def⟩ :
      ∃ U_north : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ),
        U_north = fun x =>
          (((2 * x.2.1 / den_n x) * ξ_n0 x, (2 * x.2.1 / den_n x) * ξ_n1 x),
           ((2 * x.2.1 / den_n x) * ξ_n2 x, (1 - x.2.1 ^ 2 * ρ_n x) / den_n x)) := ⟨_, rfl⟩
  have hU_north_smooth : ContDiff ℝ (⊤ : ℕ∞) U_north := by
    rw [hU_north_def]
    have hξ0 : ContDiff ℝ (⊤ : ℕ∞) ξ_n0 := hc_n_smooth.mul hu_n_smooth.fst.fst
    have hξ1 : ContDiff ℝ (⊤ : ℕ∞) ξ_n1 := hc_n_smooth.mul hu_n_smooth.fst.snd
    have hξ2 : ContDiff ℝ (⊤ : ℕ∞) ξ_n2 := hc_n_smooth.mul hu_n_smooth.snd.fst
    have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ_n := ((hξ0.pow 2).add (hξ1.pow 2)).add (hξ2.pow 2)
    have hden : ContDiff ℝ (⊤ : ℕ∞) den_n :=
      contDiff_const.add ((contDiff_snd.fst.pow 2).mul hρ)
    have hfac : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => 2 * x.2.1 / den_n x) :=
      (contDiff_const.mul contDiff_snd.fst).div hden (fun x => ne_of_gt (hden_n_pos x))
    have hlast : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (1 - x.2.1 ^ 2 * ρ_n x) / den_n x) :=
      (contDiff_const.sub ((contDiff_snd.fst.pow 2).mul hρ)).div hden
        (fun x => ne_of_gt (hden_n_pos x))
    exact ((hfac.mul hξ0).prodMk (hfac.mul hξ1)).prodMk ((hfac.mul hξ2).prodMk hlast)
  have hU_north_unit : ∀ x, normSqP4 (U_north x) = 1 := by
    intro x
    rw [hU_north_def]
    have hne : den_n x ≠ 0 := ne_of_gt (hden_n_pos x)
    dsimp only [normSqP4, den_n, ρ_n] at hne ⊢
    field_simp [hne]
    ring
  have hU_north_per_s : ∀ r₁ s σ t : ℝ,
      U_north ((r₁, s + 2 * Real.pi), (σ, t)) = U_north ((r₁, s), (σ, t)) := by
    intro r₁ s σ t
    rw [hU_north_def]
    dsimp only [den_n, ρ_n, ξ_n0, ξ_n1, ξ_n2, c_n, u_n]
    rw [hU_main_per_s]
  have hU_north_per_t : ∀ r₁ s σ t : ℝ,
      U_north ((r₁, s), (σ, t + 2 * Real.pi)) = U_north ((r₁, s), (σ, t)) := by
    intro r₁ s σ t
    rw [hU_north_def]
    dsimp only [den_n, ρ_n, ξ_n0, ξ_n1, ξ_n2, c_n, u_n]
    rw [hU_main_per_t]
  have hU_north_ax1 : ∀ s σ t : ℝ, U_north ((0, s), (σ, t)) = U_north ((0, 0), (σ, t)) := by
    intro s σ t
    rw [hU_north_def]
    dsimp only [den_n, ρ_n, ξ_n0, ξ_n1, ξ_n2, c_n, u_n]
    rw [hU_main_ax1]
  have hU_north_ax3 : ∀ r₁ s t : ℝ, U_north ((r₁, s), (0, t)) = U_north ((r₁, s), (0, 0)) := by
    intro r₁ s t
    rw [hU_north_def]
    simp [den_n]
  have hU_north_face3 : ∀ r₁ s t : ℝ, U_north ((r₁, s), (1, t)) = U_main ((r₁, s), (1, t)) := by
    intro r₁ s t
    set u := U_main ((r₁, s), (1, t))
    have hu : u.1.1 ^ 2 + u.1.2 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1 := hU_main_unit ((r₁, s), (1, t))
    have h1pu : 0 < 1 + u.2.2 := by
      have := hu_n_nonneg ((r₁, s), (1, t))
      dsimp only [u_n] at this
      linarith
    have h1pu_ne : 1 + u.2.2 ≠ 0 := ne_of_gt h1pu
    have hρ_eq : ρ_n ((r₁, s), (1, t)) = (1 - u.2.2) / (1 + u.2.2) := by
      dsimp only [ρ_n, ξ_n0, ξ_n1, ξ_n2, c_n, u_n]
      change ((1 + u.2.2)⁻¹ * u.1.1) ^ 2 + ((1 + u.2.2)⁻¹ * u.1.2) ^ 2 +
             ((1 + u.2.2)⁻¹ * u.2.1) ^ 2 = (1 - u.2.2) / (1 + u.2.2)
      field_simp [h1pu_ne]
      linear_combination hu
    rw [hU_north_def]
    dsimp only [den_n]
    rw [hρ_eq]
    dsimp only [ξ_n0, ξ_n1, ξ_n2, c_n, u_n]
    change (((2 * 1 / (1 + 1 ^ 2 * ((1 - u.2.2) / (1 + u.2.2)))) * ((1 + u.2.2)⁻¹ * u.1.1),
             (2 * 1 / (1 + 1 ^ 2 * ((1 - u.2.2) / (1 + u.2.2)))) * ((1 + u.2.2)⁻¹ * u.1.2)),
            ((2 * 1 / (1 + 1 ^ 2 * ((1 - u.2.2) / (1 + u.2.2)))) * ((1 + u.2.2)⁻¹ * u.2.1),
             (1 - 1 ^ 2 * ((1 - u.2.2) / (1 + u.2.2))) /
               (1 + 1 ^ 2 * ((1 - u.2.2) / (1 + u.2.2))))) = u
    have hden2 : 1 + u.2.2 + (1 - u.2.2) ≠ 0 := by norm_num
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      (field_simp [h1pu_ne, hden2]; ring)

  
  let R_vec : ℝ → ℝ → R3 := fun s t => γ₁ s - γ₂ t
  have hR_pos : ∀ s t : ℝ, 0 < ‖R_vec s t‖ :=
    fun s t => norm_pos_iff.mpr (sub_ne_zero.mpr (h_curves_disj s t))
  let c_chord : ℝ → ℝ → ℝ := fun s t => (‖R_vec s t‖)⁻¹
  have hc_chord_eq : ∀ s t : ℝ,
      c_chord s t =
        (Real.sqrt ((R_vec s t 0) ^ 2 + (R_vec s t 1) ^ 2 + (R_vec s t 2) ^ 2))⁻¹ := by
    intro s t
    dsimp only [c_chord]
    rw [← h_norm_r3 (R_vec s t), Real.sqrt_sq (norm_nonneg _)]
  have hc_chord_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => c_chord p.1 p.2) := by
    have hR0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => R_vec p.1 p.2 0) :=
      (proj0.contDiff.comp (hγ₁_smooth.comp contDiff_fst)).sub
        (proj0.contDiff.comp (hγ₂_smooth.comp contDiff_snd))
    have hR1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => R_vec p.1 p.2 1) :=
      (proj1.contDiff.comp (hγ₁_smooth.comp contDiff_fst)).sub
        (proj1.contDiff.comp (hγ₂_smooth.comp contDiff_snd))
    have hR2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => R_vec p.1 p.2 2) :=
      (proj2.contDiff.comp (hγ₁_smooth.comp contDiff_fst)).sub
        (proj2.contDiff.comp (hγ₂_smooth.comp contDiff_snd))
    have hsq : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (R_vec p.1 p.2 0) ^ 2 + (R_vec p.1 p.2 1) ^ 2 + (R_vec p.1 p.2 2) ^ 2) :=
      ((hR0.pow 2).add (hR1.pow 2)).add (hR2.pow 2)
    have hsq_pos : ∀ p : ℝ × ℝ,
        0 < (R_vec p.1 p.2 0) ^ 2 + (R_vec p.1 p.2 1) ^ 2 + (R_vec p.1 p.2 2) ^ 2 := by
      intro p; rw [← h_norm_r3]; exact sq_pos_of_pos (hR_pos p.1 p.2)
    have h_eq_fn : (fun p : ℝ × ℝ => c_chord p.1 p.2) =
        (fun p : ℝ × ℝ =>
          (Real.sqrt ((R_vec p.1 p.2 0) ^ 2 + (R_vec p.1 p.2 1) ^ 2 + (R_vec p.1 p.2 2) ^ 2))⁻¹) := by
      ext p; exact hc_chord_eq p.1 p.2
    rw [h_eq_fn]
    exact (hsq.sqrt (fun p => ne_of_gt (hsq_pos p))).inv
      (fun p => ne_of_gt (Real.sqrt_pos.mpr (hsq_pos p)))

  let α_cap : ℝ → ℝ := fun σ => 2 * σ / (1 + σ ^ 2)
  let β_cap : ℝ → ℝ := fun σ => (σ ^ 2 - 1) / (1 + σ ^ 2)
  have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α_cap :=
    (contDiff_const.mul contDiff_id).div
      (contDiff_const.add (contDiff_id.pow 2)) (fun σ => by positivity)
  have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β_cap :=
    ((contDiff_id.pow 2).sub contDiff_const).div
      (contDiff_const.add (contDiff_id.pow 2)) (fun σ => by positivity)

  let w_hat0 : ℝ → ℝ → ℝ := fun s t => c_chord s t * R_vec s t 0
  let w_hat1 : ℝ → ℝ → ℝ := fun s t => c_chord s t * R_vec s t 1
  let w_hat2 : ℝ → ℝ → ℝ := fun s t => c_chord s t * R_vec s t 2
  have hw0_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => w_hat0 p.1 p.2) :=
    hc_chord_smooth.mul ((proj0.contDiff.comp (hγ₁_smooth.comp contDiff_fst)).sub
      (proj0.contDiff.comp (hγ₂_smooth.comp contDiff_snd)))
  have hw1_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => w_hat1 p.1 p.2) :=
    hc_chord_smooth.mul ((proj1.contDiff.comp (hγ₁_smooth.comp contDiff_fst)).sub
      (proj1.contDiff.comp (hγ₂_smooth.comp contDiff_snd)))
  have hw2_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => w_hat2 p.1 p.2) :=
    hc_chord_smooth.mul ((proj2.contDiff.comp (hγ₁_smooth.comp contDiff_fst)).sub
      (proj2.contDiff.comp (hγ₂_smooth.comp contDiff_snd)))

  obtain ⟨W_south, hW_south_def⟩ :
      ∃ W_south : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ),
        W_south = fun x =>
          ((α_cap x.1.1 * w_hat0 x.1.2 x.2.2, α_cap x.1.1 * w_hat1 x.1.2 x.2.2),
           (α_cap x.1.1 * w_hat2 x.1.2 x.2.2, β_cap x.1.1)) := ⟨_, rfl⟩
  obtain ⟨W_north, hW_north_def⟩ :
      ∃ W_north : ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × (ℝ × ℝ),
        W_north = fun x =>
          ((α_cap x.2.1 * w_hat0 x.1.2 x.2.2, α_cap x.2.1 * w_hat1 x.1.2 x.2.2),
           (α_cap x.2.1 * w_hat2 x.1.2 x.2.2, - β_cap x.2.1)) := ⟨_, rfl⟩
  have hW_south_smooth : ContDiff ℝ (⊤ : ℕ∞) W_south := by
    rw [hW_south_def]
    have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.2, x.2.2)) :=
      contDiff_fst.snd.prodMk contDiff_snd.snd
    have hαx : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => α_cap x.1.1) :=
      hα_smooth.comp contDiff_fst.fst
    have hβx : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => β_cap x.1.1) :=
      hβ_smooth.comp contDiff_fst.fst
    exact ((hαx.mul (hw0_smooth.comp hpair)).prodMk (hαx.mul (hw1_smooth.comp hpair))).prodMk
      ((hαx.mul (hw2_smooth.comp hpair)).prodMk hβx)
  have hW_north_smooth : ContDiff ℝ (⊤ : ℕ∞) W_north := by
    rw [hW_north_def]
    have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.2, x.2.2)) :=
      contDiff_fst.snd.prodMk contDiff_snd.snd
    have hαx : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => α_cap x.2.1) :=
      hα_smooth.comp contDiff_snd.fst
    have hβx : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => - β_cap x.2.1) :=
      (hβ_smooth.comp contDiff_snd.fst).neg
    exact ((hαx.mul (hw0_smooth.comp hpair)).prodMk (hαx.mul (hw1_smooth.comp hpair))).prodMk
      ((hαx.mul (hw2_smooth.comp hpair)).prodMk hβx)

  
  have hU_main_11 : ∀ s t : ℝ,
      U_main ((1, s), (1, t)) = ((w_hat0 s t, w_hat1 s t), (w_hat2 s t, 0)) := by
    intro s t
    have hH11 : H_diff ((1, s), (1, t)) = ((R_vec s t 0, R_vec s t 1), (R_vec s t 2, 0)) := by
      dsimp only [H_diff, toP4, R_vec]
      rw [hpolar_one, hpolar_one, hE₁_bdry, hE₂_bdry]
      ext <;> simp [proj0, proj1, proj2]
    have hinv11 : invNormH ((1, s), (1, t)) = c_chord s t := by
      dsimp only [invNormH]
      rw [hH11]
      dsimp only [normSqP4]
      rw [zero_pow two_ne_zero, add_zero, ← hc_chord_eq s t]
    rw [hU_main_def]
    dsimp only
    rw [hH11, hinv11]
    ext <;> simp [w_hat0, w_hat1, w_hat2]

  have hw_hat_unit : ∀ s t : ℝ, w_hat0 s t ^ 2 + w_hat1 s t ^ 2 + w_hat2 s t ^ 2 = 1 := by
    intro s t
    have hu := hU_main_unit ((1, s), (1, t))
    rw [hU_main_11] at hu
    dsimp only [normSqP4] at hu
    linarith

  have hU_south_face3 : ∀ σ s t : ℝ,
      U_south ((σ, s), (1, t)) = W_south ((σ, s), (1, t)) := by
    intro σ s t
    rw [hU_south_def, hW_south_def]
    dsimp only [den_s, ρ_s, ξ_s0, ξ_s1, ξ_s2, c_s, u_s, α_cap, β_cap]
    rw [hU_main_11]
    dsimp only
    simp only [sub_zero, inv_one, one_mul, hw_hat_unit, mul_one]

  have hU_north_face1 : ∀ s σ t : ℝ,
      U_north ((1, s), (σ, t)) = W_north ((1, s), (σ, t)) := by
    intro s σ t
    rw [hU_north_def, hW_north_def]
    dsimp only [den_n, ρ_n, ξ_n0, ξ_n1, ξ_n2, c_n, u_n, α_cap, β_cap]
    rw [hU_main_11]
    dsimp only
    simp only [add_zero, inv_one, one_mul, hw_hat_unit, mul_one]
    ext <;> ring

  
  have hderiv_γ1 : ∀ (s : ℝ) (i : Fin 3), deriv (fun s' => γ₁ s' i) s = (deriv γ₁ s) i := by
    intro s i
    let pi : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (pi.hasFDerivAt.comp_hasDerivAt s (hγ₁_smooth.differentiable (by simp) s).hasDerivAt).deriv
  have hderiv_γ2 : ∀ (t : ℝ) (i : Fin 3), deriv (fun t' => γ₂ t' i) t = (deriv γ₂ t) i := by
    intro t i
    let pi : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (pi.hasFDerivAt.comp_hasDerivAt t (hγ₂_smooth.differentiable (by simp) t).hasDerivAt).deriv

  have hα_deriv : ∀ σ : ℝ, HasDerivAt α_cap (2 * (1 - σ ^ 2) / (1 + σ ^ 2) ^ 2) σ := by
    intro σ
    have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 σ :=
      ((hasDerivAt_id σ).const_mul (2 : ℝ)).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * σ) σ :=
      ((hasDerivAt_id σ).pow 2).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * σ) σ :=
      ((hasDerivAt_const σ (1 : ℝ)).add hsq).congr_deriv (zero_add _)
    have hne : 1 + σ ^ 2 ≠ 0 := by positivity
    exact (hnum.div hden hne).congr_deriv (by field_simp [hne]; ring)

  have hβ_deriv : ∀ σ : ℝ, HasDerivAt β_cap (4 * σ / (1 + σ ^ 2) ^ 2) σ := by
    intro σ
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * σ) σ :=
      ((hasDerivAt_id σ).pow 2).congr_deriv (by norm_num)
    have hnum : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * σ) σ :=
      (hsq.sub (hasDerivAt_const σ (1 : ℝ))).congr_deriv (sub_zero _)
    have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * σ) σ :=
      ((hasDerivAt_const σ (1 : ℝ)).add hsq).congr_deriv (zero_add _)
    have hne : 1 + σ ^ 2 ≠ 0 := by positivity
    exact (hnum.div hden hne).congr_deriv (by field_simp [hne]; ring)

  let bsKernel : ℝ → ℝ → ℝ :=
    fun s t => det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3

  have hw_derivs : ∀ (s t : ℝ),
      ∃ cs ct : ℝ,
        HasDerivAt (fun s' => w_hat0 s' t) (cs * R_vec s t 0 + c_chord s t * deriv γ₁ s 0) s ∧
        HasDerivAt (fun s' => w_hat1 s' t) (cs * R_vec s t 1 + c_chord s t * deriv γ₁ s 1) s ∧
        HasDerivAt (fun s' => w_hat2 s' t) (cs * R_vec s t 2 + c_chord s t * deriv γ₁ s 2) s ∧
        HasDerivAt (fun t' => w_hat0 s t') (ct * R_vec s t 0 - c_chord s t * deriv γ₂ t 0) t ∧
        HasDerivAt (fun t' => w_hat1 s t') (ct * R_vec s t 1 - c_chord s t * deriv γ₂ t 1) t ∧
        HasDerivAt (fun t' => w_hat2 s t') (ct * R_vec s t 2 - c_chord s t * deriv γ₂ t 2) t := by
    intro s t
    have hcs_diff : DifferentiableAt ℝ (fun s' => c_chord s' t) s :=
      (hc_chord_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s
    have hct_diff : DifferentiableAt ℝ (fun t' => c_chord s t') t :=
      (hc_chord_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
    refine ⟨deriv (fun s' => c_chord s' t) s, deriv (fun t' => c_chord s t') t,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s' => γ₁ s' 0) (deriv γ₁ s 0) s := by
        rw [← hderiv_γ1 s 0]
        exact ((proj0.contDiff.comp hγ₁_smooth).differentiable (by simp) s).hasDerivAt
      have hR : HasDerivAt (fun s' => R_vec s' t 0) (deriv γ₁ s 0) s :=
        (h1.sub (hasDerivAt_const s (γ₂ t 0))).congr_deriv (sub_zero _)
      exact hcs_diff.hasDerivAt.mul hR
    · have h1 : HasDerivAt (fun s' => γ₁ s' 1) (deriv γ₁ s 1) s := by
        rw [← hderiv_γ1 s 1]
        exact ((proj1.contDiff.comp hγ₁_smooth).differentiable (by simp) s).hasDerivAt
      have hR : HasDerivAt (fun s' => R_vec s' t 1) (deriv γ₁ s 1) s :=
        (h1.sub (hasDerivAt_const s (γ₂ t 1))).congr_deriv (sub_zero _)
      exact hcs_diff.hasDerivAt.mul hR
    · have h1 : HasDerivAt (fun s' => γ₁ s' 2) (deriv γ₁ s 2) s := by
        rw [← hderiv_γ1 s 2]
        exact ((proj2.contDiff.comp hγ₁_smooth).differentiable (by simp) s).hasDerivAt
      have hR : HasDerivAt (fun s' => R_vec s' t 2) (deriv γ₁ s 2) s :=
        (h1.sub (hasDerivAt_const s (γ₂ t 2))).congr_deriv (sub_zero _)
      exact hcs_diff.hasDerivAt.mul hR
    · have hR : HasDerivAt (fun t' => R_vec s t' 0) (- deriv γ₂ t 0) t := by
        have h2 : HasDerivAt (fun t' => γ₂ t' 0) (deriv γ₂ t 0) t := by
          rw [← hderiv_γ2 t 0]
          exact ((proj0.contDiff.comp hγ₂_smooth).differentiable (by simp) t).hasDerivAt
        exact ((hasDerivAt_const t (γ₁ s 0)).sub h2).congr_deriv (by ring)
      exact (hct_diff.hasDerivAt.mul hR).congr_deriv (by ring)
    · have hR : HasDerivAt (fun t' => R_vec s t' 1) (- deriv γ₂ t 1) t := by
        have h2 : HasDerivAt (fun t' => γ₂ t' 1) (deriv γ₂ t 1) t := by
          rw [← hderiv_γ2 t 1]
          exact ((proj1.contDiff.comp hγ₂_smooth).differentiable (by simp) t).hasDerivAt
        exact ((hasDerivAt_const t (γ₁ s 1)).sub h2).congr_deriv (by ring)
      exact (hct_diff.hasDerivAt.mul hR).congr_deriv (by ring)
    · have hR : HasDerivAt (fun t' => R_vec s t' 2) (- deriv γ₂ t 2) t := by
        have h2 : HasDerivAt (fun t' => γ₂ t' 2) (deriv γ₂ t 2) t := by
          rw [← hderiv_γ2 t 2]
          exact ((proj2.contDiff.comp hγ₂_smooth).differentiable (by simp) t).hasDerivAt
        exact ((hasDerivAt_const t (γ₁ s 2)).sub h2).congr_deriv (by ring)
      exact (hct_diff.hasDerivAt.mul hR).congr_deriv (by ring)

  have h_south_eval : ∀ σ s t : ℝ,
      pullA3 W_south ((σ, s), (1, t)) =
        (- (8 * σ ^ 2 / (1 + σ ^ 2) ^ 3)) * bsKernel s t := by
    intro σ s t
    obtain ⟨cs, ct, hws0, hws1, hws2, hwt0, hwt1, hwt2⟩ := hw_derivs s t
    set x : (ℝ × ℝ) × (ℝ × ℝ) := ((σ, s), (1, t))
    let α' := 2 * (1 - σ ^ 2) / (1 + σ ^ 2) ^ 2
    let β' := 4 * σ / (1 + σ ^ 2) ^ 2
    let ws0 := cs * R_vec s t 0 + c_chord s t * deriv γ₁ s 0
    let ws1 := cs * R_vec s t 1 + c_chord s t * deriv γ₁ s 1
    let ws2 := cs * R_vec s t 2 + c_chord s t * deriv γ₁ s 2
    let wt0 := ct * R_vec s t 0 - c_chord s t * deriv γ₂ t 0
    let wt1 := ct * R_vec s t 1 - c_chord s t * deriv γ₂ t 1
    let wt2 := ct * R_vec s t 2 - c_chord s t * deriv γ₂ t 2
    have hpd1 : pd1 W_south x =
        ((α' * w_hat0 s t, α' * w_hat1 s t), (α' * w_hat2 s t, β')) := by
      have lhs := slice1_deriv W_south x (hW_south_smooth.differentiable (by simp) x)
      have rhs : HasDerivAt (fun σ' => W_south ((σ', s), (1, t)))
          ((α' * w_hat0 s t, α' * w_hat1 s t), (α' * w_hat2 s t, β')) σ := by
        rw [hW_south_def]; dsimp only
        exact (((hα_deriv σ).mul_const (w_hat0 s t)).prodMk
               ((hα_deriv σ).mul_const (w_hat1 s t))).prodMk
              (((hα_deriv σ).mul_const (w_hat2 s t)).prodMk (hβ_deriv σ))
      exact lhs.unique rhs
    have hpd2 : pd2 W_south x =
        ((α_cap σ * ws0, α_cap σ * ws1), (α_cap σ * ws2, 0)) := by
      have lhs := slice2_deriv W_south x (hW_south_smooth.differentiable (by simp) x)
      have rhs : HasDerivAt (fun s' => W_south ((σ, s'), (1, t)))
          ((α_cap σ * ws0, α_cap σ * ws1), (α_cap σ * ws2, 0)) s := by
        rw [hW_south_def]; dsimp only
        exact (((hws0.const_mul (α_cap σ)).prodMk (hws1.const_mul (α_cap σ))).prodMk
               ((hws2.const_mul (α_cap σ)).prodMk (hasDerivAt_const s (β_cap σ))))
      exact lhs.unique rhs
    have hpd4 : pd4 W_south x =
        ((α_cap σ * wt0, α_cap σ * wt1), (α_cap σ * wt2, 0)) := by
      have lhs := slice4_deriv W_south x (hW_south_smooth.differentiable (by simp) x)
      have rhs : HasDerivAt (fun t' => W_south ((σ, s), (1, t')))
          ((α_cap σ * wt0, α_cap σ * wt1), (α_cap σ * wt2, 0)) t := by
        rw [hW_south_def]; dsimp only
        exact (((hwt0.const_mul (α_cap σ)).prodMk (hwt1.const_mul (α_cap σ))).prodMk
               ((hwt2.const_mul (α_cap σ)).prodMk (hasDerivAt_const t (β_cap σ))))
      exact lhs.unique rhs
    dsimp only [pullA3]
    rw [hpd1, hpd2, hpd4, hW_south_def, hdet4P_def]
    have hden : 1 + σ ^ 2 ≠ 0 := by positivity
    have hRne : ‖R_vec s t‖ ≠ 0 := ne_of_gt (hR_pos s t)
    dsimp only [x, det3P, fst3, α_cap, β_cap, α', β',
                w_hat0, w_hat1, w_hat2, ws0, ws1, ws2, wt0, wt1, wt2,
                bsKernel, det3Vec, c_chord, R_vec] at hRne ⊢
    field_simp [hden, hRne]
    ring

  have h_north_eval : ∀ s σ t : ℝ,
      pullA1 W_north ((1, s), (σ, t)) =
        (- (8 * σ ^ 2 / (1 + σ ^ 2) ^ 3)) * bsKernel s t := by
    intro s σ t
    obtain ⟨cs, ct, hws0, hws1, hws2, hwt0, hwt1, hwt2⟩ := hw_derivs s t
    set x : (ℝ × ℝ) × (ℝ × ℝ) := ((1, s), (σ, t))
    let α' := 2 * (1 - σ ^ 2) / (1 + σ ^ 2) ^ 2
    let β' := 4 * σ / (1 + σ ^ 2) ^ 2
    let ws0 := cs * R_vec s t 0 + c_chord s t * deriv γ₁ s 0
    let ws1 := cs * R_vec s t 1 + c_chord s t * deriv γ₁ s 1
    let ws2 := cs * R_vec s t 2 + c_chord s t * deriv γ₁ s 2
    let wt0 := ct * R_vec s t 0 - c_chord s t * deriv γ₂ t 0
    let wt1 := ct * R_vec s t 1 - c_chord s t * deriv γ₂ t 1
    let wt2 := ct * R_vec s t 2 - c_chord s t * deriv γ₂ t 2
    have hpd2 : pd2 W_north x =
        ((α_cap σ * ws0, α_cap σ * ws1), (α_cap σ * ws2, 0)) := by
      have lhs := slice2_deriv W_north x (hW_north_smooth.differentiable (by simp) x)
      have rhs : HasDerivAt (fun s' => W_north ((1, s'), (σ, t)))
          ((α_cap σ * ws0, α_cap σ * ws1), (α_cap σ * ws2, 0)) s := by
        rw [hW_north_def]; dsimp only
        exact (((hws0.const_mul (α_cap σ)).prodMk (hws1.const_mul (α_cap σ))).prodMk
               ((hws2.const_mul (α_cap σ)).prodMk (hasDerivAt_const s (- β_cap σ))))
      exact lhs.unique rhs
    have hpd3 : pd3 W_north x =
        ((α' * w_hat0 s t, α' * w_hat1 s t), (α' * w_hat2 s t, - β')) := by
      have lhs := slice3_deriv W_north x (hW_north_smooth.differentiable (by simp) x)
      have hnegβ : HasDerivAt (fun σ' => - β_cap σ') (- β') σ := (hβ_deriv σ).neg
      have rhs : HasDerivAt (fun σ' => W_north ((1, s), (σ', t)))
          ((α' * w_hat0 s t, α' * w_hat1 s t), (α' * w_hat2 s t, - β')) σ := by
        rw [hW_north_def]; dsimp only
        exact (((hα_deriv σ).mul_const (w_hat0 s t)).prodMk
               ((hα_deriv σ).mul_const (w_hat1 s t))).prodMk
              (((hα_deriv σ).mul_const (w_hat2 s t)).prodMk hnegβ)
      exact lhs.unique rhs
    have hpd4 : pd4 W_north x =
        ((α_cap σ * wt0, α_cap σ * wt1), (α_cap σ * wt2, 0)) := by
      have lhs := slice4_deriv W_north x (hW_north_smooth.differentiable (by simp) x)
      have rhs : HasDerivAt (fun t' => W_north ((1, s), (σ, t')))
          ((α_cap σ * wt0, α_cap σ * wt1), (α_cap σ * wt2, 0)) t := by
        rw [hW_north_def]; dsimp only
        exact (((hwt0.const_mul (α_cap σ)).prodMk (hwt1.const_mul (α_cap σ))).prodMk
               ((hwt2.const_mul (α_cap σ)).prodMk (hasDerivAt_const t (- β_cap σ))))
      exact lhs.unique rhs
    dsimp only [pullA1]
    rw [hpd2, hpd3, hpd4, hW_north_def, hdet4P_def]
    have hden : 1 + σ ^ 2 ≠ 0 := by positivity
    have hRne : ‖R_vec s t‖ ≠ 0 := ne_of_gt (hR_pos s t)
    dsimp only [x, det3P, fst3, α_cap, β_cap, α', β',
                w_hat0, w_hat1, w_hat2, ws0, ws1, ws2, wt0, wt1, wt2,
                bsKernel, det3Vec, c_chord, R_vec] at hRne ⊢
    field_simp [hden, hRne]
    ring

  
  have h_cube_main := unit_sphere_cube_cancel U_main hU_main_smooth hU_main_unit
    hU_main_per_s hU_main_per_t hU_main_ax1 hU_main_ax3
  have h_cube_south := unit_sphere_cube_cancel U_south hU_south_smooth hU_south_unit
    hU_south_per_s hU_south_per_t hU_south_ax1 hU_south_ax3
  have h_cube_north := unit_sphere_cube_cancel U_north hU_north_smooth hU_north_unit
    hU_north_per_s hU_north_per_t hU_north_ax1 hU_north_ax3

  have h_sf1 := face1_congr U_south U_main hU_south_smooth hU_main_smooth hU_south_face1
  have h_sf3 := face3_congr U_south W_south hU_south_smooth hW_south_smooth hU_south_face3
  have h_nf1 := face1_congr U_north W_north hU_north_smooth hW_north_smooth hU_north_face1
  have h_nf3 := face3_congr U_north U_main hU_north_smooth hU_main_smooth hU_north_face3

  simp_rw [h_sf1, h_sf3, h_south_eval] at h_cube_south
  simp_rw [h_nf1, h_nf3, h_north_eval] at h_cube_north

  let K_int : ℝ :=
    intervalIntegral
      (fun s => intervalIntegral (fun t => bsKernel s t) 0 (2 * Real.pi) MeasureTheory.volume)
      0 (2 * Real.pi) MeasureTheory.volume
  let I_sigma : ℝ :=
    intervalIntegral (fun σ => 8 * σ ^ 2 / (1 + σ ^ 2) ^ 3) 0 1 MeasureTheory.volume

  have h_cap_factor :
      intervalIntegral
        (fun σ => intervalIntegral
          (fun s => intervalIntegral
            (fun t => (- (8 * σ ^ 2 / (1 + σ ^ 2) ^ 3)) * bsKernel s t)
            0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume)
        0 1 MeasureTheory.volume = (- K_int) * I_sigma := by
    have h1 : ∀ σ s : ℝ,
        intervalIntegral
          (fun t => (- (8 * σ ^ 2 / (1 + σ ^ 2) ^ 3)) * bsKernel s t)
          0 (2 * Real.pi) MeasureTheory.volume =
        (- (8 * σ ^ 2 / (1 + σ ^ 2) ^ 3)) *
          intervalIntegral (fun t => bsKernel s t) 0 (2 * Real.pi) MeasureTheory.volume :=
      fun σ s => intervalIntegral.integral_const_mul _ _
    simp_rw [h1]
    have h2 : ∀ σ : ℝ,
        intervalIntegral
          (fun s => (- (8 * σ ^ 2 / (1 + σ ^ 2) ^ 3)) *
            intervalIntegral (fun t => bsKernel s t) 0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume =
        (- K_int) * (8 * σ ^ 2 / (1 + σ ^ 2) ^ 3) := by
      intro σ
      rw [intervalIntegral.integral_const_mul]
      dsimp only [K_int]
      ring
    simp_rw [h2]
    exact intervalIntegral.integral_const_mul (- K_int) _

  rw [h_cap_factor] at h_cube_south h_cube_north

  have hI_sigma_pos : 0 < I_sigma := by
    have hcont : Continuous (fun σ : ℝ => 8 * σ ^ 2 / (1 + σ ^ 2) ^ 3) :=
      (continuous_const.mul (continuous_id.pow 2)).div
        ((continuous_const.add (continuous_id.pow 2)).pow 3) (fun σ => by positivity)
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn ?_
      ⟨1, Set.right_mem_Icc.mpr zero_le_one, by norm_num⟩
    intro σ _
    positivity

  have h_prod_zero : (- K_int) * I_sigma = 0 := by
    linarith [h_cube_main, h_cube_south, h_cube_north]
  have hK_zero : K_int = 0 := by
    rcases mul_eq_zero.mp h_prod_zero with hK | hI
    · linarith
    · exfalso; exact (ne_of_gt hI_sigma_pos) hI

  unfold gaussLinking
  change (1 / (4 * Real.pi)) * K_int = 0
  rw [hK_zero, mul_zero]

