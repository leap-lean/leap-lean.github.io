import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_align_collar_fiber_expand : ∀ (K : Knot) (m : ℤ) (τ_new : ℝ × (ℝ × ℝ) → R3) (δ₀ : ℝ),
      IsFramedTube K m τ_new →
      Disjoint (τ_new '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 →
      δ₀ ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ Ψ_exp : R3 × ℝ → R3 × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) Ψ_exp ∧
        Set.BijOn Ψ_exp rbgHalf4 rbgHalf4 ∧
        (∀ q ∈ rbgHalf4, Function.Bijective (fderiv ℝ Ψ_exp q)) ∧
        (∀ q ∈ rbgHalf4,
          q.1 ∉ τ_new '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4)) →
          Ψ_exp q = q) ∧
        (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
          Ψ_exp (τ_new (θ, w), 1 - r) = (τ_new (θ, (δ₀ * w.1, δ₀ * w.2)), 1 - r)) :=
by
  classical
  intro K m τ_new δ₀ hT_new hDisj_new hδ₀
  rcases hT_new with ⟨hτ_smooth, hτ_per, _hτ_core, hτ_inj, hτ_det, _hτ_lk⟩
  have hδ₀_pos : 0 < δ₀ := hδ₀.1
  have hδ₀_lt : δ₀ < 1 := hδ₀.2

  
  let σ_rad : ℝ → ℝ := fun q => Real.smoothTransition ((16 * q - 4) / 5)
  let lam : ℝ → ℝ → ℝ := fun δ q => δ + (1 - δ) * σ_rad q
  let Φ_disk : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => lam p.1 (p.2.1 ^ 2 + p.2.2 ^ 2) • p.2

  have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ_rad :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 5)
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2) :=
    ((contDiff_fst.comp contDiff_snd).pow 2).add ((contDiff_snd.comp contDiff_snd).pow 2)
  have hc_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => lam p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)) :=
    contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul (hσ_smooth.comp hq_smooth))
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_disk := hc_smooth.smul contDiff_snd

  have hΦ_one : ∀ w : ℝ × ℝ, Φ_disk (1, w) = w := by
    intro w
    change lam 1 (w.1 ^ 2 + w.2 ^ 2) • w = w
    have h1 : lam 1 (w.1 ^ 2 + w.2 ^ 2) = 1 := by simp [lam]
    rw [h1, one_smul]

  have hΦ_inner : ∀ δ : ℝ, ∀ w ∈ openDisk2 (1 / 2), Φ_disk (δ, w) = (δ * w.1, δ * w.2) := by
    intro δ w hw
    have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
    have h_nonpos : (16 * (w.1 ^ 2 + w.2 ^ 2) - 4) / 5 ≤ 0 := by nlinarith
    have hσ0 : σ_rad (w.1 ^ 2 + w.2 ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos h_nonpos
    have hlam : lam δ (w.1 ^ 2 + w.2 ^ 2) = δ := by simp [lam, hσ0]
    change lam δ (w.1 ^ 2 + w.2 ^ 2) • w = (δ * w.1, δ * w.2)
    rw [hlam]
    rfl

  have hΦ_outer : ∀ δ : ℝ, ∀ w : ℝ × ℝ, w ∉ rbgClosedDisk2 (3 / 4) → Φ_disk (δ, w) = w := by
    intro δ w hw
    have hw' : ¬ (w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2) := hw
    rw [not_le] at hw'
    have h_ge1 : 1 ≤ (16 * (w.1 ^ 2 + w.2 ^ 2) - 4) / 5 := by nlinarith
    have hσ1 : σ_rad (w.1 ^ 2 + w.2 ^ 2) = 1 := Real.smoothTransition.one_of_one_le h_ge1
    have hlam : lam δ (w.1 ^ 2 + w.2 ^ 2) = 1 := by simp [lam, hσ1]
    change lam δ (w.1 ^ 2 + w.2 ^ 2) • w = w
    rw [hlam, one_smul]

  have hΦ_diffeo : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      Set.BijOn (fun w => Φ_disk (δ, w)) (openDisk2 1) (openDisk2 1) ∧
      ∀ w : ℝ × ℝ, Function.Bijective (fderiv ℝ (fun w' => Φ_disk (δ, w')) w) := by
    intro δ ⟨hδ_pos, hδ_le⟩
    have h1mδ : 0 ≤ 1 - δ := by linarith
    have hlam_bounds : ∀ q : ℝ, δ ≤ lam δ q ∧ lam δ q ≤ 1 := by
      intro q
      have h0 : 0 ≤ σ_rad q := Real.smoothTransition.nonneg _
      have h1 : σ_rad q ≤ 1 := Real.smoothTransition.le_one _
      exact ⟨by dsimp [lam]; nlinarith, by dsimp [lam]; nlinarith⟩
    have hlam_pos : ∀ q : ℝ, 0 < lam δ q := fun q => lt_of_lt_of_le hδ_pos (hlam_bounds q).1
    have hlam_mono : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → lam δ q₁ ≤ lam δ q₂ := by
      intro q₁ q₂ hle
      have hu : (16 * q₁ - 4) / 5 ≤ (16 * q₂ - 4) / 5 := by linarith
      have hσ : σ_rad q₁ ≤ σ_rad q₂ := Real.smoothTransition.monotone hu
      dsimp [lam]
      nlinarith
    have hg_strict : ∀ {q₁ q₂ : ℝ}, 0 ≤ q₁ → q₁ < q₂ →
        (lam δ q₁) ^ 2 * q₁ < (lam δ q₂) ^ 2 * q₂ := by
      intro q₁ q₂ hq₁_nn hlt
      have hl₁ : 0 < lam δ q₁ := hlam_pos q₁
      have hl₂ : 0 < lam δ q₂ := hlam_pos q₂
      have hle_l : lam δ q₁ ≤ lam δ q₂ := hlam_mono hlt.le
      have hsq_le : (lam δ q₁) ^ 2 ≤ (lam δ q₂) ^ 2 := by nlinarith
      have hsq_pos : 0 < (lam δ q₂) ^ 2 := by positivity
      nlinarith
    have hΦ_norm : ∀ w : ℝ × ℝ,
        (Φ_disk (δ, w)).1 ^ 2 + (Φ_disk (δ, w)).2 ^ 2 =
          (lam δ (w.1 ^ 2 + w.2 ^ 2)) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
      intro w
      change (lam δ (w.1 ^ 2 + w.2 ^ 2) * w.1) ^ 2 + (lam δ (w.1 ^ 2 + w.2 ^ 2) * w.2) ^ 2 = _
      ring
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro w hw
        have hw' : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
        show (Φ_disk (δ, w)).1 ^ 2 + (Φ_disk (δ, w)).2 ^ 2 < 1 ^ 2
        rw [hΦ_norm w]
        have hq_nn : 0 ≤ w.1 ^ 2 + w.2 ^ 2 := by positivity
        have hl_pos : 0 < lam δ (w.1 ^ 2 + w.2 ^ 2) := hlam_pos _
        have hl_le : lam δ (w.1 ^ 2 + w.2 ^ 2) ≤ 1 := (hlam_bounds _).2
        have hl_sq : (lam δ (w.1 ^ 2 + w.2 ^ 2)) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      · intro w₁ _ w₂ _ heq
        dsimp only at heq
        let q₁ := w₁.1 ^ 2 + w₁.2 ^ 2
        let q₂ := w₂.1 ^ 2 + w₂.2 ^ 2
        have hq₁_nn : 0 ≤ q₁ := by positivity
        have hq₂_nn : 0 ≤ q₂ := by positivity
        have hnorm_eq : (lam δ q₁) ^ 2 * q₁ = (lam δ q₂) ^ 2 * q₂ := by
          calc (lam δ q₁) ^ 2 * q₁ = (Φ_disk (δ, w₁)).1 ^ 2 + (Φ_disk (δ, w₁)).2 ^ 2 :=
                (hΦ_norm w₁).symm
            _ = (Φ_disk (δ, w₂)).1 ^ 2 + (Φ_disk (δ, w₂)).2 ^ 2 := by rw [heq]
            _ = (lam δ q₂) ^ 2 * q₂ := hΦ_norm w₂
        have hq_eq : q₁ = q₂ := by
          rcases lt_trichotomy q₁ q₂ with hlt | h_eq | hgt
          · linarith [hg_strict hq₁_nn hlt]
          · exact h_eq
          · linarith [hg_strict hq₂_nn hgt]
        have hc_pos : 0 < lam δ q₁ := hlam_pos q₁
        have heq1 : lam δ q₁ * w₁.1 = lam δ q₂ * w₂.1 := congrArg Prod.fst heq
        have heq2 : lam δ q₁ * w₁.2 = lam δ q₂ * w₂.2 := congrArg Prod.snd heq
        rw [← hq_eq] at heq1 heq2
        ext <;> nlinarith
      · intro y hy
        have hy_lt : y.1 ^ 2 + y.2 ^ 2 < 1 ^ 2 := hy
        let Q := y.1 ^ 2 + y.2 ^ 2
        have hQ_nn : 0 ≤ Q := by positivity
        have hQ_lt1 : Q < 1 := by linarith
        let g : ℝ → ℝ := fun q => (lam δ q) ^ 2 * q
        have hg_cont : Continuous g := by
          have hlam_c : Continuous (lam δ) :=
            continuous_const.add (continuous_const.mul hσ_smooth.continuous)
          exact (hlam_c.pow 2).mul continuous_id
        have hg0 : g 0 = 0 := by simp [g]
        have hg1 : g 1 = 1 := by
          have hσ1 : σ_rad 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
          have hl1 : lam δ 1 = 1 := by simp [lam, hσ1]
          simp [g, hl1]
        have hQ_mem : Q ∈ Set.Icc (g 0) (g 1) := by
          rw [hg0, hg1]
          exact ⟨hQ_nn, hQ_lt1.le⟩
        obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ :=
          intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hQ_mem
        have hq₀_lt1 : q₀ < 1 := by
          rcases lt_or_eq_of_le hq₀_mem.2 with hlt | rfl
          · exact hlt
          · linarith [hq₀_eq, hg1]
        let c₀ := lam δ q₀
        have hc₀_pos : 0 < c₀ := hlam_pos q₀
        have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
        let w : ℝ × ℝ := (y.1 / c₀, y.2 / c₀)
        have hw_sq : w.1 ^ 2 + w.2 ^ 2 = q₀ := by
          have hEq : c₀ ^ 2 * q₀ = y.1 ^ 2 + y.2 ^ 2 := hq₀_eq
          show (y.1 / c₀) ^ 2 + (y.2 / c₀) ^ 2 = q₀
          rw [div_pow, div_pow, ← add_div, ← hEq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc₀_ne)]
        have hw_mem : w ∈ openDisk2 1 := by
          show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
          linarith
        refine ⟨w, hw_mem, ?_⟩
        change lam δ (w.1 ^ 2 + w.2 ^ 2) • w = y
        rw [hw_sq]
        change (c₀ * (y.1 / c₀), c₀ * (y.2 / c₀)) = y
        ext <;> exact mul_div_cancel₀ _ hc₀_ne
    · intro w
      let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
      let u_fn : ℝ × ℝ → ℝ := fun w' => (16 * (w'.1 ^ 2 + w'.2 ^ 2) - 4) / 5
      have hu_eq : u_fn = fun w' : ℝ × ℝ => (16 / 5 : ℝ) * (w'.1 * w'.1 + w'.2 * w'.2) - 4 / 5 := by
        funext w'
        simp [u_fn]
        ring
      have hf1 : HasFDerivAt (fun w' : ℝ × ℝ => w'.1 * w'.1) (w.1 • π₁ + w.1 • π₁) w :=
        hasFDerivAt_fst.mul hasFDerivAt_fst
      have hf2 : HasFDerivAt (fun w' : ℝ × ℝ => w'.2 * w'.2) (w.2 • π₂ + w.2 • π₂) w :=
        hasFDerivAt_snd.mul hasFDerivAt_snd
      let L_u : (ℝ × ℝ) →L[ℝ] ℝ := (16 / 5 : ℝ) • ((w.1 • π₁ + w.1 • π₁) + (w.2 • π₂ + w.2 • π₂))
      have hu_fd : HasFDerivAt u_fn L_u w := by
        rw [hu_eq]
        exact ((hf1.add hf2).const_mul (16 / 5 : ℝ)).sub_const (4 / 5 : ℝ)
      let s' : ℝ := deriv Real.smoothTransition (u_fn w)
      have hs'_nn : 0 ≤ s' := Real.smoothTransition.monotone.deriv_nonneg
      have hs_hd : HasDerivAt Real.smoothTransition s' (u_fn w) :=
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)).differentiableAt.hasDerivAt
      have hσ_fd : HasFDerivAt (fun w' : ℝ × ℝ => σ_rad (w'.1 ^ 2 + w'.2 ^ 2)) (s' • L_u) w :=
        hs_hd.comp_hasFDerivAt w hu_fd
      let L_c : (ℝ × ℝ) →L[ℝ] ℝ := (1 - δ) • (s' • L_u)
      have hc_fd : HasFDerivAt (fun w' : ℝ × ℝ => lam δ (w'.1 ^ 2 + w'.2 ^ 2)) L_c w :=
        (hσ_fd.const_mul (1 - δ)).const_add δ
      let c_w : ℝ := lam δ (w.1 ^ 2 + w.2 ^ 2)
      let L_Φ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := c_w • ContinuousLinearMap.id ℝ (ℝ × ℝ) + L_c.smulRight w
      have hΦ_fd : HasFDerivAt (fun w' : ℝ × ℝ => Φ_disk (δ, w')) L_Φ w := by
        change HasFDerivAt ((fun w' : ℝ × ℝ => lam δ (w'.1 ^ 2 + w'.2 ^ 2)) • id) L_Φ w
        exact hc_fd.smul (hasFDerivAt_id w)
      rw [hΦ_fd.fderiv]
      have h_inj : Function.Injective L_Φ := by
        intro dw₁ dw₂ heq
        have h0 : L_Φ (dw₁ - dw₂) = 0 := by rw [map_sub, heq, sub_self]
        set dw := dw₁ - dw₂
        have h_cw_pos : 0 < c_w := hlam_pos _
        have h0_1 : (L_Φ dw).1 = 0 := congrArg Prod.fst h0
        have h0_2 : (L_Φ dw).2 = 0 := congrArg Prod.snd h0
        have h_eval1 : (L_Φ dw).1 =
            c_w * dw.1 + (32 / 5 : ℝ) * (1 - δ) * s' * (w.1 * dw.1 + w.2 * dw.2) * w.1 := by
          change c_w * dw.1 +
            ((1 - δ) * (s' * ((16 / 5 : ℝ) * ((w.1 * dw.1 + w.1 * dw.1) + (w.2 * dw.2 + w.2 * dw.2))))) * w.1 = _
          ring
        have h_eval2 : (L_Φ dw).2 =
            c_w * dw.2 + (32 / 5 : ℝ) * (1 - δ) * s' * (w.1 * dw.1 + w.2 * dw.2) * w.2 := by
          change c_w * dw.2 +
            ((1 - δ) * (s' * ((16 / 5 : ℝ) * ((w.1 * dw.1 + w.1 * dw.1) + (w.2 * dw.2 + w.2 * dw.2))))) * w.2 = _
          ring
        rw [h_eval1] at h0_1
        rw [h_eval2] at h0_2
        have h_quad :
            c_w * (dw.1 ^ 2 + dw.2 ^ 2) +
              (32 / 5 : ℝ) * (1 - δ) * s' * (w.1 * dw.1 + w.2 * dw.2) ^ 2 = 0 := by
          linear_combination dw.1 * h0_1 + dw.2 * h0_2
        have h_nonneg_term :
            0 ≤ (32 / 5 : ℝ) * (1 - δ) * s' * (w.1 * dw.1 + w.2 * dw.2) ^ 2 := by
          positivity
        have h_cw_sq_le : c_w * (dw.1 ^ 2 + dw.2 ^ 2) ≤ 0 := by linarith
        have hdw0 : dw = 0 := by
          by_contra hne
          have h_or : dw.1 ≠ 0 ∨ dw.2 ≠ 0 := by
            by_contra hboth
            rw [not_or, not_not, not_not] at hboth
            exact hne (Prod.ext hboth.1 hboth.2)
          have h_sq_pos : 0 < dw.1 ^ 2 + dw.2 ^ 2 := by
            rcases h_or with h1 | h2
            · have : 0 < dw.1 ^ 2 := sq_pos_of_ne_zero h1
              linarith [sq_nonneg dw.2]
            · have : 0 < dw.2 ^ 2 := sq_pos_of_ne_zero h2
              linarith [sq_nonneg dw.1]
          have h_pos_prod : 0 < c_w * (dw.1 ^ 2 + dw.2 ^ 2) := mul_pos h_cw_pos h_sq_pos
          linarith
        exact sub_eq_zero.mp hdw0
      exact ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩

  
  have hτ_nat : ∀ (k : ℕ) (θ : ℝ) (w : ℝ × ℝ),
      τ_new (θ + (k : ℝ) * (2 * Real.pi), w) = τ_new (θ, w) := by
    intro k
    induction k with
    | zero => intro θ w; simp
    | succ k ih =>
        intro θ w
        push_cast
        rw [show θ + ((k : ℝ) + 1) * (2 * Real.pi) = (θ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
            hτ_per, ih]

  have hτ_int : ∀ (n : ℤ) (θ : ℝ) (w : ℝ × ℝ),
      τ_new (θ + (n : ℝ) * (2 * Real.pi), w) = τ_new (θ, w) := by
    intro n θ w
    cases n with
    | ofNat k => exact hτ_nat k θ w
    | negSucc k =>
        have h_eq := hτ_nat (k + 1) (θ + (Int.negSucc k : ℝ) * (2 * Real.pi)) w
        have h_arg :
            (θ + (Int.negSucc k : ℝ) * (2 * Real.pi)) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ := by
          push_cast
          ring
        rw [h_arg] at h_eq
        exact h_eq.symm

  let S₀ : Set (ℝ × (ℝ × ℝ)) := Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)
  let C₃₄ : Set R3 := τ_new '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))

  have hC₃₄_closed : IsClosed C₃₄ := by
    have hDiskComp : IsCompact (rbgClosedDisk2 (3 / 4)) := by
      apply IsCompact.of_isClosed_subset
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)))
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro w hw
        have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
        exact ⟨⟨by nlinarith [sq_nonneg w.2], by nlinarith [sq_nonneg w.2]⟩,
               ⟨by nlinarith [sq_nonneg w.1], by nlinarith [sq_nonneg w.1]⟩⟩
    exact ((isCompact_Icc.prod hDiskComp).image hτ_smooth.continuous).isClosed

  have hC₃₄_sub : C₃₄ ⊆ τ_new '' Set.prod Set.univ (openDisk2 1) := by
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
    exact ⟨(θ, w), ⟨trivial, show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 by nlinarith⟩, rfl⟩

  let G : ℝ × R3 → R3 := fun q =>
    if hx : ∃ p ∈ S₀, τ_new p = q.2 then
      τ_new ((Classical.choose hx).1, Φ_disk (q.1, (Classical.choose hx).2))
    else
      q.2

  have hG_one : ∀ x : R3, G (1, x) = x := by
    intro x
    dsimp only [G]
    split_ifs with hx
    · rw [hΦ_one (Classical.choose hx).2, Prod.mk.eta, (Classical.choose_spec hx).2]
    · rfl

  have hG_supp : ∀ (δ : ℝ) (x : R3), x ∉ C₃₄ → G (δ, x) = x := by
    intro δ x hx_not
    dsimp only [G]
    split_ifs with hx
    · have hp := Classical.choose_spec hx
      have hw_not : (Classical.choose hx).2 ∉ rbgClosedDisk2 (3 / 4) := by
        intro hw_in
        exact hx_not ⟨Classical.choose hx, ⟨⟨hp.1.1.1, hp.1.1.2.le⟩, hw_in⟩, hp.2⟩
      rw [hΦ_outer δ _ hw_not, Prod.mk.eta, hp.2]
    · rfl

  have hG_tube : ∀ (δ θ : ℝ) (w : ℝ × ℝ), w ∈ openDisk2 1 →
      G (δ, τ_new (θ, w)) = τ_new (θ, Φ_disk (δ, w)) := by
    intro δ θ w hw
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
    let n : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (n : ℝ) * (2 * Real.pi)
    have h_le : (n : ℝ) * (2 * Real.pi) ≤ θ := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) h2pi_pos.le
      rwa [div_mul_cancel₀ θ h2pi_ne] at h1
    have h_lt : θ < ((n : ℝ) + 1) * (2 * Real.pi) := by
      have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2pi_pos
      rwa [div_mul_cancel₀ θ h2pi_ne] at h1
    have hθ₀_mem : (θ₀, w) ∈ S₀ := ⟨⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩, hw⟩
    have hτ_eq : τ_new (θ₀, w) = τ_new (θ, w) := by
      have h_shift := hτ_int n θ₀ w
      have h_sum : θ₀ + (n : ℝ) * (2 * Real.pi) = θ := by dsimp [θ₀]; ring
      rw [h_sum] at h_shift
      exact h_shift.symm
    have hx_ex : ∃ p ∈ S₀, τ_new p = τ_new (θ, w) := ⟨(θ₀, w), hθ₀_mem, hτ_eq⟩
    dsimp only [G]
    rw [dif_pos hx_ex]
    have hp := Classical.choose_spec hx_ex
    have hp_eq : Classical.choose hx_ex = (θ₀, w) :=
      hτ_inj hp.1 hθ₀_mem (hp.2.trans hτ_eq.symm)
    rw [hp_eq]
    have h_back := hτ_int n θ₀ (Φ_disk (δ, w))
    have h_sum : θ₀ + (n : ℝ) * (2 * Real.pi) = θ := by dsimp [θ₀]; ring
    rw [h_sum] at h_back
    exact h_back.symm

  have hτ_fderiv_bij : ∀ (θ : ℝ) (w : ℝ × ℝ), w ∈ openDisk2 1 →
      Function.Bijective (fderiv ℝ τ_new (θ, w)) := by
    intro θ w hw
    let L := fderiv ℝ τ_new (θ, w)
    have h_pos : 0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := hτ_det θ w hw
    let u₀ := L (1, (0, 0))
    let u₁ := L (0, (1, 0))
    let u₂ := L (0, (0, 1))
    have h_inj : Function.Injective L := by
      intro v₁ v₂ heq
      have h0 : L (v₁ - v₂) = 0 := by rw [map_sub, heq, sub_self]
      set v := v₁ - v₂
      have hv_decomp : v = v.1 • (1, (0, 0)) + v.2.1 • (0, (1, 0)) + v.2.2 • (0, (0, 1)) := by
        ext <;> simp
      have hLv : v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂ = 0 := by
        calc v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂
            = L (v.1 • (1, (0, 0)) + v.2.1 • (0, (1, 0)) + v.2.2 • (0, (0, 1))) := by
                simp only [map_add, map_smul, u₀, u₁, u₂]
          _ = L v := by rw [← hv_decomp]
          _ = 0 := h0
      have hc0 : (v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂) 0 = 0 := by rw [hLv]; rfl
      have hc1 : (v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂) 1 = 0 := by rw [hLv]; rfl
      have hc2 : (v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂) 2 = 0 := by rw [hLv]; rfl
      have he0 : (v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂) 0 = v.1 * u₀ 0 + v.2.1 * u₁ 0 + v.2.2 * u₂ 0 := rfl
      have he1 : (v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂) 1 = v.1 * u₀ 1 + v.2.1 * u₁ 1 + v.2.2 * u₂ 1 := rfl
      have he2 : (v.1 • u₀ + v.2.1 • u₁ + v.2.2 • u₂) 2 = v.1 * u₀ 2 + v.2.1 * u₁ 2 + v.2.2 * u₂ 2 := rfl
      rw [he0] at hc0
      rw [he1] at hc1
      rw [he2] at hc2
      have hdet_v1 : v.1 * det3Vec u₀ u₁ u₂ = 0 := by
        dsimp only [det3Vec]
        linear_combination (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * hc0 -
          (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) * hc1 + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * hc2
      have hdet_v21 : v.2.1 * det3Vec u₀ u₁ u₂ = 0 := by
        dsimp only [det3Vec]
        linear_combination -(u₀ 1 * u₂ 2 - u₀ 2 * u₂ 1) * hc0 +
          (u₀ 0 * u₂ 2 - u₀ 2 * u₂ 0) * hc1 - (u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0) * hc2
      have hdet_v22 : v.2.2 * det3Vec u₀ u₁ u₂ = 0 := by
        dsimp only [det3Vec]
        linear_combination (u₀ 1 * u₁ 2 - u₀ 2 * u₁ 1) * hc0 -
          (u₀ 0 * u₁ 2 - u₀ 2 * u₁ 0) * hc1 + (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) * hc2
      have hv1 : v.1 = 0 := by nlinarith
      have hv21 : v.2.1 = 0 := by nlinarith
      have hv22 : v.2.2 = 0 := by nlinarith
      have hv0 : v = 0 := Prod.ext hv1 (Prod.ext hv21 hv22)
      exact sub_eq_zero.mp hv0
    have h_fr : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = Module.finrank ℝ R3 := by
      simp [Module.finrank_prod, Module.finrank_self]
    exact ⟨h_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_fr).mp h_inj⟩

  have isOpen_openDisk2_1 : IsOpen (openDisk2 1) :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have h_local_chart : ∀ (θ_s : ℝ) (w_s : ℝ × ℝ), w_s ∈ openDisk2 1 →
      ∃ (W : Set R3) (ψ : R3 → ℝ × (ℝ × ℝ)) (e : (ℝ × (ℝ × ℝ)) ≃L[ℝ] R3),
        IsOpen W ∧
        τ_new (θ_s, w_s) ∈ W ∧
        ψ (τ_new (θ_s, w_s)) = (θ_s, w_s) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) ψ (τ_new (θ_s, w_s)) ∧
        HasFDerivAt ψ (e.symm : R3 →L[ℝ] (ℝ × (ℝ × ℝ))) (τ_new (θ_s, w_s)) ∧
        ∀ (δ : ℝ) (x : R3), x ∈ W → G (δ, x) = τ_new ((ψ x).1, Φ_disk (δ, (ψ x).2)) := by
    intro θ_s w_s hw_s
    let p_s : ℝ × (ℝ × ℝ) := (θ_s, w_s)
    let x_s : R3 := τ_new p_s
    have hbij := hτ_fderiv_bij θ_s w_s hw_s
    let L_s := fderiv ℝ τ_new p_s
    let e : (ℝ × (ℝ × ℝ)) ≃L[ℝ] R3 :=
      ContinuousLinearEquiv.ofBijective L_s
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have he_coe : (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) = L_s :=
      ContinuousLinearEquiv.coe_ofBijective L_s _ _
    have hτ_at : ContDiffAt ℝ (⊤ : ℕ∞) τ_new p_s := hτ_smooth.contDiffAt
    have hτ_fd : HasFDerivAt τ_new (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) p_s := by
      rw [he_coe]
      exact (hτ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    let φ := ContDiffAt.toOpenPartialHomeomorph τ_new hτ_at hτ_fd (by simp)
    have hp_src : p_s ∈ φ.source :=
      hτ_at.mem_toOpenPartialHomeomorph_source hτ_fd (by simp)
    have hφ_coe : (φ : ℝ × (ℝ × ℝ) → R3) = τ_new :=
      hτ_at.toOpenPartialHomeomorph_coe hτ_fd (by simp)
    have hφ_ps : φ p_s = x_s := congrFun hφ_coe p_s
    have hx_tgt : x_s ∈ φ.target := by
      rw [← hφ_ps]
      exact φ.map_source hp_src
    have hφ_symm_xs : φ.symm x_s = p_s := by
      rw [← hφ_ps]
      exact φ.left_inv hp_src
    let U_cyl : Set (ℝ × (ℝ × ℝ)) := Set.prod Set.univ (openDisk2 1)
    have hU_open : IsOpen U_cyl := isOpen_univ.prod isOpen_openDisk2_1
    let W : Set R3 := φ.target ∩ φ.symm ⁻¹' U_cyl
    have hW_open : IsOpen W := φ.isOpen_inter_preimage_symm hU_open
    have hx_W : x_s ∈ W := ⟨hx_tgt, by show φ.symm x_s ∈ U_cyl; rw [hφ_symm_xs]; exact ⟨trivial, hw_s⟩⟩
    have hφ_fd_symm : HasFDerivAt φ (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) (φ.symm x_s) := by
      rw [hφ_coe, hφ_symm_xs]
      exact hτ_fd
    have hφ_cd_symm : ContDiffAt ℝ (⊤ : ℕ∞) φ (φ.symm x_s) := by
      rw [hφ_coe, hφ_symm_xs]
      exact hτ_at
    have h_symm_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm x_s :=
      φ.contDiffAt_symm hx_tgt hφ_fd_symm hφ_cd_symm
    have h_symm_fd : HasFDerivAt φ.symm (e.symm : R3 →L[ℝ] (ℝ × (ℝ × ℝ))) x_s :=
      φ.hasFDerivAt_symm hx_tgt hφ_fd_symm
    refine ⟨W, φ.symm, e, hW_open, hx_W, hφ_symm_xs, h_symm_cd, h_symm_fd, ?_⟩
    intro δ x hx
    have hx_t : x ∈ φ.target := hx.1
    have hu_w : (φ.symm x).2 ∈ openDisk2 1 := hx.2.2
    have hτ_u : τ_new (φ.symm x) = x := by
      rw [← hφ_coe]
      exact φ.right_inv hx_t
    calc G (δ, x)
        = G (δ, τ_new ((φ.symm x).1, (φ.symm x).2)) := by rw [Prod.mk.eta, hτ_u]
      _ = τ_new ((φ.symm x).1, Φ_disk (δ, (φ.symm x).2)) := hG_tube δ _ _ hu_w

  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨δ_s, x_s⟩
    by_cases hx_in : x_s ∈ C₃₄
    · rcases hx_in with ⟨⟨θ_s, w_s⟩, ⟨_, hw_s⟩, rfl⟩
      have hw_s1 : w_s ∈ openDisk2 1 := by
        have hw' : w_s.1 ^ 2 + w_s.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw_s
        show w_s.1 ^ 2 + w_s.2 ^ 2 < 1 ^ 2
        nlinarith
      obtain ⟨W, ψ, _, hW_open, hx_W, _, hψ_cd, _, hG_eq⟩ := h_local_chart θ_s w_s hw_s1
      let F_loc : ℝ × R3 → R3 := fun q => τ_new ((ψ q.2).1, Φ_disk (q.1, (ψ q.2).2))
      have hψ_comp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => ψ q.2) (δ_s, τ_new (θ_s, w_s)) :=
        hψ_cd.comp (δ_s, τ_new (θ_s, w_s)) contDiffAt_snd
      have hΦ_comp : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q : ℝ × R3 => Φ_disk (q.1, (ψ q.2).2)) (δ_s, τ_new (θ_s, w_s)) :=
        hΦ_smooth.contDiffAt.comp (δ_s, τ_new (θ_s, w_s))
          (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ hψ_comp))
      have hF_cd : ContDiffAt ℝ (⊤ : ℕ∞) F_loc (δ_s, τ_new (θ_s, w_s)) :=
        hτ_smooth.contDiffAt.comp (δ_s, τ_new (θ_s, w_s))
          ((contDiffAt_fst.comp _ hψ_comp).prodMk hΦ_comp)
      have h_ev : G =ᶠ[nhds (δ_s, τ_new (θ_s, w_s))] F_loc :=
        Filter.eventuallyEq_of_mem ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hx_W⟩)
          (fun q hq => hG_eq q.1 q.2 hq.2)
      exact hF_cd.congr_of_eventuallyEq h_ev
    · have h_ev : G =ᶠ[nhds (δ_s, x_s)] Prod.snd :=
        Filter.eventuallyEq_of_mem
          ((isOpen_univ.prod hC₃₄_closed.isOpen_compl).mem_nhds ⟨trivial, hx_in⟩)
          (fun q hq => hG_supp q.1 q.2 hq.2)
      exact contDiffAt_snd.congr_of_eventuallyEq h_ev

  have hG_diffeo : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      Function.Bijective (fun x => G (δ, x)) ∧
      ∀ x : R3, Function.Bijective (fderiv ℝ (fun x' => G (δ, x')) x) := by
    intro δ hδ
    obtain ⟨hΦ_bij, hΦ_fd_bij⟩ := hΦ_diffeo δ hδ
    have hG_mem_S₀ : ∀ x : R3, (∃ p ∈ S₀, τ_new p = G (δ, x)) ↔ (∃ p ∈ S₀, τ_new p = x) := by
      intro x
      constructor
      · intro hGx
        by_contra hx_not
        have h_id : G (δ, x) = x := by dsimp only [G]; rw [dif_neg hx_not]
        rw [h_id] at hGx
        exact hx_not hGx
      · intro hx
        have hp := Classical.choose_spec hx
        dsimp only [G]
        rw [dif_pos hx]
        exact ⟨((Classical.choose hx).1, Φ_disk (δ, (Classical.choose hx).2)),
          ⟨hp.1.1, hΦ_bij.mapsTo hp.1.2⟩, rfl⟩
    constructor
    · refine ⟨?_, ?_⟩
      · intro x₁ x₂ heq
        dsimp only at heq
        by_cases hx₁ : ∃ p ∈ S₀, τ_new p = x₁
        · have hx₂ : ∃ p ∈ S₀, τ_new p = x₂ := by
            rw [← hG_mem_S₀ x₂, ← heq, hG_mem_S₀ x₁]
            exact hx₁
          have hp₁ := Classical.choose_spec hx₁
          have hp₂ := Classical.choose_spec hx₂
          have heq' :
              τ_new ((Classical.choose hx₁).1, Φ_disk (δ, (Classical.choose hx₁).2)) =
                τ_new ((Classical.choose hx₂).1, Φ_disk (δ, (Classical.choose hx₂).2)) := by
            dsimp only [G] at heq
            rwa [dif_pos hx₁, dif_pos hx₂] at heq
          have hm₁ : ((Classical.choose hx₁).1, Φ_disk (δ, (Classical.choose hx₁).2)) ∈ S₀ :=
            ⟨hp₁.1.1, hΦ_bij.mapsTo hp₁.1.2⟩
          have hm₂ : ((Classical.choose hx₂).1, Φ_disk (δ, (Classical.choose hx₂).2)) ∈ S₀ :=
            ⟨hp₂.1.1, hΦ_bij.mapsTo hp₂.1.2⟩
          have h_pair_eq := hτ_inj hm₁ hm₂ heq'
          have h1_eq : (Classical.choose hx₁).1 = (Classical.choose hx₂).1 :=
            (Prod.mk.inj h_pair_eq).1
          have h2_eq : (Classical.choose hx₁).2 = (Classical.choose hx₂).2 :=
            hΦ_bij.injOn hp₁.1.2 hp₂.1.2 (Prod.mk.inj h_pair_eq).2
          have h_ch_eq : Classical.choose hx₁ = Classical.choose hx₂ := Prod.ext h1_eq h2_eq
          rw [← hp₁.2, h_ch_eq, hp₂.2]
        · have hx₂ : ¬ ∃ p ∈ S₀, τ_new p = x₂ := by
            rw [← hG_mem_S₀ x₂, ← heq, hG_mem_S₀ x₁]
            exact hx₁
          dsimp only [G] at heq
          rwa [dif_neg hx₁, dif_neg hx₂] at heq
      · intro y
        by_cases hy : ∃ p ∈ S₀, τ_new p = y
        · rcases hy with ⟨⟨θ₀, y_w⟩, ⟨hθ₀, hy_w⟩, rfl⟩
          obtain ⟨w₀, hw₀, hw₀_eq⟩ := hΦ_bij.surjOn hy_w
          dsimp only at hw₀_eq
          exact ⟨τ_new (θ₀, w₀), by dsimp only; rw [hG_tube δ θ₀ w₀ hw₀, hw₀_eq]⟩
        · exact ⟨y, by dsimp only [G]; rw [dif_neg hy]⟩
    · intro x_s
      by_cases hx_in : x_s ∈ C₃₄
      · rcases hx_in with ⟨⟨θ_s, w_s⟩, ⟨_, hw_s⟩, rfl⟩
        have hw_s1 : w_s ∈ openDisk2 1 := by
          have hw' : w_s.1 ^ 2 + w_s.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw_s
          show w_s.1 ^ 2 + w_s.2 ^ 2 < 1 ^ 2
          nlinarith
        obtain ⟨W, ψ, e, hW_open, hx_W, hψ_pt, _, hψ_fd, hG_eq⟩ := h_local_chart θ_s w_s hw_s1
        let F_δ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun u => (u.1, Φ_disk (δ, u.2))
        let L_Φw := fderiv ℝ (fun w' => Φ_disk (δ, w')) w_s
        have hΦw_fd : HasFDerivAt (fun w' => Φ_disk (δ, w')) L_Φw w_s :=
          ((hΦ_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable
            (by simp)).differentiableAt.hasFDerivAt
        let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
        let π₂ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
        let L_F : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) := π₁.prod (L_Φw.comp π₂)
        have h_snd_pt : HasFDerivAt Prod.snd π₂ (θ_s, w_s) := hasFDerivAt_snd
        have hΦ_snd_fd : HasFDerivAt (fun u : ℝ × (ℝ × ℝ) => Φ_disk (δ, u.2)) (L_Φw.comp π₂) (θ_s, w_s) :=
          hΦw_fd.comp (θ_s, w_s) h_snd_pt
        have hF_fd : HasFDerivAt F_δ L_F (θ_s, w_s) :=
          hasFDerivAt_fst.prodMk hΦ_snd_fd
        have hLF_bij : Function.Bijective L_F := by
          obtain ⟨hLΦ_inj, hLΦ_surj⟩ := hΦ_fd_bij w_s
          refine ⟨?_, ?_⟩
          · intro u₁ u₂ heq
            have heq_mk : (u₁.1, L_Φw u₁.2) = (u₂.1, L_Φw u₂.2) := heq
            exact Prod.ext (Prod.mk.inj heq_mk).1 (hLΦ_inj (Prod.mk.inj heq_mk).2)
          · rintro ⟨a, b⟩
            obtain ⟨v, rfl⟩ := hLΦ_surj b
            exact ⟨(a, v), rfl⟩
        have hw'_mem : Φ_disk (δ, w_s) ∈ openDisk2 1 := hΦ_bij.mapsTo hw_s1
        let L_τ := fderiv ℝ τ_new (F_δ (θ_s, w_s))
        have hLτ_bij : Function.Bijective L_τ := hτ_fderiv_bij θ_s (Φ_disk (δ, w_s)) hw'_mem
        have hτ_fd' : HasFDerivAt τ_new L_τ (F_δ (θ_s, w_s)) :=
          (hτ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
        have hF_fd_ψ : HasFDerivAt F_δ L_F (ψ (τ_new (θ_s, w_s))) := by
          rw [hψ_pt]; exact hF_fd
        have hτ_fd_ψ : HasFDerivAt τ_new L_τ (F_δ (ψ (τ_new (θ_s, w_s)))) := by
          rw [hψ_pt]; exact hτ_fd'
        have h_comp_fd :
            HasFDerivAt (fun x' => τ_new (F_δ (ψ x')))
              (L_τ.comp (L_F.comp (e.symm : R3 →L[ℝ] (ℝ × (ℝ × ℝ))))) (τ_new (θ_s, w_s)) :=
          hτ_fd_ψ.comp (τ_new (θ_s, w_s)) (hF_fd_ψ.comp (τ_new (θ_s, w_s)) hψ_fd)
        have h_ev : (fun x' => G (δ, x')) =ᶠ[nhds (τ_new (θ_s, w_s))]
            (fun x' => τ_new (F_δ (ψ x'))) :=
          Filter.eventuallyEq_of_mem (hW_open.mem_nhds hx_W) (fun x' hx' => hG_eq δ x' hx')
        rw [h_ev.fderiv_eq, h_comp_fd.fderiv, ContinuousLinearMap.coe_comp,
            ContinuousLinearMap.coe_comp]
        exact hLτ_bij.comp (hLF_bij.comp e.symm.bijective)
      · have h_ev : (fun x' => G (δ, x')) =ᶠ[nhds x_s] id :=
          Filter.eventuallyEq_of_mem (hC₃₄_closed.isOpen_compl.mem_nhds hx_in)
            (fun x' hx' => hG_supp δ x' hx')
        rw [h_ev.fderiv_eq, (hasFDerivAt_id x_s).fderiv]
        exact Function.bijective_id

  
  have hDisj_C : Disjoint C₃₄ rbgTorus3 := Disjoint.mono_left hC₃₄_sub hDisj_new

  have slab_mem_rbgHalf4 :
      ∀ (x : R3) (s : ℝ), x ∉ rbgTorus3 → -(3 / 2 : ℝ) < s → s < 0 → (x, s) ∈ rbgHalf4 := by
    intro x s hx hs_gt hs_lt
    refine ⟨hs_lt, fun u hu => ?_⟩
    by_contra h_le
    rw [not_lt] at h_le
    have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
    have hx2_sq : (x 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2),
        sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx2_abs : |x 2| ≤ 1 / 16 := by
      rw [abs_le]
      constructor <;> nlinarith
    have h_vert_sq : (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2)) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2)]
    have h_vert : s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) ≤ 1 / 16 := by nlinarith
    have hu_lo : (999 / 1024 : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 := by linarith
    have h_dxy : (x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2 ≤ 1 / 256 := by
      nlinarith [sq_nonneg (x 2), sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      nlinarith [sq_nonneg (u.1 + 8 * (x 0 - u.1)), sq_nonneg (u.2 + 8 * (x 1 - u.2))]
    have hx_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (u.1 - 8 * (x 0 - u.1)), sq_nonneg (u.2 - 8 * (x 1 - u.2))]
    exact hx ⟨hx_lo, hx_hi, hx2_abs⟩

  let δ_col : ℝ → ℝ := fun s => 1 - (1 - δ₀) * Real.smoothTransition (2 * s + 3)
  let Ψ_exp : R3 × ℝ → R3 × ℝ := fun q => (G (δ_col q.2, q.1), q.2)

  have hδ_col_smooth : ContDiff ℝ (⊤ : ℕ∞) δ_col :=
    contDiff_const.sub
      (contDiff_const.mul
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
          ((contDiff_const.mul contDiff_id).add contDiff_const)))

  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ_exp :=
    (hG_smooth.comp ((hδ_col_smooth.comp contDiff_snd).prodMk contDiff_fst)).prodMk contDiff_snd

  have hδ_col_mem : ∀ s : ℝ, δ_col s ∈ Set.Ioc (0 : ℝ) 1 := by
    intro s
    have h0 : 0 ≤ Real.smoothTransition (2 * s + 3) := Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition (2 * s + 3) ≤ 1 := Real.smoothTransition.le_one _
    exact ⟨by dsimp [δ_col]; nlinarith, by dsimp [δ_col]; nlinarith⟩

  have hΨ_deep : ∀ (x : R3) (s : ℝ), s ≤ -(3 / 2 : ℝ) → Ψ_exp (x, s) = (x, s) := by
    intro x s hs
    have h_st : Real.smoothTransition (2 * s + 3) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have h_dc : δ_col s = 1 := by simp [δ_col, h_st]
    change (G (δ_col s, x), s) = (x, s)
    rw [h_dc, hG_one x]

  have hΨ_supp : ∀ q : R3 × ℝ, q.1 ∉ C₃₄ → Ψ_exp q = q := by
    intro q hq_not
    change (G (δ_col q.2, q.1), q.2) = q
    rw [hG_supp (δ_col q.2) q.1 hq_not, Prod.mk.eta]

  have hΨ_global_bij : Function.Bijective Ψ_exp := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ heq
      have hs : q₁.2 = q₂.2 := by
        have h := congrArg Prod.snd heq
        exact h
      have hx_eq : G (δ_col q₁.2, q₁.1) = G (δ_col q₂.2, q₂.1) := by
        have h := congrArg Prod.fst heq
        exact h
      rw [← hs] at hx_eq
      have hx : q₁.1 = q₂.1 := (hG_diffeo (δ_col q₁.2) (hδ_col_mem q₁.2)).1.1 hx_eq
      exact Prod.ext hx hs
    · rintro ⟨y, s⟩
      obtain ⟨x, hx⟩ := (hG_diffeo (δ_col s) (hδ_col_mem s)).1.2 y
      exact ⟨(x, s), Prod.ext hx rfl⟩

  have hΨ_mem_iff : ∀ q : R3 × ℝ, q ∈ rbgHalf4 ↔ Ψ_exp q ∈ rbgHalf4 := by
    rintro ⟨x, s⟩
    by_cases hs0 : 0 ≤ s
    · constructor
      · intro hq; linarith [hq.1]
      · intro hq; linarith [hq.1]
    · rw [not_le] at hs0
      by_cases hs_deep : s ≤ -(3 / 2 : ℝ)
      · rw [hΨ_deep x s hs_deep]
      · rw [not_le] at hs_deep
        by_cases hxC : x ∈ C₃₄
        · have hGxC : G (δ_col s, x) ∈ C₃₄ := by
            by_contra hGx_not
            have h_fix : G (δ_col s, G (δ_col s, x)) = G (δ_col s, x) :=
              hG_supp (δ_col s) _ hGx_not
            have h_eq : G (δ_col s, x) = x :=
              (hG_diffeo (δ_col s) (hδ_col_mem s)).1.1 h_fix
            rw [h_eq] at hGx_not
            exact hGx_not hxC
          have hx_not_tor : x ∉ rbgTorus3 := Set.disjoint_left.mp hDisj_C hxC
          have hGx_not_tor : G (δ_col s, x) ∉ rbgTorus3 := Set.disjoint_left.mp hDisj_C hGxC
          have h1 : (x, s) ∈ rbgHalf4 := slab_mem_rbgHalf4 x s hx_not_tor hs_deep hs0
          have h2 : Ψ_exp (x, s) ∈ rbgHalf4 :=
            slab_mem_rbgHalf4 (G (δ_col s, x)) s hGx_not_tor hs_deep hs0
          exact ⟨fun _ => h2, fun _ => h1⟩
        · rw [hΨ_supp (x, s) hxC]

  refine ⟨Ψ_exp, hΨ_smooth, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun q hq => (hΨ_mem_iff q).mp hq, hΨ_global_bij.1.injOn, ?_⟩
    intro y hy
    obtain ⟨q, rfl⟩ := hΨ_global_bij.2 y
    exact ⟨q, (hΨ_mem_iff q).mpr hy, rfl⟩
  · intro q _hq
    let L := fderiv ℝ Ψ_exp q
    have hL_fd : HasFDerivAt Ψ_exp L q :=
      (hΨ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h_snd_fd : HasFDerivAt (fun q' : R3 × ℝ => (Ψ_exp q').2)
        ((ContinuousLinearMap.snd ℝ R3 ℝ).comp L) q :=
      hasFDerivAt_snd.comp q hL_fd
    have h_snd_eq : (ContinuousLinearMap.snd ℝ R3 ℝ).comp L = ContinuousLinearMap.snd ℝ R3 ℝ :=
      h_snd_fd.unique hasFDerivAt_snd
    let ι : R3 → R3 × ℝ := fun x => (x, q.2)
    have hι_fd : HasFDerivAt ι ((ContinuousLinearMap.id ℝ R3).prod 0) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hL_fd_eta : HasFDerivAt Ψ_exp L (ι q.1) := by
      dsimp only [ι]
      rw [Prod.mk.eta]
      exact hL_fd
    have h_comp1 :
        HasFDerivAt (fun x : R3 => Ψ_exp (x, q.2))
          (L.comp ((ContinuousLinearMap.id ℝ R3).prod 0)) q.1 :=
      hL_fd_eta.comp q.1 hι_fd
    have h_fst_pt : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ R3 ℝ) (Ψ_exp (q.1, q.2)) :=
      hasFDerivAt_fst
    have h_slice_fd' := HasFDerivAt.comp q.1 h_fst_pt h_comp1
    have h_slice_fd :
        HasFDerivAt (fun x : R3 => G (δ_col q.2, x))
          ((ContinuousLinearMap.fst ℝ R3 ℝ).comp
            (L.comp ((ContinuousLinearMap.id ℝ R3).prod 0))) q.1 :=
      h_slice_fd'
    have hL_inj : Function.Injective L := by
      intro dq₁ dq₂ heq
      have h0 : L (dq₁ - dq₂) = 0 := by rw [map_sub, heq, sub_self]
      set dq := dq₁ - dq₂
      have h_ds : dq.2 = 0 := by
        have h2 := DFunLike.congr_fun h_snd_eq dq
        simpa [ContinuousLinearMap.comp_apply, h0] using h2.symm
      have hdq_eq : dq = (dq.1, 0) := Prod.ext rfl h_ds
      have h_slice_zero : fderiv ℝ (fun x : R3 => G (δ_col q.2, x)) q.1 dq.1 = 0 := by
        rw [h_slice_fd.fderiv]
        change (L (dq.1, 0)).1 = 0
        rw [← hdq_eq, h0]
        rfl
      have h_slice_bij := (hG_diffeo (δ_col q.2) (hδ_col_mem q.2)).2 q.1
      have h_dx : dq.1 = 0 :=
        h_slice_bij.1 (by rw [h_slice_zero, map_zero])
      exact sub_eq_zero.mp (Prod.ext h_dx h_ds)
    exact ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  · intro q _hq hq_not
    exact hΨ_supp q hq_not
  · intro θ r ⟨hr1, hr2⟩ w hw
    have h_st1 : Real.smoothTransition (2 * (1 - r) + 3) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h_dc : δ_col (1 - r) = δ₀ := by simp [δ_col, h_st1]
    have hw1 : w ∈ openDisk2 1 := by
      have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
      show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
      nlinarith
    change (G (δ_col (1 - r), τ_new (θ, w)), 1 - r) = (τ_new (θ, (δ₀ * w.1, δ₀ * w.2)), 1 - r)
    rw [h_dc, hG_tube δ₀ θ w hw1, hΦ_inner δ₀ w hw]


theorem rbg_annulus_align_framed_tube : RBGGaussHomotopyInv →
    ∀ (K : Knot) (m : ℤ) (τ_cur τ_new : ℝ × (ℝ × ℝ) → R3)
      (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
      HasRBGHandle K m τ_cur f₀ f₂ →
      IsFramedTube K m τ_new →
      Disjoint (τ_new '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 →
      ∃ (f₀' : R3 × ℝ → R3 × ℝ) (f₂' : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
        HasRBGHandle K m τ_new f₀' f₂' ∧
        (∀ q ∈ rbgHalf4,
          q.1 ∉ τ_new '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4)) →
          f₀' q = f₀ q) ∧
        f₀' '' rbgHalf4 = f₀ '' rbgHalf4 ∧
        f₂' '' handle2 ⊆ f₂ '' handle2 :=
by
  intro hGauss K m τ_cur τ_new f₀ f₂ hCur hT_new hDisj_new
  rcases hCur with ⟨hT_cur, _, hf₀, hf₂, hOv_cur, hQuot_cur⟩
  obtain ⟨δ₁, Φ_tr, α, k, hδ₁, hΦ_smooth, hΦ_zero, hΦ_per, hΦ_tube,
      hα_smooth, hα_per_k, hL_w, hLk_m⟩ :=
    rbg_align_local_tube_transition hGauss K m τ_cur τ_new hT_cur hT_new
  have hLk_mk :
      gaussLinking K.curve
        (fun θ => τ_cur (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ)))) =
        (m : ℝ) + (k : ℝ) :=
    rbg_tube_twisted_pushoff_linking hGauss K m k τ_cur hT_cur
  have hk_real : (k : ℝ) = 0 := by linarith [hLk_m, hLk_mk]
  have hα_per : ∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ := by
    intro θ
    rw [hα_per_k θ, hk_real, zero_mul, add_zero]
  obtain ⟨δ₀, Ψ_hdl, hδ₀, hΨ_hdl_smooth, hΨ_hdl_maps, hΨ_hdl_inj,
      hΨ_hdl_bij, hΨ_hdl_norm, hΨ_hdl_col⟩ :=
    rbg_align_handle2_subscale_diffeo δ₁ Φ_tr α hδ₁.1 hΦ_smooth hΦ_zero hΦ_per
      (fun θ v hv => (hΦ_tube θ v hv).1) hα_smooth hα_per hL_w
  have hδ₀_01 : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ₀.1, by linarith [hδ₀.2, hδ₁.2]⟩
  obtain ⟨Ψ_exp, hΨ_exp_smooth, hΨ_exp_bij, hΨ_exp_fderiv, hΨ_exp_id, hΨ_exp_col⟩ :=
    rbg_align_collar_fiber_expand K m τ_new δ₀ hT_new hDisj_new hδ₀_01
  refine ⟨f₀ ∘ Ψ_exp, f₂ ∘ Ψ_hdl, ?_, ?_, ?_, ?_⟩
  · refine ⟨hT_new, hDisj_new, ?_, ?_, ?_, ?_⟩
    · refine ⟨hf₀.1.comp hΨ_exp_smooth.contDiffOn hΨ_exp_bij.mapsTo,
        hf₀.2.1.comp hΨ_exp_bij.injOn hΨ_exp_bij.mapsTo, ?_⟩
      intro q hq
      have hq' : Ψ_exp q ∈ rbgHalf4 := hΨ_exp_bij.mapsTo hq
      have hd_exp : DifferentiableAt ℝ Ψ_exp q :=
        (hΨ_exp_smooth.differentiable (by simp)).differentiableAt
      have hd_f₀ : DifferentiableAt ℝ f₀ (Ψ_exp q) := (hf₀.2.2 (Ψ_exp q) hq').1
      refine ⟨hd_f₀.comp q hd_exp, ?_⟩
      rw [fderiv_comp q hd_f₀ hd_exp, ContinuousLinearMap.coe_comp]
      exact (hf₀.2.2 (Ψ_exp q) hq').2.comp (hΨ_exp_fderiv q hq)
    · refine ⟨hf₂.1.comp hΨ_hdl_smooth.contDiffOn hΨ_hdl_maps,
        hf₂.2.1.comp hΨ_hdl_inj hΨ_hdl_maps, ?_⟩
      intro p hp
      have hp' : Ψ_hdl p ∈ handle2 := hΨ_hdl_maps hp
      have hd_hdl : DifferentiableAt ℝ Ψ_hdl p :=
        (hΨ_hdl_smooth.differentiable (by simp)).differentiableAt
      have hd_f₂ : DifferentiableAt ℝ f₂ (Ψ_hdl p) := (hf₂.2.2 (Ψ_hdl p) hp').1
      refine ⟨hd_f₂.comp p hd_hdl, ?_⟩
      rw [fderiv_comp p hd_f₂ hd_hdl, ContinuousLinearMap.coe_comp]
      exact (hf₂.2.2 (Ψ_hdl p) hp').2.comp (hΨ_hdl_bij p hp)
    · intro θ r hr w hw
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
      have hv_mem : (δ₀ * w.1, δ₀ * w.2) ∈ openDisk2 δ₁ := by
        show (δ₀ * w.1) ^ 2 + (δ₀ * w.2) ^ 2 < δ₁ ^ 2
        have hδ_sq : δ₀ ^ 2 < δ₁ ^ 2 := by nlinarith [hδ₀.1, hδ₀.2]
        nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_nonneg δ₀]
      obtain ⟨hΦ_w, hΦ_eq⟩ := hΦ_tube θ (δ₀ * w.1, δ₀ * w.2) hv_mem
      change f₂ (Ψ_hdl ((r * Real.cos θ, r * Real.sin θ), w)) =
        f₀ (Ψ_exp (τ_new (θ, w), 1 - r))
      rw [hΨ_hdl_col θ r hr w hw,
          hOv_cur (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).1 r hr (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).2 hΦ_w,
          Prod.mk.eta, hΦ_eq, hΨ_exp_col θ r hr w hw]
    · intro q hq p hp hf_eq
      have h_gt : 1 < (Ψ_hdl p).1.1 ^ 2 + (Ψ_hdl p).1.2 ^ 2 :=
        hQuot_cur (Ψ_exp q) (hΨ_exp_bij.mapsTo hq) (Ψ_hdl p) (hΨ_hdl_maps hp) hf_eq
      rwa [hΨ_hdl_norm p hp] at h_gt
  · intro q hq hq_not
    change f₀ (Ψ_exp q) = f₀ q
    rw [hΨ_exp_id q hq hq_not]
  · rw [Set.image_comp, hΨ_exp_bij.image_eq]
  · rw [Set.image_comp]
    exact Set.image_mono hΨ_hdl_maps.image_subset


theorem rbg_inner_longitude_framed_tube : ∀ (R_in : Knot),
    IsInnerRLongitude R_in →
    IsFramedTube R_in 0 rbgTauRin ∧
    rbgTauRin '' Set.prod Set.univ (openDisk2 1) ⊆ rInTorus3 ∧
    Disjoint (rbgTauRin '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 :=
by
  intro R_in hRin
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have mkR3_eq_linear : ∀ x y z : ℝ,
      BraidClosure.mkR3 x y z = (x • e₀ + y • e₁) + z • e₂ := by
    intro x y z
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3, e₀, e₁, e₂]
  let f₀ : ℝ × (ℝ × ℝ) → ℝ :=
    fun p => (3 / 4 + (1 / 1024 : ℝ) * p.2.1) * Real.cos p.1
  let f₁ : ℝ × (ℝ × ℝ) → ℝ :=
    fun p => (3 / 4 + (1 / 1024 : ℝ) * p.2.1) * Real.sin p.1
  let f₂ : ℝ × (ℝ × ℝ) → ℝ :=
    fun p => -(1 / 1024 : ℝ) * p.2.2
  have hTau_linear : rbgTauRin = fun p => (f₀ p • e₀ + f₁ p • e₁) + f₂ p • e₂ := by
    funext p
    exact mkR3_eq_linear (f₀ p) (f₁ p) (f₂ p)
  have hTau0 : ∀ p, rbgTauRin p 0 = f₀ p := by
    intro p; exact hmk0 (f₀ p) (f₁ p) (f₂ p)
  have hTau1 : ∀ p, rbgTauRin p 1 = f₁ p := by
    intro p; exact hmk1 (f₀ p) (f₁ p) (f₂ p)
  have hTau2 : ∀ p, rbgTauRin p 2 = f₂ p := by
    intro p; exact hmk2 (f₀ p) (f₁ p) (f₂ p)
  have hDisk_bounds : ∀ w ∈ openDisk2 1,
      -1 < w.1 ∧ w.1 < 1 ∧ -1 < w.2 ∧ w.2 < 1 ∧
      767 / 1024 < 3 / 4 + (1 / 1024 : ℝ) * w.1 ∧
      3 / 4 + (1 / 1024 : ℝ) * w.1 < 769 / 1024 := by
    intro w hw
    have hw' : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
    have hw1_lo : -1 < w.1 := by nlinarith [sq_nonneg (w.1 + 1), sq_nonneg w.2]
    have hw1_hi : w.1 < 1 := by nlinarith [sq_nonneg (w.1 - 1), sq_nonneg w.2]
    have hw2_lo : -1 < w.2 := by nlinarith [sq_nonneg (w.2 + 1), sq_nonneg w.1]
    have hw2_hi : w.2 < 1 := by nlinarith [sq_nonneg (w.2 - 1), sq_nonneg w.1]
    exact ⟨hw1_lo, hw1_hi, hw2_lo, hw2_hi, by linarith, by linarith⟩
  have hSmooth_r :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => 3 / 4 + (1 / 1024 : ℝ) * p.2.1) :=
    contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
  have hSmooth_f0 : ContDiff ℝ (⊤ : ℕ∞) f₀ :=
    hSmooth_r.mul (Real.contDiff_cos.comp contDiff_fst)
  have hSmooth_f1 : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
    hSmooth_r.mul (Real.contDiff_sin.comp contDiff_fst)
  have hSmooth_f2 : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) rbgTauRin := by
    rw [hTau_linear]
    exact ((hSmooth_f0.smul contDiff_const).add (hSmooth_f1.smul contDiff_const)).add
      (hSmooth_f2.smul contDiff_const)
  have hPer : ∀ θ w, rbgTauRin (θ + 2 * Real.pi, w) = rbgTauRin (θ, w) := by
    intro θ w
    simp only [rbgTauRin, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hCore : ∀ θ, rbgTauRin (θ, (0, 0)) = R_in.curve θ := by
    intro θ
    rw [hRin θ]
    have hc1 : (3 / 4 + (1 / 1024 : ℝ) * (0, (0 : ℝ)).1) * Real.cos θ = (3 / 4) * Real.cos θ := by
      ring
    have hc2 : (3 / 4 + (1 / 1024 : ℝ) * (0, (0 : ℝ)).1) * Real.sin θ = (3 / 4) * Real.sin θ := by
      ring
    have hc3 : -(1 / 1024 : ℝ) * (0, (0 : ℝ)).2 = 0 := by ring
    unfold rbgTauRin
    rw [hc1, hc2, hc3]
  have hInj : Set.InjOn rbgTauRin (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) := by
    rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ h_eq
    have hb₁ := hDisk_bounds w₁ hw₁
    have hb₂ := hDisk_bounds w₂ hw₂
    set R₁ : ℝ := 3 / 4 + (1 / 1024 : ℝ) * w₁.1
    set R₂ : ℝ := 3 / 4 + (1 / 1024 : ℝ) * w₂.1
    have hR₁_pos : 0 < R₁ := by linarith [hb₁.2.2.2.2.1]
    have hR₂_pos : 0 < R₂ := by linarith [hb₂.2.2.2.2.1]
    have h0 : R₁ * Real.cos θ₁ = R₂ * Real.cos θ₂ := by
      have := congrArg (fun v : R3 => v 0) h_eq
      simpa [hTau0, f₀, R₁, R₂] using this
    have h1 : R₁ * Real.sin θ₁ = R₂ * Real.sin θ₂ := by
      have := congrArg (fun v : R3 => v 1) h_eq
      simpa [hTau1, f₁, R₁, R₂] using this
    have h2 : -(1 / 1024 : ℝ) * w₁.2 = -(1 / 1024 : ℝ) * w₂.2 := by
      have := congrArg (fun v : R3 => v 2) h_eq
      simpa [hTau2, f₂] using this
    have hw2_eq : w₁.2 = w₂.2 := by linarith
    have hR_sq : R₁ ^ 2 = R₂ ^ 2 := by
      calc R₁ ^ 2 = R₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (R₁ * Real.cos θ₁) ^ 2 + (R₁ * Real.sin θ₁) ^ 2 := by ring
        _ = (R₂ * Real.cos θ₂) ^ 2 + (R₂ * Real.sin θ₂) ^ 2 := by rw [h0, h1]
        _ = R₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) := by ring
        _ = R₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hR_eq : R₁ = R₂ := by nlinarith
    have hw1_eq : w₁.1 = w₂.1 := by
      have : 3 / 4 + (1 / 1024 : ℝ) * w₁.1 = 3 / 4 + (1 / 1024 : ℝ) * w₂.1 := hR_eq
      linarith
    have hw_eq : w₁ = w₂ := Prod.ext hw1_eq hw2_eq
    have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
      apply mul_left_cancel₀ (ne_of_gt hR₁_pos)
      rw [h0, hR_eq]
    have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
      apply mul_left_cancel₀ (ne_of_gt hR₁_pos)
      rw [h1, hR_eq]
    have h_circ : circleMap 0 1 θ₁ = circleMap 0 1 θ₂ := by
      simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
    have hθ_eq : θ₁ = θ₂ :=
      injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith) hθ₁ hθ₂ h_circ
    exact Prod.ext hθ_eq hw_eq
  have hDet : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
      let L := fderiv ℝ rbgTauRin (θ, w)
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    intro θ w hw
    have hbw := hDisk_bounds w hw
    set p : ℝ × (ℝ × ℝ) := (θ, w)
    set R_w : ℝ := 3 / 4 + (1 / 1024 : ℝ) * w.1
    have hRw_pos : 0 < R_w := by linarith [hbw.2.2.2.2.1]
    let ℓ_θ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let ℓ_w1 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let ℓ_w2 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hℓθ : ∀ q : ℝ × (ℝ × ℝ), ℓ_θ q = q.1 := fun _ => rfl
    have hℓw1 : ∀ q : ℝ × (ℝ × ℝ), ℓ_w1 q = q.2.1 := fun _ => rfl
    have hℓw2 : ∀ q : ℝ × (ℝ × ℝ), ℓ_w2 q = q.2.2 := fun _ => rfl
    have hr_fd : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => 3 / 4 + (1 / 1024 : ℝ) * q.2.1)
        ((1 / 1024 : ℝ) • ℓ_w1) p :=
      (ℓ_w1.hasFDerivAt.const_mul (1 / 1024 : ℝ)).const_add (3 / 4 : ℝ)
    have hcos_fd := HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_cos (ℓ_θ p)) ℓ_θ.hasFDerivAt
    have hsin_fd := HasDerivAt.comp_hasFDerivAt p (Real.hasDerivAt_sin (ℓ_θ p)) ℓ_θ.hasFDerivAt
    let L₀ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      R_w • ((-Real.sin θ) • ℓ_θ) + Real.cos θ • ((1 / 1024 : ℝ) • ℓ_w1)
    let L₁ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
      R_w • ((Real.cos θ) • ℓ_θ) + Real.sin θ • ((1 / 1024 : ℝ) • ℓ_w1)
    let L₂ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := (-(1 / 1024 : ℝ)) • ℓ_w2
    have hf0_fd : HasFDerivAt f₀ L₀ p := hr_fd.mul hcos_fd
    have hf1_fd : HasFDerivAt f₁ L₁ p := hr_fd.mul hsin_fd
    have hf2_fd : HasFDerivAt f₂ L₂ p := ℓ_w2.hasFDerivAt.const_mul (-(1 / 1024 : ℝ))
    have hTau_fd : HasFDerivAt rbgTauRin
        ((L₀.smulRight e₀ + L₁.smulRight e₁) + L₂.smulRight e₂) p := by
      rw [hTau_linear]
      exact ((hf0_fd.smul_const e₀).add (hf1_fd.smul_const e₁)).add (hf2_fd.smul_const e₂)
    dsimp only
    rw [hTau_fd.fderiv]
    have hL_eval : ∀ v : ℝ × (ℝ × ℝ),
        (((L₀.smulRight e₀ + L₁.smulRight e₁) + L₂.smulRight e₂) v) =
          BraidClosure.mkR3 (L₀ v) (L₁ v) (L₂ v) := by
      intro v
      simp only [add_apply, ContinuousLinearMap.smulRight_apply]
      exact (mkR3_eq_linear (L₀ v) (L₁ v) (L₂ v)).symm
    have hdet_eq :
        det3Vec
          (((L₀.smulRight e₀ + L₁.smulRight e₁) + L₂.smulRight e₂) (1, (0, 0)))
          (((L₀.smulRight e₀ + L₁.smulRight e₁) + L₂.smulRight e₂) (0, (1, 0)))
          (((L₀.smulRight e₀ + L₁.smulRight e₁) + L₂.smulRight e₂) (0, (0, 1))) =
        (1 / 1024 : ℝ) ^ 2 * R_w * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      rw [hL_eval (1, (0, 0)), hL_eval (0, (1, 0)), hL_eval (0, (0, 1))]
      simp only [det3Vec, hmk0, hmk1, hmk2, L₀, L₁, L₂,
        add_apply, smul_apply, smul_eq_mul, hℓθ, hℓw1, hℓw2]
      ring
    rw [hdet_eq, Real.cos_sq_add_sin_sq, mul_one]
    positivity
  have hGauss : gaussLinking R_in.curve (fun θ => rbgTauRin (θ, (1 / 2, 0))) = ((0 : ℤ) : ℝ) := by
    let γ₁ : ℝ → R3 := R_in.curve
    let γ₂ : ℝ → R3 := fun θ => rbgTauRin (θ, (1 / 2, 0))
    let π₂ : R3 →L[ℝ] ℝ := inscribedProjR3 2
    have hγ₁_z : ∀ s : ℝ, γ₁ s 2 = 0 := by
      intro s
      dsimp only [γ₁]
      rw [hRin s, hmk2]
    have hγ₂_z : ∀ t : ℝ, γ₂ t 2 = 0 := by
      intro t
      dsimp only [γ₂]
      rw [hTau2]
      simp [f₂]
    have hπγ₁ : π₂ ∘ γ₁ = fun _ : ℝ => (0 : ℝ) := by
      funext s; exact hγ₁_z s
    have hπγ₂ : π₂ ∘ γ₂ = fun _ : ℝ => (0 : ℝ) := by
      funext t; exact hγ₂_z t
    have hγ₁_diff : Differentiable ℝ γ₁ := R_in.smooth.differentiable (by simp)
    have hγ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      hSmooth.comp (contDiff_id.prodMk contDiff_const)
    have hγ₂_diff : Differentiable ℝ γ₂ := hγ₂_smooth.differentiable (by simp)
    have hdγ₁_z : ∀ s : ℝ, (deriv γ₁ s) 2 = 0 := by
      intro s
      calc (deriv γ₁ s) 2 = π₂ (deriv γ₁ s) := rfl
        _ = deriv (π₂ ∘ γ₁) s :=
            ((π₂.hasFDerivAt.comp_hasDerivAt s (hγ₁_diff s).hasDerivAt).deriv).symm
        _ = deriv (fun _ : ℝ => (0 : ℝ)) s := by rw [hπγ₁]
        _ = 0 := deriv_const s (0 : ℝ)
    have hdγ₂_z : ∀ t : ℝ, (deriv γ₂ t) 2 = 0 := by
      intro t
      calc (deriv γ₂ t) 2 = π₂ (deriv γ₂ t) := rfl
        _ = deriv (π₂ ∘ γ₂) t :=
            ((π₂.hasFDerivAt.comp_hasDerivAt t (hγ₂_diff t).hasDerivAt).deriv).symm
        _ = deriv (fun _ : ℝ => (0 : ℝ)) t := by rw [hπγ₂]
        _ = 0 := deriv_const t (0 : ℝ)
    have hsub_z : ∀ s t : ℝ, (γ₁ s - γ₂ t) 2 = 0 := by
      intro s t
      have : (γ₁ s - γ₂ t) 2 = γ₁ s 2 - γ₂ t 2 := rfl
      rw [this, hγ₁_z s, hγ₂_z t, sub_zero]
    have hint_zero : ∀ s t : ℝ,
        det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3 = 0 := by
      intro s t
      have hdet0 : det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) = 0 := by
        unfold det3Vec
        rw [hdγ₁_z s, hdγ₂_z t, hsub_z s t]
        ring
      rw [hdet0, zero_div]
    change gaussLinking γ₁ γ₂ = ((0 : ℤ) : ℝ)
    unfold gaussLinking
    simp only [hint_zero, intervalIntegral.integral_zero, mul_zero, Int.cast_zero]
  have hSpatial : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
      (1 / 2 : ℝ) ≤ (rbgTauRin (θ, w) 0) ^ 2 + (rbgTauRin (θ, w) 1) ^ 2 ∧
      (rbgTauRin (θ, w) 0) ^ 2 + (rbgTauRin (θ, w) 1) ^ 2 < (7 / 8 : ℝ) ^ 2 ∧
      |rbgTauRin (θ, w) 2| ≤ 1 / 16 := by
    intro θ w hw
    have hbw := hDisk_bounds w hw
    set R_w : ℝ := 3 / 4 + (1 / 1024 : ℝ) * w.1
    have h_rho : (rbgTauRin (θ, w) 0) ^ 2 + (rbgTauRin (θ, w) 1) ^ 2 = R_w ^ 2 := by
      rw [hTau0, hTau1]
      dsimp only [f₀, f₁]
      calc (R_w * Real.cos θ) ^ 2 + (R_w * Real.sin θ) ^ 2
          = R_w ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = R_w ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have h_lo : (1 / 2 : ℝ) ≤ (rbgTauRin (θ, w) 0) ^ 2 + (rbgTauRin (θ, w) 1) ^ 2 := by
      rw [h_rho]
      nlinarith [hbw.2.2.2.2.1]
    have h_hi : (rbgTauRin (θ, w) 0) ^ 2 + (rbgTauRin (θ, w) 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := by
      rw [h_rho]
      nlinarith [hbw.2.2.2.2.1, hbw.2.2.2.2.2]
    have hz : |rbgTauRin (θ, w) 2| ≤ 1 / 16 := by
      rw [hTau2]
      dsimp only [f₂]
      rw [abs_le]
      constructor <;> linarith [hbw.2.2.1, hbw.2.2.2.1]
    exact ⟨h_lo, h_hi, hz⟩
  have hSubRin : rbgTauRin '' Set.prod Set.univ (openDisk2 1) ⊆ rInTorus3 := by
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    obtain ⟨h_lo, h_hi, hz⟩ := hSpatial θ w hw
    exact ⟨h_lo, le_of_lt h_hi, hz⟩
  have hDisjTor : Disjoint (rbgTauRin '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩ hx_tor
    have h_hi := (hSpatial θ w hw).2.1
    have h_tor_lo : (7 / 8 : ℝ) ^ 2 ≤ (rbgTauRin (θ, w) 0) ^ 2 + (rbgTauRin (θ, w) 1) ^ 2 :=
      hx_tor.1
    linarith
  exact ⟨⟨hSmooth, hPer, hCore, hInj, hDet, hGauss⟩, hSubRin, hDisjTor⟩


theorem rbg_inner_parabolic_pocket_scaling : ∃ (Λ : R3 × ℝ → R3 × ℝ),
      (ContDiffOn ℝ (⊤ : ℕ∞) Λ rbgHalf4 ∧
        Set.InjOn Λ rbgHalf4 ∧
        ∀ q ∈ rbgHalf4, DifferentiableAt ℝ Λ q ∧ Function.Bijective (fderiv ℝ Λ q)) ∧
      Set.MapsTo Λ rbgHalf4 rbgHalf4 ∧
      (∀ q ∈ rbgHalf4, q.1 ∉ rInTorus3 ∪ rbgTorus3 → -1 < q.2 → Λ q = q) ∧
      (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
        Λ (rbgTauRin (θ, w), 1 - r) = (rbgTauRin (θ, w), 1 - r)) ∧
      (∀ q ∈ rbgHalf4, |(Λ q).1 2| ≤ 1 / 64 →
        (Λ q).2 - 64 * (((Λ q).1 0) ^ 2 + ((Λ q).1 1) ^ 2) < -6403 / 100 ∨
        -3898 / 100 < (Λ q).2 - 64 * (((Λ q).1 0) ^ 2 + ((Λ q).1 1) ^ 2)) :=
by
  
  
  
  have mkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have mkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have mkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]
  have mkR3_eta : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have mkR3_basis : ∀ a b c : ℝ, BraidClosure.mkR3 a b c = a • e₀ + b • e₁ + c • e₂ := by
    intro a b c
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
  let parXi : R3 × ℝ → ℝ := fun q => q.2 - 64 * ((q.1 0) ^ 2 + (q.1 1) ^ 2)
  let parScale : ℝ → R3 × ℝ → R3 × ℝ := fun μ q =>
    (BraidClosure.mkR3 (Real.sqrt μ * q.1 0) (Real.sqrt μ * q.1 1) (q.1 2), μ * q.2)

  
  
  
  let χ_z : ℝ → ℝ := fun z =>
    1 - Real.smoothTransition ((4096 / 3 : ℝ) * (z ^ 2 - 1 / 4096))
  have hχ_sm : ContDiff ℝ (⊤ : ℕ∞) χ_z :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)))
  have hχ_bds : ∀ z : ℝ, 0 ≤ χ_z z ∧ χ_z z ≤ 1 := by
    intro z
    have h0 := Real.smoothTransition.nonneg ((4096 / 3 : ℝ) * (z ^ 2 - 1 / 4096))
    have h1 := Real.smoothTransition.le_one ((4096 / 3 : ℝ) * (z ^ 2 - 1 / 4096))
    exact ⟨by dsimp [χ_z]; linarith, by dsimp [χ_z]; linarith⟩
  have hχ_one : ∀ z : ℝ, |z| ≤ 1 / 64 → χ_z z = 1 := by
    intro z hz
    rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
    have h_arg : (4096 / 3 : ℝ) * (z ^ 2 - 1 / 4096) ≤ 0 := by nlinarith
    dsimp [χ_z]
    rw [Real.smoothTransition.zero_of_nonpos h_arg]
    ring
  have hχ_zero : ∀ z : ℝ, 1 / 32 ≤ |z| → χ_z z = 0 := by
    intro z hz
    have h_arg : 1 ≤ (4096 / 3 : ℝ) * (z ^ 2 - 1 / 4096) := by
      have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
      nlinarith
    dsimp [χ_z]
    rw [Real.smoothTransition.one_of_one_le h_arg]
    ring

  have hsymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)
  have hsymm_bds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    have h0' := Real.smoothTransition.nonneg (1 - x)
    have h1' := Real.smoothTransition.le_one (1 - x)
    unfold symmStep
    exact ⟨by linarith, by linarith⟩
  have hsymm_zero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - x)]
    norm_num
  have hsymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith : 1 - x ≤ 0)]
    norm_num
  have hsymm_add : ∀ x : ℝ, symmStep x + symmStep (1 - x) = 1 := by
    intro x
    unfold symmStep
    have h1x : 1 - (1 - x) = x := by ring
    rw [h1x]
    ring
  have hsymm_int : (∫ x in (0 : ℝ)..1, symmStep x) = 1 / 2 := by
    have h_cont : Continuous symmStep := hsymm_sm.continuous
    have h_cont_sub : Continuous (fun x : ℝ => symmStep (1 - x)) :=
      h_cont.comp (continuous_const.sub continuous_id)
    have h_sub : (∫ x in (0 : ℝ)..1, symmStep (1 - x)) = ∫ x in (0 : ℝ)..1, symmStep x := by
      simp [sub_zero, sub_self]
    have h_sum : (∫ x in (0 : ℝ)..1, symmStep x) + (∫ x in (0 : ℝ)..1, symmStep (1 - x)) = 1 := by
      rw [← intervalIntegral.integral_add (h_cont.intervalIntegrable 0 1)
            (h_cont_sub.intervalIntegrable 0 1)]
      simp_rw [hsymm_add]
      simp
    linarith

  let b_α : ℝ → ℝ := fun t =>
    symmStep (4 * t + 25592 / 100) * symmStep (-152 - 4 * t)
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) b_α :=
    (hsymm_sm.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      (hsymm_sm.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hb_cont : Continuous b_α := hb_sm.continuous
  have hb_bds : ∀ t : ℝ, 0 ≤ b_α t ∧ b_α t ≤ 1 := by
    intro t
    obtain ⟨ha0, ha1⟩ := hsymm_bds (4 * t + 25592 / 100)
    obtain ⟨hb0, hb1⟩ := hsymm_bds (-152 - 4 * t)
    dsimp [b_α]
    exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩
  have hb_lo : ∀ t : ℝ, t ≤ -6398 / 100 → b_α t = 0 := by
    intro t ht
    dsimp [b_α]
    rw [hsymm_zero (4 * t + 25592 / 100) (by linarith), zero_mul]
  have hb_hi : ∀ t : ℝ, -38 ≤ t → b_α t = 0 := by
    intro t ht
    dsimp [b_α]
    rw [hsymm_zero (-152 - 4 * t) (by linarith), mul_zero]

  have hb_int_total : (∫ t in (-6398 / 100 : ℝ)..(-38), b_α t) = 2573 / 100 := by
    have h1 : (∫ t in (-6398 / 100 : ℝ)..(-6373 / 100), b_α t) = 1 / 8 := by
      have h_eq : (∫ t in (-6398 / 100 : ℝ)..(-6373 / 100), b_α t) =
          ∫ t in (-6398 / 100 : ℝ)..(-6373 / 100), symmStep (4 * t + 25592 / 100) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [b_α]
        rw [hsymm_one (-152 - 4 * t) (by linarith [ht.2]), mul_one]
      rw [h_eq, intervalIntegral.integral_comp_mul_add symmStep (by norm_num : (4 : ℝ) ≠ 0),
          show (4 : ℝ) * (-6398 / 100) + 25592 / 100 = 0 by norm_num,
          show (4 : ℝ) * (-6373 / 100) + 25592 / 100 = 1 by norm_num,
          hsymm_int]
      norm_num
    have h2 : (∫ t in (-6373 / 100 : ℝ)..(-3825 / 100), b_α t) = 2548 / 100 := by
      have h_eq : (∫ t in (-6373 / 100 : ℝ)..(-3825 / 100), b_α t) =
          ∫ _ in (-6373 / 100 : ℝ)..(-3825 / 100), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [b_α]
        rw [hsymm_one (4 * t + 25592 / 100) (by linarith [ht.1]),
            hsymm_one (-152 - 4 * t) (by linarith [ht.2]), mul_one]
      rw [h_eq, intervalIntegral.integral_const]
      norm_num
    have h3 : (∫ t in (-3825 / 100 : ℝ)..(-38), b_α t) = 1 / 8 := by
      have h_eq : (∫ t in (-3825 / 100 : ℝ)..(-38), b_α t) =
          ∫ t in (-3825 / 100 : ℝ)..(-38), symmStep (-152 - 4 * t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [b_α]
        rw [hsymm_one (4 * t + 25592 / 100) (by linarith [ht.1]), one_mul]
      rw [h_eq, intervalIntegral.integral_comp_sub_mul symmStep (by norm_num : (4 : ℝ) ≠ 0),
          show (-152 : ℝ) - 4 * (-38) = 0 by norm_num,
          show (-152 : ℝ) - 4 * (-3825 / 100) = 1 by norm_num,
          hsymm_int]
      norm_num
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) (-6398 / 100) (-6373 / 100))
      (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) (-6373 / 100) (-3825 / 100))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) (-6398 / 100) (-3825 / 100))
      (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) (-3825 / 100) (-38))
    linarith

  let I_α : ℝ → ℝ := fun u => ∫ t in (-6398 / 100 : ℝ)..u, b_α t
  have hI_deriv : ∀ u : ℝ, HasDerivAt I_α (b_α u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      (hb_cont.intervalIntegrable _ _)
      (hb_cont.stronglyMeasurableAtFilter _ _)
      hb_cont.continuousAt
  have hI_diff : Differentiable ℝ I_α := fun u => (hI_deriv u).differentiableAt
  have hI_deriv_eq : deriv I_α = b_α := funext fun u => (hI_deriv u).deriv
  have hI_sm : ContDiff ℝ (⊤ : ℕ∞) I_α := by
    rw [contDiff_infty]
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hI_diff.continuous
    | succ n ih =>
      change ContDiff ℝ ((n : WithTop ℕ∞) + 1) I_α
      rw [contDiff_succ_iff_deriv]
      refine ⟨hI_diff, (fun h => nomatch h), ?_⟩
      rw [hI_deriv_eq]
      exact hb_sm.of_le (by simp)
  have hI_lo : ∀ u : ℝ, u ≤ -6398 / 100 → I_α u = 0 := by
    intro u hu
    dsimp [I_α]
    have h_eq : (∫ t in (-6398 / 100 : ℝ)..u, b_α t) = ∫ _ in (-6398 / 100 : ℝ)..u, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_ge hu] at ht
      exact hb_lo t ht.2
    rw [h_eq, intervalIntegral.integral_const]
    simp
  have hI_hi : ∀ u : ℝ, -38 ≤ u → I_α u = 2573 / 100 := by
    intro u hu
    dsimp [I_α]
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) (-6398 / 100) (-38))
      (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) (-38) u)
    have h_tail : (∫ t in (-38 : ℝ)..u, b_α t) = 0 := by
      have h_eq : (∫ t in (-38 : ℝ)..u, b_α t) = ∫ _ in (-38 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hu] at ht
        exact hb_hi t ht.1
      rw [h_eq, intervalIntegral.integral_const]
      simp
    linarith
  have hI_bds : ∀ u : ℝ, 0 ≤ I_α u ∧ I_α u ≤ 2573 / 100 := by
    intro u
    rcases le_total u (-6398 / 100) with hu_lo | hu_ge
    · rw [hI_lo u hu_lo]; norm_num
    · rcases le_total (-38) u with hu_hi | hu_le
      · rw [hI_hi u hu_hi]; norm_num
      · have h_nonneg1 : 0 ≤ I_α u :=
          intervalIntegral.integral_nonneg hu_ge (fun t _ => (hb_bds t).1)
        have h_nonneg2 : 0 ≤ ∫ t in u..(-38 : ℝ), b_α t :=
          intervalIntegral.integral_nonneg hu_le (fun t _ => (hb_bds t).1)
        have h_adj := intervalIntegral.integral_add_adjacent_intervals
          (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) (-6398 / 100) u)
          (hb_cont.intervalIntegrable (μ := MeasureTheory.volume) u (-38))
        exact ⟨h_nonneg1, by dsimp [I_α] at *; linarith⟩

  let α : ℝ → ℝ := fun u =>
    Real.smoothTransition ((u + 6403 / 100) / (3 / 100)) * (1 - (100 / 2573 : ℝ) * I_α u)
  have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
      (contDiff_const.sub (contDiff_const.mul hI_sm))
  have hα_bds : ∀ u : ℝ, 0 ≤ α u ∧ α u ≤ 1 := by
    intro u
    have hs0 := Real.smoothTransition.nonneg ((u + 6403 / 100) / (3 / 100))
    have hs1 := Real.smoothTransition.le_one ((u + 6403 / 100) / (3 / 100))
    obtain ⟨hi0, hi1⟩ := hI_bds u
    have hf0 : 0 ≤ 1 - (100 / 2573 : ℝ) * I_α u := by linarith
    have hf1 : 1 - (100 / 2573 : ℝ) * I_α u ≤ 1 := by linarith
    dsimp [α]
    exact ⟨mul_nonneg hs0 hf0, by nlinarith⟩
  have hα_lo : ∀ u : ℝ, u ≤ -6403 / 100 → α u = 0 := by
    intro u hu
    dsimp [α]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have hα_hi : ∀ u : ℝ, -38 ≤ u → α u = 0 := by
    intro u hu
    dsimp [α]
    rw [hI_hi u hu]
    norm_num
  have hα_peak : α (-6398 / 100) = 1 := by
    dsimp [α]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), hI_lo (-6398 / 100) le_rfl]
    norm_num
  have h_deriv_pos : ∀ z u : ℝ, -6400 / 100 < u →
      0 < deriv (fun t => t + 25 * χ_z z * α t) u := by
    intro z u hu
    have h_ev : (fun t => t + 25 * χ_z z * α t) =ᶠ[nhds u]
        (fun t => t + 25 * χ_z z * (1 - (100 / 2573 : ℝ) * I_α t)) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      have ht' : -6400 / 100 < t := ht
      dsimp [α]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    rw [h_ev.deriv_eq]
    have hd : HasDerivAt (fun t => t + 25 * χ_z z * (1 - (100 / 2573 : ℝ) * I_α t))
        (1 + 25 * χ_z z * (0 - (100 / 2573 : ℝ) * b_α u)) u :=
      (hasDerivAt_id u).add
        (((hasDerivAt_const u (1 : ℝ)).sub ((hI_deriv u).const_mul (100 / 2573 : ℝ))).const_mul
          (25 * χ_z z))
    rw [hd.deriv]
    obtain ⟨hχ0, hχ1⟩ := hχ_bds z
    obtain ⟨hb0, hb1⟩ := hb_bds u
    nlinarith
  have h_mono : ∀ z : ℝ,
      StrictMonoOn (fun t => t + 25 * χ_z z * α t) (Set.Ici (-6398 / 100)) := by
    intro z
    apply strictMonoOn_of_deriv_pos (convex_Ici (-6398 / 100))
    · exact (contDiff_id.add (contDiff_const.mul hα_sm)).continuous.continuousOn
    · intro u hu
      rw [interior_Ici] at hu
      have hu' : -6398 / 100 < u := hu
      exact h_deriv_pos z u (by linarith)

  
  
  
  have h_gap : ∀ q ∈ rbgHalf4, |q.1 2| ≤ 3 / 64 →
      parXi q < -6404 / 100 ∨ -6397 / 100 < parXi q := by
    intro q hq hz
    by_contra h_not
    push Not at h_not
    rcases h_not with ⟨hxi_lo, hxi_hi⟩
    rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
    have hz_sq : (q.1 2) ^ 2 ≤ 9 / 4096 := by nlinarith
    have hxi_sq : (parXi q + 64) ^ 2 ≤ 1 / 625 := by nlinarith
    set ρ_sq : ℝ := (q.1 0) ^ 2 + (q.1 1) ^ 2
    have hρ_sq_nonneg : 0 ≤ ρ_sq := by positivity
    rcases le_or_gt ρ_sq 1 with hρ_le | hρ_gt
    · have hu : (q.1 0, q.1 1) ∈ disk2 := hρ_le
      have h_bowl := hq.2 (q.1 0, q.1 1) hu
      have h_vert : q.2 + 64 * (1 - (q.1 0) ^ 2 - (q.1 1) ^ 2) = parXi q + 64 := by
        dsimp [parXi]; ring
      rw [h_vert] at h_bowl
      nlinarith
    · set ρ : ℝ := Real.sqrt ρ_sq
      have hρ_sq_eq : ρ ^ 2 = ρ_sq := Real.sq_sqrt hρ_sq_nonneg
      have hρ_gt1 : 1 < ρ := by
        have h1 : Real.sqrt 1 < Real.sqrt ρ_sq := Real.sqrt_lt_sqrt (by norm_num) hρ_gt
        simpa using h1
      have hρ_ne : ρ ≠ 0 := by linarith
      have hq2_neg : q.2 < 0 := hq.1
      have h_diff_lt : ρ_sq - 1 < 1 / 1600 := by
        dsimp [parXi] at hxi_lo
        linarith
      have hρ_sub_lt : ρ - 1 < 1 / 3200 := by nlinarith
      have hρ_sub_sq : (ρ - 1) ^ 2 < 1 / 2560000 := by nlinarith
      have hq2_lo : -1 / 25 < q.2 := by
        dsimp [parXi] at hxi_lo
        linarith
      have hq2_sq : (q.2) ^ 2 < 1 / 625 := by nlinarith
      let u : ℝ × ℝ := (q.1 0 / ρ, q.1 1 / ρ)
      have hu_norm : u.1 ^ 2 + u.2 ^ 2 = 1 := by
        dsimp [u]
        have : (q.1 0 / ρ) ^ 2 + (q.1 1 / ρ) ^ 2 = ρ_sq / (ρ ^ 2) := by ring
        rw [this, hρ_sq_eq, div_self (by linarith)]
      have hu : u ∈ disk2 := by show u.1 ^ 2 + u.2 ^ 2 ≤ 1; linarith
      have h_dxy : (q.1 0 - u.1) ^ 2 + (q.1 1 - u.2) ^ 2 = (ρ - 1) ^ 2 := by
        dsimp [u]
        field_simp [hρ_ne]
        nlinarith [hρ_sq_eq]
      have h_bowl := hq.2 u hu
      have h_vert : q.2 + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) = q.2 := by
        linarith [hu_norm]
      rw [h_dxy, h_vert] at h_bowl
      linarith

  have h_ray : ∀ q ∈ rbgHalf4, -64 < parXi q →
      ∀ μ ∈ Set.Ioc (0 : ℝ) 1, parScale μ q ∈ rbgHalf4 := by
    intro q hq hxi_gt μ ⟨hμ_pos, hμ_le⟩
    rcases eq_or_lt_of_le hμ_le with rfl | hμ_lt
    · have h_id : parScale 1 q = q := by
        apply Prod.ext
        · dsimp [parScale]
          rw [Real.sqrt_one, one_mul, one_mul]
          exact mkR3_eta q.1
        · dsimp [parScale]; ring
      rw [h_id]; exact hq
    · set lam : ℝ := Real.sqrt μ
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hμ_pos
      have hlam_sq : lam ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ_pos)
      have hlam_lt1 : lam < 1 := by
        have h1 : Real.sqrt μ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hμ_pos) hμ_lt
        simpa using h1
      have hq2_neg : q.2 < 0 := hq.1
      refine ⟨by dsimp [parScale]; nlinarith, fun u_t hu_t => ?_⟩
      dsimp [parScale]
      rw [mkR3_0, mkR3_1, mkR3_2]
      set R_sq : ℝ := u_t.1 ^ 2 + u_t.2 ^ 2
      have hR_sq_le1 : R_sq ≤ 1 := hu_t
      have hR_sq_nonneg : 0 ≤ R_sq := by positivity
      set ρ_sq : ℝ := (q.1 0) ^ 2 + (q.1 1) ^ 2
      have hρ_sq_nonneg : 0 ≤ ρ_sq := by positivity
      have hρ_sq_lt1 : ρ_sq < 1 := by
        dsimp [parXi] at hxi_gt
        linarith
      set Δ_v : ℝ := μ * q.2 + 64 * (1 - R_sq)
      have h_vert_t : μ * q.2 + 64 * (1 - u_t.1 ^ 2 - u_t.2 ^ 2) = Δ_v := by
        dsimp [Δ_v, R_sq]; ring
      rw [h_vert_t]
      rcases le_or_gt (parXi q + 64) Δ_v with h_sub_a | h_sub_b
      · have hu : (q.1 0, q.1 1) ∈ disk2 := by show ρ_sq ≤ 1; linarith
        have h_bowl := hq.2 (q.1 0, q.1 1) hu
        have h_v0 : q.2 + 64 * (1 - (q.1 0) ^ 2 - (q.1 1) ^ 2) = parXi q + 64 := by
          dsimp [parXi]; ring
        rw [h_v0] at h_bowl
        have h_pos_xi : 0 < parXi q + 64 := by linarith
        have h_sq_le : (parXi q + 64) ^ 2 ≤ Δ_v ^ 2 := by nlinarith
        nlinarith [sq_nonneg (lam * q.1 0 - u_t.1), sq_nonneg (lam * q.1 1 - u_t.2)]
      · set A : ℝ := 1 - (Δ_v - q.2) / 64
        have hA_gt_ρ : ρ_sq < A := by
          dsimp [A, parXi] at *
          linarith
        have hA_lt_R : A < R_sq := by
          dsimp [A, Δ_v]
          nlinarith
        set ρ : ℝ := Real.sqrt ρ_sq
        set r_u : ℝ := Real.sqrt A
        set R_u : ℝ := Real.sqrt R_sq
        have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg ρ_sq
        have hR_nonneg : 0 ≤ R_u := Real.sqrt_nonneg R_sq
        have hρ_sq_eq : ρ ^ 2 = ρ_sq := Real.sq_sqrt hρ_sq_nonneg
        have hr_sq_eq : r_u ^ 2 = A := Real.sq_sqrt (by linarith)
        have hR_sq_eq : R_u ^ 2 = R_sq := Real.sq_sqrt hR_sq_nonneg
        have h_ρ_lt_r : ρ < r_u := Real.sqrt_lt_sqrt hρ_sq_nonneg hA_gt_ρ
        have h_r_lt_R : r_u < R_u := Real.sqrt_lt_sqrt (by linarith) hA_lt_R
        have h_lam_ρ_le : lam * ρ ≤ ρ := by nlinarith
        have h_rad_sq_lt : (r_u - ρ) ^ 2 < (R_u - lam * ρ) ^ 2 := by nlinarith
        have h_bowl_u : 1 / 256 < (r_u - ρ) ^ 2 + (q.1 2) ^ 2 + Δ_v ^ 2 := by
          rcases eq_or_lt_of_le hρ_sq_nonneg with hρ0 | hρ_pos
          · have hq0 : q.1 0 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
            have hq1 : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
            have hρ_zero : ρ = 0 := by dsimp [ρ]; rw [← hρ0, Real.sqrt_zero]
            have hu : (r_u, (0 : ℝ)) ∈ disk2 := by
              show r_u ^ 2 + 0 ^ 2 ≤ 1
              linarith [hr_sq_eq]
            have hb := hq.2 (r_u, 0) hu
            dsimp at hb
            have hv : q.2 + 64 * (1 - r_u ^ 2 - (0 : ℝ) ^ 2) = Δ_v := by
              rw [hr_sq_eq]; dsimp [A]; ring
            rw [hq0, hq1, hv] at hb
            rw [hρ_zero]
            linarith
          · have hρ_pos' : 0 < ρ := Real.sqrt_pos.mpr hρ_pos
            have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos'
            let u : ℝ × ℝ := ((r_u / ρ) * q.1 0, (r_u / ρ) * q.1 1)
            have hu_sq : u.1 ^ 2 + u.2 ^ 2 = A := by
              dsimp [u]
              have : ((r_u / ρ) * q.1 0) ^ 2 + ((r_u / ρ) * q.1 1) ^ 2 =
                  (r_u ^ 2 / ρ ^ 2) * ρ_sq := by ring
              rw [this, hρ_sq_eq, hr_sq_eq]
              field_simp [hρ_ne]
            have hu : u ∈ disk2 := by show u.1 ^ 2 + u.2 ^ 2 ≤ 1; linarith
            have hb := hq.2 u hu
            have hdxy : (q.1 0 - u.1) ^ 2 + (q.1 1 - u.2) ^ 2 = (r_u - ρ) ^ 2 := by
              dsimp [u]
              field_simp [hρ_ne]
              nlinarith [hρ_sq_eq]
            have hv : q.2 + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) = Δ_v := by
              have h1 : u.1 ^ 2 + u.2 ^ 2 = A := hu_sq
              dsimp [A] at h1
              linarith
            rw [hdxy, hv] at hb
            exact hb
        have h_cs : q.1 0 * u_t.1 + q.1 1 * u_t.2 ≤ ρ * R_u := by
          have h_lag : (q.1 0 * u_t.1 + q.1 1 * u_t.2) ^ 2 +
              (q.1 0 * u_t.2 - q.1 1 * u_t.1) ^ 2 = (ρ * R_u) ^ 2 := by
            calc (q.1 0 * u_t.1 + q.1 1 * u_t.2) ^ 2 + (q.1 0 * u_t.2 - q.1 1 * u_t.1) ^ 2
                = ρ_sq * R_sq := by dsimp [ρ_sq, R_sq]; ring
              _ = ρ ^ 2 * R_u ^ 2 := by rw [hρ_sq_eq, hR_sq_eq]
              _ = (ρ * R_u) ^ 2 := by ring
          have h_prod_nonneg : 0 ≤ ρ * R_u := mul_nonneg hρ_nonneg hR_nonneg
          by_contra h_gt
          nlinarith [sq_nonneg (q.1 0 * u_t.2 - q.1 1 * u_t.1)]
        have h_dxy_ge : (R_u - lam * ρ) ^ 2 ≤
            (lam * q.1 0 - u_t.1) ^ 2 + (lam * q.1 1 - u_t.2) ^ 2 := by
          have h_exp : (lam * q.1 0 - u_t.1) ^ 2 + (lam * q.1 1 - u_t.2) ^ 2 =
              lam ^ 2 * ρ_sq - 2 * lam * (q.1 0 * u_t.1 + q.1 1 * u_t.2) + R_sq := by
            dsimp [ρ_sq, R_sq]; ring
          rw [h_exp, ← hρ_sq_eq, ← hR_sq_eq]
          nlinarith
        linarith

  have h_ext_col : ∀ q ∈ rbgHalf4, q.1 ∉ rInTorus3 ∪ rbgTorus3 → -1 < q.2 →
      1 / 32 ≤ |q.1 2| ∨ parXi q ≤ -6403 / 100 ∨ -38 ≤ parXi q := by
    intro q hq h_not_tor hq2_gt
    rcases lt_or_ge (1 / 16 : ℝ) |q.1 2| with hz_big | hz_le
    · exact Or.inl (by linarith)
    · set ρ_sq : ℝ := (q.1 0) ^ 2 + (q.1 1) ^ 2
      rcases lt_or_ge ρ_sq (1 / 2) with hρ_lo | hρ_ge
      · right; right
        dsimp [parXi]
        linarith
      · have h_not_in : q.1 ∉ rInTorus3 := fun h => h_not_tor (Or.inl h)
        have h_not_rbg : q.1 ∉ rbgTorus3 := fun h => h_not_tor (Or.inr h)
        have hρ_gt78 : (7 / 8 : ℝ) ^ 2 < ρ_sq := by
          by_contra h_le
          exact h_not_in ⟨hρ_ge, not_lt.mp h_le, hz_le⟩
        have hρ_gt98 : (9 / 8 : ℝ) ^ 2 < ρ_sq := by
          by_contra h_le
          exact h_not_rbg ⟨le_of_lt hρ_gt78, not_lt.mp h_le, hz_le⟩
        right; left
        have hq2_lt : q.2 < 0 := hq.1
        dsimp [parXi]
        linarith

  have h_tau_col : ∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
      -38 ≤ parXi (rbgTauRin (θ, w), 1 - r) := by
    intro θ r ⟨hr1, hr2⟩ w hw
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
    have hw1_lo : -1 / 2 < w.1 := by nlinarith [sq_nonneg w.2]
    have hw1_hi : w.1 < 1 / 2 := by nlinarith [sq_nonneg w.2]
    have h_rad : ((rbgTauRin (θ, w)) 0) ^ 2 + ((rbgTauRin (θ, w)) 1) ^ 2 =
        (3 / 4 + (1 / 1024 : ℝ) * w.1) ^ 2 := by
      dsimp [rbgTauRin]
      rw [mkR3_0, mkR3_1]
      calc ((3 / 4 + (1 / 1024 : ℝ) * w.1) * Real.cos θ) ^ 2 +
            ((3 / 4 + (1 / 1024 : ℝ) * w.1) * Real.sin θ) ^ 2
          = (3 / 4 + (1 / 1024 : ℝ) * w.1) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = (3 / 4 + (1 / 1024 : ℝ) * w.1) ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
    have h_rad_lt : ((rbgTauRin (θ, w)) 0) ^ 2 + ((rbgTauRin (θ, w)) 1) ^ 2 < 57 / 100 := by
      rw [h_rad]
      nlinarith
    dsimp [parXi]
    linarith

  
  
  
  let Φ_ξ : ℝ × ℝ → ℝ := fun p => p.2 + 25 * χ_z p.1 * α p.2
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_ξ :=
    contDiff_snd.add ((contDiff_const.mul (hχ_sm.comp contDiff_fst)).mul (hα_sm.comp contDiff_snd))
  have hΦ_neg : ∀ z u : ℝ, u < 0 → Φ_ξ (z, u) < 0 := by
    intro z u hu
    rcases le_or_gt (-38 : ℝ) u with hu_hi | hu_lo
    · dsimp [Φ_ξ]; rw [hα_hi u hu_hi]; linarith
    · obtain ⟨hχ0, hχ1⟩ := hχ_bds z
      obtain ⟨hα0, hα1⟩ := hα_bds u
      dsimp [Φ_ξ]
      nlinarith

  let Λ : R3 × ℝ → R3 × ℝ := fun q =>
    parScale (Φ_ξ (q.1 2, parXi q) / parXi q) q

  let p₁ : (R3 × ℝ) →L[ℝ] R3 := ContinuousLinearMap.fst ℝ R3 ℝ
  let p₂ : (R3 × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ R3 ℝ
  let c₀ : (R3 × ℝ) →L[ℝ] ℝ := (inscribedProjR3 0).comp p₁
  let c₁ : (R3 × ℝ) →L[ℝ] ℝ := (inscribedProjR3 1).comp p₁
  let c₂ : (R3 × ℝ) →L[ℝ] ℝ := (inscribedProjR3 2).comp p₁
  have hc₀_eval : ∀ q : R3 × ℝ, c₀ q = q.1 0 := fun _ => rfl
  have hc₁_eval : ∀ q : R3 × ℝ, c₁ q = q.1 1 := fun _ => rfl
  have hc₂_eval : ∀ q : R3 × ℝ, c₂ q = q.1 2 := fun _ => rfl

  have hXi_sm : ContDiff ℝ (⊤ : ℕ∞) parXi := by
    have h_eq : parXi = fun q => p₂ q - 64 * ((c₀ q) ^ 2 + (c₁ q) ^ 2) := rfl
    rw [h_eq]
    exact p₂.contDiff.sub (contDiff_const.mul ((c₀.contDiff.pow 2).add (c₁.contDiff.pow 2)))

  let Ω : Set (R3 × ℝ) := {q | parXi q < 0}
  have hΩ_open : IsOpen Ω := isOpen_lt hXi_sm.continuous continuous_const

  let Ψ_par : R3 × ℝ → R3 × ℝ := fun q => (q.1, parXi q)
  let Ψ_par_inv : R3 × ℝ → R3 × ℝ := fun p =>
    (p.1, p.2 + 64 * ((p.1 0) ^ 2 + (p.1 1) ^ 2))
  have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ_par := p₁.contDiff.prodMk hXi_sm
  have hΨ_inv_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ_par_inv := by
    have h_eq : Ψ_par_inv = fun p => (p₁ p, p₂ p + 64 * ((c₀ p) ^ 2 + (c₁ p) ^ 2)) := rfl
    rw [h_eq]
    exact p₁.contDiff.prodMk
      (p₂.contDiff.add (contDiff_const.mul ((c₀.contDiff.pow 2).add (c₁.contDiff.pow 2))))
  have hΨ_diff : Differentiable ℝ Ψ_par := hΨ_sm.differentiable (by simp)
  have hΨ_inv_diff : Differentiable ℝ Ψ_par_inv := hΨ_inv_sm.differentiable (by simp)
  have hΨ_left_inv : ∀ q : R3 × ℝ, Ψ_par_inv (Ψ_par q) = q := by
    intro q
    apply Prod.ext
    · rfl
    · dsimp [Ψ_par, Ψ_par_inv, parXi]
      ring
  have hΨ_right_inv : ∀ p : R3 × ℝ, Ψ_par (Ψ_par_inv p) = p := by
    intro p
    apply Prod.ext
    · rfl
    · dsimp [Ψ_par, Ψ_par_inv, parXi]
      ring
  have hΨ_fderiv_bij : ∀ q : R3 × ℝ, Function.Bijective (fderiv ℝ Ψ_par q) := by
    intro q
    have hL : (fderiv ℝ Ψ_par_inv (Ψ_par q)).comp (fderiv ℝ Ψ_par q) =
        ContinuousLinearMap.id ℝ (R3 × ℝ) := by
      rw [← fderiv_comp q (hΨ_inv_diff (Ψ_par q)) (hΨ_diff q),
          show Ψ_par_inv ∘ Ψ_par = id from funext hΨ_left_inv, fderiv_id]
    have hR : (fderiv ℝ Ψ_par q).comp (fderiv ℝ Ψ_par_inv (Ψ_par q)) =
        ContinuousLinearMap.id ℝ (R3 × ℝ) := by
      have hR' := fderiv_comp (Ψ_par q) (hΨ_diff (Ψ_par_inv (Ψ_par q))) (hΨ_inv_diff (Ψ_par q))
      rw [hΨ_left_inv q] at hR'
      rw [← hR', show Ψ_par ∘ Ψ_par_inv = id from funext hΨ_right_inv, fderiv_id]
    refine ⟨fun u v huv => ?_, fun w => ⟨fderiv ℝ Ψ_par_inv (Ψ_par q) w, ?_⟩⟩
    · have hu := ContinuousLinearMap.ext_iff.mp hL u
      have hv := ContinuousLinearMap.ext_iff.mp hL v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [← hu, ← hv, huv]
    · have hw := ContinuousLinearMap.ext_iff.mp hR w
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hw
  have hΨ_inv_fderiv_bij : ∀ p : R3 × ℝ, Function.Bijective (fderiv ℝ Ψ_par_inv p) := by
    intro p
    have hL : (fderiv ℝ Ψ_par (Ψ_par_inv p)).comp (fderiv ℝ Ψ_par_inv p) =
        ContinuousLinearMap.id ℝ (R3 × ℝ) := by
      rw [← fderiv_comp p (hΨ_diff (Ψ_par_inv p)) (hΨ_inv_diff p),
          show Ψ_par ∘ Ψ_par_inv = id from funext hΨ_right_inv, fderiv_id]
    have hR : (fderiv ℝ Ψ_par_inv p).comp (fderiv ℝ Ψ_par (Ψ_par_inv p)) =
        ContinuousLinearMap.id ℝ (R3 × ℝ) := by
      have hR' := fderiv_comp (Ψ_par_inv p) (hΨ_inv_diff (Ψ_par (Ψ_par_inv p)))
        (hΨ_diff (Ψ_par_inv p))
      rw [hΨ_right_inv p] at hR'
      rw [← hR', show Ψ_par_inv ∘ Ψ_par = id from funext hΨ_left_inv, fderiv_id]
    refine ⟨fun u v huv => ?_, fun w => ⟨fderiv ℝ Ψ_par (Ψ_par_inv p) w, ?_⟩⟩
    · have hu := ContinuousLinearMap.ext_iff.mp hL u
      have hv := ContinuousLinearMap.ext_iff.mp hL v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [← hu, ← hv, huv]
    · have hw := ContinuousLinearMap.ext_iff.mp hR w
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hw

  let lam_fn : ℝ × ℝ → ℝ := fun w => Real.sqrt (Φ_ξ w / w.2)
  have hlam_cd : ∀ w : ℝ × ℝ, w.2 < 0 → ContDiffAt ℝ (⊤ : ℕ∞) lam_fn w := by
    intro w hw
    have h_div_pos : 0 < Φ_ξ w / w.2 := div_pos_of_neg_of_neg (hΦ_neg w.1 w.2 hw) hw
    exact ((hΦ_sm.contDiffAt.div contDiff_snd.contDiffAt (ne_of_lt hw)).sqrt (ne_of_gt h_div_pos))
  have hlam_diff : ∀ w : ℝ × ℝ, w.2 < 0 → DifferentiableAt ℝ lam_fn w :=
    fun w hw => (hlam_cd w hw).differentiableAt (by simp)

  let π₂₄ : (R3 × ℝ) →L[ℝ] (ℝ × ℝ) := c₂.prod p₂
  let G : R3 × ℝ → R3 × ℝ := fun p =>
    ((lam_fn (π₂₄ p) * c₀ p) • e₀ + (lam_fn (π₂₄ p) * c₁ p) • e₁ + (c₂ p) • e₂,
     Φ_ξ (π₂₄ p))
  have hG_cd : ∀ p : R3 × ℝ, p.2 < 0 → ContDiffAt ℝ (⊤ : ℕ∞) G p := by
    intro p hp
    have hlam_p : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => lam_fn (π₂₄ x)) p :=
      (hlam_cd (π₂₄ p) hp).comp p π₂₄.contDiff.contDiffAt
    have hΦp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Φ_ξ (π₂₄ x)) p :=
      hΦ_sm.contDiffAt.comp p π₂₄.contDiff.contDiffAt
    exact ((((hlam_p.mul c₀.contDiff.contDiffAt).smul contDiffAt_const).add
      ((hlam_p.mul c₁.contDiff.contDiffAt).smul contDiffAt_const)).add
      (c₂.contDiff.contDiffAt.smul contDiffAt_const)).prodMk hΦp
  have hG_diff : ∀ p : R3 × ℝ, p.2 < 0 → DifferentiableAt ℝ G p :=
    fun p hp => (hG_cd p hp).differentiableAt (by simp)

  have h_conj : ∀ q ∈ Ω, Ψ_par_inv (G (Ψ_par q)) = Λ q := by
    intro q hq
    have hxi_neg : parXi q < 0 := hq
    set μ : ℝ := Φ_ξ (q.1 2, parXi q) / parXi q
    have hμ_pos : 0 < μ := div_pos_of_neg_of_neg (hΦ_neg (q.1 2) (parXi q) hxi_neg) hxi_neg
    have h_fst : (G (Ψ_par q)).1 =
        BraidClosure.mkR3 (Real.sqrt μ * q.1 0) (Real.sqrt μ * q.1 1) (q.1 2) := by
      rw [mkR3_basis]
      rfl
    apply Prod.ext
    · dsimp [Ψ_par_inv, Λ, parScale]
      exact h_fst
    · dsimp [Ψ_par_inv, Λ, parScale]
      have hG2 : (G (Ψ_par q)).2 = Φ_ξ (q.1 2, parXi q) := rfl
      rw [hG2, h_fst, mkR3_0, mkR3_1]
      have h_sq : (Real.sqrt μ * q.1 0) ^ 2 + (Real.sqrt μ * q.1 1) ^ 2 =
          μ * ((q.1 0) ^ 2 + (q.1 1) ^ 2) := by
        calc (Real.sqrt μ * q.1 0) ^ 2 + (Real.sqrt μ * q.1 1) ^ 2
            = (Real.sqrt μ) ^ 2 * ((q.1 0) ^ 2 + (q.1 1) ^ 2) := by ring
          _ = μ * ((q.1 0) ^ 2 + (q.1 1) ^ 2) := by rw [Real.sq_sqrt (le_of_lt hμ_pos)]
      rw [h_sq]
      have h_mul : μ * parXi q = Φ_ξ (q.1 2, parXi q) :=
        div_mul_cancel₀ _ (ne_of_lt hxi_neg)
      dsimp [parXi] at h_mul
      linarith

  have hΛ_ev_eq : ∀ q ∈ Ω, Λ =ᶠ[nhds q] (Ψ_par_inv ∘ G ∘ Ψ_par) := by
    intro q hq
    filter_upwards [hΩ_open.mem_nhds hq] with x hx
    exact (h_conj x hx).symm
  have hΛ_cd_at : ∀ q ∈ Ω, ContDiffAt ℝ (⊤ : ℕ∞) Λ q := by
    intro q hq
    have h_comp : ContDiffAt ℝ (⊤ : ℕ∞) (Ψ_par_inv ∘ G ∘ Ψ_par) q :=
      hΨ_inv_sm.contDiffAt.comp q ((hG_cd (Ψ_par q) hq).comp q hΨ_sm.contDiffAt)
    exact h_comp.congr_of_eventuallyEq (hΛ_ev_eq q hq)
  have hΛ_contDiff_Ω : ContDiffOn ℝ (⊤ : ℕ∞) Λ Ω :=
    hΩ_open.contDiffOn_iff.mpr hΛ_cd_at
  have hΛ_diff_Ω : ∀ q ∈ Ω, DifferentiableAt ℝ Λ q :=
    fun q hq => (hΛ_cd_at q hq).differentiableAt (by simp)

  have hG_fderiv_bij : ∀ p : R3 × ℝ, p.2 < 0 →
      0 < deriv (fun u => Φ_ξ (p.1 2, u)) p.2 →
      Function.Bijective (fderiv ℝ G p) := by
    intro p hp h_dpos
    set w₀ : ℝ × ℝ := π₂₄ p
    have hw₀ : w₀.2 < 0 := hp
    have hlam_pos : 0 < lam_fn w₀ :=
      Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (hΦ_neg w₀.1 w₀.2 hw₀) hw₀)
    let dlam : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ lam_fn w₀
    let dΦ : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ Φ_ξ w₀
    have hf_lam : HasFDerivAt (fun x => lam_fn (π₂₄ x)) (dlam.comp π₂₄) p := by
      exact HasFDerivAt.comp p (hlam_diff w₀ hw₀).hasFDerivAt π₂₄.hasFDerivAt
    have hf_Φ : HasFDerivAt (fun x => Φ_ξ (π₂₄ x)) (dΦ.comp π₂₄) p := by
      exact HasFDerivAt.comp p (hΦ_sm.differentiable (by simp) w₀).hasFDerivAt π₂₄.hasFDerivAt
    let LG : (R3 × ℝ) →L[ℝ] (R3 × ℝ) :=
      (((lam_fn w₀ • c₀ + c₀ p • (dlam.comp π₂₄)).smulRight e₀ +
        (lam_fn w₀ • c₁ + c₁ p • (dlam.comp π₂₄)).smulRight e₁ +
        c₂.smulRight e₂).prod (dΦ.comp π₂₄))
    have hf_G : HasFDerivAt G LG p := by
      exact ((((hf_lam.mul c₀.hasFDerivAt).smul_const e₀).add
         ((hf_lam.mul c₁.hasFDerivAt).smul_const e₁)).add
        (c₂.hasFDerivAt.smul_const e₂)).prodMk hf_Φ
    have hd_slice : HasDerivAt (fun u => Φ_ξ (p.1 2, u)) (dΦ (0, 1)) p.2 := by
      have h_pair : HasDerivAt (fun u : ℝ => (p.1 2, u)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 (p.1 2)).prodMk (hasDerivAt_id p.2)
      have h_Φ_fd : HasFDerivAt Φ_ξ dΦ (p.1 2, p.2) :=
        (hΦ_sm.differentiable (by simp) w₀).hasFDerivAt
      exact h_Φ_fd.comp_hasDerivAt p.2 h_pair
    have hdΦ_pos : 0 < dΦ (0, 1) := by
      rw [← hd_slice.deriv]
      exact h_dpos
    have hG_inj : Function.Injective (fderiv ℝ G p) := by
      intro u v huv
      have h_diff_zero : fderiv ℝ G p (u - v) = 0 := by
        rw [map_sub, huv, sub_self]
      set δ : R3 × ℝ := u - v
      rw [hf_G.fderiv] at h_diff_zero
      have h_snd : dΦ (δ.1 2, δ.2) = 0 := by
        have h2 := congrArg Prod.snd h_diff_zero
        simpa [LG, π₂₄, hc₂_eval, p₂] using h2
      have h_fst_2 : δ.1 2 = 0 := by
        have h1 := congrArg (fun x : R3 × ℝ => x.1 2) h_diff_zero
        simpa [LG, e₀, e₁, e₂, BraidClosure.mkR3, hc₂_eval] using h1
      have hk_zero : δ.2 = 0 := by
        rw [h_fst_2] at h_snd
        have h_smul : ((0 : ℝ), δ.2) = δ.2 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [h_smul, dΦ.map_smul, smul_eq_mul] at h_snd
        nlinarith
      have hπ_zero : π₂₄ δ = 0 := by
        ext
        · exact h_fst_2
        · exact hk_zero
      have h_fst_0 : δ.1 0 = 0 := by
        have h0 := congrArg (fun x : R3 × ℝ => x.1 0) h_diff_zero
        simp only [LG, ContinuousLinearMap.prod_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          smul_apply, smul_eq_mul, hπ_zero, map_zero, mul_zero, add_zero,
          Prod.fst_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
          e₀, e₁, e₂, mkR3_0, hc₀_eval, hc₁_eval, hc₂_eval] at h0
        nlinarith
      have h_fst_1 : δ.1 1 = 0 := by
        have h1 := congrArg (fun x : R3 × ℝ => x.1 1) h_diff_zero
        simp only [LG, ContinuousLinearMap.prod_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          smul_apply, smul_eq_mul, hπ_zero, map_zero, mul_zero, add_zero,
          zero_add, Prod.fst_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
          e₀, e₁, e₂, mkR3_1, hc₀_eval, hc₁_eval, hc₂_eval] at h1
        nlinarith
      have hδ1 : δ.1 = 0 := by
        apply PiLp.ext
        intro i
        fin_cases i
        · exact h_fst_0
        · exact h_fst_1
        · exact h_fst_2
      have hδ : δ = 0 := Prod.ext hδ1 hk_zero
      exact sub_eq_zero.mp hδ
    exact ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩

  have hΛ_fderiv_bij : ∀ q ∈ Ω, 0 < deriv (fun u => Φ_ξ (q.1 2, u)) (parXi q) →
      Function.Bijective (fderiv ℝ Λ q) := by
    intro q hq h_dpos
    rw [(hΛ_ev_eq q hq).fderiv_eq]
    have h_c1 : DifferentiableAt ℝ (G ∘ Ψ_par) q :=
      (hG_diff (Ψ_par q) hq).comp q (hΨ_diff q)
    rw [fderiv_comp q (hΨ_inv_diff (G (Ψ_par q))) h_c1,
        fderiv_comp q (hG_diff (Ψ_par q) hq) (hΨ_diff q)]
    exact (hΨ_inv_fderiv_bij (G (Ψ_par q))).comp
      ((hG_fderiv_bij (Ψ_par q) hq h_dpos).comp (hΨ_fderiv_bij q))

  
  
  
  have half4_sub_Ω : rbgHalf4 ⊆ Ω := by
    intro q hq
    show parXi q < 0
    have hq2 : q.2 < 0 := hq.1
    dsimp [parXi]
    nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]

  have lam_eq_self_of_zero : ∀ q : R3 × ℝ, parXi q < 0 →
      χ_z (q.1 2) * α (parXi q) = 0 → Λ q = q := by
    intro q hxi h_zero
    have hΦ_eq : Φ_ξ (q.1 2, parXi q) = parXi q := by
      dsimp [Φ_ξ]
      linarith
    have hμ_one : Φ_ξ (q.1 2, parXi q) / parXi q = 1 := by
      rw [hΦ_eq]
      exact div_self (ne_of_lt hxi)
    dsimp [Λ]
    rw [hμ_one]
    apply Prod.ext
    · dsimp [parScale]
      rw [Real.sqrt_one, one_mul, one_mul]
      exact mkR3_eta q.1
    · dsimp [parScale]; ring

  have lam_z_and_xi : ∀ q : R3 × ℝ, parXi q < 0 →
      (Λ q).1 2 = q.1 2 ∧ parXi (Λ q) = Φ_ξ (q.1 2, parXi q) := by
    intro q hxi
    set μ : ℝ := Φ_ξ (q.1 2, parXi q) / parXi q
    have hμ_pos : 0 < μ := div_pos_of_neg_of_neg (hΦ_neg (q.1 2) (parXi q) hxi) hxi
    refine ⟨by dsimp [Λ, parScale]; rw [mkR3_2], ?_⟩
    dsimp [Λ, parScale, parXi]
    rw [mkR3_0, mkR3_1]
    have h_sq : (Real.sqrt μ * q.1 0) ^ 2 + (Real.sqrt μ * q.1 1) ^ 2 =
        μ * ((q.1 0) ^ 2 + (q.1 1) ^ 2) := by
      calc (Real.sqrt μ * q.1 0) ^ 2 + (Real.sqrt μ * q.1 1) ^ 2
          = (Real.sqrt μ) ^ 2 * ((q.1 0) ^ 2 + (q.1 1) ^ 2) := by ring
        _ = μ * ((q.1 0) ^ 2 + (q.1 1) ^ 2) := by rw [Real.sq_sqrt (le_of_lt hμ_pos)]
    rw [h_sq]
    have h_mul : μ * (q.2 - 64 * ((q.1 0) ^ 2 + (q.1 1) ^ 2)) = Φ_ξ (q.1 2, parXi q) :=
      div_mul_cancel₀ _ (ne_of_lt hxi)
    linarith

  refine ⟨Λ, ⟨hΛ_contDiff_Ω.mono half4_sub_Ω, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · 
    intro q₁ hq₁ q₂ hq₂ h_eq
    have hxi₁ : parXi q₁ < 0 := half4_sub_Ω hq₁
    have hxi₂ : parXi q₂ < 0 := half4_sub_Ω hq₂
    obtain ⟨hz₁, hp₁⟩ := lam_z_and_xi q₁ hxi₁
    obtain ⟨hz₂, hp₂⟩ := lam_z_and_xi q₂ hxi₂
    have hz_eq : q₁.1 2 = q₂.1 2 := by
      rw [← hz₁, ← hz₂, h_eq]
    set z : ℝ := q₁.1 2
    have hΦ_eq : Φ_ξ (z, parXi q₁) = Φ_ξ (z, parXi q₂) := by
      calc Φ_ξ (z, parXi q₁) = parXi (Λ q₁) := hp₁.symm
        _ = parXi (Λ q₂) := by rw [h_eq]
        _ = Φ_ξ (q₂.1 2, parXi q₂) := hp₂
        _ = Φ_ξ (z, parXi q₂) := by rw [← hz_eq]
    rcases le_or_gt (1 / 32 : ℝ) |z| with hz_out | hz_in
    · have h1 : Λ q₁ = q₁ := lam_eq_self_of_zero q₁ hxi₁ (by rw [hχ_zero z hz_out, zero_mul])
      have hz_out₂ : 1 / 32 ≤ |q₂.1 2| := by rw [← hz_eq]; exact hz_out
      have h2 : Λ q₂ = q₂ := lam_eq_self_of_zero q₂ hxi₂ (by rw [hχ_zero _ hz_out₂, zero_mul])
      rw [← h1, ← h2, h_eq]
    · have hz1_364 : |q₁.1 2| ≤ 3 / 64 := by linarith
      have hz2_364 : |q₂.1 2| ≤ 3 / 64 := by rw [← hz_eq]; linarith
      have h_upper_bound : ∀ u : ℝ, -6397 / 100 < u → -6398 / 100 < Φ_ξ (z, u) := by
        intro u hu
        have h_lt := h_mono z (le_rfl : (-6398 / 100 : ℝ) ≤ -6398 / 100)
          (show (-6398 / 100 : ℝ) ≤ u by linarith)
          (show (-6398 / 100 : ℝ) < u by linarith)
        dsimp only at h_lt
        dsimp [Φ_ξ]
        rw [hα_peak, mul_one] at h_lt
        obtain ⟨hχ0, _⟩ := hχ_bds z
        linarith
      have hxi_eq : parXi q₁ = parXi q₂ := by
        rcases h_gap q₁ hq₁ hz1_364 with hg₁_lo | hg₁_hi <;>
          rcases h_gap q₂ hq₂ hz2_364 with hg₂_lo | hg₂_hi
        · have hΦ₁ : Φ_ξ (z, parXi q₁) = parXi q₁ := by
            dsimp [Φ_ξ]; rw [hα_lo _ (by linarith), mul_zero, add_zero]
          have hΦ₂ : Φ_ξ (z, parXi q₂) = parXi q₂ := by
            dsimp [Φ_ξ]; rw [hα_lo _ (by linarith), mul_zero, add_zero]
          linarith
        · have hΦ₁ : Φ_ξ (z, parXi q₁) = parXi q₁ := by
            dsimp [Φ_ξ]; rw [hα_lo _ (by linarith), mul_zero, add_zero]
          have hΦ₂ := h_upper_bound (parXi q₂) hg₂_hi
          linarith
        · have hΦ₁ := h_upper_bound (parXi q₁) hg₁_hi
          have hΦ₂ : Φ_ξ (z, parXi q₂) = parXi q₂ := by
            dsimp [Φ_ξ]; rw [hα_lo _ (by linarith), mul_zero, add_zero]
          linarith
        · exact (h_mono z).injOn (show (-6398 / 100 : ℝ) ≤ parXi q₁ by linarith)
            (show (-6398 / 100 : ℝ) ≤ parXi q₂ by linarith) hΦ_eq
      set μ : ℝ := Φ_ξ (z, parXi q₁) / parXi q₁
      have hμ_pos : 0 < μ := div_pos_of_neg_of_neg (hΦ_neg z (parXi q₁) hxi₁) hxi₁
      have hlam_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
      have h_scale_eq : parScale μ q₁ = parScale μ q₂ := by
        calc parScale μ q₁ = Λ q₁ := rfl
          _ = Λ q₂ := h_eq
          _ = parScale (Φ_ξ (q₂.1 2, parXi q₂) / parXi q₂) q₂ := rfl
          _ = parScale μ q₂ := by rw [← hz_eq, ← hxi_eq]
      have hq2_eq : q₁.2 = q₂.2 := by
        have hs := congrArg Prod.snd h_scale_eq
        dsimp [parScale] at hs
        nlinarith
      have hq10_eq : q₁.1 0 = q₂.1 0 := by
        have hs := congrArg (fun x : R3 × ℝ => x.1 0) h_scale_eq
        dsimp [parScale] at hs
        rw [mkR3_0, mkR3_0] at hs
        nlinarith
      have hq11_eq : q₁.1 1 = q₂.1 1 := by
        have hs := congrArg (fun x : R3 × ℝ => x.1 1) h_scale_eq
        dsimp [parScale] at hs
        rw [mkR3_1, mkR3_1] at hs
        nlinarith
      refine Prod.ext ?_ hq2_eq
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hq10_eq
      · exact hq11_eq
      · exact hz_eq
  · 
    intro q hq
    have hxi : parXi q < 0 := half4_sub_Ω hq
    refine ⟨hΛ_diff_Ω q hxi, hΛ_fderiv_bij q hxi ?_⟩
    rcases le_or_gt (1 / 32 : ℝ) |q.1 2| with hz_out | hz_in
    · have h_id : (fun u : ℝ => Φ_ξ (q.1 2, u)) = id := by
        funext u
        dsimp [Φ_ξ]
        rw [hχ_zero (q.1 2) hz_out]
        ring
      rw [h_id, deriv_id]
      norm_num
    · rcases lt_or_ge (parXi q) (-6403 / 100) with hxi_lo | hxi_ge
      · have h_ev : (fun u : ℝ => Φ_ξ (q.1 2, u)) =ᶠ[nhds (parXi q)] id := by
          filter_upwards [Iio_mem_nhds hxi_lo] with u hu
          have hu' : u < -6403 / 100 := hu
          dsimp [Φ_ξ]
          rw [hα_lo u (le_of_lt hu')]
          ring
        rw [h_ev.deriv_eq, deriv_id]
        norm_num
      · rcases h_gap q hq (by linarith) with hg_lo | hg_hi
        · linarith
        · exact h_deriv_pos (q.1 2) (parXi q) (by linarith)
  · 
    intro q hq
    have hxi : parXi q < 0 := half4_sub_Ω hq
    rcases le_or_gt (1 / 32 : ℝ) |q.1 2| with hz_out | hz_in
    · rw [lam_eq_self_of_zero q hxi (by rw [hχ_zero (q.1 2) hz_out, zero_mul])]
      exact hq
    · rcases le_or_gt (parXi q) (-6403 / 100) with hxi_lo | hxi_gt
      · rw [lam_eq_self_of_zero q hxi (by rw [hα_lo (parXi q) hxi_lo, mul_zero])]
        exact hq
      · rcases h_gap q hq (by linarith) with hg_lo | hg_hi
        · linarith
        · set μ : ℝ := Φ_ξ (q.1 2, parXi q) / parXi q
          have hμ_pos : 0 < μ := div_pos_of_neg_of_neg (hΦ_neg (q.1 2) (parXi q) hxi) hxi
          have hμ_le1 : μ ≤ 1 := by
            obtain ⟨hχ0, _⟩ := hχ_bds (q.1 2)
            obtain ⟨hα0, _⟩ := hα_bds (parXi q)
            have hΦ_ge : parXi q ≤ Φ_ξ (q.1 2, parXi q) := by
              dsimp [Φ_ξ]
              nlinarith
            have h_mul : μ * parXi q = Φ_ξ (q.1 2, parXi q) :=
              div_mul_cancel₀ _ (ne_of_lt hxi)
            nlinarith
          exact h_ray q hq (by linarith) μ ⟨hμ_pos, hμ_le1⟩
  · 
    intro q hq h_not_tor hq2_gt
    have hxi : parXi q < 0 := half4_sub_Ω hq
    rcases h_ext_col q hq h_not_tor hq2_gt with hz_hi | hxi_lo | hxi_hi
    · exact lam_eq_self_of_zero q hxi (by rw [hχ_zero (q.1 2) hz_hi, zero_mul])
    · exact lam_eq_self_of_zero q hxi (by rw [hα_lo (parXi q) hxi_lo, mul_zero])
    · exact lam_eq_self_of_zero q hxi (by rw [hα_hi (parXi q) hxi_hi, mul_zero])
  · 
    intro θ r hr w hw
    set q : R3 × ℝ := (rbgTauRin (θ, w), 1 - r)
    have hxi_neg : parXi q < 0 := by
      dsimp [parXi, q]
      nlinarith [hr.1, sq_nonneg ((rbgTauRin (θ, w)) 0), sq_nonneg ((rbgTauRin (θ, w)) 1)]
    have hxi_hi : -38 ≤ parXi q := h_tau_col θ r hr w hw
    exact lam_eq_self_of_zero q hxi_neg (by rw [hα_hi (parXi q) hxi_hi, mul_zero])
  · 
    intro q hq hz_lam
    have hxi : parXi q < 0 := half4_sub_Ω hq
    obtain ⟨hz_eq, hp_eq⟩ := lam_z_and_xi q hxi
    have hz_q : |q.1 2| ≤ 1 / 64 := by rw [← hz_eq]; exact hz_lam
    change parXi (Λ q) < -6403 / 100 ∨ -3898 / 100 < parXi (Λ q)
    rw [hp_eq]
    rcases h_gap q hq (by linarith) with hg_lo | hg_hi
    · left
      dsimp [Φ_ξ]
      rw [hα_lo (parXi q) (by linarith), mul_zero, add_zero]
      linarith
    · right
      have h_lt := h_mono (q.1 2) (le_rfl : (-6398 / 100 : ℝ) ≤ -6398 / 100)
        (show (-6398 / 100 : ℝ) ≤ parXi q by linarith)
        (show (-6398 / 100 : ℝ) < parXi q by linarith)
      dsimp only at h_lt
      dsimp [Φ_ξ]
      rw [hχ_one (q.1 2) hz_q] at h_lt ⊢
      rw [hα_peak] at h_lt
      linarith


theorem rbg_inner_annular_collar_compression : ∃ (ψ_dip2 : R3 × ℝ → R3 × ℝ),
      (ContDiffOn ℝ (⊤ : ℕ∞) ψ_dip2 rbgHalf4 ∧
        Set.InjOn ψ_dip2 rbgHalf4 ∧
        ∀ q ∈ rbgHalf4, DifferentiableAt ℝ ψ_dip2 q ∧ Function.Bijective (fderiv ℝ ψ_dip2 q)) ∧
      Set.MapsTo ψ_dip2 rbgHalf4 rbgHalf4 ∧
      (∀ q ∈ rbgHalf4, (ψ_dip2 q).1 = q.1 ∧ q.2 - 2 ≤ (ψ_dip2 q).2 ∧ (ψ_dip2 q).2 ≤ q.2) ∧
      (∀ q ∈ rbgHalf4, q.1 ∉ rInTorus3 → ψ_dip2 q = q) ∧
      (∀ q ∈ rbgHalf4,
        (545 / 1000 : ℝ) ≤ (q.1 0) ^ 2 + (q.1 1) ^ 2 →
        (q.1 0) ^ 2 + (q.1 1) ^ 2 ≤ 68 / 100 →
        |q.1 2| ≤ 1 / 64 →
        (ψ_dip2 q).2 < -2 ∧ (-2 ≤ q.2 → (ψ_dip2 q).2 = q.2 - 2)) ∧
      (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
        (rbgTauRin (θ, w), 1 - r) ∈ rbgHalf4 ∧
        ψ_dip2 (rbgTauRin (θ, w), 1 - r) = (rbgTauRin (θ, w), -1 - r)) :=
by
  have collar_slab7 :
      ∀ (x : R3) (s : ℝ), x ∉ rbgTorus3 → -7 < s → s < 0 → (x, s) ∈ rbgHalf4 := by
    intro x s hx hs_gt hs_lt
    refine ⟨hs_lt, fun u hu => ?_⟩
    by_contra h_le
    rw [not_lt] at h_le
    have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
    have hx2_sq : (x 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2),
        sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx2_abs : |x 2| ≤ 1 / 16 := by
      rw [abs_le]
      constructor <;> nlinarith
    have h_vert : s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) ≤ 1 / 16 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2),
        sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) - 1 / 16)]
    have hu_lo : (911 / 1024 : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 := by
      linarith
    have h_dxy : (x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2 ≤ 1 / 256 := by
      nlinarith [sq_nonneg (x 2), sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      nlinarith [sq_nonneg (u.1 + 15 * (x 0 - u.1)), sq_nonneg (u.2 + 15 * (x 1 - u.2))]
    have hx_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (u.1 - 8 * (x 0 - u.1)), sq_nonneg (u.2 - 8 * (x 1 - u.2))]
    exact hx ⟨hx_lo, hx_hi, hx2_abs⟩

  let g : ℝ → ℝ := fun t => Real.smoothTransition (t + 7) - Real.smoothTransition (t + 3)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  have hg_cont : Continuous g := hg_smooth.continuous
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    have hle : Real.smoothTransition (t + 3) ≤ Real.smoothTransition (t + 7) :=
      Real.smoothTransition.monotone (by linarith)
    change 0 ≤ Real.smoothTransition (t + 7) - Real.smoothTransition (t + 3)
    linarith
  have hg_le_one : ∀ t : ℝ, g t ≤ 1 := by
    intro t
    have h1 : Real.smoothTransition (t + 7) ≤ 1 := Real.smoothTransition.le_one (t + 7)
    have h0 : 0 ≤ Real.smoothTransition (t + 3) := Real.smoothTransition.nonneg (t + 3)
    change Real.smoothTransition (t + 7) - Real.smoothTransition (t + 3) ≤ 1
    linarith
  have hg_bot : ∀ {t : ℝ}, t ≤ -7 → g t = 0 := by
    intro t ht
    change Real.smoothTransition (t + 7) - Real.smoothTransition (t + 3) = 0
    have h1 : Real.smoothTransition (t + 7) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have h2 : Real.smoothTransition (t + 3) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h1, h2, sub_self]
  have hg_top : ∀ {t : ℝ}, -2 ≤ t → g t = 0 := by
    intro t ht
    change Real.smoothTransition (t + 7) - Real.smoothTransition (t + 3) = 0
    have h1 : Real.smoothTransition (t + 7) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (t + 3) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [h1, h2, sub_self]

  let J : ℝ → ℝ := fun s => intervalIntegral g (-7) s MeasureTheory.volume
  have hJ_hasDeriv : ∀ s : ℝ, HasDerivAt J (g s) s := by
    intro s
    exact intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (-7) s)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
      hg_cont.continuousAt
  have hJ_diff : Differentiable ℝ J := fun s => (hJ_hasDeriv s).differentiableAt
  have hJ_deriv : deriv J = g := funext fun s => (hJ_hasDeriv s).deriv
  have hJ_smooth : ContDiff ℝ (⊤ : ℕ∞) J := by
    have h_top : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    rw [← h_top, contDiff_succ_iff_deriv]
    refine ⟨hJ_diff, by simp, ?_⟩
    rw [hJ_deriv]
    exact hg_smooth
  have hJ_mono : Monotone J := by
    apply monotone_of_deriv_nonneg hJ_diff
    intro s
    rw [hJ_deriv]
    exact hg_nonneg s
  have hJ_bot : ∀ {s : ℝ}, s ≤ -7 → J s = 0 := by
    intro s hs
    change intervalIntegral g (-7) s MeasureTheory.volume = 0
    rw [intervalIntegral.integral_symm s (-7)]
    have h_zero : intervalIntegral g s (-7) MeasureTheory.volume =
        intervalIntegral (fun _ : ℝ => (0 : ℝ)) s (-7) MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs] at ht
      exact hg_bot ht.2
    rw [h_zero, intervalIntegral.integral_zero, neg_zero]
  have hJ_neg2 : J (-2) = 4 := by
    have hσ_int : ∀ a b : ℝ, IntervalIntegrable Real.smoothTransition MeasureTheory.volume a b :=
      fun a b => Real.smoothTransition.continuous.intervalIntegrable a b
    have h_sub : J (-2) =
        intervalIntegral (fun t => Real.smoothTransition (t + 7)) (-7) (-2) MeasureTheory.volume -
        intervalIntegral (fun t => Real.smoothTransition (t + 3)) (-7) (-2) MeasureTheory.volume := by
      exact intervalIntegral.integral_sub
        ((Real.smoothTransition.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable (-7) (-2))
        ((Real.smoothTransition.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable (-7) (-2))
    have h_sh1 : intervalIntegral (fun t => Real.smoothTransition (t + 7)) (-7) (-2) MeasureTheory.volume =
        intervalIntegral Real.smoothTransition 0 5 MeasureTheory.volume := by
      rw [intervalIntegral.integral_comp_add_right Real.smoothTransition (7 : ℝ)]
      norm_num
    have h_sh2 : intervalIntegral (fun t => Real.smoothTransition (t + 3)) (-7) (-2) MeasureTheory.volume =
        intervalIntegral Real.smoothTransition (-4) 1 MeasureTheory.volume := by
      rw [intervalIntegral.integral_comp_add_right Real.smoothTransition (3 : ℝ)]
      norm_num
    have h_adj1 : intervalIntegral Real.smoothTransition 0 5 MeasureTheory.volume =
        intervalIntegral Real.smoothTransition 0 1 MeasureTheory.volume +
        intervalIntegral Real.smoothTransition 1 5 MeasureTheory.volume :=
      (intervalIntegral.integral_add_adjacent_intervals (hσ_int 0 1) (hσ_int 1 5)).symm
    have h_adj2 : intervalIntegral Real.smoothTransition (-4) 1 MeasureTheory.volume =
        intervalIntegral Real.smoothTransition (-4) 0 MeasureTheory.volume +
        intervalIntegral Real.smoothTransition 0 1 MeasureTheory.volume :=
      (intervalIntegral.integral_add_adjacent_intervals (hσ_int (-4) 0) (hσ_int 0 1)).symm
    have h_one : intervalIntegral Real.smoothTransition 1 5 MeasureTheory.volume = 4 := by
      have hc : intervalIntegral Real.smoothTransition 1 5 MeasureTheory.volume =
          intervalIntegral (fun _ : ℝ => (1 : ℝ)) 1 5 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)] at hu
        exact Real.smoothTransition.one_of_one_le hu.1
      rw [hc, intervalIntegral.integral_const]
      norm_num
    have h_zero : intervalIntegral Real.smoothTransition (-4) 0 MeasureTheory.volume = 0 := by
      have hc : intervalIntegral Real.smoothTransition (-4) 0 MeasureTheory.volume =
          intervalIntegral (fun _ : ℝ => (0 : ℝ)) (-4) 0 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 0)] at hu
        exact Real.smoothTransition.zero_of_nonpos hu.2
      rw [hc, intervalIntegral.integral_zero]
    rw [h_sub, h_sh1, h_sh2, h_adj1, h_adj2, h_one, h_zero]
    ring
  have hJ_top : ∀ {s : ℝ}, -2 ≤ s → J s = 4 := by
    intro s hs
    have h_adj : J s = J (-2) + intervalIntegral g (-2) s MeasureTheory.volume :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-7) (-2))
        (hg_cont.intervalIntegrable (-2) s)).symm
    have h_zero : intervalIntegral g (-2) s MeasureTheory.volume = 0 := by
      have hc : intervalIntegral g (-2) s MeasureTheory.volume =
          intervalIntegral (fun _ : ℝ => (0 : ℝ)) (-2) s MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs] at ht
        exact hg_top ht.1
      rw [hc, intervalIntegral.integral_zero]
    rw [h_adj, hJ_neg2, h_zero, add_zero]
  have hJ_bounds : ∀ s : ℝ, 0 ≤ J s ∧ J s ≤ 4 := by
    intro s
    rcases le_or_gt s (-7) with hs_le | hs_gt
    · rw [hJ_bot hs_le]
      norm_num
    · rcases le_or_gt (-2) s with hs_ge | hs_lt
      · rw [hJ_top hs_ge]
        norm_num
      · have h1 : J (-7) ≤ J s := hJ_mono (le_of_lt hs_gt)
        have h2 : J s ≤ J (-2) := hJ_mono (le_of_lt hs_lt)
        rw [hJ_bot (le_refl (-7))] at h1
        rw [hJ_neg2] at h2
        exact ⟨h1, h2⟩

  have hcoord_smooth : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => x i) :=
    fun i => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp PiLp.contDiff_ofLp
  let ρ_sq : R3 → ℝ := fun x => (x 0) ^ 2 + (x 1) ^ 2
  let χ_in : R3 → ℝ := fun x => Real.smoothTransition ((ρ_sq x - 53 / 100) / (15 / 1000))
  let χ_out : R3 → ℝ := fun x => 1 - Real.smoothTransition ((ρ_sq x - 68 / 100) / (3 / 100))
  let χ_z : R3 → ℝ := fun x => 1 - Real.smoothTransition (((x 2) ^ 2 - 1 / 4096) / (3 / 4096))
  let χ_ann : R3 → ℝ := fun x => χ_in x * χ_out x * χ_z x
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_sq :=
    ((hcoord_smooth 0).pow 2).add ((hcoord_smooth 1).pow 2)
  have hχ_in_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_in :=
    Real.smoothTransition.contDiff.comp ((hρ_smooth.sub contDiff_const).div_const _)
  have hχ_out_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_out :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hρ_smooth.sub contDiff_const).div_const _))
  have hχ_z_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_z :=
    contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((((hcoord_smooth 2).pow 2).sub contDiff_const).div_const _))
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_ann :=
    (hχ_in_smooth.mul hχ_out_smooth).mul hχ_z_smooth
  have hχ_bounds : ∀ x : R3, 0 ≤ χ_ann x ∧ χ_ann x ≤ 1 := by
    intro x
    have ha0 : 0 ≤ χ_in x := Real.smoothTransition.nonneg _
    have ha1 : χ_in x ≤ 1 := Real.smoothTransition.le_one _
    have hb0 : 0 ≤ χ_out x := by
      have h := Real.smoothTransition.le_one ((ρ_sq x - 68 / 100) / (3 / 100))
      change 0 ≤ 1 - Real.smoothTransition ((ρ_sq x - 68 / 100) / (3 / 100))
      linarith
    have hb1 : χ_out x ≤ 1 := by
      have h := Real.smoothTransition.nonneg ((ρ_sq x - 68 / 100) / (3 / 100))
      change 1 - Real.smoothTransition ((ρ_sq x - 68 / 100) / (3 / 100)) ≤ 1
      linarith
    have hc0 : 0 ≤ χ_z x := by
      have h := Real.smoothTransition.le_one (((x 2) ^ 2 - 1 / 4096) / (3 / 4096))
      change 0 ≤ 1 - Real.smoothTransition (((x 2) ^ 2 - 1 / 4096) / (3 / 4096))
      linarith
    have hc1 : χ_z x ≤ 1 := by
      have h := Real.smoothTransition.nonneg (((x 2) ^ 2 - 1 / 4096) / (3 / 4096))
      change 1 - Real.smoothTransition (((x 2) ^ 2 - 1 / 4096) / (3 / 4096)) ≤ 1
      linarith
    have hab0 : 0 ≤ χ_in x * χ_out x := mul_nonneg ha0 hb0
    have hab1 : χ_in x * χ_out x ≤ 1 := by nlinarith
    exact ⟨mul_nonneg hab0 hc0, by nlinarith⟩
  have hχ_nonzero_bounds : ∀ x : R3, χ_ann x ≠ 0 →
      (53 / 100 : ℝ) < ρ_sq x ∧ ρ_sq x < 71 / 100 ∧ |x 2| < 1 / 32 := by
    intro x hne
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle
      rw [not_lt] at hle
      have hin0 : χ_in x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      apply hne
      change χ_in x * χ_out x * χ_z x = 0
      rw [hin0, zero_mul, zero_mul]
    · by_contra hge
      rw [not_lt] at hge
      have hout1 : Real.smoothTransition ((ρ_sq x - 68 / 100) / (3 / 100)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have hout0 : χ_out x = 0 := by
        change 1 - Real.smoothTransition ((ρ_sq x - 68 / 100) / (3 / 100)) = 0
        linarith
      apply hne
      change χ_in x * χ_out x * χ_z x = 0
      rw [hout0, mul_zero, zero_mul]
    · by_contra hge
      rw [not_lt] at hge
      have hx2_sq : (1 / 1024 : ℝ) ≤ (x 2) ^ 2 := by
        have hsq : (1 / 32 : ℝ) ^ 2 ≤ (x 2) ^ 2 := by
          rw [sq_le_sq]
          have hpos : |(1 / 32 : ℝ)| = 1 / 32 := by norm_num
          linarith
        linarith
      have hz1 : Real.smoothTransition (((x 2) ^ 2 - 1 / 4096) / (3 / 4096)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have hz0 : χ_z x = 0 := by
        change 1 - Real.smoothTransition (((x 2) ^ 2 - 1 / 4096) / (3 / 4096)) = 0
        linarith
      apply hne
      change χ_in x * χ_out x * χ_z x = 0
      rw [hz0, mul_zero]
  have hχ_supp_rin : ∀ x : R3, x ∉ rInTorus3 → χ_ann x = 0 := by
    intro x hx_not
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := hχ_nonzero_bounds x hne
    apply hx_not
    exact ⟨by linarith, by linarith, by linarith⟩
  have hχ_disj_tor : ∀ x : R3, χ_ann x ≠ 0 → x ∉ rbgTorus3 := by
    intro x hne hx_in
    obtain ⟨_, h2, _⟩ := hχ_nonzero_bounds x hne
    have hlo : (7 / 8 : ℝ) ^ 2 ≤ ρ_sq x := hx_in.1
    linarith
  have hχ_plat : ∀ x : R3,
      (545 / 1000 : ℝ) ≤ ρ_sq x → ρ_sq x ≤ 68 / 100 → |x 2| ≤ 1 / 64 → χ_ann x = 1 := by
    intro x hlo hhi hz
    have hin1 : χ_in x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hout0 : Real.smoothTransition ((ρ_sq x - 68 / 100) / (3 / 100)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hout1 : χ_out x = 1 := by
      change 1 - Real.smoothTransition ((ρ_sq x - 68 / 100) / (3 / 100)) = 1
      rw [hout0, sub_zero]
    have hx2_sq : (x 2) ^ 2 ≤ 1 / 4096 := by
      have hsq : (x 2) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
        rw [sq_le_sq]
        have hpos : |(1 / 64 : ℝ)| = 1 / 64 := by norm_num
        linarith
      linarith
    have hz0 : Real.smoothTransition (((x 2) ^ 2 - 1 / 4096) / (3 / 4096)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hz1 : χ_z x = 1 := by
      change 1 - Real.smoothTransition (((x 2) ^ 2 - 1 / 4096) / (3 / 4096)) = 1
      rw [hz0, sub_zero]
    change χ_in x * χ_out x * χ_z x = 1
    rw [hin1, hout1, hz1]
    ring

  let κ : ℝ → ℝ → ℝ := fun c s => s - (1 / 2 : ℝ) * c * J s
  let ψ_dip2 : R3 × ℝ → R3 × ℝ := fun q => (q.1, κ (χ_ann q.1) q.2)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_dip2 := by
    refine contDiff_fst.prodMk ?_
    exact contDiff_snd.sub
      ((contDiff_const.mul (hχ_smooth.comp contDiff_fst)).mul (hJ_smooth.comp contDiff_snd))
  have hψ_diff : ∀ q : R3 × ℝ, DifferentiableAt ℝ ψ_dip2 q :=
    fun q => (hψ_smooth.differentiable (by simp)) q
  have hκ_hasDeriv : ∀ (c s : ℝ), HasDerivAt (κ c) (1 - (1 / 2 : ℝ) * c * g s) s := by
    intro c s
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * c * J t) ((1 / 2 : ℝ) * c * g s) s :=
      (hJ_hasDeriv s).const_mul ((1 / 2 : ℝ) * c)
    exact (hasDerivAt_id s).sub h1
  have hκ_strictMono : ∀ c : ℝ, (0 ≤ c ∧ c ≤ 1) → StrictMono (κ c) := by
    intro c ⟨hc0, hc1⟩
    have hκ_diff : Differentiable ℝ (κ c) := fun s => (hκ_hasDeriv c s).differentiableAt
    apply strictMono_of_deriv_pos
    intro s
    rw [(hκ_hasDeriv c s).deriv]
    have hg0 : 0 ≤ g s := hg_nonneg s
    have hg1 : g s ≤ 1 := hg_le_one s
    have hcg : c * g s ≤ 1 := by nlinarith
    linarith
  have hψ_inj : Set.InjOn ψ_dip2 rbgHalf4 := by
    intro q₁ _ q₂ _ heq
    have h1 : (ψ_dip2 q₁).1 = (ψ_dip2 q₂).1 := congrArg Prod.fst heq
    change q₁.1 = q₂.1 at h1
    have h2 : (ψ_dip2 q₁).2 = (ψ_dip2 q₂).2 := congrArg Prod.snd heq
    change κ (χ_ann q₁.1) q₁.2 = κ (χ_ann q₂.1) q₂.2 at h2
    rw [← h1] at h2
    have hs_eq : q₁.2 = q₂.2 := (hκ_strictMono (χ_ann q₁.1) (hχ_bounds q₁.1)).injective h2
    exact Prod.ext h1 hs_eq
  have hψ_bij_fderiv : ∀ q ∈ rbgHalf4, Function.Bijective (fderiv ℝ ψ_dip2 q) := by
    intro q _
    set L_q := fderiv ℝ ψ_dip2 q
    have hL_fst : ∀ v : R3 × ℝ, (L_q v).1 = v.1 := by
      have hcomp : HasFDerivAt (Prod.fst ∘ ψ_dip2)
          ((ContinuousLinearMap.fst ℝ R3 ℝ).comp L_q) q :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := R3) (F := ℝ)).comp q (hψ_diff q).hasFDerivAt
      have heq_fn : (Prod.fst ∘ ψ_dip2) = Prod.fst := rfl
      rw [heq_fn] at hcomp
      have hclm := hcomp.unique (hasFDerivAt_fst (𝕜 := ℝ) (E := R3) (F := ℝ))
      intro v
      exact DFunLike.congr_fun hclm v
    have hL_vert : (L_q (0, 1)).2 = 1 - (1 / 2 : ℝ) * χ_ann q.1 * g q.2 := by
      have hι : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have hψι : HasDerivAt (fun t : ℝ => ψ_dip2 (q.1, t)) (L_q (0, 1)) q.2 :=
        (hψ_diff q).hasFDerivAt.comp_hasDerivAt q.2 hι
      have hsnd : HasDerivAt (Prod.snd ∘ fun t : ℝ => ψ_dip2 (q.1, t)) ((L_q (0, 1)).2) q.2 :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := R3) (F := ℝ)).comp_hasDerivAt q.2 hψι
      exact hsnd.unique (hκ_hasDeriv (χ_ann q.1) q.2)
    have h_inj : Function.Injective L_q := by
      intro v₁ v₂ hv
      have hsub : L_q (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      set v := v₁ - v₂
      have hv1 : v.1 = 0 := by
        have h := hL_fst v
        rw [hsub] at h
        exact h.symm
      have hv_decomp : v = v.2 • ((0 : R3), (1 : ℝ)) := by
        ext
        · simp [hv1]
        · simp
      have hv2_eq : v.2 * (L_q (0, 1)).2 = 0 := by
        have h0 : (L_q v).2 = 0 := by rw [hsub]; rfl
        rw [hv_decomp, map_smul] at h0
        simpa using h0
      rw [hL_vert] at hv2_eq
      obtain ⟨hc0, hc1⟩ := hχ_bounds q.1
      have hg0 : 0 ≤ g q.2 := hg_nonneg q.2
      have hg1 : g q.2 ≤ 1 := hg_le_one q.2
      have hpos : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * χ_ann q.1 * g q.2 := by nlinarith
      have hv2 : v.2 = 0 := by nlinarith
      have hv0 : v = 0 := Prod.ext hv1 hv2
      exact sub_eq_zero.mp hv0
    exact ⟨h_inj, (LinearMap.injective_iff_surjective (f := L_q.toLinearMap)).mp h_inj⟩

  have hψ_maps : Set.MapsTo ψ_dip2 rbgHalf4 rbgHalf4 := by
    intro q hq
    by_cases hχ0 : χ_ann q.1 = 0
    · have hfix : ψ_dip2 q = q := by
        ext
        · rfl
        · change q.2 - (1 / 2 : ℝ) * χ_ann q.1 * J q.2 = q.2
          rw [hχ0]
          ring
      rw [hfix]
      exact hq
    · rcases le_or_gt q.2 (-7) with hq_le | hq_gt
      · have hfix : ψ_dip2 q = q := by
          ext
          · rfl
          · change q.2 - (1 / 2 : ℝ) * χ_ann q.1 * J q.2 = q.2
            rw [hJ_bot hq_le]
            ring
        rw [hfix]
        exact hq
      · have hx_not_tor : q.1 ∉ rbgTorus3 := hχ_disj_tor q.1 hχ0
        set c := χ_ann q.1
        have hc_bds : 0 ≤ c ∧ c ≤ 1 := hχ_bounds q.1
        have h_mono := hκ_strictMono c hc_bds
        have h_lo : κ c (-7) < κ c q.2 := h_mono hq_gt
        have h_hi : κ c q.2 < κ c 0 := h_mono hq.1
        have hκ_neg7 : κ c (-7) = -7 := by
          change -7 - (1 / 2 : ℝ) * c * J (-7) = -7
          rw [hJ_bot (le_refl (-7))]
          ring
        have hκ_zero : κ c 0 = -2 * c := by
          change 0 - (1 / 2 : ℝ) * c * J 0 = -2 * c
          rw [hJ_top (by norm_num : (-2 : ℝ) ≤ 0)]
          ring
        exact collar_slab7 q.1 (κ c q.2) hx_not_tor (by linarith) (by linarith [hc_bds.1])
  have hψ_bds : ∀ q ∈ rbgHalf4, (ψ_dip2 q).1 = q.1 ∧ q.2 - 2 ≤ (ψ_dip2 q).2 ∧ (ψ_dip2 q).2 ≤ q.2 := by
    intro q _
    obtain ⟨hc0, hc1⟩ := hχ_bounds q.1
    obtain ⟨hJ0, hJ4⟩ := hJ_bounds q.2
    refine ⟨rfl, ?_, ?_⟩
    · change q.2 - 2 ≤ q.2 - (1 / 2 : ℝ) * χ_ann q.1 * J q.2
      nlinarith
    · change q.2 - (1 / 2 : ℝ) * χ_ann q.1 * J q.2 ≤ q.2
      nlinarith
  have hψ_supp : ∀ q ∈ rbgHalf4, q.1 ∉ rInTorus3 → ψ_dip2 q = q := by
    intro q _ hq_not
    have h0 : χ_ann q.1 = 0 := hχ_supp_rin q.1 hq_not
    refine Prod.ext rfl ?_
    change q.2 - (1 / 2 : ℝ) * χ_ann q.1 * J q.2 = q.2
    rw [h0]
    ring
  have hψ_plat : ∀ q ∈ rbgHalf4,
      (545 / 1000 : ℝ) ≤ (q.1 0) ^ 2 + (q.1 1) ^ 2 →
      (q.1 0) ^ 2 + (q.1 1) ^ 2 ≤ 68 / 100 →
      |q.1 2| ≤ 1 / 64 →
      (ψ_dip2 q).2 < -2 ∧ (-2 ≤ q.2 → (ψ_dip2 q).2 = q.2 - 2) := by
    intro q hq hlo hhi hz
    have h1 : χ_ann q.1 = 1 := hχ_plat q.1 hlo hhi hz
    have hsnd : (ψ_dip2 q).2 = κ 1 q.2 := by
      change q.2 - (1 / 2 : ℝ) * χ_ann q.1 * J q.2 = q.2 - (1 / 2 : ℝ) * 1 * J q.2
      rw [h1]
    refine ⟨?_, ?_⟩
    · rw [hsnd]
      have hlt : κ 1 q.2 < κ 1 0 :=
        hκ_strictMono 1 ⟨by norm_num, by norm_num⟩ hq.1
      have hκ0 : κ 1 0 = -2 := by
        change 0 - (1 / 2 : ℝ) * 1 * J 0 = -2
        rw [hJ_top (by norm_num : (-2 : ℝ) ≤ 0)]
        ring
      linarith
    · intro hq2
      rw [hsnd]
      change q.2 - (1 / 2 : ℝ) * 1 * J q.2 = q.2 - 2
      rw [hJ_top hq2]
      ring
  have hψ_col : ∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
      (rbgTauRin (θ, w), 1 - r) ∈ rbgHalf4 ∧
      ψ_dip2 (rbgTauRin (θ, w), 1 - r) = (rbgTauRin (θ, w), -1 - r) := by
    intro θ r hr w hw
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
    have hw1_lo : -(1 / 2 : ℝ) < w.1 := by
      nlinarith [sq_nonneg w.2, sq_nonneg (w.1 + 1 / 2)]
    have hw1_hi : w.1 < 1 / 2 := by
      nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1 / 2)]
    have hw2_lo : -(1 / 2 : ℝ) < w.2 := by
      nlinarith [sq_nonneg w.1, sq_nonneg (w.2 + 1 / 2)]
    have hw2_hi : w.2 < 1 / 2 := by
      nlinarith [sq_nonneg w.1, sq_nonneg (w.2 - 1 / 2)]
    set x := rbgTauRin (θ, w)
    set R_w : ℝ := 3 / 4 + (1 / 1024 : ℝ) * w.1 with hR_def
    have hx0 : x 0 = R_w * Real.cos θ := by simp [x, rbgTauRin, BraidClosure.mkR3, hR_def]
    have hx1 : x 1 = R_w * Real.sin θ := by simp [x, rbgTauRin, BraidClosure.mkR3, hR_def]
    have hx2 : x 2 = -(1 / 1024 : ℝ) * w.2 := by simp [x, rbgTauRin, BraidClosure.mkR3]
    have hx_rho : (x 0) ^ 2 + (x 1) ^ 2 = R_w ^ 2 := by
      rw [hx0, hx1]
      calc (R_w * Real.cos θ) ^ 2 + (R_w * Real.sin θ) ^ 2
          = R_w ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = R_w ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = R_w ^ 2 := mul_one _
    have hR_lo : (1535 / 2048 : ℝ) < R_w := by linarith
    have hR_hi : R_w < 1537 / 2048 := by linarith
    have hx_lo : (545 / 1000 : ℝ) ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [hx_rho]
      nlinarith
    have hx_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ 68 / 100 := by
      rw [hx_rho]
      nlinarith
    have hx_z : |x 2| ≤ 1 / 64 := by
      rw [hx2, abs_le]
      constructor <;> linarith
    have hx_not_tor : x ∉ rbgTorus3 := by
      intro h_in
      have htor_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := h_in.1
      linarith
    have hmem : (x, 1 - r) ∈ rbgHalf4 :=
      collar_slab7 x (1 - r) hx_not_tor (by linarith [hr.2]) (by linarith [hr.1])
    refine ⟨hmem, ?_⟩
    have hplat_eq := (hψ_plat (x, 1 - r) hmem hx_lo hx_hi hx_z).2 (by linarith [hr.2])
    refine Prod.ext rfl ?_
    linarith

  exact ⟨ψ_dip2,
    ⟨hψ_smooth.contDiffOn, hψ_inj, fun q hq => ⟨hψ_diff q, hψ_bij_fderiv q hq⟩⟩,
    hψ_maps, hψ_bds, hψ_supp, hψ_plat, hψ_col⟩


theorem rbg_inner_handle_core_embedding : ∃ (Φ_in : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
      (ContDiffOn ℝ (⊤ : ℕ∞) Φ_in handle2 ∧
        Set.InjOn Φ_in handle2 ∧
        ∀ p ∈ handle2, DifferentiableAt ℝ Φ_in p ∧ Function.Bijective (fderiv ℝ Φ_in p)) ∧
      (∀ p ∈ handle2, Φ_in p ∈ rbgHalf4 ∧ (Φ_in p).2 < -1) ∧
      (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
        Φ_in ((r * Real.cos θ, r * Real.sin θ), w) = (rbgTauRin (θ, w), -1 - r)) ∧
      (∀ p ∈ handle2, p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 →
        |(Φ_in p).1 2| ≤ 1 / 64 ∧
        (let ρ_sq := ((Φ_in p).1 0) ^ 2 + ((Φ_in p).1 1) ^ 2
         let s := (Φ_in p).2
         (64 * ρ_sq - 6403 / 100 ≤ s ∧ s ≤ 64 * ρ_sq - 4098 / 100) ∨
         (3898 / 100 ≤ 64 * ρ_sq ∧ 64 * ρ_sq - 6403 / 100 ≤ s) ∨
         (545 / 1000 ≤ ρ_sq ∧ ρ_sq ≤ 68 / 100 ∧ -2 ≤ s))) :=
by
  
  have hStep1 : ∃ τ : ℝ → ℝ, RBGCoreTrapSpec τ := by
    have h_symm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.smoothTransition x) :=
        Real.smoothTransition.contDiff
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.smoothTransition (1 - x)) :=
        h1.comp (contDiff_const.sub contDiff_id)
      exact ((h1.add contDiff_const).sub h2).div_const 2
    have h_symm_bds : ∀ u : ℝ, 0 ≤ symmStep u ∧ symmStep u ≤ 1 := by
      intro u
      unfold symmStep
      have h0a := Real.smoothTransition.nonneg u
      have h1a := Real.smoothTransition.le_one u
      have h0b := Real.smoothTransition.nonneg (1 - u)
      have h1b := Real.smoothTransition.le_one (1 - u)
      constructor <;> linarith
    have h_symm_zero : ∀ u : ℝ, u ≤ 0 → symmStep u = 0 := by
      intro u hu
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos hu,
          Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have h_symm_one : ∀ u : ℝ, 1 ≤ u → symmStep u = 1 := by
      intro u hu
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hu,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have h_symm_refl : ∀ u : ℝ, symmStep u + symmStep (1 - u) = 1 := by
      intro u
      unfold symmStep
      have h_sub : 1 - (1 - u) = u := by ring
      rw [h_sub]
      ring
    let h_trap : ℝ → ℝ := fun t => symmStep (8 * t) * symmStep (8 * (1 - t))
    have h_trap_smooth : ContDiff ℝ (⊤ : ℕ∞) h_trap := by
      have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => symmStep (8 * t)) :=
        h_symm_smooth.comp (contDiff_const.mul contDiff_id)
      have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => symmStep (8 * (1 - t))) :=
        h_symm_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
      exact c1.mul c2
    have h_trap_cont : Continuous h_trap := h_trap_smooth.continuous
    have h_trap_bds : ∀ t : ℝ, 0 ≤ h_trap t ∧ h_trap t ≤ 1 := by
      intro t
      have b1 := h_symm_bds (8 * t)
      have b2 := h_symm_bds (8 * (1 - t))
      exact ⟨by nlinarith, by nlinarith⟩
    let F : ℝ → ℝ := fun x => intervalIntegral h_trap 0 x MeasureTheory.volume
    have hF_hasDeriv : ∀ x : ℝ, HasDerivAt F (h_trap x) x := by
      intro x
      exact intervalIntegral.integral_hasDerivAt_right
        (h_trap_cont.intervalIntegrable 0 x)
        (h_trap_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
        h_trap_cont.continuousAt
    have hF_diff : Differentiable ℝ F := fun x => (hF_hasDeriv x).differentiableAt
    have hF_deriv : deriv F = h_trap := funext fun x => (hF_hasDeriv x).deriv
    have hF_smooth_nat : ∀ n : ℕ, ContDiff ℝ n F := by
      intro n
      induction n with
      | zero => exact contDiff_zero.mpr hF_diff.continuous
      | succ m _ =>
        push_cast
        rw [contDiff_succ_iff_deriv]
        refine ⟨hF_diff, by simp, ?_⟩
        rw [hF_deriv]
        exact h_trap_smooth.of_le (by simp)
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
      contDiff_infty.mpr hF_smooth_nat
    have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) rbgCoreTrap := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun x => (8 / 7 : ℝ) * F x)
      exact contDiff_const.mul hF_smooth
    have hτ_hasDeriv : ∀ x : ℝ, HasDerivAt rbgCoreTrap ((8 / 7 : ℝ) * h_trap x) x := by
      intro x
      change HasDerivAt (fun u => (8 / 7 : ℝ) * F u) ((8 / 7 : ℝ) * h_trap x) x
      exact (hF_hasDeriv x).const_mul (8 / 7 : ℝ)
    have hτ_deriv : ∀ x : ℝ, deriv rbgCoreTrap x = (8 / 7 : ℝ) * h_trap x :=
      fun x => (hτ_hasDeriv x).deriv
    have hτ_deriv_bds : ∀ x : ℝ, 0 ≤ deriv rbgCoreTrap x ∧ deriv rbgCoreTrap x ≤ 8 / 7 := by
      intro x
      rw [hτ_deriv x]
      have hb := h_trap_bds x
      constructor <;> linarith
    have hτ_mono : Monotone rbgCoreTrap :=
      monotone_of_deriv_nonneg (fun x => (hτ_hasDeriv x).differentiableAt)
        (fun x => (hτ_deriv_bds x).1)
    have hτ_left : ∀ x : ℝ, x ≤ 0 → rbgCoreTrap x = 0 := by
      intro x hx
      unfold rbgCoreTrap
      have h_int : intervalIntegral h_trap 0 x MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) 0 x MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hx] at ht
        change symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
        rw [h_symm_zero (8 * t) (by linarith [ht.2]), zero_mul]
      rw [h_int, intervalIntegral.integral_const]
      simp
    have hI0 : intervalIntegral symmStep 0 1 MeasureTheory.volume = 1 / 2 := by
      have h_sub : intervalIntegral (fun u => symmStep (1 - u)) 0 1 MeasureTheory.volume =
          intervalIntegral symmStep 0 1 MeasureTheory.volume := by
        rw [intervalIntegral.integral_comp_sub_left symmStep 1]
        norm_num
      have h_sum : intervalIntegral symmStep 0 1 MeasureTheory.volume +
          intervalIntegral (fun u => symmStep (1 - u)) 0 1 MeasureTheory.volume = 1 := by
        have h_add : intervalIntegral (fun u => symmStep u + symmStep (1 - u)) 0 1 MeasureTheory.volume =
            intervalIntegral symmStep 0 1 MeasureTheory.volume +
            intervalIntegral (fun u => symmStep (1 - u)) 0 1 MeasureTheory.volume :=
          intervalIntegral.integral_add
            (h_symm_smooth.continuous.intervalIntegrable 0 1)
            ((h_symm_smooth.continuous.comp' (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
        rw [← h_add]
        have h_congr : intervalIntegral (fun u => symmStep u + symmStep (1 - u)) 0 1 MeasureTheory.volume =
            intervalIntegral (fun _ => (1 : ℝ)) 0 1 MeasureTheory.volume :=
          intervalIntegral.integral_congr (fun u _ => h_symm_refl u)
        rw [h_congr, intervalIntegral.integral_const]
        simp
      linarith
    have hF_eight : F (1 / 8) = 1 / 16 := by
      have h_congr : F (1 / 8) =
          intervalIntegral (fun t => symmStep (8 * t)) 0 (1 / 8) MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ht
        change symmStep (8 * t) * symmStep (8 * (1 - t)) = symmStep (8 * t)
        rw [h_symm_one (8 * (1 - t)) (by linarith [ht.2]), mul_one]
      rw [h_congr]
      have h_mul := intervalIntegral.integral_comp_mul_left symmStep (by norm_num : (8 : ℝ) ≠ 0)
        (a := (0 : ℝ)) (b := 1 / 8)
      change intervalIntegral (fun t => symmStep (8 * t)) 0 (1 / 8) MeasureTheory.volume =
        (8 : ℝ)⁻¹ • intervalIntegral symmStep (8 * 0) (8 * (1 / 8)) MeasureTheory.volume at h_mul
      rw [h_mul]
      have h80 : (8 : ℝ) * 0 = 0 := by norm_num
      have h81 : (8 : ℝ) * (1 / 8) = 1 := by norm_num
      rw [h80, h81, hI0]
      norm_num
    have hτ_plat : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
        rbgCoreTrap x = (8 * x - 1 / 2) / 7 ∧ deriv rbgCoreTrap x = 8 / 7 := by
      intro x ⟨hx_lo, hx_hi⟩
      have hx_one : h_trap x = 1 := by
        change symmStep (8 * x) * symmStep (8 * (1 - x)) = 1
        rw [h_symm_one (8 * x) (by linarith), h_symm_one (8 * (1 - x)) (by linarith), mul_one]
      refine ⟨?_, ?_⟩
      · change (8 / 7 : ℝ) * F x = (8 * x - 1 / 2) / 7
        have h_split : F (1 / 8) + intervalIntegral h_trap (1 / 8) x MeasureTheory.volume = F x :=
          intervalIntegral.integral_add_adjacent_intervals
            (h_trap_cont.intervalIntegrable 0 (1 / 8))
            (h_trap_cont.intervalIntegrable (1 / 8) x)
        have h_mid : intervalIntegral h_trap (1 / 8) x MeasureTheory.volume = x - 1 / 8 := by
          have hc : intervalIntegral h_trap (1 / 8) x MeasureTheory.volume =
              intervalIntegral (fun _ => (1 : ℝ)) (1 / 8) x MeasureTheory.volume := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [Set.uIcc_of_le hx_lo] at ht
            change symmStep (8 * t) * symmStep (8 * (1 - t)) = 1
            rw [h_symm_one (8 * t) (by linarith [ht.1]),
                h_symm_one (8 * (1 - t)) (by linarith [ht.2]), mul_one]
          rw [hc, intervalIntegral.integral_const]
          simp
        linarith
      · rw [hτ_deriv x, hx_one]
        ring
    have hF_one : F 1 = 7 / 8 := by
      have h_split1 : F (1 / 8) + intervalIntegral h_trap (1 / 8) (7 / 8) MeasureTheory.volume = F (7 / 8) :=
        intervalIntegral.integral_add_adjacent_intervals
          (h_trap_cont.intervalIntegrable 0 (1 / 8))
          (h_trap_cont.intervalIntegrable (1 / 8) (7 / 8))
      have hF_78 : F (7 / 8) = 13 / 16 := by
        have hp := (hτ_plat (7 / 8) ⟨by norm_num, by norm_num⟩).1
        change (8 / 7 : ℝ) * F (7 / 8) = (8 * (7 / 8) - 1 / 2) / 7 at hp
        linarith
      have h_split2 : F (7 / 8) + intervalIntegral h_trap (7 / 8) 1 MeasureTheory.volume = F 1 :=
        intervalIntegral.integral_add_adjacent_intervals
          (h_trap_cont.intervalIntegrable 0 (7 / 8))
          (h_trap_cont.intervalIntegrable (7 / 8) 1)
      have h_tail : intervalIntegral h_trap (7 / 8) 1 MeasureTheory.volume = 1 / 16 := by
        have hc : intervalIntegral h_trap (7 / 8) 1 MeasureTheory.volume =
            intervalIntegral (fun t => symmStep (8 * (1 - t))) (7 / 8) 1 MeasureTheory.volume := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num : (7 / 8 : ℝ) ≤ 1)] at ht
          change symmStep (8 * t) * symmStep (8 * (1 - t)) = symmStep (8 * (1 - t))
          rw [h_symm_one (8 * t) (by linarith [ht.1]), one_mul]
        rw [hc]
        have h_sub := intervalIntegral.integral_comp_sub_left (fun u => symmStep (8 * u)) 1
          (a := (7 / 8 : ℝ)) (b := 1)
        change intervalIntegral (fun t => symmStep (8 * (1 - t))) (7 / 8) 1 MeasureTheory.volume =
          intervalIntegral (fun u => symmStep (8 * u)) (1 - 1) (1 - 7 / 8) MeasureTheory.volume at h_sub
        rw [h_sub]
        have h11 : (1 : ℝ) - 1 = 0 := by norm_num
        have h178 : (1 : ℝ) - 7 / 8 = 1 / 8 := by norm_num
        rw [h11, h178]
        have h_mul := intervalIntegral.integral_comp_mul_left symmStep (by norm_num : (8 : ℝ) ≠ 0)
          (a := (0 : ℝ)) (b := 1 / 8)
        change intervalIntegral (fun u => symmStep (8 * u)) 0 (1 / 8) MeasureTheory.volume =
          (8 : ℝ)⁻¹ • intervalIntegral symmStep (8 * 0) (8 * (1 / 8)) MeasureTheory.volume at h_mul
        rw [h_mul]
        have h80 : (8 : ℝ) * 0 = 0 := by norm_num
        have h81 : (8 : ℝ) * (1 / 8) = 1 := by norm_num
        rw [h80, h81, hI0]
        norm_num
      linarith
    have hτ_right : ∀ x : ℝ, 1 ≤ x → rbgCoreTrap x = 1 := by
      intro x hx
      have h_split : F 1 + intervalIntegral h_trap 1 x MeasureTheory.volume = F x :=
        intervalIntegral.integral_add_adjacent_intervals
          (h_trap_cont.intervalIntegrable 0 1)
          (h_trap_cont.intervalIntegrable 1 x)
      have h_zero : intervalIntegral h_trap 1 x MeasureTheory.volume = 0 := by
        have hc : intervalIntegral h_trap 1 x MeasureTheory.volume =
            intervalIntegral (fun _ => (0 : ℝ)) 1 x MeasureTheory.volume := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hx] at ht
          change symmStep (8 * t) * symmStep (8 * (1 - t)) = 0
          rw [h_symm_zero (8 * (1 - t)) (by linarith [ht.1]), mul_zero]
        rw [hc, intervalIntegral.integral_const]
        simp
      change (8 / 7 : ℝ) * F x = 1
      linarith
    have hτ_bds : ∀ x : ℝ, 0 ≤ rbgCoreTrap x ∧ rbgCoreTrap x ≤ 1 := by
      intro x
      by_cases hx0 : x ≤ 0
      · rw [hτ_left x hx0]; constructor <;> norm_num
      · by_cases hx1 : 1 ≤ x
        · rw [hτ_right x hx1]; constructor <;> norm_num
        · have h0 := hτ_left 0 le_rfl
          have h1 := hτ_right 1 le_rfl
          exact ⟨h0 ▸ hτ_mono (by linarith), h1 ▸ hτ_mono (by linarith)⟩
    exact ⟨rbgCoreTrap, hτ_smooth, hτ_mono, hτ_bds, hτ_deriv_bds, hτ_left, hτ_right, hτ_plat⟩

  
  have hStep2 : ∀ (τ : ℝ → ℝ), RBGCoreTrapSpec τ →
      (∀ r : ℝ, 0 ≤ r → r < 2 / 25 →
        rbgCoreGammaR τ r = 4 * r ∧ rbgCoreGammaS τ r = -45 + 960 * r ^ 2 ∧
        rbgCoreNormalR τ r = 0 ∧ rbgCoreNormalS τ r = 1) ∧
      (∀ r : ℝ, 41 / 50 ≤ r →
        rbgCoreGammaR τ r = 3 / 4 ∧ rbgCoreGammaS τ r = -1 - r ∧
        rbgCoreNormalR τ r = 1 ∧ rbgCoreNormalS τ r = 0) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        0 < rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2), ∀ x : R3,
        (x 0) ^ 2 + (x 1) ^ 2 =
          (rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalR τ r) ^ 2 →
        x 2 = -(1 / 1024 : ℝ) * w.2 →
        (x, rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalS τ r) ∈ rbgHalf4 ∧
          rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalS τ r < -1) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        let ρ_sq := (rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r) ^ 2
        let s := rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r
        (64 * ρ_sq - 6403 / 100 ≤ s ∧ s ≤ 64 * ρ_sq - 4098 / 100) ∨
        (3898 / 100 ≤ 64 * ρ_sq ∧ 64 * ρ_sq - 6403 / 100 ≤ s) ∨
        (545 / 1000 ≤ ρ_sq ∧ ρ_sq ≤ 68 / 100 ∧ -2 ≤ s)) := by
    intro τ ⟨hτ_smooth, hτ_mono, hτ_bds, hτ_dbds, hτ_zero, hτ_one, hτ_plat⟩
    have hτ_diff : Differentiable ℝ τ := hτ_smooth.differentiable (by decide)
    have h_ramp_hd : ∀ (a c : ℝ) (r : ℝ),
        HasDerivAt (fun u => τ ((u - a) / c)) (deriv τ ((r - a) / c) / c) r := by
      intro a c r
      have h1 : HasDerivAt (fun u : ℝ => (u - a) / c) (1 / c) r := by
        simpa using ((hasDerivAt_id r).sub_const a).div_const c
      exact ((hτ_diff ((r - a) / c)).hasDerivAt.comp r h1).congr_deriv (by ring)
    have h_norm_l1 : ∀ r : ℝ, |rbgCoreNormalR τ r| + |rbgCoreNormalS τ r| = 1 := by
      intro r
      unfold rbgCoreNormalR rbgCoreNormalS
      by_cases h1 : r ≤ 425 / 1000
      · rw [hτ_zero ((r - 425 / 1000) / (35 / 1000)) (by linarith),
            hτ_zero ((r - 615 / 1000) / (4 / 100)) (by linarith)]
        have hb1 := hτ_bds ((r - 14 / 100) / (4 / 100))
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        ring
      · by_cases h2 : r ≤ 615 / 1000
        · rw [hτ_one ((r - 14 / 100) / (4 / 100)) (by linarith),
              hτ_zero ((r - 615 / 1000) / (4 / 100)) (by linarith)]
          have hb2 := hτ_bds ((r - 425 / 1000) / (35 / 1000))
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          ring
        · rw [hτ_one ((r - 14 / 100) / (4 / 100)) (by linarith),
              hτ_one ((r - 425 / 1000) / (35 / 1000)) (by linarith)]
          have hb3 := hτ_bds ((r - 615 / 1000) / (4 / 100))
          rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          ring
    have h_norm_bds : ∀ r : ℝ, |rbgCoreNormalR τ r| ≤ 1 ∧ |rbgCoreNormalS τ r| ≤ 1 := by
      intro r
      have hl1 := h_norm_l1 r
      have h0R := abs_nonneg (rbgCoreNormalR τ r)
      have h0S := abs_nonneg (rbgCoreNormalS τ r)
      exact ⟨by linarith, by linarith⟩
    have h_pert_R : ∀ (r w₁ : ℝ), w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        |(1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r| < 1 / 2048 := by
      intro r w₁ ⟨hw_lo, hw_hi⟩
      have hw_abs : |w₁| < 1 / 2 := abs_lt.mpr ⟨by linarith, hw_hi⟩
      have hN := (h_norm_bds r).1
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024)]
      nlinarith [abs_nonneg w₁, abs_nonneg (rbgCoreNormalR τ r)]
    have h_pert_S : ∀ (r w₁ : ℝ), w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        |(1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r| < 1 / 2048 := by
      intro r w₁ ⟨hw_lo, hw_hi⟩
      have hw_abs : |w₁| < 1 / 2 := abs_lt.mpr ⟨by linarith, hw_hi⟩
      have hN := (h_norm_bds r).2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024)]
      nlinarith [abs_nonneg w₁, abs_nonneg (rbgCoreNormalS τ r)]
    let r₀ : ℝ → ℝ := fun r =>
      (1 - τ ((r - 12 / 100) / (8 / 100))) * (4 * r) +
        (4 / 5) * τ ((r - 12 / 100) / (8 / 100))
    have hr₀_eq_four_fifths : ∀ r : ℝ, 1 / 5 ≤ r → r₀ r = 4 / 5 := by
      intro r hr
      dsimp [r₀]
      rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith)]
      ring
    have hr₀_bds : ∀ r : ℝ, 0 ≤ r → 0 ≤ r₀ r ∧ r₀ r ≤ 4 / 5 := by
      intro r hr
      by_cases hr5 : r ≤ 1 / 5
      · dsimp [r₀]
        have hb := hτ_bds ((r - 12 / 100) / (8 / 100))
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [hr₀_eq_four_fifths r (by linarith)]
        exact ⟨by norm_num, le_rfl⟩
    have hr₀_hd : ∀ r : ℝ, HasDerivAt r₀
        (4 * (1 - τ ((r - 12 / 100) / (8 / 100))) +
          (4 / 5 - 4 * r) * (deriv τ ((r - 12 / 100) / (8 / 100)) / (8 / 100))) r := by
      intro r
      have hs := h_ramp_hd (12 / 100) (8 / 100) r
      have h1 := ((hasDerivAt_const r (1 : ℝ)).sub hs).mul ((hasDerivAt_id r).const_mul 4)
      have h2 := hs.const_mul (4 / 5 : ℝ)
      exact (h1.add h2).congr_deriv (by dsimp; ring)
    have hr₀_diff : Differentiable ℝ r₀ := fun r => (hr₀_hd r).differentiableAt
    have hr₀_mono_seg : MonotoneOn r₀ (Set.Icc 0 (1 / 5)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
      · exact hr₀_diff.continuous.continuousOn
      · exact fun r _ => (hr₀_diff r).differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        rw [(hr₀_hd r).deriv]
        have hb := hτ_bds ((r - 12 / 100) / (8 / 100))
        have hdb := (hτ_dbds ((r - 12 / 100) / (8 / 100))).1
        have hd_div : 0 ≤ deriv τ ((r - 12 / 100) / (8 / 100)) / (8 / 100) := by linarith
        nlinarith [hr.2]
    have hr₀_mono : MonotoneOn r₀ (Set.Ici 0) := by
      intro a ha b hb hab
      by_cases hb5 : b ≤ 1 / 5
      · exact hr₀_mono_seg ⟨ha, by linarith⟩ ⟨hb, hb5⟩ hab
      · rw [hr₀_eq_four_fifths b (by linarith)]
        exact (hr₀_bds a ha).2
    have hγR_mono : MonotoneOn (rbgCoreGammaR τ) (Set.Icc 0 (19 / 50)) := by
      intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
      unfold rbgCoreGammaR
      rw [hτ_zero ((a - 38 / 100) / (32 / 100)) (by linarith),
          hτ_zero ((b - 38 / 100) / (32 / 100)) (by linarith)]
      have hm := hr₀_mono ha0 hb0 hab
      dsimp [r₀] at hm
      linarith
    have hγR_anti : AntitoneOn (rbgCoreGammaR τ) (Set.Ici (1 / 5)) := by
      intro a ha b hb hab
      have ha' : 1 / 5 ≤ a := ha
      unfold rbgCoreGammaR
      rw [hτ_one ((a - 12 / 100) / (8 / 100)) (by linarith),
          hτ_one ((b - 12 / 100) / (8 / 100)) (by linarith)]
      have hm : τ ((a - 38 / 100) / (32 / 100)) ≤ τ ((b - 38 / 100) / (32 / 100)) :=
        hτ_mono (by linarith)
      linarith
    have hγR_tail_bds : ∀ r : ℝ, 1 / 5 ≤ r → 3 / 4 ≤ rbgCoreGammaR τ r ∧ rbgCoreGammaR τ r ≤ 4 / 5 := by
      intro r hr
      unfold rbgCoreGammaR
      rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith)]
      have hb := hτ_bds ((r - 38 / 100) / (32 / 100))
      exact ⟨by linarith, by linarith⟩
    have hγS_mono : MonotoneOn (rbgCoreGammaS τ) (Set.Icc 0 (29 / 50)) := by
      intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
      unfold rbgCoreGammaS
      rw [hτ_zero ((a - 58 / 100) / (24 / 100)) (by linarith),
          hτ_zero ((b - 58 / 100) / (24 / 100)) (by linarith)]
      have hr_le : r₀ a ≤ r₀ b := hr₀_mono ha0 hb0 hab
      have hr_a0 : 0 ≤ r₀ a := (hr₀_bds a ha0).1
      have hr_sq : r₀ a ^ 2 ≤ r₀ b ^ 2 := by nlinarith
      have hs_le : τ ((a - 8 / 100) / (44 / 100)) ≤ τ ((b - 8 / 100) / (44 / 100)) :=
        hτ_mono (by linarith)
      change (1 - 0) * (-45 + 60 * r₀ a ^ 2 + (26 / 5) * τ ((a - 8 / 100) / (44 / 100))) +
          0 * (-1 - a) ≤
        (1 - 0) * (-45 + 60 * r₀ b ^ 2 + (26 / 5) * τ ((b - 8 / 100) / (44 / 100))) +
          0 * (-1 - b)
      linarith
    have hγS_tail_eq : ∀ r : ℝ, 13 / 25 ≤ r →
        rbgCoreGammaS τ r = -7 / 5 - τ ((r - 58 / 100) / (24 / 100)) * (r - 2 / 5) := by
      intro r hr
      unfold rbgCoreGammaS
      rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith),
          hτ_one ((r - 8 / 100) / (44 / 100)) (by linarith)]
      ring
    have hγS_anti : AntitoneOn (rbgCoreGammaS τ) (Set.Ici (13 / 25)) := by
      intro a ha b hb hab
      have ha' : 13 / 25 ≤ a := ha
      have hb' : 13 / 25 ≤ b := hb
      rw [hγS_tail_eq a ha', hγS_tail_eq b hb']
      have hs_le : τ ((a - 58 / 100) / (24 / 100)) ≤ τ ((b - 58 / 100) / (24 / 100)) :=
        hτ_mono (by linarith)
      have hsa0 : 0 ≤ τ ((a - 58 / 100) / (24 / 100)) :=
        (hτ_bds ((a - 58 / 100) / (24 / 100))).1
      nlinarith
    have hCore : ∀ r : ℝ, 0 ≤ r → r < 2 / 25 →
        rbgCoreGammaR τ r = 4 * r ∧ rbgCoreGammaS τ r = -45 + 960 * r ^ 2 ∧
        rbgCoreNormalR τ r = 0 ∧ rbgCoreNormalS τ r = 1 := by
      intro r _ hr_lt
      unfold rbgCoreGammaR rbgCoreGammaS rbgCoreNormalR rbgCoreNormalS
      rw [hτ_zero ((r - 12 / 100) / (8 / 100)) (by linarith),
          hτ_zero ((r - 38 / 100) / (32 / 100)) (by linarith),
          hτ_zero ((r - 8 / 100) / (44 / 100)) (by linarith),
          hτ_zero ((r - 58 / 100) / (24 / 100)) (by linarith),
          hτ_zero ((r - 14 / 100) / (4 / 100)) (by linarith),
          hτ_zero ((r - 425 / 1000) / (35 / 1000)) (by linarith),
          hτ_zero ((r - 615 / 1000) / (4 / 100)) (by linarith)]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have hCol : ∀ r : ℝ, 41 / 50 ≤ r →
        rbgCoreGammaR τ r = 3 / 4 ∧ rbgCoreGammaS τ r = -1 - r ∧
        rbgCoreNormalR τ r = 1 ∧ rbgCoreNormalS τ r = 0 := by
      intro r hr_ge
      unfold rbgCoreGammaR rbgCoreGammaS rbgCoreNormalR rbgCoreNormalS
      rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith),
          hτ_one ((r - 38 / 100) / (32 / 100)) (by linarith),
          hτ_one ((r - 8 / 100) / (44 / 100)) (by linarith),
          hτ_one ((r - 58 / 100) / (24 / 100)) (by linarith),
          hτ_one ((r - 14 / 100) / (4 / 100)) (by linarith),
          hτ_one ((r - 425 / 1000) / (35 / 1000)) (by linarith),
          hτ_one ((r - 615 / 1000) / (4 / 100)) (by linarith)]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have hval_R_014 : rbgCoreGammaR τ (7 / 50) = 107 / 175 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (1 / 4) ⟨by norm_num, by norm_num⟩).1
      have h_eq : ((7 / 50 : ℝ) - 12 / 100) / (8 / 100) = 1 / 4 := by norm_num
      rw [h_eq, hp, hτ_zero (((7 / 50 : ℝ) - 38 / 100) / (32 / 100)) (by norm_num)]
      norm_num
    have hval_S_020 : rbgCoreGammaS τ (1 / 5) = -412 / 77 := by
      unfold rbgCoreGammaS
      have hp := (hτ_plat (3 / 11) ⟨by norm_num, by norm_num⟩).1
      have h_eq : ((1 / 5 : ℝ) - 8 / 100) / (44 / 100) = 3 / 11 := by norm_num
      rw [hτ_one (((1 / 5 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num),
          h_eq, hp,
          hτ_zero (((1 / 5 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
      norm_num
    have hval_R_0465 : rbgCoreGammaR τ (93 / 200) = 883 / 1120 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (17 / 64) ⟨by norm_num, by norm_num⟩).1
      have h_eq : ((93 / 200 : ℝ) - 38 / 100) / (32 / 100) = 17 / 64 := by norm_num
      rw [hτ_one (((93 / 200 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num), h_eq, hp]
      norm_num
    have hval_S_0465 : rbgCoreGammaS τ (93 / 200) = -62 / 35 := by
      unfold rbgCoreGammaS
      have hp := (hτ_plat (7 / 8) ⟨by norm_num, by norm_num⟩).1
      have h_eq : ((93 / 200 : ℝ) - 8 / 100) / (44 / 100) = 7 / 8 := by norm_num
      rw [hτ_one (((93 / 200 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num),
          h_eq, hp,
          hτ_zero (((93 / 200 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
      norm_num
    have hPos : ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        0 < rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r := by
      intro r ⟨hr0, hr2⟩ w₁ hw₁
      have hpR := (abs_lt.mp (h_pert_R r w₁ hw₁)).1
      by_cases h14 : r ≤ 7 / 50
      · have hNR : rbgCoreNormalR τ r = 0 := by
          unfold rbgCoreNormalR
          rw [hτ_zero ((r - 14 / 100) / (4 / 100)) (by linarith),
              hτ_zero ((r - 425 / 1000) / (35 / 1000)) (by linarith),
              hτ_zero ((r - 615 / 1000) / (4 / 100)) (by linarith)]
          ring
        rw [hNR, mul_zero, add_zero]
        unfold rbgCoreGammaR
        rw [hτ_zero ((r - 38 / 100) / (32 / 100)) (by linarith)]
        have hs0 := (hτ_bds ((r - 12 / 100) / (8 / 100))).1
        have hs_le : τ ((r - 12 / 100) / (8 / 100)) ≤ 3 / 14 := by
          have hm := hτ_mono (show (r - 12 / 100) / (8 / 100) ≤ 1 / 4 by linarith)
          have hp := (hτ_plat (1 / 4) ⟨by norm_num, by norm_num⟩).1
          linarith
        nlinarith
      · by_cases h20 : r ≤ 1 / 5
        · have h_ge : 107 / 175 ≤ rbgCoreGammaR τ r := by
            rw [← hval_R_014]
            exact hγR_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
          linarith
        · have h_ge := (hγR_tail_bds r (by linarith)).1
          linarith
    have hRegA_bds : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        let R_in := rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r
        let S_in := rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r
        0 ≤ r₀ r ∧ r₀ r ≤ 4 / 5 ∧
        R_in ^ 2 < 13 / 20 ∧
        |R_in ^ 2 - r₀ r ^ 2| < 1 / 1024 ∧
        -45 + 60 * r₀ r ^ 2 - 1 / 2048 ≤ S_in ∧
        S_in ≤ -45 + 60 * r₀ r ^ 2 + 481 / 385 + 1 / 2048 := by
      intro r ⟨hr0, hr5⟩ w₁ hw₁
      dsimp only
      have hr0_b := hr₀_bds r hr0
      have hγR_eq : rbgCoreGammaR τ r = r₀ r := by
        unfold rbgCoreGammaR
        rw [hτ_zero ((r - 38 / 100) / (32 / 100)) (by linarith)]
        dsimp [r₀]
        ring
      have hpR := abs_lt.mp (h_pert_R r w₁ hw₁)
      have hpS := abs_lt.mp (h_pert_S r w₁ hw₁)
      set dR := (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r
      have hRin_sq : (rbgCoreGammaR τ r + dR) ^ 2 < 13 / 20 := by
        rw [hγR_eq]
        nlinarith [hr0_b.1, hr0_b.2, hpR.1, hpR.2]
      have hdiff_sq : |(rbgCoreGammaR τ r + dR) ^ 2 - r₀ r ^ 2| < 1 / 1024 := by
        rw [hγR_eq, abs_lt]
        constructor <;> nlinarith [hr0_b.1, hr0_b.2, hpR.1, hpR.2, sq_nonneg dR]
      have hs_rise_bds : 0 ≤ τ ((r - 8 / 100) / (44 / 100)) ∧
          τ ((r - 8 / 100) / (44 / 100)) ≤ 37 / 154 := by
        refine ⟨(hτ_bds _).1, ?_⟩
        have hm := hτ_mono (show (r - 8 / 100) / (44 / 100) ≤ 3 / 11 by linarith)
        have hp := (hτ_plat (3 / 11) ⟨by norm_num, by norm_num⟩).1
        linarith
      have hγS_eq : rbgCoreGammaS τ r =
          -45 + 60 * r₀ r ^ 2 + (26 / 5) * τ ((r - 8 / 100) / (44 / 100)) := by
        unfold rbgCoreGammaS
        rw [hτ_zero ((r - 58 / 100) / (24 / 100)) (by linarith)]
        dsimp [r₀]
        ring
      refine ⟨hr0_b.1, hr0_b.2, hRin_sq, hdiff_sq, ?_, ?_⟩
      · rw [hγS_eq]; linarith [hs_rise_bds.1, hpS.1]
      · rw [hγS_eq]; linarith [hs_rise_bds.2, hpS.2]
    have hBowl : ∀ r ∈ Set.Ico (0 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2), ∀ x : R3,
        (x 0) ^ 2 + (x 1) ^ 2 =
          (rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalR τ r) ^ 2 →
        x 2 = -(1 / 1024 : ℝ) * w.2 →
        (x, rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalS τ r) ∈ rbgHalf4 ∧
          rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalS τ r < -1 := by
      intro r ⟨hr0, hr2⟩ w hw x hx_rho hx_z
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
      have hw1 : w.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by nlinarith [sq_nonneg w.2], by nlinarith [sq_nonneg w.2]⟩
      set R_in := rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalR τ r with hRin_def
      set S_in := rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w.1 * rbgCoreNormalS τ r with hSin_def
      by_cases hr5 : r ≤ 1 / 5
      · obtain ⟨hr0_lo, hr0_hi, hRin_sq, hdiff_abs, hS_lo, hS_hi⟩ :=
          hRegA_bds r ⟨hr0, hr5⟩ w.1 hw1
        rw [← hRin_def] at hRin_sq hdiff_abs
        rw [← hSin_def] at hS_lo hS_hi
        have hdiff := abs_lt.mp hdiff_abs
        have hr0_sq : r₀ r ^ 2 ≤ 16 / 25 := by nlinarith only [hr0_lo, hr0_hi]
        have hS_lt1 : S_in < -1 := by linarith only [hS_hi, hr0_sq]
        refine ⟨⟨by linarith only [hS_lt1], fun u hu => ?_⟩, hS_lt1⟩
        have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
        by_cases hu_case : u.1 ^ 2 + u.2 ^ 2 ≤ R_in ^ 2 + 1 / 4
        · have h_vert : 1 / 16 < S_in + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) := by
            linarith only [hS_lo, hu_case, hdiff.2, hr0_sq]
          nlinarith only [h_vert, sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2)]
        · have h_id4 : 20 * ((x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2) =
              4 * (u.1 ^ 2 + u.2 ^ 2 - ((x 0) ^ 2 + (x 1) ^ 2)) - ((x 0) ^ 2 + (x 1) ^ 2) +
                (x 0 - 4 * (u.1 - x 0)) ^ 2 + (x 1 - 4 * (u.2 - x 1)) ^ 2 := by ring
          linarith only [hu_case, hx_rho, hRin_sq, h_id4,
            sq_nonneg (x 0 - 4 * (u.1 - x 0)), sq_nonneg (x 1 - 4 * (u.2 - x 1)),
            sq_nonneg (x 2), sq_nonneg (S_in + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
      · have hr5_le : 1 / 5 ≤ r := by linarith
        have hγR_b := hγR_tail_bds r hr5_le
        have hpR := abs_lt.mp (h_pert_R r w.1 hw1)
        have hpS := abs_lt.mp (h_pert_S r w.1 hw1)
        have hγS_bds : -412 / 77 ≤ rbgCoreGammaS τ r ∧ rbgCoreGammaS τ r ≤ -7 / 5 := by
          by_cases hr58 : r ≤ 29 / 50
          · have h_lo : -412 / 77 ≤ rbgCoreGammaS τ r := by
              rw [← hval_S_020]
              exact hγS_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr58⟩ hr5_le
            have h_hi : rbgCoreGammaS τ r ≤ -7 / 5 := by
              have h58_val : rbgCoreGammaS τ (29 / 50) = -7 / 5 := by
                rw [hγS_tail_eq (29 / 50) (by norm_num),
                    hτ_zero (((29 / 50 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
                norm_num
              rw [← h58_val]
              exact hγS_mono ⟨by linarith, hr58⟩ ⟨by norm_num, le_rfl⟩ hr58
            exact ⟨h_lo, h_hi⟩
          · have h_lo : -3 ≤ rbgCoreGammaS τ r := by
              have h2_val : rbgCoreGammaS τ 2 = -3 := by
                rw [(hCol 2 (by norm_num)).2.1]; norm_num
              rw [← h2_val]
              exact hγS_anti (show (13 / 25 : ℝ) ≤ r by linarith) (by norm_num) (by linarith)
            have h_hi : rbgCoreGammaS τ r ≤ -7 / 5 := by
              have h58_val : rbgCoreGammaS τ (29 / 50) = -7 / 5 := by
                rw [hγS_tail_eq (29 / 50) (by norm_num),
                    hτ_zero (((29 / 50 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
                norm_num
              rw [← h58_val]
              exact hγS_anti (by norm_num) (show (13 / 25 : ℝ) ≤ r by linarith) (by linarith)
            exact ⟨by linarith, h_hi⟩
        have hS_lt1 : S_in < -1 := by linarith only [hSin_def, hγS_bds.2, hpS.2]
        have hS_gt7 : -7 < S_in := by linarith only [hSin_def, hγS_bds.1, hpS.1]
        have h_rho_lt : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := by
          rw [hx_rho]
          nlinarith only [hRin_def, hγR_b.1, hγR_b.2, hpR.1, hpR.2]
        refine ⟨⟨by linarith only [hS_lt1], fun u hu => ?_⟩, hS_lt1⟩
        by_contra h_le
        rw [not_lt] at h_le
        have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
        have h_vert : S_in + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) ≤ 1 / 16 := by
          nlinarith only [h_le, sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2),
                          sq_nonneg (S_in + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) - 1 / 16)]
        have hu_lo : (911 / 1024 : ℝ) < u.1 ^ 2 + u.2 ^ 2 := by linarith only [h_vert, hS_gt7]
        have hd_hi : (x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2 ≤ 1 / 256 := by
          linarith only [h_le, sq_nonneg (x 2), sq_nonneg (S_in + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
        have h_id15 : 15 * ((x 0) ^ 2 + (x 1) ^ 2) =
            14 * (u.1 ^ 2 + u.2 ^ 2) - 210 * ((x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2) +
              (u.1 + 15 * (x 0 - u.1)) ^ 2 + (u.2 + 15 * (x 1 - u.2)) ^ 2 := by ring
        linarith only [h_rho_lt, hu_lo, hd_hi, h_id15,
                       sq_nonneg (u.1 + 15 * (x 0 - u.1)), sq_nonneg (u.2 + 15 * (x 1 - u.2))]
    have hCav : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        let ρ_sq := (rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r) ^ 2
        let s := rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r
        (64 * ρ_sq - 6403 / 100 ≤ s ∧ s ≤ 64 * ρ_sq - 4098 / 100) ∨
        (3898 / 100 ≤ 64 * ρ_sq ∧ 64 * ρ_sq - 6403 / 100 ≤ s) ∨
        (545 / 1000 ≤ ρ_sq ∧ ρ_sq ≤ 68 / 100 ∧ -2 ≤ s) := by
      intro r ⟨hr0, hr1⟩ w₁ hw₁
      dsimp only
      set R_in := rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r with hRin_def
      set S_in := rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r with hSin_def
      have hpR := abs_lt.mp (h_pert_R r w₁ hw₁)
      have hpS := abs_lt.mp (h_pert_S r w₁ hw₁)
      by_cases hr5 : r ≤ 1 / 5
      · left
        obtain ⟨hr0_lo, hr0_hi, _, hdiff_abs, hS_lo, hS_hi⟩ :=
          hRegA_bds r ⟨hr0, hr5⟩ w₁ hw₁
        rw [← hRin_def] at hdiff_abs
        rw [← hSin_def] at hS_lo hS_hi
        have hdiff := abs_lt.mp hdiff_abs
        have hr0_sq0 : 0 ≤ r₀ r ^ 2 := sq_nonneg (r₀ r)
        have hr0_sq1 : r₀ r ^ 2 ≤ 16 / 25 := by nlinarith only [hr0_lo, hr0_hi]
        exact ⟨by linarith only [hS_lo, hdiff.2, hr0_sq1],
               by linarith only [hS_hi, hdiff.1, hr0_sq0]⟩
      · by_cases hr465 : r ≤ 93 / 200
        · right; left
          have hr5_le : 1 / 5 ≤ r := by linarith only [hr5]
          have hR_lo : 883 / 1120 ≤ rbgCoreGammaR τ r := by
            rw [← hval_R_0465]
            exact hγR_anti hr5_le (by norm_num) hr465
          have hR_hi : rbgCoreGammaR τ r ≤ 4 / 5 := (hγR_tail_bds r hr5_le).2
          have hS_lo : -412 / 77 ≤ rbgCoreGammaS τ r := by
            rw [← hval_S_020]
            exact hγS_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hr5_le], by linarith only [hr465]⟩ hr5_le
          exact ⟨by nlinarith only [hRin_def, hR_lo, hpR.1],
                 by nlinarith only [hRin_def, hSin_def, hR_lo, hR_hi, hpR.1, hpR.2, hS_lo, hpS.1]⟩
        · right; right
          have hr465_le : 93 / 200 ≤ r := by linarith only [hr465]
          have hR_lo : 3 / 4 ≤ rbgCoreGammaR τ r := (hγR_tail_bds r (by linarith only [hr465_le])).1
          have hR_hi : rbgCoreGammaR τ r ≤ 883 / 1120 := by
            rw [← hval_R_0465]
            exact hγR_anti (by norm_num) (show (1 / 5 : ℝ) ≤ r by linarith only [hr465_le]) hr465_le
          refine ⟨by nlinarith only [hRin_def, hR_lo, hpR.1],
                  by nlinarith only [hRin_def, hR_lo, hR_hi, hpR.1, hpR.2], ?_⟩
          by_cases hr58 : r ≤ 29 / 50
          · have hS_lo : -62 / 35 ≤ rbgCoreGammaS τ r := by
              rw [← hval_S_0465]
              exact hγS_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hr465_le], hr58⟩ hr465_le
            linarith only [hSin_def, hS_lo, hpS.1]
          · by_cases hr82 : r ≤ 41 / 50
            · have hS_lo : -91 / 50 ≤ rbgCoreGammaS τ r := by
                have h82_val : rbgCoreGammaS τ (41 / 50) = -91 / 50 := by
                  rw [(hCol (41 / 50) le_rfl).2.1]; norm_num
                rw [← h82_val]
                exact hγS_anti (show (13 / 25 : ℝ) ≤ r by linarith only [hr58]) (by norm_num) hr82
              linarith only [hSin_def, hS_lo, hpS.1]
            · have hC := hCol r (by linarith only [hr82])
              have hSin_eq : S_in = -1 - r := by
                change rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r = -1 - r
                rw [hC.2.1, hC.2.2.2, mul_zero, add_zero]
              linarith only [hSin_eq, hr1]
    exact ⟨hCore, hCol, hPos, hBowl, hCav⟩

  
  have hStep3 : ∀ (τ : ℝ → ℝ), RBGCoreTrapSpec τ →
      (∀ r ∈ Set.Ico (3 / 50 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        0 < (deriv (rbgCoreGammaR τ) r + (1 / 1024 : ℝ) * w₁ * deriv (rbgCoreNormalR τ) r) * rbgCoreNormalS τ r -
            (deriv (rbgCoreGammaS τ) r + (1 / 1024 : ℝ) * w₁ * deriv (rbgCoreNormalS τ) r) * rbgCoreNormalR τ r) ∧
      Set.InjOn
        (fun q : ℝ × ℝ =>
          (rbgCoreGammaR τ q.1 + (1 / 1024 : ℝ) * q.2 * rbgCoreNormalR τ q.1,
           rbgCoreGammaS τ q.1 + (1 / 1024 : ℝ) * q.2 * rbgCoreNormalS τ q.1))
        (Set.prod (Set.Ico (0 : ℝ) 2) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) := by
    intro τ ⟨hτ_smooth, hτ_mono, hτ_bds, hτ_dbds, hτ_zero, hτ_one, hτ_plat⟩
    have hτ_diff : Differentiable ℝ τ := hτ_smooth.differentiable (by decide)
    have hτ_dzero : ∀ x : ℝ, x ≤ 0 → deriv τ x = 0 := by
      intro x hx
      have hmin : IsLocalMin τ x := Filter.Eventually.of_forall fun y => by
        rw [hτ_zero x hx]; exact (hτ_bds y).1
      exact hmin.deriv_eq_zero
    have hτ_done : ∀ x : ℝ, 1 ≤ x → deriv τ x = 0 := by
      intro x hx
      have hmax : IsLocalMax τ x := Filter.Eventually.of_forall fun y => by
        rw [hτ_one x hx]; exact (hτ_bds y).2
      exact hmax.deriv_eq_zero
    have h_ramp_hd : ∀ (a c : ℝ) (r : ℝ),
        HasDerivAt (fun u => τ ((u - a) / c)) (deriv τ ((r - a) / c) / c) r := by
      intro a c r
      have h1 : HasDerivAt (fun u : ℝ => (u - a) / c) (1 / c) r := by
        simpa using ((hasDerivAt_id r).sub_const a).div_const c
      exact ((hτ_diff ((r - a) / c)).hasDerivAt.comp r h1).congr_deriv (by ring)
    let r₀ : ℝ → ℝ := fun r =>
      (1 - τ ((r - 12 / 100) / (8 / 100))) * (4 * r) +
        (4 / 5) * τ ((r - 12 / 100) / (8 / 100))
    let dr₀ : ℝ → ℝ := fun r =>
      4 * (1 - τ ((r - 12 / 100) / (8 / 100))) +
        (4 / 5 - 4 * r) * (deriv τ ((r - 12 / 100) / (8 / 100)) / (8 / 100))
    have hr₀_hd : ∀ r : ℝ, HasDerivAt r₀ (dr₀ r) r := by
      intro r
      have hs := h_ramp_hd (12 / 100) (8 / 100) r
      have h1 := ((hasDerivAt_const r (1 : ℝ)).sub hs).mul ((hasDerivAt_id r).const_mul 4)
      have h2 := hs.const_mul (4 / 5 : ℝ)
      exact (h1.add h2).congr_deriv (by dsimp [dr₀]; ring)
    have hγR_hd : ∀ r : ℝ, HasDerivAt (rbgCoreGammaR τ)
        (dr₀ r - (1 / 20) * (deriv τ ((r - 38 / 100) / (32 / 100)) / (32 / 100))) r := by
      intro r
      change HasDerivAt (fun u => r₀ u - (1 / 20) * τ ((u - 38 / 100) / (32 / 100))) _ r
      exact (hr₀_hd r).sub ((h_ramp_hd (38 / 100) (32 / 100) r).const_mul (1 / 20 : ℝ))
    let s_mid : ℝ → ℝ := fun r =>
      -45 + 60 * r₀ r ^ 2 + (26 / 5) * τ ((r - 8 / 100) / (44 / 100))
    let ds_mid : ℝ → ℝ := fun r =>
      120 * r₀ r * dr₀ r + (26 / 5) * (deriv τ ((r - 8 / 100) / (44 / 100)) / (44 / 100))
    have hs_mid_hd : ∀ r : ℝ, HasDerivAt s_mid (ds_mid r) r := by
      intro r
      have hsq : HasDerivAt (fun u => r₀ u ^ 2) (2 * r₀ r * dr₀ r) r :=
        ((hr₀_hd r).pow 2).congr_deriv (by ring)
      have h1 := (hasDerivAt_const r (-45 : ℝ)).add (hsq.const_mul 60)
      have h2 := (h_ramp_hd (8 / 100) (44 / 100) r).const_mul (26 / 5 : ℝ)
      exact (h1.add h2).congr_deriv (by dsimp [ds_mid]; ring)
    have hγS_hd : ∀ r : ℝ, HasDerivAt (rbgCoreGammaS τ)
        ((1 - τ ((r - 58 / 100) / (24 / 100))) * ds_mid r -
          τ ((r - 58 / 100) / (24 / 100)) -
          (s_mid r + 1 + r) * (deriv τ ((r - 58 / 100) / (24 / 100)) / (24 / 100))) r := by
      intro r
      change HasDerivAt (fun u =>
        (1 - τ ((u - 58 / 100) / (24 / 100))) * s_mid u +
          τ ((u - 58 / 100) / (24 / 100)) * (-1 - u)) _ r
      have hsc := h_ramp_hd (58 / 100) (24 / 100) r
      have h1 := ((hasDerivAt_const r (1 : ℝ)).sub hsc).mul (hs_mid_hd r)
      have h2 := hsc.mul ((hasDerivAt_const r (-1 : ℝ)).sub (hasDerivAt_id r))
      exact (h1.add h2).congr_deriv (by dsimp; ring)
    have hNR_hd : ∀ r : ℝ, HasDerivAt (rbgCoreNormalR τ)
        (-(deriv τ ((r - 14 / 100) / (4 / 100)) / (4 / 100)) +
          deriv τ ((r - 425 / 1000) / (35 / 1000)) / (35 / 1000) +
          deriv τ ((r - 615 / 1000) / (4 / 100)) / (4 / 100)) r := by
      intro r
      unfold rbgCoreNormalR
      exact (((h_ramp_hd (14 / 100) (4 / 100) r).neg).add
        (h_ramp_hd (425 / 1000) (35 / 1000) r)).add (h_ramp_hd (615 / 1000) (4 / 100) r)
    have hNS_hd : ∀ r : ℝ, HasDerivAt (rbgCoreNormalS τ)
        (-(deriv τ ((r - 14 / 100) / (4 / 100)) / (4 / 100)) -
          deriv τ ((r - 425 / 1000) / (35 / 1000)) / (35 / 1000) +
          deriv τ ((r - 615 / 1000) / (4 / 100)) / (4 / 100)) r := by
      intro r
      unfold rbgCoreNormalS
      exact ((((hasDerivAt_const r (1 : ℝ)).sub (h_ramp_hd (14 / 100) (4 / 100) r)).sub
        (h_ramp_hd (425 / 1000) (35 / 1000) r)).add
        (h_ramp_hd (615 / 1000) (4 / 100) r)).congr_deriv (by ring)
    let R_in : ℝ → ℝ → ℝ := fun r w₁ => rbgCoreGammaR τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r
    let S_in : ℝ → ℝ → ℝ := fun r w₁ => rbgCoreGammaS τ r + (1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r
    let H : ℝ → ℝ → ℝ → ℝ := fun r₂ w₁ r =>
      R_in r w₁ * rbgCoreNormalS τ r₂ - S_in r w₁ * rbgCoreNormalR τ r₂
    let J_val : ℝ → ℝ → ℝ → ℝ := fun r₂ w₁ r =>
      (deriv (rbgCoreGammaR τ) r + (1 / 1024 : ℝ) * w₁ * deriv (rbgCoreNormalR τ) r) * rbgCoreNormalS τ r₂ -
      (deriv (rbgCoreGammaS τ) r + (1 / 1024 : ℝ) * w₁ * deriv (rbgCoreNormalS τ) r) * rbgCoreNormalR τ r₂
    have hH_hd : ∀ r₂ w₁ r : ℝ, HasDerivAt (H r₂ w₁) (J_val r₂ w₁ r) r := by
      intro r₂ w₁ r
      have hdR : HasDerivAt (fun u => R_in u w₁)
          (deriv (rbgCoreGammaR τ) r + (1 / 1024 : ℝ) * w₁ * deriv (rbgCoreNormalR τ) r) r := by
        have h1 := (hγR_hd r).differentiableAt.hasDerivAt
        have h2 := ((hNR_hd r).differentiableAt.hasDerivAt).const_mul ((1 / 1024 : ℝ) * w₁)
        exact h1.add h2
      have hdS : HasDerivAt (fun u => S_in u w₁)
          (deriv (rbgCoreGammaS τ) r + (1 / 1024 : ℝ) * w₁ * deriv (rbgCoreNormalS τ) r) r := by
        have h1 := (hγS_hd r).differentiableAt.hasDerivAt
        have h2 := ((hNS_hd r).differentiableAt.hasDerivAt).const_mul ((1 / 1024 : ℝ) * w₁)
        exact h1.add h2
      exact (hdR.mul_const (rbgCoreNormalS τ r₂)).sub (hdS.mul_const (rbgCoreNormalR τ r₂))
    have hr₀_eq_four_fifths : ∀ r : ℝ, 1 / 5 ≤ r → r₀ r = 4 / 5 := by
      intro r hr
      dsimp [r₀]
      rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith)]
      ring
    have hr₀_bds : ∀ r : ℝ, 0 ≤ r → 0 ≤ r₀ r ∧ r₀ r ≤ 4 / 5 := by
      intro r hr
      by_cases hr5 : r ≤ 1 / 5
      · dsimp [r₀]
        have hb := hτ_bds ((r - 12 / 100) / (8 / 100))
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [hr₀_eq_four_fifths r (by linarith)]
        exact ⟨by norm_num, le_rfl⟩
    have hdr₀_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ dr₀ r := by
      intro r _
      by_cases hr5 : r ≤ 1 / 5
      · dsimp [dr₀]
        have hb := hτ_bds ((r - 12 / 100) / (8 / 100))
        have hdb := (hτ_dbds ((r - 12 / 100) / (8 / 100))).1
        have hdiv : 0 ≤ deriv τ ((r - 12 / 100) / (8 / 100)) / (8 / 100) := by linarith
        nlinarith
      · dsimp [dr₀]
        rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith),
            hτ_done ((r - 12 / 100) / (8 / 100)) (by linarith)]
        norm_num
    have hI1_pos : ∀ r ∈ Set.Icc (0 : ℝ) (7 / 50), ∀ r₂ ∈ Set.Icc (0 : ℝ) (7 / 50),
        ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < J_val r₂ w₁ r := by
      intro r ⟨hr0, hr1⟩ r₂ ⟨_, hr2⟩ w₁ _
      dsimp [J_val]
      have hNR2 : rbgCoreNormalR τ r₂ = 0 := by
        unfold rbgCoreNormalR
        rw [hτ_zero ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2]),
            hτ_zero ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2])]; ring
      have hNS2 : rbgCoreNormalS τ r₂ = 1 := by
        unfold rbgCoreNormalS
        rw [hτ_zero ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2]),
            hτ_zero ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2])]; ring
      have hdNR : deriv (rbgCoreNormalR τ) r = 0 := by
        rw [(hNR_hd r).deriv,
            hτ_dzero ((r - 14 / 100) / (4 / 100)) (by linarith only [hr1]),
            hτ_dzero ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr1]),
            hτ_dzero ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr1])]; ring
      rw [hNR2, hNS2, hdNR, (hγR_hd r).deriv,
          hτ_dzero ((r - 38 / 100) / (32 / 100)) (by linarith only [hr1])]
      dsimp [dr₀]
      have hs_hi : τ ((r - 12 / 100) / (8 / 100)) ≤ 3 / 14 := by
        have hm := hτ_mono (show (r - 12 / 100) / (8 / 100) ≤ 1 / 4 by linarith only [hr1])
        have hp := (hτ_plat (1 / 4) ⟨by norm_num, by norm_num⟩).1
        linarith only [hm, hp]
      have hdb := (hτ_dbds ((r - 12 / 100) / (8 / 100))).1
      have hdiv : 0 ≤ deriv τ ((r - 12 / 100) / (8 / 100)) / (8 / 100) := by linarith only [hdb]
      nlinarith only [hs_hi, hdiv, hr1]
    have hI2_pos : ∀ r ∈ Set.Icc (27 / 200 : ℝ) (37 / 200),
        ∀ r₂ ∈ Set.Icc (27 / 200 : ℝ) (37 / 200),
        ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < J_val r₂ w₁ r := by
      intro r ⟨hr0, hr1⟩ r₂ ⟨_, hr2⟩ w₁ ⟨hw0, hw1⟩
      dsimp [J_val]
      set b₁ := τ ((r₂ - 14 / 100) / (4 / 100)) with hb₁_def
      have hb₁_bds : 0 ≤ b₁ ∧ b₁ ≤ 1 := hb₁_def ▸ hτ_bds ((r₂ - 14 / 100) / (4 / 100))
      have hNR2 : rbgCoreNormalR τ r₂ = -b₁ := by
        unfold rbgCoreNormalR
        rw [hτ_zero ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2])]; ring
      have hNS2 : rbgCoreNormalS τ r₂ = 1 - b₁ := by
        unfold rbgCoreNormalS
        rw [hτ_zero ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2])]; ring
      set db₁ := deriv τ ((r - 14 / 100) / (4 / 100)) / (4 / 100)
      have hdb₁_bds : 0 ≤ db₁ ∧ db₁ ≤ 200 / 7 := by
        have h := hτ_dbds ((r - 14 / 100) / (4 / 100))
        dsimp [db₁]; constructor <;> linarith only [h.1, h.2]
      have hdNR : deriv (rbgCoreNormalR τ) r = -db₁ := by
        rw [(hNR_hd r).deriv,
            hτ_dzero ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr1]),
            hτ_dzero ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr1])]; ring
      have hdNS : deriv (rbgCoreNormalS τ) r = -db₁ := by
        rw [(hNS_hd r).deriv,
            hτ_dzero ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr1]),
            hτ_dzero ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr1])]; ring
      have hdr0_lo : 10 / 7 ≤ dr₀ r := by
        dsimp [dr₀]
        have hp_d := (hτ_plat ((r - 12 / 100) / (8 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2
        have hp_v := (hτ_plat ((r - 12 / 100) / (8 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).1
        rw [hp_d, hp_v]; linarith only [hr1]
      have hdγR_lo : 10 / 7 ≤ deriv (rbgCoreGammaR τ) r := by
        rw [(hγR_hd r).deriv, hτ_dzero ((r - 38 / 100) / (32 / 100)) (by linarith only [hr1])]
        linarith only [hdr0_lo]
      have hdγS_lo : 1040 / 77 ≤ deriv (rbgCoreGammaS τ) r := by
        rw [(hγS_hd r).deriv,
            hτ_zero ((r - 58 / 100) / (24 / 100)) (by linarith only [hr1]),
            hτ_dzero ((r - 58 / 100) / (24 / 100)) (by linarith only [hr1])]
        dsimp [ds_mid]
        have hp_rise := (hτ_plat ((r - 8 / 100) / (44 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2
        rw [hp_rise]
        have hr0_0 := (hr₀_bds r (by linarith only [hr0])).1
        nlinarith only [hr0_0, hdr0_lo]
      rw [hNR2, hNS2, hdNR, hdNS]
      have h_lin :
          (deriv (rbgCoreGammaR τ) r + 1 / 1024 * w₁ * -db₁) * (1 - b₁) -
            (deriv (rbgCoreGammaS τ) r + 1 / 1024 * w₁ * -db₁) * -b₁ =
          deriv (rbgCoreGammaR τ) r * (1 - b₁) + deriv (rbgCoreGammaS τ) r * b₁ -
            (1 / 1024 : ℝ) * w₁ * db₁ := by ring
      rw [h_lin]
      nlinarith only [hb₁_bds.1, hb₁_bds.2, hdb₁_bds.1, hdb₁_bds.2, hdγR_lo, hdγS_lo, hw0, hw1]
    have hI3_pos : ∀ r ∈ Set.Icc (9 / 50 : ℝ) (17 / 40),
        ∀ r₂ ∈ Set.Icc (9 / 50 : ℝ) (17 / 40),
        ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < J_val r₂ w₁ r := by
      intro r ⟨hr0, hr1⟩ r₂ ⟨hr2_0, hr2_1⟩ w₁ _
      dsimp [J_val]
      have hNR2 : rbgCoreNormalR τ r₂ = -1 := by
        unfold rbgCoreNormalR
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_zero ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_1]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_1])]; ring
      have hNS2 : rbgCoreNormalS τ r₂ = 0 := by
        unfold rbgCoreNormalS
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_zero ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_1]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_1])]; ring
      have hdNS : deriv (rbgCoreNormalS τ) r = 0 := by
        rw [(hNS_hd r).deriv,
            hτ_done ((r - 14 / 100) / (4 / 100)) (by linarith only [hr0]),
            hτ_dzero ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr1]),
            hτ_dzero ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr1])]; ring
      rw [hNR2, hNS2, hdNS, (hγS_hd r).deriv,
          hτ_zero ((r - 58 / 100) / (24 / 100)) (by linarith only [hr1]),
          hτ_dzero ((r - 58 / 100) / (24 / 100)) (by linarith only [hr1])]
      dsimp [ds_mid]
      have hp_rise := (hτ_plat ((r - 8 / 100) / (44 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2
      rw [hp_rise]
      have hr0_0 := (hr₀_bds r (by linarith only [hr0])).1
      have hdr0_0 := hdr₀_nonneg r (by linarith only [hr0])
      nlinarith only [hr0_0, hdr0_0]
    have hI4_pos : ∀ r ∈ Set.Icc (21 / 50 : ℝ) (93 / 200),
        ∀ r₂ ∈ Set.Icc (21 / 50 : ℝ) (93 / 200),
        ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < J_val r₂ w₁ r := by
      intro r ⟨hr0, hr1⟩ r₂ ⟨hr2_0, hr2_1⟩ w₁ ⟨hw0, hw1⟩
      dsimp [J_val]
      set b₂ := τ ((r₂ - 425 / 1000) / (35 / 1000)) with hb₂_def
      have hb₂_bds : 0 ≤ b₂ ∧ b₂ ≤ 1 := hb₂_def ▸ hτ_bds ((r₂ - 425 / 1000) / (35 / 1000))
      have hNR2 : rbgCoreNormalR τ r₂ = -1 + b₂ := by
        unfold rbgCoreNormalR
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_1])]; ring
      have hNS2 : rbgCoreNormalS τ r₂ = -b₂ := by
        unfold rbgCoreNormalS
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_1])]; ring
      set db₂ := deriv τ ((r - 425 / 1000) / (35 / 1000)) / (35 / 1000)
      have hdb₂_bds : 0 ≤ db₂ ∧ db₂ ≤ 1600 / 49 := by
        have h := hτ_dbds ((r - 425 / 1000) / (35 / 1000))
        dsimp [db₂]; constructor <;> linarith only [h.1, h.2]
      have hdNR : deriv (rbgCoreNormalR τ) r = db₂ := by
        rw [(hNR_hd r).deriv,
            hτ_done ((r - 14 / 100) / (4 / 100)) (by linarith only [hr0]),
            hτ_dzero ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr1])]; ring
      have hdNS : deriv (rbgCoreNormalS τ) r = -db₂ := by
        rw [(hNS_hd r).deriv,
            hτ_done ((r - 14 / 100) / (4 / 100)) (by linarith only [hr0]),
            hτ_dzero ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr1])]; ring
      have hdr0_eq : dr₀ r = 0 := by
        dsimp [dr₀]
        rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith only [hr0]),
            hτ_done ((r - 12 / 100) / (8 / 100)) (by linarith only [hr0])]; ring
      have hdγR_eq : deriv (rbgCoreGammaR τ) r = -5 / 28 := by
        rw [(hγR_hd r).deriv, hdr0_eq,
            (hτ_plat ((r - 38 / 100) / (32 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2]
        norm_num
      have hdγS_eq : deriv (rbgCoreGammaS τ) r = 1040 / 77 := by
        rw [(hγS_hd r).deriv,
            hτ_zero ((r - 58 / 100) / (24 / 100)) (by linarith only [hr1]),
            hτ_dzero ((r - 58 / 100) / (24 / 100)) (by linarith only [hr1])]
        dsimp [ds_mid]
        rw [hdr0_eq, (hτ_plat ((r - 8 / 100) / (44 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2]
        norm_num
      rw [hNR2, hNS2, hdNR, hdNS, hdγR_eq, hdγS_eq]
      have h_lin :
          (-5 / 28 + 1 / 1024 * w₁ * db₂) * -b₂ -
            (1040 / 77 + 1 / 1024 * w₁ * -db₂) * (-1 + b₂) =
          (5 / 28 : ℝ) * b₂ + (1040 / 77 : ℝ) * (1 - b₂) -
            (1 / 1024 : ℝ) * w₁ * db₂ := by ring
      rw [h_lin]
      nlinarith only [hb₂_bds.1, hb₂_bds.2, hdb₂_bds.1, hdb₂_bds.2, hw0, hw1]
    have hI5_pos : ∀ r ∈ Set.Icc (23 / 50 : ℝ) (123 / 200),
        ∀ r₂ ∈ Set.Icc (23 / 50 : ℝ) (123 / 200),
        ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < J_val r₂ w₁ r := by
      intro r ⟨hr0, hr1⟩ r₂ ⟨hr2_0, hr2_1⟩ w₁ _
      dsimp [J_val]
      have hNR2 : rbgCoreNormalR τ r₂ = 0 := by
        unfold rbgCoreNormalR
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_one ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_0]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_1])]; ring
      have hNS2 : rbgCoreNormalS τ r₂ = -1 := by
        unfold rbgCoreNormalS
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_one ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_0]),
            hτ_zero ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_1])]; ring
      have hdNR : deriv (rbgCoreNormalR τ) r = 0 := by
        rw [(hNR_hd r).deriv,
            hτ_done ((r - 14 / 100) / (4 / 100)) (by linarith only [hr0]),
            hτ_done ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr0]),
            hτ_dzero ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr1])]; ring
      have hdr0_eq : dr₀ r = 0 := by
        dsimp [dr₀]
        rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith only [hr0]),
            hτ_done ((r - 12 / 100) / (8 / 100)) (by linarith only [hr0])]; ring
      rw [hNR2, hNS2, hdNR, (hγR_hd r).deriv, hdr0_eq,
          (hτ_plat ((r - 38 / 100) / (32 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2]
      norm_num
    have hγS_tail_deriv : ∀ r : ℝ, 13 / 25 ≤ r →
        deriv (rbgCoreGammaS τ) r =
          -τ ((r - 58 / 100) / (24 / 100)) -
            (r - 2 / 5) * (deriv τ ((r - 58 / 100) / (24 / 100)) / (24 / 100)) := by
      intro r hr
      rw [(hγS_hd r).deriv]
      have hdr0_eq : dr₀ r = 0 := by
        dsimp [dr₀]
        rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith only [hr]),
            hτ_done ((r - 12 / 100) / (8 / 100)) (by linarith only [hr])]; ring
      have hsmid_eq : s_mid r = -7 / 5 := by
        dsimp [s_mid]
        rw [hr₀_eq_four_fifths r (by linarith only [hr]),
            hτ_one ((r - 8 / 100) / (44 / 100)) (by linarith only [hr])]; ring
      have hdsmid_eq : ds_mid r = 0 := by
        dsimp [ds_mid]
        rw [hdr0_eq, hτ_done ((r - 8 / 100) / (44 / 100)) (by linarith only [hr])]; ring
      rw [hsmid_eq, hdsmid_eq]; ring
    have hI6_pos : ∀ r ∈ Set.Icc (61 / 100 : ℝ) (33 / 50),
        ∀ r₂ ∈ Set.Icc (61 / 100 : ℝ) (33 / 50),
        ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < J_val r₂ w₁ r := by
      intro r ⟨hr0, hr1⟩ r₂ ⟨hr2_0, _⟩ w₁ ⟨hw0, hw1⟩
      dsimp [J_val]
      set b₃ := τ ((r₂ - 615 / 1000) / (4 / 100)) with hb₃_def
      have hb₃_bds : 0 ≤ b₃ ∧ b₃ ≤ 1 := hb₃_def ▸ hτ_bds ((r₂ - 615 / 1000) / (4 / 100))
      have hNR2 : rbgCoreNormalR τ r₂ = b₃ := by
        unfold rbgCoreNormalR
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_one ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_0])]; ring
      have hNS2 : rbgCoreNormalS τ r₂ = -1 + b₃ := by
        unfold rbgCoreNormalS
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0]),
            hτ_one ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_0])]; ring
      set db₃ := deriv τ ((r - 615 / 1000) / (4 / 100)) / (4 / 100)
      have hdb₃_bds : 0 ≤ db₃ ∧ db₃ ≤ 200 / 7 := by
        have h := hτ_dbds ((r - 615 / 1000) / (4 / 100))
        dsimp [db₃]; constructor <;> linarith only [h.1, h.2]
      have hdNR : deriv (rbgCoreNormalR τ) r = db₃ := by
        rw [(hNR_hd r).deriv,
            hτ_done ((r - 14 / 100) / (4 / 100)) (by linarith only [hr0]),
            hτ_done ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr0])]; ring
      have hdNS : deriv (rbgCoreNormalS τ) r = db₃ := by
        rw [(hNS_hd r).deriv,
            hτ_done ((r - 14 / 100) / (4 / 100)) (by linarith only [hr0]),
            hτ_done ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr0])]; ring
      have hdr0_eq : dr₀ r = 0 := by
        dsimp [dr₀]
        rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith only [hr0]),
            hτ_done ((r - 12 / 100) / (8 / 100)) (by linarith only [hr0])]; ring
      have hdγR_eq : deriv (rbgCoreGammaR τ) r = -5 / 28 := by
        rw [(hγR_hd r).deriv, hdr0_eq,
            (hτ_plat ((r - 38 / 100) / (32 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2]
        norm_num
      have hdγS_hi : deriv (rbgCoreGammaS τ) r ≤ -1 := by
        rw [hγS_tail_deriv r (by linarith only [hr0]),
            (hτ_plat ((r - 58 / 100) / (24 / 100)) ⟨by linarith only [hr0], by linarith only [hr1]⟩).2]
        have hs0 := (hτ_bds ((r - 58 / 100) / (24 / 100))).1
        linarith only [hr0, hs0]
      rw [hNR2, hNS2, hdNR, hdNS, hdγR_eq]
      have h_lin :
          (-5 / 28 + 1 / 1024 * w₁ * db₃) * (-1 + b₃) -
            (deriv (rbgCoreGammaS τ) r + 1 / 1024 * w₁ * db₃) * b₃ =
          (5 / 28 : ℝ) * (1 - b₃) + (-deriv (rbgCoreGammaS τ) r) * b₃ -
            (1 / 1024 : ℝ) * w₁ * db₃ := by ring
      rw [h_lin]
      nlinarith only [hb₃_bds.1, hb₃_bds.2, hdb₃_bds.1, hdb₃_bds.2, hdγS_hi, hw0, hw1]
    have hI7_pos : ∀ r ∈ Set.Ici (131 / 200 : ℝ),
        ∀ r₂ ∈ Set.Ici (131 / 200 : ℝ),
        ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < J_val r₂ w₁ r := by
      intro r hr0 r₂ hr2_0 w₁ _
      have hr0' : 131 / 200 ≤ r := hr0
      have hr2_0' : 131 / 200 ≤ r₂ := hr2_0
      dsimp [J_val]
      have hNR2 : rbgCoreNormalR τ r₂ = 1 := by
        unfold rbgCoreNormalR
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0']),
            hτ_one ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_0']),
            hτ_one ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_0'])]; ring
      have hNS2 : rbgCoreNormalS τ r₂ = 0 := by
        unfold rbgCoreNormalS
        rw [hτ_one ((r₂ - 14 / 100) / (4 / 100)) (by linarith only [hr2_0']),
            hτ_one ((r₂ - 425 / 1000) / (35 / 1000)) (by linarith only [hr2_0']),
            hτ_one ((r₂ - 615 / 1000) / (4 / 100)) (by linarith only [hr2_0'])]; ring
      have hdNS : deriv (rbgCoreNormalS τ) r = 0 := by
        rw [(hNS_hd r).deriv,
            hτ_done ((r - 14 / 100) / (4 / 100)) (by linarith only [hr0']),
            hτ_done ((r - 425 / 1000) / (35 / 1000)) (by linarith only [hr0']),
            hτ_done ((r - 615 / 1000) / (4 / 100)) (by linarith only [hr0'])]; ring
      rw [hNR2, hNS2, hdNS, hγS_tail_deriv r (by linarith only [hr0'])]
      by_cases hr79 : r ≤ 79 / 100
      · rw [(hτ_plat ((r - 58 / 100) / (24 / 100)) ⟨by linarith only [hr0'], by linarith only [hr79]⟩).2]
        have hs0 := (hτ_bds ((r - 58 / 100) / (24 / 100))).1
        linarith only [hr0', hs0]
      · have hs_lo : 13 / 14 ≤ τ ((r - 58 / 100) / (24 / 100)) := by
          have hm := hτ_mono (show (7 / 8 : ℝ) ≤ (r - 58 / 100) / (24 / 100) by linarith only [hr79])
          have hp := (hτ_plat (7 / 8) ⟨by norm_num, by norm_num⟩).1
          linarith only [hm, hp]
        have hdb := (hτ_dbds ((r - 58 / 100) / (24 / 100))).1
        have hdiv : 0 ≤ deriv τ ((r - 58 / 100) / (24 / 100)) / (24 / 100) := by linarith only [hdb]
        nlinarith only [hs_lo, hdiv, hr79]
    have hJac : ∀ r ∈ Set.Ico (3 / 50 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        0 < J_val r w₁ r := by
      intro r ⟨hr_lo, _⟩ w₁ hw₁
      by_cases h1 : r ≤ 7 / 50
      · exact hI1_pos r ⟨by linarith only [hr_lo], h1⟩ r ⟨by linarith only [hr_lo], h1⟩ w₁ hw₁
      · by_cases h2 : r ≤ 37 / 200
        · exact hI2_pos r ⟨by linarith only [h1], h2⟩ r ⟨by linarith only [h1], h2⟩ w₁ hw₁
        · by_cases h3 : r ≤ 17 / 40
          · exact hI3_pos r ⟨by linarith only [h2], h3⟩ r ⟨by linarith only [h2], h3⟩ w₁ hw₁
          · by_cases h4 : r ≤ 93 / 200
            · exact hI4_pos r ⟨by linarith only [h3], h4⟩ r ⟨by linarith only [h3], h4⟩ w₁ hw₁
            · by_cases h5 : r ≤ 123 / 200
              · exact hI5_pos r ⟨by linarith only [h4], h5⟩ r ⟨by linarith only [h4], h5⟩ w₁ hw₁
              · by_cases h6 : r ≤ 33 / 50
                · exact hI6_pos r ⟨by linarith only [h5], h6⟩ r ⟨by linarith only [h5], h6⟩ w₁ hw₁
                · exact hI7_pos r (show (131 / 200 : ℝ) ≤ r by linarith only [h6])
                    r (show (131 / 200 : ℝ) ≤ r by linarith only [h6]) w₁ hw₁
    have h_strict_Icc : ∀ (a b r₂ w₁ : ℝ),
        (∀ r ∈ Set.Icc a b, 0 < J_val r₂ w₁ r) →
        StrictMonoOn (H r₂ w₁) (Set.Icc a b) := by
      intro a b r₂ w₁ hpos
      have hH_diff : Differentiable ℝ (H r₂ w₁) := fun r => (hH_hd r₂ w₁ r).differentiableAt
      apply strictMonoOn_of_deriv_pos (convex_Icc a b)
      · exact hH_diff.continuous.continuousOn
      · intro r hr
        rw [interior_Icc] at hr
        rw [(hH_hd r₂ w₁ r).deriv]
        exact hpos r ⟨le_of_lt hr.1, le_of_lt hr.2⟩
    have h_strict_Ici : ∀ (a r₂ w₁ : ℝ),
        (∀ r ∈ Set.Ici a, 0 < J_val r₂ w₁ r) →
        StrictMonoOn (H r₂ w₁) (Set.Ici a) := by
      intro a r₂ w₁ hpos
      have hH_diff : Differentiable ℝ (H r₂ w₁) := fun r => (hH_hd r₂ w₁ r).differentiableAt
      apply strictMonoOn_of_deriv_pos (convex_Ici a)
      · exact hH_diff.continuous.continuousOn
      · intro r hr
        rw [interior_Ici] at hr
        have hr' : a < r := hr
        rw [(hH_hd r₂ w₁ r).deriv]
        exact hpos r (le_of_lt hr')
    have hH_cancel : ∀ r₁ w₁ r₂ w₂ : ℝ,
        R_in r₁ w₁ = R_in r₂ w₂ → S_in r₁ w₁ = S_in r₂ w₂ →
        H r₂ w₁ r₁ = H r₂ w₁ r₂ := by
      intro r₁ w₁ r₂ w₂ hR hS
      dsimp [H]
      rw [hR, hS]
      dsimp [R_in, S_in]
      ring
    have h_norm_l1 : ∀ r : ℝ, |rbgCoreNormalR τ r| + |rbgCoreNormalS τ r| = 1 := by
      intro r
      unfold rbgCoreNormalR rbgCoreNormalS
      by_cases h1 : r ≤ 425 / 1000
      · rw [hτ_zero ((r - 425 / 1000) / (35 / 1000)) (by linarith only [h1]),
            hτ_zero ((r - 615 / 1000) / (4 / 100)) (by linarith only [h1])]
        have hb1 := hτ_bds ((r - 14 / 100) / (4 / 100))
        rw [abs_of_nonpos (by linarith only [hb1.1]), abs_of_nonneg (by linarith only [hb1.2])]; ring
      · by_cases h2 : r ≤ 615 / 1000
        · rw [hτ_one ((r - 14 / 100) / (4 / 100)) (by linarith only [h1]),
              hτ_zero ((r - 615 / 1000) / (4 / 100)) (by linarith only [h2])]
          have hb2 := hτ_bds ((r - 425 / 1000) / (35 / 1000))
          rw [abs_of_nonpos (by linarith only [hb2.2]), abs_of_nonpos (by linarith only [hb2.1])]; ring
        · rw [hτ_one ((r - 14 / 100) / (4 / 100)) (by linarith only [h1]),
              hτ_one ((r - 425 / 1000) / (35 / 1000)) (by linarith only [h2])]
          have hb3 := hτ_bds ((r - 615 / 1000) / (4 / 100))
          rw [abs_of_nonneg (by linarith only [hb3.1]), abs_of_nonpos (by linarith only [hb3.2])]; ring
    have h_pert_R : ∀ (r w₁ : ℝ), w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        |R_in r w₁ - rbgCoreGammaR τ r| < 1 / 2048 := by
      intro r w₁ ⟨hw0, hw1⟩
      have hw_abs : |w₁| < 1 / 2 := abs_lt.mpr ⟨by linarith only [hw0], hw1⟩
      have hl1 := h_norm_l1 r
      have hNR_hi : |rbgCoreNormalR τ r| ≤ 1 := by linarith only [hl1, abs_nonneg (rbgCoreNormalS τ r)]
      have h_diff : R_in r w₁ - rbgCoreGammaR τ r = (1 / 1024 : ℝ) * w₁ * rbgCoreNormalR τ r := by
        dsimp [R_in]; ring
      rw [h_diff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024)]
      nlinarith only [hw_abs, hNR_hi, abs_nonneg w₁, abs_nonneg (rbgCoreNormalR τ r)]
    have h_pert_S : ∀ (r w₁ : ℝ), w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        |S_in r w₁ - rbgCoreGammaS τ r| < 1 / 2048 := by
      intro r w₁ ⟨hw0, hw1⟩
      have hw_abs : |w₁| < 1 / 2 := abs_lt.mpr ⟨by linarith only [hw0], hw1⟩
      have hl1 := h_norm_l1 r
      have hNS_hi : |rbgCoreNormalS τ r| ≤ 1 := by linarith only [hl1, abs_nonneg (rbgCoreNormalR τ r)]
      have h_diff : S_in r w₁ - rbgCoreGammaS τ r = (1 / 1024 : ℝ) * w₁ * rbgCoreNormalS τ r := by
        dsimp [S_in]; ring
      rw [h_diff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024)]
      nlinarith only [hw_abs, hNS_hi, abs_nonneg w₁, abs_nonneg (rbgCoreNormalS τ r)]
    have hr₀_diff : Differentiable ℝ r₀ := fun r => (hr₀_hd r).differentiableAt
    have hr₀_mono : MonotoneOn r₀ (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact hr₀_diff.continuous.continuousOn
      · exact fun r _ => (hr₀_diff r).differentiableWithinAt
      · intro r hr
        rw [interior_Ici] at hr
        have hr' : 0 < r := hr
        rw [(hr₀_hd r).deriv]
        exact hdr₀_nonneg r (le_of_lt hr')
    have hγR_mono : MonotoneOn (rbgCoreGammaR τ) (Set.Icc 0 (19 / 50)) := by
      intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
      unfold rbgCoreGammaR
      rw [hτ_zero ((a - 38 / 100) / (32 / 100)) (by linarith only [ha1]),
          hτ_zero ((b - 38 / 100) / (32 / 100)) (by linarith only [hb1])]
      have hm := hr₀_mono ha0 hb0 hab
      dsimp [r₀] at hm; linarith only [hm]
    have hγR_anti : AntitoneOn (rbgCoreGammaR τ) (Set.Ici (1 / 5)) := by
      intro a ha b _ hab
      have ha' : 1 / 5 ≤ a := ha
      unfold rbgCoreGammaR
      rw [hτ_one ((a - 12 / 100) / (8 / 100)) (by linarith only [ha']),
          hτ_one ((b - 12 / 100) / (8 / 100)) (by linarith only [ha', hab])]
      have hm := hτ_mono (show (a - 38 / 100) / (32 / 100) ≤ (b - 38 / 100) / (32 / 100) by linarith only [hab])
      linarith only [hm]
    have hγS_mono : MonotoneOn (rbgCoreGammaS τ) (Set.Icc 0 (29 / 50)) := by
      intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
      unfold rbgCoreGammaS
      rw [hτ_zero ((a - 58 / 100) / (24 / 100)) (by linarith only [ha1]),
          hτ_zero ((b - 58 / 100) / (24 / 100)) (by linarith only [hb1])]
      have hr_le : r₀ a ≤ r₀ b := hr₀_mono ha0 hb0 hab
      have hr_a0 : 0 ≤ r₀ a := (hr₀_bds a ha0).1
      have hr_sq : r₀ a ^ 2 ≤ r₀ b ^ 2 := by nlinarith only [hr_le, hr_a0]
      have hs_le := hτ_mono (show (a - 8 / 100) / (44 / 100) ≤ (b - 8 / 100) / (44 / 100) by linarith only [hab])
      change (1 - 0) * (-45 + 60 * r₀ a ^ 2 + (26 / 5) * τ ((a - 8 / 100) / (44 / 100))) +
          0 * (-1 - a) ≤
        (1 - 0) * (-45 + 60 * r₀ b ^ 2 + (26 / 5) * τ ((b - 8 / 100) / (44 / 100))) +
          0 * (-1 - b)
      linarith only [hr_sq, hs_le]
    have hγS_tail_eq : ∀ r : ℝ, 13 / 25 ≤ r →
        rbgCoreGammaS τ r = -7 / 5 - τ ((r - 58 / 100) / (24 / 100)) * (r - 2 / 5) := by
      intro r hr
      unfold rbgCoreGammaS
      rw [hτ_one ((r - 12 / 100) / (8 / 100)) (by linarith only [hr]),
          hτ_one ((r - 8 / 100) / (44 / 100)) (by linarith only [hr])]; ring
    have hγS_anti : AntitoneOn (rbgCoreGammaS τ) (Set.Ici (13 / 25)) := by
      intro a ha b hb hab
      have ha' : 13 / 25 ≤ a := ha
      have hb' : 13 / 25 ≤ b := hb
      rw [hγS_tail_eq a ha', hγS_tail_eq b hb']
      have hs_le := hτ_mono (show (a - 58 / 100) / (24 / 100) ≤ (b - 58 / 100) / (24 / 100) by linarith only [hab])
      have hsa0 := (hτ_bds ((a - 58 / 100) / (24 / 100))).1
      nlinarith only [ha', hab, hs_le, hsa0]
    have hc_R_135 : rbgCoreGammaR τ (27 / 200) = 101 / 175 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (3 / 16) ⟨by norm_num, by norm_num⟩).1
      have heq : ((27 / 200 : ℝ) - 12 / 100) / (8 / 100) = 3 / 16 := by norm_num
      rw [heq, hp, hτ_zero (((27 / 200 : ℝ) - 38 / 100) / (32 / 100)) (by norm_num)]; norm_num
    have hc_R_140 : rbgCoreGammaR τ (7 / 50) = 107 / 175 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (1 / 4) ⟨by norm_num, by norm_num⟩).1
      have heq : ((7 / 50 : ℝ) - 12 / 100) / (8 / 100) = 1 / 4 := by norm_num
      rw [heq, hp, hτ_zero (((7 / 50 : ℝ) - 38 / 100) / (32 / 100)) (by norm_num)]; norm_num
    have hc_S_140 : rbgCoreGammaS τ (7 / 50) = -1491032 / 67375 := by
      unfold rbgCoreGammaS
      have hp1 := (hτ_plat (1 / 4) ⟨by norm_num, by norm_num⟩).1
      have hp2 := (hτ_plat (3 / 22) ⟨by norm_num, by norm_num⟩).1
      have heq1 : ((7 / 50 : ℝ) - 12 / 100) / (8 / 100) = 1 / 4 := by norm_num
      have heq2 : ((7 / 50 : ℝ) - 8 / 100) / (44 / 100) = 3 / 22 := by norm_num
      rw [heq1, hp1, heq2, hp2, hτ_zero (((7 / 50 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
      norm_num
    have hc_R_180 : rbgCoreGammaR τ (9 / 50) = 137 / 175 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (3 / 4) ⟨by norm_num, by norm_num⟩).1
      have heq : ((9 / 50 : ℝ) - 12 / 100) / (8 / 100) = 3 / 4 := by norm_num
      rw [heq, hp, hτ_zero (((9 / 50 : ℝ) - 38 / 100) / (32 / 100)) (by norm_num)]; norm_num
    have hc_S_180 : rbgCoreGammaS τ (9 / 50) = -488392 / 67375 := by
      unfold rbgCoreGammaS
      have hp1 := (hτ_plat (3 / 4) ⟨by norm_num, by norm_num⟩).1
      have hp2 := (hτ_plat (5 / 22) ⟨by norm_num, by norm_num⟩).1
      have heq1 : ((9 / 50 : ℝ) - 12 / 100) / (8 / 100) = 3 / 4 := by norm_num
      have heq2 : ((9 / 50 : ℝ) - 8 / 100) / (44 / 100) = 5 / 22 := by norm_num
      rw [heq1, hp1, heq2, hp2, hτ_zero (((9 / 50 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
      norm_num
    have hc_S_185 : rbgCoreGammaS τ (37 / 200) = -429293 / 67375 := by
      unfold rbgCoreGammaS
      have hp1 := (hτ_plat (13 / 16) ⟨by norm_num, by norm_num⟩).1
      have hp2 := (hτ_plat (21 / 88) ⟨by norm_num, by norm_num⟩).1
      have heq1 : ((37 / 200 : ℝ) - 12 / 100) / (8 / 100) = 13 / 16 := by norm_num
      have heq2 : ((37 / 200 : ℝ) - 8 / 100) / (44 / 100) = 21 / 88 := by norm_num
      rw [heq1, hp1, heq2, hp2, hτ_zero (((37 / 200 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
      norm_num
    have hc_S_420 : rbgCoreGammaS τ (21 / 50) = -916 / 385 := by
      unfold rbgCoreGammaS
      have hp := (hτ_plat (17 / 22) ⟨by norm_num, by norm_num⟩).1
      have heq : ((21 / 50 : ℝ) - 8 / 100) / (44 / 100) = 17 / 22 := by norm_num
      rw [hτ_one (((21 / 50 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num),
          heq, hp, hτ_zero (((21 / 50 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]; norm_num
    have hc_R_425 : rbgCoreGammaR τ (17 / 40) = 891 / 1120 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (9 / 64) ⟨by norm_num, by norm_num⟩).1
      have heq : ((17 / 40 : ℝ) - 38 / 100) / (32 / 100) = 9 / 64 := by norm_num
      rw [hτ_one (((17 / 40 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num), heq, hp]; norm_num
    have hc_S_425 : rbgCoreGammaS τ (17 / 40) = -178 / 77 := by
      unfold rbgCoreGammaS
      have hp := (hτ_plat (69 / 88) ⟨by norm_num, by norm_num⟩).1
      have heq : ((17 / 40 : ℝ) - 8 / 100) / (44 / 100) = 69 / 88 := by norm_num
      rw [hτ_one (((17 / 40 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num),
          heq, hp, hτ_zero (((17 / 40 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]; norm_num
    have hc_S_460 : rbgCoreGammaS τ (23 / 50) = -708 / 385 := by
      unfold rbgCoreGammaS
      have hp := (hτ_plat (19 / 22) ⟨by norm_num, by norm_num⟩).1
      have heq : ((23 / 50 : ℝ) - 8 / 100) / (44 / 100) = 19 / 22 := by norm_num
      rw [hτ_one (((23 / 50 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num),
          heq, hp, hτ_zero (((23 / 50 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]; norm_num
    have hc_R_465 : rbgCoreGammaR τ (93 / 200) = 883 / 1120 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (17 / 64) ⟨by norm_num, by norm_num⟩).1
      have heq : ((93 / 200 : ℝ) - 38 / 100) / (32 / 100) = 17 / 64 := by norm_num
      rw [hτ_one (((93 / 200 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num), heq, hp]; norm_num
    have hc_S_465 : rbgCoreGammaS τ (93 / 200) = -62 / 35 := by
      unfold rbgCoreGammaS
      have hp := (hτ_plat (7 / 8) ⟨by norm_num, by norm_num⟩).1
      have heq : ((93 / 200 : ℝ) - 8 / 100) / (44 / 100) = 7 / 8 := by norm_num
      rw [hτ_one (((93 / 200 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num),
          heq, hp, hτ_zero (((93 / 200 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]; norm_num
    have hc_R_610 : rbgCoreGammaR τ (61 / 100) = 61 / 80 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (23 / 32) ⟨by norm_num, by norm_num⟩).1
      have heq : ((61 / 100 : ℝ) - 38 / 100) / (32 / 100) = 23 / 32 := by norm_num
      rw [hτ_one (((61 / 100 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num), heq, hp]; norm_num
    have hc_R_615 : rbgCoreGammaR τ (123 / 200) = 853 / 1120 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (47 / 64) ⟨by norm_num, by norm_num⟩).1
      have heq : ((123 / 200 : ℝ) - 38 / 100) / (32 / 100) = 47 / 64 := by norm_num
      rw [hτ_one (((123 / 200 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num), heq, hp]; norm_num
    have hc_S_655 : rbgCoreGammaS τ (131 / 200) = -1031 / 700 := by
      rw [hγS_tail_eq (131 / 200) (by norm_num)]
      have hp := (hτ_plat (5 / 16) ⟨by norm_num, by norm_num⟩).1
      have heq : ((131 / 200 : ℝ) - 58 / 100) / (24 / 100) = 5 / 16 := by norm_num
      rw [heq, hp]; norm_num
    have hc_R_660 : rbgCoreGammaR τ (33 / 50) = 211 / 280 := by
      unfold rbgCoreGammaR
      have hp := (hτ_plat (7 / 8) ⟨by norm_num, by norm_num⟩).1
      have heq : ((33 / 50 : ℝ) - 38 / 100) / (32 / 100) = 7 / 8 := by norm_num
      rw [hτ_one (((33 / 50 : ℝ) - 12 / 100) / (8 / 100)) (by norm_num), heq, hp]; norm_num
    have hc_S_660 : rbgCoreGammaS τ (33 / 50) = -3109 / 2100 := by
      rw [hγS_tail_eq (33 / 50) (by norm_num)]
      have hp := (hτ_plat (1 / 3) ⟨by norm_num, by norm_num⟩).1
      have heq : ((33 / 50 : ℝ) - 58 / 100) / (24 / 100) = 1 / 3 := by norm_num
      rw [heq, hp]; norm_num
    have hc_S_200 : rbgCoreGammaS τ 2 = -3 := by
      rw [hγS_tail_eq 2 (by norm_num), hτ_one (((2 : ℝ) - 58 / 100) / (24 / 100)) (by norm_num)]
      norm_num
    have hS_ge_after_185 : ∀ r : ℝ, 37 / 200 ≤ r → r < 2 → -429293 / 67375 ≤ rbgCoreGammaS τ r := by
      intro r hr_lo hr_hi
      by_cases hr58 : r ≤ 29 / 50
      · rw [← hc_S_185]
        exact hγS_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hr_lo], hr58⟩ hr_lo
      · have h3 : -3 ≤ rbgCoreGammaS τ r := by
          rw [← hc_S_200]
          exact hγS_anti (show (13 / 25 : ℝ) ≤ r by linarith only [hr58]) (by norm_num) (by linarith only [hr_hi])
        linarith only [h3]
    have hS_ge_after_425 : ∀ r : ℝ, 17 / 40 ≤ r → r < 2 → -3 ≤ rbgCoreGammaS τ r := by
      intro r hr_lo hr_hi
      by_cases hr58 : r ≤ 29 / 50
      · have h : -178 / 77 ≤ rbgCoreGammaS τ r := by
          rw [← hc_S_425]
          exact hγS_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hr_lo], hr58⟩ hr_lo
        linarith only [h]
      · rw [← hc_S_200]
        exact hγS_anti (show (13 / 25 : ℝ) ≤ r by linarith only [hr58]) (by norm_num) (by linarith only [hr_hi])
    have hS_ge_465_660 : ∀ r : ℝ, 93 / 200 ≤ r → r ≤ 33 / 50 → -62 / 35 ≤ rbgCoreGammaS τ r := by
      intro r hr_lo hr_hi
      by_cases hr58 : r ≤ 29 / 50
      · rw [← hc_S_465]
        exact hγS_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hr_lo], hr58⟩ hr_lo
      · have h : -3109 / 2100 ≤ rbgCoreGammaS τ r := by
          rw [← hc_S_660]
          exact hγS_anti (show (13 / 25 : ℝ) ≤ r by linarith only [hr58]) (by norm_num) hr_hi
        linarith only [h]
    have hR_ge_180_425 : ∀ r : ℝ, 9 / 50 ≤ r → r ≤ 17 / 40 → 137 / 175 ≤ rbgCoreGammaR τ r := by
      intro r hr_lo hr_hi
      by_cases hr20 : r ≤ 1 / 5
      · rw [← hc_R_180]
        exact hγR_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hr_lo], by linarith only [hr20]⟩ hr_lo
      · have h : 891 / 1120 ≤ rbgCoreGammaR τ r := by
          rw [← hc_R_425]
          exact hγR_anti (show (1 / 5 : ℝ) ≤ r by linarith only [hr20]) (by norm_num) hr_hi
        linarith only [h]
    have h_neq_of_lt : ∀ r₁ w₁ r₂ w₂ : ℝ,
        r₁ ∈ Set.Ico (0 : ℝ) 2 → w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        r₂ ∈ Set.Ico (0 : ℝ) 2 → w₂ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        r₁ < r₂ →
        R_in r₁ w₁ = R_in r₂ w₂ → S_in r₁ w₁ = S_in r₂ w₂ → False := by
      intro r₁ w₁ r₂ w₂ ⟨hr₁0, _⟩ hw₁ ⟨hr₂0, hr₂2⟩ hw₂ hlt hReq hSeq
      have hH_eq := hH_cancel r₁ w₁ r₂ w₂ hReq hSeq
      have hpR1 := abs_lt.mp (h_pert_R r₁ w₁ hw₁)
      have hpR2 := abs_lt.mp (h_pert_R r₂ w₂ hw₂)
      have hpS1 := abs_lt.mp (h_pert_S r₁ w₁ hw₁)
      have hpS2 := abs_lt.mp (h_pert_S r₂ w₂ hw₂)
      by_cases c1 : r₁ ≤ 7 / 50
      · by_cases d1 : r₂ ≤ 7 / 50
        · have hltH := (h_strict_Icc 0 (7 / 50) r₂ w₁
            (fun r hr => hI1_pos r hr r₂ ⟨hr₂0, d1⟩ w₁ hw₁)) ⟨hr₁0, c1⟩ ⟨hr₂0, d1⟩ hlt
          linarith only [hH_eq, hltH]
        · by_cases d2 : r₂ ≤ 37 / 200
          · by_cases c1b : 27 / 200 ≤ r₁
            · have hltH := (h_strict_Icc (27 / 200) (37 / 200) r₂ w₁
                (fun r hr => hI2_pos r hr r₂ ⟨by linarith only [d1], d2⟩ w₁ hw₁))
                ⟨c1b, by linarith only [c1]⟩ ⟨by linarith only [d1], d2⟩ hlt
              linarith only [hH_eq, hltH]
            · have hR1 : rbgCoreGammaR τ r₁ ≤ 101 / 175 := by
                rw [← hc_R_135]
                exact hγR_mono ⟨hr₁0, by linarith only [c1b]⟩ ⟨by norm_num, by norm_num⟩ (by linarith only [c1b])
              have hR2 : 107 / 175 ≤ rbgCoreGammaR τ r₂ := by
                rw [← hc_R_140]
                exact hγR_mono ⟨by norm_num, by norm_num⟩ ⟨hr₂0, by linarith only [d2]⟩ (by linarith only [d1])
              linarith only [hReq, hpR1.2, hpR2.1, hR1, hR2]
          · have hS1 : rbgCoreGammaS τ r₁ ≤ -1491032 / 67375 := by
              rw [← hc_S_140]
              exact hγS_mono ⟨hr₁0, by linarith only [c1]⟩ ⟨by norm_num, by norm_num⟩ c1
            have hS2 := hS_ge_after_185 r₂ (by linarith only [d2]) hr₂2
            linarith only [hSeq, hpS1.2, hpS2.1, hS1, hS2]
      · by_cases c2 : r₁ ≤ 17 / 40
        · by_cases d2 : r₂ ≤ 37 / 200
          · have hltH := (h_strict_Icc (27 / 200) (37 / 200) r₂ w₁
              (fun r hr => hI2_pos r hr r₂ ⟨by linarith only [c1, hlt], d2⟩ w₁ hw₁))
              ⟨by linarith only [c1], by linarith only [hlt, d2]⟩ ⟨by linarith only [c1, hlt], d2⟩ hlt
            linarith only [hH_eq, hltH]
          · by_cases c2a : r₁ ≤ 9 / 50
            · have hS1 : rbgCoreGammaS τ r₁ ≤ -488392 / 67375 := by
                rw [← hc_S_180]
                exact hγS_mono ⟨hr₁0, by linarith only [c2a]⟩ ⟨by norm_num, by norm_num⟩ c2a
              have hS2 := hS_ge_after_185 r₂ (by linarith only [d2]) hr₂2
              linarith only [hSeq, hpS1.2, hpS2.1, hS1, hS2]
            · by_cases d3 : r₂ ≤ 17 / 40
              · have hltH := (h_strict_Icc (9 / 50) (17 / 40) r₂ w₁
                  (fun r hr => hI3_pos r hr r₂ ⟨by linarith only [c2a, hlt], d3⟩ w₁ hw₁))
                  ⟨by linarith only [c2a], c2⟩ ⟨by linarith only [c2a, hlt], d3⟩ hlt
                linarith only [hH_eq, hltH]
              · by_cases d4 : r₂ ≤ 93 / 200
                · by_cases c2b : 21 / 50 ≤ r₁
                  · have hltH := (h_strict_Icc (21 / 50) (93 / 200) r₂ w₁
                      (fun r hr => hI4_pos r hr r₂ ⟨by linarith only [d3], d4⟩ w₁ hw₁))
                      ⟨c2b, by linarith only [c2]⟩ ⟨by linarith only [d3], d4⟩ hlt
                    linarith only [hH_eq, hltH]
                  · have hS1 : rbgCoreGammaS τ r₁ ≤ -916 / 385 := by
                      rw [← hc_S_420]
                      exact hγS_mono ⟨hr₁0, by linarith only [c2b]⟩ ⟨by norm_num, by norm_num⟩ (by linarith only [c2b])
                    have hS2 : -178 / 77 ≤ rbgCoreGammaS τ r₂ := by
                      rw [← hc_S_425]
                      exact hγS_mono ⟨by norm_num, by norm_num⟩ ⟨hr₂0, by linarith only [d4]⟩ (by linarith only [d3])
                    linarith only [hSeq, hpS1.2, hpS2.1, hS1, hS2]
                · by_cases d6 : r₂ ≤ 33 / 50
                  · have hS1 : rbgCoreGammaS τ r₁ ≤ -178 / 77 := by
                      rw [← hc_S_425]
                      exact hγS_mono ⟨hr₁0, by linarith only [c2]⟩ ⟨by norm_num, by norm_num⟩ c2
                    have hS2 := hS_ge_465_660 r₂ (by linarith only [d4]) d6
                    linarith only [hSeq, hpS1.2, hpS2.1, hS1, hS2]
                  · have hR1 := hR_ge_180_425 r₁ (by linarith only [c2a]) c2
                    have hR2 : rbgCoreGammaR τ r₂ ≤ 211 / 280 := by
                      rw [← hc_R_660]
                      exact hγR_anti (by norm_num) (show (1 / 5 : ℝ) ≤ r₂ by linarith only [d6]) (by linarith only [d6])
                    linarith only [hReq, hpR1.1, hpR2.2, hR1, hR2]
        · by_cases c3 : r₁ ≤ 93 / 200
          · by_cases d4 : r₂ ≤ 93 / 200
            · have hltH := (h_strict_Icc (21 / 50) (93 / 200) r₂ w₁
                (fun r hr => hI4_pos r hr r₂ ⟨by linarith only [c2, hlt], d4⟩ w₁ hw₁))
                ⟨by linarith only [c2], c3⟩ ⟨by linarith only [c2, hlt], d4⟩ hlt
              linarith only [hH_eq, hltH]
            · by_cases d5 : r₂ ≤ 123 / 200
              · by_cases c3b : 23 / 50 ≤ r₁
                · have hltH := (h_strict_Icc (23 / 50) (123 / 200) r₂ w₁
                    (fun r hr => hI5_pos r hr r₂ ⟨by linarith only [d4], d5⟩ w₁ hw₁))
                    ⟨c3b, by linarith only [c3]⟩ ⟨by linarith only [d4], d5⟩ hlt
                  linarith only [hH_eq, hltH]
                · have hS1 : rbgCoreGammaS τ r₁ ≤ -708 / 385 := by
                    rw [← hc_S_460]
                    exact hγS_mono ⟨hr₁0, by linarith only [c3b]⟩ ⟨by norm_num, by norm_num⟩ (by linarith only [c3b])
                  have hS2 := hS_ge_465_660 r₂ (by linarith only [d4]) (by linarith only [d5])
                  linarith only [hSeq, hpS1.2, hpS2.1, hS1, hS2]
              · have hR1 : 883 / 1120 ≤ rbgCoreGammaR τ r₁ := by
                  rw [← hc_R_465]
                  exact hγR_anti (show (1 / 5 : ℝ) ≤ r₁ by linarith only [c2]) (by norm_num) c3
                have hR2 : rbgCoreGammaR τ r₂ ≤ 853 / 1120 := by
                  rw [← hc_R_615]
                  exact hγR_anti (by norm_num) (show (1 / 5 : ℝ) ≤ r₂ by linarith only [d5]) (by linarith only [d5])
                linarith only [hReq, hpR1.1, hpR2.2, hR1, hR2]
          · by_cases d5 : r₂ ≤ 123 / 200
            · have hltH := (h_strict_Icc (23 / 50) (123 / 200) r₂ w₁
                (fun r hr => hI5_pos r hr r₂ ⟨by linarith only [c3, hlt], d5⟩ w₁ hw₁))
                ⟨by linarith only [c3], by linarith only [hlt, d5]⟩ ⟨by linarith only [c3, hlt], d5⟩ hlt
              linarith only [hH_eq, hltH]
            · by_cases d6 : r₂ ≤ 33 / 50
              · by_cases c4 : 61 / 100 ≤ r₁
                · have hltH := (h_strict_Icc (61 / 100) (33 / 50) r₂ w₁
                    (fun r hr => hI6_pos r hr r₂ ⟨by linarith only [d5], d6⟩ w₁ hw₁))
                    ⟨c4, by linarith only [hlt, d6]⟩ ⟨by linarith only [d5], d6⟩ hlt
                  linarith only [hH_eq, hltH]
                · have hNR1 : rbgCoreNormalR τ r₁ = 0 := by
                    unfold rbgCoreNormalR
                    rw [hτ_one ((r₁ - 14 / 100) / (4 / 100)) (by linarith only [c3]),
                        hτ_one ((r₁ - 425 / 1000) / (35 / 1000)) (by linarith only [c3]),
                        hτ_zero ((r₁ - 615 / 1000) / (4 / 100)) (by linarith only [c4])]; ring
                  have hRin1_eq : R_in r₁ w₁ = rbgCoreGammaR τ r₁ := by
                    dsimp [R_in]; rw [hNR1, mul_zero, add_zero]
                  have hR1 : 61 / 80 ≤ rbgCoreGammaR τ r₁ := by
                    rw [← hc_R_610]
                    exact hγR_anti (show (1 / 5 : ℝ) ≤ r₁ by linarith only [c3]) (by norm_num) (by linarith only [c4])
                  have hR2 : rbgCoreGammaR τ r₂ ≤ 853 / 1120 := by
                    rw [← hc_R_615]
                    exact hγR_anti (by norm_num) (show (1 / 5 : ℝ) ≤ r₂ by linarith only [d5]) (by linarith only [d5])
                  linarith only [hReq, hRin1_eq, hpR2.2, hR1, hR2]
              · by_cases c5 : 131 / 200 ≤ r₁
                · have hltH := (h_strict_Ici (131 / 200) r₂ w₁
                    (fun r hr => hI7_pos r hr r₂ (show (131 / 200 : ℝ) ≤ r₂ by linarith only [d6]) w₁ hw₁))
                    c5 (show (131 / 200 : ℝ) ≤ r₂ by linarith only [d6]) hlt
                  linarith only [hH_eq, hltH]
                · by_cases c4 : r₁ ≤ 61 / 100
                  · have hR1 : 61 / 80 ≤ rbgCoreGammaR τ r₁ := by
                      rw [← hc_R_610]
                      exact hγR_anti (show (1 / 5 : ℝ) ≤ r₁ by linarith only [c3]) (by norm_num) c4
                    have hR2 : rbgCoreGammaR τ r₂ ≤ 211 / 280 := by
                      rw [← hc_R_660]
                      exact hγR_anti (by norm_num) (show (1 / 5 : ℝ) ≤ r₂ by linarith only [d6]) (by linarith only [d6])
                    linarith only [hReq, hpR1.1, hpR2.2, hR1, hR2]
                  · have hS1 : -1031 / 700 ≤ rbgCoreGammaS τ r₁ := by
                      rw [← hc_S_655]
                      exact hγS_anti (show (13 / 25 : ℝ) ≤ r₁ by linarith only [c4]) (by norm_num) (by linarith only [c5])
                    have hS2 : rbgCoreGammaS τ r₂ ≤ -3109 / 2100 := by
                      rw [← hc_S_660]
                      exact hγS_anti (by norm_num) (show (13 / 25 : ℝ) ≤ r₂ by linarith only [d6]) (by linarith only [d6])
                    linarith only [hSeq, hpS1.1, hpS2.2, hS1, hS2]
    refine ⟨hJac, ?_⟩
    rintro ⟨r₁, w₁⟩ ⟨hr₁, hw₁⟩ ⟨r₂, w₂⟩ ⟨hr₂, hw₂⟩ heq
    have hReq : R_in r₁ w₁ = R_in r₂ w₂ := congrArg Prod.fst heq
    have hSeq : S_in r₁ w₁ = S_in r₂ w₂ := congrArg Prod.snd heq
    have hr_eq : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with hlt | heq_r | hgt
      · exact False.elim (h_neq_of_lt r₁ w₁ r₂ w₂ hr₁ hw₁ hr₂ hw₂ hlt hReq hSeq)
      · exact heq_r
      · exact False.elim (h_neq_of_lt r₂ w₂ r₁ w₁ hr₂ hw₂ hr₁ hw₁ hgt hReq.symm hSeq.symm)
    subst hr_eq
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hdR : (1 / 1024 : ℝ) * (w₁ - w₂) * rbgCoreNormalR τ r₁ = 0 := by
        dsimp [R_in] at hReq; linarith only [hReq]
      have hdS : (1 / 1024 : ℝ) * (w₁ - w₂) * rbgCoreNormalS τ r₁ = 0 := by
        dsimp [S_in] at hSeq; linarith only [hSeq]
      have h_nz : (1 / 1024 : ℝ) * (w₁ - w₂) ≠ 0 :=
        mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
      have hNR0 : rbgCoreNormalR τ r₁ = 0 := (mul_eq_zero.mp hdR).resolve_left h_nz
      have hNS0 : rbgCoreNormalS τ r₁ = 0 := (mul_eq_zero.mp hdS).resolve_left h_nz
      have hl1 := h_norm_l1 r₁
      rw [hNR0, hNS0, abs_zero, add_zero] at hl1
      norm_num at hl1
    exact Prod.ext rfl hw_eq

  
  have hStep4 : ∀ (γ_R γ_S N_R N_S : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ_R →
      ContDiff ℝ (⊤ : ℕ∞) γ_S →
      ContDiff ℝ (⊤ : ℕ∞) N_R →
      ContDiff ℝ (⊤ : ℕ∞) N_S →
      (∀ r : ℝ, 0 ≤ r → r < 2 / 25 →
        γ_R r = 4 * r ∧ γ_S r = -45 + 960 * r ^ 2 ∧ N_R r = 0 ∧ N_S r = 1) →
      (∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        0 < γ_R r + (1 / 1024 : ℝ) * w₁ * N_R r) →
      (∀ r ∈ Set.Ico (3 / 50 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        0 < (deriv γ_R r + (1 / 1024 : ℝ) * w₁ * deriv N_R r) * N_S r -
            (deriv γ_S r + (1 / 1024 : ℝ) * w₁ * deriv N_S r) * N_R r) →
      Set.InjOn
        (fun q : ℝ × ℝ =>
          (γ_R q.1 + (1 / 1024 : ℝ) * q.2 * N_R q.1,
           γ_S q.1 + (1 / 1024 : ℝ) * q.2 * N_S q.1))
        (Set.prod (Set.Ico (0 : ℝ) 2) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) →
      (let Φ := rbgCoreAxisymLift γ_R γ_S N_R N_S
       (ContDiffOn ℝ (⊤ : ℕ∞) Φ handle2 ∧
        Set.InjOn Φ handle2 ∧
        ∀ p ∈ handle2, DifferentiableAt ℝ Φ p ∧ Function.Bijective (fderiv ℝ Φ p)) ∧
       (∀ p ∈ handle2,
         let r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
         ((Φ p).1 0) ^ 2 + ((Φ p).1 1) ^ 2 = (γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r) ^ 2 ∧
         (Φ p).1 2 = -(1 / 1024 : ℝ) * p.2.2 ∧
         (Φ p).2 = γ_S r + (1 / 1024 : ℝ) * p.2.1 * N_S r) ∧
       (∀ θ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
         Φ ((r * Real.cos θ, r * Real.sin θ), w) =
           (BraidClosure.mkR3
              ((γ_R r + (1 / 1024 : ℝ) * w.1 * N_R r) * Real.cos θ)
              ((γ_R r + (1 / 1024 : ℝ) * w.1 * N_R r) * Real.sin θ)
              (-(1 / 1024 : ℝ) * w.2),
            γ_S r + (1 / 1024 : ℝ) * w.1 * N_S r))) := by
    intro γ_R γ_S N_R N_S hγR_sm hγS_sm hNR_sm hNS_sm hCore hPos hJac hInj2D
    dsimp only
    set Φ := rbgCoreAxisymLift γ_R γ_S N_R N_S with hΦ_def
    let coordCLM : ((ℝ × ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi fun i : Fin 3 =>
        if i.val = 0 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
        else if i.val = 1 then (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
        else ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    let mkR3CLM : ((ℝ × ℝ) × ℝ) →L[ℝ] R3 :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp coordCLM
    have hmk_clm : ∀ x y z : ℝ, BraidClosure.mkR3 x y z = mkR3CLM ((x, y), z) := by
      intro x y z; ext i; fin_cases i <;> rfl
    have hmk_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hmk_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hmk_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hmk_ext : ∀ v : R3, BraidClosure.mkR3 (v 0) (v 1) (v 2) = v := by
      intro v; ext i; fin_cases i <;> rfl
    let q_sq : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => p.1.1 ^ 2 + p.1.2 ^ 2
    have hq_sm : ContDiff ℝ (⊤ : ℕ∞) q_sq :=
      ((contDiff_fst.comp contDiff_fst).pow 2).add ((contDiff_snd.comp contDiff_fst).pow 2)
    let U_core : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | q_sq p < (2 / 25 : ℝ) ^ 2}
    let U_ext : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | (1 / 25 : ℝ) ^ 2 < q_sq p}
    have hU_core_open : IsOpen U_core := isOpen_lt hq_sm.continuous continuous_const
    have hU_ext_open : IsOpen U_ext := isOpen_lt continuous_const hq_sm.continuous
    let Φ_poly : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
      (mkR3CLM ((4 * p.1.1, 4 * p.1.2), -(1 / 1024 : ℝ) * p.2.2),
       -45 + 960 * q_sq p + (1 / 1024 : ℝ) * p.2.1)
    let Φ_rad : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
      let r := Real.sqrt (q_sq p)
      let R_val := γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r
      let S_val := γ_S r + (1 / 1024 : ℝ) * p.2.1 * N_S r
      (mkR3CLM (((R_val * r⁻¹) * p.1.1, (R_val * r⁻¹) * p.1.2), -(1 / 1024 : ℝ) * p.2.2),
       S_val)
    have h_ann_agree : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
        0 < q_sq p → q_sq p < (2 / 25 : ℝ) ^ 2 → Φ_rad p = Φ_poly p := by
      intro p hq_pos hq_lt
      dsimp [Φ_rad, Φ_poly]
      set r := Real.sqrt (q_sq p)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_lt : r < 2 / 25 := (Real.sqrt_lt' (by norm_num)).mpr hq_lt
      have hr_sq : r ^ 2 = q_sq p := Real.sq_sqrt (le_of_lt hq_pos)
      obtain ⟨hCR, hCS, hCNR, hCNS⟩ := hCore r (le_of_lt hr_pos) hr_lt
      rw [hCR, hCS, hCNR, hCNS, hr_sq]
      have h4 : (4 * r + 1 / 1024 * p.2.1 * 0) * r⁻¹ = 4 := by
        field_simp [hr_ne]; ring
      rw [h4]
      congr 1
      ring
    have h_eq_core : ∀ p ∈ U_core, Φ p = Φ_poly p := by
      intro p hp
      have hp_lt : q_sq p < (2 / 25 : ℝ) ^ 2 := hp
      rw [hΦ_def]
      unfold rbgCoreAxisymLift
      split_ifs with hc
      · dsimp [Φ_poly, q_sq]
        rw [hmk_clm]
      · have h_rad_eq : (BraidClosure.mkR3
              (((γ_R (Real.sqrt (q_sq p)) + (1 / 1024 : ℝ) * p.2.1 * N_R (Real.sqrt (q_sq p))) /
                Real.sqrt (q_sq p)) * p.1.1)
              (((γ_R (Real.sqrt (q_sq p)) + (1 / 1024 : ℝ) * p.2.1 * N_R (Real.sqrt (q_sq p))) /
                Real.sqrt (q_sq p)) * p.1.2)
              (-(1 / 1024 : ℝ) * p.2.2),
            γ_S (Real.sqrt (q_sq p)) + (1 / 1024 : ℝ) * p.2.1 * N_S (Real.sqrt (q_sq p))) = Φ_rad p := by
          dsimp [Φ_rad]
          rw [hmk_clm, div_eq_mul_inv]
        change (BraidClosure.mkR3
              (((γ_R (Real.sqrt (q_sq p)) + (1 / 1024 : ℝ) * p.2.1 * N_R (Real.sqrt (q_sq p))) /
                Real.sqrt (q_sq p)) * p.1.1)
              (((γ_R (Real.sqrt (q_sq p)) + (1 / 1024 : ℝ) * p.2.1 * N_R (Real.sqrt (q_sq p))) /
                Real.sqrt (q_sq p)) * p.1.2)
              (-(1 / 1024 : ℝ) * p.2.2),
            γ_S (Real.sqrt (q_sq p)) + (1 / 1024 : ℝ) * p.2.1 * N_S (Real.sqrt (q_sq p))) = Φ_poly p
        rw [h_rad_eq]
        exact h_ann_agree p (by dsimp [q_sq]; linarith only [hc]) hp_lt
    have h_eq_ext : ∀ p ∈ U_ext, Φ p = Φ_rad p := by
      intro p hp
      have hp_gt : (1 / 25 : ℝ) ^ 2 < q_sq p := hp
      rw [hΦ_def]
      unfold rbgCoreAxisymLift
      split_ifs with hc
      · have h_poly_eq : (BraidClosure.mkR3 (4 * p.1.1) (4 * p.1.2) (-(1 / 1024 : ℝ) * p.2.2),
            -45 + 960 * (p.1.1 ^ 2 + p.1.2 ^ 2) + (1 / 1024 : ℝ) * p.2.1) = Φ_poly p := by
          dsimp [Φ_poly, q_sq]
          rw [hmk_clm]
        rw [h_poly_eq]
        exact (h_ann_agree p (by linarith only [hp_gt]) (by dsimp [q_sq]; linarith only [hc])).symm
      · dsimp [Φ_rad, q_sq]
        rw [hmk_clm, div_eq_mul_inv]
    have hΦ_poly_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_poly := by
      have c11 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => 4 * p.1.1) :=
        contDiff_const.mul (contDiff_fst.comp contDiff_fst)
      have c12 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => 4 * p.1.2) :=
        contDiff_const.mul (contDiff_snd.comp contDiff_fst)
      have c22 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => -(1 / 1024 : ℝ) * p.2.2) :=
        contDiff_const.mul (contDiff_snd.comp contDiff_snd)
      have c21 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (1 / 1024 : ℝ) * p.2.1) :=
        contDiff_const.mul (contDiff_fst.comp contDiff_snd)
      have c_fst : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) => mkR3CLM ((4 * p.1.1, 4 * p.1.2), -(1 / 1024 : ℝ) * p.2.2)) :=
        mkR3CLM.contDiff.comp ((c11.prodMk c12).prodMk c22)
      have c_snd : ContDiff ℝ (⊤ : ℕ∞) (fun p => -45 + 960 * q_sq p + (1 / 1024 : ℝ) * p.2.1) :=
        (contDiff_const.add (contDiff_const.mul hq_sm)).add c21
      exact c_fst.prodMk c_snd
    have hΦ_rad_cd : ∀ p ∈ U_ext, ContDiffAt ℝ (⊤ : ℕ∞) Φ_rad p := by
      intro p hp
      have hp_gt : (1 / 25 : ℝ) ^ 2 < q_sq p := hp
      have hq_pos : 0 < q_sq p := by linarith only [hp_gt]
      have hr_pos : 0 < Real.sqrt (q_sq p) := Real.sqrt_pos.mpr hq_pos
      have hr_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => Real.sqrt (q_sq u)) p :=
        hq_sm.contDiffAt.sqrt (ne_of_gt hq_pos)
      have hr_inv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (Real.sqrt (q_sq u))⁻¹) p :=
        hr_cd.inv (ne_of_gt hr_pos)
      have c11 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.1) p :=
        (contDiff_fst.comp contDiff_fst).contDiffAt
      have c12 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.2) p :=
        (contDiff_snd.comp contDiff_fst).contDiffAt
      have c21 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.2.1) p :=
        (contDiff_fst.comp contDiff_snd).contDiffAt
      have c22 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => -(1 / 1024 : ℝ) * u.2.2) p :=
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffAt
      have hR_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun u => γ_R (Real.sqrt (q_sq u)) + (1 / 1024 : ℝ) * u.2.1 * N_R (Real.sqrt (q_sq u))) p :=
        (hγR_sm.contDiffAt.comp p hr_cd).add
          ((contDiffAt_const.mul c21).mul (hNR_sm.contDiffAt.comp p hr_cd))
      have hS_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun u => γ_S (Real.sqrt (q_sq u)) + (1 / 1024 : ℝ) * u.2.1 * N_S (Real.sqrt (q_sq u))) p :=
        (hγS_sm.contDiffAt.comp p hr_cd).add
          ((contDiffAt_const.mul c21).mul (hNS_sm.contDiffAt.comp p hr_cd))
      have hQ_cd := hR_cd.mul hr_inv_cd
      have h_tup := (((hQ_cd.mul c11).prodMk (hQ_cd.mul c12)).prodMk c22)
      exact (mkR3CLM.contDiff.contDiffAt.comp p h_tup).prodMk hS_cd
    have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : q_sq p < (2 / 25 : ℝ) ^ 2
      · exact hΦ_poly_sm.contDiffAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU_core_open.mem_nhds hp) h_eq_core)
      · have hp_ext : p ∈ U_ext := show (1 / 25 : ℝ) ^ 2 < q_sq p by linarith only [hp]
        exact (hΦ_rad_cd p hp_ext).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU_ext_open.mem_nhds hp_ext) h_eq_ext)
    have hEval_full : ∀ p ∈ handle2,
        let r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
        let R_val := γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r
        ((Φ p).1 0) ^ 2 + ((Φ p).1 1) ^ 2 = R_val ^ 2 ∧
        (Φ p).1 2 = -(1 / 1024 : ℝ) * p.2.2 ∧
        (Φ p).2 = γ_S r + (1 / 1024 : ℝ) * p.2.1 * N_S r ∧
        (0 < r → (Φ p).1 0 = (R_val / r) * p.1.1 ∧ (Φ p).1 1 = (R_val / r) * p.1.2) := by
      intro p _
      dsimp only
      set r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 := Real.sq_sqrt (by positivity)
      rw [hΦ_def]
      unfold rbgCoreAxisymLift
      split_ifs with hc
      · have hr_lt : r < 2 / 25 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hc])
        obtain ⟨hCR, hCS, hCNR, hCNS⟩ := hCore r hr0 hr_lt
        rw [hmk_0, hmk_1, hmk_2, hCR, hCS, hCNR, hCNS]
        refine ⟨by nlinarith only [hr_sq], rfl, by nlinarith only [hr_sq], fun hr_pos => ?_⟩
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        exact ⟨by field_simp [hr_ne]; ring, by field_simp [hr_ne]; ring⟩
      · have hq_pos : 0 < p.1.1 ^ 2 + p.1.2 ^ 2 := by linarith only [hc]
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        rw [hmk_0, hmk_1, hmk_2]
        refine ⟨?_, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
        set R_val := γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r
        have h_calc : ((R_val / r) * p.1.1) ^ 2 + ((R_val / r) * p.1.2) ^ 2 =
            (R_val / r) ^ 2 * (p.1.1 ^ 2 + p.1.2 ^ 2) := by ring
        rw [h_calc, ← hr_sq]
        field_simp [hr_ne]
    have hEval : ∀ p ∈ handle2,
        let r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
        ((Φ p).1 0) ^ 2 + ((Φ p).1 1) ^ 2 = (γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r) ^ 2 ∧
        (Φ p).1 2 = -(1 / 1024 : ℝ) * p.2.2 ∧
        (Φ p).2 = γ_S r + (1 / 1024 : ℝ) * p.2.1 * N_S r :=
      fun p hp => ⟨(hEval_full p hp).1, (hEval_full p hp).2.1, (hEval_full p hp).2.2.1⟩
    have hPolar : ∀ θ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
        Φ ((r * Real.cos θ, r * Real.sin θ), w) =
          (BraidClosure.mkR3
             ((γ_R r + (1 / 1024 : ℝ) * w.1 * N_R r) * Real.cos θ)
             ((γ_R r + (1 / 1024 : ℝ) * w.1 * N_R r) * Real.sin θ)
             (-(1 / 1024 : ℝ) * w.2),
           γ_S r + (1 / 1024 : ℝ) * w.1 * N_S r) := by
      intro θ r ⟨hr0, hr2⟩ w hw
      let p : (ℝ × ℝ) × (ℝ × ℝ) := ((r * Real.cos θ, r * Real.sin θ), w)
      have hq_eq : p.1.1 ^ 2 + p.1.2 ^ 2 = r ^ 2 := by
        dsimp [p]
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = r ^ 2 := mul_one _
      have hp_mem : p ∈ handle2 := by
        refine ⟨?_, hw⟩
        show p.1.1 ^ 2 + p.1.2 ^ 2 < 2 ^ 2
        rw [hq_eq]; nlinarith only [hr0, hr2]
      have hr_sqrt : Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) = r := by
        rw [hq_eq, Real.sqrt_sq (le_of_lt hr0)]
      obtain ⟨_, hz_eq, hs_eq, hxy⟩ := hEval_full p hp_mem
      rw [hr_sqrt] at hs_eq hxy
      obtain ⟨hx_eq, hy_eq⟩ := hxy hr0
      have hr_ne : r ≠ 0 := ne_of_gt hr0
      ext1
      · rw [← hmk_ext (Φ p).1, hx_eq, hy_eq, hz_eq]
        dsimp [p]
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
        · field_simp [hr_ne]
        · field_simp [hr_ne]
      · exact hs_eq
    have hInj4D : Set.InjOn Φ handle2 := by
      intro p hp p' hp' heq
      have hp1_lt : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 ^ 2 := hp.1
      have hp2_lt : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp.2
      have hp'1_lt : p'.1.1 ^ 2 + p'.1.2 ^ 2 < 2 ^ 2 := hp'.1
      have hp'2_lt : p'.2.1 ^ 2 + p'.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp'.2
      have hw1_mem : p.2.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by nlinarith only [hp2_lt, sq_nonneg p.2.2], by nlinarith only [hp2_lt, sq_nonneg p.2.2]⟩
      have hw'1_mem : p'.2.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by nlinarith only [hp'2_lt, sq_nonneg p'.2.2], by nlinarith only [hp'2_lt, sq_nonneg p'.2.2]⟩
      set r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2) with hr_def
      set r' := Real.sqrt (p'.1.1 ^ 2 + p'.1.2 ^ 2) with hr'_def
      have hr_mem : r ∈ Set.Ico (0 : ℝ) 2 :=
        ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num)).mpr hp1_lt⟩
      have hr'_mem : r' ∈ Set.Ico (0 : ℝ) 2 :=
        ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num)).mpr hp'1_lt⟩
      have hR_nonneg : ∀ (u : ℝ) (w₁ : ℝ), u ∈ Set.Ico (0 : ℝ) 2 →
          w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
          0 ≤ γ_R u + (1 / 1024 : ℝ) * w₁ * N_R u := by
        intro u w₁ ⟨hu0, hu2⟩ hw₁
        rcases eq_or_lt_of_le hu0 with rfl | hu_pos
        · obtain ⟨hCR, _, hCNR, _⟩ := hCore 0 le_rfl (by norm_num)
          rw [hCR, hCNR]; norm_num
        · exact le_of_lt (hPos u ⟨hu_pos, hu2⟩ w₁ hw₁)
      obtain ⟨hrho, hz, hs, hxy⟩ := hEval_full p hp
      obtain ⟨hrho', hz', hs', hxy'⟩ := hEval_full p' hp'
      have hfst : (Φ p).1 = (Φ p').1 := congrArg Prod.fst heq
      have hsnd : (Φ p).2 = (Φ p').2 := congrArg Prod.snd heq
      have hw2_eq : p.2.2 = p'.2.2 := by
        have hz_eq : (Φ p).1 2 = (Φ p').1 2 := congrArg (fun v : R3 => v 2) hfst
        rw [hz, hz'] at hz_eq; linarith only [hz_eq]
      have hR_sq_eq : (γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r) ^ 2 =
          (γ_R r' + (1 / 1024 : ℝ) * p'.2.1 * N_R r') ^ 2 := by
        rw [← hrho, ← hrho', hfst]
      have hR_eq : γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r =
          γ_R r' + (1 / 1024 : ℝ) * p'.2.1 * N_R r' := by
        have h1 := Real.sqrt_sq (hR_nonneg r p.2.1 hr_mem hw1_mem)
        have h2 := Real.sqrt_sq (hR_nonneg r' p'.2.1 hr'_mem hw'1_mem)
        rw [← h1, ← h2, hR_sq_eq]
      have hS_eq : γ_S r + (1 / 1024 : ℝ) * p.2.1 * N_S r =
          γ_S r' + (1 / 1024 : ℝ) * p'.2.1 * N_S r' := by
        rw [← hs, ← hs', hsnd]
      have hrw_eq : (r, p.2.1) = (r', p'.2.1) :=
        hInj2D ⟨hr_mem, hw1_mem⟩ ⟨hr'_mem, hw'1_mem⟩ (Prod.ext hR_eq hS_eq)
      have hr_eq : r = r' := congrArg Prod.fst hrw_eq
      have hw1_eq : p.2.1 = p'.2.1 := congrArg Prod.snd hrw_eq
      have hw_eq : p.2 = p'.2 := Prod.ext hw1_eq hw2_eq
      have hz12_eq : p.1 = p'.1 := by
        rcases eq_or_lt_of_le hr_mem.1 with hr_zero | hr_pos
        · have hq0 : p.1.1 ^ 2 + p.1.2 ^ 2 = 0 := by
            have hsq := Real.sq_sqrt (show 0 ≤ p.1.1 ^ 2 + p.1.2 ^ 2 by positivity)
            rw [← hr_def, ← hr_zero] at hsq; linarith only [hsq]
          have hq'0 : p'.1.1 ^ 2 + p'.1.2 ^ 2 = 0 := by
            have hsq' := Real.sq_sqrt (show 0 ≤ p'.1.1 ^ 2 + p'.1.2 ^ 2 by positivity)
            rw [← hr'_def, ← hr_eq, ← hr_zero] at hsq'; linarith only [hsq']
          have hp11_0 : p.1.1 = 0 := by nlinarith only [hq0, sq_nonneg p.1.1, sq_nonneg p.1.2]
          have hp12_0 : p.1.2 = 0 := by nlinarith only [hq0, sq_nonneg p.1.1, sq_nonneg p.1.2]
          have hp'11_0 : p'.1.1 = 0 := by nlinarith only [hq'0, sq_nonneg p'.1.1, sq_nonneg p'.1.2]
          have hp'12_0 : p'.1.2 = 0 := by nlinarith only [hq'0, sq_nonneg p'.1.1, sq_nonneg p'.1.2]
          exact Prod.ext (by linarith only [hp11_0, hp'11_0]) (by linarith only [hp12_0, hp'12_0])
        · have hr'_pos : 0 < r' := hr_eq ▸ hr_pos
          obtain ⟨hx, hy⟩ := hxy hr_pos
          obtain ⟨hx', hy'⟩ := hxy' hr'_pos
          rw [← hr_def] at hx hy
          rw [← hr'_def] at hx' hy'
          have hR_pos : 0 < γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r :=
            hPos r ⟨hr_pos, hr_mem.2⟩ p.2.1 hw1_mem
          have h_scale_ne : (γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r) / r ≠ 0 :=
            div_ne_zero (ne_of_gt hR_pos) (ne_of_gt hr_pos)
          have hx0_eq : (Φ p).1 0 = (Φ p').1 0 := congrArg (fun v : R3 => v 0) hfst
          have hx1_eq : (Φ p).1 1 = (Φ p').1 1 := congrArg (fun v : R3 => v 1) hfst
          rw [hx, hx', ← hr_eq, ← hw1_eq] at hx0_eq
          rw [hy, hy', ← hr_eq, ← hw1_eq] at hx1_eq
          exact Prod.ext (mul_left_cancel₀ h_scale_ne hx0_eq) (mul_left_cancel₀ h_scale_ne hx1_eq)
      exact Prod.ext hz12_eq hw_eq
    let pr11 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    let pr12 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    let pr21 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    let pr22 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    have hBij : ∀ p ∈ handle2, DifferentiableAt ℝ Φ p ∧ Function.Bijective (fderiv ℝ Φ p) := by
      intro p hp
      have hDiff : DifferentiableAt ℝ Φ p := hΦ_sm.differentiable (by decide) p
      refine ⟨hDiff, ?_⟩
      have hf_q_raw :=
        ((hasDerivAt_pow 2 p.1.1).comp_hasFDerivAt p pr11.hasFDerivAt).add
          ((hasDerivAt_pow 2 p.1.2).comp_hasFDerivAt p pr12.hasFDerivAt)
      have hf_q : HasFDerivAt q_sq
          ((((2 : ℕ) : ℝ) * p.1.1 ^ (2 - 1)) • pr11 + (((2 : ℕ) : ℝ) * p.1.2 ^ (2 - 1)) • pr12) p :=
        hf_q_raw
      by_cases hc : p.1.1 ^ 2 + p.1.2 ^ 2 < (3 / 50 : ℝ) ^ 2
      · have hp_core : p ∈ U_core := show q_sq p < (2 / 25 : ℝ) ^ 2 by dsimp [q_sq]; linarith only [hc]
        have hf_11 : HasFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) => 4 * u.1.1) ((4 : ℝ) • pr11) p :=
          pr11.hasFDerivAt.const_mul 4
        have hf_12 : HasFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) => 4 * u.1.2) ((4 : ℝ) • pr12) p :=
          pr12.hasFDerivAt.const_mul 4
        have hf_22 : HasFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) => -(1 / 1024 : ℝ) * u.2.2)
            ((-(1 / 1024 : ℝ)) • pr22) p :=
          pr22.hasFDerivAt.const_mul (-(1 / 1024 : ℝ))
        have hf_fst := mkR3CLM.hasFDerivAt.comp p ((hf_11.prodMk hf_12).prodMk hf_22)
        have hf_snd := ((hasFDerivAt_const (-45 : ℝ) p).add (hf_q.const_mul 960)).add
            (pr21.hasFDerivAt.const_mul (1 / 1024 : ℝ))
        obtain ⟨L_core, hf_poly, h_eval_core⟩ :
            ∃ L_core : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (R3 × ℝ),
              HasFDerivAt Φ_poly L_core p ∧
              ∀ d : (ℝ × ℝ) × (ℝ × ℝ), L_core d =
                (BraidClosure.mkR3 (4 * d.1.1) (4 * d.1.2) (-(1 / 1024 : ℝ) * d.2.2),
                 1920 * (p.1.1 * d.1.1 + p.1.2 * d.1.2) + (1 / 1024 : ℝ) * d.2.1) := by
          refine ⟨_, hf_fst.prodMk hf_snd, ?_⟩
          intro d
          ext1
          · change mkR3CLM ((4 * d.1.1, 4 * d.1.2), -(1 / 1024 : ℝ) * d.2.2) = _
            rw [← hmk_clm]
          · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, zero_apply,
              ContinuousLinearMap.comp_apply, pr11, pr12, pr21, smul_eq_mul]
            dsimp
            norm_num
            ring
        have hev : Φ =ᶠ[nhds p] Φ_poly :=
          Filter.eventuallyEq_of_mem (hU_core_open.mem_nhds hp_core) h_eq_core
        have hf_Φ := hev.hasFDerivAt_iff.mpr hf_poly
        rw [hf_Φ.fderiv]
        let K_core : R3 × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun y =>
          ((y.1 0 / 4, y.1 1 / 4),
           (1024 * (y.2 - 480 * (p.1.1 * y.1 0 + p.1.2 * y.1 1)), -1024 * y.1 2))
        have h_li : Function.LeftInverse K_core L_core := by
          intro d
          rw [h_eval_core d]
          dsimp [K_core]
          rw [hmk_0, hmk_1, hmk_2]
          ext <;> ring
        have h_ri : Function.RightInverse K_core L_core := by
          intro y
          rw [h_eval_core (K_core y)]
          dsimp [K_core]
          ext1
          · ext i; fin_cases i <;> (dsimp [BraidClosure.mkR3]; ring)
          · ring
        exact ⟨h_li.injective, h_ri.surjective⟩
      · have hp_ext : p ∈ U_ext := show (1 / 25 : ℝ) ^ 2 < q_sq p by dsimp [q_sq]; linarith only [hc]
        have hp1_lt : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 ^ 2 := hp.1
        have hp2_lt : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp.2
        have hw1_mem : p.2.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by nlinarith only [hp2_lt, sq_nonneg p.2.2], by nlinarith only [hp2_lt, sq_nonneg p.2.2]⟩
        set r := Real.sqrt (q_sq p) with hr_def
        have hq_pos : 0 < q_sq p := by dsimp [q_sq]; linarith only [hc]
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hr_ge : 3 / 50 ≤ r := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 50)]
          exact Real.sqrt_le_sqrt (by dsimp [q_sq]; linarith only [hc])
        have hr_lt2 : r < 2 := (Real.sqrt_lt' (by norm_num)).mpr hp1_lt
        have hr_sq : r ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 := Real.sq_sqrt (le_of_lt hq_pos)
        have hf_r := (Real.hasDerivAt_sqrt (ne_of_gt hq_pos)).comp_hasFDerivAt p hf_q
        have hf_rinv := (hasDerivAt_inv hr_ne).comp_hasFDerivAt p hf_r
        have hf_γR := ((hγR_sm.differentiable (by decide) r).hasDerivAt).comp_hasFDerivAt p hf_r
        have hf_NR := ((hNR_sm.differentiable (by decide) r).hasDerivAt).comp_hasFDerivAt p hf_r
        have hf_γS := ((hγS_sm.differentiable (by decide) r).hasDerivAt).comp_hasFDerivAt p hf_r
        have hf_NS := ((hNS_sm.differentiable (by decide) r).hasDerivAt).comp_hasFDerivAt p hf_r
        have hf_w1_scaled := (pr21.hasFDerivAt (x := p)).const_mul (1 / 1024 : ℝ)
        have hf_R := hf_γR.add (hf_w1_scaled.mul hf_NR)
        have hf_S := hf_γS.add (hf_w1_scaled.mul hf_NS)
        have hf_Q := hf_R.mul hf_rinv
        have hf_x0 := hf_Q.mul (pr11.hasFDerivAt (x := p))
        have hf_x1 := hf_Q.mul (pr12.hasFDerivAt (x := p))
        have hf_x2 := (pr22.hasFDerivAt (x := p)).const_mul (-(1 / 1024 : ℝ))
        have hf_rad_raw := (mkR3CLM.hasFDerivAt.comp p ((hf_x0.prodMk hf_x1).prodMk hf_x2)).prodMk hf_S
        set R_val := γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r with hRval_def
        have hR_pos : 0 < R_val := hPos r ⟨hr_pos, hr_lt2⟩ p.2.1 hw1_mem
        have hR_ne : R_val ≠ 0 := ne_of_gt hR_pos
        set p_R := deriv γ_R r + (1 / 1024 : ℝ) * p.2.1 * deriv N_R r with hpR_def
        set q_R := (1 / 1024 : ℝ) * N_R r with hqR_def
        set p_S := deriv γ_S r + (1 / 1024 : ℝ) * p.2.1 * deriv N_S r with hpS_def
        set q_S := (1 / 1024 : ℝ) * N_S r with hqS_def
        set J := p_R * q_S - p_S * q_R with hJ_def
        have hJ_pos : 0 < J := by
          have hj := hJac r ⟨hr_ge, hr_lt2⟩ p.2.1 hw1_mem
          rw [hJ_def, hpR_def, hqR_def, hpS_def, hqS_def]
          linarith only [hj]
        have hJ_ne : J ≠ 0 := ne_of_gt hJ_pos
        set c := p.1.1 / r with hc_def
        set s := p.1.2 / r with hs_def
        have hp11_eq : p.1.1 = r * c := by rw [hc_def]; field_simp [hr_ne]
        have hp12_eq : p.1.2 = r * s := by rw [hs_def]; field_simp [hr_ne]
        have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
          rw [hc_def, hs_def]
          field_simp [hr_ne]
          linarith only [hr_sq]
        let dr_fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun d => c * d.1.1 + s * d.1.2
        let dtan_fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun d => -s * d.1.1 + c * d.1.2
        let dR_fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun d => p_R * dr_fn d + q_R * d.2.1
        let dS_fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun d => p_S * dr_fn d + q_S * d.2.1
        obtain ⟨L_rad, hf_rad, hL_rad_eval⟩ :
            ∃ L_rad : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (R3 × ℝ),
              HasFDerivAt Φ_rad L_rad p ∧
              ∀ d : (ℝ × ℝ) × (ℝ × ℝ), L_rad d =
                (BraidClosure.mkR3
                   (c * dR_fn d - s * ((R_val / r) * dtan_fn d))
                   (s * dR_fn d + c * ((R_val / r) * dtan_fn d))
                   (-(1 / 1024 : ℝ) * d.2.2),
                 dS_fn d) := by
          refine ⟨_, hf_rad_raw, ?_⟩
          intro d
          simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            add_apply, smul_apply, pr11, pr12, pr21, pr22, smul_eq_mul]
          dsimp
          rw [← hr_def, ← hmk_clm]
          have hc_sq_sub : c ^ 2 = 1 - s ^ 2 := by linarith only [hcs_sq]
          ext1
          · ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
            · rw [← hRval_def, hp11_eq, hp12_eq]
              dsimp [dR_fn, dr_fn, dtan_fn]
              rw [hpR_def, hqR_def]
              field_simp [hr_ne]
              ring_nf
              rw [hc_sq_sub]
              ring
            · rw [← hRval_def, hp11_eq, hp12_eq]
              dsimp [dR_fn, dr_fn, dtan_fn]
              rw [hpR_def, hqR_def]
              field_simp [hr_ne]
              ring_nf
              rw [hc_sq_sub]
              ring
          · dsimp [dS_fn, dr_fn]
            rw [hp11_eq, hp12_eq, hpS_def, hqS_def]
            field_simp [hr_ne]
            ring
        have hev : Φ =ᶠ[nhds p] Φ_rad :=
          Filter.eventuallyEq_of_mem (hU_ext_open.mem_nhds hp_ext) h_eq_ext
        have hf_Φ := hev.hasFDerivAt_iff.mpr hf_rad
        rw [hf_Φ.fderiv]
        let K_rad : R3 × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun y =>
          let v_rad := c * y.1 0 + s * y.1 1
          let v_tan := -s * y.1 0 + c * y.1 1
          let dr₀ := (q_S * v_rad - q_R * y.2) / J
          let dw₁ := (p_R * y.2 - p_S * v_rad) / J
          let du_θ := (r / R_val) * v_tan
          ((c * dr₀ - s * du_θ, s * dr₀ + c * du_θ), (dw₁, -1024 * y.1 2))
        have h_li : Function.LeftInverse K_rad L_rad := by
          intro d
          rw [hL_rad_eval d]
          dsimp [K_rad]
          rw [hmk_0, hmk_1, hmk_2]
          have hv_rad : c * (c * dR_fn d - s * (R_val / r * dtan_fn d)) +
              s * (s * dR_fn d + c * (R_val / r * dtan_fn d)) = dR_fn d := by
            linear_combination (dR_fn d) * hcs_sq
          have hv_tan : -s * (c * dR_fn d - s * (R_val / r * dtan_fn d)) +
              c * (s * dR_fn d + c * (R_val / r * dtan_fn d)) = R_val / r * dtan_fn d := by
            linear_combination (R_val / r * dtan_fn d) * hcs_sq
          rw [hv_rad, hv_tan]
          have hdr0 : (q_S * dR_fn d - q_R * dS_fn d) / J = dr_fn d := by
            dsimp [dR_fn, dS_fn]
            field_simp [hJ_ne]
            rw [hJ_def]; ring
          have hdw1 : (p_R * dS_fn d - p_S * dR_fn d) / J = d.2.1 := by
            dsimp [dR_fn, dS_fn]
            field_simp [hJ_ne]
            rw [hJ_def]; ring
          have hdu : r / R_val * (R_val / r * dtan_fn d) = dtan_fn d := by
            field_simp [hR_ne, hr_ne]
          rw [hdr0, hdw1, hdu]
          ext1
          · ext1
            · dsimp [dr_fn, dtan_fn]; linear_combination d.1.1 * hcs_sq
            · dsimp [dr_fn, dtan_fn]; linear_combination d.1.2 * hcs_sq
          · ext1
            · rfl
            · ring
        have h_ri : Function.RightInverse K_rad L_rad := by
          intro y
          rw [hL_rad_eval (K_rad y)]
          set v_rad := c * y.1 0 + s * y.1 1
          set v_tan := -s * y.1 0 + c * y.1 1
          set dr₀ := (q_S * v_rad - q_R * y.2) / J
          set dw₁ := (p_R * y.2 - p_S * v_rad) / J
          set du_θ := (r / R_val) * v_tan
          have hdr_k : dr_fn (K_rad y) = dr₀ := by
            dsimp [dr_fn, K_rad]
            change c * (c * dr₀ - s * du_θ) + s * (s * dr₀ + c * du_θ) = dr₀
            linear_combination dr₀ * hcs_sq
          have hdtan_k : dtan_fn (K_rad y) = du_θ := by
            dsimp [dtan_fn, K_rad]
            change -s * (c * dr₀ - s * du_θ) + c * (s * dr₀ + c * du_θ) = du_θ
            linear_combination du_θ * hcs_sq
          have hdR_k : dR_fn (K_rad y) = v_rad := by
            dsimp [dR_fn]
            rw [hdr_k]
            change p_R * ((q_S * v_rad - q_R * y.2) / J) + q_R * ((p_R * y.2 - p_S * v_rad) / J) = v_rad
            field_simp [hJ_ne]
            rw [hJ_def]; ring
          have hdS_k : dS_fn (K_rad y) = y.2 := by
            dsimp [dS_fn]
            rw [hdr_k]
            change p_S * ((q_S * v_rad - q_R * y.2) / J) + q_S * ((p_R * y.2 - p_S * v_rad) / J) = y.2
            field_simp [hJ_ne]
            rw [hJ_def]; ring
          have hscale_tan : R_val / r * dtan_fn (K_rad y) = v_tan := by
            rw [hdtan_k]
            dsimp [du_θ]
            field_simp [hr_ne, hR_ne]
          rw [hdR_k, hdS_k, hscale_tan]
          ext1
          · ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
            · dsimp [v_rad, v_tan]; linear_combination (y.1 0) * hcs_sq
            · dsimp [v_rad, v_tan]; linear_combination (y.1 1) * hcs_sq
            · dsimp [K_rad]; ring
          · rfl
        exact ⟨h_li.injective, h_ri.surjective⟩
    exact ⟨⟨hΦ_sm.contDiffOn, hInj4D, hBij⟩, hEval, hPolar⟩

  
  obtain ⟨τ, hτ⟩ := hStep1
  have hτ_sm : ContDiff ℝ (⊤ : ℕ∞) τ := hτ.1
  have h_ramp_sm : ∀ a c : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => τ ((r - a) / c)) :=
    fun a c => hτ_sm.comp ((contDiff_id.sub contDiff_const).div_const c)
  have hγR_sm : ContDiff ℝ (⊤ : ℕ∞) (rbgCoreGammaR τ) := by
    unfold rbgCoreGammaR
    exact (((contDiff_const.sub (h_ramp_sm (12 / 100) (8 / 100))).mul
      (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (h_ramp_sm (12 / 100) (8 / 100)))).sub
      (contDiff_const.mul (h_ramp_sm (38 / 100) (32 / 100)))
  have hγS_sm : ContDiff ℝ (⊤ : ℕ∞) (rbgCoreGammaS τ) := by
    unfold rbgCoreGammaS
    have hr0_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun r : ℝ => (1 - τ ((r - 12 / 100) / (8 / 100))) * (4 * r) +
          (4 / 5) * τ ((r - 12 / 100) / (8 / 100))) :=
      ((contDiff_const.sub (h_ramp_sm (12 / 100) (8 / 100))).mul
        (contDiff_const.mul contDiff_id)).add
        (contDiff_const.mul (h_ramp_sm (12 / 100) (8 / 100)))
    have hsmid_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun r : ℝ => -45 + 60 * ((1 - τ ((r - 12 / 100) / (8 / 100))) * (4 * r) +
          (4 / 5) * τ ((r - 12 / 100) / (8 / 100))) ^ 2 +
          (26 / 5) * τ ((r - 8 / 100) / (44 / 100))) :=
      (contDiff_const.add (contDiff_const.mul (hr0_sm.pow 2))).add
        (contDiff_const.mul (h_ramp_sm (8 / 100) (44 / 100)))
    exact ((contDiff_const.sub (h_ramp_sm (58 / 100) (24 / 100))).mul hsmid_sm).add
      ((h_ramp_sm (58 / 100) (24 / 100)).mul (contDiff_const.sub contDiff_id))
  have hNR_sm : ContDiff ℝ (⊤ : ℕ∞) (rbgCoreNormalR τ) := by
    unfold rbgCoreNormalR
    exact (((h_ramp_sm (14 / 100) (4 / 100)).neg).add
      (h_ramp_sm (425 / 1000) (35 / 1000))).add
      (h_ramp_sm (615 / 1000) (4 / 100))
  have hNS_sm : ContDiff ℝ (⊤ : ℕ∞) (rbgCoreNormalS τ) := by
    unfold rbgCoreNormalS
    exact (((contDiff_const.sub (h_ramp_sm (14 / 100) (4 / 100))).sub
      (h_ramp_sm (425 / 1000) (35 / 1000))).add
      (h_ramp_sm (615 / 1000) (4 / 100)))
  obtain ⟨hCore, hCol, hPos, hBowl, hCav⟩ := hStep2 τ hτ
  obtain ⟨hJac, hInj2D⟩ := hStep3 τ hτ
  obtain ⟨hReg, hEval, hPolar⟩ := hStep4 (rbgCoreGammaR τ) (rbgCoreGammaS τ) (rbgCoreNormalR τ) (rbgCoreNormalS τ)
    hγR_sm hγS_sm hNR_sm hNS_sm hCore hPos hJac hInj2D
  refine ⟨rbgCoreAxisymLift (rbgCoreGammaR τ) (rbgCoreGammaS τ) (rbgCoreNormalR τ) (rbgCoreNormalS τ), hReg, ?_, ?_, ?_⟩
  · intro p hp
    have hp1_lt : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 ^ 2 := hp.1
    set r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
    have hr_mem : r ∈ Set.Ico (0 : ℝ) 2 :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' (by norm_num)).mpr hp1_lt⟩
    obtain ⟨hrho, hz, hs⟩ := hEval p hp
    have hB := hBowl r hr_mem p.2 hp.2
      (rbgCoreAxisymLift (rbgCoreGammaR τ) (rbgCoreGammaS τ) (rbgCoreNormalR τ) (rbgCoreNormalS τ) p).1 hrho hz
    have h_pair : rbgCoreAxisymLift (rbgCoreGammaR τ) (rbgCoreGammaS τ) (rbgCoreNormalR τ) (rbgCoreNormalS τ) p =
        ((rbgCoreAxisymLift (rbgCoreGammaR τ) (rbgCoreGammaS τ) (rbgCoreNormalR τ) (rbgCoreNormalS τ) p).1,
         rbgCoreGammaS τ r + (1 / 1024 : ℝ) * p.2.1 * rbgCoreNormalS τ r) :=
      Prod.ext rfl hs
    exact ⟨h_pair.symm ▸ hB.1, hs.symm ▸ hB.2⟩
  · intro θ r ⟨hr1, hr2⟩ w hw
    rw [hPolar θ r ⟨by linarith only [hr1], hr2⟩ w hw]
    obtain ⟨hCR, hCS, hCNR, hCNS⟩ := hCol r (by linarith only [hr1])
    rw [hCR, hCS, hCNR, hCNS]
    unfold rbgTauRin
    ext1
    · ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
      · ring
      · ring
    · ring
  · intro p hp hp_le1
    have hp2_lt : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp.2
    have hw1_mem : p.2.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by nlinarith only [hp2_lt, sq_nonneg p.2.2], by nlinarith only [hp2_lt, sq_nonneg p.2.2]⟩
    have hw2_lo : -(1 / 2 : ℝ) < p.2.2 := by nlinarith only [hp2_lt, sq_nonneg p.2.1]
    have hw2_hi : p.2.2 < 1 / 2 := by nlinarith only [hp2_lt, sq_nonneg p.2.1]
    set r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hp_le1]⟩⟩
    obtain ⟨hrho, hz, hs⟩ := hEval p hp
    refine ⟨?_, ?_⟩
    · rw [hz, abs_le]
      exact ⟨by linarith only [hw2_hi], by linarith only [hw2_lo]⟩
    · dsimp only
      rw [hrho, hs]
      exact hCav r hr_mem p.2.1 hw1_mem


theorem rbg_annulus_inner_longitude_birth : ∀ (R_in : Knot) (f₀ : R3 × ℝ → R3 × ℝ),
      IsInnerRLongitude R_in →
      (ContDiffOn ℝ (⊤ : ℕ∞) f₀ rbgHalf4 ∧
        Set.InjOn f₀ rbgHalf4 ∧
        ∀ q ∈ rbgHalf4, DifferentiableAt ℝ f₀ q ∧ Function.Bijective (fderiv ℝ f₀ q)) →
      ∃ (τ_Rin : ℝ × (ℝ × ℝ) → R3) (f₀' : R3 × ℝ → R3 × ℝ)
        (f_Rin : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
        HasRBGHandle R_in 0 τ_Rin f₀' f_Rin ∧
        τ_Rin '' Set.prod Set.univ (openDisk2 1) ⊆ rInTorus3 ∧
        (∀ q ∈ rbgHalf4, q.1 ∉ rInTorus3 ∪ rbgTorus3 → -1 < q.2 → f₀' q = f₀ q) ∧
        f₀' '' rbgHalf4 ⊆ f₀ '' rbgHalf4 ∧
        f_Rin '' handle2 ⊆ f₀ '' {q ∈ rbgHalf4 | q.2 < -1} :=
by
  have open_emb_comp :
      ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G] [NormedSpace ℝ G]
        {S : Set E} {T : Set F} {f : E → F} {g : F → G},
        (ContDiffOn ℝ (⊤ : ℕ∞) g T ∧ Set.InjOn g T ∧
          ∀ y ∈ T, DifferentiableAt ℝ g y ∧ Function.Bijective (fderiv ℝ g y)) →
        (ContDiffOn ℝ (⊤ : ℕ∞) f S ∧ Set.InjOn f S ∧
          ∀ x ∈ S, DifferentiableAt ℝ f x ∧ Function.Bijective (fderiv ℝ f x)) →
        Set.MapsTo f S T →
        (ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ f) S ∧ Set.InjOn (g ∘ f) S ∧
          ∀ x ∈ S, DifferentiableAt ℝ (g ∘ f) x ∧ Function.Bijective (fderiv ℝ (g ∘ f) x)) := by
    intro E F G _ _ _ _ _ _ S T f g hg hf hMaps
    refine ⟨hg.1.comp hf.1 hMaps, hg.2.1.comp hf.2.1 hMaps, fun x hx => ?_⟩
    have hfx : f x ∈ T := hMaps hx
    have hdf : DifferentiableAt ℝ f x := (hf.2.2 x hx).1
    have hdg : DifferentiableAt ℝ g (f x) := (hg.2.2 (f x) hfx).1
    refine ⟨hdg.comp x hdf, ?_⟩
    rw [fderiv_comp x hdg hdf]
    exact (hg.2.2 (f x) hfx).2.comp (hf.2.2 x hx).2
  intro R_in f₀ hRin hf₀
  obtain ⟨hTube, hSubRin, hDisjTor⟩ := rbg_inner_longitude_framed_tube R_in hRin
  obtain ⟨Λ, hΛ_reg, hΛ_maps, hΛ_ext, hΛ_col, hΛ_evac⟩ := rbg_inner_parabolic_pocket_scaling
  obtain ⟨ψ_dip2, hψ_reg, hψ_maps, hψ_bds, hψ_supp, hψ_plat, hψ_col⟩ :=
    rbg_inner_annular_collar_compression
  obtain ⟨Φ_in, hΦ_reg, hΦ_maps, hΦ_col, hΦ_cav⟩ := rbg_inner_handle_core_embedding
  let ψ_W : R3 × ℝ → R3 × ℝ := ψ_dip2 ∘ Λ
  have hψ_W_maps : Set.MapsTo ψ_W rbgHalf4 rbgHalf4 := hψ_maps.comp hΛ_maps
  have hψ_W_reg := open_emb_comp hψ_reg hΛ_reg hΛ_maps
  let f₀' : R3 × ℝ → R3 × ℝ := f₀ ∘ ψ_W
  let f_Rin : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := f₀ ∘ Φ_in
  have hΦ_maps_half : Set.MapsTo Φ_in handle2 rbgHalf4 := fun p hp => (hΦ_maps p hp).1
  have hf₀'_reg := open_emb_comp hf₀ hψ_W_reg hψ_W_maps
  have hf_Rin_reg := open_emb_comp hf₀ hΦ_reg hΦ_maps_half
  refine ⟨rbgTauRin, f₀', f_Rin, ?_, hSubRin, ?_, ?_, ?_⟩
  · refine ⟨hTube, hDisjTor, hf₀'_reg, hf_Rin_reg, ?_, ?_⟩
    · intro θ r hr w hw
      change f₀ (Φ_in ((r * Real.cos θ, r * Real.sin θ), w)) =
        f₀ (ψ_dip2 (Λ (rbgTauRin (θ, w), 1 - r)))
      rw [hΦ_col θ r hr w hw, hΛ_col θ r hr w hw, (hψ_col θ r hr w hw).2]
    · intro q hq p hp h_eq
      by_contra h_not_gt
      have hp_le1 : p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 := le_of_not_gt h_not_gt
      have h_inner_eq : ψ_W q = Φ_in p :=
        hf₀.2.1 (hψ_W_maps hq) (hΦ_maps_half hp) h_eq
      set q_tilde := Λ q
      have hq_tilde : q_tilde ∈ rbgHalf4 := hΛ_maps hq
      have hq_tilde_s_lt : q_tilde.2 < 0 := hq_tilde.1
      obtain ⟨hψ1, hψ2_lo, hψ2_hi⟩ := hψ_bds q_tilde hq_tilde
      have h_fst_eq : q_tilde.1 = (Φ_in p).1 := by
        calc q_tilde.1 = (ψ_dip2 q_tilde).1 := hψ1.symm
          _ = (Φ_in p).1 := congrArg Prod.fst h_inner_eq
      have h_snd_eq : (ψ_dip2 q_tilde).2 = (Φ_in p).2 :=
        congrArg Prod.snd h_inner_eq
      obtain ⟨hz_abs, h_disj⟩ := hΦ_cav p hp hp_le1
      have hq_tilde_z : |q_tilde.1 2| ≤ 1 / 64 := by
        rw [h_fst_eq]
        exact hz_abs
      have h_evac := hΛ_evac q hq hq_tilde_z
      have h_rho_eq :
          (q_tilde.1 0) ^ 2 + (q_tilde.1 1) ^ 2 =
            ((Φ_in p).1 0) ^ 2 + ((Φ_in p).1 1) ^ 2 := by
        rw [h_fst_eq]
      rcases h_disj with ⟨h1_lo, h1_hi⟩ | ⟨h2_rho, h2_lo⟩ | ⟨h3_lo, h3_hi, h3_s⟩
      · rcases h_evac with h_ev_lo | h_ev_hi <;> linarith
      · rcases h_evac with h_ev_lo | h_ev_hi <;> linarith
      · have h_plat_lt : (ψ_dip2 q_tilde).2 < -2 :=
          (hψ_plat q_tilde hq_tilde (by linarith) (by linarith) hq_tilde_z).1
        linarith
  · intro q hq hq_not_ann hq_s
    have hq_not_rin : q.1 ∉ rInTorus3 := fun h_in => hq_not_ann (Or.inl h_in)
    change f₀ (ψ_dip2 (Λ q)) = f₀ q
    rw [hΛ_ext q hq hq_not_ann hq_s, hψ_supp q hq hq_not_rin]
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨ψ_W q, hψ_W_maps hq, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨Φ_in p, hΦ_maps p hp, rfl⟩


theorem rbg_band_sum_pocket_and_retained_handle : RBGGaussHomotopyInv →
    (∀ (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3),
      IsFramedTube K m τ →
      ∀ η ∈ Set.Ioo (0 : ℝ) 1,
        IsFramedTube K m (fun p => τ (p.1, (η * p.2.1, η * p.2.2)))) ∧
    ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (avoid : Set R3) (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (ε : ℝ) (β_box : ℝ × (ℝ × ℝ) → R3)
      (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
      (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
      IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
        ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ →
      rbgTorus3 ⊆ avoid →
      HasRBGHandle K₂ m₂ τ₂ f₀ f₂ →
      ∃ f₀' : R3 × ℝ → R3 × ℝ,
        let K_supp := rbgBandSupp3 τ₁ τ₂ β_box
        let U_core := rbgBandCore3 τ₁ τ₂ β_box
        let τ₂_ret := fun p : ℝ × (ℝ × ℝ) => τ₂ (p.1, ((1 / 16) * p.2.1, (1 / 16) * p.2.2))
        let f₂_ret := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f₂ (p.1, ((1 / 16) * p.2.1, (1 / 16) * p.2.2))
        IsCompact K_supp ∧
        Disjoint K_supp avoid ∧
        U_core ⊆ K_supp ∧
        (∀ θ : ℝ, ∀ w ∈ openDisk2 (1 / 8), τ_sum (θ, w) ∈ U_core) ∧
        Disjoint K_supp (τ₂_ret '' Set.prod Set.univ (openDisk2 1)) ∧
        HasRBGHandle K₂ m₂ τ₂_ret f₀ f₂_ret ∧
        HasRBGHandle K₂ m₂ τ₂_ret f₀' f₂_ret ∧
        Disjoint (f₀ '' {q ∈ rbgHalf4 | q.1 ∈ K_supp}) (f₂_ret '' handle2) ∧
        (ContDiffOn ℝ (⊤ : ℕ∞) f₀' rbgHalf4 ∧
          Set.InjOn f₀' rbgHalf4 ∧
          ∀ q ∈ rbgHalf4, DifferentiableAt ℝ f₀' q ∧ Function.Bijective (fderiv ℝ f₀' q)) ∧
        (∀ q ∈ rbgHalf4, q.1 ∉ K_supp → f₀' q = f₀ q) ∧
        f₀' '' rbgHalf4 ⊆ f₀ '' rbgHalf4 ∧
        (∀ x ∈ U_core, ∀ s ∈ Set.Ioo (-7 : ℝ) 0, (x, s) ∈ rbgHalf4) ∧
        (∀ x ∈ U_core, ∀ s ∈ Set.Ioo (-2 : ℝ) 0, f₀' (x, s) = f₀ (x, s - 2)) ∧
        (∀ q ∈ rbgHalf4, ∀ x ∈ U_core, ∀ s ∈ Set.Ico (-2 : ℝ) 0, f₀' q ≠ f₀ (x, s)) :=
by
  intro hGauss

  
  have periodic_int :
      ∀ (F : ℝ × (ℝ × ℝ) → R3),
        (∀ θ w, F (θ + 2 * Real.pi, w) = F (θ, w)) →
        ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ), F (θ + (k : ℝ) * (2 * Real.pi), w) = F (θ, w) := by
    intro F hF_per k
    induction k using Int.induction_on with
    | zero =>
        intro θ w
        simp
    | succ n ih =>
        intro θ w
        specialize ih θ w
        push_cast at ih ⊢
        have hstep : θ + ((n : ℝ) + 1) * (2 * Real.pi) =
            (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
        rw [hstep, hF_per, ih]
    | pred n ih =>
        intro θ w
        specialize ih θ w
        push_cast at ih ⊢
        have hstep : (θ + (-(n : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
            θ + -(n : ℝ) * (2 * Real.pi) := by ring
        rw [← hF_per (θ + (-(n : ℝ) - 1) * (2 * Real.pi)) w, hstep, ih]

  have mod_two_pi :
      ∀ θ : ℝ, ∃ k : ℤ,
        let θ₀ := θ - (k : ℝ) * (2 * Real.pi)
        θ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧ θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by
    intro θ
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    refine ⟨k, ?_, by ring⟩
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le (θ / (2 * Real.pi))
    have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have hlo : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp hle
    have hhi : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
    exact ⟨by linarith, by linarith⟩

  have scale_openDisk2 :
      ∀ {η R : ℝ} {w : ℝ × ℝ}, 0 < η → η < 1 → w ∈ openDisk2 R →
        (η * w.1, η * w.2) ∈ openDisk2 R := by
    intro η R w hη0 hη1 hw
    have hw' : w.1 ^ 2 + w.2 ^ 2 < R ^ 2 := hw
    show (η * w.1) ^ 2 + (η * w.2) ^ 2 < R ^ 2
    have hη_sq : η ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg w.1, sq_nonneg w.2]

  
  have rescale_tube :
      ∀ (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3),
        IsFramedTube K m τ →
        ∀ η ∈ Set.Ioo (0 : ℝ) 1,
          IsFramedTube K m (fun p => τ (p.1, (η * p.2.1, η * p.2.2))) := by
    intro K m τ ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩ η ⟨hη0, hη1⟩
    have hη_ne : η ≠ 0 := ne_of_gt hη0
    let S_η : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (η • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ContDiff ℝ (⊤ : ℕ∞) (τ ∘ S_η)
      exact hτ_smooth.comp S_η.contDiff
    · intro θ w
      exact hτ_per θ (η * w.1, η * w.2)
    · intro θ
      simp only [mul_zero]
      exact hτ_core θ
    · rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ hEq
      have hEq_raw : τ (θ₁, (η * w₁.1, η * w₁.2)) = τ (θ₂, (η * w₂.1, η * w₂.2)) := hEq
      have hp₁' : (θ₁, (η * w₁.1, η * w₁.2)) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
        ⟨hθ₁, scale_openDisk2 hη0 hη1 hw₁⟩
      have hp₂' : (θ₂, (η * w₂.1, η * w₂.2)) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
        ⟨hθ₂, scale_openDisk2 hη0 hη1 hw₂⟩
      have hEq' : (θ₁, (η * w₁.1, η * w₁.2)) = (θ₂, (η * w₂.1, η * w₂.2)) :=
        hτ_inj hp₁' hp₂' hEq_raw
      have hθ : θ₁ = θ₂ := (Prod.mk.inj hEq').1
      have hw_sc : (η * w₁.1, η * w₁.2) = (η * w₂.1, η * w₂.2) := (Prod.mk.inj hEq').2
      have hw1 : w₁.1 = w₂.1 := mul_left_cancel₀ hη_ne (Prod.mk.inj hw_sc).1
      have hw2 : w₁.2 = w₂.2 := mul_left_cancel₀ hη_ne (Prod.mk.inj hw_sc).2
      exact Prod.ext hθ (Prod.ext hw1 hw2)
    · intro θ w hw
      let w' : ℝ × ℝ := (η * w.1, η * w.2)
      have hw' : w' ∈ openDisk2 1 := scale_openDisk2 hη0 hη1 hw
      have hdτ : DifferentiableAt ℝ τ (θ, w') :=
        hτ_smooth.contDiffAt.differentiableAt (by simp)
      have hComp : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => τ (p.1, (η * p.2.1, η * p.2.2)))
          ((fderiv ℝ τ (θ, w')).comp S_η) (θ, w) :=
        hdτ.hasFDerivAt.comp (θ, w) S_η.hasFDerivAt
      let L₀ := fderiv ℝ τ (θ, w')
      have hL_eq : fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => τ (p.1, (η * p.2.1, η * p.2.2))) (θ, w) =
          L₀.comp S_η := hComp.fderiv
      have he0 : S_η (1, (0, 0)) = (1, (0, 0)) := by ext <;> simp [S_η]
      have he1 : S_η (0, (1, 0)) = η • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by ext <;> simp [S_η]
      have he2 : S_η (0, (0, 1)) = η • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp [S_η]
      have hdet_scale :
          ∀ (u v z : R3), det3Vec u (η • v) (η • z) = η ^ 2 * det3Vec u v z := by
        intro u v z
        simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
        ring
      dsimp only
      rw [hL_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, he0, he1, he2, map_smul, map_smul, hdet_scale]
      exact mul_pos (sq_pos_of_pos hη0) (hτ_det θ w' hw')
    · let Γ₁ : ℝ × ℝ → R3 := fun p => K.curve p.2
      let Γ₂ : ℝ × ℝ → R3 := fun p => τ (p.2, ((1 - p.1) * (1 / 2) + p.1 * (η * (1 / 2)), 0))
      have hΓ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) Γ₁ := K.smooth.comp contDiff_snd
      have hΓ₁_per : ∀ u s : ℝ, Γ₁ (u, s + 2 * Real.pi) = Γ₁ (u, s) :=
        fun _ s => K.periodic s
      have hΓ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) Γ₂ :=
        hτ_smooth.comp (contDiff_snd.prodMk
          ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul contDiff_const)).prodMk contDiff_const))
      have hΓ₂_per : ∀ u t : ℝ, Γ₂ (u, t + 2 * Real.pi) = Γ₂ (u, t) :=
        fun u t => hτ_per t ((1 - u) * (1 / 2) + u * (η * (1 / 2)), 0)
      have hΓ_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) := by
        intro u ⟨hu0, hu1⟩ s t hEq
        let r_u : ℝ := (1 - u) * (1 / 2) + u * (η * (1 / 2))
        have hr_pos : 0 < r_u := by dsimp [r_u]; nlinarith
        have hr_lt1 : r_u < 1 := by dsimp [r_u]; nlinarith
        obtain ⟨ks, hs_mem, hs_eq⟩ := mod_two_pi s
        obtain ⟨kt, ht_mem, ht_eq⟩ := mod_two_pi t
        set s₀ := s - (ks : ℝ) * (2 * Real.pi)
        set t₀ := t - (kt : ℝ) * (2 * Real.pi)
        have h1 : Γ₁ (u, s) = τ (s₀, (0, 0)) := by
          change K.curve s = τ (s₀, (0, 0))
          rw [← hτ_core s, hs_eq, periodic_int τ hτ_per ks s₀ (0, 0)]
        have h2 : Γ₂ (u, t) = τ (t₀, (r_u, 0)) := by
          change τ (t, (r_u, 0)) = τ (t₀, (r_u, 0))
          rw [ht_eq, periodic_int τ hτ_per kt t₀ (r_u, 0)]
        have hw0 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
          show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2; norm_num
        have hwr : (r_u, (0 : ℝ)) ∈ openDisk2 1 := by
          show r_u ^ 2 + 0 ^ 2 < 1 ^ 2; nlinarith
        have hpair : (s₀, ((0 : ℝ), (0 : ℝ))) = (t₀, (r_u, (0 : ℝ))) :=
          hτ_inj ⟨hs_mem, hw0⟩ ⟨ht_mem, hwr⟩ (h1.symm.trans (hEq.trans h2))
        have hr0 : (0 : ℝ) = r_u := (Prod.mk.inj (Prod.mk.inj hpair).2).1
        linarith
      have h_hom := hGauss Γ₁ Γ₂ hΓ₁_smooth hΓ₁_per hΓ₂_smooth hΓ₂_per hΓ_disj
      have hΓ₂_1 : (fun t => Γ₂ (1, t)) = (fun θ => τ (θ, (η * (1 / 2), η * 0))) := by
        funext θ
        dsimp [Γ₂]
        congr 1
        ext <;> ring
      have hΓ₂_0 : (fun t => Γ₂ (0, t)) = (fun θ => τ (θ, (1 / 2, 0))) := by
        funext θ
        dsimp [Γ₂]
        congr 1
        ext <;> ring
      change gaussLinking (fun s => Γ₁ (1, s)) (fun θ => τ (θ, (η * (1 / 2), η * 0))) = (m : ℝ)
      rw [← hΓ₂_1, h_hom, hΓ₂_0]
      exact hτ_lk

  refine ⟨rescale_tube, ?_⟩

  
  intro K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂
    f₀ f₂ hW hTorusAvoid hH₂

  rcases hW with ⟨hε, hβ_smooth, hβ_inj, hβ_det,
    hδ₁_pos, _hδ₁_hi, hδ₂_pos, _hδ₂_hi,
    hθ_b_pos, hθ_bc, hθ_cd, hθ_d_hi,
    hσ₁_smooth, hσ₂_smooth, hσ₁_deriv, hσ₁_0, hσ₁_b, hσ₂_deriv, hσ₂_c, hσ₂_d,
    _hγ₁_smooth, _hγ₂_smooth, _hγ₁_inj, _hγ₂_inj,
    hγ₁_b, hγ₁_c, hγ₂_d, hγ₂_2pi, hγ₁_Ioo, hγ₂_Ioo, _hγ₁_star, _hγ₂_star,
    hT₁, hT₂, hT_sum, hDisj₁₂, hAv₁, hAv₂, hAv_box, hDisj_box_τ₂,
    _hov₁, _hout₁, _hov₂, _hout₂, hτ_sum_pieces⟩

  set K_supp := rbgBandSupp3 τ₁ τ₂ β_box
  set U_core := rbgBandCore3 τ₁ τ₂ β_box
  set τ₂_ret := fun p : ℝ × (ℝ × ℝ) => τ₂ (p.1, ((1 / 16) * p.2.1, (1 / 16) * p.2.2))
  set f₂_ret := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f₂ (p.1, ((1 / 16) * p.2.1, (1 / 16) * p.2.2))

  
  have hH₂_ret : HasRBGHandle K₂ m₂ τ₂_ret f₀ f₂_ret := by
    rcases hH₂ with ⟨hT₂_h, hTor₂, hf₀_reg, hf₂_reg, hOv₂, hQuot₂⟩
    have h16 : (1 / 16 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hT_ret : IsFramedTube K₂ m₂ τ₂_ret := rescale_tube K₂ m₂ τ₂ hT₂_h (1 / 16) h16
    have hSub_ret : τ₂_ret '' Set.prod Set.univ (openDisk2 1) ⊆
        τ₂ '' Set.prod Set.univ (openDisk2 1) := by
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      exact ⟨(θ, ((1 / 16) * w.1, (1 / 16) * w.2)), ⟨trivial, scale_openDisk2 h16.1 h16.2 hw⟩, rfl⟩
    let T₁₆ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap ((1 / 16 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    let T₁₆_inv : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap ((16 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    have hBij_T₁₆ : Function.Bijective T₁₆ := by
      refine ⟨Function.LeftInverse.injective (g := T₁₆_inv) (fun p => ?_),
              Function.RightInverse.surjective (g := T₁₆_inv) (fun p => ?_)⟩
      · ext <;> simp [T₁₆, T₁₆_inv] <;> ring
      · ext <;> simp [T₁₆, T₁₆_inv] <;> ring
    have hMaps_T₁₆ : Set.MapsTo T₁₆ handle2 handle2 := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩
      exact ⟨hz, scale_openDisk2 h16.1 h16.2 hw⟩
    refine ⟨hT_ret, Disjoint.mono_left hSub_ret hTor₂, hf₀_reg, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · change ContDiffOn ℝ (⊤ : ℕ∞) (f₂ ∘ T₁₆) handle2
      exact hf₂_reg.1.comp T₁₆.contDiff.contDiffOn hMaps_T₁₆
    · change Set.InjOn (f₂ ∘ T₁₆) handle2
      exact hf₂_reg.2.1.comp hBij_T₁₆.injective.injOn hMaps_T₁₆
    · intro p hp
      obtain ⟨hd₂, hbij₂⟩ := hf₂_reg.2.2 (T₁₆ p) (hMaps_T₁₆ hp)
      have hComp : HasFDerivAt f₂_ret ((fderiv ℝ f₂ (T₁₆ p)).comp T₁₆) p :=
        hd₂.hasFDerivAt.comp p T₁₆.hasFDerivAt
      refine ⟨hComp.differentiableAt, ?_⟩
      rw [hComp.fderiv]
      exact hbij₂.comp hBij_T₁₆
    · intro θ r hr w hw
      exact hOv₂ θ r hr ((1 / 16) * w.1, (1 / 16) * w.2) (scale_openDisk2 h16.1 h16.2 hw)
    · intro q hq p hp hfp
      exact hQuot₂ q hq (T₁₆ p) (hMaps_T₁₆ hp) hfp

  
  have hDisk34_comp : IsCompact (rbgClosedDisk2 (3 / 4)) := by
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)))
    · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    · intro w hw
      have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
      exact ⟨⟨by nlinarith [sq_nonneg (w.1 + 1), sq_nonneg w.2],
              by nlinarith [sq_nonneg (w.1 - 1), sq_nonneg w.2]⟩,
             ⟨by nlinarith [sq_nonneg (w.2 + 1), sq_nonneg w.1],
              by nlinarith [sq_nonneg (w.2 - 1), sq_nonneg w.1]⟩⟩

  have hDiskShift_comp : IsCompact (rbgDiskShift2 (1 / 4) (1 / 8)) := by
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)))
    · exact isClosed_le (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))
        continuous_const
    · intro w hw
      have hw' : (w.1 - 1 / 4) ^ 2 + w.2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := hw
      have hw1_lo : 1 / 8 ≤ w.1 := by nlinarith [sq_nonneg (w.1 - 1 / 8), sq_nonneg w.2]
      have hw1_hi : w.1 ≤ 3 / 8 := by nlinarith [sq_nonneg (w.1 - 3 / 8), sq_nonneg w.2]
      exact ⟨⟨by linarith, by linarith⟩,
             ⟨by nlinarith [sq_nonneg (w.2 + 1), sq_nonneg (w.1 - 1 / 4)],
              by nlinarith [sq_nonneg (w.2 - 1), sq_nonneg (w.1 - 1 / 4)]⟩⟩

  have hDiskShift_sub_open1 : rbgDiskShift2 (1 / 4) (1 / 8) ⊆ openDisk2 1 := by
    intro w hw
    have hw' : (w.1 - 1 / 4) ^ 2 + w.2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := hw
    show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
    nlinarith [sq_nonneg (w.1 - 1 / 2), sq_nonneg w.2]

  let K_box : Set (ℝ × (ℝ × ℝ)) :=
    Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
      (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))

  have hKbox_comp : IsCompact K_box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

  have hKbox_sub_open : K_box ⊆ openBandBox3 := by
    rintro ⟨u, v, z⟩ ⟨hu, hv, hz⟩
    exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
           ⟨by linarith [hv.1], by linarith [hv.2]⟩,
           ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

  have hK_comp : IsCompact K_supp := by
    have hc1 : IsCompact (τ₁ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))) :=
      (isCompact_Icc.prod hDisk34_comp).image hT₁.1.continuous
    have hc2 : IsCompact (τ₂ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgDiskShift2 (1 / 4) (1 / 8))) :=
      (isCompact_Icc.prod hDiskShift_comp).image hT₂.1.continuous
    have hc3 : IsCompact (β_box '' K_box) := hKbox_comp.image hβ_smooth.continuous
    exact (hc1.union hc2).union hc3

  have hSupp1_sub :
      τ₁ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4)) ⊆
        τ₁ '' Set.prod Set.univ (openDisk2 1) := by
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
    exact ⟨(θ, w), ⟨trivial, show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 by nlinarith⟩, rfl⟩

  have hSupp2_sub :
      τ₂ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgDiskShift2 (1 / 4) (1 / 8)) ⊆
        τ₂ '' Set.prod Set.univ (openDisk2 1) := by
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    exact ⟨(θ, w), ⟨trivial, hDiskShift_sub_open1 hw⟩, rfl⟩

  have hSupp3_sub : β_box '' K_box ⊆ β_box '' openBandBox3 :=
    Set.image_mono hKbox_sub_open

  have hK_avoid : Disjoint K_supp avoid :=
    ((Disjoint.mono_left hSupp1_sub hAv₁).union_left
      (Disjoint.mono_left hSupp2_sub hAv₂)).union_left
      (Disjoint.mono_left hSupp3_sub hAv_box)

  have hCore_sub : U_core ⊆ K_supp := by
    rintro x ((⟨⟨θ, w⟩, ⟨hθ, hw⟩, rfl⟩ | ⟨⟨θ, w⟩, ⟨hθ, hw⟩, rfl⟩) | ⟨⟨u, v, z⟩, ⟨hu, hv, hz⟩, rfl⟩)
    · have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := hw
      exact Or.inl (Or.inl ⟨(θ, w), ⟨hθ, show w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 by nlinarith⟩, rfl⟩)
    · have hw' : (w.1 - 1 / 4) ^ 2 + w.2 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := hw
      exact Or.inl (Or.inr ⟨(θ, w), ⟨hθ, show (w.1 - 1 / 4) ^ 2 + w.2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 by nlinarith⟩, rfl⟩)
    · exact Or.inr ⟨(u, v, z), ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
                                ⟨by linarith [hv.1], by linarith [hv.2]⟩,
                                ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, rfl⟩

  have unit_ratio_abs_le :
      ∀ a b : ℝ, |a / Real.sqrt (a ^ 2 + b ^ 2)| ≤ 1 := by
    intro a b
    set s := Real.sqrt (a ^ 2 + b ^ 2)
    by_cases hs : s = 0
    · simp [hs]
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
      have ha_le : |a| ≤ s := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
      rw [abs_div, abs_of_pos hs_pos]
      exact (div_le_one hs_pos).mpr ha_le

  have hτ_sum_core : ∀ θ : ℝ, ∀ w ∈ openDisk2 (1 / 8), τ_sum (θ, w) ∈ U_core := by
    intro θ w hw
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < (1 / 8 : ℝ) ^ 2 := hw
    have hw1 : w ∈ openDisk2 1 := show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 by nlinarith
    have hw1_abs : |w.1| ≤ 1 / 8 := by
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (w.1 + 1 / 8), sq_nonneg w.2],
             by nlinarith [sq_nonneg (w.1 - 1 / 8), sq_nonneg w.2]⟩
    have hw2_abs : |w.2| ≤ 1 / 8 := by
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (w.2 + 1 / 8), sq_nonneg w.1],
             by nlinarith [sq_nonneg (w.2 - 1 / 8), sq_nonneg w.1]⟩
    obtain ⟨k, hθ₀_Ico, hθ_eq⟩ := mod_two_pi θ
    set θ₀ := θ - (k : ℝ) * (2 * Real.pi)
    have hsum_per : τ_sum (θ, w) = τ_sum (θ₀, w) := by
      rw [hθ_eq, periodic_int τ_sum hT_sum.2.1 k θ₀ w]
    rw [hsum_per]
    obtain ⟨hPiece1, hPiece2, hPiece3, hPiece4⟩ := hτ_sum_pieces w hw1
    rcases le_total θ₀ θ_b with h_le_b | h_ge_b
    · 
      have hθ₀_mem : θ₀ ∈ Set.Icc 0 θ_b := ⟨hθ₀_Ico.1, h_le_b⟩
      rw [hPiece1 θ₀ hθ₀_mem]
      have hMono₁ : MonotoneOn σ₁ (Set.Icc 0 θ_b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 θ_b) hσ₁_smooth.continuous.continuousOn
          (hσ₁_smooth.differentiable (by simp)).differentiableOn
          (fun x hx => le_of_lt (hσ₁_deriv x (interior_subset hx)))
      have hσ_lo : δ₁ ≤ σ₁ θ₀ := by
        rw [← hσ₁_0]
        exact hMono₁ ⟨le_refl 0, le_of_lt hθ_b_pos⟩ hθ₀_mem hθ₀_mem.1
      have hσ_hi : σ₁ θ₀ ≤ 2 * Real.pi - δ₁ := by
        rw [← hσ₁_b]
        exact hMono₁ hθ₀_mem ⟨le_of_lt hθ_b_pos, le_refl θ_b⟩ hθ₀_mem.2
      exact Or.inl (Or.inl ⟨(σ₁ θ₀, ((1 / 2) * w.1, (1 / 2) * w.2)),
        ⟨⟨by linarith, by linarith⟩,
         show ((1 / 2 : ℝ) * w.1) ^ 2 + ((1 / 2 : ℝ) * w.2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by nlinarith⟩,
        rfl⟩)
    · rcases le_total θ₀ θ_c with h_le_c | h_ge_c
      · 
        have hθ₀_mem : θ₀ ∈ Set.Icc θ_b θ_c := ⟨h_ge_b, h_le_c⟩
        rw [hPiece2 θ₀ hθ₀_mem]
        set d := deriv γ₁ θ₀
        set spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
        have hd1_le : |d.1 / spd| ≤ 1 := unit_ratio_abs_le d.1 d.2
        have hd2_le : |d.2 / spd| ≤ 1 := by
          have hcomm : d.1 ^ 2 + d.2 ^ 2 = d.2 ^ 2 + d.1 ^ 2 := by ring
          change |d.2 / Real.sqrt (d.1 ^ 2 + d.2 ^ 2)| ≤ 1
          rw [hcomm]
          exact unit_ratio_abs_le d.2 d.1
        have hp1_abs : |(1 / 16 : ℝ) * w.1 * (d.2 / spd)| ≤ 1 / 128 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
          nlinarith [abs_nonneg w.1, abs_nonneg (d.2 / spd)]
        have hp2_abs : |(1 / 16 : ℝ) * w.1 * (d.1 / spd)| ≤ 1 / 128 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
          nlinarith [abs_nonneg w.1, abs_nonneg (d.1 / spd)]
        have hγ_bds : -1 ≤ (γ₁ θ₀).1 ∧ (γ₁ θ₀).1 ≤ 1 ∧
            -3 / 4 ≤ (γ₁ θ₀).2 ∧ (γ₁ θ₀).2 ≤ 3 / 4 := by
          rcases eq_or_lt_of_le h_ge_b with rfl | h_gt_b
          · rw [hγ₁_b]; norm_num
          · rcases eq_or_lt_of_le h_le_c with rfl | h_lt_c
            · rw [hγ₁_c]; norm_num
            · obtain ⟨h1, h2⟩ := hγ₁_Ioo θ₀ ⟨h_gt_b, h_lt_c⟩
              exact ⟨le_of_lt h1.1, by linarith [h1.2], h2.1, h2.2⟩
        obtain ⟨hp1_lo, hp1_hi⟩ := abs_le.mp hp1_abs
        obtain ⟨hp2_lo, hp2_hi⟩ := abs_le.mp hp2_abs
        obtain ⟨hw2_lo, hw2_hi⟩ := abs_le.mp hw2_abs
        exact Or.inr ⟨((γ₁ θ₀).1 - (1 / 16) * w.1 * (d.2 / spd),
                       ((γ₁ θ₀).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
      · rcases le_total θ₀ θ_d with h_le_d | h_ge_d
        · 
          have hθ₀_mem : θ₀ ∈ Set.Icc θ_c θ_d := ⟨h_ge_c, h_le_d⟩
          rw [hPiece3 θ₀ hθ₀_mem]
          have hMono₂ : MonotoneOn σ₂ (Set.Icc θ_c θ_d) :=
            monotoneOn_of_deriv_nonneg (convex_Icc θ_c θ_d) hσ₂_smooth.continuous.continuousOn
              (hσ₂_smooth.differentiable (by simp)).differentiableOn
              (fun x hx => le_of_lt (hσ₂_deriv x (interior_subset hx)))
          have hσ_lo : δ₂ ≤ σ₂ θ₀ := by
            rw [← hσ₂_c]
            exact hMono₂ ⟨le_refl θ_c, le_of_lt hθ_cd⟩ hθ₀_mem hθ₀_mem.1
          have hσ_hi : σ₂ θ₀ ≤ 2 * Real.pi - δ₂ := by
            rw [← hσ₂_d]
            exact hMono₂ hθ₀_mem ⟨le_of_lt hθ_cd, le_refl θ_d⟩ hθ₀_mem.2
          rcases hε with hε1 | hεm1
          · rw [hε1, one_mul, mul_one]
            exact Or.inl (Or.inr ⟨(σ₂ θ₀, (1 / 4 + (1 / 16) * w.1, (1 / 16) * w.2)),
              ⟨⟨by linarith, by linarith⟩,
               show ((1 / 4 + (1 / 16 : ℝ) * w.1) - 1 / 4) ^ 2 + ((1 / 16 : ℝ) * w.2) ^ 2 ≤
                 (1 / 16 : ℝ) ^ 2 by nlinarith⟩, rfl⟩)
          · let w' : ℝ × ℝ := (1 / 4 + (1 / 16) * w.1, (1 / 16) * (-1) * w.2)
            have hw'_mem : w' ∈ rbgDiskShift2 (1 / 4) (1 / 16) :=
              show (w'.1 - 1 / 4) ^ 2 + w'.2 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 by dsimp [w']; nlinarith
            have hshift : τ₂ (ε * σ₂ θ₀, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2)) =
                τ₂ (-σ₂ θ₀ + 2 * Real.pi, w') := by
              rw [hεm1, neg_one_mul]
              exact (hT₂.2.1 (-σ₂ θ₀) w').symm
            rw [hshift]
            exact Or.inl (Or.inr ⟨(-σ₂ θ₀ + 2 * Real.pi, w'),
              ⟨⟨by linarith, by linarith⟩, hw'_mem⟩, rfl⟩)
        · 
          have hθ₀_mem : θ₀ ∈ Set.Icc θ_d (2 * Real.pi) := ⟨h_ge_d, le_of_lt hθ₀_Ico.2⟩
          rw [hPiece4 θ₀ hθ₀_mem]
          set d := deriv γ₂ θ₀
          set spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
          have hd1_le : |d.1 / spd| ≤ 1 := unit_ratio_abs_le d.1 d.2
          have hd2_le : |d.2 / spd| ≤ 1 := by
            have hcomm : d.1 ^ 2 + d.2 ^ 2 = d.2 ^ 2 + d.1 ^ 2 := by ring
            change |d.2 / Real.sqrt (d.1 ^ 2 + d.2 ^ 2)| ≤ 1
            rw [hcomm]
            exact unit_ratio_abs_le d.2 d.1
          have hp1_abs : |(1 / 16 : ℝ) * w.1 * (d.2 / spd)| ≤ 1 / 128 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
            nlinarith [abs_nonneg w.1, abs_nonneg (d.2 / spd)]
          have hp2_abs : |(1 / 16 : ℝ) * w.1 * (d.1 / spd)| ≤ 1 / 128 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
            nlinarith [abs_nonneg w.1, abs_nonneg (d.1 / spd)]
          have hγ_bds : -1 ≤ (γ₂ θ₀).1 ∧ (γ₂ θ₀).1 ≤ 1 ∧
              -3 / 4 ≤ (γ₂ θ₀).2 ∧ (γ₂ θ₀).2 ≤ 3 / 4 := by
            rcases eq_or_lt_of_le h_ge_d with rfl | h_gt_d
            · rw [hγ₂_d]; norm_num
            · rcases eq_or_lt_of_le (le_of_lt hθ₀_Ico.2) with h_eq_2pi | h_lt_2pi
              · rw [h_eq_2pi, hγ₂_2pi]; norm_num
              · obtain ⟨h1, h2⟩ := hγ₂_Ioo θ₀ ⟨h_gt_d, h_lt_2pi⟩
                exact ⟨by linarith [h1.1], le_of_lt h1.2, h2.1, h2.2⟩
          obtain ⟨hp1_lo, hp1_hi⟩ := abs_le.mp hp1_abs
          obtain ⟨hp2_lo, hp2_hi⟩ := abs_le.mp hp2_abs
          obtain ⟨hw2_lo, hw2_hi⟩ := abs_le.mp hw2_abs
          exact Or.inr ⟨((γ₂ θ₀).1 - (1 / 16) * w.1 * (d.2 / spd),
                         ((γ₂ θ₀).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2)),
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩

  have hDisj_K_ret : Disjoint K_supp (τ₂_ret '' Set.prod Set.univ (openDisk2 1)) := by
    have hRet_sub16 : τ₂_ret '' Set.prod Set.univ (openDisk2 1) ⊆
        τ₂ '' Set.prod Set.univ (openDisk2 (1 / 16)) := by
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      have hw' : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
      exact ⟨(θ, ((1 / 16) * w.1, (1 / 16) * w.2)),
        ⟨trivial, show ((1 / 16 : ℝ) * w.1) ^ 2 + ((1 / 16 : ℝ) * w.2) ^ 2 < (1 / 16 : ℝ) ^ 2 by nlinarith⟩,
        rfl⟩
    have hSub16_1 : τ₂ '' Set.prod Set.univ (openDisk2 (1 / 16)) ⊆
        τ₂ '' Set.prod Set.univ (openDisk2 1) := by
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 16 : ℝ) ^ 2 := hw
      exact ⟨(θ, w), ⟨trivial, show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 by nlinarith⟩, rfl⟩
    apply Disjoint.mono_right hRet_sub16
    refine ((Disjoint.mono hSupp1_sub hSub16_1 hDisj₁₂).union_left ?_).union_left
      (Disjoint.mono_left hSupp3_sub hDisj_box_τ₂)
    rw [Set.disjoint_left]
    rintro _ ⟨⟨θ₁, w₁⟩, ⟨_, hw₁⟩, rfl⟩ ⟨⟨θ₂, w₂⟩, ⟨_, hw₂⟩, hEq⟩
    obtain ⟨k₁, hθ₁_Ico, hθ₁_eq⟩ := mod_two_pi θ₁
    obtain ⟨k₂, hθ₂_Ico, hθ₂_eq⟩ := mod_two_pi θ₂
    set θ₁' := θ₁ - (k₁ : ℝ) * (2 * Real.pi)
    set θ₂' := θ₂ - (k₂ : ℝ) * (2 * Real.pi)
    have hEq' : τ₂ (θ₂', w₂) = τ₂ (θ₁', w₁) := by
      rw [← periodic_int τ₂ hT₂.2.1 k₂ θ₂' w₂, ← hθ₂_eq,
          ← periodic_int τ₂ hT₂.2.1 k₁ θ₁' w₁, ← hθ₁_eq]
      exact hEq
    have hw₂_1 : w₂ ∈ openDisk2 1 := by
      have hw₂' : w₂.1 ^ 2 + w₂.2 ^ 2 < (1 / 16 : ℝ) ^ 2 := hw₂
      show w₂.1 ^ 2 + w₂.2 ^ 2 < 1 ^ 2; nlinarith
    have hw_eq : w₂ = w₁ :=
      (Prod.mk.inj (hT₂.2.2.2.1 ⟨hθ₂_Ico, hw₂_1⟩ ⟨hθ₁_Ico, hDiskShift_sub_open1 hw₁⟩ hEq')).2
    have hw₁_lo : 1 / 8 ≤ w₁.1 := by
      have hw₁' : (w₁.1 - 1 / 4) ^ 2 + w₁.2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := hw₁
      nlinarith [sq_nonneg (w₁.1 - 1 / 8), sq_nonneg w₁.2]
    have hw₂_hi : w₂.1 < 1 / 16 := by
      have hw₂' : w₂.1 ^ 2 + w₂.2 ^ 2 < (1 / 16 : ℝ) ^ 2 := hw₂
      nlinarith [sq_nonneg (w₂.1 - 1 / 16), sq_nonneg w₂.2]
    have hw1_eq : w₂.1 = w₁.1 := congrArg Prod.fst hw_eq
    linarith

  
  have det3_bijective :
      ∀ L : (ℝ × (ℝ × ℝ)) →L[ℝ] R3,
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) →
        Function.Bijective L := by
    intro L hdet
    set u := L (1, (0, 0))
    set v := L (0, (1, 0))
    set w := L (0, (0, 1))
    set d := det3Vec u v w
    have hd_ne : d ≠ 0 := ne_of_gt hdet
    have hdecomp : ∀ p : ℝ × (ℝ × ℝ), L p = p.1 • u + p.2.1 • v + p.2.2 • w := by
      intro p
      have hp : p = p.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
          p.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          p.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
      calc L p = L (p.1 • (1, (0, 0)) + p.2.1 • (0, (1, 0)) + p.2.2 • (0, (0, 1))) := congrArg L hp
        _ = p.1 • u + p.2.1 • v + p.2.2 • w := by rw [map_add, map_add, map_smul, map_smul, map_smul]
    constructor
    · intro p q hpq
      have hsub : L (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have hc0 : (p - q).1 * d = det3Vec (L (p - q)) v w := by
        rw [hdecomp (p - q)]
        simp only [det3Vec, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hc1 : (p - q).2.1 * d = det3Vec u (L (p - q)) w := by
        rw [hdecomp (p - q)]
        simp only [det3Vec, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hc2 : (p - q).2.2 * d = det3Vec u v (L (p - q)) := by
        rw [hdecomp (p - q)]
        simp only [det3Vec, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hsub] at hc0 hc1 hc2
      have hz0 : det3Vec 0 v w = 0 := by simp [det3Vec]
      have hz1 : det3Vec u 0 w = 0 := by simp [det3Vec]
      have hz2 : det3Vec u v 0 = 0 := by simp [det3Vec]
      rw [hz0] at hc0; rw [hz1] at hc1; rw [hz2] at hc2
      have hp0 : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right hd_ne)
      have hp1 : p.2.1 = q.2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hd_ne)
      have hp2 : p.2.2 = q.2.2 := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hd_ne)
      exact Prod.ext hp0 (Prod.ext hp1 hp2)
    · intro y
      refine ⟨(det3Vec y v w / d, (det3Vec u y w / d, det3Vec u v y / d)), ?_⟩
      rw [hdecomp]
      ext i
      fin_cases i
      · change (det3Vec y v w / d) * u 0 + (det3Vec u y w / d) * v 0 + (det3Vec u v y / d) * w 0 = y 0
        field_simp [hd_ne]
        dsimp only [d, det3Vec]
        ring
      · change (det3Vec y v w / d) * u 1 + (det3Vec u y w / d) * v 1 + (det3Vec u v y / d) * w 1 = y 1
        field_simp [hd_ne]
        dsimp only [d, det3Vec]
        ring
      · change (det3Vec y v w / d) * u 2 + (det3Vec u y w / d) * v 2 + (det3Vec u v y / d) * w 2 = y 2
        field_simp [hd_ne]
        dsimp only [d, det3Vec]
        ring

  have local_chart_inv :
      ∀ (F : ℝ × (ℝ × ℝ) → R3) (U : Set (ℝ × (ℝ × ℝ))) (a : ℝ × (ℝ × ℝ)),
        ContDiff ℝ (⊤ : ℕ∞) F →
        IsOpen U →
        a ∈ U →
        (let L := fderiv ℝ F a
         0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) →
        ∃ (W : Set R3) (g_inv : R3 → ℝ × (ℝ × ℝ)),
          IsOpen W ∧
          F a ∈ W ∧
          ContDiffAt ℝ (⊤ : ℕ∞) g_inv (F a) ∧
          (∀ x ∈ W, g_inv x ∈ U ∧ F (g_inv x) = x) := by
    intro F U a hF hU ha hdet
    have hbij : Function.Bijective (fderiv ℝ F a) := det3_bijective (fderiv ℝ F a) hdet
    let e : (ℝ × (ℝ × ℝ)) ≃L[ℝ] R3 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ F a)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F a := hF.contDiffAt
    have hfderiv : HasFDerivAt F (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) a := by
      rw [ContinuousLinearEquiv.coe_ofBijective]
      exact (hF_at.differentiableAt (by simp)).hasFDerivAt
    have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    let φ := ContDiffAt.toOpenPartialHomeomorph F hF_at hfderiv hn
    have hcoe : (φ : ℝ × (ℝ × ℝ) → R3) = F :=
      ContDiffAt.toOpenPartialHomeomorph_coe hF_at hfderiv hn
    have ha_src : a ∈ φ.source :=
      ContDiffAt.mem_toOpenPartialHomeomorph_source hF_at hfderiv hn
    have hFa_tgt : F a ∈ φ.target := by
      rw [← hcoe]
      exact φ.map_source ha_src
    have hsymm_a : φ.symm (F a) = a := by
      rw [← hcoe]
      exact φ.left_inv ha_src
    have hsymm_smooth : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm (F a) := by
      apply φ.contDiffAt_symm hFa_tgt (f₀' := e)
      · rw [hcoe, hsymm_a]; exact hfderiv
      · rw [hcoe, hsymm_a]; exact hF_at
    refine ⟨φ.target ∩ φ.symm ⁻¹' U, φ.symm,
      φ.isOpen_inter_preimage_symm hU,
      ⟨hFa_tgt, by show φ.symm (F a) ∈ U; rw [hsymm_a]; exact ha⟩,
      hsymm_smooth, ?_⟩
    rintro x ⟨hx_tgt, hx_U⟩
    refine ⟨hx_U, ?_⟩
    rw [← hcoe]
    exact φ.right_inv hx_tgt

  let bump1D : ℝ → ℝ → ℝ → ℝ :=
    fun r_in r_out t => 1 - Real.smoothTransition ((t - r_in) / (r_out - r_in))

  have bump1D_props :
      ∀ {r_in r_out : ℝ}, r_in < r_out →
        ContDiff ℝ (⊤ : ℕ∞) (bump1D r_in r_out) ∧
        (∀ t : ℝ, 0 ≤ bump1D r_in r_out t ∧ bump1D r_in r_out t ≤ 1) ∧
        (∀ t : ℝ, t ≤ r_in → bump1D r_in r_out t = 1) ∧
        (∀ t : ℝ, r_out ≤ t → bump1D r_in r_out t = 0) := by
    intro r_in r_out hlt
    have hpos : 0 < r_out - r_in := by linarith
    refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
              ((contDiff_id.sub contDiff_const).div_const (r_out - r_in))),
            fun t => ⟨by linarith [Real.smoothTransition.le_one ((t - r_in) / (r_out - r_in))],
                      by linarith [Real.smoothTransition.nonneg ((t - r_in) / (r_out - r_in))]⟩,
            fun t ht => ?_, fun t ht => ?_⟩
    · dsimp [bump1D]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpos))]
      ring
    · dsimp [bump1D]
      rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hpos).mpr (by linarith))]
      ring

  have isOpen_openDisk2 : ∀ R : ℝ, IsOpen (openDisk2 R) := fun R =>
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have lift_tube_bump :
      ∀ {K : Knot} {m : ℤ} {τ : ℝ × (ℝ × ℝ) → R3} {B : Set (ℝ × ℝ)} {b : ℝ × ℝ → ℝ},
        IsFramedTube K m τ →
        IsCompact B →
        B ⊆ openDisk2 1 →
        ContDiff ℝ (⊤ : ℕ∞) b →
        (∀ w : ℝ × ℝ, 0 ≤ b w ∧ b w ≤ 1) →
        (∀ w : ℝ × ℝ, w ∉ B → b w = 0) →
        ∃ χ : R3 → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) χ ∧
          (∀ x : R3, 0 ≤ χ x ∧ χ x ≤ 1) ∧
          (∀ θ : ℝ, ∀ w ∈ openDisk2 1, χ (τ (θ, w)) = b w) ∧
          (∀ x : R3, x ∉ τ '' Set.prod (Set.Icc 0 (2 * Real.pi)) B → χ x = 0) := by
    intro K m τ B b hτ hB_comp hB_sub hb_smooth hb_bds hb_out
    classical
    let D_dom : Set (ℝ × (ℝ × ℝ)) := Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)
    let χ : R3 → ℝ := fun x =>
      if hx : ∃ p ∈ D_dom, τ p = x then b (Classical.choose hx).2 else 0
    have hχ_bds : ∀ x : R3, 0 ≤ χ x ∧ χ x ≤ 1 := by
      intro x
      dsimp [χ]
      split_ifs with hx
      · exact hb_bds _
      · exact ⟨le_refl 0, zero_le_one⟩
    have hχ_eval : ∀ θ : ℝ, ∀ w ∈ openDisk2 1, χ (τ (θ, w)) = b w := by
      intro θ w hw
      obtain ⟨k, hθ₀_Ico, hθ_eq⟩ := mod_two_pi θ
      set θ₀ := θ - (k : ℝ) * (2 * Real.pi)
      have hper : τ (θ₀, w) = τ (θ, w) := by
        rw [hθ_eq, periodic_int τ hτ.2.1 k θ₀ w]
      have hx : ∃ p ∈ D_dom, τ p = τ (θ, w) := ⟨(θ₀, w), ⟨hθ₀_Ico, hw⟩, hper⟩
      have hχ_eq : χ (τ (θ, w)) = b (Classical.choose hx).2 := dif_pos hx
      obtain ⟨hp_mem, hp_eq⟩ := Classical.choose_spec hx
      have hp_eq_0 : Classical.choose hx = (θ₀, w) :=
        hτ.2.2.2.1 hp_mem ⟨hθ₀_Ico, hw⟩ (hp_eq.trans hper.symm)
      rw [hχ_eq, hp_eq_0]
    let C : Set R3 := τ '' Set.prod (Set.Icc 0 (2 * Real.pi)) B
    have hC_closed : IsClosed C :=
      ((isCompact_Icc.prod hB_comp).image hτ.1.continuous).isClosed
    have hχ_out : ∀ x : R3, x ∉ C → χ x = 0 := by
      intro x hx_not
      dsimp [χ]
      split_ifs with hx
      · obtain ⟨⟨hp_Ico, _⟩, hp_eq⟩ := Classical.choose_spec hx
        apply hb_out
        intro hpB
        exact hx_not ⟨Classical.choose hx, ⟨⟨hp_Ico.1, le_of_lt hp_Ico.2⟩, hpB⟩, hp_eq⟩
      · rfl
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
      rw [contDiff_iff_contDiffAt]
      intro x₀
      by_cases hx₀ : x₀ ∈ C
      · rcases hx₀ with ⟨⟨θ₀, w₀⟩, ⟨_, hw₀B⟩, rfl⟩
        have hw₀ : w₀ ∈ openDisk2 1 := hB_sub hw₀B
        have hU_open : IsOpen (Set.prod (Set.univ : Set ℝ) (openDisk2 1)) :=
          IsOpen.prod isOpen_univ (isOpen_openDisk2 1)
        obtain ⟨W, g_inv, hW_open, hx₀_W, hg_smooth, hg_spec⟩ :=
          local_chart_inv τ (Set.prod Set.univ (openDisk2 1)) (θ₀, w₀)
            hτ.1 hU_open ⟨trivial, hw₀⟩ (hτ.2.2.2.2.1 θ₀ w₀ hw₀)
        have h_loc_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => b (g_inv x).2) (τ (θ₀, w₀)) :=
          hb_smooth.contDiffAt.comp (τ (θ₀, w₀))
            (contDiff_snd.contDiffAt.comp (τ (θ₀, w₀)) hg_smooth)
        refine h_loc_smooth.congr_of_eventuallyEq ?_
        filter_upwards [hW_open.mem_nhds hx₀_W] with x hxW
        obtain ⟨⟨_, hgx_disk⟩, hgx_eq⟩ := hg_spec x hxW
        calc χ x = χ (τ ((g_inv x).1, (g_inv x).2)) := by rw [Prod.mk.eta, hgx_eq]
          _ = b (g_inv x).2 := hχ_eval (g_inv x).1 (g_inv x).2 hgx_disk
      · have h_zero_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : R3 => (0 : ℝ)) x₀ := contDiffAt_const
        refine h_zero_smooth.congr_of_eventuallyEq ?_
        filter_upwards [hC_closed.isOpen_compl.mem_nhds hx₀] with x hx_compl
        exact hχ_out x hx_compl
    exact ⟨χ, hχ_smooth, hχ_bds, hχ_eval, hχ_out⟩

  
  obtain ⟨hb1_1D_smooth, hb1_1D_bds, hb1_1D_in, hb1_1D_out⟩ :=
    bump1D_props (show ((1 / 2 : ℝ) ^ 2) < (3 / 4 : ℝ) ^ 2 by norm_num)
  let b₁ : ℝ × ℝ → ℝ := fun w => bump1D ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (w.1 ^ 2 + w.2 ^ 2)
  have hb₁_smooth : ContDiff ℝ (⊤ : ℕ∞) b₁ :=
    hb1_1D_smooth.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  obtain ⟨χ₁, hχ₁_smooth, hχ₁_bds, hχ₁_eval, hχ₁_out⟩ :=
    lift_tube_bump hT₁ hDisk34_comp
      (fun w hw => by
        have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2; nlinarith)
      hb₁_smooth (fun w => hb1_1D_bds _)
      (fun w hw => hb1_1D_out _ (le_of_not_ge hw))

  
  obtain ⟨hb2_1D_smooth, hb2_1D_bds, hb2_1D_in, hb2_1D_out⟩ :=
    bump1D_props (show ((1 / 16 : ℝ) ^ 2) < (1 / 8 : ℝ) ^ 2 by norm_num)
  let b₂ : ℝ × ℝ → ℝ :=
    fun w => bump1D ((1 / 16 : ℝ) ^ 2) ((1 / 8 : ℝ) ^ 2) ((w.1 - 1 / 4) ^ 2 + w.2 ^ 2)
  have hb₂_smooth : ContDiff ℝ (⊤ : ℕ∞) b₂ :=
    hb2_1D_smooth.comp (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2))
  obtain ⟨χ₂, hχ₂_smooth, hχ₂_bds, hχ₂_eval, hχ₂_out⟩ :=
    lift_tube_bump hT₂ hDiskShift_comp hDiskShift_sub_open1
      hb₂_smooth (fun w => hb2_1D_bds _)
      (fun w hw => hb2_1D_out _ (le_of_not_ge hw))

  
  obtain ⟨hbu_s, hbu_bds, hbu_in, hbu_out⟩ :=
    bump1D_props (show ((9 / 8 : ℝ) ^ 2) < (5 / 4 : ℝ) ^ 2 by norm_num)
  obtain ⟨hbv_s, hbv_bds, hbv_in, hbv_out⟩ :=
    bump1D_props (show ((27 / 32 : ℝ) ^ 2) < (7 / 8 : ℝ) ^ 2 by norm_num)
  obtain ⟨hbz_s, hbz_bds, hbz_in, hbz_out⟩ :=
    bump1D_props (show ((1 / 4 : ℝ) ^ 2) < (1 / 2 : ℝ) ^ 2 by norm_num)
  let b_box : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    bump1D ((9 / 8 : ℝ) ^ 2) ((5 / 4 : ℝ) ^ 2) (p.1 ^ 2) *
    bump1D ((27 / 32 : ℝ) ^ 2) ((7 / 8 : ℝ) ^ 2) (p.2.1 ^ 2) *
    bump1D ((1 / 4 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) (p.2.2 ^ 2)
  have hb_box_smooth : ContDiff ℝ (⊤ : ℕ∞) b_box :=
    ((hbu_s.comp (contDiff_fst.pow 2)).mul
      (hbv_s.comp ((contDiff_fst.comp contDiff_snd).pow 2))).mul
      (hbz_s.comp ((contDiff_snd.comp contDiff_snd).pow 2))
  have hb_box_bds : ∀ p : ℝ × (ℝ × ℝ), 0 ≤ b_box p ∧ b_box p ≤ 1 := by
    intro p
    obtain ⟨hu0, hu1⟩ := hbu_bds (p.1 ^ 2)
    obtain ⟨hv0, hv1⟩ := hbv_bds (p.2.1 ^ 2)
    obtain ⟨hz0, hz1⟩ := hbz_bds (p.2.2 ^ 2)
    exact ⟨mul_nonneg (mul_nonneg hu0 hv0) hz0,
           mul_le_one₀ (mul_le_one₀ hu1 hv0 hv1) hz0 hz1⟩
  have hb_box_out : ∀ p : ℝ × (ℝ × ℝ), p ∉ K_box → b_box p = 0 := by
    rintro ⟨u, v, z⟩ hp_not
    by_cases hu : u ∈ Set.Icc (-5 / 4 : ℝ) (5 / 4)
    · by_cases hv : v ∈ Set.Icc (-7 / 8 : ℝ) (7 / 8)
      · have hz : z ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun hz => hp_not ⟨hu, hv, hz⟩
        have hz_sq : (1 / 2 : ℝ) ^ 2 ≤ z ^ 2 := by
          by_cases hlo : -1 / 2 ≤ z
          · have hhi : 1 / 2 < z := lt_of_not_ge (fun h => hz ⟨hlo, h⟩)
            nlinarith
          · have hlo' : z < -1 / 2 := lt_of_not_ge hlo
            nlinarith
        dsimp [b_box]
        rw [hbz_out (z ^ 2) hz_sq, mul_zero]
      · have hv_sq : (7 / 8 : ℝ) ^ 2 ≤ v ^ 2 := by
          by_cases hlo : -7 / 8 ≤ v
          · have hhi : 7 / 8 < v := lt_of_not_ge (fun h => hv ⟨hlo, h⟩)
            nlinarith
          · have hlo' : v < -7 / 8 := lt_of_not_ge hlo
            nlinarith
        dsimp [b_box]
        rw [hbv_out (v ^ 2) hv_sq, mul_zero, zero_mul]
    · have hu_sq : (5 / 4 : ℝ) ^ 2 ≤ u ^ 2 := by
        by_cases hlo : -5 / 4 ≤ u
        · have hhi : 5 / 4 < u := lt_of_not_ge (fun h => hu ⟨hlo, h⟩)
          nlinarith
        · have hlo' : u < -5 / 4 := lt_of_not_ge hlo
          nlinarith
      dsimp [b_box]
      rw [hbu_out (u ^ 2) hu_sq, zero_mul, zero_mul]

  have hχ_box_exists :
      ∃ χ_box : R3 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) χ_box ∧
        (∀ x : R3, 0 ≤ χ_box x ∧ χ_box x ≤ 1) ∧
        (∀ p ∈ openBandBox3, χ_box (β_box p) = b_box p) ∧
        (∀ x : R3, x ∉ β_box '' K_box → χ_box x = 0) := by
    classical
    let χ_box : R3 → ℝ := fun x =>
      if hx : ∃ p ∈ openBandBox3, β_box p = x then b_box (Classical.choose hx) else 0
    have hχ_bds : ∀ x : R3, 0 ≤ χ_box x ∧ χ_box x ≤ 1 := by
      intro x
      dsimp [χ_box]
      split_ifs with hx
      · exact hb_box_bds _
      · exact ⟨le_refl 0, zero_le_one⟩
    have hχ_eval : ∀ p ∈ openBandBox3, χ_box (β_box p) = b_box p := by
      intro p hp
      have hx : ∃ q ∈ openBandBox3, β_box q = β_box p := ⟨p, hp, rfl⟩
      have h_eq : χ_box (β_box p) = b_box (Classical.choose hx) := dif_pos hx
      obtain ⟨hq_mem, hq_eq⟩ := Classical.choose_spec hx
      rw [h_eq, hβ_inj hq_mem hp hq_eq]
    have hCbox_closed : IsClosed (β_box '' K_box) :=
      (hKbox_comp.image hβ_smooth.continuous).isClosed
    have hχ_out : ∀ x : R3, x ∉ β_box '' K_box → χ_box x = 0 := by
      intro x hx_not
      dsimp [χ_box]
      split_ifs with hx
      · obtain ⟨_, hp_eq⟩ := Classical.choose_spec hx
        exact hb_box_out _ (fun hpK => hx_not ⟨Classical.choose hx, hpK, hp_eq⟩)
      · rfl
    have hOpenBox : IsOpen openBandBox3 :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_box := by
      rw [contDiff_iff_contDiffAt]
      intro x₀
      by_cases hx₀ : x₀ ∈ β_box '' K_box
      · rcases hx₀ with ⟨p₀, hp₀K, rfl⟩
        have hp₀ : p₀ ∈ openBandBox3 := hKbox_sub_open hp₀K
        obtain ⟨W, g_inv, hW_open, hx₀_W, hg_smooth, hg_spec⟩ :=
          local_chart_inv β_box openBandBox3 p₀ hβ_smooth hOpenBox hp₀ (hβ_det p₀ hp₀)
        have h_loc_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => b_box (g_inv x)) (β_box p₀) :=
          hb_box_smooth.contDiffAt.comp (β_box p₀) hg_smooth
        refine h_loc_smooth.congr_of_eventuallyEq ?_
        filter_upwards [hW_open.mem_nhds hx₀_W] with x hxW
        obtain ⟨hgx_mem, hgx_eq⟩ := hg_spec x hxW
        calc χ_box x = χ_box (β_box (g_inv x)) := by rw [hgx_eq]
          _ = b_box (g_inv x) := hχ_eval (g_inv x) hgx_mem
      · have h_zero_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : R3 => (0 : ℝ)) x₀ := contDiffAt_const
        refine h_zero_smooth.congr_of_eventuallyEq ?_
        filter_upwards [hCbox_closed.isOpen_compl.mem_nhds hx₀] with x hx_compl
        exact hχ_out x hx_compl
    exact ⟨χ_box, hχ_smooth, hχ_bds, hχ_eval, hχ_out⟩

  obtain ⟨χ_box, hχ_box_smooth, hχ_box_bds, hχ_box_eval, hχ_box_out⟩ := hχ_box_exists

  let χ_supp : R3 → ℝ := fun x => 1 - (1 - χ₁ x) * (1 - χ₂ x) * (1 - χ_box x)
  have hχ_supp_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_supp :=
    contDiff_const.sub
      (((contDiff_const.sub hχ₁_smooth).mul (contDiff_const.sub hχ₂_smooth)).mul
        (contDiff_const.sub hχ_box_smooth))
  have hχ_supp_bds : ∀ x : R3, 0 ≤ χ_supp x ∧ χ_supp x ≤ 1 := by
    intro x
    obtain ⟨h10, h11⟩ := hχ₁_bds x
    obtain ⟨h20, h21⟩ := hχ₂_bds x
    obtain ⟨h30, h31⟩ := hχ_box_bds x
    have ha1 : 0 ≤ 1 - χ₁ x ∧ 1 - χ₁ x ≤ 1 := ⟨by linarith, by linarith⟩
    have ha2 : 0 ≤ 1 - χ₂ x ∧ 1 - χ₂ x ≤ 1 := ⟨by linarith, by linarith⟩
    have ha3 : 0 ≤ 1 - χ_box x ∧ 1 - χ_box x ≤ 1 := ⟨by linarith, by linarith⟩
    have hprod0 : 0 ≤ (1 - χ₁ x) * (1 - χ₂ x) * (1 - χ_box x) :=
      mul_nonneg (mul_nonneg ha1.1 ha2.1) ha3.1
    have hprod1 : (1 - χ₁ x) * (1 - χ₂ x) * (1 - χ_box x) ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ ha1.2 ha2.1 ha2.2) ha3.1 ha3.2
    exact ⟨by dsimp [χ_supp]; linarith, by dsimp [χ_supp]; linarith⟩
  have hχ_supp_core : ∀ x ∈ U_core, χ_supp x = 1 := by
    rintro x ((⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩ | ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩) | ⟨⟨u, v, z⟩, ⟨hu, hv, hz⟩, rfl⟩)
    · have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := hw
      have hw1 : w ∈ openDisk2 1 := show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 by nlinarith
      have h1 : χ₁ (τ₁ (θ, w)) = 1 := by
        rw [hχ₁_eval θ w hw1]; exact hb1_1D_in _ hw'
      dsimp [χ_supp]; rw [h1]; ring
    · have hw' : (w.1 - 1 / 4) ^ 2 + w.2 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := hw
      have hw1 : w ∈ openDisk2 1 :=
        hDiskShift_sub_open1 (show (w.1 - 1 / 4) ^ 2 + w.2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 by nlinarith)
      have h2 : χ₂ (τ₂ (θ, w)) = 1 := by
        rw [hχ₂_eval θ w hw1]; exact hb2_1D_in _ hw'
      dsimp [χ_supp]; rw [h2]; ring
    · have hp_open : (u, (v, z)) ∈ openBandBox3 :=
        ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
         ⟨by linarith [hv.1], by linarith [hv.2]⟩,
         ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
      have hu_sq : u ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
      have hv_sq : v ^ 2 ≤ (27 / 32 : ℝ) ^ 2 := by nlinarith [hv.1, hv.2]
      have hz_sq : z ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hz.1, hz.2]
      have h3 : χ_box (β_box (u, (v, z))) = 1 := by
        rw [hχ_box_eval (u, (v, z)) hp_open]
        dsimp [b_box]
        rw [hbu_in _ hu_sq, hbv_in _ hv_sq, hbz_in _ hz_sq]
        ring
      dsimp [χ_supp]; rw [h3]; ring
  have hχ_supp_out : ∀ x : R3, x ∉ K_supp → χ_supp x = 0 := by
    intro x hx_not
    have hx1 : χ₁ x = 0 := hχ₁_out x (fun h => hx_not (Or.inl (Or.inl h)))
    have hx2 : χ₂ x = 0 := hχ₂_out x (fun h => hx_not (Or.inl (Or.inr h)))
    have hx3 : χ_box x = 0 := hχ_box_out x (fun h => hx_not (Or.inr h))
    dsimp [χ_supp]; rw [hx1, hx2, hx3]; ring

  
  have collar_slab7 :
      ∀ (x : R3) (s : ℝ), x ∉ rbgTorus3 → s ∈ Set.Ioo (-7 : ℝ) 0 → (x, s) ∈ rbgHalf4 := by
    intro x s hx ⟨hs_gt, hs_lt⟩
    refine ⟨hs_lt, fun u hu => ?_⟩
    by_contra h_le
    rw [not_lt] at h_le
    have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
    have hx2_sq : (x 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2),
        sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx2_abs : |x 2| ≤ 1 / 16 := by
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (x 2 + 1 / 16)],
             by nlinarith [sq_nonneg (x 2 - 1 / 16)]⟩
    have h_vert : s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) ≤ 1 / 16 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2),
        sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) - 1 / 16)]
    have hu_lo : (911 / 1024 : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 := by linarith
    have h_dxy : (x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2 ≤ 1 / 256 := by
      nlinarith [sq_nonneg (x 2), sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      nlinarith [sq_nonneg (u.1 + 15 * (x 0 - u.1)), sq_nonneg (u.2 + 15 * (x 1 - u.2))]
    have hx_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (u.1 - 8 * (x 0 - u.1)), sq_nonneg (u.2 - 8 * (x 1 - u.2))]
    exact hx ⟨hx_lo, hx_hi, hx2_abs⟩

  let g_bump : ℝ → ℝ := fun t => Real.smoothTransition (t + 7) - Real.smoothTransition (t + 3)
  let J : ℝ → ℝ := fun s => intervalIntegral g_bump (-7) s MeasureTheory.volume

  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g_bump :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  have hg_cont : Continuous g_bump := hg_smooth.continuous
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g_bump t := fun t =>
    sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
  have hg_le_one : ∀ t : ℝ, g_bump t ≤ 1 := fun t => by
    dsimp [g_bump]
    linarith [Real.smoothTransition.le_one (t + 7), Real.smoothTransition.nonneg (t + 3)]
  have hg_zero_left : ∀ t : ℝ, t ≤ -7 → g_bump t = 0 := by
    intro t ht
    dsimp [g_bump]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  have hg_zero_right : ∀ t : ℝ, -2 ≤ t → g_bump t = 0 := by
    intro t ht
    dsimp [g_bump]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]

  have hJ_deriv : ∀ s : ℝ, HasDerivAt J (g_bump s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (-7) s)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
      hg_cont.continuousAt
  have hJ_diff : Differentiable ℝ J := fun s => (hJ_deriv s).differentiableAt
  have hJ_deriv_eq : deriv J = g_bump := funext fun s => (hJ_deriv s).deriv
  have hJ_smooth : ContDiff ℝ (⊤ : ℕ∞) J := by
    have htop : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    rw [← htop, contDiff_succ_iff_deriv]
    exact ⟨hJ_diff, by simp, hJ_deriv_eq.symm ▸ hg_smooth⟩

  have hJ_le_neg7 : ∀ s : ℝ, s ≤ -7 → J s = 0 := by
    intro s hs
    dsimp [J]
    rw [intervalIntegral.integral_symm]
    have hzero : intervalIntegral g_bump s (-7) MeasureTheory.volume =
        intervalIntegral (fun _ => (0 : ℝ)) s (-7) MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs] at ht
      exact hg_zero_left t ht.2
    rw [hzero, intervalIntegral.integral_zero, neg_zero]

  have hJ_at_neg2 : J (-2) = 4 := by
    have hst_cont : Continuous Real.smoothTransition :=
      (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).continuous
    have hsub : J (-2) =
        intervalIntegral (fun t => Real.smoothTransition (t + 7)) (-7) (-2) MeasureTheory.volume -
        intervalIntegral (fun t => Real.smoothTransition (t + 3)) (-7) (-2) MeasureTheory.volume :=
      intervalIntegral.integral_sub
        ((hst_cont.comp (continuous_id.add continuous_const)).intervalIntegrable (-7) (-2))
        ((hst_cont.comp (continuous_id.add continuous_const)).intervalIntegrable (-7) (-2))
    have hsh1 : intervalIntegral (fun t => Real.smoothTransition (t + 7)) (-7) (-2) MeasureTheory.volume =
        intervalIntegral Real.smoothTransition 0 5 MeasureTheory.volume := by
      rw [intervalIntegral.integral_comp_add_right]
      norm_num
    have hsh2 : intervalIntegral (fun t => Real.smoothTransition (t + 3)) (-7) (-2) MeasureTheory.volume =
        intervalIntegral Real.smoothTransition (-4) 1 MeasureTheory.volume := by
      rw [intervalIntegral.integral_comp_add_right]
      norm_num
    have hsp1 : intervalIntegral Real.smoothTransition 0 5 MeasureTheory.volume =
        intervalIntegral Real.smoothTransition 0 1 MeasureTheory.volume +
        intervalIntegral Real.smoothTransition 1 5 MeasureTheory.volume :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hst_cont.intervalIntegrable 0 1) (hst_cont.intervalIntegrable 1 5)).symm
    have hsp2 : intervalIntegral Real.smoothTransition (-4) 1 MeasureTheory.volume =
        intervalIntegral Real.smoothTransition (-4) 0 MeasureTheory.volume +
        intervalIntegral Real.smoothTransition 0 1 MeasureTheory.volume :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hst_cont.intervalIntegrable (-4) 0) (hst_cont.intervalIntegrable 0 1)).symm
    have h15 : intervalIntegral Real.smoothTransition 1 5 MeasureTheory.volume = 4 := by
      have hc : intervalIntegral Real.smoothTransition 1 5 MeasureTheory.volume =
          intervalIntegral (fun _ => (1 : ℝ)) 1 5 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)] at hu
        exact Real.smoothTransition.one_of_one_le hu.1
      rw [hc, intervalIntegral.integral_const]
      simp; norm_num
    have hm40 : intervalIntegral Real.smoothTransition (-4) 0 MeasureTheory.volume = 0 := by
      have hc : intervalIntegral Real.smoothTransition (-4) 0 MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) (-4) 0 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (-4 : ℝ) ≤ 0)] at hu
        exact Real.smoothTransition.zero_of_nonpos hu.2
      rw [hc, intervalIntegral.integral_zero]
    rw [hsub, hsh1, hsh2, hsp1, hsp2, h15, hm40]
    ring

  have hJ_ge_neg2 : ∀ s : ℝ, -2 ≤ s → J s = 4 := by
    intro s hs
    have hsp : J s = J (-2) + intervalIntegral g_bump (-2) s MeasureTheory.volume :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-7) (-2)) (hg_cont.intervalIntegrable (-2) s)).symm
    have htail : intervalIntegral g_bump (-2) s MeasureTheory.volume = 0 := by
      have hc : intervalIntegral g_bump (-2) s MeasureTheory.volume =
          intervalIntegral (fun _ => (0 : ℝ)) (-2) s MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs] at ht
        exact hg_zero_right t ht.1
      rw [hc, intervalIntegral.integral_zero]
    rw [hsp, hJ_at_neg2, htail, add_zero]

  let κ : ℝ → ℝ → ℝ := fun c s => s - (1 / 2) * c * J s
  have hκ_deriv : ∀ c s : ℝ, HasDerivAt (κ c) (1 - (1 / 2) * c * g_bump s) s := fun c s =>
    (hasDerivAt_id s).sub ((hJ_deriv s).const_mul ((1 / 2) * c))
  have hκ_deriv_ge_half :
      ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 → ∀ s : ℝ, 1 / 2 ≤ 1 - (1 / 2) * c * g_bump s := by
    intro c ⟨hc0, hc1⟩ s
    have hcg : c * g_bump s ≤ 1 := mul_le_one₀ hc1 (hg_nonneg s) (hg_le_one s)
    linarith
  have hκ_strictMono : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 → StrictMono (κ c) := by
    intro c hc
    apply strictMono_of_deriv_pos
    intro s
    rw [(hκ_deriv c s).deriv]
    linarith [hκ_deriv_ge_half hc s]

  let ψ_supp : R3 × ℝ → R3 × ℝ := fun q => (q.1, κ (χ_supp q.1) q.2)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_supp :=
    contDiff_fst.prodMk
      (contDiff_snd.sub
        (((contDiff_const.mul (hχ_supp_smooth.comp contDiff_fst))).mul
          (hJ_smooth.comp contDiff_snd)))
  have hψ_inj : Function.Injective ψ_supp := by
    rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ hEq
    have hx : x₁ = x₂ := (Prod.mk.inj hEq).1
    subst hx
    have hs : s₁ = s₂ := (hκ_strictMono (hχ_supp_bds x₁)).injective (Prod.mk.inj hEq).2
    exact Prod.ext rfl hs

  have hψ_diff_bij :
      ∀ q : R3 × ℝ, DifferentiableAt ℝ ψ_supp q ∧ Function.Bijective (fderiv ℝ ψ_supp q) := by
    intro q
    have hd_ψ : DifferentiableAt ℝ ψ_supp q := hψ_smooth.contDiffAt.differentiableAt (by simp)
    set L_q := fderiv ℝ ψ_supp q
    have hfst : ∀ v : R3 × ℝ, (L_q v).1 = v.1 := by
      have h1 : HasFDerivAt (Prod.fst ∘ ψ_supp)
          ((ContinuousLinearMap.fst ℝ R3 ℝ).comp L_q) q :=
        hasFDerivAt_fst.comp q hd_ψ.hasFDerivAt
      have h2 : HasFDerivAt (Prod.fst ∘ ψ_supp) (ContinuousLinearMap.fst ℝ R3 ℝ) q :=
        hasFDerivAt_fst
      have heq := h1.unique h2
      intro v
      exact DFunLike.congr_fun heq v
    let ι : ℝ → R3 × ℝ := fun t => (q.1, t)
    have hι : HasDerivAt ι ((0 : R3), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have h_vert1 : HasDerivAt (ψ_supp ∘ ι) (L_q ((0 : R3), (1 : ℝ))) q.2 :=
      hd_ψ.hasFDerivAt.comp_hasDerivAt q.2 hι
    have h_vert2 : HasDerivAt (ψ_supp ∘ ι)
        ((0 : R3), 1 - (1 / 2) * χ_supp q.1 * g_bump q.2) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hκ_deriv (χ_supp q.1) q.2)
    have hL_e : L_q ((0 : R3), (1 : ℝ)) =
        ((0 : R3), 1 - (1 / 2) * χ_supp q.1 * g_bump q.2) := h_vert1.unique h_vert2
    have ha_pos : 0 < (L_q ((0 : R3), (1 : ℝ))).2 := by
      rw [hL_e]
      linarith [hκ_deriv_ge_half (hχ_supp_bds q.1) q.2]
    have ha_ne : (L_q ((0 : R3), (1 : ℝ))).2 ≠ 0 := ne_of_gt ha_pos
    refine ⟨hd_ψ, ⟨?_, ?_⟩⟩
    · intro u v huv
      have hsub : L_q (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hd1 : (u - v).1 = 0 := by rw [← hfst (u - v), hsub]; rfl
      have hvec : u - v = (u - v).2 • ((0 : R3), (1 : ℝ)) := by
        ext
        · simp [hd1]
        · simp
      rw [hvec, map_smul] at hsub
      have hd2_mul : (u - v).2 * (L_q ((0 : R3), (1 : ℝ))).2 = 0 := by
        simpa using congrArg Prod.snd hsub
      have hd2 : (u - v).2 = 0 := (mul_eq_zero.mp hd2_mul).resolve_right ha_ne
      exact sub_eq_zero.mp (Prod.ext hd1 hd2)
    · intro y
      let t_val : ℝ := (y.2 - (L_q (y.1, 0)).2) / (L_q ((0 : R3), (1 : ℝ))).2
      refine ⟨(y.1, t_val), ?_⟩
      have hsplit : (y.1, t_val) = (y.1, (0 : ℝ)) + t_val • ((0 : R3), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, map_add, map_smul]
      ext i
      · simp [hfst (y.1, 0), hL_e]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        dsimp [t_val]
        field_simp [ha_ne]
        ring

  have hK_disj_tor : Disjoint K_supp rbgTorus3 := Disjoint.mono_right hTorusAvoid hK_avoid

  have hψ_maps : Set.MapsTo ψ_supp rbgHalf4 rbgHalf4 := by
    intro q hq
    set c := χ_supp q.1
    by_cases hc0 : c = 0
    · have hfix : ψ_supp q = q := by
        dsimp [ψ_supp, κ]
        rw [show χ_supp q.1 = 0 from hc0]
        ext <;> simp
      rw [hfix]
      exact hq
    · by_cases hq7 : q.2 ≤ -7
      · have hfix : ψ_supp q = q := by
          dsimp [ψ_supp, κ]
          rw [hJ_le_neg7 q.2 hq7]
          ext <;> simp
        rw [hfix]
        exact hq
      · have hq_gt7 : -7 < q.2 := lt_of_not_ge hq7
        have hq1_in_K : q.1 ∈ K_supp := by
          by_contra hnot
          exact hc0 (hχ_supp_out q.1 hnot)
        have hq1_not_tor : q.1 ∉ rbgTorus3 := Set.disjoint_left.mp hK_disj_tor hq1_in_K
        have hc_bds : c ∈ Set.Icc (0 : ℝ) 1 := hχ_supp_bds q.1
        have hc_pos : 0 < c := lt_of_le_of_ne hc_bds.1 (Ne.symm hc0)
        have h_mono := hκ_strictMono hc_bds
        have hκ_neg7 : κ c (-7) = -7 := by
          dsimp [κ]; rw [hJ_le_neg7 (-7) (le_refl (-7))]; ring
        have hκ_0 : κ c 0 = -2 * c := by
          dsimp [κ]; rw [hJ_ge_neg2 0 (by norm_num)]; ring
        have h_lo : -7 < κ c q.2 := by rw [← hκ_neg7]; exact h_mono hq_gt7
        have h_hi : κ c q.2 < 0 := by
          have hlt0 : κ c q.2 < κ c 0 := h_mono hq.1
          rw [hκ_0] at hlt0
          linarith
        exact collar_slab7 q.1 (κ c q.2) hq1_not_tor ⟨h_lo, h_hi⟩

  let f₀' : R3 × ℝ → R3 × ℝ := f₀ ∘ ψ_supp
  rcases hH₂ with ⟨_, _, hf₀_reg, _, _, _⟩

  have hf₀'_reg :
      ContDiffOn ℝ (⊤ : ℕ∞) f₀' rbgHalf4 ∧
      Set.InjOn f₀' rbgHalf4 ∧
      ∀ q ∈ rbgHalf4, DifferentiableAt ℝ f₀' q ∧ Function.Bijective (fderiv ℝ f₀' q) := by
    refine ⟨hf₀_reg.1.comp hψ_smooth.contDiffOn hψ_maps,
            hf₀_reg.2.1.comp hψ_inj.injOn hψ_maps, ?_⟩
    intro q hq
    obtain ⟨hd_ψ, hbij_ψ⟩ := hψ_diff_bij q
    obtain ⟨hd_f₀, hbij_f₀⟩ := hf₀_reg.2.2 (ψ_supp q) (hψ_maps hq)
    have hComp : HasFDerivAt f₀' ((fderiv ℝ f₀ (ψ_supp q)).comp (fderiv ℝ ψ_supp q)) q :=
      hd_f₀.hasFDerivAt.comp q hd_ψ.hasFDerivAt
    refine ⟨hComp.differentiableAt, ?_⟩
    rw [hComp.fderiv]
    exact hbij_f₀.comp hbij_ψ

  have hf₀'_eq : ∀ q ∈ rbgHalf4, q.1 ∉ K_supp → f₀' q = f₀ q := by
    intro q _ hq_not
    have hc0 : χ_supp q.1 = 0 := hχ_supp_out q.1 hq_not
    have hfix : ψ_supp q = q := by
      dsimp [ψ_supp, κ]; rw [hc0]; ext <;> simp
    change f₀ (ψ_supp q) = f₀ q
    rw [hfix]

  have hf₀'_sub : f₀' '' rbgHalf4 ⊆ f₀ '' rbgHalf4 := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨ψ_supp q, hψ_maps hq, rfl⟩

  have hCore_half4 : ∀ x ∈ U_core, ∀ s ∈ Set.Ioo (-7 : ℝ) 0, (x, s) ∈ rbgHalf4 := by
    intro x hx s hs
    exact collar_slab7 x s (Set.disjoint_left.mp hK_disj_tor (hCore_sub hx)) hs

  have hf₀'_shift : ∀ x ∈ U_core, ∀ s ∈ Set.Ioo (-2 : ℝ) 0, f₀' (x, s) = f₀ (x, s - 2) := by
    intro x hx s ⟨hs_lo, _⟩
    change f₀ (x, κ (χ_supp x) s) = f₀ (x, s - 2)
    congr 1
    ext
    · rfl
    · dsimp [κ]
      rw [hχ_supp_core x hx, hJ_ge_neg2 s (le_of_lt hs_lo)]
      ring

  have hf₀'_vac : ∀ q ∈ rbgHalf4, ∀ x ∈ U_core, ∀ s ∈ Set.Ico (-2 : ℝ) 0, f₀' q ≠ f₀ (x, s) := by
    intro q hq x hx s ⟨hs_lo, hs_hi⟩ hEq
    have hxs_mem : (x, s) ∈ rbgHalf4 := hCore_half4 x hx s ⟨by linarith, hs_hi⟩
    have hψ_eq : ψ_supp q = (x, s) := hf₀_reg.2.1 (hψ_maps hq) hxs_mem hEq
    have hq1_eq : q.1 = x := (Prod.mk.inj hψ_eq).1
    have hs_eq : κ (χ_supp q.1) q.2 = s := (Prod.mk.inj hψ_eq).2
    rw [hq1_eq, hχ_supp_core x hx] at hs_eq
    have hlt_0 : κ 1 q.2 < κ 1 0 :=
      hκ_strictMono (⟨zero_le_one, le_refl 1⟩ : (1 : ℝ) ∈ Set.Icc 0 1) hq.1
    have hκ1_0 : κ 1 0 = -2 := by
      dsimp [κ]; rw [hJ_ge_neg2 0 (by norm_num)]; ring
    linarith

  
  have hH₂_ret' : HasRBGHandle K₂ m₂ τ₂_ret f₀' f₂_ret := by
    rcases hH₂_ret with ⟨hT_ret, hTor_ret, _, hf₂_ret_reg, hOv_ret, hQuot_ret⟩
    refine ⟨hT_ret, hTor_ret, hf₀'_reg, hf₂_ret_reg, ?_, ?_⟩
    · intro θ r ⟨hr1, hr2⟩ w hw
      have hw1 : w ∈ openDisk2 1 := by
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2; nlinarith
      have hx_mem : τ₂_ret (θ, w) ∈ τ₂_ret '' Set.prod Set.univ (openDisk2 1) :=
        ⟨(θ, w), ⟨trivial, hw1⟩, rfl⟩
      have hx_not_tor : τ₂_ret (θ, w) ∉ rbgTorus3 := Set.disjoint_left.mp hTor_ret hx_mem
      have hx_not_K : τ₂_ret (θ, w) ∉ K_supp := Set.disjoint_right.mp hDisj_K_ret hx_mem
      have hq_mem : (τ₂_ret (θ, w), 1 - r) ∈ rbgHalf4 :=
        collar_slab7 (τ₂_ret (θ, w)) (1 - r) hx_not_tor ⟨by linarith, by linarith⟩
      rw [hf₀'_eq (τ₂_ret (θ, w), 1 - r) hq_mem hx_not_K]
      exact hOv_ret θ r ⟨hr1, hr2⟩ w hw
    · intro q hq p hp hfp
      obtain ⟨q₀, hq₀, hfq₀⟩ := hf₀'_sub ⟨q, hq, rfl⟩
      exact hQuot_ret q₀ hq₀ p hp (hfq₀.trans hfp)

  have hDisj_f₀K_ret : Disjoint (f₀ '' {q ∈ rbgHalf4 | q.1 ∈ K_supp}) (f₂_ret '' handle2) := by
    rcases hH₂_ret with ⟨_, hTor_ret, _, _, hOv_ret, hQuot_ret⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q, ⟨hq_mem, hq_K⟩, rfl⟩ ⟨p, ⟨hp1, hp2⟩, hfp⟩
    have h_gt1 : 1 < p.1.1 ^ 2 + p.1.2 ^ 2 := hQuot_ret q hq_mem p ⟨hp1, hp2⟩ hfp.symm
    have h_lt4 : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 ^ 2 := hp1
    let z : ℂ := ⟨p.1.1, p.1.2⟩
    have hz_sq : ‖z‖ ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
    have hr_mem : ‖z‖ ∈ Set.Ioo (1 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
    have hp1_eq : p.1 = (‖z‖ * Real.cos z.arg, ‖z‖ * Real.sin z.arg) :=
      Prod.ext (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm
    have hp_eq : p = ((‖z‖ * Real.cos z.arg, ‖z‖ * Real.sin z.arg), p.2) :=
      Prod.ext hp1_eq rfl
    have hw1 : p.2 ∈ openDisk2 1 := by
      have hw' : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp2
      show p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ^ 2; nlinarith
    have hx_ret_mem : τ₂_ret (z.arg, p.2) ∈ τ₂_ret '' Set.prod Set.univ (openDisk2 1) :=
      ⟨(z.arg, p.2), ⟨trivial, hw1⟩, rfl⟩
    have hx_not_tor : τ₂_ret (z.arg, p.2) ∉ rbgTorus3 :=
      Set.disjoint_left.mp hTor_ret hx_ret_mem
    have hq'_mem : (τ₂_ret (z.arg, p.2), 1 - ‖z‖) ∈ rbgHalf4 :=
      collar_slab7 (τ₂_ret (z.arg, p.2)) (1 - ‖z‖) hx_not_tor
        ⟨by linarith [hr_mem.2], by linarith [hr_mem.1]⟩
    have hov_eq : f₂_ret p = f₀ (τ₂_ret (z.arg, p.2), 1 - ‖z‖) := by
      rw [hp_eq]
      exact hOv_ret z.arg ‖z‖ hr_mem p.2 hp2
    have hq_eq : q = (τ₂_ret (z.arg, p.2), 1 - ‖z‖) :=
      hf₀_reg.2.1 hq_mem hq'_mem (hfp.symm.trans hov_eq)
    have hq1_ret : q.1 ∈ τ₂_ret '' Set.prod Set.univ (openDisk2 1) := by
      rw [congrArg Prod.fst hq_eq]
      exact hx_ret_mem
    exact Set.disjoint_left.mp hDisj_K_ret hq_K hq1_ret

  exact ⟨f₀', hK_comp, hK_avoid, hCore_sub, hτ_sum_core, hDisj_K_ret,
    hH₂_ret, hH₂_ret', hDisj_f₀K_ret, hf₀'_reg, hf₀'_eq, hf₀'_sub,
    hCore_half4, hf₀'_shift, hf₀'_vac⟩

