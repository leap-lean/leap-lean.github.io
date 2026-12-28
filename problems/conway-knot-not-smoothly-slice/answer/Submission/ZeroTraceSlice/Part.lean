import ChallengeDeps
import Mathlib
import Submission.Shared.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem trace_charts_of_vertical_collar (K : Knot) (hK : HasVerticalCollarSliceDisk K) :
    ∃ τ : ℝ × (ℝ × ℝ) → R3,
    ∃ f₀ : R3 × ℝ → R3 × ℝ,
    ∃ f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ,
      UnlinkedZeroTraceData K τ f₀ f₂ ∧
      DisjointUpperDiskBounds K.curve (fun θ => τ (θ, (1 / 2, 0))) :=
by
  obtain ⟨D_vert, δ, hδ_pos, hδ_lt, hD_smooth, hD_inj, hD_imm, hD_pos, hD_vert⟩ := hK
  have h_normSq4_eq_inner4 : ∀ p : R3 × ℝ, normSq4 p = inner4 p p := by
    intro p; unfold normSq4 inner4; rw [real_inner_self_eq_norm_sq]; ring
  have h_normSq4_nonneg : ∀ p : R3 × ℝ, 0 ≤ normSq4 p := by
    intro p; unfold normSq4; positivity
  have h_normSq4_eq_zero : ∀ p : R3 × ℝ, normSq4 p = 0 ↔ p = 0 := by
    intro p
    constructor
    · intro h0
      unfold normSq4 at h0
      have h1 : ‖p.1‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg p.2]) (sq_nonneg _)
      have h2 : p.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖p.1‖]) (sq_nonneg _)
      exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sq_eq_zero_iff.mp h2)
    · rintro rfl; unfold normSq4; simp
  have h_inner4_comm : ∀ p q : R3 × ℝ, inner4 p q = inner4 q p := by
    intro p q; unfold inner4; rw [real_inner_comm]; ring
  have h_inner4_add_left : ∀ a b q : R3 × ℝ, inner4 (a + b) q = inner4 a q + inner4 b q := by
    intro a b q; unfold inner4; rw [Prod.fst_add, Prod.snd_add, inner_add_left]; ring
  have h_inner4_sub_left : ∀ a b q : R3 × ℝ, inner4 (a - b) q = inner4 a q - inner4 b q := by
    intro a b q; unfold inner4; rw [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
  have h_inner4_smul_left : ∀ (c : ℝ) (a q : R3 × ℝ), inner4 (c • a) q = c * inner4 a q := by
    intro c a q; unfold inner4; rw [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring
  have h_normSq4_smul : ∀ (c : ℝ) (p : R3 × ℝ), normSq4 (c • p) = c ^ 2 * normSq4 p := by
    intro c p
    unfold normSq4
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_pow, mul_pow, sq_abs]
    ring
  have h_cs4 : ∀ p q : R3 × ℝ, (inner4 p q) ^ 2 ≤ normSq4 p * normSq4 q := by
    intro p q
    have habs : |inner4 p q| ≤ ‖p.1‖ * ‖q.1‖ + |p.2| * |q.2| := by
      unfold inner4
      calc |inner ℝ p.1 q.1 + p.2 * q.2|
        _ ≤ |inner ℝ p.1 q.1| + |p.2 * q.2| := abs_add_le _ _
        _ ≤ ‖p.1‖ * ‖q.1‖ + |p.2| * |q.2| := by
          rw [abs_mul]; exact add_le_add (abs_real_inner_le_norm p.1 q.1) (le_refl _)
    have hsq1 : (inner4 p q) ^ 2 ≤ (‖p.1‖ * ‖q.1‖ + |p.2| * |q.2|) ^ 2 := by
      rw [← sq_abs (inner4 p q)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (‖p.1‖ * ‖q.1‖ + |p.2| * |q.2|) ^ 2 ≤ normSq4 p * normSq4 q := by
      unfold normSq4
      rw [← sq_abs p.2, ← sq_abs q.2]
      have hdiff : (‖p.1‖ ^ 2 + |p.2| ^ 2) * (‖q.1‖ ^ 2 + |q.2| ^ 2) -
          (‖p.1‖ * ‖q.1‖ + |p.2| * |q.2|) ^ 2 = (‖p.1‖ * |q.2| - |p.2| * ‖q.1‖) ^ 2 := by ring
      linarith [sq_nonneg (‖p.1‖ * |q.2| - |p.2| * ‖q.1‖)]
    exact le_trans hsq1 hsq2
  have h_normSq4_add : ∀ p q : R3 × ℝ, normSq4 (p + q) = normSq4 p + 2 * inner4 p q + normSq4 q := by
    intro p q
    rw [h_normSq4_eq_inner4, h_normSq4_eq_inner4, h_normSq4_eq_inner4,
        h_inner4_add_left, h_inner4_comm p (p + q), h_inner4_add_left,
        h_inner4_comm q (p + q), h_inner4_add_left, h_inner4_comm q p]
    ring
  have h_normSq4_sub : ∀ p q : R3 × ℝ, normSq4 (p - q) = normSq4 p - 2 * inner4 p q + normSq4 q := by
    intro p q
    rw [h_normSq4_eq_inner4, h_normSq4_eq_inner4, h_normSq4_eq_inner4,
        h_inner4_sub_left, h_inner4_comm p (p - q), h_inner4_sub_left,
        h_inner4_comm q (p - q), h_inner4_sub_left, h_inner4_comm q p]
    ring
  have h_normSq4_add_le : ∀ p q : R3 × ℝ, normSq4 (p + q) ≤ 2 * normSq4 p + 2 * normSq4 q := by
    intro p q
    have h1 := h_normSq4_add p q
    have h2 := h_normSq4_sub p q
    have h3 := h_normSq4_nonneg (p - q)
    linarith
  have h_pythag3 : ∀ a b c : R3 × ℝ,
      inner4 a b = 0 → inner4 a c = 0 → inner4 b c = 0 →
      normSq4 (a + b + c) = normSq4 a + normSq4 b + normSq4 c := by
    intro a b c hab hac hbc
    rw [h_normSq4_add, h_normSq4_add, h_inner4_add_left, hab, hac]
    linarith
  have h_nsq4_contDiffAt : ∀ {f : ℝ × ℝ → R3 × ℝ} {z : ℝ × ℝ},
      ContDiffAt ℝ (⊤ : ℕ∞) f z → ContDiffAt ℝ (⊤ : ℕ∞) (fun x => normSq4 (f x)) z := by
    intro f z hf
    have heq : (fun x => normSq4 (f x)) = (fun x => inner ℝ (f x).1 (f x).1 + (f x).2 * (f x).2) :=
      funext fun x => h_normSq4_eq_inner4 (f x)
    rw [heq]
    exact (hf.fst.inner ℝ hf.fst).add (hf.snd.mul hf.snd)
  have h_fderiv_apply_smooth : ∀ {g : ℝ × ℝ → R3 × ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ g p.1 p.2) :=
    fun hg => hg.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by decide)
  have h_disk2_compact : IsCompact disk2 := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) 1)
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const) ?_
    intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    change max |p.1 - 0| |p.2 - 0| ≤ 1
    simp only [sub_zero]
    exact max_le
      ((abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg p.2]) zero_le_one).2)
      ((abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg p.1]) zero_le_one).2)
  have h_disk2_sub_open2 : disk2 ⊆ openDisk2 2 := by
    intro z hz; show z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2; have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz; linarith
  have h_polar_cos_sin : ∀ z : ℝ × ℝ,
      (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z
    rcases eq_or_ne z (0, 0) with rfl | hz
    · simp [polarRadius]
    have hr_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      have h1 : z.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg z.2]) (sq_nonneg _)
      have h2 : z.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg z.1]) (sq_nonneg _)
      exact hz (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hr_sq
    unfold polarAngle
    split_ifs with hxpos hypos hxneg
    · rw [Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
        have hx_ne : z.1 ≠ 0 := ne_of_gt hxpos
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.1 ^ 2 := by field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hxpos)]; rfl
      rw [h_eq]; ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hxpos]
    · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
        have hy_ne : z.2 ≠ 0 := ne_of_gt hypos
        have h_inside : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 := by field_simp; ring
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hypos)]; rfl
      rw [h_eq]; ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hypos]
    · rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
      have hx_neg_pos : 0 < -z.1 := neg_pos.mpr hxneg
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
        have hx_ne : z.1 ≠ 0 := ne_of_lt hxneg
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / (-z.1) ^ 2 := by field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hx_neg_pos)]; rfl
      rw [h_eq]; ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_lt hxneg]
    · have hx0 : z.1 = 0 := le_antisymm (not_lt.mp hxpos) (not_lt.mp hxneg)
      have hyneg : z.2 < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hypos) with hlt | hy0
        · exact hlt
        · exfalso; exact hz (Prod.ext hx0 hy0)
      have hr_val : polarRadius z = -z.2 := by
        unfold polarRadius; rw [hx0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hyneg]
      rw [hx0, zero_div, Real.arctan_zero, sub_zero, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_two, Real.sin_pi_div_two, hr_val]
      ext <;> simp [hx0]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h_per_int : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + (k : ℝ) * (2 * Real.pi)) = f θ := by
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
  obtain ⟨red, hred_mem, hred_per, hred_diff⟩ : ∃ red : ℝ → ℝ,
      (∀ θ : ℝ, red θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      (∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) → ∀ θ : ℝ, f (red θ) = f θ) ∧
      (∀ θ₁ θ₂ : ℝ, red θ₁ = red θ₂ → ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi)) := by
    let rfn : ℝ → ℝ := fun θ => θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    refine ⟨rfn, ?_, ?_, ?_⟩
    · intro θ; dsimp [rfn]
      have hfl1 := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) (le_of_lt h2pi_pos)
      have hfl2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hfl1 hfl2
      exact ⟨by linarith, by linarith⟩
    · intro α f hf θ
      have h_add : rfn θ + (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = θ := by
        dsimp [rfn]; ring
      conv_rhs => rw [← h_add]
      exact (h_per_int f hf (rfn θ) _).symm
    · intro θ₁ θ₂ h_eq
      refine ⟨Int.floor (θ₁ / (2 * Real.pi)) - Int.floor (θ₂ / (2 * Real.pi)), ?_⟩
      dsimp [rfn] at h_eq; push_cast; linarith
  have h_cramer3 : ∀ {u v w : R3} {a b c : ℝ},
      det3Vec u v w ≠ 0 → a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro u v w a b c hd hcomb
    have h1 : a * det3Vec u v w = 0 := by
      calc a * det3Vec u v w = det3Vec (a • u + b • v + c • w) v w := by
            unfold det3Vec; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        _ = det3Vec 0 v w := by rw [hcomb]
        _ = 0 := by unfold det3Vec; simp
    have h2 : b * det3Vec u v w = 0 := by
      calc b * det3Vec u v w = det3Vec u (a • u + b • v + c • w) w := by
            unfold det3Vec; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        _ = det3Vec u 0 w := by rw [hcomb]
        _ = 0 := by unfold det3Vec; simp
    have h3 : c * det3Vec u v w = 0 := by
      calc c * det3Vec u v w = det3Vec u v (a • u + b • v + c • w) := by
            unfold det3Vec; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        _ = det3Vec u v 0 := by rw [hcomb]
        _ = 0 := by unfold det3Vec; simp
    exact ⟨(mul_eq_zero.mp h1).resolve_right hd,
           (mul_eq_zero.mp h2).resolve_right hd,
           (mul_eq_zero.mp h3).resolve_right hd⟩
  have h_gs_family : ∀ (A B : ℝ × ℝ → R3 × ℝ) (S : Set (ℝ × ℝ)),
      (∀ z ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) A z ∧ ContDiffAt ℝ (⊤ : ℕ∞) B z) →
      (∀ z ∈ S, ∀ c₁ c₂ : ℝ, c₁ • A z + c₂ • B z = 0 → c₁ = 0 ∧ c₂ = 0) →
      ∃ U₁ U₂ : ℝ × ℝ → R3 × ℝ,
        (∀ z ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) U₁ z ∧ ContDiffAt ℝ (⊤ : ℕ∞) U₂ z) ∧
        (∀ z ∈ S, normSq4 (U₁ z) = 1 ∧ normSq4 (U₂ z) = 1 ∧ inner4 (U₁ z) (U₂ z) = 0 ∧
          ∀ w : R3 × ℝ, (inner4 (A z) w = 0 ∧ inner4 (B z) w = 0) ↔
            (inner4 w (U₁ z) = 0 ∧ inner4 w (U₂ z) = 0)) ∧
        (∀ z₁ z₂ : ℝ × ℝ, A z₁ = A z₂ → B z₁ = B z₂ → U₁ z₁ = U₁ z₂ ∧ U₂ z₁ = U₂ z₂) := by
    intro A B S hAB_sm hAB_ind
    let u1 : ℝ × ℝ → R3 × ℝ := fun z => (Real.sqrt (normSq4 (A z)))⁻¹ • A z
    let b_raw : ℝ × ℝ → R3 × ℝ := fun z => B z - inner4 (B z) (u1 z) • u1 z
    let u2 : ℝ × ℝ → R3 × ℝ := fun z => (Real.sqrt (normSq4 (b_raw z)))⁻¹ • b_raw z
    have h_pt : ∀ z ∈ S, 0 < normSq4 (A z) ∧ 0 < normSq4 (b_raw z) ∧
        normSq4 (u1 z) = 1 ∧ normSq4 (u2 z) = 1 ∧ inner4 (u1 z) (u2 z) = 0 ∧
        (∀ w : R3 × ℝ, (inner4 (A z) w = 0 ∧ inner4 (B z) w = 0) ↔
          (inner4 w (u1 z) = 0 ∧ inner4 w (u2 z) = 0)) := by
      intro z hz
      have ha_ne : A z ≠ 0 := fun ha0 => one_ne_zero (hAB_ind z hz 1 0 (by simp [ha0])).1
      have ha_pos : 0 < normSq4 (A z) := lt_of_le_of_ne (h_normSq4_nonneg _)
        (fun h => ha_ne ((h_normSq4_eq_zero _).mp h.symm))
      have hna_pos : 0 < Real.sqrt (normSq4 (A z)) := Real.sqrt_pos.mpr ha_pos
      have hu1_n : normSq4 (u1 z) = 1 := by
        dsimp [u1]
        rw [h_normSq4_smul, inv_pow, Real.sq_sqrt (le_of_lt ha_pos), inv_mul_cancel₀ (ne_of_gt ha_pos)]
      have hb_ne : b_raw z ≠ 0 := by
        intro hb0
        dsimp [b_raw, u1] at hb0
        have hcomb : (-(inner4 (B z) ((Real.sqrt (normSq4 (A z)))⁻¹ • A z) *
            (Real.sqrt (normSq4 (A z)))⁻¹)) • A z + (1 : ℝ) • B z = 0 := by
          rw [one_smul, neg_smul, mul_smul, add_comm, ← sub_eq_add_neg]; exact hb0
        exact one_ne_zero (hAB_ind z hz _ 1 hcomb).2
      have hb_pos : 0 < normSq4 (b_raw z) := lt_of_le_of_ne (h_normSq4_nonneg _)
        (fun h => hb_ne ((h_normSq4_eq_zero _).mp h.symm))
      have hnb_pos : 0 < Real.sqrt (normSq4 (b_raw z)) := Real.sqrt_pos.mpr hb_pos
      have hu2_n : normSq4 (u2 z) = 1 := by
        dsimp [u2]
        rw [h_normSq4_smul, inv_pow, Real.sq_sqrt (le_of_lt hb_pos), inv_mul_cancel₀ (ne_of_gt hb_pos)]
      have hu12 : inner4 (u1 z) (u2 z) = 0 := by
        change inner4 (u1 z) ((Real.sqrt (normSq4 (b_raw z)))⁻¹ • (B z - inner4 (B z) (u1 z) • u1 z)) = 0
        rw [h_inner4_comm, h_inner4_smul_left, h_inner4_sub_left, h_inner4_smul_left,
            ← h_normSq4_eq_inner4 (u1 z), hu1_n]; ring
      refine ⟨ha_pos, hb_pos, hu1_n, hu2_n, hu12, ?_⟩
      intro w
      constructor
      · rintro ⟨haw, hbw⟩
        have h1 : inner4 w (u1 z) = 0 := by
          change inner4 w ((Real.sqrt (normSq4 (A z)))⁻¹ • A z) = 0
          rw [h_inner4_comm, h_inner4_smul_left, haw, mul_zero]
        have h2 : inner4 w (u2 z) = 0 := by
          change inner4 w ((Real.sqrt (normSq4 (b_raw z)))⁻¹ • (B z - inner4 (B z) (u1 z) • u1 z)) = 0
          rw [h_inner4_comm, h_inner4_smul_left, h_inner4_sub_left, h_inner4_smul_left,
              hbw, h_inner4_comm (u1 z) w, h1]; ring
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have haw : inner4 (A z) w = 0 := by
          have : A z = Real.sqrt (normSq4 (A z)) • u1 z := by
            dsimp [u1]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hna_pos), one_smul]
          rw [this, h_inner4_smul_left, h_inner4_comm (u1 z) w, h1, mul_zero]
        have hbw : inner4 (B z) w = 0 := by
          have hbr : b_raw z = Real.sqrt (normSq4 (b_raw z)) • u2 z := by
            dsimp [u2]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnb_pos), one_smul]
          have hbf : B z = Real.sqrt (normSq4 (b_raw z)) • u2 z + inner4 (B z) (u1 z) • u1 z := by
            rw [← hbr]; dsimp [b_raw]; abel
          rw [hbf, h_inner4_add_left,
              h_inner4_smul_left (Real.sqrt (normSq4 (b_raw z))) (u2 z),
              h_inner4_smul_left (inner4 (B z) (u1 z)) (u1 z),
              h_inner4_comm (u2 z) w, h2, h_inner4_comm (u1 z) w, h1]; ring
        exact ⟨haw, hbw⟩
    refine ⟨u1, u2, ?_, fun z hz => (h_pt z hz).2.2, ?_⟩
    · intro z hz
      obtain ⟨hA_at, hB_at⟩ := hAB_sm z hz
      obtain ⟨ha_pos, hb_pos, _⟩ := h_pt z hz
      have hu1_at : ContDiffAt ℝ (⊤ : ℕ∞) u1 z :=
        (((h_nsq4_contDiffAt hA_at).sqrt (ne_of_gt ha_pos)).inv
          (ne_of_gt (Real.sqrt_pos.mpr ha_pos))).smul hA_at
      have hin : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => inner4 (B x) (u1 x)) z :=
        (hB_at.fst.inner ℝ hu1_at.fst).add (hB_at.snd.mul hu1_at.snd)
      have hb_at : ContDiffAt ℝ (⊤ : ℕ∞) b_raw z := hB_at.sub (hin.smul hu1_at)
      have hu2_at : ContDiffAt ℝ (⊤ : ℕ∞) u2 z :=
        (((h_nsq4_contDiffAt hb_at).sqrt (ne_of_gt hb_pos)).inv
          (ne_of_gt (Real.sqrt_pos.mpr hb_pos))).smul hb_at
      exact ⟨hu1_at, hu2_at⟩
    · intro z₁ z₂ hA hB
      have hu1_eq : u1 z₁ = u1 z₂ := by dsimp [u1]; rw [hA]
      have hb_eq : b_raw z₁ = b_raw z₂ := by dsimp [b_raw]; rw [hB, hu1_eq]
      exact ⟨hu1_eq, by dsimp [u2]; rw [hb_eq]⟩
  obtain ⟨n₁, n₂, hn₁_smooth, hn₂_smooth, hn_ortho, hn_perp, hn_radial, hn_det⟩ :
      ∃ n₁ n₂ : ℝ × ℝ → R3 × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) n₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) n₂ ∧
        (∀ z : ℝ × ℝ, normSq4 (n₁ z) = 1 ∧ normSq4 (n₂ z) = 1 ∧ inner4 (n₁ z) (n₂ z) = 0) ∧
        (∀ z ∈ openDisk2 2, ∀ v : ℝ × ℝ,
          inner4 (fderiv ℝ D_vert z v) (n₁ z) = 0 ∧
          inner4 (fderiv ℝ D_vert z v) (n₂ z) = 0) ∧
        (∀ r : ℝ, 1 - δ / 4 ≤ r → ∀ θ : ℝ,
          n₁ (r * Real.cos θ, r * Real.sin θ) = ((n₁ (Real.cos θ, Real.sin θ)).1, 0) ∧
          n₂ (r * Real.cos θ, r * Real.sin θ) = ((n₂ (Real.cos θ, Real.sin θ)).1, 0)) ∧
        (∀ θ : ℝ, 0 < det3Vec (deriv K.curve θ)
          (n₁ (Real.cos θ, Real.sin θ)).1 (n₂ (Real.cos θ, Real.sin θ)).1) := by
    let v₁ : ℝ × ℝ → R3 × ℝ := fun z => fderiv ℝ D_vert z (1, 0)
    let v₂ : ℝ × ℝ → R3 × ℝ := fun z => fderiv ℝ D_vert z (0, 1)
    have hv₁_smooth : ContDiff ℝ (⊤ : ℕ∞) v₁ :=
      (h_fderiv_apply_smooth hD_smooth).comp (contDiff_id.prodMk contDiff_const)
    have hv₂_smooth : ContDiff ℝ (⊤ : ℕ∞) v₂ :=
      (h_fderiv_apply_smooth hD_smooth).comp (contDiff_id.prodMk contDiff_const)
    have hv_ind : ∀ z ∈ openDisk2 2, ∀ c₁ c₂ : ℝ, c₁ • v₁ z + c₂ • v₂ z = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro z hz c₁ c₂ hc
      have hmap : fderiv ℝ D_vert z (c₁, c₂) = fderiv ℝ D_vert z (0, 0) := by
        have hsplit : (c₁, c₂) = c₁ • ((1 : ℝ), (0 : ℝ)) + c₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hsplit, map_add, map_smul, map_smul, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero]
        exact hc
      have heq := hD_imm z hz hmap
      exact ⟨(Prod.ext_iff.mp heq).1, (Prod.ext_iff.mp heq).2⟩
    obtain ⟨u₁, u₂, hu_smooth_at, hu_props, _⟩ :=
      h_gs_family v₁ v₂ (openDisk2 2)
        (fun z _ => ⟨hv₁_smooth.contDiffAt, hv₂_smooth.contDiffAt⟩) hv_ind
    let P : ℝ × ℝ → R3 × ℝ → R3 × ℝ := fun z w =>
      w - inner4 w (u₁ z) • u₁ z - inner4 w (u₂ z) • u₂ z
    have hP_props : ∀ z ∈ openDisk2 2,
        normSq4 (u₁ z) = 1 ∧ normSq4 (u₂ z) = 1 ∧ inner4 (u₁ z) (u₂ z) = 0 ∧
        (∀ w, inner4 (P z w) (u₁ z) = 0 ∧ inner4 (P z w) (u₂ z) = 0) ∧
        (∀ w, (∀ v : ℝ × ℝ, inner4 (fderiv ℝ D_vert z v) w = 0) ↔
          (inner4 w (u₁ z) = 0 ∧ inner4 w (u₂ z) = 0)) := by
      intro z hz
      obtain ⟨hu1, hu2, hu12, hspan⟩ := hu_props z hz
      have hP_orth : ∀ w, inner4 (P z w) (u₁ z) = 0 ∧ inner4 (P z w) (u₂ z) = 0 := by
        intro w
        constructor
        · dsimp [P]
          rw [h_inner4_sub_left, h_inner4_sub_left, h_inner4_smul_left, h_inner4_smul_left,
              ← h_normSq4_eq_inner4 (u₁ z), hu1, h_inner4_comm (u₂ z) (u₁ z), hu12]; ring
        · dsimp [P]
          rw [h_inner4_sub_left, h_inner4_sub_left, h_inner4_smul_left, h_inner4_smul_left,
              hu12, ← h_normSq4_eq_inner4 (u₂ z), hu2]; ring
      refine ⟨hu1, hu2, hu12, hP_orth, ?_⟩
      intro w
      rw [← hspan w]
      constructor
      · intro hall; exact ⟨hall (1, 0), hall (0, 1)⟩
      · rintro ⟨h1, h2⟩ v
        have hv_split : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hv_split, map_add, map_smul, map_smul, h_inner4_add_left, h_inner4_smul_left,
            h_inner4_smul_left]
        change v.1 * inner4 (v₁ z) w + v.2 * inner4 (v₂ z) w = 0
        rw [h1, h2]; ring
    have hP_lin : ∀ w : ℝ × ℝ, ∀ c₁ c₂ : ℝ, ∀ a b : R3 × ℝ,
        P w (c₁ • a + c₂ • b) = c₁ • P w a + c₂ • P w b := by
      intro w c₁ c₂ a b
      dsimp [P]
      rw [h_inner4_add_left, h_inner4_smul_left, h_inner4_smul_left,
          h_inner4_add_left, h_inner4_smul_left, h_inner4_smul_left]
      ext i
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, PiLp.add_apply, PiLp.sub_apply,
                   PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
    have h_collar_perp : ∀ r₀ ∈ Set.Ioo (1 - δ) 2, ∀ θ₀ : ℝ, ∀ w : R3 × ℝ,
        (∀ v : ℝ × ℝ, inner4 (fderiv ℝ D_vert (r₀ * Real.cos θ₀, r₀ * Real.sin θ₀) v) w = 0) ↔
        (w.2 = 0 ∧ inner ℝ (deriv K.curve θ₀) w.1 = 0) := by
      intro r₀ hr₀ θ₀ w
      set z₀ : ℝ × ℝ := (r₀ * Real.cos θ₀, r₀ * Real.sin θ₀)
      have hr₀_pos : 0 < r₀ := by linarith [hr₀.1]
      have hD_diff : DifferentiableAt ℝ D_vert z₀ := hD_smooth.differentiable (by simp) z₀
      have h_rad_ev : (fun r => D_vert (r * Real.cos θ₀, r * Real.sin θ₀)) =ᶠ[nhds r₀]
          (fun r => (K.curve θ₀, 1 - r)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr using hD_vert r hr θ₀
      have h_rad_lhs : HasDerivAt (fun r => D_vert (r * Real.cos θ₀, r * Real.sin θ₀))
          (fderiv ℝ D_vert z₀ (Real.cos θ₀, Real.sin θ₀)) r₀ :=
        hD_diff.hasFDerivAt.comp_hasDerivAt r₀
          ((((hasDerivAt_id r₀).mul_const (Real.cos θ₀)).congr_deriv (one_mul _)).prodMk
            (((hasDerivAt_id r₀).mul_const (Real.sin θ₀)).congr_deriv (one_mul _)))
      have h_rad_rhs : HasDerivAt (fun r : ℝ => (K.curve θ₀, 1 - r)) (0, -1) r₀ :=
        (hasDerivAt_const r₀ (K.curve θ₀)).prodMk
          (((hasDerivAt_const r₀ (1 : ℝ)).sub (hasDerivAt_id r₀)).congr_deriv (by ring))
      have h_fderiv_rad : fderiv ℝ D_vert z₀ (Real.cos θ₀, Real.sin θ₀) = (0, -1) :=
        (h_rad_lhs.congr_of_eventuallyEq h_rad_ev.symm).unique h_rad_rhs
      have h_ang_lhs : HasDerivAt (fun θ => D_vert (r₀ * Real.cos θ, r₀ * Real.sin θ))
          (fderiv ℝ D_vert z₀ (-r₀ * Real.sin θ₀, r₀ * Real.cos θ₀)) θ₀ :=
        hD_diff.hasFDerivAt.comp_hasDerivAt θ₀
          ((((Real.hasDerivAt_cos θ₀).const_mul r₀).congr_deriv (by ring)).prodMk
            ((Real.hasDerivAt_sin θ₀).const_mul r₀))
      have h_ang_rhs : HasDerivAt (fun θ : ℝ => (K.curve θ, 1 - r₀)) (deriv K.curve θ₀, 0) θ₀ :=
        ((K.smooth.differentiable (by simp) θ₀).hasDerivAt).prodMk (hasDerivAt_const θ₀ (1 - r₀))
      have h_ang_eq : (fun θ => D_vert (r₀ * Real.cos θ, r₀ * Real.sin θ)) =
          (fun θ => (K.curve θ, 1 - r₀)) := funext (hD_vert r₀ hr₀)
      rw [h_ang_eq] at h_ang_lhs
      have h_fderiv_ang : fderiv ℝ D_vert z₀ (-r₀ * Real.sin θ₀, r₀ * Real.cos θ₀) =
          (deriv K.curve θ₀, 0) := h_ang_lhs.unique h_ang_rhs
      constructor
      · intro hall
        have h1 := hall (Real.cos θ₀, Real.sin θ₀)
        have h2 := hall (-r₀ * Real.sin θ₀, r₀ * Real.cos θ₀)
        rw [h_fderiv_rad] at h1
        rw [h_fderiv_ang] at h2
        unfold inner4 at h1 h2
        simp only [inner_zero_left, zero_add, zero_mul, add_zero] at h1 h2
        exact ⟨by linarith, h2⟩
      · rintro ⟨hw2, hw1⟩ v
        have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
        have hcs := Real.cos_sq_add_sin_sq θ₀
        have hv_decomp : v = (v.1 * Real.cos θ₀ + v.2 * Real.sin θ₀) • (Real.cos θ₀, Real.sin θ₀) +
            ((-v.1 * Real.sin θ₀ + v.2 * Real.cos θ₀) / r₀) • (-r₀ * Real.sin θ₀, r₀ * Real.cos θ₀) := by
          ext <;> dsimp
          · field_simp [hr_ne]; linear_combination -v.1 * hcs
          · field_simp [hr_ne]; linear_combination -v.2 * hcs
        rw [hv_decomp, map_add, map_smul, map_smul, h_fderiv_rad, h_fderiv_ang,
            h_inner4_add_left, h_inner4_smul_left, h_inner4_smul_left]
        unfold inner4
        simp only [inner_zero_left, add_zero, hw1, hw2, mul_zero]
    obtain ⟨σ_clamp, hσ_smooth, hσ_disk, hσ_radial, hσ_perp⟩ : ∃ σ_clamp : ℝ × ℝ → ℝ × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) σ_clamp ∧
        (∀ z : ℝ × ℝ, σ_clamp z ∈ disk2) ∧
        (∀ r : ℝ, 1 - δ / 4 ≤ r → ∀ θ : ℝ,
          σ_clamp (r * Real.cos θ, r * Real.sin θ) = σ_clamp (Real.cos θ, Real.sin θ)) ∧
        (∀ z ∈ openDisk2 2, ∀ w : R3 × ℝ,
          inner4 w (u₁ (σ_clamp z)) = 0 ∧ inner4 w (u₂ (σ_clamp z)) = 0 →
          ∀ v : ℝ × ℝ, inner4 (fderiv ℝ D_vert z v) w = 0) := by
      let s_c : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - 3 * δ / 4)) / (δ / 2))
      let σ : ℝ × ℝ → ℝ × ℝ := fun z =>
        ((1 - s_c (polarRadius z)) + s_c (polarRadius z) * ((1 - δ / 2) / polarRadius z)) • z
      have hs_c_smooth : ContDiff ℝ (⊤ : ℕ∞) s_c :=
        Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (δ / 2))
      have hσ_id_le : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ (1 - 3 * δ / 4) ^ 2 → σ z = z := by
        intro z hle
        have hr_le : polarRadius z ≤ 1 - 3 * δ / 4 :=
          Real.sqrt_le_iff.mpr ⟨by linarith, hle⟩
        have hsc0 : s_c (polarRadius z) = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        dsimp [σ]; rw [hsc0]; simp
      have hσ_sm : ContDiff ℝ (⊤ : ℕ∞) σ := by
        rw [contDiff_iff_contDiffAt]
        intro z₀
        by_cases h0 : z₀ = (0, 0)
        · subst h0
          have hpos_cut : 0 < (1 - 3 * δ / 4) ^ 2 := sq_pos_of_pos (by linarith)
          have h_nhds : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 - 3 * δ / 4) ^ 2} ∈ nhds (0, 0) :=
            (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
              (by simpa using hpos_cut)
          have hev : σ =ᶠ[nhds (0, 0)] id := by
            filter_upwards [h_nhds] with z hz using hσ_id_le z (le_of_lt hz)
          exact contDiffAt_id.congr_of_eventuallyEq hev
        · have hsq_pos : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := by
            by_contra hnp
            have h1 : z₀.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg z₀.2]) (sq_nonneg _)
            have h2 : z₀.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg z₀.1]) (sq_nonneg _)
            exact h0 (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
          have hrad_at : ContDiffAt ℝ (⊤ : ℕ∞) polarRadius z₀ :=
            ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt (ne_of_gt hsq_pos)
          have hsc_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => s_c (polarRadius z)) z₀ :=
            hs_c_smooth.contDiffAt.comp z₀ hrad_at
          have hrad_pos : 0 < polarRadius z₀ := Real.sqrt_pos.mpr hsq_pos
          exact (((contDiffAt_const.sub hsc_at).add
            (hsc_at.mul (contDiffAt_const.div hrad_at (ne_of_gt hrad_pos)))).smul contDiffAt_id)
      have hσ_dk : ∀ z : ℝ × ℝ, σ z ∈ disk2 := by
        intro z
        by_cases hle : z.1 ^ 2 + z.2 ^ 2 ≤ (1 - 3 * δ / 4) ^ 2
        · rw [hσ_id_le z hle]
          show z.1 ^ 2 + z.2 ^ 2 ≤ 1
          have : (1 - 3 * δ / 4) ^ 2 ≤ 1 := by nlinarith
          linarith
        · have hgt : (1 - 3 * δ / 4) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hle
          set r := polarRadius z
          set t := s_c r
          have hr_gt : 1 - 3 * δ / 4 < r := (Real.lt_sqrt (by linarith)).mpr hgt
          have hr_pos : 0 < r := by linarith
          have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
          have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
          let r' := (1 - t) * r + t * (1 - δ / 2)
          have hr'_nn : 0 ≤ r' := by dsimp [r']; nlinarith
          have hr'_le : r' ≤ 1 - δ / 4 := by
            by_cases hr_hi : 1 - δ / 4 ≤ r
            · have ht_eq1 : t = 1 := Real.smoothTransition.one_of_one_le
                ((le_div_iff₀ (by linarith)).mpr (by linarith))
              dsimp [r']; rw [ht_eq1]; linarith
            · dsimp [r']; nlinarith
          show (σ z).1 ^ 2 + (σ z).2 ^ 2 ≤ 1
          have h_norm_eq : (σ z).1 ^ 2 + (σ z).2 ^ 2 = r' ^ 2 := by
            have hr_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
            have hr_ne : r ≠ 0 := ne_of_gt hr_pos
            dsimp [σ, r']
            calc (((1 - t) + t * ((1 - δ / 2) / r)) * z.1) ^ 2 +
                  (((1 - t) + t * ((1 - δ / 2) / r)) * z.2) ^ 2
              _ = ((1 - t) + t * ((1 - δ / 2) / r)) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
              _ = ((1 - t) + t * ((1 - δ / 2) / r)) ^ 2 * r ^ 2 := by rw [hr_sq]
              _ = ((1 - t) * r + t * (1 - δ / 2)) ^ 2 := by field_simp [hr_ne]
          rw [h_norm_eq]; nlinarith
      have hσ_rad_val : ∀ r : ℝ, 1 - δ / 4 ≤ r → ∀ θ : ℝ,
          σ (r * Real.cos θ, r * Real.sin θ) = ((1 - δ / 2) * Real.cos θ, (1 - δ / 2) * Real.sin θ) := by
        intro r hr θ
        have hr_pos : 0 < r := by linarith
        have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
        have hrad : polarRadius (r * Real.cos θ, r * Real.sin θ) = r := by
          unfold polarRadius; rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
        have hsc1 : s_c r = 1 := Real.smoothTransition.one_of_one_le
          ((le_div_iff₀ (by linarith)).mpr (by linarith))
        dsimp [σ]
        rw [hrad, hsc1]
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        ext <;> (dsimp; field_simp [hr_ne]; try ring)
      refine ⟨σ, hσ_sm, hσ_dk, ?_, ?_⟩
      · intro r hr θ
        have hr1 := hσ_rad_val 1 (by linarith) θ
        simp only [one_mul] at hr1
        rw [hσ_rad_val r hr θ, hr1]
      · intro z hz w hw_orth
        have h_perp_c : ∀ v : ℝ × ℝ, inner4 (fderiv ℝ D_vert (σ z) v) w = 0 :=
          ((hP_props (σ z) (h_disk2_sub_open2 (hσ_dk z))).2.2.2.2 w).mpr hw_orth
        by_cases hle : z.1 ^ 2 + z.2 ^ 2 ≤ (1 - 3 * δ / 4) ^ 2
        · rwa [hσ_id_le z hle] at h_perp_c
        · have hgt : (1 - 3 * δ / 4) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hle
          set r := polarRadius z
          set θ := polarAngle z
          have hr_gt : 1 - 3 * δ / 4 < r := (Real.lt_sqrt (by linarith)).mpr hgt
          have hr_lt : r < 2 := (Real.sqrt_lt' (by norm_num)).mpr hz
          have hr_mem : r ∈ Set.Ioo (1 - δ) 2 := ⟨by linarith, hr_lt⟩
          let t := s_c r
          let r' := (1 - t) * r + t * (1 - δ / 2)
          have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
          have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
          have hr'_mem : r' ∈ Set.Ioo (1 - δ) 2 := by
            dsimp [r']
            refine ⟨?_, ?_⟩
            · have := mul_le_mul_of_nonneg_left (le_of_lt hr_gt) (show 0 ≤ 1 - t by linarith)
              nlinarith
            · have := mul_le_mul_of_nonneg_left (le_of_lt hr_lt) (show 0 ≤ 1 - t by linarith)
              nlinarith
          have hσ_eq : σ z = (r' * Real.cos θ, r' * Real.sin θ) := by
            have hp := (h_polar_cos_sin z).symm
            have hz1 : z.1 = r * Real.cos θ := (Prod.ext_iff.mp hp).1
            have hz2 : z.2 = r * Real.sin θ := (Prod.ext_iff.mp hp).2
            have hr_ne : r ≠ 0 := by linarith
            change (((1 - t) + t * ((1 - δ / 2) / r)) * z.1,
                    ((1 - t) + t * ((1 - δ / 2) / r)) * z.2) =
                   (((1 - t) * r + t * (1 - δ / 2)) * Real.cos θ,
                    ((1 - t) * r + t * (1 - δ / 2)) * Real.sin θ)
            exact Prod.ext (by dsimp; rw [hz1]; field_simp [hr_ne])
                           (by dsimp; rw [hz2]; field_simp [hr_ne])
          rw [hσ_eq, h_collar_perp r' hr'_mem θ] at h_perp_c
          have h_res := (h_collar_perp r hr_mem θ w).mpr h_perp_c
          rwa [h_polar_cos_sin z] at h_res
    obtain ⟨n1_0, n2_0, hn10_orth, hn20_orth, hn0_ind⟩ : ∃ n1_0 n2_0 : R3 × ℝ,
        (inner4 n1_0 (u₁ (0, 0)) = 0 ∧ inner4 n1_0 (u₂ (0, 0)) = 0) ∧
        (inner4 n2_0 (u₁ (0, 0)) = 0 ∧ inner4 n2_0 (u₂ (0, 0)) = 0) ∧
        (∀ c₁ c₂ : ℝ, c₁ • n1_0 + c₂ • n2_0 = 0 → c₁ = 0 ∧ c₂ = 0) := by
      have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 2 := by dsimp [openDisk2]; norm_num
      obtain ⟨hu1_0, hu2_0, hu12_0, hP0_orth, _⟩ := hP_props (0, 0) h0_mem
      let eR3 : Fin 3 → R3 := fun k => WithLp.toLp 2 (fun i : Fin 3 => if i = k then (1 : ℝ) else 0)
      let e4 : Fin 4 → R3 × ℝ
        | 0 => (eR3 0, 0)
        | 1 => (eR3 1, 0)
        | 2 => (eR3 2, 0)
        | 3 => (0, 1)
      have he4_in : ∀ w : R3 × ℝ, inner4 (e4 0) w = w.1 0 ∧ inner4 (e4 1) w = w.1 1 ∧
          inner4 (e4 2) w = w.1 2 ∧ inner4 (e4 3) w = w.2 := by
        intro w
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold inner4; dsimp [e4, eR3]
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial, Fin.isValue,
                     ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_mul]
        · unfold inner4; dsimp [e4, eR3]
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial, Fin.isValue,
                     ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add, zero_mul]
        · unfold inner4; dsimp [e4, eR3]
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial, Fin.isValue,
                     ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add, zero_mul]
        · unfold inner4; dsimp [e4]; simp
      have he4_parseval : ∀ w : R3 × ℝ,
          (inner4 (e4 0) w) ^ 2 + (inner4 (e4 1) w) ^ 2 + (inner4 (e4 2) w) ^ 2 + (inner4 (e4 3) w) ^ 2 =
          normSq4 w := by
        intro w
        obtain ⟨h0, h1, h2, h3⟩ := he4_in w
        rw [h0, h1, h2, h3, h_normSq4_eq_inner4]
        unfold inner4
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial]; ring
      have he4_norm : ∀ j : Fin 4, normSq4 (e4 j) = 1 := by
        intro j
        rw [← he4_parseval (e4 j)]
        obtain ⟨h0, h1, h2, h3⟩ := he4_in (e4 j)
        rw [h0, h1, h2, h3]
        fin_cases j <;> simp [e4, eR3]
      have hP0_nsq : ∀ w : R3 × ℝ,
          normSq4 (P (0, 0) w) = normSq4 w - (inner4 w (u₁ (0, 0))) ^ 2 - (inner4 w (u₂ (0, 0))) ^ 2 := by
        intro w
        obtain ⟨ho1, ho2⟩ := hP0_orth w
        have hw_eq : w = P (0, 0) w + inner4 w (u₁ (0, 0)) • u₁ (0, 0) + inner4 w (u₂ (0, 0)) • u₂ (0, 0) := by
          dsimp [P]; abel
        have hc : normSq4 w = normSq4 (P (0, 0) w) + (inner4 w (u₁ (0, 0))) ^ 2 + (inner4 w (u₂ (0, 0))) ^ 2 := by
          conv_lhs => rw [hw_eq]
          rw [h_pythag3]
          · rw [h_normSq4_smul, h_normSq4_smul, hu1_0, hu2_0]; ring
          · rw [h_inner4_comm (P (0, 0) w), h_inner4_smul_left, h_inner4_comm (u₁ (0, 0)), ho1, mul_zero]
          · rw [h_inner4_comm (P (0, 0) w), h_inner4_smul_left, h_inner4_comm (u₂ (0, 0)), ho2, mul_zero]
          · rw [h_inner4_smul_left, h_inner4_comm (u₁ (0, 0)), h_inner4_smul_left,
                h_inner4_comm (u₂ (0, 0)), hu12_0]; ring
        linarith
      have hex_j1 : ∃ j₁ : Fin 4, 0 < normSq4 (P (0, 0) (e4 j₁)) := by
        by_contra hall
        have hall' : ∀ j : Fin 4, normSq4 (P (0, 0) (e4 j)) ≤ 0 := fun j => not_lt.mp fun hj => hall ⟨j, hj⟩
        have hsum : normSq4 (P (0, 0) (e4 0)) + normSq4 (P (0, 0) (e4 1)) +
            normSq4 (P (0, 0) (e4 2)) + normSq4 (P (0, 0) (e4 3)) = 2 := by
          simp only [hP0_nsq, he4_norm]
          linarith [he4_parseval (u₁ (0, 0)), he4_parseval (u₂ (0, 0))]
        linarith [hall' 0, hall' 1, hall' 2, hall' 3]
      obtain ⟨j₁, hj₁⟩ := hex_j1
      let a₀ : R3 × ℝ := (Real.sqrt (normSq4 (P (0, 0) (e4 j₁))))⁻¹ • P (0, 0) (e4 j₁)
      have ha0_norm : normSq4 a₀ = 1 := by
        dsimp [a₀]
        rw [h_normSq4_smul, inv_pow, Real.sq_sqrt (le_of_lt hj₁), inv_mul_cancel₀ (ne_of_gt hj₁)]
      have ha0_orth : inner4 a₀ (u₁ (0, 0)) = 0 ∧ inner4 a₀ (u₂ (0, 0)) = 0 := by
        obtain ⟨hp1, hp2⟩ := hP0_orth (e4 j₁)
        exact ⟨by dsimp [a₀]; rw [h_inner4_smul_left, hp1, mul_zero],
               by dsimp [a₀]; rw [h_inner4_smul_left, hp2, mul_zero]⟩
      let Q₀ : R3 × ℝ → R3 × ℝ := fun w => P (0, 0) w - inner4 w a₀ • a₀
      have hQ0_orth : ∀ w : R3 × ℝ,
          inner4 (Q₀ w) (u₁ (0, 0)) = 0 ∧ inner4 (Q₀ w) (u₂ (0, 0)) = 0 ∧ inner4 (Q₀ w) a₀ = 0 := by
        intro w
        obtain ⟨hp1, hp2⟩ := hP0_orth w
        refine ⟨by dsimp [Q₀]; rw [h_inner4_sub_left, h_inner4_smul_left, hp1, ha0_orth.1]; ring,
                by dsimp [Q₀]; rw [h_inner4_sub_left, h_inner4_smul_left, hp2, ha0_orth.2]; ring, ?_⟩
        have hPa : inner4 (P (0, 0) w) a₀ = inner4 w a₀ := by
          dsimp [P]
          rw [h_inner4_sub_left, h_inner4_sub_left, h_inner4_smul_left, h_inner4_smul_left,
              h_inner4_comm (u₁ (0, 0)) a₀, ha0_orth.1, h_inner4_comm (u₂ (0, 0)) a₀, ha0_orth.2]; ring
        dsimp [Q₀]
        rw [h_inner4_sub_left, h_inner4_smul_left, hPa, ← h_normSq4_eq_inner4 a₀, ha0_norm]; ring
      have hQ0_nsq : ∀ w : R3 × ℝ, normSq4 (Q₀ w) = normSq4 (P (0, 0) w) - (inner4 w a₀) ^ 2 := by
        intro w
        have hqa := (hQ0_orth w).2.2
        have h_sp : P (0, 0) w = Q₀ w + inner4 w a₀ • a₀ := by dsimp [Q₀]; abel
        have hc : normSq4 (P (0, 0) w) = normSq4 (Q₀ w) + (inner4 w a₀) ^ 2 := by
          conv_lhs => rw [h_sp]
          rw [h_normSq4_add, h_normSq4_smul, ha0_norm, h_inner4_comm (Q₀ w), h_inner4_smul_left,
              h_inner4_comm a₀, hqa]; ring
        linarith
      have hex_j2 : ∃ j₂ : Fin 4, 0 < normSq4 (Q₀ (e4 j₂)) := by
        by_contra hall
        have hall' : ∀ j : Fin 4, normSq4 (Q₀ (e4 j)) ≤ 0 := fun j => not_lt.mp fun hj => hall ⟨j, hj⟩
        have hsum : normSq4 (Q₀ (e4 0)) + normSq4 (Q₀ (e4 1)) +
            normSq4 (Q₀ (e4 2)) + normSq4 (Q₀ (e4 3)) = 1 := by
          simp only [hQ0_nsq, hP0_nsq, he4_norm]
          linarith [he4_parseval (u₁ (0, 0)), he4_parseval (u₂ (0, 0)), he4_parseval a₀]
        linarith [hall' 0, hall' 1, hall' 2, hall' 3]
      obtain ⟨j₂, hj₂⟩ := hex_j2
      let b₀ : R3 × ℝ := (Real.sqrt (normSq4 (Q₀ (e4 j₂))))⁻¹ • Q₀ (e4 j₂)
      have hb0_norm : normSq4 b₀ = 1 := by
        dsimp [b₀]
        rw [h_normSq4_smul, inv_pow, Real.sq_sqrt (le_of_lt hj₂), inv_mul_cancel₀ (ne_of_gt hj₂)]
      obtain ⟨hq1, hq2, hqa⟩ := hQ0_orth (e4 j₂)
      have hab_orth : inner4 a₀ b₀ = 0 := by
        dsimp [b₀]; rw [h_inner4_comm, h_inner4_smul_left, hqa, mul_zero]
      refine ⟨a₀, b₀, ha0_orth,
        ⟨by dsimp [b₀]; rw [h_inner4_smul_left, hq1, mul_zero],
         by dsimp [b₀]; rw [h_inner4_smul_left, hq2, mul_zero]⟩, ?_⟩
      intro c₁ c₂ hc
      have h1 : inner4 (c₁ • a₀ + c₂ • b₀) a₀ = 0 := by rw [hc]; unfold inner4; simp
      have h2 : inner4 (c₁ • a₀ + c₂ • b₀) b₀ = 0 := by rw [hc]; unfold inner4; simp
      rw [h_inner4_add_left, h_inner4_smul_left c₁ a₀, h_inner4_smul_left c₂ b₀,
          ← h_normSq4_eq_inner4 a₀, ha0_norm, h_inner4_comm b₀ a₀, hab_orth] at h1
      rw [h_inner4_add_left, h_inner4_smul_left c₁ a₀, h_inner4_smul_left c₂ b₀,
          hab_orth, ← h_normSq4_eq_inner4 b₀, hb0_norm] at h2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨W₁, W₂, hW1_s, hW2_s, hW_orth, hW_ind, hW_eq⟩ : ∃ W₁ W₂ : ℝ × ℝ → R3 × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) W₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) W₂ ∧
        (∀ z : ℝ × ℝ,
          (inner4 (W₁ z) (u₁ (σ_clamp z)) = 0 ∧ inner4 (W₁ z) (u₂ (σ_clamp z)) = 0) ∧
          (inner4 (W₂ z) (u₁ (σ_clamp z)) = 0 ∧ inner4 (W₂ z) (u₂ (σ_clamp z)) = 0)) ∧
        (∀ z : ℝ × ℝ, ∀ c₁ c₂ : ℝ, c₁ • W₁ z + c₂ • W₂ z = 0 → c₁ = 0 ∧ c₂ = 0) ∧
        (∀ z₁ z₂ : ℝ × ℝ, σ_clamp z₁ = σ_clamp z₂ → W₁ z₁ = W₁ z₂ ∧ W₂ z₁ = W₂ z₂) := by
      have hu1_contOn : ContinuousOn u₁ disk2 :=
        fun z hz => (hu_smooth_at z (h_disk2_sub_open2 hz)).1.continuousAt.continuousWithinAt
      have hu2_contOn : ContinuousOn u₂ disk2 :=
        fun z hz => (hu_smooth_at z (h_disk2_sub_open2 hz)).2.continuousAt.continuousWithinAt
      obtain ⟨δu₁, hδu₁_pos, hδu₁⟩ := Metric.uniformContinuousOn_iff.mp
        (h_disk2_compact.uniformContinuousOn_of_continuous hu1_contOn) (1 / 4) (by norm_num)
      obtain ⟨δu₂, hδu₂_pos, hδu₂⟩ := Metric.uniformContinuousOn_iff.mp
        (h_disk2_compact.uniformContinuousOn_of_continuous hu2_contOn) (1 / 4) (by norm_num)
      let δu := min δu₁ δu₂
      obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (lt_min hδu₁_pos hδu₂_pos)
      let N : ℕ := n₀ + 1
      have hN_pos : 0 < (N : ℝ) := by exact_mod_cast Nat.succ_pos n₀
      have h_inv_N_lt : 1 / (N : ℝ) < δu := by dsimp [N, δu]; exact_mod_cast hn₀
      have h_dist_nsq : ∀ x y : R3 × ℝ, dist x y < 1 / 4 → normSq4 (x - y) ≤ 1 / 8 := by
        intro x y hd
        have h1 : ‖(x - y).1‖ ≤ dist x y := by
          rw [Prod.dist_eq]; exact le_max_left (dist x.1 y.1) (dist x.2 y.2)
        have h2 : |(x - y).2| ≤ dist x y := by
          rw [Prod.dist_eq]; exact le_max_right (dist x.1 y.1) (dist x.2 y.2)
        unfold normSq4
        have hs1 : ‖(x - y).1‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_trans h1 (le_of_lt hd)) 2
        have hs2 : ((x - y).2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs ((x - y).2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_trans h2 (le_of_lt hd)) 2
        linarith
      let chainVec (v₀ : R3 × ℝ) : ℕ → ℝ × ℝ → R3 × ℝ :=
        fun k => Nat.rec (fun _ => v₀)
          (fun m prev z_c => P ((((m + 1 : ℕ) : ℝ) / (N : ℝ)) • z_c) (prev z_c)) k
      have h_wk_disk : ∀ z_c ∈ disk2, ∀ k ≤ N, (((k : ℝ) / (N : ℝ)) • z_c) ∈ disk2 := by
        intro z_c hzc k hk
        show (((k : ℝ) / (N : ℝ)) • z_c).1 ^ 2 + (((k : ℝ) / (N : ℝ)) • z_c).2 ^ 2 ≤ 1
        have hzc' : z_c.1 ^ 2 + z_c.2 ^ 2 ≤ 1 := hzc
        have hc0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_pos)
        have hc1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
        have hcsq : ((k : ℝ) / (N : ℝ)) ^ 2 ≤ 1 := by nlinarith
        change ((k : ℝ) / (N : ℝ) * z_c.1) ^ 2 + ((k : ℝ) / (N : ℝ) * z_c.2) ^ 2 ≤ 1
        calc ((k : ℝ) / (N : ℝ) * z_c.1) ^ 2 + ((k : ℝ) / (N : ℝ) * z_c.2) ^ 2
          _ = ((k : ℝ) / (N : ℝ)) ^ 2 * (z_c.1 ^ 2 + z_c.2 ^ 2) := by ring
          _ ≤ 1 * 1 := mul_le_mul hcsq hzc' (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have h_chain_sm : ∀ (v₀ : R3 × ℝ) (k : ℕ), k ≤ N →
          ContDiff ℝ (⊤ : ℕ∞) (fun z => chainVec v₀ k (σ_clamp z)) := by
        intro v₀ k hk
        induction k with
        | zero => exact contDiff_const
        | succ m ih =>
          have h_prev := ih (Nat.le_of_succ_le hk)
          rw [contDiff_iff_contDiffAt]
          intro z₀
          let w_step : ℝ × ℝ → ℝ × ℝ := fun z => (((m + 1 : ℕ) : ℝ) / (N : ℝ)) • σ_clamp z
          have hw_sm : ContDiff ℝ (⊤ : ℕ∞) w_step :=
            hσ_smooth.const_smul (((m + 1 : ℕ) : ℝ) / (N : ℝ))
          have hw_mem : w_step z₀ ∈ openDisk2 2 :=
            h_disk2_sub_open2 (h_wk_disk (σ_clamp z₀) (hσ_disk z₀) (m + 1) hk)
          obtain ⟨hu1_w, hu2_w⟩ := hu_smooth_at (w_step z₀) hw_mem
          have hu1_c := hu1_w.comp z₀ hw_sm.contDiffAt
          have hu2_c := hu2_w.comp z₀ hw_sm.contDiffAt
          have hp_at := h_prev.contDiffAt (x := z₀)
          have hin1 : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => inner4 (chainVec v₀ m (σ_clamp z)) (u₁ (w_step z))) z₀ :=
            (hp_at.fst.inner ℝ hu1_c.fst).add (hp_at.snd.mul hu1_c.snd)
          have hin2 : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => inner4 (chainVec v₀ m (σ_clamp z)) (u₂ (w_step z))) z₀ :=
            (hp_at.fst.inner ℝ hu2_c.fst).add (hp_at.snd.mul hu2_c.snd)
          exact (hp_at.sub (hin1.smul hu1_c)).sub (hin2.smul hu2_c)
      have h_chain_ind : ∀ z_c ∈ disk2, ∀ k ≤ N,
          let wk := (((k : ℝ) / (N : ℝ)) • z_c)
          (inner4 (chainVec n1_0 k z_c) (u₁ wk) = 0 ∧ inner4 (chainVec n1_0 k z_c) (u₂ wk) = 0) ∧
          (inner4 (chainVec n2_0 k z_c) (u₁ wk) = 0 ∧ inner4 (chainVec n2_0 k z_c) (u₂ wk) = 0) ∧
          (∀ c₁ c₂ : ℝ, c₁ • chainVec n1_0 k z_c + c₂ • chainVec n2_0 k z_c = 0 → c₁ = 0 ∧ c₂ = 0) := by
        intro z_c hzc k hk
        induction k with
        | zero =>
          simp only [Nat.cast_zero, zero_div, zero_smul]
          exact ⟨hn10_orth, hn20_orth, hn0_ind⟩
        | succ m ih =>
          have hm_le : m ≤ N := Nat.le_of_succ_le hk
          obtain ⟨ho1, ho2, hind_m⟩ := ih hm_le
          set wm := (((m : ℝ) / (N : ℝ)) • z_c)
          set wm1 := ((((m + 1 : ℕ) : ℝ) / (N : ℝ)) • z_c)
          have hwm_dk : wm ∈ disk2 := h_wk_disk z_c hzc m hm_le
          have hwm1_dk : wm1 ∈ disk2 := h_wk_disk z_c hzc (m + 1) hk
          have hPm1_orth := (hP_props wm1 (h_disk2_sub_open2 hwm1_dk)).2.2.2.1
          refine ⟨hPm1_orth _, hPm1_orth _, ?_⟩
          intro c₁ c₂ hc
          let v := c₁ • chainVec n1_0 m z_c + c₂ • chainVec n2_0 m z_c
          have hv_wm1 : inner4 v (u₁ wm) = 0 := by
            dsimp [v]; rw [h_inner4_add_left, h_inner4_smul_left, h_inner4_smul_left, ho1.1, ho2.1]; ring
          have hv_wm2 : inner4 v (u₂ wm) = 0 := by
            dsimp [v]; rw [h_inner4_add_left, h_inner4_smul_left, h_inner4_smul_left, ho1.2, ho2.2]; ring
          have hPm1_v : P wm1 v = 0 := by dsimp [v]; rw [hP_lin]; exact hc
          have hv_sp : v = inner4 v (u₁ wm1) • u₁ wm1 + inner4 v (u₂ wm1) • u₂ wm1 := by
            have : v - (inner4 v (u₁ wm1) • u₁ wm1 + inner4 v (u₂ wm1) • u₂ wm1) = P wm1 v := by
              dsimp [P]; abel
            rw [hPm1_v] at this
            exact sub_eq_zero.mp this
          have hv_nsq_eq : normSq4 v = (inner4 v (u₁ wm1)) ^ 2 + (inner4 v (u₂ wm1)) ^ 2 := by
            have hstep : inner4 v v =
                inner4 (inner4 v (u₁ wm1) • u₁ wm1 + inner4 v (u₂ wm1) • u₂ wm1) v :=
              congrArg (fun x => inner4 x v) hv_sp
            rw [h_normSq4_eq_inner4, hstep, h_inner4_add_left,
                h_inner4_smul_left (inner4 v (u₁ wm1)) (u₁ wm1),
                h_inner4_smul_left (inner4 v (u₂ wm1)) (u₂ wm1),
                h_inner4_comm (u₁ wm1) v, h_inner4_comm (u₂ wm1) v]; ring
          have h_dist_w : dist wm wm1 < δu := by
            have hdiff_w : wm - wm1 = (-(1 / (N : ℝ))) • z_c := by
              dsimp [wm, wm1]; rw [← sub_smul]; congr 1; push_cast; field_simp [ne_of_gt hN_pos]; ring
            rw [dist_eq_norm, hdiff_w, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_pos (div_pos zero_lt_one hN_pos)]
            have hzc_norm : ‖z_c‖ ≤ 1 := by
              rw [Prod.norm_def]; simp only [Real.norm_eq_abs]
              have hzc' : z_c.1 ^ 2 + z_c.2 ^ 2 ≤ 1 := hzc
              exact max_le
                ((abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg z_c.2]) zero_le_one).2)
                ((abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg z_c.1]) zero_le_one).2)
            calc (1 / (N : ℝ)) * ‖z_c‖ ≤ (1 / (N : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hzc_norm (by positivity)
              _ = 1 / (N : ℝ) := mul_one _
              _ < δu := h_inv_N_lt
          have hd1 : normSq4 (u₁ wm1 - u₁ wm) ≤ 1 / 8 :=
            h_dist_nsq _ _ (hδu₁ wm1 hwm1_dk wm hwm_dk (lt_of_lt_of_le (by rwa [dist_comm]) (min_le_left _ _)))
          have hd2 : normSq4 (u₂ wm1 - u₂ wm) ≤ 1 / 8 :=
            h_dist_nsq _ _ (hδu₂ wm1 hwm1_dk wm hwm_dk (lt_of_lt_of_le (by rwa [dist_comm]) (min_le_right _ _)))
          have hc1_sq : (inner4 v (u₁ wm1)) ^ 2 ≤ normSq4 v * (1 / 8) := by
            have heq1 : inner4 v (u₁ wm1) = inner4 v (u₁ wm1 - u₁ wm) := by
              rw [h_inner4_comm v (_ - _), h_inner4_sub_left, h_inner4_comm (u₁ wm1) v,
                  h_inner4_comm (u₁ wm) v, hv_wm1, sub_zero]
            rw [heq1]
            exact le_trans (h_cs4 v _) (mul_le_mul_of_nonneg_left hd1 (h_normSq4_nonneg v))
          have hc2_sq : (inner4 v (u₂ wm1)) ^ 2 ≤ normSq4 v * (1 / 8) := by
            have heq2 : inner4 v (u₂ wm1) = inner4 v (u₂ wm1 - u₂ wm) := by
              rw [h_inner4_comm v (_ - _), h_inner4_sub_left, h_inner4_comm (u₂ wm1) v,
                  h_inner4_comm (u₂ wm) v, hv_wm2, sub_zero]
            rw [heq2]
            exact le_trans (h_cs4 v _) (mul_le_mul_of_nonneg_left hd2 (h_normSq4_nonneg v))
          have hv_nsq0 : normSq4 v = 0 := by linarith [h_normSq4_nonneg v]
          exact hind_m c₁ c₂ ((h_normSq4_eq_zero v).mp hv_nsq0)
      refine ⟨fun z => chainVec n1_0 N (σ_clamp z), fun z => chainVec n2_0 N (σ_clamp z),
        h_chain_sm n1_0 N (le_refl N), h_chain_sm n2_0 N (le_refl N), ?_, ?_, ?_⟩
      · intro z
        have hN := h_chain_ind (σ_clamp z) (hσ_disk z) N (le_refl N)
        dsimp only at hN
        rw [div_self (ne_of_gt hN_pos), one_smul] at hN
        exact ⟨hN.1, hN.2.1⟩
      · intro z
        exact (h_chain_ind (σ_clamp z) (hσ_disk z) N (le_refl N)).2.2
      · intro z₁ z₂ hσ_eq
        exact ⟨congrArg (chainVec n1_0 N) hσ_eq, congrArg (chainVec n2_0 N) hσ_eq⟩
    obtain ⟨n₁_raw, n₂_raw, hn_raw_at, hn_raw_props, hn_raw_eq⟩ :=
      h_gs_family W₁ W₂ Set.univ
        (fun z _ => ⟨hW1_s.contDiffAt, hW2_s.contDiffAt⟩)
        (fun z _ => hW_ind z)
    have hn_raw_sm1 : ContDiff ℝ (⊤ : ℕ∞) n₁_raw :=
      contDiff_iff_contDiffAt.mpr fun z => (hn_raw_at z trivial).1
    have hn_raw_sm2 : ContDiff ℝ (⊤ : ℕ∞) n₂_raw :=
      contDiff_iff_contDiffAt.mpr fun z => (hn_raw_at z trivial).2
    have hn_raw_perp : ∀ z ∈ openDisk2 2, ∀ v : ℝ × ℝ,
        inner4 (fderiv ℝ D_vert z v) (n₁_raw z) = 0 ∧ inner4 (fderiv ℝ D_vert z v) (n₂_raw z) = 0 := by
      intro z hz
      obtain ⟨_, _, _, hspan⟩ := hn_raw_props z trivial
      obtain ⟨hw1, hw2⟩ := hW_orth z
      have hu1_orth := (hspan (u₁ (σ_clamp z))).mp ⟨hw1.1, hw2.1⟩
      have hu2_orth := (hspan (u₂ (σ_clamp z))).mp ⟨hw1.2, hw2.2⟩
      have hp1 := hσ_perp z hz (n₁_raw z)
        ⟨by rw [h_inner4_comm]; exact hu1_orth.1, by rw [h_inner4_comm]; exact hu2_orth.1⟩
      have hp2 := hσ_perp z hz (n₂_raw z)
        ⟨by rw [h_inner4_comm]; exact hu1_orth.2, by rw [h_inner4_comm]; exact hu2_orth.2⟩
      exact fun v => ⟨hp1 v, hp2 v⟩
    let sgn : ℝ :=
      if 0 < det3Vec (deriv K.curve 0) (n₁_raw (1, 0)).1 (n₂_raw (1, 0)).1 then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    let n₁_f : ℝ × ℝ → R3 × ℝ := n₁_raw
    let n₂_f : ℝ × ℝ → R3 × ℝ := fun z => sgn • n₂_raw z
    have hn_f_ortho : ∀ z : ℝ × ℝ, normSq4 (n₁_f z) = 1 ∧ normSq4 (n₂_f z) = 1 ∧ inner4 (n₁_f z) (n₂_f z) = 0 := by
      intro z
      obtain ⟨h1, h2, h12, _⟩ := hn_raw_props z trivial
      refine ⟨h1, ?_, ?_⟩
      · dsimp [n₂_f]; rw [h_normSq4_smul, hsgn_sq, one_mul, h2]
      · dsimp [n₁_f, n₂_f]; rw [h_inner4_comm, h_inner4_smul_left, h_inner4_comm, h12, mul_zero]
    have hn_circ_perp : ∀ θ : ℝ,
        (n₁_f (Real.cos θ, Real.sin θ)).2 = 0 ∧
        inner ℝ (deriv K.curve θ) (n₁_f (Real.cos θ, Real.sin θ)).1 = 0 ∧
        (n₂_f (Real.cos θ, Real.sin θ)).2 = 0 ∧
        inner ℝ (deriv K.curve θ) (n₂_f (Real.cos θ, Real.sin θ)).1 = 0 := by
      intro θ
      let zθ : ℝ × ℝ := (Real.cos θ, Real.sin θ)
      have hzθ_mem : zθ ∈ openDisk2 2 := by
        dsimp [zθ, openDisk2]; rw [Real.cos_sq_add_sin_sq]; norm_num
      have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 - δ) 2 := ⟨by linarith, by norm_num⟩
      have hc1 : ∀ v, inner4 (fderiv ℝ D_vert (1 * Real.cos θ, 1 * Real.sin θ) v) (n₁_raw zθ) = 0 := by
        simp only [one_mul]; exact fun v => (hn_raw_perp zθ hzθ_mem v).1
      have hc2 : ∀ v, inner4 (fderiv ℝ D_vert (1 * Real.cos θ, 1 * Real.sin θ) v) (n₂_raw zθ) = 0 := by
        simp only [one_mul]; exact fun v => (hn_raw_perp zθ hzθ_mem v).2
      rw [h_collar_perp 1 h1_mem θ] at hc1 hc2
      refine ⟨hc1.1, hc1.2, ?_, ?_⟩
      · change sgn * (n₂_raw zθ).2 = 0; rw [hc2.1, mul_zero]
      · change inner ℝ (deriv K.curve θ) (sgn • (n₂_raw zθ).1) = 0; rw [inner_smul_right, hc2.2, mul_zero]
    have h_det_sq : ∀ θ : ℝ,
        (det3Vec (deriv K.curve θ) (n₁_f (Real.cos θ, Real.sin θ)).1 (n₂_f (Real.cos θ, Real.sin θ)).1) ^ 2 =
        ‖deriv K.curve θ‖ ^ 2 := by
      intro θ
      set u := deriv K.curve θ
      set v := (n₁_f (Real.cos θ, Real.sin θ)).1
      set w := (n₂_f (Real.cos θ, Real.sin θ)).1
      obtain ⟨hn1_2, huv, hn2_2, huw⟩ := hn_circ_perp θ
      obtain ⟨hn1_n, hn2_n, hn12⟩ := hn_f_ortho (Real.cos θ, Real.sin θ)
      rw [h_normSq4_eq_inner4] at hn1_n hn2_n
      unfold inner4 at hn1_n hn2_n hn12
      rw [hn1_2] at hn1_n hn12
      rw [hn2_2] at hn2_n hn12
      simp only [mul_zero, add_zero] at hn1_n hn2_n hn12
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at huv huw hn12 hn1_n hn2_n ⊢
      unfold det3Vec
      linear_combination
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * ((v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hn2_n + hn1_n -
          (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) * hn12) -
        (v 0 * u 0 + v 1 * u 1 + v 2 * u 2) * ((v 0 * u 0 + v 1 * u 1 + v 2 * u 2) * hn2_n +
          huv - (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) * huw) +
        (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) * ((v 0 * u 0 + v 1 * u 1 + v 2 * u 2) * hn12 -
          (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * huw)
    have h_det_ne_zero : ∀ θ : ℝ,
        det3Vec (deriv K.curve θ) (n₁_f (Real.cos θ, Real.sin θ)).1 (n₂_f (Real.cos θ, Real.sin θ)).1 ≠ 0 := by
      intro θ h0
      have hsq := h_det_sq θ
      rw [h0, zero_pow two_ne_zero] at hsq
      exact K.immersion θ (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm))
    have h_det_pos : ∀ θ : ℝ,
        0 < det3Vec (deriv K.curve θ) (n₁_f (Real.cos θ, Real.sin θ)).1 (n₂_f (Real.cos θ, Real.sin θ)).1 := by
      let g : ℝ → ℝ := fun θ =>
        det3Vec (deriv K.curve θ) (n₁_f (Real.cos θ, Real.sin θ)).1 (n₂_f (Real.cos θ, Real.sin θ)).1
      have hg0 : 0 < g 0 := by
        have hg0_eq : g 0 = sgn * det3Vec (deriv K.curve 0) (n₁_raw (1, 0)).1 (n₂_raw (1, 0)).1 := by
          have hc0 : (Real.cos 0, Real.sin 0) = ((1 : ℝ), (0 : ℝ)) := by simp
          dsimp [g, n₁_f, n₂_f]
          rw [hc0]; unfold det3Vec; simp only [PiLp.smul_apply, smul_eq_mul]; ring
        have hraw_ne : det3Vec (deriv K.curve 0) (n₁_raw (1, 0)).1 (n₂_raw (1, 0)).1 ≠ 0 := by
          intro h0
          have := h_det_ne_zero 0
          change g 0 ≠ 0 at this
          rw [hg0_eq, h0, mul_zero] at this
          exact this rfl
        rw [hg0_eq]; dsimp [sgn]
        split_ifs with hpos
        · linarith
        · have := lt_of_le_of_ne (not_lt.mp hpos) hraw_ne; linarith
      have hg_cont : Continuous g := by
        have hu : Continuous (deriv K.curve) := K.smooth.continuous_deriv (by simp)
        have hv : Continuous (fun θ => (n₁_f (Real.cos θ, Real.sin θ)).1) :=
          hn_raw_sm1.continuous.fst.comp (Real.continuous_cos.prodMk Real.continuous_sin)
        have hw : Continuous (fun θ => (n₂_f (Real.cos θ, Real.sin θ)).1) :=
          (hn_raw_sm2.const_smul sgn).continuous.fst.comp (Real.continuous_cos.prodMk Real.continuous_sin)
        have hu_i : ∀ i : Fin 3, Continuous (fun θ => deriv K.curve θ i) :=
          fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hu
        have hv_i : ∀ i : Fin 3, Continuous (fun θ => (n₁_f (Real.cos θ, Real.sin θ)).1 i) :=
          fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hv
        have hw_i : ∀ i : Fin 3, Continuous (fun θ => (n₂_f (Real.cos θ, Real.sin θ)).1 i) :=
          fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hw
        exact (((hu_i 0).mul (((hv_i 1).mul (hw_i 2)).sub ((hv_i 2).mul (hw_i 1)))).sub
               ((hu_i 1).mul (((hv_i 0).mul (hw_i 2)).sub ((hv_i 2).mul (hw_i 0))))).add
              ((hu_i 2).mul (((hv_i 0).mul (hw_i 1)).sub ((hv_i 1).mul (hw_i 0))))
      intro θ
      by_contra hnp
      have hlt : g θ < 0 := lt_of_le_of_ne (not_lt.mp hnp) (h_det_ne_zero θ)
      rcases le_or_gt 0 θ with h0θ | hθ0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0θ hg_cont.continuousOn ⟨le_of_lt hlt, le_of_lt hg0⟩
        exact h_det_ne_zero c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc (le_of_lt hθ0) hg_cont.continuousOn ⟨le_of_lt hlt, le_of_lt hg0⟩
        exact h_det_ne_zero c hc
    refine ⟨n₁_f, n₂_f, hn_raw_sm1, hn_raw_sm2.const_smul sgn, hn_f_ortho, ?_, ?_, h_det_pos⟩
    · intro z hz v
      obtain ⟨hp1, hp2⟩ := hn_raw_perp z hz v
      refine ⟨hp1, ?_⟩
      dsimp [n₂_f]; rw [h_inner4_comm, h_inner4_smul_left, h_inner4_comm, hp2, mul_zero]
    · intro r hr θ
      obtain ⟨hw1_eq, hw2_eq⟩ := hW_eq (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ) (hσ_radial r hr θ)
      obtain ⟨hn1_eq, hn2_eq⟩ := hn_raw_eq _ _ hw1_eq hw2_eq
      obtain ⟨hn1_2, _, hn2_2, _⟩ := hn_circ_perp θ
      exact ⟨by dsimp [n₁_f] at hn1_2 ⊢; rw [hn1_eq]; exact Prod.ext rfl hn1_2,
             by dsimp [n₂_f] at hn2_2 ⊢; rw [hn2_eq]; exact Prod.ext rfl hn2_2⟩
  obtain ⟨ν₁, ν₂, hν₁_smooth, hν₂_smooth, hν₁_per, hν₂_per, hν_eq⟩ : ∃ ν₁ ν₂ : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) ν₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) ν₂ ∧
      (∀ θ : ℝ, ν₁ (θ + 2 * Real.pi) = ν₁ θ) ∧
      (∀ θ : ℝ, ν₂ (θ + 2 * Real.pi) = ν₂ θ) ∧
      (∀ θ : ℝ, ν₁ θ = (n₁ (Real.cos θ, Real.sin θ)).1 ∧ ν₂ θ = (n₂ (Real.cos θ, Real.sin θ)).1) := by
    refine ⟨fun θ => (n₁ (Real.cos θ, Real.sin θ)).1, fun θ => (n₂ (Real.cos θ, Real.sin θ)).1,
      hn₁_smooth.fst.comp (Real.contDiff_cos.prodMk Real.contDiff_sin),
      hn₂_smooth.fst.comp (Real.contDiff_cos.prodMk Real.contDiff_sin),
      fun θ => by dsimp; rw [Real.cos_add_two_pi, Real.sin_add_two_pi],
      fun θ => by dsimp; rw [Real.cos_add_two_pi, Real.sin_add_two_pi],
      fun _ => ⟨rfl, rfl⟩⟩
  have hν_det : ∀ θ : ℝ, 0 < det3Vec (deriv K.curve θ) (ν₁ θ) (ν₂ θ) := by
    intro θ; rw [(hν_eq θ).1, (hν_eq θ).2]; exact hn_det θ
  obtain ⟨η₁, hη₁_pos, h_tube⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₁,
      let τ : ℝ × (ℝ × ℝ) → R3 := fun p =>
        K.curve p.1 + (η * p.2.1) • ν₁ p.1 + (η * p.2.2) • ν₂ p.1
      Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
      (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        let L := fderiv ℝ τ (θ, w)
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) := by
    have h_deriv_per : ∀ (f : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) f →
        (∀ θ, f (θ + 2 * Real.pi) = f θ) → ∀ θ, deriv f (θ + 2 * Real.pi) = deriv f θ := by
      intro f hf hper θ
      have hin : HasDerivAt (fun s : ℝ => s + 2 * Real.pi) 1 θ :=
        (hasDerivAt_id θ).add_const (2 * Real.pi)
      have hcomp : HasDerivAt (fun s => f (s + 2 * Real.pi)) (deriv f (θ + 2 * Real.pi)) θ :=
        ((hf.differentiable (by simp) (θ + 2 * Real.pi)).hasDerivAt.scomp θ hin).congr_deriv (one_smul ℝ _)
      have heq : (fun s => f (s + 2 * Real.pi)) = f := funext hper
      rw [heq] at hcomp; exact hcomp.deriv.symm
    have h_det3_cont : ∀ (a b c : ℝ → R3), Continuous a → Continuous b → Continuous c →
        Continuous (fun θ => det3Vec (a θ) (b θ) (c θ)) := by
      intro a b c ha hb hc
      have ha_i : ∀ i : Fin 3, Continuous (fun θ => a θ i) :=
        fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp ha
      have hb_i : ∀ i : Fin 3, Continuous (fun θ => b θ i) :=
        fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hb
      have hc_i : ∀ i : Fin 3, Continuous (fun θ => c θ i) :=
        fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hc
      exact (((ha_i 0).mul (((hb_i 1).mul (hc_i 2)).sub ((hb_i 2).mul (hc_i 1)))).sub
             ((ha_i 1).mul (((hb_i 0).mul (hc_i 2)).sub ((hb_i 2).mul (hc_i 0))))).add
            ((ha_i 2).mul (((hb_i 0).mul (hc_i 1)).sub ((hb_i 1).mul (hc_i 0))))
    let d₀ : ℝ → ℝ := fun θ => det3Vec (deriv K.curve θ) (ν₁ θ) (ν₂ θ)
    have hd₀_cont : Continuous d₀ :=
      h_det3_cont _ _ _ (K.smooth.continuous_deriv (by simp)) hν₁_smooth.continuous hν₂_smooth.continuous
    have hd₀_per : ∀ θ, d₀ (θ + 2 * Real.pi) = d₀ θ := by
      intro θ; dsimp [d₀]
      rw [h_deriv_per K.curve K.smooth K.periodic θ, hν₁_per θ, hν₂_per θ]
    have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_refl 0, le_of_lt h2pi_pos⟩
    obtain ⟨θ_min, _, hθ_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hd₀_cont.continuousOn
    let c₀ : ℝ := d₀ θ_min
    have hc₀_pos : 0 < c₀ := hν_det θ_min
    have hd₀_ge : ∀ θ : ℝ, c₀ ≤ d₀ θ := by
      intro θ; rw [← hred_per d₀ hd₀_per θ]
      exact isMinOn_iff.mp hθ_min (red θ) ⟨(hred_mem θ).1, le_of_lt (hred_mem θ).2⟩
    let d₁ : ℝ → ℝ := fun θ =>
      |det3Vec (deriv ν₁ θ) (ν₁ θ) (ν₂ θ)| + |det3Vec (deriv ν₂ θ) (ν₁ θ) (ν₂ θ)|
    have hd₁_cont : Continuous d₁ :=
      (continuous_abs.comp (h_det3_cont _ _ _ (hν₁_smooth.continuous_deriv (by simp))
        hν₁_smooth.continuous hν₂_smooth.continuous)).add
      (continuous_abs.comp (h_det3_cont _ _ _ (hν₂_smooth.continuous_deriv (by simp))
        hν₁_smooth.continuous hν₂_smooth.continuous))
    have hd₁_per : ∀ θ, d₁ (θ + 2 * Real.pi) = d₁ θ := by
      intro θ; dsimp [d₁]
      rw [h_deriv_per ν₁ hν₁_smooth hν₁_per θ, h_deriv_per ν₂ hν₂_smooth hν₂_per θ,
          hν₁_per θ, hν₂_per θ]
    obtain ⟨θ_max, _, hθ_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hd₁_cont.continuousOn
    let M₁ : ℝ := d₁ θ_max
    have hM₁_nonneg : 0 ≤ M₁ := by dsimp [M₁, d₁]; positivity
    have hd₁_le : ∀ θ : ℝ, d₁ θ ≤ M₁ := by
      intro θ; rw [← hred_per d₁ hd₁_per θ]
      exact isMaxOn_iff.mp hθ_max (red θ) ⟨(hred_mem θ).1, le_of_lt (hred_mem θ).2⟩
    let T_scale : ℝ → ℝ × (ℝ × ℝ) → R3 := fun s p =>
      K.curve p.1 + (s * p.2.1) • ν₁ p.1 + (s * p.2.2) • ν₂ p.1
    have hT_smooth : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (T_scale s) := fun s =>
      ((K.smooth.comp contDiff_fst).add
        ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).smul (hν₁_smooth.comp contDiff_fst))).add
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).smul (hν₂_smooth.comp contDiff_fst))
    have hT_fderiv_cols : ∀ (s θ : ℝ) (w : ℝ × ℝ),
        fderiv ℝ (T_scale s) (θ, w) (1, (0, 0)) =
          deriv K.curve θ + (s * w.1) • deriv ν₁ θ + (s * w.2) • deriv ν₂ θ ∧
        fderiv ℝ (T_scale s) (θ, w) (0, (1, 0)) = s • ν₁ θ ∧
        fderiv ℝ (T_scale s) (θ, w) (0, (0, 1)) = s • ν₂ θ := by
      intro s θ w
      have hdiff : DifferentiableAt ℝ (T_scale s) (θ, w) := (hT_smooth s).differentiable (by simp) (θ, w)
      refine ⟨?_, ?_, ?_⟩
      · have hlhs := hdiff.hasFDerivAt.comp_hasDerivAt θ
          ((hasDerivAt_id θ).prodMk ((hasDerivAt_const θ w.1).prodMk (hasDerivAt_const θ w.2)))
        have hrhs : HasDerivAt (fun t => K.curve t + (s * w.1) • ν₁ t + (s * w.2) • ν₂ t)
            (deriv K.curve θ + (s * w.1) • deriv ν₁ θ + (s * w.2) • deriv ν₂ θ) θ :=
          (((K.smooth.differentiable (by simp) θ).hasDerivAt).add
            (((hν₁_smooth.differentiable (by simp) θ).hasDerivAt).const_smul (s * w.1))).add
            (((hν₂_smooth.differentiable (by simp) θ).hasDerivAt).const_smul (s * w.2))
        exact hlhs.unique hrhs
      · have hlhs := hdiff.hasFDerivAt.comp_hasDerivAt w.1
          ((hasDerivAt_const w.1 θ).prodMk ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)))
        have hmid : HasDerivAt (fun t : ℝ => (s * t) • ν₁ θ) (s • ν₁ θ) w.1 :=
          (((hasDerivAt_id w.1).const_mul s).smul_const (ν₁ θ)).congr_deriv (by simp)
        have hrhs : HasDerivAt (fun t => K.curve θ + (s * t) • ν₁ θ + (s * w.2) • ν₂ θ) (s • ν₁ θ) w.1 :=
          (((hasDerivAt_const w.1 (K.curve θ)).add hmid).add
            (hasDerivAt_const w.1 ((s * w.2) • ν₂ θ))).congr_deriv (by simp)
        exact hlhs.unique hrhs
      · have hlhs := hdiff.hasFDerivAt.comp_hasDerivAt w.2
          ((hasDerivAt_const w.2 θ).prodMk ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)))
        have hmid : HasDerivAt (fun t : ℝ => (s * t) • ν₂ θ) (s • ν₂ θ) w.2 :=
          (((hasDerivAt_id w.2).const_mul s).smul_const (ν₂ θ)).congr_deriv (by simp)
        have hrhs : HasDerivAt (fun t => K.curve θ + (s * w.1) • ν₁ θ + (s * t) • ν₂ θ) (s • ν₂ θ) w.2 :=
          ((hasDerivAt_const w.2 (K.curve θ + (s * w.1) • ν₁ θ)).add hmid).congr_deriv (by simp)
        exact hlhs.unique hrhs
    let T₁ : ℝ × (ℝ × ℝ) → R3 := T_scale 1
    have hT₁_per : ∀ θ u, T₁ (θ + 2 * Real.pi, u) = T₁ (θ, u) := by
      intro θ u; dsimp [T₁, T_scale]; rw [K.periodic θ, hν₁_per θ, hν₂_per θ]
    have hT₁_local_inj : ∀ θ_s : ℝ,
        ∃ U : Set (ℝ × (ℝ × ℝ)), IsOpen U ∧ (θ_s, (0, 0)) ∈ U ∧ Set.InjOn T₁ U := by
      intro θ_s
      let L₀ := fderiv ℝ T₁ (θ_s, (0, 0))
      obtain ⟨hc1, hc2, hc3⟩ := hT_fderiv_cols 1 θ_s (0, 0)
      simp only [mul_zero, zero_smul, add_zero, one_smul] at hc1 hc2 hc3
      have hL₀_inj : Function.Injective L₀ := by
        intro v₁ v₂ hv
        have hsub : L₀ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
        set q := v₁ - v₂
        have hq_sp : q = q.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
            q.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
            q.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
        have hcomb : q.1 • deriv K.curve θ_s + q.2.1 • ν₁ θ_s + q.2.2 • ν₂ θ_s = 0 := by
          have := hsub
          rw [hq_sp, map_add, map_add, map_smul, map_smul, map_smul] at this
          change q.1 • L₀ (1, (0, 0)) + q.2.1 • L₀ (0, (1, 0)) + q.2.2 • L₀ (0, (0, 1)) = 0 at this
          rwa [hc1, hc2, hc3] at this
        obtain ⟨hq1, hq2, hq3⟩ := h_cramer3 (ne_of_gt (hν_det θ_s)) hcomb
        exact sub_eq_zero.mp (Prod.ext hq1 (Prod.ext hq2 hq3))
      have h_dim : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = Module.finrank ℝ R3 := by simp [Module.finrank_prod]
      let e : (ℝ × (ℝ × ℝ)) ≃L[ℝ] R3 :=
        (L₀.toLinearMap.linearEquivOfInjective hL₀_inj h_dim).toContinuousLinearEquiv
      have he_eq : (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) = L₀ := ContinuousLinearMap.ext fun _ => rfl
      have hfderiv : HasFDerivAt T₁ (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) (θ_s, (0, 0)) := by
        rw [he_eq]; exact ((hT_smooth 1).differentiable (by simp) _).hasFDerivAt
      have hT_at : ContDiffAt ℝ (⊤ : ℕ∞) T₁ (θ_s, (0, 0)) := (hT_smooth 1).contDiffAt
      let φ := ContDiffAt.toOpenPartialHomeomorph T₁ hT_at hfderiv (by simp)
      refine ⟨φ.source, φ.open_source, hT_at.mem_toOpenPartialHomeomorph_source hfderiv (by simp), ?_⟩
      have hcoe : (φ : ℝ × (ℝ × ℝ) → R3) = T₁ := hT_at.toOpenPartialHomeomorph_coe hfderiv (by simp)
      simpa [hcoe] using φ.injOn
    have hex_m : ∃ m : ℕ,
        Set.InjOn T₁ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m : ℝ) + 1)))) := by
      by_contra hnone
      have hall : ∀ m : ℕ, ∃ p q : ℝ × (ℝ × ℝ),
          p ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m : ℝ) + 1))) ∧
          q ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m : ℝ) + 1))) ∧
          p ≠ q ∧ T₁ p = T₁ q := by
        intro m; by_contra hm; apply hnone
        refine ⟨m, fun p hp q hq heq => ?_⟩
        by_contra hne; exact hm ⟨p, q, hp, hq, hne, heq⟩
      choose p_seq q_seq hp_mem hq_mem hpq_ne hT_eq using hall
      let θ_m : ℕ → ℝ := fun m => (p_seq m).1
      let u_m : ℕ → ℝ × ℝ := fun m => (p_seq m).2
      let θ'_m : ℕ → ℝ := fun m => (q_seq m).1
      let u'_m : ℕ → ℝ × ℝ := fun m => (q_seq m).2
      let θ_hat : ℕ → ℝ := fun m =>
        if Real.pi < θ_m m - θ'_m m then θ'_m m + 2 * Real.pi
        else if θ_m m - θ'_m m < -Real.pi then θ'_m m - 2 * Real.pi
        else θ'_m m
      have h_hat_props : ∀ m : ℕ,
          |θ_m m - θ_hat m| ≤ Real.pi ∧
          θ_hat m ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) ∧
          (θ_m m, u_m m) ≠ (θ_hat m, u'_m m) ∧
          T₁ (θ_m m, u_m m) = T₁ (θ_hat m, u'_m m) := by
        intro m
        have hθ1 : 0 ≤ θ_m m ∧ θ_m m < 2 * Real.pi := (hp_mem m).1
        have hθ2 : 0 ≤ θ'_m m ∧ θ'_m m < 2 * Real.pi := (hq_mem m).1
        dsimp only [θ_hat]
        split_ifs with hhi hlo
        · refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            fun heq => by have := congrArg Prod.fst heq; dsimp at this; linarith,
            by rw [hT₁_per (θ'_m m) (u'_m m)]; exact hT_eq m⟩
        · refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            fun heq => by have := congrArg Prod.fst heq; dsimp at this; linarith, ?_⟩
          have hp := hT₁_per (θ'_m m - 2 * Real.pi) (u'_m m)
          rw [sub_add_cancel] at hp; rw [hp.symm]; exact hT_eq m
        · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hpq_ne m, hT_eq m⟩
      obtain ⟨⟨θ_star, θ_hat_star⟩, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
          (fun m => (⟨⟨(hp_mem m).1.1, le_of_lt (hp_mem m).1.2⟩, (h_hat_props m).2.1⟩ :
            (θ_m m, θ_hat m) ∈ Set.prod (Set.Icc (0 : ℝ) (2 * Real.pi)) (Set.Icc (-2 * Real.pi) (4 * Real.pi))))
      have h_u_zero : ∀ (v_seq : ℕ → ℝ × ℝ),
          (∀ m : ℕ, v_seq m ∈ openDisk2 (1 / ((m : ℝ) + 1))) →
          Filter.Tendsto v_seq Filter.atTop (nhds (0, 0)) := by
        intro v_seq hv
        have h_pos : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h_neg : Filter.Tendsto (fun m : ℕ => -(1 / ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
          simpa using h_pos.neg
        have hbnd : ∀ m : ℕ, |(v_seq m).1| ≤ 1 / ((m : ℝ) + 1) ∧ |(v_seq m).2| ≤ 1 / ((m : ℝ) + 1) := by
          intro m
          have hm_nn : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
          have h_lt : (v_seq m).1 ^ 2 + (v_seq m).2 ^ 2 < (1 / ((m : ℝ) + 1)) ^ 2 := hv m
          exact ⟨(abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg (v_seq m).2]) hm_nn).2,
                 (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg (v_seq m).1]) hm_nn).2⟩
        exact (tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg h_pos
            (fun m => (abs_le.mp (hbnd m).1).1) (fun m => (abs_le.mp (hbnd m).1).2)).prodMk_nhds
          (tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg h_pos
            (fun m => (abs_le.mp (hbnd m).2).1) (fun m => (abs_le.mp (hbnd m).2).2))
      have hp_lim : Filter.Tendsto (fun k => (θ_m (φ k), u_m (φ k))) Filter.atTop (nhds (θ_star, (0, 0))) :=
        (continuous_fst.continuousAt.tendsto.comp hφ_lim).prodMk_nhds
          ((h_u_zero u_m fun m => (hp_mem m).2).comp hφ_mono.tendsto_atTop)
      have hq_lim : Filter.Tendsto (fun k => (θ_hat (φ k), u'_m (φ k))) Filter.atTop (nhds (θ_hat_star, (0, 0))) :=
        (continuous_snd.continuousAt.tendsto.comp hφ_lim).prodMk_nhds
          ((h_u_zero u'_m fun m => (hq_mem m).2).comp hφ_mono.tendsto_atTop)
      have h_diff_le_pi : |θ_star - θ_hat_star| ≤ Real.pi :=
        le_of_tendsto ((continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousAt.tendsto.comp hφ_lim)
          (Filter.Eventually.of_forall fun k => (h_hat_props (φ k)).1)
      have hT_cont : Continuous T₁ := (hT_smooth 1).continuous
      have hT_lim1 : Filter.Tendsto (fun k => T₁ (θ_m (φ k), u_m (φ k))) Filter.atTop
          (nhds (T₁ (θ_star, (0, 0)))) := hT_cont.continuousAt.tendsto.comp hp_lim
      have hT_lim2 : Filter.Tendsto (fun k => T₁ (θ_hat (φ k), u'_m (φ k))) Filter.atTop
          (nhds (T₁ (θ_hat_star, (0, 0)))) := hT_cont.continuousAt.tendsto.comp hq_lim
      have hT_seq_eq : (fun k => T₁ (θ_m (φ k), u_m (φ k))) =
          (fun k => T₁ (θ_hat (φ k), u'_m (φ k))) := funext fun k => (h_hat_props (φ k)).2.2.2
      rw [hT_seq_eq] at hT_lim1
      have hK_eq : K.curve θ_star = K.curve θ_hat_star := by
        simpa [T₁, T_scale] using tendsto_nhds_unique hT_lim1 hT_lim2
      have hK_red_eq : K.curve (red θ_star) = K.curve (red θ_hat_star) := by
        rw [hred_per K.curve K.periodic, hred_per K.curve K.periodic, hK_eq]
      obtain ⟨k₀, hk₀_eq⟩ := hred_diff θ_star θ_hat_star
        (K.injOn (hred_mem θ_star) (hred_mem θ_hat_star) hK_red_eq)
      have h_theta_eq : θ_star = θ_hat_star := by
        by_cases hk0 : k₀ = 0
        · rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk₀_eq; exact hk₀_eq
        · exfalso
          have habs_real : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
          have h_ge_2pi : 2 * Real.pi ≤ |θ_star - θ_hat_star| := by
            have hdiff : θ_star - θ_hat_star = (k₀ : ℝ) * (2 * Real.pi) := by linarith
            rw [hdiff, abs_mul, abs_of_pos h2pi_pos]; nlinarith
          linarith [Real.pi_pos]
      rw [← h_theta_eq] at hq_lim
      obtain ⟨U, hU_open, hU_mem, hU_inj⟩ := hT₁_local_inj θ_star
      obtain ⟨k, hk1, hk2⟩ := ((hp_lim.eventually (hU_open.mem_nhds hU_mem)).and
        (hq_lim.eventually (hU_open.mem_nhds hU_mem))).exists
      exact (h_hat_props (φ k)).2.2.1 (hU_inj hk1 hk2 (h_hat_props (φ k)).2.2.2)
    obtain ⟨m₀, hm₀_inj⟩ := hex_m
    let η₁ : ℝ := min (1 / ((m₀ : ℝ) + 1)) (c₀ / (M₁ + 1))
    refine ⟨η₁, lt_min (by positivity) (div_pos hc₀_pos (by linarith)), ?_⟩
    intro η hη
    have hη_pos : 0 < η := hη.1
    have hη_lt1 : η < 1 / ((m₀ : ℝ) + 1) := lt_of_lt_of_le hη.2 (min_le_left _ _)
    have hη_lt2 : η < c₀ / (M₁ + 1) := lt_of_lt_of_le hη.2 (min_le_right _ _)
    constructor
    · intro p₁ hp₁ p₂ hp₂ heq
      have h_sc : ∀ p : ℝ × (ℝ × ℝ), p ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) →
          (p.1, η • p.2) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 (1 / ((m₀ : ℝ) + 1))) := by
        intro p hp; refine ⟨hp.1, ?_⟩
        show (η * p.2.1) ^ 2 + (η * p.2.2) ^ 2 < (1 / ((m₀ : ℝ) + 1)) ^ 2
        have hp2 : p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ^ 2 := hp.2
        have hη_sq : η ^ 2 < (1 / ((m₀ : ℝ) + 1)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
      have hinj := hm₀_inj (h_sc p₁ hp₁) (h_sc p₂ hp₂) (by simpa [T₁, T_scale] using heq)
      exact Prod.ext (Prod.ext_iff.mp hinj).1
        (smul_right_injective _ (ne_of_gt hη_pos) (Prod.ext_iff.mp hinj).2)
    · intro θ w hw
      obtain ⟨hc1, hc2, hc3⟩ := hT_fderiv_cols η θ w
      change 0 < det3Vec (fderiv ℝ (T_scale η) (θ, w) (1, (0, 0)))
                         (fderiv ℝ (T_scale η) (θ, w) (0, (1, 0)))
                         (fderiv ℝ (T_scale η) (θ, w) (0, (0, 1)))
      rw [hc1, hc2, hc3]
      have h_exp : det3Vec (deriv K.curve θ + (η * w.1) • deriv ν₁ θ + (η * w.2) • deriv ν₂ θ)
          (η • ν₁ θ) (η • ν₂ θ) =
          η ^ 2 * (d₀ θ + η * (w.1 * det3Vec (deriv ν₁ θ) (ν₁ θ) (ν₂ θ) +
                               w.2 * det3Vec (deriv ν₂ θ) (ν₁ θ) (ν₂ θ))) := by
        dsimp [d₀]; unfold det3Vec; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h_exp]
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
      have hw1_abs : |w.1| ≤ 1 := (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg w.2]) zero_le_one).2
      have hw2_abs : |w.2| ≤ 1 := (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg w.1]) zero_le_one).2
      set a₁ := det3Vec (deriv ν₁ θ) (ν₁ θ) (ν₂ θ)
      set a₂ := det3Vec (deriv ν₂ θ) (ν₁ θ) (ν₂ θ)
      have h_pert_abs : |w.1 * a₁ + w.2 * a₂| ≤ M₁ := by
        calc |w.1 * a₁ + w.2 * a₂|
          _ ≤ |w.1| * |a₁| + |w.2| * |a₂| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ 1 * |a₁| + 1 * |a₂| := add_le_add
            (mul_le_mul_of_nonneg_right hw1_abs (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hw2_abs (abs_nonneg _))
          _ = d₁ θ := by dsimp [d₁, a₁, a₂]; ring
          _ ≤ M₁ := hd₁_le θ
      have h_pert_ge : -M₁ ≤ w.1 * a₁ + w.2 * a₂ := (abs_le.mp h_pert_abs).1
      have hηM : η * M₁ < c₀ := by
        have : η * (M₁ + 1) < c₀ := (lt_div_iff₀ (by linarith)).mp hη_lt2
        nlinarith
      exact mul_pos (sq_pos_of_pos hη_pos) (by have := hd₀_ge θ; nlinarith)
  obtain ⟨η₂, hη₂_pos, h_disk⟩ : ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₂,
      let F : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
        D_vert p.1 + (η * p.2.1) • n₁ p.1 + (η * p.2.2) • n₂ p.1
      Set.InjOn F (Set.prod disk2 {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2}) ∧
      (∀ z ∈ disk2, ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 →
        Function.Bijective (fderiv ℝ F (z, w))) := by
    have h_circle1_compact : IsCompact circle1 :=
      IsCompact.of_isClosed_subset h_disk2_compact
        (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
        (fun _ hp => le_of_eq hp)
    let g_tan : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => normSq4 (fderiv ℝ D_vert q.1 q.2)
    have hg_tan_cont : Continuous g_tan := by
      have hv := (h_fderiv_apply_smooth hD_smooth).continuous
      exact (hv.fst.norm.pow 2).add (hv.snd.pow 2)
    have h_dc_ne : (Set.prod disk2 circle1).Nonempty :=
      ⟨((0, 0), (1, 0)), by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num,
                         by show (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num⟩
    obtain ⟨⟨z_min, v_min⟩, hz_vmin, h_tan_min⟩ :=
      (h_disk2_compact.prod h_circle1_compact).exists_isMinOn h_dc_ne hg_tan_cont.continuousOn
    let c_sq : ℝ := g_tan (z_min, v_min)
    have hc_sq_pos : 0 < c_sq := by
      refine lt_of_le_of_ne (h_normSq4_nonneg _) (fun h0 => ?_)
      have hf0 := (h_normSq4_eq_zero _).mp h0.symm
      have hv_ne : v_min ≠ (0, 0) := by
        intro hv0; have h1 : v_min.1 ^ 2 + v_min.2 ^ 2 = 1 := hz_vmin.2
        rw [hv0] at h1; norm_num at h1
      have hmap : fderiv ℝ D_vert z_min v_min = fderiv ℝ D_vert z_min (0, 0) := by
        rw [hf0, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero]
      exact hv_ne (hD_imm z_min (h_disk2_sub_open2 hz_vmin.1) hmap)
    have hD_pythag : ∀ z ∈ disk2, ∀ v : ℝ × ℝ,
        c_sq * (v.1 ^ 2 + v.2 ^ 2) ≤ normSq4 (fderiv ℝ D_vert z v) := by
      intro z hz v
      rcases eq_or_ne v (0, 0) with rfl | hv_ne
      · simp only [zero_pow two_ne_zero, add_zero, mul_zero]; exact h_normSq4_nonneg _
      · have hv_sq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
          by_contra hnp
          have h1 : v.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg v.2]) (sq_nonneg _)
          have h2 : v.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg v.1]) (sq_nonneg _)
          exact hv_ne (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
        let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
        have hr_sq : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (le_of_lt hv_sq_pos)
        let u : ℝ × ℝ := r⁻¹ • v
        have hu_circ : u ∈ circle1 := by
          show (r⁻¹ * v.1) ^ 2 + (r⁻¹ * v.2) ^ 2 = 1
          calc (r⁻¹ * v.1) ^ 2 + (r⁻¹ * v.2) ^ 2
            _ = (r ^ 2)⁻¹ * (v.1 ^ 2 + v.2 ^ 2) := by ring
            _ = (v.1 ^ 2 + v.2 ^ 2)⁻¹ * (v.1 ^ 2 + v.2 ^ 2) := by rw [hr_sq]
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hv_sq_pos)
        have h_min_u : c_sq ≤ normSq4 (fderiv ℝ D_vert z u) :=
          isMinOn_iff.mp h_tan_min (z, u) ⟨hz, hu_circ⟩
        have h_homog : normSq4 (fderiv ℝ D_vert z u) =
            (v.1 ^ 2 + v.2 ^ 2)⁻¹ * normSq4 (fderiv ℝ D_vert z v) := by
          dsimp [u]; rw [map_smul, h_normSq4_smul, inv_pow, hr_sq]
        rw [h_homog] at h_min_u
        have hm := mul_le_mul_of_nonneg_right h_min_u (le_of_lt hv_sq_pos)
        rwa [mul_right_comm, inv_mul_cancel₀ (ne_of_gt hv_sq_pos), one_mul] at hm
    have h_dn1_cont := (h_fderiv_apply_smooth hn₁_smooth).continuous
    have h_dn2_cont := (h_fderiv_apply_smooth hn₂_smooth).continuous
    let h_bound : ℝ × ℝ → ℝ := fun z =>
      normSq4 (fderiv ℝ n₁ z (1, 0)) + normSq4 (fderiv ℝ n₁ z (0, 1)) +
      normSq4 (fderiv ℝ n₂ z (1, 0)) + normSq4 (fderiv ℝ n₂ z (0, 1))
    have hh_bound_cont : Continuous h_bound := by
      have ns : ∀ {g : ℝ × ℝ → R3 × ℝ}, Continuous g → Continuous (fun z => normSq4 (g z)) :=
        fun hg => (hg.fst.norm.pow 2).add (hg.snd.pow 2)
      have c1 : Continuous (fun z : ℝ × ℝ => fderiv ℝ n₁ z (1, 0)) :=
        h_dn1_cont.comp (continuous_id.prodMk continuous_const)
      have c2 : Continuous (fun z : ℝ × ℝ => fderiv ℝ n₁ z (0, 1)) :=
        h_dn1_cont.comp (continuous_id.prodMk continuous_const)
      have c3 : Continuous (fun z : ℝ × ℝ => fderiv ℝ n₂ z (1, 0)) :=
        h_dn2_cont.comp (continuous_id.prodMk continuous_const)
      have c4 : Continuous (fun z : ℝ × ℝ => fderiv ℝ n₂ z (0, 1)) :=
        h_dn2_cont.comp (continuous_id.prodMk continuous_const)
      exact (((ns c1).add (ns c2)).add (ns c3)).add (ns c4)
    obtain ⟨z_max, _, hz_max⟩ := h_disk2_compact.exists_isMaxOn
      ⟨(0, 0), by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num⟩ hh_bound_cont.continuousOn
    let M_sq : ℝ := h_bound z_max
    have hM_sq_nonneg : 0 ≤ M_sq :=
      add_nonneg (add_nonneg (add_nonneg (h_normSq4_nonneg _) (h_normSq4_nonneg _)) (h_normSq4_nonneg _))
        (h_normSq4_nonneg _)
    have hh_bound_le : ∀ z ∈ disk2, h_bound z ≤ M_sq := fun z hz => isMaxOn_iff.mp hz_max z hz
    let F_scale : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun s p =>
      D_vert p.1 + (s * p.2.1) • n₁ p.1 + (s * p.2.2) • n₂ p.1
    have hF_smooth : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (F_scale s) := fun s =>
      ((hD_smooth.comp contDiff_fst).add
        ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).smul (hn₁_smooth.comp contDiff_fst))).add
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).smul (hn₂_smooth.comp contDiff_fst))
    have hF_fderiv_apply : ∀ (s : ℝ) (z w δz δw : ℝ × ℝ),
        fderiv ℝ (F_scale s) (z, w) (δz, δw) =
          (fderiv ℝ D_vert z δz + (s * δw.1) • n₁ z + (s * δw.2) • n₂ z) +
          ((s * w.1) • fderiv ℝ n₁ z δz + (s * w.2) • fderiv ℝ n₂ z δz) := by
      intro s z w δz δw
      have hdiff : DifferentiableAt ℝ (F_scale s) (z, w) := (hF_smooth s).differentiable (by simp) (z, w)
      have h_base : fderiv ℝ (F_scale s) (z, w) (δz, (0, 0)) =
          fderiv ℝ D_vert z δz + (s * w.1) • fderiv ℝ n₁ z δz + (s * w.2) • fderiv ℝ n₂ z δz := by
        have hin : HasFDerivAt (fun z' : ℝ × ℝ => (z', w))
            ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) z :=
          (hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)
        have hlhs := hdiff.hasFDerivAt.comp z hin
        have hrhs : HasFDerivAt (fun z' : ℝ × ℝ => D_vert z' + (s * w.1) • n₁ z' + (s * w.2) • n₂ z')
            (fderiv ℝ D_vert z + (s * w.1) • fderiv ℝ n₁ z + (s * w.2) • fderiv ℝ n₂ z) z :=
          (((hD_smooth.differentiable (by simp) z).hasFDerivAt).add
            (((hn₁_smooth.differentiable (by simp) z).hasFDerivAt).const_smul (s * w.1))).add
            (((hn₂_smooth.differentiable (by simp) z).hasFDerivAt).const_smul (s * w.2))
        exact ContinuousLinearMap.ext_iff.mp (hlhs.unique hrhs) δz
      have hw1 : fderiv ℝ (F_scale s) (z, w) ((0, 0), (1, 0)) = s • n₁ z := by
        have hlhs := hdiff.hasFDerivAt.comp_hasDerivAt w.1
          ((hasDerivAt_const w.1 z).prodMk ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)))
        have hmid : HasDerivAt (fun t : ℝ => (s * t) • n₁ z) (s • n₁ z) w.1 :=
          (((hasDerivAt_id w.1).const_mul s).smul_const (n₁ z)).congr_deriv (by simp)
        have hrhs : HasDerivAt (fun t => D_vert z + (s * t) • n₁ z + (s * w.2) • n₂ z) (s • n₁ z) w.1 :=
          (((hasDerivAt_const w.1 (D_vert z)).add hmid).add
            (hasDerivAt_const w.1 ((s * w.2) • n₂ z))).congr_deriv (by simp)
        exact hlhs.unique hrhs
      have hw2 : fderiv ℝ (F_scale s) (z, w) ((0, 0), (0, 1)) = s • n₂ z := by
        have hlhs := hdiff.hasFDerivAt.comp_hasDerivAt w.2
          ((hasDerivAt_const w.2 z).prodMk ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)))
        have hmid : HasDerivAt (fun t : ℝ => (s * t) • n₂ z) (s • n₂ z) w.2 :=
          (((hasDerivAt_id w.2).const_mul s).smul_const (n₂ z)).congr_deriv (by simp)
        have hrhs : HasDerivAt (fun t => D_vert z + (s * w.1) • n₁ z + (s * t) • n₂ z) (s • n₂ z) w.2 :=
          ((hasDerivAt_const w.2 (D_vert z + (s * w.1) • n₁ z)).add hmid).congr_deriv (by simp)
        exact hlhs.unique hrhs
      have hsplit : (δz, δw) = (δz, ((0 : ℝ), (0 : ℝ))) +
          δw.1 • (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) +
          δw.2 • (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
      rw [hsplit, map_add, map_add, map_smul, map_smul, h_base, hw1, hw2, smul_smul, smul_smul]
      simp only [mul_comm δw.1 s, mul_comm δw.2 s]; abel
    let F₁ := F_scale 1
    have hF₁_local_inj : ∀ z_s ∈ disk2,
        ∃ V : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsOpen V ∧ (z_s, (0, 0)) ∈ V ∧ Set.InjOn F₁ V := by
      intro z_s hz_s
      let L₀ := fderiv ℝ F₁ (z_s, (0, 0))
      have hL₀_inj : Function.Injective L₀ := by
        intro p₁ p₂ hp
        have hsub : L₀ (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
        set q := p₁ - p₂
        have happly := hF_fderiv_apply 1 z_s (0, 0) q.1 q.2
        simp only [one_mul, mul_zero, zero_smul, add_zero] at happly
        have hA0 : fderiv ℝ D_vert z_s q.1 + q.2.1 • n₁ z_s + q.2.2 • n₂ z_s = 0 := by
          rw [← happly]; exact hsub
        obtain ⟨ho1, ho2, ho12⟩ := hn_ortho z_s
        obtain ⟨hp1, hp2⟩ := hn_perp z_s (h_disk2_sub_open2 hz_s) q.1
        have hnsq : normSq4 (fderiv ℝ D_vert z_s q.1 + q.2.1 • n₁ z_s + q.2.2 • n₂ z_s) =
            normSq4 (fderiv ℝ D_vert z_s q.1) + q.2.1 ^ 2 + q.2.2 ^ 2 := by
          rw [h_pythag3]
          · rw [h_normSq4_smul, h_normSq4_smul, ho1, ho2, mul_one, mul_one]
          · rw [h_inner4_comm, h_inner4_smul_left, h_inner4_comm, hp1, mul_zero]
          · rw [h_inner4_comm, h_inner4_smul_left, h_inner4_comm, hp2, mul_zero]
          · rw [h_inner4_smul_left, h_inner4_comm, h_inner4_smul_left, h_inner4_comm, ho12]; ring
        rw [hA0, (h_normSq4_eq_zero 0).mpr rfl] at hnsq
        have hpy := hD_pythag z_s hz_s q.1
        have hq1_sq : q.1.1 ^ 2 + q.1.2 ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right (by linarith [sq_nonneg q.2.1, sq_nonneg q.2.2]) hc_sq_pos)
            (by positivity)
        have hq1_1 : q.1.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.1.2]) (sq_nonneg _))
        have hq1_2 : q.1.2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.1.1]) (sq_nonneg _))
        have hq2_1 : q.2.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [h_normSq4_nonneg (fderiv ℝ D_vert z_s q.1), sq_nonneg q.2.2]) (sq_nonneg _))
        have hq2_2 : q.2.2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [h_normSq4_nonneg (fderiv ℝ D_vert z_s q.1), sq_nonneg q.2.1]) (sq_nonneg _))
        exact sub_eq_zero.mp (Prod.ext (Prod.ext hq1_1 hq1_2) (Prod.ext hq2_1 hq2_2))
      have h_dim : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = Module.finrank ℝ (R3 × ℝ) := by
        simp [Module.finrank_prod]
      let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] (R3 × ℝ) :=
        (L₀.toLinearMap.linearEquivOfInjective hL₀_inj h_dim).toContinuousLinearEquiv
      have he_eq : (e : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (R3 × ℝ)) = L₀ := ContinuousLinearMap.ext fun _ => rfl
      have hfderiv : HasFDerivAt F₁ (e : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (R3 × ℝ)) (z_s, (0, 0)) := by
        rw [he_eq]; exact ((hF_smooth 1).differentiable (by simp) _).hasFDerivAt
      have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F₁ (z_s, (0, 0)) := (hF_smooth 1).contDiffAt
      let φ := ContDiffAt.toOpenPartialHomeomorph F₁ hF_at hfderiv (by simp)
      refine ⟨φ.source, φ.open_source, hF_at.mem_toOpenPartialHomeomorph_source hfderiv (by simp), ?_⟩
      have hcoe : (φ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) = F₁ := hF_at.toOpenPartialHomeomorph_coe hfderiv (by simp)
      simpa [hcoe] using φ.injOn
    have hex_m1 : ∃ m : ℕ,
        Set.InjOn F₁ (Set.prod disk2 {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2}) := by
      by_contra hnone
      have hall : ∀ m : ℕ, ∃ p q : (ℝ × ℝ) × (ℝ × ℝ),
          p ∈ Set.prod disk2 {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2} ∧
          q ∈ Set.prod disk2 {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2} ∧
          p ≠ q ∧ F₁ p = F₁ q := by
        intro m; by_contra hm; apply hnone
        refine ⟨m, fun p hp q hq heq => ?_⟩
        by_contra hne; exact hm ⟨p, q, hp, hq, hne, heq⟩
      choose p_seq q_seq hp_mem hq_mem hpq_ne hF_eq using hall
      obtain ⟨⟨z_star, z'_star⟩, hz_stars, φ, hφ_mono, hφ_lim⟩ :=
        (h_disk2_compact.prod h_disk2_compact).tendsto_subseq
          (fun m => (⟨(hp_mem m).1, (hq_mem m).1⟩ : ((p_seq m).1, (q_seq m).1) ∈ Set.prod disk2 disk2))
      have h_u_zero : ∀ (v_seq : ℕ → ℝ × ℝ),
          (∀ m : ℕ, (v_seq m).1 ^ 2 + (v_seq m).2 ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2) →
          Filter.Tendsto v_seq Filter.atTop (nhds (0, 0)) := by
        intro v_seq hv
        have h_pos : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h_neg : Filter.Tendsto (fun m : ℕ => -(1 / ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
          simpa using h_pos.neg
        have hbnd : ∀ m : ℕ, |(v_seq m).1| ≤ 1 / ((m : ℝ) + 1) ∧ |(v_seq m).2| ≤ 1 / ((m : ℝ) + 1) := by
          intro m
          have hm_nn : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
          have h_le := hv m
          exact ⟨(abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg (v_seq m).2]) hm_nn).2,
                 (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith [sq_nonneg (v_seq m).1]) hm_nn).2⟩
        exact (tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg h_pos
            (fun m => (abs_le.mp (hbnd m).1).1) (fun m => (abs_le.mp (hbnd m).1).2)).prodMk_nhds
          (tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg h_pos
            (fun m => (abs_le.mp (hbnd m).2).1) (fun m => (abs_le.mp (hbnd m).2).2))
      have hp_lim : Filter.Tendsto (fun k => p_seq (φ k)) Filter.atTop (nhds (z_star, (0, 0))) :=
        (continuous_fst.continuousAt.tendsto.comp hφ_lim).prodMk_nhds
          ((h_u_zero (fun m => (p_seq m).2) fun m => (hp_mem m).2).comp hφ_mono.tendsto_atTop)
      have hq_lim : Filter.Tendsto (fun k => q_seq (φ k)) Filter.atTop (nhds (z'_star, (0, 0))) :=
        (continuous_snd.continuousAt.tendsto.comp hφ_lim).prodMk_nhds
          ((h_u_zero (fun m => (q_seq m).2) fun m => (hq_mem m).2).comp hφ_mono.tendsto_atTop)
      have hF_cont : Continuous F₁ := (hF_smooth 1).continuous
      have hF_lim1 : Filter.Tendsto (fun k => F₁ (p_seq (φ k))) Filter.atTop
          (nhds (F₁ (z_star, (0, 0)))) := hF_cont.continuousAt.tendsto.comp hp_lim
      have hF_lim2 : Filter.Tendsto (fun k => F₁ (q_seq (φ k))) Filter.atTop
          (nhds (F₁ (z'_star, (0, 0)))) := hF_cont.continuousAt.tendsto.comp hq_lim
      have hF_seq_eq : (fun k => F₁ (p_seq (φ k))) = (fun k => F₁ (q_seq (φ k))) :=
        funext fun k => hF_eq (φ k)
      rw [hF_seq_eq] at hF_lim1
      have hD_eq : D_vert z_star = D_vert z'_star := by
        simpa [F₁, F_scale] using tendsto_nhds_unique hF_lim1 hF_lim2
      have hz_eq : z_star = z'_star :=
        hD_inj (h_disk2_sub_open2 hz_stars.1) (h_disk2_sub_open2 hz_stars.2) hD_eq
      rw [← hz_eq] at hq_lim
      obtain ⟨V, hV_open, hV_mem, hV_inj⟩ := hF₁_local_inj z_star hz_stars.1
      obtain ⟨k, hk1, hk2⟩ := ((hp_lim.eventually (hV_open.mem_nhds hV_mem)).and
        (hq_lim.eventually (hV_open.mem_nhds hV_mem))).exists
      exact hpq_ne (φ k) (hV_inj hk1 hk2 (hF_eq (φ k)))
    obtain ⟨m₁, hm₁_inj⟩ := hex_m1
    let η_deriv : ℝ := min 1 (c_sq / (8 * (M_sq + 1)))
    let η₂ : ℝ := min (1 / ((m₁ : ℝ) + 1)) η_deriv
    refine ⟨η₂, lt_min (by positivity) (lt_min zero_lt_one (div_pos hc_sq_pos (by linarith))), ?_⟩
    intro η hη
    have hη_pos : 0 < η := hη.1
    have hη_lt_m1 : η < 1 / ((m₁ : ℝ) + 1) := lt_of_lt_of_le hη.2 (min_le_left _ _)
    have hη_lt_d : η < η_deriv := lt_of_lt_of_le hη.2 (min_le_right _ _)
    constructor
    · intro p₁ hp₁ p₂ hp₂ heq
      have h_sc : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
          p ∈ Set.prod disk2 {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2} →
          (p.1, η • p.2) ∈ Set.prod disk2 {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ (1 / ((m₁ : ℝ) + 1)) ^ 2} := by
        intro p hp; refine ⟨hp.1, ?_⟩
        show (η * p.2.1) ^ 2 + (η * p.2.2) ^ 2 ≤ (1 / ((m₁ : ℝ) + 1)) ^ 2
        have hp2 : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hp.2
        have hη_sq : η ^ 2 ≤ (1 / ((m₁ : ℝ) + 1)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2, sq_nonneg η]
      have hinj := hm₁_inj (h_sc p₁ hp₁) (h_sc p₂ hp₂) (by simpa [F₁, F_scale] using heq)
      exact Prod.ext (Prod.ext_iff.mp hinj).1
        (smul_right_injective _ (ne_of_gt hη_pos) (Prod.ext_iff.mp hinj).2)
    · intro z hz w hw
      have h_inj : Function.Injective (fderiv ℝ (F_scale η) (z, w)) := by
        intro p₁ p₂ hp
        have hsub : fderiv ℝ (F_scale η) (z, w) (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
        set q := p₁ - p₂
        have happly := hF_fderiv_apply η z w q.1 q.2
        set A := fderiv ℝ D_vert z q.1 + (η * q.2.1) • n₁ z + (η * q.2.2) • n₂ z
        set B := (η * w.1) • fderiv ℝ n₁ z q.1 + (η * w.2) • fderiv ℝ n₂ z q.1
        have hA_eq_negB : A = -B := eq_neg_of_add_eq_zero_left (by rw [← happly]; exact hsub)
        have hnsq_eq : normSq4 A = normSq4 B := by
          rw [hA_eq_negB, show (-B : R3 × ℝ) = (-1 : ℝ) • B by simp, h_normSq4_smul]; ring
        obtain ⟨ho1, ho2, ho12⟩ := hn_ortho z
        obtain ⟨hp1, hp2⟩ := hn_perp z (h_disk2_sub_open2 hz) q.1
        have hnsq_A : normSq4 A = normSq4 (fderiv ℝ D_vert z q.1) + η ^ 2 * (q.2.1 ^ 2 + q.2.2 ^ 2) := by
          dsimp [A]
          rw [h_pythag3]
          · rw [h_normSq4_smul, h_normSq4_smul, ho1, ho2]; ring
          · rw [h_inner4_comm, h_inner4_smul_left, h_inner4_comm, hp1, mul_zero]
          · rw [h_inner4_comm, h_inner4_smul_left, h_inner4_comm, hp2, mul_zero]
          · rw [h_inner4_smul_left, h_inner4_comm, h_inner4_smul_left, h_inner4_comm, ho12]; ring
        have hdn_bd : ∀ (g : ℝ × ℝ → R3 × ℝ),
            normSq4 (fderiv ℝ g z q.1) ≤
            2 * (q.1.1 ^ 2 + q.1.2 ^ 2) * (normSq4 (fderiv ℝ g z (1, 0)) + normSq4 (fderiv ℝ g z (0, 1))) := by
          intro g
          have hq_sp : q.1 = q.1.1 • ((1 : ℝ), (0 : ℝ)) + q.1.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          calc normSq4 (fderiv ℝ g z q.1)
            _ = normSq4 (q.1.1 • fderiv ℝ g z (1, 0) + q.1.2 • fderiv ℝ g z (0, 1)) := by
              conv_lhs => rw [hq_sp, map_add, map_smul, map_smul]
            _ ≤ 2 * normSq4 (q.1.1 • fderiv ℝ g z (1, 0)) + 2 * normSq4 (q.1.2 • fderiv ℝ g z (0, 1)) :=
              h_normSq4_add_le _ _
            _ = 2 * q.1.1 ^ 2 * normSq4 (fderiv ℝ g z (1, 0)) + 2 * q.1.2 ^ 2 * normSq4 (fderiv ℝ g z (0, 1)) := by
              rw [h_normSq4_smul, h_normSq4_smul]; ring
            _ ≤ 2 * (q.1.1 ^ 2 + q.1.2 ^ 2) * (normSq4 (fderiv ℝ g z (1, 0)) + normSq4 (fderiv ℝ g z (0, 1))) := by
              nlinarith [sq_nonneg q.1.1, sq_nonneg q.1.2,
                         h_normSq4_nonneg (fderiv ℝ g z (1, 0)), h_normSq4_nonneg (fderiv ℝ g z (0, 1))]
        have hnsq_B : normSq4 B ≤ 4 * η ^ 2 * M_sq * (q.1.1 ^ 2 + q.1.2 ^ 2) := by
          have hw1_sq : w.1 ^ 2 ≤ 1 := by linarith [sq_nonneg w.2]
          have hw2_sq : w.2 ^ 2 ≤ 1 := by linarith [sq_nonneg w.1]
          have hhb := hh_bound_le z hz
          dsimp [h_bound] at hhb
          calc normSq4 B
            _ ≤ 2 * normSq4 ((η * w.1) • fderiv ℝ n₁ z q.1) + 2 * normSq4 ((η * w.2) • fderiv ℝ n₂ z q.1) :=
              h_normSq4_add_le _ _
            _ = 2 * η ^ 2 * w.1 ^ 2 * normSq4 (fderiv ℝ n₁ z q.1) +
                2 * η ^ 2 * w.2 ^ 2 * normSq4 (fderiv ℝ n₂ z q.1) := by
              rw [h_normSq4_smul, h_normSq4_smul]; ring
            _ ≤ 2 * η ^ 2 * 1 * normSq4 (fderiv ℝ n₁ z q.1) +
                2 * η ^ 2 * 1 * normSq4 (fderiv ℝ n₂ z q.1) :=
              add_le_add
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1_sq (by positivity)) (h_normSq4_nonneg _))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2_sq (by positivity)) (h_normSq4_nonneg _))
            _ ≤ 4 * η ^ 2 * M_sq * (q.1.1 ^ 2 + q.1.2 ^ 2) := by
              have hsum_le : normSq4 (fderiv ℝ n₁ z q.1) + normSq4 (fderiv ℝ n₂ z q.1) ≤
                  2 * (q.1.1 ^ 2 + q.1.2 ^ 2) * M_sq := by
                have h12 := add_le_add (hdn_bd n₁) (hdn_bd n₂)
                have hhm := mul_le_mul_of_nonneg_left hhb (show 0 ≤ 2 * (q.1.1 ^ 2 + q.1.2 ^ 2) by positivity)
                linarith
              have hm := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * η ^ 2 by positivity)
              linarith
        have hη_sq_bd : 4 * η ^ 2 * M_sq ≤ c_sq / 2 := by
          have hη_le1 : η ≤ 1 := le_trans (le_of_lt hη_lt_d) (min_le_left _ _)
          have hη_le2 : η ≤ c_sq / (8 * (M_sq + 1)) := le_trans (le_of_lt hη_lt_d) (min_le_right _ _)
          have hη2_le : η ^ 2 ≤ c_sq / (8 * (M_sq + 1)) := by
            calc η ^ 2 = η * η := sq η
              _ ≤ 1 * (c_sq / (8 * (M_sq + 1))) := mul_le_mul hη_le1 hη_le2 (le_of_lt hη_pos) zero_le_one
              _ = c_sq / (8 * (M_sq + 1)) := one_mul _
          have h8 := (le_div_iff₀ (by linarith)).mp hη2_le
          nlinarith
        have hA_lo : c_sq * (q.1.1 ^ 2 + q.1.2 ^ 2) + η ^ 2 * (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ normSq4 A := by
          rw [hnsq_A]; linarith [hD_pythag z hz q.1]
        have hB_hi : normSq4 B ≤ (c_sq / 2) * (q.1.1 ^ 2 + q.1.2 ^ 2) :=
          le_trans hnsq_B (mul_le_mul_of_nonneg_right hη_sq_bd (by positivity))
        have h_comb_le : (c_sq / 2) * (q.1.1 ^ 2 + q.1.2 ^ 2) + η ^ 2 * (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ 0 := by
          linarith
        have hη_sq_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
        have hq1_sq0 : q.1.1 ^ 2 + q.1.2 ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right
            (by linarith [show 0 ≤ η ^ 2 * (q.2.1 ^ 2 + q.2.2 ^ 2) by positivity]) (half_pos hc_sq_pos))
            (by positivity)
        have hq2_sq0 : q.2.1 ^ 2 + q.2.2 ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right
            (by linarith [show 0 ≤ (c_sq / 2) * (q.1.1 ^ 2 + q.1.2 ^ 2) by positivity]) hη_sq_pos)
            (by positivity)
        have hq11 : q.1.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.1.2]) (sq_nonneg _))
        have hq12 : q.1.2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.1.1]) (sq_nonneg _))
        have hq21 : q.2.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.2.2]) (sq_nonneg _))
        have hq22 : q.2.2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.2.1]) (sq_nonneg _))
        exact sub_eq_zero.mp (Prod.ext (Prod.ext hq11 hq12) (Prod.ext hq21 hq22))
      have h_dim : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = Module.finrank ℝ (R3 × ℝ) := by
        simp [Module.finrank_prod]
      exact ⟨h_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_dim).mp h_inj⟩
  let K_in : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (1 - δ / 4) ^ 2}
  have hKin_compact : IsCompact K_in :=
    IsCompact.of_isClosed_subset h_disk2_compact
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      (fun p hp => by
        show p.1 ^ 2 + p.2 ^ 2 ≤ 1
        have : (1 - δ / 4) ^ 2 ≤ 1 := by nlinarith
        linarith [show p.1 ^ 2 + p.2 ^ 2 ≤ (1 - δ / 4) ^ 2 from hp])
  have h0_Kin : ((0 : ℝ), (0 : ℝ)) ∈ K_in := by
    show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ (1 - δ / 4) ^ 2
    simp only [zero_pow two_ne_zero, add_zero]; exact sq_nonneg _
  obtain ⟨z_min_h, hz_min_mem, hz_min_h⟩ :=
    hKin_compact.exists_isMinOn ⟨(0, 0), h0_Kin⟩ hD_smooth.continuous.snd.continuousOn
  let m₂ : ℝ := (D_vert z_min_h).2
  have hm₂_pos : 0 < m₂ := by
    apply hD_pos z_min_h
    show z_min_h.1 ^ 2 + z_min_h.2 ^ 2 < 1 ^ 2
    have hle : z_min_h.1 ^ 2 + z_min_h.2 ^ 2 ≤ (1 - δ / 4) ^ 2 := hz_min_mem
    nlinarith
  have hm₂_le : ∀ z ∈ K_in, m₂ ≤ (D_vert z).2 := fun z hz => isMinOn_iff.mp hz_min_h z hz
  let η : ℝ := (1 / 2) * min η₁ (min η₂ m₂)
  have h_min_pos : 0 < min η₁ (min η₂ m₂) := lt_min hη₁_pos (lt_min hη₂_pos hm₂_pos)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_lt1 : η < η₁ := by have := min_le_left η₁ (min η₂ m₂); dsimp [η]; linarith
  have hη_lt2 : η < η₂ := by
    have := le_trans (min_le_right η₁ (min η₂ m₂)) (min_le_left η₂ m₂); dsimp [η]; linarith
  have hη_lt_m2 : η < m₂ := by
    have := le_trans (min_le_right η₁ (min η₂ m₂)) (min_le_right η₂ m₂); dsimp [η]; linarith
  obtain ⟨τ, f₂, hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det,
          hf₂_smooth, hf₂_disk_inj, hf₂_disk_bij, hf₂_collar, hf₂_snd_eq⟩ :
      ∃ (τ : ℝ × (ℝ × ℝ) → R3) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
        ContDiff ℝ (⊤ : ℕ∞) τ ∧
        (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) ∧
        (∀ θ, τ (θ, (0, 0)) = K.curve θ) ∧
        Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
        (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
          let L := fderiv ℝ τ (θ, w)
          0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
        ContDiff ℝ (⊤ : ℕ∞) f₂ ∧
        Set.InjOn f₂ (Set.prod disk2 {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2}) ∧
        (∀ z ∈ disk2, ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 →
          Function.Bijective (fderiv ℝ f₂ (z, w))) ∧
        (∀ r ∈ Set.Ioo (1 - δ / 4) 2, ∀ θ : ℝ, ∀ w : ℝ × ℝ,
          f₂ ((r * Real.cos θ, r * Real.sin θ), w) = (τ (θ, w), 1 - r)) ∧
        (∀ z w : ℝ × ℝ, (f₂ (z, w)).2 = (D_vert z).2 + η * (w.1 • n₁ z + w.2 • n₂ z).2) := by
    let τ_raw : ℝ × (ℝ × ℝ) → R3 := fun p =>
      K.curve p.1 + (η * p.2.1) • ν₁ p.1 + (η * p.2.2) • ν₂ p.1
    let f₂_raw : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
      D_vert p.1 + (η * p.2.1) • n₁ p.1 + (η * p.2.2) • n₂ p.1
    obtain ⟨h_t_inj, h_t_det⟩ := h_tube η ⟨hη_pos, hη_lt1⟩
    obtain ⟨h_d_inj, h_d_bij⟩ := h_disk η ⟨hη_pos, hη_lt2⟩
    refine ⟨τ_raw, f₂_raw,
      ((K.smooth.comp contDiff_fst).add
        ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).smul (hν₁_smooth.comp contDiff_fst))).add
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).smul (hν₂_smooth.comp contDiff_fst)),
      fun θ w => by dsimp [τ_raw]; rw [K.periodic θ, hν₁_per θ, hν₂_per θ],
      fun θ => by dsimp [τ_raw]; simp,
      h_t_inj, h_t_det,
      ((hD_smooth.comp contDiff_fst).add
        ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).smul (hn₁_smooth.comp contDiff_fst))).add
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).smul (hn₂_smooth.comp contDiff_fst)),
      h_d_inj, h_d_bij, ?_, fun z w => by dsimp [f₂_raw]; ring⟩
    intro r hr θ w
    obtain ⟨hn1_r, hn2_r⟩ := hn_radial r (le_of_lt hr.1) θ
    dsimp [f₂_raw, τ_raw]
    rw [hD_vert r ⟨by linarith [hr.1], hr.2⟩ θ, hn1_r, hn2_r, ← (hν_eq θ).1, ← (hν_eq θ).2]
    ext <;> simp
  set r_min : ℝ := 1 - δ / 4
  have hr_pos : 0 < r_min := by dsimp [r_min]; linarith
  have hr_lt1 : r_min < 1 := by dsimp [r_min]; linarith
  have h_polar_f₂ : ∀ z : ℝ × ℝ, r_min ^ 2 < z.1 ^ 2 + z.2 ^ 2 → z ∈ openDisk2 2 → ∀ w : ℝ × ℝ,
      f₂ (z, w) = (τ (polarAngle z, w), 1 - polarRadius z) := by
    intro z hlo hhi w
    have hr_mem : polarRadius z ∈ Set.Ioo r_min 2 :=
      ⟨(Real.lt_sqrt (le_of_lt hr_pos)).mpr hlo, (Real.sqrt_lt' (by norm_num)).mpr hhi⟩
    conv_lhs => rw [← h_polar_cos_sin z]
    exact hf₂_collar (polarRadius z) hr_mem (polarAngle z) w
  have h_outer_inj : Set.InjOn f₂
      (Set.prod {z : ℝ × ℝ | 1 ≤ z.1 ^ 2 + z.2 ^ 2 ∧ z ∈ openDisk2 2} (openDisk2 (1 / 2))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hr_sq_lt1 : r_min ^ 2 < 1 := by nlinarith
    have heq' : f₂ (p₁.1, p₁.2) = f₂ (p₂.1, p₂.2) := heq
    rw [h_polar_f₂ p₁.1 (lt_of_lt_of_le hr_sq_lt1 hp₁.1.1) hp₁.1.2 p₁.2,
        h_polar_f₂ p₂.1 (lt_of_lt_of_le hr_sq_lt1 hp₂.1.1) hp₂.1.2 p₂.2] at heq'
    have hsnd := congrArg Prod.snd heq'; dsimp at hsnd
    have hρ_eq : polarRadius p₁.1 = polarRadius p₂.1 := by linarith
    have hfst := congrArg Prod.fst heq'; dsimp at hfst
    have hτ_red_eq : τ (red (polarAngle p₁.1), p₁.2) = τ (red (polarAngle p₂.1), p₂.2) := by
      rw [hred_per (fun s => τ (s, p₁.2)) (fun s => hτ_per s p₁.2),
          hred_per (fun s => τ (s, p₂.2)) (fun s => hτ_per s p₂.2), hfst]
    have hw1_1 : p₁.2 ∈ openDisk2 1 := by
      have hw : p₁.2.1 ^ 2 + p₁.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp₁.2
      show p₁.2.1 ^ 2 + p₁.2.2 ^ 2 < 1 ^ 2; linarith
    have hw2_1 : p₂.2 ∈ openDisk2 1 := by
      have hw : p₂.2.1 ^ 2 + p₂.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp₂.2
      show p₂.2.1 ^ 2 + p₂.2.2 ^ 2 < 1 ^ 2; linarith
    have hinj := hτ_inj ⟨hred_mem (polarAngle p₁.1), hw1_1⟩ ⟨hred_mem (polarAngle p₂.1), hw2_1⟩ hτ_red_eq
    obtain ⟨m, hm_eq⟩ := hred_diff (polarAngle p₁.1) (polarAngle p₂.1) (Prod.ext_iff.mp hinj).1
    have hcos_eq : Real.cos (polarAngle p₁.1) = Real.cos (polarAngle p₂.1) := by
      rw [hm_eq]; exact h_per_int Real.cos Real.cos_add_two_pi (polarAngle p₂.1) m
    have hsin_eq : Real.sin (polarAngle p₁.1) = Real.sin (polarAngle p₂.1) := by
      rw [hm_eq]; exact h_per_int Real.sin Real.sin_add_two_pi (polarAngle p₂.1) m
    have hz_eq : p₁.1 = p₂.1 := by
      rw [← h_polar_cos_sin p₁.1, ← h_polar_cos_sin p₂.1, hρ_eq, hcos_eq, hsin_eq]
    exact Prod.ext hz_eq (Prod.ext_iff.mp hinj).2
  have h_outer_bij : ∀ z : ℝ × ℝ, 1 ≤ z.1 ^ 2 + z.2 ^ 2 → z ∈ openDisk2 2 → ∀ w ∈ openDisk2 (1 / 2),
      Function.Bijective (fderiv ℝ f₂ (z, w)) := by
    intro z hz1 hz2 w hw
    let r₀ := polarRadius z
    let θ₀ := polarAngle z
    have hr₀_ge1 : 1 ≤ r₀ := (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
    have hr₀_lt2 : r₀ < 2 := (Real.sqrt_lt' (by norm_num)).mpr hz2
    have hr₀_pos : 0 < r₀ := by linarith
    have hr₀_mem : r₀ ∈ Set.Ioo r_min 2 := ⟨by linarith, hr₀_lt2⟩
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (Φ p.1, p.2)
    let G : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => (τ (p.1.2, p.2), 1 - p.1.1)
    let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((r₀, θ₀), w)
    have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
      (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
    have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := (hΦ_smooth.comp contDiff_fst).prodMk contDiff_snd
    have hΨ_pt : Ψ p₀ = (z, w) := Prod.ext (h_polar_cos_sin z) rfl
    have h_comp_ev : (f₂ ∘ Ψ) =ᶠ[nhds p₀] G := by
      filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).mem_nhds hr₀_mem]
        with p hp using hf₂_collar p.1.1 hp p.1.2 p.2
    have h_fderiv_comp : (fderiv ℝ f₂ (z, w)).comp (fderiv ℝ Ψ p₀) = fderiv ℝ G p₀ := by
      have hc : fderiv ℝ (f₂ ∘ Ψ) p₀ = (fderiv ℝ f₂ (z, w)).comp (fderiv ℝ Ψ p₀) := by
        rw [← hΨ_pt]
        exact fderiv_comp p₀
          (by rw [hΨ_pt]; exact hf₂_smooth.differentiable (by simp) (z, w))
          (hΨ_smooth.differentiable (by simp) p₀)
      rw [← hc]; exact Filter.EventuallyEq.fderiv_eq h_comp_ev
    have hΦ_fderiv_apply : ∀ u : ℝ × ℝ,
        fderiv ℝ Φ (r₀, θ₀) u =
          (u.1 * Real.cos θ₀ - r₀ * Real.sin θ₀ * u.2,
           u.1 * Real.sin θ₀ + r₀ * Real.cos θ₀ * u.2) := by
      have hfst_at : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) :=
        hasFDerivAt_fst
      have hsnd_at : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) :=
        hasFDerivAt_snd
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
          ((Real.cos θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r₀ * (-Real.sin θ₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
        have hc := (Real.hasDerivAt_cos θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
        exact (hfst_at.mul hc).congr_fderiv (ContinuousLinearMap.ext fun x => by simp; ring)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
          ((Real.sin θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r₀ * Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
        have hs := (Real.hasDerivAt_sin θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
        exact (hfst_at.mul hs).congr_fderiv (ContinuousLinearMap.ext fun x => by simp; ring)
      intro u; rw [(h1.prodMk h2).fderiv]; ext <;> simp <;> ring
    have hΨ_surj : Function.Surjective (fderiv ℝ Ψ p₀) := by
      have hf_fst : HasFDerivAt (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) p₀ := hasFDerivAt_fst
      have hf_snd : HasFDerivAt (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) p₀ := hasFDerivAt_snd
      have hΨ_fderiv : HasFDerivAt Ψ
          (((fderiv ℝ Φ (r₀, θ₀)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
           (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) p₀ :=
        ((hΦ_smooth.differentiable (by simp) (r₀, θ₀)).hasFDerivAt.comp p₀ hf_fst).prodMk hf_snd
      intro v
      refine ⟨((v.1.1 * Real.cos θ₀ + v.1.2 * Real.sin θ₀,
                (-v.1.1 * Real.sin θ₀ + v.1.2 * Real.cos θ₀) / r₀), v.2), ?_⟩
      rw [hΨ_fderiv.fderiv]
      change (fderiv ℝ Φ (r₀, θ₀) (v.1.1 * Real.cos θ₀ + v.1.2 * Real.sin θ₀,
                (-v.1.1 * Real.sin θ₀ + v.1.2 * Real.cos θ₀) / r₀), v.2) = v
      rw [hΦ_fderiv_apply]
      have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      have hcs := Real.cos_sq_add_sin_sq θ₀
      refine Prod.ext ?_ rfl
      ext <;> dsimp
      · field_simp [hr_ne]; linear_combination v.1.1 * hcs
      · field_simp [hr_ne]; linear_combination v.1.2 * hcs
    have hG_inj : Function.Injective (fderiv ℝ G p₀) := by
      let L_proj : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
      let L_snd : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
        -((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)))
      have hG_fderiv : HasFDerivAt G (((fderiv ℝ τ (θ₀, w)).comp L_proj).prod L_snd) p₀ :=
        ((hτ_smooth.differentiable (by simp) (θ₀, w)).hasFDerivAt.comp p₀ L_proj.hasFDerivAt).prodMk
          (((hasFDerivAt_const (1 : ℝ) p₀).sub
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt).congr_fderiv
            (by simp [L_snd]))
      rw [hG_fderiv.fderiv]
      intro a₁ a₂ ha
      have hsub : (((fderiv ℝ τ (θ₀, w)).comp L_proj).prod L_snd) (a₁ - a₂) = 0 := by
        rw [map_sub, ha, sub_self]
      set d := a₁ - a₂
      have hd11 : d.1.1 = 0 := neg_eq_zero.mp (congrArg Prod.snd hsub)
      have hd_fst : fderiv ℝ τ (θ₀, w) (d.1.2, d.2) = 0 := congrArg Prod.fst hsub
      let Lτ := fderiv ℝ τ (θ₀, w)
      have hw1 : w ∈ openDisk2 1 := by
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2; linarith
      have hdecomp : (d.1.2, d.2) = d.1.2 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
          d.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          d.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
      have hcomb : d.1.2 • Lτ (1, (0, 0)) + d.2.1 • Lτ (0, (1, 0)) + d.2.2 • Lτ (0, (0, 1)) = 0 := by
        have := hd_fst
        rwa [hdecomp, map_add, map_add, map_smul, map_smul, map_smul] at this
      obtain ⟨hd12, hd21, hd22⟩ := h_cramer3 (ne_of_gt (hτ_det θ₀ w hw1)) hcomb
      exact sub_eq_zero.mp (Prod.ext (Prod.ext hd11 hd12) (Prod.ext hd21 hd22))
    have hf₂_inj : Function.Injective (fderiv ℝ f₂ (z, w)) := by
      intro v₁ v₂ hv
      obtain ⟨u₁, rfl⟩ := hΨ_surj v₁
      obtain ⟨u₂, rfl⟩ := hΨ_surj v₂
      have hu : fderiv ℝ G p₀ u₁ = fderiv ℝ G p₀ u₂ := by rw [← h_fderiv_comp]; simpa using hv
      rw [hG_inj hu]
    have h_dim : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = Module.finrank ℝ (R3 × ℝ) := by
      simp [Module.finrank_prod]
    exact ⟨hf₂_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_dim).mp hf₂_inj⟩
  have hf₂_pos_lt1 : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 →
      ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 → 0 < (f₂ (z, w)).2 := by
    intro z hz w hw
    by_cases hle : z.1 ^ 2 + z.2 ^ 2 ≤ (1 - δ / 4) ^ 2
    · have hD_ge : m₂ ≤ (D_vert z).2 := hm₂_le z hle
      let vw : R3 × ℝ := w.1 • n₁ z + w.2 • n₂ z
      obtain ⟨ho1, ho2, ho12⟩ := hn_ortho z
      have hvw_nsq : normSq4 vw = w.1 ^ 2 + w.2 ^ 2 := by
        dsimp [vw]
        rw [h_normSq4_add, h_normSq4_smul, h_normSq4_smul, h_inner4_smul_left, h_inner4_comm,
            h_inner4_smul_left, h_inner4_comm, ho1, ho2, ho12]; ring
      have hvw2_sq : vw.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have h_le_nsq : vw.2 ^ 2 ≤ normSq4 vw := by unfold normSq4; linarith [sq_nonneg ‖vw.1‖]
        linarith
      have hvw2_ge : -(1 / 2 : ℝ) ≤ vw.2 :=
        (abs_le.mp ((abs_le_of_sq_le_sq' (by rwa [sq_abs]) (by norm_num)).2)).1
      rw [hf₂_snd_eq z w]; change 0 < (D_vert z).2 + η * vw.2; nlinarith
    · have hgt : r_min ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hle
      have hz2 : z ∈ openDisk2 2 := by show z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2; linarith
      rw [h_polar_f₂ z hgt hz2 w]; dsimp
      have hρ_lt1 : polarRadius z < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
      linarith
  have hf₂_nonneg_disk2 : ∀ z ∈ disk2, ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 →
      0 ≤ (f₂ (z, w)).2 := by
    intro z hz w hw
    rcases lt_or_eq_of_le (show z.1 ^ 2 + z.2 ^ 2 ≤ 1 from hz) with hlt | heq
    · exact le_of_lt (hf₂_pos_lt1 z hlt w hw)
    · have hgt : r_min ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by rw [heq]; nlinarith
      have hz2 : z ∈ openDisk2 2 := by show z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2; linarith
      rw [h_polar_f₂ z hgt hz2 w]; dsimp [polarRadius]; rw [heq, Real.sqrt_one, sub_self]
  have hf₂_nonpos_ge1 : ∀ z : ℝ × ℝ, 1 ≤ z.1 ^ 2 + z.2 ^ 2 → z ∈ openDisk2 2 →
      ∀ w : ℝ × ℝ, (f₂ (z, w)).2 ≤ 0 := by
    intro z hz1 hz2 w
    have hgt : r_min ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith
    rw [h_polar_f₂ z hgt hz2 w]; dsimp [polarRadius]
    have hρ_ge1 : 1 ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) :=
      (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
    linarith
  refine ⟨τ, id, f₂, ?_, ?_⟩
  · refine ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, ?_, ?_, ?_, ?_⟩
    · refine ⟨contDiffOn_id, Set.injOn_id _, fun q _ => ⟨differentiableAt_id, ?_⟩⟩
      rw [fderiv_id]; exact Function.bijective_id
    · refine ⟨hf₂_smooth.contDiffOn, ?_, fun p hp => ⟨hf₂_smooth.differentiable (by simp) p, ?_⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hw1_le : p₁.2.1 ^ 2 + p₁.2.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := le_of_lt hp₁.2
        have hw2_le : p₂.2.1 ^ 2 + p₂.2.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := le_of_lt hp₂.2
        have hw1_34 : p₁.2.1 ^ 2 + p₁.2.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by linarith
        have hw2_34 : p₂.2.1 ^ 2 + p₂.2.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by linarith
        by_cases h1 : p₁.1.1 ^ 2 + p₁.1.2 ^ 2 < 1
        · by_cases h2 : p₂.1.1 ^ 2 + p₂.1.2 ^ 2 < 1
          · exact hf₂_disk_inj ⟨le_of_lt h1, hw1_34⟩ ⟨le_of_lt h2, hw2_34⟩ heq
          · exfalso
            have hp_pos := hf₂_pos_lt1 p₁.1 h1 p₁.2 hw1_le
            have hq_np := hf₂_nonpos_ge1 p₂.1 (not_lt.mp h2) hp₂.1 p₂.2
            have hsnd : (f₂ (p₁.1, p₁.2)).2 = (f₂ (p₂.1, p₂.2)).2 := congrArg Prod.snd heq
            linarith
        · by_cases h2 : p₂.1.1 ^ 2 + p₂.1.2 ^ 2 < 1
          · exfalso
            have hp_np := hf₂_nonpos_ge1 p₁.1 (not_lt.mp h1) hp₁.1 p₁.2
            have hq_pos := hf₂_pos_lt1 p₂.1 h2 p₂.2 hw2_le
            have hsnd : (f₂ (p₁.1, p₁.2)).2 = (f₂ (p₂.1, p₂.2)).2 := congrArg Prod.snd heq
            linarith
          · exact h_outer_inj ⟨⟨not_lt.mp h1, hp₁.1⟩, hp₁.2⟩ ⟨⟨not_lt.mp h2, hp₂.1⟩, hp₂.2⟩ heq
      · by_cases hp1_le : p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1
        · have hw_34 : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
            have : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp.2; linarith
          exact hf₂_disk_bij p.1 hp1_le p.2 hw_34
        · exact h_outer_bij p.1 (le_of_lt (not_le.mp hp1_le)) hp.1 p.2 hp.2
    · intro θ r hr w _
      exact hf₂_collar r ⟨by linarith [hr.1], hr.2⟩ θ w
    · intro q hq p hp heq
      by_contra hle
      have h_nonneg := hf₂_nonneg_disk2 p.1 (not_lt.mp hle) p.2 (le_of_lt hp.2)
      have hq_neg : q.2 < 0 := hq
      have hsnd : q.2 = (f₂ (p.1, p.2)).2 := congrArg Prod.snd heq
      linarith
  · let E₁ : ℝ × ℝ → R3 × ℝ := fun z => f₂ (z, (0, 0))
    let E₂ : ℝ × ℝ → R3 × ℝ := fun z => f₂ (z, (1 / 2, 0))
    refine ⟨E₁, E₂,
      hf₂_smooth.comp (contDiff_id.prodMk contDiff_const),
      hf₂_smooth.comp (contDiff_id.prodMk contDiff_const), ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq heq
      have hw0 : ((0 : ℝ), (0 : ℝ)).1 ^ 2 + ((0 : ℝ), (0 : ℝ)).2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
      have hw12 : ((1 / 2 : ℝ), (0 : ℝ)).1 ^ 2 + ((1 / 2 : ℝ), (0 : ℝ)).2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
      have hinj := @hf₂_disk_inj (p, (0, 0)) ⟨hp, hw0⟩ (q, (1 / 2, 0)) ⟨hq, hw12⟩ heq
      have hsnd := congrArg (fun x => x.2.1) hinj; dsimp at hsnd; norm_num at hsnd
    · intro p hp; exact hf₂_nonneg_disk2 p hp (0, 0) (by norm_num)
    · intro q hq; exact hf₂_nonneg_disk2 q hq (1 / 2, 0) (by norm_num)
    · intro θ
      have hc := hf₂_collar 1 ⟨by linarith, by norm_num⟩ θ (0, 0)
      simp only [one_mul, sub_self] at hc
      change f₂ ((Real.cos θ, Real.sin θ), (0, 0)) = (K.curve θ, 0)
      rw [hc, hτ_core θ]
    · intro θ
      have hc := hf₂_collar 1 ⟨by linarith, by norm_num⟩ θ (1 / 2, 0)
      simp only [one_mul, sub_self] at hc
      exact hc


theorem punctured_cone_core_embedding (K : Knot) (h_trace : ZeroTraceEmbedsInR4 K) :
    ∃ (g : ℝ × ℝ → R3 × ℝ) (h : R3 × ℝ → R3 × ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) g (openDisk2 3) ∧
      Set.InjOn g (openDisk2 3) ∧
      (∀ z ∈ openDisk2 3, DifferentiableAt ℝ g z ∧ Function.Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ openDisk2 3, g z ≠ 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧
      h 0 = 0 ∧
      fderiv ℝ h 0 = ContinuousLinearMap.id ℝ (R3 × ℝ) ∧
      (∀ r ∈ Set.Ioo (9 / 4 : ℝ) 3, ∀ θ : ℝ,
        g (r * Real.cos θ, r * Real.sin θ) = h ((3 - r) • (K.curve θ, 1))) :=
by
  obtain ⟨τ, f₀, f₂, h_tube, hf₀, hf₂, h_glue, h_quot⟩ := h_trace
  have hτ_core : ∀ θ : ℝ, τ (θ, (0, 0)) = K.curve θ := h_tube.2.2.1
  rcases hf₀ with ⟨hf₀_smooth, hf₀_inj, hf₀_diff_bij⟩
  rcases hf₂ with ⟨hf₂_smooth, hf₂_inj, hf₂_diff_bij⟩
  have h_polar_cos_sin : ∀ z : ℝ × ℝ,
      (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z
    rcases eq_or_ne z (0, 0) with rfl | hz
    · simp [polarRadius]
    have hr_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact hz (Prod.ext h1 h2)
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hr_sq
    unfold polarAngle
    split_ifs with hxpos hypos hxneg
    · rw [Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
        have hx_ne : z.1 ≠ 0 := ne_of_gt hxpos
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.1 ^ 2 := by
          field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hxpos)]
        rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hxpos]
    · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
        have hy_ne : z.2 ≠ 0 := ne_of_gt hypos
        have h_inside : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 := by
          field_simp; ring
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hypos)]
        rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hypos]
    · rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
      have hx_neg_pos : 0 < -z.1 := neg_pos.mpr hxneg
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
        have hx_ne : z.1 ≠ 0 := ne_of_lt hxneg
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / (-z.1) ^ 2 := by
          field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hx_neg_pos)]
        rfl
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
  have h_per_int : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + k * (2 * Real.pi)) = f θ := by
    intro α f hf θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h_eq : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h_eq, hf, ih]
    | pred n ih =>
      rw [Int.cast_neg, Int.cast_natCast] at ih
      have h_step : (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          θ + -(n : ℝ) * (2 * Real.pi) := by
        push_cast; ring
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
    have hk'' := mul_right_cancel₀ hI hk'
    exact_mod_cast hk''
  have h_polar_smooth : ∀ (F : ℝ × ℝ → R3 × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) F →
      (∀ r θ, F (r, θ + 2 * Real.pi) = F (r, θ)) →
      ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => F (polarRadius z, polarAngle z)) z₀ := by
    intro F hF hF_per z₀ hz₀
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
            have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
            rw [← hinv, Real.arctan_inv_of_pos hq]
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
              have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
              have harc := Real.arctan_inv_of_neg hq
              rw [hinv] at harc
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
              have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
              have harc := Real.arctan_inv_of_neg hq
              rw [hinv] at harc
              rw [harc]
            · by_cases hxn : z.1 < 0
              · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
                have hq : 0 < z.1 / z.2 := div_pos_of_neg_of_neg hxn hz
                have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
                have harc := Real.arctan_inv_of_pos hq
                rw [hinv] at harc
                have h_ang : Real.pi + Real.arctan (z.2 / z.1) =
                    (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + 2 * Real.pi := by
                  linarith
                rw [h_ang, hF_per]
              · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
          refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
          exact hF.contDiffAt.comp z₀ ((h_rad z₀ hz₀).prodMk
            (contDiffAt_const.sub ((contDiffAt_fst.div contDiffAt_snd (ne_of_lt hyneg)).arctan)))
  let s_trans : ℝ → ℝ := fun r => Real.smoothTransition (2 * r - 7 / 2)
  let ρ : ℝ → ℝ := fun r => (1 - s_trans r) + s_trans r * (3 - r)
  have hs_trans_smooth : ContDiff ℝ (⊤ : ℕ∞) s_trans :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    (contDiff_const.sub hs_trans_smooth).add
      (hs_trans_smooth.mul (contDiff_const.sub contDiff_id))
  have hρ_collar : ∀ r : ℝ, r ≤ 7 / 4 → ρ r = 1 := by
    intro r hr
    have hs0 : s_trans r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp [ρ]
    rw [hs0]
    ring
  have hρ_cone : ∀ r : ℝ, 9 / 4 ≤ r → ρ r = 3 - r := by
    intro r hr
    have hs1 : s_trans r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    dsimp [ρ]
    rw [hs1]
    ring
  have hρ_pos : ∀ r : ℝ, r < 3 → 0 < ρ r := by
    intro r hr
    have hs_nonneg : 0 ≤ s_trans r := Real.smoothTransition.nonneg _
    have hs_le_one : s_trans r ≤ 1 := Real.smoothTransition.le_one _
    dsimp [ρ]
    by_cases hs : s_trans r ≤ 1 / 2
    · have hprod : 0 ≤ s_trans r * (3 - r) := mul_nonneg hs_nonneg (by linarith)
      linarith
    · have hprod : (1 / 2) * (3 - r) < s_trans r * (3 - r) :=
        mul_lt_mul_of_pos_right (not_le.mp hs) (by linarith)
      linarith
  let Ψ_pol : ℝ × ℝ → R3 × ℝ := fun q => (ρ q.1 • K.curve q.2, 1 - q.1)
  let Ψ : ℝ × ℝ → R3 × ℝ := fun z => Ψ_pol (polarRadius z, polarAngle z)
  have hΨ_pol_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ_pol :=
    ((hρ_smooth.comp contDiff_fst).smul (K.smooth.comp contDiff_snd)).prodMk
      (contDiff_const.sub contDiff_fst)
  have hΨ_pol_per : ∀ r θ : ℝ, Ψ_pol (r, θ + 2 * Real.pi) = Ψ_pol (r, θ) := by
    intro r θ
    simp only [Ψ_pol, K.periodic]
  have h_polar_eval : ∀ r θ : ℝ, 0 < r →
      Ψ (r * Real.cos θ, r * Real.sin θ) = Ψ_pol (r, θ) := by
    intro r θ hr_pos
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = r ^ 2 := mul_one _
    have hrad : polarRadius (r * Real.cos θ, r * Real.sin θ) = r := by
      unfold polarRadius
      rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
    have hp := h_polar_cos_sin (r * Real.cos θ, r * Real.sin θ)
    rw [hrad] at hp
    have hcos : Real.cos (polarAngle (r * Real.cos θ, r * Real.sin θ)) = Real.cos θ :=
      mul_left_cancel₀ (ne_of_gt hr_pos) (Prod.ext_iff.mp hp).1
    have hsin : Real.sin (polarAngle (r * Real.cos θ, r * Real.sin θ)) = Real.sin θ :=
      mul_left_cancel₀ (ne_of_gt hr_pos) (Prod.ext_iff.mp hp).2
    obtain ⟨k, hk⟩ := h_cos_sin_period _ θ hcos hsin
    dsimp only [Ψ]
    rw [hrad, hk]
    exact h_per_int (fun s => Ψ_pol (r, s)) (hΨ_pol_per r) θ k
  let A13 : Set (ℝ × ℝ) := {z : ℝ × ℝ | 1 < z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 < 9}
  have hA13_rad : ∀ z ∈ A13, 1 < polarRadius z ∧ polarRadius z < 3 := by
    intro z hz
    constructor
    · exact (Real.lt_sqrt zero_le_one).mpr (by linarith [hz.1])
    · exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hz.2])
  have h_overlap : ∀ z : ℝ × ℝ,
      1 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 < (7 / 4 : ℝ) ^ 2 →
      f₂ (z, (0, 0)) = f₀ (Ψ z) := by
    intro z hlo hhi
    let r := polarRadius z
    let θ := polarAngle z
    have hr_gt : 1 < r := (Real.lt_sqrt zero_le_one).mpr (by linarith)
    have hr_lt : r < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr hhi
    have hr_mem : r ∈ Set.Ioo (1 : ℝ) 2 := ⟨hr_gt, by linarith⟩
    have hw_mem : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 (1 / 2) := by
      dsimp [openDisk2]; norm_num
    have hΨ_eq : Ψ z = (K.curve θ, 1 - r) := by
      dsimp only [Ψ, Ψ_pol]
      rw [hρ_collar r (le_of_lt hr_lt), one_smul]
    have hz_lhs : f₂ (z, (0, 0)) = f₂ ((r * Real.cos θ, r * Real.sin θ), (0, 0)) := by
      dsimp only [r, θ]
      rw [h_polar_cos_sin z]
    rw [hz_lhs, hΨ_eq, h_glue θ r hr_mem (0, 0) hw_mem, hτ_core θ]
  have hΨ_inj : Set.InjOn Ψ A13 := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hsnd := congrArg Prod.snd heq
    dsimp only [Ψ, Ψ_pol] at hsnd
    have hr_eq : polarRadius z₁ = polarRadius z₂ := by linarith
    have hfst := congrArg Prod.fst heq
    dsimp only [Ψ, Ψ_pol] at hfst
    rw [hr_eq] at hfst
    have hr₂_lt : polarRadius z₂ < 3 := (hA13_rad z₂ hz₂).2
    have hρ_ne : ρ (polarRadius z₂) ≠ 0 := ne_of_gt (hρ_pos (polarRadius z₂) hr₂_lt)
    have hK_eq : K.curve (polarAngle z₁) = K.curve (polarAngle z₂) :=
      smul_right_injective _ hρ_ne hfst
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let red (θ : ℝ) : ℝ := θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    have hred_mem : ∀ θ : ℝ, red θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro θ
      dsimp [red]
      have hfl1 : (Int.floor (θ / (2 * Real.pi)) : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have hfl2 : θ / (2 * Real.pi) < (Int.floor (θ / (2 * Real.pi)) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hm1 := mul_le_mul_of_nonneg_right hfl1 (le_of_lt h2pi_pos)
      have hm2 := mul_lt_mul_of_pos_right hfl2 h2pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hm1 hm2
      constructor <;> linarith
    have hred_K : ∀ θ : ℝ, K.curve (red θ) = K.curve θ := by
      intro θ
      have h_add : red θ + (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = θ := by
        dsimp [red]; ring
      conv_rhs => rw [← h_add]
      exact (h_per_int K.curve K.periodic (red θ) _).symm
    have hK_red : K.curve (red (polarAngle z₁)) = K.curve (red (polarAngle z₂)) := by
      rw [hred_K, hred_K, hK_eq]
    have hred_eq : red (polarAngle z₁) = red (polarAngle z₂) :=
      K.injOn (hred_mem _) (hred_mem _) hK_red
    have hdiff : ∃ m : ℤ, polarAngle z₁ = polarAngle z₂ + m * (2 * Real.pi) := by
      refine ⟨Int.floor (polarAngle z₁ / (2 * Real.pi)) -
              Int.floor (polarAngle z₂ / (2 * Real.pi)), ?_⟩
      dsimp [red] at hred_eq
      push_cast
      linarith
    obtain ⟨m, hm⟩ := hdiff
    have hcos_eq : Real.cos (polarAngle z₁) = Real.cos (polarAngle z₂) := by
      rw [hm]
      exact h_per_int Real.cos Real.cos_add_two_pi (polarAngle z₂) m
    have hsin_eq : Real.sin (polarAngle z₁) = Real.sin (polarAngle z₂) := by
      rw [hm]
      exact h_per_int Real.sin Real.sin_add_two_pi (polarAngle z₂) m
    rw [← h_polar_cos_sin z₁, ← h_polar_cos_sin z₂, hr_eq, hcos_eq, hsin_eq]
  have hΨ_imm : ∀ z ∈ A13, DifferentiableAt ℝ Ψ z ∧ Function.Injective (fderiv ℝ Ψ z) := by
    intro z hz
    let r₀ := polarRadius z
    let θ₀ := polarAngle z
    have hr₀_gt : 1 < r₀ := (hA13_rad z hz).1
    have hr₀_lt : r₀ < 3 := (hA13_rad z hz).2
    have hr₀_pos : 0 < r₀ := by linarith
    have hz_ne : z ≠ (0, 0) := by
      intro h0; subst h0; dsimp [A13] at hz; norm_num at hz
    have hΨ_diff : DifferentiableAt ℝ Ψ z :=
      (h_polar_smooth Ψ_pol hΨ_pol_smooth hΨ_pol_per z hz_ne).differentiableAt (by simp)
    refine ⟨hΨ_diff, ?_⟩
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    have hΦ_pt : Φ (r₀, θ₀) = z := h_polar_cos_sin z
    have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
      (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
        (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
    have h_comp_ev : (Ψ ∘ Φ) =ᶠ[nhds (r₀, θ₀)] Ψ_pol := by
      have h_open : {q : ℝ × ℝ | 0 < q.1} ∈ nhds (r₀, θ₀) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hr₀_pos
      filter_upwards [h_open] with q hq
      exact h_polar_eval q.1 q.2 hq
    have h_fderiv_comp : (fderiv ℝ Ψ z).comp (fderiv ℝ Φ (r₀, θ₀)) =
        fderiv ℝ Ψ_pol (r₀, θ₀) := by
      have hc : fderiv ℝ (Ψ ∘ Φ) (r₀, θ₀) =
          (fderiv ℝ Ψ z).comp (fderiv ℝ Φ (r₀, θ₀)) := by
        rw [← hΦ_pt]
        exact fderiv_comp (r₀, θ₀) (by rw [hΦ_pt]; exact hΨ_diff)
          (hΦ_smooth.differentiable (by simp) _)
      rw [← hc]
      exact Filter.EventuallyEq.fderiv_eq h_comp_ev
    have hfst_at : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) := hasFDerivAt_fst
    have hsnd_at : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := hasFDerivAt_snd
    have hΦ_fderiv_apply : ∀ w : ℝ × ℝ,
        fderiv ℝ Φ (r₀, θ₀) w =
          (w.1 * Real.cos θ₀ - r₀ * Real.sin θ₀ * w.2,
           w.1 * Real.sin θ₀ + r₀ * Real.cos θ₀ * w.2) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
          ((Real.cos θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r₀ * (-Real.sin θ₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
        have hc : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.2)
            ((-Real.sin θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
          exact (Real.hasDerivAt_cos θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
        exact (hfst_at.mul hc).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
          ((Real.sin θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r₀ * Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
        have hs : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2)
            ((Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
          exact (Real.hasDerivAt_sin θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
        exact (hfst_at.mul hs).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
      intro w
      rw [(h1.prodMk h2).fderiv]
      ext <;> simp <;> ring
    have hΦ_surj : Function.Surjective (fderiv ℝ Φ (r₀, θ₀)) := by
      intro v
      refine ⟨(v.1 * Real.cos θ₀ + v.2 * Real.sin θ₀,
               (-v.1 * Real.sin θ₀ + v.2 * Real.cos θ₀) / r₀), ?_⟩
      rw [hΦ_fderiv_apply]
      have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      have hcs := Real.cos_sq_add_sin_sq θ₀
      ext <;> dsimp
      · field_simp [hr_ne]; linear_combination v.1 * hcs
      · field_simp [hr_ne]; linear_combination v.2 * hcs
    have hΨ_pol_inj : Function.Injective (fderiv ℝ Ψ_pol (r₀, θ₀)) := by
      intro w₁ w₂ hw
      have h_sub : fderiv ℝ Ψ_pol (r₀, θ₀) (w₁ - w₂) = 0 := by
        rw [map_sub, hw, sub_self]
      set u := w₁ - w₂
      have h_snd_fderiv : HasFDerivAt (fun q : ℝ × ℝ => (Ψ_pol q).2)
          (-ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) := by
        change HasFDerivAt (fun q : ℝ × ℝ => 1 - q.1) _ (r₀, θ₀)
        have hc1 : HasFDerivAt (fun _ : ℝ × ℝ => (1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) (r₀, θ₀) :=
          hasFDerivAt_const (1 : ℝ) (r₀, θ₀)
        exact (hc1.sub hfst_at).congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
      have hΨ_pol_diff : DifferentiableAt ℝ Ψ_pol (r₀, θ₀) :=
        hΨ_pol_smooth.differentiable (by simp) _
      have hsnd_eq : (fderiv ℝ Ψ_pol (r₀, θ₀) u).2 = -u.1 := by
        have hcomp_snd : HasFDerivAt (fun q => (Ψ_pol q).2)
            ((ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ Ψ_pol (r₀, θ₀))) (r₀, θ₀) :=
          hasFDerivAt_snd.comp (r₀, θ₀) hΨ_pol_diff.hasFDerivAt
        have := ContinuousLinearMap.ext_iff.mp (hcomp_snd.unique h_snd_fderiv) u
        simpa using this
      rw [h_sub] at hsnd_eq
      have hu1 : u.1 = 0 := by dsimp at hsnd_eq; linarith
      have h_slice_deriv : HasDerivAt (fun s => Ψ_pol (r₀, s))
          (fderiv ℝ Ψ_pol (r₀, θ₀) (0, 1)) θ₀ := by
        have hin : HasDerivAt (fun s : ℝ => (r₀, s)) (0, 1) θ₀ :=
          (hasDerivAt_const θ₀ r₀).prodMk (hasDerivAt_id θ₀)
        exact hΨ_pol_diff.hasFDerivAt.comp_hasDerivAt θ₀ hin
      have h_slice_fst : HasDerivAt (fun s => ρ r₀ • K.curve s)
          ((fderiv ℝ Ψ_pol (r₀, θ₀) (0, 1)).1) θ₀ := by
        change HasDerivAt (fun s => (Ψ_pol (r₀, s)).1) _ θ₀
        exact hasFDerivAt_fst.comp_hasDerivAt θ₀ h_slice_deriv
      have h_slice_smul : HasDerivAt (fun s => ρ r₀ • K.curve s)
          (ρ r₀ • deriv K.curve θ₀) θ₀ :=
        ((K.smooth.differentiable (by simp) θ₀).hasDerivAt).const_smul (ρ r₀)
      have h_fst_val : (fderiv ℝ Ψ_pol (r₀, θ₀) (0, 1)).1 = ρ r₀ • deriv K.curve θ₀ :=
        h_slice_fst.unique h_slice_smul
      have hu2_smul : fderiv ℝ Ψ_pol (r₀, θ₀) u = u.2 • fderiv ℝ Ψ_pol (r₀, θ₀) (0, 1) := by
        have hu_eq : u = u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [hu1]
        conv_lhs => rw [hu_eq]
        rw [map_smul]
      rw [h_sub] at hu2_smul
      have hfst0 : u.2 • (ρ r₀ • deriv K.curve θ₀) = 0 := by
        rw [← h_fst_val]
        have := congrArg Prod.fst hu2_smul.symm
        simpa using this
      have h_vec_ne : ρ r₀ • deriv K.curve θ₀ ≠ 0 :=
        fun h0 => (smul_eq_zero.mp h0).elim (ne_of_gt (hρ_pos r₀ hr₀_lt)) (K.immersion θ₀)
      have hu2 : u.2 = 0 := (smul_eq_zero.mp hfst0).resolve_right h_vec_ne
      have hu0 : w₁ - w₂ = 0 := Prod.ext hu1 hu2
      exact sub_eq_zero.mp hu0
    intro v₁ v₂ hv
    obtain ⟨w₁, rfl⟩ := hΦ_surj v₁
    obtain ⟨w₂, rfl⟩ := hΦ_surj v₂
    have hw : fderiv ℝ Ψ_pol (r₀, θ₀) w₁ = fderiv ℝ Ψ_pol (r₀, θ₀) w₂ := by
      rw [← h_fderiv_comp]
      simpa using hv
    rw [hΨ_pol_inj hw]
  let ι₂ : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun z => (z, (0, 0))
  let Φ_cone : ℝ × ℝ → R3 × ℝ := fun z =>
    if z.1 ^ 2 + z.2 ^ 2 < (3 / 2 : ℝ) ^ 2 then f₂ (z, (0, 0)) else f₀ (Ψ z)
  have hΦ_eq_inner : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < (7 / 4 : ℝ) ^ 2 →
      Φ_cone z = f₂ (ι₂ z) := by
    intro z hz
    dsimp only [Φ_cone, ι₂]
    split_ifs with hcut
    · rfl
    · have hcut' : (3 / 2 : ℝ) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hcut
      exact (h_overlap z (by linarith) hz).symm
  have hΦ_eq_outer : ∀ z ∈ A13, Φ_cone z = f₀ (Ψ z) := by
    intro z hz
    dsimp only [Φ_cone]
    split_ifs with hcut
    · exact h_overlap z hz.1 (by linarith)
    · rfl
  have isOpen_lowerHalf4 : IsOpen lowerHalf4 :=
    isOpen_lt continuous_snd continuous_const
  have isOpen_openDisk2 : ∀ R : ℝ, IsOpen (openDisk2 R) := fun R =>
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have isOpen_handle2 : IsOpen handle2 :=
    (isOpen_openDisk2 2).prod (isOpen_openDisk2 (1 / 2))
  have isOpen_A13 : IsOpen A13 :=
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hι₂_smooth : ContDiff ℝ (⊤ : ℕ∞) ι₂ := contDiff_id.prodMk contDiff_const
  have hι₂_mem : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < (7 / 4 : ℝ) ^ 2 → ι₂ z ∈ handle2 := by
    intro z hz
    refine ⟨?_, ?_⟩
    · dsimp [openDisk2, ι₂]; linarith
    · dsimp [openDisk2, ι₂]; norm_num
  have hΨ_mem_lower : ∀ z ∈ A13, Ψ z ∈ lowerHalf4 := by
    intro z hz
    have hr := (hA13_rad z hz).1
    dsimp [lowerHalf4, Ψ, Ψ_pol]
    linarith
  have hΦ_contDiffAt : ∀ z₀ ∈ openDisk2 3, ContDiffAt ℝ (⊤ : ℕ∞) Φ_cone z₀ := by
    intro z₀ hz₀
    dsimp [openDisk2] at hz₀
    by_cases hlt : z₀.1 ^ 2 + z₀.2 ^ 2 < (7 / 4 : ℝ) ^ 2
    · have h_nhds : openDisk2 (7 / 4) ∈ nhds z₀ :=
        (isOpen_openDisk2 (7 / 4)).mem_nhds hlt
      have hev : Φ_cone =ᶠ[nhds z₀] (fun z => f₂ (ι₂ z)) := by
        filter_upwards [h_nhds] with z hz using hΦ_eq_inner z hz
      have hf₂_at : ContDiffAt ℝ (⊤ : ℕ∞) f₂ (ι₂ z₀) :=
        hf₂_smooth.contDiffAt (isOpen_handle2.mem_nhds (hι₂_mem z₀ hlt))
      exact (hf₂_at.comp z₀ hι₂_smooth.contDiffAt).congr_of_eventuallyEq hev
    · have hge : (7 / 4 : ℝ) ^ 2 ≤ z₀.1 ^ 2 + z₀.2 ^ 2 := not_lt.mp hlt
      have hz₀_A13 : z₀ ∈ A13 := ⟨by linarith, by linarith⟩
      have h_nhds : A13 ∈ nhds z₀ := isOpen_A13.mem_nhds hz₀_A13
      have hev : Φ_cone =ᶠ[nhds z₀] (fun z => f₀ (Ψ z)) := by
        filter_upwards [h_nhds] with z hz using hΦ_eq_outer z hz
      have hf₀_at : ContDiffAt ℝ (⊤ : ℕ∞) f₀ (Ψ z₀) :=
        hf₀_smooth.contDiffAt (isOpen_lowerHalf4.mem_nhds (hΨ_mem_lower z₀ hz₀_A13))
      have hz₀_ne : z₀ ≠ (0, 0) := by
        intro h0; subst h0; norm_num at hge
      have hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ z₀ :=
        h_polar_smooth Ψ_pol hΨ_pol_smooth hΨ_pol_per z₀ hz₀_ne
      exact (hf₀_at.comp z₀ hΨ_at).congr_of_eventuallyEq hev
  have hΦ_imm : ∀ z ∈ openDisk2 3, Function.Injective (fderiv ℝ Φ_cone z) := by
    intro z hz
    dsimp [openDisk2] at hz
    by_cases hlt : z.1 ^ 2 + z.2 ^ 2 < (7 / 4 : ℝ) ^ 2
    · have h_nhds : openDisk2 (7 / 4) ∈ nhds z :=
        (isOpen_openDisk2 (7 / 4)).mem_nhds hlt
      have hev : Φ_cone =ᶠ[nhds z] (f₂ ∘ ι₂) := by
        filter_upwards [h_nhds] with w hw using hΦ_eq_inner w hw
      rw [Filter.EventuallyEq.fderiv_eq hev]
      have hι₂_1 : HasFDerivAt (fun w : ℝ × ℝ => w)
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := hasFDerivAt_id z
      have hι₂_2 : HasFDerivAt (fun _ : ℝ × ℝ => ((0 : ℝ), (0 : ℝ)))
          (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) z
      have hι₂_fd := hι₂_1.prodMk hι₂_2
      have hf₂_db := hf₂_diff_bij (ι₂ z) (hι₂_mem z hlt)
      have hcomp_fd := hf₂_db.1.hasFDerivAt.comp z hι₂_fd
      rw [hcomp_fd.fderiv]
      intro v₁ v₂ hv
      simp only [ContinuousLinearMap.comp_apply] at hv
      have hv' := hf₂_db.2.1 hv
      simpa using congrArg Prod.fst hv'
    · have hge : (7 / 4 : ℝ) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hlt
      have hz_A13 : z ∈ A13 := ⟨by linarith, by linarith⟩
      have h_nhds : A13 ∈ nhds z := isOpen_A13.mem_nhds hz_A13
      have hev : Φ_cone =ᶠ[nhds z] (f₀ ∘ Ψ) := by
        filter_upwards [h_nhds] with w hw using hΦ_eq_outer w hw
      rw [Filter.EventuallyEq.fderiv_eq hev]
      have hf₀_db := hf₀_diff_bij (Ψ z) (hΨ_mem_lower z hz_A13)
      have hΨ_di := hΨ_imm z hz_A13
      rw [fderiv_comp z hf₀_db.1 hΨ_di.1]
      exact hf₀_db.2.1.comp hΨ_di.2
  have hΦ_inj : Set.InjOn Φ_cone (openDisk2 3) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp [openDisk2] at hz₁ hz₂
    by_cases h1 : z₁.1 ^ 2 + z₁.2 ^ 2 ≤ 1
    · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 ≤ 1
      · rw [hΦ_eq_inner z₁ (by linarith), hΦ_eq_inner z₂ (by linarith)] at heq
        have hi := hf₂_inj (hι₂_mem z₁ (by linarith)) (hι₂_mem z₂ (by linarith)) heq
        exact congrArg Prod.fst hi
      · exfalso
        have hz₂_A13 : z₂ ∈ A13 := ⟨not_le.mp h2, by linarith⟩
        rw [hΦ_eq_inner z₁ (by linarith), hΦ_eq_outer z₂ hz₂_A13] at heq
        have hq := h_quot (Ψ z₂) (hΨ_mem_lower z₂ hz₂_A13)
          (ι₂ z₁) (hι₂_mem z₁ (by linarith)) heq.symm
        dsimp [ι₂] at hq
        linarith
    · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 ≤ 1
      · exfalso
        have hz₁_A13 : z₁ ∈ A13 := ⟨not_le.mp h1, by linarith⟩
        rw [hΦ_eq_outer z₁ hz₁_A13, hΦ_eq_inner z₂ (by linarith)] at heq
        have hq := h_quot (Ψ z₁) (hΨ_mem_lower z₁ hz₁_A13)
          (ι₂ z₂) (hι₂_mem z₂ (by linarith)) heq
        dsimp [ι₂] at hq
        linarith
      · have hz₁_A13 : z₁ ∈ A13 := ⟨not_le.mp h1, by linarith⟩
        have hz₂_A13 : z₂ ∈ A13 := ⟨not_le.mp h2, by linarith⟩
        rw [hΦ_eq_outer z₁ hz₁_A13, hΦ_eq_outer z₂ hz₂_A13] at heq
        have hΨ_eq := hf₀_inj (hΨ_mem_lower z₁ hz₁_A13) (hΨ_mem_lower z₂ hz₂_A13) heq
        exact hΨ_inj hz₁_A13 hz₂_A13 hΨ_eq
  let q_star : R3 × ℝ := (0, -2)
  have hq_star_mem : q_star ∈ lowerHalf4 := by dsimp [lowerHalf4, q_star]; norm_num
  have hΦ_avoid : ∀ z ∈ openDisk2 3, Φ_cone z ≠ f₀ q_star := by
    intro z hz heq
    dsimp [openDisk2] at hz
    by_cases h1 : z.1 ^ 2 + z.2 ^ 2 ≤ 1
    · rw [hΦ_eq_inner z (by linarith)] at heq
      have hq := h_quot q_star hq_star_mem (ι₂ z) (hι₂_mem z (by linarith)) heq.symm
      dsimp [ι₂] at hq
      linarith
    · have hz_A13 : z ∈ A13 := ⟨not_le.mp h1, by linarith⟩
      rw [hΦ_eq_outer z hz_A13] at heq
      have hΨ_eq := hf₀_inj (hΨ_mem_lower z hz_A13) hq_star_mem heq
      have hsnd := congrArg Prod.snd hΨ_eq
      have hr_lt : polarRadius z < 3 := (hA13_rad z hz_A13).2
      dsimp [Ψ, Ψ_pol, q_star] at hsnd
      linarith
  have hq_db := hf₀_diff_bij q_star hq_star_mem
  let L₀ : (R3 × ℝ) →L[ℝ] (R3 × ℝ) := fderiv ℝ f₀ q_star
  have hL₀_ker : LinearMap.ker (L₀ : (R3 × ℝ) →ₗ[ℝ] (R3 × ℝ)) = ⊥ :=
    (LinearMap.ker_eq_bot (f := (L₀ : (R3 × ℝ) →ₗ[ℝ] (R3 × ℝ)))).mpr hq_db.2.1
  have hL₀_range : LinearMap.range (L₀ : (R3 × ℝ) →ₗ[ℝ] (R3 × ℝ)) = ⊤ :=
    (LinearMap.range_eq_top (f := (L₀ : (R3 × ℝ) →ₗ[ℝ] (R3 × ℝ)))).mpr hq_db.2.2
  let A : (R3 × ℝ) ≃L[ℝ] (R3 × ℝ) :=
    ContinuousLinearEquiv.ofBijective L₀ hL₀_ker hL₀_range
  let B : (R3 × ℝ) ≃L[ℝ] (R3 × ℝ) := A.symm
  have hB_L₀ : ∀ v : R3 × ℝ, B (L₀ v) = v := by
    intro v
    have hAv : A v = L₀ v :=
      congrFun (ContinuousLinearEquiv.coeFn_ofBijective L₀ hL₀_ker hL₀_range) v
    rw [← hAv]
    exact A.symm_apply_apply v
  let τ_clamp : ℝ → ℝ := fun u => u - Real.smoothTransition (u - 1) * (u - 1)
  have hτ_clamp_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_clamp :=
    contDiff_id.sub
      ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (contDiff_id.sub contDiff_const))
  have hτ_clamp_id : ∀ u : ℝ, u ≤ 1 → τ_clamp u = u := by
    intro u hu
    have h0 : Real.smoothTransition (u - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp [τ_clamp]
    rw [h0]
    ring
  have hτ_clamp_lt_two : ∀ u : ℝ, τ_clamp u < 2 := by
    intro u
    by_cases hu1 : u ≤ 1
    · rw [hτ_clamp_id u hu1]; linarith
    · by_cases hu2 : u < 2
      · have hprod : 0 ≤ Real.smoothTransition (u - 1) * (u - 1) :=
          mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
        dsimp [τ_clamp]; linarith
      · have h1 : Real.smoothTransition (u - 1) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        dsimp [τ_clamp]; rw [h1]; linarith
  let Q_clamp : R3 × ℝ → R3 × ℝ := fun x => (x.1, -2 + τ_clamp x.2)
  have hQ_smooth : ContDiff ℝ (⊤ : ℕ∞) Q_clamp :=
    contDiff_fst.prodMk (contDiff_const.add (hτ_clamp_smooth.comp contDiff_snd))
  have hQ_mem : ∀ x : R3 × ℝ, Q_clamp x ∈ lowerHalf4 := by
    intro x
    have hlt := hτ_clamp_lt_two x.2
    dsimp [lowerHalf4, Q_clamp]
    linarith
  let h : R3 × ℝ → R3 × ℝ := fun x => B (f₀ (Q_clamp x) - f₀ q_star)
  have hf₀_Q_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => f₀ (Q_clamp x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    exact (hf₀_smooth.contDiffAt (isOpen_lowerHalf4.mem_nhds (hQ_mem x₀))).comp
      x₀ hQ_smooth.contDiffAt
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h :=
    B.contDiff.comp (hf₀_Q_smooth.sub contDiff_const)
  have hh_eq : ∀ x : R3 × ℝ, x.2 ≤ 1 → h x = B (f₀ (x.1, -2 + x.2) - f₀ q_star) := by
    intro x hx
    dsimp only [h, Q_clamp]
    rw [hτ_clamp_id x.2 hx]
  have hh_zero : h 0 = 0 := by
    rw [hh_eq 0 (by simp)]
    have hpt : ((0 : R3 × ℝ).1, -2 + (0 : R3 × ℝ).2) = q_star :=
      Prod.ext rfl (by simp [q_star])
    rw [hpt, sub_self, map_zero]
  have hh_fderiv : fderiv ℝ h 0 = ContinuousLinearMap.id ℝ (R3 × ℝ) := by
    let h_loc : R3 × ℝ → R3 × ℝ := fun x => B (f₀ (q_star + x) - f₀ q_star)
    have h_nhds : {x : R3 × ℝ | x.2 < 1} ∈ nhds (0 : R3 × ℝ) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds (by simp)
    have hev : h =ᶠ[nhds (0 : R3 × ℝ)] h_loc := by
      filter_upwards [h_nhds] with x hx
      rw [hh_eq x (le_of_lt hx)]
      dsimp only [h_loc]
      have hpt : (x.1, -2 + x.2) = q_star + x :=
        Prod.ext (by simp [q_star]) (by simp [q_star])
      rw [hpt]
    rw [Filter.EventuallyEq.fderiv_eq hev]
    have h_shift : HasFDerivAt (fun x : R3 × ℝ => q_star + x)
        (ContinuousLinearMap.id ℝ (R3 × ℝ)) (0 : R3 × ℝ) :=
      (hasFDerivAt_id (0 : R3 × ℝ)).const_add q_star
    have hf₀_at_q : HasFDerivAt f₀ L₀ (q_star + 0) := by
      rw [add_zero]
      exact hq_db.1.hasFDerivAt
    have h_sub_fd : HasFDerivAt (fun x : R3 × ℝ => f₀ (q_star + x) - f₀ q_star)
        (L₀.comp (ContinuousLinearMap.id ℝ (R3 × ℝ))) (0 : R3 × ℝ) :=
      (hf₀_at_q.comp (0 : R3 × ℝ) h_shift).sub_const (f₀ q_star)
    have hh_loc_fd : HasFDerivAt h_loc
        ((B : (R3 × ℝ) →L[ℝ] (R3 × ℝ)).comp (L₀.comp (ContinuousLinearMap.id ℝ (R3 × ℝ))))
        (0 : R3 × ℝ) :=
      B.hasFDerivAt.comp (0 : R3 × ℝ) h_sub_fd
    rw [hh_loc_fd.fderiv]
    exact ContinuousLinearMap.ext fun v => by simpa using hB_L₀ v
  let g : ℝ × ℝ → R3 × ℝ := fun z => B (Φ_cone z - f₀ q_star)
  have hΦ_smooth_on : ContDiffOn ℝ (⊤ : ℕ∞) Φ_cone (openDisk2 3) :=
    fun z hz => (hΦ_contDiffAt z hz).contDiffWithinAt
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g (openDisk2 3) :=
    B.contDiff.comp_contDiffOn (hΦ_smooth_on.sub contDiffOn_const)
  refine ⟨g, h, hg_smooth, ?_, ?_, ?_, hh_smooth, hh_zero, hh_fderiv, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hsub := B.injective heq
    exact hΦ_inj hz₁ hz₂ (sub_left_injective hsub)
  · intro z hz
    have hΦ_d : DifferentiableAt ℝ Φ_cone z :=
      (hΦ_contDiffAt z hz).differentiableAt (by simp)
    have hgd : HasFDerivAt g ((B : (R3 × ℝ) →L[ℝ] (R3 × ℝ)).comp (fderiv ℝ Φ_cone z)) z :=
      B.hasFDerivAt.comp z (hΦ_d.hasFDerivAt.sub_const (f₀ q_star))
    refine ⟨hgd.differentiableAt, ?_⟩
    rw [hgd.fderiv]
    exact B.injective.comp (hΦ_imm z hz)
  · intro z hz hg0
    have hB0 : B (Φ_cone z - f₀ q_star) = B 0 := by rw [map_zero]; exact hg0
    have hsub0 : Φ_cone z - f₀ q_star = 0 := B.injective hB0
    exact hΦ_avoid z hz (sub_eq_zero.mp hsub0)
  · intro r hr θ
    have hr_pos : 0 < r := by linarith [hr.1]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = r ^ 2 := mul_one _
    have hz_A13 : (r * Real.cos θ, r * Real.sin θ) ∈ A13 := by
      refine ⟨?_, ?_⟩
      · dsimp [A13]; rw [hsq]; nlinarith [hr.1]
      · dsimp [A13]; rw [hsq]; nlinarith [hr.2]
    have hΦ_val : Φ_cone (r * Real.cos θ, r * Real.sin θ) =
        f₀ ((3 - r) • K.curve θ, 1 - r) := by
      rw [hΦ_eq_outer _ hz_A13, h_polar_eval r θ hr_pos]
      dsimp only [Ψ_pol]
      rw [hρ_cone r (le_of_lt hr.1)]
    have hx_le : ((3 - r) • (K.curve θ, (1 : ℝ))).2 ≤ 1 := by
      simp only [Prod.smul_snd, smul_eq_mul, mul_one]
      linarith [hr.1]
    rw [hh_eq ((3 - r) • (K.curve θ, (1 : ℝ))) hx_le]
    dsimp only [g]
    rw [hΦ_val]
    have hpt : (((3 - r) • (K.curve θ, (1 : ℝ))).1,
        -2 + ((3 - r) • (K.curve θ, (1 : ℝ))).2) =
        ((3 - r) • K.curve θ, 1 - r) := by
      refine Prod.ext rfl ?_
      simp only [Prod.smul_snd, smul_eq_mul, mul_one]
      ring
    rw [hpt]


theorem hadamard_ray_truncation_ift (K : Knot) (h : R3 × ℝ → R3 × ℝ)
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h) (hh_zero : h 0 = 0)
    (hh_fderiv : fderiv ℝ h 0 = ContinuousLinearMap.id ℝ (R3 × ℝ)) :
    ∃ (lam₀ ε₁ : ℝ) (σ : ℝ × ℝ → ℝ) (y_tilde : ℝ × ℝ → R3 × ℝ),
      0 < lam₀ ∧ lam₀ < 1 / 2 ∧
      0 < ε₁ ∧ ε₁ < lam₀ / 2 ∧
      ContDiff ℝ (⊤ : ℕ∞) σ ∧
      (∀ t θ : ℝ, σ (t, θ + 2 * Real.pi) = σ (t, θ)) ∧
      (∀ θ : ℝ, σ (0, θ) = 1) ∧
      (∀ t θ : ℝ, σ (t, θ) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) y_tilde ∧
      (∀ t θ : ℝ, y_tilde (t, θ + 2 * Real.pi) = y_tilde (t, θ)) ∧
      (∀ θ : ℝ, y_tilde (0, θ) = (1 / Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) • (K.curve θ, 1)) ∧
      (∀ t θ : ℝ, normSq4 (y_tilde (t, θ)) = 1 ∧ 0 < (y_tilde (t, θ)).2) ∧
      (∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ θ : ℝ,
        h (((t * σ (t, θ)) / Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) • (K.curve θ, 1)) =
          t • y_tilde (t, θ)) ∧
      (∀ θ : ℝ, StrictMonoOn
        (fun s : ℝ => normSq4 (h ((s / Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) • (K.curve θ, 1))))
        (Set.Icc 0 lam₀)) :=
by
  classical
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h_per_int : ∀ (f : ℝ → ℝ), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + (k : ℝ) * (2 * Real.pi)) = f θ := by
    intro f hf θ k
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
  have h_angle_red : ∀ θ : ℝ, ∃ θ_red ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ k : ℤ, θ = θ_red + (k : ℝ) * (2 * Real.pi) := by
    intro θ
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ_red : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hfl1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hfl2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 := mul_le_mul_of_nonneg_right hfl1 (le_of_lt h2pi_pos)
    have hm2 := mul_lt_mul_of_pos_right hfl2 h2pi_pos
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hm1 hm2
    refine ⟨θ_red, ⟨by dsimp [θ_red]; linarith, by dsimp [θ_red]; linarith⟩, k, ?_⟩
    dsimp [θ_red]; ring
  have h_normSq4_eq_inner : ∀ q : R3 × ℝ, normSq4 q = inner ℝ q.1 q.1 + q.2 ^ 2 := by
    intro q; dsimp [normSq4]; rw [real_inner_self_eq_norm_sq]
  have h_normSq4_smooth : ContDiff ℝ (⊤ : ℕ∞) normSq4 := by
    have heq : normSq4 = fun q : R3 × ℝ => inner ℝ q.1 q.1 + q.2 ^ 2 :=
      funext h_normSq4_eq_inner
    rw [heq]
    exact (contDiff_fst.inner ℝ contDiff_fst).add (contDiff_snd.pow 2)
  have h_normSq4_smul : ∀ (c : ℝ) (q : R3 × ℝ), normSq4 (c • q) = c ^ 2 * normSq4 q := by
    intro c q; dsimp [normSq4]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  let W : ℝ → ℝ := fun θ => Real.sqrt (‖K.curve θ‖ ^ 2 + 1)
  have hW_ge_one : ∀ θ : ℝ, 1 ≤ W θ := by
    intro θ; dsimp [W]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖K.curve θ‖])
  have hW_pos : ∀ θ : ℝ, 0 < W θ := fun θ => lt_of_lt_of_le zero_lt_one (hW_ge_one θ)
  have hW_ne : ∀ θ : ℝ, W θ ≠ 0 := fun θ => ne_of_gt (hW_pos θ)
  have hW_per : ∀ θ : ℝ, W (θ + 2 * Real.pi) = W θ := by
    intro θ; dsimp [W]; rw [K.periodic θ]
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W := by
    have h_sq_eq : (fun θ : ℝ => ‖K.curve θ‖ ^ 2 + 1) =
        (fun θ : ℝ => inner ℝ (K.curve θ) (K.curve θ) + 1) := by
      funext θ; rw [real_inner_self_eq_norm_sq]
    have h_in_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ‖K.curve θ‖ ^ 2 + 1) := by
      rw [h_sq_eq]
      exact (K.smooth.inner ℝ K.smooth).add contDiff_const
    rw [contDiff_iff_contDiffAt]
    intro θ
    exact h_in_smooth.contDiffAt.sqrt (by positivity)
  let v : ℝ → R3 × ℝ := fun θ => (1 / W θ) • (K.curve θ, 1)
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v :=
    (contDiff_const.div hW_smooth hW_ne).smul (K.smooth.prodMk contDiff_const)
  have hv_per : ∀ θ : ℝ, v (θ + 2 * Real.pi) = v θ := by
    intro θ; dsimp [v]; rw [hW_per θ, K.periodic θ]
  have hv_snd_pos : ∀ θ : ℝ, 0 < (v θ).2 := by
    intro θ
    change 0 < (1 / W θ) * 1
    rw [mul_one]
    exact div_pos zero_lt_one (hW_pos θ)
  have hv_normSq4 : ∀ θ : ℝ, normSq4 (v θ) = 1 := by
    intro θ
    dsimp only [v]
    rw [h_normSq4_smul]
    have hW_sq : W θ ^ 2 = ‖K.curve θ‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    dsimp [normSq4]
    have hw := hW_ne θ
    field_simp [hw]
    rw [hW_sq]
  have hv_ray_eq : ∀ (s θ : ℝ), (s / W θ) • (K.curve θ, 1) = s • v θ := by
    intro s θ; dsimp only [v]; rw [smul_smul, div_eq_mul_one_div]
  have h_int_nat : ∀ (m : ℕ) (F_gen : (ℝ × ℝ) × ℝ → R3 × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) F_gen →
      ContDiff ℝ m (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..1, F_gen (p, τ)) := by
    intro m
    induction m with
    | zero =>
      intro F_gen hF
      push_cast
      rw [contDiff_zero]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p τ => F_gen (p, τ)) hF.continuous 0 1
    | succ m ih =>
      intro F_gen hF
      let I : ℝ × ℝ → R3 × ℝ := fun p => ∫ τ in (0 : ℝ)..1, F_gen (p, τ)
      let F' : (ℝ × ℝ) → ℝ → ((ℝ × ℝ) →L[ℝ] (R3 × ℝ)) :=
        fun p τ => (fderiv ℝ F_gen (p, τ)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
      have h_fderiv_cont : Continuous (fderiv ℝ F_gen) := hF.continuous_fderiv (by simp)
      have hF'_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => F' q.1 q.2) :=
        h_fderiv_cont.clm_comp continuous_const
      have hI_hasFDeriv : ∀ p₀ : ℝ × ℝ, HasFDerivAt I (∫ τ in (0 : ℝ)..1, F' p₀ τ) p₀ := by
        intro p₀
        let S : Set (ℝ × ℝ) := Metric.closedBall p₀ 1
        have hS_nhds : S ∈ nhds p₀ := Metric.closedBall_mem_nhds p₀ zero_lt_one
        have hK : IsCompact (S ×ˢ Set.Icc (0 : ℝ) 1) :=
          (isCompact_closedBall p₀ 1).prod isCompact_Icc
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
          (f := fun q : (ℝ × ℝ) × ℝ => F' q.1 q.2) hF'_cont.continuousOn
        have huIoc_sub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one]
          exact Set.Ioc_subset_Icc_self
        apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F := fun p τ => F_gen (p, τ)) (F' := F') (bound := fun _ => C) (s := S) hS_nhds
        · filter_upwards with p
          exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
        · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · filter_upwards with τ hτ p hp
          exact hC (p, τ) ⟨hp, huIoc_sub hτ⟩
        · exact intervalIntegrable_const
        · filter_upwards with τ _ p _
          have hin : HasFDerivAt (fun x : ℝ × ℝ => (x, τ))
              (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) p :=
            (hasFDerivAt_id p).prodMk (hasFDerivAt_const τ p)
          exact (hF.differentiable (by simp) (p, τ)).hasFDerivAt.comp p hin
      push_cast
      rw [contDiff_succ_iff_fderiv_apply]
      refine ⟨fun p₀ => (hI_hasFDeriv p₀).differentiableAt, ?_, ?_⟩
      · intro hm; simp at hm
      · intro y
        have h_eq : (fun p : ℝ × ℝ => (fderiv ℝ I p) y) =
            (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..1, (fderiv ℝ F_gen (p, τ)) (y, 0)) := by
          funext p
          rw [(hI_hasFDeriv p).fderiv]
          have hint : IntervalIntegrable (F' p) MeasureTheory.volume 0 1 :=
            (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
          rw [ContinuousLinearMap.intervalIntegral_apply hint y]
          rfl
        rw [h_eq]
        have hGy : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => (fderiv ℝ F_gen q) (y, 0)) :=
          (hF.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
            (contDiff_id.prodMk contDiff_const)
        exact ih _ hGy
  let F_int : (ℝ × ℝ) × ℝ → R3 × ℝ :=
    fun q => (fderiv ℝ h ((q.2 * q.1.1) • v q.1.2)) (v q.1.2)
  have hF_int_smooth : ContDiff ℝ (⊤ : ℕ∞) F_int := by
    have h_arg1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => (q.2 * q.1.1) • v q.1.2) :=
      (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).smul
        (hv_smooth.comp (contDiff_snd.comp contDiff_fst))
    have h_arg2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => v q.1.2) :=
      hv_smooth.comp (contDiff_snd.comp contDiff_fst)
    exact (hh_smooth.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (h_arg1.prodMk h_arg2)
  let H : ℝ × ℝ → R3 × ℝ := fun p => ∫ τ in (0 : ℝ)..1, F_int (p, τ)
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_infty.mpr fun m => h_int_nat m F_int hF_int_smooth
  have hH_per : ∀ s θ : ℝ, H (s, θ + 2 * Real.pi) = H (s, θ) := by
    intro s θ; dsimp [H, F_int]; simp only [hv_per θ]
  have hH_zero : ∀ θ : ℝ, H (0, θ) = v θ := by
    intro θ; dsimp [H, F_int]
    simp only [mul_zero, zero_smul, hh_fderiv, ContinuousLinearMap.id_apply,
      intervalIntegral.integral_const, sub_zero, one_smul]
  have hH_eq : ∀ s θ : ℝ, h (s • v θ) = s • H (s, θ) := by
    intro s θ
    let γ : ℝ → R3 × ℝ := fun τ => h ((τ * s) • v θ)
    have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (s • F_int ((s, θ), τ)) τ := by
      intro τ
      have h1 : HasDerivAt (fun x : ℝ => (x * s) • v θ) (s • v θ) τ := by
        simpa [one_mul] using ((hasDerivAt_id τ).mul_const s).smul_const (v θ)
      have h2 := (hh_smooth.differentiable (by simp) ((τ * s) • v θ)).hasFDerivAt.comp_hasDerivAt τ h1
      refine h2.congr_deriv ?_
      dsimp [F_int]
      rw [map_smul]
    have hγ_int : IntervalIntegrable (fun τ => s • F_int ((s, θ), τ)) MeasureTheory.volume 0 1 := by
      have hc : Continuous (fun τ : ℝ => s • F_int ((s, θ), τ)) :=
        (hF_int_smooth.continuous.comp (continuous_const.prodMk continuous_id)).const_smul s
      exact hc.intervalIntegrable 0 1
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => hγ_deriv τ) hγ_int
    rw [intervalIntegral.integral_smul] at h_ftc
    dsimp [γ] at h_ftc
    rw [one_mul, zero_mul, zero_smul, hh_zero, sub_zero] at h_ftc
    exact h_ftc.symm
  let J : ℝ × ℝ → ℝ := fun p => inner4 (H p) ((fderiv ℝ h (p.1 • v p.2)) (v p.2))
  have h_dh_ray_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (fderiv ℝ h (p.1 • v p.2)) (v p.2)) :=
    (hh_smooth.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      ((contDiff_fst.smul (hv_smooth.comp contDiff_snd)).prodMk (hv_smooth.comp contDiff_snd))
  have hJ_smooth : ContDiff ℝ (⊤ : ℕ∞) J :=
    (hH_smooth.fst.inner ℝ h_dh_ray_smooth.fst).add (hH_smooth.snd.mul h_dh_ray_smooth.snd)
  have hJ_per : ∀ s θ : ℝ, J (s, θ + 2 * Real.pi) = J (s, θ) := by
    intro s θ; dsimp [J]; rw [hH_per s θ, hv_per θ]
  have hJ_zero : ∀ θ : ℝ, J (0, θ) = 1 := by
    intro θ; dsimp [J]
    rw [hH_zero θ, zero_smul, hh_fderiv, ContinuousLinearMap.id_apply]
    dsimp [inner4]
    rw [real_inner_self_eq_norm_sq, ← sq]
    exact hv_normSq4 θ
  have h_ray_deriv : ∀ (θ s : ℝ),
      deriv (fun x : ℝ => normSq4 (h (x • v θ))) s = 2 * s * J (s, θ) := by
    intro θ s
    let η : ℝ → R3 × ℝ := fun x => h (x • v θ)
    let w : R3 × ℝ := (fderiv ℝ h (s • v θ)) (v θ)
    have h_in : HasDerivAt (fun x : ℝ => x • v θ) (v θ) s := by
      simpa [one_smul] using (hasDerivAt_id s).smul_const (v θ)
    have hη : HasDerivAt η w s :=
      (hh_smooth.differentiable (by simp) (s • v θ)).hasFDerivAt.comp_hasDerivAt s h_in
    have h1 : HasDerivAt (fun x => (η x).1) w.1 s :=
      (ContinuousLinearMap.fst ℝ R3 ℝ).hasFDerivAt.comp_hasDerivAt s hη
    have h2 : HasDerivAt (fun x => (η x).2) w.2 s :=
      (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.comp_hasDerivAt s hη
    have h_fn_eq : (fun x : ℝ => normSq4 (h (x • v θ))) =
        (fun x : ℝ => inner ℝ (η x).1 (η x).1 + (η x).2 * (η x).2) := by
      funext x; rw [h_normSq4_eq_inner (η x)]; ring
    rw [h_fn_eq]
    have hd : HasDerivAt (fun x : ℝ => inner ℝ (η x).1 (η x).1 + (η x).2 * (η x).2)
        (2 * s * J (s, θ)) s := by
      refine ((h1.inner ℝ h1).add (h2.mul h2)).congr_deriv ?_
      have hηs : η s = s • H (s, θ) := hH_eq s θ
      rw [hηs]
      simp only [J, inner4, w, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm ((fderiv ℝ h (s • v θ)) (v θ)).1 (H (s, θ)).1]
      ring
    exact hd.deriv
  let K_rect : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_rect_compact : IsCompact K_rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ_J, hδ_J_pos, hδ_J⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_rect_compact.uniformContinuousOn_of_continuous hJ_smooth.continuous.continuousOn)
    (1 / 2) (by norm_num)
  let lam₀ : ℝ := min (1 / 4) (δ_J / 2)
  have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (by linarith)
  have hlam₀_le_quarter : lam₀ ≤ 1 / 4 := min_le_left _ _
  have hlam₀_le_δ : lam₀ ≤ δ_J / 2 := min_le_right _ _
  have hlam₀_lt : lam₀ < 1 / 2 := by linarith
  have hJ_gt_half : ∀ s ∈ Set.Icc 0 lam₀, ∀ θ : ℝ, 1 / 2 < J (s, θ) := by
    intro s hs θ
    obtain ⟨θ_red, hθ_red_mem, k, rfl⟩ := h_angle_red θ
    have hp_eq : J (s, θ_red + (k : ℝ) * (2 * Real.pi)) = J (s, θ_red) :=
      h_per_int (fun x => J (s, x)) (hJ_per s) θ_red k
    rw [hp_eq]
    have hp1 : (s, θ_red) ∈ K_rect :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2, hlam₀_le_quarter]⟩, hθ_red_mem⟩
    have hp0 : ((0 : ℝ), θ_red) ∈ K_rect := ⟨⟨by norm_num, by norm_num⟩, hθ_red_mem⟩
    have hdist : dist (s, θ_red) ((0 : ℝ), θ_red) < δ_J := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1, max_eq_left hs.1]
      linarith [hs.2, hlam₀_le_δ, hδ_J_pos]
    have hclose := hδ_J (s, θ_red) hp1 ((0 : ℝ), θ_red) hp0 hdist
    rw [Real.dist_eq, hJ_zero θ_red, abs_lt] at hclose
    linarith [hclose.1]
  have h_ray_mono : ∀ θ : ℝ, StrictMonoOn (fun s : ℝ => normSq4 (h (s • v θ))) (Set.Icc 0 lam₀) := by
    intro θ
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 lam₀)
    · exact (h_normSq4_smooth.continuous.comp
        (hh_smooth.continuous.comp (continuous_id.smul continuous_const))).continuousOn
    · intro s hs_int
      rw [interior_Icc] at hs_int
      have hs_icc : s ∈ Set.Icc 0 lam₀ := Set.Ioo_subset_Icc_self hs_int
      have hJ_lo := hJ_gt_half s hs_icc θ
      rw [h_ray_deriv θ s]
      nlinarith [hs_int.1, hJ_lo]
  let g_H : ℝ × ℝ → ℝ := fun p => normSq4 (H p)
  have hg_H_smooth : ContDiff ℝ (⊤ : ℕ∞) g_H := h_normSq4_smooth.comp hH_smooth
  have hg_H_per : ∀ s θ : ℝ, g_H (s, θ + 2 * Real.pi) = g_H (s, θ) := by
    intro s θ; dsimp [g_H]; rw [hH_per s θ]
  have hg_H_zero : ∀ θ : ℝ, g_H (0, θ) = 1 := by
    intro θ; dsimp [g_H]; rw [hH_zero θ, hv_normSq4 θ]
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun q => q.1 ^ 2 * g_H (q.2.1 * q.1, q.2.2)
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    (contDiff_fst.pow 2).mul
      (hg_H_smooth.comp (((contDiff_fst.comp contDiff_snd).mul contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd)))
  let Φ_σ : ℝ × (ℝ × ℝ) → ℝ := fun q => (fderiv ℝ Φ q) (1, (0, 0))
  have hΦ_σ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_σ :=
    (hΦ_smooth.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hΦ_hasDeriv : ∀ (u : ℝ) (p : ℝ × ℝ),
      HasDerivAt (fun x : ℝ => Φ (x, p)) (Φ_σ (u, p)) u := by
    intro u p
    have hin : HasDerivAt (fun x : ℝ => (x, p)) (1, (0, 0)) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u p)
    exact (hΦ_smooth.differentiable (by simp) (u, p)).hasFDerivAt.comp_hasDerivAt u hin
  have hΦ_deriv_eq : ∀ (u : ℝ) (p : ℝ × ℝ),
      deriv (fun x : ℝ => Φ (x, p)) u = Φ_σ (u, p) :=
    fun u p => (hΦ_hasDeriv u p).deriv
  have hΦ_per : ∀ (u t θ : ℝ), Φ (u, (t, θ + 2 * Real.pi)) = Φ (u, (t, θ)) := by
    intro u t θ; dsimp [Φ]; rw [hg_H_per (t * u) θ]
  have hΦ_σ_per : ∀ (u t θ : ℝ), Φ_σ (u, (t, θ + 2 * Real.pi)) = Φ_σ (u, (t, θ)) := by
    intro u t θ
    rw [← hΦ_deriv_eq, ← hΦ_deriv_eq]
    have hfn : (fun x : ℝ => Φ (x, (t, θ + 2 * Real.pi))) = (fun x : ℝ => Φ (x, (t, θ))) :=
      funext fun x => hΦ_per x t θ
    rw [hfn]
  have hΦ_t0 : ∀ (u θ : ℝ), Φ (u, (0, θ)) = u ^ 2 := by
    intro u θ; dsimp [Φ]; rw [zero_mul, hg_H_zero θ, mul_one]
  have hΦ_σ_t0 : ∀ (u θ : ℝ), Φ_σ (u, (0, θ)) = 2 * u := by
    intro u θ
    rw [← hΦ_deriv_eq]
    have hfn : (fun x : ℝ => Φ (x, (0, θ))) = (fun x : ℝ => x * x) := by
      funext x; rw [hΦ_t0 x θ]; ring
    rw [hfn]
    have hd : HasDerivAt (fun x : ℝ => x * x) (2 * u) u := by
      refine ((hasDerivAt_id u).mul (hasDerivAt_id u)).congr_deriv ?_
      dsimp; ring
    exact hd.deriv
  have hIcc2pi_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr (le_of_lt h2pi_pos)⟩
  have hH0_snd_cont : Continuous (fun θ : ℝ => (H (0, θ)).2) :=
    hH_smooth.continuous.snd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨θ_min, hθ_min_mem, hθ_min_le⟩ :=
    isCompact_Icc.exists_isMinOn hIcc2pi_ne hH0_snd_cont.continuousOn
  let m₂ : ℝ := (H (0, θ_min)).2
  have hm₂_pos : 0 < m₂ := by
    dsimp [m₂]; rw [hH_zero θ_min]; exact hv_snd_pos θ_min
  have hH0_snd_ge : ∀ θ : ℝ, m₂ ≤ (H (0, θ)).2 := by
    intro θ
    obtain ⟨θ_red, hθ_red_mem, k, rfl⟩ := h_angle_red θ
    have hp_snd : ∀ x : ℝ, (H (0, x + 2 * Real.pi)).2 = (H (0, x)).2 :=
      fun x => congrArg Prod.snd (hH_per 0 x)
    have hp_eq : (H (0, θ_red + (k : ℝ) * (2 * Real.pi))).2 = (H (0, θ_red)).2 :=
      h_per_int (fun x => (H (0, x)).2) hp_snd θ_red k
    rw [hp_eq]
    exact hθ_min_le hθ_red_mem
  let K_H : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_H_compact : IsCompact K_H := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ_H, hδ_H_pos, hδ_H⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_H_compact.uniformContinuousOn_of_continuous hH_smooth.continuous.snd.continuousOn)
    (m₂ / 2) (by linarith)
  let K_box3 : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK_box3_compact : IsCompact K_box3 :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ_Φ, hδ_Φ_pos, hδ_Φ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_box3_compact.uniformContinuousOn_of_continuous hΦ_smooth.continuous.continuousOn)
    (1 / 2) (by norm_num)
  obtain ⟨δ_dΦ, hδ_dΦ_pos, hδ_dΦ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_box3_compact.uniformContinuousOn_of_continuous hΦ_σ_smooth.continuous.continuousOn)
    (1 / 2) (by norm_num)
  let ε_min : ℝ := min (lam₀ / 2) (min 1 (min δ_Φ (min δ_dΦ ((2 / 3) * δ_H))))
  have hε_min_pos : 0 < ε_min :=
    lt_min (by linarith) (lt_min zero_lt_one (lt_min hδ_Φ_pos (lt_min hδ_dΦ_pos (by positivity))))
  let ε₁' : ℝ := (1 / 2) * ε_min
  have hε₁'_pos : 0 < ε₁' := by dsimp [ε₁']; linarith
  have hε₁'_lt_min : ε₁' < ε_min := by dsimp [ε₁']; linarith
  have hε₁'_lt_lam₀ : ε₁' < lam₀ / 2 := lt_of_lt_of_le hε₁'_lt_min (min_le_left _ _)
  have hε₁'_lt_δΦ : ε₁' < δ_Φ :=
    lt_of_lt_of_le hε₁'_lt_min
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε₁'_lt_δdΦ : ε₁' < δ_dΦ :=
    lt_of_lt_of_le hε₁'_lt_min
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε₁'_lt_δH : ε₁' < (2 / 3) * δ_H :=
    lt_of_lt_of_le hε₁'_lt_min
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hε₁'_le_half : ε₁' ≤ 1 / 2 := by
    have h1 : ε_min ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [ε₁']; linarith
  have hΦ_close : ∀ u ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Set.Icc (-ε₁') ε₁', ∀ θ : ℝ,
      |Φ (u, (t, θ)) - u ^ 2| < 1 / 2 ∧ |Φ_σ (u, (t, θ)) - 2 * u| < 1 / 2 := by
    intro u hu t ht θ
    obtain ⟨θ_red, hθ_red_mem, k, rfl⟩ := h_angle_red θ
    have hp_eq1 : Φ (u, (t, θ_red + (k : ℝ) * (2 * Real.pi))) = Φ (u, (t, θ_red)) :=
      h_per_int (fun x => Φ (u, (t, x))) (hΦ_per u t) θ_red k
    have hp_eq2 : Φ_σ (u, (t, θ_red + (k : ℝ) * (2 * Real.pi))) = Φ_σ (u, (t, θ_red)) :=
      h_per_int (fun x => Φ_σ (u, (t, x))) (hΦ_σ_per u t) θ_red k
    rw [hp_eq1, hp_eq2]
    have hq1 : (u, (t, θ_red)) ∈ K_box3 :=
      ⟨hu, ⟨⟨by linarith [ht.1, hε₁'_le_half], by linarith [ht.2, hε₁'_le_half]⟩, hθ_red_mem⟩⟩
    have hq0 : (u, ((0 : ℝ), θ_red)) ∈ K_box3 :=
      ⟨hu, ⟨⟨by norm_num, by norm_num⟩, hθ_red_mem⟩⟩
    have hdist : dist (u, (t, θ_red)) (u, ((0 : ℝ), θ_red)) = |t| := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq, sub_zero,
          max_eq_left (abs_nonneg t), max_eq_right (abs_nonneg t)]
    have ht_abs : |t| ≤ ε₁' := abs_le.mpr ht
    have hd1 : dist (u, (t, θ_red)) (u, ((0 : ℝ), θ_red)) < δ_Φ := by
      rw [hdist]; exact lt_of_le_of_lt ht_abs hε₁'_lt_δΦ
    have hd2 : dist (u, (t, θ_red)) (u, ((0 : ℝ), θ_red)) < δ_dΦ := by
      rw [hdist]; exact lt_of_le_of_lt ht_abs hε₁'_lt_δdΦ
    have hc1 := hδ_Φ _ hq1 _ hq0 hd1
    have hc2 := hδ_dΦ _ hq1 _ hq0 hd2
    rw [Real.dist_eq, hΦ_t0 u θ_red] at hc1
    rw [Real.dist_eq, hΦ_σ_t0 u θ_red] at hc2
    exact ⟨hc1, hc2⟩
  have hH_snd_pos_box : ∀ u ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Set.Icc (-ε₁') ε₁', ∀ θ : ℝ,
      0 < (H (t * u, θ)).2 := by
    intro u hu t ht θ
    obtain ⟨θ_red, hθ_red_mem, k, rfl⟩ := h_angle_red θ
    have hp_snd : ∀ x : ℝ, (H (t * u, x + 2 * Real.pi)).2 = (H (t * u, x)).2 :=
      fun x => congrArg Prod.snd (hH_per (t * u) x)
    have hp_eq : (H (t * u, θ_red + (k : ℝ) * (2 * Real.pi))).2 = (H (t * u, θ_red)).2 :=
      h_per_int (fun x => (H (t * u, x)).2) hp_snd θ_red k
    rw [hp_eq]
    have htu_abs : |t * u| ≤ (3 / 2) * ε₁' := by
      rw [abs_mul, abs_of_pos (by linarith [hu.1] : 0 < u)]
      have ht_abs : |t| ≤ ε₁' := abs_le.mpr ht
      nlinarith [hu.1, hu.2, ht_abs, hε₁'_pos, abs_nonneg t]
    have htu_le_one : |t * u| ≤ 1 := by linarith [htu_abs, hε₁'_le_half]
    have htu_lt_δH : |t * u| < δ_H := by linarith [htu_abs, hε₁'_lt_δH]
    have hp1 : (t * u, θ_red) ∈ K_H := ⟨abs_le.mp htu_le_one, hθ_red_mem⟩
    have hp0 : ((0 : ℝ), θ_red) ∈ K_H := ⟨⟨by norm_num, by norm_num⟩, hθ_red_mem⟩
    have hdist : dist (t * u, θ_red) ((0 : ℝ), θ_red) < δ_H := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg (t * u))]
      exact htu_lt_δH
    have hc := hδ_H _ hp1 _ hp0 hdist
    rw [Real.dist_eq, abs_lt] at hc
    have hlo := hH0_snd_ge θ_red
    linarith [hc.1, hlo, hm₂_pos]
  have hΦ_mono_box : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (-ε₁') ε₁' →
      StrictMonoOn (fun u : ℝ => Φ (u, p)) (Set.Icc (1 / 2) (3 / 2)) := by
    intro p hp
    apply strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) (3 / 2))
    · exact (hΦ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro u hu_int
      have hu : u ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := interior_subset hu_int
      rw [hΦ_deriv_eq u p]
      have hc := (hΦ_close u hu p.1 hp p.2).2
      rw [abs_lt] at hc
      linarith [hu.1, hc.1]
  have h_exists_root : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (-ε₁') ε₁' →
      ∃ u ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), Φ (u, p) = 1 := by
    intro p hp
    have hc_lo := (hΦ_close (1 / 2) ⟨by norm_num, by norm_num⟩ p.1 hp p.2).1
    have hc_hi := (hΦ_close (3 / 2) ⟨by norm_num, by norm_num⟩ p.1 hp p.2).1
    rw [abs_lt] at hc_lo hc_hi
    have hΦ_lo : Φ (1 / 2, p) < 1 := by norm_num at hc_lo; linarith [hc_lo.2]
    have hΦ_hi : 1 < Φ (3 / 2, p) := by norm_num at hc_hi; linarith [hc_hi.1]
    have h_cont_u : ContinuousOn (fun u : ℝ => Φ (u, p)) (Set.Icc (1 / 2) (3 / 2)) :=
      (hΦ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
      h_cont_u ⟨le_of_lt hΦ_lo, le_of_lt hΦ_hi⟩
    refine ⟨u, ⟨?_, ?_⟩, hu_eq⟩
    · rcases eq_or_lt_of_le hu_icc.1 with rfl | hlt
      · exfalso; linarith
      · exact hlt
    · rcases lt_or_eq_of_le hu_icc.2 with hlt | rfl
      · exact hlt
      · exfalso; linarith
  let σ_raw : ℝ × ℝ → ℝ :=
    fun p => if hp : p.1 ∈ Set.Icc (-ε₁') ε₁' then Classical.choose (h_exists_root p hp) else 1
  have hσ_raw_spec : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (-ε₁') ε₁' →
      σ_raw p ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) ∧ Φ (σ_raw p, p) = 1 := by
    intro p hp; dsimp [σ_raw]; rw [dif_pos hp]; exact Classical.choose_spec (h_exists_root p hp)
  have hσ_raw_unique : ∀ (p : ℝ × ℝ) (u : ℝ),
      p.1 ∈ Set.Icc (-ε₁') ε₁' → u ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
      Φ (u, p) = 1 → u = σ_raw p := by
    intro p u hp hu hΦu
    have hspec := hσ_raw_spec p hp
    exact (hΦ_mono_box p hp).injOn hu (Set.Ioo_subset_Icc_self hspec.1) (hΦu.trans hspec.2.symm)
  have hσ_raw_zero : ∀ θ : ℝ, σ_raw (0, θ) = 1 := by
    intro θ
    have hp0 : (0 : ℝ) ∈ Set.Icc (-ε₁') ε₁' := ⟨by linarith, by linarith⟩
    exact (hσ_raw_unique (0, θ) 1 hp0 ⟨by norm_num, by norm_num⟩
      (by rw [hΦ_t0 1 θ]; norm_num)).symm
  have hσ_raw_per : ∀ t θ : ℝ, σ_raw (t, θ + 2 * Real.pi) = σ_raw (t, θ) := by
    intro t θ
    by_cases ht : t ∈ Set.Icc (-ε₁') ε₁'
    · have hspec := hσ_raw_spec (t, θ) ht
      refine (hσ_raw_unique (t, θ + 2 * Real.pi) (σ_raw (t, θ)) ht
        (Set.Ioo_subset_Icc_self hspec.1) ?_).symm
      rw [hΦ_per, hspec.2]
    · dsimp [σ_raw]; rw [dif_neg ht, dif_neg ht]
  let Ψ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q => (Φ q, q.2)
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := hΦ_smooth.prodMk contDiff_snd
  have hσ_raw_smooth_at : ∀ p₀ : ℝ × ℝ, p₀.1 ∈ Set.Ioo (-ε₁') ε₁' →
      ContDiffAt ℝ (⊤ : ℕ∞) σ_raw p₀ := by
    intro p₀ hp₀
    have hp₀_icc : p₀.1 ∈ Set.Icc (-ε₁') ε₁' := Set.Ioo_subset_Icc_self hp₀
    have hspec₀ := hσ_raw_spec p₀ hp₀_icc
    let σ₀ : ℝ := σ_raw p₀
    let q₀ : ℝ × (ℝ × ℝ) := (σ₀, p₀)
    have hΨ_q₀ : Ψ q₀ = (1, p₀) := Prod.ext hspec₀.2 rfl
    let DΦ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := fderiv ℝ Φ q₀
    let a : ℝ := Φ_σ q₀
    have ha_pos : 0 < a := by
      have hc := (hΦ_close σ₀ (Set.Ioo_subset_Icc_self hspec₀.1) p₀.1 hp₀_icc p₀.2).2
      rw [abs_lt] at hc
      dsimp [a, q₀]
      linarith [hspec₀.1.1, hc.1]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    let B : (ℝ × ℝ) →L[ℝ] ℝ := DΦ.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
    have hDΦ_decomp : ∀ w : ℝ × (ℝ × ℝ), DΦ w = w.1 * a + B w.2 := by
      intro w
      have hw : w = w.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + (0, w.2) := by ext <;> simp
      conv_lhs => rw [hw]
      rw [map_add, map_smul, smul_eq_mul]
      rfl
    let L_fwd : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
      DΦ.prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let L_inv : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
      (a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        B.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h_lin_left : Function.LeftInverse L_inv L_fwd := by
      intro w
      refine Prod.ext ?_ rfl
      change a⁻¹ * (DΦ w - B w.2) = w.1
      rw [hDΦ_decomp w]
      field_simp [ha_ne]
      ring
    have h_lin_right : Function.RightInverse L_inv L_fwd := by
      intro w
      refine Prod.ext ?_ rfl
      change DΦ (a⁻¹ * (w.1 - B w.2), w.2) = w.1
      rw [hDΦ_decomp (a⁻¹ * (w.1 - B w.2), w.2)]
      dsimp
      field_simp [ha_ne]
      ring
    let e_lin : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
      ContinuousLinearEquiv.equivOfInverse L_fwd L_inv h_lin_left h_lin_right
    have hfderiv_Ψ : HasFDerivAt Ψ (e_lin : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ))) q₀ := by
      have h1 : HasFDerivAt Φ DΦ q₀ := (hΦ_smooth.differentiable (by simp) q₀).hasFDerivAt
      have h2 : HasFDerivAt (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ)
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) q₀ :=
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
      exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
    let hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ q₀ := hΨ_smooth.contDiffAt
    let e_loc := ContDiffAt.toOpenPartialHomeomorph Ψ hΨ_at hfderiv_Ψ (by simp)
    have hcoe : (⇑e_loc : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)) = Ψ :=
      hΨ_at.toOpenPartialHomeomorph_coe hfderiv_Ψ (by simp)
    have hsrc : q₀ ∈ e_loc.source :=
      hΨ_at.mem_toOpenPartialHomeomorph_source hfderiv_Ψ (by simp)
    have htgt : ((1 : ℝ), p₀) ∈ e_loc.target := by
      rw [← hΨ_q₀, ← hcoe]
      exact e_loc.map_source hsrc
    have hsymm_pt : e_loc.symm (1, p₀) = q₀ := by
      have h1 := e_loc.left_inv hsrc
      rwa [hcoe, hΨ_q₀] at h1
    have hsymm_smooth : ContDiffAt ℝ (⊤ : ℕ∞) e_loc.symm (1, p₀) := by
      refine e_loc.contDiffAt_symm (f₀' := e_lin) htgt ?_ ?_
      · rw [hcoe, hsymm_pt]; exact hfderiv_Ψ
      · rw [hcoe, hsymm_pt]; exact hΨ_smooth.contDiffAt
    let σ_loc : ℝ × ℝ → ℝ := fun p => (e_loc.symm (1, p)).1
    have hσ_loc_smooth : ContDiffAt ℝ (⊤ : ℕ∞) σ_loc p₀ := by
      have hin : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ((1 : ℝ), p)) p₀ :=
        contDiffAt_const.prodMk contDiffAt_id
      exact (hsymm_smooth.comp p₀ hin).fst
    have hσ_loc_pt : σ_loc p₀ = σ₀ := by
      dsimp [σ_loc]; rw [hsymm_pt]
    have hU1 : {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-ε₁') ε₁'} ∈ nhds p₀ :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hp₀
    have hU2 : {p : ℝ × ℝ | ((1 : ℝ), p) ∈ e_loc.target} ∈ nhds p₀ :=
      (e_loc.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds htgt
    have hU3 : {p : ℝ × ℝ | σ_loc p ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)} ∈ nhds p₀ := by
      apply hσ_loc_smooth.continuousAt.preimage_mem_nhds
      rw [hσ_loc_pt]
      exact Ioo_mem_nhds hspec₀.1.1 hspec₀.1.2
    have hev : σ_loc =ᶠ[nhds p₀] σ_raw := by
      filter_upwards [hU1, hU2, hU3] with p hp1 hp2 hp3
      have hrinv := e_loc.right_inv hp2
      rw [hcoe] at hrinv
      have hsnd_eq : (e_loc.symm (1, p)).2 = p := congrArg Prod.snd hrinv
      have hfst_eq : Φ (e_loc.symm (1, p)) = 1 := congrArg Prod.fst hrinv
      have hpair_eq : e_loc.symm (1, p) = (σ_loc p, p) := Prod.ext rfl hsnd_eq
      rw [hpair_eq] at hfst_eq
      exact hσ_raw_unique p (σ_loc p) (Set.Ioo_subset_Icc_self hp1)
        (Set.Ioo_subset_Icc_self hp3) hfst_eq
    exact hσ_loc_smooth.congr_of_eventuallyEq hev.symm
  let ε₁ : ℝ := ε₁' / 2
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith
  have hε₁_lt : ε₁ < lam₀ / 2 := by dsimp [ε₁]; linarith [hε₁'_lt_lam₀, hlam₀_pos]
  have hε₁'_eq : ε₁' = 2 * ε₁ := by dsimp [ε₁]; ring
  let χ_t : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t ^ 2 - ε₁ ^ 2) / (2 * ε₁ ^ 2))
  let t_clamp : ℝ → ℝ := fun t => χ_t t * t
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_t :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const (2 * ε₁ ^ 2)))
  have ht_clamp_smooth : ContDiff ℝ (⊤ : ℕ∞) t_clamp := hχ_smooth.mul contDiff_id
  have ht_clamp_eq_id : ∀ t ∈ Set.Icc (-ε₁) ε₁, t_clamp t = t := by
    intro t ht
    have hsq : t ^ 2 ≤ ε₁ ^ 2 := by nlinarith [ht.1, ht.2]
    have hq : (t ^ 2 - ε₁ ^ 2) / (2 * ε₁ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    dsimp [t_clamp, χ_t]
    rw [Real.smoothTransition.zero_of_nonpos hq]
    ring
  have ht_clamp_in : ∀ t : ℝ, t_clamp t ∈ Set.Ioo (-ε₁') ε₁' := by
    intro t
    by_cases hsq : 3 * ε₁ ^ 2 ≤ t ^ 2
    · have hq : 1 ≤ (t ^ 2 - ε₁ ^ 2) / (2 * ε₁ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h0 : t_clamp t = 0 := by
        dsimp [t_clamp, χ_t]
        rw [Real.smoothTransition.one_of_one_le hq]
        ring
      rw [h0]
      exact ⟨by linarith, hε₁'_pos⟩
    · have hsq_lt : t ^ 2 < 3 * ε₁ ^ 2 := not_le.mp hsq
      have hχ_nonneg : 0 ≤ χ_t t := by
        dsimp [χ_t]
        linarith [Real.smoothTransition.le_one ((t ^ 2 - ε₁ ^ 2) / (2 * ε₁ ^ 2))]
      have hχ_le_one : χ_t t ≤ 1 := by
        dsimp [χ_t]
        linarith [Real.smoothTransition.nonneg ((t ^ 2 - ε₁ ^ 2) / (2 * ε₁ ^ 2))]
      have hχ_sq_le : (χ_t t) ^ 2 ≤ 1 := by nlinarith
      have htc_sq : (t_clamp t) ^ 2 < ε₁' ^ 2 := by
        have h1 : (t_clamp t) ^ 2 ≤ t ^ 2 := by
          dsimp [t_clamp]
          calc (χ_t t * t) ^ 2 = (χ_t t) ^ 2 * t ^ 2 := by ring
            _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hχ_sq_le (sq_nonneg t)
            _ = t ^ 2 := one_mul _
        have h2 : 3 * ε₁ ^ 2 < ε₁' ^ 2 := by rw [hε₁'_eq]; nlinarith [hε₁_pos]
        linarith
      constructor
      · by_contra hle; nlinarith [htc_sq, hε₁'_pos]
      · by_contra hge; nlinarith [htc_sq, hε₁'_pos]
  let σ : ℝ × ℝ → ℝ := fun p => σ_raw (t_clamp p.1, p.2)
  have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have hin : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (t_clamp q.1, q.2)) p :=
      (ht_clamp_smooth.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd
    exact (hσ_raw_smooth_at (t_clamp p.1, p.2) (ht_clamp_in p.1)).comp p hin
  have hσ_per : ∀ t θ : ℝ, σ (t, θ + 2 * Real.pi) = σ (t, θ) :=
    fun t θ => hσ_raw_per (t_clamp t) θ
  have hσ_zero : ∀ θ : ℝ, σ (0, θ) = 1 := by
    intro θ
    dsimp [σ]
    rw [ht_clamp_eq_id 0 ⟨by linarith, by linarith⟩, hσ_raw_zero θ]
  have hσ_bounds : ∀ t θ : ℝ, σ (t, θ) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
    intro t θ
    exact (hσ_raw_spec (t_clamp t, θ) (Set.Ioo_subset_Icc_self (ht_clamp_in t))).1
  let y_tilde : ℝ × ℝ → R3 × ℝ := fun p => σ p • H (t_clamp p.1 * σ p, p.2)
  have hy_smooth : ContDiff ℝ (⊤ : ℕ∞) y_tilde :=
    hσ_smooth.smul (hH_smooth.comp
      ((((ht_clamp_smooth.comp contDiff_fst).mul hσ_smooth)).prodMk contDiff_snd))
  have hy_per : ∀ t θ : ℝ, y_tilde (t, θ + 2 * Real.pi) = y_tilde (t, θ) := by
    intro t θ; dsimp only [y_tilde]; rw [hσ_per t θ, hH_per (t_clamp t * σ (t, θ)) θ]
  have hy_zero : ∀ θ : ℝ,
      y_tilde (0, θ) = (1 / Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) • (K.curve θ, 1) := by
    intro θ
    dsimp only [y_tilde]
    rw [hσ_zero θ, ht_clamp_eq_id 0 ⟨by linarith, by linarith⟩, zero_mul, one_smul, hH_zero θ]
  have hy_unit : ∀ t θ : ℝ, normSq4 (y_tilde (t, θ)) = 1 ∧ 0 < (y_tilde (t, θ)).2 := by
    intro t θ
    have htc_icc : t_clamp t ∈ Set.Icc (-ε₁') ε₁' := Set.Ioo_subset_Icc_self (ht_clamp_in t)
    have hspec := hσ_raw_spec (t_clamp t, θ) htc_icc
    constructor
    · dsimp only [y_tilde]
      rw [h_normSq4_smul]
      exact hspec.2
    · change 0 < σ (t, θ) * (H (t_clamp t * σ (t, θ), θ)).2
      have hσ_pos : 0 < σ (t, θ) := by linarith [(hσ_bounds t θ).1]
      have hH_pos : 0 < (H (t_clamp t * σ (t, θ), θ)).2 :=
        hH_snd_pos_box (σ (t, θ)) (Set.Ioo_subset_Icc_self (hσ_bounds t θ)) (t_clamp t) htc_icc θ
      exact mul_pos hσ_pos hH_pos
  have hy_eq : ∀ t ∈ Set.Ioo (-ε₁) ε₁, ∀ θ : ℝ,
      h (((t * σ (t, θ)) / Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) • (K.curve θ, 1)) =
        t • y_tilde (t, θ) := by
    intro t ht θ
    have htc : t_clamp t = t := ht_clamp_eq_id t (Set.Ioo_subset_Icc_self ht)
    change h (((t * σ (t, θ)) / W θ) • (K.curve θ, 1)) = t • y_tilde (t, θ)
    rw [hv_ray_eq (t * σ (t, θ)) θ, hH_eq (t * σ (t, θ)) θ, mul_smul]
    dsimp only [y_tilde]
    rw [htc]
  have h_ray_mono_final : ∀ θ : ℝ, StrictMonoOn
      (fun s : ℝ => normSq4 (h ((s / Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) • (K.curve θ, 1))))
      (Set.Icc 0 lam₀) := by
    intro θ
    have hfn : (fun s : ℝ => normSq4 (h ((s / Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) • (K.curve θ, 1)))) =
        (fun s : ℝ => normSq4 (h (s • v θ))) := by
      funext s
      change normSq4 (h ((s / W θ) • (K.curve θ, 1))) = normSq4 (h (s • v θ))
      rw [hv_ray_eq s θ]
    rw [hfn]
    exact h_ray_mono θ
  exact ⟨lam₀, ε₁, σ, y_tilde, hlam₀_pos, hlam₀_lt, hε₁_pos, hε₁_lt,
    hσ_smooth, hσ_per, hσ_zero, hσ_bounds, hy_smooth, hy_per, hy_zero, hy_unit,
    hy_eq, h_ray_mono_final⟩


theorem star_disk_mobius_slice_of_truncated_cone (g : ℝ × ℝ → R3 × ℝ) (R : ℝ → ℝ) (ε : ℝ) (K_eps : Knot)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g (openDisk2 3))
    (hg_inj : Set.InjOn g (openDisk2 3))
    (hg_imm : ∀ z ∈ openDisk2 3, DifferentiableAt ℝ g z ∧ Function.Injective (fderiv ℝ g z))
    (hR_smooth : ContDiff ℝ (⊤ : ℕ∞) R)
    (hR_per : ∀ θ : ℝ, R (θ + 2 * Real.pi) = R θ)
    (hR_bounds : ∀ θ : ℝ, R θ ∈ Set.Ioo (5 / 2 : ℝ) 3)
    (hε_pos : 0 < ε)
    (h_in : ∀ z : ℝ × ℝ, polarRadius z < R (polarAngle z) → ε ^ 2 < normSq4 (g z))
    (h_bdry_norm : ∀ θ : ℝ,
      normSq4 (g (R θ * Real.cos θ, R θ * Real.sin θ)) = ε ^ 2 ∧
      0 < (g (R θ * Real.cos θ, R θ * Real.sin θ)).2)
    (h_bdry_knot : ∀ θ : ℝ,
      (mobiusUpper ((1 / ε) • g (R θ * Real.cos θ, R θ * Real.sin θ))).1 = K_eps.curve θ) :
    K_eps.SmoothlySlice :=
by
  
  
  
  let U_mob : Set (R3 × ℝ) := {y | 0 < ‖y.1‖ ^ 2 + (y.2 + 1) ^ 2}
  have hU_mob_open : IsOpen U_mob :=
    isOpen_lt continuous_const
      ((continuous_fst.norm.pow 2).add ((continuous_snd.add continuous_const).pow 2))
  have h_fst_norm_sq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 × ℝ => ‖y.1‖ ^ 2) := by
    have h_eq : (fun y : R3 × ℝ => ‖y.1‖ ^ 2) = (fun y : R3 × ℝ => inner ℝ y.1 y.1) := by
      ext y
      exact (real_inner_self_eq_norm_sq y.1).symm
    rw [h_eq]
    exact contDiff_fst.inner ℝ contDiff_fst
  have hM_smooth : ContDiffOn ℝ (⊤ : ℕ∞) mobiusUpper U_mob := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : R3 × ℝ =>
        ((2 / (‖y.1‖ ^ 2 + (y.2 + 1) ^ 2)) • y.1,
         (‖y.1‖ ^ 2 + y.2 ^ 2 - 1) / (‖y.1‖ ^ 2 + (y.2 + 1) ^ 2))) U_mob
    have hD_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 × ℝ => ‖y.1‖ ^ 2 + (y.2 + 1) ^ 2) :=
      h_fst_norm_sq_smooth.add ((contDiff_snd.add contDiff_const).pow 2)
    have hN_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 × ℝ => ‖y.1‖ ^ 2 + y.2 ^ 2 - 1) :=
      (h_fst_norm_sq_smooth.add (contDiff_snd.pow 2)).sub contDiff_const
    have hD_ne : ∀ y ∈ U_mob, ‖y.1‖ ^ 2 + (y.2 + 1) ^ 2 ≠ 0 := fun y hy => ne_of_gt hy
    exact ((contDiffOn_const.div hD_smooth.contDiffOn hD_ne).smul contDiffOn_fst).prodMk
      (hN_smooth.contDiffOn.div hD_smooth.contDiffOn hD_ne)
  let mobiusInv : R3 × ℝ → R3 × ℝ := fun q =>
    ((2 / (‖q.1‖ ^ 2 + (1 - q.2) ^ 2)) • q.1,
     (1 - ‖q.1‖ ^ 2 - q.2 ^ 2) / (‖q.1‖ ^ 2 + (1 - q.2) ^ 2))
  let V_mob : Set (R3 × ℝ) := {q | 0 < ‖q.1‖ ^ 2 + (1 - q.2) ^ 2}
  have hV_mob_open : IsOpen V_mob :=
    isOpen_lt continuous_const
      ((continuous_fst.norm.pow 2).add ((continuous_const.sub continuous_snd).pow 2))
  have hMinv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) mobiusInv V_mob := by
    have hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q : R3 × ℝ => ‖q.1‖ ^ 2 + (1 - q.2) ^ 2) :=
      h_fst_norm_sq_smooth.add ((contDiff_const.sub contDiff_snd).pow 2)
    have hNum_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q : R3 × ℝ => 1 - ‖q.1‖ ^ 2 - q.2 ^ 2) :=
      (contDiff_const.sub h_fst_norm_sq_smooth).sub (contDiff_snd.pow 2)
    have hE_ne : ∀ q ∈ V_mob, ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 ≠ 0 := fun q hq => ne_of_gt hq
    exact ((contDiffOn_const.div hE_smooth.contDiffOn hE_ne).smul contDiffOn_fst).prodMk
      (hNum_smooth.contDiffOn.div hE_smooth.contDiffOn hE_ne)
  have hM_left_inv : ∀ y ∈ U_mob, mobiusUpper y ∈ V_mob ∧ mobiusInv (mobiusUpper y) = y := by
    intro y hy
    have hy_pos : 0 < ‖y.1‖ ^ 2 + (y.2 + 1) ^ 2 := hy
    set s := ‖y.1‖ ^ 2
    set τ := y.2
    set D := s + (τ + 1) ^ 2
    have hD_pos : 0 < D := hy_pos
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hD_def : D = s + (τ + 1) ^ 2 := rfl
    have hq1_norm : ‖(mobiusUpper y).1‖ ^ 2 = (2 / D) ^ 2 * s := by
      change ‖(2 / D) • y.1‖ ^ 2 = (2 / D) ^ 2 * s
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hq2_eq : (mobiusUpper y).2 = (s + τ ^ 2 - 1) / D := rfl
    have hE_eq : ‖(mobiusUpper y).1‖ ^ 2 + (1 - (mobiusUpper y).2) ^ 2 = 4 / D := by
      rw [hq1_norm, hq2_eq]
      field_simp [hD_ne]
      rw [hD_def]
      ring
    have hnum2_eq : 1 - ‖(mobiusUpper y).1‖ ^ 2 - (mobiusUpper y).2 ^ 2 = 4 * τ / D := by
      rw [hq1_norm, hq2_eq]
      field_simp [hD_ne]
      rw [hD_def]
      ring
    refine ⟨?_, ?_⟩
    · change 0 < ‖(mobiusUpper y).1‖ ^ 2 + (1 - (mobiusUpper y).2) ^ 2
      rw [hE_eq]
      exact div_pos (by norm_num) hD_pos
    · refine Prod.ext ?_ ?_
      · change (2 / (‖(mobiusUpper y).1‖ ^ 2 + (1 - (mobiusUpper y).2) ^ 2)) • ((2 / D) • y.1) = y.1
        rw [hE_eq, smul_smul]
        have hc1 : (2 / (4 / D)) * (2 / D) = 1 := by
          field_simp [hD_ne]
          ring
        rw [hc1, one_smul]
      · change (1 - ‖(mobiusUpper y).1‖ ^ 2 - (mobiusUpper y).2 ^ 2) /
            (‖(mobiusUpper y).1‖ ^ 2 + (1 - (mobiusUpper y).2) ^ 2) = τ
        rw [hnum2_eq, hE_eq]
        field_simp [hD_ne]
  have hM_inj : Set.InjOn mobiusUpper U_mob := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 := (hM_left_inv y₁ hy₁).2
    have h2 := (hM_left_inv y₂ hy₂).2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hM_imm : ∀ y ∈ U_mob,
      DifferentiableAt ℝ mobiusUpper y ∧ Function.Injective (fderiv ℝ mobiusUpper y) := by
    intro y hy
    have hM_diff : DifferentiableAt ℝ mobiusUpper y :=
      (hM_smooth.contDiffAt (hU_mob_open.mem_nhds hy)).differentiableAt (by simp)
    refine ⟨hM_diff, ?_⟩
    have hy_V : mobiusUpper y ∈ V_mob := (hM_left_inv y hy).1
    have hMinv_diff : DifferentiableAt ℝ mobiusInv (mobiusUpper y) :=
      (hMinv_smooth.contDiffAt (hV_mob_open.mem_nhds hy_V)).differentiableAt (by simp)
    have hev : (mobiusInv ∘ mobiusUpper) =ᶠ[nhds y] (id : R3 × ℝ → R3 × ℝ) := by
      filter_upwards [hU_mob_open.mem_nhds hy] with z hz using (hM_left_inv z hz).2
    have hcomp : (fderiv ℝ mobiusInv (mobiusUpper y)).comp (fderiv ℝ mobiusUpper y) =
        ContinuousLinearMap.id ℝ (R3 × ℝ) := by
      rw [← fderiv_comp y hMinv_diff hM_diff, Filter.EventuallyEq.fderiv_eq hev,
          (hasFDerivAt_id y).fderiv]
    intro v₁ v₂ hv
    have h_app := congrArg (fun w => fderiv ℝ mobiusInv (mobiusUpper y) w) hv
    have h1 := ContinuousLinearMap.ext_iff.mp hcomp v₁
    have h2 := ContinuousLinearMap.ext_iff.mp hcomp v₂
    simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h_app.trans h2)
  have hM_half : ∀ y ∈ U_mob,
      (1 ≤ normSq4 y → 0 ≤ (mobiusUpper y).2) ∧ ((mobiusUpper y).2 = 0 ↔ normSq4 y = 1) := by
    intro y hy
    have hD_pos : 0 < ‖y.1‖ ^ 2 + (y.2 + 1) ^ 2 := hy
    have hD_ne : ‖y.1‖ ^ 2 + (y.2 + 1) ^ 2 ≠ 0 := ne_of_gt hD_pos
    have hsnd : (mobiusUpper y).2 = (normSq4 y - 1) / (‖y.1‖ ^ 2 + (y.2 + 1) ^ 2) := rfl
    rw [hsnd]
    refine ⟨fun hge => div_nonneg (by linarith) (le_of_lt hD_pos), ?_⟩
    rw [div_eq_zero_iff]
    constructor
    · rintro (hnum | hden)
      · linarith
      · exact False.elim (hD_ne hden)
    · intro h1
      left
      linarith

  
  
  
  have h_polar_cos_sin : ∀ z : ℝ × ℝ,
      (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z
    rcases eq_or_ne z (0, 0) with rfl | hz
    · simp [polarRadius]
    have hr_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact hz (Prod.ext h1 h2)
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hr_sq
    unfold polarAngle
    split_ifs with hxpos hypos hxneg
    · rw [Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
        have hx_ne : z.1 ≠ 0 := ne_of_gt hxpos
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.1 ^ 2 := by field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hxpos)]
        rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hxpos]
    · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
        have hy_ne : z.2 ≠ 0 := ne_of_gt hypos
        have h_inside : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 := by
          field_simp; ring
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hypos)]
        rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hypos]
    · rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
      have hx_neg_pos : 0 < -z.1 := neg_pos.mpr hxneg
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
        have hx_ne : z.1 ≠ 0 := ne_of_lt hxneg
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / (-z.1) ^ 2 := by field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hx_neg_pos)]
        rfl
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
  have h_polarAngle_smul : ∀ (c : ℝ) (z : ℝ × ℝ), 0 < c → polarAngle (c • z) = polarAngle z := by
    intro c z hc
    have hc_neg : c * z.1 < 0 ↔ z.1 < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    unfold polarAngle
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_pos_iff_of_pos_left hc, hc_neg, mul_div_mul_left _ _ (ne_of_gt hc)]
  have h_polarRadius_smul : ∀ (c : ℝ) (z : ℝ × ℝ),
      0 ≤ c → polarRadius (c • z) = c * polarRadius z := by
    intro c z hc
    unfold polarRadius
    have h_sq : (c • z).1 ^ 2 + (c • z).2 ^ 2 = c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h_sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have h_per_int : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + k * (2 * Real.pi)) = f θ := by
    intro α f hf θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h_eq : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h_eq, hf, ih]
    | pred n ih =>
      rw [Int.cast_neg, Int.cast_natCast] at ih
      have h_step : (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          θ + -(n : ℝ) * (2 * Real.pi) := by
        push_cast; ring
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
  have hR_unit_eval : ∀ θ : ℝ, R (polarAngle (Real.cos θ, Real.sin θ)) = R θ := by
    intro θ
    set p_u : ℝ × ℝ := (Real.cos θ, Real.sin θ)
    have hrad : polarRadius p_u = 1 := by
      unfold polarRadius
      dsimp [p_u]
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
    have hp := h_polar_cos_sin p_u
    rw [hrad, one_mul, one_mul] at hp
    have hcos : Real.cos (polarAngle p_u) = Real.cos θ := (Prod.ext_iff.mp hp).1
    have hsin : Real.sin (polarAngle p_u) = Real.sin θ := (Prod.ext_iff.mp hp).2
    obtain ⟨k, hk⟩ := h_cos_sin_period (polarAngle p_u) θ hcos hsin
    rw [hk]
    exact h_per_int R hR_per θ k
  have hR_polar_smooth : ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => R (polarAngle z)) z₀ := by
    intro z₀ hz₀
    by_cases hxpos : 0 < z₀.1
    · have h_nhds : {z : ℝ × ℝ | 0 < z.1} ∈ nhds z₀ :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hxpos
      have h_eq : (fun z => R (polarAngle z)) =ᶠ[nhds z₀]
          (fun z : ℝ × ℝ => R (Real.arctan (z.2 / z.1))) := by
        filter_upwards [h_nhds] with z hz
        simp only [polarAngle, hz, ↓reduceIte]
      refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
      exact hR_smooth.contDiffAt.comp z₀
        ((contDiffAt_snd.div contDiffAt_fst (ne_of_gt hxpos)).arctan)
    · by_cases hypos : 0 < z₀.2
      · have h_nhds : {z : ℝ × ℝ | 0 < z.2} ∈ nhds z₀ :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds hypos
        have h_eq : (fun z => R (polarAngle z)) =ᶠ[nhds z₀]
            (fun z : ℝ × ℝ => R (Real.pi / 2 - Real.arctan (z.1 / z.2))) := by
          filter_upwards [h_nhds] with z hz
          dsimp [polarAngle]
          split_ifs with hx
          · have hq : 0 < z.1 / z.2 := div_pos hx hz
            have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
            rw [← hinv, Real.arctan_inv_of_pos hq]
          · rfl
        refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
        exact hR_smooth.contDiffAt.comp z₀
          (contDiffAt_const.sub ((contDiffAt_fst.div contDiffAt_snd (ne_of_gt hypos)).arctan))
      · by_cases hxneg : z₀.1 < 0
        · have h_nhds : {z : ℝ × ℝ | z.1 < 0} ∈ nhds z₀ :=
            (isOpen_lt continuous_fst continuous_const).mem_nhds hxneg
          have h_eq : (fun z => R (polarAngle z)) =ᶠ[nhds z₀]
              (fun z : ℝ × ℝ => R (Real.pi + Real.arctan (z.2 / z.1))) := by
            filter_upwards [h_nhds] with z hz
            have hnotpos : ¬ (0 < z.1) := not_lt.mpr (le_of_lt hz)
            by_cases hy : 0 < z.2
            · simp only [polarAngle, hnotpos, hy, ↓reduceIte]
              have hq : z.1 / z.2 < 0 := div_neg_of_neg_of_pos hz hy
              have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
              have harc := Real.arctan_inv_of_neg hq
              rw [hinv] at harc
              have h_ang : Real.pi / 2 - Real.arctan (z.1 / z.2) =
                  Real.pi + Real.arctan (z.2 / z.1) := by linarith
              rw [h_ang]
            · simp only [polarAngle, hnotpos, hy, hz, ↓reduceIte]
          refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
          exact hR_smooth.contDiffAt.comp z₀
            (contDiffAt_const.add ((contDiffAt_snd.div contDiffAt_fst (ne_of_lt hxneg)).arctan))
        · have hyneg : z₀.2 < 0 := by
            have hx0 : z₀.1 = 0 := le_antisymm (not_lt.mp hxpos) (not_lt.mp hxneg)
            rcases lt_or_eq_of_le (not_lt.mp hypos) with hlt | hy0
            · exact hlt
            · exfalso; exact hz₀ (Prod.ext hx0 hy0)
          have h_nhds : {z : ℝ × ℝ | z.2 < 0} ∈ nhds z₀ :=
            (isOpen_lt continuous_snd continuous_const).mem_nhds hyneg
          have h_eq : (fun z => R (polarAngle z)) =ᶠ[nhds z₀]
              (fun z : ℝ × ℝ => R (-(Real.pi / 2) - Real.arctan (z.1 / z.2))) := by
            filter_upwards [h_nhds] with z hz
            have hnothy : ¬ (0 < z.2) := not_lt.mpr (le_of_lt hz)
            by_cases hx : 0 < z.1
            · simp only [polarAngle, hx, ↓reduceIte]
              have hq : z.1 / z.2 < 0 := div_neg_of_pos_of_neg hx hz
              have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
              have harc := Real.arctan_inv_of_neg hq
              rw [hinv] at harc
              rw [harc]
            · by_cases hxn : z.1 < 0
              · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
                have hq : 0 < z.1 / z.2 := div_pos_of_neg_of_neg hxn hz
                have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
                have harc := Real.arctan_inv_of_pos hq
                rw [hinv] at harc
                have h_ang : Real.pi + Real.arctan (z.2 / z.1) =
                    (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + 2 * Real.pi := by linarith
                rw [h_ang, hR_per]
              · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
          refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
          exact hR_smooth.contDiffAt.comp z₀
            (contDiffAt_const.sub ((contDiffAt_fst.div contDiffAt_snd (ne_of_lt hyneg)).arctan))

  let β : ℝ → ℝ := fun u => Real.smoothTransition ((u - 1 / 4) / (1 / 4))
  let starScale : ℝ × ℝ → ℝ := fun ζ => 2 + β (ζ.1 ^ 2 + ζ.2 ^ 2) * (R (polarAngle ζ) - 2)
  let Θ : ℝ × ℝ → ℝ × ℝ := fun ζ => starScale ζ • ζ
  let F_rad : ℝ × ℝ → ℝ := fun p => p.1 * (2 + β (p.1 ^ 2) * (R p.2 - 2))

  have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (1 / 4))
  have hβ_nonneg : ∀ u : ℝ, 0 ≤ β u := fun _ => Real.smoothTransition.nonneg _
  have hβ_le_one : ∀ u : ℝ, β u ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have hβ_one : β 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hβ_mono : Monotone β := by
    intro a b hab
    exact Real.smoothTransition.monotone (by linarith)

  have hΘ_eq_inner : ∀ ζ : ℝ × ℝ, ζ.1 ^ 2 + ζ.2 ^ 2 < 1 / 4 → Θ ζ = (2 : ℝ) • ζ := by
    intro ζ hlt
    have hβ0 : β (ζ.1 ^ 2 + ζ.2 ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [Θ, starScale]
    rw [hβ0, zero_mul, add_zero]

  have hΘ_smooth : ContDiff ℝ (⊤ : ℕ∞) Θ := by
    rw [contDiff_iff_contDiffAt]
    intro ζ₀
    by_cases hlt : ζ₀.1 ^ 2 + ζ₀.2 ^ 2 < 1 / 4
    · have h_nhds : {ζ : ℝ × ℝ | ζ.1 ^ 2 + ζ.2 ^ 2 < 1 / 4} ∈ nhds ζ₀ :=
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
      have hev : Θ =ᶠ[nhds ζ₀] (fun ζ : ℝ × ℝ => (2 : ℝ) • ζ) := by
        filter_upwards [h_nhds] with ζ hζ using hΘ_eq_inner ζ hζ
      have h2_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun ζ : ℝ × ℝ => (2 : ℝ) • ζ) :=
        contDiff_id.const_smul (2 : ℝ)
      exact h2_smooth.contDiffAt.congr_of_eventuallyEq hev
    · have hge : 1 / 4 ≤ ζ₀.1 ^ 2 + ζ₀.2 ^ 2 := not_lt.mp hlt
      have hζ₀_ne : ζ₀ ≠ (0, 0) := by
        intro h0
        subst h0
        norm_num at hge
      have h_sq_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : ℝ × ℝ => ζ.1 ^ 2 + ζ.2 ^ 2) ζ₀ :=
        (contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)
      have h_scale_at : ContDiffAt ℝ (⊤ : ℕ∞) starScale ζ₀ :=
        contDiffAt_const.add
          ((hβ_smooth.contDiffAt.comp ζ₀ h_sq_at).mul
            ((hR_polar_smooth ζ₀ hζ₀_ne).sub contDiffAt_const))
      exact h_scale_at.smul contDiffAt_id

  have h_scale_bounds : ∀ ζ : ℝ × ℝ, 2 ≤ starScale ζ ∧ starScale ζ ≤ R (polarAngle ζ) := by
    intro ζ
    have hR_gt : 2 < R (polarAngle ζ) := by linarith [(hR_bounds (polarAngle ζ)).1]
    have h0 : 0 ≤ β (ζ.1 ^ 2 + ζ.2 ^ 2) := hβ_nonneg _
    have h1 : β (ζ.1 ^ 2 + ζ.2 ^ 2) ≤ 1 := hβ_le_one _
    dsimp only [starScale]
    exact ⟨by nlinarith, by nlinarith⟩

  have hFrad_mono : ∀ (θ r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → F_rad (r₁, θ) < F_rad (r₂, θ) := by
    intro θ r₁ r₂ hr₁ hlt
    have hR_gt : 0 < R θ - 2 := by linarith [(hR_bounds θ).1]
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
    have hβ_le : β (r₁ ^ 2) ≤ β (r₂ ^ 2) := hβ_mono hsq
    have hs1_le_s2 : 2 + β (r₁ ^ 2) * (R θ - 2) ≤ 2 + β (r₂ ^ 2) * (R θ - 2) := by nlinarith
    have hs2_pos : 0 < 2 + β (r₂ ^ 2) * (R θ - 2) := by nlinarith [hβ_nonneg (r₂ ^ 2)]
    dsimp only [F_rad]
    nlinarith

  have hΘ_polar : ∀ ζ : ℝ × ℝ,
      polarAngle (Θ ζ) = polarAngle ζ ∧
      polarRadius (Θ ζ) = F_rad (polarRadius ζ, polarAngle ζ) := by
    intro ζ
    have hc_pos : 0 < starScale ζ := by linarith [(h_scale_bounds ζ).1]
    refine ⟨h_polarAngle_smul (starScale ζ) ζ hc_pos, ?_⟩
    rw [h_polarRadius_smul (starScale ζ) ζ (le_of_lt hc_pos)]
    have hsq : (polarRadius ζ) ^ 2 = ζ.1 ^ 2 + ζ.2 ^ 2 :=
      Real.sq_sqrt (by positivity : 0 ≤ ζ.1 ^ 2 + ζ.2 ^ 2)
    dsimp only [F_rad, starScale]
    rw [hsq]
    ring

  have hΘ_inj : Function.Injective Θ := by
    intro ζ₁ ζ₂ heq
    have hang : polarAngle ζ₁ = polarAngle ζ₂ := by
      rw [← (hΘ_polar ζ₁).1, ← (hΘ_polar ζ₂).1, heq]
    have hrad_eq : F_rad (polarRadius ζ₁, polarAngle ζ₂) =
        F_rad (polarRadius ζ₂, polarAngle ζ₂) := by
      have h := congrArg polarRadius heq
      rw [(hΘ_polar ζ₁).2, (hΘ_polar ζ₂).2, hang] at h
      exact h
    have hr₁_nn : 0 ≤ polarRadius ζ₁ := Real.sqrt_nonneg _
    have hr₂_nn : 0 ≤ polarRadius ζ₂ := Real.sqrt_nonneg _
    have hrad : polarRadius ζ₁ = polarRadius ζ₂ := by
      rcases lt_trichotomy (polarRadius ζ₁) (polarRadius ζ₂) with hlt | h | hgt
      · exfalso; exact ne_of_lt (hFrad_mono _ _ _ hr₁_nn hlt) hrad_eq
      · exact h
      · exfalso; exact ne_of_gt (hFrad_mono _ _ _ hr₂_nn hgt) hrad_eq
    rw [← h_polar_cos_sin ζ₁, ← h_polar_cos_sin ζ₂, hrad, hang]

  let Φ_pol : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
  let Ψ_rad : ℝ × ℝ → ℝ × ℝ := fun q => (F_rad q, q.2)
  have hΦ_pol_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_pol :=
    (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
  have hΨ_rad_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ_rad := by
    have hFrad_smooth : ContDiff ℝ (⊤ : ℕ∞) F_rad :=
      contDiff_fst.mul
        (contDiff_const.add
          ((hβ_smooth.comp (contDiff_fst.pow 2)).mul
            ((hR_smooth.comp contDiff_snd).sub contDiff_const)))
    exact hFrad_smooth.prodMk contDiff_snd
  have hΦ_pol_bij : ∀ (r_s θ_s : ℝ), 0 < r_s →
      Function.Bijective (fderiv ℝ Φ_pol (r_s, θ_s)) := by
    intro r_s θ_s hr_s
    have hfst_at : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r_s, θ_s) :=
      hasFDerivAt_fst
    have hsnd_at : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r_s, θ_s) :=
      hasFDerivAt_snd
    have hΦ_apply : ∀ w : ℝ × ℝ,
        fderiv ℝ Φ_pol (r_s, θ_s) w =
          (w.1 * Real.cos θ_s - r_s * Real.sin θ_s * w.2,
           w.1 * Real.sin θ_s + r_s * Real.cos θ_s * w.2) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
          ((Real.cos θ_s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r_s * (-Real.sin θ_s)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r_s, θ_s) := by
        have hc : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.2)
            ((-Real.sin θ_s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r_s, θ_s) := by
          exact (Real.hasDerivAt_cos θ_s).comp_hasFDerivAt (r_s, θ_s) hsnd_at
        exact (hfst_at.mul hc).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
          ((Real.sin θ_s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (r_s * Real.cos θ_s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r_s, θ_s) := by
        have hs : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2)
            ((Real.cos θ_s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r_s, θ_s) := by
          exact (Real.hasDerivAt_sin θ_s).comp_hasFDerivAt (r_s, θ_s) hsnd_at
        exact (hfst_at.mul hs).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
      intro w
      rw [(h1.prodMk h2).fderiv]
      ext <;> simp <;> ring
    let inv_pol : ℝ × ℝ → ℝ × ℝ := fun v =>
      (v.1 * Real.cos θ_s + v.2 * Real.sin θ_s,
       (-v.1 * Real.sin θ_s + v.2 * Real.cos θ_s) / r_s)
    have hr_ne : r_s ≠ 0 := ne_of_gt hr_s
    have hcs := Real.cos_sq_add_sin_sq θ_s
    have h_left : ∀ w : ℝ × ℝ, inv_pol (fderiv ℝ Φ_pol (r_s, θ_s) w) = w := by
      intro w
      rw [hΦ_apply]
      ext <;> dsimp [inv_pol]
      · linear_combination w.1 * hcs
      · field_simp [hr_ne]; linear_combination r_s * w.2 * hcs
    have h_right : ∀ v : ℝ × ℝ, fderiv ℝ Φ_pol (r_s, θ_s) (inv_pol v) = v := by
      intro v
      rw [hΦ_apply]
      ext <;> dsimp [inv_pol]
      · field_simp [hr_ne]; linear_combination v.1 * hcs
      · field_simp [hr_ne]; linear_combination v.2 * hcs
    exact ⟨fun w₁ w₂ hw => (h_left w₁).symm.trans ((congrArg inv_pol hw).trans (h_left w₂)),
           fun v => ⟨inv_pol v, h_right v⟩⟩

  have hΘ_imm : ∀ ζ : ℝ × ℝ, Function.Injective (fderiv ℝ Θ ζ) := by
    intro ζ
    by_cases hlt : ζ.1 ^ 2 + ζ.2 ^ 2 < 1 / 4
    · have h_nhds : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 4} ∈ nhds ζ :=
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
      have hev : Θ =ᶠ[nhds ζ] (fun w : ℝ × ℝ => (2 : ℝ) • w) := by
        filter_upwards [h_nhds] with w hw using hΘ_eq_inner w hw
      have h2_fderiv : HasFDerivAt (fun w : ℝ × ℝ => (2 : ℝ) • w)
          ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) ζ :=
        (hasFDerivAt_id ζ).const_smul (2 : ℝ)
      rw [Filter.EventuallyEq.fderiv_eq hev, h2_fderiv.fderiv]
      intro v₁ v₂ hv
      simp only [smul_apply, ContinuousLinearMap.id_apply] at hv
      exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hv
    · have hge : 1 / 4 ≤ ζ.1 ^ 2 + ζ.2 ^ 2 := not_lt.mp hlt
      let r₀ := polarRadius ζ
      let θ₀ := polarAngle ζ
      have hr₀_ge : 1 / 2 ≤ r₀ :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      have hr₀_pos : 0 < r₀ := by linarith
      have hΦ_pt : Φ_pol (r₀, θ₀) = ζ := h_polar_cos_sin ζ
      have h_comp_ev : (Θ ∘ Φ_pol) =ᶠ[nhds (r₀, θ₀)] (Φ_pol ∘ Ψ_rad) := by
        have h_open : {q : ℝ × ℝ | 0 < q.1} ∈ nhds (r₀, θ₀) :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds hr₀_pos
        filter_upwards [h_open] with q hq
        change Θ (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
          (F_rad q * Real.cos q.2, F_rad q * Real.sin q.2)
        have hq_smul : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
            q.1 • (Real.cos q.2, Real.sin q.2) := rfl
        have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
          linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
        have hang : polarAngle (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
            polarAngle (Real.cos q.2, Real.sin q.2) := by
          rw [hq_smul]
          exact h_polarAngle_smul q.1 _ hq
        have hscale : starScale (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
            2 + β (q.1 ^ 2) * (R q.2 - 2) := by
          dsimp only [starScale]
          rw [hsq, hang, hR_unit_eval q.2]
        dsimp only [Θ, F_rad]
        rw [hscale]
        ext <;> dsimp <;> ring
      have h_fderiv_eq :
          (fderiv ℝ Θ ζ).comp (fderiv ℝ Φ_pol (r₀, θ₀)) =
          (fderiv ℝ Φ_pol (F_rad (r₀, θ₀), θ₀)).comp (fderiv ℝ Ψ_rad (r₀, θ₀)) := by
        have h_lhs : fderiv ℝ (Θ ∘ Φ_pol) (r₀, θ₀) =
            (fderiv ℝ Θ ζ).comp (fderiv ℝ Φ_pol (r₀, θ₀)) := by
          rw [← hΦ_pt]
          exact fderiv_comp (r₀, θ₀) (hΘ_smooth.differentiable (by simp) _)
            (hΦ_pol_smooth.differentiable (by simp) _)
        have h_rhs : fderiv ℝ (Φ_pol ∘ Ψ_rad) (r₀, θ₀) =
            (fderiv ℝ Φ_pol (F_rad (r₀, θ₀), θ₀)).comp (fderiv ℝ Ψ_rad (r₀, θ₀)) :=
          fderiv_comp (r₀, θ₀) (hΦ_pol_smooth.differentiable (by simp) _)
            (hΨ_rad_smooth.differentiable (by simp) _)
        rw [← h_lhs, ← h_rhs]
        exact Filter.EventuallyEq.fderiv_eq h_comp_ev
      have hFrad_pos : 0 < F_rad (r₀, θ₀) := by
        dsimp only [F_rad]
        have hR_gt : 0 < R θ₀ - 2 := by linarith [(hR_bounds θ₀).1]
        have h_in_pos : 0 < 2 + β (r₀ ^ 2) * (R θ₀ - 2) := by
          nlinarith [hβ_nonneg (r₀ ^ 2), hR_gt]
        exact mul_pos hr₀_pos h_in_pos
      have hΦ_surj : Function.Surjective (fderiv ℝ Φ_pol (r₀, θ₀)) :=
        (hΦ_pol_bij r₀ θ₀ hr₀_pos).2
      have hΦ_out_inj : Function.Injective (fderiv ℝ Φ_pol (F_rad (r₀, θ₀), θ₀)) :=
        (hΦ_pol_bij (F_rad (r₀, θ₀)) θ₀ hFrad_pos).1
      have hΨ_inj : Function.Injective (fderiv ℝ Ψ_rad (r₀, θ₀)) := by
        intro w₁ w₂ hw
        have h_sub : fderiv ℝ Ψ_rad (r₀, θ₀) (w₁ - w₂) = 0 := by
          rw [map_sub, hw, sub_self]
        set u := w₁ - w₂
        have hΨ_diff : DifferentiableAt ℝ Ψ_rad (r₀, θ₀) :=
          hΨ_rad_smooth.differentiable (by simp) (r₀, θ₀)
        have hsnd_u : (fderiv ℝ Ψ_rad (r₀, θ₀) u).2 = u.2 := by
          have h1 : HasFDerivAt (fun q : ℝ × ℝ => (Ψ_rad q).2)
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ Ψ_rad (r₀, θ₀))) (r₀, θ₀) :=
            hasFDerivAt_snd.comp (r₀, θ₀) hΨ_diff.hasFDerivAt
          have h2 : HasFDerivAt (fun q : ℝ × ℝ => (Ψ_rad q).2)
              (ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) :=
            hasFDerivAt_snd
          simpa using ContinuousLinearMap.ext_iff.mp (h1.unique h2) u
        rw [h_sub] at hsnd_u
        have hu2 : u.2 = 0 := hsnd_u.symm
        let g_rad : ℝ → ℝ := fun r => r * (2 + β (r ^ 2) * (R θ₀ - 2))
        have hg_via_fderiv : HasDerivAt g_rad ((fderiv ℝ Ψ_rad (r₀, θ₀) (1, 0)).1) r₀ := by
          change HasDerivAt (fun r : ℝ => (Ψ_rad (r, θ₀)).1) _ r₀
          have hin : HasDerivAt (fun r : ℝ => (r, θ₀)) (1, 0) r₀ :=
            (hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ θ₀)
          exact hasFDerivAt_fst.comp_hasDerivAt r₀ (hΨ_diff.hasFDerivAt.comp_hasDerivAt r₀ hin)
        have hg_explicit : HasDerivAt g_rad
            (1 * (2 + β (r₀ ^ 2) * (R θ₀ - 2)) +
             r₀ * ((deriv β (r₀ ^ 2) * ((2 : ℝ) * r₀ ^ (2 - 1))) * (R θ₀ - 2))) r₀ := by
          have hβ_at : HasDerivAt β (deriv β (r₀ ^ 2)) (r₀ ^ 2) :=
            (hβ_smooth.differentiable (by simp) (r₀ ^ 2)).hasDerivAt
          have hsq_at : HasDerivAt (fun r : ℝ => r ^ 2) ((2 : ℝ) * r₀ ^ (2 - 1)) r₀ :=
            hasDerivAt_pow 2 r₀
          have hβ_comp : HasDerivAt (fun r : ℝ => β (r ^ 2))
              (deriv β (r₀ ^ 2) * ((2 : ℝ) * r₀ ^ (2 - 1))) r₀ :=
            HasDerivAt.comp (h := fun r : ℝ => r ^ 2) r₀ hβ_at hsq_at
          exact (hasDerivAt_id r₀).mul ((hβ_comp.mul_const (R θ₀ - 2)).const_add 2)
        have hderiv_val := hg_via_fderiv.unique hg_explicit
        have hderiv_pos : 0 < (fderiv ℝ Ψ_rad (r₀, θ₀) (1, 0)).1 := by
          rw [hderiv_val]
          have hR_gt : 0 < R θ₀ - 2 := by linarith [(hR_bounds θ₀).1]
          have hβ'_nn : 0 ≤ deriv β (r₀ ^ 2) := hβ_mono.deriv_nonneg
          have hpow_pos : 0 ≤ (2 : ℝ) * r₀ ^ (2 - 1) := by
            norm_num
            linarith
          have ht1 : 0 ≤ β (r₀ ^ 2) * (R θ₀ - 2) :=
            mul_nonneg (hβ_nonneg (r₀ ^ 2)) (le_of_lt hR_gt)
          have ht2 : 0 ≤ r₀ * ((deriv β (r₀ ^ 2) * ((2 : ℝ) * r₀ ^ (2 - 1))) * (R θ₀ - 2)) :=
            mul_nonneg (le_of_lt hr₀_pos)
              (mul_nonneg (mul_nonneg hβ'_nn hpow_pos) (le_of_lt hR_gt))
          linarith
        have hu_smul : fderiv ℝ Ψ_rad (r₀, θ₀) u = u.1 • fderiv ℝ Ψ_rad (r₀, θ₀) (1, 0) := by
          have hu_eq : u = u.1 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [hu2]
          conv_lhs => rw [hu_eq]
          rw [map_smul]
        rw [h_sub] at hu_smul
        have hfst0 : u.1 * (fderiv ℝ Ψ_rad (r₀, θ₀) (1, 0)).1 = 0 := by
          have := congrArg Prod.fst hu_smul.symm
          simpa using this
        have hu1 : u.1 = 0 := (mul_eq_zero.mp hfst0).resolve_right (ne_of_gt hderiv_pos)
        exact sub_eq_zero.mp (Prod.ext hu1 hu2)
      intro v₁ v₂ hv
      obtain ⟨w₁, rfl⟩ := hΦ_surj v₁
      obtain ⟨w₂, rfl⟩ := hΦ_surj v₂
      have hw : fderiv ℝ Ψ_rad (r₀, θ₀) w₁ = fderiv ℝ Ψ_rad (r₀, θ₀) w₂ := by
        apply hΦ_out_inj
        have h1 := ContinuousLinearMap.ext_iff.mp h_fderiv_eq w₁
        have h2 := ContinuousLinearMap.ext_iff.mp h_fderiv_eq w₂
        simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (hv.trans h2)
      rw [hΨ_inj hw]

  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr (le_of_lt h2pi_pos)⟩
  obtain ⟨θ_max, _, hθ_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne hR_smooth.continuous.continuousOn
  let R_max : ℝ := R θ_max
  have hR_max_bounds : R_max ∈ Set.Ioo (5 / 2 : ℝ) 3 := hR_bounds θ_max
  have hR_le_max : ∀ θ : ℝ, R θ ≤ R_max := by
    intro θ
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let red : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hred_mem : red ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have hfl2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := mul_le_mul_of_nonneg_right hfl1 (le_of_lt h2pi_pos)
      have hm2 := mul_lt_mul_of_pos_right hfl2 h2pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hm1 hm2
      exact ⟨by dsimp [red]; linarith, by dsimp [red]; linarith⟩
    have h_add : θ = red + (k : ℝ) * (2 * Real.pi) := by dsimp [red]; ring
    rw [h_add, h_per_int R hR_per red k]
    exact hθ_max_ge hred_mem
  let η₁ : ℝ := (3 - R_max) / 6
  have hη₁_pos : 0 < η₁ := by dsimp [η₁]; linarith [hR_max_bounds.2]
  have hΘ_maps : ∀ ζ ∈ openDisk2 (1 + 2 * η₁), Θ ζ ∈ openDisk2 3 := by
    intro ζ hζ
    dsimp [openDisk2] at hζ ⊢
    have h_prod_lt : (1 + 2 * η₁) * R_max < 3 := by
      dsimp [η₁]
      nlinarith [hR_max_bounds.1, hR_max_bounds.2]
    have h_sc_pos : 0 ≤ starScale ζ := by linarith [(h_scale_bounds ζ).1]
    have h_sc_le : starScale ζ ≤ R_max := le_trans (h_scale_bounds ζ).2 (hR_le_max _)
    have h_sc_sq : (starScale ζ) ^ 2 ≤ R_max ^ 2 := by nlinarith
    have hΘ_sq : (Θ ζ).1 ^ 2 + (Θ ζ).2 ^ 2 = (starScale ζ) ^ 2 * (ζ.1 ^ 2 + ζ.2 ^ 2) := by
      dsimp [Θ]; ring
    rw [hΘ_sq]
    have h1 : (starScale ζ) ^ 2 * (ζ.1 ^ 2 + ζ.2 ^ 2) ≤ R_max ^ 2 * (ζ.1 ^ 2 + ζ.2 ^ 2) :=
      mul_le_mul_of_nonneg_right h_sc_sq (by positivity)
    have h2 : R_max ^ 2 * (ζ.1 ^ 2 + ζ.2 ^ 2) < R_max ^ 2 * (1 + 2 * η₁) ^ 2 :=
      mul_lt_mul_of_pos_left hζ (by nlinarith [hR_max_bounds.1])
    have h3 : R_max ^ 2 * (1 + 2 * η₁) ^ 2 < 3 ^ 2 := by
      have hp_pos : 0 < (1 + 2 * η₁) * R_max :=
        mul_pos (by linarith) (by linarith [hR_max_bounds.1])
      calc R_max ^ 2 * (1 + 2 * η₁) ^ 2
        _ = ((1 + 2 * η₁) * R_max) ^ 2 := by ring
        _ < 3 ^ 2 := by nlinarith [h_prod_lt, hp_pos]
    linarith
  have hΘ_int : ∀ ζ ∈ disk2 \ circle1, polarRadius (Θ ζ) < R (polarAngle (Θ ζ)) := by
    rintro ζ ⟨hζ_disk, hζ_not_circ⟩
    have hsq_lt : ζ.1 ^ 2 + ζ.2 ^ 2 < 1 := lt_of_le_of_ne hζ_disk hζ_not_circ
    have hr_lt : polarRadius ζ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have hr_nn : 0 ≤ polarRadius ζ := Real.sqrt_nonneg _
    rw [(hΘ_polar ζ).1, (hΘ_polar ζ).2]
    have hFrad_one : F_rad (1, polarAngle ζ) = R (polarAngle ζ) := by
      dsimp [F_rad]
      rw [one_pow, hβ_one]
      ring
    rw [← hFrad_one]
    exact hFrad_mono (polarAngle ζ) (polarRadius ζ) 1 hr_nn hr_lt
  have hΘ_bdry_mem : ∀ ζ ∈ circle1, ∃ θ : ℝ, Θ ζ = (R θ * Real.cos θ, R θ * Real.sin θ) := by
    intro ζ hζ
    dsimp [circle1] at hζ
    refine ⟨polarAngle ζ, ?_⟩
    have hrad : polarRadius ζ = 1 := by
      unfold polarRadius
      rw [hζ, Real.sqrt_one]
    have hp := h_polar_cos_sin ζ
    rw [hrad, one_mul, one_mul] at hp
    have hsc : starScale ζ = R (polarAngle ζ) := by
      dsimp [starScale]
      rw [hζ, hβ_one]
      ring
    have hz1 : ζ.1 = Real.cos (polarAngle ζ) := (Prod.ext_iff.mp hp).1.symm
    have hz2 : ζ.2 = Real.sin (polarAngle ζ) := (Prod.ext_iff.mp hp).2.symm
    ext <;> simp [Θ, hsc, hz1, hz2]
  have hΘ_bdry_eval : ∀ θ : ℝ, Θ (Real.cos θ, Real.sin θ) = (R θ * Real.cos θ, R θ * Real.sin θ) := by
    intro θ
    have hsc : starScale (Real.cos θ, Real.sin θ) = R θ := by
      dsimp [starScale]
      rw [Real.cos_sq_add_sin_sq, hβ_one, hR_unit_eval θ]
      ring
    dsimp only [Θ]
    rw [hsc]
    rfl

  
  
  
  let Y : ℝ × ℝ → R3 × ℝ := fun ζ => (1 / ε) • g (Θ ζ)
  let F : ℝ × ℝ → R3 × ℝ := fun ζ => mobiusUpper (Y ζ)
  let U_src : Set (ℝ × ℝ) := openDisk2 (1 + 2 * η₁) ∩ Y ⁻¹' U_mob

  have h_open_1 : IsOpen (openDisk2 (1 + 2 * η₁)) :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hY_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Y (openDisk2 (1 + 2 * η₁)) :=
    (hg_smooth.comp hΘ_smooth.contDiffOn hΘ_maps).const_smul (1 / ε)
  have hU_src_open : IsOpen U_src :=
    hY_smooth.continuousOn.isOpen_inter_preimage h_open_1 hU_mob_open
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F U_src :=
    hM_smooth.comp (hY_smooth.mono Set.inter_subset_left) (fun _ hz => hz.2)

  have h_normSq4_smul : ∀ (c : ℝ) (q : R3 × ℝ), normSq4 (c • q) = c ^ 2 * normSq4 q := by
    intro c q
    dsimp [normSq4]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h_disk_sub_1 : ∀ p ∈ disk2, p ∈ openDisk2 (1 + 2 * η₁) := by
    intro p hp
    dsimp [disk2] at hp
    dsimp [openDisk2]
    nlinarith [hη₁_pos]
  have hY_props : ∀ p ∈ disk2,
      Y p ∈ U_mob ∧ 1 ≤ normSq4 (Y p) ∧ (normSq4 (Y p) = 1 ↔ p ∈ circle1) := by
    intro p hp
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    by_cases hp_circ : p ∈ circle1
    · obtain ⟨θ, hΘp⟩ := hΘ_bdry_mem p hp_circ
      have hnorm : normSq4 (Y p) = 1 := by
        dsimp only [Y]
        rw [hΘp, h_normSq4_smul, (h_bdry_norm θ).1]
        field_simp [hε_ne]
      have hy2_pos : 0 < (Y p).2 := by
        dsimp only [Y]
        rw [hΘp]
        exact mul_pos (one_div_pos.mpr hε_pos) (h_bdry_norm θ).2
      have hy_mem : Y p ∈ U_mob := by
        change 0 < ‖(Y p).1‖ ^ 2 + ((Y p).2 + 1) ^ 2
        nlinarith [sq_nonneg ‖(Y p).1‖, hy2_pos]
      exact ⟨hy_mem, le_of_eq hnorm.symm, ⟨fun _ => hp_circ, fun _ => hnorm⟩⟩
    · have h_in_lt : polarRadius (Θ p) < R (polarAngle (Θ p)) := hΘ_int p ⟨hp, hp_circ⟩
      have hg_gt : ε ^ 2 < normSq4 (g (Θ p)) := h_in (Θ p) h_in_lt
      have hnorm_gt : 1 < normSq4 (Y p) := by
        dsimp only [Y]
        rw [h_normSq4_smul]
        have hpos : 0 < (1 / ε) ^ 2 := by positivity
        have hm := mul_lt_mul_of_pos_left hg_gt hpos
        have h1 : (1 / ε) ^ 2 * ε ^ 2 = 1 := by field_simp [hε_ne]
        rwa [h1] at hm
      have hy_mem : Y p ∈ U_mob := by
        change 0 < ‖(Y p).1‖ ^ 2 + ((Y p).2 + 1) ^ 2
        by_contra hle
        have h1 : ‖(Y p).1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(Y p).1‖, sq_nonneg ((Y p).2 + 1)]
        have h2 : (Y p).2 = -1 := by nlinarith [sq_nonneg ‖(Y p).1‖, sq_nonneg ((Y p).2 + 1)]
        have hnorm_eq : normSq4 (Y p) = 1 := by
          dsimp [normSq4]
          rw [h1, h2]
          norm_num
        linarith
      exact ⟨hy_mem, le_of_lt hnorm_gt,
             ⟨fun h1 => False.elim ((ne_of_gt hnorm_gt) h1), fun hc => False.elim (hp_circ hc)⟩⟩

  have h_disk_sub_src : disk2 ⊆ U_src :=
    fun p hp => ⟨h_disk_sub_1 p hp, (hY_props p hp).1⟩

  let K₂ : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ 4}
  have hK₂_compact : IsCompact K₂ := by
    have h_closed : IsClosed K₂ :=
      isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have h_sub_box : K₂ ⊆ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 := by
      intro z hz
      dsimp [K₂] at hz
      refine ⟨⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩,
              ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset h_closed h_sub_box
  let B : Set (ℝ × ℝ) := K₂ ∩ U_srcᶜ
  have hB_compact : IsCompact B := hK₂_compact.inter_right hU_src_open.isClosed_compl
  have h_collar : ∃ s_star : ℝ, 1 < s_star ∧ ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < s_star → z ∈ U_src := by
    rcases B.eq_empty_or_nonempty with hB_empty | hB_ne
    · refine ⟨2, by norm_num, ?_⟩
      intro z hz
      have hz_K₂ : z ∈ K₂ := by dsimp [K₂]; linarith
      by_contra hz_not
      have hz_B : z ∈ B := ⟨hz_K₂, hz_not⟩
      rw [hB_empty] at hz_B
      exact hz_B
    · obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
        hB_compact.exists_isMinOn hB_ne
          (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn)
      have hz_not_disk : z_min ∉ disk2 := fun hd => hz_min_mem.2 (h_disk_sub_src hd)
      have hz_gt_one : 1 < z_min.1 ^ 2 + z_min.2 ^ 2 := not_le.mp hz_not_disk
      let s_star : ℝ := min 2 (z_min.1 ^ 2 + z_min.2 ^ 2)
      refine ⟨s_star, lt_min (by norm_num) hz_gt_one, ?_⟩
      intro z hz
      have hz_lt2 : z.1 ^ 2 + z.2 ^ 2 < 2 := lt_of_lt_of_le hz (min_le_left _ _)
      have hz_lt_min : z.1 ^ 2 + z.2 ^ 2 < z_min.1 ^ 2 + z_min.2 ^ 2 :=
        lt_of_lt_of_le hz (min_le_right _ _)
      have hz_K₂ : z ∈ K₂ := by dsimp [K₂]; linarith
      by_contra hz_not
      have hle : z_min.1 ^ 2 + z_min.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := hz_min_le ⟨hz_K₂, hz_not⟩
      linarith
  obtain ⟨s_star, hs_star_gt, hs_star_sub⟩ := h_collar

  let s₁ : ℝ := 1 + (s_star - 1) / 3
  let s₂ : ℝ := 1 + 2 * (s_star - 1) / 3
  have hs₁_gt : 1 < s₁ := by dsimp [s₁]; linarith
  have hs_diff_pos : 0 < s₂ - s₁ := by dsimp [s₁, s₂]; linarith
  have hs₂_lt : s₂ < s_star := by dsimp [s₂]; linarith
  let ψ : ℝ → ℝ := fun u => 1 - Real.smoothTransition ((u - s₁) / (s₂ - s₁))
  let σ_rad : ℝ × ℝ → ℝ × ℝ := fun ζ => ψ (ζ.1 ^ 2 + ζ.2 ^ 2) • ζ
  let D : ℝ × ℝ → R3 × ℝ := F ∘ σ_rad

  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (s₂ - s₁)))
  have hσ_rad_smooth : ContDiff ℝ (⊤ : ℕ∞) σ_rad :=
    (hψ_smooth.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).smul contDiff_id
  have hσ_maps : ∀ ζ : ℝ × ℝ, σ_rad ζ ∈ U_src := by
    intro ζ
    apply hs_star_sub
    set u := ζ.1 ^ 2 + ζ.2 ^ 2
    have hu_nn : 0 ≤ u := by positivity
    have hsq : (σ_rad ζ).1 ^ 2 + (σ_rad ζ).2 ^ 2 = (ψ u) ^ 2 * u := by
      dsimp [σ_rad]; ring
    rw [hsq]
    by_cases hlt : u < s₂
    · have hst0 : 0 ≤ Real.smoothTransition ((u - s₁) / (s₂ - s₁)) :=
        Real.smoothTransition.nonneg _
      have hst1 : Real.smoothTransition ((u - s₁) / (s₂ - s₁)) ≤ 1 :=
        Real.smoothTransition.le_one _
      have hψ0 : 0 ≤ ψ u := by dsimp [ψ]; linarith
      have hψ1 : ψ u ≤ 1 := by dsimp [ψ]; linarith
      have hψ_sq : (ψ u) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · have hge : s₂ ≤ u := not_lt.mp hlt
      have hdiv_ge : 1 ≤ (u - s₁) / (s₂ - s₁) :=
        (one_le_div hs_diff_pos).mpr (by linarith)
      have hψ0 : ψ u = 0 := by
        dsimp [ψ]
        rw [Real.smoothTransition.one_of_one_le hdiv_ge, sub_self]
      rw [hψ0]
      linarith [hs_star_gt]

  have hD_smooth : ContDiff ℝ (⊤ : ℕ∞) D :=
    hF_smooth.comp_contDiff hσ_rad_smooth hσ_maps
  have hD_eq_s₁ : ∀ ζ : ℝ × ℝ, ζ.1 ^ 2 + ζ.2 ^ 2 < s₁ → D ζ = F ζ := by
    intro ζ hlt
    have hdiv_np : (ζ.1 ^ 2 + ζ.2 ^ 2 - s₁) / (s₂ - s₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hs_diff_pos)
    have hψ1 : ψ (ζ.1 ^ 2 + ζ.2 ^ 2) = 1 := by
      dsimp [ψ]
      rw [Real.smoothTransition.zero_of_nonpos hdiv_np, sub_zero]
    dsimp only [D, Function.comp_apply, σ_rad]
    rw [hψ1, one_smul]
  have hD_eq : ∀ p ∈ disk2, D p = F p := by
    intro p hp
    dsimp [disk2] at hp
    exact hD_eq_s₁ p (lt_of_le_of_lt hp hs₁_gt)
  have hD_fderiv : ∀ p ∈ disk2, fderiv ℝ D p = fderiv ℝ F p := by
    intro p hp
    dsimp [disk2] at hp
    have hp_lt : p.1 ^ 2 + p.2 ^ 2 < s₁ := lt_of_le_of_lt hp hs₁_gt
    have h_nhds : {ζ : ℝ × ℝ | ζ.1 ^ 2 + ζ.2 ^ 2 < s₁} ∈ nhds p :=
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hp_lt
    have hev : D =ᶠ[nhds p] F := by
      filter_upwards [h_nhds] with ζ hζ using hD_eq_s₁ ζ hζ
    exact Filter.EventuallyEq.fderiv_eq hev

  
  
  
  refine ⟨D, hD_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro p₁ hp₁ p₂ hp₂ heq
    rw [hD_eq p₁ hp₁, hD_eq p₂ hp₂] at heq
    have hYp : Y p₁ = Y p₂ := hM_inj (hY_props p₁ hp₁).1 (hY_props p₂ hp₂).1 heq
    have hgp : g (Θ p₁) = g (Θ p₂) :=
      smul_right_injective _ (one_div_ne_zero (ne_of_gt hε_pos)) hYp
    have hΘp : Θ p₁ = Θ p₂ :=
      hg_inj (hΘ_maps p₁ (h_disk_sub_1 p₁ hp₁)) (hΘ_maps p₂ (h_disk_sub_1 p₂ hp₂)) hgp
    exact hΘ_inj hΘp
  · 
    intro p hp
    rw [hD_eq p hp]
    exact (hM_half (Y p) (hY_props p hp).1).1 (hY_props p hp).2.1
  · 
    intro p hp
    rw [hD_eq p hp, (hM_half (Y p) (hY_props p hp).1).2]
    exact (hY_props p hp).2.2
  · 
    intro p hp
    rw [hD_fderiv p hp]
    let scale_eps : R3 × ℝ → R3 × ℝ := fun q => (1 / ε) • q
    have hΘp_mem : Θ p ∈ openDisk2 3 := hΘ_maps p (h_disk_sub_1 p hp)
    have hΘ_diff : DifferentiableAt ℝ Θ p := hΘ_smooth.differentiable (by simp) p
    obtain ⟨hg_diff, hg_fderiv_inj⟩ := hg_imm (Θ p) hΘp_mem
    obtain ⟨hM_diff, hM_fderiv_inj⟩ := hM_imm (Y p) (hY_props p hp).1
    have hsc_fderiv : HasFDerivAt scale_eps
        ((1 / ε) • ContinuousLinearMap.id ℝ (R3 × ℝ)) (g (Θ p)) :=
      (hasFDerivAt_id (g (Θ p))).const_smul (1 / ε)
    have hsc_fderiv_inj : Function.Injective (fderiv ℝ scale_eps (g (Θ p))) := by
      rw [hsc_fderiv.fderiv]
      intro v₁ v₂ hv
      simp only [smul_apply, ContinuousLinearMap.id_apply] at hv
      exact smul_right_injective _ (one_div_ne_zero (ne_of_gt hε_pos)) hv
    have hgΘ_diff : DifferentiableAt ℝ (g ∘ Θ) p := hg_diff.comp p hΘ_diff
    have hfderiv_gΘ : fderiv ℝ (g ∘ Θ) p = (fderiv ℝ g (Θ p)).comp (fderiv ℝ Θ p) :=
      fderiv_comp p hg_diff hΘ_diff
    have hY_eq_comp : Y = scale_eps ∘ (g ∘ Θ) := rfl
    have hY_diff : DifferentiableAt ℝ Y p := hsc_fderiv.differentiableAt.comp p hgΘ_diff
    have hfderiv_Y : fderiv ℝ Y p =
        (fderiv ℝ scale_eps (g (Θ p))).comp (fderiv ℝ (g ∘ Θ) p) := by
      rw [hY_eq_comp]
      exact fderiv_comp p hsc_fderiv.differentiableAt hgΘ_diff
    have hF_eq_comp : F = mobiusUpper ∘ Y := rfl
    have hfderiv_F : fderiv ℝ F p = (fderiv ℝ mobiusUpper (Y p)).comp (fderiv ℝ Y p) := by
      rw [hF_eq_comp]
      exact fderiv_comp p hM_diff hY_diff
    rw [hfderiv_F, hfderiv_Y, hfderiv_gΘ]
    intro v₁ v₂ hv
    simp only [ContinuousLinearMap.comp_apply] at hv
    exact hΘ_imm p (hg_fderiv_inj (hsc_fderiv_inj (hM_fderiv_inj hv)))
  · 
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp_disk : p ∈ disk2 := le_of_eq hp
      obtain ⟨θ, hΘp⟩ := hΘ_bdry_mem p hp
      dsimp only
      rw [hD_eq p hp_disk]
      dsimp only [F, Y]
      rw [hΘp, h_bdry_knot θ]
      exact ⟨θ, rfl⟩
    · rintro ⟨θ, rfl⟩
      have hp_circ : (Real.cos θ, Real.sin θ) ∈ circle1 := Real.cos_sq_add_sin_sq θ
      have hp_disk : (Real.cos θ, Real.sin θ) ∈ disk2 := le_of_eq hp_circ
      refine ⟨(Real.cos θ, Real.sin θ), hp_circ, ?_⟩
      dsimp only
      rw [hD_eq _ hp_disk]
      dsimp only [F, Y]
      rw [hΘ_bdry_eval θ, h_bdry_knot θ]


theorem radial_contraction_and_c1_knot_isotopy (K : Knot) (Λ : ℝ × ℝ → R3)
    (hΛ_smooth : ContDiff ℝ (⊤ : ℕ∞) Λ)
    (hΛ_per : ∀ t θ : ℝ, Λ (t, θ + 2 * Real.pi) = Λ (t, θ))
    (hΛ_zero : ∀ θ : ℝ, Λ (0, θ) = (1 / (Real.sqrt (‖K.curve θ‖ ^ 2 + 1) + 1)) • K.curve θ) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧
      ∀ ε ∈ Set.Ioo 0 ε₂,
        ∃ K_eps : Knot, K_eps.curve = (fun θ => Λ (ε, θ)) ∧ SmoothKnotIsotopyFamily K K_eps :=
by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
  have h_per_int : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + (k : ℝ) * (2 * Real.pi)) = f θ := by
    intro α f hf θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h_eq : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h_eq, hf, ih]
    | pred n ih =>
      rw [Int.cast_neg, Int.cast_natCast] at ih
      have h_step : (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          θ + -(n : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [← hf (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)), h_step, ih]
  let red : ℝ → ℝ := fun θ => θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
  have hred_mem : ∀ θ : ℝ, red θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro θ
    dsimp [red]
    have hfl1 : (Int.floor (θ / (2 * Real.pi)) : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hfl2 : θ / (2 * Real.pi) < (Int.floor (θ / (2 * Real.pi)) : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 := mul_le_mul_of_nonneg_right hfl1 (le_of_lt h2pi_pos)
    have hm2 := mul_lt_mul_of_pos_right hfl2 h2pi_pos
    rw [div_mul_cancel₀ _ h2pi_ne] at hm1 hm2
    exact ⟨by linarith, by linarith⟩
  have hred_eq : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ θ : ℝ, f (red θ) = f θ := by
    intro α f hf θ
    have h_add : θ = red θ + (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by
      dsimp [red]; ring
    conv_rhs => rw [h_add]
    exact (h_per_int f hf (red θ) _).symm
  let W : ℝ → ℝ := fun θ => Real.sqrt (‖K.curve θ‖ ^ 2 + 1)
  have hW_ge_one : ∀ θ : ℝ, 1 ≤ W θ := by
    intro θ
    dsimp [W]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖K.curve θ‖])
  have hW_pos : ∀ θ : ℝ, 0 < W θ := fun θ => lt_of_lt_of_le zero_lt_one (hW_ge_one θ)
  have hW_ne : ∀ θ : ℝ, W θ ≠ 0 := fun θ => ne_of_gt (hW_pos θ)
  have hW_sq : ∀ θ : ℝ, W θ ^ 2 = ‖K.curve θ‖ ^ 2 + 1 := by
    intro θ
    dsimp [W]
    exact Real.sq_sqrt (by positivity)
  have hW_per : ∀ θ : ℝ, W (θ + 2 * Real.pi) = W θ := by
    intro θ
    dsimp [W]
    rw [K.periodic θ]
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W := by
    have h_sq_eq : (fun θ : ℝ => ‖K.curve θ‖ ^ 2 + 1) =
        (fun θ : ℝ => inner ℝ (K.curve θ) (K.curve θ) + 1) := by
      ext θ
      rw [real_inner_self_eq_norm_sq]
    have h_inner_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ‖K.curve θ‖ ^ 2 + 1) := by
      rw [h_sq_eq]
      exact (K.smooth.inner ℝ K.smooth).add contDiff_const
    rw [contDiff_iff_contDiffAt]
    intro θ
    exact h_inner_smooth.contDiffAt.sqrt (by positivity)
  have h_rad_smooth : ∀ (μ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) μ → (∀ t : ℝ, 0 ≤ μ t) →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (1 / (μ p.1 * W p.2 + 1)) • K.curve p.2) := by
    intro μ hμ_smooth hμ_nonneg
    have h_den_ne : ∀ p : ℝ × ℝ, μ p.1 * W p.2 + 1 ≠ 0 := by
      intro p
      have h1 : 0 ≤ μ p.1 * W p.2 := mul_nonneg (hμ_nonneg p.1) (le_of_lt (hW_pos p.2))
      linarith
    exact (contDiff_const.div
      (((hμ_smooth.comp contDiff_fst).mul (hW_smooth.comp contDiff_snd)).add contDiff_const)
      h_den_ne).smul (K.smooth.comp contDiff_snd)
  have h_rad_inj : ∀ s : ℝ, 0 ≤ s →
      Set.InjOn (fun θ : ℝ => (1 / (s * W θ + 1)) • K.curve θ) (Set.Ico 0 (2 * Real.pi)) := by
    intro s hs θ₁ hθ₁ θ₂ hθ₂ heq
    set x₁ := K.curve θ₁
    set x₂ := K.curve θ₂
    set r₁ := ‖x₁‖
    set r₂ := ‖x₂‖
    set w₁ := W θ₁
    set w₂ := W θ₂
    set d₁ := s * w₁ + 1
    set d₂ := s * w₂ + 1
    have hw₁_pos : 0 < w₁ := hW_pos θ₁
    have hw₂_pos : 0 < w₂ := hW_pos θ₂
    have hd₁_pos : 0 < d₁ := by dsimp [d₁]; nlinarith
    have hd₂_pos : 0 < d₂ := by dsimp [d₂]; nlinarith
    have h_norm_eq : (1 / d₁) * r₁ = (1 / d₂) * r₂ := by
      have hn := congrArg norm heq
      dsimp only at hn
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / d₁),
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / d₂)] at hn
      exact hn
    have h_cross : r₁ * (s * w₂ + 1) = r₂ * (s * w₁ + 1) := by
      have hd₁_ne : d₁ ≠ 0 := ne_of_gt hd₁_pos
      have hd₂_ne : d₂ ≠ 0 := ne_of_gt hd₂_pos
      have hq : r₁ / d₁ = r₂ / d₂ := by
        simpa [div_eq_mul_inv, mul_comm] using h_norm_eq
      exact (div_eq_div_iff hd₁_ne hd₂_ne).mp hq
    have h_no_lt : ∀ (a b wa wb : ℝ), 0 ≤ a → a < b → 0 ≤ wa → 0 ≤ wb →
        wa ^ 2 = a ^ 2 + 1 → wb ^ 2 = b ^ 2 + 1 → a * (s * wb + 1) ≠ b * (s * wa + 1) := by
      intro a b wa wb ha hab hwa hwb hwa_sq hwb_sq h_eq
      have h_sq_diff : (b * wa) ^ 2 - (a * wb) ^ 2 = b ^ 2 - a ^ 2 := by
        calc (b * wa) ^ 2 - (a * wb) ^ 2
          _ = b ^ 2 * wa ^ 2 - a ^ 2 * wb ^ 2 := by ring
          _ = b ^ 2 * (a ^ 2 + 1) - a ^ 2 * (b ^ 2 + 1) := by rw [hwa_sq, hwb_sq]
          _ = b ^ 2 - a ^ 2 := by ring
      have hb2_gt : a ^ 2 < b ^ 2 := by nlinarith
      have h_prod_lt : a * wb < b * wa := by
        by_contra h_le
        have h_le' : b * wa ≤ a * wb := not_lt.mp h_le
        have h_nonneg : 0 ≤ b * wa := mul_nonneg (by linarith) hwa
        have h_sq_le : (b * wa) ^ 2 ≤ (a * wb) ^ 2 := by nlinarith
        linarith
      have h_s_nonneg : 0 ≤ s * (b * wa - a * wb) := mul_nonneg hs (by linarith)
      linarith
    have hr_eq : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with hlt | heq_r | hgt
      · exfalso
        exact h_no_lt r₁ r₂ w₁ w₂ (norm_nonneg _) hlt (le_of_lt hw₁_pos) (le_of_lt hw₂_pos)
          (hW_sq θ₁) (hW_sq θ₂) h_cross
      · exact heq_r
      · exfalso
        exact h_no_lt r₂ r₁ w₂ w₁ (norm_nonneg _) hgt (le_of_lt hw₂_pos) (le_of_lt hw₁_pos)
          (hW_sq θ₂) (hW_sq θ₁) h_cross.symm
    have hw_eq : w₁ = w₂ := by
      dsimp [w₁, w₂, W]
      rw [show ‖K.curve θ₁‖ = r₁ from rfl, show ‖K.curve θ₂‖ = r₂ from rfl, hr_eq]
    have hd_eq : d₁ = d₂ := by dsimp [d₁, d₂]; rw [hw_eq]
    have heq' : (1 / d₁) • x₁ = (1 / d₁) • x₂ := by
      change (1 / d₁) • x₁ = (1 / d₂) • x₂ at heq
      rwa [← hd_eq] at heq
    have hx_eq : x₁ = x₂ :=
      smul_right_injective R3 (ne_of_gt (div_pos zero_lt_one hd₁_pos)) heq'
    exact K.injOn hθ₁ hθ₂ hx_eq
  have h_rad_imm : ∀ s : ℝ, 0 ≤ s →
      ∀ θ : ℝ, deriv (fun θ' : ℝ => (1 / (s * W θ' + 1)) • K.curve θ') θ ≠ 0 := by
    intro s hs θ h_zero
    set x := K.curve θ
    set v := deriv K.curve θ
    set w := W θ
    set d := s * w + 1
    have hw_ge : 1 ≤ w := hW_ge_one θ
    have hw_pos : 0 < w := hW_pos θ
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    have hd_pos : 0 < d := by dsimp [d]; nlinarith
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have hx_deriv : HasDerivAt K.curve v θ :=
      (K.smooth.differentiable (by simp) θ).hasDerivAt
    have h_normsq_deriv : HasDerivAt (fun θ' : ℝ => ‖K.curve θ'‖ ^ 2 + 1) (2 * inner ℝ x v) θ := by
      have h1 : (fun θ' : ℝ => ‖K.curve θ'‖ ^ 2 + 1) =
          (fun θ' : ℝ => inner ℝ (K.curve θ') (K.curve θ') + 1) := by
        funext θ'; rw [real_inner_self_eq_norm_sq]
      rw [h1]
      have h2 := (hx_deriv.inner ℝ hx_deriv).add_const (1 : ℝ)
      rw [real_inner_comm x v, ← two_mul] at h2
      exact h2
    have hW_deriv : HasDerivAt W (inner ℝ x v / w) θ := by
      have hsq := h_normsq_deriv.sqrt (by positivity : ‖K.curve θ‖ ^ 2 + 1 ≠ 0)
      have h_simp : (2 * inner ℝ x v) / (2 * Real.sqrt (‖K.curve θ‖ ^ 2 + 1)) = inner ℝ x v / w :=
        mul_div_mul_left (inner ℝ x v) w two_ne_zero
      rwa [h_simp] at hsq
    have hd_deriv : HasDerivAt (fun θ' : ℝ => s * W θ' + 1) (s * (inner ℝ x v / w)) θ :=
      (hW_deriv.const_mul s).add_const 1
    let c_coeff : ℝ := -(s * (inner ℝ x v / w)) / d ^ 2
    have h_inv_deriv : HasDerivAt (fun θ' : ℝ => 1 / (s * W θ' + 1)) c_coeff θ := by
      have h1 : (fun θ' : ℝ => 1 / (s * W θ' + 1)) = (fun θ' : ℝ => (s * W θ' + 1)⁻¹) := by
        funext θ'; exact one_div _
      rw [h1]
      exact hd_deriv.inv hd_ne
    have h_gam_deriv : HasDerivAt (fun θ' : ℝ => (1 / (s * W θ' + 1)) • K.curve θ')
        ((1 / d) • v + c_coeff • x) θ :=
      h_inv_deriv.smul hx_deriv
    rw [h_gam_deriv.deriv] at h_zero
    have h_inner_zero : inner ℝ x ((1 / d) • v + c_coeff • x) = 0 := by
      rw [h_zero, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at h_inner_zero
    have h_alg : w * d ^ 2 * ((1 / d) * inner ℝ x v + c_coeff * ‖x‖ ^ 2) =
        inner ℝ x v * (s + w) := by
      dsimp [c_coeff]
      have hx_sq : ‖x‖ ^ 2 = w ^ 2 - 1 := by linarith [hW_sq θ]
      have hd_def : d = s * w + 1 := rfl
      field_simp [hw_ne, hd_ne]
      rw [hd_def, hx_sq]
      ring
    have h_prod_zero : inner ℝ x v * (s + w) = 0 := by
      rw [← h_alg, h_inner_zero, mul_zero]
    have hsw_pos : 0 < s + w := by linarith
    have h_ixv_zero : inner ℝ x v = 0 :=
      (mul_eq_zero.mp h_prod_zero).resolve_right (ne_of_gt hsw_pos)
    have hc_zero : c_coeff = 0 := by
      dsimp [c_coeff]
      rw [h_ixv_zero]
      simp
    rw [hc_zero, zero_smul, add_zero] at h_zero
    have hv_zero : v = 0 :=
      (smul_eq_zero.mp h_zero).resolve_left (ne_of_gt (div_pos zero_lt_one hd_pos))
    exact K.immersion θ hv_zero
  have hΛ₀_eq_rad1 : (fun θ : ℝ => Λ (0, θ)) = (fun θ : ℝ => (1 / (1 * W θ + 1)) • K.curve θ) := by
    funext θ
    rw [hΛ_zero θ, one_mul]
  have hΛ₀_inj : Set.InjOn (fun θ : ℝ => Λ (0, θ)) (Set.Ico 0 (2 * Real.pi)) := by
    rw [hΛ₀_eq_rad1]
    exact h_rad_inj 1 zero_le_one
  have hΛ₀_imm : ∀ θ : ℝ, deriv (fun s => Λ (0, s)) θ ≠ 0 := by
    rw [hΛ₀_eq_rad1]
    exact h_rad_imm 1 zero_le_one
  have h_s2 : ∃ (t₀ δ_θ : ℝ), 0 < t₀ ∧ 0 < δ_θ ∧ δ_θ ≤ Real.pi ∧
      (∀ t ∈ Set.Icc 0 t₀, ∀ θ : ℝ, deriv (fun s => Λ (t, s)) θ ≠ 0) ∧
      (∀ t ∈ Set.Icc 0 t₀, ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → θ₂ - θ₁ ≤ δ_θ → Λ (t, θ₁) ≠ Λ (t, θ₂)) := by
    let Λ_θ : ℝ × ℝ → R3 := fun p => fderiv ℝ Λ p (0, 1)
    have hΛ_θ_smooth : ContDiff ℝ (⊤ : ℕ∞) Λ_θ := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ Λ p) :=
        hΛ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      exact (ContinuousLinearMap.apply ℝ R3 ((0 : ℝ), (1 : ℝ))).contDiff.comp h1
    have h_slice : ∀ t θ : ℝ, HasDerivAt (fun s => Λ (t, s)) (Λ_θ (t, θ)) θ := by
      intro t θ
      have hin : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) θ :=
        (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
      exact (hΛ_smooth.differentiable (by simp) (t, θ)).hasFDerivAt.comp_hasDerivAt θ hin
    have h_deriv_Λ : ∀ t θ : ℝ, deriv (fun s => Λ (t, s)) θ = Λ_θ (t, θ) :=
      fun t θ => (h_slice t θ).deriv
    have hΛ_θ_per : ∀ t θ : ℝ, Λ_θ (t, θ + 2 * Real.pi) = Λ_θ (t, θ) := by
      intro t θ
      have h_shift : HasDerivAt (fun s : ℝ => s + 2 * Real.pi) 1 θ := by
        simpa using (hasDerivAt_id θ).add_const (2 * Real.pi)
      have h_comp : HasDerivAt ((fun s => Λ (t, s)) ∘ (fun s => s + 2 * Real.pi))
          ((1 : ℝ) • Λ_θ (t, θ + 2 * Real.pi)) θ :=
        (h_slice t (θ + 2 * Real.pi)).scomp θ h_shift
      rw [one_smul] at h_comp
      have h_fn_eq : ((fun s => Λ (t, s)) ∘ (fun s => s + 2 * Real.pi)) = (fun s => Λ (t, s)) := by
        funext s
        exact hΛ_per t s
      rw [h_fn_eq] at h_comp
      exact h_comp.unique (h_slice t θ)
    have hI_per_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨0, Set.left_mem_Icc.mpr (le_of_lt h2pi_pos)⟩
    have h_speed0_cont : Continuous (fun θ : ℝ => ‖Λ_θ (0, θ)‖) :=
      (hΛ_θ_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous.norm
    obtain ⟨θ_min, hθ_min_mem, hθ_min_le⟩ :=
      isCompact_Icc.exists_isMinOn hI_per_ne h_speed0_cont.continuousOn
    have hθ_min_forall := isMinOn_iff.mp hθ_min_le
    obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : ℝ, c₀ = ‖Λ_θ (0, θ_min)‖ := ⟨_, rfl⟩
    have hc₀_pos : 0 < c₀ := by
      rw [hc₀_def, ← h_deriv_Λ 0 θ_min]
      exact norm_pos_iff.mpr (hΛ₀_imm θ_min)
    have hc₀_le : ∀ θ : ℝ, c₀ ≤ ‖Λ_θ (0, θ)‖ := by
      intro θ
      rw [← hred_eq (fun s => Λ_θ (0, s)) (hΛ_θ_per 0) θ, hc₀_def]
      exact hθ_min_forall (red θ) ⟨(hred_mem θ).1, le_of_lt (hred_mem θ).2⟩
    let B₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (4 * Real.pi)
    have hB₁_compact : IsCompact B₁ := isCompact_Icc.prod isCompact_Icc
    have hB₁_convex : Convex ℝ B₁ := (convex_Icc 0 1).prod (convex_Icc 0 (4 * Real.pi))
    obtain ⟨M₁_raw, hM₁_raw⟩ :=
      hB₁_compact.exists_bound_of_continuousOn
        (hΛ_θ_smooth.continuous_fderiv (by simp)).continuousOn
    let M₁ : ℝ := max M₁_raw 0
    have hM₁_nonneg : 0 ≤ M₁ := le_max_right _ _
    have hM₁_pos1 : 0 < M₁ + 1 := by linarith
    have hB₁_diff : ∀ p ∈ B₁, DifferentiableAt ℝ Λ_θ p :=
      fun p _ => hΛ_θ_smooth.differentiable (by simp) p
    have hB₁_bound : ∀ p ∈ B₁, ‖fderiv ℝ Λ_θ p‖ ≤ M₁ :=
      fun p hp => le_trans (hM₁_raw p hp) (le_max_left _ _)
    let t₀ : ℝ := min 1 (c₀ / (2 * (M₁ + 1)))
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hc₀_pos (by positivity))
    let δ_θ : ℝ := min Real.pi (c₀ / (4 * (M₁ + 1)))
    have hδ_pos : 0 < δ_θ := lt_min Real.pi_pos (div_pos hc₀_pos (by positivity))
    have hδ_le_pi : δ_θ ≤ Real.pi := min_le_left _ _
    have h_speed_t₀ : ∀ t ∈ Set.Icc 0 t₀, ∀ θ : ℝ, c₀ / 2 ≤ ‖Λ_θ (t, θ)‖ := by
      intro t ht θ
      rw [← hred_eq (fun s => Λ_θ (t, s)) (hΛ_θ_per t) θ]
      set r := red θ
      have hr_mem : r ∈ Set.Icc (0 : ℝ) (4 * Real.pi) :=
        ⟨(hred_mem θ).1, by linarith [(hred_mem θ).2, Real.pi_pos]⟩
      have ht_le1 : t ≤ 1 := le_trans ht.2 (min_le_left _ _)
      have ht_le_div : t ≤ c₀ / (2 * (M₁ + 1)) := le_trans ht.2 (min_le_right _ _)
      have hp_t : (t, r) ∈ B₁ := ⟨⟨ht.1, ht_le1⟩, hr_mem⟩
      have hp_0 : ((0 : ℝ), r) ∈ B₁ := ⟨⟨le_rfl, zero_le_one⟩, hr_mem⟩
      have h_lip := Convex.norm_image_sub_le_of_norm_fderiv_le
        hB₁_diff hB₁_bound hB₁_convex hp_0 hp_t
      have h_pnorm : ‖(t, r) - ((0 : ℝ), r)‖ = t := by
        rw [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_mk, norm_zero,
            Real.norm_of_nonneg ht.1, max_eq_left ht.1]
      rw [h_pnorm] at h_lip
      have h_diff_le : ‖Λ_θ (t, r) - Λ_θ (0, r)‖ ≤ c₀ / 2 := by
        have h1 : M₁ * t ≤ (M₁ + 1) * (c₀ / (2 * (M₁ + 1))) := by
          calc M₁ * t
            _ ≤ M₁ * (c₀ / (2 * (M₁ + 1))) := mul_le_mul_of_nonneg_left ht_le_div hM₁_nonneg
            _ ≤ (M₁ + 1) * (c₀ / (2 * (M₁ + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hc₀_pos (by positivity)))
        have h2 : (M₁ + 1) * (c₀ / (2 * (M₁ + 1))) = c₀ / 2 := by
          have hne : M₁ + 1 ≠ 0 := ne_of_gt hM₁_pos1
          field_simp [hne]
        linarith
      have h_tri : ‖Λ_θ (0, r)‖ ≤ ‖Λ_θ (0, r) - Λ_θ (t, r)‖ + ‖Λ_θ (t, r)‖ := by
        simpa [sub_add_cancel] using norm_add_le (Λ_θ (0, r) - Λ_θ (t, r)) (Λ_θ (t, r))
      rw [norm_sub_rev] at h_tri
      have hc₀_r := hc₀_le r
      linarith
    have hΛ_imm : ∀ t ∈ Set.Icc 0 t₀, ∀ θ : ℝ, deriv (fun s => Λ (t, s)) θ ≠ 0 := by
      intro t ht θ
      rw [h_deriv_Λ t θ]
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < c₀ / 2) (h_speed_t₀ t ht θ))
    have h_loc_chord : ∀ t ∈ Set.Icc 0 t₀, ∀ θ₁ θ₂ : ℝ,
        θ₁ < θ₂ → θ₂ - θ₁ ≤ δ_θ → Λ (t, θ₁) ≠ Λ (t, θ₂) := by
      intro t ht θ₁ θ₂ h_lt h_le_δ
      set h := θ₂ - θ₁
      have hh_pos : 0 < h := sub_pos.mpr h_lt
      let k : ℤ := Int.floor (θ₁ / (2 * Real.pi))
      let θh₁ : ℝ := θ₁ - (k : ℝ) * (2 * Real.pi)
      let θh₂ : ℝ := θ₂ - (k : ℝ) * (2 * Real.pi)
      have hθh₁_mem : θh₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := hred_mem θ₁
      have hθh_diff : θh₂ - θh₁ = h := by dsimp [θh₁, θh₂, h]; ring
      have hθh_le : θh₁ ≤ θh₂ := by linarith
      have hθh₂_hi : θh₂ ≤ 4 * Real.pi := by
        linarith [hθh₁_mem.2, hθh_diff, h_le_δ, hδ_le_pi, Real.pi_pos]
      have hΛ_eq1 : Λ (t, θh₁) = Λ (t, θ₁) := by
        have h_add : θ₁ = θh₁ + (k : ℝ) * (2 * Real.pi) := by dsimp [θh₁]; ring
        conv_rhs => rw [h_add]
        exact (h_per_int (fun s => Λ (t, s)) (hΛ_per t) θh₁ k).symm
      have hΛ_eq2 : Λ (t, θh₂) = Λ (t, θ₂) := by
        have h_add : θ₂ = θh₂ + (k : ℝ) * (2 * Real.pi) := by dsimp [θh₂]; ring
        conv_rhs => rw [h_add]
        exact (h_per_int (fun s => Λ (t, s)) (hΛ_per t) θh₂ k).symm
      let v₀ : R3 := Λ_θ (t, θh₁)
      let R_rem : ℝ → R3 := fun s => Λ (t, s) - s • v₀
      have hR_hasDeriv : ∀ s : ℝ, HasDerivAt R_rem (Λ_θ (t, s) - v₀) s := by
        intro s
        have hs_lin : HasDerivAt (fun u : ℝ => u • v₀) v₀ s := by
          simpa [one_smul] using (hasDerivAt_id s).smul_const v₀
        exact (h_slice t s).sub hs_lin
      have hR_diff : ∀ s ∈ Set.Icc θh₁ θh₂, DifferentiableAt ℝ R_rem s :=
        fun s _ => (hR_hasDeriv s).differentiableAt
      have ht_le1 : t ≤ 1 := le_trans ht.2 (min_le_left _ _)
      have hR_bound : ∀ s ∈ Set.Icc θh₁ θh₂, ‖deriv R_rem s‖ ≤ M₁ * h := by
        intro s hs
        rw [(hR_hasDeriv s).deriv]
        have hp_s : (t, s) ∈ B₁ :=
          ⟨⟨ht.1, ht_le1⟩, ⟨le_trans hθh₁_mem.1 hs.1, le_trans hs.2 hθh₂_hi⟩⟩
        have hp_1 : (t, θh₁) ∈ B₁ :=
          ⟨⟨ht.1, ht_le1⟩, ⟨hθh₁_mem.1, le_trans hθh_le hθh₂_hi⟩⟩
        have h_lip := Convex.norm_image_sub_le_of_norm_fderiv_le
          hB₁_diff hB₁_bound hB₁_convex hp_1 hp_s
        have hs_nonneg : 0 ≤ s - θh₁ := sub_nonneg.mpr hs.1
        have h_pnorm : ‖(t, s) - (t, θh₁)‖ = s - θh₁ := by
          rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
              Real.norm_of_nonneg hs_nonneg, max_eq_right hs_nonneg]
        rw [h_pnorm] at h_lip
        have hs_le_h : s - θh₁ ≤ h := by linarith [hs.2, hθh_diff]
        exact le_trans h_lip (mul_le_mul_of_nonneg_left hs_le_h hM₁_nonneg)
      have hR_mvt := Convex.norm_image_sub_le_of_norm_deriv_le
        hR_diff hR_bound (convex_Icc θh₁ θh₂)
        (Set.left_mem_Icc.mpr hθh_le) (Set.right_mem_Icc.mpr hθh_le)
      rw [hθh_diff, Real.norm_of_nonneg (le_of_lt hh_pos)] at hR_mvt
      have hR_sub : R_rem θh₂ - R_rem θh₁ = (Λ (t, θh₂) - Λ (t, θh₁)) - h • v₀ := by
        dsimp only [R_rem]
        rw [sub_sub_sub_comm, ← sub_smul, hθh_diff]
      rw [hR_sub] at hR_mvt
      have hδ_le_div : δ_θ ≤ c₀ / (4 * (M₁ + 1)) := min_le_right _ _
      have h_rem_le : M₁ * h * h ≤ (c₀ / 4) * h := by
        have h1 : M₁ * h ≤ (M₁ + 1) * (c₀ / (4 * (M₁ + 1))) := by
          calc M₁ * h
            _ ≤ M₁ * δ_θ := mul_le_mul_of_nonneg_left h_le_δ hM₁_nonneg
            _ ≤ M₁ * (c₀ / (4 * (M₁ + 1))) := mul_le_mul_of_nonneg_left hδ_le_div hM₁_nonneg
            _ ≤ (M₁ + 1) * (c₀ / (4 * (M₁ + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hc₀_pos (by positivity)))
        have h2 : (M₁ + 1) * (c₀ / (4 * (M₁ + 1))) = c₀ / 4 := by
          have hne : M₁ + 1 ≠ 0 := ne_of_gt hM₁_pos1
          field_simp [hne]
        rw [h2] at h1
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      have hv₀_lo : (c₀ / 2) * h ≤ ‖h • v₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hh_pos), mul_comm h ‖v₀‖]
        exact mul_le_mul_of_nonneg_right (h_speed_t₀ t ht θh₁) (le_of_lt hh_pos)
      have h_tri : ‖h • v₀‖ ≤ ‖h • v₀ - (Λ (t, θh₂) - Λ (t, θh₁))‖ + ‖Λ (t, θh₂) - Λ (t, θh₁)‖ := by
        simpa [sub_add_cancel] using norm_add_le (h • v₀ - (Λ (t, θh₂) - Λ (t, θh₁))) (Λ (t, θh₂) - Λ (t, θh₁))
      rw [norm_sub_rev] at h_tri
      have h_chord_pos : 0 < ‖Λ (t, θh₂) - Λ (t, θh₁)‖ := by
        have hq : 0 < (c₀ / 4) * h := mul_pos (by positivity) hh_pos
        linarith
      rw [hΛ_eq1, hΛ_eq2] at h_chord_pos
      intro h_eq
      rw [h_eq, sub_self, norm_zero] at h_chord_pos
      exact lt_irrefl 0 h_chord_pos
    exact ⟨t₀, δ_θ, ht₀_pos, hδ_pos, hδ_le_pi, hΛ_imm, h_loc_chord⟩
  obtain ⟨t₀, δ_θ, ht₀_pos, hδ_pos, hδ_le_pi, hΛ_imm, h_loc_chord⟩ := h_s2
  have h_s3 : ∃ t₁ : ℝ, 0 < t₁ ∧
      ∀ t ∈ Set.Icc 0 t₁, ∀ θ₁ θ₂ : ℝ,
        θ₁ ∈ Set.Icc 0 (2 * Real.pi) → δ_θ ≤ θ₂ - θ₁ → θ₂ - θ₁ ≤ Real.pi →
        Λ (t, θ₁) ≠ Λ (t, θ₂) := by
    have hΛ₀_sep_ne : ∀ θ₁ θ₂ : ℝ, 0 < θ₂ - θ₁ → θ₂ - θ₁ < 2 * Real.pi →
        Λ (0, θ₁) ≠ Λ (0, θ₂) := by
      intro θ₁ θ₂ h_pos h_lt_2pi heq
      have hr_eq : red θ₁ = red θ₂ := by
        apply hΛ₀_inj (hred_mem θ₁) (hred_mem θ₂)
        dsimp only
        rw [hred_eq (fun s => Λ (0, s)) (hΛ_per 0) θ₁,
            hred_eq (fun s => Λ (0, s)) (hΛ_per 0) θ₂]
        exact heq
      set k₁ : ℤ := Int.floor (θ₁ / (2 * Real.pi))
      set k₂ : ℤ := Int.floor (θ₂ / (2 * Real.pi))
      have h_diff : θ₂ - θ₁ = ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
        have h1 : red θ₁ = θ₁ - (k₁ : ℝ) * (2 * Real.pi) := rfl
        have h2 : red θ₂ = θ₂ - (k₂ : ℝ) * (2 * Real.pi) := rfl
        have hsub : (θ₂ - (k₂ : ℝ) * (2 * Real.pi)) - (θ₁ - (k₁ : ℝ) * (2 * Real.pi)) = 0 := by
          rw [← h1, ← h2, hr_eq, sub_self]
        push_cast
        linarith
      rw [h_diff] at h_pos h_lt_2pi
      have hk_real_pos : 0 < ((k₂ - k₁ : ℤ) : ℝ) := by nlinarith [h2pi_pos]
      have hk_int_pos : 0 < k₂ - k₁ := Int.cast_pos.mp hk_real_pos
      have hk_ge_one : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by
        have h1 : (1 : ℤ) ≤ k₂ - k₁ := by omega
        exact_mod_cast h1
      have h_ge_2pi : 2 * Real.pi ≤ ((k₂ - k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
        nlinarith [h2pi_pos]
      linarith
    let K_sep : Set (ℝ × ℝ) :=
      {q | 0 ≤ q.1 ∧ q.1 ≤ 2 * Real.pi ∧ δ_θ ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ Real.pi}
    have hK_sep_ne : K_sep.Nonempty :=
      ⟨(0, δ_θ), ⟨le_rfl, le_of_lt h2pi_pos, by dsimp; linarith, by dsimp; linarith⟩⟩
    have hK_sep_compact : IsCompact K_sep := by
      have h_closed : IsClosed K_sep := by
        have hc1 : IsClosed {q : ℝ × ℝ | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
        have hc2 : IsClosed {q : ℝ × ℝ | q.1 ≤ 2 * Real.pi} := isClosed_le continuous_fst continuous_const
        have hc3 : IsClosed {q : ℝ × ℝ | δ_θ ≤ q.2 - q.1} :=
          isClosed_le continuous_const (continuous_snd.sub continuous_fst)
        have hc4 : IsClosed {q : ℝ × ℝ | q.2 - q.1 ≤ Real.pi} :=
          isClosed_le (continuous_snd.sub continuous_fst) continuous_const
        exact hc1.inter (hc2.inter (hc3.inter hc4))
      have h_sub : K_sep ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (3 * Real.pi) := by
        rintro ⟨a, b⟩ ⟨ha0, ha2, hlo, hhi⟩
        exact ⟨⟨ha0, ha2⟩, ⟨by dsimp at *; linarith [hδ_pos], by dsimp at *; linarith [Real.pi_pos]⟩⟩
      exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset h_closed h_sub
    have h_chord0_cont : Continuous (fun q : ℝ × ℝ => ‖Λ (0, q.2) - Λ (0, q.1)‖) := by
      have hc1 : Continuous (fun q : ℝ × ℝ => Λ (0, q.1)) :=
        (hΛ_smooth.comp (contDiff_const.prodMk contDiff_fst)).continuous
      have hc2 : Continuous (fun q : ℝ × ℝ => Λ (0, q.2)) :=
        (hΛ_smooth.comp (contDiff_const.prodMk contDiff_snd)).continuous
      exact (hc2.sub hc1).norm
    obtain ⟨q_min, hq_min_mem, hq_min_le⟩ :=
      hK_sep_compact.exists_isMinOn hK_sep_ne h_chord0_cont.continuousOn
    have hq_min_forall := isMinOn_iff.mp hq_min_le
    obtain ⟨d₀, hd₀_def⟩ : ∃ d₀ : ℝ, d₀ = ‖Λ (0, q_min.2) - Λ (0, q_min.1)‖ := ⟨_, rfl⟩
    have hd₀_pos : 0 < d₀ := by
      rw [hd₀_def]
      rcases hq_min_mem with ⟨_, _, hlo, hhi⟩
      have hne : Λ (0, q_min.1) ≠ Λ (0, q_min.2) :=
        hΛ₀_sep_ne q_min.1 q_min.2 (lt_of_lt_of_le hδ_pos hlo) (by linarith [Real.pi_pos])
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    let B₀ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (3 * Real.pi)
    have hB₀_compact : IsCompact B₀ := isCompact_Icc.prod isCompact_Icc
    have hB₀_convex : Convex ℝ B₀ := (convex_Icc 0 1).prod (convex_Icc 0 (3 * Real.pi))
    obtain ⟨M₀_raw, hM₀_raw⟩ :=
      hB₀_compact.exists_bound_of_continuousOn
        (hΛ_smooth.continuous_fderiv (by simp)).continuousOn
    let M₀ : ℝ := max M₀_raw 0
    have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
    have hM₀_pos1 : 0 < M₀ + 1 := by linarith
    have hB₀_diff : ∀ p ∈ B₀, DifferentiableAt ℝ Λ p :=
      fun p _ => hΛ_smooth.differentiable (by simp) p
    have hB₀_bound : ∀ p ∈ B₀, ‖fderiv ℝ Λ p‖ ≤ M₀ :=
      fun p hp => le_trans (hM₀_raw p hp) (le_max_left _ _)
    let t₁ : ℝ := min 1 (d₀ / (4 * (M₀ + 1)))
    have ht₁_pos : 0 < t₁ := lt_min zero_lt_one (div_pos hd₀_pos (by positivity))
    have h_sep_chord : ∀ t ∈ Set.Icc 0 t₁, ∀ θ₁ θ₂ : ℝ,
        θ₁ ∈ Set.Icc 0 (2 * Real.pi) → δ_θ ≤ θ₂ - θ₁ → θ₂ - θ₁ ≤ Real.pi →
        Λ (t, θ₁) ≠ Λ (t, θ₂) := by
      intro t ht θ₁ θ₂ hθ₁ hlo hhi
      have hq_mem : (θ₁, θ₂) ∈ K_sep := ⟨hθ₁.1, hθ₁.2, hlo, hhi⟩
      have hd₀_le_q : d₀ ≤ ‖Λ (0, θ₂) - Λ (0, θ₁)‖ := by
        rw [hd₀_def]
        exact hq_min_forall (θ₁, θ₂) hq_mem
      have hθ₂_mem : θ₂ ∈ Set.Icc (0 : ℝ) (3 * Real.pi) :=
        ⟨by linarith [hθ₁.1, hlo, hδ_pos], by linarith [hθ₁.2, hhi, Real.pi_pos]⟩
      have hθ₁_mem3 : θ₁ ∈ Set.Icc (0 : ℝ) (3 * Real.pi) :=
        ⟨hθ₁.1, by linarith [hθ₁.2, Real.pi_pos]⟩
      have ht_le1 : t ≤ 1 := le_trans ht.2 (min_le_left _ _)
      have ht_le_div : t ≤ d₀ / (4 * (M₀ + 1)) := le_trans ht.2 (min_le_right _ _)
      have h_shift_bound : ∀ θ ∈ Set.Icc (0 : ℝ) (3 * Real.pi), ‖Λ (t, θ) - Λ (0, θ)‖ ≤ d₀ / 4 := by
        intro θ hθ
        have hp_t : (t, θ) ∈ B₀ := ⟨⟨ht.1, ht_le1⟩, hθ⟩
        have hp_0 : ((0 : ℝ), θ) ∈ B₀ := ⟨⟨le_rfl, zero_le_one⟩, hθ⟩
        have h_lip := Convex.norm_image_sub_le_of_norm_fderiv_le
          hB₀_diff hB₀_bound hB₀_convex hp_0 hp_t
        have h_pnorm : ‖(t, θ) - ((0 : ℝ), θ)‖ = t := by
          rw [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_mk, norm_zero,
              Real.norm_of_nonneg ht.1, max_eq_left ht.1]
        rw [h_pnorm] at h_lip
        have h1 : M₀ * t ≤ (M₀ + 1) * (d₀ / (4 * (M₀ + 1))) := by
          calc M₀ * t
            _ ≤ M₀ * (d₀ / (4 * (M₀ + 1))) := mul_le_mul_of_nonneg_left ht_le_div hM₀_nonneg
            _ ≤ (M₀ + 1) * (d₀ / (4 * (M₀ + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hd₀_pos (by positivity)))
        have h2 : (M₀ + 1) * (d₀ / (4 * (M₀ + 1))) = d₀ / 4 := by
          have hne : M₀ + 1 ≠ 0 := ne_of_gt hM₀_pos1
          field_simp [hne]
        linarith
      have hb1 := h_shift_bound θ₁ hθ₁_mem3
      have hb2 := h_shift_bound θ₂ hθ₂_mem
      intro heq
      have h_tri1 : ‖Λ (0, θ₂) - Λ (0, θ₁)‖ ≤
          ‖Λ (t, θ₂) - Λ (0, θ₂)‖ + ‖Λ (t, θ₁) - Λ (0, θ₁)‖ := by
        calc ‖Λ (0, θ₂) - Λ (0, θ₁)‖
          _ = ‖(Λ (0, θ₂) - Λ (t, θ₂)) + (Λ (t, θ₁) - Λ (0, θ₁))‖ := by
            congr 1; rw [heq]; abel
          _ ≤ ‖Λ (0, θ₂) - Λ (t, θ₂)‖ + ‖Λ (t, θ₁) - Λ (0, θ₁)‖ := norm_add_le _ _
          _ = ‖Λ (t, θ₂) - Λ (0, θ₂)‖ + ‖Λ (t, θ₁) - Λ (0, θ₁)‖ := by
            rw [norm_sub_rev (Λ (0, θ₂)) (Λ (t, θ₂))]
      linarith
    exact ⟨t₁, ht₁_pos, h_sep_chord⟩
  obtain ⟨t₁, ht₁_pos, h_sep_chord⟩ := h_s3
  let ε₂ : ℝ := min t₀ t₁
  have hε₂_pos : 0 < ε₂ := lt_min ht₀_pos ht₁_pos
  have hΛ_inj_on : ∀ t ∈ Set.Icc 0 ε₂, Set.InjOn (fun θ => Λ (t, θ)) (Set.Ico 0 (2 * Real.pi)) := by
    intro t ht
    have ht₀ : t ∈ Set.Icc 0 t₀ := ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩
    have ht₁ : t ∈ Set.Icc 0 t₁ := ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩
    have h_half_pi : ∀ a b : ℝ, a ∈ Set.Icc 0 (2 * Real.pi) → a < b → b - a ≤ Real.pi →
        Λ (t, a) ≠ Λ (t, b) := by
      intro a b ha hab hba
      by_cases hδ : b - a ≤ δ_θ
      · exact h_loc_chord t ht₀ a b hab hδ
      · exact h_sep_chord t ht₁ a b ha (le_of_not_ge hδ) hba
    have h_lt_ne : ∀ a b : ℝ, a ∈ Set.Ico 0 (2 * Real.pi) → b ∈ Set.Ico 0 (2 * Real.pi) →
        a < b → Λ (t, a) ≠ Λ (t, b) := by
      intro a b ha hb hab
      by_cases hpi : b - a ≤ Real.pi
      · exact h_half_pi a b ⟨ha.1, le_of_lt ha.2⟩ hab hpi
      · intro heq
        have h_wrap : Λ (t, b) = Λ (t, a + 2 * Real.pi) := by
          rw [hΛ_per t a, heq]
        exact h_half_pi b (a + 2 * Real.pi) ⟨hb.1, le_of_lt hb.2⟩
          (by linarith [ha.1, hb.2]) (by linarith [not_le.mp hpi]) h_wrap
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
    · exact absurd heq (h_lt_ne θ₁ θ₂ hθ₁ hθ₂ hlt)
    · rfl
    · exact absurd heq.symm (h_lt_ne θ₂ θ₁ hθ₂ hθ₁ hgt)
  refine ⟨ε₂, hε₂_pos, ?_⟩
  intro ε hε
  have hε_Icc : ε ∈ Set.Icc 0 ε₂ := ⟨le_of_lt hε.1, le_of_lt hε.2⟩
  have hε_t₀ : ε ∈ Set.Icc 0 t₀ := ⟨le_of_lt hε.1, le_trans (le_of_lt hε.2) (min_le_left _ _)⟩
  let K_eps : Knot := {
    curve := fun θ => Λ (ε, θ)
    smooth := hΛ_smooth.comp (contDiff_const.prodMk contDiff_id)
    periodic := fun θ => hΛ_per ε θ
    injOn := hΛ_inj_on ε hε_Icc
    immersion := hΛ_imm ε hε_t₀
  }
  refine ⟨K_eps, rfl, ?_⟩
  let μ₁ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t)
  let μ₂ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  have hμ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) μ₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hμ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) μ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let Γ₁ : ℝ × ℝ → R3 := fun p => (1 / (μ₁ p.1 * W p.2 + 1)) • K.curve p.2
  let Γ₂ : ℝ × ℝ → R3 := fun p => Λ (ε * μ₂ p.1, p.2)
  let Γ : ℝ × ℝ → R3 := fun p => if p.1 < 1 / 2 then Γ₁ p else Γ₂ p
  have hΓ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) Γ₁ :=
    h_rad_smooth μ₁ hμ₁_smooth (fun t => Real.smoothTransition.nonneg _)
  have hΓ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) Γ₂ :=
    hΛ_smooth.comp (((contDiff_const.mul hμ₂_smooth).comp contDiff_fst).prodMk contDiff_snd)
  have h_plateau : ∀ p : ℝ × ℝ, 1 / 3 < p.1 → p.1 < 2 / 3 → Γ₁ p = Γ₂ p := by
    intro p hlo hhi
    have hμ₁_one : μ₁ p.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hμ₂_zero : μ₂ p.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp [Γ₁, Γ₂]
    rw [hμ₁_one, one_mul, hμ₂_zero, mul_zero, hΛ_zero p.2]
  have hΓ_eq₁ : ∀ p : ℝ × ℝ, p.1 < 2 / 3 → Γ p = Γ₁ p := by
    intro p hp
    dsimp [Γ]
    split_ifs with hlt
    · rfl
    · exact (h_plateau p (by linarith) hp).symm
  have hΓ_eq₂ : ∀ p : ℝ × ℝ, 1 / 3 < p.1 → Γ p = Γ₂ p := by
    intro p hp
    dsimp [Γ]
    split_ifs with hlt
    · exact h_plateau p hp (by linarith)
    · rfl
  refine ⟨Γ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hp₀ : p₀.1 < 2 / 3
    · have h_nhds : {p : ℝ × ℝ | p.1 < 2 / 3} ∈ nhds p₀ :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hp₀
      have hev : Γ =ᶠ[nhds p₀] Γ₁ := by
        filter_upwards [h_nhds] with p hp using hΓ_eq₁ p hp
      exact hΓ₁_smooth.contDiffAt.congr_of_eventuallyEq hev
    · have hgt : (1 / 3 : ℝ) < p₀.1 := by linarith
      have h_nhds : {p : ℝ × ℝ | 1 / 3 < p.1} ∈ nhds p₀ :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hgt
      have hev : Γ =ᶠ[nhds p₀] Γ₂ := by
        filter_upwards [h_nhds] with p hp using hΓ_eq₂ p hp
      exact hΓ₂_smooth.contDiffAt.congr_of_eventuallyEq hev
  · intro t θ
    dsimp [Γ, Γ₁, Γ₂]
    split_ifs with ht
    · rw [hW_per θ, K.periodic θ]
    · rw [hΛ_per (ε * μ₂ t) θ]
  · intro t ht
    by_cases hlt : t < 1 / 2
    · have h_slice_eq : (fun θ : ℝ => Γ (t, θ)) = (fun θ : ℝ => (1 / (μ₁ t * W θ + 1)) • K.curve θ) := by
        funext θ; simp only [Γ, Γ₁, hlt, ↓reduceIte]
      rw [h_slice_eq]
      exact h_rad_inj (μ₁ t) (Real.smoothTransition.nonneg _)
    · have h_slice_eq : (fun θ : ℝ => Γ (t, θ)) = (fun θ : ℝ => Λ (ε * μ₂ t, θ)) := by
        funext θ; simp only [Γ, Γ₂, hlt, ↓reduceIte]
      rw [h_slice_eq]
      have hμ₂_nonneg : 0 ≤ μ₂ t := Real.smoothTransition.nonneg _
      have hμ₂_le_one : μ₂ t ≤ 1 := Real.smoothTransition.le_one _
      have h_param : ε * μ₂ t ∈ Set.Icc 0 ε₂ :=
        ⟨mul_nonneg (le_of_lt hε.1) hμ₂_nonneg,
         le_trans (mul_le_of_le_one_right (le_of_lt hε.1) hμ₂_le_one) (le_of_lt hε.2)⟩
      exact hΛ_inj_on (ε * μ₂ t) h_param
  · intro t ht θ
    by_cases hlt : t < 1 / 2
    · have h_slice_eq : (fun s : ℝ => Γ (t, s)) = (fun s : ℝ => (1 / (μ₁ t * W s + 1)) • K.curve s) := by
        funext s; simp only [Γ, Γ₁, hlt, ↓reduceIte]
      rw [h_slice_eq]
      exact h_rad_imm (μ₁ t) (Real.smoothTransition.nonneg _) θ
    · have h_slice_eq : (fun s : ℝ => Γ (t, s)) = (fun s : ℝ => Λ (ε * μ₂ t, s)) := by
        funext s; simp only [Γ, Γ₂, hlt, ↓reduceIte]
      rw [h_slice_eq]
      have hμ₂_nonneg : 0 ≤ μ₂ t := Real.smoothTransition.nonneg _
      have hμ₂_le_one : μ₂ t ≤ 1 := Real.smoothTransition.le_one _
      have h_param : ε * μ₂ t ∈ Set.Icc 0 t₀ :=
        ⟨mul_nonneg (le_of_lt hε.1) hμ₂_nonneg,
         le_trans (mul_le_of_le_one_right (le_of_lt hε.1) hμ₂_le_one) hε_t₀.2⟩
      exact hΛ_imm (ε * μ₂ t) h_param θ
  · intro θ
    constructor
    · have h0 : (0 : ℝ) < 1 / 2 := by norm_num
      have hμ₁_0 : μ₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp only [Γ, Γ₁, h0, ↓reduceIte, hμ₁_0]
      simp
    · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
      have hμ₂_1 : μ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      simp only [Γ, Γ₂, K_eps, h1, ↓reduceIte, hμ₂_1, mul_one]


theorem cone_truncation_slices_isotopic_knot (K : Knot) (h_trace : ZeroTraceEmbedsInR4 K) :
    ∃ K_eps : Knot, K_eps.SmoothlySlice ∧ SmoothKnotIsotopyFamily K K_eps :=
by
  obtain ⟨g, h, hg_smooth, hg_inj, hg_imm, hg_ne, hh_smooth, hh_zero, hh_fderiv, hg_cone⟩ :=
    punctured_cone_core_embedding K h_trace
  obtain ⟨lam₀, ε₁, σ, y_tilde, hlam₀_pos, hlam₀_lt, hε₁_pos, hε₁_lt,
      hσ_smooth, hσ_per, hσ_zero, hσ_bounds,
      hy_smooth, hy_per, hy_zero, hy_unit, hy_eq, h_ray_mono⟩ :=
    hadamard_ray_truncation_ift K h hh_smooth hh_zero hh_fderiv
  let W : ℝ → ℝ := fun θ => Real.sqrt (‖K.curve θ‖ ^ 2 + 1)
  have hW_ge_one : ∀ θ : ℝ, 1 ≤ W θ := by
    intro θ
    dsimp [W]
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖K.curve θ‖])
  have hW_pos : ∀ θ : ℝ, 0 < W θ := fun θ => lt_of_lt_of_le zero_lt_one (hW_ge_one θ)
  have hW_ne : ∀ θ : ℝ, W θ ≠ 0 := fun θ => ne_of_gt (hW_pos θ)
  have hW_per : ∀ θ : ℝ, W (θ + 2 * Real.pi) = W θ := by
    intro θ
    dsimp [W]
    rw [K.periodic θ]
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W := by
    have h_sq_eq : (fun θ : ℝ => ‖K.curve θ‖ ^ 2 + 1) =
        (fun θ : ℝ => inner ℝ (K.curve θ) (K.curve θ) + 1) := by
      ext θ
      rw [real_inner_self_eq_norm_sq]
    have h_inner_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ‖K.curve θ‖ ^ 2 + 1) := by
      rw [h_sq_eq]
      exact (K.smooth.inner ℝ K.smooth).add contDiff_const
    rw [contDiff_iff_contDiffAt]
    intro θ
    exact (h_inner_smooth.contDiffAt).sqrt (by positivity)
  let Λ : ℝ × ℝ → R3 := fun p => (1 / ((y_tilde p).2 + 1)) • (y_tilde p).1
  have hΛ_smooth : ContDiff ℝ (⊤ : ℕ∞) Λ := by
    have h_den_ne : ∀ p : ℝ × ℝ, (y_tilde p).2 + 1 ≠ 0 := by
      intro p
      have hpos := (hy_unit p.1 p.2).2
      linarith
    exact (contDiff_const.div (hy_smooth.snd.add contDiff_const) h_den_ne).smul hy_smooth.fst
  have hΛ_per : ∀ t θ : ℝ, Λ (t, θ + 2 * Real.pi) = Λ (t, θ) := by
    intro t θ
    dsimp [Λ]
    rw [hy_per t θ]
  have hΛ_zero : ∀ θ : ℝ, Λ (0, θ) = (1 / (W θ + 1)) • K.curve θ := by
    intro θ
    dsimp only [Λ]
    rw [hy_zero θ]
    change (1 / ((1 / W θ) * 1 + 1)) • ((1 / W θ) • K.curve θ) = (1 / (W θ + 1)) • K.curve θ
    rw [smul_smul]
    congr 1
    have hw := hW_ne θ
    have hw1 : W θ + 1 ≠ 0 := by linarith [hW_pos θ]
    have hw1' : 1 + W θ ≠ 0 := by linarith [hW_pos θ]
    have hw2 : (1 / W θ) * 1 + 1 ≠ 0 := by
      have : 0 < 1 / W θ := div_pos zero_lt_one (hW_pos θ)
      linarith
    field_simp [hw, hw1, hw1', hw2]
    ring
  obtain ⟨ε₂, hε₂_pos, h_iso_gen⟩ :=
    radial_contraction_and_c1_knot_isotopy K Λ hΛ_smooth hΛ_per hΛ_zero
  have h_per_int : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + k * (2 * Real.pi)) = f θ := by
    intro α f hf θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h_eq : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [h_eq, hf, ih]
    | pred n ih =>
      rw [Int.cast_neg, Int.cast_natCast] at ih
      have h_step : (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          θ + -(n : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [← hf (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)), h_step, ih]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr (le_of_lt h2pi_pos)⟩
  obtain ⟨θ_max, hθ_max_mem, hθ_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne hW_smooth.continuous.continuousOn
  let W_max : ℝ := W θ_max
  have hW_max_ge_one : 1 ≤ W_max := hW_ge_one θ_max
  have hW_max_pos : 0 < W_max := lt_of_lt_of_le zero_lt_one hW_max_ge_one
  have hW_le_max : ∀ θ : ℝ, W θ ≤ W_max := by
    intro θ
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let red : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hred_mem : red ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have hfl2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := mul_le_mul_of_nonneg_right hfl1 (le_of_lt h2pi_pos)
      have hm2 := mul_lt_mul_of_pos_right hfl2 h2pi_pos
      rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hm1 hm2
      exact ⟨by dsimp [red]; linarith, by dsimp [red]; linarith⟩
    have h_add : θ = red + (k : ℝ) * (2 * Real.pi) := by dsimp [red]; ring
    rw [h_add, h_per_int W hW_per red k]
    exact hθ_max_ge hred_mem
  let δ₀ : ℝ := min (1 / 2) (lam₀ / W_max)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hlam₀_pos hW_max_pos)
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_le_div : δ₀ ≤ lam₀ / W_max := min_le_right _ _
  have hδ₀_W_le : ∀ θ : ℝ, δ₀ * W θ ≤ lam₀ := by
    intro θ
    calc δ₀ * W θ
      _ ≤ δ₀ * W_max := mul_le_mul_of_nonneg_left (hW_le_max θ) (le_of_lt hδ₀_pos)
      _ ≤ (lam₀ / W_max) * W_max := mul_le_mul_of_nonneg_right hδ₀_le_div (le_of_lt hW_max_pos)
      _ = lam₀ := div_mul_cancel₀ lam₀ (ne_of_gt hW_max_pos)
  let K_disk : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ (3 - δ₀) ^ 2}
  have hK_disk_ne : K_disk.Nonempty :=
    ⟨(0, 0), by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ (3 - δ₀) ^ 2; nlinarith [sq_nonneg (3 - δ₀)]⟩
  have hK_disk_sub_open : K_disk ⊆ openDisk2 3 := by
    intro z hz
    dsimp [K_disk] at hz
    dsimp [openDisk2]
    nlinarith [hδ₀_pos, hδ₀_le_half]
  have hK_disk_compact : IsCompact K_disk := by
    have h_closed : IsClosed K_disk :=
      isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have h_sub_box : K_disk ⊆ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
      intro z hz
      dsimp [K_disk] at hz
      have h9 : z.1 ^ 2 + z.2 ^ 2 ≤ 9 := by nlinarith [hδ₀_pos, hδ₀_le_half]
      refine ⟨⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩,
              ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset h_closed h_sub_box
  have h_normSq4_cont : Continuous normSq4 :=
    (continuous_fst.norm.pow 2).add (continuous_snd.pow 2)
  have hg_norm_cont : ContinuousOn (fun z => normSq4 (g z)) K_disk :=
    h_normSq4_cont.comp_continuousOn (hg_smooth.continuousOn.mono hK_disk_sub_open)
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
    hK_disk_compact.exists_isMinOn hK_disk_ne hg_norm_cont
  let m_cone : ℝ := normSq4 (g z_min)
  have hm_cone_pos : 0 < m_cone := by
    have hne : g z_min ≠ 0 := hg_ne z_min (hK_disk_sub_open hz_min_mem)
    dsimp [m_cone, normSq4]
    by_contra hle
    have h1 : ‖(g z_min).1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(g z_min).1‖, sq_nonneg (g z_min).2]
    have h2 : (g z_min).2 = 0 := by nlinarith [sq_nonneg ‖(g z_min).1‖, sq_nonneg (g z_min).2]
    have h1' : (g z_min).1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    exact hne (Prod.ext h1' h2)
  let m_raw : ℝ := min ε₁ (min ε₂ (min ((2 / 3) * δ₀) (Real.sqrt m_cone)))
  have hm_raw_pos : 0 < m_raw :=
    lt_min hε₁_pos (lt_min hε₂_pos (lt_min (by positivity) (Real.sqrt_pos.mpr hm_cone_pos)))
  let ε : ℝ := (1 / 2) * m_raw
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt_raw : ε < m_raw := by dsimp [ε]; linarith
  have hε_lt1 : ε < ε₁ := lt_of_lt_of_le hε_lt_raw (min_le_left _ _)
  have hε_lt2 : ε < ε₂ :=
    lt_of_lt_of_le hε_lt_raw (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt_δ₀ : ε < (2 / 3) * δ₀ :=
    lt_of_lt_of_le hε_lt_raw
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_lt_sqrt : ε < Real.sqrt m_cone :=
    lt_of_lt_of_le hε_lt_raw
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hε_sq_lt_m : ε ^ 2 < m_cone := by
    have hsq : ε ^ 2 < (Real.sqrt m_cone) ^ 2 := by nlinarith [hε_pos]
    rwa [Real.sq_sqrt (le_of_lt hm_cone_pos)] at hsq
  obtain ⟨K_eps, hK_eps_curve, h_iso⟩ := h_iso_gen ε ⟨hε_pos, hε_lt2⟩
  let R : ℝ → ℝ := fun θ => 3 - (ε * σ (ε, θ)) / W θ
  have hR_smooth : ContDiff ℝ (⊤ : ℕ∞) R := by
    have hσ_eps : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => σ (ε, θ)) :=
      hσ_smooth.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.sub ((contDiff_const.mul hσ_eps).div hW_smooth hW_ne)
  have hR_per : ∀ θ : ℝ, R (θ + 2 * Real.pi) = R θ := by
    intro θ
    dsimp [R]
    rw [hσ_per ε θ, hW_per θ]
  have h_quot_bounds : ∀ θ : ℝ, 0 < (ε * σ (ε, θ)) / W θ ∧ (ε * σ (ε, θ)) / W θ < δ₀ := by
    intro θ
    have hσ_lo : 1 / 2 < σ (ε, θ) := (hσ_bounds ε θ).1
    have hσ_hi : σ (ε, θ) < 3 / 2 := (hσ_bounds ε θ).2
    have hnum_pos : 0 < ε * σ (ε, θ) := mul_pos hε_pos (by linarith)
    constructor
    · exact div_pos hnum_pos (hW_pos θ)
    · have h_le : (ε * σ (ε, θ)) / W θ ≤ ε * σ (ε, θ) :=
        div_le_self (le_of_lt hnum_pos) (hW_ge_one θ)
      have h_lt : ε * σ (ε, θ) < δ₀ := by nlinarith [hε_pos, hε_lt_δ₀, hσ_hi]
      exact lt_of_le_of_lt h_le h_lt
  have hR_gt_δ₀ : ∀ θ : ℝ, 3 - δ₀ < R θ := by
    intro θ
    have := (h_quot_bounds θ).2
    dsimp [R]
    linarith
  have hR_lt_3 : ∀ θ : ℝ, R θ < 3 := by
    intro θ
    have := (h_quot_bounds θ).1
    dsimp [R]
    linarith
  have hR_bounds : ∀ θ : ℝ, R θ ∈ Set.Ioo (5 / 2 : ℝ) 3 := by
    intro θ
    exact ⟨by linarith [hR_gt_δ₀ θ, hδ₀_le_half], hR_lt_3 θ⟩
  have h_gR : ∀ θ : ℝ, g (R θ * Real.cos θ, R θ * Real.sin θ) = ε • y_tilde (ε, θ) := by
    intro θ
    have hR_cone : R θ ∈ Set.Ioo (9 / 4 : ℝ) 3 :=
      ⟨by linarith [(hR_bounds θ).1], (hR_bounds θ).2⟩
    rw [hg_cone (R θ) hR_cone θ]
    have h_sub : 3 - R θ = (ε * σ (ε, θ)) / W θ := by dsimp [R]; ring
    rw [h_sub]
    exact hy_eq ε ⟨by linarith, hε_lt1⟩ θ
  have h_normSq4_smul : ∀ (c : ℝ) (q : R3 × ℝ), normSq4 (c • q) = c ^ 2 * normSq4 q := by
    intro c q
    dsimp [normSq4]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h_bdry_norm : ∀ θ : ℝ,
      normSq4 (g (R θ * Real.cos θ, R θ * Real.sin θ)) = ε ^ 2 ∧
      0 < (g (R θ * Real.cos θ, R θ * Real.sin θ)).2 := by
    intro θ
    rw [h_gR θ, h_normSq4_smul, (hy_unit ε θ).1, mul_one]
    exact ⟨rfl, mul_pos hε_pos (hy_unit ε θ).2⟩
  have h_bdry_knot : ∀ θ : ℝ,
      (mobiusUpper ((1 / ε) • g (R θ * Real.cos θ, R θ * Real.sin θ))).1 = K_eps.curve θ := by
    intro θ
    rw [h_gR θ, smul_smul, one_div_mul_cancel (ne_of_gt hε_pos), one_smul, hK_eps_curve]
    have hy_norm : ‖(y_tilde (ε, θ)).1‖ ^ 2 + (y_tilde (ε, θ)).2 ^ 2 = 1 := (hy_unit ε θ).1
    have hy_pos : 0 < (y_tilde (ε, θ)).2 := (hy_unit ε θ).2
    dsimp only [mobiusUpper, Λ]
    congr 1
    have h_den : ‖(y_tilde (ε, θ)).1‖ ^ 2 + ((y_tilde (ε, θ)).2 + 1) ^ 2 =
        2 * ((y_tilde (ε, θ)).2 + 1) := by linear_combination hy_norm
    rw [h_den]
    have hy1_ne : (y_tilde (ε, θ)).2 + 1 ≠ 0 := by linarith
    field_simp [hy1_ne]
  have h_polar_cos_sin : ∀ z : ℝ × ℝ,
      (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z
    rcases eq_or_ne z (0, 0) with rfl | hz
    · simp [polarRadius]
    have hr_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact hz (Prod.ext h1 h2)
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hr_sq
    unfold polarAngle
    split_ifs with hxpos hypos hxneg
    · rw [Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
        have hx_ne : z.1 ≠ 0 := ne_of_gt hxpos
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.1 ^ 2 := by
          field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hxpos)]
        rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hxpos]
    · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
      have h_eq : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
        have hy_ne : z.2 ≠ 0 := ne_of_gt hypos
        have h_inside : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 := by
          field_simp; ring
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hypos)]
        rfl
      rw [h_eq]
      ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hypos]
    · rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
      have hx_neg_pos : 0 < -z.1 := neg_pos.mpr hxneg
      have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
        have hx_ne : z.1 ≠ 0 := ne_of_lt hxneg
        have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / (-z.1) ^ 2 := by
          field_simp
        rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hx_neg_pos)]
        rfl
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
  have h_in : ∀ z : ℝ × ℝ, polarRadius z < R (polarAngle z) → ε ^ 2 < normSq4 (g z) := by
    intro z hr_lt
    set r := polarRadius z
    set θ := polarAngle z
    by_cases hr_le : r ≤ 3 - δ₀
    · have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
      have hz_mem : z ∈ K_disk := by
        dsimp [K_disk]
        have hsq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 :=
          (Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)).symm
        rw [hsq]
        nlinarith [hr_nonneg, hr_le]
      exact lt_of_lt_of_le hε_sq_lt_m (hz_min_le hz_mem)
    · have hr_gt : 3 - δ₀ < r := not_le.mp hr_le
      have hr_cone : r ∈ Set.Ioo (9 / 4 : ℝ) 3 :=
        ⟨by linarith [hr_gt, hδ₀_le_half], lt_trans hr_lt (hR_lt_3 θ)⟩
      have hz_eq : z = (r * Real.cos θ, r * Real.sin θ) := (h_polar_cos_sin z).symm
      rw [hz_eq, hg_cone r hr_cone θ]
      let s₀ : ℝ := ε * σ (ε, θ)
      let s : ℝ := (3 - r) * W θ
      have hs_div : s / W θ = 3 - r := mul_div_cancel_right₀ (3 - r) (hW_ne θ)
      rw [← hs_div]
      have hs₀_lt_s : s₀ < s := by
        have h3R : 3 - R θ < 3 - r := by linarith [hr_lt]
        have hm := mul_lt_mul_of_pos_right h3R (hW_pos θ)
        have h_simp : (3 - R θ) * W θ = s₀ := by
          dsimp [R, s₀]
          have hw := hW_ne θ
          field_simp [hw]
          ring
        rwa [h_simp] at hm
      have hs₀_mem : s₀ ∈ Set.Icc 0 lam₀ := by
        have hσ_lo : 1 / 2 < σ (ε, θ) := (hσ_bounds ε θ).1
        have hσ_hi : σ (ε, θ) < 3 / 2 := (hσ_bounds ε θ).2
        refine ⟨le_of_lt (mul_pos hε_pos (by linarith)), ?_⟩
        dsimp [s₀]
        nlinarith [hε_pos, hε_lt1, hε₁_lt, hlam₀_pos, hσ_hi]
      have hs_mem : s ∈ Set.Icc 0 lam₀ := by
        refine ⟨mul_nonneg (by linarith [hr_cone.2]) (le_of_lt (hW_pos θ)), ?_⟩
        have h3r_lt : 3 - r < δ₀ := by linarith [hr_gt]
        have hm := mul_lt_mul_of_pos_right h3r_lt (hW_pos θ)
        exact le_of_lt (lt_of_lt_of_le hm (hδ₀_W_le θ))
      have h_mono_lt : normSq4 (h ((s₀ / W θ) • (K.curve θ, 1))) <
          normSq4 (h ((s / W θ) • (K.curve θ, 1))) :=
        h_ray_mono θ hs₀_mem hs_mem hs₀_lt_s
      have h_lhs : normSq4 (h ((s₀ / W θ) • (K.curve θ, 1))) = ε ^ 2 := by
        dsimp only [s₀]
        rw [hy_eq ε ⟨by linarith, hε_lt1⟩ θ, h_normSq4_smul, (hy_unit ε θ).1, mul_one]
      rwa [h_lhs] at h_mono_lt
  have h_slice : K_eps.SmoothlySlice :=
    star_disk_mobius_slice_of_truncated_cone g R ε K_eps
      hg_smooth hg_inj hg_imm hR_smooth hR_per hR_bounds hε_pos h_in h_bdry_norm h_bdry_knot
  exact ⟨K_eps, h_slice, h_iso⟩


theorem smoothly_slice_iff_zero_trace_embeds (K : Knot) :
    K.SmoothlySlice ↔ ZeroTraceEmbedsInR4 K :=
by
  constructor
  · intro hK
    have h_col : HasVerticalCollarSliceDisk K := vertical_collar_of_smoothly_slice K hK
    obtain ⟨τ, f₀, f₂, h_data, h_disks⟩ := trace_charts_of_vertical_collar K h_col
    rcases h_data with ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hf₀, hf₂, h_glue, h_quot⟩
    have hγ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ => τ (θ, (1 / 2, 0))) :=
      hτ_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hγ₂_per : ∀ θ, τ (θ + 2 * Real.pi, (1 / 2, 0)) = τ (θ, (1 / 2, 0)) :=
      fun θ => hτ_per θ (1 / 2, 0)
    have h_lk : gaussLinking K.curve (fun θ => τ (θ, (1 / 2, 0))) = 0 :=
      gauss_linking_zero_of_disjoint_upper_disks K.curve (fun θ => τ (θ, (1 / 2, 0)))
        K.smooth K.periodic hγ₂_smooth hγ₂_per h_disks
    exact ⟨τ, f₀, f₂, ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, h_lk⟩,
      hf₀, hf₂, h_glue, h_quot⟩
  · intro h_trace
    obtain ⟨K_eps, h_slice_eps, h_iso⟩ := cone_truncation_slices_isotopic_knot K h_trace
    have h_col : HasVerticalCollarSliceDisk K_eps :=
      vertical_collar_of_smoothly_slice K_eps h_slice_eps
    have h_polar_cos_sin : ∀ z : ℝ × ℝ,
        (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
      intro z
      rcases eq_or_ne z (0, 0) with rfl | hz
      · simp [polarRadius]
      have hr_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        by_contra hle
        have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        exact hz (Prod.ext h1 h2)
      have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hr_sq
      unfold polarAngle
      split_ifs with hxpos hypos hxneg
      · rw [Real.cos_arctan, Real.sin_arctan]
        have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
          have hx_ne : z.1 ≠ 0 := ne_of_gt hxpos
          have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.1 ^ 2 := by
            field_simp
          rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hxpos)]
          rfl
        rw [h_eq]
        ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hxpos]
      · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
        have h_eq : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
          have hy_ne : z.2 ≠ 0 := ne_of_gt hypos
          have h_inside : 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 := by
            field_simp; ring
          rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hypos)]
          rfl
        rw [h_eq]
        ext <;> dsimp <;> field_simp [ne_of_gt hr_pos, ne_of_gt hypos]
      · rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan]
        have hx_neg_pos : 0 < -z.1 := neg_pos.mpr hxneg
        have h_eq : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
          have hx_ne : z.1 ≠ 0 := ne_of_lt hxneg
          have h_inside : 1 + (z.2 / z.1) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / (-z.1) ^ 2 := by
            field_simp
          rw [h_inside, Real.sqrt_div (le_of_lt hr_sq), Real.sqrt_sq (le_of_lt hx_neg_pos)]
          rfl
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
    have h_per_int : ∀ {α : Type} (f : ℝ → α), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
        ∀ (θ : ℝ) (k : ℤ), f (θ + k * (2 * Real.pi)) = f θ := by
      intro α f hf θ k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have h_eq : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast; ring
        rw [h_eq, hf, ih]
      | pred n ih =>
        rw [Int.cast_neg, Int.cast_natCast] at ih
        have h_step : (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
            θ + -(n : ℝ) * (2 * Real.pi) := by
          push_cast; ring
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
      have hk'' := mul_right_cancel₀ hI hk'
      exact_mod_cast hk''
    have h_polar_smooth : ∀ (F : ℝ × ℝ → R3 × ℝ),
        ContDiff ℝ (⊤ : ℕ∞) F →
        (∀ r θ, F (r, θ + 2 * Real.pi) = F (r, θ)) →
        ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun z => F (polarRadius z, polarAngle z)) z₀ := by
      intro F hF hF_per z₀ hz₀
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
              have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
              rw [← hinv, Real.arctan_inv_of_pos hq]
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
                have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
                have harc := Real.arctan_inv_of_neg hq
                rw [hinv] at harc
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
                have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
                have harc := Real.arctan_inv_of_neg hq
                rw [hinv] at harc
                rw [harc]
              · by_cases hxn : z.1 < 0
                · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
                  have hq : 0 < z.1 / z.2 := div_pos_of_neg_of_neg hxn hz
                  have hinv : (z.1 / z.2)⁻¹ = z.2 / z.1 := inv_div z.1 z.2
                  have harc := Real.arctan_inv_of_pos hq
                  rw [hinv] at harc
                  have h_ang : Real.pi + Real.arctan (z.2 / z.1) =
                      (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + 2 * Real.pi := by
                    linarith
                  rw [h_ang, hF_per]
                · simp only [polarAngle, hx, hnothy, hxn, ↓reduceIte]
            refine ContDiffAt.congr_of_eventuallyEq ?_ h_eq
            exact hF.contDiffAt.comp z₀ ((h_rad z₀ hz₀).prodMk
              (contDiffAt_const.sub ((contDiffAt_fst.div contDiffAt_snd (ne_of_lt hyneg)).arctan)))
    obtain ⟨Γ, hΓ_smooth, hΓ_per, hΓ_inj, hΓ_imm, hΓ_end⟩ := h_iso
    obtain ⟨D_vert, δ, hδ_pos, hδ_lt, hD_smooth, hD_inj, hD_imm, hD_pos, hD_vert⟩ := h_col
    let scale2 : ℝ × ℝ → ℝ × ℝ := fun z => (2 * z.1, 2 * z.2)
    let μ_ann : ℝ → ℝ := fun t => Real.smoothTransition ((t - 1 / 4) / (1 / 2))
    let F_outer : ℝ × ℝ → R3 × ℝ := fun p => (Γ (μ_ann (2 * (1 - p.1)), p.2), 2 * (1 - p.1))
    let D_inner : ℝ × ℝ → R3 × ℝ := fun z => ((D_vert (scale2 z)).1, (D_vert (scale2 z)).2 + 1)
    let D_final : ℝ × ℝ → R3 × ℝ := fun z =>
      if z.1 ^ 2 + z.2 ^ 2 < (9 / 16 : ℝ) ^ 2 then D_inner z
      else F_outer (polarRadius z, polarAngle z)
    have h_scale2_eq : scale2 = fun z : ℝ × ℝ => (2 : ℝ) • z := by
      ext z <;> simp [scale2]
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_outer := by
      have hμ : ContDiff ℝ (⊤ : ℕ∞) μ_ann :=
        Real.smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).div_const (1 / 2))
      have h_t : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => μ_ann (2 * (1 - p.1))) :=
        hμ.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))
      exact (hΓ_smooth.comp (h_t.prodMk contDiff_snd)).prodMk
        (contDiff_const.mul (contDiff_const.sub contDiff_fst))
    have hF_per : ∀ r θ, F_outer (r, θ + 2 * Real.pi) = F_outer (r, θ) := by
      intro r θ
      simp only [F_outer, hΓ_per]
    have hD_inner_smooth : ContDiff ℝ (⊤ : ℕ∞) D_inner := by
      have h2 : ContDiff ℝ (⊤ : ℕ∞) scale2 :=
        (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
      have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun z => D_vert (scale2 z)) := hD_smooth.comp h2
      exact hcomp.fst.prodMk (hcomp.snd.add contDiff_const)
    have h_overlap : ∀ z : ℝ × ℝ,
        ((1 - δ) / 2) ^ 2 < z.1 ^ 2 + z.2 ^ 2 →
        z.1 ^ 2 + z.2 ^ 2 < (5 / 8 : ℝ) ^ 2 →
        D_inner z = F_outer (polarRadius z, polarAngle z) := by
      intro z hlo hhi
      set ρ := polarRadius z
      set θ := polarAngle z
      have h1mδ_pos : 0 < (1 - δ) / 2 := by linarith
      have hρ_gt : (1 - δ) / 2 < ρ := (Real.lt_sqrt (le_of_lt h1mδ_pos)).mpr hlo
      have hρ_lt : ρ < 5 / 8 := (Real.sqrt_lt' (by norm_num)).mpr hhi
      have h2z : scale2 z = ((2 * ρ) * Real.cos θ, (2 * ρ) * Real.sin θ) := by
        have hp := h_polar_cos_sin z
        have hz1 : z.1 = ρ * Real.cos θ := (Prod.ext_iff.mp hp).1.symm
        have hz2 : z.2 = ρ * Real.sin θ := (Prod.ext_iff.mp hp).2.symm
        ext <;> dsimp [scale2] <;> [rw [hz1]; rw [hz2]] <;> ring
      have h2ρ_mem : 2 * ρ ∈ Set.Ioo (1 - δ) 2 := by constructor <;> linarith
      have h_in : D_inner z = (K_eps.curve θ, 2 * (1 - ρ)) := by
        dsimp only [D_inner]
        rw [h2z, hD_vert (2 * ρ) h2ρ_mem θ]
        refine Prod.ext rfl ?_
        dsimp; ring
      have hμ_one : μ_ann (2 * (1 - ρ)) = 1 := by
        apply Real.smoothTransition.one_of_one_le
        linarith
      have h_out : F_outer (ρ, θ) = (K_eps.curve θ, 2 * (1 - ρ)) := by
        dsimp only [F_outer]
        rw [hμ_one, (hΓ_end θ).2]
      rw [h_in, h_out]
    have h_eq_inner : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < (5 / 8 : ℝ) ^ 2 → D_final z = D_inner z := by
      intro z hz
      dsimp only [D_final]
      split_ifs with hcut
      · rfl
      · have hcut' : (9 / 16 : ℝ) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := not_lt.mp hcut
        have hlo : ((1 - δ) / 2) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by
          have h1 : (1 - δ) / 2 < 9 / 16 := by linarith
          have h2 : ((1 - δ) / 2) ^ 2 < (9 / 16 : ℝ) ^ 2 := by nlinarith
          linarith
        exact (h_overlap z hlo hz).symm
    have h_eq_outer : ∀ z : ℝ × ℝ, ((1 - δ) / 2) ^ 2 < z.1 ^ 2 + z.2 ^ 2 →
        D_final z = F_outer (polarRadius z, polarAngle z) := by
      intro z hz
      dsimp only [D_final]
      split_ifs with hcut
      · have hhi : z.1 ^ 2 + z.2 ^ 2 < (5 / 8 : ℝ) ^ 2 := by linarith
        exact h_overlap z hz hhi
      · rfl
    have h_polar_eval : ∀ r θ : ℝ, (1 - δ) / 2 < r →
        D_final (r * Real.cos θ, r * Real.sin θ) = F_outer (r, θ) := by
      intro r θ hr
      have hr_pos : 0 < r := by linarith
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = r ^ 2 := mul_one _
      have hgt : ((1 - δ) / 2) ^ 2 < (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
        rw [hsq]; nlinarith
      rw [h_eq_outer _ hgt]
      have hrad : polarRadius (r * Real.cos θ, r * Real.sin θ) = r := by
        unfold polarRadius
        rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
      have hp := h_polar_cos_sin (r * Real.cos θ, r * Real.sin θ)
      rw [hrad] at hp
      have hcos : Real.cos (polarAngle (r * Real.cos θ, r * Real.sin θ)) = Real.cos θ :=
        mul_left_cancel₀ (ne_of_gt hr_pos) (Prod.ext_iff.mp hp).1
      have hsin : Real.sin (polarAngle (r * Real.cos θ, r * Real.sin θ)) = Real.sin θ :=
        mul_left_cancel₀ (ne_of_gt hr_pos) (Prod.ext_iff.mp hp).2
      obtain ⟨k, hk⟩ := h_cos_sin_period _ θ hcos hsin
      rw [hrad, hk]
      exact h_per_int (fun s => F_outer (r, s)) (hF_per r) θ k
    refine ⟨D_final, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro z₀
      by_cases hlt : z₀.1 ^ 2 + z₀.2 ^ 2 < (5 / 8 : ℝ) ^ 2
      · have h_nhds : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (5 / 8 : ℝ) ^ 2} ∈ nhds z₀ :=
          (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
        have hev : D_final =ᶠ[nhds z₀] D_inner := by
          filter_upwards [h_nhds] with z hz using h_eq_inner z hz
        exact hD_inner_smooth.contDiffAt.congr_of_eventuallyEq hev
      · have hlt' : (5 / 8 : ℝ) ^ 2 ≤ z₀.1 ^ 2 + z₀.2 ^ 2 := not_lt.mp hlt
        have hgt : ((1 - δ) / 2) ^ 2 < z₀.1 ^ 2 + z₀.2 ^ 2 := by
          have h1 : (1 - δ) / 2 < 5 / 8 := by linarith
          have h2 : ((1 - δ) / 2) ^ 2 < (5 / 8 : ℝ) ^ 2 := by nlinarith
          linarith
        have hz₀_ne : z₀ ≠ (0, 0) := by
          intro h0; subst h0; norm_num at hlt'
        have h_nhds : {z : ℝ × ℝ | ((1 - δ) / 2) ^ 2 < z.1 ^ 2 + z.2 ^ 2} ∈ nhds z₀ :=
          (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mem_nhds hgt
        have hev : D_final =ᶠ[nhds z₀] (fun z => F_outer (polarRadius z, polarAngle z)) := by
          filter_upwards [h_nhds] with z hz using h_eq_outer z hz
        exact (h_polar_smooth F_outer hF_smooth hF_per z₀ hz₀_ne).congr_of_eventuallyEq hev
    · have h_gt_one : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < (1 / 2 : ℝ) ^ 2 → 1 < (D_final z).2 := by
        intro z hz
        rw [h_eq_inner z (by linarith)]
        dsimp only [D_inner]
        have h2z_mem : scale2 z ∈ openDisk2 1 := by
          dsimp [openDisk2, scale2]; nlinarith
        have hpos := hD_pos (scale2 z) h2z_mem
        linarith
      have h_le_one : ∀ z : ℝ × ℝ, (1 / 2 : ℝ) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 →
          (D_final z).2 ≤ 1 := by
        intro z hz
        have hgt : ((1 - δ) / 2) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by
          have h1 : (1 - δ) / 2 < 1 / 2 := by linarith
          have h2 : ((1 - δ) / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
          linarith
        rw [h_eq_outer z hgt]
        dsimp only [F_outer]
        have hρ : 1 / 2 ≤ polarRadius z := (Real.le_sqrt (by norm_num) (by linarith)).mpr hz
        linarith
      intro z₁ hz₁ z₂ hz₂ heq
      by_cases h1 : z₁.1 ^ 2 + z₁.2 ^ 2 < (1 / 2 : ℝ) ^ 2
      · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 < (1 / 2 : ℝ) ^ 2
        · rw [h_eq_inner z₁ (by linarith), h_eq_inner z₂ (by linarith)] at heq
          have heqD : D_vert (scale2 z₁) = D_vert (scale2 z₂) := by
            refine Prod.ext ?_ ?_
            · simpa [D_inner] using congrArg Prod.fst heq
            · have hsnd := congrArg Prod.snd heq
              dsimp only [D_inner] at hsnd
              linarith
          have hm1 : scale2 z₁ ∈ openDisk2 2 := by dsimp [openDisk2, scale2]; nlinarith
          have hm2 : scale2 z₂ ∈ openDisk2 2 := by dsimp [openDisk2, scale2]; nlinarith
          have hsc := hD_inj hm1 hm2 heqD
          have hsc1 := congrArg Prod.fst hsc
          have hsc2 := congrArg Prod.snd hsc
          dsimp [scale2] at hsc1 hsc2
          ext <;> linarith
        · exfalso
          have := h_gt_one z₁ h1
          have := h_le_one z₂ (not_lt.mp h2)
          rw [heq] at *
          linarith
      · by_cases h2 : z₂.1 ^ 2 + z₂.2 ^ 2 < (1 / 2 : ℝ) ^ 2
        · exfalso
          have := h_le_one z₁ (not_lt.mp h1)
          have := h_gt_one z₂ h2
          rw [heq] at *
          linarith
        · have h1' : (1 / 2 : ℝ) ^ 2 ≤ z₁.1 ^ 2 + z₁.2 ^ 2 := not_lt.mp h1
          have h2' : (1 / 2 : ℝ) ^ 2 ≤ z₂.1 ^ 2 + z₂.2 ^ 2 := not_lt.mp h2
          have hgt1 : ((1 - δ) / 2) ^ 2 < z₁.1 ^ 2 + z₁.2 ^ 2 := by
            have : ((1 - δ) / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
            linarith
          have hgt2 : ((1 - δ) / 2) ^ 2 < z₂.1 ^ 2 + z₂.2 ^ 2 := by
            have : ((1 - δ) / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
            linarith
          rw [h_eq_outer z₁ hgt1, h_eq_outer z₂ hgt2] at heq
          have hsnd := congrArg Prod.snd heq
          dsimp only [F_outer] at hsnd
          have hρ_eq : polarRadius z₁ = polarRadius z₂ := by linarith
          have hfst := congrArg Prod.fst heq
          dsimp only [F_outer] at hfst
          rw [hρ_eq] at hfst
          set t_star := μ_ann (2 * (1 - polarRadius z₂))
          have ht_mem : t_star ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
          have h2pi_pos : 0 < 2 * Real.pi := by positivity
          let red (θ : ℝ) : ℝ := θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
          have hred_mem : ∀ θ : ℝ, red θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
            intro θ
            dsimp [red]
            have hfl1 : (Int.floor (θ / (2 * Real.pi)) : ℝ) ≤ θ / (2 * Real.pi) :=
              Int.floor_le _
            have hfl2 : θ / (2 * Real.pi) < (Int.floor (θ / (2 * Real.pi)) : ℝ) + 1 :=
              Int.lt_floor_add_one _
            have hm1 := mul_le_mul_of_nonneg_right hfl1 (le_of_lt h2pi_pos)
            have hm2 := mul_lt_mul_of_pos_right hfl2 h2pi_pos
            rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hm1 hm2
            constructor <;> linarith
          have hred_Γ : ∀ θ : ℝ, Γ (t_star, red θ) = Γ (t_star, θ) := by
            intro θ
            have h_add : red θ + (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = θ := by
              dsimp [red]; ring
            conv_rhs => rw [← h_add]
            exact (h_per_int (fun s => Γ (t_star, s)) (hΓ_per t_star) (red θ) _).symm
          have hΓ_eq : Γ (t_star, red (polarAngle z₁)) = Γ (t_star, red (polarAngle z₂)) := by
            rw [hred_Γ, hred_Γ, hfst]
          have hred_eq : red (polarAngle z₁) = red (polarAngle z₂) :=
            hΓ_inj t_star ht_mem (hred_mem _) (hred_mem _) hΓ_eq
          have hdiff : ∃ m : ℤ, polarAngle z₁ = polarAngle z₂ + m * (2 * Real.pi) := by
            refine ⟨Int.floor (polarAngle z₁ / (2 * Real.pi)) -
                    Int.floor (polarAngle z₂ / (2 * Real.pi)), ?_⟩
            dsimp [red] at hred_eq
            push_cast
            linarith
          obtain ⟨m, hm⟩ := hdiff
          have hcos_eq : Real.cos (polarAngle z₁) = Real.cos (polarAngle z₂) := by
            rw [hm]
            exact h_per_int Real.cos Real.cos_add_two_pi (polarAngle z₂) m
          have hsin_eq : Real.sin (polarAngle z₁) = Real.sin (polarAngle z₂) := by
            rw [hm]
            exact h_per_int Real.sin Real.sin_add_two_pi (polarAngle z₂) m
          rw [← h_polar_cos_sin z₁, ← h_polar_cos_sin z₂, hρ_eq, hcos_eq, hsin_eq]
    · intro p hp
      by_cases hlt : p.1 ^ 2 + p.2 ^ 2 < (1 / 2 : ℝ) ^ 2
      · rw [h_eq_inner p (by linarith)]
        dsimp only [D_inner]
        have h2p : scale2 p ∈ openDisk2 1 := by dsimp [openDisk2, scale2]; nlinarith
        have hpos := hD_pos (scale2 p) h2p
        linarith
      · have hlt' : (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.mp hlt
        have hgt : ((1 - δ) / 2) ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
          have : ((1 - δ) / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
          linarith
        rw [h_eq_outer p hgt]
        dsimp only [F_outer]
        have hρ_le : polarRadius p ≤ 1 := Real.sqrt_le_one.mpr hp
        linarith
    · intro p hp
      by_cases hlt : p.1 ^ 2 + p.2 ^ 2 < (1 / 2 : ℝ) ^ 2
      · have hpos : 1 < (D_final p).2 := by
          rw [h_eq_inner p (by linarith)]
          dsimp only [D_inner]
          have h2p : scale2 p ∈ openDisk2 1 := by dsimp [openDisk2, scale2]; nlinarith
          have hp0 := hD_pos (scale2 p) h2p
          linarith
        constructor
        · intro h0; linarith
        · intro hcirc; dsimp [circle1] at hcirc; linarith
      · have hlt' : (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.mp hlt
        have hgt : ((1 - δ) / 2) ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
          have : ((1 - δ) / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
          linarith
        rw [h_eq_outer p hgt]
        dsimp only [F_outer, circle1]
        constructor
        · intro h0
          have hρ1 : polarRadius p = 1 := by linarith
          have hsq_nonneg : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
          have := congrArg (fun x => x ^ 2) hρ1
          dsimp [polarRadius] at this
          rwa [Real.sq_sqrt hsq_nonneg, one_pow] at this
        · intro h1
          have hρ1 : polarRadius p = 1 := by
            unfold polarRadius
            rw [h1, Real.sqrt_one]
          linarith
    · intro p hp
      by_cases hlt : p.1 ^ 2 + p.2 ^ 2 < (5 / 8 : ℝ) ^ 2
      · have h_nhds : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (5 / 8 : ℝ) ^ 2} ∈ nhds p :=
          (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hlt
        have hev : D_final =ᶠ[nhds p] D_inner := by
          filter_upwards [h_nhds] with z hz using h_eq_inner z hz
        have hfderiv_eq : fderiv ℝ D_final p = fderiv ℝ D_inner p :=
          Filter.EventuallyEq.fderiv_eq hev
        rw [hfderiv_eq]
        let shift : R3 × ℝ → R3 × ℝ := fun q => (q.1, q.2 + 1)
        have h_shift_fderiv : HasFDerivAt shift (ContinuousLinearMap.id ℝ (R3 × ℝ)) (D_vert (scale2 p)) := by
          have h1 : HasFDerivAt (fun q : R3 × ℝ => q.1) (ContinuousLinearMap.fst ℝ R3 ℝ) (D_vert (scale2 p)) :=
            hasFDerivAt_fst
          have h2 : HasFDerivAt (fun q : R3 × ℝ => q.2 + 1) (ContinuousLinearMap.snd ℝ R3 ℝ) (D_vert (scale2 p)) :=
            hasFDerivAt_snd.add_const 1
          exact h1.prodMk h2
        have h_scale_fderiv : HasFDerivAt scale2 ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
          rw [h_scale2_eq]
          exact (hasFDerivAt_id p).const_smul (2 : ℝ)
        have h_inner_fderiv : HasFDerivAt D_inner
            ((ContinuousLinearMap.id ℝ (R3 × ℝ)).comp
              ((fderiv ℝ D_vert (scale2 p)).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)))) p := by
          exact h_shift_fderiv.comp p
            ((hD_smooth.differentiable (by simp) (scale2 p)).hasFDerivAt.comp p h_scale_fderiv)
        rw [h_inner_fderiv.fderiv]
        intro v₁ v₂ hv
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply] at hv
        have h2p_mem : scale2 p ∈ openDisk2 2 := by dsimp [openDisk2, scale2]; nlinarith
        have hsmul := hD_imm (scale2 p) h2p_mem hv
        exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hsmul
      · have hlt' : (5 / 8 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.mp hlt
        let r₀ := polarRadius p
        let θ₀ := polarAngle p
        have hr₀_gt : (1 - δ) / 2 < r₀ := by
          have h1 : (1 - δ) / 2 < 5 / 8 := by linarith
          have h2 : ((1 - δ) / 2) ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith
          exact (Real.lt_sqrt (by linarith)).mpr h2
        have hr₀_pos : 0 < r₀ := by linarith
        let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
        have hΦ_pt : Φ (r₀, θ₀) = p := h_polar_cos_sin p
        have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
          (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
          (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
        have hD_diff : DifferentiableAt ℝ D_final p := by
          have hgt : ((1 - δ) / 2) ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
            have : ((1 - δ) / 2) ^ 2 < (5 / 8 : ℝ) ^ 2 := by nlinarith
            linarith
          have hp_ne : p ≠ (0, 0) := by intro h0; subst h0; norm_num at hlt'
          have h_nhds : {z : ℝ × ℝ | ((1 - δ) / 2) ^ 2 < z.1 ^ 2 + z.2 ^ 2} ∈ nhds p :=
            (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mem_nhds hgt
          have hev : D_final =ᶠ[nhds p] (fun z => F_outer (polarRadius z, polarAngle z)) := by
            filter_upwards [h_nhds] with z hz using h_eq_outer z hz
          exact ((h_polar_smooth F_outer hF_smooth hF_per p hp_ne).congr_of_eventuallyEq hev).differentiableAt (by simp)
        have h_comp_ev : (D_final ∘ Φ) =ᶠ[nhds (r₀, θ₀)] F_outer := by
          have h_open : {q : ℝ × ℝ | (1 - δ) / 2 < q.1} ∈ nhds (r₀, θ₀) :=
            (isOpen_lt continuous_const continuous_fst).mem_nhds hr₀_gt
          filter_upwards [h_open] with q hq
          exact h_polar_eval q.1 q.2 hq
        have h_fderiv_comp : (fderiv ℝ D_final p).comp (fderiv ℝ Φ (r₀, θ₀)) = fderiv ℝ F_outer (r₀, θ₀) := by
          have hc : fderiv ℝ (D_final ∘ Φ) (r₀, θ₀) = (fderiv ℝ D_final p).comp (fderiv ℝ Φ (r₀, θ₀)) := by
            rw [← hΦ_pt]
            exact fderiv_comp (r₀, θ₀) (by rw [hΦ_pt]; exact hD_diff) (hΦ_smooth.differentiable (by simp) _)
          rw [← hc]
          exact Filter.EventuallyEq.fderiv_eq h_comp_ev
        have hfst_at : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) :=
          hasFDerivAt_fst
        have hsnd_at : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) :=
          hasFDerivAt_snd
        have hΦ_fderiv_apply : ∀ w : ℝ × ℝ,
            fderiv ℝ Φ (r₀, θ₀) w =
              (w.1 * Real.cos θ₀ - r₀ * Real.sin θ₀ * w.2,
               w.1 * Real.sin θ₀ + r₀ * Real.cos θ₀ * w.2) := by
          have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
              ((Real.cos θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
               (r₀ * (-Real.sin θ₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
            have hc : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.2)
                ((-Real.sin θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
              exact (Real.hasDerivAt_cos θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
            exact (hfst_at.mul hc).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
          have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
              ((Real.sin θ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
               (r₀ * Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
            have hs : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2)
                ((Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
              exact (Real.hasDerivAt_sin θ₀).comp_hasFDerivAt (r₀, θ₀) hsnd_at
            exact (hfst_at.mul hs).congr_fderiv (ContinuousLinearMap.ext fun w => by simp; ring)
          intro w
          rw [(h1.prodMk h2).fderiv]
          ext <;> simp <;> ring
        have hΦ_surj : Function.Surjective (fderiv ℝ Φ (r₀, θ₀)) := by
          intro v
          refine ⟨(v.1 * Real.cos θ₀ + v.2 * Real.sin θ₀,
                   (-v.1 * Real.sin θ₀ + v.2 * Real.cos θ₀) / r₀), ?_⟩
          rw [hΦ_fderiv_apply]
          have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
          have hcs := Real.cos_sq_add_sin_sq θ₀
          ext <;> dsimp
          · field_simp [hr_ne]; linear_combination v.1 * hcs
          · field_simp [hr_ne]; linear_combination v.2 * hcs
        have hF_inj : Function.Injective (fderiv ℝ F_outer (r₀, θ₀)) := by
          intro w₁ w₂ hw
          have h_sub : fderiv ℝ F_outer (r₀, θ₀) (w₁ - w₂) = 0 := by
            rw [map_sub, hw, sub_self]
          set u := w₁ - w₂
          have h_snd_fderiv : HasFDerivAt (fun q : ℝ × ℝ => (F_outer q).2)
              ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) := by
            change HasFDerivAt (fun q : ℝ × ℝ => 2 * (1 - q.1)) _ (r₀, θ₀)
            have hc1 : HasFDerivAt (fun _ : ℝ × ℝ => (1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) (r₀, θ₀) :=
              hasFDerivAt_const (1 : ℝ) (r₀, θ₀)
            exact ((hc1.sub hfst_at).const_mul (2 : ℝ)).congr_fderiv
              (ContinuousLinearMap.ext fun w => by simp)
          have hF_diff : DifferentiableAt ℝ F_outer (r₀, θ₀) := hF_smooth.differentiable (by simp) _
          have hsnd_eq : (fderiv ℝ F_outer (r₀, θ₀) u).2 = -2 * u.1 := by
            have hcomp_snd : HasFDerivAt (fun q => (F_outer q).2)
                ((ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ F_outer (r₀, θ₀))) (r₀, θ₀) :=
              hasFDerivAt_snd.comp (r₀, θ₀) hF_diff.hasFDerivAt
            have := ContinuousLinearMap.ext_iff.mp (hcomp_snd.unique h_snd_fderiv) u
            simpa using this
          rw [h_sub] at hsnd_eq
          have hu1 : u.1 = 0 := by dsimp at hsnd_eq; linarith
          let γ_slice : ℝ → R3 := fun s => Γ (μ_ann (2 * (1 - r₀)), s)
          have h_slice_deriv : HasDerivAt (fun s => F_outer (r₀, s))
              (fderiv ℝ F_outer (r₀, θ₀) (0, 1)) θ₀ := by
            have hin : HasDerivAt (fun s : ℝ => (r₀, s)) (0, 1) θ₀ :=
              (hasDerivAt_const θ₀ r₀).prodMk (hasDerivAt_id θ₀)
            exact hF_diff.hasFDerivAt.comp_hasDerivAt θ₀ hin
          have h_slice_fst : HasDerivAt γ_slice ((fderiv ℝ F_outer (r₀, θ₀) (0, 1)).1) θ₀ := by
            change HasDerivAt (fun s => (F_outer (r₀, s)).1) _ θ₀
            exact hasFDerivAt_fst.comp_hasDerivAt θ₀ h_slice_deriv
          have h_deriv_eq : deriv γ_slice θ₀ = (fderiv ℝ F_outer (r₀, θ₀) (0, 1)).1 :=
            h_slice_fst.deriv
          have ht_mem : μ_ann (2 * (1 - r₀)) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
          have h_imm_ne : deriv γ_slice θ₀ ≠ 0 := hΓ_imm _ ht_mem θ₀
          have hu2_smul : fderiv ℝ F_outer (r₀, θ₀) u = u.2 • fderiv ℝ F_outer (r₀, θ₀) (0, 1) := by
            have hu_eq : u = u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [hu1]
            conv_lhs => rw [hu_eq]
            rw [map_smul]
          rw [h_sub] at hu2_smul
          have hfst0 : u.2 • deriv γ_slice θ₀ = 0 := by
            rw [h_deriv_eq]
            have := congrArg Prod.fst hu2_smul.symm
            simpa using this
          have hu2 : u.2 = 0 := (smul_eq_zero.mp hfst0).resolve_right h_imm_ne
          have hu0 : w₁ - w₂ = 0 := Prod.ext hu1 hu2
          exact sub_eq_zero.mp hu0
        intro v₁ v₂ hv
        obtain ⟨w₁, rfl⟩ := hΦ_surj v₁
        obtain ⟨w₂, rfl⟩ := hΦ_surj v₂
        have hw : fderiv ℝ F_outer (r₀, θ₀) w₁ = fderiv ℝ F_outer (r₀, θ₀) w₂ := by
          rw [← h_fderiv_comp]
          simpa using hv
        rw [hF_inj hw]
    · ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        dsimp only
        dsimp [circle1] at hp
        have hgt : ((1 - δ) / 2) ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
          rw [hp]
          have : (1 - δ) / 2 < 1 := by linarith
          nlinarith
        rw [h_eq_outer p hgt]
        have hρ1 : polarRadius p = 1 := by unfold polarRadius; rw [hp, Real.sqrt_one]
        have hμ0 : μ_ann (2 * (1 - 1)) = 0 := by
          apply Real.smoothTransition.zero_of_nonpos
          norm_num
        dsimp only [F_outer]
        rw [hρ1, hμ0, (hΓ_end (polarAngle p)).1]
        exact ⟨polarAngle p, rfl⟩
      · rintro ⟨θ, rfl⟩
        refine ⟨(Real.cos θ, Real.sin θ), ?_, ?_⟩
        · dsimp [circle1]; exact Real.cos_sq_add_sin_sq θ
        · dsimp only
          have h1gt : (1 - δ) / 2 < 1 := by linarith
          have := h_polar_eval 1 θ h1gt
          have hμ0 : μ_ann (2 * (1 - 1)) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
          have hfst := congrArg Prod.fst this
          dsimp only [F_outer] at hfst
          simp only [one_mul] at hfst
          rw [hμ0, (hΓ_end θ).1] at hfst
          exact hfst

