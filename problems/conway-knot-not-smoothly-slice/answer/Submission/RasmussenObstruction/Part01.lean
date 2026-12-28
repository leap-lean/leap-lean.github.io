import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem morse_critical_plane_slice_disk (Ktilde : Knot)
    (hCol : HasVerticalCollarSliceDisk Ktilde) :
    ∃ (Δ : ℝ × ℝ → R3 × ℝ) (δ₁ : ℝ) (Crits : Finset (ℝ × ℝ)) (ρ : ℝ),
      IsMorseCriticalPlaneDisk Ktilde Δ δ₁ Crits ρ :=
by
  have h_s1 :
      ∃ (h₀ : ℝ × ℝ → ℝ) (r₁ r_mid δ₂ δ_a : ℝ) (Δ_tilt : (ℝ × ℝ) → (ℝ × ℝ) → R3 × ℝ),
        0 < r₁ ∧ r₁ < r_mid ∧ r_mid < 1 - δ₂ ∧ 0 < δ₂ ∧ δ₂ < 1 / 2 ∧ 0 < δ_a ∧
        ContDiff ℝ (⊤ : ℕ∞) h₀ ∧
        ∀ a : ℝ × ℝ, dist a (0, 0) < δ_a →
          ContDiff ℝ (⊤ : ℕ∞) (Δ_tilt a) ∧
          Set.InjOn (Δ_tilt a) (openDisk2 (3 / 2)) ∧
          (∀ z ∈ openDisk2 (3 / 2), Function.Injective (fderiv ℝ (Δ_tilt a) z)) ∧
          (∀ z ∈ openDisk2 1, 0 < (Δ_tilt a z).2) ∧
          (∀ r ∈ Set.Ioo (1 - δ₂) (3 / 2), ∀ θ : ℝ,
            Δ_tilt a (r * Real.cos θ, r * Real.sin θ) = (Ktilde.curve θ, 1 - r)) ∧
          (∀ z ∈ openDisk2 r_mid, (Δ_tilt a z).2 = h₀ z + a.1 * z.1 + a.2 * z.2) ∧
          (∀ z ∈ disk2, r₁ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 → fderiv ℝ (Prod.snd ∘ Δ_tilt a) z ≠ 0) := by
    rcases hCol with ⟨D_vert, δ, hδ_pos, hδ_lt, hD_smooth, hD_inj, hD_imm, hD_pos, hD_col⟩
    let h₀ : ℝ × ℝ → ℝ := fun z => (D_vert z).2
    let δ₂ : ℝ := δ / 2
    let r₁ : ℝ := 1 - 3 * δ / 4
    let r_mid : ℝ := 1 - 5 * δ / 8
    let r₂ : ℝ := 1 - δ / 2
    have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
    have h1δ_lt_r₁ : 1 - δ < r₁ := by dsimp [r₁]; linarith
    have h1δ_lt_δ₂ : 1 - δ < 1 - δ₂ := by dsimp [δ₂]; linarith
    have hr₁_lt_mid : r₁ < r_mid := by dsimp [r₁, r_mid]; linarith
    have hrmid_lt_r₂ : r_mid < r₂ := by dsimp [r_mid, r₂]; linarith
    have hr₂_lt_one : r₂ < 1 := by dsimp [r₂]; linarith
    have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
    have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; linarith
    have hδ₂_lt : δ₂ < 1 / 2 := by dsimp [δ₂]; linarith
    have h_denom_pos : 0 < r₂ ^ 2 - r_mid ^ 2 := by nlinarith
    have hh₀_smooth : ContDiff ℝ (⊤ : ℕ∞) h₀ := contDiff_snd.comp hD_smooth

    let χ : ℝ × ℝ → ℝ := fun z =>
      1 - Real.smoothTransition ((z.1 ^ 2 + z.2 ^ 2 - r_mid ^ 2) / (r₂ ^ 2 - r_mid ^ 2))
    let φ₁ : ℝ × ℝ → ℝ := fun z => χ z * z.1
    let φ₂ : ℝ × ℝ → ℝ := fun z => χ z * z.2
    let ψ_a : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z => a.1 * φ₁ z + a.2 * φ₂ z
    let inl0 : ℝ →L[ℝ] R3 × ℝ := (0 : ℝ →L[ℝ] R3).prod (ContinuousLinearMap.id ℝ ℝ)
    let Δ_tilt : (ℝ × ℝ) → (ℝ × ℝ) → R3 × ℝ := fun a z => D_vert z + inl0 (ψ_a a z)

    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).div_const
          (r₂ ^ 2 - r_mid ^ 2)))
    have hφ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₁ := hχ_smooth.mul contDiff_fst
    have hφ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) φ₂ := hχ_smooth.mul contDiff_snd

    have hχ_one : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ r_mid ^ 2 → χ z = 1 := by
      intro z hz
      have h_le : (z.1 ^ 2 + z.2 ^ 2 - r_mid ^ 2) / (r₂ ^ 2 - r_mid ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h_denom_pos)
      simp [χ, Real.smoothTransition.zero_of_nonpos h_le]
    have hχ_zero : ∀ z : ℝ × ℝ, r₂ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 → χ z = 0 := by
      intro z hz
      have h_ge : 1 ≤ (z.1 ^ 2 + z.2 ^ 2 - r_mid ^ 2) / (r₂ ^ 2 - r_mid ^ 2) :=
        (le_div_iff₀ h_denom_pos).mpr (by linarith)
      simp [χ, Real.smoothTransition.one_of_one_le h_ge]
    have hχ_bounds : ∀ z : ℝ × ℝ, 0 ≤ χ z ∧ χ z ≤ 1 := by
      intro z
      have h0 := Real.smoothTransition.nonneg ((z.1 ^ 2 + z.2 ^ 2 - r_mid ^ 2) / (r₂ ^ 2 - r_mid ^ 2))
      have h1 := Real.smoothTransition.le_one ((z.1 ^ 2 + z.2 ^ 2 - r_mid ^ 2) / (r₂ ^ 2 - r_mid ^ 2))
      dsimp only [χ]
      constructor <;> linarith

    have h_compact_disk : ∀ R : ℝ, 0 ≤ R → IsCompact {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} := by
      intro R hR
      apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) R)
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro z hz
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        simp only [Real.norm_eq_abs, max_le_iff]
        have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 := hz
        exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

    have h_polar : ∀ z : ℝ × ℝ,
        ∃ θ : ℝ, (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.cos θ,
                  Real.sqrt (z.1 ^ 2 + z.2 ^ 2) * Real.sin θ) = z := by
      intro z
      let w : ℂ := ⟨z.1, z.2⟩
      have hw : ‖w‖ = Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_mk]
        ring_nf
      refine ⟨w.arg, Prod.ext ?_ ?_⟩
      · simpa [hw, w] using Complex.norm_mul_cos_arg w
      · simpa [hw, w] using Complex.norm_mul_sin_arg w

    let K_big : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2}
    have hKbig_compact : IsCompact K_big := h_compact_disk (5 / 4) (by norm_num)
    have hKbig_conv : Convex ℝ K_big := by
      intro x hx y hy α β hα hβ hαβ
      change (α * x.1 + β * y.1) ^ 2 + (α * x.2 + β * y.2) ^ 2 ≤ (5 / 4 : ℝ) ^ 2
      have hid : (α * x.1 + β * y.1) ^ 2 + (α * x.2 + β * y.2) ^ 2 =
          α * (α + β) * (x.1 ^ 2 + x.2 ^ 2) + β * (α + β) * (y.1 ^ 2 + y.2 ^ 2) -
          α * β * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
      rw [hid, hαβ]
      have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := hx
      have hy' : y.1 ^ 2 + y.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := hy
      have h_nn : 0 ≤ α * β * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) :=
        mul_nonneg (mul_nonneg hα hβ) (by positivity)
      nlinarith
    have hKbig_sub : K_big ⊆ openDisk2 2 := by
      intro z hz
      change z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2
      have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := hz
      linarith

    have h_imm_exists : ∃ c_imm : ℝ, 0 < c_imm ∧
        ∀ z ∈ K_big, ∀ v : ℝ × ℝ, c_imm * ‖v‖ ≤ ‖fderiv ℝ D_vert z v‖ := by
      let Sph : Set (ℝ × ℝ) := Metric.sphere (0 : ℝ × ℝ) 1
      have hKS_compact : IsCompact (K_big ×ˢ Sph) := hKbig_compact.prod (isCompact_sphere 0 1)
      have hKS_ne : (K_big ×ˢ Sph).Nonempty :=
        ⟨((0, 0), (1, 0)), by norm_num [K_big], by simp [Sph, Prod.norm_def]⟩
      have h_imm_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖fderiv ℝ D_vert p.1 p.2‖) :=
        ((hD_smooth.contDiff_fderiv_apply
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous).norm
      obtain ⟨p_imm, hp_imm_mem, hp_imm_min⟩ :=
        hKS_compact.exists_isMinOn hKS_ne h_imm_cont.continuousOn
      refine ⟨‖fderiv ℝ D_vert p_imm.1 p_imm.2‖, ?_, ?_⟩
      · apply norm_pos_iff.mpr
        intro hzero
        have hv_norm : ‖p_imm.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp_imm_mem.2
        have hv_eq : p_imm.2 = 0 :=
          hD_imm p_imm.1 (hKbig_sub hp_imm_mem.1) (by rw [hzero, map_zero])
        simp [hv_eq] at hv_norm
      · intro z hz v
        by_cases hv : v = 0
        · simp [hv]
        · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : ℝ × ℝ := ‖v‖⁻¹ • v
          have hu : u ∈ Sph := by
            rw [mem_sphere_zero_iff_norm]
            simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hvn)]
          have hmin : ‖fderiv ℝ D_vert p_imm.1 p_imm.2‖ ≤ ‖fderiv ℝ D_vert z u‖ :=
            isMinOn_iff.mp hp_imm_min (z, u) ⟨hz, hu⟩
          rw [show fderiv ℝ D_vert z u = ‖v‖⁻¹ • fderiv ℝ D_vert z v from map_smul _ _ _,
            norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn)] at hmin
          have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt hvn)
          rw [mul_comm ‖v‖ _] at hmul
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hvn), one_mul] at hmul
    rcases h_imm_exists with ⟨c_imm, hc_imm_pos, hc_imm_le⟩

    have h_df_cont : Continuous (fun z : ℝ × ℝ => fderiv ℝ D_vert z) :=
      (hD_smooth.fderiv_right (m := 0) (by simp)).continuous
    obtain ⟨r₀, hr₀_pos, hr₀_uc⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hKbig_compact.uniformContinuousOn_of_continuous h_df_cont.continuousOn)
        (c_imm / 2) (by linarith)
    have h_near : ∀ x ∈ K_big, ∀ y ∈ K_big, dist x y < r₀ →
        (c_imm / 2) * ‖y - x‖ ≤ ‖D_vert y - D_vert x‖ := by
      intro x hx y hy hxy
      let s : Set (ℝ × ℝ) := segment ℝ x y
      have hs_sub : s ⊆ K_big := hKbig_conv.segment_subset hx hy
      have h_diff_le : ∀ w ∈ s, ‖fderiv ℝ D_vert w - fderiv ℝ D_vert x‖ ≤ c_imm / 2 := by
        intro w hw
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hwx : a • x + b • y - x = b • (y - x) := by
          calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
            _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
        have hdist_wx : dist (a • x + b • y) x < r₀ := by
          rw [dist_eq_norm, hwx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
          have hb1 : b ≤ 1 := by linarith
          have hdist_xy : ‖y - x‖ < r₀ := by rwa [← dist_eq_norm, dist_comm]
          exact lt_of_le_of_lt (by nlinarith [norm_nonneg (y - x)]) hdist_xy
        rw [← dist_eq_norm]
        exact le_of_lt (hr₀_uc (a • x + b • y) (hs_sub ⟨a, b, ha, hb, hab, rfl⟩) x hx hdist_wx)
      have h_mvt : ‖D_vert y - D_vert x - fderiv ℝ D_vert x (y - x)‖ ≤ (c_imm / 2) * ‖y - x‖ :=
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (fun w _ => ((hD_smooth.differentiable (by simp)) w).hasFDerivAt.hasFDerivWithinAt)
          h_diff_le (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      have h1 : c_imm * ‖y - x‖ ≤ ‖fderiv ℝ D_vert x (y - x)‖ := hc_imm_le x hx (y - x)
      have h2 : ‖fderiv ℝ D_vert x (y - x)‖ ≤
          ‖D_vert y - D_vert x - fderiv ℝ D_vert x (y - x)‖ + ‖D_vert y - D_vert x‖ := by
        calc ‖fderiv ℝ D_vert x (y - x)‖
            = ‖(fderiv ℝ D_vert x (y - x) - (D_vert y - D_vert x)) + (D_vert y - D_vert x)‖ := by
                congr 1; abel
          _ ≤ ‖fderiv ℝ D_vert x (y - x) - (D_vert y - D_vert x)‖ + ‖D_vert y - D_vert x‖ :=
                norm_add_le _ _
          _ = ‖D_vert y - D_vert x - fderiv ℝ D_vert x (y - x)‖ + ‖D_vert y - D_vert x‖ := by
                rw [norm_sub_rev]
      linarith

    let F_far : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (K_big ×ˢ K_big) ∩ {p | r₀ ≤ dist p.1 p.2}
    have hFfar_compact : IsCompact F_far :=
      (hKbig_compact.prod hKbig_compact).inter_right
        (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    have h_lip_exists : ∃ c_lip : ℝ, 0 < c_lip ∧
        ∀ x ∈ K_big, ∀ y ∈ K_big, c_lip * ‖y - x‖ ≤ ‖D_vert y - D_vert x‖ := by
      by_cases hne : F_far.Nonempty
      · let q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => ‖D_vert p.2 - D_vert p.1‖ / ‖p.2 - p.1‖
        have hq_cont : ContinuousOn q F_far := by
          apply ContinuousOn.div
          · exact (((hD_smooth.continuous.comp continuous_snd).sub
              (hD_smooth.continuous.comp continuous_fst)).norm).continuousOn
          · exact ((continuous_snd.sub continuous_fst).norm).continuousOn
          · intro p hp
            have hdist : r₀ ≤ dist p.1 p.2 := hp.2
            rw [dist_comm, dist_eq_norm] at hdist
            linarith
        obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hFfar_compact.exists_isMinOn hne hq_cont
        have hp₀_pos : 0 < q p₀ := by
          dsimp [q]
          have hden : 0 < ‖p₀.2 - p₀.1‖ := by
            have hdist : r₀ ≤ dist p₀.1 p₀.2 := hp₀_mem.2
            rw [dist_comm, dist_eq_norm] at hdist
            linarith
          apply div_pos _ hden
          apply norm_pos_iff.mpr
          rw [sub_ne_zero]
          intro heq
          have hxy : p₀.2 = p₀.1 := hD_inj (hKbig_sub hp₀_mem.1.2) (hKbig_sub hp₀_mem.1.1) heq
          simp [hxy] at hden
        refine ⟨min (c_imm / 2) (q p₀), lt_min (by linarith) hp₀_pos, ?_⟩
        intro x hx y hy
        by_cases hlt : dist x y < r₀
        · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
            (h_near x hx y hy hlt)
        · have hge : r₀ ≤ dist x y := not_lt.mp hlt
          have hden : 0 < ‖y - x‖ := by
            rw [dist_comm, dist_eq_norm] at hge
            linarith
          have hq_le : q p₀ ≤ ‖D_vert y - D_vert x‖ / ‖y - x‖ :=
            isMinOn_iff.mp hp₀_min (x, y) ⟨⟨hx, hy⟩, hge⟩
          have h1 : q p₀ * ‖y - x‖ ≤ ‖D_vert y - D_vert x‖ := (le_div_iff₀ hden).mp hq_le
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)) h1
      · refine ⟨c_imm / 2, by linarith, ?_⟩
        intro x hx y hy
        have hlt : dist x y < r₀ := by
          by_contra hge
          exact hne ⟨(x, y), ⟨hx, hy⟩, not_lt.mp hge⟩
        exact h_near x hx y hy hlt
    rcases h_lip_exists with ⟨c_lip, hc_lip_pos, hc_lip_le⟩

    have hm₀_exists : ∃ m₀ : ℝ, 0 < m₀ ∧
        ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ r₂ ^ 2 → m₀ ≤ h₀ z := by
      let K_r₂ : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ r₂ ^ 2}
      have hKr₂_compact : IsCompact K_r₂ := h_compact_disk r₂ (le_of_lt hr₂_pos)
      have hKr₂_ne : K_r₂.Nonempty := ⟨(0, 0), by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ r₂ ^ 2; nlinarith⟩
      obtain ⟨z_m0, hzm0_mem, hzm0_min⟩ :=
        hKr₂_compact.exists_isMinOn hKr₂_ne hh₀_smooth.continuous.continuousOn
      refine ⟨h₀ z_m0, ?_, fun z hz => isMinOn_iff.mp hzm0_min z hz⟩
      apply hD_pos z_m0
      change z_m0.1 ^ 2 + z_m0.2 ^ 2 < 1 ^ 2
      have hz : z_m0.1 ^ 2 + z_m0.2 ^ 2 ≤ r₂ ^ 2 := hzm0_mem
      nlinarith
    rcases hm₀_exists with ⟨m₀, hm₀_pos, hzm0_min⟩

    have hMφ_exists : ∃ M_φ : ℝ, 0 < M_φ ∧
        ∀ z ∈ K_big, ‖fderiv ℝ φ₁ z‖ + ‖fderiv ℝ φ₂ z‖ ≤ M_φ := by
      have hKbig_ne : K_big.Nonempty := ⟨(0, 0), by norm_num [K_big]⟩
      let φ_bound_fn : ℝ × ℝ → ℝ := fun z => ‖fderiv ℝ φ₁ z‖ + ‖fderiv ℝ φ₂ z‖ + 1
      have hφ_bound_cont : Continuous φ_bound_fn :=
        (((hφ₁_smooth.fderiv_right (m := 0) (by simp)).continuous.norm).add
          ((hφ₂_smooth.fderiv_right (m := 0) (by simp)).continuous.norm)).add continuous_const
      obtain ⟨z_M, hzM_mem, hzM_max⟩ :=
        hKbig_compact.exists_isMaxOn hKbig_ne hφ_bound_cont.continuousOn
      refine ⟨φ_bound_fn z_M, ?_, ?_⟩
      · have h0 : φ_bound_fn (0, 0) ≤ φ_bound_fn z_M :=
          isMaxOn_iff.mp hzM_max (0, 0) (by norm_num [K_big])
        dsimp [φ_bound_fn] at h0
        linarith [norm_nonneg (fderiv ℝ φ₁ (0, 0)), norm_nonneg (fderiv ℝ φ₂ (0, 0))]
      · intro z hz
        have hle : φ_bound_fn z ≤ φ_bound_fn z_M := isMaxOn_iff.mp hzM_max z hz
        dsimp [φ_bound_fn] at hle
        linarith
    rcases hMφ_exists with ⟨M_φ, hMφ_pos, hMφ_ge⟩

    have hδa_exists : ∃ δ_a : ℝ, 0 < δ_a ∧
        δ_a ≤ m₀ / 4 ∧ δ_a ≤ min c_imm c_lip / (4 * M_φ) ∧ δ_a ≤ r₁ / (4 * M_φ) := by
      refine ⟨min (m₀ / 4) (min (min c_imm c_lip / (4 * M_φ)) (r₁ / (4 * M_φ))), ?_,
        min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
      positivity
    rcases hδa_exists with ⟨δ_a, hδa_pos, hδa_m0, hδa_imm_lip, hδa_r1⟩

    refine ⟨h₀, r₁, r_mid, δ₂, δ_a, Δ_tilt, hr₁_pos, hr₁_lt_mid, hrmid_lt_r₂,
      hδ₂_pos, hδ₂_lt, hδa_pos, hh₀_smooth, ?_⟩
    intro a ha_dist
    have ha_norm : ‖a‖ < δ_a := by
      simpa [show ((0, 0) : ℝ × ℝ) = 0 from rfl, dist_zero_right] using ha_dist
    have ha_m0 : ‖a‖ < m₀ / 4 := lt_of_lt_of_le ha_norm hδa_m0
    have ha_imm_lip : ‖a‖ < min c_imm c_lip / (4 * M_φ) := lt_of_lt_of_le ha_norm hδa_imm_lip
    have ha_r1 : ‖a‖ < r₁ / (4 * M_φ) := lt_of_lt_of_le ha_norm hδa_r1
    have haM_imm : ‖a‖ * M_φ ≤ c_imm / 2 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * M_φ)).mp ha_imm_lip
      have h2 : min c_imm c_lip ≤ c_imm := min_le_left _ _
      linarith
    have haM_lip : ‖a‖ * M_φ ≤ c_lip / 2 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * M_φ)).mp ha_imm_lip
      have h2 : min c_imm c_lip ≤ c_lip := min_le_right _ _
      linarith
    have haM_r1 : ‖a‖ * M_φ ≤ r₁ / 2 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * M_φ)).mp ha_r1
      linarith

    have hψa_smooth : ContDiff ℝ (⊤ : ℕ∞) (ψ_a a) :=
      (contDiff_const.mul hφ₁_smooth).add (contDiff_const.mul hφ₂_smooth)
    have hΔ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Δ_tilt a) :=
      hD_smooth.add (inl0.contDiff.comp hψa_smooth)

    have hψa_fderiv_le : ∀ z ∈ K_big, ‖fderiv ℝ (ψ_a a) z‖ ≤ ‖a‖ * M_φ := by
      intro z hz
      have hd1 : DifferentiableAt ℝ φ₁ z := (hφ₁_smooth.differentiable (by simp)) z
      have hd2 : DifferentiableAt ℝ φ₂ z := (hφ₂_smooth.differentiable (by simp)) z
      have hf_eq : fderiv ℝ (ψ_a a) z = a.1 • fderiv ℝ φ₁ z + a.2 • fderiv ℝ φ₂ z :=
        ((hd1.hasFDerivAt.const_smul a.1).add (hd2.hasFDerivAt.const_smul a.2)).fderiv
      rw [hf_eq]
      have ha1 : |a.1| ≤ ‖a‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have ha2 : |a.2| ≤ ‖a‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      have hM_le : ‖fderiv ℝ φ₁ z‖ + ‖fderiv ℝ φ₂ z‖ ≤ M_φ := hMφ_ge z hz
      calc ‖a.1 • fderiv ℝ φ₁ z + a.2 • fderiv ℝ φ₂ z‖
          ≤ ‖a.1 • fderiv ℝ φ₁ z‖ + ‖a.2 • fderiv ℝ φ₂ z‖ := norm_add_le _ _
        _ = |a.1| * ‖fderiv ℝ φ₁ z‖ + |a.2| * ‖fderiv ℝ φ₂ z‖ := by
            simp [norm_smul]
        _ ≤ ‖a‖ * ‖fderiv ℝ φ₁ z‖ + ‖a‖ * ‖fderiv ℝ φ₂ z‖ := by
            gcongr
        _ ≤ ‖a‖ * M_φ := by nlinarith [norm_nonneg a]

    have hψa_lip : ∀ x ∈ K_big, ∀ y ∈ K_big, ‖ψ_a a y - ψ_a a x‖ ≤ (‖a‖ * M_φ) * ‖y - x‖ :=
      fun x hx y hy =>
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun w _ => ((hψa_smooth.differentiable (by simp)) w).hasFDerivAt.hasFDerivWithinAt)
          hψa_fderiv_le hKbig_conv hx hy

    have hinl0_norm : ∀ s : ℝ, ‖inl0 s‖ = ‖s‖ := by
      intro s
      simp [inl0, Prod.norm_def]

    have h_pos_disk : ∀ z ∈ openDisk2 1, 0 < (Δ_tilt a z).2 := by
      intro z hz
      have hz_lt1 : z.1 ^ 2 + z.2 ^ 2 < 1 := by simpa [openDisk2] using hz
      by_cases h_le : z.1 ^ 2 + z.2 ^ 2 ≤ r₂ ^ 2
      · have hm_le : m₀ ≤ h₀ z := hzm0_min z h_le
        have hz1 : |z.1| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hz2 : |z.2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have ha1 : |a.1| ≤ ‖a‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have ha2 : |a.2| ≤ ‖a‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        have ⟨hχ0, hχ1⟩ := hχ_bounds z
        have hψ_abs : |ψ_a a z| ≤ 2 * ‖a‖ := by
          dsimp [ψ_a, φ₁, φ₂]
          have hχz1 : χ z * |z.1| ≤ 1 := by nlinarith [abs_nonneg z.1]
          have hχz2 : χ z * |z.2| ≤ 1 := by nlinarith [abs_nonneg z.2]
          have h1 : |a.1 * (χ z * z.1)| ≤ ‖a‖ := by
            rw [abs_mul, abs_mul, abs_of_nonneg hχ0]
            nlinarith [abs_nonneg a.1, mul_nonneg hχ0 (abs_nonneg z.1)]
          have h2 : |a.2 * (χ z * z.2)| ≤ ‖a‖ := by
            rw [abs_mul, abs_mul, abs_of_nonneg hχ0]
            nlinarith [abs_nonneg a.2, mul_nonneg hχ0 (abs_nonneg z.2)]
          exact le_trans (abs_add_le _ _) (by linarith)
        have hψ_lo := (abs_le.mp hψ_abs).1
        change 0 < h₀ z + ψ_a a z
        linarith
      · have h_gt : r₂ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := le_of_not_ge h_le
        have hχ0 := hχ_zero z h_gt
        change 0 < (D_vert z).2 + (a.1 * (χ z * z.1) + a.2 * (χ z * z.2))
        rw [hχ0]
        simpa using hD_pos z hz

    have h_nonneg_disk2 : ∀ z ∈ disk2, 0 ≤ (Δ_tilt a z).2 := by
      intro z hz
      have hz_le1 : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz
      rcases lt_or_eq_of_le hz_le1 with hlt | heq
      · exact le_of_lt (h_pos_disk z (by simpa [openDisk2] using hlt))
      · have hχ0 : χ z = 0 := hχ_zero z (by nlinarith [hr₂_lt_one, hr₂_pos])
        obtain ⟨θ, hθ⟩ := h_polar z
        have h_sqrt1 : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = 1 := by rw [heq, Real.sqrt_one]
        rw [h_sqrt1] at hθ
        have hcol1 := hD_col 1 ⟨by linarith, by norm_num⟩ θ
        rw [hθ] at hcol1
        change 0 ≤ (D_vert z).2 + (a.1 * (χ z * z.1) + a.2 * (χ z * z.2))
        rw [hχ0, hcol1]
        norm_num

    have h_outside : ∀ u ∈ openDisk2 (3 / 2), ∀ v ∈ openDisk2 (3 / 2),
        u ∉ K_big → Δ_tilt a u = Δ_tilt a v → u = v := by
      intro u hu v hv hu_out huv
      have hu_gt : (5 / 4 : ℝ) ^ 2 < u.1 ^ 2 + u.2 ^ 2 := not_le.mp hu_out
      have hu_lt : u.1 ^ 2 + u.2 ^ 2 < (3 / 2 : ℝ) ^ 2 := hu
      let ru : ℝ := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
      have hru_gt : 5 / 4 < ru := by
        dsimp [ru]
        rw [show (5 / 4 : ℝ) = Real.sqrt ((5 / 4 : ℝ) ^ 2) by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) hu_gt
      have hru_lt : ru < 3 / 2 := by
        dsimp [ru]
        rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) by norm_num]
        exact Real.sqrt_lt_sqrt (by positivity) hu_lt
      obtain ⟨θu, hθu⟩ := h_polar u
      have hχu : χ u = 0 := hχ_zero u (by nlinarith [hr₂_lt_one, hr₂_pos])
      have hu_eq : Δ_tilt a u = D_vert u := by
        simp [Δ_tilt, inl0, ψ_a, φ₁, φ₂, hχu]
      have hu_col : D_vert u = (Ktilde.curve θu, 1 - ru) := by
        rw [← hθu]
        exact hD_col ru ⟨by linarith, by linarith⟩ θu
      have hv_snd_neg : (Δ_tilt a v).2 < 0 := by
        rw [← huv, hu_eq, hu_col]
        linarith
      have hv_not_disk2 : v ∉ disk2 := by
        intro hv_in
        linarith [h_nonneg_disk2 v hv_in]
      have hv_gt1 : 1 < v.1 ^ 2 + v.2 ^ 2 := not_le.mp hv_not_disk2
      have hχv : χ v = 0 := hχ_zero v (by nlinarith [hr₂_lt_one, hr₂_pos])
      have hv_eq : Δ_tilt a v = D_vert v := by
        simp [Δ_tilt, inl0, ψ_a, φ₁, φ₂, hχv]
      rw [hu_eq, hv_eq] at huv
      have h_sub32 : openDisk2 (3 / 2) ⊆ openDisk2 2 := by
        intro w hw; change w.1 ^ 2 + w.2 ^ 2 < 2 ^ 2
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (3 / 2 : ℝ) ^ 2 := hw
        linarith
      exact hD_inj (h_sub32 hu) (h_sub32 hv) huv

    refine ⟨hΔ_smooth, ?_, ?_, h_pos_disk, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxK : x ∈ K_big
      · by_cases hyK : y ∈ K_big
        · have h_zero : (D_vert y - D_vert x) + inl0 (ψ_a a y - ψ_a a x) = 0 := by
            rw [map_sub]
            calc (D_vert y - D_vert x) + (inl0 (ψ_a a y) - inl0 (ψ_a a x))
                = (D_vert y + inl0 (ψ_a a y)) - (D_vert x + inl0 (ψ_a a x)) := by abel
              _ = 0 := sub_eq_zero.mpr hxy.symm
          have h_sub_eq : D_vert y - D_vert x = -(inl0 (ψ_a a y - ψ_a a x)) :=
            eq_neg_of_add_eq_zero_left h_zero
          have h1 : c_lip * ‖y - x‖ ≤ ‖D_vert y - D_vert x‖ := hc_lip_le x hxK y hyK
          rw [h_sub_eq, norm_neg, hinl0_norm] at h1
          have h2 : ‖ψ_a a y - ψ_a a x‖ ≤ (‖a‖ * M_φ) * ‖y - x‖ := hψa_lip x hxK y hyK
          have h3 : (c_lip / 2) * ‖y - x‖ ≤ 0 := by nlinarith [norm_nonneg (y - x)]
          have hyx0 : ‖y - x‖ ≤ 0 := nonpos_of_mul_nonpos_right h3 (by linarith)
          exact (sub_eq_zero.mp (norm_le_zero_iff.mp hyx0)).symm
        · exact (h_outside y hy x hx hyK hxy.symm).symm
      · exact h_outside x hx y hy hxK hxy
    · intro z hz u v huv
      by_cases hzK : z ∈ K_big
      · have hdD : DifferentiableAt ℝ D_vert z := (hD_smooth.differentiable (by simp)) z
        have hdψ : DifferentiableAt ℝ (ψ_a a) z := (hψa_smooth.differentiable (by simp)) z
        have hf_eq : fderiv ℝ (Δ_tilt a) z = fderiv ℝ D_vert z + inl0.comp (fderiv ℝ (ψ_a a) z) :=
          (hdD.hasFDerivAt.add (inl0.hasFDerivAt.comp z hdψ.hasFDerivAt)).fderiv
        have h_zero : fderiv ℝ (Δ_tilt a) z (u - v) = 0 := by rw [map_sub, huv, sub_self]
        rw [hf_eq, add_apply, ContinuousLinearMap.comp_apply] at h_zero
        have h_eq_neg : fderiv ℝ D_vert z (u - v) = -(inl0 (fderiv ℝ (ψ_a a) z (u - v))) :=
          eq_neg_of_add_eq_zero_left h_zero
        have h1 : c_imm * ‖u - v‖ ≤ ‖fderiv ℝ D_vert z (u - v)‖ := hc_imm_le z hzK (u - v)
        rw [h_eq_neg, norm_neg, hinl0_norm] at h1
        have h2 : ‖fderiv ℝ (ψ_a a) z (u - v)‖ ≤ (‖a‖ * M_φ) * ‖u - v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hψa_fderiv_le z hzK) (norm_nonneg _))
        have h3 : (c_imm / 2) * ‖u - v‖ ≤ 0 := by nlinarith [norm_nonneg (u - v)]
        have huv0 : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right h3 (by linarith)
        exact sub_eq_zero.mp (norm_le_zero_iff.mp huv0)
      · have hz_gt : r₂ ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by
          have : (5 / 4 : ℝ) ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hzK
          nlinarith [hr₂_lt_one, hr₂_pos]
        let U_out : Set (ℝ × ℝ) := {w | r₂ ^ 2 < w.1 ^ 2 + w.2 ^ 2}
        have hU_open : IsOpen U_out :=
          isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
        have h_ev : Δ_tilt a =ᶠ[nhds z] D_vert := by
          filter_upwards [hU_open.mem_nhds hz_gt] with w hw
          have hχw : χ w = 0 := hχ_zero w (le_of_lt hw)
          simp [Δ_tilt, inl0, ψ_a, φ₁, φ₂, hχw]
        rw [h_ev.fderiv_eq] at huv
        have hz2 : z ∈ openDisk2 2 := by
          change z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2
          have hz' : z.1 ^ 2 + z.2 ^ 2 < (3 / 2 : ℝ) ^ 2 := hz
          linarith
        exact hD_imm z hz2 huv
    · intro r hr θ
      have hr_gt : r₂ < r := hr.1
      have hr2_sq : r₂ ^ 2 ≤ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
        have htrig : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [htrig]
        nlinarith
      have hχ0 := hχ_zero (r * Real.cos θ, r * Real.sin θ) hr2_sq
      simp only [Δ_tilt, inl0, ψ_a, φ₁, φ₂, hχ0, zero_mul, mul_zero, add_zero, map_zero]
      exact hD_col r ⟨by linarith, by linarith [hr.2]⟩ θ
    · intro z hz
      have hz_le : z.1 ^ 2 + z.2 ^ 2 ≤ r_mid ^ 2 := le_of_lt hz
      have hχ1 := hχ_one z hz_le
      change (D_vert z).2 + (a.1 * (χ z * z.1) + a.2 * (χ z * z.2)) = h₀ z + a.1 * z.1 + a.2 * z.2
      rw [hχ1]
      dsimp [h₀]
      ring
    · intro z hz_disk hz_r1 h_crit
      let rz : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
      have hrz_ge : r₁ ≤ rz := by
        dsimp [rz]
        rw [← Real.sqrt_sq (le_of_lt hr₁_pos)]
        exact Real.sqrt_le_sqrt hz_r1
      have hrz_le : rz ≤ 1 := by
        dsimp [rz]
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hz_disk
      have hrz_pos : 0 < rz := lt_of_lt_of_le hr₁_pos hrz_ge
      obtain ⟨θz, hθz⟩ := h_polar z
      let γ : ℝ → ℝ × ℝ := fun t => (t * z.1, t * z.2)
      have hγ_deriv : HasDerivAt γ z 1 := by
        have h1 : HasDerivAt (fun t : ℝ => t * z.1) z.1 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const z.1
        have h2 : HasDerivAt (fun t : ℝ => t * z.2) z.2 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const z.2
        exact h1.prodMk h2
      have hγ1 : γ 1 = z := by simp [γ]
      have hh₀_comp : HasDerivAt (h₀ ∘ γ) (fderiv ℝ h₀ z z) 1 := by
        have hf : HasFDerivAt h₀ (fderiv ℝ h₀ z) (γ 1) :=
          hγ1.symm ▸ ((hh₀_smooth.differentiable (by simp)) z).hasFDerivAt
        exact hf.comp_hasDerivAt 1 hγ_deriv
      have h_ev_ray : (h₀ ∘ γ) =ᶠ[nhds (1 : ℝ)] (fun t => 1 - t * rz) := by
        have h_ioo : Set.Ioo ((1 - δ) / rz) (2 / rz) ∈ nhds (1 : ℝ) := by
          apply Ioo_mem_nhds
          · exact (div_lt_one hrz_pos).mpr (by linarith)
          · exact (one_lt_div hrz_pos).mpr (by linarith)
        filter_upwards [h_ioo] with t ht
        have htrz : t * rz ∈ Set.Ioo (1 - δ) 2 :=
          ⟨(div_lt_iff₀ hrz_pos).mp ht.1, (lt_div_iff₀ hrz_pos).mp ht.2⟩
        have hγt : (t * rz * Real.cos θz, t * rz * Real.sin θz) = γ t := by
          have h1 := congrArg Prod.fst hθz
          have h2 := congrArg Prod.snd hθz
          dsimp [rz] at h1 h2 ⊢
          ext <;> dsimp [γ] <;> linarith [congrArg (t * ·) h1, congrArg (t * ·) h2]
        change (D_vert (γ t)).2 = 1 - t * rz
        rw [← hγt, hD_col (t * rz) htrz θz]
      have h_lin_deriv : HasDerivAt (fun t : ℝ => 1 - t * rz) (-rz) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).mul_const rz).const_sub 1
      have hh₀_zz : fderiv ℝ h₀ z z = -rz :=
        hh₀_comp.unique (h_lin_deriv.congr_of_eventuallyEq h_ev_ray)
      have hzK : z ∈ K_big := by
        change z.1 ^ 2 + z.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2
        have : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz_disk
        linarith
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs, max_le_iff]
        have : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz_disk
        exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
      have h_snd_eq : Prod.snd ∘ Δ_tilt a = fun w => h₀ w + ψ_a a w := by
        funext w
        rfl
      have hf_snd : fderiv ℝ (Prod.snd ∘ Δ_tilt a) z = fderiv ℝ h₀ z + fderiv ℝ (ψ_a a) z := by
        rw [h_snd_eq]
        exact (((hh₀_smooth.differentiable (by simp)) z).hasFDerivAt.add
          ((hψa_smooth.differentiable (by simp)) z).hasFDerivAt).fderiv
      have h_eval0 : fderiv ℝ (Prod.snd ∘ Δ_tilt a) z z = 0 := by rw [h_crit]; simp
      rw [hf_snd, add_apply, hh₀_zz] at h_eval0
      have hψ_zz : |fderiv ℝ (ψ_a a) z z| ≤ ‖a‖ * M_φ := by
        calc |fderiv ℝ (ψ_a a) z z|
            = ‖fderiv ℝ (ψ_a a) z z‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (ψ_a a) z‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖a‖ * M_φ) * 1 :=
              mul_le_mul (hψa_fderiv_le z hzK) hz_norm (norm_nonneg _) (by positivity)
          _ = ‖a‖ * M_φ := mul_one _
      linarith [(abs_le.mp hψ_zz).2]

  have h_s2 :
      ∀ (h₀ : ℝ × ℝ → ℝ) (r₁ δ_a : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) h₀ → 0 < r₁ → 0 < δ_a →
        ∃ (a : ℝ × ℝ) (Crits : Finset (ℝ × ℝ)),
          dist a (0, 0) < δ_a ∧
          (∀ p ∈ Crits, p.1 ^ 2 + p.2 ^ 2 ≤ r₁ ^ 2) ∧
          ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2 →
            (z ∈ Crits ↔ fderiv ℝ (fun w : ℝ × ℝ => h₀ w + a.1 * w.1 + a.2 * w.2) z = 0) := by
    clear h_s1 hCol Ktilde
    intro h₀ r₁ δ_a hh₀ hr₁ hδa
    let G : ℝ × ℝ → ℝ × ℝ := fun z => (-fderiv ℝ h₀ z (1, 0), -fderiv ℝ h₀ z (0, 1))
    have h_df_h₀ : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ h₀ p.1 p.2) :=
      hh₀.contDiff_fderiv_apply (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
      ((h_df_h₀.comp (contDiff_id.prodMk contDiff_const)).neg).prodMk
        ((h_df_h₀.comp (contDiff_id.prodMk contDiff_const)).neg)
    let S_deg : Set (ℝ × ℝ) := {z | (fderiv ℝ G z).det = 0}
    have h_haar : MeasureTheory.volume (G '' S_deg) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
        (fun z _ => ((hG.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hz)
    have h_ball_pos : 0 < MeasureTheory.volume (Metric.ball (0 : ℝ × ℝ) δ_a) :=
      IsOpen.measure_pos MeasureTheory.volume Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδa⟩
    have h_exists_a : ∃ a ∈ Metric.ball (0 : ℝ × ℝ) δ_a, a ∉ G '' S_deg := by
      by_contra h_none
      have h_sub : Metric.ball (0 : ℝ × ℝ) δ_a ⊆ G '' S_deg := by
        intro x hx
        by_contra hnx
        exact h_none ⟨x, hx, hnx⟩
      have h_le : MeasureTheory.volume (Metric.ball (0 : ℝ × ℝ) δ_a) ≤
          MeasureTheory.volume (G '' S_deg) := MeasureTheory.measure_mono h_sub
      rw [h_haar] at h_le
      exact lt_irrefl _ (lt_of_lt_of_le h_ball_pos h_le)
    rcases h_exists_a with ⟨a, ha_ball, ha_not_deg⟩

    let h_a : ℝ × ℝ → ℝ := fun w => h₀ w + a.1 * w.1 + a.2 * w.2
    let ℓ_a : (ℝ × ℝ) →L[ℝ] ℝ :=
      a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hf_ha : ∀ z : ℝ × ℝ, fderiv ℝ h_a z = fderiv ℝ h₀ z + ℓ_a := by
      intro z
      have h_eq : h_a = fun w => h₀ w + ℓ_a w := by
        funext w
        change h₀ w + a.1 * w.1 + a.2 * w.2 = h₀ w + (a.1 * w.1 + a.2 * w.2)
        ring
      rw [h_eq]
      exact (((hh₀.differentiable (by simp)) z).hasFDerivAt.add ℓ_a.hasFDerivAt).fderiv
    have h_crit_iff : ∀ z : ℝ × ℝ, fderiv ℝ h_a z = 0 ↔ G z = a := by
      intro z
      rw [hf_ha z]
      constructor
      · intro h0
        have h10 : (fderiv ℝ h₀ z + ℓ_a) (1, 0) = 0 := by rw [h0]; rfl
        have h01 : (fderiv ℝ h₀ z + ℓ_a) (0, 1) = 0 := by rw [h0]; rfl
        change fderiv ℝ h₀ z (1, 0) + (a.1 * 1 + a.2 * 0) = 0 at h10
        change fderiv ℝ h₀ z (0, 1) + (a.1 * 0 + a.2 * 1) = 0 at h01
        exact Prod.ext (by dsimp [G]; linarith) (by dsimp [G]; linarith)
      · intro hGa
        have h1 := congrArg Prod.fst hGa
        have h2 := congrArg Prod.snd hGa
        dsimp [G] at h1 h2
        apply ContinuousLinearMap.ext
        intro w
        have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
        rw [hw, map_add, map_smul, map_smul]
        change w.1 * (fderiv ℝ h₀ z (1, 0) + (a.1 * 1 + a.2 * 0)) +
          w.2 * (fderiv ℝ h₀ z (0, 1) + (a.1 * 0 + a.2 * 1)) = 0
        rw [← h1, ← h2]
        ring

    let K_r₁ : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2}
    have hKr₁_compact : IsCompact K_r₁ := by
      apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) r₁)
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro z hz
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        simp only [Real.norm_eq_abs, max_le_iff]
        have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2 := hz
        exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    let Z : Set (ℝ × ℝ) := K_r₁ ∩ {z | G z = a}
    have hZ_compact : IsCompact Z :=
      hKr₁_compact.inter_right (isClosed_eq hG.continuous continuous_const)

    have h_iso : ∀ p : Z, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p.1 ∈ U ∧ ∀ z ∈ Z, z ∈ U → z = p.1 := by
      intro p
      have hp_det : LinearMap.det (fderiv ℝ G p.1).toLinearMap ≠ 0 := by
        intro h0
        apply ha_not_deg
        exact ⟨p.1, h0, p.2.2⟩
      let e_p : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        (LinearMap.equivOfDetNeZero (fderiv ℝ G p.1).toLinearMap hp_det).toContinuousLinearEquiv
      have hf'_p : HasFDerivAt G (e_p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p.1 :=
        ((hG.differentiable (by simp)) p.1).hasFDerivAt
      let oph := ContDiffAt.toOpenPartialHomeomorph G hG.contDiffAt hf'_p (by simp)
      have h_coe : (oph : ℝ × ℝ → ℝ × ℝ) = G :=
        ContDiffAt.toOpenPartialHomeomorph_coe hG.contDiffAt hf'_p (by simp)
      have hp_src : p.1 ∈ oph.source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source hG.contDiffAt hf'_p (by simp)
      refine ⟨oph.source, oph.open_source, hp_src, ?_⟩
      intro z hz hz_src
      apply oph.injOn hz_src hp_src
      rw [h_coe, hz.2, p.2.2]

    choose U hU_open hU_mem hU_uniq using h_iso
    obtain ⟨t, ht_cov⟩ := hZ_compact.elim_finite_subcover U hU_open (by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hU_mem ⟨z, hz⟩⟩)
    have hZ_sub : Z ⊆ ↑(t.image Subtype.val) := by
      intro z hz
      have hzU := ht_cov hz
      simp only [Set.mem_iUnion, exists_prop] at hzU
      rcases hzU with ⟨p, hp_t, hzp⟩
      rw [hU_uniq p z hz hzp]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hp_t)
    have hZ_fin : Z.Finite := Set.Finite.subset (Finset.finite_toSet _) hZ_sub
    let Crits : Finset (ℝ × ℝ) := hZ_fin.toFinset
    refine ⟨a, Crits, Metric.mem_ball.mp ha_ball, ?_, ?_⟩
    · intro p hp
      exact ((hZ_fin.mem_toFinset.mp hp).1)
    · intro z hz
      rw [hZ_fin.mem_toFinset, h_crit_iff z]
      exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

  have h_s3 :
      ∀ (D₁ : ℝ × ℝ → R3 × ℝ) (r₁ δ₂ : ℝ) (Crits : Finset (ℝ × ℝ)),
        0 < r₁ → r₁ < 1 - δ₂ → 0 < δ₂ → δ₂ < 1 / 2 →
        ContDiff ℝ (⊤ : ℕ∞) D₁ →
        Set.InjOn D₁ (openDisk2 (3 / 2)) →
        (∀ z ∈ openDisk2 (3 / 2), Function.Injective (fderiv ℝ D₁ z)) →
        (∀ z ∈ openDisk2 1, 0 < (D₁ z).2) →
        (∀ r ∈ Set.Ioo (1 - δ₂) (3 / 2), ∀ θ : ℝ,
          D₁ (r * Real.cos θ, r * Real.sin θ) = (Ktilde.curve θ, 1 - r)) →
        (∀ p ∈ Crits, p ∈ openDisk2 r₁ ∧ fderiv ℝ (Prod.snd ∘ D₁) p = 0) →
        ∃ (Δ : ℝ × ℝ → R3 × ℝ) (δ₁ : ℝ),
          0 < δ₁ ∧ δ₁ < 1 / 2 ∧ r₁ < 1 - δ₁ ∧
          ContDiff ℝ (⊤ : ℕ∞) Δ ∧
          Set.InjOn Δ (openDisk2 (3 / 2)) ∧
          (∀ z ∈ openDisk2 (3 / 2), Function.Injective (fderiv ℝ Δ z)) ∧
          (∀ z : ℝ × ℝ, (Δ z).2 = (D₁ z).2) ∧
          (∀ r ∈ Set.Ioo (1 - δ₁) (3 / 2), ∀ θ : ℝ,
            Δ (r * Real.cos θ, r * Real.sin θ) = (Ktilde.curve θ, 1 - r)) ∧
          (∀ p ∈ Crits, det2Linear (fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) p) ≠ 0) := by
    clear h_s1 h_s2 hCol
    intro D₁ r₁ δ₂ Crits hr₁_pos hr₁_lt hδ₂_pos hδ₂_lt hD₁_smooth hD₁_inj hD₁_imm hD₁_pos hD₁_col hCrits
    let K_r₁ : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2}
    have hKr₁_compact : IsCompact K_r₁ := by
      apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) r₁)
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro z hz
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        simp only [Real.norm_eq_abs, max_le_iff]
        have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2 := hz
        exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    have hKr₁_ne : K_r₁.Nonempty := ⟨(0, 0), by change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ r₁ ^ 2; nlinarith⟩
    obtain ⟨z_tmin, hztmin_mem, hztmin_min⟩ :=
      hKr₁_compact.exists_isMinOn hKr₁_ne (contDiff_snd.comp hD₁_smooth).continuous.continuousOn
    let t_min : ℝ := (D₁ z_tmin).2
    have htmin_pos : 0 < t_min := by
      apply hD₁_pos z_tmin
      change z_tmin.1 ^ 2 + z_tmin.2 ^ 2 < 1 ^ 2
      have hz : z_tmin.1 ^ 2 + z_tmin.2 ^ 2 ≤ r₁ ^ 2 := hztmin_mem
      nlinarith
    let δ₁ : ℝ := min δ₂ (t_min / 3)
    have hδ₁_pos : 0 < δ₁ := lt_min hδ₂_pos (by linarith)
    have hδ₁_le_δ₂ : δ₁ ≤ δ₂ := min_le_left _ _
    have hδ₁_lt : δ₁ < 1 / 2 := lt_of_le_of_lt hδ₁_le_δ₂ hδ₂_lt
    have hr₁_lt_δ₁ : r₁ < 1 - δ₁ := by linarith

    let f₁ : ℝ × ℝ → R3 := Prod.fst ∘ D₁
    have hf₁_smooth : ContDiff ℝ (⊤ : ℕ∞) f₁ := contDiff_fst.comp hD₁_smooth
    let u_vec : ℝ × ℝ → R3 := fun p => fderiv ℝ f₁ p (1, 0)
    let v_vec : ℝ × ℝ → R3 := fun p => fderiv ℝ f₁ p (0, 1)
    let n0 : ℝ × ℝ → ℝ := fun p => u_vec p 1 * v_vec p 2 - u_vec p 2 * v_vec p 1
    let n1 : ℝ × ℝ → ℝ := fun p => u_vec p 2 * v_vec p 0 - u_vec p 0 * v_vec p 2
    let n2 : ℝ × ℝ → ℝ := fun p => u_vec p 0 * v_vec p 1 - u_vec p 1 * v_vec p 0
    let Q_p : ℝ × ℝ → ℝ → ℝ := fun p τ => n2 p - n0 p * τ - n1 p * τ ^ 2

    have h_normal_nz : ∀ p ∈ Crits, ¬ (n0 p = 0 ∧ n1 p = 0 ∧ n2 p = 0) := by
      intro p hp ⟨hn0, hn1, hn2⟩
      have ⟨hp_disk, hp_snd0⟩ := hCrits p hp
      have hp_32 : p ∈ openDisk2 (3 / 2) := by
        change p.1 ^ 2 + p.2 ^ 2 < (3 / 2 : ℝ) ^ 2
        have : p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2 := hp_disk
        nlinarith
      have hf₁_inj : Function.Injective (fderiv ℝ f₁ p) := by
        intro w₁ w₂ hw
        apply hD₁_imm p hp_32
        have hdD : DifferentiableAt ℝ D₁ p := (hD₁_smooth.differentiable (by simp)) p
        have h_fst : fderiv ℝ f₁ p = (ContinuousLinearMap.fst ℝ R3 ℝ).comp (fderiv ℝ D₁ p) := by
          change fderiv ℝ (ContinuousLinearMap.fst ℝ R3 ℝ ∘ D₁) p = _
          rw [fderiv_comp p (ContinuousLinearMap.fst ℝ R3 ℝ).differentiableAt hdD,
            ContinuousLinearMap.fderiv]
        have h_snd : fderiv ℝ (Prod.snd ∘ D₁) p =
            (ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ D₁ p) := by
          change fderiv ℝ (ContinuousLinearMap.snd ℝ R3 ℝ ∘ D₁) p = _
          rw [fderiv_comp p (ContinuousLinearMap.snd ℝ R3 ℝ).differentiableAt hdD,
            ContinuousLinearMap.fderiv]
        have hw_fst : (fderiv ℝ D₁ p w₁).1 = (fderiv ℝ D₁ p w₂).1 := by
          simpa [h_fst] using hw
        have hw_snd : (fderiv ℝ D₁ p w₁).2 = (fderiv ℝ D₁ p w₂).2 := by
          have h1 : (ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ D₁ p) w₁ = 0 := by
            rw [← h_snd, hp_snd0]; rfl
          have h2 : (ContinuousLinearMap.snd ℝ R3 ℝ).comp (fderiv ℝ D₁ p) w₂ = 0 := by
            rw [← h_snd, hp_snd0]; rfl
          simpa using h1.trans h2.symm
        exact Prod.ext hw_fst hw_snd
      have hu_nz : u_vec p ≠ 0 := by
        intro hu0
        have h_eq : fderiv ℝ f₁ p (1, 0) = fderiv ℝ f₁ p (0, 0) := by
          have h0 : fderiv ℝ f₁ p (0, 0) = 0 := map_zero (fderiv ℝ f₁ p)
          exact hu0.trans h0.symm
        have := hf₁_inj h_eq
        simp at this
      apply hu_nz
      ext i
      have hw_zero : fderiv ℝ f₁ p (-v_vec p i, u_vec p i) = 0 := by
        have hw_decomp : ((-v_vec p i, u_vec p i) : ℝ × ℝ) =
            (-v_vec p i) • (1, 0) + (u_vec p i) • (0, 1) := by ext <;> simp
        rw [hw_decomp, map_add, map_smul, map_smul]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        dsimp [n0, n1, n2] at hn0 hn1 hn2
        fin_cases i <;> fin_cases j <;> dsimp [u_vec, v_vec] at hn0 hn1 hn2 ⊢ <;> linarith
      have hw_eq : (-v_vec p i, u_vec p i) = ((0, 0) : ℝ × ℝ) :=
        hf₁_inj (hw_zero.trans (map_zero (fderiv ℝ f₁ p)).symm)
      simpa using congrArg Prod.snd hw_eq

    let S : Finset ℝ := (Finset.range (2 * Crits.card + 1)).image (Nat.cast : ℕ → ℝ)
    have hS_card : S.card = 2 * Crits.card + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have h_roots_le : ∀ p ∈ Crits, (S.filter (fun τ => Q_p p τ = 0)).card ≤ 2 := by
      intro p hp
      by_contra hgt
      rw [not_le] at hgt
      rw [Finset.two_lt_card_iff] at hgt
      rcases hgt with ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, h12, h13, h23⟩
      have hQ1 : Q_p p τ₁ = 0 := (Finset.mem_filter.mp hτ₁).2
      have hQ2 : Q_p p τ₂ = 0 := (Finset.mem_filter.mp hτ₂).2
      have hQ3 : Q_p p τ₃ = 0 := (Finset.mem_filter.mp hτ₃).2
      dsimp [Q_p] at hQ1 hQ2 hQ3
      have hd12 : (τ₁ - τ₂) * (n0 p + n1 p * (τ₁ + τ₂)) = 0 := by nlinarith
      have hd23 : (τ₂ - τ₃) * (n0 p + n1 p * (τ₂ + τ₃)) = 0 := by nlinarith
      have heq12 : n0 p + n1 p * (τ₁ + τ₂) = 0 :=
        (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
      have heq23 : n0 p + n1 p * (τ₂ + τ₃) = 0 :=
        (mul_eq_zero.mp hd23).resolve_left (sub_ne_zero.mpr h23)
      have hd13 : (τ₁ - τ₃) * n1 p = 0 := by linarith
      have hn1_0 : n1 p = 0 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
      rw [hn1_0] at heq12 hQ1
      have hn0_0 : n0 p = 0 := by linarith
      rw [hn0_0] at hQ1
      have hn2_0 : n2 p = 0 := by linarith
      exact h_normal_nz p hp ⟨hn0_0, hn1_0, hn2_0⟩

    have h_bad_lt : (Crits.biUnion (fun p => S.filter (fun τ => Q_p p τ = 0))).card < S.card := by
      calc (Crits.biUnion (fun p => S.filter (fun τ => Q_p p τ = 0))).card
          ≤ ∑ p ∈ Crits, (S.filter (fun τ => Q_p p τ = 0)).card := Finset.card_biUnion_le
        _ ≤ Crits.card • 2 := Finset.sum_le_card_nsmul _ _ 2 h_roots_le
        _ = 2 * Crits.card := by simp [mul_comm]
        _ < S.card := by omega
    obtain ⟨τ_star, hτ_mem, hτ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card h_bad_lt
    have hτ_good : ∀ p ∈ Crits, Q_p p τ_star ≠ 0 := by
      intro p hp hQ0
      apply hτ_not_bad
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hτ_mem, hQ0⟩⟩

    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let ψ : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ₁) / δ₁)
    let F_shear : R3 × ℝ → R3 × ℝ := fun q =>
      (q.1 + (ψ q.2 * τ_star * q.1 2) • e₀ + (ψ q.2 * τ_star ^ 2 * q.1 2) • e₁, q.2)
    let F_inv : R3 × ℝ → R3 × ℝ := fun q =>
      (q.1 - (ψ q.2 * τ_star * q.1 2) • e₀ - (ψ q.2 * τ_star ^ 2 * q.1 2) • e₁, q.2)
    let Δ : ℝ × ℝ → R3 × ℝ := F_shear ∘ D₁

    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ₁)
    have hq2_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q : R3 × ℝ => q.1 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_shear :=
      ((contDiff_fst.add
          ((((hψ_smooth.comp contDiff_snd).mul contDiff_const).mul hq2_smooth).smul contDiff_const)).add
        ((((hψ_smooth.comp contDiff_snd).mul contDiff_const).mul hq2_smooth).smul contDiff_const)).prodMk
        contDiff_snd
    have hFinv_smooth : ContDiff ℝ (⊤ : ℕ∞) F_inv :=
      ((contDiff_fst.sub
          ((((hψ_smooth.comp contDiff_snd).mul contDiff_const).mul hq2_smooth).smul contDiff_const)).sub
        ((((hψ_smooth.comp contDiff_snd).mul contDiff_const).mul hq2_smooth).smul contDiff_const)).prodMk
        contDiff_snd
    have hFF : F_inv ∘ F_shear = id := by
      funext q
      have hc2 : (F_shear q).1 2 = q.1 2 := by
        simp [F_shear, e₀, e₁, BraidClosure.mkR3]
      apply Prod.ext
      · dsimp only [Function.comp_apply, id_eq, F_inv]
        rw [hc2]
        dsimp only [F_shear]
        abel
      · rfl

    have hΔ_smooth : ContDiff ℝ (⊤ : ℕ∞) Δ := hF_smooth.comp hD₁_smooth
    refine ⟨Δ, δ₁, hδ₁_pos, hδ₁_lt, hr₁_lt_δ₁, hΔ_smooth, ?_, ?_, fun _ => rfl, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ h_eq
      have h_eq' : F_inv (F_shear (D₁ z₁)) = F_inv (F_shear (D₁ z₂)) := congrArg F_inv h_eq
      have h1 : F_inv (F_shear (D₁ z₁)) = D₁ z₁ := congrFun hFF (D₁ z₁)
      have h2 : F_inv (F_shear (D₁ z₂)) = D₁ z₂ := congrFun hFF (D₁ z₂)
      rw [h1, h2] at h_eq'
      exact hD₁_inj hz₁ hz₂ h_eq'
    · intro z hz u v huv
      have hF_diff : DifferentiableAt ℝ F_shear (D₁ z) :=
        (hF_smooth.differentiable (by simp)) (D₁ z)
      have hG_diff : DifferentiableAt ℝ F_inv (F_shear (D₁ z)) :=
        (hFinv_smooth.differentiable (by simp)) (F_shear (D₁ z))
      have hD_diff : DifferentiableAt ℝ D₁ z :=
        (hD₁_smooth.differentiable (by simp)) z
      rw [fderiv_comp z hF_diff hD_diff, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply] at huv
      have h_comp_id : (fderiv ℝ F_inv (F_shear (D₁ z))).comp (fderiv ℝ F_shear (D₁ z)) =
          ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        rw [← fderiv_comp (D₁ z) hG_diff hF_diff, hFF, fderiv_id]
      have huv' := congrArg (fderiv ℝ F_inv (F_shear (D₁ z))) huv
      have hu_id := DFunLike.congr_fun h_comp_id (fderiv ℝ D₁ z u)
      have hv_id := DFunLike.congr_fun h_comp_id (fderiv ℝ D₁ z v)
      rw [ContinuousLinearMap.comp_apply] at hu_id hv_id
      rw [hu_id, hv_id] at huv'
      exact hD₁_imm z hz huv'
    · intro r hr θ
      have hr_δ₂ : r ∈ Set.Ioo (1 - δ₂) (3 / 2) := ⟨by linarith [hr.1], hr.2⟩
      have hcol := hD₁_col r hr_δ₂ θ
      have hψ0 : ψ (1 - r) = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) (le_of_lt hδ₁_pos)
      dsimp [Δ]
      rw [hcol]
      simp [F_shear, hψ0]
    · intro p hp
      have ⟨hp_disk, _⟩ := hCrits p hp
      have hp_Kr₁ : p ∈ K_r₁ := le_of_lt (show p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2 from hp_disk)
      have hp_tmin : t_min ≤ (D₁ p).2 := isMinOn_iff.mp hztmin_min p hp_Kr₁
      have hp_high : 2 * δ₁ < (D₁ p).2 := by
        have : δ₁ ≤ t_min / 3 := min_le_right _ _
        linarith
      let U_high : Set (ℝ × ℝ) := {z | 2 * δ₁ < (D₁ z).2}
      have hU_open : IsOpen U_high :=
        isOpen_lt continuous_const (contDiff_snd.comp hD₁_smooth).continuous
      let projShear : R3 →L[ℝ] (ℝ × ℝ) :=
        ((EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ) + τ_star • (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ)).prod
        ((EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ) + (τ_star ^ 2) • (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ))
      have h_ev : (projXY ∘ Prod.fst ∘ Δ) =ᶠ[nhds p] (projShear ∘ f₁) := by
        filter_upwards [hU_open.mem_nhds hp_high] with z hz
        have hz_ge : 1 ≤ ((D₁ z).2 - δ₁) / δ₁ :=
          (le_div_iff₀ hδ₁_pos).mpr (by change 2 * δ₁ < (D₁ z).2 at hz; linarith)
        have hψ1 : ψ (D₁ z).2 = 1 := Real.smoothTransition.one_of_one_le hz_ge
        ext
        · simp [Δ, F_shear, projXY, projShear, f₁, hψ1, e₀, e₁, BraidClosure.mkR3, mul_comm]
        · simp [Δ, F_shear, projXY, projShear, f₁, hψ1, e₀, e₁, BraidClosure.mkR3, mul_comm]
      have hf_eq : fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) p = projShear.comp (fderiv ℝ f₁ p) := by
        rw [h_ev.fderiv_eq,
          fderiv_comp p projShear.differentiableAt ((hf₁_smooth.differentiable (by simp)) p),
          ContinuousLinearMap.fderiv]
      have hdet_eq : det2Linear (fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) p) = Q_p p τ_star := by
        rw [hf_eq]
        unfold det2Linear
        simp only [ContinuousLinearMap.comp_apply]
        change ((u_vec p 0 + τ_star * u_vec p 2) * (v_vec p 1 + τ_star ^ 2 * v_vec p 2) -
          (u_vec p 1 + τ_star ^ 2 * u_vec p 2) * (v_vec p 0 + τ_star * v_vec p 2)) = Q_p p τ_star
        dsimp [Q_p, n0, n1, n2]
        ring
      rw [hdet_eq]
      exact hτ_good p hp

  have h_s4 :
      ∀ (F_xy : ℝ × ℝ → ℝ × ℝ) (h : ℝ × ℝ → ℝ) (R_in : ℝ) (Crits : Finset (ℝ × ℝ)),
        0 < R_in → R_in < 1 →
        ContDiff ℝ (⊤ : ℕ∞) F_xy → ContDiff ℝ (⊤ : ℕ∞) h →
        (∀ p ∈ Crits, p ∈ openDisk2 R_in) →
        (∀ z ∈ disk2, z ∉ Crits → fderiv ℝ h z ≠ 0) →
        (∀ p ∈ Crits, det2Linear (fderiv ℝ F_xy p) ≠ 0) →
        ∃ ρ : ℝ, 0 < ρ ∧
          (∀ p ∈ Crits, ∀ z ∈ Metric.closedBall p ρ, z ∈ openDisk2 R_in) ∧
          (∃ c_grad : ℝ, 0 < c_grad ∧
            ∀ z ∈ disk2, (∀ p ∈ Crits, ρ / 2 ≤ dist z p) →
              c_grad ≤ polarRadius (fderiv ℝ h z (1, 0), fderiv ℝ h z (0, 1))) ∧
          (∃ c_det : ℝ, 0 < c_det ∧
            ∀ p ∈ Crits,
              Set.InjOn F_xy (Metric.closedBall p ρ) ∧
              ∃ s_p : ℝ, (s_p = 1 ∨ s_p = -1) ∧
                ∀ z ∈ Metric.closedBall p ρ, c_det ≤ s_p * det2Linear (fderiv ℝ F_xy z)) := by
    clear h_s1 h_s2 h_s3 hCol Ktilde
    intro F_xy h R_in Crits hRin_pos hRin_lt hF_smooth hh_smooth hCrits_in hh_reg hF_det
    have h_df_F : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ F_xy p.1 p.2) :=
      hF_smooth.contDiff_fderiv_apply (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have h_det_cont : Continuous (fun z : ℝ × ℝ => det2Linear (fderiv ℝ F_xy z)) := by
      unfold det2Linear
      have h10 : Continuous (fun z : ℝ × ℝ => fderiv ℝ F_xy z (1, 0)) :=
        (h_df_F.comp (contDiff_id.prodMk contDiff_const)).continuous
      have h01 : Continuous (fun z : ℝ × ℝ => fderiv ℝ F_xy z (0, 1)) :=
        (h_df_F.comp (contDiff_id.prodMk contDiff_const)).continuous
      exact ((continuous_fst.comp h10).mul (continuous_snd.comp h01)).sub
        ((continuous_snd.comp h10).mul (continuous_fst.comp h01))

    have h_loc : ∀ p ∈ Crits, ∃ ρ_p c_p : ℝ, 0 < ρ_p ∧ 0 < c_p ∧
        (∀ z ∈ Metric.closedBall p ρ_p, z ∈ openDisk2 R_in) ∧
        Set.InjOn F_xy (Metric.closedBall p ρ_p) ∧
        ∃ s_p : ℝ, (s_p = 1 ∨ s_p = -1) ∧
          ∀ z ∈ Metric.closedBall p ρ_p, c_p ≤ s_p * det2Linear (fderiv ℝ F_xy z) := by
      intro p hp
      let L_p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ F_xy p
      let D_p : ℝ := det2Linear L_p
      have hDp : D_p ≠ 0 := hF_det p hp
      let a := (L_p (1, 0)).1
      let c := (L_p (1, 0)).2
      let b := (L_p (0, 1)).1
      let d := (L_p (0, 1)).2
      let M_p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        ((d / D_p) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (b / D_p) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(c / D_p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (a / D_p) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hL_eval : ∀ w : ℝ × ℝ, L_p w = (w.1 * a + w.2 * b, w.1 * c + w.2 * d) := by
        intro w
        have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
        conv_lhs => rw [hw]
        rw [map_add, map_smul, map_smul]
        ext <;> simp [a, b, c, d]
      have h_left : Function.LeftInverse M_p L_p := by
        intro w
        rw [hL_eval w]
        apply Prod.ext
        · change (d / D_p) * (w.1 * a + w.2 * b) - (b / D_p) * (w.1 * c + w.2 * d) = w.1
          rw [show (d / D_p) * (w.1 * a + w.2 * b) - (b / D_p) * (w.1 * c + w.2 * d) =
            (d * (w.1 * a + w.2 * b) - b * (w.1 * c + w.2 * d)) / D_p by ring]
          exact (div_eq_iff hDp).mpr (by change _ = w.1 * (a * d - c * b); ring)
        · change -(c / D_p) * (w.1 * a + w.2 * b) + (a / D_p) * (w.1 * c + w.2 * d) = w.2
          rw [show -(c / D_p) * (w.1 * a + w.2 * b) + (a / D_p) * (w.1 * c + w.2 * d) =
            (-c * (w.1 * a + w.2 * b) + a * (w.1 * c + w.2 * d)) / D_p by ring]
          exact (div_eq_iff hDp).mpr (by change _ = w.2 * (a * d - c * b); ring)
      have h_right : Function.RightInverse M_p L_p := by
        intro w
        rw [hL_eval (M_p w)]
        apply Prod.ext
        · change ((d / D_p) * w.1 - (b / D_p) * w.2) * a +
            (-(c / D_p) * w.1 + (a / D_p) * w.2) * b = w.1
          rw [show ((d / D_p) * w.1 - (b / D_p) * w.2) * a +
              (-(c / D_p) * w.1 + (a / D_p) * w.2) * b =
            ((d * w.1 - b * w.2) * a + (-c * w.1 + a * w.2) * b) / D_p by ring]
          exact (div_eq_iff hDp).mpr (by change _ = w.1 * (a * d - c * b); ring)
        · change ((d / D_p) * w.1 - (b / D_p) * w.2) * c +
            (-(c / D_p) * w.1 + (a / D_p) * w.2) * d = w.2
          rw [show ((d / D_p) * w.1 - (b / D_p) * w.2) * c +
              (-(c / D_p) * w.1 + (a / D_p) * w.2) * d =
            ((d * w.1 - b * w.2) * c + (-c * w.1 + a * w.2) * d) / D_p by ring]
          exact (div_eq_iff hDp).mpr (by change _ = w.2 * (a * d - c * b); ring)
      let e_p : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse L_p M_p h_left h_right
      have hf'_p : HasFDerivAt F_xy (e_p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
        ((hF_smooth.differentiable (by simp)) p).hasFDerivAt
      let oph := ContDiffAt.toOpenPartialHomeomorph F_xy hF_smooth.contDiffAt hf'_p (by simp)
      have h_coe : (oph : ℝ × ℝ → ℝ × ℝ) = F_xy :=
        ContDiffAt.toOpenPartialHomeomorph_coe hF_smooth.contDiffAt hf'_p (by simp)
      have hp_src : p ∈ oph.source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source hF_smooth.contDiffAt hf'_p (by simp)
      let s_p : ℝ := if 0 < D_p then 1 else -1
      have hsp_or : s_p = 1 ∨ s_p = -1 := by
        dsimp [s_p]; split_ifs <;> simp
      have hsp_pos : 0 < s_p * D_p := by
        dsimp [s_p]
        split_ifs with hpos
        · linarith
        · have hneg : D_p < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDp
          linarith
      let W_p : Set (ℝ × ℝ) := {z | (s_p * D_p) / 2 < s_p * det2Linear (fderiv ℝ F_xy z)}
      have hW_open : IsOpen W_p :=
        isOpen_lt continuous_const (continuous_const.mul h_det_cont)
      have hp_W : p ∈ W_p := by
        change (s_p * D_p) / 2 < s_p * D_p
        linarith
      have hDisk_open : IsOpen (openDisk2 R_in) :=
        isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      let Ω_p : Set (ℝ × ℝ) := (oph.source ∩ W_p) ∩ openDisk2 R_in
      have hΩ_open : IsOpen Ω_p := (oph.open_source.inter hW_open).inter hDisk_open
      have hp_Ω : p ∈ Ω_p := ⟨⟨hp_src, hp_W⟩, hCrits_in p hp⟩
      obtain ⟨ε_p, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hΩ_open p hp_Ω
      have h_cb_sub : Metric.closedBall p (ε_p / 2) ⊆ Ω_p :=
        (Metric.closedBall_subset_ball (by linarith)).trans hε_sub
      refine ⟨ε_p / 2, (s_p * D_p) / 2, by linarith, by linarith, ?_, ?_, s_p, hsp_or, ?_⟩
      · intro z hz
        exact (h_cb_sub hz).2
      · have h_src_sub : Metric.closedBall p (ε_p / 2) ⊆ oph.source :=
          fun z hz => (h_cb_sub hz).1.1
        rw [← h_coe]
        exact oph.injOn.mono h_src_sub
      · intro z hz
        exact le_of_lt (h_cb_sub hz).1.2

    have h_unif : ∀ S : Finset (ℝ × ℝ), S ⊆ Crits →
        ∃ ρ c_det : ℝ, 0 < ρ ∧ 0 < c_det ∧
          (∀ p ∈ S, ∀ z ∈ Metric.closedBall p ρ, z ∈ openDisk2 R_in) ∧
          (∀ p ∈ S,
            Set.InjOn F_xy (Metric.closedBall p ρ) ∧
            ∃ s_p : ℝ, (s_p = 1 ∨ s_p = -1) ∧
              ∀ z ∈ Metric.closedBall p ρ, c_det ≤ s_p * det2Linear (fderiv ℝ F_xy z)) := by
      intro S
      induction S using Finset.induction with
      | empty =>
          intro _
          exact ⟨1, 1, one_pos, one_pos, by simp, by simp⟩
      | @insert p₀ S hp₀_not_mem ih =>
          intro hsub
          have hp₀_cr : p₀ ∈ Crits := hsub (Finset.mem_insert_self p₀ S)
          have hS_cr : S ⊆ Crits := (Finset.subset_insert p₀ S).trans hsub
          obtain ⟨ρ₁, c₁, hρ₁, hc₁, h_in₁, h_inj₁, s₁, hs₁, h_det₁⟩ := h_loc p₀ hp₀_cr
          obtain ⟨ρ₂, c₂, hρ₂, hc₂, h_in₂, h_rest₂⟩ := ih hS_cr
          refine ⟨min ρ₁ ρ₂, min c₁ c₂, lt_min hρ₁ hρ₂, lt_min hc₁ hc₂, ?_, ?_⟩
          · intro p hp z hz
            rcases Finset.mem_insert.mp hp with rfl | hpS
            · exact h_in₁ z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)
            · exact h_in₂ p hpS z (Metric.closedBall_subset_closedBall (min_le_right _ _) hz)
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hpS
            · refine ⟨h_inj₁.mono (Metric.closedBall_subset_closedBall (min_le_left _ _)),
                s₁, hs₁, ?_⟩
              intro z hz
              exact le_trans (min_le_left _ _)
                (h_det₁ z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz))
            · obtain ⟨h_injS, s_p, hs_p, h_detS⟩ := h_rest₂ p hpS
              refine ⟨h_injS.mono (Metric.closedBall_subset_closedBall (min_le_right _ _)),
                s_p, hs_p, ?_⟩
              intro z hz
              exact le_trans (min_le_right _ _)
                (h_detS z (Metric.closedBall_subset_closedBall (min_le_right _ _) hz))

    obtain ⟨ρ, c_det, hρ_pos, hc_det_pos, h_balls_in, h_det_all⟩ := h_unif Crits Finset.Subset.rfl

    have h_disk2_compact : IsCompact disk2 := by
      apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) 1)
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro z hz
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        simp only [Real.norm_eq_abs, max_le_iff]
        have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz
        exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

    let K_punc : Set (ℝ × ℝ) := disk2 ∩ ⋂ p ∈ Crits, {z | ρ / 2 ≤ dist z p}
    have hKpunc_compact : IsCompact K_punc :=
      h_disk2_compact.inter_right
        (isClosed_biInter (fun p _ => isClosed_le continuous_const (continuous_id.dist continuous_const)))
    have h10_mem : ((1, 0) : ℝ × ℝ) ∈ K_punc := by
      refine ⟨by norm_num [disk2], Set.mem_iInter₂.mpr ?_⟩
      intro p hp
      change ρ / 2 ≤ dist (1, 0) p
      by_contra hlt
      have h_cb : ((1, 0) : ℝ × ℝ) ∈ Metric.closedBall p ρ := by
        rw [Metric.mem_closedBall]
        linarith
      have h_in : ((1, 0) : ℝ × ℝ) ∈ openDisk2 R_in := h_balls_in p hp (1, 0) h_cb
      change (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < R_in ^ 2 at h_in
      nlinarith

    let g_norm : ℝ × ℝ → ℝ := fun z => polarRadius (fderiv ℝ h z (1, 0), fderiv ℝ h z (0, 1))
    have h_df_h : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ h p.1 p.2) :=
      hh_smooth.contDiff_fderiv_apply (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have hg_cont : Continuous g_norm := by
      unfold g_norm polarRadius
      have h10 : Continuous (fun z : ℝ × ℝ => fderiv ℝ h z (1, 0)) :=
        (h_df_h.comp (contDiff_id.prodMk contDiff_const)).continuous
      have h01 : Continuous (fun z : ℝ × ℝ => fderiv ℝ h z (0, 1)) :=
        (h_df_h.comp (contDiff_id.prodMk contDiff_const)).continuous
      exact Real.continuous_sqrt.comp ((h10.pow 2).add (h01.pow 2))
    obtain ⟨z_g, hzg_mem, hzg_min⟩ :=
      hKpunc_compact.exists_isMinOn ⟨(1, 0), h10_mem⟩ hg_cont.continuousOn
    let c_grad : ℝ := g_norm z_g
    have hc_grad_pos : 0 < c_grad := by
      have hzg_not_crit : z_g ∉ Crits := by
        intro hcrit
        have hge : ρ / 2 ≤ dist z_g z_g := (Set.mem_iInter₂.mp hzg_mem.2) z_g hcrit
        simp at hge
        linarith
      have hf_nz : fderiv ℝ h z_g ≠ 0 := hh_reg z_g hzg_mem.1 hzg_not_crit
      apply Real.sqrt_pos.mpr
      by_contra h_nonpos
      have h10_0 : fderiv ℝ h z_g (1, 0) = 0 := by nlinarith
      have h01_0 : fderiv ℝ h z_g (0, 1) = 0 := by nlinarith
      apply hf_nz
      apply ContinuousLinearMap.ext
      intro w
      have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
      rw [hw, map_add, map_smul, map_smul, h10_0, h01_0]
      simp

    refine ⟨ρ, hρ_pos, h_balls_in, ⟨c_grad, hc_grad_pos, ?_⟩, ⟨c_det, hc_det_pos, h_det_all⟩⟩
    intro z hz_disk hz_far
    exact isMinOn_iff.mp hzg_min z ⟨hz_disk, Set.mem_iInter₂.mpr hz_far⟩

  obtain ⟨h₀, r₁, r_mid, δ₂, δ_a, Δ_tilt, hr₁_pos, hr₁_lt_mid, hrmid_lt,
    hδ₂_pos, hδ₂_lt, hδa_pos, hh₀_smooth, hTilt⟩ := h_s1
  obtain ⟨a, Crits, ha_dist, hCrits_le, hCrits_iff⟩ :=
    h_s2 h₀ r₁ δ_a hh₀_smooth hr₁_pos hδa_pos
  let D₁ : ℝ × ℝ → R3 × ℝ := Δ_tilt a
  obtain ⟨hD₁_smooth, hD₁_inj, hD₁_imm, hD₁_pos, hD₁_col, hD₁_lin, hD₁_ann⟩ :=
    hTilt a ha_dist

  have h_fderiv_eq : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2 →
      fderiv ℝ (Prod.snd ∘ D₁) z =
        fderiv ℝ (fun w : ℝ × ℝ => h₀ w + a.1 * w.1 + a.2 * w.2) z := by
    intro z hz
    have hz_mid : z ∈ openDisk2 r_mid := by
      change z.1 ^ 2 + z.2 ^ 2 < r_mid ^ 2
      nlinarith
    have h_open : IsOpen (openDisk2 r_mid) :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have h_ev : (Prod.snd ∘ D₁) =ᶠ[nhds z] (fun w : ℝ × ℝ => h₀ w + a.1 * w.1 + a.2 * w.2) := by
      filter_upwards [h_open.mem_nhds hz_mid] with w hw
      exact hD₁_lin w hw
    exact h_ev.fderiv_eq

  have hr₁_lt_δ₂ : r₁ < 1 - δ₂ := lt_trans hr₁_lt_mid hrmid_lt
  have hCrits_s3 : ∀ p ∈ Crits, p ∈ openDisk2 r₁ ∧ fderiv ℝ (Prod.snd ∘ D₁) p = 0 := by
    intro p hp
    have hp_le : p.1 ^ 2 + p.2 ^ 2 ≤ r₁ ^ 2 := hCrits_le p hp
    have hp_crit : fderiv ℝ (Prod.snd ∘ D₁) p = 0 := by
      rw [h_fderiv_eq p hp_le]
      exact (hCrits_iff p hp_le).mp hp
    refine ⟨?_, hp_crit⟩
    change p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2
    rcases lt_or_eq_of_le hp_le with hlt | heq
    · exact hlt
    · have hp_disk2 : p ∈ disk2 := by
        change p.1 ^ 2 + p.2 ^ 2 ≤ 1
        nlinarith
      exact False.elim (hD₁_ann p hp_disk2 (le_of_eq heq.symm) hp_crit)

  have hD₁_reg : ∀ z ∈ disk2, z ∉ Crits → fderiv ℝ (Prod.snd ∘ D₁) z ≠ 0 := by
    intro z hz hnot
    by_cases hge : r₁ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2
    · exact hD₁_ann z hz hge
    · have hle : z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2 := le_of_not_ge hge
      rw [h_fderiv_eq z hle]
      intro h0
      exact hnot ((hCrits_iff z hle).mpr h0)

  obtain ⟨Δ, δ₁, hδ₁_pos, hδ₁_lt, hr₁_lt_δ₁, hΔ_smooth, hΔ_inj, hΔ_imm, hΔ_snd, hΔ_col, hΔ_det⟩ :=
    h_s3 D₁ r₁ δ₂ Crits hr₁_pos hr₁_lt_δ₂ hδ₂_pos hδ₂_lt
      hD₁_smooth hD₁_inj hD₁_imm hD₁_pos hD₁_col hCrits_s3

  have h_snd_eq : Prod.snd ∘ Δ = Prod.snd ∘ D₁ := funext hΔ_snd
  have hprojXY_smooth : ContDiff ℝ (⊤ : ℕ∞) projXY :=
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).prodMk
      ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)
  have hFxy_smooth : ContDiff ℝ (⊤ : ℕ∞) (projXY ∘ Prod.fst ∘ Δ) :=
    hprojXY_smooth.comp (contDiff_fst.comp hΔ_smooth)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd ∘ Δ) := contDiff_snd.comp hΔ_smooth
  have hCrits_in_δ₁ : ∀ p ∈ Crits, p ∈ openDisk2 (1 - δ₁) := by
    intro p hp
    have hp_r1 : p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2 := (hCrits_s3 p hp).1
    change p.1 ^ 2 + p.2 ^ 2 < (1 - δ₁) ^ 2
    nlinarith
  have hh_reg : ∀ z ∈ disk2, z ∉ Crits → fderiv ℝ (Prod.snd ∘ Δ) z ≠ 0 := by
    rw [h_snd_eq]
    exact hD₁_reg
  have hΔ_pos : ∀ z ∈ openDisk2 1, 0 < (Δ z).2 := by
    intro z hz
    rw [hΔ_snd z]
    exact hD₁_pos z hz

  obtain ⟨ρ, hρ_pos, hBalls, hGrad, hDet⟩ :=
    h_s4 (projXY ∘ Prod.fst ∘ Δ) (Prod.snd ∘ Δ) (1 - δ₁) Crits
      (by linarith) (by linarith) hFxy_smooth hh_smooth hCrits_in_δ₁ hh_reg hΔ_det
  exact ⟨Δ, δ₁, Crits, ρ, hδ₁_pos, hδ₁_lt, hρ_pos, hΔ_smooth, hΔ_inj, hΔ_imm,
    hΔ_pos, hΔ_col, hBalls, hGrad, hDet⟩


theorem morse_disk_uniform_bounds (Ktilde : Knot) (Δ : ℝ × ℝ → R3 × ℝ)
    (δ₁ : ℝ) (Crits : Finset (ℝ × ℝ)) (ρ : ℝ)
    (hMorse : IsMorseCriticalPlaneDisk Ktilde Δ δ₁ Crits ρ) :
    ∃ (M₁ M₂ c_imm c_xy r_loc m_far c_grad c_det : ℝ),
      1 ≤ M₁ ∧ 1 ≤ M₂ ∧ 0 < c_imm ∧ 0 < c_xy ∧
      0 < r_loc ∧ r_loc ≤ 1 / 4 ∧ r_loc ≤ ρ / 4 ∧
      M₂ * (2 * r_loc) ≤ min c_imm c_xy / 128 ∧
      0 < m_far ∧ 0 < c_grad ∧ 0 < c_det ∧
      (∀ z ∈ disk2, ∀ u : ℝ × ℝ, ‖fderiv ℝ Δ z u‖ ≤ M₁ * polarRadius u) ∧
      (∀ x ∈ disk2, ∀ y ∈ disk2,
        ‖Δ y - Δ x‖ ≤ M₁ * polarRadius (y - x) ∧
        (∀ u : ℝ × ℝ, ‖(fderiv ℝ Δ y - fderiv ℝ Δ x) u‖ ≤ M₂ * polarRadius (y - x) * polarRadius u) ∧
        ‖Δ y - Δ x - fderiv ℝ Δ x (y - x)‖ ≤ M₂ * (polarRadius (y - x)) ^ 2) ∧
      (∀ z ∈ disk2, ∀ u : ℝ × ℝ,
        c_imm ^ 2 * (polarRadius u) ^ 2 ≤ normSq4 (fderiv ℝ Δ z u)) ∧
      (∀ x ∈ disk2, ∀ y ∈ disk2,
        r_loc ≤ polarRadius (y - x) → m_far ≤ ‖Δ y - Δ x‖) ∧
      (∀ z ∈ disk2, (∀ p ∈ Crits, ρ / 2 ≤ dist z p) →
        c_grad ≤ polarRadius (fderiv ℝ (Prod.snd ∘ Δ) z (1, 0), fderiv ℝ (Prod.snd ∘ Δ) z (0, 1))) ∧
      (∀ p ∈ Crits,
        (∃ s_p : ℝ, (s_p = 1 ∨ s_p = -1) ∧
          ∀ z ∈ Metric.closedBall p ρ,
            c_det ≤ s_p * det2Linear (fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z)) ∧
        (∀ z ∈ Metric.closedBall p ρ, ∀ u : ℝ × ℝ,
          c_xy ^ 2 * (polarRadius u) ^ 2 ≤
            ((fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z u).1) ^ 2 +
            ((fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z u).2) ^ 2)) :=
by
  rcases hMorse with ⟨hδ₁_pos, hδ₁_lt, hρ_pos, hΔ_smooth, hΔ_inj, hΔ_imm, _hΔ_int_pos,
    _hΔ_collar, hCrits_ball, ⟨c_grad, hc_grad_pos, hGrad⟩, ⟨c_det, hc_det_pos, hDet⟩⟩
  have h_pr_nonneg : ∀ u : ℝ × ℝ, 0 ≤ polarRadius u :=
    fun _ => Real.sqrt_nonneg _
  have h_pr_sq : ∀ u : ℝ × ℝ, (polarRadius u) ^ 2 = u.1 ^ 2 + u.2 ^ 2 :=
    fun u => Real.sq_sqrt (by positivity)
  have h_norm_le_pr : ∀ u : ℝ × ℝ, ‖u‖ ≤ polarRadius u := by
    intro u
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    constructor
    · by_contra hlt
      push_neg at hlt
      nlinarith [h_pr_nonneg u, h_pr_sq u, sq_abs u.1, sq_nonneg u.2]
    · by_contra hlt
      push_neg at hlt
      nlinarith [h_pr_nonneg u, h_pr_sq u, sq_abs u.2, sq_nonneg u.1]
  have h_disk2_sub_cb : disk2 ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    intro z hz
    have hz_le : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz
    have hpr_le : polarRadius z ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      nlinarith [h_pr_nonneg z, h_pr_sq z]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (h_norm_le_pr z) hpr_le
  have h_circle1_sub_disk2 : circle1 ⊆ disk2 := by
    intro z hz
    have hz_eq : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
    change z.1 ^ 2 + z.2 ^ 2 ≤ 1
    linarith
  have h_disk2_sub_open32 : disk2 ⊆ openDisk2 (3 / 2) := by
    intro z hz
    have hz_le : z.1 ^ 2 + z.2 ^ 2 ≤ 1 := hz
    change z.1 ^ 2 + z.2 ^ 2 < (3 / 2 : ℝ) ^ 2
    linarith
  have h_open_col_sub_disk2 : openDisk2 (1 - δ₁) ⊆ disk2 := by
    intro z hz
    have hz_lt : z.1 ^ 2 + z.2 ^ 2 < (1 - δ₁) ^ 2 := hz
    change z.1 ^ 2 + z.2 ^ 2 ≤ 1
    nlinarith
  have h_conv_disk2 : Convex ℝ disk2 := by
    intro x hx y hy a b ha hb hab
    have hx_le : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
    have hy_le : y.1 ^ 2 + y.2 ^ 2 ≤ 1 := hy
    change (a • x + b • y).1 ^ 2 + (a • x + b • y).2 ^ 2 ≤ 1
    have h_id : (a • x + b • y).1 ^ 2 + (a • x + b • y).2 ^ 2 =
        (a + b) * (a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2)) -
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h_diff_nonneg : 0 ≤ a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
    have ha_le : a * (x.1 ^ 2 + x.2 ^ 2) ≤ a := by nlinarith
    have hb_le : b * (y.1 ^ 2 + y.2 ^ 2) ≤ b := by nlinarith
    rw [h_id, hab, one_mul]
    linarith
  have h_disk2_compact : IsCompact disk2 := by
    have h_eq : disk2 = Metric.closedBall (0 : ℝ × ℝ) 1 ∩ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1} := by
      ext z
      exact ⟨fun hz => ⟨h_disk2_sub_cb hz, hz⟩, fun hz => hz.2⟩
    rw [h_eq]
    exact (isCompact_closedBall (0 : ℝ × ℝ) 1).inter_right
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have h_disk2_nonempty : disk2.Nonempty :=
    ⟨(0, 0), by change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1; norm_num⟩
  have h_circle1_compact : IsCompact circle1 := by
    have h_eq : circle1 = Metric.closedBall (0 : ℝ × ℝ) 1 ∩ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = 1} := by
      ext z
      exact ⟨fun hz => ⟨h_disk2_sub_cb (h_circle1_sub_disk2 hz), hz⟩, fun hz => hz.2⟩
    rw [h_eq]
    exact (isCompact_closedBall (0 : ℝ × ℝ) 1).inter_right
      (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have h_circle1_nonempty : circle1.Nonempty :=
    ⟨(1, 0), by change (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1; norm_num⟩
  have hΔ_diff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ Δ z :=
    fun z => (hΔ_smooth.differentiable (by simp)) z
  have hD_cont : Continuous (fderiv ℝ Δ) :=
    hΔ_smooth.continuous_fderiv (by simp)
  obtain ⟨z₁, _hz₁_mem, hz₁_max⟩ :=
    h_disk2_compact.exists_isMaxOn h_disk2_nonempty hD_cont.norm.continuousOn
  let M₁ : ℝ := max 1 ‖fderiv ℝ Δ z₁‖
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁_ge1
  have hM₁_nonneg : 0 ≤ M₁ := le_of_lt hM₁_pos
  have hΔ_op_ub : ∀ z ∈ disk2, ‖fderiv ℝ Δ z‖ ≤ M₁ := by
    intro z hz
    exact le_trans (isMaxOn_iff.mp hz₁_max z hz) (le_max_right _ _)
  have hΔ_fderiv_ub : ∀ z ∈ disk2, ∀ u : ℝ × ℝ, ‖fderiv ℝ Δ z u‖ ≤ M₁ * polarRadius u := by
    intro z hz u
    calc ‖fderiv ℝ Δ z u‖
        ≤ ‖fderiv ℝ Δ z‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * ‖u‖ := mul_le_mul_of_nonneg_right (hΔ_op_ub z hz) (norm_nonneg u)
      _ ≤ M₁ * polarRadius u := mul_le_mul_of_nonneg_left (h_norm_le_pr u) hM₁_nonneg
  have h_apply_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ Δ p.1 p.2) :=
    hΔ_smooth.contDiff_fderiv_apply (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  let g₁ : ℝ × ℝ → R3 × ℝ := fun z => fderiv ℝ Δ z (1, 0)
  let g₂ : ℝ × ℝ → R3 × ℝ := fun z => fderiv ℝ Δ z (0, 1)
  have hg₁_smooth : ContDiff ℝ (⊤ : ℕ∞) g₁ :=
    h_apply_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hg₂_smooth : ContDiff ℝ (⊤ : ℕ∞) g₂ :=
    h_apply_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hg₁_diff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ g₁ z :=
    fun z => (hg₁_smooth.differentiable (by simp)) z
  have hg₂_diff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ g₂ z :=
    fun z => (hg₂_smooth.differentiable (by simp)) z
  obtain ⟨z₂₁, _hz₂₁_mem, hz₂₁_max⟩ :=
    h_disk2_compact.exists_isMaxOn h_disk2_nonempty
      ((hg₁_smooth.continuous_fderiv (by simp)).norm.continuousOn)
  obtain ⟨z₂₂, _hz₂₂_mem, hz₂₂_max⟩ :=
    h_disk2_compact.exists_isMaxOn h_disk2_nonempty
      ((hg₂_smooth.continuous_fderiv (by simp)).norm.continuousOn)
  let M₂ : ℝ := max 1 (‖fderiv ℝ g₁ z₂₁‖ + ‖fderiv ℝ g₂ z₂₂‖)
  have hM₂_ge1 : 1 ≤ M₂ := le_max_left _ _
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one hM₂_ge1
  have hM₂_nonneg : 0 ≤ M₂ := le_of_lt hM₂_pos
  have hg₁_op_ub : ∀ z ∈ disk2, ‖fderiv ℝ g₁ z‖ ≤ ‖fderiv ℝ g₁ z₂₁‖ :=
    fun z hz => isMaxOn_iff.mp hz₂₁_max z hz
  have hg₂_op_ub : ∀ z ∈ disk2, ‖fderiv ℝ g₂ z‖ ≤ ‖fderiv ℝ g₂ z₂₂‖ :=
    fun z hz => isMaxOn_iff.mp hz₂₂_max z hz
  have hD_lip_op : ∀ x ∈ disk2, ∀ y ∈ disk2, ‖fderiv ℝ Δ y - fderiv ℝ Δ x‖ ≤ M₂ * ‖y - x‖ := by
    intro x hx y hy
    have hg₁_lip : ‖g₁ y - g₁ x‖ ≤ ‖fderiv ℝ g₁ z₂₁‖ * ‖y - x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hg₁_diff z) hg₁_op_ub h_conv_disk2 hx hy
    have hg₂_lip : ‖g₂ y - g₂ x‖ ≤ ‖fderiv ℝ g₂ z₂₂‖ * ‖y - x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hg₂_diff z) hg₂_op_ub h_conv_disk2 hx hy
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₂_nonneg (norm_nonneg (y - x)))
    intro u
    have hu_eq : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have h_app : (fderiv ℝ Δ y - fderiv ℝ Δ x) u = u.1 • (g₁ y - g₁ x) + u.2 • (g₂ y - g₂ x) := by
      conv_lhs => rw [hu_eq]
      rw [map_add, map_smul, map_smul]
      simp only [ContinuousLinearMap.sub_apply]
      rfl
    have hu1_le : |u.1| ≤ ‖u‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_max_left _ _
    have hu2_le : |u.2| ≤ ‖u‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_max_right _ _
    have h_tri : ‖(fderiv ℝ Δ y - fderiv ℝ Δ x) u‖ ≤
        |u.1| * ‖g₁ y - g₁ x‖ + |u.2| * ‖g₂ y - g₂ x‖ := by
      rw [h_app]
      calc ‖u.1 • (g₁ y - g₁ x) + u.2 • (g₂ y - g₂ x)‖
          ≤ ‖u.1 • (g₁ y - g₁ x)‖ + ‖u.2 • (g₂ y - g₂ x)‖ := norm_add_le _ _
        _ = |u.1| * ‖g₁ y - g₁ x‖ + |u.2| * ‖g₂ y - g₂ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h_b1 : |u.1| * ‖g₁ y - g₁ x‖ ≤ ‖u‖ * (‖fderiv ℝ g₁ z₂₁‖ * ‖y - x‖) :=
      mul_le_mul hu1_le hg₁_lip (norm_nonneg _) (norm_nonneg u)
    have h_b2 : |u.2| * ‖g₂ y - g₂ x‖ ≤ ‖u‖ * (‖fderiv ℝ g₂ z₂₂‖ * ‖y - x‖) :=
      mul_le_mul hu2_le hg₂_lip (norm_nonneg _) (norm_nonneg u)
    have h_sum_M₂ : ‖fderiv ℝ g₁ z₂₁‖ + ‖fderiv ℝ g₂ z₂₂‖ ≤ M₂ := le_max_right _ _
    have h_tot : (‖fderiv ℝ g₁ z₂₁‖ + ‖fderiv ℝ g₂ z₂₂‖) * (‖y - x‖ * ‖u‖) ≤
        M₂ * (‖y - x‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_right h_sum_M₂ (by positivity)
    linarith [show ‖u‖ * (‖fderiv ℝ g₁ z₂₁‖ * ‖y - x‖) + ‖u‖ * (‖fderiv ℝ g₂ z₂₂‖ * ‖y - x‖) =
      (‖fderiv ℝ g₁ z₂₁‖ + ‖fderiv ℝ g₂ z₂₂‖) * (‖y - x‖ * ‖u‖) by ring,
      show M₂ * (‖y - x‖ * ‖u‖) = M₂ * ‖y - x‖ * ‖u‖ by ring]
  have hΔ_lip_taylor : ∀ x ∈ disk2, ∀ y ∈ disk2,
      ‖Δ y - Δ x‖ ≤ M₁ * polarRadius (y - x) ∧
      (∀ u : ℝ × ℝ, ‖(fderiv ℝ Δ y - fderiv ℝ Δ x) u‖ ≤ M₂ * polarRadius (y - x) * polarRadius u) ∧
      ‖Δ y - Δ x - fderiv ℝ Δ x (y - x)‖ ≤ M₂ * (polarRadius (y - x)) ^ 2 := by
    intro x hx y hy
    refine ⟨?_, ?_, ?_⟩
    · calc ‖Δ y - Δ x‖
          ≤ M₁ * ‖y - x‖ :=
            Convex.norm_image_sub_le_of_norm_fderiv_le
              (fun z _ => hΔ_diff z) hΔ_op_ub h_conv_disk2 hx hy
        _ ≤ M₁ * polarRadius (y - x) :=
            mul_le_mul_of_nonneg_left (h_norm_le_pr (y - x)) hM₁_nonneg
    · intro u
      calc ‖(fderiv ℝ Δ y - fderiv ℝ Δ x) u‖
          ≤ ‖fderiv ℝ Δ y - fderiv ℝ Δ x‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * ‖y - x‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hD_lip_op x hx y hy) (norm_nonneg u)
        _ ≤ (M₂ * polarRadius (y - x)) * polarRadius u :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (h_norm_le_pr (y - x)) hM₂_nonneg)
              (h_norm_le_pr u) (norm_nonneg u) (mul_nonneg hM₂_nonneg (h_pr_nonneg (y - x)))
        _ = M₂ * polarRadius (y - x) * polarRadius u := by ring
    · have h_seg_sub : segment ℝ x y ⊆ disk2 := h_conv_disk2.segment_subset hx hy
      have h_seg_fderiv : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ Δ z - fderiv ℝ Δ x‖ ≤ M₂ * ‖y - x‖ := by
        intro z hz
        have hz_d2 : z ∈ disk2 := h_seg_sub hz
        rw [segment_eq_image] at hz
        rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        have h_sub_eq : ((1 - θ) • x + θ • y) - x = θ • (y - x) := by
          ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have h_norm_zx : ‖((1 - θ) • x + θ • y) - x‖ ≤ ‖y - x‖ := by
          rw [h_sub_eq, norm_smul, Real.norm_of_nonneg hθ0]
          nlinarith [norm_nonneg (y - x)]
        calc ‖fderiv ℝ Δ ((1 - θ) • x + θ • y) - fderiv ℝ Δ x‖
            ≤ M₂ * ‖((1 - θ) • x + θ • y) - x‖ := hD_lip_op x hx _ hz_d2
          _ ≤ M₂ * ‖y - x‖ := mul_le_mul_of_nonneg_left h_norm_zx hM₂_nonneg
      have h_mvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
        (s := segment ℝ x y) (φ := fderiv ℝ Δ x) (C := M₂ * ‖y - x‖)
        (fun z _ => hΔ_diff z) h_seg_fderiv (convex_segment x y)
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      have h_sq_le : ‖y - x‖ ^ 2 ≤ (polarRadius (y - x)) ^ 2 := by
        nlinarith [norm_nonneg (y - x), h_norm_le_pr (y - x)]
      calc ‖Δ y - Δ x - fderiv ℝ Δ x (y - x)‖
          ≤ (M₂ * ‖y - x‖) * ‖y - x‖ := h_mvt
        _ = M₂ * ‖y - x‖ ^ 2 := by ring
        _ ≤ M₂ * (polarRadius (y - x)) ^ 2 := mul_le_mul_of_nonneg_left h_sq_le hM₂_nonneg
  let S_imm : Set ((ℝ × ℝ) × (ℝ × ℝ)) := disk2 ×ˢ circle1
  have hS_imm_compact : IsCompact S_imm := h_disk2_compact.prod h_circle1_compact
  have hS_imm_nonempty : S_imm.Nonempty := h_disk2_nonempty.prod h_circle1_nonempty
  let q_imm : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => normSq4 (fderiv ℝ Δ p.1 p.2)
  have h_normSq4_cont : Continuous normSq4 :=
    (continuous_fst.norm.pow 2).add (continuous_snd.pow 2)
  have hq_imm_cont : Continuous q_imm :=
    h_normSq4_cont.comp (hΔ_smooth.continuous_fderiv_apply (by simp))
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    hS_imm_compact.exists_isMinOn hS_imm_nonempty hq_imm_cont.continuousOn
  have hq₀_pos : 0 < q_imm p₀ := by
    have hp₀_d2 : p₀.1 ∈ disk2 := hp₀_mem.1
    have hp₀_c1 : p₀.2 ∈ circle1 := hp₀_mem.2
    have h_inj_p₀ : Function.Injective (fderiv ℝ Δ p₀.1) :=
      hΔ_imm p₀.1 (h_disk2_sub_open32 hp₀_d2)
    have hp₀2_ne : p₀.2 ≠ 0 := by
      intro h0
      have hc1 : p₀.2.1 ^ 2 + p₀.2.2 ^ 2 = 1 := hp₀_c1
      rw [h0] at hc1
      norm_num at hc1
    have hw₀_ne : fderiv ℝ Δ p₀.1 p₀.2 ≠ 0 := by
      intro hw0
      apply hp₀2_ne
      apply h_inj_p₀
      rw [hw0, map_zero]
    have hq_nonneg : 0 ≤ q_imm p₀ := by
      dsimp [q_imm, normSq4]
      positivity
    by_contra hle
    push_neg at hle
    have hq_zero : q_imm p₀ = 0 := le_antisymm hle hq_nonneg
    dsimp [q_imm, normSq4] at hq_zero
    have h1_sq : ‖(fderiv ℝ Δ p₀.1 p₀.2).1‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(fderiv ℝ Δ p₀.1 p₀.2).1‖, sq_nonneg (fderiv ℝ Δ p₀.1 p₀.2).2]
    have h2_sq : (fderiv ℝ Δ p₀.1 p₀.2).2 ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(fderiv ℝ Δ p₀.1 p₀.2).1‖, sq_nonneg (fderiv ℝ Δ p₀.1 p₀.2).2]
    have h1_zero : (fderiv ℝ Δ p₀.1 p₀.2).1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1_sq)
    have h2_zero : (fderiv ℝ Δ p₀.1 p₀.2).2 = 0 := sq_eq_zero_iff.mp h2_sq
    exact hw₀_ne (Prod.ext h1_zero h2_zero)
  let c_imm : ℝ := Real.sqrt (q_imm p₀)
  have hc_imm_pos : 0 < c_imm := Real.sqrt_pos.mpr hq₀_pos
  have hc_imm_sq : c_imm ^ 2 = q_imm p₀ := Real.sq_sqrt (le_of_lt hq₀_pos)
  have h_normSq4_smul : ∀ (a : ℝ) (w : R3 × ℝ), normSq4 (a • w) = a ^ 2 * normSq4 w := by
    intro a w
    unfold normSq4
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul]
    rw [mul_pow, sq_abs]
    ring
  have hΔ_imm_lb : ∀ z ∈ disk2, ∀ u : ℝ × ℝ,
      c_imm ^ 2 * (polarRadius u) ^ 2 ≤ normSq4 (fderiv ℝ Δ z u) := by
    intro z hz u
    by_cases hr0 : polarRadius u = 0
    · have h0 : c_imm ^ 2 * (polarRadius u) ^ 2 = 0 := by rw [hr0]; ring
      rw [h0]
      unfold normSq4
      positivity
    · let r : ℝ := polarRadius u
      have hr0' : r ≠ 0 := hr0
      have hr_pos : 0 < r := lt_of_le_of_ne (h_pr_nonneg u) (Ne.symm hr0')
      let v : ℝ × ℝ := (1 / r) • u
      have hv_c1 : v ∈ circle1 := by
        change v.1 ^ 2 + v.2 ^ 2 = 1
        dsimp [v]
        have h_sum : ((1 / r) * u.1) ^ 2 + ((1 / r) * u.2) ^ 2 = (u.1 ^ 2 + u.2 ^ 2) / r ^ 2 := by
          ring
        rw [h_sum, ← h_pr_sq u]
        exact div_self (pow_ne_zero 2 hr0')
      have hzv_mem : (z, v) ∈ S_imm := ⟨hz, hv_c1⟩
      have hmin_zv : c_imm ^ 2 ≤ q_imm (z, v) := by
        rw [hc_imm_sq]
        exact isMinOn_iff.mp hp₀_min (z, v) hzv_mem
      have hu_eq : u = r • v := by
        dsimp [v]
        rw [smul_smul, mul_one_div_cancel hr0', one_smul]
      calc c_imm ^ 2 * (polarRadius u) ^ 2
          = r ^ 2 * c_imm ^ 2 := by dsimp [r]; ring
        _ ≤ r ^ 2 * q_imm (z, v) := mul_le_mul_of_nonneg_left hmin_zv (sq_nonneg r)
        _ = normSq4 (r • fderiv ℝ Δ z v) := (h_normSq4_smul r (fderiv ℝ Δ z v)).symm
        _ = normSq4 (fderiv ℝ Δ z (r • v)) := by rw [← (fderiv ℝ Δ z).map_smul r v]
        _ = normSq4 (fderiv ℝ Δ z u) := by rw [← hu_eq]
  let c_xy : ℝ := c_det / M₁
  have hc_xy_pos : 0 < c_xy := div_pos hc_det_pos hM₁_pos
  let π_xy : (R3 × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.prod
      ((inscribedProjR3 0).comp (ContinuousLinearMap.fst ℝ R3 ℝ))
      ((inscribedProjR3 1).comp (ContinuousLinearMap.fst ℝ R3 ℝ))
  have hfderiv_xy : ∀ (z v : ℝ × ℝ),
      fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z v = projXY (fderiv ℝ Δ z v).1 := by
    intro z v
    have hcomp_fn : (projXY ∘ Prod.fst ∘ Δ) = (⇑π_xy ∘ Δ) := by
      funext w
      rfl
    rw [hcomp_fn, fderiv_comp z π_xy.differentiableAt (hΔ_diff z), π_xy.fderiv]
    rfl
  have hΔ_crit_xy : ∀ p ∈ Crits,
      (∃ s_p : ℝ, (s_p = 1 ∨ s_p = -1) ∧
        ∀ z ∈ Metric.closedBall p ρ,
          c_det ≤ s_p * det2Linear (fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z)) ∧
      (∀ z ∈ Metric.closedBall p ρ, ∀ u : ℝ × ℝ,
        c_xy ^ 2 * (polarRadius u) ^ 2 ≤
          ((fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z u).1) ^ 2 +
          ((fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z u).2) ^ 2) := by
    intro p hp
    rcases hDet p hp with ⟨_hInj_xy, ⟨s_p, hs_p_sign, hs_p_det⟩⟩
    refine ⟨⟨s_p, hs_p_sign, hs_p_det⟩, ?_⟩
    intro z hz u
    have hz_d2 : z ∈ disk2 := h_open_col_sub_disk2 (hCrits_ball p hp z hz)
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z
    have hL_sq_ub : ∀ v : ℝ × ℝ, ((L v).1) ^ 2 + ((L v).2) ^ 2 ≤ M₁ ^ 2 * (polarRadius v) ^ 2 := by
      intro v
      dsimp [L]
      rw [hfderiv_xy z v]
      let w : R3 × ℝ := fderiv ℝ Δ z v
      have hw_ub : ‖w‖ ≤ M₁ * polarRadius v := hΔ_fderiv_ub z hz_d2 v
      have hw1_ub : ‖w.1‖ ≤ M₁ * polarRadius v := le_trans (norm_fst_le w) hw_ub
      have hw1_sq : ‖w.1‖ ^ 2 ≤ (M₁ * polarRadius v) ^ 2 := by
        nlinarith [norm_nonneg w.1]
      have h_proj_le : ((projXY w.1).1) ^ 2 + ((projXY w.1).2) ^ 2 ≤ ‖w.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have h2 : 0 ≤ (w.1.ofLp 2) ^ 2 := sq_nonneg _
        change (w.1.ofLp 0) ^ 2 + (w.1.ofLp 1) ^ 2 ≤
          (w.1.ofLp 0) ^ 2 + (w.1.ofLp 1) ^ 2 + (w.1.ofLp 2) ^ 2
        linarith
      calc ((projXY w.1).1) ^ 2 + ((projXY w.1).2) ^ 2
          ≤ ‖w.1‖ ^ 2 := h_proj_le
        _ ≤ (M₁ * polarRadius v) ^ 2 := hw1_sq
        _ = M₁ ^ 2 * (polarRadius v) ^ 2 := by ring
    have hL_lin : ∀ v : ℝ × ℝ,
        (L v).1 = v.1 * (L (1, 0)).1 + v.2 * (L (0, 1)).1 ∧
        (L v).2 = v.1 * (L (1, 0)).2 + v.2 * (L (0, 1)).2 := by
      intro v
      have hv_eq : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hmap : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
        conv_lhs => rw [hv_eq]
        rw [map_add, map_smul, map_smul]
      constructor
      · have h1 := congrArg Prod.fst hmap
        simpa [Prod.smul_fst, smul_eq_mul] using h1
      · have h2 := congrArg Prod.snd hmap
        simpa [Prod.smul_snd, smul_eq_mul] using h2
    let u_perp : ℝ × ℝ := (-u.2, u.1)
    have h_cross : (L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1 =
        (u.1 ^ 2 + u.2 ^ 2) * det2Linear L := by
      have ⟨hu1, hu2⟩ := hL_lin u
      have ⟨hup1, hup2⟩ := hL_lin u_perp
      dsimp [u_perp] at hup1 hup2
      rw [hu1, hu2, hup1, hup2]
      unfold det2Linear
      ring
    let R2 : ℝ := (polarRadius u) ^ 2
    have hR2_eq : R2 = u.1 ^ 2 + u.2 ^ 2 := h_pr_sq u
    have hR2_nonneg : 0 ≤ R2 := sq_nonneg _
    have h_uperp_pr_sq : (polarRadius u_perp) ^ 2 = R2 := by
      rw [h_pr_sq u_perp, hR2_eq]
      dsimp [u_perp]
      ring
    by_cases hR2_zero : (polarRadius u) ^ 2 = 0
    · change c_xy ^ 2 * (polarRadius u) ^ 2 ≤ ((L u).1) ^ 2 + ((L u).2) ^ 2
      rw [hR2_zero, mul_zero]
      positivity
    · have hR2_pos : 0 < R2 := lt_of_le_of_ne hR2_nonneg (Ne.symm hR2_zero)
      have hdet_z : c_det ≤ s_p * det2Linear L := hs_p_det z hz
      have hsp_sq : s_p ^ 2 = 1 := by
        rcases hs_p_sign with rfl | rfl <;> norm_num
      have h_mul_det : c_det * R2 ≤ s_p * ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1) := by
        rw [h_cross, hR2_eq]
        have h1 : c_det * (u.1 ^ 2 + u.2 ^ 2) ≤ (s_p * det2Linear L) * (u.1 ^ 2 + u.2 ^ 2) :=
          mul_le_mul_of_nonneg_right hdet_z (by positivity)
        linarith [show (s_p * det2Linear L) * (u.1 ^ 2 + u.2 ^ 2) =
          s_p * ((u.1 ^ 2 + u.2 ^ 2) * det2Linear L) by ring]
      have h_cdet_R2_nonneg : 0 ≤ c_det * R2 := by positivity
      have h_sq_cross : c_det ^ 2 * R2 ^ 2 ≤
          ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1) ^ 2 := by
        have hsq : (c_det * R2) ^ 2 ≤
            (s_p * ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1)) ^ 2 := by
          nlinarith
        calc c_det ^ 2 * R2 ^ 2
            = (c_det * R2) ^ 2 := by ring
          _ ≤ (s_p * ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1)) ^ 2 := hsq
          _ = s_p ^ 2 * ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1) ^ 2 := by ring
          _ = ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1) ^ 2 := by rw [hsp_sq, one_mul]
      have h_lagrange : ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1) ^ 2 ≤
          (((L u).1) ^ 2 + ((L u).2) ^ 2) * (((L u_perp).1) ^ 2 + ((L u_perp).2) ^ 2) := by
        have h_id : (((L u).1) ^ 2 + ((L u).2) ^ 2) * (((L u_perp).1) ^ 2 + ((L u_perp).2) ^ 2) -
            ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1) ^ 2 =
            ((L u).1 * (L u_perp).1 + (L u).2 * (L u_perp).2) ^ 2 := by ring
        have h_nn : 0 ≤ ((L u).1 * (L u_perp).1 + (L u).2 * (L u_perp).2) ^ 2 := sq_nonneg _
        linarith
      have h_uperp_ub : ((L u_perp).1) ^ 2 + ((L u_perp).2) ^ 2 ≤ M₁ ^ 2 * R2 := by
        simpa [h_uperp_pr_sq] using hL_sq_ub u_perp
      have h_prod_ub : c_det ^ 2 * R2 ^ 2 ≤
          (((L u).1) ^ 2 + ((L u).2) ^ 2) * (M₁ ^ 2 * R2) := by
        calc c_det ^ 2 * R2 ^ 2
            ≤ ((L u).1 * (L u_perp).2 - (L u).2 * (L u_perp).1) ^ 2 := h_sq_cross
          _ ≤ (((L u).1) ^ 2 + ((L u).2) ^ 2) * (((L u_perp).1) ^ 2 + ((L u_perp).2) ^ 2) :=
              h_lagrange
          _ ≤ (((L u).1) ^ 2 + ((L u).2) ^ 2) * (M₁ ^ 2 * R2) :=
              mul_le_mul_of_nonneg_left h_uperp_ub (by positivity)
      have h_cancel : c_det ^ 2 * R2 ≤ M₁ ^ 2 * (((L u).1) ^ 2 + ((L u).2) ^ 2) := by
        have h_rearr : (M₁ ^ 2 * (((L u).1) ^ 2 + ((L u).2) ^ 2) - c_det ^ 2 * R2) * R2 ≥ 0 := by
          linarith
        nlinarith
      change (c_det / M₁) ^ 2 * R2 ≤ ((L u).1) ^ 2 + ((L u).2) ^ 2
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hM₁_pos 2)]
      linarith
  let r_loc : ℝ := min (1 / 4) (min (ρ / 4) (min c_imm c_xy / (256 * M₂)))
  have hc_min_pos : 0 < min c_imm c_xy := lt_min hc_imm_pos hc_xy_pos
  have hr_loc_pos : 0 < r_loc :=
    lt_min (by norm_num)
      (lt_min (by linarith) (div_pos hc_min_pos (by positivity)))
  have hr_loc_le_qtr : r_loc ≤ 1 / 4 := min_le_left _ _
  have hr_loc_le_ρ : r_loc ≤ ρ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_loc_le_M₂ : r_loc ≤ min c_imm c_xy / (256 * M₂) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_loc_M₂_bound : M₂ * (2 * r_loc) ≤ min c_imm c_xy / 128 := by
    have hM₂_ne : M₂ ≠ 0 := ne_of_gt hM₂_pos
    calc M₂ * (2 * r_loc)
        = (2 * M₂) * r_loc := by ring
      _ ≤ (2 * M₂) * (min c_imm c_xy / (256 * M₂)) :=
          mul_le_mul_of_nonneg_left hr_loc_le_M₂ (by positivity)
      _ = min c_imm c_xy / 128 := by
          field_simp [hM₂_ne]
          ring
  let K_far : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (disk2 ×ˢ disk2) ∩ {q | r_loc ^ 2 ≤ (q.2.1 - q.1.1) ^ 2 + (q.2.2 - q.1.2) ^ 2}
  have hK_far_closed_rhs :
      IsClosed {q : (ℝ × ℝ) × (ℝ × ℝ) | r_loc ^ 2 ≤ (q.2.1 - q.1.1) ^ 2 + (q.2.2 - q.1.2) ^ 2} := by
    refine isClosed_le continuous_const ?_
    exact (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).pow 2).add
      (((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).pow 2)
  have hK_far_compact : IsCompact K_far :=
    (h_disk2_compact.prod h_disk2_compact).inter_right hK_far_closed_rhs
  have hK_far_nonempty : K_far.Nonempty := by
    refine ⟨(((0 : ℝ), (0 : ℝ)), (r_loc, (0 : ℝ))), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
      norm_num
    · change r_loc ^ 2 + (0 : ℝ) ^ 2 ≤ 1
      nlinarith [hr_loc_pos, hr_loc_le_qtr]
    · change r_loc ^ 2 ≤ (r_loc - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2
      linarith [show (r_loc - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = r_loc ^ 2 by ring]
  let f_far : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => ‖Δ q.2 - Δ q.1‖
  have hf_far_cont : Continuous f_far :=
    ((hΔ_smooth.continuous.comp continuous_snd).sub (hΔ_smooth.continuous.comp continuous_fst)).norm
  obtain ⟨q_min, hq_min_mem, hq_min_min⟩ :=
    hK_far_compact.exists_isMinOn hK_far_nonempty hf_far_cont.continuousOn
  let m_far : ℝ := ‖Δ q_min.2 - Δ q_min.1‖
  have hm_far_pos : 0 < m_far := by
    have hq1_d2 : q_min.1 ∈ disk2 := hq_min_mem.1.1
    have hq2_d2 : q_min.2 ∈ disk2 := hq_min_mem.1.2
    have hq_dist_sq : r_loc ^ 2 ≤ (q_min.2.1 - q_min.1.1) ^ 2 + (q_min.2.2 - q_min.1.2) ^ 2 :=
      hq_min_mem.2
    have hq_ne : q_min.1 ≠ q_min.2 := by
      intro heq
      rw [heq] at hq_dist_sq
      have h0 : (q_min.2.1 - q_min.2.1) ^ 2 + (q_min.2.2 - q_min.2.2) ^ 2 = 0 := by ring
      rw [h0] at hq_dist_sq
      nlinarith [pow_pos hr_loc_pos 2]
    have hΔ_ne : Δ q_min.2 ≠ Δ q_min.1 := fun hEq =>
      hq_ne (hΔ_inj (h_disk2_sub_open32 hq2_d2) (h_disk2_sub_open32 hq1_d2) hEq).symm
    exact norm_sub_pos_iff.mpr hΔ_ne
  have hΔ_far : ∀ x ∈ disk2, ∀ y ∈ disk2, r_loc ≤ polarRadius (y - x) → m_far ≤ ‖Δ y - Δ x‖ := by
    intro x hx y hy hfar
    have h_sq : r_loc ^ 2 ≤ (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by
      have h1 : r_loc ^ 2 ≤ (polarRadius (y - x)) ^ 2 := by
        nlinarith [hr_loc_pos]
      simpa [h_pr_sq (y - x)] using h1
    have hxy_mem : (x, y) ∈ K_far := ⟨⟨hx, hy⟩, h_sq⟩
    exact isMinOn_iff.mp hq_min_min (x, y) hxy_mem
  exact ⟨M₁, M₂, c_imm, c_xy, r_loc, m_far, c_grad, c_det,
    hM₁_ge1, hM₂_ge1, hc_imm_pos, hc_xy_pos,
    hr_loc_pos, hr_loc_le_qtr, hr_loc_le_ρ, hr_loc_M₂_bound,
    hm_far_pos, hc_grad_pos, hc_det_pos,
    hΔ_fderiv_ub, hΔ_lip_taylor, hΔ_imm_lb, hΔ_far, hGrad, hΔ_crit_xy⟩


theorem smooth_diagram_pigeonhole_spec (Ktilde : Knot) (D : PlanarDiagram)
    (hProj : ProjectsDirectlyTo Ktilde D) :
    ∃ (τ_sm : ℤ → ℝ) (M_K M_2 c_xy δ_θ ε_cr c_sep δ_z c_det : ℝ),
      SmoothDiagramSpec Ktilde D τ_sm M_K M_2 c_xy δ_θ ε_cr c_sep δ_z c_det :=
by
  rcases hProj with ⟨hSingle, hImmXY, τ_sm, hMono, hPer1, hArcInj, hArcNe, hCross⟩
  let n : ℕ := D.length
  let f : ℝ → ℝ × ℝ := projXY ∘ Ktilde.curve

  have hPer1' : ∀ k : ℤ, τ_sm (k + 2 * (n : ℤ)) = τ_sm k + 2 * Real.pi := by
    intro k
    have hk : k + (2 * D.length : ℕ) = k + 2 * (n : ℤ) := by push_cast; rfl
    rw [← hk]
    exact hPer1 k
  have hτ_nat : ∀ (m : ℕ) (k : ℤ),
      τ_sm (k + 2 * (n : ℤ) * (m : ℤ)) = τ_sm k + (m : ℝ) * (2 * Real.pi) := by
    intro m
    induction m with
    | zero =>
        intro k
        simp
    | succ m ih =>
        intro k
        have h_idx : k + 2 * (n : ℤ) * ((m + 1 : ℕ) : ℤ) =
            (k + 2 * (n : ℤ) * (m : ℤ)) + 2 * (n : ℤ) := by
          push_cast; ring
        rw [h_idx, hPer1', ih]
        push_cast; ring
  have hτsm_per : ∀ k p : ℤ,
      τ_sm (k + (2 * (n : ℤ)) * p) = τ_sm k + (p : ℝ) * (2 * Real.pi) := by
    intro k p
    rcases p with m | m
    · simpa using hτ_nat m k
    · have hm : (Int.negSucc m : ℤ) + ((m + 1 : ℕ) : ℤ) = 0 := by omega
      have hm_r : (Int.negSucc m : ℝ) + ((m + 1 : ℕ) : ℝ) = 0 := by exact_mod_cast hm
      have hm_eq : (Int.negSucc m : ℝ) = -((m + 1 : ℕ) : ℝ) := eq_neg_of_add_eq_zero_left hm_r
      have h_idx : (k + 2 * (n : ℤ) * Int.negSucc m) + 2 * (n : ℤ) * ((m + 1 : ℕ) : ℤ) = k := by
        calc (k + 2 * (n : ℤ) * Int.negSucc m) + 2 * (n : ℤ) * ((m + 1 : ℕ) : ℤ)
            = k + 2 * (n : ℤ) * ((Int.negSucc m : ℤ) + ((m + 1 : ℕ) : ℤ)) := by ring
          _ = k + 2 * (n : ℤ) * 0 := by rw [hm]
          _ = k := by ring
      have h_back := hτ_nat (m + 1) (k + 2 * (n : ℤ) * Int.negSucc m)
      rw [h_idx] at h_back
      rw [hm_eq]
      linarith

  have hSingle_unfold := hSingle
  unfold isSingleKnotDiagramBool at hSingle_unfold
  simp only [Bool.and_eq_true] at hSingle_unfold
  rcases hSingle_unfold with ⟨⟨hWF, _⟩, hSort_beq⟩
  unfold isWellFormedDiagramBool at hWF
  simp only [Bool.and_eq_true] at hWF
  rcases hWF with ⟨hble1, _⟩
  have hn_pos : 1 ≤ n := Nat.ble_eq.mp hble1
  let L_in : List ℕ := D.flatMap (fun c => [c.1, crossingOverIn c])
  let L_target : List ℕ := (List.range (2 * n)).map (fun k => k + 1)
  have hSortEq : sortNatList L_in = L_target := beq_iff_eq.mp hSort_beq
  have h_ins_perm : ∀ (x : ℕ) (L : List ℕ), (insertSortedNat x L).Perm (x :: L) := by
    intro x L
    induction L with
    | nil => exact List.Perm.refl [x]
    | cons y ys ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y ys)
  have h_sort_perm : ∀ L : List ℕ, (sortNatList L).Perm L := by
    intro L
    induction L with
    | nil => exact List.Perm.refl []
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)
  have hPerm : L_in.Perm L_target := by
    have hp := (h_sort_perm L_in).symm
    rwa [hSortEq] at hp
  have hTarget_nodup : L_target.Nodup :=
    List.nodup_range.map (fun k₁ k₂ hk => by omega)
  have hIn_nodup : L_in.Nodup := hPerm.nodup_iff.mpr hTarget_nodup
  have hIn_mem : ∀ a : ℕ, a ∈ L_in ↔ 1 ≤ a ∧ a ≤ 2 * n := by
    intro a
    rw [hPerm.mem_iff]
    dsimp [L_target]
    rw [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      omega
    · rintro ⟨ha1, ha2⟩
      refine ⟨a - 1, ?_, by omega⟩
      rw [List.mem_range]
      omega

  have hPair_ind : ∀ (xs : List Crossing),
      (xs.flatMap (fun c => [c.1, crossingOverIn c])).Nodup →
      (∀ i : Fin xs.length, (xs[i.val]'i.isLt).1 ≠ crossingOverIn (xs[i.val]'i.isLt)) ∧
      (∀ i j : Fin xs.length, i.val < j.val →
        ∀ x ∈ [(xs[i.val]'i.isLt).1, crossingOverIn (xs[i.val]'i.isLt)],
        ∀ y ∈ [(xs[j.val]'j.isLt).1, crossingOverIn (xs[j.val]'j.isLt)],
        x ≠ y) := by
    intro xs
    induction xs with
    | nil =>
        intro _
        exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | cons c rest ih =>
        intro hnd
        change (c.1 :: crossingOverIn c :: rest.flatMap (fun c => [c.1, crossingOverIn c])).Nodup at hnd
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hc_not, hnd2⟩
        rw [List.mem_cons, not_or] at hc_not
        rcases hc_not with ⟨hc_ne_co, hc_not_rest⟩
        rw [List.nodup_cons] at hnd2
        rcases hnd2 with ⟨hco_not_rest, hrest_nd⟩
        obtain ⟨ih_within, ih_cross⟩ := ih hrest_nd
        constructor
        · rintro ⟨_ | k, hk⟩
          · exact hc_ne_co
          · exact ih_within ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        · rintro ⟨_ | i', hi⟩ ⟨_ | j', hj⟩ hij x hx y hy
          · omega
          · have hx_not : x ∉ rest.flatMap (fun c => [c.1, crossingOverIn c]) := by
              simp only [List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact hc_not_rest
              · exact hco_not_rest
            have hy_mem : y ∈ rest.flatMap (fun c => [c.1, crossingOverIn c]) := by
              simp only [List.getElem_cons_succ] at hy
              have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
              have hmem : rest[j']'hj' ∈ rest := by simp
              exact List.mem_flatMap.mpr ⟨rest[j']'hj', hmem, hy⟩
            intro hxy
            rw [hxy] at hx_not
            exact hx_not hy_mem
          · simp at hij
          · simp only [List.getElem_cons_succ] at hx hy
            exact ih_cross ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩
              (by simp at hij ⊢; omega) x hx y hy

  obtain ⟨hWithin, hCrossOrd⟩ := hPair_ind D hIn_nodup
  have hArcBounds : ∀ r : Fin n,
      1 ≤ (D[r.val]'r.isLt).1 ∧
      (D[r.val]'r.isLt).1 ≤ 2 * n ∧
      1 ≤ crossingOverIn (D[r.val]'r.isLt) ∧
      crossingOverIn (D[r.val]'r.isLt) ≤ 2 * n ∧
      (D[r.val]'r.isLt).1 ≠ crossingOverIn (D[r.val]'r.isLt) := by
    intro r
    have hcr_mem : D[r.val]'r.isLt ∈ D := by simp
    have hu_in : (D[r.val]'r.isLt).1 ∈ L_in :=
      List.mem_flatMap.mpr ⟨D[r.val]'r.isLt, hcr_mem, by simp⟩
    have ho_in : crossingOverIn (D[r.val]'r.isLt) ∈ L_in :=
      List.mem_flatMap.mpr ⟨D[r.val]'r.isLt, hcr_mem, by simp⟩
    obtain ⟨hu1, hu2⟩ := (hIn_mem _).mp hu_in
    obtain ⟨ho1, ho2⟩ := (hIn_mem _).mp ho_in
    exact ⟨hu1, hu2, ho1, ho2, hWithin r⟩
  have hArcDisj : ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ →
      (D[r₁.val]'r₁.isLt).1 ≠ (D[r₂.val]'r₂.isLt).1 ∧
      (D[r₁.val]'r₁.isLt).1 ≠ crossingOverIn (D[r₂.val]'r₂.isLt) ∧
      crossingOverIn (D[r₁.val]'r₁.isLt) ≠ crossingOverIn (D[r₂.val]'r₂.isLt) := by
    intro r₁ r₂ hne
    have hval_ne : r₁.val ≠ r₂.val := fun hv => hne (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨hCrossOrd r₁ r₂ hlt _ (by simp) _ (by simp),
             hCrossOrd r₁ r₂ hlt _ (by simp) _ (by simp),
             hCrossOrd r₁ r₂ hlt _ (by simp) _ (by simp)⟩
    · exact ⟨(hCrossOrd r₂ r₁ hgt _ (by simp) _ (by simp)).symm,
             (hCrossOrd r₂ r₁ hgt _ (by simp) _ (by simp)).symm,
             (hCrossOrd r₂ r₁ hgt _ (by simp) _ (by simp)).symm⟩
  have hArcSurj : ∀ a : ℕ, 1 ≤ a → a ≤ 2 * n →
      ∃ r : Fin n, a = (D[r.val]'r.isLt).1 ∨ a = crossingOverIn (D[r.val]'r.isLt) := by
    intro a ha1 ha2
    have ha_in : a ∈ L_in := (hIn_mem a).mpr ⟨ha1, ha2⟩
    rcases List.mem_flatMap.mp ha_in with ⟨c, hc_mem, ha_pair⟩
    rcases List.mem_iff_getElem.mp hc_mem with ⟨i, hi, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pair
    exact ⟨⟨i, hi⟩, ha_pair⟩

  have hprojXY_smooth : ContDiff ℝ (⊤ : ℕ∞) projXY :=
    (((ContinuousLinearMap.proj (0 : Fin 3)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap).contDiff).prodMk
    (((ContinuousLinearMap.proj (1 : Fin 3)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap).contDiff)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := hprojXY_smooth.comp Ktilde.smooth
  have hK_diff : Differentiable ℝ Ktilde.curve := Ktilde.smooth.differentiable (by simp)
  have hK_c1 : ContDiff ℝ 1 Ktilde.curve := Ktilde.smooth.of_le (by simp)
  have hdK_cont : Continuous (deriv Ktilde.curve) := hK_c1.continuous_deriv le_rfl
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  have hf_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := hf_smooth.of_le (by simp)
  have hdf_c1 : ContDiff ℝ 1 (deriv f) := hf_c2.deriv'
  have hdf_cont : Continuous (deriv f) := hdf_c1.continuous
  have hdf_diff : Differentiable ℝ (deriv f) := hdf_c1.differentiable (by simp)
  have hddf_cont : Continuous (deriv (deriv f)) := hdf_c1.continuous_deriv le_rfl

  have h_deriv_per : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : ℝ → E), (∀ t : ℝ, g (t + 2 * Real.pi) = g t) →
      ∀ θ : ℝ, deriv g (θ + 2 * Real.pi) = deriv g θ := by
    intro E _ _ g hg θ
    have hfun : (fun x : ℝ => g (x + 2 * Real.pi)) = g := funext hg
    calc deriv g (θ + 2 * Real.pi)
        = deriv (fun x : ℝ => g (x + 2 * Real.pi)) θ :=
          (deriv_comp_add_const g (2 * Real.pi) θ).symm
      _ = deriv g θ := by rw [hfun]
  have hf_per1 : ∀ t : ℝ, f (t + 2 * Real.pi) = f t :=
    fun t => congrArg projXY (Ktilde.periodic t)
  have hdK_per1 : ∀ t : ℝ, deriv Ktilde.curve (t + 2 * Real.pi) = deriv Ktilde.curve t :=
    h_deriv_per Ktilde.curve Ktilde.periodic
  have hdf_per1 : ∀ t : ℝ, deriv f (t + 2 * Real.pi) = deriv f t :=
    h_deriv_per f hf_per1
  have hddf_per1 : ∀ t : ℝ, deriv (deriv f) (t + 2 * Real.pi) = deriv (deriv f) t :=
    h_deriv_per (deriv f) hdf_per1

  have h_per_int : ∀ {α : Type} (g : ℝ → α),
      (∀ t : ℝ, g (t + 2 * Real.pi) = g t) →
      ∀ (t : ℝ) (p : ℤ), g (t + (p : ℝ) * (2 * Real.pi)) = g t := by
    intro α g hg
    have h_nat : ∀ (m : ℕ) (t : ℝ), g (t + (m : ℝ) * (2 * Real.pi)) = g t := by
      intro m
      induction m with
      | zero => intro t; simp
      | succ m ih =>
          intro t
          have heq : t + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              (t + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
            push_cast; ring
          rw [heq, hg, ih]
    intro t p
    rcases p with m | m
    · exact h_nat m t
    · have hm : (Int.negSucc m : ℤ) + ((m + 1 : ℕ) : ℤ) = 0 := by omega
      have hm_r : (Int.negSucc m : ℝ) + ((m + 1 : ℕ) : ℝ) = 0 := by exact_mod_cast hm
      have h_eq : (t + (Int.negSucc m : ℝ) * (2 * Real.pi)) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = t := by
        calc (t + (Int.negSucc m : ℝ) * (2 * Real.pi)) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)
            = t + ((Int.negSucc m : ℝ) + ((m + 1 : ℕ) : ℝ)) * (2 * Real.pi) := by ring
          _ = t + 0 * (2 * Real.pi) := by rw [hm_r]
          _ = t := by ring
      have h1 := h_nat (m + 1) (t + (Int.negSucc m : ℝ) * (2 * Real.pi))
      rw [h_eq] at h1
      exact h1.symm

  let I_per : Set ℝ := Set.Icc 0 (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hI_comp : IsCompact I_per := isCompact_Icc
  have hI_ne : I_per.Nonempty := Set.nonempty_Icc.mpr (le_of_lt h2pi_pos)

  have h_mod_Icc : ∀ θ : ℝ,
      let m : ℤ := Int.floor (θ / (2 * Real.pi))
      θ - (m : ℝ) * (2 * Real.pi) ∈ I_per := by
    intro θ m
    have hlo : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hhi : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (m : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi_pos).mp hlo
    have h2 : θ < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hhi
    exact ⟨by linarith, by linarith⟩

  have h_per_Icc : ∀ {α : Type} (g : ℝ → α),
      (∀ t : ℝ, g (t + 2 * Real.pi) = g t) →
      ∀ θ : ℝ, ∃ θ₀ ∈ I_per, g θ = g θ₀ := by
    intro α g hg θ
    let m : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
    refine ⟨θ₀, h_mod_Icc θ, ?_⟩
    have heq : θ = θ₀ + (m : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    conv_lhs => rw [heq]
    exact h_per_int g hg θ₀ m

  let ψ₁ : ℝ → ℝ := fun θ => max ‖deriv Ktilde.curve θ‖ ‖deriv f θ‖ + 1
  have hψ₁_cont : Continuous ψ₁ :=
    (hdK_cont.norm.max hdf_cont.norm).add continuous_const
  obtain ⟨θ_max1, _, hθ_max1⟩ := hI_comp.exists_isMaxOn hI_ne hψ₁_cont.continuousOn
  let M_K : ℝ := ψ₁ θ_max1
  have hMK_pos : 0 < M_K := by
    have h0 : 0 ≤ max ‖deriv Ktilde.curve θ_max1‖ ‖deriv f θ_max1‖ :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    dsimp [M_K, ψ₁]
    linarith
  have hdK_le : ∀ θ : ℝ, ‖deriv Ktilde.curve θ‖ ≤ M_K := by
    intro θ
    obtain ⟨θ₀, hθ₀_mem, h_eq⟩ := h_per_Icc (fun t => ‖deriv Ktilde.curve t‖)
      (fun t => congrArg norm (hdK_per1 t)) θ
    rw [h_eq]
    have hmax : ψ₁ θ₀ ≤ M_K := hθ_max1 hθ₀_mem
    have hle : ‖deriv Ktilde.curve θ₀‖ ≤ max ‖deriv Ktilde.curve θ₀‖ ‖deriv f θ₀‖ := le_max_left _ _
    dsimp [ψ₁] at hmax
    linarith
  have hDf_le : ∀ θ : ℝ, ‖deriv f θ‖ ≤ M_K := by
    intro θ
    obtain ⟨θ₀, hθ₀_mem, h_eq⟩ := h_per_Icc (fun t => ‖deriv f t‖)
      (fun t => congrArg norm (hdf_per1 t)) θ
    rw [h_eq]
    have hmax : ψ₁ θ₀ ≤ M_K := hθ_max1 hθ₀_mem
    have hle : ‖deriv f θ₀‖ ≤ max ‖deriv Ktilde.curve θ₀‖ ‖deriv f θ₀‖ := le_max_right _ _
    dsimp [ψ₁] at hmax
    linarith
  have hLipK : ∀ θ₁ θ₂ : ℝ, ‖Ktilde.curve θ₁ - Ktilde.curve θ₂‖ ≤ M_K * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hK_diff t) (fun t _ => hdK_le t) convex_univ
      (Set.mem_univ θ₂) (Set.mem_univ θ₁)
    rwa [Real.norm_eq_abs] at h

  let ψ₂ : ℝ → ℝ := fun θ => max ‖deriv (deriv f) θ‖ 1
  have hψ₂_cont : Continuous ψ₂ := hddf_cont.norm.max continuous_const
  obtain ⟨θ_max2, _, hθ_max2⟩ := hI_comp.exists_isMaxOn hI_ne hψ₂_cont.continuousOn
  let M_2 : ℝ := ψ₂ θ_max2
  have hM2_pos : 0 < M_2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hddf_le : ∀ θ : ℝ, ‖deriv (deriv f) θ‖ ≤ M_2 := by
    intro θ
    obtain ⟨θ₀, hθ₀_mem, h_eq⟩ := h_per_Icc (fun t => ‖deriv (deriv f) t‖)
      (fun t => congrArg norm (hddf_per1 t)) θ
    rw [h_eq]
    exact le_trans (le_max_left _ _) (hθ_max2 hθ₀_mem)
  have hLipDf : ∀ θ₁ θ₂ : ℝ, ‖deriv f θ₁ - deriv f θ₂‖ ≤ M_2 * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hdf_diff t) (fun t _ => hddf_le t) convex_univ
      (Set.mem_univ θ₂) (Set.mem_univ θ₁)
    rwa [Real.norm_eq_abs] at h

  have hTay2 : ∀ θ h : ℝ, ‖f (θ + h) - f θ - h • deriv f θ‖ ≤ M_2 * h ^ 2 := by
    intro θ h
    let φ : ℝ → ℝ × ℝ := fun t => f (θ + t * h) - (t * h) • deriv f θ
    have hφ_has : ∀ t : ℝ, HasDerivAt φ (h • deriv f (θ + t * h) - h • deriv f θ) t := by
      intro t
      have hu : HasDerivAt (fun s : ℝ => θ + s * h) h t := by
        have h_id := ((hasDerivAt_id t).mul_const h).const_add θ
        rwa [one_mul] at h_id
      have h1 : HasDerivAt (fun s : ℝ => f (θ + s * h)) (h • deriv f (θ + t * h)) t :=
        (hf_diff (θ + t * h)).hasDerivAt.scomp t hu
      have h2 : HasDerivAt (fun s : ℝ => (s * h) • deriv f θ) (h • deriv f θ) t := by
        have h_sm := ((hasDerivAt_id t).mul_const h).smul_const (deriv f θ)
        rwa [one_mul] at h_sm
      exact h1.sub h2
    have hφ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ M_2 * h ^ 2 := by
      intro t ht
      rw [(hφ_has t).deriv, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hlip := hLipDf (θ + t * h) θ
      have hsub : θ + t * h - θ = t * h := by ring
      rw [hsub, abs_mul, abs_of_nonneg ht.1] at hlip
      calc |h| * ‖deriv f (θ + t * h) - deriv f θ‖
          ≤ |h| * (M_2 * (t * |h|)) := mul_le_mul_of_nonneg_left hlip (abs_nonneg h)
        _ = t * (M_2 * |h| ^ 2) := by ring
        _ = t * (M_2 * h ^ 2) := by rw [sq_abs]
        _ ≤ 1 * (M_2 * h ^ 2) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ = M_2 * h ^ 2 := one_mul _
    have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hφ_has t).differentiableAt) hφ_bound (convex_Icc (0 : ℝ) 1)
      (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
    have hφ_diff : φ 1 - φ 0 = f (θ + h) - f θ - h • deriv f θ := by
      dsimp [φ]
      simp only [one_mul, zero_mul, zero_smul, sub_zero]
      abel
    rw [h10, mul_one, hφ_diff] at h_mvt
    exact h_mvt

  let spdSq : ℝ → ℝ := fun θ => (deriv f θ).1 ^ 2 + (deriv f θ).2 ^ 2
  have hspd_cont : Continuous spdSq :=
    ((continuous_fst.comp hdf_cont).pow 2).add ((continuous_snd.comp hdf_cont).pow 2)
  have hspd_pos : ∀ θ : ℝ, 0 < spdSq θ := by
    intro θ
    by_contra hle
    push_neg at hle
    have h1 : (deriv f θ).1 = 0 := by
      dsimp [spdSq] at hle
      nlinarith [sq_nonneg (deriv f θ).1, sq_nonneg (deriv f θ).2]
    have h2 : (deriv f θ).2 = 0 := by
      dsimp [spdSq] at hle
      nlinarith [sq_nonneg (deriv f θ).1, sq_nonneg (deriv f θ).2]
    exact hImmXY θ (Prod.ext h1 h2)
  obtain ⟨θ_min, _, hθ_min⟩ := hI_comp.exists_isMinOn hI_ne hspd_cont.continuousOn
  let c_xy : ℝ := Real.sqrt (spdSq θ_min)
  have hcxy_pos : 0 < c_xy := Real.sqrt_pos.mpr (hspd_pos θ_min)
  have hSpeedXY : ∀ θ : ℝ, c_xy ^ 2 ≤ (deriv f θ).1 ^ 2 + (deriv f θ).2 ^ 2 := by
    intro θ
    have hsq : c_xy ^ 2 = spdSq θ_min := Real.sq_sqrt (le_of_lt (hspd_pos θ_min))
    rw [hsq]
    obtain ⟨θ₀, hθ₀_mem, h_eq⟩ := h_per_Icc spdSq
      (fun t => by dsimp [spdSq]; rw [hdf_per1 t]) θ
    change spdSq θ_min ≤ spdSq θ
    rw [h_eq]
    exact hθ_min hθ₀_mem

  have h_fin_min : ∀ (m : ℕ) (g : ℕ → ℝ), (∀ i < m + 1, 0 < g i) →
      ∃ c : ℝ, 0 < c ∧ ∀ i < m + 1, c ≤ g i := by
    intro m
    induction m with
    | zero =>
        intro g hpos
        refine ⟨g 0, hpos 0 (by omega), ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact le_rfl
    | succ m ih =>
        intro g hpos
        obtain ⟨c, hc_pos, hc_le⟩ := ih g (fun i hi => hpos i (by omega))
        refine ⟨min c (g (m + 1)), lt_min hc_pos (hpos (m + 1) (by omega)), ?_⟩
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact le_trans (min_le_left _ _) (hc_le i hlt)
        · exact min_le_right _ _

  obtain ⟨Δτ_min, hΔτ_pos, hΔτ_le_base⟩ := h_fin_min (2 * n - 1)
    (fun i => τ_sm ((i : ℤ) + 1) - τ_sm (i : ℤ))
    (fun i _ => sub_pos.mpr (hMono (by omega)))
  have hΔτ_le : ∀ k : ℤ, Δτ_min ≤ τ_sm (k + 1) - τ_sm k := by
    intro k
    let N2 : ℤ := 2 * (n : ℤ)
    have hN2_pos : 0 < N2 := by omega
    let p : ℤ := k / N2
    let rem : ℤ := k % N2
    have hrem0 : 0 ≤ rem := Int.emod_nonneg k (ne_of_gt hN2_pos)
    have hrem_lt : rem < N2 := Int.emod_lt_of_pos k hN2_pos
    let i : ℕ := rem.toNat
    have hi_lt : i < 2 * n - 1 + 1 := by omega
    have hi_cast : (i : ℤ) = rem := Int.toNat_of_nonneg hrem0
    have hk_eq : k = (i : ℤ) + (2 * (n : ℤ)) * p := by
      have hdiv := Int.mul_ediv_add_emod k N2
      dsimp [p, rem, N2] at hdiv hi_cast ⊢
      omega
    have hk1_eq : k + 1 = ((i : ℤ) + 1) + (2 * (n : ℤ)) * p := by omega
    rw [hk1_eq, hk_eq, hτsm_per ((i : ℤ) + 1) p, hτsm_per (i : ℤ) p]
    linarith [hΔτ_le_base i hi_lt]

  obtain ⟨δ_z, hδz_pos, hδz_le_base⟩ := h_fin_min (n - 1)
    (fun i => if hi : i < n then
      projZ (Ktilde.curve (τ_sm (crossingOverIn (D[i]'hi) : ℤ))) -
      projZ (Ktilde.curve (τ_sm ((D[i]'hi).1 : ℤ))) else 1)
    (fun i hi => by
      have hi' : i < n := by omega
      rw [dif_pos hi']
      exact sub_pos.mpr (hCross ⟨i, hi'⟩).2.1)

  obtain ⟨c_det, hcdet_pos, hcdet_le_base⟩ := h_fin_min (n - 1)
    (fun i => if hi : i < n then
      |(deriv f (τ_sm (crossingOverIn (D[i]'hi) : ℤ))).1 *
        (deriv f (τ_sm ((D[i]'hi).1 : ℤ))).2 -
       (deriv f (τ_sm (crossingOverIn (D[i]'hi) : ℤ))).2 *
        (deriv f (τ_sm ((D[i]'hi).1 : ℤ))).1| else 1)
    (fun i hi => by
      have hi' : i < n := by omega
      rw [dif_pos hi']
      have hsgn := (hCross ⟨i, hi'⟩).2.2.2
      dsimp only [f] at hsgn ⊢
      cases hpos : crossingIsPos (D[i]'hi') <;> rw [hpos] at hsgn
      · simp only [Bool.false_eq_true, ite_false] at hsgn
        exact abs_pos.mpr (ne_of_lt hsgn)
      · simp only [ite_true] at hsgn
        exact abs_pos.mpr (ne_of_gt hsgn))

  let S_ne : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let crDist : Fin n × Fin n → ℝ := fun p =>
    ‖f (τ_sm ((D[p.1.val]'p.1.isLt).1 : ℤ)) - f (τ_sm ((D[p.2.val]'p.2.isLt).1 : ℤ))‖
  have hcrDist_pos : ∀ p ∈ S_ne, 0 < crDist p := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact norm_sub_pos_iff.mpr ((hCross p.1).2.2.1 p.2 hne.symm)
  have hδcr_exists : ∃ δ_cr_sep : ℝ, 0 < δ_cr_sep ∧ ∀ r r' : Fin n, r' ≠ r → δ_cr_sep ≤ crDist (r, r') := by
    by_cases hSne : S_ne.Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := S_ne.exists_min_image crDist hSne
      refine ⟨crDist p₀, hcrDist_pos p₀ hp₀_mem, ?_⟩
      intro r r' hne
      exact hp₀_min (r, r') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩)
    · refine ⟨1, zero_lt_one, ?_⟩
      intro r r' hne
      exact False.elim (hSne ⟨(r, r'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩⟩)
  obtain ⟨δ_cr_sep, hδcr_pos, hδcr_le⟩ := hδcr_exists

  let δ_θ : ℝ := c_xy ^ 2 / (8 * M_K * M_2)
  have hδθ_pos : 0 < δ_θ := by positivity
  let ε_cr : ℝ := min δ_θ (min (Δτ_min / 4) (c_det / (32 * M_K * M_2)))
  have hεcr_pos : 0 < ε_cr := lt_min hδθ_pos (lt_min (by positivity) (by positivity))
  have hε_le_δ : ε_cr ≤ δ_θ := min_le_left _ _
  have hδθ_scale : 8 * M_K * M_2 * δ_θ ≤ c_xy ^ 2 := by
    dsimp [δ_θ]
    have hMK_ne : M_K ≠ 0 := ne_of_gt hMK_pos
    have hM2_ne : M_2 ≠ 0 := ne_of_gt hM2_pos
    field_simp
    exact le_rfl
  have hεcr_scale : 32 * M_K * M_2 * ε_cr ≤ c_det := by
    have hle : ε_cr ≤ c_det / (32 * M_K * M_2) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : ε_cr * (32 * M_K * M_2) ≤ c_det := (le_div_iff₀ (by positivity)).mp hle
    linarith
  have hτsm_gap : ∀ k : ℤ, 4 * ε_cr ≤ τ_sm (k + 1) - τ_sm k := by
    intro k
    have hle : ε_cr ≤ Δτ_min / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hΔτ_le k]

  let NearPair : ℝ × ℝ → Prop := fun x =>
    (∃ p : ℤ, |x.1 - x.2 - (p : ℝ) * (2 * Real.pi)| < δ_θ) ∨
    (∃ r : Fin n, ∃ p₁ p₂ : ℤ,
      (|x.1 - (p₁ : ℝ) * (2 * Real.pi) - τ_sm ((D[r.val]'r.isLt).1 : ℤ)| < ε_cr ∧
       |x.2 - (p₂ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r.val]'r.isLt) : ℤ)| < ε_cr) ∨
      (|x.1 - (p₁ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r.val]'r.isLt) : ℤ)| < ε_cr ∧
       |x.2 - (p₂ : ℝ) * (2 * Real.pi) - τ_sm ((D[r.val]'r.isLt).1 : ℤ)| < ε_cr))

  have h_part_nat : ∀ (m : ℕ) (a : ℤ) (s : ℝ),
      τ_sm a ≤ s → s < τ_sm (a + (m : ℤ)) →
      (∃ k : ℤ, s = τ_sm k) ∨ (∃ j : ℤ, s ∈ Set.Ioo (τ_sm j) (τ_sm (j + 1))) := by
    intro m
    induction m with
    | zero =>
        intro a s hsa hsb
        simp only [Nat.cast_zero, add_zero] at hsb
        linarith
    | succ m ih =>
        intro a s hsa hsb
        have h_idx : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by push_cast; ring
        rw [h_idx] at hsb
        rcases lt_trichotomy s (τ_sm (a + (m : ℤ))) with hlt | heq | hgt
        · exact ih a s hsa hlt
        · exact Or.inl ⟨a + (m : ℤ), heq⟩
        · exact Or.inr ⟨a + (m : ℤ), ⟨hgt, hsb⟩⟩

  have h_part : ∀ s : ℝ,
      (∃ k : ℤ, s = τ_sm k) ∨ (∃ j : ℤ, s ∈ Set.Ioo (τ_sm j) (τ_sm (j + 1))) := by
    intro s
    let p : ℤ := Int.floor ((s - τ_sm 0) / (2 * Real.pi))
    have hlo : (p : ℝ) * (2 * Real.pi) ≤ s - τ_sm 0 :=
      (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
    have hhi : s - τ_sm 0 < ((p : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
    have ha_le : τ_sm (0 + (2 * (n : ℤ)) * p) ≤ s := by
      rw [hτsm_per 0 p]
      linarith
    have hb_gt : s < τ_sm ((0 + (2 * (n : ℤ)) * p) + ((2 * n : ℕ) : ℤ)) := by
      have h_idx : (0 + (2 * (n : ℤ)) * p) + ((2 * n : ℕ) : ℤ) =
          0 + (2 * (n : ℤ)) * (p + 1) := by
        push_cast; ring
      rw [h_idx, hτsm_per 0 (p + 1)]
      push_cast
      linarith
    exact h_part_nat (2 * n) (0 + (2 * (n : ℤ)) * p) s ha_le hb_gt

  have h_k_decomp : ∀ k : ℤ, ∃ (a : ℕ) (p : ℤ),
      1 ≤ a ∧ a ≤ 2 * n ∧ k = (a : ℤ) + (2 * (n : ℤ)) * p := by
    intro k
    let N2 : ℤ := 2 * (n : ℤ)
    have hN2_pos : 0 < N2 := by omega
    let p : ℤ := (k - 1) / N2
    let rem : ℤ := (k - 1) % N2
    have hrem0 : 0 ≤ rem := Int.emod_nonneg (k - 1) (ne_of_gt hN2_pos)
    have hrem_lt : rem < N2 := Int.emod_lt_of_pos (k - 1) hN2_pos
    let a : ℕ := rem.toNat + 1
    have ha1 : 1 ≤ a := by omega
    have ha2 : a ≤ 2 * n := by omega
    have ha_cast : (a : ℤ) = rem + 1 := by
      have hr : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
      omega
    have hdiv := Int.mul_ediv_add_emod (k - 1) N2
    refine ⟨a, p, ha1, ha2, ?_⟩
    dsimp [p, rem, N2] at hdiv ha_cast ⊢
    omega

  have h_double_near : ∀ s t : ℝ, f s = f t → NearPair (s, t) := by
    intro s t hst
    rcases h_part s with ⟨k₁, rfl⟩ | ⟨j₁, hs_arc⟩
    · rcases h_part t with ⟨k₂, rfl⟩ | ⟨j₂, ht_arc⟩
      · obtain ⟨a₁, p₁, ha₁_lo, ha₁_hi, hk₁_eq⟩ := h_k_decomp k₁
        obtain ⟨a₂, p₂, ha₂_lo, ha₂_hi, hk₂_eq⟩ := h_k_decomp k₂
        have hτ₁ : τ_sm k₁ = τ_sm (a₁ : ℤ) + (p₁ : ℝ) * (2 * Real.pi) := by
          rw [hk₁_eq, hτsm_per]
        have hτ₂ : τ_sm k₂ = τ_sm (a₂ : ℤ) + (p₂ : ℝ) * (2 * Real.pi) := by
          rw [hk₂_eq, hτsm_per]
        have hf₁ : f (τ_sm k₁) = f (τ_sm (a₁ : ℤ)) := by
          rw [hτ₁]; exact h_per_int f hf_per1 _ p₁
        have hf₂ : f (τ_sm k₂) = f (τ_sm (a₂ : ℤ)) := by
          rw [hτ₂]; exact h_per_int f hf_per1 _ p₂
        have hfa_eq : f (τ_sm (a₁ : ℤ)) = f (τ_sm (a₂ : ℤ)) := by
          rw [← hf₁, ← hf₂]; exact hst
        obtain ⟨r₁, hr₁⟩ := hArcSurj a₁ ha₁_lo ha₁_hi
        obtain ⟨r₂, hr₂⟩ := hArcSurj a₂ ha₂_lo ha₂_hi
        have hfu₁ : f (τ_sm (a₁ : ℤ)) = f (τ_sm ((D[r₁.val]'r₁.isLt).1 : ℤ)) := by
          rcases hr₁ with h₁ | h₁
          · rw [h₁]
          · rw [h₁]; exact ((hCross r₁).1).symm
        have hfu₂ : f (τ_sm (a₂ : ℤ)) = f (τ_sm ((D[r₂.val]'r₂.isLt).1 : ℤ)) := by
          rcases hr₂ with h₂ | h₂
          · rw [h₂]
          · rw [h₂]; exact ((hCross r₂).1).symm
        have hr_eq : r₂ = r₁ := by
          by_contra hne
          exact (hCross r₁).2.2.1 r₂ hne (hfu₁.symm.trans (hfa_eq.trans hfu₂))
        rw [hr_eq] at hr₂
        rcases hr₁ with h₁ | h₁ <;> rcases hr₂ with h₂ | h₂
        · left
          refine ⟨p₁ - p₂, ?_⟩
          rw [hτ₁, hτ₂, h₁, h₂]
          have h0 : τ_sm ((D[r₁.val]'r₁.isLt).1 : ℤ) + (p₁ : ℝ) * (2 * Real.pi) -
              (τ_sm ((D[r₁.val]'r₁.isLt).1 : ℤ) + (p₂ : ℝ) * (2 * Real.pi)) -
              ((p₁ - p₂ : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
            push_cast; ring
          rw [h0, abs_zero]
          exact hδθ_pos
        · right
          refine ⟨r₁, p₁, p₂, Or.inl ⟨?_, ?_⟩⟩
          · rw [hτ₁, h₁]
            have h0 : τ_sm ((D[r₁.val]'r₁.isLt).1 : ℤ) + (p₁ : ℝ) * (2 * Real.pi) -
                (p₁ : ℝ) * (2 * Real.pi) - τ_sm ((D[r₁.val]'r₁.isLt).1 : ℤ) = 0 := by ring
            rw [h0, abs_zero]; exact hεcr_pos
          · rw [hτ₂, h₂]
            have h0 : τ_sm (crossingOverIn (D[r₁.val]'r₁.isLt) : ℤ) + (p₂ : ℝ) * (2 * Real.pi) -
                (p₂ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r₁.val]'r₁.isLt) : ℤ) = 0 := by ring
            rw [h0, abs_zero]; exact hεcr_pos
        · right
          refine ⟨r₁, p₁, p₂, Or.inr ⟨?_, ?_⟩⟩
          · rw [hτ₁, h₁]
            have h0 : τ_sm (crossingOverIn (D[r₁.val]'r₁.isLt) : ℤ) + (p₁ : ℝ) * (2 * Real.pi) -
                (p₁ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r₁.val]'r₁.isLt) : ℤ) = 0 := by ring
            rw [h0, abs_zero]; exact hεcr_pos
          · rw [hτ₂, h₂]
            have h0 : τ_sm ((D[r₁.val]'r₁.isLt).1 : ℤ) + (p₂ : ℝ) * (2 * Real.pi) -
                (p₂ : ℝ) * (2 * Real.pi) - τ_sm ((D[r₁.val]'r₁.isLt).1 : ℤ) = 0 := by ring
            rw [h0, abs_zero]; exact hεcr_pos
        · left
          refine ⟨p₁ - p₂, ?_⟩
          rw [hτ₁, hτ₂, h₁, h₂]
          have h0 : τ_sm (crossingOverIn (D[r₁.val]'r₁.isLt) : ℤ) + (p₁ : ℝ) * (2 * Real.pi) -
              (τ_sm (crossingOverIn (D[r₁.val]'r₁.isLt) : ℤ) + (p₂ : ℝ) * (2 * Real.pi)) -
              ((p₁ - p₂ : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
            push_cast; ring
          rw [h0, abs_zero]
          exact hδθ_pos
      · exact False.elim (hArcNe j₂ k₁ t ht_arc hst.symm)
    · rcases h_part t with ⟨k₂, rfl⟩ | ⟨j₂, ht_arc⟩
      · exact False.elim (hArcNe j₁ k₂ s hs_arc hst)
      · obtain ⟨m, hm⟩ := hArcInj j₁ j₂ s hs_arc t ht_arc hst
        left
        refine ⟨m, ?_⟩
        have h0 : s - t - (m : ℝ) * (2 * Real.pi) = 0 := by linarith
        rw [h0, abs_zero]
        exact hδθ_pos

  let U_near : Set (ℝ × ℝ) :=
    (⋃ p : ℤ, {x : ℝ × ℝ | |x.1 - x.2 - (p : ℝ) * (2 * Real.pi)| < δ_θ}) ∪
    (⋃ r : Fin n, ⋃ p₁ : ℤ, ⋃ p₂ : ℤ,
      ({x : ℝ × ℝ | |x.1 - (p₁ : ℝ) * (2 * Real.pi) - τ_sm ((D[r.val]'r.isLt).1 : ℤ)| < ε_cr} ∩
       {x : ℝ × ℝ | |x.2 - (p₂ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r.val]'r.isLt) : ℤ)| < ε_cr}) ∪
      ({x : ℝ × ℝ | |x.1 - (p₁ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r.val]'r.isLt) : ℤ)| < ε_cr} ∩
       {x : ℝ × ℝ | |x.2 - (p₂ : ℝ) * (2 * Real.pi) - τ_sm ((D[r.val]'r.isLt).1 : ℤ)| < ε_cr}))
  have hU_mem : ∀ x : ℝ × ℝ, x ∈ U_near ↔ NearPair x := fun x => by simp [U_near, NearPair]
  have hU_open : IsOpen U_near :=
    (isOpen_iUnion (fun p => isOpen_lt (by fun_prop) continuous_const)).union
      (isOpen_iUnion (fun r => isOpen_iUnion (fun p₁ => isOpen_iUnion (fun p₂ =>
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)).union
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const))))))

  let Q_box : Set (ℝ × ℝ) := I_per ×ˢ I_per
  let K_far : Set (ℝ × ℝ) := Q_box \ U_near
  have hK_comp : IsCompact K_far := (hI_comp.prod hI_comp).diff hU_open
  let distF : ℝ × ℝ → ℝ := fun x => ‖f x.1 - f x.2‖
  have hdistF_cont : Continuous distF :=
    ((hf_smooth.continuous.comp continuous_fst).sub
      (hf_smooth.continuous.comp continuous_snd)).norm
  have hdistF_pos : ∀ x ∈ K_far, 0 < distF x := by
    intro x hx
    apply norm_sub_pos_iff.mpr
    intro hfeq
    exact hx.2 ((hU_mem x).mpr (h_double_near x.1 x.2 hfeq))

  have hcsep_far_exists : ∃ c_sep_far : ℝ, 0 < c_sep_far ∧
      ∀ x ∈ Q_box, distF x < c_sep_far → NearPair x := by
    by_cases hK : K_far.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hK_comp.exists_isMinOn hK hdistF_cont.continuousOn
      refine ⟨distF x₀, hdistF_pos x₀ hx₀_mem, ?_⟩
      intro x hxQ hlt
      by_contra hnot
      have hxK : x ∈ K_far := ⟨hxQ, fun hU => hnot ((hU_mem x).mp hU)⟩
      have hle : distF x₀ ≤ distF x := hx₀_min hxK
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hxQ _
      by_contra hnot
      exact hK ⟨x, ⟨hxQ, fun hU => hnot ((hU_mem x).mp hU)⟩⟩
  obtain ⟨c_sep_far, hcsep_far_pos, hcsep_far_Q⟩ := hcsep_far_exists

  let c_sep : ℝ := min c_sep_far δ_cr_sep
  have hcsep_pos : 0 < c_sep := lt_min hcsep_far_pos hδcr_pos

  have hFarSep : ∀ θ₁ θ₂ : ℝ, ‖f θ₁ - f θ₂‖ < c_sep → NearPair (θ₁, θ₂) := by
    intro θ₁ θ₂ hlt
    have hlt_far : ‖f θ₁ - f θ₂‖ < c_sep_far := lt_of_lt_of_le hlt (min_le_left _ _)
    let m₁ : ℤ := Int.floor (θ₁ / (2 * Real.pi))
    let m₂ : ℤ := Int.floor (θ₂ / (2 * Real.pi))
    let θ₁' : ℝ := θ₁ - (m₁ : ℝ) * (2 * Real.pi)
    let θ₂' : ℝ := θ₂ - (m₂ : ℝ) * (2 * Real.pi)
    have hθ₁_eq : θ₁ = θ₁' + (m₁ : ℝ) * (2 * Real.pi) := by dsimp [θ₁']; ring
    have hθ₂_eq : θ₂ = θ₂' + (m₂ : ℝ) * (2 * Real.pi) := by dsimp [θ₂']; ring
    have hf₁ : f θ₁ = f θ₁' := by rw [hθ₁_eq]; exact h_per_int f hf_per1 θ₁' m₁
    have hf₂ : f θ₂ = f θ₂' := by rw [hθ₂_eq]; exact h_per_int f hf_per1 θ₂' m₂
    have hQ : (θ₁', θ₂') ∈ Q_box := ⟨h_mod_Icc θ₁, h_mod_Icc θ₂⟩
    have hdist' : distF (θ₁', θ₂') < c_sep_far := by
      dsimp [distF]
      rwa [← hf₁, ← hf₂]
    rcases hcsep_far_Q (θ₁', θ₂') hQ hdist' with ⟨p, hp⟩ | ⟨r, p₁, p₂, hcr⟩
    · left
      refine ⟨p + m₁ - m₂, ?_⟩
      have heq : θ₁ - θ₂ - ((p + m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) =
          θ₁' - θ₂' - (p : ℝ) * (2 * Real.pi) := by
        dsimp [θ₁', θ₂']; push_cast; ring
      rwa [heq]
    · right
      refine ⟨r, p₁ + m₁, p₂ + m₂, ?_⟩
      have heq₁ : ∀ c₀ : ℝ, θ₁ - ((p₁ + m₁ : ℤ) : ℝ) * (2 * Real.pi) - c₀ =
          θ₁' - (p₁ : ℝ) * (2 * Real.pi) - c₀ := by
        intro c₀; dsimp [θ₁']; push_cast; ring
      have heq₂ : ∀ c₀ : ℝ, θ₂ - ((p₂ + m₂ : ℤ) : ℝ) * (2 * Real.pi) - c₀ =
          θ₂' - (p₂ : ℝ) * (2 * Real.pi) - c₀ := by
        intro c₀; dsimp [θ₂']; push_cast; ring
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [heq₁, heq₂]; exact ⟨h1, h2⟩
      · right; rw [heq₁, heq₂]; exact ⟨h1, h2⟩

  have hPigeon : ∀ R : ℕ, 1 ≤ R → ∃ θ₀ : ℝ, ∀ k q : ℤ,
      Real.pi / (6 * (2 * (n : ℝ) + 1) * (R : ℝ)) ≤
        |τ_sm k - (θ₀ + (q : ℝ) * (Real.pi / (3 * (R : ℝ))))| := by
    intro R hR
    let N : ℕ := 2 * n + 1
    have hN_zpos : (0 : ℤ) < (N : ℤ) := by omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by positivity
    let Δθ : ℝ := Real.pi / (3 * (R : ℝ))
    have hΔθ_pos : 0 < Δθ := by positivity
    let δ_grid : ℝ := Δθ / (N : ℝ)
    have hδ_pos : 0 < δ_grid := by positivity

    have h_half_floor : ∀ (u : ℝ) (M : ℤ), M ≠ Int.floor u →
        (1 / 2 : ℝ) ≤ |u - ((M : ℝ) + 1 / 2)| := by
      intro u M hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_int : M + 1 ≤ Int.floor u := by omega
        have hle_real : (M : ℝ) + 1 ≤ (Int.floor u : ℝ) := by exact_mod_cast hle_int
        have hfl : (Int.floor u : ℝ) ≤ u := Int.floor_le u
        exact le_trans (by linarith) (le_abs_self _)
      · have hge_int : Int.floor u + 1 ≤ M := by omega
        have hge_real : (Int.floor u : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hge_int
        have hfl : u < (Int.floor u : ℝ) + 1 := Int.lt_floor_add_one u
        exact le_trans (by linarith) (neg_le_abs _)

    let m_fl : Fin (2 * n) → ℤ := fun i => Int.floor (τ_sm ((i.val : ℤ) + 1) / δ_grid)
    let b_res : Fin (2 * n) → Fin (2 * n + 1) := fun i =>
      ⟨(m_fl i % (N : ℤ)).toNat, by
        have h0 : 0 ≤ m_fl i % (N : ℤ) := Int.emod_nonneg _ (ne_of_gt hN_zpos)
        have h1 : m_fl i % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN_zpos
        omega⟩
    let B_forb : Finset (Fin (2 * n + 1)) := Finset.univ.image b_res
    have hB_lt : B_forb.card < (Finset.univ : Finset (Fin (2 * n + 1))).card := by
      calc B_forb.card
          ≤ (Finset.univ : Finset (Fin (2 * n))).card := Finset.card_image_le
        _ = 2 * n := Finset.card_fin (2 * n)
        _ < 2 * n + 1 := by omega
        _ = (Finset.univ : Finset (Fin (2 * n + 1))).card := (Finset.card_fin (2 * n + 1)).symm
    obtain ⟨j₀, _, hj₀_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
    let θ₀ : ℝ := ((j₀.val : ℝ) + 1 / 2) * δ_grid

    have h_base : ∀ (i : Fin (2 * n)) (q' : ℤ),
        δ_grid / 2 ≤ |τ_sm ((i.val : ℤ) + 1) - (θ₀ + (q' : ℝ) * Δθ)| := by
      intro i q'
      let M : ℤ := (j₀.val : ℤ) + q' * (N : ℤ)
      have hM_ne : M ≠ m_fl i := by
        intro h_eq
        have hmod : m_fl i % (N : ℤ) = (j₀.val : ℤ) := by
          rw [← h_eq]
          dsimp [M]
          rw [Int.add_mul_emod_self_right]
          exact Int.emod_eq_of_lt (by omega) (by have := j₀.isLt; omega)
        have hb_eq : b_res i = j₀ := by
          apply Fin.ext
          simp only [b_res]
          rw [hmod]
          omega
        exact hj₀_not_mem (hb_eq ▸ Finset.mem_image_of_mem b_res (Finset.mem_univ i))
      have hhalf := h_half_floor (τ_sm ((i.val : ℤ) + 1) / δ_grid) M hM_ne
      have hscale : (1 / 2 : ℝ) * δ_grid ≤
          |τ_sm ((i.val : ℤ) + 1) / δ_grid - ((M : ℝ) + 1 / 2)| * δ_grid :=
        mul_le_mul_of_nonneg_right hhalf (le_of_lt hδ_pos)
      have h_rhs : |τ_sm ((i.val : ℤ) + 1) / δ_grid - ((M : ℝ) + 1 / 2)| * δ_grid =
          |τ_sm ((i.val : ℤ) + 1) - (θ₀ + (q' : ℝ) * Δθ)| := by
        have hmul_abs : ∀ z : ℝ, |z| * δ_grid = |z * δ_grid| := fun z => by
          rw [abs_mul, abs_of_pos hδ_pos]
        rw [hmul_abs]
        congr 1
        have hδ_ne : δ_grid ≠ 0 := ne_of_gt hδ_pos
        have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_rpos
        have hNδ : (N : ℝ) * δ_grid = Δθ := by dsimp [δ_grid]; field_simp
        dsimp [M, θ₀]
        push_cast
        calc (τ_sm ((i.val : ℤ) + 1) / δ_grid - ((j₀.val : ℝ) + (q' : ℝ) * (N : ℝ) + 1 / 2)) * δ_grid
            = (τ_sm ((i.val : ℤ) + 1) / δ_grid) * δ_grid -
              (((j₀.val : ℝ) + 1 / 2) * δ_grid + (q' : ℝ) * ((N : ℝ) * δ_grid)) := by ring
          _ = τ_sm ((i.val : ℤ) + 1) -
              (((j₀.val : ℝ) + 1 / 2) * δ_grid + (q' : ℝ) * Δθ) := by
            rw [div_mul_cancel₀ _ hδ_ne, hNδ]
      linarith

    refine ⟨θ₀, ?_⟩
    intro k q
    obtain ⟨a, p, ha1, ha2, hk_eq⟩ := h_k_decomp k
    let i : Fin (2 * n) := ⟨a - 1, by omega⟩
    have ha_eq : (a : ℤ) = (i.val : ℤ) + 1 := by simp only [i]; omega
    have hτk : τ_sm k = τ_sm ((i.val : ℤ) + 1) + (p : ℝ) * (2 * Real.pi) := by
      rw [hk_eq, ha_eq, hτsm_per]
    have h2pi_Δ : 2 * Real.pi = 6 * (R : ℝ) * Δθ := by
      dsimp [Δθ]
      have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
      field_simp
      ring
    have h_shift : τ_sm k - (θ₀ + (q : ℝ) * Δθ) =
        τ_sm ((i.val : ℤ) + 1) - (θ₀ + ((q - 6 * (R : ℤ) * p : ℤ) : ℝ) * Δθ) := by
      rw [hτk, h2pi_Δ]
      push_cast
      ring
    have h_lhs_eq : Real.pi / (6 * (2 * (n : ℝ) + 1) * (R : ℝ)) = δ_grid / 2 := by
      dsimp [δ_grid, Δθ, N]
      have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
      have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have h2n1_ne : 2 * (n : ℝ) + 1 ≠ 0 := ne_of_gt h2n1_pos
      push_cast
      field_simp
      ring
    rw [h_lhs_eq]
    change δ_grid / 2 ≤ |τ_sm k - (θ₀ + (q : ℝ) * Δθ)|
    rw [h_shift]
    exact h_base i (q - 6 * (R : ℤ) * p)

  have hCrossSm : ∀ r : Fin n,
      let c := D[r.val]'r.isLt
      let u := τ_sm (c.1 : ℤ)
      let o := τ_sm (crossingOverIn c : ℤ)
      let vo := deriv f o
      let vu := deriv f u
      let det := vo.1 * vu.2 - vo.2 * vu.1
      f u = f o ∧
      projZ (Ktilde.curve u) + δ_z ≤ projZ (Ktilde.curve o) ∧
      (∀ r' : Fin n, r' ≠ r → c_sep ≤ ‖f u - f (τ_sm ((D[r'.val]'r'.isLt).1 : ℤ))‖) ∧
      c_det ≤ |det| ∧
      (if crossingIsPos c then 0 < det else det < 0) := by
    intro r
    dsimp only
    have ⟨hxy, _, _, hsgn⟩ := hCross r
    have hr_lt : r.val < n - 1 + 1 := by
      have := r.isLt; omega
    have hz := hδz_le_base r.val hr_lt
    rw [dif_pos r.isLt] at hz
    have hd := hcdet_le_base r.val hr_lt
    rw [dif_pos r.isLt] at hd
    refine ⟨hxy, by linarith, ?_, hd, hsgn⟩
    intro r' hne
    exact le_trans (min_le_right _ _) (hδcr_le r r' hne)

  exact ⟨τ_sm, M_K, M_2, c_xy, δ_θ, ε_cr, c_sep, δ_z, c_det,
    hn_pos, hArcBounds, hArcDisj, hArcSurj,
    hMK_pos, hM2_pos, hcxy_pos, hδθ_pos, hεcr_pos, hcsep_pos, hδz_pos, hcdet_pos,
    hε_le_δ, hδθ_scale, hεcr_scale,
    hMono, hτsm_per, hτsm_gap,
    hLipK, hDf_le, hLipDf, hTay2, hSpeedXY,
    hCrossSm, hFarSep, hPigeon⟩


theorem collar_bevel_polygon_asymptotics (Ktilde : Knot) (R : ℕ) (θ₀ η M_K M_2 : ℝ)
    (X : ℕ → R3 × ℝ)
    (hR : 4 ≤ R) (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (R : ℝ) ^ 2))
    (hMK : 0 < M_K) (hM2 : 0 < M_2)
    (hLipK : ∀ θ₁ θ₂ : ℝ, ‖Ktilde.curve θ₁ - Ktilde.curve θ₂‖ ≤ M_K * |θ₁ - θ₂|)
    (hDf : ∀ θ : ℝ, ‖deriv (projXY ∘ Ktilde.curve) θ‖ ≤ M_K)
    (hTay2 : ∀ θ h : ℝ,
      ‖(projXY ∘ Ktilde.curve) (θ + h) - (projXY ∘ Ktilde.curve) θ -
          h • deriv (projXY ∘ Ktilde.curve) θ‖ ≤ M_2 * h ^ 2)
    (hSample : IsCollarRingSample Ktilde R θ₀ X) :
    CollarBevelSpec Ktilde R θ₀ M_K M_2 (plCollarPolygon R X η) :=
by
  set P : List R3 := plCollarPolygon R X η
  let L : ℕ := 12 * R - 6
  let w_nat : ℕ := 2 * R - 1
  let w : ℤ := 2 * (R : ℤ) - 1
  let Δθ : ℝ := Real.pi / (3 * (R : ℝ))
  let Δθ_in : ℝ := Real.pi / (3 * ((R - 1 : ℕ) : ℝ))
  let f : ℝ → ℝ × ℝ := projXY ∘ Ktilde.curve
  let collarInnerIdx : ℤ → ℤ := fun m => ((R - 1 : ℕ) : ℤ) * (m / w) + (m % w) / 2

  have hR_pos_nat : 0 < R := by omega
  have hR_pos_int : (0 : ℤ) < (R : ℤ) := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hR_ge4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR1_pos_nat : 0 < R - 1 := by omega
  have hR1_cast_int : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
  have hR1_pos_int : (0 : ℤ) < ((R - 1 : ℕ) : ℤ) := by omega
  have hR1_pos : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hR1_pos_nat
  have hR1_ne : ((R - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hR1_pos
  have hR1_cast_real : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by exact_mod_cast hR1_cast_int
  have hw_nat_pos : 0 < w_nat := by dsimp [w_nat]; omega
  have hw_cast_int : (w_nat : ℤ) = w := by dsimp [w_nat, w]; omega
  have hw_pos : (0 : ℤ) < w := by dsimp [w]; omega
  have hL_eq : L = 6 * w_nat := by dsimp [L, w_nat]; omega
  have hL_pos_nat : 0 < L := by dsimp [L]; omega
  have hL_cast_int : (L : ℤ) = 6 * w := by dsimp [L, w]; omega
  have hL_pos_int : (0 : ℤ) < (L : ℤ) := by omega
  have hΔθ_pos : 0 < Δθ := by dsimp [Δθ]; positivity
  have hΔθ_ne : Δθ ≠ 0 := ne_of_gt hΔθ_pos
  have hΔθ_in_pos : 0 < Δθ_in := by dsimp [Δθ_in]; positivity

  
  have h_int_ediv_emod : ∀ (a b r d : ℤ), 0 < d → a = d * b + r → 0 ≤ r → r < d →
      a / d = b ∧ a % d = r := by
    intro a b r d hd ha hr0 hrd
    have ha' : a = r + b * d := by linarith
    rw [ha']
    constructor
    · rw [Int.add_mul_ediv_right r b (by omega), Int.ediv_eq_zero_of_lt hr0 hrd, zero_add]
    · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrd]

  have h_nat_div_mod : ∀ (a b r d : ℕ), 0 < d → a = d * b + r → r < d →
      a / d = b ∧ a % d = r := by
    intro a b r d hd ha hrd
    have ha' : a = r + b * d := by linarith
    rw [ha']
    constructor
    · rw [Nat.add_mul_div_right r b hd, Nat.div_eq_of_lt hrd, zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrd]

  
  
  
  have h_flatMap_getD : ∀ (step : ℕ) (hstep : 0 < step)
      (g : ℕ → List (ℕ × ℕ)) (n : ℕ),
      (∀ i < n, (g i).length = step) →
      (((List.range n).flatMap g).length = n * step) ∧
      (∀ idx < n * step,
        ((List.range n).flatMap g).getD idx (0, 0) = (g (idx / step)).getD (idx % step) (0, 0)) := by
    intro step hstep g n
    induction n with
    | zero =>
        intro _
        simp
    | succ n ih =>
        intro hg
        obtain ⟨ih_len, ih_get⟩ := ih (fun i hi => hg i (by omega))
        have hgn_len : (g n).length = step := hg n (by omega)
        have h_rw : (List.range (n + 1)).flatMap g = (List.range n).flatMap g ++ g n := by
          rw [List.range_succ, List.flatMap_append]
          simp
        rw [h_rw]
        constructor
        · rw [List.length_append, ih_len, hgn_len]
          ring
        · intro idx hidx
          by_cases hlt : idx < n * step
          · rw [List.getD_append _ _ (0, 0) idx (by rw [ih_len]; exact hlt)]
            exact ih_get idx hlt
          · rw [List.getD_append_right _ _ (0, 0) idx (by rw [ih_len]; omega), ih_len]
            have hr_lt : idx - n * step < step := by
              have : (n + 1) * step = n * step + step := by ring
              omega
            have h_decomp : idx = step * n + (idx - n * step) := by
              have h1 : n * step ≤ idx := by omega
              have h2 : step * n = n * step := mul_comm step n
              omega
            obtain ⟨hdiv, hmod⟩ := h_nat_div_mod idx n (idx - n * step) step hstep h_decomp hr_lt
            rw [hdiv, hmod]

  let inV : ℕ → ℕ → ℕ := fun s k => hexPolarRingStart (R - 1) + ((R - 1) * s + k) % (6 * (R - 1))
  let outV : ℕ → ℕ → ℕ := fun s k => hexPolarRingStart R + (R * s + k) % (6 * R)
  let block : ℕ → List (ℕ × ℕ) := fun s =>
    ((List.range (R - 1)).flatMap (fun k => [(inV s k, outV s k), (inV s k, outV s (k + 1))])) ++
      [(inV s (R - 1), outV s (R - 1))]

  have h_edges_eq : plCollarEdges R = (List.range 6).flatMap block := by
    unfold plCollarEdges
    have hnot : ¬ R < 2 := by omega
    simp only [hnot, ↓reduceIte, block, inV, outV]

  have h_block_spec : ∀ s : ℕ, (block s).length = w_nat ∧
      ∀ r < w_nat, (block s).getD r (0, 0) = (inV s (r / 2), outV s ((r + 1) / 2)) := by
    intro s
    obtain ⟨h_in_len, h_in_get⟩ := h_flatMap_getD 2 (by omega)
      (fun k => [(inV s k, outV s k), (inV s k, outV s (k + 1))]) (R - 1) (fun _ _ => rfl)
    constructor
    · dsimp [block, w_nat]
      rw [List.length_append, h_in_len]
      simp
      omega
    · intro r hr
      dsimp [block]
      by_cases hlt : r < (R - 1) * 2
      · rw [List.getD_append _ _ (0, 0) r (by rw [h_in_len]; exact hlt), h_in_get r hlt]
        have hr_par : r % 2 = 0 ∨ r % 2 = 1 := by omega
        rcases hr_par with hr0 | hr1
        · have h1 : (r + 1) / 2 = r / 2 := by omega
          rw [hr0, h1]
          rfl
        · have h1 : (r + 1) / 2 = r / 2 + 1 := by omega
          rw [hr1, h1]
          rfl
      · rw [List.getD_append_right _ _ (0, 0) r (by rw [h_in_len]; omega), h_in_len]
        have hr_eq : r = (R - 1) * 2 := by dsimp [w_nat] at hr; omega
        rw [hr_eq, Nat.sub_self]
        have h1 : (R - 1) * 2 / 2 = R - 1 := by omega
        have h2 : ((R - 1) * 2 + 1) / 2 = R - 1 := by omega
        rw [h1, h2]
        rfl

  obtain ⟨h_edges_len_raw, h_edges_get_raw⟩ :=
    h_flatMap_getD w_nat hw_nat_pos block 6 (fun s _ => (h_block_spec s).1)

  have h_edges_len : (plCollarEdges R).length = L := by
    rw [h_edges_eq, h_edges_len_raw, ← hL_eq]

  have hPlen : P.length = 12 * R - 6 := by
    dsimp [P, plCollarPolygon]
    rw [List.length_map, h_edges_len]

  have h_edges_getD : ∀ idx < L, (plCollarEdges R).getD idx (0, 0) =
      (inV (idx / w_nat) ((idx % w_nat) / 2), outV (idx / w_nat) (((idx % w_nat) + 1) / 2)) := by
    intro idx hidx
    rw [h_edges_eq, h_edges_get_raw idx (by rw [← hL_eq]; exact hidx)]
    exact (h_block_spec (idx / w_nat)).2 (idx % w_nat) (Nat.mod_lt idx hw_nat_pos)

  
  have hK_per_nat : ∀ (n : ℕ) (θ : ℝ),
      Ktilde.curve (θ + (n : ℝ) * (2 * Real.pi)) = Ktilde.curve θ := by
    intro n
    induction n with
    | zero => intro θ; simp
    | succ n ih =>
        intro θ
        have h1 : θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [h1, Ktilde.periodic, ih]

  have hK_per : ∀ (θ : ℝ) (z : ℤ),
      Ktilde.curve (θ + (z : ℝ) * (2 * Real.pi)) = Ktilde.curve θ := by
    intro θ z
    by_cases hz : 0 ≤ z
    · have hz_eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
      have hz_real : (z : ℝ) = (z.toNat : ℝ) := by exact_mod_cast hz_eq.symm
      rw [hz_real]
      exact hK_per_nat z.toNat θ
    · have hnz : 0 ≤ -z := by omega
      let n : ℕ := (-z).toNat
      have hn_eq : (n : ℤ) = -z := Int.toNat_of_nonneg hnz
      have hz_real : (z : ℝ) = -(n : ℝ) := by
        have : z = -(n : ℤ) := by omega
        exact_mod_cast this
      have h1 := hK_per_nat n (θ + (z : ℝ) * (2 * Real.pi))
      have h2 : (θ + (z : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi) = θ := by
        rw [hz_real]; ring
      rw [h2] at h1
      exact h1.symm

  let v_in : ℤ → ℕ := fun p_in => hexPolarRingStart (R - 1) + (p_in % ((6 * (R - 1) : ℕ) : ℤ)).toNat
  let w_out : ℤ → ℕ := fun p_out => hexPolarRingStart R + (p_out % ((6 * R : ℕ) : ℤ)).toNat
  let h_in : ℤ → ℝ := fun p_in => (X (v_in p_in)).2

  have hh_in_spec : ∀ p_in : ℤ,
      |h_in p_in - 1 / (R : ℝ)| ≤ 1 / ((R : ℝ) ^ 3) ∧
      (X (v_in p_in)).1 = Ktilde.curve (θ₀ + (p_in : ℝ) * Δθ_in) := by
    intro p_in
    let M_in : ℕ := 6 * (R - 1)
    have hMin_pos : 0 < M_in := by dsimp [M_in]; omega
    have hMin_z : (0 : ℤ) < (M_in : ℤ) := by exact_mod_cast hMin_pos
    let r_z : ℤ := p_in % (M_in : ℤ)
    have hr0 : 0 ≤ r_z := Int.emod_nonneg p_in (by omega)
    have hr_lt : r_z < (M_in : ℤ) := Int.emod_lt_of_pos p_in hMin_z
    let k_mod : ℕ := r_z.toNat
    have hk_cast : (k_mod : ℤ) = r_z := Int.toNat_of_nonneg hr0
    have hk_lt : k_mod < M_in := by omega
    obtain ⟨hX_curve, hX_h⟩ := hSample.2 k_mod hk_lt
    refine ⟨hX_h, ?_⟩
    change (X (hexPolarRingStart (R - 1) + k_mod)).1 = Ktilde.curve (θ₀ + (p_in : ℝ) * Δθ_in)
    rw [hX_curve]
    let q_in : ℤ := p_in / (M_in : ℤ)
    have hp_decomp : (M_in : ℤ) * q_in + (k_mod : ℤ) = p_in := by
      rw [hk_cast]
      exact Int.mul_ediv_add_emod p_in (M_in : ℤ)
    have hp_real : (p_in : ℝ) = 6 * ((R - 1 : ℕ) : ℝ) * (q_in : ℝ) + (k_mod : ℝ) := by
      have hM_cast : ((M_in : ℕ) : ℝ) = 6 * ((R - 1 : ℕ) : ℝ) := by
        dsimp [M_in]; push_cast; ring
      have hp_r : ((M_in : ℤ) * q_in + (k_mod : ℤ) : ℝ) = (p_in : ℝ) := by exact_mod_cast hp_decomp
      push_cast at hp_r
      rw [hM_cast] at hp_r
      linarith
    have h_ang : θ₀ + (p_in : ℝ) * Δθ_in =
        (θ₀ + 2 * Real.pi * (k_mod : ℝ) / (6 * ((R - 1 : ℕ) : ℝ))) +
          (q_in : ℝ) * (2 * Real.pi) := by
      dsimp [Δθ_in]
      rw [hp_real]
      field_simp
      ring
    rw [h_ang, hK_per]

  have hw_out_spec : ∀ p_out : ℤ,
      (X (w_out p_out)).1 = Ktilde.curve (θ₀ + (p_out : ℝ) * Δθ) := by
    intro p_out
    let M_out : ℕ := 6 * R
    have hMout_pos : 0 < M_out := by dsimp [M_out]; omega
    have hMout_z : (0 : ℤ) < (M_out : ℤ) := by exact_mod_cast hMout_pos
    let r_z : ℤ := p_out % (M_out : ℤ)
    have hr0 : 0 ≤ r_z := Int.emod_nonneg p_out (by omega)
    have hr_lt : r_z < (M_out : ℤ) := Int.emod_lt_of_pos p_out hMout_z
    let m_mod : ℕ := r_z.toNat
    have hm_cast : (m_mod : ℤ) = r_z := Int.toNat_of_nonneg hr0
    have hm_lt : m_mod < M_out := by omega
    obtain ⟨hX_curve, _⟩ := hSample.1 m_mod hm_lt
    change (X (hexPolarRingStart R + m_mod)).1 = Ktilde.curve (θ₀ + (p_out : ℝ) * Δθ)
    rw [hX_curve]
    let q_out : ℤ := p_out / (M_out : ℤ)
    have hp_decomp : (M_out : ℤ) * q_out + (m_mod : ℤ) = p_out := by
      rw [hm_cast]
      exact Int.mul_ediv_add_emod p_out (M_out : ℤ)
    have hp_real : (p_out : ℝ) = 6 * (R : ℝ) * (q_out : ℝ) + (m_mod : ℝ) := by
      have hp_r : ((M_out : ℤ) * q_out + (m_mod : ℤ) : ℝ) = (p_out : ℝ) := by exact_mod_cast hp_decomp
      dsimp [M_out] at hp_r
      push_cast at hp_r
      linarith
    have h_ang : θ₀ + (p_out : ℝ) * Δθ =
        (θ₀ + 2 * Real.pi * (m_mod : ℝ) / (6 * (R : ℝ))) +
          (q_out : ℝ) * (2 * Real.pi) := by
      dsimp [Δθ]
      rw [hp_real]
      field_simp
      ring
    rw [h_ang, hK_per]

  have hP_getD : ∀ m : ℤ,
      P.getD ((m % (L : ℤ)).toNat) 0 =
        (η / h_in (collarInnerIdx m)) • Ktilde.curve (θ₀ + (collarInnerIdx m : ℝ) * Δθ_in) +
        (1 - η / h_in (collarInnerIdx m)) • Ktilde.curve (θ₀ + (collarOuterIdx R m : ℝ) * Δθ) := by
    intro m
    let b : ℤ := m / w
    let r_z : ℤ := m % w
    have hr_z0 : 0 ≤ r_z := Int.emod_nonneg m (by omega)
    have hr_z_lt : r_z < w := Int.emod_lt_of_pos m hw_pos
    have hm_w : w * b + r_z = m := Int.mul_ediv_add_emod m w
    let p : ℤ := b / 6
    let s_z : ℤ := b % 6
    have hs_z0 : 0 ≤ s_z := Int.emod_nonneg b (by omega)
    have hs_z_lt : s_z < 6 := Int.emod_lt_of_pos b (by omega)
    have hb_6 : 6 * p + s_z = b := Int.mul_ediv_add_emod b 6
    have hm_L : m = (L : ℤ) * p + (w * s_z + r_z) := by
      rw [hL_cast_int, ← hm_w, ← hb_6]
      ring
    have hrem0 : 0 ≤ w * s_z + r_z := by nlinarith
    have hrem_lt : w * s_z + r_z < (L : ℤ) := by
      rw [hL_cast_int]
      nlinarith
    obtain ⟨_, hm_mod_L⟩ := h_int_ediv_emod m p (w * s_z + r_z) (L : ℤ) hL_pos_int hm_L hrem0 hrem_lt
    let s : ℕ := s_z.toNat
    let r : ℕ := r_z.toNat
    have hs_cast : (s : ℤ) = s_z := Int.toNat_of_nonneg hs_z0
    have hr_cast : (r : ℤ) = r_z := Int.toNat_of_nonneg hr_z0
    have hs_lt : s < 6 := by omega
    have hr_lt : r < w_nat := by omega
    have hidx_eq : (m % (L : ℤ)).toNat = w_nat * s + r := by
      rw [hm_mod_L]
      have h_nat_cast : w * s_z + r_z = ((w_nat * s + r : ℕ) : ℤ) := by
        push_cast
        rw [hw_cast_int, hs_cast, hr_cast]
      rw [h_nat_cast, Int.toNat_natCast]
    let idx : ℕ := w_nat * s + r
    have hidx_lt : idx < L := by
      dsimp [idx]
      rw [hL_eq]
      nlinarith
    obtain ⟨hidx_div, hidx_mod⟩ := h_nat_div_mod idx s r w_nat hw_nat_pos rfl hr_lt
    have hin_match : inV s (r / 2) = v_in (collarInnerIdx m) := by
      dsimp [inV, v_in, collarInnerIdx]
      congr 1
      have hr2_cast : r_z / 2 = ((r / 2 : ℕ) : ℤ) := by omega
      have h_in_eq : ((R - 1 : ℕ) : ℤ) * b + r_z / 2 =
          (((R - 1) * s + r / 2 : ℕ) : ℤ) + p * ((6 * (R - 1) : ℕ) : ℤ) := by
        rw [← hb_6, ← hs_cast, hr2_cast]
        push_cast
        ring
      change ((R - 1) * s + r / 2) % (6 * (R - 1)) =
        ((((R - 1 : ℕ) : ℤ) * b + r_z / 2) % ((6 * (R - 1) : ℕ) : ℤ)).toNat
      rw [h_in_eq, Int.add_mul_emod_self_right, ← Int.natCast_emod, Int.toNat_natCast]
    have hout_match : outV s ((r + 1) / 2) = w_out (collarOuterIdx R m) := by
      dsimp [outV, w_out, collarOuterIdx]
      congr 1
      have hr2_cast : (r_z + 1) / 2 = (((r + 1) / 2 : ℕ) : ℤ) := by omega
      have h_out_eq : (R : ℤ) * b + (r_z + 1) / 2 =
          ((R * s + (r + 1) / 2 : ℕ) : ℤ) + p * ((6 * R : ℕ) : ℤ) := by
        rw [← hb_6, ← hs_cast, hr2_cast]
        push_cast
        ring
      change (R * s + (r + 1) / 2) % (6 * R) =
        (((R : ℤ) * b + (r_z + 1) / 2) % ((6 * R : ℕ) : ℤ)).toNat
      rw [h_out_eq, Int.add_mul_emod_self_right, ← Int.natCast_emod, Int.toNat_natCast]
    have hed_idx : (plCollarEdges R).getD idx (0, 0) =
        (v_in (collarInnerIdx m), w_out (collarOuterIdx R m)) := by
      rw [h_edges_getD idx hidx_lt, hidx_div, hidx_mod, hin_match, hout_match]
    rw [hidx_eq]
    change P.getD idx 0 = _
    let mapFn : ℕ × ℕ → R3 := fun e =>
      (η / (X e.1).2) • (X e.1).1 + (1 - η / (X e.1).2) • (X e.2).1
    have hP_def : P = (plCollarEdges R).map mapFn := rfl
    have hed_len_idx : idx < (plCollarEdges R).length := by rw [h_edges_len]; exact hidx_lt
    have hmap_len_idx : idx < ((plCollarEdges R).map mapFn).length := by
      rw [List.length_map]; exact hed_len_idx
    rw [hP_def, List.getD_eq_getElem _ 0 hmap_len_idx, List.getElem_map]
    have h_elem_eq : (plCollarEdges R)[idx]'hed_len_idx = (plCollarEdges R).getD idx (0, 0) :=
      (List.getD_eq_getElem (plCollarEdges R) (0, 0) hed_len_idx).symm
    rw [h_elem_eq, hed_idx]
    dsimp only [mapFn]
    rw [(hh_in_spec (collarInnerIdx m)).2, hw_out_spec (collarOuterIdx R m)]

  
  
  
  have hP_ne_zero : P.length ≠ 0 := by rw [hPlen]; omega
  have hP_pos_nat : 0 < P.length := by rw [hPlen]; omega
  have hP_pos_int : (0 : ℤ) < (P.length : ℤ) := by exact_mod_cast hP_pos_nat
  have hP_pos_real : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast hP_pos_nat
  have hP_ne_real : (P.length : ℝ) ≠ 0 := ne_of_gt hP_pos_real

  have hPper : ∀ s : ℝ, ∀ p : ℤ, plCurve P (s + (p : ℝ) * (P.length : ℝ)) = plCurve P s := by
    intro s p
    have h_div : (s + (p : ℝ) * (P.length : ℝ)) / (P.length : ℝ) =
        s / (P.length : ℝ) + (p : ℝ) := by
      field_simp
    have h_fl : Int.floor ((s + (p : ℝ) * (P.length : ℝ)) / (P.length : ℝ)) =
        Int.floor (s / (P.length : ℝ)) + p := by
      rw [h_div, Int.floor_add_intCast]
    have h_red : (s + (p : ℝ) * (P.length : ℝ)) -
        (P.length : ℝ) * (Int.floor ((s + (p : ℝ) * (P.length : ℝ)) / (P.length : ℝ)) : ℝ) =
        s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ) := by
      rw [h_fl]; push_cast; ring
    unfold plCurve
    simp only [hP_ne_zero, ↓reduceDIte, h_red]

  have hP_fund_seg : ∀ (k₀ : ℕ) (hk₀ : k₀ < P.length) (β : ℝ), 0 ≤ β → β < 1 →
      plCurve P ((k₀ : ℝ) + β) =
        (1 - β) • P[k₀]'hk₀ +
        β • P[(k₀ + 1) % P.length]'(Nat.mod_lt _ hP_pos_nat) := by
    intro k₀ hk₀ β hβ0 hβ1
    let t₀ : ℝ := (k₀ : ℝ) + β
    have ht₀_0 : 0 ≤ t₀ := by dsimp [t₀]; positivity
    have ht₀_lt : t₀ < (P.length : ℝ) := by
      have hk1 : (k₀ : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast (by omega : k₀ + 1 ≤ P.length)
      dsimp [t₀]; linarith
    have hfl_div : Int.floor (t₀ / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_zero, zero_add]
      exact ⟨div_nonneg ht₀_0 (le_of_lt hP_pos_real), (div_lt_one hP_pos_real).mpr ht₀_lt⟩
    have hred_eq : t₀ - (P.length : ℝ) * (Int.floor (t₀ / (P.length : ℝ)) : ℝ) = t₀ := by
      rw [hfl_div]; simp
    have hfl_s : Int.floor t₀ = (k₀ : ℤ) := by
      rw [Int.floor_eq_iff]
      dsimp [t₀]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hα_eq : t₀ - (k₀ : ℝ) = β := by dsimp [t₀]; ring
    have hk_mod : k₀ % P.length = k₀ := Nat.mod_eq_of_lt hk₀
    unfold plCurve
    simp only [hP_ne_zero, ↓reduceDIte]
    change (let s := t₀ - (P.length : ℝ) * (Int.floor (t₀ / (P.length : ℝ)) : ℝ)
      let k := (Int.floor s).toNat
      let α := s - (k : ℝ)
      (1 - α) • P[k % P.length]'(Nat.mod_lt _ hP_pos_nat) +
        α • P[(k + 1) % P.length]'(Nat.mod_lt _ hP_pos_nat)) = _
    simp only [hred_eq, hfl_s, Int.toNat_natCast, hα_eq, hk_mod]

  have hP_half_seg : ∀ (m : ℤ) (β : ℝ), 0 ≤ β → β < 1 →
      let k₀ := (m % (P.length : ℤ)).toNat
      have hk₀ : k₀ < P.length := by
        have h1 : 0 ≤ m % (P.length : ℤ) := Int.emod_nonneg m (by omega)
        have h2 : m % (P.length : ℤ) < (P.length : ℤ) := Int.emod_lt_of_pos m hP_pos_int
        omega
      plCurve P ((m : ℝ) + β) =
        (1 - β) • P[k₀]'hk₀ +
        β • P[(k₀ + 1) % P.length]'(Nat.mod_lt _ hP_pos_nat) := by
    intro m β hβ0 hβ1
    let n : ℕ := P.length
    let p : ℤ := m / (n : ℤ)
    let r : ℤ := m % (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
    have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos m hP_pos_int
    let k₀ : ℕ := r.toNat
    have hk₀_cast : (k₀ : ℤ) = r := Int.toNat_of_nonneg hr0
    have hk₀_lt : k₀ < n := by omega
    have hm_decomp : (n : ℤ) * p + (k₀ : ℤ) = m := by
      rw [hk₀_cast]
      exact Int.mul_ediv_add_emod m (n : ℤ)
    have hm_real : (m : ℝ) + β = ((k₀ : ℝ) + β) + (p : ℝ) * (n : ℝ) := by
      have hm_r : (((n : ℤ) * p + (k₀ : ℤ) : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_decomp
      push_cast at hm_r
      linarith
    rw [hm_real, hPper ((k₀ : ℝ) + β) p]
    exact hP_fund_seg k₀ hk₀_lt β hβ0 hβ1

  have hP_int_getD : ∀ m : ℤ, plCurve P (m : ℝ) = P.getD ((m % (P.length : ℤ)).toNat) 0 := by
    intro m
    have h0 := hP_half_seg m 0 (le_refl 0) zero_lt_one
    simp only [add_zero, sub_zero, one_smul, zero_smul] at h0
    rw [h0]
    let k₀ := (m % (P.length : ℤ)).toNat
    have hk₀ : k₀ < P.length := by
      have h1 : 0 ≤ m % (P.length : ℤ) := Int.emod_nonneg m (by omega)
      have h2 : m % (P.length : ℤ) < (P.length : ℤ) := Int.emod_lt_of_pos m hP_pos_int
      omega
    exact (List.getD_eq_getElem P 0 hk₀).symm

  have hPvert : ∀ k : Fin P.length,
      plCurve P (k.val : ℝ) = P[k.val]'k.isLt ∧
      plCurve P (((k.val : ℤ) + 1 : ℤ) : ℝ) =
        P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
    intro k
    constructor
    · have h0 := hP_fund_seg k.val k.isLt 0 (le_refl 0) zero_lt_one
      simpa using h0
    · rw [hP_int_getD ((k.val : ℤ) + 1)]
      have h_mod : (((k.val : ℤ) + 1) % (P.length : ℤ)).toNat = (k.val + 1) % P.length := by
        have h_cast : (k.val : ℤ) + 1 = ((k.val + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [h_cast, ← Int.natCast_emod, Int.toNat_natCast]
      rw [h_mod, List.getD_eq_getElem P 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]

  have hPseg : ∀ m : ℤ, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      plCurve P ((m : ℝ) + α) =
        (1 - α) • plCurve P (m : ℝ) + α • plCurve P ((m + 1 : ℤ) : ℝ) := by
    intro m α hα0 hα1
    rcases lt_or_eq_of_le hα1 with hlt | rfl
    · rw [hP_half_seg m α hα0 hlt]
      let k₀ := (m % (P.length : ℤ)).toNat
      have hk₀ : k₀ < P.length := by
        have h1 : 0 ≤ m % (P.length : ℤ) := Int.emod_nonneg m (by omega)
        have h2 : m % (P.length : ℤ) < (P.length : ℤ) := Int.emod_lt_of_pos m hP_pos_int
        omega
      have hm0 : plCurve P (m : ℝ) = P[k₀]'hk₀ := by
        rw [hP_int_getD m, List.getD_eq_getElem P 0 hk₀]
      have hm1 : plCurve P ((m + 1 : ℤ) : ℝ) =
          P[(k₀ + 1) % P.length]'(Nat.mod_lt _ hP_pos_nat) := by
        rw [hP_int_getD (m + 1)]
        let p := m / (P.length : ℤ)
        have hk₀_cast : (k₀ : ℤ) = m % (P.length : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
        have hm_eq : m + 1 = ((k₀ + 1 : ℕ) : ℤ) + p * (P.length : ℤ) := by
          have hd := Int.mul_ediv_add_emod m (P.length : ℤ)
          rw [← hk₀_cast] at hd
          push_cast
          linarith
        rw [hm_eq, Int.add_mul_emod_self_right, ← Int.natCast_emod, Int.toNat_natCast,
          List.getD_eq_getElem P 0 (Nat.mod_lt _ hP_pos_nat)]
      rw [hm0, hm1]
    · have hcast : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast]
      simp

  have hP_vert_curve : ∀ m : ℤ,
      plCurve P (m : ℝ) =
        (η / h_in (collarInnerIdx m)) • Ktilde.curve (θ₀ + (collarInnerIdx m : ℝ) * Δθ_in) +
        (1 - η / h_in (collarInnerIdx m)) • Ktilde.curve (θ₀ + (collarOuterIdx R m : ℝ) * Δθ) := by
    intro m
    rw [hP_int_getD m, hPlen]
    exact hP_getD m

  
  
  
  have hMaj_ediv_emod : ∀ q : ℤ,
      (collarMajIdx R q) / w = q / (R : ℤ) ∧
      (collarMajIdx R q) % w = 2 * (q % (R : ℤ)) := by
    intro q
    let b := q / (R : ℤ)
    let k := q % (R : ℤ)
    have hk0 : 0 ≤ k := Int.emod_nonneg q (by omega)
    have hk_lt : k < (R : ℤ) := Int.emod_lt_of_pos q hR_pos_int
    have hq_eq : (R : ℤ) * b + k = q := Int.mul_ediv_add_emod q (R : ℤ)
    have hm_eq : collarMajIdx R q = w * b + 2 * k := by
      dsimp [collarMajIdx, w, b, k]
      linarith
    exact h_int_ediv_emod (collarMajIdx R q) b (2 * k) w hw_pos hm_eq (by omega) (by dsimp [w]; omega)

  have hMaj_mono : StrictMono (collarMajIdx R) := by
    apply strictMono_int_of_lt_succ
    intro q
    let b := q / (R : ℤ)
    let k := q % (R : ℤ)
    have hk0 : 0 ≤ k := Int.emod_nonneg q (by omega)
    have hk_lt : k < (R : ℤ) := Int.emod_lt_of_pos q hR_pos_int
    have hq_eq : (R : ℤ) * b + k = q := Int.mul_ediv_add_emod q (R : ℤ)
    by_cases hk1 : k + 1 < (R : ℤ)
    · have hq1_eq : q + 1 = (R : ℤ) * b + (k + 1) := by linarith
      obtain ⟨hq1_div, _⟩ := h_int_ediv_emod (q + 1) b (k + 1) (R : ℤ) hR_pos_int hq1_eq (by omega) hk1
      dsimp [collarMajIdx]
      rw [hq1_div]
      change 2 * q - b < 2 * (q + 1) - b
      omega
    · have hk_eq : k + 1 = (R : ℤ) := by omega
      have hq1_eq : q + 1 = (R : ℤ) * (b + 1) + 0 := by linarith
      obtain ⟨hq1_div, _⟩ := h_int_ediv_emod (q + 1) (b + 1) 0 (R : ℤ) hR_pos_int hq1_eq (le_refl 0) hR_pos_int
      dsimp [collarMajIdx]
      rw [hq1_div]
      change 2 * q - b < 2 * (q + 1) - (b + 1)
      omega

  have hMaj_per : ∀ q p : ℤ,
      collarMajIdx R (q + (6 * (R : ℤ)) * p) = collarMajIdx R q + p * (P.length : ℤ) := by
    intro q p
    rw [hPlen, hL_cast_int]
    have h_rw : q + (6 * (R : ℤ)) * p = q + (6 * p) * (R : ℤ) := by ring
    have h_div : (q + (6 * (R : ℤ)) * p) / (R : ℤ) = q / (R : ℤ) + 6 * p := by
      rw [h_rw, Int.add_mul_ediv_right q (6 * p) (by omega)]
    dsimp [collarMajIdx, w]
    rw [h_div]
    ring

  have hStep_all : ∀ m : ℤ,
      |(collarInnerIdx m : ℝ) * Δθ_in - (collarOuterIdx R m : ℝ) * Δθ| ≤ Δθ ∧
      (collarOuterIdx R m ≤ collarOuterIdx R (m + 1) ∧
       collarOuterIdx R (m + 1) ≤ collarOuterIdx R m + 1) ∧
      ((∃ q : ℤ, m = collarMajIdx R q ∧
          collarOuterIdx R m = q ∧
          collarOuterIdx R (m + 1) = q + 1 ∧
          collarInnerIdx (m + 1) = collarInnerIdx m) ∨
       (collarOuterIdx R (m + 1) = collarOuterIdx R m ∧
        ∃ d₀ d₁ : ℝ, 0 < d₀ ∧ d₀ ≤ Δθ ∧ 0 < d₁ ∧ d₁ ≤ Δθ ∧
          (collarInnerIdx m : ℝ) * Δθ_in = (collarOuterIdx R m : ℝ) * Δθ - d₀ ∧
          (collarInnerIdx (m + 1) : ℝ) * Δθ_in = (collarOuterIdx R m : ℝ) * Δθ + d₁)) := by
    intro m
    let b := m / w
    let r := m % w
    have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
    have hr_lt : r < w := Int.emod_lt_of_pos m hw_pos
    have hm_eq : w * b + r = m := Int.mul_ediv_add_emod m w
    let k := r / 2
    have h_par : (r = 2 * k ∧ 0 ≤ k ∧ k < (R : ℤ)) ∨
        (r = 2 * k + 1 ∧ 0 ≤ k ∧ k < (R : ℤ) - 1) := by
      dsimp [k, w] at hr_lt ⊢
      omega
    rcases h_par with ⟨hr_ev, hk0, hk_lt⟩ | ⟨hr_odd, hk0, hk_lt⟩
    · 
      have hout_m : collarOuterIdx R m = (R : ℤ) * b + k := by
        dsimp [collarOuterIdx]
        change (R : ℤ) * b + (r + 1) / 2 = (R : ℤ) * b + k
        omega
      have hin_m : collarInnerIdx m = ((R - 1 : ℕ) : ℤ) * b + k := rfl
      let q := (R : ℤ) * b + k
      have hq_div_mod : q / (R : ℤ) = b ∧ q % (R : ℤ) = k :=
        h_int_ediv_emod q b k (R : ℤ) hR_pos_int rfl hk0 hk_lt
      have hm_maj : m = collarMajIdx R q := by
        dsimp [collarMajIdx]
        rw [hq_div_mod.1]
        dsimp [q]
        linarith [hm_eq, hr_ev, show w * b = 2 * ((R : ℤ) * b) - b by dsimp [w]; ring]
      have hm1_step : collarOuterIdx R (m + 1) = q + 1 ∧
          collarInnerIdx (m + 1) = collarInnerIdx m := by
        by_cases hk_last : k < (R : ℤ) - 1
        · have hm1_eq : m + 1 = w * b + (2 * k + 1) := by linarith [hm_eq, hr_ev]
          obtain ⟨hd1, hmd1⟩ := h_int_ediv_emod (m + 1) b (2 * k + 1) w hw_pos hm1_eq
            (by omega) (by dsimp [w]; omega)
          constructor
          · dsimp [collarOuterIdx, q]
            rw [hd1, hmd1]
            have h2k : (2 * k + 1 + 1) / 2 = k + 1 := by omega
            linarith
          · change ((R - 1 : ℕ) : ℤ) * ((m + 1) / w) + ((m + 1) % w) / 2 =
              ((R - 1 : ℕ) : ℤ) * b + k
            rw [hd1, hmd1]
            have h2k : (2 * k + 1) / 2 = k := by omega
            linarith
        · have hk_eq : k = (R : ℤ) - 1 := by omega
          have hm1_eq : m + 1 = w * (b + 1) + 0 := by
            linarith [hm_eq, hr_ev, hk_eq, show w * (b + 1) = w * b + (2 * (R : ℤ) - 1) by dsimp [w]; ring]
          obtain ⟨hd1, hmd1⟩ := h_int_ediv_emod (m + 1) (b + 1) 0 w hw_pos hm1_eq
            (le_refl 0) hw_pos
          constructor
          · dsimp [collarOuterIdx, q]
            rw [hd1, hmd1]
            have h0 : (0 + 1 : ℤ) / 2 = 0 := by omega
            linarith [hk_eq, show (R : ℤ) * (b + 1) = (R : ℤ) * b + (R : ℤ) by ring]
          · change ((R - 1 : ℕ) : ℤ) * ((m + 1) / w) + ((m + 1) % w) / 2 =
              ((R - 1 : ℕ) : ℤ) * b + k
            rw [hd1, hmd1, hk_eq, hR1_cast_int]
            have h0 : (0 : ℤ) / 2 = 0 := by omega
            rw [h0]
            ring
      have h_ang_diff : |(collarInnerIdx m : ℝ) * Δθ_in - (collarOuterIdx R m : ℝ) * Δθ| ≤ Δθ := by
        rw [hin_m, hout_m]
        have h_diff_eq : ((((R - 1 : ℕ) : ℤ) * b + k : ℤ) : ℝ) * Δθ_in -
            (((R : ℤ) * b + k : ℤ) : ℝ) * Δθ =
            (Real.pi * (k : ℝ)) / (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ)) := by
          dsimp [Δθ, Δθ_in]
          push_cast
          rw [hR1_cast_real]
          have hR1_ne' : (R : ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring
        rw [h_diff_eq]
        have hk_r0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        have hk_r_le : (k : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
          have : k ≤ ((R - 1 : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have h_nonneg : 0 ≤ (Real.pi * (k : ℝ)) / (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ)) := by
          positivity
        rw [abs_of_nonneg h_nonneg]
        calc (Real.pi * (k : ℝ)) / (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ))
            ≤ (Real.pi * ((R - 1 : ℕ) : ℝ)) / (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ)) := by gcongr
          _ = Δθ := by dsimp [Δθ]; field_simp
      refine ⟨h_ang_diff, ?_, Or.inl ⟨q, hm_maj, hout_m, hm1_step.1, hm1_step.2⟩⟩
      rw [hout_m, hm1_step.1]
      dsimp [q]
      omega
    · 
      have hout_m : collarOuterIdx R m = (R : ℤ) * b + k + 1 := by
        dsimp [collarOuterIdx]
        change (R : ℤ) * b + (r + 1) / 2 = (R : ℤ) * b + k + 1
        omega
      have hin_m : collarInnerIdx m = ((R - 1 : ℕ) : ℤ) * b + k := rfl
      have hm1_eq : m + 1 = w * b + (2 * k + 2) := by linarith [hm_eq, hr_odd]
      obtain ⟨hd1, hmd1⟩ := h_int_ediv_emod (m + 1) b (2 * k + 2) w hw_pos hm1_eq
        (by omega) (by dsimp [w]; omega)
      have hout_m1 : collarOuterIdx R (m + 1) = collarOuterIdx R m := by
        rw [hout_m]
        dsimp [collarOuterIdx]
        rw [hd1, hmd1]
        have h2k : (2 * k + 2 + 1) / 2 = k + 1 := by omega
        linarith
      have hin_m1 : collarInnerIdx (m + 1) = ((R - 1 : ℕ) : ℤ) * b + k + 1 := by
        change ((R - 1 : ℕ) : ℤ) * ((m + 1) / w) + ((m + 1) % w) / 2 =
          ((R - 1 : ℕ) : ℤ) * b + k + 1
        rw [hd1, hmd1]
        have h2k : (2 * k + 2) / 2 = k + 1 := by omega
        linarith
      let d₀ : ℝ := (Real.pi * (((R - 1 : ℕ) : ℝ) - (k : ℝ))) /
        (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ))
      let d₁ : ℝ := (Real.pi * ((k : ℝ) + 1)) /
        (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ))
      have hk_r0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hk1_le : (k : ℝ) + 1 ≤ ((R - 1 : ℕ) : ℝ) := by
        have : k + 1 ≤ ((R - 1 : ℕ) : ℤ) := by omega
        exact_mod_cast this
      have hd₀_pos : 0 < d₀ := by
        dsimp [d₀]
        have hnum : 0 < ((R - 1 : ℕ) : ℝ) - (k : ℝ) := by linarith
        positivity
      have hd₀_le : d₀ ≤ Δθ := by
        have hnum_le : ((R - 1 : ℕ) : ℝ) - (k : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by linarith
        calc d₀
            ≤ (Real.pi * ((R - 1 : ℕ) : ℝ)) / (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ)) := by
              dsimp [d₀]; gcongr
          _ = Δθ := by dsimp [Δθ]; field_simp
      have hd₁_pos : 0 < d₁ := by
        dsimp [d₁]
        positivity
      have hd₁_le : d₁ ≤ Δθ := by
        calc d₁
            ≤ (Real.pi * ((R - 1 : ℕ) : ℝ)) / (3 * (R : ℝ) * ((R - 1 : ℕ) : ℝ)) := by
              dsimp [d₁]; gcongr
          _ = Δθ := by dsimp [Δθ]; field_simp
      have h_eq0 : (collarInnerIdx m : ℝ) * Δθ_in = (collarOuterIdx R m : ℝ) * Δθ - d₀ := by
        rw [hin_m, hout_m]
        dsimp [d₀, Δθ, Δθ_in]
        push_cast
        rw [hR1_cast_real]
        have hR1_ne' : (R : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h_eq1 : (collarInnerIdx (m + 1) : ℝ) * Δθ_in = (collarOuterIdx R m : ℝ) * Δθ + d₁ := by
        rw [hin_m1, hout_m]
        dsimp [d₁, Δθ, Δθ_in]
        push_cast
        rw [hR1_cast_real]
        have hR1_ne' : (R : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h_ang_diff : |(collarInnerIdx m : ℝ) * Δθ_in - (collarOuterIdx R m : ℝ) * Δθ| ≤ Δθ := by
        have h_sub : (collarInnerIdx m : ℝ) * Δθ_in - (collarOuterIdx R m : ℝ) * Δθ = -d₀ := by
          linarith
        rw [h_sub, abs_neg, abs_of_pos hd₀_pos]
        exact hd₀_le
      refine ⟨h_ang_diff, ⟨by omega, by omega⟩,
        Or.inr ⟨hout_m1, d₀, d₁, hd₀_pos, hd₀_le, hd₁_pos, hd₁_le, h_eq0, h_eq1⟩⟩

  have hMaj_idx_props : ∀ q : ℤ,
      collarOuterIdx R (collarMajIdx R q) = q ∧
      collarOuterIdx R (collarMajIdx R q + 1) = q + 1 ∧
      collarInnerIdx (collarMajIdx R q + 1) = collarInnerIdx (collarMajIdx R q) := by
    intro q
    let m := collarMajIdx R q
    obtain ⟨hd, hmd⟩ := hMaj_ediv_emod q
    have hk_lt : q % (R : ℤ) < (R : ℤ) := Int.emod_lt_of_pos q hR_pos_int
    have hm_out : collarOuterIdx R m = q := by
      dsimp [collarOuterIdx, m]
      rw [hd, hmd]
      have h2 : (2 * (q % (R : ℤ)) + 1) / 2 = q % (R : ℤ) := by omega
      rw [h2]
      exact Int.mul_ediv_add_emod q (R : ℤ)
    rcases (hStep_all m).2.2 with ⟨q', hmq', hout_q', hout_q'1, hin_eq⟩ | ⟨hout_eq, _⟩
    · have hqq' : q = q' := hMaj_mono.injective hmq'
      subst hqq'
      exact ⟨hm_out, hout_q'1, hin_eq⟩
    · exfalso
      obtain ⟨hd_m, hmd_m⟩ := hMaj_ediv_emod q
      let b := q / (R : ℤ)
      let k := q % (R : ℤ)
      have hk0 : 0 ≤ k := Int.emod_nonneg q (by omega)
      have hm_eq : m = w * b + 2 * k := by
        dsimp [m, collarMajIdx, w, b, k]
        have hq_eq := Int.mul_ediv_add_emod q (R : ℤ)
        linarith
      by_cases hk_last : k < (R : ℤ) - 1
      · have hm1_eq : m + 1 = w * b + (2 * k + 1) := by linarith [hm_eq]
        obtain ⟨hd1, hmd1⟩ := h_int_ediv_emod (m + 1) b (2 * k + 1) w hw_pos hm1_eq
          (by omega) (by dsimp [w]; omega)
        have hout1 : collarOuterIdx R (m + 1) = (R : ℤ) * b + k + 1 := by
          dsimp [collarOuterIdx]
          rw [hd1, hmd1]
          have h2k : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          linarith
        have hq_eq : (R : ℤ) * b + k = q := Int.mul_ediv_add_emod q (R : ℤ)
        linarith
      · have hk_eq : k = (R : ℤ) - 1 := by omega
        have hm1_eq : m + 1 = w * (b + 1) + 0 := by
          linarith [hm_eq, hk_eq, show w * (b + 1) = w * b + (2 * (R : ℤ) - 1) by dsimp [w]; ring]
        obtain ⟨hd1, hmd1⟩ := h_int_ediv_emod (m + 1) (b + 1) 0 w hw_pos hm1_eq (le_refl 0) hw_pos
        have hout1 : collarOuterIdx R (m + 1) = (R : ℤ) * (b + 1) := by
          dsimp [collarOuterIdx]
          rw [hd1, hmd1]
          have h0 : (0 + 1 : ℤ) / 2 = 0 := by omega
          linarith
        have hq_eq : (R : ℤ) * b + k = q := Int.mul_ediv_add_emod q (R : ℤ)
        linarith [show (R : ℤ) * (b + 1) = (R : ℤ) * b + (R : ℤ) by ring]

  have hOut_mono : Monotone (collarOuterIdx R) :=
    monotone_int_of_le_succ (fun m => (hStep_all m).2.1.1)

  have hOut_per : ∀ m p : ℤ,
      collarOuterIdx R (m + p * (L : ℤ)) = collarOuterIdx R m + 6 * (R : ℤ) * p := by
    intro m p
    have h_rw : m + p * (L : ℤ) = m + (6 * p) * w := by rw [hL_cast_int]; ring
    dsimp [collarOuterIdx]
    rw [h_rw, Int.add_mul_ediv_right m (6 * p) (by omega), Int.add_mul_emod_self_right]
    ring

  have hAng_mono : Monotone (collarAngle R θ₀) := by
    intro s₁ s₂ hs
    let m₁ := Int.floor s₁
    let m₂ := Int.floor s₂
    let α₁ := s₁ - (m₁ : ℝ)
    let α₂ := s₂ - (m₂ : ℝ)
    have hm_le : m₁ ≤ m₂ := Int.floor_mono hs
    have hα₁_0 : 0 ≤ α₁ := sub_nonneg.mpr (Int.floor_le s₁)
    have hα₁_1 : α₁ ≤ 1 := by linarith [Int.lt_floor_add_one s₁]
    have hα₂_0 : 0 ≤ α₂ := sub_nonneg.mpr (Int.floor_le s₂)
    have hc1_step : (collarOuterIdx R m₁ : ℝ) ≤ (collarOuterIdx R (m₁ + 1) : ℝ) := by
      exact_mod_cast (hStep_all m₁).2.1.1
    have hc2_step : (collarOuterIdx R m₂ : ℝ) ≤ (collarOuterIdx R (m₂ + 1) : ℝ) := by
      exact_mod_cast (hStep_all m₂).2.1.1
    have h_comb : (1 - α₁) * (collarOuterIdx R m₁ : ℝ) + α₁ * (collarOuterIdx R (m₁ + 1) : ℝ) ≤
        (1 - α₂) * (collarOuterIdx R m₂ : ℝ) + α₂ * (collarOuterIdx R (m₂ + 1) : ℝ) := by
      by_cases hm_eq : m₁ = m₂
      · have hα_le : α₁ ≤ α₂ := by change s₁ - (m₁ : ℝ) ≤ s₂ - (m₂ : ℝ); rw [hm_eq]; linarith
        rw [hm_eq] at hc1_step ⊢
        nlinarith
      · have hm1_le : m₁ + 1 ≤ m₂ := by omega
        have hc_mid : (collarOuterIdx R (m₁ + 1) : ℝ) ≤ (collarOuterIdx R m₂ : ℝ) := by
          exact_mod_cast hOut_mono hm1_le
        nlinarith
    unfold collarAngle
    change θ₀ + Δθ * ((1 - α₁) * (collarOuterIdx R m₁ : ℝ) + α₁ * (collarOuterIdx R (m₁ + 1) : ℝ)) ≤
      θ₀ + Δθ * ((1 - α₂) * (collarOuterIdx R m₂ : ℝ) + α₂ * (collarOuterIdx R (m₂ + 1) : ℝ))
    nlinarith

  have hAng_per : ∀ s : ℝ, ∀ p : ℤ,
      collarAngle R θ₀ (s + (p : ℝ) * (P.length : ℝ)) =
        collarAngle R θ₀ s + (p : ℝ) * (2 * Real.pi) := by
    intro s p
    rw [hPlen]
    let shift : ℤ := p * (L : ℤ)
    have h_s_eq : s + (p : ℝ) * (L : ℝ) = s + (shift : ℝ) := by
      dsimp [shift]; push_cast; ring
    have h_fl : Int.floor (s + (shift : ℝ)) = Int.floor s + shift :=
      Int.floor_add_intCast s shift
    have h_α : (s + (shift : ℝ)) - ((Int.floor s + shift : ℤ) : ℝ) =
        s - (Int.floor s : ℝ) := by push_cast; ring
    have hc0 : collarOuterIdx R (Int.floor s + shift) =
        collarOuterIdx R (Int.floor s) + 6 * (R : ℤ) * p := hOut_per (Int.floor s) p
    have hc1 : collarOuterIdx R (Int.floor s + shift + 1) =
        collarOuterIdx R (Int.floor s + 1) + 6 * (R : ℤ) * p := by
      have : Int.floor s + shift + 1 = (Int.floor s + 1) + shift := by omega
      rw [this]
      exact hOut_per (Int.floor s + 1) p
    rw [h_s_eq]
    unfold collarAngle
    dsimp only
    rw [h_fl, h_α, hc0, hc1]
    push_cast
    field_simp
    ring

  have hAng_int : ∀ m : ℤ, collarAngle R θ₀ (m : ℝ) = θ₀ + (collarOuterIdx R m : ℝ) * Δθ := by
    intro m
    unfold collarAngle
    dsimp only
    rw [Int.floor_intCast, sub_self]
    dsimp [Δθ]
    ring

  have hAng_ub : ∀ s : ℝ,
      collarAngle R θ₀ s ≤ θ₀ + ((collarOuterIdx R (Int.floor s) + 1 : ℤ) : ℝ) * Δθ := by
    intro s
    let m := Int.floor s
    let α := s - (m : ℝ)
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le s)
    have hα1 : α ≤ 1 := by linarith [Int.lt_floor_add_one s]
    have hc_le : (collarOuterIdx R (m + 1) : ℝ) ≤ (collarOuterIdx R m : ℝ) + 1 := by
      exact_mod_cast (hStep_all m).2.1.2
    have h_in_ub : (1 - α) * (collarOuterIdx R m : ℝ) + α * (collarOuterIdx R (m + 1) : ℝ) ≤
        (collarOuterIdx R m : ℝ) + 1 := by nlinarith
    unfold collarAngle
    change θ₀ + Δθ * ((1 - α) * (collarOuterIdx R m : ℝ) + α * (collarOuterIdx R (m + 1) : ℝ)) ≤
      θ₀ + ((collarOuterIdx R m + 1 : ℤ) : ℝ) * Δθ
    push_cast
    nlinarith

  have hAng_maj : ∀ q : ℤ, ∀ α : ℝ, 0 ≤ α → α < 1 →
      collarAngle R θ₀ ((collarMajIdx R q : ℝ) + α) = θ₀ + ((q : ℝ) + α) * Δθ := by
    intro q α hα0 hα1
    let m := collarMajIdx R q
    have hfl : Int.floor ((m : ℝ) + α) = m := by
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hm_out0, hm_out1, _⟩ := hMaj_idx_props q
    unfold collarAngle
    dsimp only
    rw [hfl, hm_out0, hm_out1]
    push_cast
    dsimp [Δθ]
    ring

  
  
  
  have h_projXY_add : ∀ u v : R3, projXY (u + v) = projXY u + projXY v := by
    intro u v; ext <;> simp [projXY]
  have h_projXY_sub : ∀ u v : R3, projXY (u - v) = projXY u - projXY v := by
    intro u v; ext <;> simp [projXY]
  have h_projXY_smul : ∀ (c : ℝ) (u : R3), projXY (c • u) = c • projXY u := by
    intro c u; ext <;> simp [projXY]
  have h_projXY_norm : ∀ u : R3, ‖projXY u‖ ≤ ‖u‖ := by
    intro u
    rw [Prod.norm_def]
    exact max_le (by simpa [projXY] using PiLp.norm_apply_le u 0)
                 (by simpa [projXY] using PiLp.norm_apply_le u 1)

  
  have hh_in_lb : ∀ p_in : ℤ, 3 / (4 * (R : ℝ)) ≤ h_in p_in ∧ 0 < h_in p_in := by
    intro p_in
    have hb := (abs_le.mp (hh_in_spec p_in).1).1
    have h_alg : 3 / (4 * (R : ℝ)) ≤ 1 / (R : ℝ) - 1 / ((R : ℝ) ^ 3) := by
      have hdiff : (1 / (R : ℝ) - 1 / ((R : ℝ) ^ 3)) - 3 / (4 * (R : ℝ)) =
          ((R : ℝ) ^ 2 - 4) / (4 * (R : ℝ) ^ 3) := by field_simp; ring
      have hsq : (16 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
      have hpos : 0 ≤ ((R : ℝ) ^ 2 - 4) / (4 * (R : ℝ) ^ 3) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hle : 3 / (4 * (R : ℝ)) ≤ h_in p_in := by linarith
    exact ⟨hle, lt_of_lt_of_le (by positivity) hle⟩

  let α_in : ℤ → ℝ := fun p_in => η / h_in p_in
  have hα_in_bounds : ∀ p_in : ℤ,
      0 < α_in p_in ∧ α_in p_in ≤ 1 / (3 * (R : ℝ)) ∧
      0 < 1 - α_in p_in ∧ 1 - α_in p_in ≤ 1 := by
    intro p_in
    obtain ⟨hlb, hpos⟩ := hh_in_lb p_in
    have hα_pos : 0 < α_in p_in := div_pos hη_pos hpos
    have hα_ub : α_in p_in ≤ 1 / (3 * (R : ℝ)) := by
      calc η / h_in p_in
          ≤ (1 / (4 * (R : ℝ) ^ 2)) / (3 / (4 * (R : ℝ))) := by
            gcongr
        _ = 1 / (3 * (R : ℝ)) := by
            field_simp
    have h3R : 1 / (3 * (R : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact ⟨hα_pos, hα_ub, by linarith, by linarith⟩

  have hΔθ_lt_4_3R : Δθ < 4 / (3 * (R : ℝ)) := by
    dsimp [Δθ]
    gcongr
    exact Real.pi_lt_four

  have hΔθ_le_2R : Δθ ≤ 2 / (R : ℝ) := by
    have : 4 / (3 * (R : ℝ)) ≤ 2 / (R : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hR_pos]
      linarith
    linarith

  have h2Δθ_sq_le : 2 * Δθ ^ 2 ≤ 4 / ((R : ℝ) ^ 2) := by
    have h1 : Δθ ≤ 4 / (3 * (R : ℝ)) := le_of_lt hΔθ_lt_4_3R
    have h2 : Δθ ^ 2 ≤ (4 / (3 * (R : ℝ))) ^ 2 := by gcongr
    have h3 : 2 * (4 / (3 * (R : ℝ))) ^ 2 = (32 / 9) / ((R : ℝ) ^ 2) := by ring
    have h4 : (32 / 9 : ℝ) / ((R : ℝ) ^ 2) ≤ 4 / ((R : ℝ) ^ 2) := by gcongr; norm_num
    linarith

  
  let θ_out : ℤ → ℝ := fun n => θ₀ + (collarOuterIdx R n : ℝ) * Δθ
  let θ_in : ℤ → ℝ := fun n => θ₀ + (collarInnerIdx n : ℝ) * Δθ_in

  have h_vert_dist : ∀ n : ℤ,
      ‖plCurve P (n : ℝ) - Ktilde.curve (θ_out n)‖ ≤ M_K / ((R : ℝ) ^ 2) := by
    intro n
    have h_sub : plCurve P (n : ℝ) - Ktilde.curve (θ_out n) =
        α_in (collarInnerIdx n) • (Ktilde.curve (θ_in n) - Ktilde.curve (θ_out n)) := by
      rw [hP_vert_curve n]
      dsimp [α_in, θ_in, θ_out]
      module
    obtain ⟨hα_pos, hα_ub, _, _⟩ := hα_in_bounds (collarInnerIdx n)
    have hθ_diff : |θ_in n - θ_out n| ≤ Δθ := by
      have h_eq : θ_in n - θ_out n =
          (collarInnerIdx n : ℝ) * Δθ_in - (collarOuterIdx R n : ℝ) * Δθ := by
        dsimp [θ_in, θ_out]; ring
      rw [h_eq]
      exact (hStep_all n).1
    rw [h_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    calc α_in (collarInnerIdx n) * ‖Ktilde.curve (θ_in n) - Ktilde.curve (θ_out n)‖
        ≤ (1 / (3 * (R : ℝ))) * (M_K * |θ_in n - θ_out n|) := by
          gcongr
          exact hLipK (θ_in n) (θ_out n)
      _ ≤ (1 / (3 * (R : ℝ))) * (M_K * (4 / (3 * (R : ℝ)))) := by
          gcongr
          exact le_of_lt (lt_of_le_of_lt hθ_diff hΔθ_lt_4_3R)
      _ = (4 / 9) * (M_K / ((R : ℝ) ^ 2)) := by ring
      _ ≤ M_K / ((R : ℝ) ^ 2) := by
          have hpos : 0 < M_K / ((R : ℝ) ^ 2) := by positivity
          linarith

  
  have hC0_curve : ∀ s : ℝ,
      ‖plCurve P s - Ktilde.curve (collarAngle R θ₀ s)‖ ≤ 3 * M_K / (R : ℝ) := by
    intro s
    let m := Int.floor s
    let α := s - (m : ℝ)
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le s)
    have hα1 : α ≤ 1 := by linarith [Int.lt_floor_add_one s]
    have hs_eq : s = (m : ℝ) + α := by ring
    have hP_s : plCurve P s =
        (1 - α) • plCurve P (m : ℝ) + α • plCurve P ((m + 1 : ℤ) : ℝ) := by
      rw [hs_eq]
      exact hPseg m α hα0 hα1
    have h_seg_s : plCurve P s - Ktilde.curve (collarAngle R θ₀ s) =
        (1 - α) • (plCurve P (m : ℝ) - Ktilde.curve (collarAngle R θ₀ s)) +
        α • (plCurve P ((m + 1 : ℤ) : ℝ) - Ktilde.curve (collarAngle R θ₀ s)) := by
      rw [hP_s]
      module
    have hΘ_eq : collarAngle R θ₀ s = (1 - α) * θ_out m + α * θ_out (m + 1) := by
      unfold collarAngle
      change θ₀ + Δθ * ((1 - α) * (collarOuterIdx R m : ℝ) + α * (collarOuterIdx R (m + 1) : ℝ)) =
        (1 - α) * (θ₀ + (collarOuterIdx R m : ℝ) * Δθ) + α * (θ₀ + (collarOuterIdx R (m + 1) : ℝ) * Δθ)
      ring
    have hc_lo : (collarOuterIdx R m : ℝ) ≤ (collarOuterIdx R (m + 1) : ℝ) := by
      exact_mod_cast (hStep_all m).2.1.1
    have hc_hi : (collarOuterIdx R (m + 1) : ℝ) ≤ (collarOuterIdx R m : ℝ) + 1 := by
      exact_mod_cast (hStep_all m).2.1.2
    have hθ_step0 : 0 ≤ θ_out (m + 1) - θ_out m := by
      dsimp [θ_out]; nlinarith
    have hθ_step_ub : θ_out (m + 1) - θ_out m ≤ Δθ := by
      dsimp [θ_out]; nlinarith
    have h_ang_m : |θ_out m - collarAngle R θ₀ s| ≤ Δθ := by
      have h_eq : θ_out m - collarAngle R θ₀ s = -(α * (θ_out (m + 1) - θ_out m)) := by
        rw [hΘ_eq]; ring
      rw [h_eq, abs_neg, abs_of_nonneg (mul_nonneg hα0 hθ_step0)]
      nlinarith
    have h_ang_m1 : |θ_out (m + 1) - collarAngle R θ₀ s| ≤ Δθ := by
      have h_eq : θ_out (m + 1) - collarAngle R θ₀ s = (1 - α) * (θ_out (m + 1) - θ_out m) := by
        rw [hΘ_eq]; ring
      rw [h_eq, abs_of_nonneg (mul_nonneg (by linarith) hθ_step0)]
      nlinarith
    have h_end_bound : ∀ n : ℤ, |θ_out n - collarAngle R θ₀ s| ≤ Δθ →
        ‖plCurve P (n : ℝ) - Ktilde.curve (collarAngle R θ₀ s)‖ ≤ 3 * M_K / (R : ℝ) := by
      intro n hn_ang
      have h1 : ‖plCurve P (n : ℝ) - Ktilde.curve (collarAngle R θ₀ s)‖ ≤
          ‖plCurve P (n : ℝ) - Ktilde.curve (θ_out n)‖ +
          ‖Ktilde.curve (θ_out n) - Ktilde.curve (collarAngle R θ₀ s)‖ := by
        have h_rw : plCurve P (n : ℝ) - Ktilde.curve (collarAngle R θ₀ s) =
            (plCurve P (n : ℝ) - Ktilde.curve (θ_out n)) +
            (Ktilde.curve (θ_out n) - Ktilde.curve (collarAngle R θ₀ s)) := by abel
        rw [h_rw]
        exact norm_add_le _ _
      have h2 : M_K / ((R : ℝ) ^ 2) ≤ M_K / (4 * (R : ℝ)) := by
        gcongr
        nlinarith
      have h3 : ‖Ktilde.curve (θ_out n) - Ktilde.curve (collarAngle R θ₀ s)‖ ≤ 2 * M_K / (R : ℝ) := by
        calc ‖Ktilde.curve (θ_out n) - Ktilde.curve (collarAngle R θ₀ s)‖
            ≤ M_K * |θ_out n - collarAngle R θ₀ s| := hLipK _ _
          _ ≤ M_K * (2 / (R : ℝ)) := by gcongr; exact le_trans hn_ang hΔθ_le_2R
          _ = 2 * M_K / (R : ℝ) := by ring
      have h4 : M_K / (4 * (R : ℝ)) + 2 * M_K / (R : ℝ) ≤ 3 * M_K / (R : ℝ) := by
        have heq1 : M_K / (4 * (R : ℝ)) + 2 * M_K / (R : ℝ) = (9 / 4) * (M_K / (R : ℝ)) := by ring
        have heq2 : 3 * M_K / (R : ℝ) = 3 * (M_K / (R : ℝ)) := by ring
        have hpos : 0 < M_K / (R : ℝ) := by positivity
        linarith
      linarith [h_vert_dist n]
    have hb_m := h_end_bound m h_ang_m
    have hb_m1 := h_end_bound (m + 1) h_ang_m1
    rw [h_seg_s]
    calc ‖(1 - α) • (plCurve P (m : ℝ) - Ktilde.curve (collarAngle R θ₀ s)) +
            α • (plCurve P ((m + 1 : ℤ) : ℝ) - Ktilde.curve (collarAngle R θ₀ s))‖
        ≤ ‖(1 - α) • (plCurve P (m : ℝ) - Ktilde.curve (collarAngle R θ₀ s))‖ +
          ‖α • (plCurve P ((m + 1 : ℤ) : ℝ) - Ktilde.curve (collarAngle R θ₀ s))‖ := norm_add_le _ _
      _ = (1 - α) * ‖plCurve P (m : ℝ) - Ktilde.curve (collarAngle R θ₀ s)‖ +
          α * ‖plCurve P ((m + 1 : ℤ) : ℝ) - Ktilde.curve (collarAngle R θ₀ s)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith), abs_of_nonneg hα0]
      _ ≤ (1 - α) * (3 * M_K / (R : ℝ)) + α * (3 * M_K / (R : ℝ)) := by gcongr
      _ = 3 * M_K / (R : ℝ) := by ring

  
  have hMaj_all : ∀ q : ℤ,
      let m := collarMajIdx R q
      (∃ κ : ℝ, ∃ E : ℝ × ℝ,
        0 < κ ∧
        ‖E‖ ≤ 2 * M_2 / (R : ℝ) ∧
        projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
          κ • (deriv f (θ₀ + (q : ℝ) * Δθ) + E)) ∧
      ((∀ β : ℝ, 0 ≤ β → β ≤ 1 →
        ‖projXY (plCurve P ((m : ℝ) + β)) - f (θ₀ + ((q : ℝ) + β) * Δθ)‖ ≤
          (M_K + 4 * M_2) / ((R : ℝ) ^ 2)) ∧
       ‖(1 / Δθ) • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))) -
          deriv f (θ₀ + (q : ℝ) * Δθ)‖ ≤ (M_K + 2 * M_2) / (R : ℝ)) := by
    intro q
    dsimp only
    let m := collarMajIdx R q
    obtain ⟨hout0, hout1, hin_eq⟩ := hMaj_idx_props q
    let p_in := collarInnerIdx m
    let θ_q := θ₀ + (q : ℝ) * Δθ
    obtain ⟨hα_pos, hα_ub, h1mα_pos, h1mα_le1⟩ := hα_in_bounds p_in
    have hθ_out0 : θ_out m = θ_q := by dsimp [θ_out, θ_q]; rw [hout0]
    have hθ_out1 : θ_out (m + 1) = θ_q + Δθ := by
      dsimp [θ_out, θ_q]; rw [hout1]; push_cast; ring
    have h_edge_3D : plCurve P ((m + 1 : ℤ) : ℝ) - plCurve P (m : ℝ) =
        (1 - α_in p_in) • (Ktilde.curve (θ_q + Δθ) - Ktilde.curve θ_q) := by
      rw [hP_vert_curve (m + 1), hP_vert_curve m, hin_eq]
      change (α_in p_in • Ktilde.curve (θ_in m) + (1 - α_in p_in) • Ktilde.curve (θ_out (m + 1))) -
        (α_in p_in • Ktilde.curve (θ_in m) + (1 - α_in p_in) • Ktilde.curve (θ_out m)) = _
      rw [hθ_out0, hθ_out1]
      module
    have h_edge_xy : projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
        (1 - α_in p_in) • (f (θ_q + Δθ) - f θ_q) := by
      rw [← h_projXY_sub, h_edge_3D, h_projXY_smul, h_projXY_sub]
      rfl
    let T₂ : ℝ × ℝ := f (θ_q + Δθ) - f θ_q - Δθ • deriv f θ_q
    have hT₂_le : ‖T₂‖ ≤ M_2 * Δθ ^ 2 := hTay2 θ_q Δθ
    let κ : ℝ := (1 - α_in p_in) * Δθ
    let E : ℝ × ℝ := (1 / Δθ) • T₂
    have hκ_pos : 0 < κ := mul_pos h1mα_pos hΔθ_pos
    have hE_le : ‖E‖ ≤ 2 * M_2 / (R : ℝ) := by
      dsimp [E]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (1 / Δθ) * ‖T₂‖
          ≤ (1 / Δθ) * (M_2 * Δθ ^ 2) := by gcongr
        _ = M_2 * Δθ := by field_simp
        _ ≤ M_2 * (2 / (R : ℝ)) := by gcongr
        _ = 2 * M_2 / (R : ℝ) := by ring
    have h_tan_eq : projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
        κ • (deriv f θ_q + E) := by
      rw [h_edge_xy]
      dsimp [κ, E, T₂]
      ext <;> simp [smul_eq_mul] <;> field_simp <;> ring
    refine ⟨⟨κ, E, hκ_pos, hE_le, h_tan_eq⟩, ?_, ?_⟩
    · 
      intro β hβ0 hβ1
      have h_ang_β : θ₀ + ((q : ℝ) + β) * Δθ = θ_q + (β * Δθ) := by dsimp [θ_q]; ring
      rw [h_ang_β]
      let T₁ : ℝ × ℝ := f (θ_q + (β * Δθ)) - f θ_q - (β * Δθ) • deriv f θ_q
      have hT₁_le : ‖T₁‖ ≤ M_2 * Δθ ^ 2 := by
        have h1 : ‖T₁‖ ≤ M_2 * (β * Δθ) ^ 2 := hTay2 θ_q (β * Δθ)
        have hβ_sq : β ^ 2 ≤ 1 := by nlinarith
        have h2 : M_2 * (β * Δθ) ^ 2 = β ^ 2 * (M_2 * Δθ ^ 2) := by ring
        have h3 : β ^ 2 * (M_2 * Δθ ^ 2) ≤ 1 * (M_2 * Δθ ^ 2) :=
          mul_le_mul_of_nonneg_right hβ_sq (by positivity)
        linarith
      have h_seg_xy : projXY (plCurve P ((m : ℝ) + β)) =
          (1 - β) • projXY (plCurve P (m : ℝ)) + β • projXY (plCurve P ((m + 1 : ℤ) : ℝ)) := by
        rw [hPseg m β hβ0 hβ1, h_projXY_add, h_projXY_smul, h_projXY_smul]
      have h_decomp_chord : projXY (plCurve P ((m : ℝ) + β)) - f (θ_q + (β * Δθ)) =
          (1 - β) • (projXY (plCurve P (m : ℝ)) - f θ_q) +
          β • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - f (θ_q + Δθ)) +
          (β • T₂ - T₁) := by
        rw [h_seg_xy]
        dsimp [T₁, T₂]
        module
      have hd0 : ‖projXY (plCurve P (m : ℝ)) - f θ_q‖ ≤ M_K / ((R : ℝ) ^ 2) := by
        have : projXY (plCurve P (m : ℝ)) - f θ_q =
            projXY (plCurve P (m : ℝ) - Ktilde.curve (θ_out m)) := by
          rw [h_projXY_sub, hθ_out0]; rfl
        rw [this]
        exact le_trans (h_projXY_norm _) (h_vert_dist m)
      have hd1 : ‖projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - f (θ_q + Δθ)‖ ≤ M_K / ((R : ℝ) ^ 2) := by
        have : projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - f (θ_q + Δθ) =
            projXY (plCurve P ((m + 1 : ℤ) : ℝ) - Ktilde.curve (θ_out (m + 1))) := by
          rw [h_projXY_sub, hθ_out1]; rfl
        rw [this]
        exact le_trans (h_projXY_norm _) (h_vert_dist (m + 1))
      have hT_rem : ‖β • T₂ - T₁‖ ≤ 4 * M_2 / ((R : ℝ) ^ 2) := by
        calc ‖β • T₂ - T₁‖
            ≤ ‖β • T₂‖ + ‖T₁‖ := norm_sub_le _ _
          _ = β * ‖T₂‖ + ‖T₁‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0]
          _ ≤ 1 * (M_2 * Δθ ^ 2) + M_2 * Δθ ^ 2 := by gcongr
          _ = M_2 * (2 * Δθ ^ 2) := by ring
          _ ≤ M_2 * (4 / ((R : ℝ) ^ 2)) := by gcongr
          _ = 4 * M_2 / ((R : ℝ) ^ 2) := by ring
      rw [h_decomp_chord]
      calc ‖(1 - β) • (projXY (plCurve P (m : ℝ)) - f θ_q) +
              β • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - f (θ_q + Δθ)) + (β • T₂ - T₁)‖
          ≤ ‖(1 - β) • (projXY (plCurve P (m : ℝ)) - f θ_q) +
              β • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - f (θ_q + Δθ))‖ +
            ‖β • T₂ - T₁‖ := norm_add_le _ _
        _ ≤ ‖(1 - β) • (projXY (plCurve P (m : ℝ)) - f θ_q)‖ +
            ‖β • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - f (θ_q + Δθ))‖ +
            ‖β • T₂ - T₁‖ := by gcongr; exact norm_add_le _ _
        _ = (1 - β) * ‖projXY (plCurve P (m : ℝ)) - f θ_q‖ +
            β * ‖projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - f (θ_q + Δθ)‖ +
            ‖β • T₂ - T₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg hβ0]
        _ ≤ (1 - β) * (M_K / ((R : ℝ) ^ 2)) + β * (M_K / ((R : ℝ) ^ 2)) +
            4 * M_2 / ((R : ℝ) ^ 2) := by gcongr
        _ = (M_K + 4 * M_2) / ((R : ℝ) ^ 2) := by ring
    · 
      have h_scale_eq : (1 / Δθ) • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))) -
          deriv f θ_q =
          (-α_in p_in) • deriv f θ_q + (1 - α_in p_in) • E := by
        rw [h_tan_eq]
        dsimp [κ]
        ext <;> simp [smul_eq_mul] <;> field_simp <;> ring
      rw [h_scale_eq]
      calc ‖(-α_in p_in) • deriv f θ_q + (1 - α_in p_in) • E‖
          ≤ ‖(-α_in p_in) • deriv f θ_q‖ + ‖(1 - α_in p_in) • E‖ := norm_add_le _ _
        _ = α_in p_in * ‖deriv f θ_q‖ + (1 - α_in p_in) * ‖E‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_neg, abs_of_pos hα_pos, abs_of_pos h1mα_pos]
        _ ≤ (1 / (3 * (R : ℝ))) * M_K + 1 * (2 * M_2 / (R : ℝ)) := by
            gcongr
            exact hDf θ_q
        _ ≤ M_K / (R : ℝ) + 2 * M_2 / (R : ℝ) := by
            have : (1 / (3 * (R : ℝ))) * M_K ≤ M_K / (R : ℝ) := by
              have hpos : 0 < M_K / (R : ℝ) := by positivity
              have heq : (1 / (3 * (R : ℝ))) * M_K = (1 / 3) * (M_K / (R : ℝ)) := by ring
              linarith
            linarith
        _ = (M_K + 2 * M_2) / (R : ℝ) := by ring

  
  have hEdgeTan : ∀ m : ℤ, ∃ κ : ℝ, ∃ E : ℝ × ℝ,
      0 < κ ∧
      ‖E‖ ≤ 2 * M_2 / (R : ℝ) ∧
      projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
        κ • (deriv f (θ₀ + (collarOuterIdx R m : ℝ) * Δθ) + E) := by
    intro m
    rcases (hStep_all m).2.2 with ⟨q, hmq, hout_q, _, _⟩ |
        ⟨hout_eq, d₀, d₁, hd₀_pos, hd₀_le, hd₁_pos, hd₁_le, h_in0, h_in1⟩
    · rw [hout_q, hmq]
      exact (hMaj_all q).1
    · 
      let θ_c : ℝ := θ₀ + (collarOuterIdx R m : ℝ) * Δθ
      let α₀ : ℝ := α_in (collarInnerIdx m)
      let α₁ : ℝ := α_in (collarInnerIdx (m + 1))
      have hα₀_pos : 0 < α₀ := (hα_in_bounds (collarInnerIdx m)).1
      have hα₁_pos : 0 < α₁ := (hα_in_bounds (collarInnerIdx (m + 1))).1
      have hθ_in0_eq : θ_in m = θ_c + (-d₀) := by dsimp [θ_in, θ_c]; linarith
      have hθ_in1_eq : θ_in (m + 1) = θ_c + d₁ := by dsimp [θ_in, θ_c]; linarith
      have hθ_out1_eq : θ_out (m + 1) = θ_c := by dsimp [θ_out, θ_c]; rw [hout_eq]
      have h_minor_3D : plCurve P ((m + 1 : ℤ) : ℝ) - plCurve P (m : ℝ) =
          α₁ • (Ktilde.curve (θ_c + d₁) - Ktilde.curve θ_c) -
          α₀ • (Ktilde.curve (θ_c + (-d₀)) - Ktilde.curve θ_c) := by
        rw [hP_vert_curve (m + 1), hP_vert_curve m]
        change (α₁ • Ktilde.curve (θ_in (m + 1)) + (1 - α₁) • Ktilde.curve (θ_out (m + 1))) -
          (α₀ • Ktilde.curve (θ_in m) + (1 - α₀) • Ktilde.curve θ_c) = _
        rw [hθ_in0_eq, hθ_in1_eq, hθ_out1_eq]
        module
      have h_minor_xy : projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
          α₁ • (f (θ_c + d₁) - f θ_c) - α₀ • (f (θ_c + (-d₀)) - f θ_c) := by
        rw [← h_projXY_sub, h_minor_3D, h_projXY_sub, h_projXY_smul, h_projXY_smul,
            h_projXY_sub, h_projXY_sub]
        rfl
      let R₁ : ℝ × ℝ := f (θ_c + d₁) - f θ_c - d₁ • deriv f θ_c
      let R₀ : ℝ × ℝ := f (θ_c + (-d₀)) - f θ_c - (-d₀) • deriv f θ_c
      have hR₁_le : ‖R₁‖ ≤ M_2 * d₁ ^ 2 := hTay2 θ_c d₁
      have hR₀_le : ‖R₀‖ ≤ M_2 * d₀ ^ 2 := by
        have h := hTay2 θ_c (-d₀)
        rwa [neg_sq] at h
      let w₁ : ℝ := α₁ * d₁
      let w₀ : ℝ := α₀ * d₀
      have hw₁_pos : 0 < w₁ := mul_pos hα₁_pos hd₁_pos
      have hw₀_pos : 0 < w₀ := mul_pos hα₀_pos hd₀_pos
      let κ : ℝ := w₁ + w₀
      have hκ_pos : 0 < κ := add_pos hw₁_pos hw₀_pos
      have hκ_ne : κ ≠ 0 := ne_of_gt hκ_pos
      let E : ℝ × ℝ := (1 / κ) • (α₁ • R₁ - α₀ • R₀)
      have hE_le : ‖E‖ ≤ 2 * M_2 / (R : ℝ) := by
        dsimp [E]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h_rem_norm : ‖α₁ • R₁ - α₀ • R₀‖ ≤ κ * (M_2 * Δθ) := by
          calc ‖α₁ • R₁ - α₀ • R₀‖
              ≤ ‖α₁ • R₁‖ + ‖α₀ • R₀‖ := norm_sub_le _ _
            _ = α₁ * ‖R₁‖ + α₀ * ‖R₀‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_pos hα₁_pos, abs_of_pos hα₀_pos]
            _ ≤ α₁ * (M_2 * d₁ ^ 2) + α₀ * (M_2 * d₀ ^ 2) := by gcongr
            _ = w₁ * (M_2 * d₁) + w₀ * (M_2 * d₀) := by dsimp [w₁, w₀]; ring
            _ ≤ w₁ * (M_2 * Δθ) + w₀ * (M_2 * Δθ) := by gcongr
            _ = κ * (M_2 * Δθ) := by dsimp [κ]; ring
        calc (1 / κ) * ‖α₁ • R₁ - α₀ • R₀‖
            ≤ (1 / κ) * (κ * (M_2 * Δθ)) := by gcongr
          _ = M_2 * Δθ := by field_simp
          _ ≤ M_2 * (2 / (R : ℝ)) := by gcongr
          _ = 2 * M_2 / (R : ℝ) := by ring
      have h_tan_eq : projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
          κ • (deriv f θ_c + E) := by
        rw [h_minor_xy]
        dsimp [κ, w₁, w₀, E, R₁, R₀]
        ext <;> simp [smul_eq_mul] <;> field_simp <;> ring
      exact ⟨κ, E, hκ_pos, hE_le, h_tan_eq⟩

  exact ⟨hPlen, hPvert, hPseg, hPper, hMaj_mono, hMaj_per, hOut_mono, hAng_mono,
    hAng_per, hAng_int, hAng_ub, hAng_maj, hC0_curve, hEdgeTan, fun q => (hMaj_all q).2⟩


theorem pl_curve_local_inj_and_cramer (P : List R3) (hLen : 3 ≤ P.length) :
    (∀ (ξ : ℝ × ℝ) (a b : ℤ),
      (∀ m : ℤ, a ≤ m → m < b →
        0 < ξ.1 * ((projXY (plCurve P ((m + 1 : ℤ) : ℝ))).1 - (projXY (plCurve P (m : ℝ))).1) +
            ξ.2 * ((projXY (plCurve P ((m + 1 : ℤ) : ℝ))).2 - (projXY (plCurve P (m : ℝ))).2)) →
      Set.InjOn (projXY ∘ plCurve P) (Set.Icc (a : ℝ) (b : ℝ))) ∧
    (∀ (vu vo : ℝ × ℝ) (a_u b_u a_o b_o : ℤ),
      let D_det := vu.1 * vo.2 - vu.2 * vo.1
      D_det ≠ 0 →
      (∀ m : ℤ, a_u ≤ m → m < b_u →
        let Δ := projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))
        2 * |(-vu.2 * Δ.1 + vu.1 * Δ.2) / D_det| < (vo.2 * Δ.1 - vo.1 * Δ.2) / D_det) →
      (∀ m' : ℤ, a_o ≤ m' → m' < b_o →
        let Δ' := projXY (plCurve P ((m' + 1 : ℤ) : ℝ)) - projXY (plCurve P (m' : ℝ))
        2 * |(vo.2 * Δ'.1 - vo.1 * Δ'.2) / D_det| < (-vu.2 * Δ'.1 + vu.1 * Δ'.2) / D_det) →
      ∀ s₁ ∈ Set.Icc (a_u : ℝ) (b_u : ℝ), ∀ s₂ ∈ Set.Icc (a_u : ℝ) (b_u : ℝ),
      ∀ t₁ ∈ Set.Icc (a_o : ℝ) (b_o : ℝ), ∀ t₂ ∈ Set.Icc (a_o : ℝ) (b_o : ℝ),
        projXY (plCurve P s₁) = projXY (plCurve P t₁) →
        projXY (plCurve P s₂) = projXY (plCurve P t₂) →
        s₁ = s₂ ∧ t₁ = t₂) ∧
    (∀ (m_u m_o : ℤ) (β_u β_o μ δ c_det : ℝ) (vu vo : ℝ × ℝ),
      0 < μ → μ ≤ β_u → β_u ≤ 1 - μ → μ ≤ β_o → β_o ≤ 1 - μ →
      0 < δ → 0 < c_det → c_det ≤ |vo.1 * vu.2 - vo.2 * vu.1| →
      let a_u := projXY (plCurve P (m_u : ℝ))
      let d_u := projXY (plCurve P ((m_u + 1 : ℤ) : ℝ)) - a_u
      let a_o := projXY (plCurve P (m_o : ℝ))
      let d_o := projXY (plCurve P ((m_o + 1 : ℤ) : ℝ)) - a_o
      let e_u := (1 / δ) • d_u - vu
      let e_o := (1 / δ) • d_o - vo
      let r_base := (1 / δ) • ((a_o + β_o • d_o) - (a_u + β_u • d_u))
      ‖e_u‖ ≤ 1 / 2 →
      ‖e_o‖ ≤ 1 / 2 →
      4 * (‖vo‖ + ‖vu‖ + 1) * (‖e_u‖ + ‖e_o‖) ≤ c_det →
      8 * (‖vo‖ + ‖vu‖ + 1) * ‖r_base‖ ≤ μ * c_det →
      ∃ s_u s_o : ℝ,
        μ / 2 ≤ s_u ∧ s_u ≤ 1 - μ / 2 ∧
        μ / 2 ≤ s_o ∧ s_o ≤ 1 - μ / 2 ∧
        projXY (plCurve P ((m_u : ℝ) + s_u)) = projXY (plCurve P ((m_o : ℝ) + s_o)) ∧
        let vo_pl := deriv (projXY ∘ plCurve P) ((m_o : ℝ) + s_o)
        let vu_pl := deriv (projXY ∘ plCurve P) ((m_u : ℝ) + s_u)
        0 < (vo_pl.1 * vu_pl.2 - vo_pl.2 * vu_pl.1) * (vo.1 * vu.2 - vo.2 * vu.1)) :=
by
  let L : ℕ := P.length
  have hL_pos : 0 < L := by omega
  have hL_ne : P.length ≠ 0 := by omega
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_rne : (L : ℝ) ≠ 0 := ne_of_gt hL_rpos
  have hL_zpos : (0 : ℤ) < (L : ℤ) := by omega
  let Γ : ℝ → ℝ × ℝ := projXY ∘ plCurve P
  have hGetEq : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length), i = j →
      P[i]'hi = P[j]'hj := by
    intro i j hi hj hij
    subst hij
    rfl
  have hProjAdd : ∀ p q : R3, projXY (p + q) = projXY p + projXY q := by
    intro p q
    ext <;> simp [projXY]
  have hProjSmul : ∀ (c : ℝ) (p : R3), projXY (c • p) = c • projXY p := by
    intro c p
    ext <;> simp [projXY]
  let plRed : ℝ → R3 := fun s =>
    let k : ℕ := (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    (1 - α) • P[k % L]'(Nat.mod_lt _ hL_pos) +
      α • P[(k + 1) % L]'(Nat.mod_lt _ hL_pos)
  have hCurve_eq : ∀ t : ℝ,
      plCurve P t = plRed (t - (L : ℝ) * (Int.floor (t / (L : ℝ)) : ℝ)) := by
    intro t
    unfold plCurve
    split_ifs with h
    · exact absurd h hL_ne
    · rfl
  have hPer : ∀ (t : ℝ) (q : ℤ), plCurve P (t + (L : ℝ) * (q : ℝ)) = plCurve P t := by
    intro t q
    rw [hCurve_eq, hCurve_eq]
    apply congrArg plRed
    have hdiv : (t + (L : ℝ) * (q : ℝ)) / (L : ℝ) = t / (L : ℝ) + (q : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ (q : ℝ) hL_rne]
    rw [hdiv, Int.floor_add_intCast]
    push_cast
    ring
  have hBaseHalfOpen : ∀ (i : ℕ) (hi : i < L) (α : ℝ), 0 ≤ α → α < 1 →
      plCurve P ((i : ℝ) + α) =
        (1 - α) • P[i]'hi + α • P[(i + 1) % L]'(Nat.mod_lt _ hL_pos) := by
    intro i hi α hα0 hα1
    set t : ℝ := (i : ℝ) + α
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hi1_le : (i : ℝ) + 1 ≤ (L : ℝ) := by
      have h_nat : i + 1 ≤ L := by omega
      exact_mod_cast h_nat
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have htL : t < (L : ℝ) := by dsimp [t]; linarith
    have hdiv0 : 0 ≤ t / (L : ℝ) := div_nonneg ht0 (le_of_lt hL_rpos)
    have hdiv1 : t / (L : ℝ) < 1 := (div_lt_one hL_rpos).mpr htL
    have hfl_div : Int.floor (t / (L : ℝ)) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hdiv0, by simpa using hdiv1⟩
    have ht_red : t - (L : ℝ) * (Int.floor (t / (L : ℝ)) : ℝ) = t := by
      rw [hfl_div]
      simp
    rw [hCurve_eq t, ht_red]
    dsimp [plRed]
    have hfl_α : Int.floor α = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hα0, by simpa using hα1⟩
    have hfl_t : Int.floor t = (i : ℤ) := by
      dsimp [t]
      rw [Int.floor_natCast_add, hfl_α, add_zero]
    have hk_eq : (Int.floor t).toNat = i := by
      rw [hfl_t, Int.toNat_natCast]
    have hα_eq : t - ((Int.floor t).toNat : ℝ) = α := by
      rw [hk_eq]
      dsimp [t]
      ring
    have hget_i : P[(Int.floor t).toNat % L]'(Nat.mod_lt _ hL_pos) = P[i]'hi := by
      apply hGetEq
      rw [hk_eq, Nat.mod_eq_of_lt hi]
    have hget_i1 : P[((Int.floor t).toNat + 1) % L]'(Nat.mod_lt _ hL_pos) =
        P[(i + 1) % L]'(Nat.mod_lt _ hL_pos) := by
      apply hGetEq
      rw [hk_eq]
    rw [hα_eq, hget_i, hget_i1]
  have hBaseVert : ∀ (i : ℕ) (hi : i < L), plCurve P (i : ℝ) = P[i]'hi := by
    intro i hi
    simpa using hBaseHalfOpen i hi 0 (le_refl 0) zero_lt_one
  have hBaseRight : ∀ (i : ℕ) (hi : i < L),
      plCurve P ((i : ℝ) + 1) = P[(i + 1) % L]'(Nat.mod_lt _ hL_pos) := by
    intro i hi
    by_cases h1 : i + 1 < L
    · have hcast : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, hBaseVert (i + 1) h1]
      exact hGetEq h1 (Nat.mod_lt _ hL_pos) (Nat.mod_eq_of_lt h1).symm
    · have heq : i + 1 = L := by omega
      have hcast : (i : ℝ) + 1 = (0 : ℝ) + (L : ℝ) * ((1 : ℤ) : ℝ) := by
        have hL_eq : ((i + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast heq
        push_cast at hL_eq ⊢
        linarith
      rw [hcast, hPer 0 1]
      have h0 : plCurve P (0 : ℝ) = P[0]'hL_pos := by
        simpa using hBaseVert 0 hL_pos
      rw [h0]
      apply hGetEq hL_pos (Nat.mod_lt _ hL_pos)
      rw [heq, Nat.mod_self]
  have hSegR3 : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α ≤ 1 →
      plCurve P ((m : ℝ) + α) =
        (1 - α) • plCurve P (m : ℝ) + α • plCurve P ((m + 1 : ℤ) : ℝ) := by
    intro m α hα0 hα1
    let q : ℤ := m / (L : ℤ)
    let r : ℤ := m % (L : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hL_zpos)
    have hrL : r < (L : ℤ) := Int.emod_lt_of_pos m hL_zpos
    let i : ℕ := r.toNat
    have hir : (i : ℤ) = r := Int.toNat_of_nonneg hr0
    have hi : i < L := by omega
    have hm_div : (L : ℤ) * q + (i : ℤ) = m := by
      rw [hir]
      exact Int.mul_ediv_add_emod m (L : ℤ)
    have hm_real : (m : ℝ) = (i : ℝ) + (L : ℝ) * (q : ℝ) := by
      have hc : (((L : ℤ) * q + (i : ℤ) : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_div
      push_cast at hc
      linarith
    have h_lhs : plCurve P ((m : ℝ) + α) = plCurve P ((i : ℝ) + α) := by
      have heq : (m : ℝ) + α = ((i : ℝ) + α) + (L : ℝ) * (q : ℝ) := by linarith
      rw [heq]
      exact hPer ((i : ℝ) + α) q
    have h_v0 : plCurve P (m : ℝ) = P[i]'hi := by
      rw [hm_real, hPer (i : ℝ) q, hBaseVert i hi]
    have h_v1 : plCurve P ((m + 1 : ℤ) : ℝ) = P[(i + 1) % L]'(Nat.mod_lt _ hL_pos) := by
      have heq : ((m + 1 : ℤ) : ℝ) = ((i : ℝ) + 1) + (L : ℝ) * (q : ℝ) := by
        push_cast
        linarith
      rw [heq, hPer ((i : ℝ) + 1) q, hBaseRight i hi]
    rw [h_lhs, h_v0, h_v1]
    rcases lt_or_eq_of_le hα1 with hlt | rfl
    · exact hBaseHalfOpen i hi α hα0 hlt
    · rw [hBaseRight i hi]
      simp
  have hSegXY : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α ≤ 1 →
      Γ ((m : ℝ) + α) = Γ (m : ℝ) + α • (Γ ((m + 1 : ℤ) : ℝ) - Γ (m : ℝ)) := by
    intro m α hα0 hα1
    dsimp [Γ]
    rw [hSegR3 m α hα0 hα1, hProjAdd, hProjSmul, hProjSmul]
    ext <;> simp <;> ring
  have hSegDerivXY : ∀ (m : ℤ) (s : ℝ), 0 < s → s < 1 →
      deriv Γ ((m : ℝ) + s) = Γ ((m + 1 : ℤ) : ℝ) - Γ (m : ℝ) := by
    intro m s hs0 hs1
    let x₀ : ℝ := (m : ℝ) + s
    let a : ℝ × ℝ := Γ (m : ℝ)
    let d : ℝ × ℝ := Γ ((m + 1 : ℤ) : ℝ) - Γ (m : ℝ)
    let φ : ℝ → ℝ × ℝ := fun x => a + (id x - (m : ℝ)) • d
    have hU : Set.Ioo (m : ℝ) ((m : ℝ) + 1) ∈ nhds x₀ :=
      Ioo_mem_nhds (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith)
    have hEv : Γ =ᶠ[nhds x₀] φ := by
      apply Filter.eventuallyEq_of_mem hU
      intro x hx
      have hα0 : 0 ≤ x - (m : ℝ) := by linarith [hx.1]
      have hα1 : x - (m : ℝ) ≤ 1 := by linarith [hx.2]
      have hx_eq : x = (m : ℝ) + (x - (m : ℝ)) := by ring
      calc Γ x
          = Γ ((m : ℝ) + (x - (m : ℝ))) := congrArg Γ hx_eq
        _ = a + (x - (m : ℝ)) • d := hSegXY m (x - (m : ℝ)) hα0 hα1
        _ = φ x := rfl
    have hφ_hd1 : HasDerivAt φ ((1 : ℝ) • d) x₀ :=
      (((hasDerivAt_id x₀).sub_const (m : ℝ)).smul_const d).const_add a
    have hφ_hd : HasDerivAt φ d x₀ := by
      simpa only [one_smul] using hφ_hd1
    calc deriv Γ ((m : ℝ) + s)
        = deriv φ x₀ := hEv.deriv_eq
      _ = d := hφ_hd.deriv
  let g : (ℝ × ℝ) → ℝ → ℝ := fun ξ s => ξ.1 * (Γ s).1 + ξ.2 * (Γ s).2
  have hScalarSeg : ∀ (ξ : ℝ × ℝ) (m : ℤ) (α : ℝ), 0 ≤ α → α ≤ 1 →
      g ξ ((m : ℝ) + α) = g ξ (m : ℝ) + α * (g ξ ((m + 1 : ℤ) : ℝ) - g ξ (m : ℝ)) := by
    intro ξ m α hα0 hα1
    dsimp [g]
    rw [hSegXY m α hα0 hα1]
    simp
    ring
  have hFloorLt : ∀ (x : ℝ) (z : ℤ), x < (z : ℝ) → Int.floor x < z := by
    intro x z hxz
    by_contra hge
    have hle : z ≤ Int.floor x := not_lt.mp hge
    have hzx : (z : ℝ) ≤ x := Int.le_floor.mp hle
    linarith
  have hScalarMono : ∀ (ξ : ℝ × ℝ) (a b : ℤ),
      (∀ m : ℤ, a ≤ m → m < b → 0 < g ξ ((m + 1 : ℤ) : ℝ) - g ξ (m : ℝ)) →
      StrictMonoOn (g ξ) (Set.Icc (a : ℝ) (b : ℝ)) := by
    intro ξ a b hStep
    have hIntNat : ∀ (k : ℕ) (m : ℤ), a ≤ m → m + (k : ℤ) ≤ b →
        g ξ (m : ℝ) ≤ g ξ ((m + (k : ℤ) : ℤ) : ℝ) := by
      intro k
      induction k with
      | zero =>
          intro m _ _
          simp
      | succ d ih =>
          intro m hm_lo hm_hi
          have hd_hi : m + (d : ℤ) ≤ b := by omega
          have hd_lo : a ≤ m + (d : ℤ) := by omega
          have hd_lt : m + (d : ℤ) < b := by omega
          have h1 := ih m hm_lo hd_hi
          have h2 := hStep (m + (d : ℤ)) hd_lo hd_lt
          have hidx : (m + ((d + 1 : ℕ) : ℤ) : ℤ) = (m + (d : ℤ) + 1 : ℤ) := by omega
          rw [hidx]
          linarith
    have hIntLe : ∀ m₁ m₂ : ℤ, a ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ b →
        g ξ (m₁ : ℝ) ≤ g ξ (m₂ : ℝ) := by
      intro m₁ m₂ hm₁ h12 hm₂
      let k : ℕ := (m₂ - m₁).toNat
      have hk : (k : ℤ) = m₂ - m₁ := Int.toNat_of_nonneg (by omega)
      have hsum : (m₁ + (k : ℤ) : ℤ) = m₂ := by omega
      have h := hIntNat k m₁ hm₁ (by omega)
      rwa [hsum] at h
    intro s hs t ht hst
    let m_s : ℤ := Int.floor s
    let α_s : ℝ := s - (m_s : ℝ)
    have hm_s_lo : a ≤ m_s := Int.le_floor.mpr hs.1
    have hs_lt_b : s < (b : ℝ) := lt_of_lt_of_le hst ht.2
    have hm_s_hi : m_s < b := hFloorLt s b hs_lt_b
    have hα_s0 : 0 ≤ α_s := by dsimp [α_s]; linarith [Int.floor_le s]
    have hα_s1 : α_s < 1 := by dsimp [α_s]; linarith [Int.lt_floor_add_one s]
    have hs_eq : (m_s : ℝ) + α_s = s := by dsimp [α_s]; ring
    have hΔs : 0 < g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ (m_s : ℝ) := hStep m_s hm_s_lo hm_s_hi
    have hgs : g ξ s = g ξ (m_s : ℝ) + α_s * (g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ (m_s : ℝ)) := by
      rw [← hs_eq]
      exact hScalarSeg ξ m_s α_s hα_s0 (le_of_lt hα_s1)
    rcases le_or_gt t ((m_s + 1 : ℤ) : ℝ) with ht_le | ht_gt
    · let α_t : ℝ := t - (m_s : ℝ)
      have hm_s1_cast : ((m_s + 1 : ℤ) : ℝ) = (m_s : ℝ) + 1 := by push_cast; ring
      have hα_t0 : 0 ≤ α_t := by dsimp [α_t]; linarith [Int.floor_le s]
      have hα_t1 : α_t ≤ 1 := by dsimp [α_t]; linarith [ht_le, hm_s1_cast]
      have hα_lt : α_s < α_t := by dsimp [α_s, α_t]; linarith
      have ht_eq : (m_s : ℝ) + α_t = t := by dsimp [α_t]; ring
      have hgt : g ξ t = g ξ (m_s : ℝ) + α_t * (g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ (m_s : ℝ)) := by
        rw [← ht_eq]
        exact hScalarSeg ξ m_s α_t hα_t0 hα_t1
      have hdiff_pos : 0 < (α_t - α_s) * (g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ (m_s : ℝ)) :=
        mul_pos (by linarith) hΔs
      have hsub : g ξ t - g ξ s = (α_t - α_s) * (g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ (m_s : ℝ)) := by
        rw [hgt, hgs]; ring
      linarith
    · have h1mα_pos : 0 < (1 - α_s) * (g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ (m_s : ℝ)) :=
        mul_pos (by linarith) hΔs
      have hgs_lt : g ξ s < g ξ ((m_s + 1 : ℤ) : ℝ) := by
        have hsub : g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ s =
            (1 - α_s) * (g ξ ((m_s + 1 : ℤ) : ℝ) - g ξ (m_s : ℝ)) := by
          rw [hgs]; ring
        linarith
      rcases eq_or_lt_of_le ht.2 with ht_eq_b | ht_lt_b
      · have hle_b : g ξ ((m_s + 1 : ℤ) : ℝ) ≤ g ξ (b : ℝ) :=
          hIntLe (m_s + 1) b (by omega) (by omega) (le_refl b)
        rw [ht_eq_b]
        linarith
      · let m_t : ℤ := Int.floor t
        let α_t : ℝ := t - (m_t : ℝ)
        have hm_st : m_s + 1 ≤ m_t := Int.le_floor.mpr (le_of_lt ht_gt)
        have hm_t_hi : m_t < b := hFloorLt t b ht_lt_b
        have hmid : g ξ ((m_s + 1 : ℤ) : ℝ) ≤ g ξ (m_t : ℝ) :=
          hIntLe (m_s + 1) m_t (by omega) hm_st (by omega)
        have hα_t0 : 0 ≤ α_t := by dsimp [α_t]; linarith [Int.floor_le t]
        have hα_t1 : α_t < 1 := by dsimp [α_t]; linarith [Int.lt_floor_add_one t]
        have ht_eq : (m_t : ℝ) + α_t = t := by dsimp [α_t]; ring
        have hΔt : 0 < g ξ ((m_t + 1 : ℤ) : ℝ) - g ξ (m_t : ℝ) :=
          hStep m_t (by omega) hm_t_hi
        have hgt : g ξ t = g ξ (m_t : ℝ) + α_t * (g ξ ((m_t + 1 : ℤ) : ℝ) - g ξ (m_t : ℝ)) := by
          rw [← ht_eq]
          exact hScalarSeg ξ m_t α_t hα_t0 (le_of_lt hα_t1)
        have hnonneg : 0 ≤ α_t * (g ξ ((m_t + 1 : ℤ) : ℝ) - g ξ (m_t : ℝ)) :=
          mul_nonneg hα_t0 (le_of_lt hΔt)
        linarith
  have hConeChord : ∀ (c₁ c₂ : ℝ × ℝ) (a b : ℤ),
      (∀ m : ℤ, a ≤ m → m < b →
        let Δ := Γ ((m + 1 : ℤ) : ℝ) - Γ (m : ℝ)
        2 * |c₂.1 * Δ.1 + c₂.2 * Δ.2| < c₁.1 * Δ.1 + c₁.2 * Δ.2) →
      ∀ x₁ ∈ Set.Icc (a : ℝ) (b : ℝ), ∀ x₂ ∈ Set.Icc (a : ℝ) (b : ℝ), x₁ ≠ x₂ →
        let W := Γ x₂ - Γ x₁
        2 * |c₂.1 * W.1 + c₂.2 * W.2| < |c₁.1 * W.1 + c₁.2 * W.2| := by
    intro c₁ c₂ a b hCone
    let ξ_pos : ℝ × ℝ := (c₁.1 + 2 * c₂.1, c₁.2 + 2 * c₂.2)
    let ξ_neg : ℝ × ℝ := (c₁.1 - 2 * c₂.1, c₁.2 - 2 * c₂.2)
    have hMono_pos : StrictMonoOn (g ξ_pos) (Set.Icc (a : ℝ) (b : ℝ)) := by
      apply hScalarMono ξ_pos a b
      intro m hm_lo hm_hi
      have hc := hCone m hm_lo hm_hi
      dsimp only at hc
      set Δ := Γ ((m + 1 : ℤ) : ℝ) - Γ (m : ℝ)
      have habs := neg_le_abs (c₂.1 * Δ.1 + c₂.2 * Δ.2)
      have hexp : g ξ_pos ((m + 1 : ℤ) : ℝ) - g ξ_pos (m : ℝ) =
          (c₁.1 * Δ.1 + c₁.2 * Δ.2) + 2 * (c₂.1 * Δ.1 + c₂.2 * Δ.2) := by
        dsimp [g, ξ_pos, Δ]
        simp
        ring
      linarith
    have hMono_neg : StrictMonoOn (g ξ_neg) (Set.Icc (a : ℝ) (b : ℝ)) := by
      apply hScalarMono ξ_neg a b
      intro m hm_lo hm_hi
      have hc := hCone m hm_lo hm_hi
      dsimp only at hc
      set Δ := Γ ((m + 1 : ℤ) : ℝ) - Γ (m : ℝ)
      have habs := le_abs_self (c₂.1 * Δ.1 + c₂.2 * Δ.2)
      have hexp : g ξ_neg ((m + 1 : ℤ) : ℝ) - g ξ_neg (m : ℝ) =
          (c₁.1 * Δ.1 + c₁.2 * Δ.2) - 2 * (c₂.1 * Δ.1 + c₂.2 * Δ.2) := by
        dsimp [g, ξ_neg, Δ]
        simp
        ring
      linarith
    have hLt : ∀ y₁ ∈ Set.Icc (a : ℝ) (b : ℝ), ∀ y₂ ∈ Set.Icc (a : ℝ) (b : ℝ), y₁ < y₂ →
        let W := Γ y₂ - Γ y₁
        2 * |c₂.1 * W.1 + c₂.2 * W.2| < |c₁.1 * W.1 + c₁.2 * W.2| := by
      intro y₁ hy₁ y₂ hy₂ hlt
      dsimp only
      set W := Γ y₂ - Γ y₁
      have hp : g ξ_pos y₁ < g ξ_pos y₂ := hMono_pos hy₁ hy₂ hlt
      have hn : g ξ_neg y₁ < g ξ_neg y₂ := hMono_neg hy₁ hy₂ hlt
      have hp_eq : g ξ_pos y₂ - g ξ_pos y₁ =
          (c₁.1 * W.1 + c₁.2 * W.2) + 2 * (c₂.1 * W.1 + c₂.2 * W.2) := by
        dsimp [g, ξ_pos, W]
        ring
      have hn_eq : g ξ_neg y₂ - g ξ_neg y₁ =
          (c₁.1 * W.1 + c₁.2 * W.2) - 2 * (c₂.1 * W.1 + c₂.2 * W.2) := by
        dsimp [g, ξ_neg, W]
        ring
      have h2abs : 2 * |c₂.1 * W.1 + c₂.2 * W.2| < c₁.1 * W.1 + c₁.2 * W.2 := by
        have h_abs : |2 * (c₂.1 * W.1 + c₂.2 * W.2)| < c₁.1 * W.1 + c₁.2 * W.2 :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        simpa [abs_mul] using h_abs
      exact lt_of_lt_of_le h2abs (le_abs_self _)
    intro x₁ hx₁ x₂ hx₂ hne
    dsimp only
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hLt x₁ hx₁ x₂ hx₂ hlt
    · have hrev := hLt x₂ hx₂ x₁ hx₁ hgt
      dsimp only at hrev
      have hneg₂ : c₂.1 * (Γ x₁ - Γ x₂).1 + c₂.2 * (Γ x₁ - Γ x₂).2 =
          -(c₂.1 * (Γ x₂ - Γ x₁).1 + c₂.2 * (Γ x₂ - Γ x₁).2) := by
        simp; ring
      have hneg₁ : c₁.1 * (Γ x₁ - Γ x₂).1 + c₁.2 * (Γ x₁ - Γ x₂).2 =
          -(c₁.1 * (Γ x₂ - Γ x₁).1 + c₁.2 * (Γ x₂ - Γ x₁).2) := by
        simp; ring
      rw [hneg₂, abs_neg, hneg₁, abs_neg] at hrev
      exact hrev
  have hDetSup : ∀ u v : ℝ × ℝ, |u.1 * v.2 - u.2 * v.1| ≤ 2 * ‖u‖ * ‖v‖ := by
    intro u v
    have hu1 : |u.1| ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_left |u.1| |u.2|
    have hu2 : |u.2| ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_right |u.1| |u.2|
    have hv1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left |v.1| |v.2|
    have hv2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right |v.1| |v.2|
    have h1 : |u.1 * v.2| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]; exact mul_le_mul hu1 hv2 (abs_nonneg _) (norm_nonneg _)
    have h2 : |u.2 * v.1| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]; exact mul_le_mul hu2 hv1 (abs_nonneg _) (norm_nonneg _)
    have h3 : |u.1 * v.2 - u.2 * v.1| ≤ |u.1 * v.2| + |u.2 * v.1| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (u.1 * v.2) (-(u.2 * v.1))
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro ξ a b hDir
    have hMono : StrictMonoOn (g ξ) (Set.Icc (a : ℝ) (b : ℝ)) := by
      apply hScalarMono ξ a b
      intro m hm_lo hm_hi
      have hd := hDir m hm_lo hm_hi
      have hexp : g ξ ((m + 1 : ℤ) : ℝ) - g ξ (m : ℝ) =
          ξ.1 * ((projXY (plCurve P ((m + 1 : ℤ) : ℝ))).1 - (projXY (plCurve P (m : ℝ))).1) +
          ξ.2 * ((projXY (plCurve P ((m + 1 : ℤ) : ℝ))).2 - (projXY (plCurve P (m : ℝ))).2) := by
        dsimp [g, Γ]
        ring
      linarith
    intro s hs t ht hEq
    have hEq' : Γ s = Γ t := hEq
    have hgEq : g ξ s = g ξ t := by
      dsimp [g]
      rw [hEq']
    exact hMono.injOn hs ht hgEq
  · intro vu vo a_u b_u a_o b_o D_det _hD_ne hCone_u hCone_o s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ hEq₁ hEq₂
    let cu : ℝ × ℝ := (vo.2 / D_det, -vo.1 / D_det)
    let co : ℝ × ℝ := (-vu.2 / D_det, vu.1 / D_det)
    have hCone_u' : ∀ m : ℤ, a_u ≤ m → m < b_u →
        let Δ := Γ ((m + 1 : ℤ) : ℝ) - Γ (m : ℝ)
        2 * |co.1 * Δ.1 + co.2 * Δ.2| < cu.1 * Δ.1 + cu.2 * Δ.2 := by
      intro m hm_lo hm_hi
      dsimp only
      have h := hCone_u m hm_lo hm_hi
      dsimp only at h
      set Δ := projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))
      have hco_eq : co.1 * Δ.1 + co.2 * Δ.2 = (-vu.2 * Δ.1 + vu.1 * Δ.2) / D_det := by
        dsimp [co]; ring
      have hcu_eq : cu.1 * Δ.1 + cu.2 * Δ.2 = (vo.2 * Δ.1 - vo.1 * Δ.2) / D_det := by
        dsimp [cu]; ring
      change 2 * |co.1 * Δ.1 + co.2 * Δ.2| < cu.1 * Δ.1 + cu.2 * Δ.2
      rw [hco_eq, hcu_eq]
      exact h
    have hCone_o' : ∀ m' : ℤ, a_o ≤ m' → m' < b_o →
        let Δ' := Γ ((m' + 1 : ℤ) : ℝ) - Γ (m' : ℝ)
        2 * |cu.1 * Δ'.1 + cu.2 * Δ'.2| < co.1 * Δ'.1 + co.2 * Δ'.2 := by
      intro m' hm'_lo hm'_hi
      dsimp only
      have h := hCone_o m' hm'_lo hm'_hi
      dsimp only at h
      set Δ' := projXY (plCurve P ((m' + 1 : ℤ) : ℝ)) - projXY (plCurve P (m' : ℝ))
      have hcu_eq : cu.1 * Δ'.1 + cu.2 * Δ'.2 = (vo.2 * Δ'.1 - vo.1 * Δ'.2) / D_det := by
        dsimp [cu]; ring
      have hco_eq : co.1 * Δ'.1 + co.2 * Δ'.2 = (-vu.2 * Δ'.1 + vu.1 * Δ'.2) / D_det := by
        dsimp [co]; ring
      change 2 * |cu.1 * Δ'.1 + cu.2 * Δ'.2| < co.1 * Δ'.1 + co.2 * Δ'.2
      rw [hcu_eq, hco_eq]
      exact h
    let W : ℝ × ℝ := Γ s₂ - Γ s₁
    have hW_t : Γ t₂ - Γ t₁ = W := by
      dsimp [W, Γ]
      rw [hEq₁, hEq₂]
    have hs_eq : s₁ = s₂ := by
      by_contra hs_ne
      have hu := hConeChord cu co a_u b_u hCone_u' s₁ hs₁ s₂ hs₂ hs_ne
      dsimp only at hu
      change 2 * |co.1 * W.1 + co.2 * W.2| < |cu.1 * W.1 + cu.2 * W.2| at hu
      by_cases ht_eq : t₁ = t₂
      · have hW0 : W = 0 := by
          rw [← hW_t, ht_eq, sub_self]
        rw [hW0] at hu
        simp at hu
      · have ho := hConeChord co cu a_o b_o hCone_o' t₁ ht₁ t₂ ht₂ ht_eq
        dsimp only at ho
        rw [hW_t] at ho
        have hnonneg_u : 0 ≤ |cu.1 * W.1 + cu.2 * W.2| := abs_nonneg _
        have hnonneg_o : 0 ≤ |co.1 * W.1 + co.2 * W.2| := abs_nonneg _
        linarith
    have ht_eq : t₁ = t₂ := by
      by_contra ht_ne
      have ho := hConeChord co cu a_o b_o hCone_o' t₁ ht₁ t₂ ht₂ ht_ne
      dsimp only at ho
      have hWt0 : Γ t₂ - Γ t₁ = 0 := by
        rw [hW_t]
        dsimp [W]
        rw [hs_eq, sub_self]
      rw [hWt0] at ho
      simp at ho
    exact ⟨hs_eq, ht_eq⟩
  · intro m_u m_o β_u β_o μ δ c_det vu vo
      hμ_pos hβu_lo hβu_hi hβo_lo hβo_hi hδ_pos hcdet_pos hcdet_le
      a_u d_u a_o d_o e_u e_o r_base
      heu_half heo_half h4_err h8_res
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    let vhu : ℝ × ℝ := (1 / δ) • d_u
    let vho : ℝ × ℝ := (1 / δ) • d_o
    have hvhu_eq : vhu = vu + e_u := by dsimp [vhu, e_u]; abel
    have hvho_eq : vho = vo + e_o := by dsimp [vho, e_o]; abel
    let D0 : ℝ := vo.1 * vu.2 - vo.2 * vu.1
    let Dhat : ℝ := vho.1 * vhu.2 - vho.2 * vhu.1
    have hD_diff_eq : Dhat - D0 =
        (vo.1 * e_u.2 - vo.2 * e_u.1) +
        (e_o.1 * vu.2 - e_o.2 * vu.1) +
        (e_o.1 * e_u.2 - e_o.2 * e_u.1) := by
      dsimp [Dhat, D0]
      rw [hvhu_eq, hvho_eq]
      simp
      ring
    have hD_diff_tri : |Dhat - D0| ≤
        2 * ‖vo‖ * ‖e_u‖ + 2 * ‖e_o‖ * ‖vu‖ + 2 * ‖e_o‖ * ‖e_u‖ := by
      rw [hD_diff_eq]
      have ht1 := abs_add_le
        ((vo.1 * e_u.2 - vo.2 * e_u.1) + (e_o.1 * vu.2 - e_o.2 * vu.1))
        (e_o.1 * e_u.2 - e_o.2 * e_u.1)
      have ht2 := abs_add_le
        (vo.1 * e_u.2 - vo.2 * e_u.1)
        (e_o.1 * vu.2 - e_o.2 * vu.1)
      have hb1 := hDetSup vo e_u
      have hb2 := hDetSup e_o vu
      have hb3 := hDetSup e_o e_u
      linarith
    have hD_diff_le : |Dhat - D0| ≤ c_det / 2 := by
      have h_quad_id :
          2 * (‖vo‖ + ‖vu‖ + 1) * (‖e_u‖ + ‖e_o‖) -
            (2 * ‖vo‖ * ‖e_u‖ + 2 * ‖e_o‖ * ‖vu‖ + 2 * ‖e_o‖ * ‖e_u‖) =
          2 * (‖vo‖ * ‖e_o‖) + 2 * (‖vu‖ * ‖e_u‖) + 2 * ‖e_u‖ +
            2 * (‖e_o‖ * (1 - ‖e_u‖)) := by
        ring
      have hp1 : 0 ≤ ‖vo‖ * ‖e_o‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hp2 : 0 ≤ ‖vu‖ * ‖e_u‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hp3 : 0 ≤ ‖e_u‖ := norm_nonneg _
      have hp4 : 0 ≤ ‖e_o‖ * (1 - ‖e_u‖) :=
        mul_nonneg (norm_nonneg _) (by linarith)
      linarith
    have hDhat_lb : c_det / 2 ≤ |Dhat| := by
      have hsum : D0 = (D0 - Dhat) + Dhat := by ring
      have htri : |D0| ≤ |Dhat - D0| + |Dhat| := by
        calc |D0|
            = |(D0 - Dhat) + Dhat| := congrArg abs hsum
          _ ≤ |D0 - Dhat| + |Dhat| := abs_add_le _ _
          _ = |Dhat - D0| + |Dhat| := by rw [abs_sub_comm]
      have hD0_ge : c_det ≤ |D0| := hcdet_le
      linarith
    have hDhat_pos : 0 < |Dhat| := by linarith
    have hDhat_ne : Dhat ≠ 0 := abs_pos.mp hDhat_pos
    have hProd_pos : 0 < Dhat * D0 := by
      have hD0_pos_abs : 0 < |D0| := lt_of_lt_of_le hcdet_pos hcdet_le
      have hD0_ne : D0 ≠ 0 := abs_pos.mp hD0_pos_abs
      have hdiff_D0 : |Dhat - D0| ≤ |D0| / 2 := by linarith [hcdet_le]
      rcases lt_or_gt_of_ne hD0_ne with hD0_neg | hD0_pos
      · have habs : |D0| = -D0 := abs_of_neg hD0_neg
        rw [habs] at hdiff_D0
        have hub : Dhat - D0 ≤ (-D0) / 2 := (abs_le.mp hdiff_D0).2
        have hDhat_neg : Dhat < 0 := by linarith
        exact mul_pos_of_neg_of_neg hDhat_neg hD0_neg
      · have habs : |D0| = D0 := abs_of_pos hD0_pos
        rw [habs] at hdiff_D0
        have hlb : -(D0 / 2) ≤ Dhat - D0 := (abs_le.mp hdiff_D0).1
        have hDhat_pos' : 0 < Dhat := by linarith
        exact mul_pos hDhat_pos' hD0_pos
    let δs_u : ℝ := (vho.1 * r_base.2 - vho.2 * r_base.1) / Dhat
    let δs_o : ℝ := (vhu.1 * r_base.2 - vhu.2 * r_base.1) / Dhat
    let s_u : ℝ := β_u + δs_u
    let s_o : ℝ := β_o + δs_o
    have hvho_norm : ‖vho‖ ≤ ‖vo‖ + ‖vu‖ + 1 := by
      have h1 : ‖vho‖ ≤ ‖vo‖ + ‖e_o‖ := by
        rw [hvho_eq]; exact norm_add_le vo e_o
      have h2 : 0 ≤ ‖vu‖ := norm_nonneg vu
      linarith
    have hvhu_norm : ‖vhu‖ ≤ ‖vo‖ + ‖vu‖ + 1 := by
      have h1 : ‖vhu‖ ≤ ‖vu‖ + ‖e_u‖ := by
        rw [hvhu_eq]; exact norm_add_le vu e_u
      have h2 : 0 ≤ ‖vo‖ := norm_nonneg vo
      linarith
    have hδsu_abs : |δs_u| ≤ μ / 2 := by
      dsimp [δs_u]
      rw [abs_div, div_le_iff₀ hDhat_pos]
      have h1 : |vho.1 * r_base.2 - vho.2 * r_base.1| ≤ 2 * ‖vho‖ * ‖r_base‖ :=
        hDetSup vho r_base
      have h2 : 2 * ‖vho‖ * ‖r_base‖ ≤ 2 * (‖vo‖ + ‖vu‖ + 1) * ‖r_base‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg r_base)
      have h3 : (μ / 2) * (c_det / 2) ≤ (μ / 2) * |Dhat| :=
        mul_le_mul_of_nonneg_left hDhat_lb (by linarith)
      linarith
    have hδso_abs : |δs_o| ≤ μ / 2 := by
      dsimp [δs_o]
      rw [abs_div, div_le_iff₀ hDhat_pos]
      have h1 : |vhu.1 * r_base.2 - vhu.2 * r_base.1| ≤ 2 * ‖vhu‖ * ‖r_base‖ :=
        hDetSup vhu r_base
      have h2 : 2 * ‖vhu‖ * ‖r_base‖ ≤ 2 * (‖vo‖ + ‖vu‖ + 1) * ‖r_base‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg r_base)
      have h3 : (μ / 2) * (c_det / 2) ≤ (μ / 2) * |Dhat| :=
        mul_le_mul_of_nonneg_left hDhat_lb (by linarith)
      linarith
    have ⟨hδsu_lo, hδsu_hi⟩ := abs_le.mp hδsu_abs
    have ⟨hδso_lo, hδso_hi⟩ := abs_le.mp hδso_abs
    have hsu_lo : μ / 2 ≤ s_u := by dsimp [s_u]; linarith
    have hsu_hi : s_u ≤ 1 - μ / 2 := by dsimp [s_u]; linarith
    have hso_lo : μ / 2 ≤ s_o := by dsimp [s_o]; linarith
    have hso_hi : s_o ≤ 1 - μ / 2 := by dsimp [s_o]; linarith
    have hsu_pos : 0 < s_u := by linarith
    have hsu_lt1 : s_u < 1 := by linarith
    have hso_pos : 0 < s_o := by linarith
    have hso_lt1 : s_o < 1 := by linarith
    have hdu_scale : d_u = δ • vhu := by
      dsimp [vhu]
      rw [smul_smul, mul_div_cancel₀ (1 : ℝ) hδ_ne, one_smul]
    have hdo_scale : d_o = δ • vho := by
      dsimp [vho]
      rw [smul_smul, mul_div_cancel₀ (1 : ℝ) hδ_ne, one_smul]
    have hr_scale : (a_o + β_o • d_o) - (a_u + β_u • d_u) = δ • r_base := by
      dsimp [r_base]
      rw [smul_smul, mul_div_cancel₀ (1 : ℝ) hδ_ne, one_smul]
    have hcram_vec : δs_u • vhu - δs_o • vho = r_base := by
      ext
      · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
        have h1 : (vho.1 * r_base.2 - vho.2 * r_base.1) * vhu.1 -
            (vhu.1 * r_base.2 - vhu.2 * r_base.1) * vho.1 = r_base.1 * Dhat := by
          dsimp [Dhat]; ring
        calc δs_u * vhu.1 - δs_o * vho.1
            = ((vho.1 * r_base.2 - vho.2 * r_base.1) * vhu.1 -
                (vhu.1 * r_base.2 - vhu.2 * r_base.1) * vho.1) / Dhat := by
              dsimp [δs_u, δs_o]; ring
          _ = (r_base.1 * Dhat) / Dhat := by rw [h1]
          _ = r_base.1 := mul_div_cancel_right₀ r_base.1 hDhat_ne
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
        have h2 : (vho.1 * r_base.2 - vho.2 * r_base.1) * vhu.2 -
            (vhu.1 * r_base.2 - vhu.2 * r_base.1) * vho.2 = r_base.2 * Dhat := by
          dsimp [Dhat]; ring
        calc δs_u * vhu.2 - δs_o * vho.2
            = ((vho.1 * r_base.2 - vho.2 * r_base.1) * vhu.2 -
                (vhu.1 * r_base.2 - vhu.2 * r_base.1) * vho.2) / Dhat := by
              dsimp [δs_u, δs_o]; ring
          _ = (r_base.2 * Dhat) / Dhat := by rw [h2]
          _ = r_base.2 := mul_div_cancel_right₀ r_base.2 hDhat_ne
    have h_diff_d : δs_u • d_u - δs_o • d_o = (a_o + β_o • d_o) - (a_u + β_u • d_u) := by
      have hsc := congrArg (fun w : ℝ × ℝ => δ • w) hcram_vec
      rw [smul_sub, smul_comm δ δs_u vhu, smul_comm δ δs_o vho,
        ← hdu_scale, ← hdo_scale, ← hr_scale] at hsc
      exact hsc
    have h_aff_inter : a_u + s_u • d_u = a_o + s_o • d_o := by
      apply sub_eq_zero.mp
      have hrew : (a_u + s_u • d_u) - (a_o + s_o • d_o) =
          (δs_u • d_u - δs_o • d_o) - ((a_o + β_o • d_o) - (a_u + β_u • d_u)) := by
        dsimp [s_u, s_o]
        rw [add_smul, add_smul]
        abel
      rw [hrew, h_diff_d, sub_self]
    have hxy_inter : projXY (plCurve P ((m_u : ℝ) + s_u)) =
        projXY (plCurve P ((m_o : ℝ) + s_o)) := by
      have hu := hSegXY m_u s_u (le_of_lt hsu_pos) (le_of_lt hsu_lt1)
      have ho := hSegXY m_o s_o (le_of_lt hso_pos) (le_of_lt hso_lt1)
      dsimp [Γ] at hu ho
      change Γ ((m_u : ℝ) + s_u) = Γ ((m_o : ℝ) + s_o)
      dsimp [Γ]
      rw [hu, ho]
      exact h_aff_inter
    have hvo_pl : deriv (projXY ∘ plCurve P) ((m_o : ℝ) + s_o) = d_o :=
      hSegDerivXY m_o s_o hso_pos hso_lt1
    have hvu_pl : deriv (projXY ∘ plCurve P) ((m_u : ℝ) + s_u) = d_u :=
      hSegDerivXY m_u s_u hsu_pos hsu_lt1
    refine ⟨s_u, s_o, hsu_lo, hsu_hi, hso_lo, hso_hi, hxy_inter, ?_⟩
    dsimp only
    rw [hvo_pl, hvu_pl, hdo_scale, hdu_scale]
    have hdet_scale : ((δ • vho).1 * (δ • vhu).2 - (δ • vho).2 * (δ • vhu).1) *
        (vo.1 * vu.2 - vo.2 * vu.1) = δ ^ 2 * (Dhat * D0) := by
      dsimp [Dhat, D0]
      ring
    rw [hdet_scale]
    exact mul_pos (pow_pos hδ_pos 2) hProd_pos


theorem collar_polygon_projects_to_diagram (Ktilde : Knot) (D : PlanarDiagram)
    (hProj : ProjectsDirectlyTo Ktilde D) :
    ∃ R_col : ℕ, 2 ≤ R_col ∧
      ∀ R : ℕ, R_col ≤ R →
        ∃ θ₀ : ℝ, ∀ X : ℕ → R3 × ℝ, IsCollarRingSample Ktilde R θ₀ X →
          ∃ η₁ : ℝ, 0 < η₁ ∧
            ∀ η : ℝ, 0 < η → η ≤ η₁ →
              ProjectsPolygonalTo (plCollarPolygon R X η) D :=
by
  obtain ⟨τ_sm, M_K, M_2, c_xy, δ_θ, ε_cr, c_sep, δ_z, c_det, hSpec⟩ :=
    smooth_diagram_pigeonhole_spec Ktilde D hProj
  rcases hSpec with ⟨hn_pos, hArcBounds, hArcDisj, hArcSurj,
    hMK_pos, hM2_pos, hcxy_pos, hδθ_pos, hεcr_pos, hcsep_pos, hδz_pos, hcdet_pos,
    hε_le_δ, hδθ_scale, hεcr_scale,
    hτsm_mono, hτsm_per, hτsm_gap,
    hLipK, hDf_le, hLipDf, hTay2, hSpeedXY,
    hCrossSm, hFarSep, hPigeon⟩
  let n : ℕ := D.length
  let f : ℝ → ℝ × ℝ := projXY ∘ Ktilde.curve
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  let μ_n : ℝ := 1 / (2 * (2 * (n : ℝ) + 1))
  have hμn_pos : 0 < μ_n := by positivity

  
  have h_projXY_norm : ∀ p : R3, ‖projXY p‖ ≤ ‖p‖ := by
    intro p
    rw [Prod.norm_def]
    exact max_le (by simpa [projXY] using PiLp.norm_apply_le p 0)
                 (by simpa [projXY] using PiLp.norm_apply_le p 1)
  have h_projXY_sub : ∀ p q : R3, projXY p - projXY q = projXY (p - q) := by
    intro p q; ext <;> simp [projXY]
  have h_projZ_sub_abs : ∀ p q : R3, |projZ p - projZ q| ≤ ‖p - q‖ := by
    intro p q
    simpa [projZ] using PiLp.norm_apply_le (p - q) 2
  have h_fst_le : ∀ w : ℝ × ℝ, |w.1| ≤ ‖w‖ := by
    intro w; rw [Prod.norm_def]; exact le_max_left |w.1| |w.2|
  have h_snd_le : ∀ w : ℝ × ℝ, |w.2| ≤ ‖w‖ := by
    intro w; rw [Prod.norm_def]; exact le_max_right |w.1| |w.2|
  have h_dot_abs : ∀ u v : ℝ × ℝ, |u.1 * v.1 + u.2 * v.2| ≤ 2 * ‖u‖ * ‖v‖ := by
    intro u v
    have hu1 : |u.1| ≤ ‖u‖ := h_fst_le u
    have hu2 : |u.2| ≤ ‖u‖ := h_snd_le u
    have hv1 : |v.1| ≤ ‖v‖ := h_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := h_snd_le v
    have h1 : |u.1 * v.1| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]; exact mul_le_mul hu1 hv1 (abs_nonneg _) (norm_nonneg _)
    have h2 : |u.2 * v.2| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]; exact mul_le_mul hu2 hv2 (abs_nonneg _) (norm_nonneg _)
    have h3 : |u.1 * v.1 + u.2 * v.2| ≤ |u.1 * v.1| + |u.2 * v.2| := abs_add_le _ _
    linarith
  have h_det_abs : ∀ u v : ℝ × ℝ, |u.1 * v.2 - u.2 * v.1| ≤ 2 * ‖u‖ * ‖v‖ := by
    intro u v
    have h := h_dot_abs u (v.2, -v.1)
    have hnorm : ‖(v.2, -v.1)‖ = ‖v‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      simp [max_comm]
    rw [hnorm] at h
    simpa [sub_eq_add_neg, mul_neg] using h

  
  let b₁ : ℝ := 2 * Real.pi / ε_cr
  let b₂ : ℝ := 12 * M_K / c_sep
  let b₃ : ℝ := 12 * M_K / δ_z
  let b₄ : ℝ := 16 * M_K * M_2 / (c_xy ^ 2)
  let b₅ : ℝ := 64 * M_K * M_2 / c_det
  let b₆ : ℝ := 4 * (M_K + 4 * M_2)
  let b₇ : ℝ := 32 * (2 * M_K + 1) * (M_K + 4 * M_2) / c_det
  let b₈ : ℝ := 32 * (2 * M_K + 1) * (M_K + 4 * M_2) / (μ_n * c_det)
  have hb₁ : 0 < b₁ := by positivity
  have hb₂ : 0 < b₂ := by positivity
  have hb₃ : 0 < b₃ := by positivity
  have hb₄ : 0 < b₄ := by positivity
  have hb₅ : 0 < b₅ := by positivity
  have hb₆ : 0 < b₆ := by positivity
  have hb₇ : 0 < b₇ := by positivity
  have hb₈ : 0 < b₈ := by positivity
  let B_col : ℝ := 4 + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈
  obtain ⟨R_col, hR_col_gt⟩ := exists_nat_gt B_col
  have h4_lt_Rcol : (4 : ℝ) < (R_col : ℝ) := by linarith
  have hR_col_ge4 : 4 ≤ R_col := by
    have h4 : (4 : ℕ) < R_col := by exact_mod_cast h4_lt_Rcol
    omega
  refine ⟨R_col, by omega, ?_⟩
  intro R hR_ge
  have hR_ge4 : 4 ≤ R := le_trans hR_col_ge4 hR_ge
  have hR_ge1 : 1 ≤ R := by omega
  have hR_gt_B : B_col < (R : ℝ) :=
    lt_of_lt_of_le hR_col_gt (by exact_mod_cast hR_ge)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity

  have hR_b₁ : 2 * Real.pi < (R : ℝ) * ε_cr :=
    (div_lt_iff₀ hεcr_pos).mp (by linarith : b₁ < (R : ℝ))
  have hR_b₂ : 12 * M_K < (R : ℝ) * c_sep :=
    (div_lt_iff₀ hcsep_pos).mp (by linarith : b₂ < (R : ℝ))
  have hR_b₃ : 12 * M_K < (R : ℝ) * δ_z :=
    (div_lt_iff₀ hδz_pos).mp (by linarith : b₃ < (R : ℝ))
  have hR_b₄ : 16 * M_K * M_2 < (R : ℝ) * (c_xy ^ 2) :=
    (div_lt_iff₀ (by positivity)).mp (by linarith : b₄ < (R : ℝ))
  have hR_b₅ : 64 * M_K * M_2 < (R : ℝ) * c_det :=
    (div_lt_iff₀ hcdet_pos).mp (by linarith : b₅ < (R : ℝ))
  have hR_b₆ : 4 * (M_K + 4 * M_2) < (R : ℝ) := by linarith
  have hR_b₇ : 32 * (2 * M_K + 1) * (M_K + 4 * M_2) < (R : ℝ) * c_det :=
    (div_lt_iff₀ hcdet_pos).mp (by linarith : b₇ < (R : ℝ))
  have hR_b₈ : 32 * (2 * M_K + 1) * (M_K + 4 * M_2) < (R : ℝ) * (μ_n * c_det) :=
    (div_lt_iff₀ (mul_pos hμn_pos hcdet_pos)).mp (by linarith : b₈ < (R : ℝ))

  let Δθ : ℝ := Real.pi / (3 * (R : ℝ))
  have hΔθ_pos : 0 < Δθ := by positivity
  have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hΔθ_gt_invR : 1 / (R : ℝ) < Δθ := by
    dsimp [Δθ]
    rw [div_lt_div_iff₀ hR_pos (by positivity)]
    nlinarith
  have hΔθ_lt_2invR : Δθ < 2 / (R : ℝ) := by
    dsimp [Δθ]
    rw [div_lt_div_iff₀ (by positivity) hR_pos]
    nlinarith
  have hΔθ_lt_εcr : Δθ < ε_cr := by
    dsimp [Δθ]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hΔθ_lt_δθ : Δθ < δ_θ := lt_of_lt_of_le hΔθ_lt_εcr hε_le_δ

  obtain ⟨θ₀, hθ₀_pig⟩ := hPigeon R hR_ge1
  refine ⟨θ₀, ?_⟩
  intro X hSample
  let η₁ : ℝ := 1 / (4 * (R : ℝ) ^ 2)
  have hη₁_pos : 0 < η₁ := by positivity
  refine ⟨η₁, hη₁_pos, ?_⟩
  intro η hη_pos hη_le
  let P : List R3 := plCollarPolygon R X η

  have hBevel : CollarBevelSpec Ktilde R θ₀ M_K M_2 P :=
    collar_bevel_polygon_asymptotics Ktilde R θ₀ η M_K M_2 X
      hR_ge4 hη_pos hη_le hMK_pos hM2_pos hLipK hDf_le hTay2 hSample
  rcases hBevel with ⟨hPlen, hPvert, hPseg, hPper,
    hMaj_mono, hMaj_per, hOut_mono, hAng_mono, hAng_per,
    hAng_int, hAng_ub, hAng_maj, hC0_curve, hEdgeTan, hMajAsymp⟩

  have hPlen_ge3 : 3 ≤ P.length := by omega
  obtain ⟨hLocalInj, hConeUniq, hCramer⟩ := pl_curve_local_inj_and_cramer P hPlen_ge3

  
  have hEdgeNe : ∀ k : Fin P.length,
      projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
        projXY (P[k.val]'k.isLt) := by
    intro k h_eq
    have ⟨hv0, hv1⟩ := hPvert k
    obtain ⟨κ, E, hκ_pos, hE_le, hΔ_eq⟩ := hEdgeTan (k.val : ℤ)
    have hΔ_zero : projXY (plCurve P (((k.val : ℤ) + 1 : ℤ) : ℝ)) -
        projXY (plCurve P ((k.val : ℤ) : ℝ)) = 0 := by
      have hkcast : ((k.val : ℤ) : ℝ) = (k.val : ℝ) := Int.cast_natCast k.val
      rw [hv1, hkcast, hv0, h_eq, sub_self]
    rw [hΔ_zero] at hΔ_eq
    let θ_m : ℝ := θ₀ + (collarOuterIdx R (k.val : ℤ) : ℝ) * Δθ
    let ξ : ℝ × ℝ := deriv f θ_m
    have hξ_sq : c_xy ^ 2 ≤ ξ.1 ^ 2 + ξ.2 ^ 2 := hSpeedXY θ_m
    have hξ_norm : ‖ξ‖ ≤ M_K := hDf_le θ_m
    have h_dot_E : |ξ.1 * E.1 + ξ.2 * E.2| ≤ 4 * M_K * M_2 / (R : ℝ) := by
      calc |ξ.1 * E.1 + ξ.2 * E.2|
          ≤ 2 * ‖ξ‖ * ‖E‖ := h_dot_abs ξ E
        _ ≤ 2 * M_K * (2 * M_2 / (R : ℝ)) := by
            gcongr
        _ = 4 * M_K * M_2 / (R : ℝ) := by ring
    have h4MK_lt : 4 * M_K * M_2 / (R : ℝ) < c_xy ^ 2 / 4 := by
      rw [div_lt_iff₀ hR_pos]
      linarith
    have h_sum_zero : ξ + E = 0 := by
      have h1 : κ • (ξ + E) = 0 := hΔ_eq.symm
      exact (smul_eq_zero.mp h1).resolve_left (ne_of_gt hκ_pos)
    have h_dot_zero : ξ.1 * (ξ.1 + E.1) + ξ.2 * (ξ.2 + E.2) = 0 := by
      have hfst : ξ.1 + E.1 = 0 := congrArg Prod.fst h_sum_zero
      have hsnd : ξ.2 + E.2 = 0 := congrArg Prod.snd h_sum_zero
      rw [hfst, hsnd]; ring
    have h_lb : ξ.1 * E.1 + ξ.2 * E.2 ≥ -(4 * M_K * M_2 / (R : ℝ)) :=
      neg_le_of_abs_le h_dot_E
    have h_expand : ξ.1 * (ξ.1 + E.1) + ξ.2 * (ξ.2 + E.2) =
        (ξ.1 ^ 2 + ξ.2 ^ 2) + (ξ.1 * E.1 + ξ.2 * E.2) := by ring
    have hcxy_sq_pos : 0 < c_xy ^ 2 := by positivity
    linarith

  
  let q_sm : ℤ → ℤ := fun k => Int.floor ((τ_sm k - θ₀) / Δθ)
  let β_sm : ℤ → ℝ := fun k => (τ_sm k - θ₀) / Δθ - (q_sm k : ℝ)
  have hτ_decomp : ∀ k : ℤ, τ_sm k = θ₀ + ((q_sm k : ℝ) + β_sm k) * Δθ := by
    intro k
    dsimp [β_sm]
    have hne : Δθ ≠ 0 := ne_of_gt hΔθ_pos
    field_simp
    ring
  have hβ_bounds : ∀ k : ℤ, μ_n ≤ β_sm k ∧ β_sm k ≤ 1 - μ_n := by
    intro k
    have h_fl_le : (q_sm k : ℝ) ≤ (τ_sm k - θ₀) / Δθ := Int.floor_le _
    have h_lt_fl1 : (τ_sm k - θ₀) / Δθ < (q_sm k : ℝ) + 1 := Int.lt_floor_add_one _
    have hβ_nonneg : 0 ≤ β_sm k := by dsimp [β_sm]; linarith
    have hβ_lt1 : β_sm k < 1 := by dsimp [β_sm]; linarith
    have hμΔ_eq : Real.pi / (6 * (2 * (n : ℝ) + 1) * (R : ℝ)) = μ_n * Δθ := by
      dsimp [μ_n, Δθ]
      rw [div_mul_div_comm, one_mul]
      congr 1
      ring
    constructor
    · have hp0 := hθ₀_pig k (q_sm k)
      rw [hμΔ_eq] at hp0
      have hdiff0 : τ_sm k - (θ₀ + (q_sm k : ℝ) * Δθ) = β_sm k * Δθ := by
        rw [hτ_decomp k]; ring
      rw [hdiff0, abs_of_nonneg (mul_nonneg hβ_nonneg (le_of_lt hΔθ_pos))] at hp0
      exact le_of_mul_le_mul_right hp0 hΔθ_pos
    · have hp1 := hθ₀_pig k (q_sm k + 1)
      rw [hμΔ_eq] at hp1
      have hdiff1 : τ_sm k - (θ₀ + ((q_sm k + 1 : ℤ) : ℝ) * Δθ) = -(1 - β_sm k) * Δθ := by
        push_cast
        rw [hτ_decomp k]; ring
      have h1mβ_pos : 0 ≤ (1 - β_sm k) * Δθ := by nlinarith
      have habs1 : |-(1 - β_sm k) * Δθ| = (1 - β_sm k) * Δθ := by
        rw [neg_mul, abs_neg, abs_of_nonneg h1mβ_pos]
      rw [hdiff1, habs1] at hp1
      have hle : μ_n ≤ 1 - β_sm k := le_of_mul_le_mul_right hp1 hΔθ_pos
      linarith

  have hμn_le_half : μ_n ≤ 1 / 2 := by
    have ⟨hlo, hhi⟩ := hβ_bounds 0
    linarith

  
  have hCramer_all : ∀ r : Fin n,
      let c := D[r.val]'r.isLt
      let q_u := q_sm (c.1 : ℤ)
      let q_o := q_sm (crossingOverIn c : ℤ)
      let m_u := collarMajIdx R q_u
      let m_o := collarMajIdx R q_o
      let vu := deriv f (τ_sm (c.1 : ℤ))
      let vo := deriv f (τ_sm (crossingOverIn c : ℤ))
      ∃ p : ℝ × ℝ,
        μ_n / 2 ≤ p.1 ∧ p.1 ≤ 1 - μ_n / 2 ∧
        μ_n / 2 ≤ p.2 ∧ p.2 ≤ 1 - μ_n / 2 ∧
        projXY (plCurve P ((m_u : ℝ) + p.1)) = projXY (plCurve P ((m_o : ℝ) + p.2)) ∧
        let vo_pl := deriv (projXY ∘ plCurve P) ((m_o : ℝ) + p.2)
        let vu_pl := deriv (projXY ∘ plCurve P) ((m_u : ℝ) + p.1)
        0 < (vo_pl.1 * vu_pl.2 - vo_pl.2 * vu_pl.1) * (vo.1 * vu.2 - vo.2 * vu.1) := by
    intro r
    dsimp only
    set c := D[r.val]'r.isLt
    set k_u : ℤ := (c.1 : ℤ)
    set k_o : ℤ := (crossingOverIn c : ℤ)
    set q_u : ℤ := q_sm k_u
    set q_o : ℤ := q_sm k_o
    set m_u : ℤ := collarMajIdx R q_u
    set m_o : ℤ := collarMajIdx R q_o
    set β_u : ℝ := β_sm k_u
    set β_o : ℝ := β_sm k_o
    set u_sm : ℝ := τ_sm k_u
    set o_sm : ℝ := τ_sm k_o
    set vu : ℝ × ℝ := deriv f u_sm
    set vo : ℝ × ℝ := deriv f o_sm
    have ⟨hβu_lo, hβu_hi⟩ := hβ_bounds k_u
    have ⟨hβo_lo, hβo_hi⟩ := hβ_bounds k_o
    have hβu_0 : 0 ≤ β_u := by linarith
    have hβu_1 : β_u ≤ 1 := by linarith
    have hβo_0 : 0 ≤ β_o := by linarith
    have hβo_1 : β_o ≤ 1 := by linarith
    have ⟨hfu_eq_fo, _, _, hcdet_le, _⟩ := hCrossSm r
    have ⟨hMaj_chord_u, hMaj_tan_u⟩ := hMajAsymp q_u
    have ⟨hMaj_chord_o, hMaj_tan_o⟩ := hMajAsymp q_o

    let a_u := projXY (plCurve P (m_u : ℝ))
    let d_u := projXY (plCurve P ((m_u + 1 : ℤ) : ℝ)) - a_u
    let a_o := projXY (plCurve P (m_o : ℝ))
    let d_o := projXY (plCurve P ((m_o + 1 : ℤ) : ℝ)) - a_o
    let e_u := (1 / Δθ) • d_u - vu
    let e_o := (1 / Δθ) • d_o - vo
    let r_base := (1 / Δθ) • ((a_o + β_o • d_o) - (a_u + β_u • d_u))

    have he_bound : ∀ (q : ℤ) (β : ℝ), 0 ≤ β → β ≤ 1 →
        let m := collarMajIdx R q
        let d := projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))
        ‖(1 / Δθ) • d - deriv f (θ₀ + ((q : ℝ) + β) * Δθ)‖ ≤ (M_K + 4 * M_2) / (R : ℝ) := by
      intro q β hβ0 hβ1
      dsimp only
      have ⟨_, htan⟩ := hMajAsymp q
      set m := collarMajIdx R q
      set d := projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))
      have hlip : ‖deriv f (θ₀ + (q : ℝ) * Δθ) - deriv f (θ₀ + ((q : ℝ) + β) * Δθ)‖ ≤
          2 * M_2 / (R : ℝ) := by
        calc ‖deriv f (θ₀ + (q : ℝ) * Δθ) - deriv f (θ₀ + ((q : ℝ) + β) * Δθ)‖
            ≤ M_2 * |(θ₀ + (q : ℝ) * Δθ) - (θ₀ + ((q : ℝ) + β) * Δθ)| := hLipDf _ _
          _ = M_2 * (β * Δθ) := by
              have hnonneg : 0 ≤ β * Δθ := mul_nonneg hβ0 (le_of_lt hΔθ_pos)
              have heq : (θ₀ + (q : ℝ) * Δθ) - (θ₀ + ((q : ℝ) + β) * Δθ) = -(β * Δθ) := by ring
              rw [heq, abs_neg, abs_of_nonneg hnonneg]
          _ ≤ M_2 * (1 * (2 / (R : ℝ))) := by
              gcongr
          _ = 2 * M_2 / (R : ℝ) := by ring
      calc ‖(1 / Δθ) • d - deriv f (θ₀ + ((q : ℝ) + β) * Δθ)‖
          = ‖((1 / Δθ) • d - deriv f (θ₀ + (q : ℝ) * Δθ)) +
              (deriv f (θ₀ + (q : ℝ) * Δθ) - deriv f (θ₀ + ((q : ℝ) + β) * Δθ))‖ := by
            congr 1; abel
        _ ≤ ‖(1 / Δθ) • d - deriv f (θ₀ + (q : ℝ) * Δθ)‖ +
            ‖deriv f (θ₀ + (q : ℝ) * Δθ) - deriv f (θ₀ + ((q : ℝ) + β) * Δθ)‖ := norm_add_le _ _
        _ ≤ (M_K + 2 * M_2) / (R : ℝ) + 2 * M_2 / (R : ℝ) := add_le_add htan hlip
        _ = (M_K + 4 * M_2) / (R : ℝ) := by ring

    have he_u_le : ‖e_u‖ ≤ (M_K + 4 * M_2) / (R : ℝ) := by
      have h := he_bound q_u β_u hβu_0 hβu_1
      have hu_eq : u_sm = θ₀ + ((q_u : ℝ) + β_u) * Δθ := hτ_decomp k_u
      simpa [e_u, d_u, a_u, vu, hu_eq] using h
    have he_o_le : ‖e_o‖ ≤ (M_K + 4 * M_2) / (R : ℝ) := by
      have h := he_bound q_o β_o hβo_0 hβo_1
      have ho_eq : o_sm = θ₀ + ((q_o : ℝ) + β_o) * Δθ := hτ_decomp k_o
      simpa [e_o, d_o, a_o, vo, ho_eq] using h

    have hMK4M2_div_le : (M_K + 4 * M_2) / (R : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hR_pos]; linarith
    have he_u_half : ‖e_u‖ ≤ 1 / 2 := le_trans he_u_le hMK4M2_div_le
    have he_o_half : ‖e_o‖ ≤ 1 / 2 := le_trans he_o_le hMK4M2_div_le

    have hvo_vu_le : ‖vo‖ + ‖vu‖ + 1 ≤ 2 * M_K + 1 := by
      have h1 : ‖vo‖ ≤ M_K := hDf_le o_sm
      have h2 : ‖vu‖ ≤ M_K := hDf_le u_sm
      linarith

    have h4_scale : 4 * (‖vo‖ + ‖vu‖ + 1) * (‖e_u‖ + ‖e_o‖) ≤ c_det := by
      have he_sum : ‖e_u‖ + ‖e_o‖ ≤ 2 * (M_K + 4 * M_2) / (R : ℝ) := by
        calc ‖e_u‖ + ‖e_o‖
            ≤ (M_K + 4 * M_2) / (R : ℝ) + (M_K + 4 * M_2) / (R : ℝ) := add_le_add he_u_le he_o_le
          _ = 2 * (M_K + 4 * M_2) / (R : ℝ) := by ring
      calc 4 * (‖vo‖ + ‖vu‖ + 1) * (‖e_u‖ + ‖e_o‖)
          ≤ 4 * (2 * M_K + 1) * (2 * (M_K + 4 * M_2) / (R : ℝ)) := by
            gcongr
        _ = 8 * (2 * M_K + 1) * (M_K + 4 * M_2) / (R : ℝ) := by ring
        _ ≤ c_det := by
            rw [div_le_iff₀ hR_pos]
            have hpos_prod : 0 < (2 * M_K + 1) * (M_K + 4 * M_2) := by positivity
            nlinarith

    have h_aff_eq : ∀ (m : ℤ) (β : ℝ), 0 ≤ β → β ≤ 1 →
        projXY (plCurve P (m : ℝ)) +
          β • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))) =
          projXY (plCurve P ((m : ℝ) + β)) := by
      intro m β h0 h1
      rw [hPseg m β h0 h1]
      ext <;> simp [projXY] <;> ring

    have hr_base_le : ‖r_base‖ ≤ 2 * (M_K + 4 * M_2) / (R : ℝ) := by
      have hau_eq : a_u + β_u • d_u = projXY (plCurve P ((m_u : ℝ) + β_u)) :=
        h_aff_eq m_u β_u hβu_0 hβu_1
      have hao_eq : a_o + β_o • d_o = projXY (plCurve P ((m_o : ℝ) + β_o)) :=
        h_aff_eq m_o β_o hβo_0 hβo_1
      have hcu : ‖projXY (plCurve P ((m_u : ℝ) + β_u)) - f u_sm‖ ≤
          (M_K + 4 * M_2) / ((R : ℝ) ^ 2) := by
        have h := hMaj_chord_u β_u hβu_0 hβu_1
        rwa [← hτ_decomp k_u] at h
      have hco : ‖projXY (plCurve P ((m_o : ℝ) + β_o)) - f o_sm‖ ≤
          (M_K + 4 * M_2) / ((R : ℝ) ^ 2) := by
        have h := hMaj_chord_o β_o hβo_0 hβo_1
        rwa [← hτ_decomp k_o] at h
      have hdiff_le : ‖(a_o + β_o • d_o) - (a_u + β_u • d_u)‖ ≤
          2 * (M_K + 4 * M_2) / ((R : ℝ) ^ 2) := by
        rw [hau_eq, hao_eq]
        have hfu_eq_fo' : f u_sm = f o_sm := hfu_eq_fo
        have h_rew : projXY (plCurve P ((m_o : ℝ) + β_o)) -
            projXY (plCurve P ((m_u : ℝ) + β_u)) =
            (projXY (plCurve P ((m_o : ℝ) + β_o)) - f o_sm) -
            (projXY (plCurve P ((m_u : ℝ) + β_u)) - f u_sm) := by
          rw [hfu_eq_fo']; abel
        rw [h_rew]
        calc ‖(projXY (plCurve P ((m_o : ℝ) + β_o)) - f o_sm) -
                (projXY (plCurve P ((m_u : ℝ) + β_u)) - f u_sm)‖
            ≤ ‖projXY (plCurve P ((m_o : ℝ) + β_o)) - f o_sm‖ +
              ‖projXY (plCurve P ((m_u : ℝ) + β_u)) - f u_sm‖ := norm_sub_le _ _
          _ ≤ (M_K + 4 * M_2) / ((R : ℝ) ^ 2) + (M_K + 4 * M_2) / ((R : ℝ) ^ 2) :=
              add_le_add hco hcu
          _ = 2 * (M_K + 4 * M_2) / ((R : ℝ) ^ 2) := by ring
      have hinvΔ_le : 1 / Δθ ≤ (R : ℝ) := by
        have h := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 1 / (R : ℝ)) hΔθ_gt_invR
        rw [one_div_one_div] at h
        exact le_of_lt h
      calc ‖r_base‖
          = |1 / Δθ| * ‖(a_o + β_o • d_o) - (a_u + β_u • d_u)‖ := norm_smul _ _
        _ = (1 / Δθ) * ‖(a_o + β_o • d_o) - (a_u + β_u • d_u)‖ := by
            rw [abs_of_pos (by positivity)]
        _ ≤ (R : ℝ) * (2 * (M_K + 4 * M_2) / ((R : ℝ) ^ 2)) := by
            gcongr
        _ = 2 * (M_K + 4 * M_2) / (R : ℝ) := by
            have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
            field_simp

    have h8_scale : 8 * (‖vo‖ + ‖vu‖ + 1) * ‖r_base‖ ≤ μ_n * c_det := by
      calc 8 * (‖vo‖ + ‖vu‖ + 1) * ‖r_base‖
          ≤ 8 * (2 * M_K + 1) * (2 * (M_K + 4 * M_2) / (R : ℝ)) := by
            gcongr
        _ = 16 * (2 * M_K + 1) * (M_K + 4 * M_2) / (R : ℝ) := by ring
        _ ≤ μ_n * c_det := by
            rw [div_le_iff₀ hR_pos]
            have hpos_prod : 0 < (2 * M_K + 1) * (M_K + 4 * M_2) := by positivity
            nlinarith

    obtain ⟨s_u, s_o, hsu_lo, hsu_hi, hso_lo, hso_hi, hxy_eq, hdet_pos⟩ :=
      hCramer m_u m_o β_u β_o μ_n Δθ c_det vu vo
        hμn_pos hβu_lo hβu_hi hβo_lo hβo_hi hΔθ_pos hcdet_pos hcdet_le
        he_u_half he_o_half h4_scale h8_scale
    exact ⟨(s_u, s_o), hsu_lo, hsu_hi, hso_lo, hso_hi, hxy_eq, hdet_pos⟩

  let crPair : Fin n → ℝ × ℝ := fun r => Classical.choose (hCramer_all r)
  have hcrPair : ∀ r : Fin n,
      let c := D[r.val]'r.isLt
      let m_u := collarMajIdx R (q_sm (c.1 : ℤ))
      let m_o := collarMajIdx R (q_sm (crossingOverIn c : ℤ))
      let vu := deriv f (τ_sm (c.1 : ℤ))
      let vo := deriv f (τ_sm (crossingOverIn c : ℤ))
      μ_n / 2 ≤ (crPair r).1 ∧ (crPair r).1 ≤ 1 - μ_n / 2 ∧
      μ_n / 2 ≤ (crPair r).2 ∧ (crPair r).2 ≤ 1 - μ_n / 2 ∧
      projXY (plCurve P ((m_u : ℝ) + (crPair r).1)) =
        projXY (plCurve P ((m_o : ℝ) + (crPair r).2)) ∧
      let vo_pl := deriv (projXY ∘ plCurve P) ((m_o : ℝ) + (crPair r).2)
      let vu_pl := deriv (projXY ∘ plCurve P) ((m_u : ℝ) + (crPair r).1)
      0 < (vo_pl.1 * vu_pl.2 - vo_pl.2 * vu_pl.1) * (vo.1 * vu.2 - vo.2 * vu.1) :=
    fun r => Classical.choose_spec (hCramer_all r)

  
  let s_arc : ℕ → ℝ := fun a =>
    if h : ∃ r : Fin n, a = (D[r.val]'r.isLt).1 ∨ a = crossingOverIn (D[r.val]'r.isLt) then
      let r₀ := Classical.choose h
      if a = (D[r₀.val]'r₀.isLt).1 then (crPair r₀).1 else (crPair r₀).2
    else 1 / 2

  have hs_arc_Ioo : ∀ a : ℕ, 0 < s_arc a ∧ s_arc a < 1 := by
    intro a
    dsimp [s_arc]
    split_ifs with h h_eq
    · let r₀ := Classical.choose h
      have ⟨h1, h2, _, _, _, _⟩ := hcrPair r₀
      exact ⟨by linarith, by linarith⟩
    · let r₀ := Classical.choose h
      have ⟨_, _, h3, h4, _, _⟩ := hcrPair r₀
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩

  have hs_arc_under : ∀ r : Fin n, s_arc (D[r.val]'r.isLt).1 = (crPair r).1 := by
    intro r
    have hex : ∃ r' : Fin n, (D[r.val]'r.isLt).1 = (D[r'.val]'r'.isLt).1 ∨
        (D[r.val]'r.isLt).1 = crossingOverIn (D[r'.val]'r'.isLt) := ⟨r, Or.inl rfl⟩
    dsimp [s_arc]
    rw [dif_pos hex]
    have hr₀_eq : Classical.choose hex = r := by
      let r₀ := Classical.choose hex
      have hr₀_spec : (D[r.val]'r.isLt).1 = (D[r₀.val]'r₀.isLt).1 ∨
          (D[r.val]'r.isLt).1 = crossingOverIn (D[r₀.val]'r₀.isLt) := Classical.choose_spec hex
      by_contra hne
      have ⟨h_uu, h_uo, _⟩ := hArcDisj r r₀ (Ne.symm hne)
      rcases hr₀_spec with h1 | h2
      · exact h_uu h1
      · exact h_uo h2
    rw [hr₀_eq, if_pos rfl]

  have hs_arc_over : ∀ r : Fin n, s_arc (crossingOverIn (D[r.val]'r.isLt)) = (crPair r).2 := by
    intro r
    have hex : ∃ r' : Fin n, crossingOverIn (D[r.val]'r.isLt) = (D[r'.val]'r'.isLt).1 ∨
        crossingOverIn (D[r.val]'r.isLt) = crossingOverIn (D[r'.val]'r'.isLt) := ⟨r, Or.inr rfl⟩
    dsimp [s_arc]
    rw [dif_pos hex]
    have hr₀_eq : Classical.choose hex = r := by
      let r₀ := Classical.choose hex
      have hr₀_spec : crossingOverIn (D[r.val]'r.isLt) = (D[r₀.val]'r₀.isLt).1 ∨
          crossingOverIn (D[r.val]'r.isLt) = crossingOverIn (D[r₀.val]'r₀.isLt) :=
        Classical.choose_spec hex
      by_contra hne
      have ⟨_, h_uo, h_oo⟩ := hArcDisj r₀ r hne
      rcases hr₀_spec with h1 | h2
      · exact h_uo h1.symm
      · exact h_oo h2.symm
    have ⟨_, _, _, _, h_ne_uo⟩ := hArcBounds r
    rw [hr₀_eq, if_neg (Ne.symm h_ne_uo)]

  let a_mod : ℤ → ℕ := fun k => ((k - 1) % (2 * (n : ℤ))).toNat + 1
  let τ_PL : ℤ → ℝ := fun k => (collarMajIdx R (q_sm k) : ℝ) + s_arc (a_mod k)

  have ha_mod_id : ∀ a : ℕ, 1 ≤ a → a ≤ 2 * n → a_mod (a : ℤ) = a := by
    intro a ha1 ha2
    dsimp [a_mod]
    have hpos : (0 : ℤ) < 2 * (n : ℤ) := by omega
    have h_emod : ((a : ℤ) - 1) % (2 * (n : ℤ)) = (a : ℤ) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [h_emod]
    omega

  have hτPL_per_all : ∀ k p : ℤ,
      τ_PL (k + (2 * (n : ℤ)) * p) = τ_PL k + (p : ℝ) * (P.length : ℝ) := by
    intro k p
    have ha_eq : a_mod (k + (2 * (n : ℤ)) * p) = a_mod k := by
      dsimp [a_mod]
      have h_rew : k + (2 * (n : ℤ)) * p - 1 = (k - 1) + p * (2 * (n : ℤ)) := by ring
      rw [h_rew, Int.add_mul_emod_self_right]
    have hq_eq : q_sm (k + (2 * (n : ℤ)) * p) = q_sm k + (6 * (R : ℤ)) * p := by
      dsimp [q_sm]
      rw [hτsm_per k p]
      have hdiv : (τ_sm k + (p : ℝ) * (2 * Real.pi) - θ₀) / Δθ =
          (τ_sm k - θ₀) / Δθ + (((6 * (R : ℤ)) * p : ℤ) : ℝ) := by
        dsimp [Δθ]
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
        push_cast
        field_simp
        ring
      rw [hdiv, Int.floor_add_intCast]
    dsimp [τ_PL]
    rw [ha_eq, hq_eq, hMaj_per (q_sm k) p]
    push_cast
    ring

  have hτPL_mono : StrictMono τ_PL := by
    apply strictMono_int_of_lt_succ
    intro k
    have hgap : 4 * ε_cr ≤ τ_sm (k + 1) - τ_sm k := hτsm_gap k
    have hΔ_lt_gap : Δθ < τ_sm (k + 1) - τ_sm k := by linarith
    have hdiv_gt1 : (τ_sm k - θ₀) / Δθ + 1 < (τ_sm (k + 1) - θ₀) / Δθ := by
      have h1 : 1 < (τ_sm (k + 1) - τ_sm k) / Δθ := (lt_div_iff₀ hΔθ_pos).mpr (by linarith)
      have h2 : (τ_sm (k + 1) - θ₀) / Δθ - (τ_sm k - θ₀) / Δθ =
          (τ_sm (k + 1) - τ_sm k) / Δθ := by ring
      linarith
    have hq_step : q_sm k + 1 ≤ q_sm (k + 1) := by
      apply Int.le_floor.mpr
      have hfl : (q_sm k : ℝ) ≤ (τ_sm k - θ₀) / Δθ := Int.floor_le _
      push_cast
      linarith
    have hm_lt : collarMajIdx R (q_sm k) < collarMajIdx R (q_sm (k + 1)) :=
      hMaj_mono (by omega : q_sm k < q_sm (k + 1))
    have hm_le : (collarMajIdx R (q_sm k) : ℝ) + 1 ≤ (collarMajIdx R (q_sm (k + 1)) : ℝ) := by
      have hm_int : collarMajIdx R (q_sm k) + 1 ≤ collarMajIdx R (q_sm (k + 1)) := by omega
      exact_mod_cast hm_int
    have ⟨_, hs_hi⟩ := hs_arc_Ioo (a_mod k)
    have ⟨hs_lo, _⟩ := hs_arc_Ioo (a_mod (k + 1))
    dsimp [τ_PL]
    linarith

  have hτPL_not_int : ∀ k j : ℤ, τ_PL k ≠ (j : ℝ) := by
    intro k j h_eq
    have ⟨hs_lo, hs_hi⟩ := hs_arc_Ioo (a_mod k)
    have h1 : (collarMajIdx R (q_sm k) : ℝ) < (j : ℝ) := by
      dsimp [τ_PL] at h_eq; linarith
    have h2 : (j : ℝ) < ((collarMajIdx R (q_sm k) + 1 : ℤ) : ℝ) := by
      push_cast; dsimp [τ_PL] at h_eq; linarith
    have hj1 : collarMajIdx R (q_sm k) < j := by exact_mod_cast h1
    have hj2 : j < collarMajIdx R (q_sm k) + 1 := by exact_mod_cast h2
    omega

  
  have hAng_τPL_diff : ∀ k : ℤ, |collarAngle R θ₀ (τ_PL k) - τ_sm k| < Δθ := by
    intro k
    have ⟨hs_lo, hs_hi⟩ := hs_arc_Ioo (a_mod k)
    have hAng_val : collarAngle R θ₀ (τ_PL k) =
        θ₀ + ((q_sm k : ℝ) + s_arc (a_mod k)) * Δθ :=
      hAng_maj (q_sm k) (s_arc (a_mod k)) (le_of_lt hs_lo) hs_hi
    have ⟨hβ_lo, hβ_hi⟩ := hβ_bounds k
    have hβ0 : 0 < β_sm k := lt_of_lt_of_le hμn_pos hβ_lo
    have hβ1 : β_sm k < 1 := by linarith
    have hs_diff : |s_arc (a_mod k) - β_sm k| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hrew : collarAngle R θ₀ (τ_PL k) - τ_sm k =
        (s_arc (a_mod k) - β_sm k) * Δθ := by
      rw [hAng_val, hτ_decomp k]; ring
    rw [hrew, abs_mul, abs_of_pos hΔθ_pos]
    nlinarith

  have hCurve_τPL_dist : ∀ k : ℤ,
      ‖plCurve P (τ_PL k) - Ktilde.curve (τ_sm k)‖ < 5 * M_K / (R : ℝ) := by
    intro k
    have hc0 := hC0_curve (τ_PL k)
    have h_ang_lt : |collarAngle R θ₀ (τ_PL k) - τ_sm k| < 2 / (R : ℝ) :=
      lt_trans (hAng_τPL_diff k) hΔθ_lt_2invR
    have hlip : ‖Ktilde.curve (collarAngle R θ₀ (τ_PL k)) - Ktilde.curve (τ_sm k)‖ <
        2 * M_K / (R : ℝ) := by
      calc ‖Ktilde.curve (collarAngle R θ₀ (τ_PL k)) - Ktilde.curve (τ_sm k)‖
          ≤ M_K * |collarAngle R θ₀ (τ_PL k) - τ_sm k| := hLipK _ _
        _ < M_K * (2 / (R : ℝ)) := mul_lt_mul_of_pos_left h_ang_lt hMK_pos
        _ = 2 * M_K / (R : ℝ) := by ring
    calc ‖plCurve P (τ_PL k) - Ktilde.curve (τ_sm k)‖
        = ‖(plCurve P (τ_PL k) - Ktilde.curve (collarAngle R θ₀ (τ_PL k))) +
            (Ktilde.curve (collarAngle R θ₀ (τ_PL k)) - Ktilde.curve (τ_sm k))‖ := by
          congr 1; abel
      _ ≤ ‖plCurve P (τ_PL k) - Ktilde.curve (collarAngle R θ₀ (τ_PL k))‖ +
          ‖Ktilde.curve (collarAngle R θ₀ (τ_PL k)) - Ktilde.curve (τ_sm k)‖ := norm_add_le _ _
      _ < 3 * M_K / (R : ℝ) + 2 * M_K / (R : ℝ) := add_lt_add_of_le_of_lt hc0 hlip
      _ = 5 * M_K / (R : ℝ) := by ring

  
  have hCrossPL : ∀ r : Fin n,
      let c := D[r.val]'r.isLt
      let u := τ_PL (c.1 : ℤ)
      let o := τ_PL (crossingOverIn c : ℤ)
      let vo := deriv (projXY ∘ plCurve P) o
      let vu := deriv (projXY ∘ plCurve P) u
      let det := vo.1 * vu.2 - vo.2 * vu.1
      projXY (plCurve P u) = projXY (plCurve P o) ∧
      projZ (plCurve P u) < projZ (plCurve P o) ∧
      (∀ r' : Fin n, r' ≠ r →
        projXY (plCurve P u) ≠ projXY (plCurve P (τ_PL ((D[r'.val]'r'.isLt).1 : ℤ)))) ∧
      (if crossingIsPos c then 0 < det else det < 0) := by
    intro r
    dsimp only
    set c := D[r.val]'r.isLt
    have ⟨hc1_lo, hc1_hi, hco_lo, hco_hi, _⟩ := hArcBounds r
    have hu_eq : τ_PL (c.1 : ℤ) =
        (collarMajIdx R (q_sm (c.1 : ℤ)) : ℝ) + (crPair r).1 := by
      dsimp [τ_PL]
      rw [ha_mod_id c.1 hc1_lo hc1_hi, hs_arc_under r]
    have ho_eq : τ_PL (crossingOverIn c : ℤ) =
        (collarMajIdx R (q_sm (crossingOverIn c : ℤ)) : ℝ) + (crPair r).2 := by
      dsimp [τ_PL]
      rw [ha_mod_id (crossingOverIn c) hco_lo hco_hi, hs_arc_over r]
    have ⟨_, _, _, _, hxy_cr, hdet_prod⟩ := hcrPair r
    have ⟨_, h_sm_z, h_sm_sep, _, h_sm_sgn⟩ := hCrossSm r
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hu_eq, ho_eq]; exact hxy_cr
    · have hdu := lt_of_le_of_lt (h_projZ_sub_abs (plCurve P (τ_PL (c.1 : ℤ)))
        (Ktilde.curve (τ_sm (c.1 : ℤ)))) (hCurve_τPL_dist (c.1 : ℤ))
      have hdo := lt_of_le_of_lt (h_projZ_sub_abs (plCurve P (τ_PL (crossingOverIn c : ℤ)))
        (Ktilde.curve (τ_sm (crossingOverIn c : ℤ)))) (hCurve_τPL_dist (crossingOverIn c : ℤ))
      have h10MK_lt_δz : 10 * M_K / (R : ℝ) < δ_z := by
        rw [div_lt_iff₀ hR_pos]; linarith
      have h_sm_z' : projZ (Ktilde.curve (τ_sm (c.1 : ℤ))) + δ_z ≤
          projZ (Ktilde.curve (τ_sm (crossingOverIn c : ℤ))) := h_sm_z
      rw [abs_lt] at hdu hdo
      linarith [show 5 * M_K / (R : ℝ) + 5 * M_K / (R : ℝ) = 10 * M_K / (R : ℝ) by ring]
    · intro r' hne h_xy_eq
      set c' := D[r'.val]'r'.isLt
      have hsep_sm : c_sep ≤ ‖f (τ_sm (c.1 : ℤ)) - f (τ_sm (c'.1 : ℤ))‖ := h_sm_sep r' hne
      have hdu : ‖projXY (plCurve P (τ_PL (c.1 : ℤ))) - f (τ_sm (c.1 : ℤ))‖ <
          5 * M_K / (R : ℝ) := by
        dsimp [f]
        rw [h_projXY_sub]
        exact lt_of_le_of_lt (h_projXY_norm _) (hCurve_τPL_dist (c.1 : ℤ))
      have hdu' : ‖projXY (plCurve P (τ_PL (c'.1 : ℤ))) - f (τ_sm (c'.1 : ℤ))‖ <
          5 * M_K / (R : ℝ) := by
        dsimp [f]
        rw [h_projXY_sub]
        exact lt_of_le_of_lt (h_projXY_norm _) (hCurve_τPL_dist (c'.1 : ℤ))
      have h_tri : ‖f (τ_sm (c.1 : ℤ)) - f (τ_sm (c'.1 : ℤ))‖ < 10 * M_K / (R : ℝ) := by
        have hrew : f (τ_sm (c.1 : ℤ)) - f (τ_sm (c'.1 : ℤ)) =
            (projXY (plCurve P (τ_PL (c'.1 : ℤ))) - f (τ_sm (c'.1 : ℤ))) -
            (projXY (plCurve P (τ_PL (c.1 : ℤ))) - f (τ_sm (c.1 : ℤ))) := by
          rw [h_xy_eq]; abel
        rw [hrew]
        calc ‖(projXY (plCurve P (τ_PL (c'.1 : ℤ))) - f (τ_sm (c'.1 : ℤ))) -
                (projXY (plCurve P (τ_PL (c.1 : ℤ))) - f (τ_sm (c.1 : ℤ)))‖
            ≤ ‖projXY (plCurve P (τ_PL (c'.1 : ℤ))) - f (τ_sm (c'.1 : ℤ))‖ +
              ‖projXY (plCurve P (τ_PL (c.1 : ℤ))) - f (τ_sm (c.1 : ℤ))‖ := norm_sub_le _ _
          _ < 5 * M_K / (R : ℝ) + 5 * M_K / (R : ℝ) := add_lt_add hdu' hdu
          _ = 10 * M_K / (R : ℝ) := by ring
      have h10MK_lt_sep : 10 * M_K / (R : ℝ) < c_sep := by
        rw [div_lt_iff₀ hR_pos]; linarith
      linarith
    · rw [hu_eq, ho_eq]
      let vo_pl := deriv (projXY ∘ plCurve P)
        ((collarMajIdx R (q_sm (crossingOverIn c : ℤ)) : ℝ) + (crPair r).2)
      let vu_pl := deriv (projXY ∘ plCurve P)
        ((collarMajIdx R (q_sm (c.1 : ℤ)) : ℝ) + (crPair r).1)
      let det_pl : ℝ := vo_pl.1 * vu_pl.2 - vo_pl.2 * vu_pl.1
      let det_sm : ℝ :=
        (deriv f (τ_sm (crossingOverIn c : ℤ))).1 * (deriv f (τ_sm (c.1 : ℤ))).2 -
        (deriv f (τ_sm (crossingOverIn c : ℤ))).2 * (deriv f (τ_sm (c.1 : ℤ))).1
      have hprod : 0 < det_pl * det_sm := hdet_prod
      have hsgn : if crossingIsPos c then 0 < det_sm else det_sm < 0 := h_sm_sgn
      change if crossingIsPos c then 0 < det_pl else det_pl < 0
      cases hpos : crossingIsPos c
      · simp only [hpos, Bool.false_eq_true, ite_false] at hsgn ⊢
        nlinarith
      · simp only [hpos, ite_true] at hsgn ⊢
        nlinarith

  
  let Θ : ℝ → ℝ := collarAngle R θ₀
  have hΘ_window_m : ∀ (x y center : ℝ) (W : ℝ),
      |Θ x - center| < W → |Θ y - center| < W →
      ∀ m : ℤ, Int.floor (min x y) ≤ m → m < Int.floor (max x y) + 1 →
        |θ₀ + (collarOuterIdx R m : ℝ) * Δθ - center| < W + Δθ := by
    intro x y center W hx hy m hm_lo hm_hi
    have hm_le_max : m ≤ Int.floor (max x y) := by omega
    have hmin_lt : center - W < Θ (min x y) := by
      rcases min_cases x y with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; rw [abs_lt] at hx; linarith
      · rw [heq]; rw [abs_lt] at hy; linarith
    have hmax_lt : Θ (max x y) < center + W := by
      rcases max_cases x y with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; rw [abs_lt] at hx; linarith
      · rw [heq]; rw [abs_lt] at hy; linarith
    have hθm_eq : θ₀ + (collarOuterIdx R m : ℝ) * Δθ = Θ (m : ℝ) := (hAng_int m).symm
    rw [hθm_eq]
    have h_ub : Θ (m : ℝ) ≤ Θ (max x y) := by
      apply hAng_mono
      exact le_trans (by exact_mod_cast hm_le_max) (Int.floor_le (max x y))
    have h_lb1 : Θ ((Int.floor (min x y) : ℤ) : ℝ) ≤ Θ (m : ℝ) :=
      hAng_mono (by exact_mod_cast hm_lo)
    have h_lb2 : Θ (min x y) ≤ Θ ((Int.floor (min x y) : ℤ) : ℝ) + Δθ := by
      have hub := hAng_ub (min x y)
      have hint := hAng_int (Int.floor (min x y))
      dsimp [Θ, Δθ] at hint ⊢
      push_cast at hub
      linarith [show ((collarOuterIdx R (Int.floor (min x y)) : ℝ) + 1) * (Real.pi / (3 * (R : ℝ))) =
        (collarOuterIdx R (Int.floor (min x y)) : ℝ) * (Real.pi / (3 * (R : ℝ))) +
          Real.pi / (3 * (R : ℝ)) by ring]
    rw [abs_lt]
    constructor <;> linarith

  have hCrossWin : ∀ (x y : ℝ) (r : Fin n) (p₁ p₂ : ℤ),
      |Θ x - (p₁ : ℝ) * (2 * Real.pi) - τ_sm ((D[r.val]'r.isLt).1 : ℤ)| < ε_cr →
      |Θ y - (p₂ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r.val]'r.isLt) : ℤ)| < ε_cr →
      projXY (plCurve P x) = projXY (plCurve P y) →
      x = τ_PL (((D[r.val]'r.isLt).1 : ℤ) + (2 * (n : ℤ)) * p₁) ∧
      y = τ_PL ((crossingOverIn (D[r.val]'r.isLt) : ℤ) + (2 * (n : ℤ)) * p₂) := by
    intro x y r p₁ p₂ hx_win hy_win hxy_eq
    set c := D[r.val]'r.isLt
    set x' : ℝ := x + (-p₁ : ℤ) * (P.length : ℝ)
    set y' : ℝ := y + (-p₂ : ℤ) * (P.length : ℝ)
    set u_pl : ℝ := τ_PL (c.1 : ℤ)
    set o_pl : ℝ := τ_PL (crossingOverIn c : ℤ)
    set u_sm : ℝ := τ_sm (c.1 : ℤ)
    set o_sm : ℝ := τ_sm (crossingOverIn c : ℤ)
    set vu : ℝ × ℝ := deriv f u_sm
    set vo : ℝ × ℝ := deriv f o_sm
    have hx'_ang : Θ x' = Θ x - (p₁ : ℝ) * (2 * Real.pi) := by
      dsimp [Θ, x']
      rw [hAng_per x (-p₁)]
      push_cast
      ring
    have hy'_ang : Θ y' = Θ y - (p₂ : ℝ) * (2 * Real.pi) := by
      dsimp [Θ, y']
      rw [hAng_per y (-p₂)]
      push_cast
      ring
    have hx'_win : |Θ x' - u_sm| < ε_cr := by rwa [hx'_ang]
    have hy'_win : |Θ y' - o_sm| < ε_cr := by rwa [hy'_ang]
    have hu_pl_win : |Θ u_pl - u_sm| < ε_cr :=
      lt_trans (hAng_τPL_diff (c.1 : ℤ)) hΔθ_lt_εcr
    have ho_pl_win : |Θ o_pl - o_sm| < ε_cr :=
      lt_trans (hAng_τPL_diff (crossingOverIn c : ℤ)) hΔθ_lt_εcr

    set a_u : ℤ := Int.floor (min x' u_pl)
    set b_u : ℤ := Int.floor (max x' u_pl) + 1
    set a_o : ℤ := Int.floor (min y' o_pl)
    set b_o : ℤ := Int.floor (max y' o_pl) + 1

    have h_in_Icc : ∀ z w : ℝ,
        z ∈ Set.Icc ((Int.floor (min z w) : ℤ) : ℝ) ((Int.floor (max z w) + 1 : ℤ) : ℝ) ∧
        w ∈ Set.Icc ((Int.floor (min z w) : ℤ) : ℝ) ((Int.floor (max z w) + 1 : ℤ) : ℝ) := by
      intro z w
      have hz_min : ((Int.floor (min z w) : ℤ) : ℝ) ≤ z :=
        le_trans (Int.floor_le _) (min_le_left z w)
      have hw_min : ((Int.floor (min z w) : ℤ) : ℝ) ≤ w :=
        le_trans (Int.floor_le _) (min_le_right z w)
      have hz_max : z ≤ ((Int.floor (max z w) + 1 : ℤ) : ℝ) := by
        push_cast
        exact le_of_lt (lt_of_le_of_lt (le_max_left z w) (Int.lt_floor_add_one _))
      have hw_max : w ≤ ((Int.floor (max z w) + 1 : ℤ) : ℝ) := by
        push_cast
        exact le_of_lt (lt_of_le_of_lt (le_max_right z w) (Int.lt_floor_add_one _))
      exact ⟨⟨hz_min, hz_max⟩, ⟨hw_min, hw_max⟩⟩

    have ⟨hx'_mem, hu_mem⟩ := h_in_Icc x' u_pl
    have ⟨hy'_mem, ho_mem⟩ := h_in_Icc y' o_pl

    have ⟨_, _, _, hcdet_le, _⟩ := hCrossSm r
    let D_det : ℝ := vu.1 * vo.2 - vu.2 * vo.1
    have hD_abs : c_det ≤ |D_det| := by
      have heq : D_det = -(vo.1 * vu.2 - vo.2 * vu.1) := by dsimp [D_det]; ring
      rw [heq, abs_neg]
      exact hcdet_le
    have hD_pos_abs : 0 < |D_det| := lt_of_lt_of_le hcdet_pos hD_abs
    have hD_ne : D_det ≠ 0 := abs_pos.mp hD_pos_abs

    
    have h2MK_err_lt : 2 * (M_2 * (2 * ε_cr) + 2 * M_2 / (R : ℝ)) < c_det / (4 * M_K) := by
      have h1 : 2 * (M_2 * (2 * ε_cr)) ≤ c_det / (8 * M_K) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : 4 * M_2 / (R : ℝ) < c_det / (16 * M_K) := by
        rw [div_lt_div_iff₀ hR_pos (by positivity)]
        linarith
      have h2' : 2 * (2 * M_2 / (R : ℝ)) = 4 * M_2 / (R : ℝ) := by ring
      have h3 : c_det / (8 * M_K) + c_det / (16 * M_K) < c_det / (4 * M_K) := by
        have hcd : 0 < c_det / M_K := div_pos hcdet_pos hMK_pos
        have heq1 : c_det / (8 * M_K) = (1 / 8) * (c_det / M_K) := by ring
        have heq2 : c_det / (16 * M_K) = (1 / 16) * (c_det / M_K) := by ring
        have heq3 : c_det / (4 * M_K) = (1 / 4) * (c_det / M_K) := by ring
        linarith
      have hexp : 2 * (M_2 * (2 * ε_cr) + 2 * M_2 / (R : ℝ)) =
          2 * (M_2 * (2 * ε_cr)) + 2 * (2 * M_2 / (R : ℝ)) := by ring
      linarith

    have hCone_u : ∀ m : ℤ, a_u ≤ m → m < b_u →
        let Δ := projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))
        2 * |(-vu.2 * Δ.1 + vu.1 * Δ.2) / D_det| < (vo.2 * Δ.1 - vo.1 * Δ.2) / D_det := by
      intro m hm_lo hm_hi
      dsimp only
      obtain ⟨κ, E, hκ_pos, hE_le, hΔ_eq⟩ := hEdgeTan m
      let θ_m := θ₀ + (collarOuterIdx R m : ℝ) * Δθ
      have hθm_win : |θ_m - u_sm| < 2 * ε_cr := by
        have h := hΘ_window_m x' u_pl u_sm ε_cr hx'_win hu_pl_win m hm_lo hm_hi
        exact lt_trans h (by linarith)
      let δv : ℝ × ℝ := (deriv f θ_m - vu) + E
      have hδv_norm : 2 * ‖δv‖ < c_det / (4 * M_K) := by
        have h1 : ‖deriv f θ_m - vu‖ ≤ M_2 * (2 * ε_cr) := by
          calc ‖deriv f θ_m - vu‖
              ≤ M_2 * |θ_m - u_sm| := hLipDf θ_m u_sm
            _ ≤ M_2 * (2 * ε_cr) := by gcongr
        have h2 : ‖δv‖ ≤ M_2 * (2 * ε_cr) + 2 * M_2 / (R : ℝ) :=
          le_trans (norm_add_le _ _) (add_le_add h1 hE_le)
        linarith
      have hvo_norm : ‖vo‖ ≤ M_K := hDf_le o_sm
      have hvu_norm : ‖vu‖ ≤ M_K := hDf_le u_sm
      have hnum_u : |vo.2 * δv.1 - vo.1 * δv.2| < c_det / 4 := by
        have h1 : |vo.2 * δv.1 - vo.1 * δv.2| ≤ 2 * ‖vo‖ * ‖δv‖ := by
          have heq : vo.2 * δv.1 - vo.1 * δv.2 = -(vo.1 * δv.2 - vo.2 * δv.1) := by ring
          rw [heq, abs_neg]
          exact h_det_abs vo δv
        have h2 : 2 * ‖vo‖ * ‖δv‖ ≤ M_K * (2 * ‖δv‖) := by nlinarith [norm_nonneg δv]
        have h3 : M_K * (2 * ‖δv‖) < M_K * (c_det / (4 * M_K)) :=
          mul_lt_mul_of_pos_left hδv_norm hMK_pos
        have h4 : M_K * (c_det / (4 * M_K)) = c_det / 4 := by
          have hne : M_K ≠ 0 := ne_of_gt hMK_pos
          field_simp
        linarith
      have hnum_o : |-vu.2 * δv.1 + vu.1 * δv.2| < c_det / 4 := by
        have h1 : |-vu.2 * δv.1 + vu.1 * δv.2| ≤ 2 * ‖vu‖ * ‖δv‖ := by
          have heq : -vu.2 * δv.1 + vu.1 * δv.2 = vu.1 * δv.2 - vu.2 * δv.1 := by ring
          rw [heq]
          exact h_det_abs vu δv
        have h2 : 2 * ‖vu‖ * ‖δv‖ ≤ M_K * (2 * ‖δv‖) := by nlinarith [norm_nonneg δv]
        have h3 : M_K * (2 * ‖δv‖) < M_K * (c_det / (4 * M_K)) :=
          mul_lt_mul_of_pos_left hδv_norm hMK_pos
        have h4 : M_K * (c_det / (4 * M_K)) = c_det / 4 := by
          have hne : M_K ≠ 0 := ne_of_gt hMK_pos
          field_simp
        linarith
      have hdiv_u : |(vo.2 * δv.1 - vo.1 * δv.2) / D_det| < 1 / 4 := by
        rw [abs_div, div_lt_iff₀ hD_pos_abs]
        linarith
      have hdiv_o : |(-vu.2 * δv.1 + vu.1 * δv.2) / D_det| < 1 / 4 := by
        rw [abs_div, div_lt_iff₀ hD_pos_abs]
        linarith
      have hΔ_rew : projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
          κ • (vu + δv) := by
        rw [hΔ_eq]; congr 1; dsimp [δv]; abel
      rw [hΔ_rew]
      have hlu_eq : (vo.2 * (κ • (vu + δv)).1 - vo.1 * (κ • (vu + δv)).2) / D_det =
          κ * (1 + (vo.2 * δv.1 - vo.1 * δv.2) / D_det) := by
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        have hD_def : vo.2 * vu.1 - vo.1 * vu.2 = D_det := by dsimp [D_det]; ring
        field_simp
        linear_combination κ * hD_def
      have hlo_eq : (-vu.2 * (κ • (vu + δv)).1 + vu.1 * (κ • (vu + δv)).2) / D_det =
          κ * ((-vu.2 * δv.1 + vu.1 * δv.2) / D_det) := by
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp
        ring
      rw [hlu_eq, hlo_eq, abs_mul, abs_of_pos hκ_pos]
      have hlu_lb : -(1 / 4) < (vo.2 * δv.1 - vo.1 * δv.2) / D_det := (abs_lt.mp hdiv_u).1
      nlinarith

    have hCone_o : ∀ m' : ℤ, a_o ≤ m' → m' < b_o →
        let Δ' := projXY (plCurve P ((m' + 1 : ℤ) : ℝ)) - projXY (plCurve P (m' : ℝ))
        2 * |(vo.2 * Δ'.1 - vo.1 * Δ'.2) / D_det| < (-vu.2 * Δ'.1 + vu.1 * Δ'.2) / D_det := by
      intro m' hm'_lo hm'_hi
      dsimp only
      obtain ⟨κ, E, hκ_pos, hE_le, hΔ'_eq⟩ := hEdgeTan m'
      let θ_m' := θ₀ + (collarOuterIdx R m' : ℝ) * Δθ
      have hθm'_win : |θ_m' - o_sm| < 2 * ε_cr := by
        have h := hΘ_window_m y' o_pl o_sm ε_cr hy'_win ho_pl_win m' hm'_lo hm'_hi
        exact lt_trans h (by linarith)
      let δv' : ℝ × ℝ := (deriv f θ_m' - vo) + E
      have hδv'_norm : 2 * ‖δv'‖ < c_det / (4 * M_K) := by
        have h1 : ‖deriv f θ_m' - vo‖ ≤ M_2 * (2 * ε_cr) := by
          calc ‖deriv f θ_m' - vo‖
              ≤ M_2 * |θ_m' - o_sm| := hLipDf θ_m' o_sm
            _ ≤ M_2 * (2 * ε_cr) := by gcongr
        have h2 : ‖δv'‖ ≤ M_2 * (2 * ε_cr) + 2 * M_2 / (R : ℝ) :=
          le_trans (norm_add_le _ _) (add_le_add h1 hE_le)
        linarith
      have hvo_norm : ‖vo‖ ≤ M_K := hDf_le o_sm
      have hvu_norm : ‖vu‖ ≤ M_K := hDf_le u_sm
      have hnum_u : |vo.2 * δv'.1 - vo.1 * δv'.2| < c_det / 4 := by
        have h1 : |vo.2 * δv'.1 - vo.1 * δv'.2| ≤ 2 * ‖vo‖ * ‖δv'‖ := by
          have heq : vo.2 * δv'.1 - vo.1 * δv'.2 = -(vo.1 * δv'.2 - vo.2 * δv'.1) := by ring
          rw [heq, abs_neg]
          exact h_det_abs vo δv'
        have h2 : 2 * ‖vo‖ * ‖δv'‖ ≤ M_K * (2 * ‖δv'‖) := by nlinarith [norm_nonneg δv']
        have h3 : M_K * (2 * ‖δv'‖) < M_K * (c_det / (4 * M_K)) :=
          mul_lt_mul_of_pos_left hδv'_norm hMK_pos
        have h4 : M_K * (c_det / (4 * M_K)) = c_det / 4 := by
          have hne : M_K ≠ 0 := ne_of_gt hMK_pos
          field_simp
        linarith
      have hnum_o : |-vu.2 * δv'.1 + vu.1 * δv'.2| < c_det / 4 := by
        have h1 : |-vu.2 * δv'.1 + vu.1 * δv'.2| ≤ 2 * ‖vu‖ * ‖δv'‖ := by
          have heq : -vu.2 * δv'.1 + vu.1 * δv'.2 = vu.1 * δv'.2 - vu.2 * δv'.1 := by ring
          rw [heq]
          exact h_det_abs vu δv'
        have h2 : 2 * ‖vu‖ * ‖δv'‖ ≤ M_K * (2 * ‖δv'‖) := by nlinarith [norm_nonneg δv']
        have h3 : M_K * (2 * ‖δv'‖) < M_K * (c_det / (4 * M_K)) :=
          mul_lt_mul_of_pos_left hδv'_norm hMK_pos
        have h4 : M_K * (c_det / (4 * M_K)) = c_det / 4 := by
          have hne : M_K ≠ 0 := ne_of_gt hMK_pos
          field_simp
        linarith
      have hdiv_u : |(vo.2 * δv'.1 - vo.1 * δv'.2) / D_det| < 1 / 4 := by
        rw [abs_div, div_lt_iff₀ hD_pos_abs]
        linarith
      have hdiv_o : |(-vu.2 * δv'.1 + vu.1 * δv'.2) / D_det| < 1 / 4 := by
        rw [abs_div, div_lt_iff₀ hD_pos_abs]
        linarith
      have hΔ'_rew : projXY (plCurve P ((m' + 1 : ℤ) : ℝ)) - projXY (plCurve P (m' : ℝ)) =
          κ • (vo + δv') := by
        rw [hΔ'_eq]; congr 1; dsimp [δv']; abel
      rw [hΔ'_rew]
      have hlu_eq : (vo.2 * (κ • (vo + δv')).1 - vo.1 * (κ • (vo + δv')).2) / D_det =
          κ * ((vo.2 * δv'.1 - vo.1 * δv'.2) / D_det) := by
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp
        ring
      have hlo_eq : (-vu.2 * (κ • (vo + δv')).1 + vu.1 * (κ • (vo + δv')).2) / D_det =
          κ * (1 + (-vu.2 * δv'.1 + vu.1 * δv'.2) / D_det) := by
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        have hD_def : -vu.2 * vo.1 + vu.1 * vo.2 = D_det := by dsimp [D_det]; ring
        field_simp
        linear_combination κ * hD_def
      rw [hlu_eq, hlo_eq, abs_mul, abs_of_pos hκ_pos]
      have hlo_lb : -(1 / 4) < (-vu.2 * δv'.1 + vu.1 * δv'.2) / D_det := (abs_lt.mp hdiv_o).1
      nlinarith

    have hx'y'_eq : projXY (plCurve P x') = projXY (plCurve P y') := by
      have hx_p : plCurve P x' = plCurve P x := hPper x (-p₁)
      have hy_p : plCurve P y' = plCurve P y := hPper y (-p₂)
      rw [hx_p, hy_p, hxy_eq]
    have huo_eq : projXY (plCurve P u_pl) = projXY (plCurve P o_pl) := (hCrossPL r).1

    obtain ⟨hx'_eq_u, hy'_eq_o⟩ :=
      hConeUniq vu vo a_u b_u a_o b_o hD_ne hCone_u hCone_o
        x' hx'_mem u_pl hu_mem y' hy'_mem o_pl ho_mem hx'y'_eq huo_eq

    constructor
    · rw [hτPL_per_all (c.1 : ℤ) p₁]
      dsimp [x', u_pl] at hx'_eq_u
      push_cast at hx'_eq_u
      linarith
    · rw [hτPL_per_all (crossingOverIn c : ℤ) p₂]
      dsimp [y', o_pl] at hy'_eq_o
      push_cast at hy'_eq_o
      linarith

  
  have hDouble : ∀ s t : ℝ,
      projXY (plCurve P s) = projXY (plCurve P t) →
      (∃ m : ℤ, s - t = (m : ℝ) * (P.length : ℝ)) ∨
      (∃ k₁ k₂ : ℤ, s = τ_PL k₁ ∧ t = τ_PL k₂) := by
    intro s t hst_eq
    have hfs_dist : ‖projXY (plCurve P s) - f (Θ s)‖ ≤ 3 * M_K / (R : ℝ) := by
      dsimp [f]
      rw [h_projXY_sub]
      exact le_trans (h_projXY_norm _) (hC0_curve s)
    have hft_dist : ‖projXY (plCurve P t) - f (Θ t)‖ ≤ 3 * M_K / (R : ℝ) := by
      dsimp [f]
      rw [h_projXY_sub]
      exact le_trans (h_projXY_norm _) (hC0_curve t)
    have hf_diff : ‖f (Θ s) - f (Θ t)‖ < c_sep := by
      have hrew : f (Θ s) - f (Θ t) =
          (projXY (plCurve P t) - f (Θ t)) - (projXY (plCurve P s) - f (Θ s)) := by
        rw [hst_eq]; abel
      have h6MK_lt : 6 * M_K / (R : ℝ) < c_sep := by
        rw [div_lt_iff₀ hR_pos]; linarith
      rw [hrew]
      calc ‖(projXY (plCurve P t) - f (Θ t)) - (projXY (plCurve P s) - f (Θ s))‖
          ≤ ‖projXY (plCurve P t) - f (Θ t)‖ + ‖projXY (plCurve P s) - f (Θ s)‖ := norm_sub_le _ _
        _ ≤ 3 * M_K / (R : ℝ) + 3 * M_K / (R : ℝ) := add_le_add hft_dist hfs_dist
        _ = 6 * M_K / (R : ℝ) := by ring
        _ < c_sep := h6MK_lt

    rcases hFarSep (Θ s) (Θ t) hf_diff with ⟨p, hp_diag⟩ | ⟨r, p₁, p₂, hcr_cases⟩
    · left
      set t' : ℝ := t + (p : ℝ) * (P.length : ℝ)
      have ht'_ang : Θ t' = Θ t + (p : ℝ) * (2 * Real.pi) := hAng_per t p
      have h_ang_diff : |Θ s - Θ t'| < δ_θ := by
        rw [ht'_ang]
        have heq : Θ s - (Θ t + (p : ℝ) * (2 * Real.pi)) =
            Θ s - Θ t - (p : ℝ) * (2 * Real.pi) := by ring
        rwa [heq]
      set u_min : ℝ := min s t'
      set u_max : ℝ := max s t'
      set a : ℤ := Int.floor u_min
      set b : ℤ := Int.floor u_max + 1
      have hs_mem : s ∈ Set.Icc (a : ℝ) (b : ℝ) :=
        ⟨le_trans (Int.floor_le _) (min_le_left s t'),
         by dsimp [b]; push_cast; exact le_of_lt (lt_of_le_of_lt (le_max_left s t') (Int.lt_floor_add_one _))⟩
      have ht'_mem : t' ∈ Set.Icc (a : ℝ) (b : ℝ) :=
        ⟨le_trans (Int.floor_le _) (min_le_right s t'),
         by dsimp [b]; push_cast; exact le_of_lt (lt_of_le_of_lt (le_max_right s t') (Int.lt_floor_add_one _))⟩
      let ξ : ℝ × ℝ := deriv f (Θ u_min)
      have hDirPos : ∀ m : ℤ, a ≤ m → m < b →
          0 < ξ.1 * ((projXY (plCurve P ((m + 1 : ℤ) : ℝ))).1 - (projXY (plCurve P (m : ℝ))).1) +
              ξ.2 * ((projXY (plCurve P ((m + 1 : ℤ) : ℝ))).2 - (projXY (plCurve P (m : ℝ))).2) := by
        intro m hm_lo hm_hi
        have hm_le_max : m ≤ Int.floor u_max := by omega
        obtain ⟨κ, E, hκ_pos, hE_le, hΔ_eq⟩ := hEdgeTan m
        let θ_m : ℝ := θ₀ + (collarOuterIdx R m : ℝ) * Δθ
        have hθm_eq : θ_m = Θ (m : ℝ) := (hAng_int m).symm
        have hΘmax_sub_min : Θ u_max - Θ u_min < δ_θ := by
          rcases le_total s t' with hle | hle
          · have hmin : u_min = s := min_eq_left hle
            have hmax : u_max = t' := max_eq_right hle
            rw [hmin, hmax]
            rw [abs_lt] at h_ang_diff
            linarith
          · have hmin : u_min = t' := min_eq_right hle
            have hmax : u_max = s := max_eq_left hle
            rw [hmin, hmax]
            rw [abs_lt] at h_ang_diff
            linarith
        have hθm_ub : θ_m < Θ u_min + δ_θ := by
          have h1 : Θ (m : ℝ) ≤ Θ u_max :=
            hAng_mono (le_trans (by exact_mod_cast hm_le_max) (Int.floor_le u_max))
          linarith
        have hθm_lb : Θ u_min - δ_θ < θ_m := by
          have h1 : Θ (a : ℝ) ≤ Θ (m : ℝ) := hAng_mono (by exact_mod_cast hm_lo)
          have h2 : Θ u_min ≤ Θ (a : ℝ) + Δθ := by
            have hub := hAng_ub u_min
            have hint := hAng_int a
            dsimp [Θ, Δθ, a] at hint ⊢
            push_cast at hub
            linarith [show ((collarOuterIdx R (Int.floor u_min) : ℝ) + 1) * (Real.pi / (3 * (R : ℝ))) =
              (collarOuterIdx R (Int.floor u_min) : ℝ) * (Real.pi / (3 * (R : ℝ))) +
                Real.pi / (3 * (R : ℝ)) by ring]
          linarith
        have hθm_dist : |θ_m - Θ u_min| < δ_θ := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hξ_sq : c_xy ^ 2 ≤ ξ.1 ^ 2 + ξ.2 ^ 2 := hSpeedXY (Θ u_min)
        have hξ_norm : ‖ξ‖ ≤ M_K := hDf_le (Θ u_min)
        let δf : ℝ × ℝ := deriv f θ_m - ξ
        have hδf_norm : ‖δf‖ ≤ M_2 * δ_θ := by
          calc ‖δf‖
              ≤ M_2 * |θ_m - Θ u_min| := hLipDf θ_m (Θ u_min)
            _ ≤ M_2 * δ_θ := by gcongr
        have h_dot_δf : |ξ.1 * δf.1 + ξ.2 * δf.2| ≤ c_xy ^ 2 / 4 := by
          calc |ξ.1 * δf.1 + ξ.2 * δf.2|
              ≤ 2 * ‖ξ‖ * ‖δf‖ := h_dot_abs ξ δf
            _ ≤ 2 * M_K * (M_2 * δ_θ) := by gcongr
            _ ≤ c_xy ^ 2 / 4 := by linarith
        have h_dot_E : |ξ.1 * E.1 + ξ.2 * E.2| < c_xy ^ 2 / 4 := by
          have h1 : |ξ.1 * E.1 + ξ.2 * E.2| ≤ 4 * M_K * M_2 / (R : ℝ) := by
            calc |ξ.1 * E.1 + ξ.2 * E.2|
                ≤ 2 * ‖ξ‖ * ‖E‖ := h_dot_abs ξ E
              _ ≤ 2 * M_K * (2 * M_2 / (R : ℝ)) := by gcongr
              _ = 4 * M_K * M_2 / (R : ℝ) := by ring
          have h2 : 4 * M_K * M_2 / (R : ℝ) < c_xy ^ 2 / 4 := by
            rw [div_lt_iff₀ hR_pos]; linarith
          exact lt_of_le_of_lt h1 h2
        have hΔ1 : (projXY (plCurve P ((m + 1 : ℤ) : ℝ))).1 - (projXY (plCurve P (m : ℝ))).1 =
            κ * (ξ.1 + δf.1 + E.1) := by
          have hfst := congrArg Prod.fst hΔ_eq
          dsimp [δf] at hfst ⊢
          linarith
        have hΔ2 : (projXY (plCurve P ((m + 1 : ℤ) : ℝ))).2 - (projXY (plCurve P (m : ℝ))).2 =
            κ * (ξ.2 + δf.2 + E.2) := by
          have hsnd := congrArg Prod.snd hΔ_eq
          dsimp [δf] at hsnd ⊢
          linarith
        rw [hΔ1, hΔ2]
        have h_lb1 : -(c_xy ^ 2 / 4) ≤ ξ.1 * δf.1 + ξ.2 * δf.2 := (abs_le.mp h_dot_δf).1
        have h_lb2 : -(c_xy ^ 2 / 4) < ξ.1 * E.1 + ξ.2 * E.2 := (abs_lt.mp h_dot_E).1
        have hcxy_sq_pos : 0 < c_xy ^ 2 := by positivity
        have h_inner_pos : 0 < (ξ.1 ^ 2 + ξ.2 ^ 2) + (ξ.1 * δf.1 + ξ.2 * δf.2) +
            (ξ.1 * E.1 + ξ.2 * E.2) := by linarith
        have h_eq_prod : ξ.1 * (κ * (ξ.1 + δf.1 + E.1)) + ξ.2 * (κ * (ξ.2 + δf.2 + E.2)) =
            κ * ((ξ.1 ^ 2 + ξ.2 ^ 2) + (ξ.1 * δf.1 + ξ.2 * δf.2) +
              (ξ.1 * E.1 + ξ.2 * E.2)) := by ring
        rw [h_eq_prod]
        exact mul_pos hκ_pos h_inner_pos

      have hInj := hLocalInj ξ a b hDirPos
      have hst'_eq : (projXY ∘ plCurve P) s = (projXY ∘ plCurve P) t' := by
        dsimp [Function.comp]
        rw [hPper t p, hst_eq]
      have hs_eq_t' : s = t' := hInj hs_mem ht'_mem hst'_eq
      exact ⟨p, by dsimp [t'] at hs_eq_t'; linarith⟩
    · right
      rcases hcr_cases with ⟨hs_u, ht_o⟩ | ⟨hs_o, ht_u⟩
      · obtain ⟨hs_eq, ht_eq⟩ := hCrossWin s t r p₁ p₂ hs_u ht_o hst_eq
        exact ⟨_, _, hs_eq, ht_eq⟩
      · obtain ⟨ht_eq, hs_eq⟩ := hCrossWin t s r p₂ p₁ ht_u hs_o hst_eq.symm
        exact ⟨_, _, hs_eq, ht_eq⟩

  
  refine ⟨hPlen_ge3, hProj.1, hEdgeNe, ?_, τ_PL, hτPL_mono, ?_, hτPL_not_int, ?_, ?_, hCrossPL⟩
  · 
    intro j t hjt_eq
    rcases hDouble (j : ℝ) t hjt_eq with ⟨m, hm⟩ | ⟨k₁, _, hjk₁, _⟩
    · exact ⟨m, hm⟩
    · exact False.elim (hτPL_not_int k₁ j hjk₁.symm)
  · 
    intro k
    have h := hτPL_per_all k 1
    have hk_eq : k + (2 * D.length : ℕ) = k + (2 * (n : ℤ)) * 1 := by
      dsimp [n]; push_cast; ring
    rw [hk_eq, h]
    ring
  · 
    intro j k s hs t ht hst_eq
    rcases hDouble s t hst_eq with ⟨m, hm⟩ | ⟨k₁, _, rfl, _⟩
    · exact ⟨m, hm⟩
    · have hj_lt : j < k₁ := hτPL_mono.lt_iff_lt.mp hs.1
      have hk₁_lt : k₁ < j + 1 := hτPL_mono.lt_iff_lt.mp hs.2
      omega
  · 
    intro j k s hs hsk_eq
    rcases hDouble s (τ_PL k) hsk_eq with ⟨m, hm⟩ | ⟨k₁, _, rfl, _⟩
    · have hs_eq : s = τ_PL (k + (2 * (n : ℤ)) * m) := by
        rw [hτPL_per_all k m]; linarith
      rw [hs_eq] at hs
      have hj_lt : j < k + (2 * (n : ℤ)) * m := hτPL_mono.lt_iff_lt.mp hs.1
      have hk_lt : k + (2 * (n : ℤ)) * m < j + 1 := hτPL_mono.lt_iff_lt.mp hs.2
      omega
    · have hj_lt : j < k₁ := hτPL_mono.lt_iff_lt.mp hs.1
      have hk₁_lt : k₁ < j + 1 := hτPL_mono.lt_iff_lt.mp hs.2
      omega


theorem hex_polar_ring_and_triangle_bounds (R : ℕ) (hR : 2 ≤ R) :
    (∀ v < hexPolarNumIntVerts R, hexPolarPoint R 0 v ∈ openDisk2 1) ∧
    (∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → hexPolarPoint R 0 w ∈ circle1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ R → ∀ m < 6 * j,
      hexPolarPoint R 0 (hexPolarRingStart j + m) =
        (((j : ℝ) / (R : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))),
         ((j : ℝ) / (R : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))))) ∧
    (∀ t ∈ hexPolarTriangles R,
      t.1 < hexPolarNumVerts R ∧
      t.2.1 < hexPolarNumVerts R ∧
      t.2.2 < hexPolarNumVerts R ∧
      List.Nodup [t.1, t.2.1, t.2.2] ∧
      1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 t.2.1 - hexPolarPoint R 0 t.1) ∧
      polarRadius (hexPolarPoint R 0 t.2.1 - hexPolarPoint R 0 t.1) ≤ 3 / (2 * (R : ℝ)) ∧
      1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 t.2.2 - hexPolarPoint R 0 t.2.1) ∧
      polarRadius (hexPolarPoint R 0 t.2.2 - hexPolarPoint R 0 t.2.1) ≤ 3 / (2 * (R : ℝ)) ∧
      1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 t.1 - hexPolarPoint R 0 t.2.2) ∧
      polarRadius (hexPolarPoint R 0 t.1 - hexPolarPoint R 0 t.2.2) ≤ 3 / (2 * (R : ℝ)) ∧
      3 / (4 * (R : ℝ) ^ 2) ≤
        ((hexPolarPoint R 0 t.2.1).1 - (hexPolarPoint R 0 t.1).1) *
          ((hexPolarPoint R 0 t.2.2).2 - (hexPolarPoint R 0 t.1).2) -
        ((hexPolarPoint R 0 t.2.1).2 - (hexPolarPoint R 0 t.1).2) *
          ((hexPolarPoint R 0 t.2.2).1 - (hexPolarPoint R 0 t.1).1)) :=
by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < R := by omega
    exact Nat.cast_pos.mpr this
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hR_sq_pos : (0 : ℝ) < (R : ℝ) ^ 2 := sq_pos_of_pos hR_pos

  have h_rs_succ : ∀ j : ℕ, 1 ≤ j → hexPolarRingStart (j + 1) = hexPolarRingStart j + 6 * j := by
    intro j hj
    rcases j with _ | k
    · omega
    · unfold hexPolarRingStart
      have h1 : k + 1 + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ 0 := by omega
      rw [if_neg h1, if_neg h2]
      have s1 : k + 1 + 1 - 1 = k + 1 := by omega
      have s2 : k + 1 - 1 = k := by omega
      rw [s1, s2]
      ring

  have h_rs_mono : ∀ a b : ℕ, a ≤ b → hexPolarRingStart a ≤ hexPolarRingStart b := by
    intro a b hab
    rcases a with _ | a'
    · simp [hexPolarRingStart]
    · rcases b with _ | b'
      · omega
      · unfold hexPolarRingStart
        have ha : a' + 1 ≠ 0 := by omega
        have hb : b' + 1 ≠ 0 := by omega
        rw [if_neg ha, if_neg hb]
        have sa : a' + 1 - 1 = a' := by omega
        have sb : b' + 1 - 1 = b' := by omega
        rw [sa, sb]
        have hab' : a' ≤ b' := by omega
        have hmul : 3 * a' * (a' + 1) ≤ 3 * b' * (b' + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hab') (by omega)
        omega

  have h_rs_R : hexPolarRingStart R = hexPolarNumIntVerts R := by
    unfold hexPolarRingStart hexPolarNumIntVerts
    rw [if_neg (by omega : R ≠ 0)]
    ring

  have h_rs_R1 : hexPolarRingStart (R + 1) = hexPolarNumVerts R := by
    unfold hexPolarRingStart hexPolarNumVerts
    rw [if_neg (by omega : R + 1 ≠ 0)]
    have s : R + 1 - 1 = R := by omega
    rw [s]

  have h_mem_take : ∀ (l : List ℕ) (n a : ℕ), a ∈ l.take n →
      ∃ (i : ℕ) (hi : i < l.length), i < n ∧ l[i]'hi = a := by
    intro l
    induction l with
    | nil =>
        intro n a ha
        simp at ha
    | cons hd tl ih =>
        intro n a ha
        cases n with
        | zero => simp at ha
        | succ n =>
            simp only [List.take_succ_cons, List.mem_cons] at ha
            rcases ha with rfl | hmem
            · exact ⟨0, by simp, by omega, rfl⟩
            · obtain ⟨i, hitl, hin, rfl⟩ := ih n a hmem
              exact ⟨i + 1, by simp [hitl], by omega, rfl⟩

  have h_ring_of : ∀ j : ℕ, 1 ≤ j → j ≤ R → ∀ m < 6 * j,
      hexPolarRingOf R (hexPolarRingStart j + m) = j := by
    intro j hj1 hjR m hm
    set u := hexPolarRingStart j + m
    have hu_lt : u < hexPolarRingStart (j + 1) := by
      rw [h_rs_succ j hj1]
      omega
    unfold hexPolarRingOf
    set xs := (List.range R).map (· + 1)
    set p : ℕ → Bool := fun i => decide (u < hexPolarRingStart (i + 1))
    have hlen : xs.length = R := by simp [xs]
    have hidx : j - 1 < xs.length := by omega
    have h_split : xs = xs.take (j - 1) ++ xs[j - 1] :: xs.drop j := by
      have h1 := (List.take_append_drop (j - 1) xs).symm
      have h2 : xs.drop (j - 1) = xs[j - 1] :: xs.drop (j - 1 + 1) :=
        List.drop_eq_getElem_cons hidx
      have hj_eq : j - 1 + 1 = j := by omega
      rw [hj_eq] at h2
      rw [h2] at h1
      exact h1
    have h_elem : xs[j - 1] = j := by
      simp only [xs, List.getElem_map, List.getElem_range]
      omega
    rw [h_elem] at h_split
    have hp_j : p j = true := decide_eq_true hu_lt
    have hp_pre : ∀ a ∈ xs.take (j - 1), (!p a) = true := by
      intro a ha
      obtain ⟨i, hi_len, hi_lt, rfl⟩ := h_mem_take xs (j - 1) a ha
      have ha_val : xs[i] = i + 1 := by
        simp only [xs, List.getElem_map, List.getElem_range]
      rw [ha_val]
      have hi_le : i + 1 + 1 ≤ j := by omega
      have h_le_u : hexPolarRingStart (i + 1 + 1) ≤ u :=
        le_trans (h_rs_mono _ _ hi_le) (by omega)
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      exact h_le_u
    have h_find : xs.find? p = some j :=
      List.find?_eq_some_iff_append.mpr ⟨hp_j, xs.take (j - 1), xs.drop j, h_split, hp_pre⟩
    change (xs.find? p).getD 0 = j
    rw [h_find]
    rfl

  have hRing : ∀ j : ℕ, 1 ≤ j → j ≤ R → ∀ m < 6 * j,
      hexPolarPoint R 0 (hexPolarRingStart j + m) =
        (((j : ℝ) / (R : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))),
         ((j : ℝ) / (R : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) := by
    intro j hj1 hjR m hm
    set u := hexPolarRingStart j + m
    have hu_pos : 1 ≤ u := by
      have h1 : 1 ≤ hexPolarRingStart j := by
        simpa [hexPolarRingStart] using h_rs_mono 1 j hj1
      omega
    have hu_lt : u < hexPolarNumVerts R := by
      rw [← h_rs_R1]
      calc u < hexPolarRingStart j + 6 * j := by omega
        _ = hexPolarRingStart (j + 1) := (h_rs_succ j hj1).symm
        _ ≤ hexPolarRingStart (R + 1) := h_rs_mono (j + 1) (R + 1) (by omega)
    have h_guard : ¬ (u = 0 ∨ hexPolarNumVerts R ≤ u) := by omega
    unfold hexPolarPoint
    rw [if_neg h_guard]
    dsimp only
    rw [h_ring_of j hj1 hjR m hm, Nat.add_sub_cancel_left, zero_add]

  have h_shell_decomp : ∀ k u : ℕ, 1 ≤ u → u < hexPolarRingStart (k + 1) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ m < 6 * j, u = hexPolarRingStart j + m := by
    intro k
    induction k with
    | zero =>
        intro u hu1 hult
        simp [hexPolarRingStart] at hult
        omega
    | succ k ih =>
        intro u hu1 hult
        by_cases hlt : u < hexPolarRingStart (k + 1)
        · obtain ⟨j, hj1, hjk, m, hm, rfl⟩ := ih u hu1 hlt
          exact ⟨j, hj1, by omega, m, hm, rfl⟩
        · rw [h_rs_succ (k + 1) (by omega)] at hult
          refine ⟨k + 1, by omega, le_refl _, u - hexPolarRingStart (k + 1), by omega, by omega⟩

  have hInt : ∀ v < hexPolarNumIntVerts R, hexPolarPoint R 0 v ∈ openDisk2 1 := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      unfold hexPolarPoint openDisk2
      simp
    · have hv1 : 1 ≤ v := by omega
      have hv_rs : v < hexPolarRingStart ((R - 1) + 1) := by
        have hsub : R - 1 + 1 = R := by omega
        rw [hsub, h_rs_R]
        exact hv
      obtain ⟨j, hj1, hjR1, m, hm, rfl⟩ := h_shell_decomp (R - 1) v hv1 hv_rs
      have hjR : j ≤ R := by omega
      unfold openDisk2
      simp only [Set.mem_setOf_eq]
      rw [hRing j hj1 hjR m hm]
      dsimp only
      have h_norm : (((j : ℝ) / (R : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) ^ 2 +
          (((j : ℝ) / (R : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))) ^ 2 =
          ((j : ℝ) / (R : ℝ)) ^ 2 := by
        linear_combination (((j : ℝ) / (R : ℝ)) ^ 2) *
          Real.cos_sq_add_sin_sq (2 * Real.pi * (m : ℝ) / (6 * (j : ℝ)))
      rw [h_norm]
      have hj_lt_R : (j : ℝ) < (R : ℝ) := by
        exact_mod_cast (by omega : j < R)
      have h_div_nonneg : (0 : ℝ) ≤ (j : ℝ) / (R : ℝ) := by positivity
      have h_div_lt_one : (j : ℝ) / (R : ℝ) < 1 := (div_lt_one hR_pos).mpr hj_lt_R
      nlinarith

  have hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → hexPolarPoint R 0 w ∈ circle1 := by
    intro w hw1 hw2
    rw [← h_rs_R] at hw1
    rw [← h_rs_R1, h_rs_succ R (by omega)] at hw2
    set m := w - hexPolarRingStart R
    have hm : m < 6 * R := by omega
    have hw_eq : w = hexPolarRingStart R + m := by omega
    unfold circle1
    simp only [Set.mem_setOf_eq]
    rw [hw_eq, hRing R (by omega) (le_refl R) m hm, div_self hR_ne, one_mul, one_mul]
    exact Real.cos_sq_add_sin_sq _

  have h_one_sub_cos : ∀ θ : ℝ,
      1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 ∧
      0 ≤ 1 - Real.cos θ ∧
      1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    intro θ
    have h_double : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have hθ : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [hθ]
      exact Real.cos_two_mul (θ / 2)
    have h_id : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    have h_abs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr h_abs
    refine ⟨h_id, ?_, ?_⟩
    · rw [h_id]
      positivity
    · linarith

  have h_two_mul_sin_lb : ∀ m : ℕ, 1 ≤ m →
      1 ≤ 2 * (m : ℝ) * Real.sin (Real.pi / (6 * (m : ℝ))) := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      norm_num [Real.sin_pi_div_six]
    · have hm2 : 2 ≤ m := by omega
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      set x : ℝ := Real.pi / (6 * (m : ℝ))
      have hx_pos : 0 < x := by positivity
      have h_sin_gt : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx_pos
      have h_mul_gt : 2 * (m : ℝ) * (x - x ^ 3 / 6) < 2 * (m : ℝ) * Real.sin x :=
        mul_lt_mul_of_pos_left h_sin_gt (by positivity)
      have h_alg : 2 * (m : ℝ) * (x - x ^ 3 / 6) =
          (216 * Real.pi * (m : ℝ) ^ 2 - Real.pi ^ 3) / (648 * (m : ℝ) ^ 2) := by
        dsimp only [x]
        field_simp
        ring
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_lt : Real.pi < 4 := Real.pi_lt_four
      have hpi3 : Real.pi ^ 3 < 64 := by nlinarith [sq_nonneg Real.pi]
      have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h_num : 648 * (m : ℝ) ^ 2 ≤ 216 * Real.pi * (m : ℝ) ^ 2 - Real.pi ^ 3 := by
        nlinarith
      have h_one_le : (1 : ℝ) ≤ 2 * (m : ℝ) * (x - x ^ 3 / 6) := by
        rw [h_alg, le_div_iff₀ (by positivity : (0 : ℝ) < 648 * (m : ℝ) ^ 2)]
        linarith
      linarith

  have h_polar_dist_sq : ∀ r₁ r₂ α₁ α₂ : ℝ,
      (r₂ * Real.cos α₂ - r₁ * Real.cos α₁) ^ 2 + (r₂ * Real.sin α₂ - r₁ * Real.sin α₁) ^ 2 =
        (r₂ - r₁) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (α₂ - α₁)) := by
    intro r₁ r₂ α₁ α₂
    rw [Real.cos_sub]
    linear_combination (r₁ ^ 2) * Real.cos_sq_add_sin_sq α₁ + (r₂ ^ 2) * Real.cos_sq_add_sin_sq α₂

  have hChord : ∀ (m : ℕ), 1 ≤ m → ∀ (α : ℝ),
      let p₁ : ℝ × ℝ := (((m : ℝ) / (R : ℝ)) * Real.cos α, ((m : ℝ) / (R : ℝ)) * Real.sin α)
      let p₂ : ℝ × ℝ := (((m : ℝ) / (R : ℝ)) * Real.cos (α + Real.pi / (3 * (m : ℝ))),
                         ((m : ℝ) / (R : ℝ)) * Real.sin (α + Real.pi / (3 * (m : ℝ))))
      1 / (R : ℝ) ≤ polarRadius (p₂ - p₁) ∧ polarRadius (p₂ - p₁) ≤ 3 / (2 * (R : ℝ)) := by
    intro m hm α
    dsimp only
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    set x : ℝ := Real.pi / (6 * (m : ℝ))
    have hx_pos : 0 < x := by positivity
    have hx_lt_pi : x < Real.pi := by
      dsimp only [x]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (m : ℝ))]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi
    unfold polarRadius
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [h_polar_dist_sq]
    have h_ang : α + Real.pi / (3 * (m : ℝ)) - α = Real.pi / (3 * (m : ℝ)) := by ring
    rw [h_ang]
    have h_cos := (h_one_sub_cos (Real.pi / (3 * (m : ℝ)))).1
    have h_half : Real.pi / (3 * (m : ℝ)) / 2 = x := by
      dsimp only [x]
      ring
    rw [h_half] at h_cos
    have h_sq_eq : ((m : ℝ) / (R : ℝ) - (m : ℝ) / (R : ℝ)) ^ 2 +
        2 * ((m : ℝ) / (R : ℝ)) * ((m : ℝ) / (R : ℝ)) * (1 - Real.cos (Real.pi / (3 * (m : ℝ)))) =
        (2 * (m : ℝ) * Real.sin x / (R : ℝ)) ^ 2 := by
      rw [h_cos]
      ring
    rw [h_sq_eq, Real.sqrt_sq (by positivity : 0 ≤ 2 * (m : ℝ) * Real.sin x / (R : ℝ))]
    constructor
    · exact div_le_div_of_nonneg_right (h_two_mul_sin_lb m hm) (le_of_lt hR_pos)
    · have hsin_le : Real.sin x ≤ x := by
        calc Real.sin x ≤ |Real.sin x| := le_abs_self _
          _ ≤ |x| := Real.abs_sin_le_abs
          _ = x := abs_of_pos hx_pos
      have h_num_le : 2 * (m : ℝ) * Real.sin x ≤ 3 / 2 := by
        have h1 : 2 * (m : ℝ) * Real.sin x ≤ 2 * (m : ℝ) * x :=
          mul_le_mul_of_nonneg_left hsin_le (by positivity)
        have h2 : 2 * (m : ℝ) * x = Real.pi / 3 := by
          dsimp only [x]
          field_simp
          ring
        linarith [Real.pi_lt_four]
      calc 2 * (m : ℝ) * Real.sin x / (R : ℝ)
          ≤ (3 / 2) / (R : ℝ) := div_le_div_of_nonneg_right h_num_le (le_of_lt hR_pos)
        _ = 3 / (2 * (R : ℝ)) := by ring

  have hStripEdge : ∀ (j : ℕ), 2 ≤ j → ∀ (α₁ α₂ : ℝ), |α₂ - α₁| ≤ Real.pi / (3 * (j : ℝ)) →
      let p₁ : ℝ × ℝ := ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos α₁,
                         (((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin α₁)
      let p₂ : ℝ × ℝ := (((j : ℝ) / (R : ℝ)) * Real.cos α₂,
                         ((j : ℝ) / (R : ℝ)) * Real.sin α₂)
      1 / (R : ℝ) ≤ polarRadius (p₂ - p₁) ∧ polarRadius (p₂ - p₁) ≤ 3 / (2 * (R : ℝ)) := by
    intro j hj α₁ α₂ hang
    dsimp only
    have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]
      simp
    have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    unfold polarRadius
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [hj_sub, h_polar_dist_sq]
    have h_r_diff : (j : ℝ) / (R : ℝ) - ((j : ℝ) - 1) / (R : ℝ) = 1 / (R : ℝ) := by ring
    rw [h_r_diff]
    obtain ⟨_, h_cos_nn, h_cos_ub⟩ := h_one_sub_cos (α₂ - α₁)
    constructor
    · apply Real.le_sqrt_of_sq_le
      have h_extra : 0 ≤ 2 * (((j : ℝ) - 1) / (R : ℝ)) * ((j : ℝ) / (R : ℝ)) * (1 - Real.cos (α₂ - α₁)) := by
        have : (0 : ℝ) ≤ (j : ℝ) - 1 := by linarith
        positivity
      linarith
    · rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h_rhs_pos : 0 ≤ Real.pi / (3 * (j : ℝ)) := by positivity
      have h_ang_sq : (α₂ - α₁) ^ 2 ≤ (Real.pi / (3 * (j : ℝ))) ^ 2 := by
        apply sq_le_sq.mpr
        rwa [abs_of_nonneg h_rhs_pos]
      have h_cos_bound : 1 - Real.cos (α₂ - α₁) ≤ Real.pi ^ 2 / (18 * (j : ℝ) ^ 2) := by
        calc 1 - Real.cos (α₂ - α₁)
            ≤ (α₂ - α₁) ^ 2 / 2 := h_cos_ub
          _ ≤ (Real.pi / (3 * (j : ℝ))) ^ 2 / 2 := by linarith
          _ = Real.pi ^ 2 / (18 * (j : ℝ) ^ 2) := by ring
      have h_term : 2 * ((j : ℝ) - 1) * (j : ℝ) * (1 - Real.cos (α₂ - α₁)) ≤ Real.pi ^ 2 / 9 := by
        calc 2 * ((j : ℝ) - 1) * (j : ℝ) * (1 - Real.cos (α₂ - α₁))
            ≤ 2 * (j : ℝ) ^ 2 * (1 - Real.cos (α₂ - α₁)) := by nlinarith
          _ ≤ 2 * (j : ℝ) ^ 2 * (Real.pi ^ 2 / (18 * (j : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left h_cos_bound (by positivity)
          _ = Real.pi ^ 2 / 9 := by
              field_simp
              ring
      have h_pi_sq : Real.pi ^ 2 / 9 ≤ 5 / 4 := by
        nlinarith [Real.pi_pos, Real.pi_lt_d2]
      calc (1 / (R : ℝ)) ^ 2 +
            2 * (((j : ℝ) - 1) / (R : ℝ)) * ((j : ℝ) / (R : ℝ)) * (1 - Real.cos (α₂ - α₁))
          = (1 + 2 * ((j : ℝ) - 1) * (j : ℝ) * (1 - Real.cos (α₂ - α₁))) / (R : ℝ) ^ 2 := by ring
        _ ≤ (1 + 5 / 4) / (R : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hR_sq_pos)
            linarith
        _ = (3 / (2 * (R : ℝ))) ^ 2 := by ring

  have h_polar_det : ∀ r₁ r₂ r₃ α₁ α₂ α₃ : ℝ,
      ((r₂ * Real.cos α₂ - r₁ * Real.cos α₁) * (r₃ * Real.sin α₃ - r₁ * Real.sin α₁) -
       (r₂ * Real.sin α₂ - r₁ * Real.sin α₁) * (r₃ * Real.cos α₃ - r₁ * Real.cos α₁)) =
      r₁ * r₂ * Real.sin (α₂ - α₁) + r₂ * r₃ * Real.sin (α₃ - α₂) + r₃ * r₁ * Real.sin (α₁ - α₃) := by
    intro r₁ r₂ r₃ α₁ α₂ α₃
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring

  have hAreaUp : ∀ (j : ℕ), 2 ≤ j → ∀ (k : ℕ), k < j → ∀ (α₀ : ℝ),
      let A : ℝ × ℝ := ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * (k : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))),
                        (((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * (k : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))))
      let B : ℝ × ℝ := (((j : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * (k : ℝ) / (3 * (j : ℝ))),
                        ((j : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * (k : ℝ) / (3 * (j : ℝ))))
      let C : ℝ × ℝ := (((j : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ))),
                        ((j : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ))))
      3 / (4 * (R : ℝ) ^ 2) ≤ (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := by
    intro j hj k hk α₀
    dsimp only
    have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]
      simp
    have hk_succ : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    rw [hj_sub, hk_succ, h_polar_det]
    set α₁ := α₀ + Real.pi * (k : ℝ) / (3 * ((j : ℝ) - 1))
    set α₂ := α₀ + Real.pi * (k : ℝ) / (3 * (j : ℝ))
    set α₃ := α₀ + Real.pi * ((k : ℝ) + 1) / (3 * (j : ℝ))
    set φ₁ := α₁ - α₂
    set φ₂ := α₃ - α₁
    set x := Real.pi / (6 * (j : ℝ))
    have hx_pos : 0 < x := by positivity
    have hx_lt_pi : x < Real.pi := by
      dsimp only [x]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (j : ℝ))]
      nlinarith [Real.pi_pos]
    have hsin_x_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi
    have hd21 : α₂ - α₁ = -φ₁ := by dsimp only [φ₁]; ring
    have hd13 : α₁ - α₃ = -φ₂ := by dsimp only [φ₂]; ring
    have hd32 : α₃ - α₂ = 2 * x := by
      dsimp only [α₂, α₃, x]
      field_simp
      ring
    have h_avg : (φ₁ + φ₂) / 2 = x := by
      dsimp only [φ₁, φ₂]
      linarith [hd32]
    have h_sin_sum : Real.sin φ₁ + Real.sin φ₂ ≤ 2 * Real.sin x := by
      rw [Real.sin_add_sin φ₁ φ₂, h_avg]
      have hcos := Real.cos_le_one ((φ₁ - φ₂) / 2)
      nlinarith
    have h_cos_x_ub := (h_one_sub_cos x).2.2
    have h_jx_ub : (j : ℝ) * (1 - Real.cos x) ≤ 1 / 9 := by
      have h1 : (j : ℝ) * (1 - Real.cos x) ≤ (j : ℝ) * (x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h_cos_x_ub (le_of_lt hj_pos)
      have h2 : (j : ℝ) * (x ^ 2 / 2) = Real.pi ^ 2 / (72 * (j : ℝ)) := by
        dsimp only [x]
        field_simp
        ring
      have h3 : Real.pi ^ 2 / (72 * (j : ℝ)) ≤ 1 / 9 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 72 * (j : ℝ))]
        nlinarith [Real.pi_pos, Real.pi_lt_four]
      linarith
    have h_sin_lb : 1 ≤ 2 * (j : ℝ) * Real.sin x := h_two_mul_sin_lb j (by omega)
    have h_num_lb : (3 / 4 : ℝ) ≤
        (j : ℝ) ^ 2 * Real.sin (2 * x) - ((j : ℝ) - 1) * (j : ℝ) * (Real.sin φ₁ + Real.sin φ₂) := by
      have h_jj1_nn : 0 ≤ ((j : ℝ) - 1) * (j : ℝ) := by positivity
      have h_step1 : (j : ℝ) ^ 2 * (2 * Real.sin x * Real.cos x) -
          ((j : ℝ) - 1) * (j : ℝ) * (2 * Real.sin x) ≤
          (j : ℝ) ^ 2 * Real.sin (2 * x) -
          ((j : ℝ) - 1) * (j : ℝ) * (Real.sin φ₁ + Real.sin φ₂) := by
        rw [Real.sin_two_mul]
        nlinarith
      have h_factor : (j : ℝ) ^ 2 * (2 * Real.sin x * Real.cos x) -
          ((j : ℝ) - 1) * (j : ℝ) * (2 * Real.sin x) =
          (2 * (j : ℝ) * Real.sin x) * (1 - (j : ℝ) * (1 - Real.cos x)) := by ring
      nlinarith
    have h_rhs_eq : (((j : ℝ) - 1) / (R : ℝ)) * ((j : ℝ) / (R : ℝ)) * Real.sin (α₂ - α₁) +
        ((j : ℝ) / (R : ℝ)) * ((j : ℝ) / (R : ℝ)) * Real.sin (α₃ - α₂) +
        ((j : ℝ) / (R : ℝ)) * (((j : ℝ) - 1) / (R : ℝ)) * Real.sin (α₁ - α₃) =
        ((j : ℝ) ^ 2 * Real.sin (2 * x) -
         ((j : ℝ) - 1) * (j : ℝ) * (Real.sin φ₁ + Real.sin φ₂)) / (R : ℝ) ^ 2 := by
      rw [hd21, hd13, hd32, Real.sin_neg, Real.sin_neg]
      ring
    rw [h_rhs_eq]
    calc 3 / (4 * (R : ℝ) ^ 2)
        = (3 / 4) / (R : ℝ) ^ 2 := by ring
      _ ≤ ((j : ℝ) ^ 2 * Real.sin (2 * x) -
           ((j : ℝ) - 1) * (j : ℝ) * (Real.sin φ₁ + Real.sin φ₂)) / (R : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h_num_lb (le_of_lt hR_sq_pos)

  have hAreaDn : ∀ (j : ℕ), 2 ≤ j → ∀ (k : ℕ), k < j - 1 → ∀ (α₀ : ℝ),
      let A : ℝ × ℝ := ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * (k : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))),
                        (((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * (k : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))))
      let B : ℝ × ℝ := (((j : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ))),
                        ((j : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ))))
      let C : ℝ × ℝ := ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))),
                        (((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))))
      3 / (4 * (R : ℝ) ^ 2) ≤ (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := by
    intro j hj k hk α₀
    dsimp only
    set m : ℕ := j - 1
    have hm1 : 1 ≤ m := by omega
    have hj_eq : (j : ℝ) = (m : ℝ) + 1 := by
      have : j = m + 1 := by omega
      exact_mod_cast this
    have hk_lt_m : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk
    have hk_succ : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    change 3 / (4 * (R : ℝ) ^ 2) ≤
      ((((j : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ))) -
        (((m : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * (k : ℝ) / (3 * (m : ℝ))))) *
       ((((m : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (m : ℝ)))) -
        (((m : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * (k : ℝ) / (3 * (m : ℝ))))) -
       (((j : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (j : ℝ))) -
        (((m : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi * (k : ℝ) / (3 * (m : ℝ))))) *
       ((((m : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * ((k + 1 : ℕ) : ℝ) / (3 * (m : ℝ)))) -
        (((m : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi * (k : ℝ) / (3 * (m : ℝ))))))
    rw [hj_eq, hk_succ, h_polar_det]
    set α₁ := α₀ + Real.pi * (k : ℝ) / (3 * (m : ℝ))
    set α₂ := α₀ + Real.pi * ((k : ℝ) + 1) / (3 * ((m : ℝ) + 1))
    set α₃ := α₀ + Real.pi * ((k : ℝ) + 1) / (3 * (m : ℝ))
    set ψ₁ := α₂ - α₁
    set ψ₂ := α₃ - α₂
    set y := Real.pi / (6 * (m : ℝ))
    have h_sum_ψ : ψ₁ + ψ₂ = 2 * y := by
      dsimp only [ψ₁, ψ₂, α₁, α₃, y]
      field_simp
      ring
    have hψ₁_eq : ψ₁ = Real.pi * ((m : ℝ) - (k : ℝ)) / (3 * ((m : ℝ) + 1) * (m : ℝ)) := by
      dsimp only [ψ₁, α₁, α₂]
      field_simp
      ring
    have hψ₂_eq : ψ₂ = Real.pi * ((k : ℝ) + 1) / (3 * ((m : ℝ) + 1) * (m : ℝ)) := by
      dsimp only [ψ₂, α₂, α₃]
      field_simp
      ring
    have hψ₁_pos : 0 < ψ₁ := by
      rw [hψ₁_eq]
      have : 0 < (m : ℝ) - (k : ℝ) := by linarith
      positivity
    have hψ₂_pos : 0 < ψ₂ := by
      rw [hψ₂_eq]
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      positivity
    have h2y_lt_pi : 2 * y < Real.pi := by
      have h_eq : 2 * y = Real.pi / (3 * (m : ℝ)) := by dsimp only [y]; ring
      rw [h_eq, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (m : ℝ))]
      nlinarith [Real.pi_pos]
    have hψ₁_lt_pi : ψ₁ < Real.pi := by linarith
    have hψ₂_lt_pi : ψ₂ < Real.pi := by linarith
    have hsin_ψ₁_pos : 0 < Real.sin ψ₁ := Real.sin_pos_of_pos_of_lt_pi hψ₁_pos hψ₁_lt_pi
    have hsin_ψ₂_pos : 0 < Real.sin ψ₂ := Real.sin_pos_of_pos_of_lt_pi hψ₂_pos hψ₂_lt_pi
    have h_subadd : Real.sin (ψ₁ + ψ₂) ≤ Real.sin ψ₁ + Real.sin ψ₂ := by
      rw [Real.sin_add]
      have hc1 := Real.cos_le_one ψ₁
      have hc2 := Real.cos_le_one ψ₂
      nlinarith
    have hd13 : α₁ - α₃ = -(ψ₁ + ψ₂) := by
      dsimp only [ψ₁, ψ₂]
      ring
    have h_cos_y : 7 / 9 ≤ Real.cos y := by
      have hub := (h_one_sub_cos y).2.2
      have hy_sq : y ^ 2 / 2 ≤ 2 / 9 := by
        dsimp only [y]
        have h1 : (Real.pi / (6 * (m : ℝ))) ^ 2 / 2 = Real.pi ^ 2 / (72 * (m : ℝ) ^ 2) := by ring
        rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 72 * (m : ℝ) ^ 2)]
        have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith [Real.pi_pos, Real.pi_lt_four]
      linarith
    have h_sin_y : 1 ≤ 2 * (m : ℝ) * Real.sin y := h_two_mul_sin_lb m hm1
    have h_2y_sin : (3 / 4 : ℝ) ≤ (m : ℝ) * Real.sin (2 * y) := by
      have h_eq : (m : ℝ) * Real.sin (2 * y) = (2 * (m : ℝ) * Real.sin y) * Real.cos y := by
        rw [Real.sin_two_mul]
        ring
      nlinarith
    have h_num_lb : (3 / 4 : ℝ) ≤
        (m : ℝ) * ((m : ℝ) + 1) * (Real.sin ψ₁ + Real.sin ψ₂) -
        (m : ℝ) ^ 2 * Real.sin (ψ₁ + ψ₂) := by
      have h_mm1 : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) := by positivity
      have h_step : (m : ℝ) * Real.sin (ψ₁ + ψ₂) ≤
          (m : ℝ) * ((m : ℝ) + 1) * (Real.sin ψ₁ + Real.sin ψ₂) -
          (m : ℝ) ^ 2 * Real.sin (ψ₁ + ψ₂) := by
        nlinarith
      rw [← h_sum_ψ] at h_2y_sin
      linarith
    have h_rhs_eq : ((m : ℝ) / (R : ℝ)) * (((m : ℝ) + 1) / (R : ℝ)) * Real.sin ψ₁ +
        (((m : ℝ) + 1) / (R : ℝ)) * ((m : ℝ) / (R : ℝ)) * Real.sin ψ₂ +
        ((m : ℝ) / (R : ℝ)) * ((m : ℝ) / (R : ℝ)) * Real.sin (α₁ - α₃) =
        ((m : ℝ) * ((m : ℝ) + 1) * (Real.sin ψ₁ + Real.sin ψ₂) -
         (m : ℝ) ^ 2 * Real.sin (ψ₁ + ψ₂)) / (R : ℝ) ^ 2 := by
      rw [hd13, Real.sin_neg]
      ring
    change 3 / (4 * (R : ℝ) ^ 2) ≤
      ((m : ℝ) / (R : ℝ)) * (((m : ℝ) + 1) / (R : ℝ)) * Real.sin ψ₁ +
      (((m : ℝ) + 1) / (R : ℝ)) * ((m : ℝ) / (R : ℝ)) * Real.sin ψ₂ +
      ((m : ℝ) / (R : ℝ)) * ((m : ℝ) / (R : ℝ)) * Real.sin (α₁ - α₃)
    rw [h_rhs_eq]
    calc 3 / (4 * (R : ℝ) ^ 2)
        = (3 / 4) / (R : ℝ) ^ 2 := by ring
      _ ≤ ((m : ℝ) * ((m : ℝ) + 1) * (Real.sin ψ₁ + Real.sin ψ₂) -
           (m : ℝ) ^ 2 * Real.sin (ψ₁ + ψ₂)) / (R : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h_num_lb (le_of_lt hR_sq_pos)

  have hWrap : ∀ (m : ℕ), 1 ≤ m → m ≤ R → ∀ (s k : ℕ),
      let u := hexPolarRingStart m + (m * s + k) % (6 * m)
      u < hexPolarNumVerts R ∧
      hexPolarPoint R 0 u =
        (((m : ℝ) / (R : ℝ)) * Real.cos (Real.pi * (s : ℝ) / 3 + Real.pi * (k : ℝ) / (3 * (m : ℝ))),
         ((m : ℝ) / (R : ℝ)) * Real.sin (Real.pi * (s : ℝ) / 3 + Real.pi * (k : ℝ) / (3 * (m : ℝ)))) := by
    intro m hm1 hmR s k
    dsimp only
    set r := (m * s + k) % (6 * m)
    set q := (m * s + k) / (6 * m)
    have hr_lt : r < 6 * m := Nat.mod_lt _ (by omega)
    have hu_lt : hexPolarRingStart m + r < hexPolarNumVerts R := by
      rw [← h_rs_R1]
      calc hexPolarRingStart m + r
          < hexPolarRingStart m + 6 * m := by omega
        _ = hexPolarRingStart (m + 1) := (h_rs_succ m hm1).symm
        _ ≤ hexPolarRingStart (R + 1) := h_rs_mono (m + 1) (R + 1) (by omega)
    refine ⟨hu_lt, ?_⟩
    rw [hRing m hm1 hmR r hr_lt]
    have h_div_mod : 6 * m * q + r = m * s + k := Nat.div_add_mod (m * s + k) (6 * m)
    have h_div_mod_real : 6 * (m : ℝ) * (q : ℝ) + (r : ℝ) = (m : ℝ) * (s : ℝ) + (k : ℝ) := by
      exact_mod_cast h_div_mod
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have h_ang : Real.pi * (s : ℝ) / 3 + Real.pi * (k : ℝ) / (3 * (m : ℝ)) =
        2 * Real.pi * (r : ℝ) / (6 * (m : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
      have h_key : (m : ℝ) * (s : ℝ) + (k : ℝ) = (r : ℝ) + 6 * (m : ℝ) * (q : ℝ) := by linarith
      calc Real.pi * (s : ℝ) / 3 + Real.pi * (k : ℝ) / (3 * (m : ℝ))
          = 2 * Real.pi * ((m : ℝ) * (s : ℝ) + (k : ℝ)) / (6 * (m : ℝ)) := by
              field_simp
              ring
        _ = 2 * Real.pi * ((r : ℝ) + 6 * (m : ℝ) * (q : ℝ)) / (6 * (m : ℝ)) := by rw [h_key]
        _ = 2 * Real.pi * (r : ℝ) / (6 * (m : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
              field_simp
    rw [← Real.cos_add_nat_mul_two_pi (2 * Real.pi * (r : ℝ) / (6 * (m : ℝ))) q,
        ← Real.sin_add_nat_mul_two_pi (2 * Real.pi * (r : ℝ) / (6 * (m : ℝ))) q,
        ← h_ang]

  have hRadSymm : ∀ p q : ℝ × ℝ, polarRadius (p - q) = polarRadius (q - p) := by
    intro p q
    unfold polarRadius
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring

  have hNodup : ∀ u₁ u₂ u₃ : ℕ,
      3 / (4 * (R : ℝ) ^ 2) ≤
        ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 u₁).1) *
          ((hexPolarPoint R 0 u₃).2 - (hexPolarPoint R 0 u₁).2) -
        ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 u₁).2) *
          ((hexPolarPoint R 0 u₃).1 - (hexPolarPoint R 0 u₁).1) →
      List.Nodup [u₁, u₂, u₃] := by
    intro u₁ u₂ u₃ hdet
    have hpos : (0 : ℝ) < 3 / (4 * (R : ℝ) ^ 2) := by positivity
    rw [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro rfl
      have h0 : ((hexPolarPoint R 0 u₁).1 - (hexPolarPoint R 0 u₁).1) *
            ((hexPolarPoint R 0 u₃).2 - (hexPolarPoint R 0 u₁).2) -
          ((hexPolarPoint R 0 u₁).2 - (hexPolarPoint R 0 u₁).2) *
            ((hexPolarPoint R 0 u₃).1 - (hexPolarPoint R 0 u₁).1) = 0 := by ring
      linarith
    · rintro rfl
      have h0 : ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 u₁).1) *
            ((hexPolarPoint R 0 u₁).2 - (hexPolarPoint R 0 u₁).2) -
          ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 u₁).2) *
            ((hexPolarPoint R 0 u₁).1 - (hexPolarPoint R 0 u₁).1) = 0 := by ring
      linarith
    · rw [List.nodup_cons, List.mem_singleton]
      refine ⟨?_, List.nodup_singleton _⟩
      rintro rfl
      have h0 : ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 u₁).1) *
            ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 u₁).2) -
          ((hexPolarPoint R 0 u₂).2 - (hexPolarPoint R 0 u₁).2) *
            ((hexPolarPoint R 0 u₂).1 - (hexPolarPoint R 0 u₁).1) = 0 := by ring
      linarith

  refine ⟨hInt, hBdy, hRing, ?_⟩
  intro t ht
  unfold hexPolarTriangles at ht
  rw [if_neg (by omega : R ≠ 0)] at ht
  dsimp only at ht
  rw [List.mem_append] at ht
  rcases ht with hfan | hstrips
  · rw [List.mem_map] at hfan
    rcases hfan with ⟨s, hs_mem, rfl⟩
    rw [List.mem_range] at hs_mem
    dsimp only
    have hs_eq : 1 + s = hexPolarRingStart 1 + (1 * s + 0) % (6 * 1) := by
      simp [hexPolarRingStart, Nat.mod_eq_of_lt hs_mem]
    have hs1_eq : 1 + (s + 1) % 6 = hexPolarRingStart 1 + (1 * s + 1) % (6 * 1) := by
      simp [hexPolarRingStart]
    obtain ⟨hv2, hp2⟩ := hWrap 1 (le_refl 1) (by omega) s 0
    obtain ⟨hv3, hp3⟩ := hWrap 1 (le_refl 1) (by omega) s 1
    rw [← hs_eq] at hv2 hp2
    rw [← hs1_eq] at hv3 hp3
    set α₀ : ℝ := Real.pi * (s : ℝ) / 3
    have hp2' : hexPolarPoint R 0 (1 + s) =
        (((1 : ℝ) / (R : ℝ)) * Real.cos α₀, ((1 : ℝ) / (R : ℝ)) * Real.sin α₀) := by
      rw [hp2]
      have ha : Real.pi * (s : ℝ) / 3 + Real.pi * ((0 : ℕ) : ℝ) / (3 * ((1 : ℕ) : ℝ)) = α₀ := by
        dsimp only [α₀]; push_cast; ring
      rw [ha]
      push_cast
      rfl
    have hp3' : hexPolarPoint R 0 (1 + (s + 1) % 6) =
        (((1 : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi / 3),
         ((1 : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi / 3)) := by
      rw [hp3]
      have ha : Real.pi * (s : ℝ) / 3 + Real.pi * ((1 : ℕ) : ℝ) / (3 * ((1 : ℕ) : ℝ)) =
          α₀ + Real.pi / 3 := by
        dsimp only [α₀]; push_cast; ring
      rw [ha]
      push_cast
      rfl
    have hp1 : hexPolarPoint R 0 0 = (0, 0) := by
      unfold hexPolarPoint
      simp
    have hv1 : 0 < hexPolarNumVerts R := by
      unfold hexPolarNumVerts
      omega
    have h_rad_one : ∀ θ : ℝ,
        polarRadius ((((1 : ℝ) / (R : ℝ)) * Real.cos θ, ((1 : ℝ) / (R : ℝ)) * Real.sin θ) - (0, 0)) =
          1 / (R : ℝ) := by
      intro θ
      unfold polarRadius
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
      have h_sq : (((1 : ℝ) / (R : ℝ)) * Real.cos θ) ^ 2 + (((1 : ℝ) / (R : ℝ)) * Real.sin θ) ^ 2 =
          (1 / (R : ℝ)) ^ 2 := by
        linear_combination ((1 / (R : ℝ)) ^ 2) * Real.cos_sq_add_sin_sq θ
      rw [h_sq, Real.sqrt_sq (by positivity)]
    have h_one_le_three_halves : 1 / (R : ℝ) ≤ 3 / (2 * (R : ℝ)) := by
      have hdiff : 3 / (2 * (R : ℝ)) - 1 / (R : ℝ) = 1 / (2 * (R : ℝ)) := by ring
      have hpos : (0 : ℝ) < 1 / (2 * (R : ℝ)) := by positivity
      linarith
    have he23 : 1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (1 + (s + 1) % 6) - hexPolarPoint R 0 (1 + s)) ∧
        polarRadius (hexPolarPoint R 0 (1 + (s + 1) % 6) - hexPolarPoint R 0 (1 + s)) ≤ 3 / (2 * (R : ℝ)) := by
      have hc := hChord 1 (le_refl 1) α₀
      dsimp only at hc
      have ha : α₀ + Real.pi / (3 * ((1 : ℕ) : ℝ)) = α₀ + Real.pi / 3 := by push_cast; ring
      rw [ha] at hc
      push_cast at hc
      rwa [hp3', hp2']
    have h_det_fan : 3 / (4 * (R : ℝ) ^ 2) ≤
        ((hexPolarPoint R 0 (1 + s)).1 - (hexPolarPoint R 0 0).1) *
          ((hexPolarPoint R 0 (1 + (s + 1) % 6)).2 - (hexPolarPoint R 0 0).2) -
        ((hexPolarPoint R 0 (1 + s)).2 - (hexPolarPoint R 0 0).2) *
          ((hexPolarPoint R 0 (1 + (s + 1) % 6)).1 - (hexPolarPoint R 0 0).1) := by
      rw [hp1, hp2', hp3']
      dsimp only
      have h_trig : (((1 : ℝ) / (R : ℝ)) * Real.cos α₀ - 0) *
            (((1 : ℝ) / (R : ℝ)) * Real.sin (α₀ + Real.pi / 3) - 0) -
          (((1 : ℝ) / (R : ℝ)) * Real.sin α₀ - 0) *
            (((1 : ℝ) / (R : ℝ)) * Real.cos (α₀ + Real.pi / 3) - 0) =
          Real.sin (Real.pi / 3) / (R : ℝ) ^ 2 := by
        have hsub : Real.pi / 3 = (α₀ + Real.pi / 3) - α₀ := by ring
        conv_rhs => rw [hsub, Real.sin_sub]
        ring
      rw [h_trig, Real.sin_pi_div_three]
      have h_sqrt3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
        apply Real.le_sqrt_of_sq_le
        norm_num
      calc 3 / (4 * (R : ℝ) ^ 2)
          = ((3 / 2) / 2) / (R : ℝ) ^ 2 := by ring
        _ ≤ (Real.sqrt 3 / 2) / (R : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hR_sq_pos)
            linarith
    refine ⟨hv1, hv2, hv3, hNodup 0 (1 + s) (1 + (s + 1) % 6) h_det_fan,
      ?_, ?_, he23.1, he23.2, ?_, ?_, h_det_fan⟩
    · rw [hp2', hp1, h_rad_one]
    · rw [hp2', hp1, h_rad_one]
      exact h_one_le_three_halves
    · rw [hRadSymm, hp3', hp1, h_rad_one]
    · rw [hRadSymm, hp3', hp1, h_rad_one]
      exact h_one_le_three_halves
  · rw [List.mem_flatMap] at hstrips
    rcases hstrips with ⟨j, hj_mem, hs_flat⟩
    rw [List.mem_map] at hj_mem
    rcases hj_mem with ⟨d, hd_mem, hdj⟩
    rw [List.mem_range] at hd_mem
    have hj2 : 2 ≤ j := by omega
    have hjR : j ≤ R := by omega
    rw [List.mem_flatMap] at hs_flat
    rcases hs_flat with ⟨s, hs_mem, htri_mem⟩
    rw [List.mem_range] at hs_mem
    rw [List.mem_append] at htri_mem
    set inV : ℕ → ℕ := fun n => hexPolarRingStart (j - 1) + ((j - 1) * s + n) % (6 * (j - 1))
    set outV : ℕ → ℕ := fun n => hexPolarRingStart j + (j * s + n) % (6 * j)
    set α₀ : ℝ := Real.pi * (s : ℝ) / 3
    set α_in : ℕ → ℝ := fun n => α₀ + Real.pi * (n : ℝ) / (3 * ((j - 1 : ℕ) : ℝ))
    set α_out : ℕ → ℝ := fun n => α₀ + Real.pi * (n : ℝ) / (3 * (j : ℝ))
    have h_inV : ∀ n : ℕ, inV n < hexPolarNumVerts R ∧
        hexPolarPoint R 0 (inV n) =
          ((((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.cos (α_in n),
           (((j - 1 : ℕ) : ℝ) / (R : ℝ)) * Real.sin (α_in n)) :=
      fun n => hWrap (j - 1) (by omega) (by omega) s n
    have h_outV : ∀ n : ℕ, outV n < hexPolarNumVerts R ∧
        hexPolarPoint R 0 (outV n) =
          (((j : ℝ) / (R : ℝ)) * Real.cos (α_out n),
           ((j : ℝ) / (R : ℝ)) * Real.sin (α_out n)) :=
      fun n => hWrap j (by omega) hjR s n
    have hAngSame : ∀ n : ℕ, n ≤ j - 1 → |α_out n - α_in n| ≤ Real.pi / (3 * (j : ℝ)) := by
      intro n hn
      have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j)]
        simp
      have hn_le : (n : ℝ) ≤ (j : ℝ) - 1 := by
        rw [← hj_sub]
        exact_mod_cast hn
      have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
      have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
      have h_diff : α_out n - α_in n = -(Real.pi * (n : ℝ)) / (3 * (j : ℝ) * ((j : ℝ) - 1)) := by
        dsimp only [α_out, α_in]
        rw [hj_sub]
        field_simp
        ring
      rw [h_diff, abs_le]
      constructor
      · have h_le : Real.pi * (n : ℝ) / (3 * (j : ℝ) * ((j : ℝ) - 1)) ≤ Real.pi / (3 * (j : ℝ)) := by
          calc Real.pi * (n : ℝ) / (3 * (j : ℝ) * ((j : ℝ) - 1))
              ≤ Real.pi * ((j : ℝ) - 1) / (3 * (j : ℝ) * ((j : ℝ) - 1)) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hn_le (le_of_lt Real.pi_pos)
            _ = Real.pi / (3 * (j : ℝ)) := by
                field_simp
        rw [neg_div]
        linarith
      · have h_nonpos : -(Real.pi * (n : ℝ)) / (3 * (j : ℝ) * ((j : ℝ) - 1)) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg
          · have : 0 ≤ Real.pi * (n : ℝ) := by positivity
            linarith
          · positivity
        have h_rhs : 0 ≤ Real.pi / (3 * (j : ℝ)) := by positivity
        linarith
    have hAngDiag : ∀ n : ℕ, n ≤ j - 1 → |α_out (n + 1) - α_in n| ≤ Real.pi / (3 * (j : ℝ)) := by
      intro n hn
      have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j)]
        simp
      have hn_le : (n : ℝ) ≤ (j : ℝ) - 1 := by
        rw [← hj_sub]
        exact_mod_cast hn
      have hn_succ : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
      have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
      have h_diff : α_out (n + 1) - α_in n =
          Real.pi * ((j : ℝ) - 1 - (n : ℝ)) / (3 * (j : ℝ) * ((j : ℝ) - 1)) := by
        dsimp only [α_out, α_in]
        rw [hj_sub, hn_succ]
        field_simp
        ring
      rw [h_diff, abs_le]
      constructor
      · have h_nonneg : 0 ≤ Real.pi * ((j : ℝ) - 1 - (n : ℝ)) / (3 * (j : ℝ) * ((j : ℝ) - 1)) := by
          have : 0 ≤ (j : ℝ) - 1 - (n : ℝ) := by linarith
          positivity
        have h_rhs : 0 ≤ Real.pi / (3 * (j : ℝ)) := by positivity
        linarith
      · calc Real.pi * ((j : ℝ) - 1 - (n : ℝ)) / (3 * (j : ℝ) * ((j : ℝ) - 1))
            ≤ Real.pi * ((j : ℝ) - 1) / (3 * (j : ℝ) * ((j : ℝ) - 1)) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (le_of_lt Real.pi_pos)
              linarith
          _ = Real.pi / (3 * (j : ℝ)) := by
              field_simp
    have h_out_step : ∀ n : ℕ, α_out (n + 1) = α_out n + Real.pi / (3 * (j : ℝ)) := by
      intro n
      dsimp only [α_out]
      push_cast
      ring
    have h_in_step : ∀ n : ℕ, α_in (n + 1) = α_in n + Real.pi / (3 * ((j - 1 : ℕ) : ℝ)) := by
      intro n
      dsimp only [α_in]
      push_cast
      ring
    rcases htri_mem with hup | hdn
    · rw [List.mem_map] at hup
      rcases hup with ⟨k, hk_mem, rfl⟩
      rw [List.mem_range] at hk_mem
      dsimp only
      change inV k < hexPolarNumVerts R ∧
        outV k < hexPolarNumVerts R ∧
        outV (k + 1) < hexPolarNumVerts R ∧
        List.Nodup [inV k, outV k, outV (k + 1)] ∧
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (outV k) - hexPolarPoint R 0 (inV k)) ∧
        polarRadius (hexPolarPoint R 0 (outV k) - hexPolarPoint R 0 (inV k)) ≤ 3 / (2 * (R : ℝ)) ∧
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (outV k)) ∧
        polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (outV k)) ≤ 3 / (2 * (R : ℝ)) ∧
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (outV (k + 1))) ∧
        polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (outV (k + 1))) ≤ 3 / (2 * (R : ℝ)) ∧
        3 / (4 * (R : ℝ) ^ 2) ≤
          ((hexPolarPoint R 0 (outV k)).1 - (hexPolarPoint R 0 (inV k)).1) *
            ((hexPolarPoint R 0 (outV (k + 1))).2 - (hexPolarPoint R 0 (inV k)).2) -
          ((hexPolarPoint R 0 (outV k)).2 - (hexPolarPoint R 0 (inV k)).2) *
            ((hexPolarPoint R 0 (outV (k + 1))).1 - (hexPolarPoint R 0 (inV k)).1)
      have he12 : 1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (outV k) - hexPolarPoint R 0 (inV k)) ∧
          polarRadius (hexPolarPoint R 0 (outV k) - hexPolarPoint R 0 (inV k)) ≤ 3 / (2 * (R : ℝ)) := by
        rw [(h_outV k).2, (h_inV k).2]
        exact hStripEdge j hj2 (α_in k) (α_out k) (hAngSame k (by omega))
      have he23 : 1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (outV k)) ∧
          polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (outV k)) ≤ 3 / (2 * (R : ℝ)) := by
        rw [(h_outV (k + 1)).2, (h_outV k).2, h_out_step k]
        exact hChord j (by omega) (α_out k)
      have he31 : 1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (outV (k + 1))) ∧
          polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (outV (k + 1))) ≤ 3 / (2 * (R : ℝ)) := by
        rw [hRadSymm, (h_outV (k + 1)).2, (h_inV k).2]
        exact hStripEdge j hj2 (α_in k) (α_out (k + 1)) (hAngDiag k (by omega))
      have hdet : 3 / (4 * (R : ℝ) ^ 2) ≤
          ((hexPolarPoint R 0 (outV k)).1 - (hexPolarPoint R 0 (inV k)).1) *
            ((hexPolarPoint R 0 (outV (k + 1))).2 - (hexPolarPoint R 0 (inV k)).2) -
          ((hexPolarPoint R 0 (outV k)).2 - (hexPolarPoint R 0 (inV k)).2) *
            ((hexPolarPoint R 0 (outV (k + 1))).1 - (hexPolarPoint R 0 (inV k)).1) := by
        rw [(h_inV k).2, (h_outV k).2, (h_outV (k + 1)).2]
        exact hAreaUp j hj2 k hk_mem α₀
      exact ⟨(h_inV k).1, (h_outV k).1, (h_outV (k + 1)).1,
        hNodup (inV k) (outV k) (outV (k + 1)) hdet,
        he12.1, he12.2, he23.1, he23.2, he31.1, he31.2, hdet⟩
    · rw [List.mem_map] at hdn
      rcases hdn with ⟨k, hk_mem, rfl⟩
      rw [List.mem_range] at hk_mem
      dsimp only
      change inV k < hexPolarNumVerts R ∧
        outV (k + 1) < hexPolarNumVerts R ∧
        inV (k + 1) < hexPolarNumVerts R ∧
        List.Nodup [inV k, outV (k + 1), inV (k + 1)] ∧
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (inV k)) ∧
        polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (inV k)) ≤ 3 / (2 * (R : ℝ)) ∧
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (inV (k + 1)) - hexPolarPoint R 0 (outV (k + 1))) ∧
        polarRadius (hexPolarPoint R 0 (inV (k + 1)) - hexPolarPoint R 0 (outV (k + 1))) ≤ 3 / (2 * (R : ℝ)) ∧
        1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (inV (k + 1))) ∧
        polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (inV (k + 1))) ≤ 3 / (2 * (R : ℝ)) ∧
        3 / (4 * (R : ℝ) ^ 2) ≤
          ((hexPolarPoint R 0 (outV (k + 1))).1 - (hexPolarPoint R 0 (inV k)).1) *
            ((hexPolarPoint R 0 (inV (k + 1))).2 - (hexPolarPoint R 0 (inV k)).2) -
          ((hexPolarPoint R 0 (outV (k + 1))).2 - (hexPolarPoint R 0 (inV k)).2) *
            ((hexPolarPoint R 0 (inV (k + 1))).1 - (hexPolarPoint R 0 (inV k)).1)
      have he12 : 1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (inV k)) ∧
          polarRadius (hexPolarPoint R 0 (outV (k + 1)) - hexPolarPoint R 0 (inV k)) ≤ 3 / (2 * (R : ℝ)) := by
        rw [(h_outV (k + 1)).2, (h_inV k).2]
        exact hStripEdge j hj2 (α_in k) (α_out (k + 1)) (hAngDiag k (by omega))
      have he23 : 1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (inV (k + 1)) - hexPolarPoint R 0 (outV (k + 1))) ∧
          polarRadius (hexPolarPoint R 0 (inV (k + 1)) - hexPolarPoint R 0 (outV (k + 1))) ≤ 3 / (2 * (R : ℝ)) := by
        rw [hRadSymm, (h_outV (k + 1)).2, (h_inV (k + 1)).2]
        exact hStripEdge j hj2 (α_in (k + 1)) (α_out (k + 1)) (hAngSame (k + 1) (by omega))
      have he31 : 1 / (R : ℝ) ≤ polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (inV (k + 1))) ∧
          polarRadius (hexPolarPoint R 0 (inV k) - hexPolarPoint R 0 (inV (k + 1))) ≤ 3 / (2 * (R : ℝ)) := by
        rw [hRadSymm, (h_inV (k + 1)).2, (h_inV k).2, h_in_step k]
        exact hChord (j - 1) (by omega) (α_in k)
      have hdet : 3 / (4 * (R : ℝ) ^ 2) ≤
          ((hexPolarPoint R 0 (outV (k + 1))).1 - (hexPolarPoint R 0 (inV k)).1) *
            ((hexPolarPoint R 0 (inV (k + 1))).2 - (hexPolarPoint R 0 (inV k)).2) -
          ((hexPolarPoint R 0 (outV (k + 1))).2 - (hexPolarPoint R 0 (inV k)).2) *
            ((hexPolarPoint R 0 (inV (k + 1))).1 - (hexPolarPoint R 0 (inV k)).1) := by
        rw [(h_inV k).2, (h_outV (k + 1)).2, (h_inV (k + 1)).2]
        exact hAreaDn j hj2 k hk_mem α₀
      exact ⟨(h_inV k).1, (h_outV (k + 1)).1, (h_inV (k + 1)).1,
        hNodup (inV k) (outV (k + 1)) (inV (k + 1)) hdet,
        he12.1, he12.2, he23.1, he23.2, he31.1, he31.2, hdet⟩

