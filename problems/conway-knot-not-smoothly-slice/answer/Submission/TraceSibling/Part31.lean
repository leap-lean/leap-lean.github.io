import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem eq_ribbon_beta_box_sheet_inversions_and_bounds (gx gy ε_s r_G r_B : ℝ)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hL1 : (1 / 4 : ℝ) ≤
      inner ℝ (q4096ToR3 (-2470, -896, 0) - BraidClosure.mkR3 gx gy 0)
        (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0))
    (hBox_tor : Disjoint (eqRibbonThickBox gx gy) rbgTorus3)
    (hrG_pos : 0 < r_G) (hrG_le : r_G ≤ 1 / 65536)
    (hrB_pos : 0 < r_B) (hrB_le : r_B ≤ 5 / 4096) :
    let M_G0 := BraidClosure.mkR3 gx gy 0
    let M_B0 := q4096ToR3 (-2470, -896, 0)
    let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
    Convex ℝ (eqRibbonThickBox gx gy) ∧
    (∀ x ∈ eqRibbonThickBox gx gy, (-904 / 1024 : ℝ) < x 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) (eqRibbonX1 gx gy r_G r_B) ∧
    (∀ v : ℝ, min (8 * r_G) r_B ≤ deriv (eqRibbonX1 gx gy r_G r_B) v) ∧
    eqRibbonX1 gx gy r_G r_B (-3 / 4) = 0 ∧
    eqRibbonX1 gx gy r_G r_B (3 / 4) = inner ℝ (M_B0 - M_G0) (-n_B0) - r_B / 4 ∧
    (∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v : ℝ,
      (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0))) 2 = -(ε_s / 112) * u ∧
      inner ℝ (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) - M_G0) (-n_B0) =
        eqRibbonX1 gx gy r_G r_B v) ∧
    (∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
      eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) ∈ eqRibbonThickBox gx gy ∧
      r_B / 4 ≤ inner ℝ (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) - M_B0) n_B0) ∧
    (∃ V_inv : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) V_inv ∧
      StrictMono V_inv ∧
      (∀ v : ℝ, V_inv (eqRibbonX1 gx gy r_G r_B v) = v) ∧
      (∀ x : ℝ, eqRibbonX1 gx gy r_G r_B (V_inv x) = x)) :=
by
  intro M_G0 M_B0 n_B0
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hInner : ∀ u w : R3, inner ℝ u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    intro u w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hBox_conv : Convex ℝ (eqRibbonThickBox gx gy) := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hxz, px, hpx, hdx⟩
    rcases hy with ⟨hyz, py, hpy, hdy⟩
    refine ⟨?_, a • px + b • py, convex_segment M_G0 M_B0 hpx hpy ha hb hab, ?_⟩
    · have hxz' := abs_le.mp hxz
      have hyz' := abs_le.mp hyz
      have hz_eq : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
      rw [hz_eq, abs_le]
      constructor <;> nlinarith
    · have h0_eq : (a • x + b • y) 0 - (a • px + b • py) 0 =
          a * (x 0 - px 0) + b * (y 0 - py 0) := by
        have hx0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
        have hp0 : (a • px + b • py) 0 = a * px 0 + b * py 0 := by simp
        rw [hx0, hp0]; ring
      have h1_eq : (a • x + b • y) 1 - (a • px + b • py) 1 =
          a * (x 1 - px 1) + b * (y 1 - py 1) := by
        have hx1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
        have hp1 : (a • px + b • py) 1 = a * px 1 + b * py 1 := by simp
        rw [hx1, hp1]; ring
      rw [h0_eq, h1_eq]
      set dx0 : ℝ := x 0 - px 0
      set dx1 : ℝ := x 1 - px 1
      set dy0 : ℝ := y 0 - py 0
      set dy1 : ℝ := y 1 - py 1
      have hid : (a * dx0 + b * dy0) ^ 2 + (a * dx1 + b * dy1) ^ 2 =
          (a + b) * (a * (dx0 ^ 2 + dx1 ^ 2) + b * (dy0 ^ 2 + dy1 ^ 2)) -
            a * b * ((dx0 - dy0) ^ 2 + (dx1 - dy1) ^ 2) := by ring
      rw [hid, hab, one_mul]
      have hnonneg : 0 ≤ a * b * ((dx0 - dy0) ^ 2 + (dx1 - dy1) ^ 2) :=
        mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      nlinarith
  have hBox_x0 : ∀ x ∈ eqRibbonThickBox gx gy, (-904 / 1024 : ℝ) < x 0 := by
    let γ : ℝ → R3 := fun s => (1 - s) • M_G0 + s • M_B0
    have hγ0 : ∀ s : ℝ, (γ s) 0 = (1 - s) * gx + s * (-2470 / 4096) := by
      intro s; simp [γ, M_G0, M_B0, q4096ToR3, hmk0]
    have hγ1 : ∀ s : ℝ, (γ s) 1 = (1 - s) * gy + s * (-896 / 4096) := by
      intro s; simp [γ, M_G0, M_B0, q4096ToR3, hmk1]
    have hγ2 : ∀ s : ℝ, (γ s) 2 = 0 := by
      intro s; simp [γ, M_G0, M_B0, q4096ToR3, hmk2]
    have hγ_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ segment ℝ M_G0 M_B0 := by
      intro s hs
      rw [segment_eq_image]
      exact ⟨s, hs, rfl⟩
    have hγ_not_tor : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ rbgTorus3 := by
      intro s hs
      have hγ_box : γ s ∈ eqRibbonThickBox gx gy :=
        ⟨by rw [hγ2 s]; norm_num, γ s, hγ_seg s hs, by norm_num⟩
      exact Set.disjoint_left.mp hBox_tor hγ_box
    let ρ₂ : ℝ → ℝ := fun s =>
      ((1 - s) * gx + s * (-2470 / 4096)) ^ 2 + ((1 - s) * gy + s * (-896 / 4096)) ^ 2
    have hρ₂_cont : Continuous ρ₂ := by
      dsimp only [ρ₂]
      exact ((((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).pow 2).add
        ((((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).pow 2)
    have hρ₂_1 : ρ₂ 1 < (7 / 8 : ℝ) ^ 2 := by
      dsimp only [ρ₂]; norm_num
    have hρ₂_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ₂ t < (7 / 8 : ℝ) ^ 2 := by
      intro t ht
      refine lt_of_not_ge fun hge => ?_
      have hmem_Icc : (7 / 8 : ℝ) ^ 2 ∈ Set.Icc (ρ₂ 1) (ρ₂ t) := ⟨le_of_lt hρ₂_1, hge⟩
      obtain ⟨s₀, hs₀_sub, hs₀_eq⟩ :=
        intermediate_value_Icc' ht.2 hρ₂_cont.continuousOn hmem_Icc
      have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht.1 hs₀_sub.1, hs₀_sub.2⟩
      apply hγ_not_tor s₀ hs₀
      refine ⟨?_, ?_, ?_⟩
      · rw [hγ0 s₀, hγ1 s₀]; change (7 / 8 : ℝ) ^ 2 ≤ ρ₂ s₀; linarith
      · rw [hγ0 s₀, hγ1 s₀]; change ρ₂ s₀ ≤ (9 / 8 : ℝ) ^ 2; rw [hs₀_eq]; norm_num
      · rw [hγ2 s₀]; norm_num
    intro x hx
    rcases hx with ⟨_, p, hp_seg, hdp⟩
    rw [segment_eq_image] at hp_seg
    rcases hp_seg with ⟨t, ht, rfl⟩
    have hp_rad : (γ t) 0 ^ 2 + (γ t) 1 ^ 2 < (7 / 8 : ℝ) ^ 2 := by
      change (γ t) 0 ^ 2 + (γ t) 1 ^ 2 < (7 / 8 : ℝ) ^ 2
      rw [hγ0 t, hγ1 t]
      exact hρ₂_lt t ht
    have hp0_gt : -(7 / 8 : ℝ) < (γ t) 0 := by
      refine lt_of_not_ge fun hle => ?_
      have hsq : (7 / 8 : ℝ) ^ 2 ≤ (γ t) 0 ^ 2 := by nlinarith
      linarith [sq_nonneg ((γ t) 1)]
    have hdx0_ge : -(8 / 1024 : ℝ) ≤ x 0 - (γ t) 0 := by
      refine le_of_not_gt fun hlt => ?_
      have hsq : (8 / 1024 : ℝ) ^ 2 < (x 0 - (γ t) 0) ^ 2 := by nlinarith
      have hdp' : (x 0 - (γ t) 0) ^ 2 + (x 1 - (γ t) 1) ^ 2 ≤ (8 / 1024 : ℝ) ^ 2 := hdp
      linarith [sq_nonneg (x 1 - (γ t) 1)]
    linarith
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_nonpos : ∀ {x : ℝ}, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
      Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hSymm_ge_one : ∀ {x : ℝ}, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hSymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    have h0' := Real.smoothTransition.nonneg (1 - x)
    have h1' := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩
  have hSymm_mono : Monotone symmStep := by
    intro x₁ x₂ hle
    unfold symmStep
    have hm1 := Real.smoothTransition.monotone hle
    have hm2 := Real.smoothTransition.monotone (show 1 - x₂ ≤ 1 - x₁ by linarith)
    linarith
  let τ_fn : ℝ → ℝ := fun v => symmStep ((v + 9 / 16) / (9 / 8))
  have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_fn :=
    hSymm_smooth.comp ((contDiff_id.add contDiff_const).div_const (9 / 8))
  have hτ_mono : Monotone τ_fn := by
    intro v₁ v₂ hle
    exact hSymm_mono (by linarith)
  have hX1_smooth : ContDiff ℝ (⊤ : ℕ∞) (eqRibbonX1 gx gy r_G r_B) := by
    unfold eqRibbonX1
    exact ((contDiff_const.sub hτ_smooth).mul
      (contDiff_const.mul (contDiff_id.add contDiff_const))).add
      (hτ_smooth.mul (contDiff_const.add
        (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hX1_neg34 : eqRibbonX1 gx gy r_G r_B (-3 / 4) = 0 := by
    unfold eqRibbonX1
    rw [hSymm_nonpos (by norm_num)]
    ring
  have hX1_pos34 : eqRibbonX1 gx gy r_G r_B (3 / 4) = inner ℝ (M_B0 - M_G0) (-n_B0) - r_B / 4 := by
    unfold eqRibbonX1
    rw [hSymm_ge_one (by norm_num)]
    dsimp only [M_G0, M_B0, n_B0]
    ring
  let L₁_val : ℝ := inner ℝ (M_B0 - M_G0) (-n_B0)
  have hX1_deriv : ∀ v : ℝ, min (8 * r_G) r_B ≤ deriv (eqRibbonX1 gx gy r_G r_B) v := by
    intro v
    by_cases hvL : v < -9 / 16
    · have hEv : eqRibbonX1 gx gy r_G r_B =ᶠ[nhds v] fun y => 8 * r_G * (y + 3 / 4) := by
        filter_upwards [isOpen_Iio.mem_nhds hvL] with y hy
        change eqRibbonX1 gx gy r_G r_B y = 8 * r_G * (y + 3 / 4)
        unfold eqRibbonX1
        have hy0 : (y + 9 / 16) / (9 / 8) ≤ 0 := by
          have hlt : y < -9 / 16 := hy
          linarith
        rw [hSymm_nonpos hy0]
        ring
      have hDerivL : HasDerivAt (fun y : ℝ => 8 * r_G * (y + 3 / 4)) (8 * r_G) v := by
        simpa [mul_one] using ((hasDerivAt_id' v).add_const (3 / 4 : ℝ)).const_mul (8 * r_G)
      rw [hEv.deriv_eq, hDerivL.deriv]
      exact min_le_left _ _
    · by_cases hvR : 9 / 16 < v
      · have hEv : eqRibbonX1 gx gy r_G r_B =ᶠ[nhds v]
            fun y => L₁_val - r_B / 4 + r_B * (y - 3 / 4) := by
          filter_upwards [isOpen_Ioi.mem_nhds hvR] with y hy
          change eqRibbonX1 gx gy r_G r_B y = L₁_val - r_B / 4 + r_B * (y - 3 / 4)
          unfold eqRibbonX1
          have hy1 : 1 ≤ (y + 9 / 16) / (9 / 8) := by
            have hgt : 9 / 16 < y := hy
            linarith
          rw [hSymm_ge_one hy1]
          dsimp only [L₁_val, M_G0, M_B0, n_B0]
          ring
        have hDerivR : HasDerivAt (fun y : ℝ => L₁_val - r_B / 4 + r_B * (y - 3 / 4)) r_B v := by
          simpa [mul_one] using
            (((hasDerivAt_id' v).sub_const (3 / 4 : ℝ)).const_mul r_B).const_add
              (L₁_val - r_B / 4)
        rw [hEv.deriv_eq, hDerivR.deriv]
        exact min_le_right _ _
      · have hvL' : -9 / 16 ≤ v := not_lt.mp hvL
        have hvR' : v ≤ 9 / 16 := not_lt.mp hvR
        have hτ_diff : DifferentiableAt ℝ τ_fn v :=
          (hτ_smooth.differentiable (by decide)).differentiableAt
        have hτ_has : HasDerivAt τ_fn (deriv τ_fn v) v := hτ_diff.hasDerivAt
        have hgL_has : HasDerivAt (fun y : ℝ => 8 * r_G * (y + 3 / 4)) (8 * r_G) v := by
          simpa [mul_one] using ((hasDerivAt_id' v).add_const (3 / 4 : ℝ)).const_mul (8 * r_G)
        have hgR_has :
            HasDerivAt (fun y : ℝ => L₁_val - r_B / 4 + r_B * (y - 3 / 4)) r_B v := by
          simpa [mul_one] using
            (((hasDerivAt_id' v).sub_const (3 / 4 : ℝ)).const_mul r_B).const_add
              (L₁_val - r_B / 4)
        have hF_eq : eqRibbonX1 gx gy r_G r_B = fun y =>
            (1 - τ_fn y) * (8 * r_G * (y + 3 / 4)) +
              τ_fn y * (L₁_val - r_B / 4 + r_B * (y - 3 / 4)) := rfl
        have hF_has : HasDerivAt (eqRibbonX1 gx gy r_G r_B)
            (((0 - deriv τ_fn v) * (8 * r_G * (v + 3 / 4)) + (1 - τ_fn v) * (8 * r_G)) +
              (deriv τ_fn v * (L₁_val - r_B / 4 + r_B * (v - 3 / 4)) + τ_fn v * r_B)) v := by
          rw [hF_eq]
          exact (((hasDerivAt_const v (1 : ℝ)).sub hτ_has).mul hgL_has).add
            (hτ_has.mul hgR_has)
        rw [hF_has.deriv]
        have hτ_d_nonneg : 0 ≤ deriv τ_fn v := hτ_mono.deriv_nonneg
        obtain ⟨hτ0, hτ1⟩ := hSymm_bounds ((v + 9 / 16) / (9 / 8))
        have hτ0' : 0 ≤ τ_fn v := hτ0
        have hτ1' : τ_fn v ≤ 1 := hτ1
        have hL1' : (1 / 4 : ℝ) ≤ L₁_val := hL1
        have hgap : 0 ≤ (L₁_val - r_B / 4 + r_B * (v - 3 / 4)) - (8 * r_G * (v + 3 / 4)) := by
          nlinarith
        have hmL : min (8 * r_G) r_B ≤ 8 * r_G := min_le_left _ _
        have hmR : min (8 * r_G) r_B ≤ r_B := min_le_right _ _
        nlinarith
  let F : ℝ → ℝ := eqRibbonX1 gx gy r_G r_B
  have hm_pos : 0 < min (8 * r_G) r_B := lt_min (by linarith) hrB_pos
  have hF_mono : StrictMono F :=
    strictMono_of_deriv_pos (fun v => lt_of_lt_of_le hm_pos (hX1_deriv v))
  have hF_surj : Function.Surjective F := by
    intro x
    let v_lo : ℝ := min (-1) (-3 / 4 + x / (8 * r_G))
    let v_hi : ℝ := max 1 (3 / 4 + (x - (L₁_val - r_B / 4)) / r_B)
    have hv_lo_le : v_lo ≤ -1 := min_le_left _ _
    have hv_hi_ge : 1 ≤ v_hi := le_max_left _ _
    have hF_lo : F v_lo ≤ x := by
      have hv_lo_arg : (v_lo + 9 / 16) / (9 / 8) ≤ 0 := by linarith
      have hF_lo_eq : F v_lo = 8 * r_G * (v_lo + 3 / 4) := by
        dsimp only [F]; unfold eqRibbonX1
        rw [hSymm_nonpos hv_lo_arg]; ring
      rw [hF_lo_eq]
      have hbound : v_lo ≤ -3 / 4 + x / (8 * r_G) := min_le_right _ _
      have hrG8_pos : 0 < 8 * r_G := by linarith
      have hrG8_ne : 8 * r_G ≠ 0 := ne_of_gt hrG8_pos
      have hmul : 8 * r_G * (v_lo + 3 / 4) ≤ 8 * r_G * (x / (8 * r_G)) := by nlinarith
      have hcancel : 8 * r_G * (x / (8 * r_G)) = x := by field_simp
      linarith
    have hF_hi : x ≤ F v_hi := by
      have hv_hi_arg : 1 ≤ (v_hi + 9 / 16) / (9 / 8) := by linarith
      have hF_hi_eq : F v_hi = L₁_val - r_B / 4 + r_B * (v_hi - 3 / 4) := by
        dsimp only [F]; unfold eqRibbonX1
        rw [hSymm_ge_one hv_hi_arg]
        dsimp only [L₁_val, M_G0, M_B0, n_B0]; ring
      rw [hF_hi_eq]
      have hbound : 3 / 4 + (x - (L₁_val - r_B / 4)) / r_B ≤ v_hi := le_max_right _ _
      have hrB_ne : r_B ≠ 0 := ne_of_gt hrB_pos
      have hmul : r_B * ((x - (L₁_val - r_B / 4)) / r_B) ≤ r_B * (v_hi - 3 / 4) := by nlinarith
      have hcancel : r_B * ((x - (L₁_val - r_B / 4)) / r_B) = x - (L₁_val - r_B / 4) := by
        field_simp
      linarith
    obtain ⟨v, _, hv_eq⟩ := intermediate_value_Icc (by linarith : v_lo ≤ v_hi)
      hX1_smooth.continuous.continuousOn ⟨hF_lo, hF_hi⟩
    exact ⟨v, hv_eq⟩
  let e_ord : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F hF_mono hF_surj
  let e_hom : ℝ ≃ₜ ℝ := e_ord.toHomeomorph
  have h_coe : (e_hom : ℝ → ℝ) = F :=
    (OrderIso.coe_toHomeomorph e_ord).trans (StrictMono.coe_orderIsoOfSurjective F hF_mono hF_surj)
  have hVinv_smooth_hom : ContDiff ℝ (⊤ : ℕ∞) e_hom.symm := by
    apply Homeomorph.contDiff_symm_deriv e_hom (f' := deriv F)
    · intro v
      exact ne_of_gt (lt_of_lt_of_le hm_pos (hX1_deriv v))
    · intro v
      rw [h_coe]
      exact ((hX1_smooth.differentiable (by decide)).differentiableAt).hasDerivAt
    · rw [h_coe]
      exact hX1_smooth
  have hV_inv : ∃ V_inv : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) V_inv ∧
      StrictMono V_inv ∧
      (∀ v : ℝ, V_inv (eqRibbonX1 gx gy r_G r_B v) = v) ∧
      (∀ x : ℝ, eqRibbonX1 gx gy r_G r_B (V_inv x) = x) := by
    refine ⟨e_ord.symm, ?_, e_ord.symm.strictMono,
      StrictMono.orderIsoOfSurjective_symm_apply_self F hF_mono hF_surj,
      StrictMono.orderIsoOfSurjective_self_symm_apply F hF_mono hF_surj⟩
    have h_symm_coe : (e_hom.symm : ℝ → ℝ) = (e_ord.symm : ℝ → ℝ) :=
      OrderIso.coe_toHomeomorph_symm e_ord
    rwa [← h_symm_coe]
  have hPhiU_id : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), bandPhiU u = u := by
    intro u hu
    unfold bandPhiU
    rw [hSymm_nonpos (by linarith [hu.2] : 8 * u - 12 ≤ 0),
      hSymm_nonpos (by linarith [hu.1] : -8 * u - 12 ≤ 0)]
    ring
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBeta_proj : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v : ℝ,
      (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0))) 2 = -(ε_s / 112) * u ∧
      inner ℝ (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) - M_G0) (-n_B0) =
        eqRibbonX1 gx gy r_G r_B v := by
    intro u hu v
    constructor
    · unfold eqRibbonBetaBox
      dsimp only
      rw [hPhiU_id u hu]
      simp only [q4096ToR3, hmk2, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]
      field_simp
      ring
    · rw [hInner]
      unfold eqRibbonBetaBox eqRibbonX1
      dsimp only [M_G0, M_B0, n_B0]
      rw [hPhiU_id u hu]
      simp only [q4096ToR3, hmk0, hmk1, hmk2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]
      ring
  have hBeta_box : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
      eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) ∈ eqRibbonThickBox gx gy ∧
      r_B / 4 ≤ inner ℝ (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) - M_B0) n_B0 := by
    intro u hu v hv
    let x := eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0))
    constructor
    · refine ⟨?_, ?_⟩
      · have hx2 : x 2 = -(ε_s / 112) * u := (hBeta_proj u hu v).1
        rw [hx2, abs_le]
        rcases hEps with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]
      · let τ := symmStep ((v + 9 / 16) / (9 / 8))
        obtain ⟨hτ0, hτ1⟩ := hSymm_bounds ((v + 9 / 16) / (9 / 8))
        have hτ0' : 0 ≤ τ := hτ0
        have hτ1' : τ ≤ 1 := hτ1
        let p_seg : R3 := (1 - τ) • M_G0 + τ • M_B0
        have hp_seg_mem : p_seg ∈ segment ℝ M_G0 M_B0 := by
          rw [segment_eq_image]
          exact ⟨τ, ⟨hτ0', hτ1'⟩, rfl⟩
        refine ⟨p_seg, hp_seg_mem, ?_⟩
        let α₁ : ℝ := (1 - τ) * (8 * r_G * (v + 3 / 4)) + τ * (r_B * (v - 1))
        let α₂ : ℝ := u * τ / (7 * 1024)
        have hEps_sq : ε_s ^ 2 = 1 := by rcases hEps with rfl | rfl <;> norm_num
        have hdx0 : x 0 - p_seg 0 = α₁ * (-4 / 5) + α₂ * (-(3 / 5) * ε_s) := by
          dsimp only [x, p_seg, α₁, α₂, τ, M_G0, M_B0]
          unfold eqRibbonBetaBox
          dsimp only
          rw [hPhiU_id u hu, hInner, hInner]
          simp only [q4096ToR3, hmk0, hmk1, hmk2, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
          rcases hEps with rfl | rfl <;> (field_simp; ring)
        have hdx1 : x 1 - p_seg 1 = α₁ * (-3 / 5) + α₂ * ((4 / 5) * ε_s) := by
          dsimp only [x, p_seg, α₁, α₂, τ, M_G0, M_B0]
          unfold eqRibbonBetaBox
          dsimp only
          rw [hPhiU_id u hu, hInner, hInner]
          simp only [q4096ToR3, hmk0, hmk1, hmk2, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
          rcases hEps with rfl | rfl <;> (field_simp; ring)
        have hsq_sum : (x 0 - p_seg 0) ^ 2 + (x 1 - p_seg 1) ^ 2 = α₁ ^ 2 + α₂ ^ 2 := by
          rw [hdx0, hdx1]
          calc (α₁ * (-4 / 5) + α₂ * (-(3 / 5) * ε_s)) ^ 2 +
                (α₁ * (-3 / 5) + α₂ * ((4 / 5) * ε_s)) ^ 2
            _ = α₁ ^ 2 + α₂ ^ 2 * (ε_s ^ 2) := by ring
            _ = α₁ ^ 2 + α₂ ^ 2 := by rw [hEps_sq]; ring
        rw [hsq_sum]
        have hα₁_lo : -(3 / 1024 : ℝ) ≤ α₁ := by
          dsimp only [α₁]
          have h1 : 0 ≤ (1 - τ) * (8 * r_G * (v + 3 / 4)) :=
            mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith [hv.1]))
          have h2 : r_B * (v - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hv.2])
          have h3 : -(35 / 16384 : ℝ) ≤ τ * (r_B * (v - 1)) := by nlinarith [hv.1]
          linarith
        have hα₁_hi : α₁ ≤ (3 / 1024 : ℝ) := by
          dsimp only [α₁]
          have hY_nonneg : 0 ≤ 8 * r_G * (v + 3 / 4) :=
            mul_nonneg (by linarith) (by linarith [hv.1])
          have hY_le : 8 * r_G * (v + 3 / 4) ≤ 12 / 65536 := by nlinarith [hv.1, hv.2]
          have h1 : (1 - τ) * (8 * r_G * (v + 3 / 4)) ≤ 1 * (8 * r_G * (v + 3 / 4)) :=
            mul_le_mul_of_nonneg_right (by linarith) hY_nonneg
          have h2 : τ * (r_B * (v - 1)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hτ0'
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hv.2]))
          linarith
        have hα₁_sq : α₁ ^ 2 ≤ (3 / 1024 : ℝ) ^ 2 := by nlinarith
        have hα₂_lo : -(1 / 1024 : ℝ) ≤ α₂ := by
          dsimp only [α₂]; nlinarith [hu.1, hu.2]
        have hα₂_hi : α₂ ≤ (1 / 1024 : ℝ) := by
          dsimp only [α₂]; nlinarith [hu.1, hu.2]
        have hα₂_sq : α₂ ^ 2 ≤ (1 / 1024 : ℝ) ^ 2 := by nlinarith
        nlinarith
    · have hsub : x - M_B0 = (x - M_G0) - (M_B0 - M_G0) := by abel
      have h_in_eq : inner ℝ (x - M_B0) n_B0 =
          inner ℝ (M_B0 - M_G0) (-n_B0) - inner ℝ (x - M_G0) (-n_B0) := by
        rw [hsub, inner_sub_left]
        have hneg1 : inner ℝ (x - M_G0) (-n_B0) = -inner ℝ (x - M_G0) n_B0 :=
          inner_neg_right _ _
        have hneg2 : inner ℝ (M_B0 - M_G0) (-n_B0) = -inner ℝ (M_B0 - M_G0) n_B0 :=
          inner_neg_right _ _
        linarith
      rw [h_in_eq, (hBeta_proj u hu v).2]
      have hmono_le : eqRibbonX1 gx gy r_G r_B v ≤ eqRibbonX1 gx gy r_G r_B (3 / 4) :=
        hF_mono.monotone hv.2
      rw [hX1_pos34] at hmono_le
      linarith
  exact ⟨hBox_conv, hBox_x0, hX1_smooth, hX1_deriv, hX1_neg34, hX1_pos34,
    hBeta_proj, hBeta_box, hV_inv⟩


theorem stage_a_polar_uturn_rounding_family (B_vt G_rot K_sum : Knot) (gx gy ε_s r_G r_B δ₁ δ₂ : ℝ)
    (τ₁ τ_B τ_sum : ℝ × (ℝ × ℝ) → R3) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
    (S_poly V_inv : ℝ → ℝ)
    (hMiter : BlueMiterTubeSpec B_vt)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hDisj_rot : Disjoint (Set.range G_rot.curve) (rbgTorus3 ∪ Set.range B_vt.curve))
    (hrG_pos : 0 < r_G) (hrB_pos : 0 < r_B) (hrB_le : r_B ≤ 5 / 4096)
    (hδ₂_eq : δ₂ = 2 * Real.pi / 245)
    (hPush_B : ∀ θ : ℝ,
      τ_B (θ, (1 / 4, 0)) =
        smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ) θ)
    (hWit : IsRBGBandSumWitness G_rot 0 B_vt 0 K_sum 0 rbgTorus3
      τ₁ τ_B τ_sum ε_s (eqRibbonBetaBox gx gy ε_s r_G r_B)
      δ₁ δ₂ (Real.pi / 2) Real.pi (3 * Real.pi / 2) σ₁ σ₂ γ₁ γ₂)
    (hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S_poly)
    (hS_mono : StrictMono S_poly)
    (hS_right : ∀ q : ℝ, uturnHalfTan (uturn78U (S_poly q) + 1) (uturn78V (S_poly q)) = q)
    (hS_neg1 : S_poly (-1) = 62 / 63)
    (hS_pos1 : S_poly 1 = 127 / 63)
    (hS_in : S_poly (uturnHalfTan (-1 / 2) (-3 / 4)) = 58 / 63)
    (hS_out : S_poly (uturnHalfTan (-1 / 2) (3 / 4)) = 131 / 63)
    (hS_collar : ∀ x : ℝ, x ≤ 0 →
      uturn78U (S_poly (uturnHalfTan x (-3 / 4))) + 1 = x ∧
      uturn78V (S_poly (uturnHalfTan x (-3 / 4))) = -3 / 4 ∧
      uturn78U (S_poly (uturnHalfTan x (3 / 4))) + 1 = x ∧
      uturn78V (S_poly (uturnHalfTan x (3 / 4))) = 3 / 4)
    (hU78_smooth : ContDiff ℝ (⊤ : ℕ∞) uturn78U)
    (hV78_smooth : ContDiff ℝ (⊤ : ℕ∞) uturn78V)
    (hUV78_Icc : ∀ s ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
      uturn78U s ∈ Set.Icc (-3 / 2 : ℝ) (-7 / 8) ∧
      uturn78V s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4))
    (hU78_Ioo : ∀ s ∈ Set.Ioo (62 / 63 : ℝ) (127 / 63),
      0 < uturn78U s + 1 ∧ uturn78U s + 1 ≤ 1 / 8)
    (hPos78 : ∀ s : ℝ,
      0 < Real.sqrt ((uturn78U s + 1) ^ 2 + (uturn78V s) ^ 2) + (uturn78U s + 1))
    (hHalf_rec : ∀ x y : ℝ, 0 < Real.sqrt (x ^ 2 + y ^ 2) + x →
      let r := Real.sqrt (x ^ 2 + y ^ 2)
      let q := uturnHalfTan x y
      x = r * (1 - q ^ 2) / (1 + q ^ 2) ∧ y = r * (2 * q) / (1 + q ^ 2))
    (hHalf_deriv : ∀ (x y : ℝ → ℝ) (x' y' t : ℝ),
      HasDerivAt x x' t →
      HasDerivAt y y' t →
      0 < Real.sqrt (x t ^ 2 + y t ^ 2) →
      0 < Real.sqrt (x t ^ 2 + y t ^ 2) + x t →
      HasDerivAt (fun τ => uturnHalfTan (x τ) (y τ))
        ((x t * y' - y t * x') /
          (Real.sqrt (x t ^ 2 + y t ^ 2) * (Real.sqrt (x t ^ 2 + y t ^ 2) + x t))) t)
    (hRad_imm : ∀ (ρ q : ℝ → ℝ) (ρ' q' t : ℝ),
      HasDerivAt ρ ρ' t →
      HasDerivAt q q' t →
      0 < ρ t →
      q' ≠ 0 →
      deriv (fun τ => ρ τ * (1 - q τ ^ 2) / (1 + q τ ^ 2)) t ≠ 0 ∨
        deriv (fun τ => ρ τ * (2 * q τ) / (1 + q τ ^ 2)) t ≠ 0)
    (hX1_smooth : ContDiff ℝ (⊤ : ℕ∞) (eqRibbonX1 gx gy r_G r_B))
    (hVinv_smooth : ContDiff ℝ (⊤ : ℕ∞) V_inv)
    (hX1_deriv : ∀ v : ℝ, min (8 * r_G) r_B ≤ deriv (eqRibbonX1 gx gy r_G r_B) v)
    (hVinv_left : ∀ v : ℝ, V_inv (eqRibbonX1 gx gy r_G r_B v) = v)
    (hBeta_proj : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v : ℝ,
      (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0))) 2 = -(ε_s / 112) * u ∧
      inner ℝ (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) - BraidClosure.mkR3 gx gy 0)
        (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0) = eqRibbonX1 gx gy r_G r_B v) :
    ∃ Γ_A : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ_A ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (Γ_A t)) (rbgTorus3 ∪ Set.range B_vt.curve)) ∧
      Set.range (Γ_A 0) = Set.range K_sum.curve ∧
      Set.range (Γ_A 1) =
        (G_rot.curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) ∪
        ((fun s => eqRibbonBetaBox gx gy ε_s r_G r_B (uturn78U s, (uturn78V s, 0))) ''
          Set.Icc (58 / 63 : ℝ) (131 / 63)) ∪
        ((fun φ => smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ) (ε_s * φ)) ''
          Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) ∪
        ((fun s => eqRibbonBetaBox gx gy ε_s r_G r_B (-uturn78U s, (-uturn78V s, 0))) ''
          Set.Icc (58 / 63 : ℝ) (131 / 63)) :=
by
  have h_s1 : ∀ (B_vt G_rot K_sum : Knot) (avoid_tor : Set R3)
      (M_G0 f₁ : R3) (ε_s δ₁ δ₂ : ℝ)
      (τ₁ τ_B τ_sum β_box : ℝ × (ℝ × ℝ) → R3)
      (bPushCurve : ℝ → R3)
      (σ₁ σ₂ eqX1 V_inv U_raw V_raw : ℝ → ℝ)
      (γ₁ γ₂ : ℝ → ℝ × ℝ),
      (∀ θ : ℝ, U_raw θ = -112 * ε_s * (K_sum.curve θ) 2) →
      (∀ θ : ℝ, V_raw θ = V_inv (inner ℝ (K_sum.curve θ - M_G0) f₁)) →
      (ε_s = 1 ∨ ε_s = -1) →
      (∀ θ : ℝ, τ_B (θ, (1 / 4, 0)) = bPushCurve θ) →
      IsRBGBandSumWitness G_rot 0 B_vt 0 K_sum 0 avoid_tor
        τ₁ τ_B τ_sum ε_s β_box
        δ₁ δ₂ (Real.pi / 2) Real.pi (3 * Real.pi / 2) σ₁ σ₂ γ₁ γ₂ →
      ContDiff ℝ (⊤ : ℕ∞) V_inv →
      (∀ v : ℝ, V_inv (eqX1 v) = v) →
      (∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v : ℝ,
        (β_box (u, (v, 0))) 2 = -(ε_s / 112) * u ∧
        inner ℝ (β_box (u, (v, 0)) - M_G0) f₁ = eqX1 v) →
      let X₁ := fun θ : ℝ => U_raw θ + 1
      let Y₁ := V_raw
      let X₂ := fun θ : ℝ => 1 - U_raw θ
      let Y₂ := fun θ : ℝ => -V_raw θ
      ContDiff ℝ (⊤ : ℕ∞) β_box ∧
      ContDiff ℝ (⊤ : ℕ∞) U_raw ∧
      ContDiff ℝ (⊤ : ℕ∞) V_raw ∧
      (∀ θ : ℝ, U_raw (θ + 2 * Real.pi) = U_raw θ) ∧
      (∀ θ : ℝ, V_raw (θ + 2 * Real.pi) = V_raw θ) ∧
      Set.InjOn β_box openBandBox3 ∧
      Disjoint (β_box '' openBandBox3) (avoid_tor ∪ Set.range B_vt.curve) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), K_sum.curve θ = G_rot.curve (σ₁ θ)) ∧
      (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), K_sum.curve θ = bPushCurve (ε_s * σ₂ θ)) ∧
      ∃ θ₁_out θ₁_in θ₂_out θ₂_in : ℝ,
        (0 < θ₁_out ∧ θ₁_out < θ₁_in ∧ θ₁_in < Real.pi / 2) ∧
        (Real.pi < θ₂_out ∧ θ₂_out < θ₂_in ∧ θ₂_in < 3 * Real.pi / 2) ∧
        σ₁ '' Set.Icc θ₁_out θ₁_in = Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) ∧
        σ₂ '' Set.Icc θ₂_out θ₂_in = Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) ∧
        (∀ θ ∈ Set.Icc θ₁_out θ₁_in ∪ Set.Icc θ₂_out θ₂_in,
          K_sum.curve θ ∉ β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) ∧
        (∀ θ ∈ Set.Icc 0 θ₁_out ∪ Set.Icc θ₁_in (Real.pi / 2) ∪
            Set.Icc Real.pi θ₂_out ∪ Set.Icc θ₂_in (3 * Real.pi / 2),
          K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
          1 ≤ |U_raw θ| ∧ |U_raw θ| ≤ 3 / 2 ∧ |V_raw θ| = 3 / 4) ∧
        (∀ θ ∈ Set.Icc θ₁_in θ₂_out, K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0))) ∧
        (∀ θ ∈ Set.Icc θ₂_in (2 * Real.pi + θ₁_out), K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0))) ∧
        (X₁ θ₁_in = -1 / 2 ∧ X₁ (Real.pi / 2) = 0 ∧ X₁ Real.pi = 0 ∧ X₁ θ₂_out = -1 / 2 ∧
          (∀ θ ∈ Set.Icc θ₁_in (Real.pi / 2), Y₁ θ = -3 / 4) ∧
          (∀ θ ∈ Set.Ioo θ₁_in (Real.pi / 2), X₁ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ 0 < deriv X₁ θ) ∧
          (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
            X₁ θ ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧ Y₁ θ ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
          (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, 0 < X₁ θ * deriv Y₁ θ - Y₁ θ * deriv X₁ θ) ∧
          (∀ θ ∈ Set.Icc Real.pi θ₂_out, Y₁ θ = 3 / 4) ∧
          (∀ θ ∈ Set.Ioo Real.pi θ₂_out, X₁ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ deriv X₁ θ < 0)) ∧
        (X₂ θ₂_in = -1 / 2 ∧ X₂ (3 * Real.pi / 2) = 0 ∧ X₂ (2 * Real.pi) = 0 ∧
          X₂ (2 * Real.pi + θ₁_out) = -1 / 2 ∧
          (∀ θ ∈ Set.Icc θ₂_in (3 * Real.pi / 2), Y₂ θ = -3 / 4) ∧
          (∀ θ ∈ Set.Ioo θ₂_in (3 * Real.pi / 2), X₂ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ 0 < deriv X₂ θ) ∧
          (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
            X₂ θ ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧ Y₂ θ ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
          (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), 0 < X₂ θ * deriv Y₂ θ - Y₂ θ * deriv X₂ θ) ∧
          (∀ θ ∈ Set.Icc (2 * Real.pi) (2 * Real.pi + θ₁_out), Y₂ θ = 3 / 4) ∧
          (∀ θ ∈ Set.Ioo (2 * Real.pi) (2 * Real.pi + θ₁_out),
            X₂ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ deriv X₂ θ < 0)) := by
    clear B_vt G_rot K_sum gx gy ε_s r_G r_B δ₁ δ₂ τ₁ τ_B τ_sum σ₁ σ₂ γ₁ γ₂ S_poly V_inv
      hMiter hEps hDisj_rot hrG_pos hrB_pos hrB_le hδ₂_eq hPush_B hWit
      hS_smooth hS_mono hS_right hS_neg1 hS_pos1 hS_in hS_out hS_collar
      hU78_smooth hV78_smooth hUV78_Icc hU78_Ioo hPos78 hHalf_rec hHalf_deriv hRad_imm
      hX1_smooth hVinv_smooth hX1_deriv hVinv_left hBeta_proj
    intro B_vt G_rot K_sum avoid_tor M_G0 f₁ ε_s δ₁ δ₂ τ₁ τ_B τ_sum β_box bPushCurve
      σ₁ σ₂ eqX1 V_inv U_raw V_raw γ₁ γ₂ hU_def hV_def hEps hPush_B hWit
      hVinv_smooth hVinv_left hBeta_proj
    dsimp only
    obtain ⟨_, hBeta_smooth, hBeta_inj, _,
        hδ₁_pos, hδ₁_lt, hδ₂_pos, hδ₂_lt,
        h0_b, hb_c, hc_d, hd_2pi,
        hσ₁_smooth, hσ₂_smooth,
        hσ₁_deriv, hσ₁_0, hσ₁_b,
        hσ₂_deriv, hσ₂_c, hσ₂_d,
        hγ₁_smooth, hγ₂_smooth,
        _, _,
        hγ₁_b, hγ₁_c, hγ₂_d, hγ₂_2pi,
        hγ₁_Ioo, hγ₂_Ioo,
        hγ₁_star, hγ₂_star,
        hTube₁, hTube_B, hTube_sum,
        _, _, _, hBeta_tor, hBeta_tauB,
        hCol₁, hNonRe₁, hCol₂, hNonRe₂, hTau_sum⟩ := hWit
    have hEps_sq : ε_s * ε_s = 1 := by
      rcases hEps with rfl | rfl <;> norm_num
    have hU_smooth : ContDiff ℝ (⊤ : ℕ∞) U_raw := by
      have hEq : U_raw = fun θ => (-112 * ε_s) * inscribedProjR3 2 (K_sum.curve θ) := by
        funext θ
        exact hU_def θ
      rw [hEq]
      exact contDiff_const.mul ((inscribedProjR3 2).contDiff.comp K_sum.smooth)
    have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V_raw := by
      have hEq : V_raw = fun θ => V_inv (inner ℝ (K_sum.curve θ - M_G0) f₁) := by
        funext θ
        exact hV_def θ
      rw [hEq]
      exact hVinv_smooth.comp (ContDiff.inner ℝ (K_sum.smooth.sub contDiff_const) contDiff_const)
    have hU_per : ∀ θ : ℝ, U_raw (θ + 2 * Real.pi) = U_raw θ := by
      intro θ
      rw [hU_def, hU_def, K_sum.periodic θ]
    have hV_per : ∀ θ : ℝ, V_raw (θ + 2 * Real.pi) = V_raw θ := by
      intro θ
      rw [hV_def, hV_def, K_sum.periodic θ]
    have hInv_sheet : ∀ (θ u v : ℝ), u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) →
        K_sum.curve θ = β_box (u, (v, 0)) → U_raw θ = u ∧ V_raw θ = v := by
      intro θ u v hu hEq
      obtain ⟨hz, hin⟩ := hBeta_proj u hu v
      refine ⟨?_, ?_⟩
      · rw [hU_def, hEq, hz]
        calc -112 * ε_s * (-(ε_s / 112) * u) = (ε_s * ε_s) * u := by ring
          _ = u := by rw [hEps_sq]; ring
      · rw [hV_def, hEq, hin, hVinv_left]
    have hBeta_disj : Disjoint (β_box '' openBandBox3) (avoid_tor ∪ Set.range B_vt.curve) := by
      rw [Set.disjoint_union_right]
      refine ⟨hBeta_tor, ?_⟩
      apply Disjoint.mono_right _ hBeta_tauB
      rintro _ ⟨θ, rfl⟩
      refine ⟨(θ, (0, 0)), ⟨Set.mem_univ θ, ?_⟩, hTube_B.2.2.1 θ⟩
      change (0 : ℝ) ^ 2 + 0 ^ 2 < (1 / 16 : ℝ) ^ 2
      norm_num
    have h0_disk1 : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      change (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2
      norm_num
    obtain ⟨hQ1_raw, hQ2_raw, hQ3_raw, hQ4_raw⟩ := hTau_sum (0, 0) h0_disk1
    have hK_Q1 : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), K_sum.curve θ = τ₁ (σ₁ θ, (0, 0)) := by
      intro θ hθ
      rw [← hTube_sum.2.2.1 θ, hQ1_raw θ hθ]
      simp
    have hK_G : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), K_sum.curve θ = G_rot.curve (σ₁ θ) := by
      intro θ hθ
      rw [hK_Q1 θ hθ, hTube₁.2.2.1]
    have hK_Q2 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        K_sum.curve θ = β_box ((γ₁ θ).1, ((γ₁ θ).2, 0)) := by
      intro θ hθ
      rw [← hTube_sum.2.2.1 θ, hQ2_raw θ hθ]
      simp
    have hK_Q3 : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
        K_sum.curve θ = τ_B (ε_s * σ₂ θ, (1 / 4, 0)) := by
      intro θ hθ
      rw [← hTube_sum.2.2.1 θ, hQ3_raw θ hθ]
      simp
    have hK_B : ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
        K_sum.curve θ = bPushCurve (ε_s * σ₂ θ) := by
      intro θ hθ
      rw [hK_Q3 θ hθ, hPush_B]
    have hK_Q4 : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        K_sum.curve θ = β_box ((γ₂ θ).1, ((γ₂ θ).2, 0)) := by
      intro θ hθ
      rw [← hTube_sum.2.2.1 θ, hQ4_raw θ hθ]
      simp
    have hCut_gen : ∀ (σ : ℝ → ℝ) (A B δ : ℝ),
        A < B → 0 < δ → δ < Real.pi / 2 →
        ContDiff ℝ (⊤ : ℕ∞) σ →
        (∀ θ ∈ Set.Icc A B, 0 < deriv σ θ) →
        σ A = δ → σ B = 2 * Real.pi - δ →
        ∃ θ_out θ_in : ℝ,
          A < θ_out ∧ θ_out < θ_in ∧ θ_in < B ∧
          σ θ_out = (3 / 2) * δ ∧
          σ θ_in = 2 * Real.pi - (3 / 2) * δ ∧
          StrictMonoOn σ (Set.Icc A B) ∧
          σ '' Set.Icc θ_out θ_in = Set.Icc ((3 / 2) * δ) (2 * Real.pi - (3 / 2) * δ) := by
      intro σ A B δ hAB hδ_pos hδ_lt hσ_sm hσ_d hσA hσB
      have hσ_cont : Continuous σ := hσ_sm.continuous
      have hσ_mono : StrictMonoOn σ (Set.Icc A B) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc A B) hσ_cont.continuousOn
        intro θ hθ
        rw [interior_Icc] at hθ
        exact hσ_d θ ⟨hθ.1.le, hθ.2.le⟩
      have h_iv1 : (3 / 2) * δ ∈ Set.Icc (σ A) (σ B) := by
        rw [hσA, hσB]
        exact ⟨by linarith, by linarith⟩
      have h_iv2 : 2 * Real.pi - (3 / 2) * δ ∈ Set.Icc (σ A) (σ B) := by
        rw [hσA, hσB]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨θ_out, hθ_out_mem, hσ_out⟩ :=
        intermediate_value_Icc hAB.le hσ_cont.continuousOn h_iv1
      obtain ⟨θ_in, hθ_in_mem, hσ_in⟩ :=
        intermediate_value_Icc hAB.le hσ_cont.continuousOn h_iv2
      have hA_lt_out : A < θ_out := by
        rcases eq_or_lt_of_le hθ_out_mem.1 with rfl | hlt
        · linarith [hσA, hσ_out]
        · exact hlt
      have hout_lt_in : θ_out < θ_in := by
        by_contra hle
        have hm := hσ_mono.monotoneOn hθ_in_mem hθ_out_mem (by linarith)
        linarith [hσ_out, hσ_in]
      have hin_lt_B : θ_in < B := by
        rcases eq_or_lt_of_le hθ_in_mem.2 with rfl | hlt
        · linarith [hσB, hσ_in]
        · exact hlt
      have hImg : σ '' Set.Icc θ_out θ_in = Set.Icc ((3 / 2) * δ) (2 * Real.pi - (3 / 2) * δ) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨θ, hθ, rfl⟩
          have hθ_AB : θ ∈ Set.Icc A B := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          rw [← hσ_in, ← hσ_out]
          exact ⟨hσ_mono.monotoneOn hθ_out_mem hθ_AB hθ.1,
                 hσ_mono.monotoneOn hθ_AB hθ_in_mem hθ.2⟩
        · rw [← hσ_in, ← hσ_out]
          exact intermediate_value_Icc hout_lt_in.le hσ_cont.continuousOn
      exact ⟨θ_out, θ_in, hA_lt_out, hout_lt_in, hin_lt_B, hσ_out, hσ_in, hσ_mono, hImg⟩
    obtain ⟨θ₁_out, θ₁_in, h0_out1, hout1_in1, hin1_b, hσ₁_out, hσ₁_in, hσ₁_mono, hImg_σ₁⟩ :=
      hCut_gen σ₁ 0 (Real.pi / 2) δ₁ h0_b hδ₁_pos hδ₁_lt hσ₁_smooth hσ₁_deriv hσ₁_0 hσ₁_b
    obtain ⟨θ₂_out, θ₂_in, hc_out2, hout2_in2, hin2_d, hσ₂_out, hσ₂_in, hσ₂_mono, hImg_σ₂⟩ :=
      hCut_gen σ₂ Real.pi (3 * Real.pi / 2) δ₂ hc_d hδ₂_pos hδ₂_lt hσ₂_smooth hσ₂_deriv hσ₂_c hσ₂_d
    have hExt_nonre : ∀ θ ∈ Set.Icc θ₁_out θ₁_in ∪ Set.Icc θ₂_out θ₂_in,
        K_sum.curve θ ∉ β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
      intro θ hθ
      rcases hθ with h1 | h2
      · have hθ_Q1 : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
        rw [hK_Q1 θ hθ_Q1]
        have hσ_mem : σ₁ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) := by
          rw [← hImg_σ₁]
          exact ⟨θ, h1, rfl⟩
        have h := hNonRe₁ (σ₁ θ) hσ_mem (0, 0) h0_disk1
        simpa using h
      · have hθ_Q3 : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
        rw [hK_Q3 θ hθ_Q3]
        have hσ_mem : σ₂ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) := by
          rw [← hImg_σ₂]
          exact ⟨θ, h2, rfl⟩
        have h := hNonRe₂ (σ₂ θ) hσ_mem (0, 0) h0_disk1
        simpa using h
    have hCol1A : ∀ θ ∈ Set.Icc 0 θ₁_out,
        U_raw θ = σ₁ θ / δ₁ ∧ V_raw θ = -3 / 4 ∧
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
        σ₁ θ / δ₁ ∈ Set.Icc (1 : ℝ) (3 / 2) := by
      intro θ hθ
      have hθ_AB : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, by linarith [hθ.2]⟩
      have h0_AB : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, h0_b.le⟩
      have hout_AB : θ₁_out ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨h0_out1.le, by linarith⟩
      have hσ_lo : δ₁ ≤ σ₁ θ := by rw [← hσ₁_0]; exact hσ₁_mono.monotoneOn h0_AB hθ_AB hθ.1
      have hσ_hi : σ₁ θ ≤ (3 / 2) * δ₁ := by
        rw [← hσ₁_out]; exact hσ₁_mono.monotoneOn hθ_AB hout_AB hθ.2
      have hK_eq : K_sum.curve θ = β_box (σ₁ θ / δ₁, (-3 / 4, 0)) := by
        rw [hK_Q1 θ hθ_AB]
        have h := hCol₁ (σ₁ θ) ⟨by linarith, hσ_hi⟩ (0, 0) h0_disk1
        simpa using h
      have hu_range : σ₁ θ / δ₁ ∈ Set.Icc (1 : ℝ) (3 / 2) := by
        constructor
        · rw [le_div_iff₀ hδ₁_pos]; linarith
        · rw [div_le_iff₀ hδ₁_pos]; linarith
      obtain ⟨hU_eq, hV_eq⟩ := hInv_sheet θ (σ₁ θ / δ₁) (-3 / 4)
        ⟨by linarith [hu_range.1], hu_range.2⟩ hK_eq
      refine ⟨hU_eq, hV_eq, ?_, hu_range⟩
      rw [hU_eq, hV_eq, hK_eq]
    have hCol1B : ∀ θ ∈ Set.Icc θ₁_in (Real.pi / 2),
        U_raw θ = (σ₁ θ - 2 * Real.pi) / δ₁ ∧ V_raw θ = -3 / 4 ∧
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
        (σ₁ θ - 2 * Real.pi) / δ₁ ∈ Set.Icc (-3 / 2 : ℝ) (-1) := by
      intro θ hθ
      have hθ_AB : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
      have hin_AB : θ₁_in ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, hin1_b.le⟩
      have hb_AB : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨h0_b.le, le_rfl⟩
      have hσ_lo : 2 * Real.pi - (3 / 2) * δ₁ ≤ σ₁ θ := by
        rw [← hσ₁_in]; exact hσ₁_mono.monotoneOn hin_AB hθ_AB hθ.1
      have hσ_hi : σ₁ θ ≤ 2 * Real.pi - δ₁ := by
        rw [← hσ₁_b]; exact hσ₁_mono.monotoneOn hθ_AB hb_AB hθ.2
      let φ : ℝ := σ₁ θ - 2 * Real.pi
      have hK_eq : K_sum.curve θ = β_box (φ / δ₁, (-3 / 4, 0)) := by
        rw [hK_Q1 θ hθ_AB]
        have hper : τ₁ (σ₁ θ, (0, 0)) = τ₁ (φ, (0, 0)) := by
          have h1 := hTube₁.2.1 φ (0, 0)
          have hφ_add : φ + 2 * Real.pi = σ₁ θ := by dsimp [φ]; ring
          rwa [hφ_add] at h1
        rw [hper]
        have h := hCol₁ φ ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩ (0, 0) h0_disk1
        simpa using h
      have hu_range : φ / δ₁ ∈ Set.Icc (-3 / 2 : ℝ) (-1) := by
        constructor
        · rw [le_div_iff₀ hδ₁_pos]; dsimp [φ]; linarith
        · rw [div_le_iff₀ hδ₁_pos]; dsimp [φ]; linarith
      obtain ⟨hU_eq, hV_eq⟩ := hInv_sheet θ (φ / δ₁) (-3 / 4)
        ⟨hu_range.1, by linarith [hu_range.2]⟩ hK_eq
      refine ⟨hU_eq, hV_eq, ?_, hu_range⟩
      rw [hU_eq, hV_eq, hK_eq]
    have hCol2A : ∀ θ ∈ Set.Icc Real.pi θ₂_out,
        U_raw θ = -σ₂ θ / δ₂ ∧ V_raw θ = 3 / 4 ∧
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
        -σ₂ θ / δ₂ ∈ Set.Icc (-3 / 2 : ℝ) (-1) := by
      intro θ hθ
      have hθ_CD : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨hθ.1, by linarith [hθ.2]⟩
      have hc_CD : Real.pi ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨le_rfl, hc_d.le⟩
      have hout_CD : θ₂_out ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨hc_out2.le, by linarith⟩
      have hσ_lo : δ₂ ≤ σ₂ θ := by rw [← hσ₂_c]; exact hσ₂_mono.monotoneOn hc_CD hθ_CD hθ.1
      have hσ_hi : σ₂ θ ≤ (3 / 2) * δ₂ := by
        rw [← hσ₂_out]; exact hσ₂_mono.monotoneOn hθ_CD hout_CD hθ.2
      have hK_eq : K_sum.curve θ = β_box (-σ₂ θ / δ₂, (3 / 4, 0)) := by
        rw [hK_Q3 θ hθ_CD]
        have h := hCol₂ (σ₂ θ) ⟨by linarith, hσ_hi⟩ (0, 0) h0_disk1
        simpa using h
      have hu_range : -σ₂ θ / δ₂ ∈ Set.Icc (-3 / 2 : ℝ) (-1) := by
        constructor
        · rw [le_div_iff₀ hδ₂_pos]; linarith
        · rw [div_le_iff₀ hδ₂_pos]; linarith
      obtain ⟨hU_eq, hV_eq⟩ := hInv_sheet θ (-σ₂ θ / δ₂) (3 / 4)
        ⟨hu_range.1, by linarith [hu_range.2]⟩ hK_eq
      refine ⟨hU_eq, hV_eq, ?_, hu_range⟩
      rw [hU_eq, hV_eq, hK_eq]
    have hCol2B : ∀ θ ∈ Set.Icc θ₂_in (3 * Real.pi / 2),
        U_raw θ = (2 * Real.pi - σ₂ θ) / δ₂ ∧ V_raw θ = 3 / 4 ∧
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
        (2 * Real.pi - σ₂ θ) / δ₂ ∈ Set.Icc (1 : ℝ) (3 / 2) := by
      intro θ hθ
      have hθ_CD : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
      have hin_CD : θ₂_in ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith, hin2_d.le⟩
      have hd_CD : 3 * Real.pi / 2 ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨hc_d.le, le_rfl⟩
      have hσ_lo : 2 * Real.pi - (3 / 2) * δ₂ ≤ σ₂ θ := by
        rw [← hσ₂_in]; exact hσ₂_mono.monotoneOn hin_CD hθ_CD hθ.1
      have hσ_hi : σ₂ θ ≤ 2 * Real.pi - δ₂ := by
        rw [← hσ₂_d]; exact hσ₂_mono.monotoneOn hθ_CD hd_CD hθ.2
      let φ : ℝ := σ₂ θ - 2 * Real.pi
      have hK_eq : K_sum.curve θ = β_box ((2 * Real.pi - σ₂ θ) / δ₂, (3 / 4, 0)) := by
        rw [hK_Q3 θ hθ_CD]
        have hper : τ_B (ε_s * σ₂ θ, (1 / 4, 0)) = τ_B (ε_s * φ, (1 / 4, 0)) := by
          rcases hEps with rfl | rfl
          · have h1 := hTube_B.2.1 (1 * φ) (1 / 4, 0)
            have h_eq : 1 * φ + 2 * Real.pi = 1 * σ₂ θ := by dsimp [φ]; ring
            rwa [h_eq] at h1
          · have h1 := hTube_B.2.1 ((-1) * σ₂ θ) (1 / 4, 0)
            have h_eq : (-1) * σ₂ θ + 2 * Real.pi = (-1) * φ := by dsimp [φ]; ring
            rw [h_eq] at h1
            exact h1.symm
        rw [hper]
        have h := hCol₂ φ ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩ (0, 0) h0_disk1
        have h_neg : -φ = 2 * Real.pi - σ₂ θ := by dsimp [φ]; ring
        simpa [h_neg] using h
      have hu_range : (2 * Real.pi - σ₂ θ) / δ₂ ∈ Set.Icc (1 : ℝ) (3 / 2) := by
        constructor
        · rw [le_div_iff₀ hδ₂_pos]; linarith
        · rw [div_le_iff₀ hδ₂_pos]; linarith
      obtain ⟨hU_eq, hV_eq⟩ := hInv_sheet θ ((2 * Real.pi - σ₂ θ) / δ₂) (3 / 4)
        ⟨by linarith [hu_range.1], hu_range.2⟩ hK_eq
      refine ⟨hU_eq, hV_eq, ?_, hu_range⟩
      rw [hU_eq, hV_eq, hK_eq]
    have hCore1 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        U_raw θ = (γ₁ θ).1 ∧ V_raw θ = (γ₁ θ).2 ∧
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) := by
      intro θ hθ
      have hK_eq := hK_Q2 θ hθ
      have hu_mem : (γ₁ θ).1 ∈ Set.Icc (-3 / 2 : ℝ) (3 / 4 + 3 / 4) := by
        rcases eq_or_lt_of_le hθ.1 with rfl | hb_lt
        · rw [hγ₁_b]; constructor <;> norm_num
        · rcases eq_or_lt_of_le hθ.2 with rfl | hc_lt
          · rw [hγ₁_c]; constructor <;> norm_num
          · have h := (hγ₁_Ioo θ ⟨hb_lt, hc_lt⟩).1
            exact ⟨by linarith [h.1], by linarith [h.2]⟩
      obtain ⟨hU_eq, hV_eq⟩ := hInv_sheet θ (γ₁ θ).1 (γ₁ θ).2
        ⟨hu_mem.1, by linarith [hu_mem.2]⟩ hK_eq
      refine ⟨hU_eq, hV_eq, ?_⟩
      rw [hU_eq, hV_eq, hK_eq]
    have hCore2 : ∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        U_raw θ = (γ₂ θ).1 ∧ V_raw θ = (γ₂ θ).2 ∧
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) := by
      intro θ hθ
      have hK_eq := hK_Q4 θ hθ
      have hu_mem : (γ₂ θ).1 ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
        rcases eq_or_lt_of_le hθ.1 with rfl | hd_lt
        · rw [hγ₂_d]; constructor <;> norm_num
        · rcases eq_or_lt_of_le hθ.2 with rfl | h2pi_lt
          · rw [hγ₂_2pi]; constructor <;> norm_num
          · have h := (hγ₂_Ioo θ ⟨hd_lt, h2pi_lt⟩).1
            exact ⟨by linarith [h.1], by linarith [h.2]⟩
      obtain ⟨hU_eq, hV_eq⟩ := hInv_sheet θ (γ₂ θ).1 (γ₂ θ).2 hu_mem hK_eq
      refine ⟨hU_eq, hV_eq, ?_⟩
      rw [hU_eq, hV_eq, hK_eq]
    have hCol1A_shift : ∀ θ ∈ Set.Icc (2 * Real.pi) (2 * Real.pi + θ₁_out),
        U_raw θ = σ₁ (θ - 2 * Real.pi) / δ₁ ∧ V_raw θ = -3 / 4 ∧
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
        σ₁ (θ - 2 * Real.pi) / δ₁ ∈ Set.Icc (1 : ℝ) (3 / 2) := by
      intro θ hθ
      let θ' : ℝ := θ - 2 * Real.pi
      have hθ'_mem : θ' ∈ Set.Icc 0 θ₁_out := ⟨by dsimp [θ']; linarith [hθ.1], by dsimp [θ']; linarith [hθ.2]⟩
      obtain ⟨hU', hV', hK', hR'⟩ := hCol1A θ' hθ'_mem
      have h_add : θ' + 2 * Real.pi = θ := by dsimp [θ']; ring
      have hU_eq : U_raw θ = U_raw θ' := by rw [← h_add, hU_per]
      have hV_eq : V_raw θ = V_raw θ' := by rw [← h_add, hV_per]
      have hK_eq : K_sum.curve θ = K_sum.curve θ' := by rw [← h_add, K_sum.periodic]
      refine ⟨by rw [hU_eq, hU'], by rw [hV_eq, hV'], ?_, hR'⟩
      rw [hK_eq, hU_eq, hV_eq, hK']
    have hCollar_sep : ∀ θ ∈ Set.Icc 0 θ₁_out ∪ Set.Icc θ₁_in (Real.pi / 2) ∪
          Set.Icc Real.pi θ₂_out ∪ Set.Icc θ₂_in (3 * Real.pi / 2),
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
        1 ≤ |U_raw θ| ∧ |U_raw θ| ≤ 3 / 2 ∧ |V_raw θ| = 3 / 4 := by
      intro θ hθ
      rcases hθ with ((h1 | h2) | h3) | h4
      · obtain ⟨hU, hV, hK, hR⟩ := hCol1A θ h1
        rw [hU, hV, abs_of_nonneg (by linarith [hR.1])]
        exact ⟨by rwa [← hU, ← hV], hR.1, hR.2, by norm_num⟩
      · obtain ⟨hU, hV, hK, hR⟩ := hCol1B θ h2
        rw [hU, hV, abs_of_nonpos (by linarith [hR.2])]
        exact ⟨by rwa [← hU, ← hV], by linarith [hR.2], by linarith [hR.1], by norm_num⟩
      · obtain ⟨hU, hV, hK, hR⟩ := hCol2A θ h3
        rw [hU, hV, abs_of_nonpos (by linarith [hR.2])]
        exact ⟨by rwa [← hU, ← hV], by linarith [hR.2], by linarith [hR.1], by norm_num⟩
      · obtain ⟨hU, hV, hK, hR⟩ := hCol2B θ h4
        rw [hU, hV, abs_of_nonneg (by linarith [hR.1])]
        exact ⟨by rwa [← hU, ← hV], hR.1, hR.2, by norm_num⟩
    have hK_win1 : ∀ θ ∈ Set.Icc θ₁_in θ₂_out, K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) := by
      intro θ hθ
      by_cases h_le_b : θ ≤ Real.pi / 2
      · exact (hCol1B θ ⟨hθ.1, h_le_b⟩).2.2.1
      · by_cases h_le_c : θ ≤ Real.pi
        · exact (hCore1 θ ⟨by linarith, h_le_c⟩).2.2
        · exact (hCol2A θ ⟨by linarith, hθ.2⟩).2.2.1
    have hK_win2 : ∀ θ ∈ Set.Icc θ₂_in (2 * Real.pi + θ₁_out),
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) := by
      intro θ hθ
      by_cases h_le_d : θ ≤ 3 * Real.pi / 2
      · exact (hCol2B θ ⟨hθ.1, h_le_d⟩).2.2.1
      · by_cases h_le_2pi : θ ≤ 2 * Real.pi
        · exact (hCore2 θ ⟨by linarith, h_le_2pi⟩).2.2
        · exact (hCol1A_shift θ ⟨by linarith, hθ.2⟩).2.2.1
    let X₁ := fun θ : ℝ => U_raw θ + 1
    let Y₁ := V_raw
    let X₂ := fun θ : ℝ => 1 - U_raw θ
    let Y₂ := fun θ : ℝ => -V_raw θ
    have hσ₁_diff : Differentiable ℝ σ₁ := hσ₁_smooth.differentiable (by decide)
    have hσ₂_diff : Differentiable ℝ σ₂ := hσ₂_smooth.differentiable (by decide)
    have hU_diff : Differentiable ℝ U_raw := hU_smooth.differentiable (by decide)
    have hV_diff : Differentiable ℝ V_raw := hV_smooth.differentiable (by decide)
    have hγ₁_diff : Differentiable ℝ γ₁ := hγ₁_smooth.differentiable (by decide)
    have hγ₂_diff : Differentiable ℝ γ₂ := hγ₂_smooth.differentiable (by decide)
    have hClosed_deriv : ∀ (f g : ℝ → ℝ) (A B θ : ℝ),
        A < B → Differentiable ℝ f → Differentiable ℝ g →
        Set.EqOn f g (Set.Icc A B) → θ ∈ Set.Icc A B →
        deriv f θ = deriv g θ := by
      intro f g A B θ hAB hf hg hEq hθ
      have hUD : UniqueDiffWithinAt ℝ (Set.Icc A B) θ :=
        uniqueDiffOn_Icc hAB θ hθ
      have hd1 : HasDerivWithinAt g (deriv g θ) (Set.Icc A B) θ :=
        (hg θ).hasDerivAt.hasDerivWithinAt
      have hd2 : HasDerivWithinAt g (deriv f θ) (Set.Icc A B) θ :=
        ((hf θ).hasDerivAt.hasDerivWithinAt).congr (fun x hx => (hEq hx).symm) (hEq hθ).symm
      exact (hd2.derivWithin hUD).symm.trans (hd1.derivWithin hUD)
    have hγ_coord_deriv : ∀ (γ : ℝ → ℝ × ℝ) (θ : ℝ), Differentiable ℝ γ →
        HasDerivAt (fun ϑ => (γ ϑ).1) (deriv γ θ).1 θ ∧
        HasDerivAt (fun ϑ => (γ ϑ).2) (deriv γ θ).2 θ := by
      intro γ θ hγ
      exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (hγ θ).hasDerivAt,
             (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (hγ θ).hasDerivAt⟩
    have hX1_diff : Differentiable ℝ X₁ := fun θ => (hU_diff θ).add_const 1
    have hX2_diff : Differentiable ℝ X₂ := fun θ => (differentiableAt_const 1).sub (hU_diff θ)
    have hY2_diff : Differentiable ℝ Y₂ := fun θ => (hV_diff θ).neg
    have hX1_props :
        X₁ θ₁_in = -1 / 2 ∧ X₁ (Real.pi / 2) = 0 ∧ X₁ Real.pi = 0 ∧ X₁ θ₂_out = -1 / 2 ∧
        (∀ θ ∈ Set.Icc θ₁_in (Real.pi / 2), Y₁ θ = -3 / 4) ∧
        (∀ θ ∈ Set.Ioo θ₁_in (Real.pi / 2), X₁ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ 0 < deriv X₁ θ) ∧
        (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
          X₁ θ ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧ Y₁ θ ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
        (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, 0 < X₁ θ * deriv Y₁ θ - Y₁ θ * deriv X₁ θ) ∧
        (∀ θ ∈ Set.Icc Real.pi θ₂_out, Y₁ θ = 3 / 4) ∧
        (∀ θ ∈ Set.Ioo Real.pi θ₂_out, X₁ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ deriv X₁ θ < 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [X₁]; rw [(hCol1B θ₁_in ⟨le_rfl, hin1_b.le⟩).1, hσ₁_in]; field_simp [hδ₁_pos.ne']; ring
      · dsimp [X₁]; rw [(hCol1B (Real.pi / 2) ⟨hin1_b.le, le_rfl⟩).1, hσ₁_b]; field_simp [hδ₁_pos.ne']; ring
      · dsimp [X₁]; rw [(hCol2A Real.pi ⟨le_rfl, hc_out2.le⟩).1, hσ₂_c]; field_simp [hδ₂_pos.ne']; ring
      · dsimp [X₁]; rw [(hCol2A θ₂_out ⟨hc_out2.le, le_rfl⟩).1, hσ₂_out]; field_simp [hδ₂_pos.ne']; ring
      · intro θ hθ; exact (hCol1B θ hθ).2.1
      · intro θ hθ
        have hin_AB : θ₁_in ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, hin1_b.le⟩
        have hb_AB : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨h0_b.le, le_rfl⟩
        have hθ_AB : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2.le⟩
        have hσ_gt : 2 * Real.pi - (3 / 2) * δ₁ < σ₁ θ := by
          rw [← hσ₁_in]; exact hσ₁_mono hin_AB hθ_AB hθ.1
        have hσ_lt : σ₁ θ < 2 * Real.pi - δ₁ := by
          rw [← hσ₁_b]; exact hσ₁_mono hθ_AB hb_AB hθ.2
        have hX_mem : X₁ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
          dsimp [X₁]
          rw [(hCol1B θ ⟨hθ.1.le, hθ.2.le⟩).1]
          constructor
          · have : -3 / 2 < (σ₁ θ - 2 * Real.pi) / δ₁ := by
              rw [lt_div_iff₀ hδ₁_pos]; linarith
            linarith
          · have : (σ₁ θ - 2 * Real.pi) / δ₁ < -1 := by
              rw [div_lt_iff₀ hδ₁_pos]; linarith
            linarith
        have hEqOn : Set.EqOn X₁ (fun ϑ => (σ₁ ϑ - 2 * Real.pi) / δ₁ + 1)
            (Set.Ioo θ₁_in (Real.pi / 2)) := by
          intro ϑ hϑ
          dsimp [X₁]
          rw [(hCol1B ϑ ⟨hϑ.1.le, hϑ.2.le⟩).1]
        have hd_rhs : HasDerivAt (fun ϑ => (σ₁ ϑ - 2 * Real.pi) / δ₁ + 1)
            (deriv σ₁ θ / δ₁) θ := by
          simpa using (((hσ₁_diff θ).hasDerivAt.sub_const (2 * Real.pi)).div_const δ₁).add_const 1
        rw [hEqOn.deriv isOpen_Ioo hθ, hd_rhs.deriv]
        exact ⟨hX_mem, div_pos (hσ₁_deriv θ hθ_AB) hδ₁_pos⟩
      · intro θ hθ
        obtain ⟨hU, hV, _⟩ := hCore1 θ ⟨hθ.1.le, hθ.2.le⟩
        obtain ⟨h1, h2⟩ := hγ₁_Ioo θ hθ
        dsimp [X₁, Y₁]
        rw [hU, hV]
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
      · intro θ hθ
        obtain ⟨hd1, hd2⟩ := hγ_coord_deriv γ₁ θ hγ₁_diff
        have hf1_diff : Differentiable ℝ (fun ϑ => (γ₁ ϑ).1 + 1) :=
          fun ϑ => ((hγ_coord_deriv γ₁ ϑ hγ₁_diff).1.add_const 1).differentiableAt
        have hf2_diff : Differentiable ℝ (fun ϑ => (γ₁ ϑ).2) :=
          fun ϑ => (hγ_coord_deriv γ₁ ϑ hγ₁_diff).2.differentiableAt
        have hEq1 : Set.EqOn (fun ϑ => (γ₁ ϑ).1 + 1) X₁ (Set.Icc (Real.pi / 2) Real.pi) := by
          intro ϑ hϑ; dsimp [X₁]; rw [(hCore1 ϑ hϑ).1]
        have hEq2 : Set.EqOn (fun ϑ => (γ₁ ϑ).2) Y₁ (Set.Icc (Real.pi / 2) Real.pi) := by
          intro ϑ hϑ; dsimp [Y₁]; rw [(hCore1 ϑ hϑ).2.1]
        have hdX : deriv X₁ θ = (deriv γ₁ θ).1 := by
          rw [← hClosed_deriv _ X₁ (Real.pi / 2) Real.pi θ hb_c hf1_diff hX1_diff hEq1 hθ]
          exact (hd1.add_const 1).deriv
        have hdY : deriv Y₁ θ = (deriv γ₁ θ).2 := by
          rw [← hClosed_deriv _ Y₁ (Real.pi / 2) Real.pi θ hb_c hf2_diff hV_diff hEq2 hθ]
          exact hd2.deriv
        obtain ⟨hU, hV, _⟩ := hCore1 θ hθ
        dsimp [X₁, Y₁]
        rw [hU, hV, hdX, hdY]
        exact hγ₁_star θ hθ
      · intro θ hθ; exact (hCol2A θ hθ).2.1
      · intro θ hθ
        have hc_CD : Real.pi ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨le_rfl, hc_d.le⟩
        have hout_CD : θ₂_out ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨hc_out2.le, by linarith⟩
        have hθ_CD : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨hθ.1.le, by linarith [hθ.2]⟩
        have hσ_gt : δ₂ < σ₂ θ := by rw [← hσ₂_c]; exact hσ₂_mono hc_CD hθ_CD hθ.1
        have hσ_lt : σ₂ θ < (3 / 2) * δ₂ := by rw [← hσ₂_out]; exact hσ₂_mono hθ_CD hout_CD hθ.2
        have hX_mem : X₁ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
          dsimp [X₁]
          rw [(hCol2A θ ⟨hθ.1.le, hθ.2.le⟩).1]
          constructor
          · have : -3 / 2 < -σ₂ θ / δ₂ := by rw [lt_div_iff₀ hδ₂_pos]; linarith
            linarith
          · have : -σ₂ θ / δ₂ < -1 := by rw [div_lt_iff₀ hδ₂_pos]; linarith
            linarith
        have hEqOn : Set.EqOn X₁ (fun ϑ => -σ₂ ϑ / δ₂ + 1) (Set.Ioo Real.pi θ₂_out) := by
          intro ϑ hϑ; dsimp [X₁]; rw [(hCol2A ϑ ⟨hϑ.1.le, hϑ.2.le⟩).1]
        have hd_rhs : HasDerivAt (fun ϑ => -σ₂ ϑ / δ₂ + 1) (-deriv σ₂ θ / δ₂) θ := by
          simpa [neg_div] using (((hσ₂_diff θ).hasDerivAt.neg).div_const δ₂).add_const 1
        rw [hEqOn.deriv isOpen_Ioo hθ, hd_rhs.deriv]
        refine ⟨hX_mem, ?_⟩
        have hpos : 0 < deriv σ₂ θ / δ₂ := div_pos (hσ₂_deriv θ hθ_CD) hδ₂_pos
        linarith [show -deriv σ₂ θ / δ₂ = -(deriv σ₂ θ / δ₂) by ring]
    have hX2_props :
        X₂ θ₂_in = -1 / 2 ∧ X₂ (3 * Real.pi / 2) = 0 ∧ X₂ (2 * Real.pi) = 0 ∧
        X₂ (2 * Real.pi + θ₁_out) = -1 / 2 ∧
        (∀ θ ∈ Set.Icc θ₂_in (3 * Real.pi / 2), Y₂ θ = -3 / 4) ∧
        (∀ θ ∈ Set.Ioo θ₂_in (3 * Real.pi / 2), X₂ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ 0 < deriv X₂ θ) ∧
        (∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
          X₂ θ ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧ Y₂ θ ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
        (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), 0 < X₂ θ * deriv Y₂ θ - Y₂ θ * deriv X₂ θ) ∧
        (∀ θ ∈ Set.Icc (2 * Real.pi) (2 * Real.pi + θ₁_out), Y₂ θ = 3 / 4) ∧
        (∀ θ ∈ Set.Ioo (2 * Real.pi) (2 * Real.pi + θ₁_out),
          X₂ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ deriv X₂ θ < 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [X₂]; rw [(hCol2B θ₂_in ⟨le_rfl, hin2_d.le⟩).1, hσ₂_in]; field_simp [hδ₂_pos.ne']; ring
      · dsimp [X₂]; rw [(hCol2B (3 * Real.pi / 2) ⟨hin2_d.le, le_rfl⟩).1, hσ₂_d]; field_simp [hδ₂_pos.ne']; ring
      · dsimp [X₂]
        rw [(hCol1A_shift (2 * Real.pi) ⟨le_rfl, by linarith⟩).1, sub_self, hσ₁_0]
        field_simp [hδ₁_pos.ne']; ring
      · dsimp [X₂]
        have hsub : 2 * Real.pi + θ₁_out - 2 * Real.pi = θ₁_out := by ring
        rw [(hCol1A_shift (2 * Real.pi + θ₁_out) ⟨by linarith, le_rfl⟩).1, hsub, hσ₁_out]
        field_simp [hδ₁_pos.ne']; ring
      · intro θ hθ; dsimp [Y₂]; rw [(hCol2B θ hθ).2.1]; norm_num
      · intro θ hθ
        have hin_CD : θ₂_in ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith, hin2_d.le⟩
        have hd_CD : 3 * Real.pi / 2 ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨hc_d.le, le_rfl⟩
        have hθ_CD : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2.le⟩
        have hσ_gt : 2 * Real.pi - (3 / 2) * δ₂ < σ₂ θ := by
          rw [← hσ₂_in]; exact hσ₂_mono hin_CD hθ_CD hθ.1
        have hσ_lt : σ₂ θ < 2 * Real.pi - δ₂ := by
          rw [← hσ₂_d]; exact hσ₂_mono hθ_CD hd_CD hθ.2
        have hX_mem : X₂ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
          dsimp [X₂]
          rw [(hCol2B θ ⟨hθ.1.le, hθ.2.le⟩).1]
          constructor
          · have : (2 * Real.pi - σ₂ θ) / δ₂ < 3 / 2 := by rw [div_lt_iff₀ hδ₂_pos]; linarith
            linarith
          · have : 1 < (2 * Real.pi - σ₂ θ) / δ₂ := by rw [lt_div_iff₀ hδ₂_pos]; linarith
            linarith
        have hEqOn : Set.EqOn X₂ (fun ϑ => 1 - (2 * Real.pi - σ₂ ϑ) / δ₂)
            (Set.Ioo θ₂_in (3 * Real.pi / 2)) := by
          intro ϑ hϑ; dsimp [X₂]; rw [(hCol2B ϑ ⟨hϑ.1.le, hϑ.2.le⟩).1]
        have hd_rhs : HasDerivAt (fun ϑ => 1 - (2 * Real.pi - σ₂ ϑ) / δ₂)
            (deriv σ₂ θ / δ₂) θ := by
          have h1 := (((hasDerivAt_const θ (2 * Real.pi)).sub (hσ₂_diff θ).hasDerivAt).div_const δ₂)
          have h2 := (hasDerivAt_const θ (1 : ℝ)).sub h1
          convert h2 using 1
          ring
        rw [hEqOn.deriv isOpen_Ioo hθ, hd_rhs.deriv]
        exact ⟨hX_mem, div_pos (hσ₂_deriv θ hθ_CD) hδ₂_pos⟩
      · intro θ hθ
        obtain ⟨hU, hV, _⟩ := hCore2 θ ⟨hθ.1.le, hθ.2.le⟩
        obtain ⟨h1, h2⟩ := hγ₂_Ioo θ hθ
        dsimp [X₂, Y₂]
        rw [hU, hV]
        exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩
      · intro θ hθ
        obtain ⟨hd1, hd2⟩ := hγ_coord_deriv γ₂ θ hγ₂_diff
        have hf1_diff : Differentiable ℝ (fun ϑ => 1 - (γ₂ ϑ).1) :=
          fun ϑ => ((hasDerivAt_const ϑ (1 : ℝ)).sub (hγ_coord_deriv γ₂ ϑ hγ₂_diff).1).differentiableAt
        have hf2_diff : Differentiable ℝ (fun ϑ => -(γ₂ ϑ).2) :=
          fun ϑ => (hγ_coord_deriv γ₂ ϑ hγ₂_diff).2.neg.differentiableAt
        have hEq1 : Set.EqOn (fun ϑ => 1 - (γ₂ ϑ).1) X₂ (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
          intro ϑ hϑ; dsimp [X₂]; rw [(hCore2 ϑ hϑ).1]
        have hEq2 : Set.EqOn (fun ϑ => -(γ₂ ϑ).2) Y₂ (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
          intro ϑ hϑ; dsimp [Y₂]; rw [(hCore2 ϑ hϑ).2.1]
        have hdX : deriv X₂ θ = -(deriv γ₂ θ).1 := by
          rw [← hClosed_deriv _ X₂ (3 * Real.pi / 2) (2 * Real.pi) θ hd_2pi hf1_diff hX2_diff hEq1 hθ]
          have hsub_d : HasDerivAt (fun ϑ => 1 - (γ₂ ϑ).1) (0 - (deriv γ₂ θ).1) θ :=
            (hasDerivAt_const θ (1 : ℝ)).sub hd1
          rw [hsub_d.deriv]
          ring
        have hdY : deriv Y₂ θ = -(deriv γ₂ θ).2 := by
          rw [← hClosed_deriv _ Y₂ (3 * Real.pi / 2) (2 * Real.pi) θ hd_2pi hf2_diff hY2_diff hEq2 hθ]
          exact hd2.neg.deriv
        obtain ⟨hU, hV, _⟩ := hCore2 θ hθ
        dsimp [X₂, Y₂]
        rw [hU, hV, hdX, hdY]
        have hstar := hγ₂_star θ hθ
        linarith
      · intro θ hθ; dsimp [Y₂]; rw [(hCol1A_shift θ hθ).2.1]; norm_num
      · intro θ hθ
        let θ' : ℝ := θ - 2 * Real.pi
        have h0_AB : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, h0_b.le⟩
        have hout_AB : θ₁_out ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨h0_out1.le, by linarith⟩
        have hθ'_AB : θ' ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
          ⟨by dsimp [θ']; linarith [hθ.1], by dsimp [θ']; linarith [hθ.2]⟩
        have hσ_gt : δ₁ < σ₁ θ' := by
          rw [← hσ₁_0]; exact hσ₁_mono h0_AB hθ'_AB (by dsimp [θ']; linarith [hθ.1])
        have hσ_lt : σ₁ θ' < (3 / 2) * δ₁ := by
          rw [← hσ₁_out]; exact hσ₁_mono hθ'_AB hout_AB (by dsimp [θ']; linarith [hθ.2])
        have hX_mem : X₂ θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
          dsimp [X₂]
          rw [(hCol1A_shift θ ⟨hθ.1.le, hθ.2.le⟩).1]
          change 1 - σ₁ θ' / δ₁ ∈ Set.Ioo (-1 / 2 : ℝ) 0
          constructor
          · have : σ₁ θ' / δ₁ < 3 / 2 := by rw [div_lt_iff₀ hδ₁_pos]; linarith
            linarith
          · have : 1 < σ₁ θ' / δ₁ := by rw [lt_div_iff₀ hδ₁_pos]; linarith
            linarith
        have hEqOn : Set.EqOn X₂ (fun ϑ => 1 - σ₁ (ϑ - 2 * Real.pi) / δ₁)
            (Set.Ioo (2 * Real.pi) (2 * Real.pi + θ₁_out)) := by
          intro ϑ hϑ; dsimp [X₂]; rw [(hCol1A_shift ϑ ⟨hϑ.1.le, hϑ.2.le⟩).1]
        have hd_shift : HasDerivAt (fun ϑ => σ₁ (ϑ - 2 * Real.pi)) (deriv σ₁ θ' * 1) θ :=
          HasDerivAt.comp θ (hσ₁_diff θ').hasDerivAt ((hasDerivAt_id' θ).sub_const (2 * Real.pi))
        have hd_rhs : HasDerivAt (fun ϑ => 1 - σ₁ (ϑ - 2 * Real.pi) / δ₁)
            (0 - (deriv σ₁ θ' * 1) / δ₁) θ :=
          (hasDerivAt_const θ (1 : ℝ)).sub (hd_shift.div_const δ₁)
        rw [hEqOn.deriv isOpen_Ioo hθ, hd_rhs.deriv, mul_one]
        refine ⟨hX_mem, ?_⟩
        have hpos : 0 < deriv σ₁ θ' / δ₁ := div_pos (hσ₁_deriv θ' hθ'_AB) hδ₁_pos
        linarith
    exact ⟨hBeta_smooth, hU_smooth, hV_smooth, hU_per, hV_per, hBeta_inj, hBeta_disj,
      hK_G, hK_B, θ₁_out, θ₁_in, θ₂_out, θ₂_in,
      ⟨h0_out1, hout1_in1, hin1_b⟩, ⟨hc_out2, hout2_in2, hin2_d⟩,
      hImg_σ₁, hImg_σ₂, hExt_nonre, hCollar_sep, hK_win1, hK_win2,
      hX1_props, hX2_props⟩
  have h_s2 : ∀ (u78 v78 S_poly : ℝ → ℝ)
      (roundXY : ℝ → ℝ → ℝ → ℝ × ℝ),
      (∀ τ x y : ℝ, roundXY τ x y =
        ((1 - τ) * x + τ * (u78 (S_poly (uturnHalfTan x y)) + 1),
         (1 - τ) * y + τ * v78 (S_poly (uturnHalfTan x y)))) →
      ContDiff ℝ (⊤ : ℕ∞) S_poly →
      StrictMono S_poly →
      (∀ q : ℝ, uturnHalfTan (u78 (S_poly q) + 1) (v78 (S_poly q)) = q) →
      S_poly (-1) = 62 / 63 →
      S_poly 1 = 127 / 63 →
      S_poly (uturnHalfTan (-1 / 2) (-3 / 4)) = 58 / 63 →
      S_poly (uturnHalfTan (-1 / 2) (3 / 4)) = 131 / 63 →
      (∀ x : ℝ, x ≤ 0 →
        u78 (S_poly (uturnHalfTan x (-3 / 4))) + 1 = x ∧
        v78 (S_poly (uturnHalfTan x (-3 / 4))) = -3 / 4 ∧
        u78 (S_poly (uturnHalfTan x (3 / 4))) + 1 = x ∧
        v78 (S_poly (uturnHalfTan x (3 / 4))) = 3 / 4) →
      ContDiff ℝ (⊤ : ℕ∞) u78 →
      ContDiff ℝ (⊤ : ℕ∞) v78 →
      (∀ s ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
        u78 s ∈ Set.Icc (-3 / 2 : ℝ) (-7 / 8) ∧
        v78 s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ s ∈ Set.Ioo (62 / 63 : ℝ) (127 / 63),
        0 < u78 s + 1 ∧ u78 s + 1 ≤ 1 / 8) →
      (∀ s : ℝ,
        0 < Real.sqrt ((u78 s + 1) ^ 2 + (v78 s) ^ 2) + (u78 s + 1)) →
      (∀ x y : ℝ, 0 < Real.sqrt (x ^ 2 + y ^ 2) + x →
        let r := Real.sqrt (x ^ 2 + y ^ 2)
        let q := uturnHalfTan x y
        x = r * (1 - q ^ 2) / (1 + q ^ 2) ∧ y = r * (2 * q) / (1 + q ^ 2)) →
      (∀ (x y : ℝ → ℝ) (x' y' t : ℝ),
        HasDerivAt x x' t →
        HasDerivAt y y' t →
        0 < Real.sqrt (x t ^ 2 + y t ^ 2) →
        0 < Real.sqrt (x t ^ 2 + y t ^ 2) + x t →
        HasDerivAt (fun τ => uturnHalfTan (x τ) (y τ))
          ((x t * y' - y t * x') /
            (Real.sqrt (x t ^ 2 + y t ^ 2) * (Real.sqrt (x t ^ 2 + y t ^ 2) + x t))) t) →
      (∀ (ρ q : ℝ → ℝ) (ρ' q' t : ℝ),
        HasDerivAt ρ ρ' t →
        HasDerivAt q q' t →
        0 < ρ t →
        q' ≠ 0 →
        deriv (fun τ => ρ τ * (1 - q τ ^ 2) / (1 + q τ ^ 2)) t ≠ 0 ∨
          deriv (fun τ => ρ τ * (2 * q τ) / (1 + q τ ^ 2)) t ≠ 0) →
      ∀ (X Y : ℝ → ℝ) (a b c d : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) X →
      ContDiff ℝ (⊤ : ℕ∞) Y →
      a < b → b < c → c < d →
      X a = -1 / 2 → X b = 0 → X c = 0 → X d = -1 / 2 →
      (∀ θ ∈ Set.Icc a b, Y θ = -3 / 4) →
      (∀ θ ∈ Set.Ioo a b, X θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ 0 < deriv X θ) →
      (∀ θ ∈ Set.Ioo b c, X θ ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧ Y θ ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ θ ∈ Set.Icc b c, 0 < X θ * deriv Y θ - Y θ * deriv X θ) →
      (∀ θ ∈ Set.Icc c d, Y θ = 3 / 4) →
      (∀ θ ∈ Set.Ioo c d, X θ ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ deriv X θ < 0) →
      (∀ t : ℝ, ∀ θ ∈ Set.Icc a d,
        ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => roundXY (symmStep p.1) (X p.2) (Y p.2)) (t, θ)) ∧
      (∀ t : ℝ, ∀ θ ∈ Set.Icc a b ∪ Set.Icc c d,
        roundXY (symmStep t) (X θ) (Y θ) = (X θ, Y θ)) ∧
      (∀ θ : ℝ, roundXY (symmStep 0) (X θ) (Y θ) = (X θ, Y θ)) ∧
      (∀ θ : ℝ, roundXY (symmStep 1) (X θ) (Y θ) =
        (u78 (S_poly (uturnHalfTan (X θ) (Y θ))) + 1,
         v78 (S_poly (uturnHalfTan (X θ) (Y θ))))) ∧
      ((fun θ => S_poly (uturnHalfTan (X θ) (Y θ))) '' Set.Icc a d = Set.Icc (58 / 63 : ℝ) (131 / 63)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc a d,
        (roundXY (symmStep t) (X θ) (Y θ)).1 ∈ Set.Icc (-1 / 2 : ℝ) (3 / 4) ∧
        (roundXY (symmStep t) (X θ) (Y θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo b c,
        (roundXY (symmStep t) (X θ) (Y θ)).1 ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧
        (roundXY (symmStep t) (X θ) (Y θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (fun θ => roundXY (symmStep t) (X θ) (Y θ)) (Set.Icc a d)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo a d,
        deriv (fun ϑ => (roundXY (symmStep t) (X ϑ) (Y ϑ)).1) θ ≠ 0 ∨
        deriv (fun ϑ => (roundXY (symmStep t) (X ϑ) (Y ϑ)).2) θ ≠ 0) := by
    clear h_s1 B_vt G_rot K_sum gx gy ε_s r_G r_B δ₁ δ₂ τ₁ τ_B τ_sum σ₁ σ₂ γ₁ γ₂ S_poly V_inv
      hMiter hEps hDisj_rot hrG_pos hrB_pos hrB_le hδ₂_eq hPush_B hWit
      hS_smooth hS_mono hS_right hS_neg1 hS_pos1 hS_in hS_out hS_collar
      hU78_smooth hV78_smooth hUV78_Icc hU78_Ioo hPos78 hHalf_rec hHalf_deriv hRad_imm
      hX1_smooth hVinv_smooth hX1_deriv hVinv_left hBeta_proj
    intro u78 v78 S_poly roundXY hRound_def hS_smooth hS_mono hS_right hS_neg1 hS_pos1
      hS_in hS_out hS_collar hU78_smooth hV78_smooth hUV78_Icc hU78_Ioo hPos78
      hHalf_rec hHalf_deriv hRad_imm X Y a b c d hX_smooth hY_smooth hab hbc hcd
      hXa hXb hXc hXd hY_ab hX_ab hXY_bc hStar_bc hY_cd hX_cd
    have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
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
    have hSymm_Icc : ∀ t : ℝ, 0 ≤ symmStep t ∧ symmStep t ≤ 1 := by
      intro t
      unfold symmStep
      have h0 := Real.smoothTransition.nonneg t
      have h1 := Real.smoothTransition.le_one t
      have h0' := Real.smoothTransition.nonneg (1 - t)
      have h1' := Real.smoothTransition.le_one (1 - t)
      exact ⟨by linarith, by linarith⟩
    have hX_Icc_ab : ∀ θ ∈ Set.Icc a b, X θ ∈ Set.Icc (-1 / 2 : ℝ) 0 := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | ha_lt
      · rw [hXa]; constructor <;> norm_num
      · rcases eq_or_lt_of_le hθ.2 with rfl | hb_lt
        · rw [hXb]; constructor <;> norm_num
        · have h := (hX_ab θ ⟨ha_lt, hb_lt⟩).1
          exact ⟨h.1.le, h.2.le⟩
    have hX_Icc_cd : ∀ θ ∈ Set.Icc c d, X θ ∈ Set.Icc (-1 / 2 : ℝ) 0 := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hc_lt
      · rw [hXc]; constructor <;> norm_num
      · rcases eq_or_lt_of_le hθ.2 with rfl | hd_lt
        · rw [hXd]; constructor <;> norm_num
        · have h := (hX_cd θ ⟨hc_lt, hd_lt⟩).1
          exact ⟨h.1.le, h.2.le⟩
    have hPos_ad : ∀ θ ∈ Set.Icc a d,
        0 < X θ ^ 2 + Y θ ^ 2 ∧
        0 < Real.sqrt (X θ ^ 2 + Y θ ^ 2) ∧
        0 < Real.sqrt (X θ ^ 2 + Y θ ^ 2) + X θ := by
      intro θ hθ
      by_cases h_le_b : θ ≤ b
      · have hY_eq : Y θ = -3 / 4 := hY_ab θ ⟨hθ.1, h_le_b⟩
        have hsq : 0 < X θ ^ 2 + Y θ ^ 2 := by rw [hY_eq]; nlinarith
        have hr : 0 < Real.sqrt (X θ ^ 2 + Y θ ^ 2) := Real.sqrt_pos.mpr hsq
        refine ⟨hsq, hr, ?_⟩
        by_contra hle
        have hsq_r : Real.sqrt (X θ ^ 2 + Y θ ^ 2) ^ 2 = X θ ^ 2 + Y θ ^ 2 :=
          Real.sq_sqrt hsq.le
        rw [hY_eq] at hsq_r hle hr
        nlinarith
      · by_cases h_lt_c : θ < c
        · have hX_pos : 0 < X θ := (hXY_bc θ ⟨by linarith, h_lt_c⟩).1.1
          have hsq : 0 < X θ ^ 2 + Y θ ^ 2 := by nlinarith
          have hr : 0 < Real.sqrt (X θ ^ 2 + Y θ ^ 2) := Real.sqrt_pos.mpr hsq
          exact ⟨hsq, hr, by linarith⟩
        · have hY_eq : Y θ = 3 / 4 := hY_cd θ ⟨by linarith, hθ.2⟩
          have hsq : 0 < X θ ^ 2 + Y θ ^ 2 := by rw [hY_eq]; nlinarith
          have hr : 0 < Real.sqrt (X θ ^ 2 + Y θ ^ 2) := Real.sqrt_pos.mpr hsq
          refine ⟨hsq, hr, ?_⟩
          by_contra hle
          have hsq_r : Real.sqrt (X θ ^ 2 + Y θ ^ 2) ^ 2 = X θ ^ 2 + Y θ ^ 2 :=
            Real.sq_sqrt hsq.le
          rw [hY_eq] at hsq_r hle hr
          nlinarith
    let Q : ℝ → ℝ := fun θ => uturnHalfTan (X θ) (Y θ)
    let s_fn : ℝ → ℝ := fun θ => S_poly (Q θ)
    have hQ_contDiffAt : ∀ θ ∈ Set.Icc a d, ContDiffAt ℝ (⊤ : ℕ∞) Q θ := by
      intro θ hθ
      obtain ⟨hsq, _, hden⟩ := hPos_ad θ hθ
      have hX_at : ContDiffAt ℝ (⊤ : ℕ∞) X θ := hX_smooth.contDiffAt
      have hY_at : ContDiffAt ℝ (⊤ : ℕ∞) Y θ := hY_smooth.contDiffAt
      have hSq_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun ϑ => X ϑ ^ 2 + Y ϑ ^ 2) θ :=
        (hX_at.pow 2).add (hY_at.pow 2)
      have hSqrt_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun ϑ => Real.sqrt (X ϑ ^ 2 + Y ϑ ^ 2)) θ :=
        hSq_at.sqrt (ne_of_gt hsq)
      exact hY_at.div (hSqrt_at.add hX_at) (ne_of_gt hden)
    have hJoint_smooth : ∀ t : ℝ, ∀ θ ∈ Set.Icc a d,
        ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => roundXY (symmStep p.1) (X p.2) (Y p.2)) (t, θ) := by
      intro t θ hθ
      have hEq : (fun p : ℝ × ℝ => roundXY (symmStep p.1) (X p.2) (Y p.2)) =
          fun p : ℝ × ℝ =>
            ((1 - symmStep p.1) * X p.2 + symmStep p.1 * (u78 (s_fn p.2) + 1),
             (1 - symmStep p.1) * Y p.2 + symmStep p.1 * v78 (s_fn p.2)) := by
        funext p
        exact hRound_def (symmStep p.1) (X p.2) (Y p.2)
      rw [hEq]
      have hTau_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => symmStep p.1) (t, θ) :=
        (hSymm_smooth.comp contDiff_fst).contDiffAt
      have hXp_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => X p.2) (t, θ) :=
        (hX_smooth.comp contDiff_snd).contDiffAt
      have hYp_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Y p.2) (t, θ) :=
        (hY_smooth.comp contDiff_snd).contDiffAt
      have hs_1d : ContDiffAt ℝ (⊤ : ℕ∞) s_fn (t, θ).2 :=
        hS_smooth.contDiffAt.comp θ (hQ_contDiffAt θ hθ)
      have hs_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => s_fn p.2) (t, θ) :=
        hs_1d.comp (t, θ) contDiff_snd.contDiffAt
      have hU_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => u78 (s_fn p.2)) (t, θ) :=
        hU78_smooth.contDiffAt.comp (t, θ) hs_at
      have hV_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => v78 (s_fn p.2)) (t, θ) :=
        hV78_smooth.contDiffAt.comp (t, θ) hs_at
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - symmStep p.1) * X p.2 + symmStep p.1 * (u78 (s_fn p.2) + 1)) (t, θ) :=
        ((contDiffAt_const.sub hTau_at).mul hXp_at).add (hTau_at.mul (hU_at.add contDiffAt_const))
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - symmStep p.1) * Y p.2 + symmStep p.1 * v78 (s_fn p.2)) (t, θ) :=
        ((contDiffAt_const.sub hTau_at).mul hYp_at).add (hTau_at.mul hV_at)
      exact h1.prodMk h2
    have hCollar_fix : ∀ t : ℝ, ∀ θ ∈ Set.Icc a b ∪ Set.Icc c d,
        roundXY (symmStep t) (X θ) (Y θ) = (X θ, Y θ) := by
      intro t θ hθ
      rw [hRound_def]
      rcases hθ with h_ab | h_cd
      · have hX_le : X θ ≤ 0 := (hX_Icc_ab θ h_ab).2
        have hY_eq : Y θ = -3 / 4 := hY_ab θ h_ab
        rw [hY_eq]
        obtain ⟨hU_eq, hV_eq, _, _⟩ := hS_collar (X θ) hX_le
        rw [hU_eq, hV_eq]
        ext <;> ring
      · have hX_le : X θ ≤ 0 := (hX_Icc_cd θ h_cd).2
        have hY_eq : Y θ = 3 / 4 := hY_cd θ h_cd
        rw [hY_eq]
        obtain ⟨_, _, hU_eq, hV_eq⟩ := hS_collar (X θ) hX_le
        rw [hU_eq, hV_eq]
        ext <;> ring
    have hEval0 : ∀ θ : ℝ, roundXY (symmStep 0) (X θ) (Y θ) = (X θ, Y θ) := by
      intro θ
      rw [hRound_def, hSymm0]
      ext <;> ring
    have hEval1 : ∀ θ : ℝ, roundXY (symmStep 1) (X θ) (Y θ) =
        (u78 (S_poly (uturnHalfTan (X θ) (Y θ))) + 1,
         v78 (S_poly (uturnHalfTan (X θ) (Y θ)))) := by
      intro θ
      rw [hRound_def, hSymm1]
      ext <;> ring
    have hX_diff : Differentiable ℝ X := hX_smooth.differentiable (by decide)
    have hY_diff : Differentiable ℝ Y := hY_smooth.differentiable (by decide)
    have hQ_hasDeriv : ∀ θ ∈ Set.Ioo a d,
        HasDerivAt Q
          ((X θ * deriv Y θ - Y θ * deriv X θ) /
            (Real.sqrt (X θ ^ 2 + Y θ ^ 2) * (Real.sqrt (X θ ^ 2 + Y θ ^ 2) + X θ))) θ ∧
        0 < (X θ * deriv Y θ - Y θ * deriv X θ) /
          (Real.sqrt (X θ ^ 2 + Y θ ^ 2) * (Real.sqrt (X θ ^ 2 + Y θ ^ 2) + X θ)) := by
      intro θ hθ
      obtain ⟨_, hr, hden⟩ := hPos_ad θ ⟨hθ.1.le, hθ.2.le⟩
      have hd : HasDerivAt Q
          ((X θ * deriv Y θ - Y θ * deriv X θ) /
            (Real.sqrt (X θ ^ 2 + Y θ ^ 2) * (Real.sqrt (X θ ^ 2 + Y θ ^ 2) + X θ))) θ :=
        hHalf_deriv X Y (deriv X θ) (deriv Y θ) θ
          (hX_diff θ).hasDerivAt (hY_diff θ).hasDerivAt hr hden
      refine ⟨hd, div_pos ?_ (mul_pos hr hden)⟩
      by_cases h_lt_b : θ < b
      · have hY_on : Set.EqOn Y (fun _ : ℝ => (-3 / 4 : ℝ)) (Set.Ioo a b) :=
          fun ϑ hϑ => hY_ab ϑ ⟨hϑ.1.le, hϑ.2.le⟩
        have hdY : deriv Y θ = 0 := by
          rw [hY_on.deriv isOpen_Ioo ⟨hθ.1, h_lt_b⟩]
          simp
        have hY_val : Y θ = -3 / 4 := hY_ab θ ⟨hθ.1.le, h_lt_b.le⟩
        have hdX : 0 < deriv X θ := (hX_ab θ ⟨hθ.1, h_lt_b⟩).2
        rw [hdY, hY_val]
        linarith
      · by_cases h_le_c : θ ≤ c
        · exact hStar_bc θ ⟨by linarith, h_le_c⟩
        · have hY_on : Set.EqOn Y (fun _ : ℝ => (3 / 4 : ℝ)) (Set.Ioo c d) :=
            fun ϑ hϑ => hY_cd ϑ ⟨hϑ.1.le, hϑ.2.le⟩
          have hdY : deriv Y θ = 0 := by
            rw [hY_on.deriv isOpen_Ioo ⟨by linarith, hθ.2⟩]
            simp
          have hY_val : Y θ = 3 / 4 := hY_cd θ ⟨by linarith, hθ.2.le⟩
          have hdX : deriv X θ < 0 := (hX_cd θ ⟨by linarith, hθ.2⟩).2
          rw [hdY, hY_val]
          linarith
    have hQ_contOn : ContinuousOn Q (Set.Icc a d) :=
      fun θ hθ => (hQ_contDiffAt θ hθ).continuousAt.continuousWithinAt
    have hQ_mono : StrictMonoOn Q (Set.Icc a d) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a d) hQ_contOn
      intro θ hθ
      rw [interior_Icc] at hθ
      obtain ⟨hd, hpos⟩ := hQ_hasDeriv θ hθ
      rwa [hd.deriv]
    have hs_mono : StrictMonoOn s_fn (Set.Icc a d) :=
      hS_mono.comp_strictMonoOn hQ_mono
    have hs_contOn : ContinuousOn s_fn (Set.Icc a d) :=
      hS_smooth.continuous.comp_continuousOn hQ_contOn
    have hs_a : s_fn a = 58 / 63 := by
      dsimp [s_fn, Q]
      rw [hXa, hY_ab a ⟨le_rfl, hab.le⟩, hS_in]
    have hs_b : s_fn b = 62 / 63 := by
      dsimp [s_fn, Q]
      rw [hXb, hY_ab b ⟨hab.le, le_rfl⟩]
      have hq_b : uturnHalfTan 0 (-3 / 4) = -1 := by
        unfold uturnHalfTan
        have hsq : (0 : ℝ) ^ 2 + (-3 / 4) ^ 2 = (3 / 4) ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hq_b, hS_neg1]
    have hs_c : s_fn c = 127 / 63 := by
      dsimp [s_fn, Q]
      rw [hXc, hY_cd c ⟨le_rfl, hcd.le⟩]
      have hq_c : uturnHalfTan 0 (3 / 4) = 1 := by
        unfold uturnHalfTan
        have hsq : (0 : ℝ) ^ 2 + (3 / 4) ^ 2 = (3 / 4) ^ 2 := by norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hq_c, hS_pos1]
    have hs_d : s_fn d = 131 / 63 := by
      dsimp [s_fn, Q]
      rw [hXd, hY_cd d ⟨hcd.le, le_rfl⟩, hS_out]
    have had_le : a ≤ d := by linarith
    have hs_img : s_fn '' Set.Icc a d = Set.Icc (58 / 63 : ℝ) (131 / 63) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨θ, hθ, rfl⟩
        rw [← hs_a, ← hs_d]
        exact ⟨hs_mono.monotoneOn ⟨le_rfl, had_le⟩ hθ hθ.1,
               hs_mono.monotoneOn hθ ⟨had_le, le_rfl⟩ hθ.2⟩
      · rw [← hs_a, ← hs_d]
        exact intermediate_value_Icc had_le hs_contOn
    have hBounds_bc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo b c,
        (roundXY (symmStep t) (X θ) (Y θ)).1 ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧
        (roundXY (symmStep t) (X θ) (Y θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro t _ θ hθ
      obtain ⟨hτ0, hτ1⟩ := hSymm_Icc t
      have hb_mem : b ∈ Set.Icc a d := ⟨hab.le, by linarith⟩
      have hc_mem : c ∈ Set.Icc a d := ⟨by linarith, hcd.le⟩
      have hθ_mem : θ ∈ Set.Icc a d := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hs_gt : 62 / 63 < s_fn θ := by
        rw [← hs_b]
        exact hs_mono hb_mem hθ_mem hθ.1
      have hs_lt : s_fn θ < 127 / 63 := by
        rw [← hs_c]
        exact hs_mono hθ_mem hc_mem hθ.2
      obtain ⟨hU_gt, hU_le⟩ := hU78_Ioo (s_fn θ) ⟨hs_gt, hs_lt⟩
      obtain ⟨_, hV_mem⟩ := hUV78_Icc (s_fn θ) ⟨by linarith, by linarith⟩
      obtain ⟨hX_mem, hY_mem⟩ := hXY_bc θ hθ
      rw [hRound_def]
      dsimp only
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rcases le_total (symmStep t) (1 / 2) with hhalf | hhalf <;> nlinarith [hX_mem.1]
      · rcases le_total (symmStep t) (1 / 2) with hhalf | hhalf <;> nlinarith [hX_mem.2]
      · nlinarith [hY_mem.1, hV_mem.1]
      · nlinarith [hY_mem.2, hV_mem.2]
    have hBounds_ad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc a d,
        (roundXY (symmStep t) (X θ) (Y θ)).1 ∈ Set.Icc (-1 / 2 : ℝ) (3 / 4) ∧
        (roundXY (symmStep t) (X θ) (Y θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
      intro t ht θ hθ
      by_cases h_le_b : θ ≤ b
      · rw [hCollar_fix t θ (Or.inl ⟨hθ.1, h_le_b⟩), hY_ab θ ⟨hθ.1, h_le_b⟩]
        have hx := hX_Icc_ab θ ⟨hθ.1, h_le_b⟩
        exact ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by norm_num, by norm_num⟩⟩
      · by_cases h_lt_c : θ < c
        · obtain ⟨h1, h2⟩ := hBounds_bc t ht θ ⟨by linarith, h_lt_c⟩
          exact ⟨⟨by linarith [h1.1], h1.2.le⟩, h2⟩
        · rw [hCollar_fix t θ (Or.inr ⟨by linarith, hθ.2⟩), hY_cd θ ⟨by linarith, hθ.2⟩]
          have hx := hX_Icc_cd θ ⟨by linarith, hθ.2⟩
          exact ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨by norm_num, by norm_num⟩⟩
    have h78_sq_pos : ∀ s : ℝ,
        0 < (u78 s + 1) ^ 2 + (v78 s) ^ 2 ∧
        0 < Real.sqrt ((u78 s + 1) ^ 2 + (v78 s) ^ 2) := by
      intro s
      have hpos := hPos78 s
      have hsq : 0 < (u78 s + 1) ^ 2 + (v78 s) ^ 2 := by
        by_contra hle
        have h0 : (u78 s + 1) ^ 2 + (v78 s) ^ 2 = 0 := by nlinarith
        have hu0 : u78 s + 1 = 0 := by nlinarith
        rw [h0, Real.sqrt_zero, hu0] at hpos
        norm_num at hpos
      exact ⟨hsq, Real.sqrt_pos.mpr hsq⟩
    let r₀ : ℝ → ℝ := fun θ => Real.sqrt (X θ ^ 2 + Y θ ^ 2)
    let r₁ : ℝ → ℝ := fun θ => Real.sqrt ((u78 (s_fn θ) + 1) ^ 2 + (v78 (s_fn θ)) ^ 2)
    have hRad_eq : ∀ (τ θ : ℝ), θ ∈ Set.Icc a d →
        let ρ := (1 - τ) * r₀ θ + τ * r₁ θ
        roundXY τ (X θ) (Y θ) =
          (ρ * (1 - Q θ ^ 2) / (1 + Q θ ^ 2), ρ * (2 * Q θ) / (1 + Q θ ^ 2)) := by
      intro τ θ hθ
      dsimp only
      obtain ⟨_, _, hden0⟩ := hPos_ad θ hθ
      obtain ⟨hX_rec, hY_rec⟩ := hHalf_rec (X θ) (Y θ) hden0
      obtain ⟨hU_rec, hV_rec⟩ :=
        hHalf_rec (u78 (s_fn θ) + 1) (v78 (s_fn θ)) (hPos78 (s_fn θ))
      have hq78 : uturnHalfTan (u78 (s_fn θ) + 1) (v78 (s_fn θ)) = Q θ :=
        hS_right (Q θ)
      have hX_rec' : X θ = r₀ θ * (1 - Q θ ^ 2) / (1 + Q θ ^ 2) := hX_rec
      have hY_rec' : Y θ = r₀ θ * (2 * Q θ) / (1 + Q θ ^ 2) := hY_rec
      have hU_rec' : u78 (s_fn θ) + 1 = r₁ θ * (1 - Q θ ^ 2) / (1 + Q θ ^ 2) := by
        simpa [r₁, hq78] using hU_rec
      have hV_rec' : v78 (s_fn θ) = r₁ θ * (2 * Q θ) / (1 + Q θ ^ 2) := by
        simpa [r₁, hq78] using hV_rec
      rw [hRound_def]
      change ((1 - τ) * X θ + τ * (u78 (s_fn θ) + 1),
              (1 - τ) * Y θ + τ * v78 (s_fn θ)) = _
      ext
      · dsimp only
        have hsub1 : (1 - τ) * X θ + τ * (u78 (s_fn θ) + 1) =
            (1 - τ) * (r₀ θ * (1 - Q θ ^ 2) / (1 + Q θ ^ 2)) +
            τ * (r₁ θ * (1 - Q θ ^ 2) / (1 + Q θ ^ 2)) := by
          rw [← hX_rec', ← hU_rec']
        rw [hsub1]
        ring
      · dsimp only
        have hsub2 : (1 - τ) * Y θ + τ * v78 (s_fn θ) =
            (1 - τ) * (r₀ θ * (2 * Q θ) / (1 + Q θ ^ 2)) +
            τ * (r₁ θ * (2 * Q θ) / (1 + Q θ ^ 2)) := by
          rw [← hY_rec', ← hV_rec']
        rw [hsub2]
        ring
    have hRay_inv : ∀ (ρ q : ℝ), 0 < ρ →
        uturnHalfTan (ρ * (1 - q ^ 2) / (1 + q ^ 2)) (ρ * (2 * q) / (1 + q ^ 2)) = q := by
      intro ρ q hρ
      unfold uturnHalfTan
      have h1q : 0 < 1 + q ^ 2 := by positivity
      have hsq : (ρ * (1 - q ^ 2) / (1 + q ^ 2)) ^ 2 + (ρ * (2 * q) / (1 + q ^ 2)) ^ 2 = ρ ^ 2 := by
        field_simp [h1q.ne']
        ring
      rw [hsq, Real.sqrt_sq hρ.le]
      have hden : ρ + ρ * (1 - q ^ 2) / (1 + q ^ 2) = 2 * ρ / (1 + q ^ 2) := by
        field_simp [h1q.ne']
        ring
      rw [hden]
      field_simp [h1q.ne', hρ.ne']
    have hInj_ad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Set.InjOn (fun θ => roundXY (symmStep t) (X θ) (Y θ)) (Set.Icc a d) := by
      intro t _ θ₁ hθ₁ θ₂ hθ₂ hEq
      dsimp only at hEq
      obtain ⟨hτ0, hτ1⟩ := hSymm_Icc t
      have hr0_1 : 0 < r₀ θ₁ := (hPos_ad θ₁ hθ₁).2.1
      have hr1_1 : 0 < r₁ θ₁ := (h78_sq_pos (s_fn θ₁)).2
      have hρ1 : 0 < (1 - symmStep t) * r₀ θ₁ + symmStep t * r₁ θ₁ := by
        rcases le_total (symmStep t) (1 / 2) with hhalf | hhalf <;> nlinarith
      have hr0_2 : 0 < r₀ θ₂ := (hPos_ad θ₂ hθ₂).2.1
      have hr1_2 : 0 < r₁ θ₂ := (h78_sq_pos (s_fn θ₂)).2
      have hρ2 : 0 < (1 - symmStep t) * r₀ θ₂ + symmStep t * r₁ θ₂ := by
        rcases le_total (symmStep t) (1 / 2) with hhalf | hhalf <;> nlinarith
      have hQ1 : uturnHalfTan (roundXY (symmStep t) (X θ₁) (Y θ₁)).1
          (roundXY (symmStep t) (X θ₁) (Y θ₁)).2 = Q θ₁ := by
        rw [hRad_eq (symmStep t) θ₁ hθ₁]
        exact hRay_inv _ (Q θ₁) hρ1
      have hQ2 : uturnHalfTan (roundXY (symmStep t) (X θ₂) (Y θ₂)).1
          (roundXY (symmStep t) (X θ₂) (Y θ₂)).2 = Q θ₂ := by
        rw [hRad_eq (symmStep t) θ₂ hθ₂]
        exact hRay_inv _ (Q θ₂) hρ2
      have hQ_eq : Q θ₁ = Q θ₂ := by
        rw [← hQ1, ← hQ2, hEq]
      exact hQ_mono.injOn hθ₁ hθ₂ hQ_eq
    have hImm_ad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo a d,
        deriv (fun ϑ => (roundXY (symmStep t) (X ϑ) (Y ϑ)).1) θ ≠ 0 ∨
        deriv (fun ϑ => (roundXY (symmStep t) (X ϑ) (Y ϑ)).2) θ ≠ 0 := by
      intro t _ θ hθ
      obtain ⟨hτ0, hτ1⟩ := hSymm_Icc t
      let τ := symmStep t
      let ρ : ℝ → ℝ := fun ϑ => (1 - τ) * r₀ ϑ + τ * r₁ ϑ
      have hEq1 : Set.EqOn (fun ϑ => (roundXY τ (X ϑ) (Y ϑ)).1)
          (fun ϑ => ρ ϑ * (1 - Q ϑ ^ 2) / (1 + Q ϑ ^ 2)) (Set.Ioo a d) := by
        intro ϑ hϑ
        dsimp only
        rw [hRad_eq τ ϑ ⟨hϑ.1.le, hϑ.2.le⟩]
      have hEq2 : Set.EqOn (fun ϑ => (roundXY τ (X ϑ) (Y ϑ)).2)
          (fun ϑ => ρ ϑ * (2 * Q ϑ) / (1 + Q ϑ ^ 2)) (Set.Ioo a d) := by
        intro ϑ hϑ
        dsimp only
        rw [hRad_eq τ ϑ ⟨hϑ.1.le, hϑ.2.le⟩]
      rw [hEq1.deriv isOpen_Ioo hθ, hEq2.deriv isOpen_Ioo hθ]
      obtain ⟨hQ_d, hQ_pos⟩ := hQ_hasDeriv θ hθ
      obtain ⟨hsq0, hr0_pos, _⟩ := hPos_ad θ ⟨hθ.1.le, hθ.2.le⟩
      obtain ⟨hsq1, hr1_pos⟩ := h78_sq_pos (s_fn θ)
      have hρ_pos : 0 < ρ θ := by
        dsimp [ρ]
        rcases le_total τ (1 / 2) with hhalf | hhalf <;> nlinarith
      have hr0_diff : DifferentiableAt ℝ r₀ θ :=
        (((hX_diff θ).pow 2).add ((hY_diff θ).pow 2)).sqrt (ne_of_gt hsq0)
      have hs_diff : DifferentiableAt ℝ s_fn θ :=
        ((hS_smooth.differentiable (by decide)) (Q θ)).comp θ hQ_d.differentiableAt
      have hu1_diff : DifferentiableAt ℝ (fun ϑ => u78 (s_fn ϑ) + 1) θ :=
        (((hU78_smooth.differentiable (by decide)) (s_fn θ)).comp θ hs_diff).add_const 1
      have hv1_diff : DifferentiableAt ℝ (fun ϑ => v78 (s_fn ϑ)) θ :=
        ((hV78_smooth.differentiable (by decide)) (s_fn θ)).comp θ hs_diff
      have hr1_diff : DifferentiableAt ℝ r₁ θ :=
        ((hu1_diff.pow 2).add (hv1_diff.pow 2)).sqrt (ne_of_gt hsq1)
      have hρ_diff : DifferentiableAt ℝ ρ θ :=
        (hr0_diff.const_mul (1 - τ)).add (hr1_diff.const_mul τ)
      exact hRad_imm ρ Q (deriv ρ θ) _ θ hρ_diff.hasDerivAt hQ_d hρ_pos (ne_of_gt hQ_pos)
    exact ⟨hJoint_smooth, hCollar_fix, hEval0, hEval1, hs_img, hBounds_ad, hBounds_bc, hInj_ad, hImm_ad⟩
  have h_s3_s4 : ∀ (G_rot K_sum : Knot) (avoid_set : Set R3)
      (M_G0 f₁ : R3) (ε_s r_G r_B δ₁ δ₂ : ℝ)
      (β_box : ℝ × (ℝ × ℝ) → R3)
      (bPushCurve : ℝ → R3)
      (σ₁ σ₂ eqX1 S_poly u78 v78 symmStepFn U_raw V_raw : ℝ → ℝ)
      (uturnHalfTan2 : ℝ → ℝ → ℝ)
      (roundXY : ℝ → ℝ → ℝ → ℝ × ℝ)
      (mod2pi : ℝ → ℝ)
      (Γ_A : ℝ → ℝ → R3)
      (θ₁_out θ₁_in θ₂_out θ₂_in : ℝ),
      (∀ θ : ℝ, mod2pi θ = θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)) →
      (∀ t θ : ℝ, Γ_A t θ =
        let θ₀ := mod2pi θ
        if Real.pi / 2 < θ₀ ∧ θ₀ < Real.pi then
          let xy := roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)
          β_box (xy.1 - 1, (xy.2, 0))
        else if 3 * Real.pi / 2 < θ₀ ∧ θ₀ < 2 * Real.pi then
          let xy := roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ)
          β_box (1 - xy.1, (-xy.2, 0))
        else
          K_sum.curve θ) →
      (ε_s = 1 ∨ ε_s = -1) →
      0 < r_G → 0 < r_B →
      Disjoint (Set.range G_rot.curve) avoid_set →
      Disjoint (Set.range bPushCurve) avoid_set →
      ContDiff ℝ (⊤ : ℕ∞) β_box →
      Set.InjOn β_box openBandBox3 →
      Disjoint (β_box '' openBandBox3) avoid_set →
      ContDiff ℝ (⊤ : ℕ∞) eqX1 →
      (∀ v : ℝ, min (8 * r_G) r_B ≤ deriv eqX1 v) →
      (∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v : ℝ,
        (β_box (u, (v, 0))) 2 = -(ε_s / 112) * u ∧
        inner ℝ (β_box (u, (v, 0)) - M_G0) f₁ = eqX1 v) →
      (0 < θ₁_out ∧ θ₁_out < θ₁_in ∧ θ₁_in < Real.pi / 2) →
      (Real.pi < θ₂_out ∧ θ₂_out < θ₂_in ∧ θ₂_in < 3 * Real.pi / 2) →
      (∀ θ : ℝ, U_raw (θ + 2 * Real.pi) = U_raw θ) →
      (∀ θ : ℝ, V_raw (θ + 2 * Real.pi) = V_raw θ) →
      (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), K_sum.curve θ = G_rot.curve (σ₁ θ)) →
      (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), K_sum.curve θ = bPushCurve (ε_s * σ₂ θ)) →
      σ₁ '' Set.Icc θ₁_out θ₁_in = Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) →
      σ₂ '' Set.Icc θ₂_out θ₂_in = Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) →
      (∀ θ ∈ Set.Icc θ₁_out θ₁_in ∪ Set.Icc θ₂_out θ₂_in,
        K_sum.curve θ ∉ β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
      (∀ θ ∈ Set.Icc 0 θ₁_out ∪ Set.Icc θ₁_in (Real.pi / 2) ∪
          Set.Icc Real.pi θ₂_out ∪ Set.Icc θ₂_in (3 * Real.pi / 2),
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0)) ∧
        1 ≤ |U_raw θ| ∧ |U_raw θ| ≤ 3 / 2 ∧ |V_raw θ| = 3 / 4) →
      (∀ θ ∈ Set.Icc θ₁_in θ₂_out, K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0))) →
      (∀ θ ∈ Set.Icc θ₂_in (2 * Real.pi + θ₁_out),
        K_sum.curve θ = β_box (U_raw θ, (V_raw θ, 0))) →
      (∀ t : ℝ, ∀ θ ∈ Set.Icc θ₁_in θ₂_out,
        ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => roundXY (symmStepFn p.1) (U_raw p.2 + 1) (V_raw p.2)) (t, θ)) →
      (∀ t : ℝ, ∀ θ ∈ Set.Icc θ₂_in (2 * Real.pi + θ₁_out),
        ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => roundXY (symmStepFn p.1) (1 - U_raw p.2) (-V_raw p.2)) (t, θ)) →
      (∀ t : ℝ, ∀ θ ∈ Set.Icc θ₁_in (Real.pi / 2) ∪ Set.Icc Real.pi θ₂_out,
        roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ) = (U_raw θ + 1, V_raw θ)) →
      (∀ t : ℝ, ∀ θ ∈ Set.Icc θ₂_in (3 * Real.pi / 2) ∪ Set.Icc (2 * Real.pi) (2 * Real.pi + θ₁_out),
        roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ) = (1 - U_raw θ, -V_raw θ)) →
      (∀ θ : ℝ, roundXY (symmStepFn 0) (U_raw θ + 1) (V_raw θ) = (U_raw θ + 1, V_raw θ)) →
      (∀ θ : ℝ, roundXY (symmStepFn 0) (1 - U_raw θ) (-V_raw θ) = (1 - U_raw θ, -V_raw θ)) →
      (∀ θ : ℝ, roundXY (symmStepFn 1) (U_raw θ + 1) (V_raw θ) =
        (u78 (S_poly (uturnHalfTan2 (U_raw θ + 1) (V_raw θ))) + 1,
         v78 (S_poly (uturnHalfTan2 (U_raw θ + 1) (V_raw θ))))) →
      (∀ θ : ℝ, roundXY (symmStepFn 1) (1 - U_raw θ) (-V_raw θ) =
        (u78 (S_poly (uturnHalfTan2 (1 - U_raw θ) (-V_raw θ))) + 1,
         v78 (S_poly (uturnHalfTan2 (1 - U_raw θ) (-V_raw θ))))) →
      ((fun θ => S_poly (uturnHalfTan2 (U_raw θ + 1) (V_raw θ))) '' Set.Icc θ₁_in θ₂_out =
        Set.Icc (58 / 63 : ℝ) (131 / 63)) →
      ((fun θ => S_poly (uturnHalfTan2 (1 - U_raw θ) (-V_raw θ))) ''
        Set.Icc θ₂_in (2 * Real.pi + θ₁_out) = Set.Icc (58 / 63 : ℝ) (131 / 63)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc θ₁_in θ₂_out,
        (roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)).1 ∈ Set.Icc (-1 / 2 : ℝ) (3 / 4) ∧
        (roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc θ₂_in (2 * Real.pi + θ₁_out),
        (roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ)).1 ∈ Set.Icc (-1 / 2 : ℝ) (3 / 4) ∧
        (roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        (roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)).1 ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧
        (roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
        (roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ)).1 ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧
        (roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ)).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Set.InjOn (fun θ => roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)) (Set.Icc θ₁_in θ₂_out)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Set.InjOn (fun θ => roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ))
          (Set.Icc θ₂_in (2 * Real.pi + θ₁_out))) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo θ₁_in θ₂_out,
        deriv (fun ϑ => (roundXY (symmStepFn t) (U_raw ϑ + 1) (V_raw ϑ)).1) θ ≠ 0 ∨
        deriv (fun ϑ => (roundXY (symmStepFn t) (U_raw ϑ + 1) (V_raw ϑ)).2) θ ≠ 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ioo θ₂_in (2 * Real.pi + θ₁_out),
        deriv (fun ϑ => (roundXY (symmStepFn t) (1 - U_raw ϑ) (-V_raw ϑ)).1) θ ≠ 0 ∨
        deriv (fun ϑ => (roundXY (symmStepFn t) (1 - U_raw ϑ) (-V_raw ϑ)).2) θ ≠ 0) →
      IsSmoothKnotFamily Γ_A ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_A t)) avoid_set) ∧
      Set.range (Γ_A 0) = Set.range K_sum.curve ∧
      Set.range (Γ_A 1) =
        (G_rot.curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) ∪
        ((fun s => β_box (u78 s, (v78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63)) ∪
        ((fun φ => bPushCurve (ε_s * φ)) '' Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) ∪
        ((fun s => β_box (-u78 s, (-v78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63)) := by
    clear h_s1 h_s2 B_vt G_rot K_sum gx gy ε_s r_G r_B δ₁ δ₂ τ₁ τ_B τ_sum σ₁ σ₂ γ₁ γ₂ S_poly V_inv
      hMiter hEps hDisj_rot hrG_pos hrB_pos hrB_le hδ₂_eq hPush_B hWit
      hS_smooth hS_mono hS_right hS_neg1 hS_pos1 hS_in hS_out hS_collar
      hU78_smooth hV78_smooth hUV78_Icc hU78_Ioo hPos78 hHalf_rec hHalf_deriv hRad_imm
      hX1_smooth hVinv_smooth hX1_deriv hVinv_left hBeta_proj
    intro G_rot K_sum avoid_set M_G0 f₁ ε_s r_G r_B δ₁ δ₂ β_box bPushCurve
      σ₁ σ₂ eqX1 S_poly u78 v78 symmStepFn U_raw V_raw uturnHalfTan2 roundXY mod2pi Γ_A
      θ₁_out θ₁_in θ₂_out θ₂_in hMod_def hΓ_def hEps hrG_pos hrB_pos
      hDisj_rot hDisj_bPush hBeta_smooth hBeta_inj hBeta_disj hX1_smooth hX1_deriv hBeta_proj
      hCut1 hCut2 hU_per hV_per hK_G hK_B hImg_σ₁ hImg_σ₂ hExt_nonre hCollar_sep
      hK_win1 hK_win2 hR1_smooth hR2_smooth hR1_col hR2_col hR1_0 hR2_0 hR1_1 hR2_1
      hR1_img hR2_img hR1_ad hR2_ad hR1_bc hR2_bc hR1_inj hR2_inj hR1_imm hR2_imm
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hMod_per : ∀ θ : ℝ, mod2pi (θ + 2 * Real.pi) = mod2pi θ := by
      intro θ
      rw [hMod_def, hMod_def]
      have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        field_simp [h2pi_pos.ne']
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    have hMod_Ico : ∀ θ : ℝ, mod2pi θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro θ
      rw [hMod_def]
      constructor
      · have hfl : (Int.floor (θ / (2 * Real.pi)) : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
        have hmul := (le_div_iff₀ h2pi_pos).mp hfl
        linarith
      · have hlt : θ / (2 * Real.pi) < (Int.floor (θ / (2 * Real.pi)) : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hmul := (div_lt_iff₀ h2pi_pos).mp hlt
        linarith
    have hMod_id : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), mod2pi θ = θ := by
      intro θ hθ
      rw [hMod_def]
      have hfl0 : Int.floor (θ / (2 * Real.pi)) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simp; exact div_nonneg hθ.1 h2pi_pos.le,
               by simp; exact (div_lt_one h2pi_pos).mpr hθ.2⟩
      rw [hfl0]
      simp
    let Γ₁ : ℝ → ℝ → R3 := fun t θ =>
      let xy := roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)
      β_box (xy.1 - 1, (xy.2, 0))
    let Γ₂ : ℝ → ℝ → R3 := fun t θ =>
      let xy := roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ)
      β_box (1 - xy.1, (-xy.2, 0))
    have hΓ_per_all : ∀ t : ℝ, Function.Periodic (Γ_A t) (2 * Real.pi) := by
      intro t θ
      rw [hΓ_def, hΓ_def, hMod_per, hU_per, hV_per, K_sum.periodic]
    have hΓ_Q1 : ∀ (t : ℝ), ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), Γ_A t θ = K_sum.curve θ := by
      intro t θ hθ
      rw [hΓ_def, hMod_id θ ⟨hθ.1, by linarith [hθ.2]⟩]
      have h1 : ¬ (Real.pi / 2 < θ ∧ θ < Real.pi) := by intro h; linarith [hθ.2, h.1]
      have h2 : ¬ (3 * Real.pi / 2 < θ ∧ θ < 2 * Real.pi) := by intro h; linarith [hθ.2, h.1]
      simp [h1, h2]
    have hΓ_Q3 : ∀ (t : ℝ), ∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2), Γ_A t θ = K_sum.curve θ := by
      intro t θ hθ
      rw [hΓ_def, hMod_id θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
      have h1 : ¬ (Real.pi / 2 < θ ∧ θ < Real.pi) := by intro h; linarith [hθ.1, h.2]
      have h2 : ¬ (3 * Real.pi / 2 < θ ∧ θ < 2 * Real.pi) := by intro h; linarith [hθ.2, h.1]
      simp [h1, h2]
    have hΓ_win1 : ∀ (t : ℝ), ∀ θ ∈ Set.Icc θ₁_in θ₂_out, Γ_A t θ = Γ₁ t θ := by
      intro t θ hθ
      rw [hΓ_def, hMod_id θ ⟨by linarith [hCut1.1, hCut1.2.1, hθ.1], by linarith [hCut2.2.1, hCut2.2.2, hθ.2]⟩]
      by_cases h_in : Real.pi / 2 < θ ∧ θ < Real.pi
      · simp [h_in, Γ₁]
      · have h2 : ¬ (3 * Real.pi / 2 < θ ∧ θ < 2 * Real.pi) := by
          intro h; linarith [hCut2.2.1, hCut2.2.2, hθ.2, h.1]
        simp only [h_in, h2, ↓reduceIte]
        have h_col : θ ∈ Set.Icc θ₁_in (Real.pi / 2) ∪ Set.Icc Real.pi θ₂_out := by
          rcases le_or_gt θ (Real.pi / 2) with hle | hgt
          · exact Or.inl ⟨hθ.1, hle⟩
          · have hge : Real.pi ≤ θ := by
              by_contra hlt
              exact h_in ⟨hgt, by linarith⟩
            exact Or.inr ⟨hge, hθ.2⟩
        dsimp only [Γ₁]
        rw [hR1_col t θ h_col, hK_win1 θ hθ]
        ring_nf
    have hΓ_win2 : ∀ (t : ℝ), ∀ θ ∈ Set.Icc θ₂_in (2 * Real.pi + θ₁_out), Γ_A t θ = Γ₂ t θ := by
      intro t θ hθ
      rcases lt_or_ge θ (2 * Real.pi) with hlt_2pi | hge_2pi
      · rw [hΓ_def, hMod_id θ ⟨by linarith [hCut2.1, hCut2.2.1, hθ.1], hlt_2pi⟩]
        have h1 : ¬ (Real.pi / 2 < θ ∧ θ < Real.pi) := by
          intro h; linarith [hCut2.1, hCut2.2.1, hθ.1, h.2]
        by_cases h2 : 3 * Real.pi / 2 < θ ∧ θ < 2 * Real.pi
        · simp [h1, h2, Γ₂]
        · simp only [h1, h2, ↓reduceIte]
          have hle_d : θ ≤ 3 * Real.pi / 2 := by
            by_contra hgt
            exact h2 ⟨by linarith, hlt_2pi⟩
          dsimp only [Γ₂]
          rw [hR2_col t θ (Or.inl ⟨hθ.1, hle_d⟩), hK_win2 θ hθ]
          ring_nf
      · have h_sub_Ico : θ - 2 * Real.pi ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith, by linarith [hCut1.2.1, hCut1.2.2, hθ.2]⟩
        have hmod_eq : mod2pi θ = θ - 2 * Real.pi := by
          have h_add : (θ - 2 * Real.pi) + 2 * Real.pi = θ := by ring
          conv_lhs => rw [← h_add]
          rw [hMod_per, hMod_id _ h_sub_Ico]
        rw [hΓ_def, hmod_eq]
        have h1 : ¬ (Real.pi / 2 < θ - 2 * Real.pi ∧ θ - 2 * Real.pi < Real.pi) := by
          intro h; linarith [hCut1.2.1, hCut1.2.2, hθ.2, h.1]
        have h2 : ¬ (3 * Real.pi / 2 < θ - 2 * Real.pi ∧ θ - 2 * Real.pi < 2 * Real.pi) := by
          intro h; linarith [hCut1.2.1, hCut1.2.2, hθ.2, h.1]
        simp only [h1, h2, ↓reduceIte]
        dsimp only [Γ₂]
        rw [hR2_col t θ (Or.inr ⟨hge_2pi, hθ.2⟩), hK_win2 θ hθ]
        ring_nf
    let emb1 : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q => (q.1 - 1, (q.2, 0))
    let emb2 : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q => (1 - q.1, (-q.2, 0))
    have hemb1_smooth : ContDiff ℝ (⊤ : ℕ∞) emb1 :=
      (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const)
    have hemb2_smooth : ContDiff ℝ (⊤ : ℕ∞) emb2 :=
      (contDiff_const.sub contDiff_fst).prodMk (contDiff_snd.neg.prodMk contDiff_const)
    have hSmoothAt_fund : ∀ (t₀ θ_star : ℝ),
        θ_star ∈ Set.Ico θ₁_out (2 * Real.pi + θ₁_out) →
        ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Γ_A) (t₀, θ_star) := by
      intro t₀ θ_star hθ
      by_cases h_lt_b : θ_star < Real.pi / 2
      · have hOpen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
          isOpen_univ.prod isOpen_Ioo
        have hMem : (t₀, θ_star) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
          ⟨ trivial, ⟨by linarith [hCut1.1, hθ.1], h_lt_b⟩ ⟩
        have hEqOn : Set.EqOn (Function.uncurry Γ_A) (fun p : ℝ × ℝ => K_sum.curve p.2)
            ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
          fun p hp => hΓ_Q1 p.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩
        exact ((K_sum.smooth.comp contDiff_snd).contDiffAt).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hOpen.mem_nhds hMem) hEqOn)
      · by_cases h_lt_out2 : θ_star < θ₂_out
        · have hOpen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo θ₁_in θ₂_out) :=
            isOpen_univ.prod isOpen_Ioo
          have hMem : (t₀, θ_star) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo θ₁_in θ₂_out :=
            ⟨ trivial, ⟨by linarith [hCut1.2.2], h_lt_out2⟩ ⟩
          have hEqOn : Set.EqOn (Function.uncurry Γ_A) (Function.uncurry Γ₁)
              ((Set.univ : Set ℝ) ×ˢ Set.Ioo θ₁_in θ₂_out) :=
            fun p hp => hΓ_win1 p.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩
          have hΓ1_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Γ₁) (t₀, θ_star) :=
            (hBeta_smooth.comp hemb1_smooth).contDiffAt.comp (t₀, θ_star)
              (hR1_smooth t₀ θ_star ⟨by linarith [hCut1.2.2], h_lt_out2.le⟩)
          exact hΓ1_at.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hOpen.mem_nhds hMem) hEqOn)
        · by_cases h_lt_d : θ_star < 3 * Real.pi / 2
          · have hOpen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo Real.pi (3 * Real.pi / 2)) :=
              isOpen_univ.prod isOpen_Ioo
            have hMem : (t₀, θ_star) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo Real.pi (3 * Real.pi / 2) :=
              ⟨ trivial, ⟨by linarith [hCut2.1], h_lt_d⟩ ⟩
            have hEqOn : Set.EqOn (Function.uncurry Γ_A) (fun p : ℝ × ℝ => K_sum.curve p.2)
                ((Set.univ : Set ℝ) ×ˢ Set.Ioo Real.pi (3 * Real.pi / 2)) :=
              fun p hp => hΓ_Q3 p.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩
            exact ((K_sum.smooth.comp contDiff_snd).contDiffAt).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (hOpen.mem_nhds hMem) hEqOn)
          · have hOpen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo θ₂_in (2 * Real.pi + θ₁_out)) :=
              isOpen_univ.prod isOpen_Ioo
            have hMem : (t₀, θ_star) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo θ₂_in (2 * Real.pi + θ₁_out) :=
              ⟨ trivial, ⟨by linarith [hCut2.2.2], hθ.2⟩ ⟩
            have hEqOn : Set.EqOn (Function.uncurry Γ_A) (Function.uncurry Γ₂)
                ((Set.univ : Set ℝ) ×ˢ Set.Ioo θ₂_in (2 * Real.pi + θ₁_out)) :=
              fun p hp => hΓ_win2 p.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩
            have hΓ2_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Γ₂) (t₀, θ_star) :=
              (hBeta_smooth.comp hemb2_smooth).contDiffAt.comp (t₀, θ_star)
                (hR2_smooth t₀ θ_star ⟨by linarith [hCut2.2.2], hθ.2.le⟩)
            exact hΓ2_at.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (hOpen.mem_nhds hMem) hEqOn)
    have hShift_fund : ∀ θ : ℝ, ∃ k : ℤ,
        θ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico θ₁_out (2 * Real.pi + θ₁_out) := by
      intro θ
      let k : ℤ := Int.floor ((θ - θ₁_out) / (2 * Real.pi))
      refine ⟨k, ?_, ?_⟩
      · have hfl : (k : ℝ) ≤ (θ - θ₁_out) / (2 * Real.pi) := Int.floor_le _
        have hmul := (le_div_iff₀ h2pi_pos).mp hfl
        linarith
      · have hlt : (θ - θ₁_out) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul := (div_lt_iff₀ h2pi_pos).mp hlt
        linarith
    have hΓ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ_A) := by
      rw [contDiff_iff_contDiffAt]
      rintro ⟨t₀, θ₀⟩
      obtain ⟨k, hk_mem⟩ := hShift_fund θ₀
      let shift_k : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - (k : ℝ) * (2 * Real.pi))
      have hshift_smooth : ContDiff ℝ (⊤ : ℕ∞) shift_k :=
        contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
      have hEqFn : Function.uncurry Γ_A = (Function.uncurry Γ_A) ∘ shift_k := by
        funext p
        exact ((hΓ_per_all p.1).sub_int_mul_eq k).symm
      rw [hEqFn]
      exact (hSmoothAt_fund t₀ (θ₀ - (k : ℝ) * (2 * Real.pi)) hk_mem).comp
        (t₀, θ₀) hshift_smooth.contDiffAt
    have hEps_ne : -(ε_s / 112) ≠ 0 := by
      rcases hEps with rfl | rfl <;> norm_num
    have hX1_deriv_pos : ∀ v : ℝ, 0 < deriv eqX1 v := by
      intro v
      have hmin : 0 < min (8 * r_G) r_B := lt_min (by linarith) hrB_pos
      exact lt_of_lt_of_le hmin (hX1_deriv v)
    have hX1_diff : Differentiable ℝ eqX1 := hX1_smooth.differentiable (by decide)
    have hSheet_imm_gen : ∀ (t A B : ℝ) (u_fn v_fn : ℝ → ℝ),
        ∀ θ_star ∈ Set.Ioo A B,
        DifferentiableAt ℝ u_fn θ_star →
        DifferentiableAt ℝ v_fn θ_star →
        (∀ ϑ ∈ Set.Ioo A B,
          u_fn ϑ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) ∧
          Γ_A t ϑ = β_box (u_fn ϑ, (v_fn ϑ, 0))) →
        (deriv u_fn θ_star ≠ 0 ∨ deriv v_fn θ_star ≠ 0) →
        deriv (Γ_A t) θ_star ≠ 0 := by
      intro t A B u_fn v_fn θ_star hθ hu_diff hv_diff hOn hImm2 h0
      have hΓt_smooth : ContDiff ℝ (⊤ : ℕ∞) (Γ_A t) :=
        hΓ_smooth.comp (contDiff_const.prodMk contDiff_id)
      have hd0 : HasDerivAt (Γ_A t) 0 θ_star := by
        rw [← h0]
        exact ((hΓt_smooth.differentiable (by decide)) θ_star).hasDerivAt
      have hdz_0 : deriv (fun ϑ => inscribedProjR3 2 (Γ_A t ϑ)) θ_star = 0 := by
        have h1 := (inscribedProjR3 2).hasFDerivAt.comp_hasDerivAt θ_star hd0
        rw [ContinuousLinearMap.map_zero] at h1
        exact h1.deriv
      have hEq_z : Set.EqOn (fun ϑ => inscribedProjR3 2 (Γ_A t ϑ))
          (fun ϑ => -(ε_s / 112) * u_fn ϑ) (Set.Ioo A B) := by
        intro ϑ hϑ
        obtain ⟨hu_mem, hΓ_eq⟩ := hOn ϑ hϑ
        change (Γ_A t ϑ) 2 = -(ε_s / 112) * u_fn ϑ
        rw [hΓ_eq, (hBeta_proj (u_fn ϑ) hu_mem (v_fn ϑ)).1]
      have hdz_rhs : deriv (fun ϑ => -(ε_s / 112) * u_fn ϑ) θ_star = 0 := by
        rw [← hEq_z.deriv isOpen_Ioo hθ]
        exact hdz_0
      have hdu0 : deriv u_fn θ_star = 0 := by
        have hd_mul : deriv (fun ϑ => -(ε_s / 112) * u_fn ϑ) θ_star =
            -(ε_s / 112) * deriv u_fn θ_star :=
          (hu_diff.hasDerivAt.const_mul (-(ε_s / 112))).deriv
        rw [hd_mul] at hdz_rhs
        exact (mul_eq_zero.mp hdz_rhs).resolve_left hEps_ne
      have hd_in : HasDerivAt (fun ϑ => inner ℝ (Γ_A t ϑ - M_G0) f₁) 0 θ_star := by
        have h1 := HasDerivAt.inner ℝ (hd0.sub_const M_G0) (hasDerivAt_const θ_star f₁)
        simpa using h1
      have hEq_in : Set.EqOn (fun ϑ => inner ℝ (Γ_A t ϑ - M_G0) f₁)
          (eqX1 ∘ v_fn) (Set.Ioo A B) := by
        intro ϑ hϑ
        obtain ⟨hu_mem, hΓ_eq⟩ := hOn ϑ hϑ
        dsimp only [Function.comp_apply]
        rw [hΓ_eq, (hBeta_proj (u_fn ϑ) hu_mem (v_fn ϑ)).2]
      have hdin_rhs : deriv (eqX1 ∘ v_fn) θ_star = 0 := by
        rw [← hEq_in.deriv isOpen_Ioo hθ]
        exact hd_in.deriv
      have hdv0 : deriv v_fn θ_star = 0 := by
        rw [deriv_comp θ_star (hX1_diff (v_fn θ_star)) hv_diff] at hdin_rhs
        exact (mul_eq_zero.mp hdin_rhs).resolve_left (ne_of_gt (hX1_deriv_pos (v_fn θ_star)))
      rcases hImm2 with hne1 | hne2
      · exact hne1 hdu0
      · exact hne2 hdv0
    have hΓ_imm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, deriv (Γ_A t) θ ≠ 0 := by
      intro t ht θ
      obtain ⟨k, hk_mem⟩ := hShift_fund θ
      let θ_star : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hEq_shift : Γ_A t = fun ϑ => Γ_A t (ϑ - (k : ℝ) * (2 * Real.pi)) := by
        funext ϑ
        exact ((hΓ_per_all t).sub_int_mul_eq k).symm
      have hDeriv_eq : deriv (Γ_A t) θ = deriv (Γ_A t) θ_star := by
        conv_lhs => rw [hEq_shift]
        exact deriv_comp_sub_const (Γ_A t) ((k : ℝ) * (2 * Real.pi)) θ
      rw [hDeriv_eq]
      by_cases h_lt_b : θ_star < Real.pi / 2
      · have hOn : Set.EqOn (Γ_A t) K_sum.curve (Set.Ioo 0 (Real.pi / 2)) :=
          fun ϑ hϑ => hΓ_Q1 t ϑ ⟨hϑ.1.le, hϑ.2.le⟩
        rw [hOn.deriv isOpen_Ioo ⟨by linarith [hCut1.1, hk_mem.1], h_lt_b⟩]
        exact K_sum.immersion θ_star
      · by_cases h_lt_out2 : θ_star < θ₂_out
        · have hθ_mem : θ_star ∈ Set.Ioo θ₁_in θ₂_out := ⟨by linarith [hCut1.2.2], h_lt_out2⟩
          let xy1_1d : ℝ → ℝ × ℝ := fun ϑ => roundXY (symmStepFn t) (U_raw ϑ + 1) (V_raw ϑ)
          have hxy1_at : ContDiffAt ℝ (⊤ : ℕ∞) xy1_1d θ_star := by
            have h2d := hR1_smooth t θ_star ⟨hθ_mem.1.le, hθ_mem.2.le⟩
            exact h2d.comp θ_star (contDiff_const.prodMk contDiff_id).contDiffAt
          have hx1_diff : DifferentiableAt ℝ (fun ϑ => (xy1_1d ϑ).1) θ_star :=
            hxy1_at.fst.differentiableAt (by decide)
          have hy1_diff : DifferentiableAt ℝ (fun ϑ => (xy1_1d ϑ).2) θ_star :=
            hxy1_at.snd.differentiableAt (by decide)
          apply hSheet_imm_gen t θ₁_in θ₂_out (fun ϑ => (xy1_1d ϑ).1 - 1) (fun ϑ => (xy1_1d ϑ).2)
            θ_star hθ_mem (hx1_diff.sub_const 1) hy1_diff
          · intro ϑ hϑ
            have hb := (hR1_ad t ht ϑ ⟨hϑ.1.le, hϑ.2.le⟩).1
            exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, hΓ_win1 t ϑ ⟨hϑ.1.le, hϑ.2.le⟩⟩
          · rcases hR1_imm t ht θ_star hθ_mem with h1 | h2
            · left
              rwa [(hx1_diff.hasDerivAt.sub_const 1).deriv]
            · exact Or.inr h2
        · by_cases h_lt_d : θ_star < 3 * Real.pi / 2
          · have hOn : Set.EqOn (Γ_A t) K_sum.curve (Set.Ioo Real.pi (3 * Real.pi / 2)) :=
              fun ϑ hϑ => hΓ_Q3 t ϑ ⟨hϑ.1.le, hϑ.2.le⟩
            rw [hOn.deriv isOpen_Ioo ⟨by linarith [hCut2.1], h_lt_d⟩]
            exact K_sum.immersion θ_star
          · have hθ_mem : θ_star ∈ Set.Ioo θ₂_in (2 * Real.pi + θ₁_out) :=
              ⟨by linarith [hCut2.2.2], hk_mem.2⟩
            let xy2_1d : ℝ → ℝ × ℝ := fun ϑ => roundXY (symmStepFn t) (1 - U_raw ϑ) (-V_raw ϑ)
            have hxy2_at : ContDiffAt ℝ (⊤ : ℕ∞) xy2_1d θ_star := by
              have h2d := hR2_smooth t θ_star ⟨hθ_mem.1.le, hθ_mem.2.le⟩
              exact h2d.comp θ_star (contDiff_const.prodMk contDiff_id).contDiffAt
            have hx2_diff : DifferentiableAt ℝ (fun ϑ => (xy2_1d ϑ).1) θ_star :=
              hxy2_at.fst.differentiableAt (by decide)
            have hy2_diff : DifferentiableAt ℝ (fun ϑ => (xy2_1d ϑ).2) θ_star :=
              hxy2_at.snd.differentiableAt (by decide)
            apply hSheet_imm_gen t θ₂_in (2 * Real.pi + θ₁_out)
              (fun ϑ => 1 - (xy2_1d ϑ).1) (fun ϑ => -(xy2_1d ϑ).2)
              θ_star hθ_mem ((differentiableAt_const 1).sub hx2_diff) hy2_diff.neg
            · intro ϑ hϑ
              have hb := (hR2_ad t ht ϑ ⟨hϑ.1.le, hϑ.2.le⟩).1
              exact ⟨⟨by linarith [hb.2], by linarith [hb.1]⟩, hΓ_win2 t ϑ ⟨hϑ.1.le, hϑ.2.le⟩⟩
            · rcases hR2_imm t ht θ_star hθ_mem with h1 | h2
              · left
                have hd : deriv (fun ϑ => 1 - (xy2_1d ϑ).1) θ_star =
                    -deriv (fun ϑ => (xy2_1d ϑ).1) θ_star := by
                  have hsub := ((hasDerivAt_const θ_star (1 : ℝ)).sub hx2_diff.hasDerivAt).deriv
                  change deriv (fun ϑ => 1 - (xy2_1d ϑ).1) θ_star = 0 - _ at hsub
                  linarith
                rw [hd]
                exact neg_ne_zero.mpr h1
              · right
                have hneg := hy2_diff.hasDerivAt.neg.deriv
                change deriv (fun ϑ => -(xy2_1d ϑ).2) θ_star = _ at hneg
                rw [hneg]
                exact neg_ne_zero.mpr h2
    have hOpenBox_mk : ∀ {u v : ℝ}, -2 < u → u < 2 → -15 / 16 < v → v < 15 / 16 →
        (u, (v, (0 : ℝ))) ∈ openBandBox3 := by
      intro u v hu1 hu2 hv1 hv2
      exact ⟨⟨hu1, hu2⟩, ⟨⟨hv1, hv2⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    have hNo_cross_Sfix : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ (u v θ_s : ℝ),
          |u| < 1 → v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) →
          θ_s ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∪ Set.Icc Real.pi (3 * Real.pi / 2) →
          β_box (u, (v, 0)) ≠ K_sum.curve θ_s := by
      intro t _ u v θ_s hu hv hθ_s hEq
      obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu
      have hp_core : (u, (v, (0 : ℝ))) ∈
          Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
        ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by norm_num, by norm_num⟩⟩⟩
      by_cases h_ext : θ_s ∈ Set.Icc θ₁_out θ₁_in ∪ Set.Icc θ₂_out θ₂_in
      · exact hExt_nonre θ_s h_ext ⟨(u, (v, 0)), hp_core, hEq⟩
      · have h_col : θ_s ∈ Set.Icc 0 θ₁_out ∪ Set.Icc θ₁_in (Real.pi / 2) ∪
            Set.Icc Real.pi θ₂_out ∪ Set.Icc θ₂_in (3 * Real.pi / 2) := by
          rcases hθ_s with h1 | h2
          · by_cases hle1 : θ_s ≤ θ₁_out
            · exact Or.inl (Or.inl (Or.inl ⟨h1.1, hle1⟩))
            · have hge1 : θ₁_in ≤ θ_s := by
                by_contra hlt1
                exact h_ext (Or.inl ⟨by linarith, by linarith⟩)
              exact Or.inl (Or.inl (Or.inr ⟨hge1, h1.2⟩))
          · by_cases hle2 : θ_s ≤ θ₂_out
            · exact Or.inl (Or.inr ⟨h2.1, hle2⟩)
            · have hge2 : θ₂_in ≤ θ_s := by
                by_contra hlt2
                exact h_ext (Or.inr ⟨by linarith, by linarith⟩)
              exact Or.inr ⟨hge2, h2.2⟩
        obtain ⟨hK_col, hU_ge1, hU_le, hV_abs⟩ := hCollar_sep θ_s h_col
        rw [hK_col] at hEq
        obtain ⟨hU_lo, hU_hi⟩ := abs_le.mp hU_le
        have hV_le : |V_raw θ_s| ≤ 3 / 4 := le_of_eq hV_abs
        obtain ⟨hV_lo, hV_hi⟩ := abs_le.mp hV_le
        have hp1 : (u, (v, (0 : ℝ))) ∈ openBandBox3 :=
          hOpenBox_mk (by linarith) (by linarith) (by linarith [hv.1]) (by linarith [hv.2])
        have hp2 : (U_raw θ_s, (V_raw θ_s, (0 : ℝ))) ∈ openBandBox3 :=
          hOpenBox_mk (by linarith) (by linarith) (by linarith) (by linarith)
        have hinj := hBeta_inj hp1 hp2 hEq
        have hu_eq : u = U_raw θ_s := congrArg Prod.fst hinj
        subst hu_eq
        linarith
    have hPart_Ico : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        (θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∪ Set.Icc Real.pi (3 * Real.pi / 2) ∧
          Γ_A t θ = K_sum.curve θ) ∨
        (θ ∈ Set.Ioo (Real.pi / 2) Real.pi ∧
          let xy := roundXY (symmStepFn t) (U_raw θ + 1) (V_raw θ)
          xy.1 ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧ xy.2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) ∧
          Γ_A t θ = β_box (xy.1 - 1, (xy.2, 0))) ∨
        (θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) ∧
          let xy := roundXY (symmStepFn t) (1 - U_raw θ) (-V_raw θ)
          xy.1 ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧ xy.2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) ∧
          Γ_A t θ = β_box (1 - xy.1, (-xy.2, 0))) := by
      intro t ht θ hθ
      by_cases h1 : θ ≤ Real.pi / 2
      · exact Or.inl ⟨Or.inl ⟨hθ.1, h1⟩, hΓ_Q1 t θ ⟨hθ.1, h1⟩⟩
      · by_cases h2 : θ < Real.pi
        · have hm : θ ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by linarith, h2⟩
          obtain ⟨hb1, hb2⟩ := hR1_bc t ht θ hm
          refine Or.inr (Or.inl ⟨hm, hb1, hb2, ?_⟩)
          rw [hΓ_def, hMod_id θ hθ]
          simp [hm.1, hm.2]
        · by_cases h3 : θ ≤ 3 * Real.pi / 2
          · exact Or.inl ⟨Or.inr ⟨by linarith, h3⟩, hΓ_Q3 t θ ⟨by linarith, h3⟩⟩
          · have hm : θ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := ⟨by linarith, hθ.2⟩
            obtain ⟨hb1, hb2⟩ := hR2_bc t ht θ hm
            refine Or.inr (Or.inr ⟨hm, hb1, hb2, ?_⟩)
            rw [hΓ_def, hMod_id θ hθ]
            have hnot1 : ¬ (Real.pi / 2 < θ ∧ θ < Real.pi) := by intro h; linarith [hm.1, h.2]
            simp [hnot1, hm.1, hm.2]
    have hΓ_injOn : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (Γ_A t) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
      intro t ht θ₁ hθ₁ θ₂ hθ₂ hEq
      rcases hPart_Ico t ht θ₁ hθ₁ with ⟨hs1, hEq1⟩ | ⟨hw1, hx1, hy1, hEq1⟩ | ⟨hw1, hx1, hy1, hEq1⟩ <;>
      rcases hPart_Ico t ht θ₂ hθ₂ with ⟨hs2, hEq2⟩ | ⟨hw2, hx2, hy2, hEq2⟩ | ⟨hw2, hx2, hy2, hEq2⟩
      · rw [hEq1, hEq2] at hEq
        exact K_sum.injOn hθ₁ hθ₂ hEq
      · exfalso
        rw [hEq1, hEq2] at hEq
        exact hNo_cross_Sfix t ht _ _ θ₁
          (abs_lt.mpr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩) hy2 hs1 hEq.symm
      · exfalso
        rw [hEq1, hEq2] at hEq
        exact hNo_cross_Sfix t ht _ _ θ₁
          (abs_lt.mpr ⟨by linarith [hx2.2], by linarith [hx2.1]⟩)
          ⟨by linarith [hy2.2], by linarith [hy2.1]⟩ hs1 hEq.symm
      · exfalso
        rw [hEq1, hEq2] at hEq
        exact hNo_cross_Sfix t ht _ _ θ₂
          (abs_lt.mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩) hy1 hs2 hEq
      · rw [hEq1, hEq2] at hEq
        have hinj := hBeta_inj
          (hOpenBox_mk (by linarith [hx1.1]) (by linarith [hx1.2]) (by linarith [hy1.1]) (by linarith [hy1.2]))
          (hOpenBox_mk (by linarith [hx2.1]) (by linarith [hx2.2]) (by linarith [hy2.1]) (by linarith [hy2.2]))
          hEq
        have hxy_eq : roundXY (symmStepFn t) (U_raw θ₁ + 1) (V_raw θ₁) =
            roundXY (symmStepFn t) (U_raw θ₂ + 1) (V_raw θ₂) := by
          have hfst : (roundXY (symmStepFn t) (U_raw θ₁ + 1) (V_raw θ₁)).1 - 1 =
              (roundXY (symmStepFn t) (U_raw θ₂ + 1) (V_raw θ₂)).1 - 1 := congrArg Prod.fst hinj
          have hsnd : (roundXY (symmStepFn t) (U_raw θ₁ + 1) (V_raw θ₁)).2 =
              (roundXY (symmStepFn t) (U_raw θ₂ + 1) (V_raw θ₂)).2 :=
            congrArg (Prod.fst ∘ Prod.snd) hinj
          exact Prod.ext (by linarith) hsnd
        exact hR1_inj t ht
          ⟨by linarith [hCut1.2.2, hw1.1], by linarith [hCut2.1, hw1.2]⟩
          ⟨by linarith [hCut1.2.2, hw2.1], by linarith [hCut2.1, hw2.2]⟩ hxy_eq
      · exfalso
        rw [hEq1, hEq2] at hEq
        have hinj := hBeta_inj
          (hOpenBox_mk (by linarith [hx1.1]) (by linarith [hx1.2]) (by linarith [hy1.1]) (by linarith [hy1.2]))
          (hOpenBox_mk (by linarith [hx2.2]) (by linarith [hx2.1]) (by linarith [hy2.2]) (by linarith [hy2.1]))
          hEq
        have hu_eq := congrArg Prod.fst hinj
        dsimp only at hu_eq
        linarith [hx1.2, hx2.2]
      · exfalso
        rw [hEq1, hEq2] at hEq
        exact hNo_cross_Sfix t ht _ _ θ₂
          (abs_lt.mpr ⟨by linarith [hx1.2], by linarith [hx1.1]⟩)
          ⟨by linarith [hy1.2], by linarith [hy1.1]⟩ hs2 hEq
      · exfalso
        rw [hEq1, hEq2] at hEq
        have hinj := hBeta_inj
          (hOpenBox_mk (by linarith [hx1.2]) (by linarith [hx1.1]) (by linarith [hy1.2]) (by linarith [hy1.1]))
          (hOpenBox_mk (by linarith [hx2.1]) (by linarith [hx2.2]) (by linarith [hy2.1]) (by linarith [hy2.2]))
          hEq
        have hu_eq := congrArg Prod.fst hinj
        dsimp only at hu_eq
        linarith [hx1.2, hx2.2]
      · rw [hEq1, hEq2] at hEq
        have hinj := hBeta_inj
          (hOpenBox_mk (by linarith [hx1.2]) (by linarith [hx1.1]) (by linarith [hy1.2]) (by linarith [hy1.1]))
          (hOpenBox_mk (by linarith [hx2.2]) (by linarith [hx2.1]) (by linarith [hy2.2]) (by linarith [hy2.1]))
          hEq
        have hxy_eq : roundXY (symmStepFn t) (1 - U_raw θ₁) (-V_raw θ₁) =
            roundXY (symmStepFn t) (1 - U_raw θ₂) (-V_raw θ₂) := by
          have hfst : 1 - (roundXY (symmStepFn t) (1 - U_raw θ₁) (-V_raw θ₁)).1 =
              1 - (roundXY (symmStepFn t) (1 - U_raw θ₂) (-V_raw θ₂)).1 := congrArg Prod.fst hinj
          have hsnd : -(roundXY (symmStepFn t) (1 - U_raw θ₁) (-V_raw θ₁)).2 =
              -(roundXY (symmStepFn t) (1 - U_raw θ₂) (-V_raw θ₂)).2 :=
            congrArg (Prod.fst ∘ Prod.snd) hinj
          exact Prod.ext (by linarith) (by linarith)
        exact hR2_inj t ht
          ⟨by linarith [hCut2.2.2, hw1.1], by linarith [hCut1.1, hw1.2]⟩
          ⟨by linarith [hCut2.2.2, hw2.1], by linarith [hCut1.1, hw2.2]⟩ hxy_eq
    have hAvoid_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_A t)) avoid_set := by
      intro t ht
      rw [Set.disjoint_left]
      rintro _ ⟨θ, rfl⟩ hav
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ₀ : ℝ := mod2pi θ
      have hθ₀_eq : θ₀ = θ - (k : ℝ) * (2 * Real.pi) := by
        dsimp [θ₀, k]
        rw [hMod_def]
        ring
      have hVal_eq : Γ_A t θ = Γ_A t θ₀ := by
        rw [hθ₀_eq]
        exact ((hΓ_per_all t).sub_int_mul_eq k).symm
      rw [hVal_eq] at hav
      rcases hPart_Ico t ht θ₀ (hMod_Ico θ) with ⟨hs, hEq⟩ | ⟨_, hx, hy, hEq⟩ | ⟨_, hx, hy, hEq⟩
      · rw [hEq] at hav
        rcases hs with hQ1 | hQ3
        · rw [hK_G θ₀ hQ1] at hav
          exact Set.disjoint_left.mp hDisj_rot ⟨σ₁ θ₀, rfl⟩ hav
        · rw [hK_B θ₀ hQ3] at hav
          exact Set.disjoint_left.mp hDisj_bPush ⟨ε_s * σ₂ θ₀, rfl⟩ hav
      · rw [hEq] at hav
        have hp := @hOpenBox_mk ((roundXY (symmStepFn t) (U_raw θ₀ + 1) (V_raw θ₀)).1 - 1)
          (roundXY (symmStepFn t) (U_raw θ₀ + 1) (V_raw θ₀)).2
          (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hy.1]) (by linarith [hy.2])
        exact Set.disjoint_left.mp hBeta_disj ⟨_, hp, rfl⟩ hav
      · rw [hEq] at hav
        have hp := @hOpenBox_mk (1 - (roundXY (symmStepFn t) (1 - U_raw θ₀) (-V_raw θ₀)).1)
          (-(roundXY (symmStepFn t) (1 - U_raw θ₀) (-V_raw θ₀)).2)
          (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [hy.2]) (by linarith [hy.1])
        exact Set.disjoint_left.mp hBeta_disj ⟨_, hp, rfl⟩ hav
    have hRange0 : Set.range (Γ_A 0) = Set.range K_sum.curve := by
      have hEq0 : Γ_A 0 = K_sum.curve := by
        funext θ
        let k : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := mod2pi θ
        have hθ₀_eq : θ₀ = θ - (k : ℝ) * (2 * Real.pi) := by
          dsimp [θ₀, k]; rw [hMod_def]; ring
        have hK_per : Function.Periodic K_sum.curve (2 * Real.pi) := K_sum.periodic
        have h1 : Γ_A 0 θ = Γ_A 0 θ₀ := by
          rw [hθ₀_eq]; exact ((hΓ_per_all 0).sub_int_mul_eq k).symm
        have h2 : K_sum.curve θ = K_sum.curve θ₀ := by
          rw [hθ₀_eq]; exact (hK_per.sub_int_mul_eq k).symm
        rw [h1, h2]
        have hθ₀_mem := hMod_Ico θ
        by_cases hb1 : Real.pi / 2 < θ₀ ∧ θ₀ < Real.pi
        · rw [hΓ_win1 0 θ₀ ⟨by linarith [hCut1.2.2, hb1.1], by linarith [hCut2.1, hb1.2]⟩]
          dsimp only [Γ₁]
          rw [hR1_0 θ₀, hK_win1 θ₀ ⟨by linarith [hCut1.2.2, hb1.1], by linarith [hCut2.1, hb1.2]⟩]
          ring_nf
        · by_cases hb2 : 3 * Real.pi / 2 < θ₀ ∧ θ₀ < 2 * Real.pi
          · rw [hΓ_win2 0 θ₀ ⟨by linarith [hCut2.2.2, hb2.1], by linarith [hCut1.1, hb2.2]⟩]
            dsimp only [Γ₂]
            rw [hR2_0 θ₀, hK_win2 θ₀ ⟨by linarith [hCut2.2.2, hb2.1], by linarith [hCut1.1, hb2.2]⟩]
            ring_nf
          · rw [hΓ_def, hMod_id θ₀ hθ₀_mem]
            simp [hb1, hb2]
      rw [hEq0]
    have hRange1 : Set.range (Γ_A 1) =
        (G_rot.curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) ∪
        ((fun s => β_box (u78 s, (v78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63)) ∪
        ((fun φ => bPushCurve (ε_s * φ)) '' Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) ∪
        ((fun s => β_box (-u78 s, (-v78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63)) := by
      have hR_fund : Set.range (Γ_A 1) = Γ_A 1 '' Set.Icc θ₁_out (2 * Real.pi + θ₁_out) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨θ, rfl⟩
          obtain ⟨k, hk_mem⟩ := hShift_fund θ
          refine ⟨θ - (k : ℝ) * (2 * Real.pi), ⟨hk_mem.1, hk_mem.2.le⟩, ?_⟩
          exact (hΓ_per_all 1).sub_int_mul_eq k
        · exact Set.image_subset_range _ _
      have hU1 : Set.Icc θ₁_out θ₁_in ∪ Set.Icc θ₁_in θ₂_out = Set.Icc θ₁_out θ₂_out :=
        Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
      have hU2 : Set.Icc θ₁_out θ₂_out ∪ Set.Icc θ₂_out θ₂_in = Set.Icc θ₁_out θ₂_in :=
        Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
      have hU3 : Set.Icc θ₁_out θ₂_in ∪ Set.Icc θ₂_in (2 * Real.pi + θ₁_out) =
          Set.Icc θ₁_out (2 * Real.pi + θ₁_out) :=
        Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
      rw [hR_fund, ← hU3, ← hU2, ← hU1, Set.image_union, Set.image_union, Set.image_union]
      have hP1 : Γ_A 1 '' Set.Icc θ₁_out θ₁_in =
          G_rot.curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) := by
        have hOn : Set.EqOn (Γ_A 1) (G_rot.curve ∘ σ₁) (Set.Icc θ₁_out θ₁_in) := by
          intro θ hθ
          have hQ1 : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          dsimp only [Function.comp_apply]
          rw [hΓ_Q1 1 θ hQ1, hK_G θ hQ1]
        rw [hOn.image_eq, Set.image_comp, hImg_σ₁]
      have hP2 : Γ_A 1 '' Set.Icc θ₁_in θ₂_out =
          (fun s => β_box (u78 s, (v78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63) := by
        let s1_fn : ℝ → ℝ := fun θ => S_poly (uturnHalfTan2 (U_raw θ + 1) (V_raw θ))
        have hOn : Set.EqOn (Γ_A 1) ((fun s => β_box (u78 s, (v78 s, 0))) ∘ s1_fn)
            (Set.Icc θ₁_in θ₂_out) := by
          intro θ hθ
          dsimp only [Function.comp_apply]
          rw [hΓ_win1 1 θ hθ]
          dsimp only [Γ₁]
          rw [hR1_1 θ]
          dsimp only [s1_fn]
          ring_nf
        rw [hOn.image_eq, Set.image_comp, hR1_img]
      have hP3 : Γ_A 1 '' Set.Icc θ₂_out θ₂_in =
          (fun φ => bPushCurve (ε_s * φ)) '' Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) := by
        have hOn : Set.EqOn (Γ_A 1) ((fun φ => bPushCurve (ε_s * φ)) ∘ σ₂) (Set.Icc θ₂_out θ₂_in) := by
          intro θ hθ
          have hQ3 : θ ∈ Set.Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          dsimp only [Function.comp_apply]
          rw [hΓ_Q3 1 θ hQ3, hK_B θ hQ3]
        rw [hOn.image_eq, Set.image_comp, hImg_σ₂]
      have hP4 : Γ_A 1 '' Set.Icc θ₂_in (2 * Real.pi + θ₁_out) =
          (fun s => β_box (-u78 s, (-v78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63) := by
        let s2_fn : ℝ → ℝ := fun θ => S_poly (uturnHalfTan2 (1 - U_raw θ) (-V_raw θ))
        have hOn : Set.EqOn (Γ_A 1) ((fun s => β_box (-u78 s, (-v78 s, 0))) ∘ s2_fn)
            (Set.Icc θ₂_in (2 * Real.pi + θ₁_out)) := by
          intro θ hθ
          dsimp only [Function.comp_apply]
          rw [hΓ_win2 1 θ hθ]
          dsimp only [Γ₂]
          rw [hR2_1 θ]
          dsimp only [s2_fn]
          ring_nf
        rw [hOn.image_eq, Set.image_comp, hR2_img]
      rw [hP1, hP2, hP3, hP4]
    exact ⟨⟨hΓ_smooth, fun t _ θ => hΓ_per_all t θ, hΓ_injOn, hΓ_imm⟩, hAvoid_all, hRange0, hRange1⟩
  let M_G0 : R3 := BraidClosure.mkR3 gx gy 0
  let f₁ : R3 := -BraidClosure.mkR3 (4 / 5) (3 / 5) 0
  let β_box : ℝ × (ℝ × ℝ) → R3 := eqRibbonBetaBox gx gy ε_s r_G r_B
  let bPushCurve : ℝ → R3 := smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ)
  let eqX1 : ℝ → ℝ := eqRibbonX1 gx gy r_G r_B
  let U_raw : ℝ → ℝ := fun θ => -112 * ε_s * (K_sum.curve θ) 2
  let V_raw : ℝ → ℝ := fun θ => V_inv (inner ℝ (K_sum.curve θ - M_G0) f₁)
  let roundXY : ℝ → ℝ → ℝ → ℝ × ℝ := fun τ x y =>
    ((1 - τ) * x + τ * (uturn78U (S_poly (uturnHalfTan x y)) + 1),
     (1 - τ) * y + τ * uturn78V (S_poly (uturnHalfTan x y)))
  let mod2pi : ℝ → ℝ := fun θ => θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)
  let Γ_A : ℝ → ℝ → R3 := fun t θ =>
    let θ₀ := mod2pi θ
    if Real.pi / 2 < θ₀ ∧ θ₀ < Real.pi then
      let xy := roundXY (symmStep t) (U_raw θ + 1) (V_raw θ)
      β_box (xy.1 - 1, (xy.2, 0))
    else if 3 * Real.pi / 2 < θ₀ ∧ θ₀ < 2 * Real.pi then
      let xy := roundXY (symmStep t) (1 - U_raw θ) (-V_raw θ)
      β_box (1 - xy.1, (-xy.2, 0))
    else
      K_sum.curve θ
  obtain ⟨hBeta_smooth, hU_smooth, hV_smooth, hU_per, hV_per, hBeta_inj, hBeta_disj,
      hK_G, hK_B, θ₁_out, θ₁_in, θ₂_out, θ₂_in,
      hCut1, hCut2, hImg_σ₁, hImg_σ₂, hExt_nonre, hCollar_sep, hK_win1, hK_win2,
      ⟨hX1_a, hX1_b, hX1_c, hX1_d, hY1_ab, hX1_ab, hXY1_bc, hStar1_bc, hY1_cd, hX1_cd⟩,
      ⟨hX2_a, hX2_b, hX2_c, hX2_d, hY2_ab, hX2_ab, hXY2_bc, hStar2_bc, hY2_cd, hX2_cd⟩⟩ :=
    h_s1 B_vt G_rot K_sum rbgTorus3 M_G0 f₁ ε_s δ₁ δ₂ τ₁ τ_B τ_sum β_box bPushCurve
      σ₁ σ₂ eqX1 V_inv U_raw V_raw γ₁ γ₂
      (fun _ => rfl) (fun _ => rfl) hEps hPush_B hWit hVinv_smooth hVinv_left hBeta_proj
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨hR1_smooth, hR1_col, hR1_0, hR1_1, hR1_img, hR1_ad, hR1_bc, hR1_inj, hR1_imm⟩ :=
    h_s2 uturn78U uturn78V S_poly roundXY (fun _ _ _ => rfl)
      hS_smooth hS_mono hS_right hS_neg1 hS_pos1 hS_in hS_out hS_collar
      hU78_smooth hV78_smooth hUV78_Icc hU78_Ioo hPos78 hHalf_rec hHalf_deriv hRad_imm
      (fun θ => U_raw θ + 1) V_raw θ₁_in (Real.pi / 2) Real.pi θ₂_out
      (hU_smooth.add contDiff_const) hV_smooth
      hCut1.2.2 (by linarith) hCut2.1
      hX1_a hX1_b hX1_c hX1_d hY1_ab hX1_ab hXY1_bc hStar1_bc hY1_cd hX1_cd
  obtain ⟨hR2_smooth, hR2_col, hR2_0, hR2_1, hR2_img, hR2_ad, hR2_bc, hR2_inj, hR2_imm⟩ :=
    h_s2 uturn78U uturn78V S_poly roundXY (fun _ _ _ => rfl)
      hS_smooth hS_mono hS_right hS_neg1 hS_pos1 hS_in hS_out hS_collar
      hU78_smooth hV78_smooth hUV78_Icc hU78_Ioo hPos78 hHalf_rec hHalf_deriv hRad_imm
      (fun θ => 1 - U_raw θ) (fun θ => -V_raw θ)
      θ₂_in (3 * Real.pi / 2) (2 * Real.pi) (2 * Real.pi + θ₁_out)
      (contDiff_const.sub hU_smooth) hV_smooth.neg
      hCut2.2.2 (by linarith) (by linarith [hCut1.1])
      hX2_a hX2_b hX2_c hX2_d hY2_ab hX2_ab hXY2_bc hStar2_bc hY2_cd hX2_cd
  have hDisj_bPush : Disjoint (Set.range bPushCurve) (rbgTorus3 ∪ Set.range B_vt.curve) :=
    (hMiter.2.2.2.1 (r_B / 4) ⟨by linarith, by linarith⟩).2.2
  exact ⟨Γ_A, h_s3_s4 G_rot K_sum (rbgTorus3 ∪ Set.range B_vt.curve)
    M_G0 f₁ ε_s r_G r_B δ₁ δ₂ β_box bPushCurve
    σ₁ σ₂ eqX1 S_poly uturn78U uturn78V symmStep U_raw V_raw uturnHalfTan roundXY mod2pi Γ_A
    θ₁_out θ₁_in θ₂_out θ₂_in
    (fun _ => rfl) (fun _ _ => rfl) hEps hrG_pos hrB_pos
    hDisj_rot hDisj_bPush hBeta_smooth hBeta_inj hBeta_disj hX1_smooth hX1_deriv hBeta_proj
    hCut1 hCut2 hU_per hV_per hK_G hK_B hImg_σ₁ hImg_σ₂
    hExt_nonre hCollar_sep hK_win1 hK_win2
    hR1_smooth hR2_smooth hR1_col hR2_col
    hR1_0 hR2_0 hR1_1 hR2_1 hR1_img hR2_img
    hR1_ad hR2_ad hR1_bc hR2_bc hR1_inj hR2_inj hR1_imm hR2_imm⟩


theorem buffered_miter_splice_arc_matching_and_escape (L₁ L₂ : List R3) (gx gy ε_s r_G r_B : ℝ)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hSlot : ValidEquatorialSlideSlot L₁ L₂ gx gy ε_s)
    (hrG_pos : 0 < r_G) (hrG_le : r_G ≤ 1 / 65536)
    (hrB_pos : 0 < r_B) (hrB_le : r_B ≤ 5 / 4096)
    (hSA_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit)
    (hSA_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w)
    (hSA_neg : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w)
    (hSA_pos : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w)
    (hSA_mid : ∀ w : ℝ, |w| ≤ 1 → |w| ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1)
    (hUV78_left : ∀ s : ℝ, s ≤ 1 - (1 / 65536 : ℝ) →
      uturn78U s = -7 / 8 + (63 / 8) * (s - 1) ∧ uturn78V s = -3 / 4)
    (hUV78_right : ∀ s : ℝ, 2 + (1 / 65536 : ℝ) ≤ s →
      uturn78U s = -7 / 8 - (63 / 8) * (s - 2) ∧ uturn78V s = 3 / 4)
    (hUV78_Icc : ∀ s ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
      uturn78U s ∈ Set.Icc (-3 / 2 : ℝ) (-7 / 8) ∧
      uturn78V s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4))
    (hBox_x0 : ∀ x ∈ eqRibbonThickBox gx gy, (-904 / 1024 : ℝ) < x 0) :
    let ε₀ : ℝ := 1 / 65536
    let V_rot := riserRotVerts L₁ L₂ gx gy ε_s
    let n_G := V_rot.length
    let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
    let δ₂ := (2 * Real.pi / 245 : ℝ)
    let W₀ := L₁ ++ splicedMiterBlockBufferedAt (r_B / 4) gx gy ε_s ++ L₂
    let N := W₀.length
    let i₁ := L₁.length + 2
    let i₂ := L₁.length + 31
    let M_G0 := BraidClosure.mkR3 gx gy 0
    let M_B0 := q4096ToR3 (-2470, -896, 0)
    let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
    let L₁_coord := inner ℝ (M_B0 - M_G0) (-n_B0)
    35 ≤ N ∧
    i₂ + 3 ≤ N ∧
    (∀ s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
      let A₁ := smoothCornerRound W₀ ε₀ ((((i₁ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ))
      let A₂ := smoothCornerRound W₀ ε₀ ((((i₂ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ))
      ((s_loc ≤ 1 - ε₀ ∨ 2 + ε₀ ≤ s_loc) →
        A₁ = eqRibbonBetaBox gx gy ε_s r_G r_B (uturn78U s_loc, (uturn78V s_loc, 0)) ∧
        A₂ = eqRibbonBetaBox gx gy ε_s r_G r_B (-uturn78U s_loc, (-uturn78V s_loc, 0))) ∧
      A₁ 2 = -(ε_s / 112) * uturn78U s_loc ∧
      A₂ 2 = -(ε_s / 112) * (-uturn78U s_loc) ∧
      inner ℝ (A₁ - M_G0) (-n_B0) = (2 / 3) * (L₁_coord - r_B / 4) * (uturn78V s_loc + 3 / 4) ∧
      inner ℝ (A₂ - M_G0) (-n_B0) = (2 / 3) * (L₁_coord - r_B / 4) * (-uturn78V s_loc + 3 / 4) ∧
      A₁ ∈ eqRibbonThickBox gx gy ∧
      A₂ ∈ eqRibbonThickBox gx gy ∧
      r_B / 4 ≤ inner ℝ (A₁ - M_B0) n_B0 ∧
      r_B / 4 ≤ inner ℝ (A₂ - M_B0) n_B0) ∧
    (∀ s₀ ∈ Set.Ico (0 : ℝ) (N : ℝ),
      s₀ ∉ Set.Ioo ((i₁ : ℝ) - 5 / 63) ((i₁ : ℝ) + 1 + 5 / 63) →
      s₀ ∉ Set.Ioo ((i₂ : ℝ) - 5 / 63) ((i₂ : ℝ) + 1 + 5 / 63) →
      let y := smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))
      y ∉ eqRibbonThickBox gx gy ∨ (9 / 1024 : ℝ) < |y 2|) ∧
    ((fun s₀ : ℝ => smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))) ''
        Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) - 5 / 63) =
      (fun φ : ℝ => smoothCornerRound (miterOffsetVerts (r_B / 4)) ε₀ (ε_s * φ)) ''
        Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) ∧
    ((fun s₀ : ℝ => smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))) ''
        Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) =
      smoothCornerRound V_rot ε₀ '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) :=
by
  obtain ⟨hSA0_even, hSA0_neg, hSA0_pos, hSA0_mid, hPer, hCorner, hCollinear5, hBufEntry, hBufExit, hS4⟩ :
      (∀ u : ℝ, smoothAbs (1 / 65536) (-u) = smoothAbs (1 / 65536) u) ∧
      (∀ u : ℝ, u ≤ -(1 / 65536 : ℝ) → smoothAbs (1 / 65536) u = -u) ∧
      (∀ u : ℝ, (1 / 65536 : ℝ) ≤ u → smoothAbs (1 / 65536) u = u) ∧
      (∀ u : ℝ, |u| ≤ (1 / 65536 : ℝ) → |u| ≤ smoothAbs (1 / 65536) u ∧ smoothAbs (1 / 65536) u ≤ (1 / 65536 : ℝ)) ∧
      (∀ (V : List R3) (q : ℤ) (t : ℝ),
        smoothCornerRound V (1 / 65536) (t + (q : ℝ) * (2 * Real.pi)) = smoothCornerRound V (1 / 65536) t) ∧
      (∀ (V : List R3) (hV : V.length ≠ 0) (m : ℤ) (u : ℝ),
        u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        let n := V.length
        let idx := (m % (n : ℤ)).toNat
        let v_prev := V[(idx + n - 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV))
        let v_curr := V[idx % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV))
        let v_next := V[(idx + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV))
        let d_in := v_curr - v_prev
        let d_out := v_next - v_curr
        smoothCornerRound V (1 / 65536) (((m : ℝ) + u) * (2 * Real.pi) / (n : ℝ)) =
          v_curr + (u / 2) • (d_in + d_out) + (smoothAbs (1 / 65536) u / 2) • (d_out - d_in)) ∧
      (∀ (V : List R3) (_h5 : 5 ≤ V.length) (P D : R3),
        V[V.length - 2]'(by omega) = P - (2 : ℝ) • D →
        V[V.length - 1]'(by omega) = P - D →
        V[0]'(by omega) = P →
        V[1]'(by omega) = P + D →
        V[2]'(by omega) = P + (2 : ℝ) • D →
        ∀ s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2),
          smoothCornerRound V (1 / 65536) (s * (2 * Real.pi) / (V.length : ℝ)) = P + s • D) ∧
      (∀ (V : List R3) (m₀ : ℕ) (P E : R3) (_hm0 : 1 ≤ m₀) (_hm2 : m₀ + 2 < V.length),
        V[m₀]'(by omega) = P + (7 / 8 : ℝ) • E →
        V[m₀ + 1]'(by omega) = P + (35 / 4 : ℝ) • E →
        V[m₀ + 2]'(by omega) = P + (35 / 2 : ℝ) • E →
        (fun s : ℝ => smoothCornerRound V (1 / 65536) (s * (2 * Real.pi) / (V.length : ℝ))) ''
          Set.Icc ((m₀ : ℝ) + 5 / 63) ((m₀ : ℝ) + 3 / 2) =
        (fun c : ℝ => P + c • E) '' Set.Icc (3 / 2 : ℝ) (105 / 8)) ∧
      (∀ (V : List R3) (m₁ : ℕ) (P E : R3) (_hm1 : 2 ≤ m₁) (_hm1_lt : m₁ + 1 < V.length),
        V[m₁ - 2]'(by omega) = P + (35 / 2 : ℝ) • E →
        V[m₁ - 1]'(by omega) = P + (35 / 4 : ℝ) • E →
        V[m₁]'(by omega) = P + (7 / 8 : ℝ) • E →
        (fun s : ℝ => smoothCornerRound V (1 / 65536) (s * (2 * Real.pi) / (V.length : ℝ))) ''
          Set.Icc ((m₁ : ℝ) - 3 / 2) ((m₁ : ℝ) - 5 / 63) =
        (fun c : ℝ => P + c • E) '' Set.Icc (3 / 2 : ℝ) (105 / 8)) ∧
      (∀ (u_off gx gy ε_s : ℝ),
        u_off ∈ Set.Icc (0 : ℝ) (5 / 16384) →
        (ε_s = 1 ∨ ε_s = -1) →
        (∀ x ∈ eqRibbonThickBox gx gy, (-904 / 1024 : ℝ) < x 0) →
        let δ₂ := (2 * Real.pi / 245 : ℝ)
        ∀ φ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂),
          let y := smoothCornerRound (miterOffsetVerts u_off) (1 / 65536) (ε_s * φ)
          y ∉ eqRibbonThickBox gx gy ∨ (9 / 1024 : ℝ) < |y 2|) := by
    let ε₀ : ℝ := 1 / 65536
    have hε₀_val : ε₀ = 1 / 65536 := rfl
    have hε₀_pos : (0 : ℝ) < ε₀ := by rw [hε₀_val]; norm_num
    have hε₀_not_le : ¬ (ε₀ ≤ 0) := by rw [hε₀_val]; norm_num
    have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hExt3 : ∀ u v : R3, u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 → u = v := by
      intro u v ⟨h0, h1, h2⟩
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hSA_eq : ∀ u : ℝ, smoothAbs ε₀ u = ε₀ * smoothAbsUnit (u / ε₀) := by
      intro u; unfold smoothAbs; simp [hε₀_not_le]
    have hSA0_even : ∀ u : ℝ, smoothAbs ε₀ (-u) = smoothAbs ε₀ u := by
      intro u; rw [hSA_eq, hSA_eq, neg_div, hSA_even]
    have hSA0_neg : ∀ u : ℝ, u ≤ -ε₀ → smoothAbs ε₀ u = -u := by
      intro u hu
      rw [hSA_eq, hSA_neg (u / ε₀) (by rw [div_le_iff₀ hε₀_pos]; linarith)]
      field_simp [ne_of_gt hε₀_pos]
    have hSA0_pos : ∀ u : ℝ, ε₀ ≤ u → smoothAbs ε₀ u = u := by
      intro u hu
      rw [hSA_eq, hSA_pos (u / ε₀) (by rw [le_div_iff₀ hε₀_pos]; linarith)]
      field_simp [ne_of_gt hε₀_pos]
    have hSA0_mid : ∀ u : ℝ, |u| ≤ ε₀ → |u| ≤ smoothAbs ε₀ u ∧ smoothAbs ε₀ u ≤ ε₀ := by
      intro u hu
      have hw : |u / ε₀| ≤ 1 := by
        rw [abs_div, abs_of_pos hε₀_pos, div_le_iff₀ hε₀_pos]; linarith
      obtain ⟨h1, h2⟩ := hSA_mid (u / ε₀) hw
      rw [abs_div, abs_of_pos hε₀_pos, div_le_iff₀ hε₀_pos] at h1
      rw [hSA_eq]
      exact ⟨by linarith, by nlinarith⟩
    have hSA0_half : ∀ u : ℝ, |u| ≤ 1 / 2 → |u| ≤ smoothAbs ε₀ u ∧ smoothAbs ε₀ u ≤ 1 / 2 := by
      intro u hu
      by_cases h1 : |u| ≤ ε₀
      · obtain ⟨ha, hb⟩ := hSA0_mid u h1
        rw [hε₀_val] at hb
        exact ⟨ha, by linarith⟩
      · have h1' : ε₀ < |u| := not_le.mp h1
        rcases lt_abs.mp h1' with hpos | hneg
        · rw [hSA0_pos u (le_of_lt hpos), abs_of_pos (lt_trans hε₀_pos hpos)]
          exact ⟨le_rfl, (abs_le.mp hu).2⟩
        · have hu_le : u ≤ -ε₀ := by linarith
          rw [hSA0_neg u hu_le, abs_of_neg (by linarith)]
          exact ⟨le_rfl, by linarith [(abs_le.mp hu).1]⟩
    have hSA0_cont : Continuous (smoothAbs ε₀) := by
      have hfn : smoothAbs ε₀ = fun u => ε₀ * smoothAbsUnit (u / ε₀) := funext hSA_eq
      rw [hfn]
      exact continuous_const.mul (hSA_smooth.continuous.comp (continuous_id.div_const ε₀))
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
    have hPer : ∀ (V : List R3) (q : ℤ) (t : ℝ),
        smoothCornerRound V ε₀ (t + (q : ℝ) * (2 * Real.pi)) = smoothCornerRound V ε₀ t := by
      intro V q t
      unfold smoothCornerRound
      split_ifs with hV
      · rfl
      · have hn_ne : (V.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
        have hs' : (V.length : ℝ) * (t + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
            (V.length : ℝ) * t / (2 * Real.pi) + ((q * (V.length : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp [h2pi_ne]
        have hk' : Int.floor ((V.length : ℝ) * (t + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) =
            Int.floor ((V.length : ℝ) * t / (2 * Real.pi) + 1 / 2) + q * (V.length : ℤ) := by
          rw [hs', show (V.length : ℝ) * t / (2 * Real.pi) + ((q * (V.length : ℤ) : ℤ) : ℝ) + 1 / 2 =
            ((V.length : ℝ) * t / (2 * Real.pi) + 1 / 2) + ((q * (V.length : ℤ) : ℤ) : ℝ) by ring]
          exact Int.floor_add_intCast _ (q * (V.length : ℤ))
        have hu' : (V.length : ℝ) * (t + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) -
            (Int.floor ((V.length : ℝ) * (t + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) : ℝ) =
            (V.length : ℝ) * t / (2 * Real.pi) -
            (Int.floor ((V.length : ℝ) * t / (2 * Real.pi) + 1 / 2) : ℝ) := by
          rw [hk', hs']; push_cast; ring
        have hidx' : ((Int.floor ((V.length : ℝ) * (t + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2)) % (V.length : ℤ)).toNat =
            ((Int.floor ((V.length : ℝ) * t / (2 * Real.pi) + 1 / 2)) % (V.length : ℤ)).toNat := by
          rw [hk', Int.add_mul_emod_self_right]
        dsimp only
        simp only [hu', hidx']
    have hCorner : ∀ (V : List R3) (hV : V.length ≠ 0) (m : ℤ) (u : ℝ),
        u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        let n := V.length
        let idx := (m % (n : ℤ)).toNat
        let v_prev := V[(idx + n - 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV))
        let v_curr := V[idx % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV))
        let v_next := V[(idx + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV))
        let d_in := v_curr - v_prev
        let d_out := v_next - v_curr
        smoothCornerRound V ε₀ (((m : ℝ) + u) * (2 * Real.pi) / (n : ℝ)) =
          v_curr + (u / 2) • (d_in + d_out) + (smoothAbs ε₀ u / 2) • (d_out - d_in) := by
      intro V hV m u hu n idx v_prev v_curr v_next d_in d_out
      have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero hV
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
      have hs_eq : (V.length : ℝ) * (((m : ℝ) + u) * (2 * Real.pi) / (n : ℝ)) / (2 * Real.pi) = (m : ℝ) + u := by
        change (n : ℝ) * (((m : ℝ) + u) * (2 * Real.pi) / (n : ℝ)) / (2 * Real.pi) = (m : ℝ) + u
        field_simp [hn_ne, h2pi_ne]
      have hm_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by exact_mod_cast hV)
      have hm_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hn_pos_nat)
      have hidx_lt : idx < n := by
        dsimp [idx]; exact (Int.toNat_lt hm_nonneg).mpr hm_lt
      rcases lt_or_eq_of_le hu.2 with hu_lt | rfl
      · have hfl : Int.floor (((m : ℝ) + u) + 1 / 2) = m :=
          Int.floor_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hu_lt]⟩
        unfold smoothCornerRound
        simp only [hV, ↓reduceDIte]
        simp only [hs_eq, hfl, show (m : ℝ) + u - (m : ℝ) = u by ring]
        rfl
      · have hfl : Int.floor (((m : ℝ) + 1 / 2) + 1 / 2) = m + 1 := by
          rw [show ((m : ℝ) + 1 / 2) + 1 / 2 = ((m + 1 : ℤ) : ℝ) by push_cast; ring]
          exact Int.floor_intCast (m + 1)
        have hidx_cast : (idx : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hm_nonneg
        have hmod1 : (m + 1) % (n : ℤ) = (((idx + 1) % n : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, hidx_cast, Int.emod_add_emod]
        have hidx1 : ((m + 1) % (V.length : ℤ)).toNat = (idx + 1) % n := by
          change ((m + 1) % (n : ℤ)).toNat = (idx + 1) % n
          rw [hmod1]; exact Int.toNat_natCast _
        have hmod_curr : ((idx + 1) % n) % V.length = (idx + 1) % n :=
          Nat.mod_eq_of_lt (Nat.mod_lt _ hn_pos_nat)
        have hmod_prev : ((idx + 1) % n + V.length - 1) % V.length = idx % n := by
          change ((idx + 1) % n + n - 1) % n = idx % n
          rw [Nat.mod_eq_of_lt hidx_lt]
          by_cases h1 : idx + 1 < n
          · rw [Nat.mod_eq_of_lt h1, show idx + 1 + n - 1 = idx + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hidx_lt]
          · have heq : idx + 1 = n := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        unfold smoothCornerRound
        simp only [hV, ↓reduceDIte]
        simp only [hs_eq, hfl, show (m : ℝ) + 1 / 2 - ((m + 1 : ℤ) : ℝ) = -(1 / 2) by push_cast; ring, hidx1]
        rw [hSA0_neg (-(1 / 2)) (by rw [hε₀_val]; norm_num), hSA0_pos (1 / 2) (by rw [hε₀_val]; norm_num)]
        simp only [hmod_curr, hmod_prev]
        dsimp [v_curr, v_next, d_in, d_out]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hCollinear5 : ∀ (V : List R3) (_h5 : 5 ≤ V.length) (P D : R3),
        V[V.length - 2]'(by omega) = P - (2 : ℝ) • D →
        V[V.length - 1]'(by omega) = P - D →
        V[0]'(by omega) = P →
        V[1]'(by omega) = P + D →
        V[2]'(by omega) = P + (2 : ℝ) • D →
        ∀ s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2),
          smoothCornerRound V ε₀ (s * (2 * Real.pi) / (V.length : ℝ)) = P + s • D := by
      intro V h5 P D hv_m2 hv_m1 hv0 hv1 hv2 s hs
      have hV : V.length ≠ 0 := by omega
      by_cases hs1 : s ≤ -1 / 2
      · have hu : s + 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith⟩
        have hs_rw : s = ((-1 : ℤ) : ℝ) + (s + 1) := by push_cast; ring
        nth_rw 1 [hs_rw]
        rw [hCorner V hV (-1) (s + 1) hu]
        have hidx : ((-1 : ℤ) % (V.length : ℤ)).toNat = V.length - 1 := by
          have hmod : (-1 : ℤ) % (V.length : ℤ) = ((V.length - 1 : ℕ) : ℤ) := by
            have : (-1 : ℤ) = ((V.length - 1 : ℕ) : ℤ) + (-1) * (V.length : ℤ) := by omega
            rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod]; exact Int.toNat_natCast _
        have h_curr : ((V.length - 1) % V.length) = V.length - 1 := Nat.mod_eq_of_lt (by omega)
        have h_prev : (V.length - 1 + V.length - 1) % V.length = V.length - 2 := by
          rw [show V.length - 1 + V.length - 1 = (V.length - 2) + V.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h_next : (V.length - 1 + 1) % V.length = 0 := by
          rw [show V.length - 1 + 1 = V.length by omega, Nat.mod_self]
        simp only [hidx, h_curr, h_prev, h_next, hv_m2, hv_m1, hv0]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      · by_cases hs2 : s ≤ 1 / 2
        · have hu : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, hs2⟩
          have hs_rw : s = ((0 : ℤ) : ℝ) + s := by simp
          nth_rw 1 [hs_rw]
          rw [hCorner V hV 0 s hu]
          have h_prev : (0 + V.length - 1) % V.length = V.length - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          have h_next : (0 + 1) % V.length = 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          simp only [Int.zero_emod, Int.toNat_zero, Nat.zero_mod, h_prev, h_next, hv_m1, hv0, hv1]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        · have hu : s - 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hs.2]⟩
          have hs_rw : s = ((1 : ℤ) : ℝ) + (s - 1) := by push_cast; ring
          nth_rw 1 [hs_rw]
          rw [hCorner V hV 1 (s - 1) hu]
          have hidx : ((1 : ℤ) % (V.length : ℤ)).toNat = 1 := by
            rw [Int.emod_eq_of_lt zero_le_one (by omega)]; rfl
          have h_curr : 1 % V.length = 1 := Nat.mod_eq_of_lt (by omega)
          have h_prev : (1 + V.length - 1) % V.length = 0 := by
            rw [show 1 + V.length - 1 = V.length by omega, Nat.mod_self]
          have h_next : (1 + 1) % V.length = 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hidx, h_curr, h_prev, h_next, hv0, hv1, hv2]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    let g_buf : ℝ → ℝ := fun u => 35 / 4 + (133 / 16) * u + (7 / 16) * smoothAbs ε₀ u
    have hg_cont : Continuous g_buf :=
      (continuous_const.add (continuous_const.mul continuous_id)).add (continuous_const.mul hSA0_cont)
    have hg_img : g_buf '' Set.Icc (-1 / 2 : ℝ) (1 / 2) = Set.Icc (77 / 16 : ℝ) (105 / 8) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩
        have h_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        obtain ⟨h_lo, h_hi⟩ := hSA0_half u h_abs
        have h_neg_u : -u ≤ smoothAbs ε₀ u := le_trans (neg_le_abs u) h_lo
        dsimp [g_buf]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · have hg_m : g_buf (-1 / 2) = 77 / 16 := by
          dsimp [g_buf]; rw [hSA0_neg (-1 / 2) (by rw [hε₀_val]; norm_num)]; norm_num
        have hg_p : g_buf (1 / 2) = 105 / 8 := by
          dsimp [g_buf]; rw [hSA0_pos (1 / 2) (by rw [hε₀_val]; norm_num)]; norm_num
        rw [← hg_m, ← hg_p]
        exact intermediate_value_Icc (by norm_num) hg_cont.continuousOn
    have hBufEntry : ∀ (V : List R3) (m₀ : ℕ) (P E : R3) (_hm0 : 1 ≤ m₀) (_hm2 : m₀ + 2 < V.length),
        V[m₀]'(by omega) = P + (7 / 8 : ℝ) • E →
        V[m₀ + 1]'(by omega) = P + (35 / 4 : ℝ) • E →
        V[m₀ + 2]'(by omega) = P + (35 / 2 : ℝ) • E →
        (fun s : ℝ => smoothCornerRound V ε₀ (s * (2 * Real.pi) / (V.length : ℝ))) ''
          Set.Icc ((m₀ : ℝ) + 5 / 63) ((m₀ : ℝ) + 3 / 2) =
        (fun c : ℝ => P + c • E) '' Set.Icc (3 / 2 : ℝ) (105 / 8) := by
      intro V m₀ P E hm0_ge hm0_lt hv0 hv1 hv2
      have hV : V.length ≠ 0 := by omega
      have h_part_L : Set.Icc ((m₀ : ℝ) + 5 / 63) ((m₀ : ℝ) + 3 / 2) =
          Set.Icc ((m₀ : ℝ) + 5 / 63) ((m₀ : ℝ) + 1 / 2) ∪
            Set.Icc ((m₀ : ℝ) + 1 / 2) ((m₀ : ℝ) + 3 / 2) :=
        (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
      have h_part_R : Set.Icc (3 / 2 : ℝ) (105 / 8) =
          Set.Icc (3 / 2 : ℝ) (77 / 16) ∪ Set.Icc (77 / 16 : ℝ) (105 / 8) :=
        (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      rw [h_part_L, h_part_R, Set.image_union, Set.image_union]
      congr 1
      · have h_eval1 : ∀ u ∈ Set.Icc (5 / 63 : ℝ) (1 / 2),
            smoothCornerRound V ε₀ (((m₀ : ℝ) + u) * (2 * Real.pi) / (V.length : ℝ)) =
              P + (7 / 8 + (63 / 8) * u) • E := by
          intro u hu
          have hu_Icc : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hu.1], hu.2⟩
          have hm_cast : (m₀ : ℝ) + u = (((m₀ : ℤ) : ℝ) + u) := by simp
          rw [hm_cast, hCorner V hV (m₀ : ℤ) u hu_Icc]
          have hidx : ((m₀ : ℤ) % (V.length : ℤ)).toNat = m₀ := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast m₀
          simp only [hidx, Nat.mod_eq_of_lt (show m₀ < V.length by omega),
            Nat.mod_eq_of_lt (show m₀ + 1 < V.length by omega), hv0, hv1]
          rw [hSA0_pos u (by rw [hε₀_val]; linarith [hu.1])]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        ext y; constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨7 / 8 + (63 / 8) * (s - (m₀ : ℝ)), ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          dsimp only
          have hs_eq : s = (m₀ : ℝ) + (s - (m₀ : ℝ)) := by ring
          conv_rhs => rw [hs_eq]
          exact (h_eval1 (s - (m₀ : ℝ)) ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
        · rintro ⟨c, hc, rfl⟩
          let u := (c - 7 / 8) * (8 / 63)
          refine ⟨(m₀ : ℝ) + u, ⟨by dsimp [u]; linarith [hc.1], by dsimp [u]; linarith [hc.2]⟩, ?_⟩
          dsimp only
          rw [h_eval1 u ⟨by dsimp [u]; linarith [hc.1], by dsimp [u]; linarith [hc.2]⟩]
          congr 1; dsimp [u]; ring
      · have h_eval2 : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
            smoothCornerRound V ε₀ ((((m₀ + 1 : ℕ) : ℝ) + u) * (2 * Real.pi) / (V.length : ℝ)) =
              P + (g_buf u) • E := by
          intro u hu
          dsimp only [g_buf]
          have hm_cast : ((m₀ + 1 : ℕ) : ℝ) + u = (((m₀ + 1 : ℕ) : ℤ) : ℝ) + u := by simp
          rw [hm_cast, hCorner V hV ((m₀ + 1 : ℕ) : ℤ) u hu]
          have hidx : (((m₀ + 1 : ℕ) : ℤ) % (V.length : ℤ)).toNat = m₀ + 1 := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast (m₀ + 1)
          have hprev : (m₀ + 1 + V.length - 1) % V.length = m₀ := by
            rw [show m₀ + 1 + V.length - 1 = m₀ + V.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hidx, Nat.mod_eq_of_lt (show m₀ + 1 < V.length by omega), hprev,
            Nat.mod_eq_of_lt (show m₀ + 1 + 1 < V.length by omega), hv0, hv1, hv2]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [← hg_img, Set.image_image]
        ext y; constructor
        · rintro ⟨s, hs, rfl⟩
          let u := s - ((m₀ + 1 : ℕ) : ℝ)
          have hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
            dsimp [u]; push_cast; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine ⟨u, hu, ?_⟩
          dsimp only
          have hs_eq : s = ((m₀ + 1 : ℕ) : ℝ) + u := by dsimp [u]; ring
          rw [hs_eq, h_eval2 u hu]
        · rintro ⟨u, hu, rfl⟩
          refine ⟨((m₀ + 1 : ℕ) : ℝ) + u, ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩, ?_⟩
          exact h_eval2 u hu
    have hBufExit : ∀ (V : List R3) (m₁ : ℕ) (P E : R3) (_hm1 : 2 ≤ m₁) (_hm1_lt : m₁ + 1 < V.length),
        V[m₁ - 2]'(by omega) = P + (35 / 2 : ℝ) • E →
        V[m₁ - 1]'(by omega) = P + (35 / 4 : ℝ) • E →
        V[m₁]'(by omega) = P + (7 / 8 : ℝ) • E →
        (fun s : ℝ => smoothCornerRound V ε₀ (s * (2 * Real.pi) / (V.length : ℝ))) ''
          Set.Icc ((m₁ : ℝ) - 3 / 2) ((m₁ : ℝ) - 5 / 63) =
        (fun c : ℝ => P + c • E) '' Set.Icc (3 / 2 : ℝ) (105 / 8) := by
      intro V m₁ P E hm1_ge hm1_lt hv_m2 hv_m1 hv0
      have hV : V.length ≠ 0 := by omega
      have h_part_L : Set.Icc ((m₁ : ℝ) - 3 / 2) ((m₁ : ℝ) - 5 / 63) =
          Set.Icc ((m₁ : ℝ) - 3 / 2) ((m₁ : ℝ) - 1 / 2) ∪
            Set.Icc ((m₁ : ℝ) - 1 / 2) ((m₁ : ℝ) - 5 / 63) :=
        (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
      have h_part_R : Set.Icc (3 / 2 : ℝ) (105 / 8) =
          Set.Icc (77 / 16 : ℝ) (105 / 8) ∪ Set.Icc (3 / 2 : ℝ) (77 / 16) := by
        rw [Set.union_comm]; exact (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      rw [h_part_L, h_part_R, Set.image_union, Set.image_union]
      congr 1
      · have hm1_sub : ((m₁ - 1 : ℕ) : ℝ) = (m₁ : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ m₁ by omega), Nat.cast_one]
        have h_eval1 : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
            smoothCornerRound V ε₀ ((((m₁ - 1 : ℕ) : ℝ) + u) * (2 * Real.pi) / (V.length : ℝ)) =
              P + (g_buf (-u)) • E := by
          intro u hu
          dsimp only [g_buf]
          have hm_cast : ((m₁ - 1 : ℕ) : ℝ) + u = (((m₁ - 1 : ℕ) : ℤ) : ℝ) + u := by simp
          rw [hm_cast, hCorner V hV ((m₁ - 1 : ℕ) : ℤ) u hu]
          have hidx : (((m₁ - 1 : ℕ) : ℤ) % (V.length : ℤ)).toNat = m₁ - 1 := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast (m₁ - 1)
          have hprev : (m₁ - 1 + V.length - 1) % V.length = m₁ - 2 := by
            rw [show m₁ - 1 + V.length - 1 = (m₁ - 2) + V.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hnext : (m₁ - 1 + 1) % V.length = m₁ := by
            rw [show m₁ - 1 + 1 = m₁ by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [hidx, Nat.mod_eq_of_lt (show m₁ - 1 < V.length by omega), hprev, hnext,
            hv_m2, hv_m1, hv0, hSA0_even u]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [← hg_img, Set.image_image]
        ext y; constructor
        · rintro ⟨s, hs, rfl⟩
          let u := s - ((m₁ - 1 : ℕ) : ℝ)
          have hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
            dsimp [u]; rw [hm1_sub]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
          dsimp only
          have hs_eq : s = ((m₁ - 1 : ℕ) : ℝ) + u := by dsimp [u]; ring
          rw [hs_eq, h_eval1 u hu]
        · rintro ⟨v, hv, rfl⟩
          have h_nv : -v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
          refine ⟨((m₁ - 1 : ℕ) : ℝ) + (-v),
            ⟨by rw [hm1_sub]; linarith [hv.2], by rw [hm1_sub]; linarith [hv.1]⟩, ?_⟩
          dsimp only
          simpa using h_eval1 (-v) h_nv
      · have h_eval2 : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (-5 / 63),
            smoothCornerRound V ε₀ (((m₁ : ℝ) + u) * (2 * Real.pi) / (V.length : ℝ)) =
              P + (7 / 8 - (63 / 8) * u) • E := by
          intro u hu
          have hu_Icc : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hu.1, by linarith [hu.2]⟩
          have hm_cast : (m₁ : ℝ) + u = (((m₁ : ℤ) : ℝ) + u) := by simp
          rw [hm_cast, hCorner V hV (m₁ : ℤ) u hu_Icc]
          have hidx : ((m₁ : ℤ) % (V.length : ℤ)).toNat = m₁ := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast m₁
          have hprev : (m₁ + V.length - 1) % V.length = m₁ - 1 := by
            rw [show m₁ + V.length - 1 = (m₁ - 1) + V.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hidx, Nat.mod_eq_of_lt (show m₁ < V.length by omega), hprev, hv_m1, hv0]
          rw [hSA0_neg u (by rw [hε₀_val]; linarith [hu.2])]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        ext y; constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨7 / 8 - (63 / 8) * (s - (m₁ : ℝ)), ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
          dsimp only
          have hs_eq : s = (m₁ : ℝ) + (s - (m₁ : ℝ)) := by ring
          conv_rhs => rw [hs_eq]
          exact (h_eval2 (s - (m₁ : ℝ)) ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
        · rintro ⟨c, hc, rfl⟩
          let u := (7 / 8 - c) * (8 / 63)
          refine ⟨(m₁ : ℝ) + u, ⟨by dsimp [u]; linarith [hc.2], by dsimp [u]; linarith [hc.1]⟩, ?_⟩
          dsimp only
          rw [h_eval2 u ⟨by dsimp [u]; linarith [hc.2], by dsimp [u]; linarith [hc.1]⟩]
          congr 1; dsimp [u]; ring
    have hS4 : ∀ (u_off gx gy ε_s : ℝ),
        u_off ∈ Set.Icc (0 : ℝ) (5 / 16384) →
        (ε_s = 1 ∨ ε_s = -1) →
        (∀ x ∈ eqRibbonThickBox gx gy, (-904 / 1024 : ℝ) < x 0) →
        let δ₂ := (2 * Real.pi / 245 : ℝ)
        ∀ φ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂),
          let y := smoothCornerRound (miterOffsetVerts u_off) ε₀ (ε_s * φ)
          y ∉ eqRibbonThickBox gx gy ∨ (9 / 1024 : ℝ) < |y 2| := by
      have hLen_q : frame10BlueVtQ4096.length = 28 := rfl
      have hLen_m : blueMiterInt5.length = 28 := rfl
      have hEq_q : ∀ k : Fin 28,
          frame10BlueVtQ4096[k.val]'k.isLt = frame10BlueVtQ4096.getD k.val (0, 0, 0) := by decide
      have hEq_m : ∀ k : Fin 28,
          blueMiterInt5[k.val]'k.isLt = blueMiterInt5.getD k.val (0, 0, 0) := by decide
      have hInt_m : ∀ k : Fin 28,
          (blueMiterInt5.getD k.val (0, 0, 0)).2.2 = 0 := by decide
      have hInt_2_18_fin : ∀ k : Fin 28, 2 ≤ k.val → k.val ≤ 18 →
          960 ≤ (frame10BlueVtQ4096.getD (k.val - 1) (0, 0, 0)).2.2 +
                (frame10BlueVtQ4096.getD k.val (0, 0, 0)).2.2 ∧
          480 ≤ (frame10BlueVtQ4096.getD k.val (0, 0, 0)).2.2 ∧
          960 ≤ (frame10BlueVtQ4096.getD k.val (0, 0, 0)).2.2 +
                (frame10BlueVtQ4096.getD ((k.val + 1) % 28) (0, 0, 0)).2.2 := by
        decide
      have hInt_19_24_fin : ∀ k : Fin 28, 19 ≤ k.val → k.val ≤ 24 →
          0 ≤ (blueMiterInt5.getD (k.val - 1) (0, 0, 0)).1 ∧
          (blueMiterInt5.getD (k.val - 1) (0, 0, 0)).1 ≤ 5 ∧
          0 ≤ (blueMiterInt5.getD k.val (0, 0, 0)).1 ∧
          (blueMiterInt5.getD k.val (0, 0, 0)).1 ≤ 5 ∧
          0 ≤ (blueMiterInt5.getD ((k.val + 1) % 28) (0, 0, 0)).1 ∧
          (blueMiterInt5.getD ((k.val + 1) % 28) (0, 0, 0)).1 ≤ 5 ∧
          (frame10BlueVtQ4096.getD (k.val - 1) (0, 0, 0)).1 +
            (frame10BlueVtQ4096.getD k.val (0, 0, 0)).1 ≤ -7424 ∧
          (frame10BlueVtQ4096.getD k.val (0, 0, 0)).1 ≤ -4800 ∧
          (frame10BlueVtQ4096.getD k.val (0, 0, 0)).1 +
            (frame10BlueVtQ4096.getD ((k.val + 1) % 28) (0, 0, 0)).1 ≤ -7424 := by
        decide
      have hInt_25_26_fin : ∀ k : Fin 28, 25 ≤ k.val → k.val ≤ 26 →
          (frame10BlueVtQ4096.getD (k.val - 1) (0, 0, 0)).2.2 +
            (frame10BlueVtQ4096.getD k.val (0, 0, 0)).2.2 ≤ -960 ∧
          (frame10BlueVtQ4096.getD k.val (0, 0, 0)).2.2 ≤ -480 ∧
          (frame10BlueVtQ4096.getD k.val (0, 0, 0)).2.2 +
            (frame10BlueVtQ4096.getD ((k.val + 1) % 28) (0, 0, 0)).2.2 ≤ -960 := by
        decide
      intro u_off gx gy ε_s hu_off hEps hBox_x0 δ₂ φ hφ
      let B_u := miterOffsetVerts u_off
      have hLen_Bu : B_u.length = 28 := by
        dsimp [B_u, miterOffsetVerts, frame10BlueVtVerts, blueMiterVecs]
        simp [hLen_q, hLen_m]
      have hBu_get : ∀ k : ℕ, (hk : k < 28) →
          B_u[k]'(by rw [hLen_Bu]; exact hk) =
            q4096ToR3 (frame10BlueVtQ4096[k]'(by rw [hLen_q]; exact hk)) +
              u_off • ((1 / 5 : ℝ) • z3ToR3 (blueMiterInt5[k]'(by rw [hLen_m]; exact hk))) := by
        intro k hk
        dsimp [B_u, miterOffsetVerts, frame10BlueVtVerts, blueMiterVecs]
        simp [List.getElem_zipWith]
      suffices h_pos : ∀ ψ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂),
          let y := smoothCornerRound B_u ε₀ ψ
          y ∉ eqRibbonThickBox gx gy ∨ (9 / 1024 : ℝ) < |y 2| by
        rcases hEps with rfl | rfl
        · simpa using h_pos φ hφ
        · have hψ : 2 * Real.pi - φ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) :=
            ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
          have h_eq : smoothCornerRound B_u ε₀ (-1 * φ) = smoothCornerRound B_u ε₀ (2 * Real.pi - φ) := by
            have h1 := hPer B_u 1 (-φ)
            rw [show (-1 : ℝ) * φ = -φ by ring, ← h1]
            congr 1; push_cast; ring
          dsimp only
          rw [h_eq]
          exact h_pos (2 * Real.pi - φ) hψ
      intro ψ hψ y
      let M_Bu := q4096ToR3 (-2470, -896, 0) + u_off • BraidClosure.mkR3 (4 / 5) (3 / 5) 0
      let D_Bu := (1 / 4 : ℝ) • q1024ToR3 (3, -4, 320)
      have hBu_col : ∀ s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2),
          smoothCornerRound B_u ε₀ (s * (2 * Real.pi) / 28) = M_Bu + s • D_Bu := by
        have h5 : 5 ≤ B_u.length := by rw [hLen_Bu]; decide
        have hv_m2 : B_u[B_u.length - 2]'(by omega) = M_Bu - (2 : ℝ) • D_Bu := by
          simp only [show B_u.length - 2 = 26 by rw [hLen_Bu], hBu_get 26 (by decide)]
          change q4096ToR3 (-2476, -888, -640) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = M_Bu - (2 : ℝ) • D_Bu
          dsimp [M_Bu, D_Bu, q4096ToR3, q1024ToR3, z3ToR3]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
        have hv_m1 : B_u[B_u.length - 1]'(by omega) = M_Bu - D_Bu := by
          simp only [show B_u.length - 1 = 27 by rw [hLen_Bu], hBu_get 27 (by decide)]
          change q4096ToR3 (-2473, -892, -320) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = M_Bu - D_Bu
          dsimp [M_Bu, D_Bu, q4096ToR3, q1024ToR3, z3ToR3]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
        have hv0 : B_u[0]'(by omega) = M_Bu := by
          simp only [hBu_get 0 (by decide)]
          change q4096ToR3 (-2470, -896, 0) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = M_Bu
          dsimp [M_Bu, q4096ToR3, z3ToR3]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
        have hv1 : B_u[1]'(by omega) = M_Bu + D_Bu := by
          simp only [hBu_get 1 (by decide)]
          change q4096ToR3 (-2467, -900, 320) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = M_Bu + D_Bu
          dsimp [M_Bu, D_Bu, q4096ToR3, q1024ToR3, z3ToR3]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
        have hv2 : B_u[2]'(by omega) = M_Bu + (2 : ℝ) • D_Bu := by
          simp only [hBu_get 2 (by decide)]
          change q4096ToR3 (-2464, -904, 640) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = M_Bu + (2 : ℝ) • D_Bu
          dsimp [M_Bu, D_Bu, q4096ToR3, q1024ToR3, z3ToR3]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
        intro s hs
        have := hCollinear5 B_u h5 M_Bu D_Bu hv_m2 hv_m1 hv0 hv1 hv2 s hs
        simpa [hLen_Bu] using this
      set s_B : ℝ := 28 * ψ / (2 * Real.pi)
      have hψ_eq : ψ = s_B * (2 * Real.pi) / 28 := by dsimp [s_B]; field_simp [h2pi_ne]
      have hsB_lo : 6 / 35 ≤ s_B := by
        dsimp [s_B, δ₂] at hψ ⊢; rw [le_div_iff₀ h2pi_pos]; linarith [hψ.1]
      have hsB_hi : s_B ≤ 28 - 6 / 35 := by
        dsimp [s_B, δ₂] at hψ ⊢; rw [div_le_iff₀ h2pi_pos]; linarith [hψ.2]
      by_cases hc1 : s_B < 3 / 2
      · right
        have hy_eq : y = M_Bu + s_B • D_Bu := by
          dsimp [y]; rw [hψ_eq]; exact hBu_col s_B ⟨by linarith, le_of_lt hc1⟩
        have hy2 : y 2 = s_B * (80 / 1024) := by
          rw [hy_eq]; dsimp [M_Bu, D_Bu, q4096ToR3, q1024ToR3]
          simp only [hMk2]; ring
        exact lt_of_lt_of_le (by rw [hy2]; linarith) (le_abs_self _)
      · by_cases hc2 : 53 / 2 ≤ s_B
        · right
          have hy_eq : y = M_Bu + (s_B - 28) • D_Bu := by
            dsimp [y]; rw [hψ_eq]
            have h_sh : s_B * (2 * Real.pi) / 28 =
                (s_B - 28) * (2 * Real.pi) / 28 + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
            rw [h_sh, hPer B_u 1]
            exact hBu_col (s_B - 28) ⟨by linarith, by linarith⟩
          have hy2 : y 2 = (s_B - 28) * (80 / 1024) := by
            rw [hy_eq]; dsimp [M_Bu, D_Bu, q4096ToR3, q1024ToR3]
            simp only [hMk2]; ring
          exact lt_of_lt_of_le (by rw [hy2]; linarith) (neg_le_abs _)
        · have hc1' : 3 / 2 ≤ s_B := not_lt.mp hc1
          have hc2' : s_B < 53 / 2 := not_le.mp hc2
          let k : ℤ := Int.floor (s_B + 1 / 2)
          have hk_lo : 2 ≤ k := Int.le_floor.mpr (by norm_num; linarith)
          have hk_hi : k ≤ 26 := by
            have : k < 27 := Int.floor_lt.mpr (by norm_num; linarith)
            omega
          set idx : ℕ := k.toNat
          have hidx_lo : 2 ≤ idx := by omega
          have hidx_hi : idx ≤ 26 := by omega
          have hidx_lt : idx < 28 := by omega
          let u : ℝ := s_B - (k : ℝ)
          have hu_lo : -(1 / 2 : ℝ) ≤ u := by
            have hle := Int.floor_le (s_B + 1 / 2)
            dsimp [u, k]; linarith
          have hu_hi : u ≤ 1 / 2 := by
            have hlt := Int.lt_floor_add_one (s_B + 1 / 2)
            dsimp [u, k]; linarith
          have hBu_ne : B_u.length ≠ 0 := by rw [hLen_Bu]; decide
          have hy_corner : y =
              let v_prev := B_u[idx - 1]'(by rw [hLen_Bu]; omega)
              let v_curr := B_u[idx]'(by rw [hLen_Bu]; omega)
              let v_next := B_u[(idx + 1) % 28]'(by rw [hLen_Bu]; exact Nat.mod_lt _ (by decide))
              let a := smoothAbs ε₀ u
              (1 - 2 * a) • v_curr + (a - u) • ((1 / 2 : ℝ) • (v_prev + v_curr)) +
                (a + u) • ((1 / 2 : ℝ) • (v_curr + v_next)) := by
            dsimp only [y]
            have hC := hCorner B_u hBu_ne k u ⟨by linarith, hu_hi⟩
            have h_lhs : smoothCornerRound B_u ε₀ ψ =
                smoothCornerRound B_u ε₀ (((k : ℝ) + u) * (2 * Real.pi) / (B_u.length : ℝ)) := by
              congr 1
              rw [hψ_eq, hLen_Bu, show s_B = (k : ℝ) + u by dsimp [u]; ring]
              norm_num
            rw [h_lhs, hC]
            have hmod_k : (k % (B_u.length : ℤ)).toNat = idx := by
              rw [hLen_Bu, Int.emod_eq_of_lt (by omega) (by omega)]
            have hprev_idx : (idx + B_u.length - 1) % B_u.length = idx - 1 := by
              rw [hLen_Bu, show idx + 28 - 1 = (idx - 1) + 28 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hcurr_idx : idx % B_u.length = idx := by rw [hLen_Bu]; exact Nat.mod_eq_of_lt hidx_lt
            have hnext_idx : (idx + 1) % B_u.length = (idx + 1) % 28 := by rw [hLen_Bu]
            simp only [hmod_k, hprev_idx, hcurr_idx, hnext_idx]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
              (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          set a := smoothAbs ε₀ u
          obtain ⟨ha_lo, ha_hi⟩ := hSA0_half u (abs_le.mpr ⟨hu_lo, hu_hi⟩)
          have hw0 : 0 ≤ 1 - 2 * a := by linarith
          have hw1 : 0 ≤ a - u := by linarith [le_abs_self u]
          have hw2 : 0 ≤ a + u := by linarith [neg_le_abs u]
          have hBu_z : ∀ j : ℕ, (hj : j < 28) →
              (B_u[j]'(by rw [hLen_Bu]; exact hj)) 2 =
                ((frame10BlueVtQ4096.getD j (0, 0, 0)).2.2 : ℝ) / 4096 := by
            intro j hj
            rw [hBu_get j hj]
            have hq : frame10BlueVtQ4096[j]'(by rw [hLen_q]; exact hj) =
                frame10BlueVtQ4096.getD j (0, 0, 0) := hEq_q ⟨j, hj⟩
            have hm : blueMiterInt5[j]'(by rw [hLen_m]; exact hj) =
                blueMiterInt5.getD j (0, 0, 0) := hEq_m ⟨j, hj⟩
            have hm0 : (blueMiterInt5.getD j (0, 0, 0)).2.2 = 0 := hInt_m ⟨j, hj⟩
            rw [hq, hm]
            dsimp [q4096ToR3, z3ToR3]
            simp only [hMk2, hm0, Int.cast_zero, mul_zero, add_zero]
          have hBu_x : ∀ j : ℕ, (hj : j < 28) →
              0 ≤ (blueMiterInt5.getD j (0, 0, 0)).1 →
              (blueMiterInt5.getD j (0, 0, 0)).1 ≤ 5 →
              (B_u[j]'(by rw [hLen_Bu]; exact hj)) 0 ≤
                ((frame10BlueVtQ4096.getD j (0, 0, 0)).1 : ℝ) / 4096 + 5 / 16384 := by
            intro j hj hm_nonneg hm_le5
            rw [hBu_get j hj]
            have hq : frame10BlueVtQ4096[j]'(by rw [hLen_q]; exact hj) =
                frame10BlueVtQ4096.getD j (0, 0, 0) := hEq_q ⟨j, hj⟩
            have hm : blueMiterInt5[j]'(by rw [hLen_m]; exact hj) =
                blueMiterInt5.getD j (0, 0, 0) := hEq_m ⟨j, hj⟩
            rw [hq, hm]
            have hm5 : ((blueMiterInt5.getD j (0, 0, 0)).1 : ℝ) ≤ 5 := by exact_mod_cast hm_le5
            have hm0' : (0 : ℝ) ≤ ((blueMiterInt5.getD j (0, 0, 0)).1 : ℝ) := by exact_mod_cast hm_nonneg
            dsimp [q4096ToR3, z3ToR3]
            simp only [hMk0]
            nlinarith [hu_off.1, hu_off.2]
          have hConv3_ge : ∀ (w0 w1 w2 g0 g1 g2 C : ℝ),
              0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → w0 + w1 + w2 = 1 →
              C ≤ g0 → C ≤ g1 → C ≤ g2 → C ≤ w0 * g0 + w1 * g1 + w2 * g2 := by
            intro w0 w1 w2 g0 g1 g2 C hw0 hw1 hw2 hsum hg0 hg1 hg2
            calc C = (w0 + w1 + w2) * C := by rw [hsum, one_mul]
              _ = w0 * C + w1 * C + w2 * C := by ring
              _ ≤ w0 * g0 + w1 * g1 + w2 * g2 := by
                linarith [mul_le_mul_of_nonneg_left hg0 hw0,
                  mul_le_mul_of_nonneg_left hg1 hw1,
                  mul_le_mul_of_nonneg_left hg2 hw2]
          have hConv3_le : ∀ (w0 w1 w2 g0 g1 g2 C : ℝ),
              0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → w0 + w1 + w2 = 1 →
              g0 ≤ C → g1 ≤ C → g2 ≤ C → w0 * g0 + w1 * g1 + w2 * g2 ≤ C := by
            intro w0 w1 w2 g0 g1 g2 C hw0 hw1 hw2 hsum hg0 hg1 hg2
            calc w0 * g0 + w1 * g1 + w2 * g2
                ≤ w0 * C + w1 * C + w2 * C := by
                  linarith [mul_le_mul_of_nonneg_left hg0 hw0,
                    mul_le_mul_of_nonneg_left hg1 hw1,
                    mul_le_mul_of_nonneg_left hg2 hw2]
              _ = (w0 + w1 + w2) * C := by ring
              _ = C := by rw [hsum, one_mul]
          have hw_sum : (1 - 2 * a) + (a - u) + (a + u) = 1 := by ring
          by_cases hb1 : idx ≤ 18
          · right
            have hInt :
                960 ≤ (frame10BlueVtQ4096.getD (idx - 1) (0, 0, 0)).2.2 +
                      (frame10BlueVtQ4096.getD idx (0, 0, 0)).2.2 ∧
                480 ≤ (frame10BlueVtQ4096.getD idx (0, 0, 0)).2.2 ∧
                960 ≤ (frame10BlueVtQ4096.getD idx (0, 0, 0)).2.2 +
                      (frame10BlueVtQ4096.getD ((idx + 1) % 28) (0, 0, 0)).2.2 :=
              hInt_2_18_fin ⟨idx, hidx_lt⟩ hidx_lo hb1
            obtain ⟨hz1, hz2, hz3⟩ := hInt
            have hz1_r := (Int.cast_le (R := ℝ)).mpr hz1; push_cast at hz1_r
            have hz2_r := (Int.cast_le (R := ℝ)).mpr hz2; push_cast at hz2_r
            have hz3_r := (Int.cast_le (R := ℝ)).mpr hz3; push_cast at hz3_r
            have hp_z := hBu_z (idx - 1) (by omega)
            have hc_z := hBu_z idx hidx_lt
            have hn_z := hBu_z ((idx + 1) % 28) (Nat.mod_lt _ (by decide))
            have hy2_ge : (120 / 1024 : ℝ) ≤ y 2 := by
              rw [hy_corner]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              exact hConv3_ge (1 - 2 * a) (a - u) (a + u) _ _ _ (120 / 1024) hw0 hw1 hw2 hw_sum
                (by rw [hc_z]; linarith) (by rw [hp_z, hc_z]; linarith) (by rw [hc_z, hn_z]; linarith)
            exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          · by_cases hb2 : idx ≤ 24
            · left
              have h19 : 19 ≤ idx := by omega
              have hInt :
                  0 ≤ (blueMiterInt5.getD (idx - 1) (0, 0, 0)).1 ∧
                  (blueMiterInt5.getD (idx - 1) (0, 0, 0)).1 ≤ 5 ∧
                  0 ≤ (blueMiterInt5.getD idx (0, 0, 0)).1 ∧
                  (blueMiterInt5.getD idx (0, 0, 0)).1 ≤ 5 ∧
                  0 ≤ (blueMiterInt5.getD ((idx + 1) % 28) (0, 0, 0)).1 ∧
                  (blueMiterInt5.getD ((idx + 1) % 28) (0, 0, 0)).1 ≤ 5 ∧
                  (frame10BlueVtQ4096.getD (idx - 1) (0, 0, 0)).1 +
                    (frame10BlueVtQ4096.getD idx (0, 0, 0)).1 ≤ -7424 ∧
                  (frame10BlueVtQ4096.getD idx (0, 0, 0)).1 ≤ -4800 ∧
                  (frame10BlueVtQ4096.getD idx (0, 0, 0)).1 +
                    (frame10BlueVtQ4096.getD ((idx + 1) % 28) (0, 0, 0)).1 ≤ -7424 :=
                hInt_19_24_fin ⟨idx, hidx_lt⟩ h19 hb2
              obtain ⟨hm1, hm1_5, hm2, hm2_5, hm3, hm3_5, hx1, hx2, hx3⟩ := hInt
              have hx1_r := (Int.cast_le (R := ℝ)).mpr hx1; push_cast at hx1_r
              have hx2_r := (Int.cast_le (R := ℝ)).mpr hx2; push_cast at hx2_r
              have hx3_r := (Int.cast_le (R := ℝ)).mpr hx3; push_cast at hx3_r
              have hp_x := hBu_x (idx - 1) (by omega) hm1 hm1_5
              have hc_x := hBu_x idx hidx_lt hm2 hm2_5
              have hn_x := hBu_x ((idx + 1) % 28) (Nat.mod_lt _ (by decide)) hm3 hm3_5
              have hy0_le : y 0 ≤ -904 / 1024 := by
                rw [hy_corner]
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                exact hConv3_le (1 - 2 * a) (a - u) (a + u) _ _ _ (-904 / 1024) hw0 hw1 hw2 hw_sum
                  (by linarith) (by linarith) (by linarith)
              intro hy_box
              linarith [hBox_x0 y hy_box]
            · right
              have h25 : 25 ≤ idx := by omega
              have hInt :
                  (frame10BlueVtQ4096.getD (idx - 1) (0, 0, 0)).2.2 +
                    (frame10BlueVtQ4096.getD idx (0, 0, 0)).2.2 ≤ -960 ∧
                  (frame10BlueVtQ4096.getD idx (0, 0, 0)).2.2 ≤ -480 ∧
                  (frame10BlueVtQ4096.getD idx (0, 0, 0)).2.2 +
                    (frame10BlueVtQ4096.getD ((idx + 1) % 28) (0, 0, 0)).2.2 ≤ -960 :=
                hInt_25_26_fin ⟨idx, hidx_lt⟩ h25 hidx_hi
              obtain ⟨hz1, hz2, hz3⟩ := hInt
              have hz1_r := (Int.cast_le (R := ℝ)).mpr hz1; push_cast at hz1_r
              have hz2_r := (Int.cast_le (R := ℝ)).mpr hz2; push_cast at hz2_r
              have hz3_r := (Int.cast_le (R := ℝ)).mpr hz3; push_cast at hz3_r
              have hp_z := hBu_z (idx - 1) (by omega)
              have hc_z := hBu_z idx hidx_lt
              have hn_z := hBu_z ((idx + 1) % 28) (Nat.mod_lt _ (by decide))
              have hy2_le : y 2 ≤ -(120 / 1024 : ℝ) := by
                rw [hy_corner]
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                exact hConv3_le (1 - 2 * a) (a - u) (a + u) _ _ _ (-(120 / 1024)) hw0 hw1 hw2 hw_sum
                  (by rw [hc_z]; linarith) (by rw [hp_z, hc_z]; linarith) (by rw [hc_z, hn_z]; linarith)
              exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    exact ⟨hSA0_even, hSA0_neg, hSA0_pos, hSA0_mid, hPer, hCorner, hCollinear5, hBufEntry, hBufExit, hS4⟩
  clear hSA_smooth hSA_even hSA_neg hSA_pos hSA_mid
  intro ε₀ V_rot n_G δ₁ δ₂ W₀ N i₁ i₂ M_G0 M_B0 n_B0 L₁_coord
  have hε₀_val : ε₀ = 1 / 65536 := rfl
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hExt3 : ∀ u v : R3, u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 → u = v := by
    intro u v ⟨h0, h1, h2⟩
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hEps_sq : ε_s ^ 2 = 1 := by rcases hEps with rfl | rfl <;> norm_num
  have hInner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  let p_ent := riserEntryPt gx gy ε_s
  let p_ext := riserExitPt gx gy ε_s
  let V_init := L₁ ++ [p_ent, p_ext] ++ L₂
  have hLen_init3 : 3 ≤ V_init.length := hSlot.2.1.1
  have hLen12 : 1 ≤ L₁.length + L₂.length := by
    have : V_init.length = L₁.length + 2 + L₂.length := by simp [V_init]; omega
    omega
  have hL1 : (1 / 4 : ℝ) ≤ L₁_coord := hSlot.2.2.2.2.1
  have hSlot_tri : ∀ k : Fin V_init.length,
      Disjoint (cornerTri V_init ε₀ k) (eqRibbonThickBox gx gy) := hSlot.2.2.2.2.2.2.1
  have hSlot_seg : ∀ i : Fin V_init.length, i.val ≠ L₁.length →
      Disjoint (segment ℝ (V_init[i.val]'i.isLt)
        (V_init[(i.val + 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
        (eqRibbonThickBox gx gy) := hSlot.2.2.2.2.2.2.2.1
  let u_off : ℝ := r_B / 4
  have hu_off_Icc : u_off ∈ Set.Icc (0 : ℝ) (5 / 16384) := ⟨by dsimp [u_off]; linarith, by dsimp [u_off]; linarith⟩
  let B_u := miterOffsetVerts u_off
  let M_Bu := M_B0 + u_off • n_B0
  let d_riser := q1024ToR3 (3, -4, 320)
  let E₁_L := BraidClosure.mkR3 0 0 (-(ε_s / 112))
  let E₁_R := (-ε_s / 35 : ℝ) • d_riser
  let blk := splicedMiterBlockBufferedAt u_off gx gy ε_s
  have hLen_q : frame10BlueVtQ4096.length = 28 := by decide
  have hLen_m : blueMiterInt5.length = 28 := by decide
  have hLen_Bu : B_u.length = 28 := by
    dsimp [B_u, miterOffsetVerts, frame10BlueVtVerts, blueMiterVecs]
    simp [hLen_q, hLen_m]
  have hBu_get : ∀ k : ℕ, (hk : k < 28) →
      B_u[k]'(by rw [hLen_Bu]; exact hk) =
        q4096ToR3 (frame10BlueVtQ4096[k]'(by rw [hLen_q]; exact hk)) +
          u_off • ((1 / 5 : ℝ) • z3ToR3 (blueMiterInt5[k]'(by rw [hLen_m]; exact hk))) := by
    intro k hk
    dsimp [B_u, miterOffsetVerts, frame10BlueVtVerts, blueMiterVecs]
    simp [List.getElem_zipWith]
  have hBu0 : B_u[0]'(by rw [hLen_Bu]; decide) = M_Bu := by
    rw [hBu_get 0 (by decide)]
    change q4096ToR3 (-2470, -896, 0) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = M_Bu
    dsimp [M_Bu, M_B0, n_B0, q4096ToR3, z3ToR3]
    apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
  have hBu1 : B_u[1]'(by rw [hLen_Bu]; decide) = M_Bu + (1 / 4 : ℝ) • d_riser := by
    rw [hBu_get 1 (by decide)]
    change q4096ToR3 (-2467, -900, 320) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = _
    dsimp [M_Bu, M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3]
    apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
  have hBu2 : B_u[2]'(by rw [hLen_Bu]; decide) = M_Bu + (1 / 2 : ℝ) • d_riser := by
    rw [hBu_get 2 (by decide)]
    change q4096ToR3 (-2464, -904, 640) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = _
    dsimp [M_Bu, M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3]
    apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
  have hBu26 : B_u[26]'(by rw [hLen_Bu]; decide) = M_Bu - (1 / 2 : ℝ) • d_riser := by
    rw [hBu_get 26 (by decide)]
    change q4096ToR3 (-2476, -888, -640) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = _
    dsimp [M_Bu, M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3]
    apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
  have hBu27 : B_u[27]'(by rw [hLen_Bu]; decide) = M_Bu - (1 / 4 : ℝ) • d_riser := by
    rw [hBu_get 27 (by decide)]
    change q4096ToR3 (-2473, -892, -320) + u_off • ((1 / 5 : ℝ) • z3ToR3 (4, 3, 0)) = _
    dsimp [M_Bu, M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3]
    apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
  have hBu_headD : B_u.headD 0 = M_Bu := by
    cases hB_eq : B_u with
    | nil => exfalso; rw [hB_eq] at hLen_Bu; exact absurd hLen_Bu (by decide)
    | cons hd tl =>
      have : (hd :: tl)[0]'(by simp) = M_Bu := by simpa [hB_eq] using hBu0
      simpa using this
  have hLen_mov : (miterOffsetVerts u_off).length = 28 := by
    simp [miterOffsetVerts, frame10BlueVtVerts, blueMiterVecs, hLen_q, hLen_m]
  have hLen_blk : blk.length = 35 := by
    dsimp [blk, splicedMiterBlockBufferedAt]
    split_ifs <;> simp [hLen_mov]
  have hLen_spliced : (splicedMiterBlockBufferedAt (r_B / 4) gx gy ε_s).length = 35 := hLen_blk
  have hLen_W0 : N = L₁.length + 35 + L₂.length := by
    dsimp [N, W₀]; simp [hLen_spliced]; omega
  have hN35 : 35 ≤ N := by omega
  have hi2_le : i₂ + 3 ≤ N := by dsimp [i₂]; omega
  have hW0_blk : ∀ r : ℕ, (hr : r < 35) →
      W₀[L₁.length + r]'(by change L₁.length + r < N; omega) = blk[r]'(by rw [hLen_blk]; exact hr) := by
    intro r hr
    dsimp [W₀]
    rw [List.getElem_append_left (by simp [hLen_spliced]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]; rfl
  let B_pos27 := (B_u.drop 1).take 27
  let posBlk : List R3 :=
    [BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (80 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
     M_Bu + (1 / 40 : ℝ) • d_riser] ++ B_pos27 ++
    [M_Bu - (1 / 40 : ℝ) • d_riser,
     BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (-80 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)]
  have hLen_Bpos27 : B_pos27.length = 27 := by dsimp [B_pos27]; simp [hLen_Bu]
  have hLen_posBlk : posBlk.length = 35 := by dsimp [posBlk]; simp [hLen_Bpos27]
  have hBlk_eq : blk = if 0 ≤ ε_s then posBlk else posBlk.reverse := by
    dsimp [blk, splicedMiterBlockBufferedAt, posBlk, B_pos27]
    rw [hBu_headD]
  have hPosBlk_mid : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk27 : k ≤ 27) →
      posBlk[3 + k]'(by rw [hLen_posBlk]; omega) = B_u[k]'(by rw [hLen_Bu]; omega) := by
    intro k hk1 hk27
    dsimp [posBlk]
    simp only [show 3 + k = (k - 1) + 4 by omega, List.getElem_cons_succ]
    rw [List.getElem_append_left (by rw [hLen_Bpos27]; omega)]
    dsimp [B_pos27]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hPosBlk_ends :
      posBlk[0]'(by rw [hLen_posBlk]; decide) = BraidClosure.mkR3 gx gy (160 / 1024 : ℝ) ∧
      posBlk[1]'(by rw [hLen_posBlk]; decide) = BraidClosure.mkR3 gx gy (80 / 1024 : ℝ) ∧
      posBlk[2]'(by rw [hLen_posBlk]; decide) = BraidClosure.mkR3 gx gy (8 / 1024 : ℝ) ∧
      posBlk[3]'(by rw [hLen_posBlk]; decide) = M_Bu + (1 / 40 : ℝ) • d_riser ∧
      posBlk[31]'(by rw [hLen_posBlk]; decide) = M_Bu - (1 / 40 : ℝ) • d_riser ∧
      posBlk[32]'(by rw [hLen_posBlk]; decide) = BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ) ∧
      posBlk[33]'(by rw [hLen_posBlk]; decide) = BraidClosure.mkR3 gx gy (-80 / 1024 : ℝ) ∧
      posBlk[34]'(by rw [hLen_posBlk]; decide) = BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ) := by
    let pre4 : List R3 := [BraidClosure.mkR3 gx gy (160 / 1024 : ℝ), BraidClosure.mkR3 gx gy (80 / 1024 : ℝ),
      BraidClosure.mkR3 gx gy (8 / 1024 : ℝ), M_Bu + (1 / 40 : ℝ) • d_riser]
    let suf4 : List R3 := [M_Bu - (1 / 40 : ℝ) • d_riser, BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
      BraidClosure.mkR3 gx gy (-80 / 1024 : ℝ), BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp [posBlk]
      rw [List.getElem_append_right (by simp [hLen_Bpos27])]
      change suf4[31 - (pre4 ++ B_pos27).length]'(by simp [pre4, suf4, hLen_Bpos27]) = suf4[0]'(by simp [suf4])
      congr 1
    · dsimp [posBlk]
      rw [List.getElem_append_right (by simp [hLen_Bpos27])]
      change suf4[32 - (pre4 ++ B_pos27).length]'(by simp [pre4, suf4, hLen_Bpos27]) = suf4[1]'(by simp [suf4])
      congr 1
    · dsimp [posBlk]
      rw [List.getElem_append_right (by simp [hLen_Bpos27])]
      change suf4[33 - (pre4 ++ B_pos27).length]'(by simp [pre4, suf4, hLen_Bpos27]) = suf4[2]'(by simp [suf4])
      congr 1
    · dsimp [posBlk]
      rw [List.getElem_append_right (by simp [hLen_Bpos27])]
      change suf4[34 - (pre4 ++ B_pos27).length]'(by simp [pre4, suf4, hLen_Bpos27]) = suf4[3]'(by simp [suf4])
      congr 1
  have hBlk_table :
      blk[0]'(by rw [hLen_blk]; decide) = M_G0 + (-35 / 2 : ℝ) • E₁_L ∧
      blk[1]'(by rw [hLen_blk]; decide) = M_G0 + (-35 / 4 : ℝ) • E₁_L ∧
      blk[2]'(by rw [hLen_blk]; decide) = M_G0 + (-7 / 8 : ℝ) • E₁_L ∧
      blk[3]'(by rw [hLen_blk]; decide) = M_Bu + (-7 / 8 : ℝ) • E₁_R ∧
      blk[4]'(by rw [hLen_blk]; decide) = M_Bu + (-35 / 4 : ℝ) • E₁_R ∧
      blk[5]'(by rw [hLen_blk]; decide) = M_Bu + (-35 / 2 : ℝ) • E₁_R ∧
      blk[29]'(by rw [hLen_blk]; decide) = M_Bu + (35 / 2 : ℝ) • E₁_R ∧
      blk[30]'(by rw [hLen_blk]; decide) = M_Bu + (35 / 4 : ℝ) • E₁_R ∧
      blk[31]'(by rw [hLen_blk]; decide) = M_Bu + (7 / 8 : ℝ) • E₁_R ∧
      blk[32]'(by rw [hLen_blk]; decide) = M_G0 + (7 / 8 : ℝ) • E₁_L ∧
      blk[33]'(by rw [hLen_blk]; decide) = M_G0 + (35 / 4 : ℝ) • E₁_L ∧
      blk[34]'(by rw [hLen_blk]; decide) = M_G0 + (35 / 2 : ℝ) • E₁_L := by
    obtain ⟨hp0, hp1, hp2, hp3, hp31, hp32, hp33, hp34⟩ := hPosBlk_ends
    have hp4 : posBlk[4]'(by rw [hLen_posBlk]; decide) = M_Bu + (1 / 4 : ℝ) • d_riser := by
      simpa using (hPosBlk_mid 1 (by decide) (by decide)).trans hBu1
    have hp5 : posBlk[5]'(by rw [hLen_posBlk]; decide) = M_Bu + (1 / 2 : ℝ) • d_riser := by
      simpa using (hPosBlk_mid 2 (by decide) (by decide)).trans hBu2
    have hp29 : posBlk[29]'(by rw [hLen_posBlk]; decide) = M_Bu - (1 / 2 : ℝ) • d_riser := by
      simpa using (hPosBlk_mid 26 (by decide) (by decide)).trans hBu26
    have hp30 : posBlk[30]'(by rw [hLen_posBlk]; decide) = M_Bu - (1 / 4 : ℝ) • d_riser := by
      simpa using (hPosBlk_mid 27 (by decide) (by decide)).trans hBu27
    rcases hEps with rfl | rfl
    · have h_cond : (0 : ℝ) ≤ 1 := by norm_num
      simp only [hBlk_eq, h_cond, ↓reduceIte, hp0, hp1, hp2, hp3, hp4, hp5,
        hp29, hp30, hp31, hp32, hp33, hp34]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (dsimp [M_G0, E₁_L, E₁_R]; apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring))
    · have h_cond : ¬ ((0 : ℝ) ≤ -1) := by norm_num
      simp only [hBlk_eq, h_cond, ↓reduceIte, List.getElem_reverse, hLen_posBlk]
      change posBlk[34]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[33]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[32]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[31]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[30]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[29]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[5]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[4]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[3]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[2]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[1]'(by rw [hLen_posBlk]; decide) = _ ∧
        posBlk[0]'(by rw [hLen_posBlk]; decide) = _
      simp only [hp0, hp1, hp2, hp3, hp4, hp5, hp29, hp30, hp31, hp32, hp33, hp34]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (dsimp [M_G0, E₁_L, E₁_R]; apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring))
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb29, hb30, hb31, hb32, hb33, hb34⟩ := hBlk_table
  have hW0_ne : W₀.length ≠ 0 := by change N ≠ 0; omega
  have hUturn4 : ∀ (i : ℕ) (P_A P_B V_A V_B : R3) (_hi_ge : 1 ≤ i) (_hi_lt : i + 2 < W₀.length),
      W₀[i - 1]'(by omega) = P_A - (35 / 4 : ℝ) • V_A →
      W₀[i]'(by omega) = P_A - (7 / 8 : ℝ) • V_A →
      W₀[i + 1]'(by omega) = P_B - (7 / 8 : ℝ) • V_B →
      W₀[i + 2]'(by omega) = P_B - (35 / 4 : ℝ) • V_B →
      ∀ s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
        let α := (2 / 3 : ℝ) * (uturn78V s_loc + 3 / 4)
        ∃ c_A c_B : ℝ,
          smoothCornerRound W₀ ε₀ ((((i - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (W₀.length : ℝ)) =
            (1 - α) • P_A + α • P_B + c_A • V_A + c_B • V_B ∧
          c_A ≤ 0 ∧ c_B ≤ 0 ∧ c_A + c_B = uturn78U s_loc ∧
          (s_loc ≤ 1 - ε₀ → α = 0 ∧ c_A = uturn78U s_loc ∧ c_B = 0) ∧
          (2 + ε₀ ≤ s_loc → α = 1 ∧ c_A = 0 ∧ c_B = uturn78U s_loc) := by
    intro i P_A P_B V_A V_B hi_ge hi_lt hw_m1 hw_0 hw_p1 hw_p2 s_loc hs_loc α
    obtain ⟨hU_Icc, hV_Icc⟩ := hUV78_Icc s_loc hs_loc
    have hα_lo : 0 ≤ α := by dsimp [α]; linarith [hV_Icc.1]
    have hα_hi : α ≤ 1 := by dsimp [α]; linarith [hV_Icc.2]
    have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi_ge, Nat.cast_one]
    by_cases hs_mid : s_loc ≤ 3 / 2
    · let u := s_loc - 1
      have hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by dsimp [u]; linarith [hs_loc.1], by dsimp [u]; linarith⟩
      have hs2_neg : smoothAbs (1 / 65536) (s_loc - 2) = -(s_loc - 2) :=
        hSA0_neg (s_loc - 2) (by linarith)
      have hV_eq : uturn78V s_loc = -3 / 4 + (3 / 4) * (u + smoothAbs ε₀ u) := by
        unfold uturn78V; dsimp only; rw [hs2_neg, hε₀_val]; dsimp [u]; ring
      have hU_eq : uturn78U s_loc = -7 / 8 + (63 / 16) * (u - smoothAbs ε₀ u) := by
        unfold uturn78U; dsimp only; rw [hs2_neg, hε₀_val]; dsimp [u]; ring
      have hα_eq : α = (u + smoothAbs ε₀ u) / 2 := by dsimp [α]; rw [hV_eq]; ring
      refine ⟨uturn78U s_loc + (7 / 8) * α, -(7 / 8) * α, ?_, ?_, ?_, by ring, ?_, ?_⟩
      · have h_arg : ((i - 1 : ℕ) : ℝ) + s_loc = ((i : ℤ) : ℝ) + u := by
          rw [hi_sub]; dsimp [u]; push_cast; ring
        rw [h_arg, hε₀_val, hCorner W₀ hW0_ne (i : ℤ) u hu, ← hε₀_val]
        have hidx : ((i : ℤ) % (W₀.length : ℤ)).toNat = i := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast i
        have hprev : (i + W₀.length - 1) % W₀.length = i - 1 := by
          rw [show i + W₀.length - 1 = (i - 1) + W₀.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hidx, Nat.mod_eq_of_lt (show i < W₀.length by omega), hprev,
          Nat.mod_eq_of_lt (show i + 1 < W₀.length by omega), hw_m1, hw_0, hw_p1]
        rw [hα_eq, hU_eq]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      · linarith [hU_Icc.2, hα_hi]
      · linarith [hα_lo]
      · intro h_left; dsimp [ε₀] at h_left
        have hV_l := (hUV78_left s_loc h_left).2
        have hα0 : α = 0 := by dsimp [α]; rw [hV_l]; ring
        exact ⟨hα0, by rw [hα0]; ring, by rw [hα0]; ring⟩
      · intro h_right; dsimp [ε₀] at h_right; exfalso; linarith
    · have hs_mid' : 3 / 2 < s_loc := not_le.mp hs_mid
      let u := s_loc - 2
      have hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [hs_loc.2]⟩
      have hs1_pos : smoothAbs (1 / 65536) (s_loc - 1) = s_loc - 1 :=
        hSA0_pos (s_loc - 1) (by linarith)
      have hV_eq : uturn78V s_loc = 3 / 4 + (3 / 4) * (u - smoothAbs ε₀ u) := by
        unfold uturn78V; dsimp only; rw [hs1_pos, hε₀_val]; dsimp [u]; ring
      have hU_eq : uturn78U s_loc = -7 / 8 - (63 / 16) * (u + smoothAbs ε₀ u) := by
        unfold uturn78U; dsimp only; rw [hs1_pos, hε₀_val]; dsimp [u]; ring
      have hα_eq : α = 1 + (u - smoothAbs ε₀ u) / 2 := by dsimp [α]; rw [hV_eq]; ring
      refine ⟨-(7 / 8) * (1 - α), uturn78U s_loc + (7 / 8) * (1 - α), ?_, ?_, ?_, by ring, ?_, ?_⟩
      · have h_arg : ((i - 1 : ℕ) : ℝ) + s_loc = (((i + 1 : ℕ) : ℤ) : ℝ) + u := by
          rw [hi_sub]; dsimp [u]; push_cast; ring
        rw [h_arg, hε₀_val, hCorner W₀ hW0_ne ((i + 1 : ℕ) : ℤ) u hu, ← hε₀_val]
        have hidx : (((i + 1 : ℕ) : ℤ) % (W₀.length : ℤ)).toNat = i + 1 := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast (i + 1)
        have hprev : (i + 1 + W₀.length - 1) % W₀.length = i := by
          rw [show i + 1 + W₀.length - 1 = i + W₀.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hidx, Nat.mod_eq_of_lt (show i + 1 < W₀.length by omega), hprev,
          Nat.mod_eq_of_lt (show i + 1 + 1 < W₀.length by omega), hw_0, hw_p1, hw_p2]
        rw [hα_eq, hU_eq]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      · linarith [hα_hi]
      · linarith [hU_Icc.2, hα_lo]
      · intro h_left; dsimp [ε₀] at h_left; exfalso; linarith
      · intro h_right; dsimp [ε₀] at h_right
        have hV_r := (hUV78_right s_loc h_right).2
        have hα1 : α = 1 := by dsimp [α]; rw [hV_r]; ring
        exact ⟨hα1, by rw [hα1]; ring, by rw [hα1]; ring⟩
  have hSymm_nonpos : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx; unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
      Real.smoothTransition.one_of_one_le (by linarith)]; ring
  have hSymm_ge_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx; unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
      Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  have hBandPhi_id : ∀ u : ℝ, |u| ≤ 3 / 2 → bandPhiU u = u := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu
    unfold bandPhiU
    rw [hSymm_nonpos (8 * u - 12) (by linarith), hSymm_nonpos (-8 * u - 12) (by linarith)]
    ring
  have hBeta_left : ∀ u : ℝ, |u| ≤ 3 / 2 →
      eqRibbonBetaBox gx gy ε_s r_G r_B (u, (-3 / 4, 0)) = M_G0 + u • E₁_L := by
    intro u hu
    unfold eqRibbonBetaBox
    dsimp only
    rw [hSymm_nonpos ((-3 / 4 + 9 / 16) / (9 / 8)) (by norm_num), hBandPhi_id u hu]
    dsimp [M_G0, E₁_L]
    apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
  have hBeta_right : ∀ u : ℝ, |u| ≤ 3 / 2 →
      eqRibbonBetaBox gx gy ε_s r_G r_B (u, (3 / 4, 0)) = M_Bu + u • E₁_R := by
    intro u hu
    have hPi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    unfold eqRibbonBetaBox
    dsimp only
    rw [hSymm_ge_one ((3 / 4 + 9 / 16) / (9 / 8)) (by norm_num), hBandPhi_id u hu]
    simp only [hInner]
    dsimp [M_Bu, M_G0, M_B0, n_B0, E₁_R, d_riser, u_off, q4096ToR3, q1024ToR3]
    rcases hEps with rfl | rfl <;>
      (apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2];
         field_simp [hPi_ne]; ring))
  have hSheetPt : ∀ (β b_L b_R : ℝ),
      0 ≤ β → β ≤ 1 → |b_L + b_R| ≤ 3 / 2 → |b_R| ≤ 3 / 2 →
      let A := (1 - β) • M_G0 + β • M_Bu + b_L • E₁_L + b_R • E₁_R
      A 2 = -(ε_s / 112) * (b_L + b_R) ∧
      inner ℝ (A - M_G0) (-n_B0) = (L₁_coord - r_B / 4) * β ∧
      A ∈ eqRibbonThickBox gx gy ∧
      r_B / 4 ≤ inner ℝ (A - M_B0) n_B0 := by
    intro β b_L b_R hβ0 hβ1 hb_sum hb_R A
    have hA2 : A 2 = -(ε_s / 112) * (b_L + b_R) := by
      dsimp [A, M_G0, M_Bu, M_B0, n_B0, E₁_L, E₁_R, d_riser, q4096ToR3, q1024ToR3]
      simp only [hMk2]; ring
    refine ⟨hA2, ?_, ?_, ?_⟩
    · change inner ℝ (A - M_G0) (-n_B0) = (inner ℝ (M_B0 - M_G0) (-n_B0) - r_B / 4) * β
      simp only [hInner]
      dsimp [A, M_G0, M_Bu, M_B0, n_B0, E₁_L, E₁_R, d_riser, u_off, q4096ToR3, q1024ToR3]
      simp only [hMk0, hMk1, hMk2]
      ring
    · refine ⟨?_, ?_⟩
      · rw [hA2, abs_mul, abs_neg, abs_div]
        have h_abs_eps : |ε_s| = 1 := by rcases hEps with rfl | rfl <;> norm_num
        rw [h_abs_eps, show |(112 : ℝ)| = 112 by norm_num]
        linarith
      · let p := (1 - β) • M_G0 + β • M_B0
        have hp_seg : p ∈ segment ℝ M_G0 M_B0 :=
          convex_segment M_G0 M_B0 (left_mem_segment ℝ M_G0 M_B0) (right_mem_segment ℝ M_G0 M_B0)
            (by linarith) hβ0 (by ring)
        refine ⟨p, hp_seg, ?_⟩
        have h_xy : (A 0 - p 0) ^ 2 + (A 1 - p 1) ^ 2 =
            (β * (r_B / 4)) ^ 2 + b_R ^ 2 * (1 / 7168 ^ 2) := by
          dsimp [A, p, M_G0, M_Bu, M_B0, n_B0, E₁_L, E₁_R, d_riser, u_off, q4096ToR3, q1024ToR3]
          rcases hEps with rfl | rfl <;>
            (simp only [hMk0, hMk1]; ring)
        rw [h_xy]
        have h_bu : 0 ≤ β * (r_B / 4) ∧ β * (r_B / 4) ≤ 5 / 16384 := ⟨by positivity, by nlinarith⟩
        have hbR_sq : b_R ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith [abs_le.mp hb_R]
        nlinarith
    · have h2 : inner ℝ (A - M_B0) n_B0 = (1 - β) * L₁_coord + β * (r_B / 4) := by
        change inner ℝ (A - M_B0) n_B0 = (1 - β) * inner ℝ (M_B0 - M_G0) (-n_B0) + β * (r_B / 4)
        simp only [hInner]
        dsimp [A, M_G0, M_Bu, M_B0, n_B0, E₁_L, E₁_R, d_riser, u_off, q4096ToR3, q1024ToR3]
        simp only [hMk0, hMk1, hMk2]
        ring
      rw [h2]
      have hrB4_le_L1 : r_B / 4 ≤ L₁_coord := by linarith
      nlinarith
  have hConj3 : ∀ s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
      let A₁ := smoothCornerRound W₀ ε₀ ((((i₁ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ))
      let A₂ := smoothCornerRound W₀ ε₀ ((((i₂ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ))
      ((s_loc ≤ 1 - ε₀ ∨ 2 + ε₀ ≤ s_loc) →
        A₁ = eqRibbonBetaBox gx gy ε_s r_G r_B (uturn78U s_loc, (uturn78V s_loc, 0)) ∧
        A₂ = eqRibbonBetaBox gx gy ε_s r_G r_B (-uturn78U s_loc, (-uturn78V s_loc, 0))) ∧
      A₁ 2 = -(ε_s / 112) * uturn78U s_loc ∧
      A₂ 2 = -(ε_s / 112) * (-uturn78U s_loc) ∧
      inner ℝ (A₁ - M_G0) (-n_B0) = (2 / 3) * (L₁_coord - r_B / 4) * (uturn78V s_loc + 3 / 4) ∧
      inner ℝ (A₂ - M_G0) (-n_B0) = (2 / 3) * (L₁_coord - r_B / 4) * (-uturn78V s_loc + 3 / 4) ∧
      A₁ ∈ eqRibbonThickBox gx gy ∧
      A₂ ∈ eqRibbonThickBox gx gy ∧
      r_B / 4 ≤ inner ℝ (A₁ - M_B0) n_B0 ∧
      r_B / 4 ≤ inner ℝ (A₂ - M_B0) n_B0 := by
    intro s_loc hs_loc A₁ A₂
    obtain ⟨hU_Icc, hV_Icc⟩ := hUV78_Icc s_loc hs_loc
    have hU_abs : |uturn78U s_loc| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hU_Icc.1], by linarith [hU_Icc.2]⟩
    let α := (2 / 3 : ℝ) * (uturn78V s_loc + 3 / 4)
    have hα0 : 0 ≤ α := by dsimp [α]; linarith [hV_Icc.1]
    have hα1 : α ≤ 1 := by dsimp [α]; linarith [hV_Icc.2]
    obtain ⟨c_A, c_B, hA1_eq, hcA_le, hcB_le, hc_sum, hA1_l, hA1_r⟩ :=
      hUturn4 i₁ M_G0 M_Bu E₁_L E₁_R (by dsimp [i₁]; omega) (by change i₁ + 2 < N; dsimp [i₁]; omega)
        (by simp only [show i₁ - 1 = L₁.length + 1 from rfl, hW0_blk 1 (by decide), hb1]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        (by simp only [show i₁ = L₁.length + 2 from rfl, hW0_blk 2 (by decide), hb2]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        (by simp only [show i₁ + 1 = L₁.length + 3 from rfl, hW0_blk 3 (by decide), hb3]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        (by simp only [show i₁ + 2 = L₁.length + 4 from rfl, hW0_blk 4 (by decide), hb4]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        s_loc hs_loc
    obtain ⟨d_A, d_B, hA2_raw, hdA_le, hdB_le, hd_sum, hA2_l, hA2_r⟩ :=
      hUturn4 i₂ M_Bu M_G0 (-E₁_R) (-E₁_L) (by dsimp [i₂]; omega) (by change i₂ + 2 < N; dsimp [i₂]; omega)
        (by simp only [show i₂ - 1 = L₁.length + 30 from rfl, hW0_blk 30 (by decide), hb30]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        (by simp only [show i₂ = L₁.length + 31 from rfl, hW0_blk 31 (by decide), hb31]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        (by simp only [show i₂ + 1 = L₁.length + 32 from rfl, hW0_blk 32 (by decide), hb32]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        (by simp only [show i₂ + 2 = L₁.length + 33 from rfl, hW0_blk 33 (by decide), hb33]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        s_loc hs_loc
    have hA2_eq : A₂ = (1 - (1 - α)) • M_G0 + (1 - α) • M_Bu + (-d_B) • E₁_L + (-d_A) • E₁_R := by
      dsimp [A₂]; rw [hA2_raw]
      apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hcB_abs : |c_B| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hU_Icc.1], by linarith⟩
    have hdA_abs : |-d_A| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith [hU_Icc.1]⟩
    obtain ⟨h1_z, h1_in, h1_box, h1_hs⟩ :=
      hSheetPt α c_A c_B hα0 hα1 (by rwa [hc_sum]) hcB_abs
    obtain ⟨h2_z, h2_in, h2_box, h2_hs⟩ :=
      hSheetPt (1 - α) (-d_B) (-d_A) (by linarith) (by linarith)
        (by rw [show -d_B + -d_A = -uturn78U s_loc by linarith [hd_sum], abs_neg]; exact hU_abs) hdA_abs
    dsimp only at h1_z h1_in h1_box h1_hs h2_z h2_in h2_box h2_hs
    change A₁ = (1 - α) • M_G0 + α • M_Bu + c_A • E₁_L + c_B • E₁_R at hA1_eq
    rw [← hA1_eq] at h1_z h1_in h1_box h1_hs
    rw [← hA2_eq] at h2_z h2_in h2_box h2_hs
    refine ⟨?_, ?_, ?_, ?_, ?_, h1_box, h2_box, h1_hs, h2_hs⟩
    · intro h_col
      rcases h_col with h_left | h_right
      · obtain ⟨hα_0, hcA_eq, hcB_eq⟩ := hA1_l h_left
        obtain ⟨_, hdA_eq, hdB_eq⟩ := hA2_l h_left
        change α = 0 at hα_0
        dsimp [ε₀] at h_left
        have hV_l := (hUV78_left s_loc h_left).2
        constructor
        · rw [hA1_eq, hα_0, hcA_eq, hcB_eq, hV_l, hBeta_left _ hU_abs]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        · rw [hA2_eq, hα_0, hdA_eq, hdB_eq, hV_l, show -(-3 / 4 : ℝ) = 3 / 4 by norm_num,
            hBeta_right (-uturn78U s_loc) (by rwa [abs_neg])]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      · obtain ⟨hα_1, hcA_eq, hcB_eq⟩ := hA1_r h_right
        obtain ⟨_, hdA_eq, hdB_eq⟩ := hA2_r h_right
        change α = 1 at hα_1
        dsimp [ε₀] at h_right
        have hV_r := (hUV78_right s_loc h_right).2
        constructor
        · rw [hA1_eq, hα_1, hcA_eq, hcB_eq, hV_r, hBeta_right _ hU_abs]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        · rw [hA2_eq, hα_1, hdA_eq, hdB_eq, hV_r, show -(3 / 4 : ℝ) = -3 / 4 by norm_num,
            hBeta_left (-uturn78U s_loc) (by rwa [abs_neg])]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    · rw [h1_z, hc_sum]
    · rw [h2_z, show -d_B + -d_A = -uturn78U s_loc by linarith [hd_sum]]
    · rw [h1_in]; dsimp [α]; ring
    · rw [h2_in]; dsimp [α]; ring
  clear hUturn4 hSymm_nonpos hSymm_ge_one hBandPhi_id hBeta_left hBeta_right hSheetPt
  let f_W := fun s₀ : ℝ => smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))
  let g_B := fun s_B : ℝ => smoothCornerRound B_u ε₀ ((ε_s * s_B) * (2 * Real.pi) / 28)
  let D_Bu := (1 / 4 : ℝ) • d_riser
  have hBu_col : ∀ s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2),
      smoothCornerRound B_u ε₀ (s * (2 * Real.pi) / 28) = M_Bu + s • D_Bu := by
    have h5 : 5 ≤ B_u.length := by rw [hLen_Bu]; decide
    intro s hs
    have := hCollinear5 B_u h5 M_Bu D_Bu
      (by simp only [show B_u.length - 2 = 26 by rw [hLen_Bu], hBu26]; dsimp [D_Bu]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring))
      (by simp only [show B_u.length - 1 = 27 by rw [hLen_Bu], hBu27]; dsimp [D_Bu])
      hBu0
      (by dsimp [D_Bu]; exact hBu1)
      (by simp only [hBu2]; dsimp [D_Bu]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring))
      s hs
    simpa [hLen_Bu, hε₀_val] using this
  have hConj5 : f_W '' Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) - 5 / 63) =
      (fun φ : ℝ => smoothCornerRound B_u ε₀ (ε_s * φ)) ''
        Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) := by
    have h_rhs_reparam :
        (fun φ : ℝ => smoothCornerRound B_u ε₀ (ε_s * φ)) ''
          Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) =
        g_B '' Set.Icc (6 / 35 : ℝ) (28 - 6 / 35) := by
      ext y; constructor
      · rintro ⟨φ, hφ, rfl⟩
        let s_B := 28 * φ / (2 * Real.pi)
        refine ⟨s_B, ⟨?_, ?_⟩, ?_⟩
        · dsimp [s_B, δ₂] at hφ ⊢; rw [le_div_iff₀ h2pi_pos]; linarith [hφ.1]
        · dsimp [s_B, δ₂] at hφ ⊢; rw [div_le_iff₀ h2pi_pos]; linarith [hφ.2]
        · dsimp [g_B, s_B]; congr 1; field_simp [h2pi_ne]
      · rintro ⟨s_B, hs_B, rfl⟩
        let φ := s_B * (2 * Real.pi) / 28
        refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
        · dsimp [φ, δ₂]; nlinarith [hs_B.1, h2pi_pos]
        · dsimp [φ, δ₂]; nlinarith [hs_B.2, h2pi_pos]
        · dsimp [g_B, φ]; congr 1; ring
    rw [h_rhs_reparam]
    have h_split_W : Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) - 5 / 63) =
        Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₁ : ℝ) + 5 / 2) ∪
        Set.Icc ((i₁ : ℝ) + 5 / 2) ((i₂ : ℝ) - 3 / 2) ∪
        Set.Icc ((i₂ : ℝ) - 3 / 2) ((i₂ : ℝ) - 5 / 63) := by
      have h_i12 : (i₂ : ℝ) = (i₁ : ℝ) + 29 := by dsimp [i₁, i₂]; push_cast; ring
      rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith),
        Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    have h_split_B : Set.Icc (6 / 35 : ℝ) (28 - 6 / 35) =
        Set.Icc (6 / 35 : ℝ) (3 / 2) ∪
        Set.Icc (3 / 2 : ℝ) (53 / 2) ∪
        Set.Icc (53 / 2 : ℝ) (28 - 6 / 35) := by
      rw [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [h_split_W, h_split_B, Set.image_union, Set.image_union, Set.image_union, Set.image_union]
    congr 1
    · congr 1
      · have hW_in : f_W '' Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₁ : ℝ) + 5 / 2) =
            (fun c : ℝ => M_Bu + c • (-E₁_R)) '' Set.Icc (3 / 2 : ℝ) (105 / 8) := by
          have := hBufEntry W₀ (i₁ + 1) M_Bu (-E₁_R) (by dsimp [i₁]; omega) (by change (i₁ + 1) + 2 < N; dsimp [i₁]; omega)
            (by simp only [show i₁ + 1 = L₁.length + 3 from rfl, hW0_blk 3 (by decide), hb3]
                apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
            (by simp only [show i₁ + 1 + 1 = L₁.length + 4 from rfl, hW0_blk 4 (by decide), hb4]
                apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
            (by simp only [show i₁ + 1 + 2 = L₁.length + 5 from rfl, hW0_blk 5 (by decide), hb5]
                apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          have h_Icc : Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₁ : ℝ) + 5 / 2) =
              Set.Icc (((i₁ + 1 : ℕ) : ℝ) + 5 / 63) (((i₁ + 1 : ℕ) : ℝ) + 3 / 2) := by
            rw [show (i₁ : ℝ) + 1 + 5 / 63 = ((i₁ + 1 : ℕ) : ℝ) + 5 / 63 by push_cast; ring,
              show (i₁ : ℝ) + 5 / 2 = ((i₁ + 1 : ℕ) : ℝ) + 3 / 2 by push_cast; ring]
          rw [← hε₀_val] at this
          rw [h_Icc]; exact this
        rw [hW_in]
        have hgB_in : ∀ s_B ∈ Set.Icc (6 / 35 : ℝ) (3 / 2),
            g_B s_B = M_Bu + ((35 / 4) * s_B) • (-E₁_R) := by
          intro s_B hs_B
          have hs_eps : ε_s * s_B ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
            rcases hEps with rfl | rfl <;> exact ⟨by linarith [hs_B.1, hs_B.2], by linarith [hs_B.1, hs_B.2]⟩
          dsimp [g_B]
          rw [hBu_col (ε_s * s_B) hs_eps]
          dsimp [D_Bu, E₁_R]
          rcases hEps with rfl | rfl <;>
            (apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
              (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        ext y; constructor
        · rintro ⟨c, hc, rfl⟩
          refine ⟨(4 / 35) * c, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
          dsimp only
          rw [hgB_in _ ⟨by linarith [hc.1], by linarith [hc.2]⟩,
            show (35 / 4 : ℝ) * ((4 / 35) * c) = c by ring]
        · rintro ⟨s_B, hs_B, rfl⟩
          exact ⟨(35 / 4) * s_B, ⟨by linarith [hs_B.1], by linarith [hs_B.2]⟩, (hgB_in s_B hs_B).symm⟩
      · have hBu_ne : B_u.length ≠ 0 := by rw [hLen_Bu]; decide
        have h_ptwise : ∀ s_B ∈ Set.Icc (3 / 2 : ℝ) (53 / 2),
            f_W (((L₁.length + 3 : ℕ) : ℝ) + s_B) = g_B s_B := by
          have h_decomp : ∀ t ∈ Set.Icc (3 / 2 : ℝ) (53 / 2),
              ∃ (k : ℕ) (v : ℝ), 2 ≤ k ∧ k ≤ 26 ∧ v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
                t = (k : ℝ) + v := by
            intro t ht
            rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
            · let kz : ℤ := Int.floor (t + 1 / 2)
              have hkz_lo : 2 ≤ kz := Int.le_floor.mpr (by norm_num; linarith [ht.1])
              have hkz_hi : kz ≤ 26 := by
                have : kz < 27 := Int.floor_lt.mpr (by norm_num; linarith)
                omega
              set k := kz.toNat
              refine ⟨k, t - (k : ℝ), by omega, by omega, ?_, by ring⟩
              have hcast : (k : ℝ) = (kz : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
              constructor
              · have hle := Int.floor_le (t + 1 / 2)
                dsimp [kz] at hcast; linarith
              · have hlt := Int.lt_floor_add_one (t + 1 / 2)
                dsimp [kz] at hcast; linarith
            · exact ⟨26, 1 / 2, by decide, by decide, ⟨by norm_num, le_rfl⟩, by norm_num⟩
          intro s_B hs_B
          rcases hEps with rfl | rfl
          · obtain ⟨k, v, hk2, hk26, hv, rfl⟩ := h_decomp s_B hs_B
            dsimp [f_W, g_B]
            have h1 : (((L₁.length + 3 : ℕ) : ℝ) + ((k : ℝ) + v)) =
                (((L₁.length + 3 + k : ℕ) : ℤ) : ℝ) + v := by push_cast; ring
            have h2 : 1 * ((k : ℝ) + v) = ((k : ℤ) : ℝ) + v := by push_cast; ring
            rw [hε₀_val, h1, show (N : ℝ) = (W₀.length : ℝ) from rfl,
              hCorner W₀ hW0_ne ((L₁.length + 3 + k : ℕ) : ℤ) v hv,
              h2, show (28 : ℝ) = (B_u.length : ℝ) by rw [hLen_Bu]; norm_num,
              hCorner B_u hBu_ne (k : ℤ) v hv]
            have hidx_W : (((L₁.length + 3 + k : ℕ) : ℤ) % (W₀.length : ℤ)).toNat = L₁.length + 3 + k := by
              change (((L₁.length + 3 + k : ℕ) : ℤ) % (N : ℤ)).toNat = _
              rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
            have hprev_W : (L₁.length + 3 + k + W₀.length - 1) % W₀.length = L₁.length + 3 + (k - 1) := by
              change (L₁.length + 3 + k + N - 1) % N = _
              rw [show L₁.length + 3 + k + N - 1 = (L₁.length + 3 + (k - 1)) + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hcurr_W : (L₁.length + 3 + k) % W₀.length = L₁.length + 3 + k :=
              Nat.mod_eq_of_lt (by change _ < N; omega)
            have hnext_W : (L₁.length + 3 + k + 1) % W₀.length = L₁.length + 3 + (k + 1) := by
              rw [show L₁.length + 3 + k + 1 = L₁.length + 3 + (k + 1) by omega]
              exact Nat.mod_eq_of_lt (by change _ < N; omega)
            have hidx_B : ((k : ℤ) % (B_u.length : ℤ)).toNat = k := by
              rw [hLen_Bu, Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast k
            have hprev_B : (k + B_u.length - 1) % B_u.length = k - 1 := by
              rw [hLen_Bu, show k + 28 - 1 = (k - 1) + 28 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hcurr_B : k % B_u.length = k := by rw [hLen_Bu]; exact Nat.mod_eq_of_lt (by omega)
            have hnext_B : (k + 1) % B_u.length = k + 1 := by rw [hLen_Bu]; exact Nat.mod_eq_of_lt (by omega)
            have h_cond_pos : (0 : ℝ) ≤ 1 := by norm_num
            have hW_v : ∀ j : ℕ, (_hj1 : 1 ≤ j) → (_hj27 : j ≤ 27) →
                W₀[L₁.length + 3 + j]'(by change _ < N; omega) = B_u[j]'(by rw [hLen_Bu]; omega) := by
              intro j hj1 hj27
              simp only [show L₁.length + 3 + j = L₁.length + (3 + j) by omega, hW0_blk (3 + j) (by omega)]
              simp only [hBlk_eq, h_cond_pos, ↓reduceIte]
              exact hPosBlk_mid j hj1 hj27
            simp only [hidx_W, hcurr_W, hprev_W, hnext_W, hidx_B, hcurr_B, hprev_B, hnext_B,
              hW_v (k - 1) (by omega) (by omega), hW_v k (by omega) (by omega),
              hW_v (k + 1) (by omega) (by omega)]
          · have ht : 28 - s_B ∈ Set.Icc (3 / 2 : ℝ) (53 / 2) := ⟨by linarith [hs_B.2], by linarith [hs_B.1]⟩
            obtain ⟨k, v, hk2, hk26, hv, h_tsB⟩ := h_decomp (28 - s_B) ht
            have hs_B_eq : s_B = 28 - (k : ℝ) - v := by linarith
            have h_nv : -v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
            dsimp [f_W, g_B]
            have h1 : ((L₁.length + 3 : ℕ) : ℝ) + s_B =
                (((L₁.length + 31 - k : ℕ) : ℤ) : ℝ) + (-v) := by
              rw [hs_B_eq, Nat.cast_sub (by omega)]; push_cast; ring
            have h2 : (-1 * s_B) * (2 * Real.pi) / 28 =
                (((k : ℤ) : ℝ) + v) * (2 * Real.pi) / (B_u.length : ℝ) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
              rw [hLen_Bu, hs_B_eq]; push_cast; ring
            rw [hε₀_val, h1, show (N : ℝ) = (W₀.length : ℝ) from rfl,
              hCorner W₀ hW0_ne ((L₁.length + 31 - k : ℕ) : ℤ) (-v) h_nv,
              h2, hPer B_u (-1), hCorner B_u hBu_ne (k : ℤ) v hv]
            have hidx_W : (((L₁.length + 31 - k : ℕ) : ℤ) % (W₀.length : ℤ)).toNat = L₁.length + 31 - k := by
              change (((L₁.length + 31 - k : ℕ) : ℤ) % (N : ℤ)).toNat = _
              rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
            have hprev_W : (L₁.length + 31 - k + W₀.length - 1) % W₀.length = L₁.length + (31 - (k + 1)) := by
              change (L₁.length + 31 - k + N - 1) % N = _
              rw [show L₁.length + 31 - k + N - 1 = (L₁.length + (31 - (k + 1))) + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hnext_W : (L₁.length + 31 - k + 1) % W₀.length = L₁.length + (31 - (k - 1)) := by
              rw [show L₁.length + 31 - k + 1 = L₁.length + (31 - (k - 1)) by omega]
              exact Nat.mod_eq_of_lt (by change _ < N; omega)
            have hcurr_W : (L₁.length + 31 - k) % W₀.length = L₁.length + (31 - k) := by
              rw [show L₁.length + 31 - k = L₁.length + (31 - k) by omega]
              exact Nat.mod_eq_of_lt (by change _ < N; omega)
            have hidx_B : ((k : ℤ) % (B_u.length : ℤ)).toNat = k := by
              rw [hLen_Bu, Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast k
            have hprev_B : (k + B_u.length - 1) % B_u.length = k - 1 := by
              rw [hLen_Bu, show k + 28 - 1 = (k - 1) + 28 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hcurr_B : k % B_u.length = k := by rw [hLen_Bu]; exact Nat.mod_eq_of_lt (by omega)
            have hnext_B : (k + 1) % B_u.length = k + 1 := by rw [hLen_Bu]; exact Nat.mod_eq_of_lt (by omega)
            have h_cond_neg : ¬ ((0 : ℝ) ≤ -1) := by norm_num
            have hW_rev : ∀ j : ℕ, (_hj1 : 1 ≤ j) → (_hj27 : j ≤ 27) →
                W₀[L₁.length + (31 - j)]'(by change _ < N; omega) = B_u[j]'(by rw [hLen_Bu]; omega) := by
              intro j hj1 hj27
              rw [hW0_blk (31 - j) (by omega)]
              simp only [hBlk_eq, h_cond_neg, ↓reduceIte, List.getElem_reverse, hLen_posBlk]
              have h_sub : 35 - 1 - (31 - j) = 3 + j := by omega
              simpa [h_sub] using hPosBlk_mid j hj1 hj27
            simp only [hidx_W, hcurr_W, hprev_W, hnext_W, hidx_B, hcurr_B, hprev_B, hnext_B,
              hW_rev (k + 1) (by omega) (by omega), hW_rev k (by omega) (by omega),
              hW_rev (k - 1) (by omega) (by omega), hSA0_even v]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
              (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        ext y; constructor
        · rintro ⟨s₀, hs₀, rfl⟩
          let s_B := s₀ - ((L₁.length + 3 : ℕ) : ℝ)
          have hs_B : s_B ∈ Set.Icc (3 / 2 : ℝ) (53 / 2) := by
            dsimp [s_B, i₁, i₂] at hs₀ ⊢; push_cast at hs₀ ⊢
            exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
          refine ⟨s_B, hs_B, ?_⟩
          rw [← h_ptwise s_B hs_B]; congr 1; dsimp [s_B]; ring
        · rintro ⟨s_B, hs_B, rfl⟩
          refine ⟨((L₁.length + 3 : ℕ) : ℝ) + s_B, ?_, h_ptwise s_B hs_B⟩
          dsimp [i₁, i₂]; push_cast
          exact ⟨by linarith [hs_B.1], by linarith [hs_B.2]⟩
    · have hW_out : f_W '' Set.Icc ((i₂ : ℝ) - 3 / 2) ((i₂ : ℝ) - 5 / 63) =
          (fun c : ℝ => M_Bu + c • E₁_R) '' Set.Icc (3 / 2 : ℝ) (105 / 8) := by
        have := hBufExit W₀ i₂ M_Bu E₁_R (by dsimp [i₂]; omega) (by change i₂ + 1 < N; dsimp [i₂]; omega)
          (by simp only [show i₂ - 2 = L₁.length + 29 from rfl, hW0_blk 29 (by decide), hb29])
          (by simp only [show i₂ - 1 = L₁.length + 30 from rfl, hW0_blk 30 (by decide), hb30])
          (by simp only [show i₂ = L₁.length + 31 from rfl, hW0_blk 31 (by decide), hb31])
        rw [← hε₀_val] at this
        exact this
      rw [hW_out]
      have hgB_out : ∀ s_B ∈ Set.Icc (53 / 2 : ℝ) (28 - 6 / 35),
          g_B s_B = M_Bu + ((35 / 4) * (28 - s_B)) • E₁_R := by
        intro s_B hs_B
        let t_B := 28 - s_B
        have ht_B : t_B ∈ Set.Icc (6 / 35 : ℝ) (3 / 2) := ⟨by dsimp [t_B]; linarith [hs_B.2], by dsimp [t_B]; linarith [hs_B.1]⟩
        have hs_eps : (-ε_s * t_B) ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
          rcases hEps with rfl | rfl <;> exact ⟨by linarith [ht_B.1, ht_B.2], by linarith [ht_B.1, ht_B.2]⟩
        have h_sh : g_B s_B = smoothCornerRound B_u ε₀ ((-ε_s * t_B) * (2 * Real.pi) / 28) := by
          dsimp [g_B, t_B]; rw [hε₀_val]
          rcases hEps with rfl | rfl
          · have h1 := hPer B_u 1 ((-1 * (28 - s_B)) * (2 * Real.pi) / 28)
            rw [← h1]; congr 1; push_cast; ring
          · have h1 := hPer B_u (-1) ((-(-1 : ℝ) * (28 - s_B)) * (2 * Real.pi) / 28)
            rw [← h1]; congr 1; push_cast; ring
        rw [h_sh, hBu_col (-ε_s * t_B) hs_eps]
        dsimp [t_B, D_Bu, E₁_R]
        rcases hEps with rfl | rfl <;>
          (apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring))
      ext y; constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨28 - (4 / 35) * c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
        dsimp only
        rw [hgB_out _ ⟨by linarith [hc.2], by linarith [hc.1]⟩,
          show (35 / 4 : ℝ) * (28 - (28 - (4 / 35) * c)) = c by ring]
      · rintro ⟨s_B, hs_B, rfl⟩
        exact ⟨(35 / 4) * (28 - s_B), ⟨by linarith [hs_B.2], by linarith [hs_B.1]⟩, (hgB_out s_B hs_B).symm⟩
  clear hBu_col hPosBlk_mid hPosBlk_ends hBlk_eq hBu_get hBu0 hBu1 hBu2 hBu26 hBu27 hBu_headD
    hb3 hb4 hb5 hb29 hb30 hb31
  have hLen_Vrot : n_G = L₁.length + L₂.length + 5 := by
    dsimp [n_G, V_rot, riserRotVerts]; simp; omega
  have hnG_ge6 : 6 ≤ n_G := by omega
  have hVrot_ne : V_rot.length ≠ 0 := by change n_G ≠ 0; omega
  let V_tail : List R3 := (L₂ ++ L₁) ++ [p_ent, BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))]
  have hLen_Vtail : V_tail.length = L₂.length + L₁.length + 2 := by
    dsimp [V_tail]; simp; omega
  have hVrot_cons : V_rot = BraidClosure.mkR3 gx gy 0 :: BraidClosure.mkR3 gx gy (-ε_s * (80 / 1024 : ℝ)) :: p_ext :: V_tail := rfl
  have hVrot_0 : V_rot[0]'(by change 0 < n_G; omega) = BraidClosure.mkR3 gx gy 0 := by simp [hVrot_cons]
  have hVrot_1 : V_rot[1]'(by change 1 < n_G; omega) = BraidClosure.mkR3 gx gy (-ε_s * (80 / 1024 : ℝ)) := by simp [hVrot_cons]
  have hVrot_2 : V_rot[2]'(by change 2 < n_G; omega) = p_ext := by simp [hVrot_cons]
  have hVrot_shift3 : ∀ m : ℕ, (hm : m < L₂.length + L₁.length + 2) →
      V_rot[3 + m]'(by change 3 + m < n_G; omega) = V_tail[m]'(by rw [hLen_Vtail]; exact hm) := by
    intro m hm
    simp only [show 3 + m = m + 3 by omega, hVrot_cons, List.getElem_cons_succ]
  have hVrot_L2 : ∀ m : ℕ, (hm : m < L₂.length) →
      V_rot[3 + m]'(by change 3 + m < n_G; omega) = L₂[m]'hm := by
    intro m hm
    rw [hVrot_shift3 m (by omega)]
    dsimp [V_tail]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm]
  have hVrot_L1 : ∀ m : ℕ, (hm : m < L₁.length) →
      V_rot[3 + L₂.length + m]'(by change 3 + L₂.length + m < n_G; omega) = L₁[m]'hm := by
    intro m hm
    simp only [show 3 + L₂.length + m = 3 + (L₂.length + m) by omega, hVrot_shift3 (L₂.length + m) (by omega)]
    dsimp [V_tail]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    congr 1; omega
  have hVrot_m2 : V_rot[3 + L₂.length + L₁.length]'(by change 3 + L₂.length + L₁.length < n_G; omega) = p_ent := by
    simp only [show 3 + L₂.length + L₁.length = 3 + (L₂.length + L₁.length) by omega,
      hVrot_shift3 (L₂.length + L₁.length) (by omega)]
    dsimp [V_tail]
    rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
    change [p_ent, BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))][(L₂.length + L₁.length) - (L₂ ++ L₁).length]'(by simp) =
      [p_ent, BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))][0]'(by simp)
    congr 1; simp
  have hVrot_m1 : V_rot[4 + L₂.length + L₁.length]'(by change 4 + L₂.length + L₁.length < n_G; omega) =
      BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ)) := by
    simp only [show 4 + L₂.length + L₁.length = 3 + (L₂.length + L₁.length + 1) by omega,
      hVrot_shift3 (L₂.length + L₁.length + 1) (by omega)]
    dsimp [V_tail]
    rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
    change [p_ent, BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))][(L₂.length + L₁.length + 1) - (L₂ ++ L₁).length]'(by simp only [List.length_append, List.length_cons, List.length_nil]; omega) =
      [p_ent, BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))][1]'(by simp)
    congr 1; simp only [List.length_append]; omega
  have hW0_eq_Vrot : ∀ r : ℕ, 1 ≤ r → (hr : r < n_G) →
      W₀[(L₁.length + 32 + r) % N]'(Nat.mod_lt _ (by omega)) = V_rot[r]'hr := by
    intro r hr1 hr
    by_cases h1 : r = 1
    · subst h1
      have hmod : (L₁.length + 32 + 1) % N = L₁.length + 33 := by
        rw [show L₁.length + 32 + 1 = L₁.length + 33 by omega]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hW0_blk 33 (by decide), hb33, hVrot_1]
      dsimp [M_G0, E₁_L]
      apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
    · by_cases h2 : r = 2
      · subst h2
        have hmod : (L₁.length + 32 + 2) % N = L₁.length + 34 := by
          rw [show L₁.length + 32 + 2 = L₁.length + 34 by omega]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod, hW0_blk 34 (by decide), hb34, hVrot_2]
        dsimp [p_ext, riserExitPt, M_G0, E₁_L]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
      · by_cases hL2 : r < 3 + L₂.length
        · have hmod : (L₁.length + 32 + r) % N = L₁.length + 32 + r := Nat.mod_eq_of_lt (by omega)
          have hVr : V_rot[r]'hr = L₂[r - 3]'(by omega) := by
            simpa [show 3 + (r - 3) = r by omega] using hVrot_L2 (r - 3) (by omega)
          rw [hVr]
          simp only [hmod]
          dsimp [W₀]
          rw [List.getElem_append_right (by simp only [List.length_append, hLen_spliced]; omega)]
          simp only [List.length_append, hLen_spliced]
          congr 1; omega
        · by_cases hL1_case : r < 3 + L₂.length + L₁.length
          · have hmod : (L₁.length + 32 + r) % N = r - 3 - L₂.length := by
              rw [show L₁.length + 32 + r = (r - 3 - L₂.length) + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hVr : V_rot[r]'hr = L₁[r - 3 - L₂.length]'(by omega) := by
              simpa [show 3 + L₂.length + (r - 3 - L₂.length) = r by omega]
                using hVrot_L1 (r - 3 - L₂.length) (by omega)
            rw [hVr]
            simp only [hmod]
            dsimp [W₀]
            rw [List.getElem_append_left (by simp only [List.length_append, hLen_spliced]; omega),
              List.getElem_append_left (by omega)]
          · by_cases hm2 : r = 3 + L₂.length + L₁.length
            · subst hm2
              have hmod : (L₁.length + 32 + (3 + L₂.length + L₁.length)) % N = L₁.length + 0 := by
                rw [show L₁.length + 32 + (3 + L₂.length + L₁.length) = L₁.length + N by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rfl
              simp only [hmod, hW0_blk 0 (by decide), hb0, hVrot_m2]
              dsimp [p_ent, riserEntryPt, M_G0, E₁_L]
              apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
                (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
            · have hm1 : r = 4 + L₂.length + L₁.length := by omega
              subst hm1
              have hmod : (L₁.length + 32 + (4 + L₂.length + L₁.length)) % N = L₁.length + 1 := by
                rw [show L₁.length + 32 + (4 + L₂.length + L₁.length) = (L₁.length + 1) + N by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              simp only [hmod, hW0_blk 1 (by decide), hb1, hVrot_m1]
              dsimp [M_G0, E₁_L]
              apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
                (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
  let D_G := (35 / 4 : ℝ) • E₁_L
  have hVrot_col : ∀ s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2),
      smoothCornerRound V_rot ε₀ (s * (2 * Real.pi) / (n_G : ℝ)) = M_G0 + s • D_G := by
    have h5 : 5 ≤ V_rot.length := by change 5 ≤ n_G; omega
    intro s hs
    have := hCollinear5 V_rot h5 M_G0 D_G
      (by simp only [show V_rot.length - 2 = 3 + L₂.length + L₁.length by change n_G - 2 = _; omega, hVrot_m2]
          dsimp [p_ent, riserEntryPt, M_G0, D_G, E₁_L]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring))
      (by simp only [show V_rot.length - 1 = 4 + L₂.length + L₁.length by change n_G - 1 = _; omega, hVrot_m1]
          dsimp [M_G0, D_G, E₁_L]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring))
      hVrot_0
      (by simp only [hVrot_1]; dsimp [M_G0, D_G, E₁_L]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring))
      (by simp only [hVrot_2]; dsimp [p_ext, riserExitPt, M_G0, D_G, E₁_L]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring))
      s hs
    simpa [← hε₀_val] using this
  let g_G := fun s_G : ℝ => smoothCornerRound V_rot ε₀ (s_G * (2 * Real.pi) / (n_G : ℝ))
  have hConj6 : f_W '' Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) =
      smoothCornerRound V_rot ε₀ '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) := by
    have hnG_pos : (0 : ℝ) < (n_G : ℝ) := by exact_mod_cast (show 0 < n_G by omega)
    have hnG_ne : (n_G : ℝ) ≠ 0 := ne_of_gt hnG_pos
    have h_rhs_reparam :
        smoothCornerRound V_rot ε₀ '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) =
        g_G '' Set.Icc (6 / 35 : ℝ) ((n_G : ℝ) - 6 / 35) := by
      have h_32d1 : (n_G : ℝ) * ((3 / 2) * δ₁) / (2 * Real.pi) = 6 / 35 := by
        dsimp [δ₁]; field_simp [hnG_ne, h2pi_ne]; ring
      ext y; constructor
      · rintro ⟨θ, hθ, rfl⟩
        let s_G := (n_G : ℝ) * θ / (2 * Real.pi)
        refine ⟨s_G, ⟨?_, ?_⟩, ?_⟩
        · rw [← h_32d1]; dsimp [s_G]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.1 (le_of_lt hnG_pos)) (le_of_lt h2pi_pos)
        · have h_top : (n_G : ℝ) * (2 * Real.pi - (3 / 2) * δ₁) / (2 * Real.pi) = (n_G : ℝ) - 6 / 35 := by
            rw [mul_sub, sub_div, h_32d1]; field_simp [h2pi_ne]
          rw [← h_top]; dsimp [s_G]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.2 (le_of_lt hnG_pos)) (le_of_lt h2pi_pos)
        · dsimp [g_G, s_G]; congr 1; field_simp [hnG_ne, h2pi_ne]
      · rintro ⟨s_G, hs_G, rfl⟩
        let θ := s_G * (2 * Real.pi) / (n_G : ℝ)
        refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
        · dsimp [θ, δ₁]; rw [le_div_iff₀ hnG_pos]
          have : 3 / 2 * (8 * Real.pi / (35 * (n_G : ℝ))) * (n_G : ℝ) = (6 / 35) * (2 * Real.pi) := by
            field_simp [hnG_ne]; ring
          rw [this]; exact mul_le_mul_of_nonneg_right hs_G.1 (le_of_lt h2pi_pos)
        · dsimp [θ, δ₁]; rw [div_le_iff₀ hnG_pos]
          have : (2 * Real.pi - 3 / 2 * (8 * Real.pi / (35 * (n_G : ℝ)))) * (n_G : ℝ) =
              ((n_G : ℝ) - 6 / 35) * (2 * Real.pi) := by field_simp [hnG_ne]; ring
          rw [this]; exact mul_le_mul_of_nonneg_right hs_G.2 (le_of_lt h2pi_pos)
    rw [h_rhs_reparam]
    have hNi1_eq : (N : ℝ) + (i₁ : ℝ) = ((L₁.length + 32 : ℕ) : ℝ) + (n_G : ℝ) := by
      rw [hLen_W0, hLen_Vrot]; dsimp [i₁]; push_cast; ring
    have hi2_eq : (i₂ : ℝ) = ((L₁.length + 31 : ℕ) : ℝ) := rfl
    have hnG_r6 : (6 : ℝ) ≤ (n_G : ℝ) := by exact_mod_cast hnG_ge6
    have h_split_W : Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) =
        Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) + 5 / 2) ∪
        Set.Icc ((i₂ : ℝ) + 5 / 2) ((N : ℝ) + (i₁ : ℝ) - 3 / 2) ∪
        Set.Icc ((N : ℝ) + (i₁ : ℝ) - 3 / 2) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) := by
      have : (i₂ : ℝ) + 5 / 2 ≤ (N : ℝ) + (i₁ : ℝ) - 3 / 2 := by
        rw [hNi1_eq, hi2_eq]; push_cast; linarith
      rw [Set.Icc_union_Icc_eq_Icc (by linarith) this,
        Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    have h_split_G : Set.Icc (6 / 35 : ℝ) ((n_G : ℝ) - 6 / 35) =
        Set.Icc (6 / 35 : ℝ) (3 / 2) ∪
        Set.Icc (3 / 2 : ℝ) ((n_G : ℝ) - 3 / 2) ∪
        Set.Icc ((n_G : ℝ) - 3 / 2) ((n_G : ℝ) - 6 / 35) := by
      rw [Set.Icc_union_Icc_eq_Icc (by norm_num) (by linarith),
        Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    rw [h_split_W, h_split_G, Set.image_union, Set.image_union, Set.image_union, Set.image_union]
    congr 1
    · congr 1
      · have hW_in : f_W '' Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) + 5 / 2) =
            (fun c : ℝ => M_G0 + c • E₁_L) '' Set.Icc (3 / 2 : ℝ) (105 / 8) := by
          have := hBufEntry W₀ (i₂ + 1) M_G0 E₁_L (by dsimp [i₂]; omega) (by change (i₂ + 1) + 2 < N; dsimp [i₂]; omega)
            (by simp only [show i₂ + 1 = L₁.length + 32 from rfl, hW0_blk 32 (by decide), hb32])
            (by simp only [show i₂ + 1 + 1 = L₁.length + 33 from rfl, hW0_blk 33 (by decide), hb33])
            (by simp only [show i₂ + 1 + 2 = L₁.length + 34 from rfl, hW0_blk 34 (by decide), hb34])
          have h_Icc : Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) + 5 / 2) =
              Set.Icc (((i₂ + 1 : ℕ) : ℝ) + 5 / 63) (((i₂ + 1 : ℕ) : ℝ) + 3 / 2) := by
            rw [show (i₂ : ℝ) + 1 + 5 / 63 = ((i₂ + 1 : ℕ) : ℝ) + 5 / 63 by push_cast; ring,
              show (i₂ : ℝ) + 5 / 2 = ((i₂ + 1 : ℕ) : ℝ) + 3 / 2 by push_cast; ring]
          rw [← hε₀_val] at this
          rw [h_Icc]; exact this
        rw [hW_in]
        ext y; constructor
        · rintro ⟨c, hc, rfl⟩
          refine ⟨(4 / 35) * c, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
          dsimp [g_G]
          rw [hVrot_col _ ⟨by linarith [hc.1], by linarith [hc.2]⟩]
          dsimp [D_G]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        · rintro ⟨s_G, hs_G, rfl⟩
          refine ⟨(35 / 4) * s_G, ⟨by linarith [hs_G.1], by linarith [hs_G.2]⟩, ?_⟩
          dsimp [g_G]
          rw [hVrot_col s_G ⟨by linarith [hs_G.1], hs_G.2⟩]
          dsimp [D_G]
          apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
            (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      · have h_ptwise : ∀ s_G ∈ Set.Icc (3 / 2 : ℝ) ((n_G : ℝ) - 3 / 2),
            f_W (((L₁.length + 32 : ℕ) : ℝ) + s_G) = g_G s_G := by
          intro s_G hs_G
          have h_decomp : ∃ (k : ℕ) (u : ℝ), 2 ≤ k ∧ k ≤ n_G - 2 ∧
              u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ s_G = (k : ℝ) + u := by
            rcases lt_or_eq_of_le hs_G.2 with hs_lt | rfl
            · let kz : ℤ := Int.floor (s_G + 1 / 2)
              have hkz_lo : 2 ≤ kz := Int.le_floor.mpr (by norm_num; linarith [hs_G.1])
              have hkz_hi : kz ≤ (n_G : ℤ) - 2 := by
                have : kz < ((n_G - 1 : ℕ) : ℤ) := Int.floor_lt.mpr (by
                  rw [Nat.cast_sub (by omega)]; push_cast; linarith)
                omega
              set k := kz.toNat
              refine ⟨k, s_G - (k : ℝ), by omega, by omega, ?_, by ring⟩
              have hcast : (k : ℝ) = (kz : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
              constructor
              · have hle := Int.floor_le (s_G + 1 / 2)
                dsimp [kz] at hcast; linarith
              · have hlt := Int.lt_floor_add_one (s_G + 1 / 2)
                dsimp [kz] at hcast; linarith
            · refine ⟨n_G - 2, 1 / 2, by omega, le_rfl, ⟨by norm_num, le_rfl⟩, ?_⟩
              rw [Nat.cast_sub (by omega)]; push_cast; ring
          obtain ⟨k, u, hk2, hknG, hu, rfl⟩ := h_decomp
          dsimp [f_W, g_G]
          have h1 : ((L₁.length + 32 : ℕ) : ℝ) + ((k : ℝ) + u) =
              (((L₁.length + 32 + k : ℕ) : ℤ) : ℝ) + u := by push_cast; ring
          have h2 : (k : ℝ) + u = ((k : ℤ) : ℝ) + u := by simp
          rw [hε₀_val, h1, show (N : ℝ) = (W₀.length : ℝ) from rfl,
            hCorner W₀ hW0_ne ((L₁.length + 32 + k : ℕ) : ℤ) u hu,
            h2, show (n_G : ℝ) = (V_rot.length : ℝ) from rfl,
            hCorner V_rot hVrot_ne (k : ℤ) u hu]
          set mW : ℕ := L₁.length + 32 + k
          have hidx_W : ((mW : ℤ) % (W₀.length : ℤ)).toNat = mW % N := by
            change ((mW : ℤ) % (N : ℤ)).toNat = mW % N
            rw [← Int.natCast_emod, Int.toNat_natCast]
          have hcurr_W : (mW % N) % W₀.length = (L₁.length + 32 + k) % N :=
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
          have hnext_W : (mW % N + 1) % W₀.length = (L₁.length + 32 + (k + 1)) % N := by
            change (mW % N + 1) % N = _
            rw [Nat.mod_add_mod, show mW + 1 = L₁.length + 32 + (k + 1) by dsimp [mW]; omega]
          have hprev_W : (mW % N + W₀.length - 1) % W₀.length = (L₁.length + 32 + (k - 1)) % N := by
            change (mW % N + N - 1) % N = _
            have hmW_eq : mW = (L₁.length + 32 + (k - 1)) + 1 := by dsimp [mW]; omega
            set a := L₁.length + 32 + (k - 1)
            have ha_lt := Nat.mod_lt a (show 0 < N by omega)
            rw [hmW_eq]
            by_cases ha1 : a % N + 1 < N
            · have h_m : (a + 1) % N = a % N + 1 := by
                rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt ha1]
              rw [h_m, show a % N + 1 + N - 1 = a % N + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
            · have ha_eq : a % N + 1 = N := by omega
              have h_m : (a + 1) % N = 0 := by rw [← Nat.mod_add_mod, ha_eq, Nat.mod_self]
              rw [h_m, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          have hidx_G : ((k : ℤ) % (V_rot.length : ℤ)).toNat = k := by
            change ((k : ℤ) % (n_G : ℤ)).toNat = k
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast k
          have hprev_G : (k + V_rot.length - 1) % V_rot.length = k - 1 := by
            change (k + n_G - 1) % n_G = k - 1
            rw [show k + n_G - 1 = (k - 1) + n_G by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hcurr_G : k % V_rot.length = k := Nat.mod_eq_of_lt (by change k < n_G; omega)
          have hnext_G : (k + 1) % V_rot.length = k + 1 := Nat.mod_eq_of_lt (by change k + 1 < n_G; omega)
          simp only [hidx_W, hcurr_W, hprev_W, hnext_W, hidx_G, hcurr_G, hprev_G, hnext_G,
            hW0_eq_Vrot (k - 1) (by omega) (by omega),
            hW0_eq_Vrot k (by omega) (by omega),
            hW0_eq_Vrot (k + 1) (by omega) (by omega)]
        ext y; constructor
        · rintro ⟨s₀, hs₀, rfl⟩
          let s_G := s₀ - ((L₁.length + 32 : ℕ) : ℝ)
          have hs_G : s_G ∈ Set.Icc (3 / 2 : ℝ) ((n_G : ℝ) - 3 / 2) := by
            dsimp [s_G]
            constructor
            · rw [hi2_eq] at hs₀; push_cast at hs₀ ⊢; linarith [hs₀.1]
            · rw [hNi1_eq] at hs₀; linarith [hs₀.2]
          refine ⟨s_G, hs_G, ?_⟩
          rw [← h_ptwise s_G hs_G]; congr 1; dsimp [s_G]; ring
        · rintro ⟨s_G, hs_G, rfl⟩
          refine ⟨((L₁.length + 32 : ℕ) : ℝ) + s_G, ⟨?_, ?_⟩, h_ptwise s_G hs_G⟩
          · rw [hi2_eq]; push_cast; linarith [hs_G.1]
          · rw [hNi1_eq]; linarith [hs_G.2]
    · have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hW0_ne
      have hW_shift : f_W '' Set.Icc ((N : ℝ) + (i₁ : ℝ) - 3 / 2) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) =
          f_W '' Set.Icc ((i₁ : ℝ) - 3 / 2) ((i₁ : ℝ) - 5 / 63) := by
        have h_per_N : ∀ s : ℝ, f_W (s + (N : ℝ)) = f_W s := by
          intro s; dsimp [f_W]; rw [hε₀_val]
          have : (s + (N : ℝ)) * (2 * Real.pi) / (N : ℝ) =
              s * (2 * Real.pi) / (N : ℝ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; field_simp [hN_ne]
          rw [this]; exact hPer W₀ 1 _
        ext y; constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨s - (N : ℝ), ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          simpa using (h_per_N (s - (N : ℝ))).symm
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s + (N : ℝ), ⟨by linarith [hs.1], by linarith [hs.2]⟩, h_per_N s⟩
      have hW_out : f_W '' Set.Icc ((i₁ : ℝ) - 3 / 2) ((i₁ : ℝ) - 5 / 63) =
          (fun c : ℝ => M_G0 + c • (-E₁_L)) '' Set.Icc (3 / 2 : ℝ) (105 / 8) := by
        have := hBufExit W₀ i₁ M_G0 (-E₁_L) (by dsimp [i₁]; omega) (by change i₁ + 1 < N; dsimp [i₁]; omega)
          (by simp only [show i₁ - 2 = L₁.length + 0 from rfl, hW0_blk 0 (by decide), hb0]
              apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by simp only [show i₁ - 1 = L₁.length + 1 from rfl, hW0_blk 1 (by decide), hb1]
              apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
          (by simp only [show i₁ = L₁.length + 2 from rfl, hW0_blk 2 (by decide), hb2]
              apply hExt3; refine ⟨?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring))
        rw [← hε₀_val] at this
        exact this
      rw [hW_shift, hW_out]
      have hgG_out : ∀ s_G ∈ Set.Icc ((n_G : ℝ) - 3 / 2) ((n_G : ℝ) - 6 / 35),
          g_G s_G = M_G0 + ((35 / 4) * ((n_G : ℝ) - s_G)) • (-E₁_L) := by
        intro s_G hs_G
        dsimp [g_G]
        have h_sh : s_G * (2 * Real.pi) / (n_G : ℝ) =
            (s_G - (n_G : ℝ)) * (2 * Real.pi) / (n_G : ℝ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp [hnG_ne]; ring
        rw [hε₀_val, h_sh, hPer V_rot 1, ← hε₀_val,
          hVrot_col (s_G - (n_G : ℝ)) ⟨by linarith [hs_G.1], by linarith [hs_G.2]⟩]
        dsimp [D_G]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      ext y; constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨(n_G : ℝ) - (4 / 35) * c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
        dsimp only
        rw [hgG_out _ ⟨by linarith [hc.2], by linarith [hc.1]⟩,
          show (35 / 4 : ℝ) * ((n_G : ℝ) - ((n_G : ℝ) - (4 / 35) * c)) = c by ring]
      · rintro ⟨s_G, hs_G, rfl⟩
        exact ⟨(35 / 4) * ((n_G : ℝ) - s_G), ⟨by linarith [hs_G.2], by linarith [hs_G.1]⟩,
          (hgG_out s_G hs_G).symm⟩
  clear hb0 hb1 hb2 hb32 hb33 hb34 hW0_eq_Vrot hW0_blk hBufEntry hBufExit
  have hS5 : ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁),
      let y := smoothCornerRound V_rot ε₀ θ
      y ∉ eqRibbonThickBox gx gy ∨ (9 / 1024 : ℝ) < |y 2| := by
    let n_init := V_init.length
    have hn_init_eq : n_init = L₁.length + 2 + L₂.length := by dsimp [n_init, V_init]; simp; omega
    have hnG_init : n_G = n_init + 3 := by omega
    have hVinit_L1 : ∀ m : ℕ, (hm : m < L₁.length) →
        V_init[m]'(by change m < n_init; omega) = L₁[m]'hm := by
      intro m hm; dsimp [V_init]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm]
    have hVinit_ent : V_init[L₁.length]'(by change L₁.length < n_init; omega) = p_ent := by
      dsimp [V_init]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
        List.getElem_append_right (by omega)]
      change [p_ent, p_ext][L₁.length - L₁.length]'(by simp) = [p_ent, p_ext][0]'(by simp)
      congr 1; omega
    have hVinit_ext : V_init[L₁.length + 1]'(by change L₁.length + 1 < n_init; omega) = p_ext := by
      dsimp [V_init]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
        List.getElem_append_right (by omega)]
      change [p_ent, p_ext][L₁.length + 1 - L₁.length]'(by simp) = [p_ent, p_ext][1]'(by simp)
      congr 1; omega
    have hVinit_L2 : ∀ m : ℕ, (hm : m < L₂.length) →
        V_init[L₁.length + 2 + m]'(by change L₁.length + 2 + m < n_init; omega) = L₂[m]'hm := by
      intro m hm; dsimp [V_init]
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hVrot_init : ∀ j : ℕ, (hj : j < n_init) →
        V_rot[2 + j]'(by change 2 + j < n_G; omega) =
          V_init[(L₁.length + 1 + j) % n_init]'(Nat.mod_lt _ (by omega)) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have hmod : (L₁.length + 1 + 0) % n_init = L₁.length + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [Nat.add_zero, hmod, hVrot_2, hVinit_ext]
      · by_cases hjL2 : j ≤ L₂.length
        · have hmod : (L₁.length + 1 + j) % n_init = L₁.length + 2 + (j - 1) := by
            rw [show L₁.length + 1 + j = L₁.length + 2 + (j - 1) by omega]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [show 2 + j = 3 + (j - 1) by omega, hVrot_L2 (j - 1) (by omega),
            hmod, hVinit_L2 (j - 1) (by omega)]
        · by_cases hjL1 : j ≤ L₂.length + L₁.length
          · have hmod : (L₁.length + 1 + j) % n_init = j - 1 - L₂.length := by
              rw [show L₁.length + 1 + j = (j - 1 - L₂.length) + n_init by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [show 2 + j = 3 + L₂.length + (j - 1 - L₂.length) by omega,
              hVrot_L1 (j - 1 - L₂.length) (by omega),
              hmod, hVinit_L1 (j - 1 - L₂.length) (by omega)]
          · have hj_last : j = L₂.length + L₁.length + 1 := by omega
            subst hj_last
            have hmod : (L₁.length + 1 + (L₂.length + L₁.length + 1)) % n_init = L₁.length := by
              rw [show L₁.length + 1 + (L₂.length + L₁.length + 1) = L₁.length + n_init by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [show 2 + (L₂.length + L₁.length + 1) = 3 + L₂.length + L₁.length by omega,
              hVrot_m2, hmod, hVinit_ent]
    have hPl_plus : ∀ i : Fin n_init,
        plCurve V_init ((i.val : ℝ) + ε₀) =
          V_init[i.val]'i.isLt + ε₀ • (V_init[(i.val + 1) % n_init]'(Nat.mod_lt _ (by omega)) - V_init[i.val]'i.isLt) := by
      intro i
      have hV_ne : V_init.length ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n_init : ℝ) := by exact_mod_cast (show 0 < n_init by omega)
      unfold plCurve
      simp only [hV_ne, ↓reduceDIte]
      have hi_lt_r : (i.val : ℝ) + 1 ≤ (n_init : ℝ) := by exact_mod_cast i.isLt
      have hfl0 : Int.floor (((i.val : ℝ) + ε₀) / (V_init.length : ℝ)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by rw [Int.cast_zero]; dsimp [ε₀]; positivity,
          by change _ / (n_init : ℝ) < _; rw [div_lt_iff₀ hn_pos]; push_cast; dsimp [ε₀]; linarith⟩
      have hfl_s : Int.floor ((i.val : ℝ) + ε₀) = (i.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; dsimp [ε₀]; linarith, by push_cast; dsimp [ε₀]; linarith⟩
      dsimp [n_init]
      simp only [hfl0, Int.cast_zero, mul_zero, sub_zero, hfl_s, Int.toNat_natCast,
        Nat.mod_eq_of_lt (show i.val < V_init.length from i.isLt),
        show (i.val : ℝ) + ε₀ - (i.val : ℝ) = ε₀ by ring]
      apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hPl_minus : ∀ i : Fin n_init,
        plCurve V_init ((i.val : ℝ) - ε₀) =
          V_init[i.val]'i.isLt - ε₀ • (V_init[i.val]'i.isLt - V_init[(i.val + n_init - 1) % n_init]'(Nat.mod_lt _ (by omega))) := by
      intro i
      have hV_ne : V_init.length ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n_init : ℝ) := by exact_mod_cast (show 0 < n_init by omega)
      have hn_ge3_r : (3 : ℝ) ≤ (n_init : ℝ) := by exact_mod_cast hLen_init3
      unfold plCurve
      simp only [hV_ne, ↓reduceDIte]
      by_cases hi0 : i.val = 0
      · simp only [hi0, Nat.cast_zero, zero_sub, zero_add]
        have hfl_m1 : Int.floor (-ε₀ / (V_init.length : ℝ)) = -1 :=
          Int.floor_eq_iff.mpr ⟨by change _ ≤ -ε₀ / (n_init : ℝ); rw [le_div_iff₀ hn_pos]; push_cast; dsimp [ε₀]; linarith,
            by change -ε₀ / (n_init : ℝ) < _; rw [div_lt_iff₀ hn_pos]; push_cast; dsimp [ε₀]; linarith⟩
        have hs_eq : -ε₀ - (V_init.length : ℝ) * ((-1 : ℤ) : ℝ) = (n_init : ℝ) - ε₀ := by
          change -ε₀ - (n_init : ℝ) * _ = _; push_cast; ring
        have hfl_s : Int.floor ((n_init : ℝ) - ε₀) = ((n_init - 1 : ℕ) : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by rw [Nat.cast_sub (by omega)]; push_cast; dsimp [ε₀]; linarith,
            by rw [Nat.cast_sub (by omega)]; push_cast; dsimp [ε₀]; linarith⟩
        dsimp [n_init] at hfl_s hs_eq ⊢
        simp only [hfl_m1, hs_eq, hfl_s, Int.toNat_natCast,
          Nat.mod_eq_of_lt (show V_init.length - 1 < V_init.length by omega),
          show (V_init.length - 1 + 1) % V_init.length = 0 by rw [show V_init.length - 1 + 1 = V_init.length by omega, Nat.mod_self]]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      · have hi1 : 1 ≤ i.val := by omega
        have hi_lt_r : (i.val : ℝ) + 1 ≤ (n_init : ℝ) := by exact_mod_cast i.isLt
        have hi_ge1_r : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi1
        have hfl0 : Int.floor (((i.val : ℝ) - ε₀) / (V_init.length : ℝ)) = 0 :=
          Int.floor_eq_iff.mpr ⟨by change _ ≤ _ / (n_init : ℝ); rw [le_div_iff₀ hn_pos]; dsimp [ε₀]; linarith,
            by change _ / (n_init : ℝ) < _; rw [div_lt_iff₀ hn_pos]; dsimp [ε₀]; linarith⟩
        have hfl_s : Int.floor ((i.val : ℝ) - ε₀) = ((i.val - 1 : ℕ) : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by rw [Nat.cast_sub hi1]; push_cast; dsimp [ε₀]; linarith,
            by rw [Nat.cast_sub hi1]; push_cast; dsimp [ε₀]; linarith⟩
        have hprev_mod : (i.val + n_init - 1) % n_init = i.val - 1 := by
          rw [show i.val + n_init - 1 = (i.val - 1) + n_init by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hfl0, Int.cast_zero, mul_zero, sub_zero, hfl_s, Int.toNat_natCast,
          Nat.mod_eq_of_lt (show i.val - 1 < V_init.length by omega),
          show (i.val - 1 + 1) % V_init.length = i.val by rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt],
          hprev_mod]
        rw [Nat.cast_sub hi1, Nat.cast_one]
        apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    intro θ hθ y
    have hnG_pos : (0 : ℝ) < (n_G : ℝ) := by exact_mod_cast (show 0 < n_G by omega)
    have hnG_ne : (n_G : ℝ) ≠ 0 := ne_of_gt hnG_pos
    have h_abs_eps : |ε_s| = 1 := by rcases hEps with rfl | rfl <;> norm_num
    set s_G : ℝ := (n_G : ℝ) * θ / (2 * Real.pi)
    have hθ_eq : θ = s_G * (2 * Real.pi) / (n_G : ℝ) := by dsimp [s_G]; field_simp [hnG_ne, h2pi_ne]
    have h_32d1 : (n_G : ℝ) * ((3 / 2) * δ₁) / (2 * Real.pi) = 6 / 35 := by
      dsimp [δ₁]; field_simp [hnG_ne, h2pi_ne]; ring
    have hsG_lo : 6 / 35 ≤ s_G := by
      rw [← h_32d1]; dsimp [s_G]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.1 (le_of_lt hnG_pos)) (le_of_lt h2pi_pos)
    have hsG_hi : s_G ≤ (n_G : ℝ) - 6 / 35 := by
      have h_top : (n_G : ℝ) * (2 * Real.pi - (3 / 2) * δ₁) / (2 * Real.pi) = (n_G : ℝ) - 6 / 35 := by
        rw [mul_sub, sub_div, h_32d1]; field_simp [h2pi_ne]
      rw [← h_top]; dsimp [s_G]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.2 (le_of_lt hnG_pos)) (le_of_lt h2pi_pos)
    by_cases hc1 : s_G < 3 / 2
    · right
      have hy_eq : y = M_G0 + s_G • D_G := by
        dsimp [y]; rw [hθ_eq]; exact hVrot_col s_G ⟨by linarith, le_of_lt hc1⟩
      have hy2 : |y 2| = s_G * (80 / 1024) := by
        rw [hy_eq]; dsimp [M_G0, D_G, E₁_L]
        simp only [hMk2]
        rw [show 0 + s_G * (35 / 4 * -(ε_s / 112)) = -ε_s * (s_G * (80 / 1024)) by ring,
          abs_mul, abs_neg, h_abs_eps, one_mul, abs_of_nonneg (by positivity)]
      rw [hy2]; linarith
    · by_cases hc2 : (n_G : ℝ) - 3 / 2 ≤ s_G
      · right
        have hy_eq : y = M_G0 + (s_G - (n_G : ℝ)) • D_G := by
          dsimp [y]; rw [hθ_eq, hε₀_val]
          have h_sh : s_G * (2 * Real.pi) / (n_G : ℝ) =
              (s_G - (n_G : ℝ)) * (2 * Real.pi) / (n_G : ℝ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; field_simp [hnG_ne]; ring
          rw [h_sh, hPer V_rot 1, ← hε₀_val]
          exact hVrot_col (s_G - (n_G : ℝ)) ⟨by linarith, by linarith⟩
        have hy2 : |y 2| = ((n_G : ℝ) - s_G) * (80 / 1024) := by
          rw [hy_eq]; dsimp [M_G0, D_G, E₁_L]
          simp only [hMk2]
          rw [show 0 + (s_G - (n_G : ℝ)) * (35 / 4 * -(ε_s / 112)) = ε_s * (((n_G : ℝ) - s_G) * (80 / 1024)) by ring,
            abs_mul, h_abs_eps, one_mul, abs_of_nonneg (by linarith)]
        rw [hy2]; linarith
      · have hc1' : 3 / 2 ≤ s_G := not_lt.mp hc1
        have hc2' : s_G < (n_G : ℝ) - 3 / 2 := not_le.mp hc2
        let kz : ℤ := Int.floor (s_G + 1 / 2)
        have hkz_lo : 2 ≤ kz := Int.le_floor.mpr (by norm_num; linarith)
        have hkz_hi : kz ≤ (n_G : ℤ) - 2 := by
          have : kz < ((n_G - 1 : ℕ) : ℤ) := Int.floor_lt.mpr (by
            rw [Nat.cast_sub (by omega)]; push_cast; linarith)
          omega
        set j : ℕ := kz.toNat - 2
        have hj_lt : j < n_init := by omega
        have hkz_eq : kz = ((2 + j : ℕ) : ℤ) := by omega
        let u : ℝ := s_G - (kz : ℝ)
        have hu_lo : -(1 / 2 : ℝ) ≤ u := by
          have hle := Int.floor_le (s_G + 1 / 2)
          dsimp [u, kz]; linarith
        have hu_hi : u ≤ 1 / 2 := by
          have hlt := Int.lt_floor_add_one (s_G + 1 / 2)
          dsimp [u, kz]; linarith
        have hy_corner : y =
            let v_prev := V_rot[1 + j]'(by change 1 + j < n_G; omega)
            let v_curr := V_rot[2 + j]'(by change 2 + j < n_G; omega)
            let v_next := V_rot[3 + j]'(by change 3 + j < n_G; omega)
            let d_in := v_curr - v_prev
            let d_out := v_next - v_curr
            v_curr + (u / 2) • (d_in + d_out) + (smoothAbs ε₀ u / 2) • (d_out - d_in) := by
          dsimp only [y]
          have hC := hCorner V_rot hVrot_ne kz u ⟨by linarith, hu_hi⟩
          have h_lhs : smoothCornerRound V_rot ε₀ θ =
              smoothCornerRound V_rot (1 / 65536) (((kz : ℝ) + u) * (2 * Real.pi) / (V_rot.length : ℝ)) := by
            rw [hε₀_val]; congr 1
            rw [hθ_eq, show s_G = (kz : ℝ) + u by dsimp [u]; ring]
          have hidx_G : (kz % (V_rot.length : ℤ)).toNat = 2 + j := by
            change (kz % (n_G : ℤ)).toNat = 2 + j
            rw [hkz_eq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
          have hprev_G : (2 + j + V_rot.length - 1) % V_rot.length = 1 + j := by
            change (2 + j + n_G - 1) % n_G = 1 + j
            rw [show 2 + j + n_G - 1 = (1 + j) + n_G by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hcurr_G : (2 + j) % V_rot.length = 2 + j := Nat.mod_eq_of_lt (by change 2 + j < n_G; omega)
          have hnext_G : (2 + j + 1) % V_rot.length = 3 + j := by
            rw [show 2 + j + 1 = 3 + j by omega]; exact Nat.mod_eq_of_lt (by change 3 + j < n_G; omega)
          rw [h_lhs, hC, ← hε₀_val]
          simp only [hidx_G, hcurr_G, hprev_G, hnext_G]
        have h_idx_ne_L1 : ∀ m : ℕ, 1 ≤ m → m < n_init → (L₁.length + m) % n_init ≠ L₁.length := by
          intro m hm1 hmn
          by_cases hlt : L₁.length + m < n_init
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show L₁.length + m = (L₁.length + m - n_init) + n_init by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hu_neg : u ≤ -ε₀
        · have hy_seg : y = (-u) • V_rot[1 + j]'(by change 1 + j < n_G; omega) +
              (1 + u) • V_rot[2 + j]'(by change 2 + j < n_G; omega) := by
            dsimp [ε₀] at hu_neg
            rw [hy_corner, hε₀_val, hSA0_neg u hu_neg]
            apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
              (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          by_cases hj0 : j = 0
          · right
            have hv1 : V_rot[1 + j]'(by change 1 + j < n_G; omega) = BraidClosure.mkR3 gx gy (-ε_s * (80 / 1024)) := by
              simpa [hj0] using hVrot_1
            have hv2 : V_rot[2 + j]'(by change 2 + j < n_G; omega) = BraidClosure.mkR3 gx gy (-ε_s * (160 / 1024)) := by
              simpa [hj0, p_ext, riserExitPt] using hVrot_2
            have hy2 : |y 2| = (160 + 80 * u) / 1024 := by
              rw [hy_seg, hv1, hv2]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
              rw [show -u * (-ε_s * (80 / 1024)) + (1 + u) * (-ε_s * (160 / 1024)) =
                  -ε_s * ((160 + 80 * u) / 1024) by ring,
                abs_mul, abs_neg, h_abs_eps, one_mul, abs_of_nonneg (by linarith)]
            rw [hy2]; linarith
          · left
            let i_prev := (L₁.length + j) % n_init
            have hip_ne : i_prev ≠ L₁.length := h_idx_ne_L1 j (by omega) hj_lt
            have hv1 : V_rot[1 + j]'(by change 1 + j < n_G; omega) = V_init[i_prev]'(Nat.mod_lt _ (by omega)) := by
              simpa [show 1 + j = 2 + (j - 1) by omega, show L₁.length + 1 + (j - 1) = L₁.length + j by omega]
                using hVrot_init (j - 1) (by omega)
            have hv2 : V_rot[2 + j]'(by change 2 + j < n_G; omega) =
                V_init[(i_prev + 1) % n_init]'(Nat.mod_lt _ (by omega)) := by
              rw [hVrot_init j hj_lt]; congr 1
              dsimp [i_prev]; rw [Nat.mod_add_mod, show L₁.length + j + 1 = L₁.length + 1 + j by omega]
            have hy_mem : y ∈ segment ℝ (V_init[i_prev]'(Nat.mod_lt _ (by omega)))
                (V_init[(i_prev + 1) % n_init]'(Nat.mod_lt _ (by omega))) := by
              dsimp [ε₀] at hu_neg
              rw [hy_seg, hv1, hv2]
              exact convex_segment _ _ (left_mem_segment _ _ _) (right_mem_segment _ _ _)
                (by linarith) (by linarith) (by ring)
            exact Set.disjoint_left.mp (hSlot_seg ⟨i_prev, Nat.mod_lt _ (by omega)⟩ hip_ne) hy_mem
        · by_cases hu_pos : ε₀ ≤ u
          · have hy_seg : y = (1 - u) • V_rot[2 + j]'(by change 2 + j < n_G; omega) +
                u • V_rot[3 + j]'(by change 3 + j < n_G; omega) := by
              dsimp [ε₀] at hu_pos
              rw [hy_corner, hε₀_val, hSA0_pos u hu_pos]
              apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
                (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
            by_cases hj_end : j = n_init - 1
            · right
              have hv2 : V_rot[2 + j]'(by change 2 + j < n_G; omega) = BraidClosure.mkR3 gx gy (ε_s * (160 / 1024)) := by
                simpa [show 2 + j = 3 + L₂.length + L₁.length by omega, p_ent, riserEntryPt] using hVrot_m2
              have hv3 : V_rot[3 + j]'(by change 3 + j < n_G; omega) = BraidClosure.mkR3 gx gy (ε_s * (80 / 1024)) := by
                simpa [show 3 + j = 4 + L₂.length + L₁.length by omega] using hVrot_m1
              have hy2 : |y 2| = (160 - 80 * u) / 1024 := by
                rw [hy_seg, hv2, hv3]
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
                rw [show (1 - u) * (ε_s * (160 / 1024)) + u * (ε_s * (80 / 1024)) =
                    ε_s * ((160 - 80 * u) / 1024) by ring,
                  abs_mul, h_abs_eps, one_mul, abs_of_nonneg (by linarith)]
              rw [hy2]; linarith
            · left
              let i_curr := (L₁.length + 1 + j) % n_init
              have hic_ne : i_curr ≠ L₁.length := by
                dsimp [i_curr]
                rw [show L₁.length + 1 + j = L₁.length + (1 + j) by omega]
                exact h_idx_ne_L1 (1 + j) (by omega) (by omega)
              have hv2 := hVrot_init j hj_lt
              have hv3 : V_rot[3 + j]'(by change 3 + j < n_G; omega) =
                  V_init[(i_curr + 1) % n_init]'(Nat.mod_lt _ (by omega)) := by
                simpa [show 3 + j = 2 + (j + 1) by omega, i_curr, Nat.mod_add_mod,
                  show L₁.length + 1 + j + 1 = L₁.length + 1 + (j + 1) by omega]
                  using hVrot_init (j + 1) (by omega)
              have hy_mem : y ∈ segment ℝ (V_init[i_curr]'(Nat.mod_lt _ (by omega)))
                  (V_init[(i_curr + 1) % n_init]'(Nat.mod_lt _ (by omega))) := by
                dsimp [ε₀] at hu_pos
                rw [hy_seg, hv2, hv3]
                exact convex_segment _ _ (left_mem_segment _ _ _) (right_mem_segment _ _ _)
                  (by linarith) (by linarith) (by ring)
              exact Set.disjoint_left.mp (hSlot_seg ⟨i_curr, Nat.mod_lt _ (by omega)⟩ hic_ne) hy_mem
          · left
            have hu_neg' : -(1 / 65536 : ℝ) < u := by dsimp [ε₀] at hu_neg; linarith
            have hu_pos' : u < (1 / 65536 : ℝ) := by dsimp [ε₀] at hu_pos; linarith
            have hu_abs : |u| ≤ 1 / 65536 := abs_le.mpr ⟨le_of_lt hu_neg', le_of_lt hu_pos'⟩
            obtain ⟨ha_lo, ha_hi⟩ := hSA0_mid u hu_abs
            rw [← hε₀_val] at ha_lo ha_hi
            set a := smoothAbs ε₀ u
            let i_curr : Fin n_init := ⟨(L₁.length + 1 + j) % n_init, Nat.mod_lt _ (by omega)⟩
            let Tri := cornerTri V_init ε₀ i_curr
            have hTri_conv : Convex ℝ Tri := convex_convexHull ℝ _
            let P_in := plCurve V_init ((i_curr.val : ℝ) - ε₀)
            let P_0 := V_init[i_curr.val]'i_curr.isLt
            let P_out := plCurve V_init ((i_curr.val : ℝ) + ε₀)
            have hP_in_mem : P_in ∈ Tri := subset_convexHull ℝ _ (by simp [P_in])
            have hP_0_mem : P_0 ∈ Tri := subset_convexHull ℝ _ (by simp [P_0])
            have hP_out_mem : P_out ∈ Tri := subset_convexHull ℝ _ (by simp [P_out])
            let v_prev := V_rot[1 + j]'(by change 1 + j < n_G; omega)
            let v_curr := V_rot[2 + j]'(by change 2 + j < n_G; omega)
            let v_next := V_rot[3 + j]'(by change 3 + j < n_G; omega)
            have hv_curr_eq : v_curr = P_0 := hVrot_init j hj_lt
            have hQ1_mem : v_curr - ε₀ • (v_curr - v_prev) ∈ Tri := by
              by_cases hj0 : j = 0
              · have hic_val : i_curr.val = L₁.length + 1 := by
                  dsimp [i_curr]; rw [hj0, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
                have hprev_init : (i_curr.val + n_init - 1) % n_init = L₁.length := by
                  rw [hic_val, show L₁.length + 1 + n_init - 1 = L₁.length + n_init by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hv_p : v_prev = BraidClosure.mkR3 gx gy (-ε_s * (80 / 1024)) := by
                  dsimp [v_prev]; simpa [hj0] using hVrot_1
                have hv_c : V_init[i_curr.val]'i_curr.isLt = p_ext := by
                  simp only [hic_val, hVinit_ext]
                have hv_ent : V_init[(i_curr.val + n_init - 1) % n_init]'(Nat.mod_lt _ (by omega)) = p_ent := by
                  simp only [hprev_init, hVinit_ent]
                have h_comb : v_curr - ε₀ • (v_curr - v_prev) = (3 / 4 : ℝ) • P_0 + (1 / 4 : ℝ) • P_in := by
                  dsimp [P_in, P_0] at hv_curr_eq ⊢
                  rw [hPl_minus i_curr, hv_curr_eq, hv_p, hv_c, hv_ent]
                  dsimp [p_ext, p_ent, riserExitPt, riserEntryPt]
                  apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
                    (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
                rw [h_comb]
                exact hTri_conv hP_0_mem hP_in_mem (by norm_num) (by norm_num) (by norm_num)
              · have hprev_init : (i_curr.val + n_init - 1) % n_init = (L₁.length + j) % n_init := by
                  let m0 := L₁.length + j
                  have hm0_lt := Nat.mod_lt m0 (show 0 < n_init by omega)
                  have hic_eq : i_curr.val = (m0 + 1) % n_init := by
                    dsimp [i_curr, m0]; congr 1; omega
                  rw [hic_eq]
                  by_cases hm1 : m0 % n_init + 1 < n_init
                  · have h_m : (m0 + 1) % n_init = m0 % n_init + 1 := by
                      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hm1]
                    rw [h_m, show m0 % n_init + 1 + n_init - 1 = m0 % n_init + n_init by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hm0_lt]
                  · have hm_eq : m0 % n_init + 1 = n_init := by omega
                    have h_m : (m0 + 1) % n_init = 0 := by rw [← Nat.mod_add_mod, hm_eq, Nat.mod_self]
                    rw [h_m, zero_add, Nat.mod_eq_of_lt (by omega)]; dsimp [m0] at hm_eq; omega
                have hv_p : v_prev = V_init[(i_curr.val + n_init - 1) % n_init]'(Nat.mod_lt _ (by omega)) := by
                  simp only [hprev_init]
                  simpa [v_prev, show 1 + j = 2 + (j - 1) by omega, show L₁.length + 1 + (j - 1) = L₁.length + j by omega]
                    using hVrot_init (j - 1) (by omega)
                have h_eq : v_curr - ε₀ • (v_curr - v_prev) = P_in := by
                  dsimp [P_in]; rw [hPl_minus i_curr, hv_curr_eq, hv_p]
                rw [h_eq]; exact hP_in_mem
            have hQ2_mem : v_curr + ε₀ • (v_next - v_curr) ∈ Tri := by
              by_cases hj_end : j = n_init - 1
              · have hic_val : i_curr.val = L₁.length := by
                  dsimp [i_curr]; rw [hj_end, show L₁.length + 1 + (n_init - 1) = L₁.length + n_init by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hnext_init : (i_curr.val + 1) % n_init = L₁.length + 1 := by
                  rw [hic_val, Nat.mod_eq_of_lt (by omega)]
                have hv_n : v_next = BraidClosure.mkR3 gx gy (ε_s * (80 / 1024)) := by
                  dsimp [v_next]
                  simpa [show 3 + j = 4 + L₂.length + L₁.length by omega] using hVrot_m1
                have hv_c : V_init[i_curr.val]'i_curr.isLt = p_ent := by
                  simp only [hic_val, hVinit_ent]
                have hv_ext : V_init[(i_curr.val + 1) % n_init]'(Nat.mod_lt _ (by omega)) = p_ext := by
                  simp only [hnext_init, hVinit_ext]
                have h_comb : v_curr + ε₀ • (v_next - v_curr) = (3 / 4 : ℝ) • P_0 + (1 / 4 : ℝ) • P_out := by
                  dsimp [P_out, P_0] at hv_curr_eq ⊢
                  rw [hPl_plus i_curr, hv_curr_eq, hv_n, hv_c, hv_ext]
                  dsimp [p_ext, p_ent, riserExitPt, riserEntryPt]
                  apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
                    (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]; ring)
                rw [h_comb]
                exact hTri_conv hP_0_mem hP_out_mem (by norm_num) (by norm_num) (by norm_num)
              · have hv_n : v_next = V_init[(i_curr.val + 1) % n_init]'(Nat.mod_lt _ (by omega)) := by
                  simpa [v_next, show 3 + j = 2 + (j + 1) by omega, i_curr, Nat.mod_add_mod,
                    show L₁.length + 1 + j + 1 = L₁.length + 1 + (j + 1) by omega]
                    using hVrot_init (j + 1) (by omega)
                have h_eq : v_curr + ε₀ • (v_next - v_curr) = P_out := by
                  dsimp [P_out]; rw [hPl_plus i_curr, hv_curr_eq, hv_n]
                rw [h_eq]; exact hP_out_mem
            have hε0_pos : (0 : ℝ) < ε₀ := by rw [hε₀_val]; norm_num
            have hε0_ne : ε₀ ≠ 0 := ne_of_gt hε0_pos
            let w0 := 1 - a / ε₀
            let w1 := (a - u) / (2 * ε₀)
            let w2 := (a + u) / (2 * ε₀)
            have hw0 : 0 ≤ w0 := by dsimp [w0]; rw [sub_nonneg, div_le_one hε0_pos]; exact ha_hi
            have hw1 : 0 ≤ w1 := by dsimp [w1]; exact div_nonneg (by linarith [le_abs_self u]) (by positivity)
            have hw2 : 0 ≤ w2 := by dsimp [w2]; exact div_nonneg (by linarith [neg_le_abs u]) (by positivity)
            have hy_w : y = w0 • P_0 + w1 • (v_curr - ε₀ • (v_curr - v_prev)) +
                w2 • (v_curr + ε₀ • (v_next - v_curr)) := by
              rw [hy_corner]; dsimp [v_prev, v_curr, v_next, w0, w1, w2]
              rw [← hv_curr_eq]
              apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
                (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
                 field_simp [hε0_ne]; ring)
            have hy_mem_Tri : y ∈ Tri := by
              rw [hy_w]
              rcases eq_or_lt_of_le (add_nonneg hw1 hw2) with hw12_zero | hw12_pos
              · have hw1_0 : w1 = 0 := by linarith
                have hw2_0 : w2 = 0 := by linarith
                have hw0_1 : w0 = 1 := by
                  have hsum : w0 + w1 + w2 = 1 := by dsimp [w0, w1, w2]; field_simp [hε0_ne]; ring
                  linarith
                rw [hw0_1, hw1_0, hw2_0]; simpa using hP_0_mem
              · have h_sub : (w1 / (w1 + w2)) • (v_curr - ε₀ • (v_curr - v_prev)) +
                    (w2 / (w1 + w2)) • (v_curr + ε₀ • (v_next - v_curr)) ∈ Tri :=
                  hTri_conv hQ1_mem hQ2_mem (div_nonneg hw1 (le_of_lt hw12_pos))
                    (div_nonneg hw2 (le_of_lt hw12_pos)) (by field_simp [ne_of_gt hw12_pos])
                have h_all := hTri_conv hP_0_mem h_sub hw0 (le_of_lt hw12_pos)
                  (by dsimp [w0, w1, w2]; field_simp [hε0_ne]; ring)
                have h_eq_all : w0 • P_0 + (w1 + w2) •
                    ((w1 / (w1 + w2)) • (v_curr - ε₀ • (v_curr - v_prev)) +
                     (w2 / (w1 + w2)) • (v_curr + ε₀ • (v_next - v_curr))) =
                    w0 • P_0 + w1 • (v_curr - ε₀ • (v_curr - v_prev)) +
                      w2 • (v_curr + ε₀ • (v_next - v_curr)) := by
                  apply hExt3; refine ⟨?_, ?_, ?_⟩ <;>
                    (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
                     field_simp [ne_of_gt hw12_pos]; ring)
                rwa [← h_eq_all]
            exact Set.disjoint_left.mp (hSlot_tri i_curr) hy_mem_Tri
  have hConj4 : ∀ s₀ ∈ Set.Ico (0 : ℝ) (N : ℝ),
      s₀ ∉ Set.Ioo ((i₁ : ℝ) - 5 / 63) ((i₁ : ℝ) + 1 + 5 / 63) →
      s₀ ∉ Set.Ioo ((i₂ : ℝ) - 5 / 63) ((i₂ : ℝ) + 1 + 5 / 63) →
      let y := smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))
      y ∉ eqRibbonThickBox gx gy ∨ (9 / 1024 : ℝ) < |y 2| := by
    intro s₀ hs₀ hs₁ hs₂ y
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hW0_ne
    by_cases hA : s₀ ≤ (i₁ : ℝ) - 5 / 63
    · have hs_shift : s₀ + (N : ℝ) ∈ Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) := by
        have hi2_r : (i₂ : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hi2_le
        exact ⟨by linarith [hs₀.1], by linarith⟩
      have hy_eq : y = f_W (s₀ + (N : ℝ)) := by
        dsimp [y, f_W]; rw [hε₀_val]
        have : (s₀ + (N : ℝ)) * (2 * Real.pi) / (N : ℝ) =
            s₀ * (2 * Real.pi) / (N : ℝ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp [hN_ne]
        rw [this, hPer W₀ 1]
      have h_mem : y ∈ smoothCornerRound V_rot ε₀ '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) := by
        rw [← hConj6, hy_eq]; exact ⟨s₀ + (N : ℝ), hs_shift, rfl⟩
      rcases h_mem with ⟨θ, hθ, h_eq⟩
      dsimp only [y] at h_eq ⊢; rw [← h_eq]; exact hS5 θ hθ
    · have hA' : (i₁ : ℝ) - 5 / 63 < s₀ := not_le.mp hA
      have hs1_hi : (i₁ : ℝ) + 1 + 5 / 63 ≤ s₀ := by
        by_contra h_lt; exact hs₁ ⟨hA', not_le.mp h_lt⟩
      by_cases hB : s₀ ≤ (i₂ : ℝ) - 5 / 63
      · have h_mem : y ∈ (fun φ : ℝ => smoothCornerRound B_u ε₀ (ε_s * φ)) ''
            Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) := by
          rw [← hConj5]; exact ⟨s₀, ⟨hs1_hi, hB⟩, rfl⟩
        rcases h_mem with ⟨φ, hφ, h_eq⟩
        dsimp only [y] at h_eq ⊢; rw [← h_eq, hε₀_val]; exact hS4 u_off gx gy ε_s hu_off_Icc hEps hBox_x0 φ hφ
      · have hB' : (i₂ : ℝ) - 5 / 63 < s₀ := not_le.mp hB
        have hs2_hi : (i₂ : ℝ) + 1 + 5 / 63 ≤ s₀ := by
          by_contra h_lt; exact hs₂ ⟨hB', not_le.mp h_lt⟩
        have hi1_ge2 : (2 : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast (show 2 ≤ i₁ by dsimp [i₁]; omega)
        have hs_mem : s₀ ∈ Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) :=
          ⟨hs2_hi, by linarith [hs₀.2]⟩
        have h_mem : y ∈ smoothCornerRound V_rot ε₀ '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) := by
          rw [← hConj6]; exact ⟨s₀, hs_mem, rfl⟩
        rcases h_mem with ⟨θ, hθ, h_eq⟩
        dsimp only [y] at h_eq ⊢; rw [← h_eq]; exact hS5 θ hθ
  exact ⟨hN35, hi2_le, hConj3, hConj4, hConj5, hConj6⟩

