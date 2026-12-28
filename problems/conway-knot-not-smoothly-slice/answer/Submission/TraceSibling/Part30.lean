import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part29

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem riser_rot_collar_and_nonreentry_clearance (L₁ L₂ : List R3) (gx gy ε_s : ℝ)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hSlot : ValidEquatorialSlideSlot L₁ L₂ gx gy ε_s) :
    let V_rot := riserRotVerts L₁ L₂ gx gy ε_s
    let n_G := V_rot.length
    let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
    (∀ φ ∈ Set.Icc (-(2 * δ₁)) (2 * δ₁),
      smoothCornerRound V_rot (1 / 65536 : ℝ) φ =
        BraidClosure.mkR3 gx gy 0 +
          φ • (((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ)))) ∧
    (∃ η_out : ℝ, 0 < η_out ∧
      ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁),
        ∀ x : R3, ‖x - smoothCornerRound V_rot (1 / 65536 : ℝ) θ‖ < η_out →
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2|) :=
by
  intro V_rot n_G δ₁
  let ε₀ : ℝ := (1 / 65536 : ℝ)
  have hε₀_pos : 0 < ε₀ := by norm_num
  have hε₀_ne : ε₀ ≠ 0 := ne_of_gt hε₀_pos
  have hε₀_not_le : ¬ (ε₀ ≤ 0) := not_le_of_gt hε₀_pos
  have hε₀_le4 : ε₀ ≤ 1 / 4 := by norm_num
  let p_ent : R3 := riserEntryPt gx gy ε_s
  let p_ext : R3 := riserExitPt gx gy ε_s
  let M_G0 : R3 := BraidClosure.mkR3 gx gy 0
  let P₁_G : R3 := BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))
  let P₂_G : R3 := BraidClosure.mkR3 gx gy (-ε_s * (80 / 1024 : ℝ))
  let d_col : R3 := BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ))
  let V_init : List R3 := L₁ ++ [p_ent, p_ext] ++ L₂
  let m : ℕ := V_init.length
  let a : ℕ := L₁.length
  let b : ℕ := L₂.length
  have ⟨hSimp_init, _, _, _, _, _, hDisj_tri, hDisj_seg, _, _, _, _, _⟩ := hSlot
  have hm_ge3 : 3 ≤ m := hSimp_init.1
  have hm_pos : 0 < m := by omega
  have hm_eq : m = a + 2 + b := by
    dsimp [m, V_init, a, b]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hnG_eq : n_G = m + 3 := by
    dsimp [n_G, V_rot, riserRotVerts, a, b]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hnG_ge6 : 6 ≤ n_G := by omega
  have hnG_pos : 0 < n_G := by omega
  have hnG_ne : n_G ≠ 0 := by omega
  have hnG_real_pos : (0 : ℝ) < (n_G : ℝ) := by exact_mod_cast hnG_pos
  have hnG_real_ne : (n_G : ℝ) ≠ 0 := ne_of_gt hnG_real_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos

  have hGet_eq : ∀ (W : List R3) (p q : ℕ) (hp : p < W.length) (hq : q < W.length),
      p = q → W[p]'hp = W[q]'hq := by
    rintro W p _ hp hq rfl
    rfl

  
  
  
  let g_int : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hg_eq : ∀ σ : ℝ,
      g_int σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
    intro σ
    dsimp [g_int, symmStep]
    have harg : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
    rw [harg]
    ring
  have hg_cont : Continuous g_int := by
    have hfun : g_int = fun σ =>
        Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) :=
      funext hg_eq
    rw [hfun]
    exact (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)).sub
      (Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const 2))
  have hg_int : ∀ x y : ℝ, IntervalIntegrable g_int MeasureTheory.volume x y :=
    fun x y => hg_cont.intervalIntegrable x y
  have hg_odd : ∀ σ : ℝ, g_int (-σ) = -g_int σ := by
    intro σ
    rw [hg_eq, hg_eq]
    have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
    have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
    rw [h1, h2]
    ring
  have hg_zero_int : ∫ σ in (-1 : ℝ)..1, g_int σ = 0 := by
    have h1 : ∫ σ in (-1 : ℝ)..1, g_int (-σ) = ∫ σ in -(1 : ℝ)..-(-1 : ℝ), g_int σ :=
      intervalIntegral.integral_comp_neg g_int
    have hnn : -(-1 : ℝ) = (1 : ℝ) := by ring
    have hn1 : -(1 : ℝ) = (-1 : ℝ) := by ring
    rw [hnn, hn1] at h1
    have h2 : ∫ σ in (-1 : ℝ)..1, g_int (-σ) = - ∫ σ in (-1 : ℝ)..1, g_int σ := by
      have hcongr : Set.EqOn (fun σ => g_int (-σ)) (fun σ => -g_int σ) (Set.uIcc (-1 : ℝ) 1) :=
        fun σ _ => hg_odd σ
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    linarith
  have hg_tail_neg : ∀ σ : ℝ, σ ≤ -1 → g_int σ = -1 := by
    intro σ hσ
    rw [hg_eq]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hg_tail_pos : ∀ σ : ℝ, 1 ≤ σ → g_int σ = 1 := by
    intro σ hσ
    rw [hg_eq]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hg_bounds : ∀ σ : ℝ, -1 ≤ g_int σ ∧ g_int σ ≤ 1 := by
    intro σ
    rw [hg_eq]
    have h0a := Real.smoothTransition.nonneg ((σ + 1) / 2)
    have h1a := Real.smoothTransition.le_one ((σ + 1) / 2)
    have h0b := Real.smoothTransition.nonneg ((1 - σ) / 2)
    have h1b := Real.smoothTransition.le_one ((1 - σ) / 2)
    exact ⟨by linarith, by linarith⟩
  have hg_nonpos : ∀ σ : ℝ, σ ≤ 0 → g_int σ ≤ 0 := by
    intro σ hσ
    rw [hg_eq]
    have hmono : Real.smoothTransition ((σ + 1) / 2) ≤ Real.smoothTransition ((1 - σ) / 2) :=
      Real.smoothTransition.monotone (by linarith)
    linarith
  have hg_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ g_int σ := by
    intro σ hσ
    rw [hg_eq]
    have hmono : Real.smoothTransition ((1 - σ) / 2) ≤ Real.smoothTransition ((σ + 1) / 2) :=
      Real.smoothTransition.monotone (by linarith)
    linarith
  have hSAU_neg : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
    intro w hw
    change 1 + ∫ σ in (-1 : ℝ)..w, g_int σ = -w
    rw [intervalIntegral.integral_symm w (-1)]
    have hcongr : Set.EqOn g_int (fun _ => (-1 : ℝ)) (Set.uIcc w (-1)) := by
      intro σ hσ
      rw [Set.uIcc_of_le hw] at hσ
      exact hg_tail_neg σ hσ.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hSAU_pos : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
    intro w hw
    change 1 + ∫ σ in (-1 : ℝ)..w, g_int σ = w
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 1) (hg_int 1 w),
        hg_zero_int, zero_add]
    have hcongr : Set.EqOn g_int (fun _ => (1 : ℝ)) (Set.uIcc 1 w) := by
      intro σ hσ
      rw [Set.uIcc_of_le hw] at hσ
      exact hg_tail_pos σ hσ.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hSAU_mid : ∀ w : ℝ, -1 ≤ w → w ≤ 1 → |w| ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1 := by
    intro w hwlo hwhi
    have hsplit : (∫ σ in (-1 : ℝ)..w, g_int σ) + (∫ σ in w..1, g_int σ) = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) w) (hg_int w 1)]
      exact hg_zero_int
    have hlo1 : -w ≤ smoothAbsUnit w := by
      have hm := intervalIntegral.integral_mono_on hwlo intervalIntegrable_const (hg_int (-1) w)
        (fun σ _ => (hg_bounds σ).1)
      rw [intervalIntegral.integral_const] at hm
      simp only [smul_eq_mul] at hm
      change -w ≤ 1 + ∫ σ in (-1 : ℝ)..w, g_int σ
      linarith
    have hlo2 : w ≤ smoothAbsUnit w := by
      have hm := intervalIntegral.integral_mono_on hwhi (hg_int w 1) intervalIntegrable_const
        (fun σ _ => (hg_bounds σ).2)
      rw [intervalIntegral.integral_const] at hm
      simp only [smul_eq_mul] at hm
      change w ≤ 1 + ∫ σ in (-1 : ℝ)..w, g_int σ
      linarith
    have hup : smoothAbsUnit w ≤ 1 := by
      change 1 + (∫ σ in (-1 : ℝ)..w, g_int σ) ≤ 1
      rcases le_total w 0 with hw0 | hw0
      · have hm := intervalIntegral.integral_mono_on hwlo (hg_int (-1) w) intervalIntegrable_const
          (fun σ hσ => hg_nonpos σ (le_trans hσ.2 hw0))
        rw [intervalIntegral.integral_const] at hm
        simp only [smul_eq_mul, mul_zero] at hm
        linarith
      · have hm := intervalIntegral.integral_mono_on hwhi intervalIntegrable_const (hg_int w 1)
          (fun σ hσ => hg_nonneg σ (le_trans hw0 hσ.1))
        rw [intervalIntegral.integral_const] at hm
        simp only [smul_eq_mul, mul_zero] at hm
        linarith
    refine ⟨?_, hup⟩
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]; exact hlo2
    · rw [abs_of_nonpos hw0]; exact hlo1
  have hSA_neg : ∀ u : ℝ, u ≤ -ε₀ → smoothAbs ε₀ u = -u := by
    intro u hu
    unfold smoothAbs
    simp only [hε₀_not_le, ↓reduceIte]
    have hw : u / ε₀ ≤ -1 := (div_le_iff₀ hε₀_pos).mpr (by linarith)
    rw [hSAU_neg (u / ε₀) hw]
    field_simp
  have hSA_pos : ∀ u : ℝ, ε₀ ≤ u → smoothAbs ε₀ u = u := by
    intro u hu
    unfold smoothAbs
    simp only [hε₀_not_le, ↓reduceIte]
    have hw : 1 ≤ u / ε₀ := (le_div_iff₀ hε₀_pos).mpr (by linarith)
    rw [hSAU_pos (u / ε₀) hw]
    field_simp
  have hSA_mid : ∀ u : ℝ, -ε₀ ≤ u → u ≤ ε₀ → |u| ≤ smoothAbs ε₀ u ∧ smoothAbs ε₀ u ≤ ε₀ := by
    intro u hulo huhi
    unfold smoothAbs
    simp only [hε₀_not_le, ↓reduceIte]
    have hwlo : -1 ≤ u / ε₀ := (le_div_iff₀ hε₀_pos).mpr (by linarith)
    have hwhi : u / ε₀ ≤ 1 := (div_le_iff₀ hε₀_pos).mpr (by linarith)
    obtain ⟨h1, h2⟩ := hSAU_mid (u / ε₀) hwlo hwhi
    rw [abs_div, abs_of_pos hε₀_pos] at h1
    have h1' : |u| ≤ ε₀ * smoothAbsUnit (u / ε₀) := by
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hε₀_pos)
      rwa [mul_div_cancel₀ _ hε₀_ne] at hm
    have h2' : ε₀ * smoothAbsUnit (u / ε₀) ≤ ε₀ := by nlinarith
    exact ⟨h1', h2'⟩

  have hCornerTri_eq : ∀ (W : List R3) (hLen : 3 ≤ W.length) (j : Fin W.length),
      cornerTri W ε₀ j = convexHull ℝ
        ({(1 - ε₀) • (W[j.val]'j.isLt) +
            ε₀ • (W[(j.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))),
          W[j.val]'j.isLt,
          (1 - ε₀) • (W[j.val]'j.isLt) +
            ε₀ • (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))} : Set R3) := by
    intro W hLen j
    have hn_ne : W.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast (show 0 < W.length by omega)
    have hj_lt_real : (j.val : ℝ) + 1 ≤ (W.length : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hPl_eval : ∀ (t : ℝ) (k_val : ℕ) (α_val : ℝ),
        (let s := t - (W.length : ℝ) * (Int.floor (t / (W.length : ℝ)) : ℝ)
         (Int.floor s).toNat = k_val ∧ s - ((Int.floor s).toNat : ℝ) = α_val) →
        plCurve W t =
          (1 - α_val) • (W[k_val % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne))) +
            α_val • (W[(k_val + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne))) := by
      intro t k_val α_val ⟨hk_eq, hα_eq⟩
      unfold plCurve
      simp only [hn_ne, ↓reduceDIte]
      set k₀ : ℕ := (Int.floor (t - (W.length : ℝ) * (Int.floor (t / (W.length : ℝ)) : ℝ))).toNat
      rw [hα_eq,
          hGet_eq W (k₀ % W.length) (k_val % W.length) _ _ (by rw [hk_eq]),
          hGet_eq W ((k₀ + 1) % W.length) ((k_val + 1) % W.length) _ _ (by rw [hk_eq])]
    have hPl_plus : plCurve W ((j.val : ℝ) + ε₀) =
        (1 - ε₀) • (W[j.val]'j.isLt) +
          ε₀ • (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      have hfl_out : Int.floor (((j.val : ℝ) + ε₀) / (W.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        constructor
        · simp only [Int.cast_zero]
          exact div_nonneg (by dsimp [ε₀]; positivity) (le_of_lt hn_pos)
        · simp only [Int.cast_zero, zero_add]
          exact (div_lt_one hn_pos).mpr (by dsimp [ε₀]; linarith)
      have hs_eq : (j.val : ℝ) + ε₀ - (W.length : ℝ) *
          (Int.floor (((j.val : ℝ) + ε₀) / (W.length : ℝ)) : ℝ) = (j.val : ℝ) + ε₀ := by
        rw [hfl_out]; simp
      have hfl_in : Int.floor ((j.val : ℝ) + ε₀) = (j.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by dsimp [ε₀]; linarith, by dsimp [ε₀]; linarith⟩
      have heval := hPl_eval ((j.val : ℝ) + ε₀) j.val ε₀ ⟨by rw [hs_eq, hfl_in, Int.toNat_natCast],
        by rw [hs_eq, hfl_in, Int.toNat_natCast]; ring⟩
      rw [heval, hGet_eq W (j.val % W.length) j.val _ _ (Nat.mod_eq_of_lt j.isLt)]
    have hPl_minus : plCurve W ((j.val : ℝ) - ε₀) =
        (1 - ε₀) • (W[j.val]'j.isLt) +
          ε₀ • (W[(j.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
      · have hj0_real : (j.val : ℝ) = 0 := by exact_mod_cast hj0
        have hn_ge3_real : (3 : ℝ) ≤ (W.length : ℝ) := by exact_mod_cast hLen
        have hfl_out : Int.floor (((j.val : ℝ) - ε₀) / (W.length : ℝ)) = -1 := by
          rw [hj0_real, zero_sub, Int.floor_eq_iff]
          constructor
          · simp only [Int.cast_neg, Int.cast_one]
            exact (le_div_iff₀ hn_pos).mpr (by dsimp [ε₀]; linarith)
          · simp only [Int.cast_neg, Int.cast_one, neg_add_cancel]
            exact div_neg_of_neg_of_pos (by dsimp [ε₀]; linarith) hn_pos
        have hs_eq : (j.val : ℝ) - ε₀ - (W.length : ℝ) *
            (Int.floor (((j.val : ℝ) - ε₀) / (W.length : ℝ)) : ℝ) = (W.length : ℝ) - ε₀ := by
          rw [hfl_out, hj0_real]; push_cast; ring
        let m' : ℕ := W.length - 1
        have hm'_cast : (m' : ℝ) = (W.length : ℝ) - 1 := by
          dsimp [m']; rw [Nat.cast_sub (by omega)]; simp
        have hfl_in : Int.floor ((W.length : ℝ) - ε₀) = (m' : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; rw [hm'_cast]
          exact ⟨by dsimp [ε₀]; linarith, by dsimp [ε₀]; linarith⟩
        have heval := hPl_eval ((j.val : ℝ) - ε₀) m' (1 - ε₀)
          ⟨by rw [hs_eq, hfl_in, Int.toNat_natCast],
           by rw [hs_eq, hfl_in, Int.toNat_natCast, hm'_cast]; ring⟩
        have hidx1 : m' % W.length = (j.val + W.length - 1) % W.length := by
          dsimp [m']; rw [hj0, zero_add]
        have hidx2 : (m' + 1) % W.length = j.val := by
          have hm1 : m' + 1 = W.length := by dsimp [m']; omega
          rw [hm1, Nat.mod_self, hj0]
        rw [heval, show 1 - (1 - ε₀) = ε₀ by ring,
            hGet_eq W (m' % W.length) ((j.val + W.length - 1) % W.length) _ _ hidx1,
            hGet_eq W ((m' + 1) % W.length) j.val _ _ hidx2, add_comm]
      · let m' : ℕ := j.val - 1
        have hm'_succ : m' + 1 = j.val := by dsimp [m']; omega
        have hm'_cast : (j.val : ℝ) = (m' : ℝ) + 1 := by exact_mod_cast hm'_succ.symm
        have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
        have hfl_out : Int.floor (((j.val : ℝ) - ε₀) / (W.length : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]
          constructor
          · simp only [Int.cast_zero]
            have h0 : (0 : ℝ) ≤ (j.val : ℝ) - ε₀ := by rw [hm'_cast]; dsimp [ε₀]; linarith
            exact div_nonneg h0 (le_of_lt hn_pos)
          · simp only [Int.cast_zero, zero_add]
            exact (div_lt_one hn_pos).mpr (by dsimp [ε₀]; linarith)
        have hs_eq : (j.val : ℝ) - ε₀ - (W.length : ℝ) *
            (Int.floor (((j.val : ℝ) - ε₀) / (W.length : ℝ)) : ℝ) = (j.val : ℝ) - ε₀ := by
          rw [hfl_out]; simp
        have hfl_in : Int.floor ((j.val : ℝ) - ε₀) = (m' : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; rw [hm'_cast]
          exact ⟨by dsimp [ε₀]; linarith, by dsimp [ε₀]; linarith⟩
        have heval := hPl_eval ((j.val : ℝ) - ε₀) m' (1 - ε₀)
          ⟨by rw [hs_eq, hfl_in, Int.toNat_natCast],
           by rw [hs_eq, hfl_in, Int.toNat_natCast, hm'_cast]; ring⟩
        have hidx1 : m' % W.length = (j.val + W.length - 1) % W.length := by
          have hsum : j.val + W.length - 1 = m' + W.length := by omega
          rw [hsum, Nat.add_mod_right]
        have hidx2 : (m' + 1) % W.length = j.val := by
          rw [hm'_succ, Nat.mod_eq_of_lt j.isLt]
        rw [heval, show 1 - (1 - ε₀) = ε₀ by ring,
            hGet_eq W (m' % W.length) ((j.val + W.length - 1) % W.length) _ _ hidx1,
            hGet_eq W ((m' + 1) % W.length) j.val _ _ hidx2, add_comm]
    unfold cornerTri
    rw [hPl_minus, hPl_plus]

  have hCell_rot : ∀ θ : ℝ,
      let s : ℝ := (n_G : ℝ) * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (n_G : ℤ)).toNat
      let v_prev : R3 := V_rot[(idx + n_G - 1) % n_G]'(Nat.mod_lt _ hnG_pos)
      let v_curr : R3 := V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos)
      let v_next : R3 := V_rot[(idx + 1) % n_G]'(Nat.mod_lt _ hnG_pos)
      idx < n_G ∧
      (-1 / 2 ≤ u ∧ u < 1 / 2) ∧
      (v_curr - v_prev = v_next - v_curr →
        smoothCornerRound V_rot ε₀ θ = v_curr + u • (v_next - v_curr)) ∧
      (u ≤ -ε₀ →
        smoothCornerRound V_rot ε₀ θ = v_curr + u • (v_curr - v_prev) ∧
        smoothCornerRound V_rot ε₀ θ ∈ segment ℝ v_prev v_curr) ∧
      (ε₀ ≤ u →
        smoothCornerRound V_rot ε₀ θ = v_curr + u • (v_next - v_curr) ∧
        smoothCornerRound V_rot ε₀ θ ∈ segment ℝ v_curr v_next) ∧
      (-ε₀ ≤ u → u ≤ ε₀ →
        smoothCornerRound V_rot ε₀ θ ∈ cornerTri V_rot ε₀ ⟨idx, by
          have h0 : 0 ≤ k % (n_G : ℤ) := Int.emod_nonneg k (by exact_mod_cast hnG_ne)
          have hlt : k % (n_G : ℤ) < (n_G : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hnG_pos)
          omega⟩) := by
    intro θ s k u idx v_prev v_curr v_next
    have hnZ_pos : (0 : ℤ) < (n_G : ℤ) := by exact_mod_cast hnG_pos
    have hk_mod_nonneg : 0 ≤ k % (n_G : ℤ) := Int.emod_nonneg k (ne_of_gt hnZ_pos)
    have hk_mod_lt : k % (n_G : ℤ) < (n_G : ℤ) := Int.emod_lt_of_pos k hnZ_pos
    have hidx_lt : idx < n_G := by
      dsimp [idx]
      omega
    have hu_lo : -1 / 2 ≤ u := by
      have hle : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      dsimp [u]
      linarith
    have hu_hi : u < 1 / 2 := by
      have hlt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      dsimp [u]
      linarith
    have hSCR_eq : smoothCornerRound V_rot ε₀ θ =
        v_curr + (u / 2) • ((v_curr - v_prev) + (v_next - v_curr)) +
          (smoothAbs ε₀ u / 2) • ((v_next - v_curr) - (v_curr - v_prev)) := by
      unfold smoothCornerRound
      simp only [show V_rot.length ≠ 0 from hnG_ne, ↓reduceDIte]
      rfl
    refine ⟨hidx_lt, ⟨hu_lo, hu_hi⟩, ?_, ?_, ?_, ?_⟩
    · intro hEq
      rw [hSCR_eq, hEq, sub_self, smul_zero, add_zero]
      ext c; simp; ring
    · intro hu_neg
      have hEq : smoothCornerRound V_rot ε₀ θ = v_curr + u • (v_curr - v_prev) := by
        rw [hSCR_eq, hSA_neg u hu_neg]
        ext c; simp; ring
      refine ⟨hEq, ?_⟩
      rw [hEq, segment_eq_image]
      refine ⟨1 + u, ⟨by linarith, by linarith⟩, ?_⟩
      ext c; simp; ring
    · intro hu_pos
      have hEq : smoothCornerRound V_rot ε₀ θ = v_curr + u • (v_next - v_curr) := by
        rw [hSCR_eq, hSA_pos u hu_pos]
        ext c; simp; ring
      refine ⟨hEq, ?_⟩
      rw [hEq, segment_eq_image]
      refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
      ext c; simp; ring
    · intro hu1 hu2
      obtain ⟨ha_lo, ha_hi⟩ := hSA_mid u hu1 hu2
      set a_val : ℝ := smoothAbs ε₀ u
      have hidx_mod : idx % n_G = idx := Nat.mod_eq_of_lt hidx_lt
      rw [hCornerTri_eq V_rot (by omega) ⟨idx, hidx_lt⟩]
      simp only []
      have hvp_eq : V_rot[(idx + V_rot.length - 1) % V_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_lt)) = v_prev :=
        rfl
      have hvc_eq : V_rot[idx]'hidx_lt = v_curr :=
        hGet_eq V_rot idx (idx % n_G) hidx_lt _ hidx_mod.symm
      have hvn_eq : V_rot[(idx + 1) % V_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_lt)) = v_next :=
        rfl
      rw [hvp_eq, hvc_eq, hvn_eq]
      let Q_prev : R3 := (1 - ε₀) • v_curr + ε₀ • v_prev
      let Q_next : R3 := (1 - ε₀) • v_curr + ε₀ • v_next
      let S_tri : Set R3 := {Q_prev, v_curr, Q_next}
      change smoothCornerRound V_rot ε₀ θ ∈ convexHull ℝ S_tri
      have hQp_mem : Q_prev ∈ convexHull ℝ S_tri :=
        subset_convexHull ℝ S_tri (by simp [S_tri])
      have hvc_mem : v_curr ∈ convexHull ℝ S_tri :=
        subset_convexHull ℝ S_tri (by simp [S_tri])
      have hQn_mem : Q_next ∈ convexHull ℝ S_tri :=
        subset_convexHull ℝ S_tri (by simp [S_tri])
      let w₁ : ℝ := (a_val - u) / (2 * ε₀)
      let w₂ : ℝ := 1 - a_val / ε₀
      let w₃ : ℝ := (a_val + u) / (2 * ε₀)
      have hu_le_abs : u ≤ |u| := le_abs_self u
      have hneg_u_le_abs : -u ≤ |u| := neg_le_abs u
      have hw₁_nonneg : 0 ≤ w₁ := div_nonneg (by linarith) (by linarith)
      have hw₂_nonneg : 0 ≤ w₂ := by
        dsimp [w₂]
        have hdiv : a_val / ε₀ ≤ 1 := (div_le_one hε₀_pos).mpr ha_hi
        linarith
      have hw₃_nonneg : 0 ≤ w₃ := div_nonneg (by linarith) (by linarith)
      have hw_sum : w₁ + w₂ + w₃ = 1 := by
        dsimp [w₁, w₂, w₃]
        field_simp
        ring
      have hy_comb : smoothCornerRound V_rot ε₀ θ =
          w₁ • Q_prev + w₂ • v_curr + w₃ • Q_next := by
        rw [hSCR_eq]
        dsimp [a_val, Q_prev, Q_next, w₁, w₂, w₃]
        ext c
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [hy_comb]
      have hw23_nonneg : 0 ≤ w₂ + w₃ := by linarith
      rcases eq_or_lt_of_le hw23_nonneg with hw23_zero | hw23_pos
      · have hw₂_eq : w₂ = 0 := by linarith
        have hw₃_eq : w₃ = 0 := by linarith
        have hw₁_eq : w₁ = 1 := by linarith
        rw [hw₁_eq, hw₂_eq, hw₃_eq, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact hQp_mem
      · have hw23_ne : w₂ + w₃ ≠ 0 := ne_of_gt hw23_pos
        let z_mid : R3 := (w₂ / (w₂ + w₃)) • v_curr + (w₃ / (w₂ + w₃)) • Q_next
        have hz_mem : z_mid ∈ convexHull ℝ S_tri :=
          (convex_convexHull ℝ S_tri) hvc_mem hQn_mem
            (div_nonneg hw₂_nonneg (le_of_lt hw23_pos))
            (div_nonneg hw₃_nonneg (le_of_lt hw23_pos))
            (by field_simp)
        have hz_scale : (w₂ + w₃) • z_mid = w₂ • v_curr + w₃ • Q_next := by
          dsimp [z_mid]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hw23_ne, mul_div_cancel₀ _ hw23_ne]
        rw [add_assoc, ← hz_scale]
        exact (convex_convexHull ℝ S_tri) hQp_mem hz_mem hw₁_nonneg (le_of_lt hw23_pos)
          (by linarith)

  
  
  
  have hVrot_eq : V_rot = [M_G0, P₂_G, p_ext] ++ L₂ ++ L₁ ++ [p_ent, P₁_G] := rfl
  have hVrot_0 : ∀ h : 0 < V_rot.length, V_rot[0]'h = M_G0 := by
    intro h
    simp [hVrot_eq]
  have hVrot_1 : ∀ h : 1 < V_rot.length, V_rot[1]'h = P₂_G := by
    intro h
    simp [hVrot_eq]
  have hVrot_2 : ∀ h : 2 < V_rot.length, V_rot[2]'h = p_ext := by
    intro h
    simp [hVrot_eq]
  have hVrot_m1 : ∀ h : m + 1 < V_rot.length, V_rot[m + 1]'h = p_ent := by
    intro h
    simp only [hVrot_eq]
    rw [List.getElem_append_right (by dsimp [a, b] at hm_eq; simp; omega)]
    rw [hGet_eq [p_ent, P₁_G] _ 0 _ (by simp) (by dsimp [a, b] at hm_eq; simp; omega)]
    rfl
  have hVrot_m2 : ∀ h : m + 2 < V_rot.length, V_rot[m + 2]'h = P₁_G := by
    intro h
    simp only [hVrot_eq]
    rw [List.getElem_append_right (by dsimp [a, b] at hm_eq; simp; omega)]
    rw [hGet_eq [p_ent, P₁_G] _ 1 _ (by simp) (by dsimp [a, b] at hm_eq; simp; omega)]
    rfl
  have hVinit_a : ∀ h : a < V_init.length, V_init[a]'h = p_ent := by
    intro h
    dsimp [V_init]
    rw [List.getElem_append_left (by simp [a])]
    rw [List.getElem_append_right (le_refl a)]
    simp [a]
  have hVinit_a1 : ∀ h : a + 1 < V_init.length, V_init[a + 1]'h = p_ext := by
    intro h
    dsimp [V_init]
    rw [List.getElem_append_left (by simp [a])]
    rw [List.getElem_append_right (by simp [a])]
    have hsub : a + 1 - L₁.length = 1 := by dsimp [a]; omega
    simp [hsub]
  have hReindex : ∀ (q : ℕ) (hq2 : 2 ≤ q) (hqm : q ≤ m + 1) (hq : q < V_rot.length),
      V_rot[q]'hq = V_init[(a + q - 1) % m]'(Nat.mod_lt _ hm_pos) := by
    intro q hq2 hqm hq
    rcases eq_or_lt_of_le hq2 with rfl | hq3
    · have hr : (a + 2 - 1) % m = a + 1 := by
        have h1 : a + 2 - 1 = a + 1 := by omega
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hVrot_2 hq, hGet_eq V_init _ (a + 1) _ (by change a + 1 < m; omega) hr, hVinit_a1]
    · rcases lt_or_ge q (3 + b) with hqb | hqb
      · have hr_eq : (a + q - 1) % m = a + q - 1 := Nat.mod_eq_of_lt (by omega)
        have hrot_q : V_rot[q]'hq = L₂[q - 3]'(by dsimp [b] at hqb; omega) := by
          simp only [hVrot_eq]
          rw [List.getElem_append_left (by dsimp [b] at hqb; simp; omega)]
          rw [List.getElem_append_left (by dsimp [b] at hqb; simp; omega)]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        have hinit_r : V_init[a + q - 1]'(by change a + q - 1 < m; omega) =
            L₂[q - 3]'(by dsimp [b] at hqb; omega) := by
          dsimp [V_init]
          rw [List.getElem_append_right (by dsimp [a]; simp; omega)]
          have hsub : a + q - 1 - (L₁ ++ [p_ent, p_ext]).length = q - 3 := by
            dsimp [a]; simp; omega
          exact hGet_eq L₂ _ (q - 3) _ _ hsub
        rw [hrot_q, hGet_eq V_init _ (a + q - 1) _ (by change a + q - 1 < m; omega) hr_eq, hinit_r]
      · rcases lt_or_eq_of_le hqm with hqa | rfl
        · have hqa' : q < 3 + b + a := by omega
          have hr_eq : (a + q - 1) % m = q - (3 + b) := by
            have hsum : a + q - 1 = (q - (3 + b)) + m := by omega
            rw [hsum, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          have hrot_q : V_rot[q]'hq = L₁[q - (3 + b)]'(by dsimp [a] at hqa'; omega) := by
            simp only [hVrot_eq]
            rw [List.getElem_append_left (by dsimp [a, b] at hqa'; simp; omega)]
            rw [List.getElem_append_right (by dsimp [b] at hqb; simp; omega)]
            have hsub : q - ([M_G0, P₂_G, p_ext] ++ L₂).length = q - (3 + b) := by
              dsimp [b]; omega
            exact hGet_eq L₁ _ (q - (3 + b)) _ _ hsub
          have hinit_r : V_init[q - (3 + b)]'(by change q - (3 + b) < m; omega) =
              L₁[q - (3 + b)]'(by dsimp [a] at hqa'; omega) := by
            dsimp [V_init]
            rw [List.getElem_append_left (by dsimp [a] at hqa'; simp; omega)]
            rw [List.getElem_append_left (by dsimp [a] at hqa'; omega)]
          rw [hrot_q, hGet_eq V_init _ (q - (3 + b)) _ (by change q - (3 + b) < m; omega) hr_eq,
              hinit_r]
        · have hr_eq : (a + (m + 1) - 1) % m = a := by
            have hsum : a + (m + 1) - 1 = a + m := by omega
            rw [hsum, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hVrot_m1 hq, hGet_eq V_init _ a _ (by change a < m; omega) hr_eq, hVinit_a]

  have hSegMap : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjm : j ≤ m) (hj : j < V_rot.length),
      ∃ i : Fin V_init.length,
        i.val ≠ L₁.length ∧
        segment ℝ (V_rot[j]'hj) (V_rot[(j + 1) % n_G]'(Nat.mod_lt _ hnG_pos)) =
          segment ℝ (V_init[i.val]'i.isLt)
            (V_init[(i.val + 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    intro j hj2 hjm hj
    let r : ℕ := (a + j - 1) % m
    have hr_lt : r < V_init.length := Nat.mod_lt _ hm_pos
    refine ⟨⟨r, hr_lt⟩, ?_, ?_⟩
    · dsimp [r]
      intro heq
      change (a + j - 1) % m = a at heq
      rcases lt_or_ge (a + j - 1) m with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at heq
        omega
      · have hsub_lt : a + j - 1 - m < m := by omega
        have hmod : (a + j - 1) % m = a + j - 1 - m := by
          calc (a + j - 1) % m = ((a + j - 1 - m) + m) % m := by congr 1; omega
            _ = (a + j - 1 - m) % m := Nat.add_mod_right _ _
            _ = a + j - 1 - m := Nat.mod_eq_of_lt hsub_lt
        rw [hmod] at heq
        omega
    · have hj1_mod : (j + 1) % n_G = j + 1 := Nat.mod_eq_of_lt (by omega)
      have hj1_lt : j + 1 < V_rot.length := by change j + 1 < n_G; omega
      have hr1_mod : (r + 1) % m = (a + (j + 1) - 1) % m := by
        dsimp [r]
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [hReindex j hj2 (by omega) hj,
          hGet_eq V_rot ((j + 1) % n_G) (j + 1) _ hj1_lt hj1_mod,
          hReindex (j + 1) (by omega) (by omega) hj1_lt]
      congr 1
      exact (hGet_eq V_init ((r + 1) % m) ((a + (j + 1) - 1) % m) _ _ hr1_mod).symm

  have hHullMap : ∀ (idx : Fin V_rot.length), 2 ≤ idx.val → idx.val ≤ m + 1 →
      ∃ k_init : Fin V_init.length,
        cornerTri V_rot ε₀ idx ⊆ cornerTri V_init ε₀ k_init := by
    intro idx h2 hm1
    let q : ℕ := idx.val
    let r : ℕ := (a + q - 1) % m
    have hr_lt : r < V_init.length := Nat.mod_lt _ hm_pos
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    rw [hCornerTri_eq V_rot (by omega) idx, hCornerTri_eq V_init hm_ge3 ⟨r, hr_lt⟩]
    simp only []
    let Qp_init : R3 :=
      (1 - ε₀) • (V_init[r]'hr_lt) +
        ε₀ • (V_init[(r + V_init.length - 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)))
    let Vc_init : R3 := V_init[r]'hr_lt
    let Qn_init : R3 :=
      (1 - ε₀) • (V_init[r]'hr_lt) +
        ε₀ • (V_init[(r + 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)))
    let S_init : Set R3 := {Qp_init, Vc_init, Qn_init}
    change convexHull ℝ _ ⊆ convexHull ℝ S_init
    have hQp_mem : Qp_init ∈ convexHull ℝ S_init := subset_convexHull ℝ S_init (by simp [S_init])
    have hVc_mem : Vc_init ∈ convexHull ℝ S_init := subset_convexHull ℝ S_init (by simp [S_init])
    have hQn_mem : Qn_init ∈ convexHull ℝ S_init := subset_convexHull ℝ S_init (by simp [S_init])
    apply convexHull_min _ (convex_convexHull ℝ S_init)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hvc_eq : V_rot[idx.val]'idx.isLt = Vc_init := hReindex q h2 hm1 idx.isLt
    have hprev_idx : (idx.val + V_rot.length - 1) % V_rot.length = q - 1 := by
      change (q + n_G - 1) % n_G = q - 1
      have hsum : q + n_G - 1 = (q - 1) + n_G := by omega
      rw [hsum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hnext_idx : (idx.val + 1) % V_rot.length = q + 1 :=
      Nat.mod_eq_of_lt (by change q + 1 < n_G; omega)
    rcases hz with rfl | rfl | rfl
    · 
      rw [hvc_eq, hGet_eq V_rot _ (q - 1) _ (by change q - 1 < n_G; omega) hprev_idx]
      rcases eq_or_lt_of_le h2 with hq2_eq | hq3
      · 
        have hq_sub1 : q - 1 = 1 := by omega
        rw [hGet_eq V_rot (q - 1) 1 _ (by change 1 < n_G; omega) hq_sub1, hVrot_1]
        have hr_a1 : r = a + 1 := by
          dsimp [r]
          have h1 : a + q - 1 = a + 1 := by omega
          rw [h1]
          exact Nat.mod_eq_of_lt (by omega)
        have hVc_pext : Vc_init = p_ext := by
          dsimp [Vc_init]
          rw [hGet_eq V_init r (a + 1) hr_lt (by change a + 1 < m; omega) hr_a1, hVinit_a1]
        have hr_prev : (r + V_init.length - 1) % V_init.length = a := by
          change (r + m - 1) % m = a
          rw [hr_a1]
          have hsum : (a + 1) + m - 1 = a + m := by omega
          rw [hsum, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hVp_pent :
            V_init[(r + V_init.length - 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)) =
              p_ent := by
          rw [hGet_eq V_init _ a _ (by change a < m; omega) hr_prev, hVinit_a]
        have hQp_val : Qp_init = (1 - ε₀) • p_ext + ε₀ • p_ent := by
          dsimp [Qp_init]
          rw [show V_init[r]'hr_lt = p_ext from hVc_pext, hVp_pent]
        have hcomb : (1 - ε₀) • Vc_init + ε₀ • P₂_G =
            (3 / 4 : ℝ) • Vc_init + (1 / 4 : ℝ) • Qp_init := by
          rw [hVc_pext, hQp_val]
          ext c
          fin_cases c <;> simp [p_ext, p_ent, P₂_G, riserEntryPt, riserExitPt, BraidClosure.mkR3] <;> ring
        rw [hcomb]
        exact (convex_convexHull ℝ S_init) hVc_mem hQp_mem (by norm_num) (by norm_num) (by norm_num)
      · 
        have hq1_rot : V_rot[q - 1]'(by change q - 1 < n_G; omega) =
            V_init[(a + (q - 1) - 1) % m]'(Nat.mod_lt _ hm_pos) :=
          hReindex (q - 1) (by omega) (by omega) _
        have hr_prev : (a + (q - 1) - 1) % m = (r + V_init.length - 1) % V_init.length := by
          change (a + (q - 1) - 1) % m = (r + m - 1) % m
          dsimp [r]
          have h1 : (a + q - 1) % m + m - 1 = (a + q - 1) % m + (m - 1) := by omega
          rw [h1, Nat.mod_add_mod]
          have h2 : a + q - 1 + (m - 1) = (a + (q - 1) - 1) + m := by omega
          rw [h2, Nat.add_mod_right]
        rw [hq1_rot, hGet_eq V_init _ ((r + V_init.length - 1) % V_init.length) _ _ hr_prev]
        exact hQp_mem
    · 
      rw [hvc_eq]
      exact hVc_mem
    · 
      rw [hvc_eq, hGet_eq V_rot _ (q + 1) _ (by change q + 1 < n_G; omega) hnext_idx]
      rcases lt_or_eq_of_le hm1 with hqm_lt | hqm_eq
      · 
        have hq1_rot : V_rot[q + 1]'(by change q + 1 < n_G; omega) =
            V_init[(a + (q + 1) - 1) % m]'(Nat.mod_lt _ hm_pos) :=
          hReindex (q + 1) (by omega) (by omega) _
        have hr_next : (a + (q + 1) - 1) % m = (r + 1) % V_init.length := by
          change (a + (q + 1) - 1) % m = (r + 1) % m
          dsimp [r]
          rw [Nat.mod_add_mod]
          congr 1
          omega
        rw [hq1_rot, hGet_eq V_init _ ((r + 1) % V_init.length) _ _ hr_next]
        exact hQn_mem
      · 
        have hq_add1 : q + 1 = m + 2 := by omega
        rw [hGet_eq V_rot (q + 1) (m + 2) _ (by change m + 2 < n_G; omega) hq_add1, hVrot_m2]
        have hr_a : r = a := by
          dsimp [r]
          have hsum : a + q - 1 = a + m := by dsimp [q]; omega
          rw [hsum, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hVc_pent : Vc_init = p_ent := by
          dsimp [Vc_init]
          rw [hGet_eq V_init r a hr_lt (by change a < m; omega) hr_a, hVinit_a]
        have hr_next : (r + 1) % V_init.length = a + 1 := by
          change (r + 1) % m = a + 1
          rw [hr_a]
          exact Nat.mod_eq_of_lt (by omega)
        have hVn_pext :
            V_init[(r + 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr_lt)) = p_ext := by
          rw [hGet_eq V_init _ (a + 1) _ (by change a + 1 < m; omega) hr_next, hVinit_a1]
        have hQn_val : Qn_init = (1 - ε₀) • p_ent + ε₀ • p_ext := by
          dsimp [Qn_init]
          rw [show V_init[r]'hr_lt = p_ent from hVc_pent, hVn_pext]
        have hcomb : (1 - ε₀) • Vc_init + ε₀ • P₁_G =
            (3 / 4 : ℝ) • Vc_init + (1 / 4 : ℝ) • Qn_init := by
          rw [hVc_pent, hQn_val]
          ext c
          fin_cases c <;> simp [p_ext, p_ent, P₁_G, riserEntryPt, riserExitPt, BraidClosure.mkR3] <;> ring
        rw [hcomb]
        exact (convex_convexHull ℝ S_init) hVc_mem hQn_mem (by norm_num) (by norm_num) (by norm_num)

  
  
  
  let M_B0 : R3 := q4096ToR3 (-2470, -896, 0)
  let C_cyl : Set R3 :=
    {w : R3 | (w 0) ^ 2 + (w 1) ^ 2 ≤ (8 / 1024 : ℝ) ^ 2 ∧ |w 2| ≤ 16 / 1024}
  have hSegZ0 : ∀ p ∈ segment ℝ M_G0 M_B0, p 2 = 0 := by
    intro p hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨t, _, rfl⟩
    simp [M_G0, M_B0, q4096ToR3, BraidClosure.mkR3]
  have hBox_mink : eqRibbonThickBox gx gy =
      (fun q : R3 × R3 => q.1 + q.2) '' (segment ℝ M_G0 M_B0 ×ˢ C_cyl) := by
    ext x
    constructor
    · rintro ⟨hx2, p, hp, hxy⟩
      have hp2 : p 2 = 0 := hSegZ0 p hp
      refine ⟨(p, x - p), ⟨hp, ?_⟩, add_sub_cancel p x⟩
      dsimp [C_cyl]
      simp only [PiLp.sub_apply, hp2, sub_zero]
      exact ⟨hxy, hx2⟩
    · rintro ⟨⟨p, w⟩, ⟨hp, hwxy, hw2⟩, rfl⟩
      have hp2 : p 2 = 0 := hSegZ0 p hp
      refine ⟨?_, p, hp, ?_⟩
      · simp only [PiLp.add_apply, hp2, zero_add]
        exact hw2
      · simp only [PiLp.add_apply, add_sub_cancel_left]
        exact hwxy
  have hContCoord : ∀ j : Fin 3, Continuous (fun w : R3 => w j) :=
    fun j => (inscribedProjR3 j).continuous
  have hClosed_C : IsClosed C_cyl := by
    change IsClosed ({w : R3 | (w 0) ^ 2 + (w 1) ^ 2 ≤ (8 / 1024 : ℝ) ^ 2} ∩
      {w : R3 | |w 2| ≤ 16 / 1024})
    exact (isClosed_le (((hContCoord 0).pow 2).add ((hContCoord 1).pow 2)) continuous_const).inter
      (isClosed_le (hContCoord 2).abs continuous_const)
  have hSub_ball : C_cyl ⊆ Metric.closedBall (0 : R3) 1 := by
    intro w ⟨hwxy, hw2⟩
    rw [Metric.mem_closedBall, dist_zero_right,
        PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h2sq : (w 2) ^ 2 ≤ (16 / 1024 : ℝ) ^ 2 := by
      have habs : |w 2| ^ 2 ≤ (16 / 1024 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hw2 2
      rwa [sq_abs] at habs
    exact Real.sqrt_le_one.mpr (by linarith)
  have hComp_C : IsCompact C_cyl :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) hClosed_C hSub_ball
  have hComp_seg : ∀ u_pt w_pt : R3, IsCompact (segment ℝ u_pt w_pt) := by
    intro u_pt w_pt
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hComp_tri : ∀ a_pt b_pt c_pt : R3,
      IsCompact (convexHull ℝ ({a_pt, b_pt, c_pt} : Set R3)) := by
    intro a_pt b_pt c_pt
    let ϕ_tri : ℝ × ℝ → R3 := fun p =>
      (1 - p.1) • a_pt + p.1 • ((1 - p.2) • b_pt + p.2 • c_pt)
    let Sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hϕ_cont : Continuous ϕ_tri :=
      (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul
          (((continuous_const.sub continuous_snd).smul continuous_const).add
            (continuous_snd.smul continuous_const))))
    have hHull_eq : convexHull ℝ ({a_pt, b_pt, c_pt} : Set R3) = ϕ_tri '' Sq := by
      apply Set.Subset.antisymm
      · have hConv_img : Convex ℝ (ϕ_tri '' Sq) := by
          rintro _ ⟨⟨t₁, s₁⟩, ⟨⟨ht₁0, ht₁1⟩, ⟨hs₁0, hs₁1⟩⟩, rfl⟩
                 _ ⟨⟨t₂, s₂⟩, ⟨⟨ht₂0, ht₂1⟩, ⟨hs₂0, hs₂1⟩⟩, rfl⟩ u_w v_w hu_w hv_w huv
          let t_new : ℝ := u_w * t₁ + v_w * t₂
          have ht_nonneg : 0 ≤ t_new := by dsimp [t_new]; nlinarith
          have ht_le1 : t_new ≤ 1 := by dsimp [t_new]; nlinarith
          rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
          · have hut1 : u_w * t₁ = 0 := by dsimp [t_new] at ht0; nlinarith
            have hvt2 : v_w * t₂ = 0 := by dsimp [t_new] at ht0; nlinarith
            refine ⟨(0, 0), ⟨⟨le_refl 0, zero_le_one⟩, ⟨le_refl 0, zero_le_one⟩⟩, ?_⟩
            have hx_eq : u_w • ϕ_tri (t₁, s₁) = u_w • a_pt := by
              dsimp [ϕ_tri]
              rw [smul_add, smul_smul, smul_smul, hut1, zero_smul, add_zero,
                  show u_w * (1 - t₁) = u_w by linarith]
            have hy_eq : v_w • ϕ_tri (t₂, s₂) = v_w • a_pt := by
              dsimp [ϕ_tri]
              rw [smul_add, smul_smul, smul_smul, hvt2, zero_smul, add_zero,
                  show v_w * (1 - t₂) = v_w by linarith]
            have h00 : ϕ_tri (0, 0) = a_pt := by dsimp [ϕ_tri]; simp
            rw [h00, hx_eq, hy_eq, ← add_smul, huv, one_smul]
          · have ht_ne : t_new ≠ 0 := ne_of_gt ht_pos
            let s_new : ℝ := (u_w * t₁ * s₁ + v_w * t₂ * s₂) / t_new
            have hs_nonneg : 0 ≤ s_new :=
              div_nonneg (by positivity) (le_of_lt ht_pos)
            have h_ut1 : u_w * t₁ * s₁ ≤ u_w * t₁ := by
              have h0 : 0 ≤ u_w * t₁ := mul_nonneg hu_w ht₁0
              have h1 : s₁ ≤ 1 := hs₁1
              nlinarith
            have h_vt2 : v_w * t₂ * s₂ ≤ v_w * t₂ := by
              have h0 : 0 ≤ v_w * t₂ := mul_nonneg hv_w ht₂0
              have h1 : s₂ ≤ 1 := hs₂1
              nlinarith
            have hs_le1 : s_new ≤ 1 :=
              (div_le_one ht_pos).mpr (by dsimp [t_new]; linarith)
            refine ⟨(t_new, s_new), ⟨⟨le_of_lt ht_pos, ht_le1⟩, ⟨hs_nonneg, hs_le1⟩⟩, ?_⟩
            have hv_eq : v_w = 1 - u_w := by linarith
            dsimp [ϕ_tri, s_new, t_new] at ht_ne ⊢
            ext idx_c
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [hv_eq] at ht_ne ⊢
            field_simp
            ring
        apply convexHull_min _ hConv_img
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · refine ⟨(0, 0), ⟨⟨le_refl 0, zero_le_one⟩, ⟨le_refl 0, zero_le_one⟩⟩, ?_⟩
          dsimp [ϕ_tri]; simp
        · refine ⟨(1, 0), ⟨⟨zero_le_one, le_refl 1⟩, ⟨le_refl 0, zero_le_one⟩⟩, ?_⟩
          dsimp [ϕ_tri]; simp
        · refine ⟨(1, 1), ⟨⟨zero_le_one, le_refl 1⟩, ⟨zero_le_one, le_refl 1⟩⟩, ?_⟩
          dsimp [ϕ_tri]; simp
      · rintro _ ⟨⟨t, s⟩, ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
        let S3 : Set R3 := {a_pt, b_pt, c_pt}
        have ha_m : a_pt ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (Or.inl rfl)
        have hb_m : b_pt ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (Or.inr (Or.inl rfl))
        have hc_m : c_pt ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (Or.inr (Or.inr rfl))
        have hbc_m : (1 - s) • b_pt + s • c_pt ∈ convexHull ℝ S3 :=
          (convex_convexHull ℝ S3) hb_m hc_m (by linarith) hs0 (by ring)
        exact (convex_convexHull ℝ S3) ha_m hbc_m (by linarith) ht0 (by ring)
    rw [hHull_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image hϕ_cont

  have hComp_seg0 : IsCompact (segment ℝ M_G0 M_B0) := hComp_seg M_G0 M_B0
  have hComp_Box : IsCompact (eqRibbonThickBox gx gy) := by
    rw [hBox_mink]
    exact (hComp_seg0.prod hComp_C).image continuous_add
  have hNonemp_Box : (eqRibbonThickBox gx gy).Nonempty := by
    refine ⟨M_G0, ?_, M_G0, left_mem_segment ℝ M_G0 M_B0, ?_⟩
    · simp [M_G0, BraidClosure.mkR3]; norm_num
    · simp; positivity

  let S_bad : Set (Fin V_init.length) := {i : Fin V_init.length | i.val ≠ L₁.length}
  let K_out : Set R3 :=
    (⋃ k : Fin V_init.length, cornerTri V_init ε₀ k) ∪
    (⋃ i ∈ S_bad,
      segment ℝ (V_init[i.val]'i.isLt)
        (V_init[(i.val + 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
  have hComp_K1 : IsCompact (⋃ k : Fin V_init.length, cornerTri V_init ε₀ k) := by
    apply isCompact_iUnion
    intro k
    unfold cornerTri
    exact hComp_tri _ _ _
  have hComp_K2 : IsCompact
      (⋃ i ∈ S_bad,
        segment ℝ (V_init[i.val]'i.isLt)
          (V_init[(i.val + 1) % V_init.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    apply Set.Finite.isCompact_biUnion (Set.toFinite S_bad)
    intro i _
    exact hComp_seg _ _
  have hComp_Kout : IsCompact K_out := hComp_K1.union hComp_K2
  have hNonemp_Kout : K_out.Nonempty := by
    let k0 : Fin V_init.length := ⟨0, hm_pos⟩
    have hv0_mem : V_init[0]'hm_pos ∈ cornerTri V_init ε₀ k0 :=
      subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    exact ⟨V_init[0]'hm_pos, Or.inl (Set.mem_iUnion.mpr ⟨k0, hv0_mem⟩)⟩
  have hDisj_Kout : Disjoint K_out (eqRibbonThickBox gx gy) :=
    (Set.disjoint_iUnion_left.mpr hDisj_tri).union_left
      (Set.disjoint_iUnion₂_left.mpr (fun i hi => hDisj_seg i hi))
  obtain ⟨⟨y₀, z₀⟩, ⟨hy₀_mem, hz₀_mem⟩, hMin_dist⟩ :=
    (hComp_Kout.prod hComp_Box).exists_isMinOn (hNonemp_Kout.prod hNonemp_Box)
      (continuous_fst.sub continuous_snd).norm.continuousOn
  let η₁ : ℝ := ‖y₀ - z₀‖
  have hη₁_pos : 0 < η₁ := by
    apply norm_sub_pos_iff.mpr
    intro heq
    subst heq
    exact Set.disjoint_left.mp hDisj_Kout hy₀_mem hz₀_mem
  have hSep_Kout : ∀ y ∈ K_out, ∀ x : R3, ‖x - y‖ < η₁ → x ∉ eqRibbonThickBox gx gy := by
    intro y hy x hlt hx_box
    have hle : η₁ ≤ ‖y - x‖ := isMinOn_iff.mp hMin_dist (y, x) ⟨hy, hx_box⟩
    rw [norm_sub_rev] at hle
    linarith
  have hSep_rot_tri : ∀ (idx : Fin V_rot.length), 2 ≤ idx.val → idx.val ≤ m + 1 →
      ∀ y ∈ cornerTri V_rot ε₀ idx, ∀ x : R3, ‖x - y‖ < η₁ → x ∉ eqRibbonThickBox gx gy := by
    intro idx h2 hm1 y hy x hlt
    obtain ⟨k_init, hsub⟩ := hHullMap idx h2 hm1
    exact hSep_Kout y (Or.inl (Set.mem_iUnion.mpr ⟨k_init, hsub hy⟩)) x hlt
  have hSep_rot_seg : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjm : j ≤ m) (hj : j < V_rot.length),
      ∀ y ∈ segment ℝ (V_rot[j]'hj) (V_rot[(j + 1) % n_G]'(Nat.mod_lt _ hnG_pos)),
      ∀ x : R3, ‖x - y‖ < η₁ → x ∉ eqRibbonThickBox gx gy := by
    intro j hj2 hjm hj y hy x hlt
    obtain ⟨i_init, hi_ne, hseg_eq⟩ := hSegMap j hj2 hjm hj
    rw [hseg_eq] at hy
    exact hSep_Kout y (Or.inr (Set.mem_biUnion hi_ne hy)) x hlt

  
  
  
  have hd_0_in : M_G0 - P₁_G = d_col := by
    ext c; fin_cases c <;> simp [M_G0, P₁_G, d_col, BraidClosure.mkR3]
  have hd_0_out : P₂_G - M_G0 = d_col := by
    ext c; fin_cases c <;> simp [P₂_G, M_G0, d_col, BraidClosure.mkR3]
  have hd_1_out : p_ext - P₂_G = d_col := by
    ext c; fin_cases c
    · simp [p_ext, P₂_G, d_col, riserExitPt, BraidClosure.mkR3]
    · simp [p_ext, P₂_G, d_col, riserExitPt, BraidClosure.mkR3]
    · simp [p_ext, P₂_G, d_col, riserExitPt, BraidClosure.mkR3]; ring
  have hd_m2_in : P₁_G - p_ent = d_col := by
    ext c; fin_cases c
    · simp [P₁_G, p_ent, d_col, riserEntryPt, BraidClosure.mkR3]
    · simp [P₁_G, p_ent, d_col, riserEntryPt, BraidClosure.mkR3]
    · simp [P₁_G, p_ent, d_col, riserEntryPt, BraidClosure.mkR3]; ring
  have hAbs_eps : |ε_s| = 1 := by
    rcases hEps with rfl | rfl <;> norm_num
  have hd_col_2 : d_col 2 = -ε_s * (80 / 1024 : ℝ) := by simp [d_col, BraidClosure.mkR3]
  have hMG0_2 : M_G0 2 = 0 := by simp [M_G0, BraidClosure.mkR3]
  have hP2_2 : P₂_G 2 = -ε_s * (80 / 1024 : ℝ) := by simp [P₂_G, BraidClosure.mkR3]
  have hP1_2 : P₁_G 2 = ε_s * (80 / 1024 : ℝ) := by simp [P₁_G, BraidClosure.mkR3]
  have hpext_2 : p_ext 2 = -ε_s * (160 / 1024 : ℝ) := by simp [p_ext, riserExitPt, BraidClosure.mkR3]
  have hpent_2 : p_ent 2 = ε_s * (160 / 1024 : ℝ) := by simp [p_ent, riserEntryPt, BraidClosure.mkR3]
  have hAbs_eps_scale : ∀ c : ℝ, 0 ≤ c → |ε_s * c| = c ∧ |-ε_s * c| = c := by
    intro c hc
    constructor
    · rw [abs_mul, hAbs_eps, one_mul, abs_of_nonneg hc]
    · rw [abs_mul, abs_neg, hAbs_eps, one_mul, abs_of_nonneg hc]

  constructor
  · 
    intro φ ⟨hφ_lo, hφ_hi⟩
    set s : ℝ := (n_G : ℝ) * φ / (2 * Real.pi)
    have h2δ_s : (n_G : ℝ) * (2 * δ₁) / (2 * Real.pi) = 8 / 35 := by
      dsimp [δ₁]
      field_simp
    have hs_lo : -(8 / 35 : ℝ) ≤ s := by
      have hm : (n_G : ℝ) * (-(2 * δ₁)) / (2 * Real.pi) ≤ (n_G : ℝ) * φ / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_lo (le_of_lt hnG_real_pos))
          (le_of_lt h2pi_pos)
      have hneg : (n_G : ℝ) * (-(2 * δ₁)) / (2 * Real.pi) = -(8 / 35 : ℝ) := by
        calc (n_G : ℝ) * (-(2 * δ₁)) / (2 * Real.pi)
            = -((n_G : ℝ) * (2 * δ₁) / (2 * Real.pi)) := by ring
          _ = -(8 / 35 : ℝ) := by rw [h2δ_s]
      rwa [hneg] at hm
    have hs_hi : s ≤ 8 / 35 := by
      have hm : (n_G : ℝ) * φ / (2 * Real.pi) ≤ (n_G : ℝ) * (2 * δ₁) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_hi (le_of_lt hnG_real_pos))
          (le_of_lt h2pi_pos)
      rwa [h2δ_s] at hm
    have hk0 : Int.floor (s + 1 / 2) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp; linarith, by simp; linarith⟩
    obtain ⟨_, _, hLin, _, _, _⟩ := hCell_rot φ
    have hidx0 : ((Int.floor (s + 1 / 2) % (n_G : ℤ)).toNat) = 0 := by
      rw [hk0]; simp
    have hu_eq : s - (Int.floor (s + 1 / 2) : ℝ) = s := by
      rw [hk0]; simp
    have h0_prev : (0 + n_G - 1) % n_G = m + 2 := by
      have h1 : 0 + n_G - 1 = m + 2 := by omega
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    have h0_curr : 0 % n_G = 0 := Nat.zero_mod n_G
    have h0_next : (0 + 1) % n_G = 1 := Nat.mod_eq_of_lt (by omega)
    have hvp : V_rot[((Int.floor (s + 1 / 2) % (n_G : ℤ)).toNat + n_G - 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₁_G := by
      rw [hGet_eq V_rot _ (m + 2) _ (by change m + 2 < n_G; omega) (by rw [hidx0, h0_prev])]
      exact hVrot_m2 _
    have hvc : V_rot[((Int.floor (s + 1 / 2) % (n_G : ℤ)).toNat) % n_G]'(Nat.mod_lt _ hnG_pos) = M_G0 := by
      rw [hGet_eq V_rot _ 0 _ (by change 0 < n_G; omega) (by rw [hidx0, h0_curr])]
      exact hVrot_0 _
    have hvn : V_rot[((Int.floor (s + 1 / 2) % (n_G : ℤ)).toNat + 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₂_G := by
      rw [hGet_eq V_rot _ 1 _ (by change 1 < n_G; omega) (by rw [hidx0, h0_next])]
      exact hVrot_1 _
    rw [hvp, hvc, hvn, hu_eq, hd_0_in, hd_0_out] at hLin
    rw [hLin rfl]
    dsimp [M_G0, d_col, s]
    rw [smul_smul]
    congr 1
    have hsc : (n_G : ℝ) * φ / (2 * Real.pi) = φ * ((n_G : ℝ) / (2 * Real.pi)) := by ring
    rw [hsc]

  · 
    let η_out : ℝ := min η₁ (1 / 1024 : ℝ)
    refine ⟨η_out, lt_min hη₁_pos (by norm_num), ?_⟩
    intro θ ⟨hθ_lo, hθ_hi⟩ x hx_dist
    have hx_lt_η₁ : ‖x - smoothCornerRound V_rot ε₀ θ‖ < η₁ :=
      lt_of_lt_of_le hx_dist (min_le_left _ _)
    have hx_lt_1024 : ‖x - smoothCornerRound V_rot ε₀ θ‖ < 1 / 1024 :=
      lt_of_lt_of_le hx_dist (min_le_right _ _)
    set y : R3 := smoothCornerRound V_rot ε₀ θ
    have hAlt : (13 / 1024 : ℝ) < |y 2| → (12 / 1024 : ℝ) < |x 2| := by
      intro hy2
      have hcoord : |x 2 - y 2| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2
      have htri : |y 2| - |x 2| ≤ |x 2 - y 2| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub (y 2) (x 2)
      linarith

    obtain ⟨hidx_lt, ⟨hu_lo, hu_hi⟩, hLin, hIn, hOut, hMid⟩ := hCell_rot θ
    set s : ℝ := (n_G : ℝ) * θ / (2 * Real.pi)
    set k : ℤ := Int.floor (s + 1 / 2)
    set u : ℝ := s - (k : ℝ)
    set idx : ℕ := (k % (n_G : ℤ)).toNat
    have h32δ_lo : (n_G : ℝ) * ((3 / 2) * δ₁) / (2 * Real.pi) = 6 / 35 := by
      dsimp [δ₁]; field_simp; ring
    have h32δ_hi : (n_G : ℝ) * (2 * Real.pi - (3 / 2) * δ₁) / (2 * Real.pi) = (n_G : ℝ) - 6 / 35 := by
      dsimp [δ₁]; field_simp; ring
    have hs_lo : (6 / 35 : ℝ) ≤ s := by
      have hm : (n_G : ℝ) * ((3 / 2) * δ₁) / (2 * Real.pi) ≤ (n_G : ℝ) * θ / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_lo (le_of_lt hnG_real_pos))
          (le_of_lt h2pi_pos)
      rwa [h32δ_lo] at hm
    have hs_hi : s ≤ (n_G : ℝ) - 6 / 35 := by
      have hm : (n_G : ℝ) * θ / (2 * Real.pi) ≤
          (n_G : ℝ) * (2 * Real.pi - (3 / 2) * δ₁) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_hi (le_of_lt hnG_real_pos))
          (le_of_lt h2pi_pos)
      rwa [h32δ_hi] at hm
    have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (by linarith)
    have hk_lt_succ : k < (n_G : ℤ) + 1 := by
      rw [Int.floor_lt]
      push_cast
      linarith
    let k_N : ℕ := k.toNat
    have hkN_castZ : (k_N : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
    have hkN_castR : (k_N : ℝ) = (k : ℝ) := by exact_mod_cast hkN_castZ
    have hkN_le : k_N ≤ m + 3 := by omega

    have h0_prev : (0 + n_G - 1) % n_G = m + 2 := by
      have h1 : 0 + n_G - 1 = m + 2 := by omega
      rw [h1]; exact Nat.mod_eq_of_lt (by omega)
    have h0_curr : 0 % n_G = 0 := Nat.zero_mod n_G
    have h0_next : (0 + 1) % n_G = 1 := Nat.mod_eq_of_lt (by omega)

    rcases eq_or_lt_of_le (Nat.zero_le k_N) with hk0 | hk_pos
    · 
      have hk_eq0 : k = 0 := by omega
      have hidx0 : idx = 0 := by dsimp [idx]; rw [hk_eq0]; simp
      have hu_ge : (6 / 35 : ℝ) ≤ u := by
        dsimp [u]; rw [hk_eq0]; simp; exact hs_lo
      have hvp : V_rot[(idx + n_G - 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₁_G := by
        rw [hGet_eq V_rot ((idx + n_G - 1) % n_G) (m + 2) _ (by change m + 2 < n_G; omega) (by rw [hidx0, h0_prev])]
        exact hVrot_m2 _
      have hvc : V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos) = M_G0 := by
        rw [hGet_eq V_rot (idx % n_G) 0 _ (by change 0 < n_G; omega) (by rw [hidx0, h0_curr])]
        exact hVrot_0 _
      have hvn : V_rot[(idx + 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₂_G := by
        rw [hGet_eq V_rot ((idx + 1) % n_G) 1 _ (by change 1 < n_G; omega) (by rw [hidx0, h0_next])]
        exact hVrot_1 _
      rw [hvp, hvc, hvn, hd_0_in, hd_0_out] at hLin
      have hy_eq : y = M_G0 + u • d_col := hLin rfl
      have hy2_val : y 2 = -ε_s * (u * (80 / 1024 : ℝ)) := by
        rw [hy_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMG0_2, hd_col_2]; ring
      have hy2 : |y 2| = u * (80 / 1024 : ℝ) := by
        rw [hy2_val]; exact (hAbs_eps_scale _ (by linarith)).2
      exact Or.inr (hAlt (by linarith))

    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk_ge2
      · 
        have hk_eq1 : k = 1 := by omega
        have hidx1 : idx = 1 := by
          dsimp [idx]
          rw [hk_eq1, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hnG_ge6.trans_lt' (by norm_num))]
          rfl
        have h1_prev : (1 + n_G - 1) % n_G = 0 := by
          have h1 : 1 + n_G - 1 = n_G := by omega
          rw [h1, Nat.mod_self]
        have h1_curr : 1 % n_G = 1 := Nat.mod_eq_of_lt (by omega)
        have h1_next : (1 + 1) % n_G = 2 := Nat.mod_eq_of_lt (by omega)
        have hvp : V_rot[(idx + n_G - 1) % n_G]'(Nat.mod_lt _ hnG_pos) = M_G0 := by
          rw [hGet_eq V_rot ((idx + n_G - 1) % n_G) 0 _ (by change 0 < n_G; omega) (by rw [hidx1, h1_prev])]
          exact hVrot_0 _
        have hvc : V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos) = P₂_G := by
          rw [hGet_eq V_rot (idx % n_G) 1 _ (by change 1 < n_G; omega) (by rw [hidx1, h1_curr])]
          exact hVrot_1 _
        have hvn : V_rot[(idx + 1) % n_G]'(Nat.mod_lt _ hnG_pos) = p_ext := by
          rw [hGet_eq V_rot ((idx + 1) % n_G) 2 _ (by change 2 < n_G; omega) (by rw [hidx1, h1_next])]
          exact hVrot_2 _
        rw [hvp, hvc, hvn, hd_0_out, hd_1_out] at hLin
        have hy_eq : y = P₂_G + u • d_col := hLin rfl
        have hy2_val : y 2 = -ε_s * ((1 + u) * (80 / 1024 : ℝ)) := by
          rw [hy_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hP2_2, hd_col_2]; ring
        have hy2 : |y 2| = (1 + u) * (80 / 1024 : ℝ) := by
          rw [hy2_val]; exact (hAbs_eps_scale _ (by linarith)).2
        exact Or.inr (hAlt (by linarith))

      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_ge2) with hk2 | hk_ge3
        · 
          have hk_eq2 : k = 2 := by omega
          have hidx2 : idx = 2 := by
            dsimp [idx]
            rw [hk_eq2, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (show 2 < n_G by omega))]
            rfl
          rcases le_or_gt u (-ε₀) with hu_neg | hu_gt_neg
          · have h2_prev : (2 + n_G - 1) % n_G = 1 := by
              have h1 : 2 + n_G - 1 = 1 + n_G := by omega
              rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
            have h2_curr : 2 % n_G = 2 := Nat.mod_eq_of_lt (by omega)
            have hvp : V_rot[(idx + n_G - 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₂_G := by
              rw [hGet_eq V_rot ((idx + n_G - 1) % n_G) 1 _ (by change 1 < n_G; omega) (by rw [hidx2, h2_prev])]
              exact hVrot_1 _
            have hvc : V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos) = p_ext := by
              rw [hGet_eq V_rot (idx % n_G) 2 _ (by change 2 < n_G; omega) (by rw [hidx2, h2_curr])]
              exact hVrot_2 _
            have hy_eq : y = p_ext + u • d_col := by
              have h1 := (hIn hu_neg).1
              rw [hvp, hvc, hd_1_out] at h1
              exact h1
            have hy2_val : y 2 = -ε_s * ((2 + u) * (80 / 1024 : ℝ)) := by
              rw [hy_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpext_2, hd_col_2]; ring
            have hy2 : |y 2| = (2 + u) * (80 / 1024 : ℝ) := by
              rw [hy2_val]; exact (hAbs_eps_scale _ (by linarith)).2
            exact Or.inr (hAlt (by linarith))
          · rcases le_or_gt ε₀ u with hu_pos | hu_lt_pos
            · have hy_seg := (hOut hu_pos).2
              have h2_curr : idx % n_G = 2 := by rw [hidx2]; exact Nat.mod_eq_of_lt (by omega)
              have hvc_eq : V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos) =
                  V_rot[2]'(by change 2 < n_G; omega) :=
                hGet_eq V_rot (idx % n_G) 2 _ _ h2_curr
              have hvn_eq : V_rot[(idx + 1) % n_G]'(Nat.mod_lt _ hnG_pos) =
                  V_rot[(2 + 1) % n_G]'(Nat.mod_lt _ hnG_pos) :=
                hGet_eq V_rot ((idx + 1) % n_G) ((2 + 1) % n_G) _ _ (by rw [hidx2])
              rw [hvc_eq, hvn_eq] at hy_seg
              exact Or.inl (hSep_rot_seg 2 (le_refl 2) (by omega) _ y hy_seg x hx_lt_η₁)
            · have hy_tri := hMid (le_of_lt hu_gt_neg) (le_of_lt hu_lt_pos)
              exact Or.inl (hSep_rot_tri ⟨idx, hidx_lt⟩
                (show 2 ≤ idx by omega) (show idx ≤ m + 1 by omega) y hy_tri x hx_lt_η₁)

        · rcases le_or_gt k_N m with hkm | hk_gt_m
          · 
            have hidx_eq : idx = k_N := by
              dsimp [idx]
              rw [← hkN_castZ, Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show k_N < n_G by omega)),
                  Int.toNat_natCast]
            rcases le_or_gt u (-ε₀) with hu_neg | hu_gt_neg
            · have hy_seg := (hIn hu_neg).2
              have hprev_eq : (idx + n_G - 1) % n_G = k_N - 1 := by
                rw [hidx_eq]
                have h1 : k_N + n_G - 1 = (k_N - 1) + n_G := by omega
                rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
              have hcurr_eq : idx % n_G = ((k_N - 1) + 1) % n_G := by
                rw [hidx_eq]
                congr 1; omega
              rw [hGet_eq V_rot ((idx + n_G - 1) % n_G) (k_N - 1) _ (by change k_N - 1 < n_G; omega) hprev_eq,
                  hGet_eq V_rot (idx % n_G) (((k_N - 1) + 1) % n_G) _ (Nat.mod_lt _ hnG_pos) hcurr_eq] at hy_seg
              exact Or.inl (hSep_rot_seg (k_N - 1) (by omega) (by omega) _ y hy_seg x hx_lt_η₁)
            · rcases le_or_gt ε₀ u with hu_pos | hu_lt_pos
              · have hy_seg := (hOut hu_pos).2
                have hcurr_eq : idx % n_G = k_N := by
                  rw [hidx_eq]; exact Nat.mod_eq_of_lt (by omega)
                rw [hGet_eq V_rot (idx % n_G) k_N _ (by change k_N < n_G; omega) hcurr_eq,
                    hGet_eq V_rot ((idx + 1) % n_G) ((k_N + 1) % n_G) _ (Nat.mod_lt _ hnG_pos) (by rw [hidx_eq])] at hy_seg
                exact Or.inl (hSep_rot_seg k_N (by omega) hkm _ y hy_seg x hx_lt_η₁)
              · have hy_tri := hMid (le_of_lt hu_gt_neg) (le_of_lt hu_lt_pos)
                exact Or.inl (hSep_rot_tri ⟨idx, hidx_lt⟩
                  (show 2 ≤ idx by omega) (show idx ≤ m + 1 by omega) y hy_tri x hx_lt_η₁)

          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_gt_m) with hkm1 | hk_ge_m2
            · 
              have hidx_eq : idx = m + 1 := by
                dsimp [idx]
                rw [← hkN_castZ, ← hkm1,
                    Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show m + 1 < n_G by omega)),
                    Int.toNat_natCast]
              rcases le_or_gt u (-ε₀) with hu_neg | hu_gt_neg
              · have hy_seg := (hIn hu_neg).2
                have hprev_eq : (idx + n_G - 1) % n_G = m := by
                  rw [hidx_eq]
                  have h1 : m + 1 + n_G - 1 = m + n_G := by omega
                  rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                rw [hGet_eq V_rot ((idx + n_G - 1) % n_G) m _ (by change m < n_G; omega) hprev_eq,
                    hGet_eq V_rot (idx % n_G) ((m + 1) % n_G) _ (Nat.mod_lt _ hnG_pos) (by rw [hidx_eq])] at hy_seg
                exact Or.inl (hSep_rot_seg m (by omega) (le_refl m) _ y hy_seg x hx_lt_η₁)
              · rcases le_or_gt ε₀ u with hu_pos | hu_lt_pos
                · have hm1_curr : idx % n_G = m + 1 := by
                    rw [hidx_eq]; exact Nat.mod_eq_of_lt (by omega)
                  have hm1_next : (idx + 1) % n_G = m + 2 := by
                    rw [hidx_eq]; exact Nat.mod_eq_of_lt (by omega)
                  have hvc : V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos) = p_ent := by
                    rw [hGet_eq V_rot (idx % n_G) (m + 1) _ (by change m + 1 < n_G; omega) hm1_curr]
                    exact hVrot_m1 _
                  have hvn : V_rot[(idx + 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₁_G := by
                    rw [hGet_eq V_rot ((idx + 1) % n_G) (m + 2) _ (by change m + 2 < n_G; omega) hm1_next]
                    exact hVrot_m2 _
                  have hy_eq : y = p_ent + u • d_col := by
                    have h1 := (hOut hu_pos).1
                    rw [hvc, hvn, hd_m2_in] at h1
                    exact h1
                  have hy2_val : y 2 = ε_s * ((2 - u) * (80 / 1024 : ℝ)) := by
                    rw [hy_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpent_2, hd_col_2]; ring
                  have hy2 : |y 2| = (2 - u) * (80 / 1024 : ℝ) := by
                    rw [hy2_val]; exact (hAbs_eps_scale _ (by linarith)).1
                  exact Or.inr (hAlt (by linarith))
                · have hy_tri := hMid (le_of_lt hu_gt_neg) (le_of_lt hu_lt_pos)
                  exact Or.inl (hSep_rot_tri ⟨idx, hidx_lt⟩
                    (show 2 ≤ idx by omega) (show idx ≤ m + 1 by omega) y hy_tri x hx_lt_η₁)

            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_ge_m2) with hkm2 | hk_ge_m3
              · 
                have hidx_eq : idx = m + 2 := by
                  dsimp [idx]
                  rw [← hkN_castZ, ← hkm2,
                      Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show m + 2 < n_G by omega)),
                      Int.toNat_natCast]
                have hm2_prev : (idx + n_G - 1) % n_G = m + 1 := by
                  rw [hidx_eq]
                  have h1 : m + 2 + n_G - 1 = (m + 1) + n_G := by omega
                  rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                have hm2_curr : idx % n_G = m + 2 := by
                  rw [hidx_eq]; exact Nat.mod_eq_of_lt (by omega)
                have hm2_next : (idx + 1) % n_G = 0 := by
                  rw [hidx_eq]
                  have h1 : m + 2 + 1 = n_G := by omega
                  rw [h1, Nat.mod_self]
                have hvp : V_rot[(idx + n_G - 1) % n_G]'(Nat.mod_lt _ hnG_pos) = p_ent := by
                  rw [hGet_eq V_rot ((idx + n_G - 1) % n_G) (m + 1) _ (by change m + 1 < n_G; omega) hm2_prev]
                  exact hVrot_m1 _
                have hvc : V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos) = P₁_G := by
                  rw [hGet_eq V_rot (idx % n_G) (m + 2) _ (by change m + 2 < n_G; omega) hm2_curr]
                  exact hVrot_m2 _
                have hvn : V_rot[(idx + 1) % n_G]'(Nat.mod_lt _ hnG_pos) = M_G0 := by
                  rw [hGet_eq V_rot ((idx + 1) % n_G) 0 _ (by change 0 < n_G; omega) hm2_next]
                  exact hVrot_0 _
                rw [hvp, hvc, hvn, hd_m2_in, hd_0_in] at hLin
                have hy_eq : y = P₁_G + u • d_col := hLin rfl
                have hy2_val : y 2 = ε_s * ((1 - u) * (80 / 1024 : ℝ)) := by
                  rw [hy_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hP1_2, hd_col_2]; ring
                have hy2 : |y 2| = (1 - u) * (80 / 1024 : ℝ) := by
                  rw [hy2_val]; exact (hAbs_eps_scale _ (by linarith)).1
                exact Or.inr (hAlt (by linarith))

              · 
                have hkN_eq : k_N = n_G := by omega
                have hk_eq : k = (n_G : ℤ) := by rw [← hkN_castZ, hkN_eq]
                have hidx0 : idx = 0 := by
                  dsimp [idx]
                  rw [hk_eq, Int.emod_self]
                  rfl
                have hu_le : u ≤ -(6 / 35 : ℝ) := by
                  dsimp [u]
                  rw [hk_eq]
                  push_cast
                  linarith
                have hvp : V_rot[(idx + n_G - 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₁_G := by
                  rw [hGet_eq V_rot ((idx + n_G - 1) % n_G) (m + 2) _ (by change m + 2 < n_G; omega) (by rw [hidx0, h0_prev])]
                  exact hVrot_m2 _
                have hvc : V_rot[idx % n_G]'(Nat.mod_lt _ hnG_pos) = M_G0 := by
                  rw [hGet_eq V_rot (idx % n_G) 0 _ (by change 0 < n_G; omega) (by rw [hidx0, h0_curr])]
                  exact hVrot_0 _
                have hvn : V_rot[(idx + 1) % n_G]'(Nat.mod_lt _ hnG_pos) = P₂_G := by
                  rw [hGet_eq V_rot ((idx + 1) % n_G) 1 _ (by change 1 < n_G; omega) (by rw [hidx0, h0_next])]
                  exact hVrot_1 _
                rw [hvp, hvc, hvn, hd_0_in, hd_0_out] at hLin
                have hy_eq : y = M_G0 + u • d_col := hLin rfl
                have hy2_val : y 2 = ε_s * ((-u) * (80 / 1024 : ℝ)) := by
                  rw [hy_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMG0_2, hd_col_2]; ring
                have hy2 : |y 2| = (-u) * (80 / 1024 : ℝ) := by
                  rw [hy2_val]; exact (hAbs_eps_scale _ (by linarith)).1
                exact Or.inr (hAlt (by linarith))


theorem buffered_miter_splice_decomp_and_range (L₁ L₂ : List R3) (gx gy ε_s : ℝ)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hLen_init : 3 ≤ (L₁ ++ [riserEntryPt gx gy ε_s, riserExitPt gx gy ε_s] ++ L₂).length)
    (hL1_ge : (1 / 4 : ℝ) ≤
      inner ℝ (q4096ToR3 (-2470, -896, 0) - BraidClosure.mkR3 gx gy 0)
        (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0)) :
    let V_init := L₁ ++ [riserEntryPt gx gy ε_s, riserExitPt gx gy ε_s] ++ L₂
    let W_buf := fun u : ℝ => L₁ ++ splicedMiterBlockBufferedAt u gx gy ε_s ++ L₂
    (∃ (W_base W_dir : List R3),
      W_base.length = W_dir.length ∧
      ∀ u : ℝ, W_buf u = List.zipWith (fun a b => a + u • b) W_base W_dir) ∧
    (∀ u : ℝ,
      ∃ (A₁ C₁ A₂ C₂ A₃ C₃ A₄ C₄ : R3) (M_core : List R3),
        splicedMiterBlockAt u gx gy ε_s = [A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄] ∧
        splicedMiterBlockBufferedAt u gx gy ε_s =
          [A₁, (1 - (10 / 19 : ℝ)) • A₁ + (10 / 19 : ℝ) • C₁, C₁,
           A₂, (1 - (9 / 19 : ℝ)) • A₂ + (9 / 19 : ℝ) • C₂, C₂] ++ M_core ++
          [A₃, (1 - (10 / 19 : ℝ)) • A₃ + (10 / 19 : ℝ) • C₃, C₃,
           A₄, (1 - (9 / 19 : ℝ)) • A₄ + (9 / 19 : ℝ) • C₄, C₄]) ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      Set.range (smoothCornerRound (W_buf u) (1 / 65536 : ℝ)) ⊆
        (plPolyImage V_init ∪ ⋃ k : Fin V_init.length, cornerTri V_init (1 / 65536 : ℝ) k) ∪
        (eqRibbonThickBox gx gy ∩
          {x : R3 | 0 < inner ℝ (x - q4096ToR3 (-2470, -896, 0)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0)}) ∪
        Set.range (smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ))) :=
by
  intro V_init W_buf
  let ε₀ : ℝ := 1 / 65536
  let M_B0 : R3 := q4096ToR3 (-2470, -896, 0)
  let n_B0 : R3 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
  let d_riser : R3 := q1024ToR3 (3, -4, 320)
  let p_top : R3 := BraidClosure.mkR3 gx gy (160 / 1024 : ℝ)
  let buf_top : R3 := BraidClosure.mkR3 gx gy (80 / 1024 : ℝ)
  let q_top : R3 := BraidClosure.mkR3 gx gy (8 / 1024 : ℝ)
  let q_bot : R3 := BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ)
  let buf_bot : R3 := BraidClosure.mkR3 gx gy (-80 / 1024 : ℝ)
  let p_bot : R3 := BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)
  have hEps0_pos : 0 < ε₀ := by norm_num [ε₀]
  have hEps0_le4 : ε₀ ≤ 1 / 4 := by norm_num [ε₀]
  have hEps0_lt1 : ε₀ < 1 := by norm_num [ε₀]

  
  
  
  have hMkR3_0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := fun _ _ _ => rfl

  have hExtR3 : ∀ {v w : R3}, v 0 = w 0 → v 1 = w 1 → v 2 = w 2 → v = w := by
    intro v w h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hInner3 : ∀ v w : R3, inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    intro v w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hGetEq : ∀ {L_a L_b : List R3} (hL : L_a = L_b) {i j : ℕ} (hij : i = j)
      (hi : i < L_a.length) (hj : j < L_b.length), L_a[i]'hi = L_b[j]'hj := by
    rintro L_a _ rfl i _ rfl _ _
    rfl

  have hAppL : ∀ (A B : List R3) (k : ℕ) (hk : k < A.length) (hab : k < (A ++ B).length),
      (A ++ B)[k]'hab = A[k]'hk := by
    intro A B k hk hab
    simp [List.getElem_append_left hk]

  have hAppR : ∀ (A B : List R3) (k : ℕ) (hk : A.length ≤ k) (hab : k < (A ++ B).length)
      (hb : k - A.length < B.length),
      (A ++ B)[k]'hab = B[k - A.length]'hb := by
    intro A B k hk hab hb
    simp [List.getElem_append_right hk]

  have hHeadD_eq : ∀ (L : List R3) (h0 : 0 < L.length), L.headD 0 = L[0]'h0 := by
    intro L h0
    cases L with
    | nil => simp at h0
    | cons x xs => rfl

  have hConv3 : ∀ {S : Set R3} (hS : Convex ℝ S) {x₁ x₂ x₃ : R3}
      (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S)
      {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
      (hsum : w₁ + w₂ + w₃ = 1),
      w₁ • x₁ + w₂ • x₂ + w₃ • x₃ ∈ S := by
    intro S hS x₁ x₂ x₃ hx₁ hx₂ hx₃ w₁ w₂ w₃ hw₁ hw₂ hw₃ hsum
    by_cases h12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₃1 : w₃ = 1 := by linarith
      rw [hw₁0, hw₂0, hw₃1]
      simp [hx₃]
    · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hm12 : (w₁ / (w₁ + w₂)) • x₁ + (w₂ / (w₁ + w₂)) • x₂ ∈ S :=
        hS hx₁ hx₂ (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le)
          (by rw [← add_div, div_self h12])
      have hfinal := hS hm12 hx₃ h12_pos.le hw₃ hsum
      have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • x₁ + (w₂ / (w₁ + w₂)) • x₂) + w₃ • x₃ =
          w₁ • x₁ + w₂ • x₂ + w₃ • x₃ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
      rwa [← heq]

  
  
  
  have hQ_len : frame10BlueVtQ4096.length = 28 := rfl
  have hM_len : blueMiterInt5.length = 28 := rfl
  have hF10_len : frame10BlueVtVerts.length = 28 := by
    rw [frame10BlueVtVerts, List.length_map, hQ_len]
  have hBMV_len : blueMiterVecs.length = 28 := by
    rw [blueMiterVecs, List.length_map, hM_len]
  have hBu_len : ∀ u : ℝ, (miterOffsetVerts u).length = 28 := by
    intro u
    rw [miterOffsetVerts, List.length_zipWith, hF10_len, hBMV_len, min_self]

  have hBu_eval : ∀ (u : ℝ) (k : ℕ) (hk : k < 28),
      (miterOffsetVerts u)[k]'(by rw [hBu_len u]; exact hk) =
        q4096ToR3 (frame10BlueVtQ4096[k]'(by rw [hQ_len]; exact hk)) +
          u • ((1 / 5 : ℝ) • z3ToR3 (blueMiterInt5[k]'(by rw [hM_len]; exact hk))) := by
    intro u k hk
    unfold miterOffsetVerts frame10BlueVtVerts blueMiterVecs
    simp only [List.getElem_zipWith, List.getElem_map]

  have hBu0 : ∀ u : ℝ,
      (miterOffsetVerts u)[0]'(by rw [hBu_len u]; omega) = M_B0 + u • n_B0 := by
    intro u
    rw [hBu_eval u 0 (by omega)]
    have hq : frame10BlueVtQ4096[0]'(by decide) = (-2470, -896, 0) := rfl
    have hm : blueMiterInt5[0]'(by decide) = (4, 3, 0) := rfl
    rw [hq, hm]
    apply hExtR3 <;>
      simp [M_B0, n_B0, q4096ToR3, z3ToR3, hMkR3_0, hMkR3_1, hMkR3_2,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

  have hBu_head : ∀ u : ℝ, (miterOffsetVerts u).headD 0 = M_B0 + u • n_B0 := by
    intro u
    rw [hHeadD_eq (miterOffsetVerts u) (by rw [hBu_len u]; omega), hBu0 u]

  have hBu1 : ∀ u : ℝ,
      (miterOffsetVerts u)[1]'(by rw [hBu_len u]; omega) =
        (M_B0 + u • n_B0) + (1 / 4 : ℝ) • d_riser := by
    intro u
    rw [hBu_eval u 1 (by omega)]
    have hq : frame10BlueVtQ4096[1]'(by decide) = (-2467, -900, 320) := rfl
    have hm : blueMiterInt5[1]'(by decide) = (4, 3, 0) := rfl
    rw [hq, hm]
    apply hExtR3 <;>
      simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3, hMkR3_0, hMkR3_1, hMkR3_2,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

  have hBu2 : ∀ u : ℝ,
      (miterOffsetVerts u)[2]'(by rw [hBu_len u]; omega) =
        (M_B0 + u • n_B0) + (1 / 2 : ℝ) • d_riser := by
    intro u
    rw [hBu_eval u 2 (by omega)]
    have hq : frame10BlueVtQ4096[2]'(by decide) = (-2464, -904, 640) := rfl
    have hm : blueMiterInt5[2]'(by decide) = (4, 3, 0) := rfl
    rw [hq, hm]
    apply hExtR3 <;>
      simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3, hMkR3_0, hMkR3_1, hMkR3_2,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

  have hBu26 : ∀ u : ℝ,
      (miterOffsetVerts u)[26]'(by rw [hBu_len u]; omega) =
        (M_B0 + u • n_B0) - (1 / 2 : ℝ) • d_riser := by
    intro u
    rw [hBu_eval u 26 (by omega)]
    have hq : frame10BlueVtQ4096[26]'(by decide) = (-2476, -888, -640) := rfl
    have hm : blueMiterInt5[26]'(by decide) = (4, 3, 0) := rfl
    rw [hq, hm]
    apply hExtR3 <;>
      simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3, hMkR3_0, hMkR3_1, hMkR3_2,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

  have hBu27 : ∀ u : ℝ,
      (miterOffsetVerts u)[27]'(by rw [hBu_len u]; omega) =
        (M_B0 + u • n_B0) - (1 / 4 : ℝ) • d_riser := by
    intro u
    rw [hBu_eval u 27 (by omega)]
    have hq : frame10BlueVtQ4096[27]'(by decide) = (-2473, -892, -320) := rfl
    have hm : blueMiterInt5[27]'(by decide) = (4, 3, 0) := rfl
    rw [hq, hm]
    apply hExtR3 <;>
      simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, z3ToR3, hMkR3_0, hMkR3_1, hMkR3_2,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

  have hConj1 : ∃ (W_base W_dir : List R3),
      W_base.length = W_dir.length ∧
      ∀ u : ℝ, W_buf u = List.zipWith (fun a b => a + u • b) W_base W_dir := by
    have hZipZero : ∀ (u : ℝ) (L : List R3),
        List.zipWith (fun a b : R3 => a + u • b) L (L.map fun _ => (0 : R3)) = L := by
      intro u L
      induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, smul_zero, add_zero, ih]
    have hZipRev : ∀ (u : ℝ) (X Y : List R3), X.length = Y.length →
        List.zipWith (fun a b : R3 => a + u • b) X.reverse Y.reverse =
          (List.zipWith (fun a b : R3 => a + u • b) X Y).reverse := by
      intro u X Y hlen
      induction X generalizing Y with
      | nil =>
          cases Y with
          | nil => rfl
          | cons _ _ => simp at hlen
      | cons x xs ih =>
          cases Y with
          | nil => simp at hlen
          | cons y ys =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              simp only [List.reverse_cons, List.zipWith_cons_cons]
              rw [List.zipWith_append (by simp [hlen]), ih ys hlen]
              rfl
    let posBase : List R3 :=
      [p_top, buf_top, q_top, M_B0 + (1 / 40 : ℝ) • d_riser] ++
        (frame10BlueVtVerts.drop 1).take 27 ++
        [M_B0 - (1 / 40 : ℝ) • d_riser, q_bot, buf_bot, p_bot]
    let posDir : List R3 :=
      [(0 : R3), 0, 0, n_B0] ++ (blueMiterVecs.drop 1).take 27 ++ [n_B0, 0, 0, 0]
    have hPosBase_len : posBase.length = 35 := by simp [posBase, hF10_len]
    have hPosDir_len : posDir.length = 35 := by simp [posDir, hBMV_len]
    have hMid27_zip : ∀ u : ℝ,
        ((miterOffsetVerts u).drop 1).take 27 =
          List.zipWith (fun a b : R3 => a + u • b)
            ((frame10BlueVtVerts.drop 1).take 27) ((blueMiterVecs.drop 1).take 27) := by
      intro u
      apply List.ext_getElem
      · simp [hBu_len u, hF10_len, hBMV_len]
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_zipWith]
        unfold miterOffsetVerts
        simp only [List.getElem_zipWith]
    have hBlk_zip : ∀ u : ℝ,
        splicedMiterBlockBufferedAt u gx gy ε_s =
          List.zipWith (fun a b : R3 => a + u • b)
            (if 0 ≤ ε_s then posBase else posBase.reverse)
            (if 0 ≤ ε_s then posDir else posDir.reverse) := by
      intro u
      have hPos_zip :
          [p_top, buf_top, q_top, (M_B0 + u • n_B0) + (1 / 40 : ℝ) • d_riser] ++
              ((miterOffsetVerts u).drop 1).take 27 ++
              [(M_B0 + u • n_B0) - (1 / 40 : ℝ) • d_riser, q_bot, buf_bot, p_bot] =
            List.zipWith (fun a b : R3 => a + u • b) posBase posDir := by
        dsimp only [posBase, posDir]
        rw [List.zipWith_append (by simp [hF10_len, hBMV_len]),
            List.zipWith_append (by simp)]
        rw [← hMid27_zip u]
        simp only [List.zipWith_cons_cons, List.zipWith_nil_left, smul_zero, add_zero]
        have hnt : (M_B0 + u • n_B0) + (1 / 40 : ℝ) • d_riser =
            (M_B0 + (1 / 40 : ℝ) • d_riser) + u • n_B0 := by abel
        have hnb : (M_B0 + u • n_B0) - (1 / 40 : ℝ) • d_riser =
            (M_B0 - (1 / 40 : ℝ) • d_riser) + u • n_B0 := by abel
        rw [hnt, hnb]
      unfold splicedMiterBlockBufferedAt
      simp only [hBu_head u]
      change (if 0 ≤ ε_s then
          [p_top, buf_top, q_top, (M_B0 + u • n_B0) + (1 / 40 : ℝ) • d_riser] ++
            ((miterOffsetVerts u).drop 1).take 27 ++
            [(M_B0 + u • n_B0) - (1 / 40 : ℝ) • d_riser, q_bot, buf_bot, p_bot]
        else
          ([p_top, buf_top, q_top, (M_B0 + u • n_B0) + (1 / 40 : ℝ) • d_riser] ++
            ((miterOffsetVerts u).drop 1).take 27 ++
            [(M_B0 + u • n_B0) - (1 / 40 : ℝ) • d_riser, q_bot, buf_bot, p_bot]).reverse) = _
      split_ifs
      · exact hPos_zip
      · rw [hPos_zip, hZipRev u posBase posDir (by rw [hPosBase_len, hPosDir_len])]
    let W_base : List R3 := L₁ ++ (if 0 ≤ ε_s then posBase else posBase.reverse) ++ L₂
    let W_dir : List R3 :=
      (L₁.map fun _ => (0 : R3)) ++
        (if 0 ≤ ε_s then posDir else posDir.reverse) ++
        (L₂.map fun _ => (0 : R3))
    refine ⟨W_base, W_dir, ?_, ?_⟩
    · dsimp only [W_base, W_dir]
      split_ifs <;> simp [hPosBase_len, hPosDir_len]
    · intro u
      dsimp only [W_buf, W_base, W_dir]
      have hMid_len : (if 0 ≤ ε_s then posBase else posBase.reverse).length =
          (if 0 ≤ ε_s then posDir else posDir.reverse).length := by
        split_ifs <;> simp [hPosBase_len, hPosDir_len]
      rw [List.zipWith_append (by simp [hMid_len]),
          List.zipWith_append (by simp),
          hZipZero u L₁, hZipZero u L₂, ← hBlk_zip u]

  have hConj2 : ∀ u : ℝ,
      ∃ (A₁ C₁ A₂ C₂ A₃ C₃ A₄ C₄ : R3) (M_core : List R3),
        splicedMiterBlockAt u gx gy ε_s = [A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄] ∧
        splicedMiterBlockBufferedAt u gx gy ε_s =
          [A₁, (1 - (10 / 19 : ℝ)) • A₁ + (10 / 19 : ℝ) • C₁, C₁,
           A₂, (1 - (9 / 19 : ℝ)) • A₂ + (9 / 19 : ℝ) • C₂, C₂] ++ M_core ++
          [A₃, (1 - (10 / 19 : ℝ)) • A₃ + (10 / 19 : ℝ) • C₃, C₃,
           A₄, (1 - (9 / 19 : ℝ)) • A₄ + (9 / 19 : ℝ) • C₄, C₄] := by
    intro u
    let B_u : List R3 := miterOffsetVerts u
    have hL28 : B_u.length = 28 := hBu_len u
    let b1 : R3 := B_u[1]'(by omega)
    let b2 : R3 := B_u[2]'(by omega)
    let b26 : R3 := B_u[26]'(by omega)
    let b27 : R3 := B_u[27]'(by omega)
    let M_B_u : R3 := M_B0 + u • n_B0
    let neckTop : R3 := M_B_u + (1 / 40 : ℝ) • d_riser
    let neckBot : R3 := M_B_u - (1 / 40 : ℝ) • d_riser
    let M_pos : List R3 := (B_u.drop 3).take 23
    have hMpos_len : M_pos.length = 23 := by simp [M_pos, hL28]
    have hSlice25 : (B_u.drop 2).take 25 = [b2] ++ M_pos ++ [b26] := by
      apply List.ext_getElem
      · simp [hL28, hMpos_len]
      · intro j hj1 hj2
        simp only [List.length_take, List.length_drop, hL28] at hj1
        have hj25 : j < 25 := by omega
        by_cases h0 : j = 0
        · subst h0
          simp only [b2, List.getElem_take, List.getElem_drop, List.cons_append,
            List.nil_append, List.getElem_cons_zero]
        · by_cases h24 : j < 24
          · rw [hAppL ([b2] ++ M_pos) [b26] j (by simp [hMpos_len]; omega) hj2]
            rw [hAppR [b2] M_pos j (by simp; omega) _ (by simp [hMpos_len]; omega)]
            simp only [M_pos, List.length_singleton, List.getElem_take, List.getElem_drop]
            exact hGetEq rfl (by omega) _ _
          · have hj_eq : j = 24 := by omega
            subst hj_eq
            rw [hAppR ([b2] ++ M_pos) [b26] 24 (by simp [hMpos_len]) hj2 (by simp [hMpos_len])]
            have hidx0 : 24 - ([b2] ++ M_pos).length = 0 := by simp [hMpos_len]
            simp only [hidx0, List.getElem_cons_zero, b26, List.getElem_take, List.getElem_drop]
    have hSlice27 : (B_u.drop 1).take 27 = [b1, b2] ++ M_pos ++ [b26, b27] := by
      apply List.ext_getElem
      · simp [hL28, hMpos_len]
      · intro j hj1 hj2
        simp only [List.length_take, List.length_drop, hL28] at hj1
        have hj27 : j < 27 := by omega
        by_cases h0 : j = 0
        · subst h0
          simp only [b1, List.getElem_take, List.getElem_drop, List.cons_append,
            List.getElem_cons_zero]
        · by_cases h1 : j = 1
          · subst h1
            simp only [b2, List.getElem_take, List.getElem_drop, List.cons_append,
              List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
          · by_cases h25 : j < 25
            · rw [hAppL ([b1, b2] ++ M_pos) [b26, b27] j (by simp [hMpos_len]; omega) hj2]
              rw [hAppR [b1, b2] M_pos j (by simp; omega) _ (by simp [hMpos_len]; omega)]
              simp only [M_pos, List.length_cons, List.length_nil, List.getElem_take, List.getElem_drop]
              exact hGetEq rfl (by omega) _ _
            · by_cases h26 : j = 25
              · subst h26
                rw [hAppR ([b1, b2] ++ M_pos) [b26, b27] 25 (by simp [hMpos_len]) hj2 (by simp [hMpos_len])]
                have hidx0 : 25 - ([b1, b2] ++ M_pos).length = 0 := by simp [hMpos_len]
                simp only [hidx0, List.getElem_cons_zero, b26, List.getElem_take, List.getElem_drop]
              · have hj_eq : j = 26 := by omega
                subst hj_eq
                rw [hAppR ([b1, b2] ++ M_pos) [b26, b27] 26 (by simp [hMpos_len]) hj2 (by simp [hMpos_len])]
                have hidx1 : 26 - ([b1, b2] ++ M_pos).length = 1 := by simp [hMpos_len]
                simp only [hidx1, List.getElem_cons_succ, List.getElem_cons_zero,
                  b27, List.getElem_take, List.getElem_drop]
    have hP1 : buf_top = (1 - (10 / 19 : ℝ)) • p_top + (10 / 19 : ℝ) • q_top := by
      apply hExtR3 <;> simp [buf_top, p_top, q_top, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
    have hP2 : b1 = (1 - (9 / 19 : ℝ)) • neckTop + (9 / 19 : ℝ) • b2 := by
      have hb1_eq : b1 = M_B_u + (1 / 4 : ℝ) • d_riser := hBu1 u
      have hb2_eq : b2 = M_B_u + (1 / 2 : ℝ) • d_riser := hBu2 u
      rw [hb1_eq, hb2_eq]
      dsimp only [neckTop]
      ext i; simp; ring
    have hP3 : b27 = (1 - (10 / 19 : ℝ)) • b26 + (10 / 19 : ℝ) • neckBot := by
      have hb26_eq : b26 = M_B_u - (1 / 2 : ℝ) • d_riser := hBu26 u
      have hb27_eq : b27 = M_B_u - (1 / 4 : ℝ) • d_riser := hBu27 u
      rw [hb26_eq, hb27_eq]
      dsimp only [neckBot]
      ext i; simp; ring
    have hP4 : buf_bot = (1 - (9 / 19 : ℝ)) • q_bot + (9 / 19 : ℝ) • p_bot := by
      apply hExtR3 <;> simp [buf_bot, q_bot, p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
    have hPosAt_eq :
        [p_top, q_top, neckTop] ++ (B_u.drop 2).take 25 ++ [neckBot, q_bot, p_bot] =
          [p_top, q_top, neckTop, b2] ++ M_pos ++ [b26, neckBot, q_bot, p_bot] := by
      rw [hSlice25]
      simp only [List.cons_append, List.nil_append, List.append_assoc]
    have hPosBuf_eq :
        [p_top, buf_top, q_top, neckTop] ++ (B_u.drop 1).take 27 ++
            [neckBot, q_bot, buf_bot, p_bot] =
          [p_top, buf_top, q_top, neckTop, b1, b2] ++ M_pos ++
            [b26, b27, neckBot, q_bot, buf_bot, p_bot] := by
      rw [hSlice27]
      simp only [List.cons_append, List.nil_append, List.append_assoc]
    by_cases h0 : 0 ≤ ε_s
    · refine ⟨p_top, q_top, neckTop, b2, b26, neckBot, q_bot, p_bot, M_pos, ?_, ?_⟩
      · unfold splicedMiterBlockAt
        simp only [h0, ↓reduceIte, hBu_head u]
        exact hPosAt_eq
      · unfold splicedMiterBlockBufferedAt
        simp only [h0, ↓reduceIte, hBu_head u]
        rw [hPosBuf_eq, hP1, hP2, hP3, hP4]
    · refine ⟨p_bot, q_bot, neckBot, b26, b2, neckTop, q_top, p_top, M_pos.reverse, ?_, ?_⟩
      · unfold splicedMiterBlockAt
        simp only [h0, ↓reduceIte, hBu_head u]
        change ([p_top, q_top, neckTop] ++ (B_u.drop 2).take 25 ++
          [neckBot, q_bot, p_bot]).reverse = _
        rw [hPosAt_eq]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.append_assoc]
      · unfold splicedMiterBlockBufferedAt
        simp only [h0, ↓reduceIte, hBu_head u]
        change ([p_top, buf_top, q_top, neckTop] ++ (B_u.drop 1).take 27 ++
          [neckBot, q_bot, buf_bot, p_bot]).reverse = _
        rw [hPosBuf_eq]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.append_assoc]
        have hR1 : buf_bot = (1 - (10 / 19 : ℝ)) • p_bot + (10 / 19 : ℝ) • q_bot := by
          rw [hP4]; ext i; simp; ring
        have hR2 : b27 = (1 - (9 / 19 : ℝ)) • neckBot + (9 / 19 : ℝ) • b26 := by
          rw [hP3]; ext i; simp; ring
        have hR3 : b1 = (1 - (10 / 19 : ℝ)) • b2 + (10 / 19 : ℝ) • neckTop := by
          rw [hP2]; ext i; simp; ring
        have hR4 : buf_top = (1 - (9 / 19 : ℝ)) • q_top + (9 / 19 : ℝ) • p_top := by
          rw [hP1]; ext i; simp; ring
        rw [hR1, hR2, hR3, hR4]

  
  
  
  have hAbsProps :
      (∀ w : ℝ, smoothAbs ε₀ (-w) = smoothAbs ε₀ w) ∧
      (∀ w : ℝ, |w| ≤ smoothAbs ε₀ w) ∧
      (∀ w : ℝ, ε₀ ≤ w → smoothAbs ε₀ w = w) ∧
      (∀ w : ℝ, w ≤ -ε₀ → smoothAbs ε₀ w = -w) ∧
      (∀ w : ℝ, |w| ≤ ε₀ → smoothAbs ε₀ w ≤ ε₀) ∧
      (∀ w : ℝ, |w| ≤ 1 / 2 → smoothAbs ε₀ w ≤ 1 / 2) := by
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hSymm_cont : Continuous symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.continuous.add continuous_const).sub
        (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))).div_const 2
    have hψ_cont : Continuous ψ := by
      dsimp [ψ]
      exact ((continuous_const.mul (hSymm_cont.comp
        ((continuous_id.add continuous_const).div_const 2))).sub continuous_const)
    have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
      intro σ
      dsimp [ψ]
      unfold symmStep
      have h1 : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
      have h2 : 1 - (1 - (σ + 1) / 2) = (σ + 1) / 2 := by ring
      rw [h1, h2]
      ring
    have hψ_one : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
      intro σ hσ
      dsimp [ψ]
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    have hψ_le_one : ∀ σ : ℝ, ψ σ ≤ 1 := by
      intro σ
      dsimp [ψ]
      unfold symmStep
      have h1 := Real.smoothTransition.le_one ((σ + 1) / 2)
      have h2 := Real.smoothTransition.nonneg (1 - (σ + 1) / 2)
      linarith
    have hψ_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ψ σ := by
      intro σ hσ
      dsimp [ψ]
      unfold symmStep
      have hmono : Real.smoothTransition (1 - (σ + 1) / 2) ≤
          Real.smoothTransition ((σ + 1) / 2) :=
        Real.smoothTransition.monotone (by linarith)
      linarith
    have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
      intro w
      unfold smoothAbsUnit
      exact (intervalIntegral.integral_hasDerivAt_right
        (hψ_cont.intervalIntegrable (-1) w)
        (hψ_cont.stronglyMeasurableAtFilter _ _)
        hψ_cont.continuousAt).const_add 1
    have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
      let f_ev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
      have hd_ev : ∀ w : ℝ, HasDerivAt f_ev 0 w := by
        intro w
        have hcomp : HasDerivAt (fun x : ℝ => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
          (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
        have hsub := hcomp.sub (hUnitDeriv w)
        have hz : ψ (-w) * (-1) - ψ w = 0 := by rw [hψ_odd w]; ring
        rwa [hz] at hsub
      have hf_diff : Differentiable ℝ f_ev := fun w => (hd_ev w).differentiableAt
      have hf_deriv : ∀ w : ℝ, deriv f_ev w = 0 := fun w => (hd_ev w).deriv
      intro w
      have hc := is_const_of_deriv_eq_zero hf_diff hf_deriv w 0
      dsimp [f_ev] at hc
      rw [neg_zero, sub_self] at hc
      exact sub_eq_zero.mp hc
    have hUnitFrom1 : ∀ w : ℝ,
        smoothAbsUnit w = 1 + intervalIntegral ψ 1 w MeasureTheory.volume := by
      have hAtNeg1 : smoothAbsUnit (-1) = 1 := by
        unfold smoothAbsUnit; simp
      have hAt1 : smoothAbsUnit 1 = 1 := by rw [← hUnitEven 1, hAtNeg1]
      have hInt1 : intervalIntegral ψ (-1) 1 MeasureTheory.volume = 0 := by
        unfold smoothAbsUnit at hAt1; linarith
      intro w
      unfold smoothAbsUnit
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable (-1) 1) (hψ_cont.intervalIntegrable 1 w), hInt1, zero_add]
    have hUnitOuter : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      rw [hUnitFrom1 w]
      have hcongr : intervalIntegral ψ 1 w MeasureTheory.volume =
          intervalIntegral (fun _ => (1 : ℝ)) 1 w MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hψ_one σ hσ.1
      rw [hcongr, intervalIntegral.integral_const]
      simp
    have hUnitMid : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1 := by
      intro w hw0 hw1
      rw [hUnitFrom1 w, intervalIntegral.integral_symm w 1]
      have hint_lo : (0 : ℝ) ≤ intervalIntegral ψ w 1 MeasureTheory.volume := by
        have h0_int : intervalIntegral (fun _ : ℝ => (0 : ℝ)) w 1 MeasureTheory.volume = 0 := by
          simp
        rw [← h0_int]
        exact intervalIntegral.integral_mono_on hw1 intervalIntegrable_const
          (hψ_cont.intervalIntegrable w 1) (fun σ hσ => hψ_nonneg σ (by linarith [hσ.1]))
      have hint_hi : intervalIntegral ψ w 1 MeasureTheory.volume ≤ 1 - w := by
        have h1_int : intervalIntegral (fun _ : ℝ => (1 : ℝ)) w 1 MeasureTheory.volume = 1 - w := by
          rw [intervalIntegral.integral_const]; simp
        rw [← h1_int]
        exact intervalIntegral.integral_mono_on hw1 (hψ_cont.intervalIntegrable w 1)
          intervalIntegrable_const (fun σ _ => hψ_le_one σ)
      exact ⟨by linarith, by linarith⟩
    have hUnitAbs : ∀ w : ℝ, smoothAbsUnit (|w|) = smoothAbsUnit w := by
      intro w
      rcases le_or_gt 0 w with hw | hw
      · rw [abs_of_nonneg hw]
      · rw [abs_of_neg hw, hUnitEven]
    have hUnitGeAbs : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
      intro w
      rw [← hUnitAbs w]
      rcases le_or_gt (|w|) 1 with hle | hgt
      · exact (hUnitMid (|w|) (abs_nonneg w) hle).1
      · rw [hUnitOuter (|w|) hgt.le]
    have hUnitLeOne : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
      intro w hw
      rw [← hUnitAbs w]
      exact (hUnitMid (|w|) (abs_nonneg w) hw).2
    have hnot : ¬ (ε₀ ≤ 0) := not_le_of_gt hEps0_pos
    have hEven : ∀ w : ℝ, smoothAbs ε₀ (-w) = smoothAbs ε₀ w := by
      intro w
      unfold smoothAbs
      simp only [hnot, ↓reduceIte, neg_div, hUnitEven]
    have hGe : ∀ w : ℝ, |w| ≤ smoothAbs ε₀ w := by
      intro w
      unfold smoothAbs
      simp only [hnot, ↓reduceIte]
      have h1 := mul_le_mul_of_nonneg_left (hUnitGeAbs (w / ε₀)) hEps0_pos.le
      rwa [abs_div, abs_of_pos hEps0_pos, mul_div_cancel₀ _ (ne_of_gt hEps0_pos)] at h1
    have hOfGe : ∀ w : ℝ, ε₀ ≤ w → smoothAbs ε₀ w = w := by
      intro w hw
      unfold smoothAbs
      simp only [hnot, ↓reduceIte]
      have h1 : 1 ≤ w / ε₀ := (le_div_iff₀ hEps0_pos).mpr (by linarith)
      rw [hUnitOuter _ h1, mul_div_cancel₀ _ (ne_of_gt hEps0_pos)]
    have hOfLe : ∀ w : ℝ, w ≤ -ε₀ → smoothAbs ε₀ w = -w := by
      intro w hw
      rw [← hEven w, hOfGe (-w) (by linarith)]
    have hLeEps : ∀ w : ℝ, |w| ≤ ε₀ → smoothAbs ε₀ w ≤ ε₀ := by
      intro w hw
      unfold smoothAbs
      simp only [hnot, ↓reduceIte]
      have hdiv : |w / ε₀| ≤ 1 := by
        rw [abs_div, abs_of_pos hEps0_pos, div_le_one hEps0_pos]
        exact hw
      have h1 := mul_le_mul_of_nonneg_left (hUnitLeOne (w / ε₀) hdiv) hEps0_pos.le
      rwa [mul_one] at h1
    have hLeHalf : ∀ w : ℝ, |w| ≤ 1 / 2 → smoothAbs ε₀ w ≤ 1 / 2 := by
      intro w hw
      rcases le_or_gt (|w|) ε₀ with hsmall | hbig
      · exact le_trans (hLeEps w hsmall) (by linarith)
      · rcases le_or_gt 0 w with hw0 | hw0
        · rw [abs_of_nonneg hw0] at hbig hw
          rw [hOfGe w hbig.le]
          exact hw
        · rw [abs_of_neg hw0] at hbig hw
          rw [hOfLe w (by linarith)]
          exact hw
    exact ⟨hEven, hGe, hOfGe, hOfLe, hLeEps, hLeHalf⟩

  obtain ⟨hAbs_even, hAbs_ge, hAbs_of_ge, hAbs_of_le, hAbs_le_eps, hAbs_le_half⟩ := hAbsProps

  have hidx_succ : ∀ (m : ℤ) (n : ℕ), 0 < n →
      (((m + 1) % (n : ℤ)).toNat) = (((m % (n : ℤ)).toNat) + 1) % n := by
    intro m n hn_pos
    let r : ℕ := (m % (n : ℤ)).toNat
    have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_pos
    have hr_z : (r : ℤ) = m % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m (ne_of_gt hn_z))
    have hr_lt : r < n :=
      Int.ofNat_lt.mp (by rw [hr_z]; exact Int.emod_lt_of_pos m hn_z)
    have hcast_mod : ((r + 1 : ℕ) : ℤ) % (n : ℤ) = (((r + 1) % n : ℕ) : ℤ) := by
      by_cases hr1 : r + 1 < n
      · rw [Nat.mod_eq_of_lt hr1, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr1)]
      · have heq : r + 1 = n := by omega
        rw [heq, Nat.mod_self, Int.emod_self, Nat.cast_zero]
    have hmod_eq : (m + 1) % (n : ℤ) = (((r + 1) % n : ℕ) : ℤ) := by
      calc (m + 1) % (n : ℤ)
        _ = (m % (n : ℤ) + 1 % (n : ℤ)) % (n : ℤ) := Int.add_emod m 1 (n : ℤ)
        _ = ((r : ℤ) % (n : ℤ) + 1 % (n : ℤ)) % (n : ℤ) := by rw [hr_z, Int.emod_emod]
        _ = ((r : ℤ) + 1) % (n : ℤ) := (Int.add_emod (r : ℤ) 1 (n : ℤ)).symm
        _ = ((r + 1 : ℕ) : ℤ) % (n : ℤ) := by push_cast; rfl
        _ = (((r + 1) % n : ℕ) : ℤ) := hcast_mod
    rw [hmod_eq, Int.toNat_natCast]

  have hRevRange : ∀ (V : List R3), 3 ≤ V.length →
      Set.range (smoothCornerRound V ε₀) = Set.range (smoothCornerRound V.reverse ε₀) := by
    intro V h3
    have hHalf : smoothAbs ε₀ (1 / 2) = 1 / 2 := hAbs_of_ge (1 / 2) (by linarith)
    have hNegHalf : smoothAbs ε₀ (-1 / 2) = 1 / 2 := by
      have heq : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [heq, hAbs_even, hHalf]
    let n : ℕ := V.length
    let W : List R3 := V.reverse
    have hLenW : W.length = n := List.length_reverse
    have hn_pos : 0 < n := by omega
    have hne : V.length ≠ 0 := by omega
    have hneW : W.length ≠ 0 := by omega
    let cornerAt (L : List R3) (hL_ne : L.length ≠ 0) (m : ℤ) (w : ℝ) : R3 :=
      let nL : ℕ := L.length
      let idx : ℕ := (m % (nL : ℤ)).toNat
      let v_prev : R3 := L[(idx + nL - 1) % nL]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne))
      let v_curr : R3 := L[idx % nL]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne))
      let v_next : R3 := L[(idx + 1) % nL]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne))
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      v_curr + (w / 2) • (d_in + d_out) + (smoothAbs ε₀ w / 2) • (d_out - d_in)
    have hscr_cornerAt : ∀ (L : List R3) (hL_ne : L.length ≠ 0) (τ : ℝ),
        let s_τ : ℝ := (L.length : ℝ) * τ / (2 * Real.pi)
        let m_τ : ℤ := Int.floor (s_τ + 1 / 2)
        smoothCornerRound L ε₀ τ = cornerAt L hL_ne m_τ (s_τ - (m_τ : ℝ)) := by
      intro L hL_ne τ
      unfold smoothCornerRound
      rw [dif_neg hL_ne]
    have hMid_seam : ∀ m : ℤ,
        cornerAt W hneW (m + 1) (-1 / 2) = cornerAt W hneW m (1 / 2) := by
      intro m
      have hWL_pos : 0 < W.length := Nat.pos_of_ne_zero hneW
      let idx : ℕ := (m % (W.length : ℤ)).toNat
      let idx₁ : ℕ := ((m + 1) % (W.length : ℤ)).toNat
      have hidx₁ : idx₁ = (idx + 1) % W.length := hidx_succ m W.length hWL_pos
      have hv_c : W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) =
          W[(idx + 1) % W.length]'(Nat.mod_lt _ hWL_pos) :=
        hGetEq rfl (by rw [hidx₁, Nat.mod_mod]) _ _
      have hv_p : W[(idx₁ + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos) =
          W[idx % W.length]'(Nat.mod_lt _ hWL_pos) := by
        apply hGetEq rfl
        have h1 : idx₁ + W.length - 1 = idx₁ + (W.length - 1) := by omega
        have h2 : idx + 1 + (W.length - 1) = idx + W.length := by omega
        rw [h1, hidx₁, Nat.mod_add_mod, h2, Nat.add_mod_right]
      dsimp [cornerAt]
      change W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) +
          ((-1 / 2 : ℝ) / 2) •
            ((W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx₁ + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)) +
             (W[(idx₁ + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos))) +
          (smoothAbs ε₀ (-1 / 2) / 2) •
            ((W[(idx₁ + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos)) -
             (W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx₁ + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos))) =
        W[idx % W.length]'(Nat.mod_lt _ hWL_pos) +
          ((1 / 2 : ℝ) / 2) •
            ((W[idx % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)) +
             (W[(idx + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx % W.length]'(Nat.mod_lt _ hWL_pos))) +
          (smoothAbs ε₀ (1 / 2) / 2) •
            ((W[(idx + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx % W.length]'(Nat.mod_lt _ hWL_pos)) -
             (W[idx % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)))
      rw [hNegHalf, hHalf, hv_c, hv_p]
      module
    let c_rev : ℝ := 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ)
    let f_rev : ℝ → ℝ := fun t => c_rev - t
    have hscr_rev : ∀ t : ℝ, smoothCornerRound W ε₀ (f_rev t) = smoothCornerRound V ε₀ t := by
      intro t
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      have hu_lo : -1 / 2 ≤ u := by
        dsimp [u, k]; linarith [Int.floor_le (s + 1 / 2)]
      have hu_hi : u < 1 / 2 := by
        dsimp [u, k]; linarith [Int.lt_floor_add_one (s + 1 / 2)]
      let s' : ℝ := (W.length : ℝ) * (f_rev t) / (2 * Real.pi)
      have hs' : s' = ((n : ℝ) - 1) - s := by
        dsimp [s', f_rev, c_rev, s]
        rw [hLenW]
        field_simp
      let k' : ℤ := (n : ℤ) - 1 - k
      have hLHS_red : smoothCornerRound W ε₀ (f_rev t) = cornerAt W hneW k' (-u) := by
        rw [hscr_cornerAt W hneW (f_rev t)]
        change cornerAt W hneW (Int.floor (s' + 1 / 2)) (s' - (Int.floor (s' + 1 / 2) : ℝ)) =
          cornerAt W hneW k' (-u)
        have hs'_half : s' + 1 / 2 = (k' : ℝ) + (1 / 2 - u) := by
          rw [hs']; dsimp [k', u]; push_cast; ring
        rcases eq_or_lt_of_le hu_lo with hu_eq | hu_gt
        · have hu_val : u = -1 / 2 := hu_eq.symm
          have hfl : Int.floor (s' + 1 / 2) = k' + 1 := by
            have heq : s' + 1 / 2 = ((k' + 1 : ℤ) : ℝ) := by
              rw [hs'_half, hu_val]; push_cast; ring
            rw [heq, Int.floor_intCast]
          have hoff : s' - ((k' + 1 : ℤ) : ℝ) = -1 / 2 := by
            rw [hs']; dsimp [k']
            have : s = (k : ℝ) - 1 / 2 := by dsimp [u] at hu_val; linarith
            rw [this]; push_cast; ring
          have hnu : -u = 1 / 2 := by rw [hu_val]; norm_num
          rw [hfl, hoff, hnu]
          exact hMid_seam k'
        · have hfl : Int.floor (s' + 1 / 2) = k' := by
            rw [Int.floor_eq_iff, hs'_half]
            exact ⟨by linarith, by linarith⟩
          have hoff : s' - (k' : ℝ) = -u := by
            rw [hs']; dsimp [k', u]; push_cast; ring
          rw [hfl, hoff]
      rw [hLHS_red, hscr_cornerAt V hne t]
      change cornerAt W hneW k' (-u) = cornerAt V hne k u
      let idx : ℕ := (k % (n : ℤ)).toNat
      let idx' : ℕ := (k' % (W.length : ℤ)).toNat
      have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_pos
      have hk_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_z)
      have hk_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_z
      have hidx_z : (idx : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hk_nn
      have hidx_lt : idx < n := by
        have : (idx : ℤ) < (n : ℤ) := by rwa [hidx_z]
        exact Int.ofNat_lt.mp this
      have hidx'_eq : idx' = n - 1 - idx := by
        dsimp [idx']
        rw [hLenW]
        have hcast : ((n - 1 - idx : ℕ) : ℤ) = (n : ℤ) - 1 - (idx : ℤ) := by omega
        have hnn : (0 : ℤ) ≤ ((n - 1 - idx : ℕ) : ℤ) := by omega
        have hlt : ((n - 1 - idx : ℕ) : ℤ) < (n : ℤ) := by omega
        have hmod_z : k' % (n : ℤ) = ((n - 1 - idx : ℕ) : ℤ) := by
          calc k' % (n : ℤ)
            _ = ((n : ℤ) - 1 - k) % (n : ℤ) := rfl
            _ = (((n : ℤ) - 1) % (n : ℤ) - k % (n : ℤ)) % (n : ℤ) := Int.sub_emod _ _ _
            _ = (((n : ℤ) - 1) % (n : ℤ) - (idx : ℤ) % (n : ℤ)) % (n : ℤ) := by
                rw [hidx_z, Int.emod_emod]
            _ = ((n : ℤ) - 1 - (idx : ℤ)) % (n : ℤ) := (Int.sub_emod _ _ _).symm
            _ = ((n - 1 - idx : ℕ) : ℤ) % (n : ℤ) := by rw [hcast]
            _ = ((n - 1 - idx : ℕ) : ℤ) := Int.emod_eq_of_lt hnn hlt
        rw [hmod_z, Int.toNat_natCast]
      have hWL_pos : 0 < W.length := Nat.pos_of_ne_zero hneW
      have hv_curr : W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) =
          V[idx % n]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply hGetEq rfl
        rw [hLenW, hidx'_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hidx_lt]
        omega
      have hv_prev : W[(idx' + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos) =
          V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply hGetEq rfl
        rw [hLenW, hidx'_eq]
        by_cases h1 : idx + 1 < n
        · rw [Nat.mod_eq_of_lt h1]
          have ha : n - 1 - idx + n - 1 = (n - 2 - idx) + n := by omega
          rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq : idx + 1 = n := by omega
          have hb : n - 1 - idx = 0 := by omega
          rw [heq, Nat.mod_self, hb, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      have hv_next : W[(idx' + 1) % W.length]'(Nat.mod_lt _ hWL_pos) =
          V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply hGetEq rfl
        rw [hLenW, hidx'_eq]
        by_cases h0 : idx = 0
        · rw [h0, Nat.sub_zero]
          have ha : n - 1 + 1 = n := by omega
          rw [ha, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have ha : n - 1 - idx + 1 = n - idx := by omega
          have hb : idx + n - 1 = (idx - 1) + n := by omega
          rw [ha, Nat.mod_eq_of_lt (by omega), hb, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      dsimp [cornerAt]
      change W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) +
          (-u / 2) •
            ((W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx' + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)) +
             (W[(idx' + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx' % W.length]'(Nat.mod_lt _ hWL_pos))) +
          (smoothAbs ε₀ (-u) / 2) •
            ((W[(idx' + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx' % W.length]'(Nat.mod_lt _ hWL_pos)) -
             (W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx' + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos))) =
        V[idx % n]'(Nat.mod_lt _ hn_pos) +
          (u / 2) •
            ((V[idx % n]'(Nat.mod_lt _ hn_pos) -
              V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos)) +
             (V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos) -
              V[idx % n]'(Nat.mod_lt _ hn_pos))) +
          (smoothAbs ε₀ u / 2) •
            ((V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos) -
              V[idx % n]'(Nat.mod_lt _ hn_pos)) -
             (V[idx % n]'(Nat.mod_lt _ hn_pos) -
              V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos)))
      rw [hv_curr, hv_prev, hv_next, hAbs_even u]
      module
    have hf_surj : Function.Surjective f_rev := fun y => ⟨c_rev - y, by dsimp [f_rev]; ring⟩
    have hfn : smoothCornerRound V ε₀ = (smoothCornerRound W ε₀) ∘ f_rev :=
      funext (fun t => (hscr_rev t).symm)
    rw [hfn, hf_surj.range_comp]

  have hCellDecomp : ∀ (V : List R3) (h3 : 3 ≤ V.length) (θ : ℝ),
      ∃ (idx : Fin V.length) (u_loc a_abs : ℝ) (v_prev v_curr v_next : R3),
        v_prev = V[(idx.val + V.length - 1) % V.length]'(Nat.mod_lt _ (by omega)) ∧
        v_curr = V[idx.val]'idx.isLt ∧
        v_next = V[(idx.val + 1) % V.length]'(Nat.mod_lt _ (by omega)) ∧
        u_loc ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧
        a_abs = smoothAbs ε₀ u_loc ∧
        |u_loc| ≤ a_abs ∧
        a_abs ≤ 1 / 2 ∧
        smoothCornerRound V ε₀ θ =
          (a_abs - u_loc) • ((1 / 2 : ℝ) • (v_prev + v_curr)) +
            (1 - 2 * a_abs) • v_curr +
            (a_abs + u_loc) • ((1 / 2 : ℝ) • (v_curr + v_next)) ∧
        (u_loc ≤ -ε₀ →
          smoothCornerRound V ε₀ θ ∈ segment ℝ v_prev v_curr ∧
          smoothCornerRound V ε₀ θ = (1 + u_loc) • v_curr + (-u_loc) • v_prev) ∧
        (|u_loc| ≤ ε₀ →
          smoothCornerRound V ε₀ θ ∈ convexHull ℝ
            ({(1 - ε₀) • v_curr + ε₀ • v_prev, v_curr, (1 - ε₀) • v_curr + ε₀ • v_next} : Set R3)) ∧
        (ε₀ ≤ u_loc →
          smoothCornerRound V ε₀ θ ∈ segment ℝ v_curr v_next ∧
          smoothCornerRound V ε₀ θ = (1 - u_loc) • v_curr + u_loc • v_next) := by
    intro V h3 θ
    have hne : V.length ≠ 0 := by omega
    let n : ℕ := V.length
    have hn_pos : 0 < n := by omega
    let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let u_loc : ℝ := s - (k : ℝ)
    let idx_nat : ℕ := (k % (n : ℤ)).toNat
    have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_pos
    have hk_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_z)
    have hk_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_z
    have hidx_lt : idx_nat < n :=
      Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hk_nn])
    let idx : Fin V.length := ⟨idx_nat, hidx_lt⟩
    let a_abs : ℝ := smoothAbs ε₀ u_loc
    have hu_lo : -1 / 2 ≤ u_loc := by
      dsimp [u_loc, k]; linarith [Int.floor_le (s + 1 / 2)]
    have hu_hi : u_loc < 1 / 2 := by
      dsimp [u_loc, k]; linarith [Int.lt_floor_add_one (s + 1 / 2)]
    have hu_abs : |u_loc| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha_ge : |u_loc| ≤ a_abs := hAbs_ge u_loc
    have ha_le : a_abs ≤ 1 / 2 := hAbs_le_half u_loc hu_abs
    let v_prev : R3 := V[(idx.val + n - 1) % n]'(Nat.mod_lt _ hn_pos)
    let v_curr : R3 := V[idx.val]'idx.isLt
    let v_next : R3 := V[(idx.val + 1) % n]'(Nat.mod_lt _ hn_pos)
    have hy_raw : smoothCornerRound V ε₀ θ =
        v_curr + (u_loc / 2) • ((v_curr - v_prev) + (v_next - v_curr)) +
          (a_abs / 2) • ((v_next - v_curr) - (v_curr - v_prev)) := by
      unfold smoothCornerRound
      rw [dif_neg hne]
      have hcurr_eq : V[idx_nat % n]'(Nat.mod_lt _ hn_pos) = v_curr :=
        hGetEq rfl (Nat.mod_eq_of_lt hidx_lt) _ _
      dsimp only [v_prev, v_next, idx]
      rw [hcurr_eq]
    have hy_mid : smoothCornerRound V ε₀ θ =
        (a_abs - u_loc) • ((1 / 2 : ℝ) • (v_prev + v_curr)) +
          (1 - 2 * a_abs) • v_curr +
          (a_abs + u_loc) • ((1 / 2 : ℝ) • (v_curr + v_next)) := by
      rw [hy_raw]
      ext i; simp; ring
    refine ⟨idx, u_loc, a_abs, v_prev, v_curr, v_next,
      rfl, rfl, rfl, ⟨hu_lo, hu_hi⟩, rfl, ha_ge, ha_le, hy_mid, ?_, ?_, ?_⟩
    · intro hle
      have ha_val : a_abs = -u_loc := hAbs_of_le u_loc hle
      have hy_eq : smoothCornerRound V ε₀ θ = (1 + u_loc) • v_curr + (-u_loc) • v_prev := by
        rw [hy_raw, ha_val]
        ext i; simp; ring
      refine ⟨?_, hy_eq⟩
      rw [hy_eq, segment_eq_image]
      refine ⟨1 + u_loc, ⟨by linarith, by linarith⟩, ?_⟩
      ext i; simp; ring
    · intro hmid
      have ha_eps : a_abs ≤ ε₀ := hAbs_le_eps u_loc hmid
      have hε_ne : ε₀ ≠ 0 := ne_of_gt hEps0_pos
      let Q_prev : R3 := (1 - ε₀) • v_curr + ε₀ • v_prev
      let Q_next : R3 := (1 - ε₀) • v_curr + ε₀ • v_next
      let S_tri : Set R3 := {Q_prev, v_curr, Q_next}
      have hy_tri_eq : smoothCornerRound V ε₀ θ =
          ((a_abs - u_loc) / (2 * ε₀)) • Q_prev +
            (1 - a_abs / ε₀) • v_curr +
            ((a_abs + u_loc) / (2 * ε₀)) • Q_next := by
        rw [hy_raw]
        dsimp only [Q_prev, Q_next]
        ext i; simp; field_simp; ring
      change smoothCornerRound V ε₀ θ ∈ convexHull ℝ S_tri
      rw [hy_tri_eq]
      have hu_abs_pair := abs_le.mp ha_ge
      have hw1 : 0 ≤ (a_abs - u_loc) / (2 * ε₀) :=
        div_nonneg (by linarith) (by positivity)
      have hw2 : 0 ≤ 1 - a_abs / ε₀ := by
        have : a_abs / ε₀ ≤ 1 := (div_le_one hEps0_pos).mpr ha_eps
        linarith
      have hw3 : 0 ≤ (a_abs + u_loc) / (2 * ε₀) :=
        div_nonneg (by linarith) (by positivity)
      have hsum : (a_abs - u_loc) / (2 * ε₀) + (1 - a_abs / ε₀) + (a_abs + u_loc) / (2 * ε₀) = 1 := by
        field_simp; ring
      exact hConv3 (convex_convexHull ℝ S_tri)
        (subset_convexHull ℝ S_tri (by simp [S_tri]))
        (subset_convexHull ℝ S_tri (by simp [S_tri]))
        (subset_convexHull ℝ S_tri (by simp [S_tri]))
        hw1 hw2 hw3 hsum
    · intro hge
      have ha_val : a_abs = u_loc := hAbs_of_ge u_loc hge
      have hy_eq : smoothCornerRound V ε₀ θ = (1 - u_loc) • v_curr + u_loc • v_next := by
        rw [hy_raw, ha_val]
        ext i; simp; ring
      refine ⟨?_, hy_eq⟩
      rw [hy_eq, segment_eq_image]
      exact ⟨u_loc, ⟨by linarith, by linarith⟩, rfl⟩

  have hMiterCollar : ∀ (u : ℝ), ∀ t ∈ Set.Ico (-3 / 8 : ℝ) (3 / 8),
      (M_B0 + u • n_B0) + t • d_riser ∈ Set.range (smoothCornerRound (miterOffsetVerts u) ε₀) := by
    intro u t ht
    let B_u := miterOffsetVerts u
    have hL : B_u.length = 28 := hBu_len u
    have hne : B_u.length ≠ 0 := by omega
    have hpos : 0 < B_u.length := by omega
    let φ : ℝ := 2 * Real.pi * (4 * t) / 28
    refine ⟨φ, ?_⟩
    change smoothCornerRound B_u ε₀ φ = (M_B0 + u • n_B0) + t • d_riser
    unfold smoothCornerRound
    rw [dif_neg hne]
    dsimp only []
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hs_eq : (B_u.length : ℝ) * φ / (2 * Real.pi) = 4 * t := by
      dsimp only [φ]
      rw [hL]
      field_simp
      ring
    rcases ht with ⟨ht_lo, ht_hi⟩
    by_cases hc1 : 4 * t + 1 / 2 < 0
    · have hfl : Int.floor (4 * t + 1 / 2) = -1 := by
        rw [Int.floor_eq_iff]
        exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hidx27 : ((-1 : ℤ) % (B_u.length : ℤ)).toNat = 27 := by
        rw [hL]; decide
      simp only [hs_eq, hfl, hidx27]
      have hv_p : B_u[(27 + B_u.length - 1) % B_u.length]'(Nat.mod_lt _ hpos) =
          (M_B0 + u • n_B0) - (1 / 2 : ℝ) • d_riser := by
        rw [hGetEq rfl (show (27 + B_u.length - 1) % B_u.length = 26 by rw [hL]) _ (by rw [hL]; omega)]
        exact hBu26 u
      have hv_c : B_u[27 % B_u.length]'(Nat.mod_lt _ hpos) =
          (M_B0 + u • n_B0) - (1 / 4 : ℝ) • d_riser := by
        rw [hGetEq rfl (show 27 % B_u.length = 27 by rw [hL]) _ (by rw [hL]; omega)]
        exact hBu27 u
      have hv_n : B_u[(27 + 1) % B_u.length]'(Nat.mod_lt _ hpos) = M_B0 + u • n_B0 := by
        rw [hGetEq rfl (show (27 + 1) % B_u.length = 0 by rw [hL]) _ (by rw [hL]; omega)]
        exact hBu0 u
      rw [hv_p, hv_c, hv_n]
      ext i; simp; ring
    · by_cases hc2 : 4 * t + 1 / 2 < 1
      · have hfl : Int.floor (4 * t + 1 / 2) = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hidx0 : ((0 : ℤ) % (B_u.length : ℤ)).toNat = 0 := by
          rw [hL]; decide
        simp only [hs_eq, hfl, hidx0]
        have hv_p : B_u[(0 + B_u.length - 1) % B_u.length]'(Nat.mod_lt _ hpos) =
            (M_B0 + u • n_B0) - (1 / 4 : ℝ) • d_riser := by
          rw [hGetEq rfl (show (0 + B_u.length - 1) % B_u.length = 27 by rw [hL]) _ (by rw [hL]; omega)]
          exact hBu27 u
        have hv_c : B_u[0 % B_u.length]'(Nat.mod_lt _ hpos) = M_B0 + u • n_B0 := by
          rw [hGetEq rfl (show 0 % B_u.length = 0 by rw [hL]) _ (by rw [hL]; omega)]
          exact hBu0 u
        have hv_n : B_u[(0 + 1) % B_u.length]'(Nat.mod_lt _ hpos) =
            (M_B0 + u • n_B0) + (1 / 4 : ℝ) • d_riser := by
          rw [hGetEq rfl (show (0 + 1) % B_u.length = 1 by rw [hL]) _ (by rw [hL]; omega)]
          exact hBu1 u
        rw [hv_p, hv_c, hv_n]
        ext i; simp; ring
      · have hfl : Int.floor (4 * t + 1 / 2) = 1 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hidx1 : ((1 : ℤ) % (B_u.length : ℤ)).toNat = 1 := by
          rw [hL]; decide
        simp only [hs_eq, hfl, hidx1]
        have hv_p : B_u[(1 + B_u.length - 1) % B_u.length]'(Nat.mod_lt _ hpos) =
            M_B0 + u • n_B0 := by
          rw [hGetEq rfl (show (1 + B_u.length - 1) % B_u.length = 0 by rw [hL]) _ (by rw [hL]; omega)]
          exact hBu0 u
        have hv_c : B_u[1 % B_u.length]'(Nat.mod_lt _ hpos) =
            (M_B0 + u • n_B0) + (1 / 4 : ℝ) • d_riser := by
          rw [hGetEq rfl (show 1 % B_u.length = 1 by rw [hL]) _ (by rw [hL]; omega)]
          exact hBu1 u
        have hv_n : B_u[(1 + 1) % B_u.length]'(Nat.mod_lt _ hpos) =
            (M_B0 + u • n_B0) + (1 / 2 : ℝ) • d_riser := by
          rw [hGetEq rfl (show (1 + 1) % B_u.length = 2 by rw [hL]) _ (by rw [hL]; omega)]
          exact hBu2 u
        rw [hv_p, hv_c, hv_n]
        ext i; simp; ring

  have hMiterInt : ∀ (u : ℝ) (b : ℕ) (hb_lo : 2 ≤ b) (hb_hi : b ≤ 26)
      (u_loc : ℝ) (hu_loc : u_loc ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)),
      let B_u := miterOffsetVerts u
      let v_prev := B_u[b - 1]'(by rw [hBu_len u]; omega)
      let v_curr := B_u[b]'(by rw [hBu_len u]; omega)
      let v_next := B_u[b + 1]'(by rw [hBu_len u]; omega)
      let a_abs := smoothAbs ε₀ u_loc
      (a_abs - u_loc) • ((1 / 2 : ℝ) • (v_prev + v_curr)) +
        (1 - 2 * a_abs) • v_curr +
        (a_abs + u_loc) • ((1 / 2 : ℝ) • (v_curr + v_next)) ∈
        Set.range (smoothCornerRound B_u ε₀) := by
    intro u b hb_lo hb_hi u_loc hu_loc B_u v_prev v_curr v_next a_abs
    have hL : B_u.length = 28 := hBu_len u
    have hne : B_u.length ≠ 0 := by omega
    have hpos : 0 < B_u.length := by omega
    let φ : ℝ := 2 * Real.pi * ((b : ℝ) + u_loc) / 28
    refine ⟨φ, ?_⟩
    unfold smoothCornerRound
    rw [dif_neg hne]
    dsimp only []
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hs_eq : (B_u.length : ℝ) * φ / (2 * Real.pi) = (b : ℝ) + u_loc := by
      dsimp only [φ]
      rw [hL]
      field_simp
      ring
    rcases hu_loc with ⟨hu_lo, hu_hi⟩
    have hfl : Int.floor ((b : ℝ) + u_loc + 1 / 2) = (b : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hidx_b : ((b : ℤ) % (B_u.length : ℤ)).toNat = b := by
      rw [hL, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    have hu_sub : ((b : ℝ) + u_loc) - ((b : ℤ) : ℝ) = u_loc := by push_cast; ring
    simp only [hs_eq, hfl, hidx_b, hu_sub]
    have hv_p : B_u[(b + B_u.length - 1) % B_u.length]'(Nat.mod_lt _ hpos) = v_prev :=
      hGetEq rfl (by rw [hL]; omega) _ _
    have hv_c : B_u[b % B_u.length]'(Nat.mod_lt _ hpos) = v_curr :=
      hGetEq rfl (by rw [hL]; omega) _ _
    have hv_n : B_u[(b + 1) % B_u.length]'(Nat.mod_lt _ hpos) = v_next :=
      hGetEq rfl (by rw [hL]; omega) _ _
    rw [hv_p, hv_c, hv_n]
    dsimp only [a_abs]
    ext i; simp; ring

  
  
  
  let S₂ : Set R3 :=
    eqRibbonThickBox gx gy ∩ {x : R3 | 0 < inner ℝ (x - M_B0) n_B0}

  have hConvS₂ : Convex ℝ S₂ := by
    apply Convex.inter
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx_z, px, hpx_seg, hx_xy⟩
      rcases hy with ⟨hy_z, py, hpy_seg, hy_xy⟩
      refine ⟨?_, a • px + b • py, convex_segment _ _ hpx_seg hpy_seg ha hb hab, ?_⟩
      · have hz_eq : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
        rw [hz_eq]
        have htri : |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
        nlinarith
      · have h0_eq : (a • x + b • y) 0 - (a • px + b • py) 0 =
            a * (x 0 - px 0) + b * (y 0 - py 0) := by simp; ring
        have h1_eq : (a • x + b • y) 1 - (a • px + b • py) 1 =
            a * (x 1 - px 1) + b * (y 1 - py 1) := by simp; ring
        rw [h0_eq, h1_eq]
        have hid : (a * (x 0 - px 0) + b * (y 0 - py 0)) ^ 2 +
            (a * (x 1 - px 1) + b * (y 1 - py 1)) ^ 2 =
            a * ((x 0 - px 0) ^ 2 + (x 1 - px 1) ^ 2) +
              b * ((y 0 - py 0) ^ 2 + (y 1 - py 1) ^ 2) -
            a * b * (((x 0 - px 0) - (y 0 - py 0)) ^ 2 +
                     ((x 1 - px 1) - (y 1 - py 1)) ^ 2) := by
          calc (a * (x 0 - px 0) + b * (y 0 - py 0)) ^ 2 +
              (a * (x 1 - px 1) + b * (y 1 - py 1)) ^ 2
            _ = (a + b) * (a * ((x 0 - px 0) ^ 2 + (x 1 - px 1) ^ 2) +
                           b * ((y 0 - py 0) ^ 2 + (y 1 - py 1) ^ 2)) -
                a * b * (((x 0 - px 0) - (y 0 - py 0)) ^ 2 +
                         ((x 1 - px 1) - (y 1 - py 1)) ^ 2) := by ring
            _ = a * ((x 0 - px 0) ^ 2 + (x 1 - px 1) ^ 2) +
                  b * ((y 0 - py 0) ^ 2 + (y 1 - py 1) ^ 2) -
                a * b * (((x 0 - px 0) - (y 0 - py 0)) ^ 2 +
                         ((x 1 - px 1) - (y 1 - py 1)) ^ 2) := by rw [hab, one_mul]
        have hsq_nn : 0 ≤ a * b * (((x 0 - px 0) - (y 0 - py 0)) ^ 2 +
            ((x 1 - px 1) - (y 1 - py 1)) ^ 2) :=
          mul_nonneg (mul_nonneg ha hb) (by positivity)
        have ha_xy : a * ((x 0 - px 0) ^ 2 + (x 1 - px 1) ^ 2) ≤ a * (8 / 1024 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hx_xy ha
        have hb_xy : b * ((y 0 - py 0) ^ 2 + (y 1 - py 1) ^ 2) ≤ b * (8 / 1024 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hy_xy hb
        linarith
    · intro x hx y hy a b ha hb hab
      change 0 < inner ℝ ((a • x + b • y) - M_B0) n_B0
      have hx' : 0 < inner ℝ (x - M_B0) n_B0 := hx
      have hy' : 0 < inner ℝ (y - M_B0) n_B0 := hy
      have hsub : (a • x + b • y) - M_B0 = a • (x - M_B0) + b • (y - M_B0) := by
        calc (a • x + b • y) - M_B0
          _ = (a • x + b • y) - (1 : ℝ) • M_B0 := by rw [one_smul]
          _ = (a • x + b • y) - (a + b) • M_B0 := by rw [hab]
          _ = a • (x - M_B0) + b • (y - M_B0) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith

  have hRiserS₂ : ∀ z : ℝ, |z| ≤ 16 / 1024 → BraidClosure.mkR3 gx gy z ∈ S₂ := by
    intro z hz
    refine ⟨⟨?_, BraidClosure.mkR3 gx gy 0, left_mem_segment ℝ _ _, ?_⟩, ?_⟩
    · simpa [hMkR3_2] using hz
    · simp [hMkR3_0, hMkR3_1]; norm_num
    · change 0 < inner ℝ (BraidClosure.mkR3 gx gy z - M_B0) n_B0
      rw [hInner3]
      have hge := hL1_ge
      rw [hInner3] at hge
      simp [M_B0, n_B0, q4096ToR3, hMkR3_0, hMkR3_1, hMkR3_2] at hge ⊢
      linarith

  have hNeckS₂ : ∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      ∀ c : ℝ, |c| ≤ 1 / 40 + (9 / 40) * ε₀ →
      (M_B0 + u • n_B0) + c • d_riser ∈ S₂ := by
    intro u ⟨hu_pos, hu_hi⟩ c hc
    have hc32 : |c| ≤ 1 / 32 := le_trans hc (by norm_num [ε₀])
    rcases abs_le.mp hc32 with ⟨hc_lo, hc_hi⟩
    refine ⟨⟨?_, M_B0, right_mem_segment ℝ _ _, ?_⟩, ?_⟩
    · have hz_eq : ((M_B0 + u • n_B0) + c • d_riser) 2 = c * (320 / 1024 : ℝ) := by
        simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, hMkR3_2]
      rw [hz_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 320 / 1024)]
      linarith
    · have h0_eq : ((M_B0 + u • n_B0) + c • d_riser) 0 - M_B0 0 =
          u * (4 / 5 : ℝ) + c * (3 / 1024 : ℝ) := by
        simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, hMkR3_0]; ring
      have h1_eq : ((M_B0 + u • n_B0) + c • d_riser) 1 - M_B0 1 =
          u * (3 / 5 : ℝ) + c * (-4 / 1024 : ℝ) := by
        simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, hMkR3_1]; ring
      rw [h0_eq, h1_eq]
      have hsq : (u * (4 / 5 : ℝ) + c * (3 / 1024 : ℝ)) ^ 2 +
          (u * (3 / 5 : ℝ) + c * (-4 / 1024 : ℝ)) ^ 2 =
          u ^ 2 + c ^ 2 * (25 / 1048576 : ℝ) := by ring
      rw [hsq]
      have hu2 : u ^ 2 ≤ (5 / 16384 : ℝ) ^ 2 := by nlinarith
      have hc2 : c ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith
      nlinarith
    · change 0 < inner ℝ (((M_B0 + u • n_B0) + c • d_riser) - M_B0) n_B0
      rw [hInner3]
      simp [M_B0, n_B0, d_riser, q4096ToR3, q1024ToR3, hMkR3_0, hMkR3_1, hMkR3_2]
      linarith

  have hPlCurve_unit : ∀ (V : List R3) (h3 : 3 ≤ V.length) (m : ℕ) (hm : m < V.length)
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1),
      plCurve V ((m : ℝ) + α) =
        (1 - α) • (V[m]'hm) + α • (V[(m + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
    intro V h3 m hm α hα0 hα1
    have hne : V.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_le : (m : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
    unfold plCurve
    rw [dif_neg hne]
    have hfl_div : Int.floor (((m : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
      exact ⟨div_nonneg (by positivity) hn_pos.le, (div_lt_one hn_pos).mpr (by linarith)⟩
    have hs_eq : ((m : ℝ) + α) - (V.length : ℝ) * (0 : ℝ) = (m : ℝ) + α := by ring
    have hfl_s : Int.floor ((m : ℝ) + α) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [hfl_div, Int.cast_zero, hs_eq, hfl_s, Int.toNat_natCast]
    have hα_sub : (m : ℝ) + α - (m : ℝ) = α := by ring
    simp only [hα_sub]
    rw [hGetEq rfl (Nat.mod_eq_of_lt hm) _ hm]

  have hEdgeSub : ∀ (V : List R3) (h3 : 3 ≤ V.length) (i : Fin V.length),
      segment ℝ (V[i.val]'i.isLt)
        (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
        plPolyImage V := by
    intro V h3 i x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have hn_pos : 0 < V.length := Nat.zero_lt_of_lt i.isLt
    rcases lt_or_eq_of_le hα1 with hα_lt | rfl
    · have hi_le : (i.val : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      refine ⟨(i.val : ℝ) + α, ⟨by positivity, by linarith⟩, ?_⟩
      exact hPlCurve_unit V h3 i.val i.isLt α hα0 hα_lt
    · let j : ℕ := (i.val + 1) % V.length
      have hj_lt : j < V.length := Nat.mod_lt _ hn_pos
      have hj_real : (j : ℝ) < (V.length : ℝ) := Nat.cast_lt.mpr hj_lt
      refine ⟨(j : ℝ) + 0, ⟨by positivity, by linarith⟩, ?_⟩
      rw [hPlCurve_unit V h3 j hj_lt 0 le_rfl zero_lt_one]
      simp [j]

  have hCornerTriEq : ∀ (V : List R3) (h3 : 3 ≤ V.length) (k : Fin V.length),
      cornerTri V ε₀ k = convexHull ℝ
        ({(1 - ε₀) • (V[k.val]'k.isLt) +
            ε₀ • (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))),
          V[k.val]'k.isLt,
          (1 - ε₀) • (V[k.val]'k.isLt) +
            ε₀ • (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))} : Set R3) := by
    intro V h3 k
    have hn_pos : 0 < V.length := Nat.zero_lt_of_lt k.isLt
    have h_plus : plCurve V ((k.val : ℝ) + ε₀) =
        (1 - ε₀) • (V[k.val]'k.isLt) +
          ε₀ • (V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) :=
      hPlCurve_unit V h3 k.val k.isLt ε₀ hEps0_pos.le hEps0_lt1
    have h_minus : plCurve V ((k.val : ℝ) - ε₀) =
        (1 - ε₀) • (V[k.val]'k.isLt) +
          ε₀ • (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      by_cases hk0 : k.val = 0
      · have hne : V.length ≠ 0 := by omega
        have hn_r : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn_pos
        have h3_r : (3 : ℝ) ≤ (V.length : ℝ) := by exact_mod_cast h3
        have h_arg : (k.val : ℝ) - ε₀ = -ε₀ := by rw [hk0]; simp
        have h_rhs0 : V[k.val]'k.isLt = V[0]'hn_pos := hGetEq rfl hk0 _ _
        have h_rhs1 : V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) =
            V[(V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) :=
          hGetEq rfl (by rw [hk0, zero_add]) _ _
        rw [h_arg, h_rhs0, h_rhs1]
        unfold plCurve
        rw [dif_neg hne]
        have hfl_div : Int.floor ((-ε₀) / (V.length : ℝ)) = -1 := by
          rw [Int.floor_eq_iff]
          refine ⟨?_, ?_⟩
          · rw [Int.cast_neg, Int.cast_one, le_div_iff₀ hn_r]
            linarith
          · rw [Int.cast_neg, Int.cast_one, neg_add_cancel, div_lt_iff₀ hn_r]
            linarith
        have hs_eq : -ε₀ - (V.length : ℝ) * ((-1 : ℤ) : ℝ) =
            ((V.length - 1 : ℕ) : ℝ) + (1 - ε₀) := by
          have hsub1 : ((V.length - 1 : ℕ) : ℝ) = (V.length : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub1]; push_cast; ring
        have hfl_s : Int.floor (((V.length - 1 : ℕ) : ℝ) + (1 - ε₀)) =
            ((V.length - 1 : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        simp only [hfl_div, hs_eq, hfl_s, Int.toNat_natCast]
        have hα_eq : ((V.length - 1 : ℕ) : ℝ) + (1 - ε₀) - ((V.length - 1 : ℕ) : ℝ) = 1 - ε₀ := by
          ring
        have h1_sub : 1 - (1 - ε₀) = ε₀ := by ring
        simp only [hα_eq, h1_sub]
        have hlen1 : V.length - 1 + 1 = V.length := by omega
        have hm2 : V[(V.length - 1 + 1) % V.length]'(Nat.mod_lt _ hn_pos) = V[0]'hn_pos :=
          hGetEq rfl (by rw [hlen1, Nat.mod_self]) _ _
        rw [hm2, add_comm]
      · have hkm1_lt : k.val - 1 < V.length := by omega
        have harg : (k.val : ℝ) - ε₀ = ((k.val - 1 : ℕ) : ℝ) + (1 - ε₀) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [harg, hPlCurve_unit V h3 (k.val - 1) hkm1_lt (1 - ε₀) (by linarith) (by linarith)]
        have h1_sub : 1 - (1 - ε₀) = ε₀ := by ring
        have hm1 : V[k.val - 1]'hkm1_lt =
            V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) := by
          apply hGetEq rfl
          have : k.val + V.length - 1 = (k.val - 1) + V.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkm1_lt]
        have hm2 : V[(k.val - 1 + 1) % V.length]'(Nat.mod_lt _ hn_pos) = V[k.val]'k.isLt := by
          apply hGetEq rfl
          have : k.val - 1 + 1 = k.val := by omega
          rw [this, Nat.mod_eq_of_lt k.isLt]
        rw [h1_sub, hm1, hm2, add_comm]
    unfold cornerTri
    rw [h_minus, h_plus]

  have hRevS₁ : ∀ (V : List R3), 3 ≤ V.length →
      plPolyImage V ∪ (⋃ k : Fin V.length, cornerTri V ε₀ k) ⊆
        plPolyImage V.reverse ∪ (⋃ k : Fin V.reverse.length, cornerTri V.reverse ε₀ k) := by
    intro V h3 x hx
    have h3_rev : 3 ≤ V.reverse.length := by simp; exact h3
    have hn_pos : 0 < V.length := by omega
    rcases hx with hx_pl | hx_tri
    · rcases hx_pl with ⟨t, ⟨ht0, htn⟩, rfl⟩
      let m : ℕ := (Int.floor t).toNat
      have hfl_nn : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
      have hm_z : (m : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nn
      have hm_r : (m : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hm_z
      have hm_lt : m < V.length := by
        have hlt_r : (m : ℝ) < (V.length : ℝ) := by
          rw [hm_r]; exact lt_of_le_of_lt (Int.floor_le t) htn
        exact Nat.cast_lt.mp hlt_r
      let α : ℝ := t - (m : ℝ)
      have hα0 : 0 ≤ α := by dsimp [α]; rw [hm_r]; linarith [Int.floor_le t]
      have hα1 : α < 1 := by dsimp [α]; rw [hm_r]; linarith [Int.lt_floor_add_one t]
      have ht_eq : t = (m : ℝ) + α := by dsimp [α]; ring
      rw [ht_eq, hPlCurve_unit V h3 m hm_lt α hα0 hα1]
      have hseg_V : (1 - α) • (V[m]'hm_lt) + α • (V[(m + 1) % V.length]'(Nat.mod_lt _ hn_pos)) ∈
          segment ℝ (V[(m + 1) % V.length]'(Nat.mod_lt _ hn_pos)) (V[m]'hm_lt) := by
        rw [segment_symm, segment_eq_image]
        exact ⟨α, ⟨hα0, hα1.le⟩, rfl⟩
      let m1 : ℕ := (m + 1) % V.length
      have hm1_lt : m1 < V.length := Nat.mod_lt _ hn_pos
      let m' : Fin V.reverse.length := ⟨V.length - 1 - m1, by simp; omega⟩
      have hrev_a : V.reverse[m'.val]'m'.isLt = V[m1]'hm1_lt := by
        rw [List.getElem_reverse]
        exact hGetEq rfl (by dsimp [m']; omega) _ _
      have hrev_b : V.reverse[(m'.val + 1) % V.reverse.length]'(Nat.mod_lt _ (by simp; omega)) =
          V[m]'hm_lt := by
        rw [List.getElem_reverse]
        apply hGetEq rfl
        simp only [List.length_reverse, m', m1]
        by_cases hlt : m + 1 < V.length
        · rw [Nat.mod_eq_of_lt hlt]
          have ha : V.length - 1 - (m + 1) + 1 = V.length - 1 - m := by omega
          rw [ha, Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq : m + 1 = V.length := by omega
          rw [heq, Nat.mod_self, Nat.sub_zero]
          have hb : V.length - 1 + 1 = V.length := by omega
          rw [hb, Nat.mod_self, Nat.sub_zero]
          omega
      have hseg_eq : segment ℝ (V[m1]'hm1_lt) (V[m]'hm_lt) =
          segment ℝ (V.reverse[m'.val]'m'.isLt)
            (V.reverse[(m'.val + 1) % V.reverse.length]'(Nat.mod_lt _ (by simp; omega))) := by
        rw [hrev_a, hrev_b]
      change (1 - α) • (V[m]'hm_lt) + α • (V[m1]'hm1_lt) ∈
        segment ℝ (V[m1]'hm1_lt) (V[m]'hm_lt) at hseg_V
      rw [hseg_eq] at hseg_V
      exact Or.inl (hEdgeSub V.reverse h3_rev m' hseg_V)
    · rcases Set.mem_iUnion.mp hx_tri with ⟨k, hk⟩
      rw [hCornerTriEq V h3 k] at hk
      let k' : Fin V.reverse.length := ⟨V.length - 1 - k.val, by simp; omega⟩
      have hrc : V.reverse[k'.val]'k'.isLt = V[k.val]'k.isLt := by
        rw [List.getElem_reverse]
        exact hGetEq rfl (by dsimp [k']; omega) _ _
      have hrp : V.reverse[(k'.val + V.reverse.length - 1) % V.reverse.length]'(Nat.mod_lt _ (by simp; omega)) =
          V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply hGetEq rfl
        simp only [List.length_reverse, k']
        by_cases h1 : k.val + 1 < V.length
        · rw [Nat.mod_eq_of_lt h1]
          have ha : V.length - 1 - k.val + V.length - 1 = (V.length - 2 - k.val) + V.length := by omega
          rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq : k.val + 1 = V.length := by omega
          have hb : V.length - 1 - k.val = 0 := by omega
          rw [heq, Nat.mod_self, hb, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      have hrn : V.reverse[(k'.val + 1) % V.reverse.length]'(Nat.mod_lt _ (by simp; omega)) =
          V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply hGetEq rfl
        simp only [List.length_reverse, k']
        by_cases h0 : k.val = 0
        · rw [h0, Nat.sub_zero]
          have ha : V.length - 1 + 1 = V.length := by omega
          rw [ha, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have ha : V.length - 1 - k.val + 1 = V.length - k.val := by omega
          have hb : k.val + V.length - 1 = (k.val - 1) + V.length := by omega
          rw [ha, Nat.mod_eq_of_lt (by omega), hb, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hset_eq :
          ({(1 - ε₀) • (V[k.val]'k.isLt) +
              ε₀ • (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos)),
            V[k.val]'k.isLt,
            (1 - ε₀) • (V[k.val]'k.isLt) +
              ε₀ • (V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos))} : Set R3) =
          ({(1 - ε₀) • (V.reverse[k'.val]'k'.isLt) +
              ε₀ • (V.reverse[(k'.val + V.reverse.length - 1) % V.reverse.length]'(Nat.mod_lt _ (by simp; omega))),
            V.reverse[k'.val]'k'.isLt,
            (1 - ε₀) • (V.reverse[k'.val]'k'.isLt) +
              ε₀ • (V.reverse[(k'.val + 1) % V.reverse.length]'(Nat.mod_lt _ (by simp; omega)))} : Set R3) := by
        rw [hrc, hrp, hrn]
        ext z; simp; tauto
      rw [hset_eq, ← hCornerTriEq V.reverse h3_rev k'] at hk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k', hk⟩)

  
  
  
  have hEnt1 : riserEntryPt gx gy 1 = p_top := by
    unfold riserEntryPt; simp [p_top]
  have hExt1 : riserExitPt gx gy 1 = p_bot := by
    unfold riserExitPt
    apply hExtR3 <;> simp [p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring

  have hPos : ∀ (A_L B_L : List R3),
      3 ≤ (A_L ++ [p_top, p_bot] ++ B_L).length →
      ∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
        let V₀ := A_L ++ [p_top, p_bot] ++ B_L
        let W₀ := A_L ++ splicedMiterBlockBufferedAt u gx gy 1 ++ B_L
        Set.range (smoothCornerRound W₀ ε₀) ⊆
          (plPolyImage V₀ ∪ ⋃ k : Fin V₀.length, cornerTri V₀ ε₀ k) ∪ S₂ ∪
          Set.range (smoothCornerRound (miterOffsetVerts u) ε₀) := by
    intro A_L B_L hLen0 u hu V₀ W₀
    rintro _ ⟨θ, rfl⟩
    let a : ℕ := A_L.length
    let b : ℕ := B_L.length
    have hm_eq : V₀.length = a + 2 + b := by
      simp [V₀, a, b, List.length_append]; omega
    have hm_ge3 : 3 ≤ V₀.length := hLen0
    have hab_ge1 : 1 ≤ a + b := by omega
    let B_u : List R3 := miterOffsetVerts u
    have hBuL : B_u.length = 28 := hBu_len u
    let M_B_u : R3 := M_B0 + u • n_B0
    let neckTop : R3 := M_B_u + (1 / 40 : ℝ) • d_riser
    let neckBot : R3 := M_B_u - (1 / 40 : ℝ) • d_riser
    let posBlk : List R3 :=
      [p_top, buf_top, q_top, neckTop] ++ (B_u.drop 1).take 27 ++
        [neckBot, q_bot, buf_bot, p_bot]
    have hPosBlk_len : posBlk.length = 35 := by simp [posBlk, hBuL]
    have hBlk1_eq : splicedMiterBlockBufferedAt u gx gy 1 = posBlk := by
      unfold splicedMiterBlockBufferedAt
      have h01 : (0 : ℝ) ≤ 1 := zero_le_one
      simp only [h01, ↓reduceIte, hBu_head u]
      rfl
    have hW₀_eq : W₀ = A_L ++ posBlk ++ B_L := by
      dsimp only [W₀]; rw [hBlk1_eq]
    have hV₀_eq : V₀ = A_L ++ [p_top, p_bot] ++ B_L := rfl
    have hN_eq : W₀.length = a + 35 + b := by
      rw [hW₀_eq]; simp [a, b, hPosBlk_len, List.length_append]; omega
    have hN_ge3 : 3 ≤ W₀.length := by omega

    have hW₀_mid : ∀ (p : ℕ) (hp : p < 35) (hw : a + p < W₀.length),
        W₀[a + p]'hw = posBlk[p]'(by rw [hPosBlk_len]; exact hp) := by
      intro p hp hw
      have hw' : a + p < (A_L ++ posBlk ++ B_L).length := hW₀_eq ▸ hw
      rw [hGetEq hW₀_eq rfl hw hw']
      rw [hAppL (A_L ++ posBlk) B_L (a + p) (by simp [a, hPosBlk_len]; omega) hw']
      rw [hAppR A_L posBlk (a + p) (by simp [a]) _ (by simp [a, hPosBlk_len]; omega)]
      exact hGetEq rfl (by simp [a]) _ _

    have hPos_0 : posBlk[0]'(by rw [hPosBlk_len]; omega) = p_top := rfl
    have hPos_1 : posBlk[1]'(by rw [hPosBlk_len]; omega) = buf_top := rfl
    have hPos_2 : posBlk[2]'(by rw [hPosBlk_len]; omega) = q_top := rfl
    have hPos_3 : posBlk[3]'(by rw [hPosBlk_len]; omega) = neckTop := rfl
    have hPos_mid : ∀ (j : ℕ) (hj : j < 27),
        posBlk[4 + j]'(by rw [hPosBlk_len]; omega) = B_u[1 + j]'(by rw [hBuL]; omega) := by
      intro j hj
      let L4_top : List R3 := [p_top, buf_top, q_top, neckTop]
      let L4_bot : List R3 := [neckBot, q_bot, buf_bot, p_bot]
      change (L4_top ++ (B_u.drop 1).take 27 ++ L4_bot)[4 + j]'(by rw [hPosBlk_len]; omega) = _
      rw [hAppL (L4_top ++ (B_u.drop 1).take 27) L4_bot (4 + j)
        (by simp [L4_top, hBuL]; omega) _]
      rw [hAppR L4_top ((B_u.drop 1).take 27) (4 + j)
        (by simp [L4_top]) _ (by simp [L4_top, hBuL]; omega)]
      have hsub : 4 + j - L4_top.length = j := by simp [L4_top]
      rw [hGetEq rfl hsub _ (by simp [hBuL]; omega)]
      simp only [List.getElem_take, List.getElem_drop]
    have hPos_bot4 : ∀ (j : ℕ) (hj : j < 4),
        posBlk[31 + j]'(by rw [hPosBlk_len]; omega) =
          ([neckBot, q_bot, buf_bot, p_bot] : List R3)[j]'(by simp; exact hj) := by
      intro j hj
      let L31 : List R3 := [p_top, buf_top, q_top, neckTop] ++ (B_u.drop 1).take 27
      let L4_bot : List R3 := [neckBot, q_bot, buf_bot, p_bot]
      have hL31 : L31.length = 31 := by simp [L31, hBuL]
      change (L31 ++ L4_bot)[31 + j]'(by rw [hPosBlk_len]; omega) = L4_bot[j]'(by simp [L4_bot]; exact hj)
      rw [hAppR L31 L4_bot (31 + j) (by omega) _ (by simp [hL31, L4_bot]; exact hj)]
      exact hGetEq rfl (by omega) _ _
    have hPos_31 : posBlk[31]'(by rw [hPosBlk_len]; omega) = neckBot := hPos_bot4 0 (by omega)
    have hPos_32 : posBlk[32]'(by rw [hPosBlk_len]; omega) = q_bot := hPos_bot4 1 (by omega)
    have hPos_33 : posBlk[33]'(by rw [hPosBlk_len]; omega) = buf_bot := hPos_bot4 2 (by omega)
    have hPos_34 : posBlk[34]'(by rw [hPosBlk_len]; omega) = p_bot := hPos_bot4 3 (by omega)

    have hV₀_a : V₀[a]'(by omega) = p_top := by
      dsimp only [V₀]
      rw [hAppL (A_L ++ [p_top, p_bot]) B_L a (by simp [a]) _]
      rw [hAppR A_L [p_top, p_bot] a (by simp [a]) _ (by simp [a])]
      simp [a]
    have hV₀_a1 : V₀[a + 1]'(by omega) = p_bot := by
      dsimp only [V₀]
      rw [hAppL (A_L ++ [p_top, p_bot]) B_L (a + 1) (by simp [a]) _]
      rw [hAppR A_L [p_top, p_bot] (a + 1) (by simp [a]) _ (by simp [a])]
      have hsub : a + 1 - A_L.length = 1 := by simp [a]
      simp [hsub]
    let E_riser : Set R3 := segment ℝ p_top p_bot
    have hE_sub : E_riser ⊆ plPolyImage V₀ := by
      intro z hz
      let i_ris : Fin V₀.length := ⟨a, by omega⟩
      have hnext : V₀[(i_ris.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = p_bot := by
        rw [hGetEq rfl (Nat.mod_eq_of_lt (show a + 1 < V₀.length by omega)) _ (by omega)]
        exact hV₀_a1
      have hcurr : V₀[i_ris.val]'i_ris.isLt = p_top := hV₀_a
      have hz' : z ∈ segment ℝ (V₀[i_ris.val]'i_ris.isLt)
          (V₀[(i_ris.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega))) := by
        rwa [hcurr, hnext]
      exact hEdgeSub V₀ hm_ge3 i_ris hz'
    have hConv_E : Convex ℝ E_riser := convex_segment p_top p_bot
    have hp_top_E : p_top ∈ E_riser := left_mem_segment ℝ p_top p_bot
    have hp_bot_E : p_bot ∈ E_riser := right_mem_segment ℝ p_top p_bot
    have hbuf_top_E : buf_top ∈ E_riser := by
      dsimp only [E_riser]; rw [segment_eq_image]
      refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply hExtR3 <;> simp [buf_top, p_top, p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
    have hq_top_E : q_top ∈ E_riser := by
      dsimp only [E_riser]; rw [segment_eq_image]
      refine ⟨19 / 40, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply hExtR3 <;> simp [q_top, p_top, p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
    have hq_bot_E : q_bot ∈ E_riser := by
      dsimp only [E_riser]; rw [segment_eq_image]
      refine ⟨21 / 40, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply hExtR3 <;> simp [q_bot, p_top, p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
    have hbuf_bot_E : buf_bot ∈ E_riser := by
      dsimp only [E_riser]; rw [segment_eq_image]
      refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply hExtR3 <;> simp [buf_bot, p_top, p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring

    have hW₀_left : ∀ (k : ℕ) (hk : k < a) (hw : k < W₀.length),
        W₀[k]'hw = A_L[k]'hk := by
      intro k hk hw
      have hw' : k < (A_L ++ posBlk ++ B_L).length := hW₀_eq ▸ hw
      rw [hGetEq hW₀_eq rfl hw hw']
      rw [hAppL (A_L ++ posBlk) B_L k (by simp; omega) hw']
      exact hAppL A_L posBlk k hk _

    have hV₀_left : ∀ (k : ℕ) (hk : k < a) (hv : k < V₀.length),
        V₀[k]'hv = A_L[k]'hk := by
      intro k hk hv
      have hv' : k < (A_L ++ [p_top, p_bot] ++ B_L).length := hv
      rw [hGetEq hV₀_eq rfl hv hv']
      rw [hAppL (A_L ++ [p_top, p_bot]) B_L k (by simp; omega) hv']
      exact hAppL A_L [p_top, p_bot] k hk _

    have hW₀_right : ∀ (r : ℕ) (hr : r < b) (hw : a + 35 + r < W₀.length),
        W₀[a + 35 + r]'hw = B_L[r]'hr := by
      intro r hr hw
      have hw' : a + 35 + r < (A_L ++ posBlk ++ B_L).length := hW₀_eq ▸ hw
      rw [hGetEq hW₀_eq rfl hw hw']
      rw [hAppR (A_L ++ posBlk) B_L (a + 35 + r)
        (by simp [a, hPosBlk_len]) hw' (by simp [a, hPosBlk_len]; exact hr)]
      exact hGetEq rfl (by simp [a, hPosBlk_len]) _ hr

    have hV₀_right : ∀ (r : ℕ) (hr : r < b) (hv : a + 2 + r < V₀.length),
        V₀[a + 2 + r]'hv = B_L[r]'hr := by
      intro r hr hv
      have hv' : a + 2 + r < (A_L ++ [p_top, p_bot] ++ B_L).length := hv
      rw [hGetEq hV₀_eq rfl hv hv']
      rw [hAppR (A_L ++ [p_top, p_bot]) B_L (a + 2 + r)
        (by simp [a]) hv' (by simp [a]; exact hr)]
      exact hGetEq rfl (by simp [a]) _ hr

    have hPrev_at_a :
        W₀[(a + W₀.length - 1) % W₀.length]'(Nat.mod_lt _ (by omega)) =
          V₀[(a + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) := by
      by_cases ha0 : a = 0
      · have hb1 : 1 ≤ b := by omega
        have hW_idx : (a + W₀.length - 1) % W₀.length = a + 35 + (b - 1) := by
          rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hV_idx : (a + V₀.length - 1) % V₀.length = a + 2 + (b - 1) := by
          rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : W₀[(a + W₀.length - 1) % W₀.length]'(Nat.mod_lt _ (by omega)) =
            B_L[b - 1]'(by omega) := by
          rw [hGetEq rfl hW_idx _ (by omega)]
          exact hW₀_right (b - 1) (by omega) (by omega)
        have h2 : V₀[(a + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
            B_L[b - 1]'(by omega) := by
          rw [hGetEq rfl hV_idx _ (by omega)]
          exact hV₀_right (b - 1) (by omega) (by omega)
        rw [h1, h2]
      · have hW_idx : (a + W₀.length - 1) % W₀.length = a - 1 := by
          have : a + W₀.length - 1 = (a - 1) + W₀.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hV_idx : (a + V₀.length - 1) % V₀.length = a - 1 := by
          have : a + V₀.length - 1 = (a - 1) + V₀.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h1 : W₀[(a + W₀.length - 1) % W₀.length]'(Nat.mod_lt _ (by omega)) =
            A_L[a - 1]'(by omega) := by
          rw [hGetEq rfl hW_idx _ (by omega)]
          exact hW₀_left (a - 1) (by omega) (by omega)
        have h2 : V₀[(a + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
            A_L[a - 1]'(by omega) := by
          rw [hGetEq rfl hV_idx _ (by omega)]
          exact hV₀_left (a - 1) (by omega) (by omega)
        rw [h1, h2]

    have hNext_at_end :
        W₀[(a + 35) % W₀.length]'(Nat.mod_lt _ (by omega)) =
          V₀[(a + 2) % V₀.length]'(Nat.mod_lt _ (by omega)) := by
      by_cases hb0 : b = 0
      · have ha1 : 1 ≤ a := by omega
        have hW_idx : (a + 35) % W₀.length = 0 := by
          have : a + 35 = W₀.length := by omega
          rw [this, Nat.mod_self]
        have hV_idx : (a + 2) % V₀.length = 0 := by
          have : a + 2 = V₀.length := by omega
          rw [this, Nat.mod_self]
        have h1 : W₀[(a + 35) % W₀.length]'(Nat.mod_lt _ (by omega)) = A_L[0]'(by omega) := by
          rw [hGetEq rfl hW_idx _ (by omega)]
          exact hW₀_left 0 (by omega) (by omega)
        have h2 : V₀[(a + 2) % V₀.length]'(Nat.mod_lt _ (by omega)) = A_L[0]'(by omega) := by
          rw [hGetEq rfl hV_idx _ (by omega)]
          exact hV₀_left 0 (by omega) (by omega)
        rw [h1, h2]
      · have hW_idx : (a + 35) % W₀.length = a + 35 + 0 := by
          rw [add_zero]; exact Nat.mod_eq_of_lt (by omega)
        have hV_idx : (a + 2) % V₀.length = a + 2 + 0 := by
          rw [add_zero]; exact Nat.mod_eq_of_lt (by omega)
        have h1 : W₀[(a + 35) % W₀.length]'(Nat.mod_lt _ (by omega)) = B_L[0]'(by omega) := by
          rw [hGetEq rfl hW_idx _ (by omega)]
          exact hW₀_right 0 (by omega) (by omega)
        have h2 : V₀[(a + 2) % V₀.length]'(Nat.mod_lt _ (by omega)) = B_L[0]'(by omega) := by
          rw [hGetEq rfl hV_idx _ (by omega)]
          exact hV₀_right 0 (by omega) (by omega)
        rw [h1, h2]

    obtain ⟨idx, u_loc, a_abs, v_prev, v_curr, v_next,
        hv_p_def, hv_c_def, hv_n_def,
        ⟨hu_lo, hu_hi⟩, ha_def, ha_ge, ha_le,
        hy_mid, hy_in, hy_cor, hy_out⟩ := hCellDecomp W₀ hN_ge3 θ
    set y : R3 := smoothCornerRound W₀ ε₀ θ

    have hMatchInit : ∀ (i₀ : Fin V₀.length),
        v_prev = V₀[(i₀.val + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) →
        v_curr = V₀[i₀.val]'i₀.isLt →
        v_next = V₀[(i₀.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) →
        y ∈ plPolyImage V₀ ∪ ⋃ k : Fin V₀.length, cornerTri V₀ ε₀ k := by
      intro i₀ hp hc hn
      by_cases h1 : u_loc ≤ -ε₀
      · have hseg := (hy_in h1).1
        rw [hp, hc] at hseg
        let i_prev : Fin V₀.length := ⟨(i₀.val + V₀.length - 1) % V₀.length, Nat.mod_lt _ (by omega)⟩
        have hsucc : V₀[(i_prev.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = V₀[i₀.val]'i₀.isLt := by
          apply hGetEq rfl
          dsimp [i_prev]
          rw [Nat.mod_add_mod]
          have : i₀.val + V₀.length - 1 + 1 = i₀.val + V₀.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
        rw [← hsucc] at hseg
        exact Or.inl (hEdgeSub V₀ hm_ge3 i_prev hseg)
      · by_cases h2 : ε₀ ≤ u_loc
        · have hseg := (hy_out h2).1
          rw [hc, hn] at hseg
          exact Or.inl (hEdgeSub V₀ hm_ge3 i₀ hseg)
        · have hmid : |u_loc| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
          have htri := hy_cor hmid
          rw [hp, hc, hn, ← hCornerTriEq V₀ hm_ge3 i₀] at htri
          exact Or.inr (Set.mem_iUnion.mpr ⟨i₀, htri⟩)

    by_cases h_extL : idx.val < a
    · let i₀ : Fin V₀.length := ⟨idx.val, by omega⟩
      refine Or.inl (Or.inl (hMatchInit i₀ ?_ ?_ ?_))
      · dsimp only [i₀]
        by_cases h0 : idx.val = 0
        · by_cases hb0 : b = 0
          · have hW_last : (idx.val + W₀.length - 1) % W₀.length = a + 34 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            have hV_last : (idx.val + V₀.length - 1) % V₀.length = a + 1 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            have h1 : v_prev = p_bot := by
              rw [hv_p_def, hGetEq rfl hW_last _ (by omega), hW₀_mid 34 (by omega) (by omega), hPos_34]
            have h2 : V₀[(idx.val + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = p_bot := by
              rw [hGetEq rfl hV_last _ (by omega), hV₀_a1]
            rw [h1, h2]
          · have hW_last : (idx.val + W₀.length - 1) % W₀.length = a + 35 + (b - 1) := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            have hV_last : (idx.val + V₀.length - 1) % V₀.length = a + 2 + (b - 1) := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            have h1 : v_prev = B_L[b - 1]'(by omega) := by
              rw [hv_p_def, hGetEq rfl hW_last _ (by omega)]
              exact hW₀_right (b - 1) (by omega) (by omega)
            have h2 : V₀[(idx.val + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
                B_L[b - 1]'(by omega) := by
              rw [hGetEq rfl hV_last _ (by omega)]
              exact hV₀_right (b - 1) (by omega) (by omega)
            rw [h1, h2]
        · have hW_p : (idx.val + W₀.length - 1) % W₀.length = idx.val - 1 := by
            have : idx.val + W₀.length - 1 = (idx.val - 1) + W₀.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hV_p : (idx.val + V₀.length - 1) % V₀.length = idx.val - 1 := by
            have : idx.val + V₀.length - 1 = (idx.val - 1) + V₀.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h1 : v_prev = A_L[idx.val - 1]'(by omega) := by
            rw [hv_p_def, hGetEq rfl hW_p _ (by omega)]
            exact hW₀_left (idx.val - 1) (by omega) (by omega)
          have h2 : V₀[(idx.val + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
              A_L[idx.val - 1]'(by omega) := by
            rw [hGetEq rfl hV_p _ (by omega)]
            exact hV₀_left (idx.val - 1) (by omega) (by omega)
          rw [h1, h2]
      · dsimp only [i₀]
        have h1 : v_curr = A_L[idx.val]'h_extL := by
          rw [hv_c_def]; exact hW₀_left idx.val h_extL idx.isLt
        have h2 : V₀[idx.val]'i₀.isLt = A_L[idx.val]'h_extL :=
          hV₀_left idx.val h_extL i₀.isLt
        rw [h1, h2]
      · dsimp only [i₀]
        have hWn : (idx.val + 1) % W₀.length = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hVn : (idx.val + 1) % V₀.length = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hlt : idx.val + 1 < a
        · have h1 : v_next = A_L[idx.val + 1]'hlt := by
            rw [hv_n_def, hGetEq rfl hWn _ (by omega)]
            exact hW₀_left (idx.val + 1) hlt (by omega)
          have h2 : V₀[(idx.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
              A_L[idx.val + 1]'hlt := by
            rw [hGetEq rfl hVn _ (by omega)]
            exact hV₀_left (idx.val + 1) hlt (by omega)
          rw [h1, h2]
        · have heq_a : idx.val + 1 = a := by omega
          have hWn' : (idx.val + 1) % W₀.length = a + 0 := by rw [hWn, heq_a, add_zero]
          have hVn' : (idx.val + 1) % V₀.length = a := by rw [hVn, heq_a]
          have h1 : v_next = p_top := by
            rw [hv_n_def, hGetEq rfl hWn' _ (by omega), hW₀_mid 0 (by omega) (by omega), hPos_0]
          have h2 : V₀[(idx.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = p_top := by
            rw [hGetEq rfl hVn' _ (by omega), hV₀_a]
          rw [h1, h2]
    · by_cases h_extR : a + 35 ≤ idx.val
      · let j : ℕ := idx.val - (a + 35)
        have hj_lt : j < b := by have := idx.isLt; omega
        let i₀ : Fin V₀.length := ⟨a + 2 + j, by omega⟩
        refine Or.inl (Or.inl (hMatchInit i₀ ?_ ?_ ?_))
        · dsimp only [i₀]
          by_cases hj0 : j = 0
          · have hWp : (idx.val + W₀.length - 1) % W₀.length = a + 34 := by
              have : idx.val + W₀.length - 1 = (a + 34) + W₀.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hVp : (a + 2 + j + V₀.length - 1) % V₀.length = a + 1 := by
              have : a + 2 + j + V₀.length - 1 = (a + 1) + V₀.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h1 : v_prev = p_bot := by
              rw [hv_p_def, hGetEq rfl hWp _ (by omega), hW₀_mid 34 (by omega) (by omega), hPos_34]
            have h2 : V₀[(a + 2 + j + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
                p_bot := by
              rw [hGetEq rfl hVp _ (by omega), hV₀_a1]
            rw [h1, h2]
          · have hWp : (idx.val + W₀.length - 1) % W₀.length = a + 35 + (j - 1) := by
              have : idx.val + W₀.length - 1 = (a + 35 + (j - 1)) + W₀.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hVp : (a + 2 + j + V₀.length - 1) % V₀.length = a + 2 + (j - 1) := by
              have : a + 2 + j + V₀.length - 1 = (a + 2 + (j - 1)) + V₀.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h1 : v_prev = B_L[j - 1]'(by omega) := by
              rw [hv_p_def, hGetEq rfl hWp _ (by omega)]
              exact hW₀_right (j - 1) (by omega) (by omega)
            have h2 : V₀[(a + 2 + j + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
                B_L[j - 1]'(by omega) := by
              rw [hGetEq rfl hVp _ (by omega)]
              exact hV₀_right (j - 1) (by omega) (by omega)
            rw [h1, h2]
        · dsimp only [i₀]
          have hWc : idx.val = a + 35 + j := by omega
          have h1 : v_curr = B_L[j]'hj_lt := by
            rw [hv_c_def, hGetEq rfl hWc _ (by omega)]
            exact hW₀_right j hj_lt (by omega)
          have h2 : V₀[a + 2 + j]'i₀.isLt = B_L[j]'hj_lt :=
            hV₀_right j hj_lt i₀.isLt
          rw [h1, h2]
        · dsimp only [i₀]
          by_cases hj1 : j + 1 < b
          · have hWn : (idx.val + 1) % W₀.length = a + 35 + (j + 1) := by
              have : idx.val + 1 = a + 35 + (j + 1) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hVn : (a + 2 + j + 1) % V₀.length = a + 2 + (j + 1) := by
              have : a + 2 + j + 1 = a + 2 + (j + 1) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have h1 : v_next = B_L[j + 1]'hj1 := by
              rw [hv_n_def, hGetEq rfl hWn _ (by omega)]
              exact hW₀_right (j + 1) hj1 (by omega)
            have h2 : V₀[(a + 2 + j + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = B_L[j + 1]'hj1 := by
              rw [hGetEq rfl hVn _ (by omega)]
              exact hV₀_right (j + 1) hj1 (by omega)
            rw [h1, h2]
          · have hWn : (idx.val + 1) % W₀.length = 0 := by
              have : idx.val + 1 = W₀.length := by have := idx.isLt; omega
              rw [this, Nat.mod_self]
            have hVn : (a + 2 + j + 1) % V₀.length = 0 := by
              have : a + 2 + j + 1 = V₀.length := by omega
              rw [this, Nat.mod_self]
            by_cases ha0 : a = 0
            · have hWn0 : (idx.val + 1) % W₀.length = a + 0 := by rw [hWn, ha0]
              have hVn0 : (a + 2 + j + 1) % V₀.length = a := by rw [hVn, ha0]
              have h1 : v_next = p_top := by
                rw [hv_n_def, hGetEq rfl hWn0 _ (by omega), hW₀_mid 0 (by omega) (by omega), hPos_0]
              have h2 : V₀[(a + 2 + j + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = p_top := by
                rw [hGetEq rfl hVn0 _ (by omega), hV₀_a]
              rw [h1, h2]
            · have h1 : v_next = A_L[0]'(by omega) := by
                rw [hv_n_def, hGetEq rfl hWn _ (by omega)]
                exact hW₀_left 0 (by omega) (by omega)
              have h2 : V₀[(a + 2 + j + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = A_L[0]'(by omega) := by
                rw [hGetEq rfl hVn _ (by omega)]
                exact hV₀_left 0 (by omega) (by omega)
              rw [h1, h2]
      · let p_idx : ℕ := idx.val - a
        have hp_lt : p_idx < 35 := by omega
        have hidx_eq : idx.val = a + p_idx := by omega
        have hv_curr_blk : v_curr = posBlk[p_idx]'(by rw [hPosBlk_len]; exact hp_lt) := by
          rw [hv_c_def, hGetEq rfl hidx_eq _ (by omega)]
          exact hW₀_mid p_idx hp_lt (by omega)
        have hv_prev_blk : ∀ (hp1 : 1 ≤ p_idx),
            v_prev = posBlk[p_idx - 1]'(by rw [hPosBlk_len]; omega) := by
          intro hp1
          have hWp : (idx.val + W₀.length - 1) % W₀.length = a + (p_idx - 1) := by
            have : idx.val + W₀.length - 1 = (a + (p_idx - 1)) + W₀.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hv_p_def, hGetEq rfl hWp _ (by omega)]
          exact hW₀_mid (p_idx - 1) (by omega) (by omega)
        have hv_next_blk : ∀ (hp34 : p_idx < 34),
            v_next = posBlk[p_idx + 1]'(by rw [hPosBlk_len]; omega) := by
          intro hp34
          have hWn : (idx.val + 1) % W₀.length = a + (p_idx + 1) := by
            have : idx.val + 1 = a + (p_idx + 1) := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hv_n_def, hGetEq rfl hWn _ (by omega)]
          exact hW₀_mid (p_idx + 1) (by omega) (by omega)

        have hq_top_S2 : q_top ∈ S₂ := hRiserS₂ (8 / 1024) (by norm_num)
        have hq_top_buf_S2 : (1 - ε₀) • q_top + ε₀ • buf_top ∈ S₂ := by
          have heq : (1 - ε₀) • q_top + ε₀ • buf_top =
              BraidClosure.mkR3 gx gy ((1 - ε₀) * (8 / 1024 : ℝ) + ε₀ * (80 / 1024 : ℝ)) := by
            apply hExtR3 <;> simp [q_top, buf_top, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
          rw [heq]
          exact hRiserS₂ _ (by norm_num [ε₀])
        have hq_bot_S2 : q_bot ∈ S₂ := hRiserS₂ (-8 / 1024) (by norm_num)
        have hq_bot_buf_S2 : (1 - ε₀) • q_bot + ε₀ • buf_bot ∈ S₂ := by
          have heq : (1 - ε₀) • q_bot + ε₀ • buf_bot =
              BraidClosure.mkR3 gx gy ((1 - ε₀) * (-8 / 1024 : ℝ) + ε₀ * (-80 / 1024 : ℝ)) := by
            apply hExtR3 <;> simp [q_bot, buf_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
          rw [heq]
          exact hRiserS₂ _ (by norm_num [ε₀])
        have hnt_S2 : neckTop ∈ S₂ := hNeckS₂ u hu (1 / 40) (by norm_num [ε₀])
        have hnt_b1_S2 :
            (1 - ε₀) • neckTop + ε₀ • (B_u[1]'(by rw [hBuL]; omega)) ∈ S₂ := by
          have heq : (1 - ε₀) • neckTop + ε₀ • (B_u[1]'(by rw [hBuL]; omega)) =
              M_B_u + (1 / 40 + (9 / 40) * ε₀) • d_riser := by
            rw [hBu1 u]; dsimp only [neckTop, M_B_u]; ext i; simp; ring
          rw [heq]
          exact hNeckS₂ u hu (1 / 40 + (9 / 40) * ε₀) (by rw [abs_of_pos (by norm_num [ε₀])])
        have hnb_S2 : neckBot ∈ S₂ := by
          have heq : neckBot = M_B_u + (-1 / 40 : ℝ) • d_riser := by
            dsimp only [neckBot]; ext i; simp; ring
          rw [heq]
          exact hNeckS₂ u hu (-1 / 40) (by norm_num [ε₀])
        have hnb_b27_S2 :
            (1 - ε₀) • neckBot + ε₀ • (B_u[27]'(by rw [hBuL]; omega)) ∈ S₂ := by
          have heq : (1 - ε₀) • neckBot + ε₀ • (B_u[27]'(by rw [hBuL]; omega)) =
              M_B_u + (-(1 / 40 + (9 / 40) * ε₀)) • d_riser := by
            rw [hBu27 u]; dsimp only [neckBot, M_B_u]; ext i; simp; ring
          rw [heq]
          exact hNeckS₂ u hu (-(1 / 40 + (9 / 40) * ε₀))
            (by rw [abs_neg, abs_of_pos (by norm_num [ε₀])])

        
        have hp_cases :
            p_idx = 0 ∨ p_idx = 1 ∨ p_idx = 2 ∨ p_idx = 3 ∨ p_idx = 4 ∨
            (5 ≤ p_idx ∧ p_idx ≤ 29) ∨
            p_idx = 30 ∨ p_idx = 31 ∨ p_idx = 32 ∨ p_idx = 33 ∨ p_idx = 34 := by omega
        rcases hp_cases with
          h_p | h_p | h_p | h_p | h_p | ⟨hp_lo, hp_hi⟩ | h_p | h_p | h_p | h_p | h_p
        · 
          refine Or.inl (Or.inl ?_)
          have hvc : v_curr = p_top := by rw [hv_curr_blk]; simpa [h_p] using hPos_0
          have hvn : v_next = buf_top := by rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_1
          have hvp : v_prev = V₀[(a + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) := by
            have hidx_a : idx.val = a := by omega
            rw [hv_p_def, hGetEq rfl (by rw [hidx_a]) _ (Nat.mod_lt _ (by omega))]
            exact hPrev_at_a
          by_cases h1 : u_loc ≤ -ε₀
          · have hseg := (hy_in h1).1
            rw [hvp, hvc, ← hV₀_a] at hseg
            let i_prev : Fin V₀.length := ⟨(a + V₀.length - 1) % V₀.length, Nat.mod_lt _ (by omega)⟩
            have hsucc : V₀[(i_prev.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
                V₀[a]'(by omega) := by
              apply hGetEq rfl
              dsimp [i_prev]
              rw [Nat.mod_add_mod]
              have : a + V₀.length - 1 + 1 = a + V₀.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [← hsucc] at hseg
            exact Or.inl (hEdgeSub V₀ hm_ge3 i_prev hseg)
          · by_cases h2 : ε₀ ≤ u_loc
            · have hseg := (hy_out h2).1
              rw [hvc, hvn] at hseg
              exact Or.inl (hE_sub (hConv_E.segment_subset hp_top_E hbuf_top_E hseg))
            · have hmid : |u_loc| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
              have htri := hy_cor hmid
              rw [hvp, hvc, hvn] at htri
              let i_a : Fin V₀.length := ⟨a, by omega⟩
              refine Or.inr (Set.mem_iUnion.mpr ⟨i_a, ?_⟩)
              rw [hCornerTriEq V₀ hm_ge3 i_a]
              have hca : V₀[i_a.val]'i_a.isLt = p_top := hV₀_a
              have hna : V₀[(i_a.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) = p_bot := by
                rw [hGetEq rfl (Nat.mod_eq_of_lt (show a + 1 < V₀.length by omega)) _ (by omega)]
                exact hV₀_a1
              simp only [i_a] at hca hna ⊢
              rw [hca, hna]
              apply convexHull_min _ (convex_convexHull ℝ _) htri
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
              · have hcomb : (1 - ε₀) • p_top + ε₀ • buf_top =
                    (3 / 4 : ℝ) • p_top + (1 / 4 : ℝ) • ((1 - ε₀) • p_top + ε₀ • p_bot) := by
                  apply hExtR3 <;> simp [p_top, buf_top, p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
                rw [hcomb]
                exact convex_convexHull ℝ _
                  (subset_convexHull ℝ _ (by simp))
                  (subset_convexHull ℝ _ (by simp))
                  (by norm_num) (by norm_num) (by norm_num)
        · 
          refine Or.inl (Or.inl (Or.inl (hE_sub ?_)))
          have hvp : v_prev = p_top := by rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_0
          have hvc : v_curr = buf_top := by rw [hv_curr_blk]; simpa [h_p] using hPos_1
          have hvn : v_next = q_top := by rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_2
          rw [hy_mid, hvp, hvc, hvn]
          have hm1 : (1 / 2 : ℝ) • (p_top + buf_top) ∈ E_riser := by
            rw [smul_add]; exact hConv_E hp_top_E hbuf_top_E (by norm_num) (by norm_num) (by norm_num)
          have hm2 : (1 / 2 : ℝ) • (buf_top + q_top) ∈ E_riser := by
            rw [smul_add]; exact hConv_E hbuf_top_E hq_top_E (by norm_num) (by norm_num) (by norm_num)
          have hu_b := abs_le.mp ha_ge
          exact hConv3 hConv_E hm1 hbuf_top_E hm2
            (by linarith) (by linarith) (by linarith) (by ring)
        · 
          have hvp : v_prev = buf_top := by rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_1
          have hvc : v_curr = q_top := by rw [hv_curr_blk]; simpa [h_p] using hPos_2
          have hvn : v_next = neckTop := by rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_3
          by_cases h1 : u_loc ≤ -ε₀
          · have hseg := (hy_in h1).1
            rw [hvp, hvc] at hseg
            exact Or.inl (Or.inl (Or.inl (hE_sub (hConv_E.segment_subset hbuf_top_E hq_top_E hseg))))
          · by_cases h2 : ε₀ ≤ u_loc
            · have hseg := (hy_out h2).1
              rw [hvc, hvn] at hseg
              exact Or.inl (Or.inr (hConvS₂.segment_subset hq_top_S2 hnt_S2 hseg))
            · have hmid : |u_loc| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
              have htri := hy_cor hmid
              rw [hvp, hvc, hvn] at htri
              refine Or.inl (Or.inr ?_)
              apply convexHull_min _ hConvS₂ htri
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact hq_top_buf_S2
              · exact hq_top_S2
              · exact hConvS₂ hq_top_S2 hnt_S2 (by linarith) hEps0_pos.le (by ring)
        · 
          have hvp : v_prev = q_top := by rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_2
          have hvc : v_curr = neckTop := by rw [hv_curr_blk]; simpa [h_p] using hPos_3
          have hvn : v_next = B_u[1]'(by rw [hBuL]; omega) := by
            rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_mid 0 (by omega)
          by_cases h1 : u_loc ≤ -ε₀
          · have hseg := (hy_in h1).1
            rw [hvp, hvc] at hseg
            exact Or.inl (Or.inr (hConvS₂.segment_subset hq_top_S2 hnt_S2 hseg))
          · by_cases h2 : ε₀ ≤ u_loc
            · have hy_eq := (hy_out h2).2
              rw [hvc, hvn, hBu1 u] at hy_eq
              have hlin : (1 - u_loc) • neckTop +
                  u_loc • ((M_B0 + u • n_B0) + (1 / 4 : ℝ) • d_riser) =
                  (M_B0 + u • n_B0) + (1 / 40 + (9 / 40) * u_loc) • d_riser := by
                dsimp only [neckTop, M_B_u]; ext i; simp; ring
              rw [hy_eq, hlin]
              exact Or.inr (hMiterCollar u (1 / 40 + (9 / 40) * u_loc)
                ⟨by linarith, by linarith⟩)
            · have hmid : |u_loc| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
              have htri := hy_cor hmid
              rw [hvp, hvc, hvn] at htri
              refine Or.inl (Or.inr ?_)
              apply convexHull_min _ hConvS₂ htri
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact hConvS₂ hnt_S2 hq_top_S2 (by linarith) hEps0_pos.le (by ring)
              · exact hnt_S2
              · exact hnt_b1_S2
        · 
          have hvp : v_prev = neckTop := by rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_3
          have hvc : v_curr = B_u[1]'(by rw [hBuL]; omega) := by
            rw [hv_curr_blk]; simpa [h_p] using hPos_mid 0 (by omega)
          have hvn : v_next = B_u[2]'(by rw [hBuL]; omega) := by
            rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_mid 1 (by omega)
          let t_val : ℝ := (20 + 19 * u_loc + a_abs) / 80
          have hy_col : y = (M_B0 + u • n_B0) + t_val • d_riser := by
            dsimp only [t_val]
            rw [hy_mid, hvp, hvc, hvn, hBu1 u, hBu2 u]
            dsimp only [neckTop, M_B_u]
            ext i; simp; ring
          rw [hy_col]
          have hu_b := abs_le.mp ha_ge
          exact Or.inr (hMiterCollar u t_val
            ⟨by dsimp [t_val]; linarith, by dsimp [t_val]; linarith⟩)
        · 
          let b_idx : ℕ := p_idx - 3
          have hb_lo : 2 ≤ b_idx := by omega
          have hb_hi : b_idx ≤ 26 := by omega
          have hvp : v_prev = B_u[b_idx - 1]'(by rw [hBuL]; omega) := by
            rw [hv_prev_blk (by omega)]
            have heq : p_idx - 1 = 4 + (p_idx - 5) := by omega
            rw [hGetEq rfl heq _ (by rw [hPosBlk_len]; omega), hPos_mid (p_idx - 5) (by omega)]
            exact hGetEq rfl (by omega) _ _
          have hvc : v_curr = B_u[b_idx]'(by rw [hBuL]; omega) := by
            rw [hv_curr_blk]
            have heq : p_idx = 4 + (p_idx - 4) := by omega
            rw [hGetEq rfl heq _ (by rw [hPosBlk_len]; omega), hPos_mid (p_idx - 4) (by omega)]
            exact hGetEq rfl (by omega) _ _
          have hvn : v_next = B_u[b_idx + 1]'(by rw [hBuL]; omega) := by
            rw [hv_next_blk (by omega)]
            have heq : p_idx + 1 = 4 + (p_idx - 3) := by omega
            rw [hGetEq rfl heq _ (by rw [hPosBlk_len]; omega), hPos_mid (p_idx - 3) (by omega)]
            exact hGetEq rfl (by omega) _ _
          rw [hy_mid, hvp, hvc, hvn, ha_def]
          exact Or.inr (hMiterInt u b_idx hb_lo hb_hi u_loc ⟨hu_lo, hu_hi⟩)
        · 
          have hvp : v_prev = B_u[26]'(by rw [hBuL]; omega) := by
            rw [hv_prev_blk (by omega)]
            simpa [h_p] using hPos_mid 25 (by omega)
          have hvc : v_curr = B_u[27]'(by rw [hBuL]; omega) := by
            rw [hv_curr_blk]
            simpa [h_p] using hPos_mid 26 (by omega)
          have hvn : v_next = neckBot := by
            rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_31
          let t_val : ℝ := (-20 + 19 * u_loc - a_abs) / 80
          have hy_col : y = (M_B0 + u • n_B0) + t_val • d_riser := by
            dsimp only [t_val]
            rw [hy_mid, hvp, hvc, hvn, hBu26 u, hBu27 u]
            dsimp only [neckBot, M_B_u]
            ext i; simp; ring
          rw [hy_col]
          have hu_b := abs_le.mp ha_ge
          exact Or.inr (hMiterCollar u t_val
            ⟨by dsimp [t_val]; linarith, by dsimp [t_val]; linarith⟩)
        · 
          have hvp : v_prev = B_u[27]'(by rw [hBuL]; omega) := by
            rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_mid 26 (by omega)
          have hvc : v_curr = neckBot := by rw [hv_curr_blk]; simpa [h_p] using hPos_31
          have hvn : v_next = q_bot := by rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_32
          by_cases h1 : u_loc ≤ -ε₀
          · have hy_eq := (hy_in h1).2
            rw [hvc, hvp, hBu27 u] at hy_eq
            have hlin : (1 + u_loc) • neckBot +
                (-u_loc) • ((M_B0 + u • n_B0) - (1 / 4 : ℝ) • d_riser) =
                (M_B0 + u • n_B0) + (-1 / 40 + (9 / 40) * u_loc) • d_riser := by
              dsimp only [neckBot, M_B_u]; ext i; simp; ring
            rw [hy_eq, hlin]
            exact Or.inr (hMiterCollar u (-1 / 40 + (9 / 40) * u_loc)
              ⟨by linarith, by linarith⟩)
          · by_cases h2 : ε₀ ≤ u_loc
            · have hseg := (hy_out h2).1
              rw [hvc, hvn] at hseg
              exact Or.inl (Or.inr (hConvS₂.segment_subset hnb_S2 hq_bot_S2 hseg))
            · have hmid : |u_loc| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
              have htri := hy_cor hmid
              rw [hvp, hvc, hvn] at htri
              refine Or.inl (Or.inr ?_)
              apply convexHull_min _ hConvS₂ htri
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact hnb_b27_S2
              · exact hnb_S2
              · exact hConvS₂ hnb_S2 hq_bot_S2 (by linarith) hEps0_pos.le (by ring)
        · 
          have hvp : v_prev = neckBot := by rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_31
          have hvc : v_curr = q_bot := by rw [hv_curr_blk]; simpa [h_p] using hPos_32
          have hvn : v_next = buf_bot := by rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_33
          by_cases h1 : u_loc ≤ -ε₀
          · have hseg := (hy_in h1).1
            rw [hvp, hvc] at hseg
            exact Or.inl (Or.inr (hConvS₂.segment_subset hnb_S2 hq_bot_S2 hseg))
          · by_cases h2 : ε₀ ≤ u_loc
            · have hseg := (hy_out h2).1
              rw [hvc, hvn] at hseg
              exact Or.inl (Or.inl (Or.inl
                (hE_sub (hConv_E.segment_subset hq_bot_E hbuf_bot_E hseg))))
            · have hmid : |u_loc| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
              have htri := hy_cor hmid
              rw [hvp, hvc, hvn] at htri
              refine Or.inl (Or.inr ?_)
              apply convexHull_min _ hConvS₂ htri
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact hConvS₂ hq_bot_S2 hnb_S2 (by linarith) hEps0_pos.le (by ring)
              · exact hq_bot_S2
              · exact hq_bot_buf_S2
        · 
          refine Or.inl (Or.inl (Or.inl (hE_sub ?_)))
          have hvp : v_prev = q_bot := by rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_32
          have hvc : v_curr = buf_bot := by rw [hv_curr_blk]; simpa [h_p] using hPos_33
          have hvn : v_next = p_bot := by rw [hv_next_blk (by omega)]; simpa [h_p] using hPos_34
          rw [hy_mid, hvp, hvc, hvn]
          have hm1 : (1 / 2 : ℝ) • (q_bot + buf_bot) ∈ E_riser := by
            rw [smul_add]; exact hConv_E hq_bot_E hbuf_bot_E
              (by norm_num) (by norm_num) (by norm_num)
          have hm2 : (1 / 2 : ℝ) • (buf_bot + p_bot) ∈ E_riser := by
            rw [smul_add]; exact hConv_E hbuf_bot_E hp_bot_E
              (by norm_num) (by norm_num) (by norm_num)
          have hu_b := abs_le.mp ha_ge
          exact hConv3 hConv_E hm1 hbuf_bot_E hm2
            (by linarith) (by linarith) (by linarith) (by ring)
        · 
          refine Or.inl (Or.inl ?_)
          have hvp : v_prev = buf_bot := by rw [hv_prev_blk (by omega)]; simpa [h_p] using hPos_33
          have hvc : v_curr = p_bot := by rw [hv_curr_blk]; simpa [h_p] using hPos_34
          have hvn : v_next = V₀[(a + 2) % V₀.length]'(Nat.mod_lt _ (by omega)) := by
            have hidx_34 : idx.val + 1 = a + 35 := by omega
            rw [hv_n_def, hGetEq rfl (by rw [hidx_34]) _ (Nat.mod_lt _ (by omega))]
            exact hNext_at_end
          by_cases h1 : u_loc ≤ -ε₀
          · have hseg := (hy_in h1).1
            rw [hvp, hvc] at hseg
            exact Or.inl (hE_sub (hConv_E.segment_subset hbuf_bot_E hp_bot_E hseg))
          · by_cases h2 : ε₀ ≤ u_loc
            · have hseg := (hy_out h2).1
              rw [hvc, hvn] at hseg
              let i_b : Fin V₀.length := ⟨a + 1, by omega⟩
              have hcb : V₀[i_b.val]'i_b.isLt = p_bot := hV₀_a1
              have hnb : V₀[(i_b.val + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
                  V₀[(a + 2) % V₀.length]'(Nat.mod_lt _ (by omega)) :=
                hGetEq rfl rfl _ _
              rw [← hcb, ← hnb] at hseg
              exact Or.inl (hEdgeSub V₀ hm_ge3 i_b hseg)
            · have hmid : |u_loc| ≤ ε₀ := abs_le.mpr ⟨by linarith, by linarith⟩
              have htri := hy_cor hmid
              rw [hvp, hvc, hvn] at htri
              let i_b : Fin V₀.length := ⟨a + 1, by omega⟩
              refine Or.inr (Set.mem_iUnion.mpr ⟨i_b, ?_⟩)
              rw [hCornerTriEq V₀ hm_ge3 i_b]
              have hcb : V₀[i_b.val]'i_b.isLt = p_bot := hV₀_a1
              have hpb : V₀[(i_b.val + V₀.length - 1) % V₀.length]'(Nat.mod_lt _ (by omega)) =
                  p_top := by
                have hmod_a : (a + 1 + V₀.length - 1) % V₀.length = a := by
                  have : a + 1 + V₀.length - 1 = a + V₀.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hGetEq rfl hmod_a _ (by omega), hV₀_a]
              simp only [i_b] at hcb hpb ⊢
              rw [hcb, hpb]
              apply convexHull_min _ (convex_convexHull ℝ _) htri
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · have hcomb : (1 - ε₀) • p_bot + ε₀ • buf_bot =
                    (3 / 4 : ℝ) • p_bot +
                      (1 / 4 : ℝ) • ((1 - ε₀) • p_bot + ε₀ • p_top) := by
                  apply hExtR3 <;> simp [p_bot, buf_bot, p_top, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
                rw [hcomb]
                exact convex_convexHull ℝ _
                  (subset_convexHull ℝ _ (by simp))
                  (subset_convexHull ℝ _ (by simp))
                  (by norm_num) (by norm_num) (by norm_num)
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)

  
  
  
  refine ⟨hConj1, hConj2, ?_⟩
  intro u hu
  rcases hEps with hEps1 | hEpsNeg1
  · have hV_eq : V_init = L₁ ++ [p_top, p_bot] ++ L₂ := by
      dsimp only [V_init]
      rw [hEps1, hEnt1, hExt1]
    have hW_eq : W_buf u = L₁ ++ splicedMiterBlockBufferedAt u gx gy 1 ++ L₂ := by
      dsimp only [W_buf]
      rw [hEps1]
    have hL_pos : 3 ≤ (L₁ ++ [p_top, p_bot] ++ L₂).length := by
      rw [← hV_eq]; exact hLen_init
    rw [hW_eq, hV_eq]
    exact hPos L₁ L₂ hL_pos u hu
  · have hEntNeg : riserEntryPt gx gy (-1) = p_bot := by
      unfold riserEntryPt
      apply hExtR3 <;> simp [p_bot, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
    have hExtNeg : riserExitPt gx gy (-1) = p_top := by
      unfold riserExitPt
      apply hExtR3 <;> simp [p_top, hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
    let V_pos : List R3 := L₂.reverse ++ [p_top, p_bot] ++ L₁.reverse
    let W_pos : List R3 := L₂.reverse ++ splicedMiterBlockBufferedAt u gx gy 1 ++ L₁.reverse
    have hV_rev : V_pos.reverse = V_init := by
      dsimp only [V_pos, V_init]
      rw [hEpsNeg1, hEntNeg, hExtNeg]
      simp only [List.reverse_append, List.reverse_cons,
        List.reverse_reverse, List.nil_append, List.cons_append, List.append_assoc]
    have hBlk_rev :
        (splicedMiterBlockBufferedAt u gx gy 1).reverse =
          splicedMiterBlockBufferedAt u gx gy (-1) := by
      unfold splicedMiterBlockBufferedAt
      have h01 : (0 : ℝ) ≤ 1 := zero_le_one
      have h0n1 : ¬ ((0 : ℝ) ≤ -1) := by norm_num
      simp only [h01, h0n1, ↓reduceIte]
    have hW_rev : W_pos.reverse = W_buf u := by
      dsimp only [W_pos, W_buf]
      rw [hEpsNeg1]
      simp only [List.reverse_append, List.reverse_reverse, hBlk_rev, List.append_assoc]
    have hLen_Vpos : 3 ≤ V_pos.length := by
      have hlen_eq : V_pos.length = V_init.length := by
        rw [← hV_rev, List.length_reverse]
      rw [hlen_eq]
      exact hLen_init
    have hLen_Wpos : 3 ≤ W_pos.length := by
      have h35 : (splicedMiterBlockBufferedAt u gx gy 1).length = 35 := by
        unfold splicedMiterBlockBufferedAt
        have h01 : (0 : ℝ) ≤ 1 := zero_le_one
        simp [h01, hBu_len u]
      dsimp only [W_pos]
      simp only [List.length_append, h35]
      omega
    intro x hx
    rw [← hW_rev, ← hRevRange W_pos hLen_Wpos] at hx
    have hx_pos := hPos L₂.reverse L₁.reverse hLen_Vpos u hu hx
    rcases hx_pos with (hx_S1 | hx_S2) | hx_S3
    · have hx_rev := hRevS₁ V_pos hLen_Vpos hx_S1
      rw [hV_rev] at hx_rev
      exact Or.inl (Or.inl hx_rev)
    · exact Or.inl (Or.inr hx_S2)
    · exact Or.inr hx_S3


theorem collinear_riser_and_buffer_splice_tools (hAvoidIso : AvoidPLChainIsoProp)
    (B_vt : Knot) (L₁ L₂ : List R3) (gx gy ε_s : ℝ)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hMiter : BlueMiterTubeSpec B_vt)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hSlot : ValidEquatorialSlideSlot L₁ L₂ gx gy ε_s) :
    let V_init := L₁ ++ [riserEntryPt gx gy ε_s, riserExitPt gx gy ε_s] ++ L₂
    let V_rot := riserRotVerts L₁ L₂ gx gy ε_s
    let n_G := V_rot.length
    let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
    let avoid_BG := rbgTorus3 ∪ Set.range B_vt.curve
    let W_buf := fun u : ℝ => L₁ ++ splicedMiterBlockBufferedAt u gx gy ε_s ++ L₂
    let V_after := L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂
    IsClosed rbgTorus3 ∧
    IsClosed avoid_BG ∧
    6 ≤ n_G ∧
    IsSimplePoly V_rot ∧
    ValidRoundingRadius V_rot (1 / 65536 : ℝ) ∧
    Disjoint (Set.range (smoothCornerRound V_rot (1 / 65536 : ℝ))) avoid_BG ∧
    (∀ x ∈ eqRibbonThickBox gx gy,
      0 < inner ℝ (x - q4096ToR3 (-2470, -896, 0)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0) →
      x ∉ avoid_BG) ∧
    (∀ φ ∈ Set.Icc (Real.pi / 28) (2 * Real.pi - Real.pi / 28),
      ∀ y ∈ eqRibbonThickBox gx gy, (1 / 128 : ℝ) ≤ ‖B_vt.curve φ - y‖) ∧
    (∀ φ ∈ Set.Icc (-(2 * δ₁)) (2 * δ₁),
      smoothCornerRound V_rot (1 / 65536 : ℝ) φ =
        BraidClosure.mkR3 gx gy 0 +
          φ • (((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ)))) ∧
    (∃ η_out : ℝ, 0 < η_out ∧
      ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁),
        ∀ x : R3, ‖x - smoothCornerRound V_rot (1 / 65536 : ℝ) θ‖ < η_out →
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2|) ∧
    (∀ (G_cur G_rot : Knot),
      G_cur.curve = smoothCornerRound V_init (1 / 65536 : ℝ) →
      G_rot.curve = smoothCornerRound V_rot (1 / 65536 : ℝ) →
      ∃ Ψ_rot : AmbientIsotopy,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid_BG, Ψ_rot.H t x = x) ∧
        Ψ_rot.H 1 '' Set.range G_cur.curve = Set.range G_rot.curve) ∧
    (∃ (W_base W_dir : List R3),
      W_base.length = W_dir.length ∧
      ∀ u : ℝ, W_buf u = List.zipWith (fun a b => a + u • b) W_base W_dir) ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      IsSimplePoly (W_buf u) ∧
      ValidRoundingRadius (W_buf u) (1 / 65536 : ℝ) ∧
      Disjoint (Set.range (smoothCornerRound (W_buf u) (1 / 65536 : ℝ))) avoid_BG) ∧
    (∃ (W_mid : List R3) (Γ_rem : ℝ → ℝ → R3),
      IsSimplePoly W_mid ∧
      ValidRoundingRadius W_mid (1 / 65536 : ℝ) ∧
      IsSmoothKnotFamily Γ_rem ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_rem t)) avoid_BG) ∧
      Set.range (Γ_rem 0) = Set.range (smoothCornerRound (W_buf (5 / 16384)) (1 / 65536 : ℝ)) ∧
      Set.range (Γ_rem 1) = Set.range (smoothCornerRound W_mid (1 / 65536 : ℝ)) ∧
      ∀ (G_mid G_raw : Knot),
        G_mid.curve = smoothCornerRound W_mid (1 / 65536 : ℝ) →
        G_raw.curve = smoothCornerRound V_after (1 / 65536 : ℝ) →
        ∃ Ψ_mid : AmbientIsotopy,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid_BG, Ψ_mid.H t x = x) ∧
          Ψ_mid.H 1 '' Set.range G_mid.curve = Set.range G_raw.curve) :=
by
  intro V_init V_rot n_G δ₁ avoid_BG W_buf V_after
  have hRangeEnv := corner_round_avoidance_and_radius_tools.1
  obtain ⟨hSubdiv, hCycShift⟩ := collinear_subdiv_and_cyclic_shift_tools
  have ⟨hSimp_init, hValid_init, hDisj_init_pl_raw, hDisj_init_tri_raw,
      hL1_ge, hDisj_box_tor, _, _,
      hSlot_u, hSimp_after, hValid_after, hDisj_after_pl_raw, hDisj_after_tri_raw⟩ := hSlot
  have hAvoid_eq :
      rbgTorus3 ∪ Set.range (smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ)) = avoid_BG := by
    dsimp [avoid_BG]
    rw [hBvt]
  have hDisj_init_pl : Disjoint (plPolyImage V_init) avoid_BG := by
    rwa [hAvoid_eq] at hDisj_init_pl_raw
  have hDisj_init_tri :
      ∀ k : Fin V_init.length, Disjoint (cornerTri V_init (1 / 65536 : ℝ) k) avoid_BG := by
    intro k
    have hk := hDisj_init_tri_raw k
    rwa [hAvoid_eq] at hk
  have hDisj_after_pl : Disjoint (plPolyImage V_after) avoid_BG := by
    rwa [hAvoid_eq] at hDisj_after_pl_raw
  have hDisj_after_tri :
      ∀ k : Fin V_after.length, Disjoint (cornerTri V_after (1 / 65536 : ℝ) k) avoid_BG := by
    intro k
    have hk := hDisj_after_tri_raw k
    rwa [hAvoid_eq] at hk

  
  have hContCoord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
    fun j => (inscribedProjR3 j).continuous
  have hClosed_tor : IsClosed rbgTorus3 := by
    have hContR2 : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((hContCoord 0).pow 2).add ((hContCoord 1).pow 2)
    have hContZ : Continuous (fun x : R3 => |x 2|) := (hContCoord 2).abs
    change IsClosed ({x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
      ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩
       {x : R3 | |x 2| ≤ 1 / 16}))
    exact (isClosed_le continuous_const hContR2).inter
      ((isClosed_le hContR2 continuous_const).inter (isClosed_le hContZ continuous_const))
  have hRange_B : Set.range B_vt.curve = B_vt.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨θ, rfl⟩
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hPer : Function.Periodic B_vt.curve (2 * Real.pi) := B_vt.periodic
      have hEq : B_vt.curve θ₀ = B_vt.curve θ := hPer.sub_int_mul_eq k
      have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        constructor
        · have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
          have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp hle
          linarith
        · have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
          linarith
      exact ⟨θ₀, hθ₀_mem, hEq⟩
    · exact Set.image_subset_range _ _
  have hClosed_B : IsClosed (Set.range B_vt.curve) := by
    rw [hRange_B]
    exact (isCompact_Icc.image B_vt.smooth.continuous).isClosed
  have hClosed_avoid : IsClosed avoid_BG := hClosed_tor.union hClosed_B
  have hLen_rot : 6 ≤ n_G := by
    have h3 : 3 ≤ V_init.length := hSimp_init.1
    dsimp [V_init] at h3
    dsimp [n_G, V_rot, riserRotVerts]
    simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢
    omega

  
  let ε₀ : ℝ := 1 / 65536
  have hEps0_pos : 0 < ε₀ := by norm_num
  have hEps0_le16 : ε₀ ≤ 1 / 16 := by norm_num
  have hEps0_le4 : ε₀ ≤ 1 / 4 := by norm_num
  have hHalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have hMid_eq : ∀ A C : R3, (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • C = (1 / 2 : ℝ) • (A + C) := by
    intro A C
    rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← smul_add]
  have hSub1 : ∀ (L_a L_b : List R3) (A C : R3) (α : ℝ),
      α ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      let U := L_a ++ [A, C] ++ L_b
      let U' := L_a ++ [A, (1 - α) • A + α • C, C] ++ L_b
      IsSimplePoly U →
      ValidRoundingRadius U ε₀ →
      IsSimplePoly U' ∧
      plPolyImage U' = plPolyImage U ∧
      ValidRoundingRadius U' ε₀ ∧
      (Disjoint (plPolyImage U) avoid_BG →
        (∀ j : Fin U.length, Disjoint (cornerTri U ε₀ j) avoid_BG) →
        ∀ k : Fin U'.length, Disjoint (cornerTri U' ε₀ k) avoid_BG) := by
    intro L_a L_b A C α hα U U' hS hV
    obtain ⟨hS', hImgEq, hV', hTriSub⟩ :=
      hSubdiv L_a L_b A C ε₀ α hS hV hEps0_pos hEps0_le16 hα
    refine ⟨hS', hImgEq, hV', ?_⟩
    intro hPl hTri k
    exact Disjoint.mono_left (hTriSub k) (hPl.union_left (Set.disjoint_iUnion_left.mpr hTri))
  have hMidStep : ∀ (L_a L_b : List R3) (A C : R3),
      let U := L_a ++ [A, C] ++ L_b
      let U' := L_a ++ [A, (1 / 2 : ℝ) • (A + C), C] ++ L_b
      IsSimplePoly U →
      ValidRoundingRadius U ε₀ →
      Disjoint (plPolyImage U) avoid_BG →
      (∀ j : Fin U.length, Disjoint (cornerTri U ε₀ j) avoid_BG) →
      IsSimplePoly U' ∧
      ValidRoundingRadius U' ε₀ ∧
      Disjoint (plPolyImage U') avoid_BG ∧
      (∀ k : Fin U'.length, Disjoint (cornerTri U' ε₀ k) avoid_BG) ∧
      AvoidPLStep avoid_BG U U' ∧
      AvoidPLStep avoid_BG U' U := by
    intro L_a L_b A C U U' hS hV hPl hTri
    have hRaw := hSub1 L_a L_b A C (1 / 2) hHalf_mem hS hV
    rw [hMid_eq A C] at hRaw
    obtain ⟨hS', hImgEq, hV', hTriFn⟩ := hRaw
    have hPl' : Disjoint (plPolyImage U') avoid_BG := by rwa [hImgEq]
    have hTri' : ∀ k : Fin U'.length, Disjoint (cornerTri U' ε₀ k) avoid_BG := hTriFn hPl hTri
    have hCol : AvoidCollinearSubdiv U U' := ⟨L_a, A, C, L_b, rfl, rfl⟩
    exact ⟨hS', hV', hPl', hTri',
      ⟨hS, hS', hPl, hPl', Or.inr (Or.inr (Or.inl hCol))⟩,
      ⟨hS', hS, hPl', hPl, Or.inr (Or.inr (Or.inr (Or.inl hCol)))⟩⟩

  
  let p_ent : R3 := riserEntryPt gx gy ε_s
  let p_ext : R3 := riserExitPt gx gy ε_s
  let M_G0 : R3 := BraidClosure.mkR3 gx gy 0
  let P₁_G : R3 := BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))
  let P₂_G : R3 := BraidClosure.mkR3 gx gy (-ε_s * (80 / 1024 : ℝ))
  have hMid_riser1 : (1 / 2 : ℝ) • (p_ent + p_ext) = M_G0 := by
    ext i
    fin_cases i <;> simp [p_ent, p_ext, M_G0, riserEntryPt, riserExitPt, BraidClosure.mkR3] <;> ring
  have hMid_riser2 : (1 / 2 : ℝ) • (p_ent + M_G0) = P₁_G := by
    ext i
    fin_cases i <;> simp [p_ent, M_G0, P₁_G, riserEntryPt, BraidClosure.mkR3] <;> ring
  have hMid_riser3 : (1 / 2 : ℝ) • (M_G0 + p_ext) = P₂_G := by
    ext i
    fin_cases i <;> simp [M_G0, p_ext, P₂_G, riserExitPt, BraidClosure.mkR3] <;> ring
  let V_sub1 : List R3 := L₁ ++ [p_ent, M_G0, p_ext] ++ L₂
  have hStep_s1_raw := hMidStep L₁ L₂ p_ent p_ext hSimp_init hValid_init hDisj_init_pl hDisj_init_tri
  rw [hMid_riser1] at hStep_s1_raw
  obtain ⟨hSimp_s1, hValid_s1, hDisj_s1_pl, hDisj_s1_tri, hStep_f1, _⟩ := hStep_s1_raw
  have hEq_s1 : V_sub1 = L₁ ++ [p_ent, M_G0] ++ ([p_ext] ++ L₂) := by
    simp [V_sub1, List.append_assoc]
  have hSimp_s1' : IsSimplePoly (L₁ ++ [p_ent, M_G0] ++ ([p_ext] ++ L₂)) := hEq_s1 ▸ hSimp_s1
  have hValid_s1' : ValidRoundingRadius (L₁ ++ [p_ent, M_G0] ++ ([p_ext] ++ L₂)) ε₀ :=
    hEq_s1 ▸ hValid_s1
  have hDisj_s1_pl' : Disjoint (plPolyImage (L₁ ++ [p_ent, M_G0] ++ ([p_ext] ++ L₂))) avoid_BG :=
    hEq_s1 ▸ hDisj_s1_pl
  have hDisj_s1_tri' :
      ∀ j : Fin (L₁ ++ [p_ent, M_G0] ++ ([p_ext] ++ L₂)).length,
        Disjoint (cornerTri (L₁ ++ [p_ent, M_G0] ++ ([p_ext] ++ L₂)) ε₀ j) avoid_BG := by
    rw [← hEq_s1]
    exact hDisj_s1_tri
  let V_sub2 : List R3 := L₁ ++ [p_ent, P₁_G, M_G0] ++ ([p_ext] ++ L₂)
  have hStep_s2_raw :=
    hMidStep L₁ ([p_ext] ++ L₂) p_ent M_G0 hSimp_s1' hValid_s1' hDisj_s1_pl' hDisj_s1_tri'
  rw [hMid_riser2, ← hEq_s1] at hStep_s2_raw
  obtain ⟨hSimp_s2, hValid_s2, hDisj_s2_pl, hDisj_s2_tri, hStep_f2, _⟩ := hStep_s2_raw
  have hEq_s2 : V_sub2 = (L₁ ++ [p_ent, P₁_G]) ++ [M_G0, p_ext] ++ L₂ := by
    simp [V_sub2, List.append_assoc]
  have hSimp_s2' : IsSimplePoly ((L₁ ++ [p_ent, P₁_G]) ++ [M_G0, p_ext] ++ L₂) :=
    hEq_s2 ▸ hSimp_s2
  have hValid_s2' : ValidRoundingRadius ((L₁ ++ [p_ent, P₁_G]) ++ [M_G0, p_ext] ++ L₂) ε₀ :=
    hEq_s2 ▸ hValid_s2
  have hDisj_s2_pl' :
      Disjoint (plPolyImage ((L₁ ++ [p_ent, P₁_G]) ++ [M_G0, p_ext] ++ L₂)) avoid_BG :=
    hEq_s2 ▸ hDisj_s2_pl
  have hDisj_s2_tri' :
      ∀ j : Fin ((L₁ ++ [p_ent, P₁_G]) ++ [M_G0, p_ext] ++ L₂).length,
        Disjoint (cornerTri ((L₁ ++ [p_ent, P₁_G]) ++ [M_G0, p_ext] ++ L₂) ε₀ j) avoid_BG := by
    rw [← hEq_s2]
    exact hDisj_s2_tri
  let V_sub3 : List R3 := (L₁ ++ [p_ent, P₁_G]) ++ [M_G0, P₂_G, p_ext] ++ L₂
  have hStep_s3_raw :=
    hMidStep (L₁ ++ [p_ent, P₁_G]) L₂ M_G0 p_ext hSimp_s2' hValid_s2' hDisj_s2_pl' hDisj_s2_tri'
  rw [hMid_riser3, ← hEq_s2] at hStep_s3_raw
  obtain ⟨hSimp_s3, hValid_s3, hDisj_s3_pl, hDisj_s3_tri, hStep_f3, _⟩ := hStep_s3_raw
  let pref_rot : List R3 := L₁ ++ [p_ent, P₁_G]
  let suff_rot : List R3 := [M_G0, P₂_G, p_ext] ++ L₂
  have hPrefSuff_eq : pref_rot ++ suff_rot = V_sub3 := by
    simp [pref_rot, suff_rot, V_sub3, List.append_assoc]
  have hSuffPref_eq : suff_rot ++ pref_rot = V_rot := by
    simp [suff_rot, pref_rot, V_rot, riserRotVerts, p_ent, p_ext, M_G0, P₁_G, P₂_G,
      List.append_assoc]
  have hSuff_ne : suff_rot ≠ [] := by simp [suff_rot]
  have hCyc_raw := hCycShift avoid_BG pref_rot suff_rot ε₀ hSuff_ne
    (hPrefSuff_eq.symm ▸ hSimp_s3)
    (hPrefSuff_eq.symm ▸ hValid_s3)
    (hPrefSuff_eq.symm ▸ hDisj_s3_pl)
    (by rw [hPrefSuff_eq]; exact hDisj_s3_tri)
  rw [hPrefSuff_eq, hSuffPref_eq] at hCyc_raw
  obtain ⟨hSimp_rot, hValid_rot, hRange_rot_eq, hDisj_rot_tri, hChain_cyc⟩ := hCyc_raw
  have hDisj_rot_avoid : Disjoint (Set.range (smoothCornerRound V_rot ε₀)) avoid_BG := by
    rw [hRange_rot_eq]
    exact Disjoint.mono_left
      (hRangeEnv V_sub3 ε₀ hSimp_s3.1 hEps0_pos hEps0_le4)
      (hDisj_s3_pl.union_left (Set.disjoint_iUnion_left.mpr hDisj_s3_tri))
  have hChain_rot : Relation.ReflTransGen (AvoidPLStep avoid_BG) V_init V_rot :=
    Relation.ReflTransGen.head hStep_f1
      (Relation.ReflTransGen.head hStep_f2
        (Relation.ReflTransGen.head hStep_f3 hChain_cyc))
  have hIso_rot_fn : ∀ (G_cur G_rot : Knot),
      G_cur.curve = smoothCornerRound V_init ε₀ →
      G_rot.curve = smoothCornerRound V_rot ε₀ →
      ∃ Ψ_rot : AmbientIsotopy,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid_BG, Ψ_rot.H t x = x) ∧
        Ψ_rot.H 1 '' Set.range G_cur.curve = Set.range G_rot.curve := by
    intro G_cur G_rot hGcur hGrot
    let P_init : PLKnot := ⟨V_init, hSimp_init.1⟩
    let P_rot : PLKnot := ⟨V_rot, hSimp_rot.1⟩
    have hP_init : P_init.IsSimple := fun s t hs ht h => hSimp_init.2 s hs t ht h
    have hP_rot : P_rot.IsSimple := fun s t hs ht h => hSimp_rot.2 s hs t ht h
    exact hAvoidIso avoid_BG hClosed_avoid P_init P_rot hP_init hP_rot
      hDisj_init_pl hChain_rot ε₀ ε₀ hValid_init hValid_rot
      hDisj_init_tri hDisj_rot_tri G_cur G_rot hGcur hGrot

  
  obtain ⟨hBvt_far, hBox_avoid⟩ := blue_vt_thick_box_separation B_vt gx gy hBvt hDisj_box_tor
  obtain ⟨hCollar_rot, hEta_out⟩ :=
    riser_rot_collar_and_nonreentry_clearance L₁ L₂ gx gy ε_s hEps hSlot
  obtain ⟨hZip_buf, hDecomp_blk, hRange_Wbuf⟩ :=
    buffered_miter_splice_decomp_and_range L₁ L₂ gx gy ε_s hEps hSimp_init.1 hL1_ge

  
  have hSubdiv4 : ∀ (A₁ C₁ A₂ C₂ A₃ C₃ A₄ C₄ : R3) (M_core : List R3) (α₁ α₂ α₃ α₄ : ℝ),
      α₁ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      α₂ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      α₃ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      α₄ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      let U₀ := L₁ ++ ([A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄]) ++ L₂
      let P₁ := (1 - α₁) • A₁ + α₁ • C₁
      let P₂ := (1 - α₂) • A₂ + α₂ • C₂
      let P₃ := (1 - α₃) • A₃ + α₃ • C₃
      let P₄ := (1 - α₄) • A₄ + α₄ • C₄
      let U₄ := L₁ ++ ([A₁, P₁, C₁, A₂, P₂, C₂] ++ M_core ++ [A₃, P₃, C₃, A₄, P₄, C₄]) ++ L₂
      IsSimplePoly U₀ →
      ValidRoundingRadius U₀ ε₀ →
      IsSimplePoly U₄ ∧
      plPolyImage U₄ = plPolyImage U₀ ∧
      ValidRoundingRadius U₄ ε₀ ∧
      (Disjoint (plPolyImage U₀) avoid_BG →
        (∀ j : Fin U₀.length, Disjoint (cornerTri U₀ ε₀ j) avoid_BG) →
        ∀ k : Fin U₄.length, Disjoint (cornerTri U₄ ε₀ k) avoid_BG) := by
    intro A₁ C₁ A₂ C₂ A₃ C₃ A₄ C₄ M_core α₁ α₂ α₃ α₄ hα₁ hα₂ hα₃ hα₄ U₀ P₁ P₂ P₃ P₄ U₄ hS₀ hV₀
    let R₁ : List R3 := [A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄] ++ L₂
    have hEq₀ : U₀ = L₁ ++ [A₁, C₁] ++ R₁ := by simp [U₀, R₁, List.append_assoc]
    obtain ⟨hS₁, hImg₁, hV₁, hTri₁⟩ :=
      hSub1 L₁ R₁ A₁ C₁ α₁ hα₁ (hEq₀ ▸ hS₀) (hEq₀ ▸ hV₀)
    let U₁ : List R3 := L₁ ++ [A₁, P₁, C₁] ++ R₁
    let L_a2 : List R3 := L₁ ++ [A₁, P₁, C₁]
    let R₂ : List R3 := M_core ++ [A₃, C₃, A₄, C₄] ++ L₂
    have hEq₁ : U₁ = L_a2 ++ [A₂, C₂] ++ R₂ := by simp [U₁, L_a2, R₁, R₂, List.append_assoc]
    obtain ⟨hS₂, hImg₂, hV₂, hTri₂⟩ :=
      hSub1 L_a2 R₂ A₂ C₂ α₂ hα₂ (hEq₁ ▸ hS₁) (hEq₁ ▸ hV₁)
    let U₂ : List R3 := L_a2 ++ [A₂, P₂, C₂] ++ R₂
    let L_a3 : List R3 := L₁ ++ [A₁, P₁, C₁, A₂, P₂, C₂] ++ M_core
    let R₃ : List R3 := [A₄, C₄] ++ L₂
    have hEq₂ : U₂ = L_a3 ++ [A₃, C₃] ++ R₃ := by
      simp [U₂, L_a2, R₂, L_a3, R₃, List.append_assoc]
    obtain ⟨hS₃, hImg₃, hV₃, hTri₃⟩ :=
      hSub1 L_a3 R₃ A₃ C₃ α₃ hα₃ (hEq₂ ▸ hS₂) (hEq₂ ▸ hV₂)
    let U₃ : List R3 := L_a3 ++ [A₃, P₃, C₃] ++ R₃
    let L_a4 : List R3 := L₁ ++ [A₁, P₁, C₁, A₂, P₂, C₂] ++ M_core ++ [A₃, P₃, C₃]
    have hEq₃ : U₃ = L_a4 ++ [A₄, C₄] ++ L₂ := by
      simp [U₃, L_a3, R₃, L_a4, List.append_assoc]
    obtain ⟨hS₄, hImg₄, hV₄, hTri₄⟩ :=
      hSub1 L_a4 L₂ A₄ C₄ α₄ hα₄ (hEq₃ ▸ hS₃) (hEq₃ ▸ hV₃)
    let U₄' : List R3 := L_a4 ++ [A₄, P₄, C₄] ++ L₂
    have hEq₄ : U₄' = U₄ := by simp [U₄', L_a4, U₄, List.append_assoc]
    have hImgAll : plPolyImage U₄' = plPolyImage U₀ := by
      calc plPolyImage U₄' = plPolyImage (L_a4 ++ [A₄, C₄] ++ L₂) := hImg₄
        _ = plPolyImage U₃ := by rw [← hEq₃]
        _ = plPolyImage (L_a3 ++ [A₃, C₃] ++ R₃) := hImg₃
        _ = plPolyImage U₂ := by rw [← hEq₂]
        _ = plPolyImage (L_a2 ++ [A₂, C₂] ++ R₂) := hImg₂
        _ = plPolyImage U₁ := by rw [← hEq₁]
        _ = plPolyImage (L₁ ++ [A₁, C₁] ++ R₁) := hImg₁
        _ = plPolyImage U₀ := by rw [← hEq₀]
    refine ⟨hEq₄ ▸ hS₄, by rw [← hEq₄, hImgAll], hEq₄ ▸ hV₄, ?_⟩
    intro hPl₀ hTri₀
    have hPl_r0 : Disjoint (plPolyImage (L₁ ++ [A₁, C₁] ++ R₁)) avoid_BG := hEq₀ ▸ hPl₀
    have hTri_r0 : ∀ j : Fin (L₁ ++ [A₁, C₁] ++ R₁).length,
        Disjoint (cornerTri (L₁ ++ [A₁, C₁] ++ R₁) ε₀ j) avoid_BG := by
      rw [← hEq₀]; exact hTri₀
    have hTri_u1 : ∀ k : Fin U₁.length, Disjoint (cornerTri U₁ ε₀ k) avoid_BG :=
      hTri₁ hPl_r0 hTri_r0
    have hPl_u1 : Disjoint (plPolyImage U₁) avoid_BG := by
      change Disjoint (plPolyImage (L₁ ++ [A₁, P₁, C₁] ++ R₁)) avoid_BG
      rwa [hImg₁]
    have hPl_r1 : Disjoint (plPolyImage (L_a2 ++ [A₂, C₂] ++ R₂)) avoid_BG := hEq₁ ▸ hPl_u1
    have hTri_r1 : ∀ j : Fin (L_a2 ++ [A₂, C₂] ++ R₂).length,
        Disjoint (cornerTri (L_a2 ++ [A₂, C₂] ++ R₂) ε₀ j) avoid_BG := by
      rw [← hEq₁]; exact hTri_u1
    have hTri_u2 : ∀ k : Fin U₂.length, Disjoint (cornerTri U₂ ε₀ k) avoid_BG :=
      hTri₂ hPl_r1 hTri_r1
    have hPl_u2 : Disjoint (plPolyImage U₂) avoid_BG := by
      change Disjoint (plPolyImage (L_a2 ++ [A₂, P₂, C₂] ++ R₂)) avoid_BG
      rwa [hImg₂]
    have hPl_r2 : Disjoint (plPolyImage (L_a3 ++ [A₃, C₃] ++ R₃)) avoid_BG := hEq₂ ▸ hPl_u2
    have hTri_r2 : ∀ j : Fin (L_a3 ++ [A₃, C₃] ++ R₃).length,
        Disjoint (cornerTri (L_a3 ++ [A₃, C₃] ++ R₃) ε₀ j) avoid_BG := by
      rw [← hEq₂]; exact hTri_u2
    have hTri_u3 : ∀ k : Fin U₃.length, Disjoint (cornerTri U₃ ε₀ k) avoid_BG :=
      hTri₃ hPl_r2 hTri_r2
    have hPl_u3 : Disjoint (plPolyImage U₃) avoid_BG := by
      change Disjoint (plPolyImage (L_a3 ++ [A₃, P₃, C₃] ++ R₃)) avoid_BG
      rwa [hImg₃]
    have hPl_r3 : Disjoint (plPolyImage (L_a4 ++ [A₄, C₄] ++ L₂)) avoid_BG := hEq₃ ▸ hPl_u3
    have hTri_r3 : ∀ j : Fin (L_a4 ++ [A₄, C₄] ++ L₂).length,
        Disjoint (cornerTri (L_a4 ++ [A₄, C₄] ++ L₂) ε₀ j) avoid_BG := by
      rw [← hEq₃]; exact hTri_u3
    have hTri_u4' : ∀ k : Fin U₄'.length, Disjoint (cornerTri U₄' ε₀ k) avoid_BG :=
      hTri₄ hPl_r3 hTri_r3
    rw [← hEq₄]
    exact hTri_u4'

  
  have h10_mem : (10 / 19 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have h9_mem : (9 / 19 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have hDisj_S1 :
      Disjoint (plPolyImage V_init ∪ ⋃ k : Fin V_init.length, cornerTri V_init ε₀ k) avoid_BG :=
    hDisj_init_pl.union_left (Set.disjoint_iUnion_left.mpr hDisj_init_tri)
  have hDisj_S2 :
      Disjoint (eqRibbonThickBox gx gy ∩
        {x : R3 | 0 < inner ℝ (x - q4096ToR3 (-2470, -896, 0)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0)})
        avoid_BG :=
    Set.disjoint_left.mpr (fun x hx => hBox_avoid x hx.1 hx.2)
  have hWbuf_valid : ∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      IsSimplePoly (W_buf u) ∧
      ValidRoundingRadius (W_buf u) ε₀ ∧
      Disjoint (Set.range (smoothCornerRound (W_buf u) ε₀)) avoid_BG := by
    intro u hu
    obtain ⟨hSimp_u, hValid_u, _⟩ := hSlot_u u hu
    obtain ⟨A₁, C₁, A₂, C₂, A₃, C₃, A₄, C₄, M_core, hAt_eq, hBuf_eq⟩ := hDecomp_blk u
    have hVu_eq :
        L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂ =
          L₁ ++ ([A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄]) ++ L₂ := by
      rw [hAt_eq]
    have hWbuf_eq :
        W_buf u =
          L₁ ++ ([A₁, (1 - (10 / 19 : ℝ)) • A₁ + (10 / 19 : ℝ) • C₁, C₁,
                  A₂, (1 - (9 / 19 : ℝ)) • A₂ + (9 / 19 : ℝ) • C₂, C₂] ++ M_core ++
                 [A₃, (1 - (10 / 19 : ℝ)) • A₃ + (10 / 19 : ℝ) • C₃, C₃,
                  A₄, (1 - (9 / 19 : ℝ)) • A₄ + (9 / 19 : ℝ) • C₄, C₄]) ++ L₂ := by
      dsimp only [W_buf]
      rw [hBuf_eq]
    obtain ⟨hSimp_w, _, hValid_w, _⟩ :=
      hSubdiv4 A₁ C₁ A₂ C₂ A₃ C₃ A₄ C₄ M_core (10 / 19) (9 / 19) (10 / 19) (9 / 19)
        h10_mem h9_mem h10_mem h9_mem (hVu_eq ▸ hSimp_u) (hVu_eq ▸ hValid_u)
    have hDisj_S3 : Disjoint (Set.range (smoothCornerRound (miterOffsetVerts u) ε₀)) avoid_BG :=
      (hMiter.2.2.2.1 u hu).2.2
    have hDisj_w : Disjoint (Set.range (smoothCornerRound (W_buf u) ε₀)) avoid_BG :=
      Disjoint.mono_left (hRange_Wbuf u hu) ((hDisj_S1.union_left hDisj_S2).union_left hDisj_S3)
    exact ⟨hWbuf_eq.symm ▸ hSimp_w, hWbuf_eq.symm ▸ hValid_w, hDisj_w⟩

  
  obtain ⟨A₁, C₁, A₂, C₂, A₃, C₃, A₄, C₄, M_core, hAfter_blk, hBuf1_blk⟩ :=
    hDecomp_blk (5 / 16384 : ℝ)
  have hAfter_eq :
      V_after = L₁ ++ ([A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄]) ++ L₂ := by
    dsimp only [V_after, splicedMiterBlock]
    rw [hAfter_blk]
  have hSmoothSymm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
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
  have hSymm_bounds : ∀ t : ℝ, 0 ≤ symmStep t ∧ symmStep t ≤ 1 := by
    intro t
    unfold symmStep
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    have h0' := Real.smoothTransition.nonneg (1 - t)
    have h1' := Real.smoothTransition.le_one (1 - t)
    exact ⟨by linarith, by linarith⟩
  let α_fn : ℝ → ℝ → ℝ := fun α₀ t => (1 - symmStep t) * α₀ + symmStep t * (1 / 2 : ℝ)
  have hα10_mem : ∀ t : ℝ, α_fn (10 / 19) t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    intro t
    obtain ⟨hs0, hs1⟩ := hSymm_bounds t
    dsimp [α_fn]
    exact ⟨by nlinarith, by nlinarith⟩
  have hα9_mem : ∀ t : ℝ, α_fn (9 / 19) t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    intro t
    obtain ⟨hs0, hs1⟩ := hSymm_bounds t
    dsimp [α_fn]
    exact ⟨by nlinarith, by nlinarith⟩
  let W_rem : ℝ → List R3 := fun t =>
    L₁ ++ ([A₁, (1 - α_fn (10 / 19) t) • A₁ + (α_fn (10 / 19) t) • C₁, C₁,
            A₂, (1 - α_fn (9 / 19) t) • A₂ + (α_fn (9 / 19) t) • C₂, C₂] ++ M_core ++
           [A₃, (1 - α_fn (10 / 19) t) • A₃ + (α_fn (10 / 19) t) • C₃, C₃,
            A₄, (1 - α_fn (9 / 19) t) • A₄ + (α_fn (9 / 19) t) • C₄, C₄]) ++ L₂
  let W_mid : List R3 := W_rem 1
  let Γ_rem : ℝ → ℝ → R3 := fun t θ => smoothCornerRound (W_rem t) ε₀ θ
  let W_rem_base : List R3 :=
    L₁ ++ ([A₁, (1 - (10 / 19 : ℝ)) • A₁ + (10 / 19 : ℝ) • C₁, C₁,
            A₂, (1 - (9 / 19 : ℝ)) • A₂ + (9 / 19 : ℝ) • C₂, C₂] ++ M_core ++
           [A₃, (1 - (10 / 19 : ℝ)) • A₃ + (10 / 19 : ℝ) • C₃, C₃,
            A₄, (1 - (9 / 19 : ℝ)) • A₄ + (9 / 19 : ℝ) • C₄, C₄]) ++ L₂
  let W_rem_dir : List R3 :=
    (L₁.map fun _ => (0 : R3)) ++
      ([0, ((1 / 2 : ℝ) - (10 / 19 : ℝ)) • (C₁ - A₁), 0,
        0, ((1 / 2 : ℝ) - (9 / 19 : ℝ)) • (C₂ - A₂), 0] ++
       (M_core.map fun _ => (0 : R3)) ++
       [0, ((1 / 2 : ℝ) - (10 / 19 : ℝ)) • (C₃ - A₃), 0,
        0, ((1 / 2 : ℝ) - (9 / 19 : ℝ)) • (C₄ - A₄), 0]) ++
      (L₂.map fun _ => (0 : R3))
  have hBaseDir_rem : W_rem_base.length = W_rem_dir.length := by
    simp [W_rem_base, W_rem_dir]
  have hAff_pt : ∀ (A C : R3) (α₀ t : ℝ),
      (1 - α_fn α₀ t) • A + (α_fn α₀ t) • C =
        ((1 - α₀) • A + α₀ • C) + (symmStep t) • (((1 / 2 : ℝ) - α₀) • (C - A)) := by
    intro A C α₀ t
    ext i
    simp [α_fn]
    ring
  have hZipZero : ∀ (s : ℝ) (L : List R3),
      List.zipWith (fun a b : R3 => a + s • b) L (L.map fun _ => (0 : R3)) = L := by
    intro s L
    induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, smul_zero, add_zero, ih]
  have hZipApp : ∀ (s : ℝ) (X₁ X₂ Y₁ Y₂ : List R3),
      X₁.length = Y₁.length →
      List.zipWith (fun a b : R3 => a + s • b) (X₁ ++ X₂) (Y₁ ++ Y₂) =
        List.zipWith (fun a b : R3 => a + s • b) X₁ Y₁ ++
          List.zipWith (fun a b : R3 => a + s • b) X₂ Y₂ := by
    intro s X₁ X₂ Y₁ Y₂ hlen
    induction X₁ generalizing Y₁ with
    | nil =>
        cases Y₁ with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons x xs ih =>
        cases Y₁ with
        | nil => simp at hlen
        | cons y ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            simp [ih ys hlen]
  have hZip_rem : ∀ t : ℝ,
      W_rem t = List.zipWith (fun a b : R3 => a + (symmStep t) • b) W_rem_base W_rem_dir := by
    intro t
    dsimp only [W_rem, W_rem_base, W_rem_dir]
    rw [hZipApp _ (L₁ ++ _) L₂ ((L₁.map _) ++ _) (L₂.map _) (by simp)]
    rw [hZipApp _ L₁ _ (L₁.map _) _ (by simp)]
    rw [hZipApp _ ([A₁, _, C₁, A₂, _, C₂] ++ M_core) _ ([0, _, 0, 0, _, 0] ++ M_core.map _) _ (by simp)]
    rw [hZipApp _ [A₁, _, C₁, A₂, _, C₂] M_core [0, _, 0, 0, _, 0] (M_core.map _) (by simp)]
    rw [hZipZero, hZipZero, hZipZero]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, smul_zero, add_zero]
    rw [hAff_pt A₁ C₁ (10 / 19) t, hAff_pt A₂ C₂ (9 / 19) t,
      hAff_pt A₃ C₃ (10 / 19) t, hAff_pt A₄ C₄ (9 / 19) t]
  have hLen_rem : ∀ t : ℝ, (W_rem t).length = W_rem_base.length := by
    intro t
    rw [hZip_rem t, List.length_zipWith, hBaseDir_rem, min_self]
  have hGet_congr : ∀ {L_a L_b : List R3} (h : L_a = L_b) (k : ℕ) (hk : k < L_a.length),
      L_a[k]'hk = L_b[k]'(h ▸ hk) := by
    rintro L_a _ rfl k hk
    rfl
  have hVert_rem : ∀ i : Fin W_rem_base.length,
      ContDiff ℝ (⊤ : ℕ∞) (fun t => (W_rem t)[i.val]'(by rw [hLen_rem t]; exact i.isLt)) := by
    intro i
    have h_eq_fn :
        (fun t => (W_rem t)[i.val]'(by rw [hLen_rem t]; exact i.isLt)) =
          fun t => W_rem_base[i.val]'i.isLt +
            (symmStep t) • (W_rem_dir[i.val]'(hBaseDir_rem ▸ i.isLt)) := by
      funext t
      rw [hGet_congr (hZip_rem t) i.val _]
      simp only [List.getElem_zipWith]
    rw [h_eq_fn]
    exact contDiff_const.add (hSmoothSymm.smul contDiff_const)
  have hWrem_all : ∀ t : ℝ,
      IsSimplePoly (W_rem t) ∧
      plPolyImage (W_rem t) = plPolyImage V_after ∧
      ValidRoundingRadius (W_rem t) ε₀ ∧
      (∀ k : Fin (W_rem t).length, Disjoint (cornerTri (W_rem t) ε₀ k) avoid_BG) := by
    intro t
    obtain ⟨hS_t, hImg_t, hV_t, hTri_t⟩ :=
      hSubdiv4 A₁ C₁ A₂ C₂ A₃ C₃ A₄ C₄ M_core
        (α_fn (10 / 19) t) (α_fn (9 / 19) t) (α_fn (10 / 19) t) (α_fn (9 / 19) t)
        (hα10_mem t) (hα9_mem t) (hα10_mem t) (hα9_mem t)
        (hAfter_eq ▸ hSimp_after) (hAfter_eq ▸ hValid_after)
    have hPl_af0 : Disjoint (plPolyImage (L₁ ++ ([A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄]) ++ L₂)) avoid_BG :=
      hAfter_eq ▸ hDisj_after_pl
    have hTri_af0 : ∀ j : Fin (L₁ ++ ([A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄]) ++ L₂).length,
        Disjoint (cornerTri (L₁ ++ ([A₁, C₁, A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄]) ++ L₂) ε₀ j) avoid_BG := by
      rw [← hAfter_eq]
      exact hDisj_after_tri
    refine ⟨hS_t, ?_, hV_t, hTri_t hPl_af0 hTri_af0⟩
    rw [hImg_t, ← hAfter_eq]
  have hSimp_mid : IsSimplePoly W_mid := (hWrem_all 1).1
  have hValid_mid : ValidRoundingRadius W_mid ε₀ := (hWrem_all 1).2.2.1
  have hFam_rem : IsSmoothKnotFamily Γ_rem :=
    parametric_corner_round_knot_family W_rem_base.length W_rem (fun _ => ε₀)
      hLen_rem hVert_rem contDiff_const
      (fun _ => ⟨hEps0_pos, hEps0_le4⟩)
      (fun t _ => (hWrem_all t).1)
      (fun t _ => (hWrem_all t).2.2.1)
  have hDisj_rem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_rem t)) avoid_BG := by
    intro t _
    obtain ⟨hS_t, hImg_t, _, hTri_t⟩ := hWrem_all t
    have hPl_t : Disjoint (plPolyImage (W_rem t)) avoid_BG := by
      rwa [hImg_t]
    exact Disjoint.mono_left
      (hRangeEnv (W_rem t) ε₀ hS_t.1 hEps0_pos hEps0_le4)
      (hPl_t.union_left (Set.disjoint_iUnion_left.mpr hTri_t))
  have hWrem0_eq : W_rem 0 = W_buf (5 / 16384) := by
    have hα0 : ∀ α₀ : ℝ, α_fn α₀ 0 = α₀ := by
      intro α₀
      dsimp [α_fn]
      rw [hSymm0]
      ring
    dsimp only [W_rem, W_buf]
    rw [hα0 (10 / 19), hα0 (9 / 19), hBuf1_blk]
  have hRem0 : Set.range (Γ_rem 0) = Set.range (smoothCornerRound (W_buf (5 / 16384)) ε₀) := by
    dsimp [Γ_rem]
    rw [hWrem0_eq]
  have hRem1 : Set.range (Γ_rem 1) = Set.range (smoothCornerRound W_mid ε₀) := rfl

  
  let M₁ : R3 := (1 / 2 : ℝ) • (A₁ + C₁)
  let M₂ : R3 := (1 / 2 : ℝ) • (A₂ + C₂)
  let M₃ : R3 := (1 / 2 : ℝ) • (A₃ + C₃)
  let M₄ : R3 := (1 / 2 : ℝ) • (A₄ + C₄)
  have hWmid_eq :
      W_mid = L₁ ++ ([A₁, M₁, C₁, A₂, M₂, C₂] ++ M_core ++ [A₃, M₃, C₃, A₄, M₄, C₄]) ++ L₂ := by
    have hα1 : ∀ α₀ : ℝ, α_fn α₀ 1 = 1 / 2 := by
      intro α₀
      dsimp [α_fn]
      rw [hSymm1]
      ring
    dsimp [W_mid, W_rem]
    rw [hα1 (10 / 19), hα1 (9 / 19), hMid_eq A₁ C₁, hMid_eq A₂ C₂, hMid_eq A₃ C₃, hMid_eq A₄ C₄]
  let R_m1 : List R3 := [A₂, C₂] ++ M_core ++ [A₃, C₃, A₄, C₄] ++ L₂
  have hEq_m0 : V_after = L₁ ++ [A₁, C₁] ++ R_m1 := by
    rw [hAfter_eq]
    simp [R_m1, List.append_assoc]
  obtain ⟨hS_m1, hV_m1, hPl_m1, hTri_m1, _, hBwd_1⟩ :=
    hMidStep L₁ R_m1 A₁ C₁
      (hEq_m0 ▸ hSimp_after) (hEq_m0 ▸ hValid_after)
      (hEq_m0 ▸ hDisj_after_pl) (by rw [← hEq_m0]; exact hDisj_after_tri)
  rw [← hEq_m0] at hBwd_1
  let V_m1 : List R3 := L₁ ++ [A₁, M₁, C₁] ++ R_m1
  let L_m2 : List R3 := L₁ ++ [A₁, M₁, C₁]
  let R_m2 : List R3 := M_core ++ [A₃, C₃, A₄, C₄] ++ L₂
  have hEq_m1 : V_m1 = L_m2 ++ [A₂, C₂] ++ R_m2 := by
    simp [V_m1, L_m2, R_m1, R_m2, List.append_assoc]
  obtain ⟨hS_m2, hV_m2, hPl_m2, hTri_m2, _, hBwd_2⟩ :=
    hMidStep L_m2 R_m2 A₂ C₂
      (hEq_m1 ▸ hS_m1) (hEq_m1 ▸ hV_m1)
      (hEq_m1 ▸ hPl_m1) (by rw [← hEq_m1]; exact hTri_m1)
  rw [← hEq_m1] at hBwd_2
  let V_m2 : List R3 := L_m2 ++ [A₂, M₂, C₂] ++ R_m2
  let L_m3 : List R3 := L₁ ++ [A₁, M₁, C₁, A₂, M₂, C₂] ++ M_core
  let R_m3 : List R3 := [A₄, C₄] ++ L₂
  have hEq_m2 : V_m2 = L_m3 ++ [A₃, C₃] ++ R_m3 := by
    simp [V_m2, L_m2, R_m2, L_m3, R_m3, List.append_assoc]
  obtain ⟨hS_m3, hV_m3, hPl_m3, hTri_m3, _, hBwd_3⟩ :=
    hMidStep L_m3 R_m3 A₃ C₃
      (hEq_m2 ▸ hS_m2) (hEq_m2 ▸ hV_m2)
      (hEq_m2 ▸ hPl_m2) (by rw [← hEq_m2]; exact hTri_m2)
  rw [← hEq_m2] at hBwd_3
  let V_m3 : List R3 := L_m3 ++ [A₃, M₃, C₃] ++ R_m3
  let L_m4 : List R3 := L₁ ++ [A₁, M₁, C₁, A₂, M₂, C₂] ++ M_core ++ [A₃, M₃, C₃]
  have hEq_m3 : V_m3 = L_m4 ++ [A₄, C₄] ++ L₂ := by
    simp [V_m3, L_m3, R_m3, L_m4, List.append_assoc]
  obtain ⟨_, _, _, _, _, hBwd_4⟩ :=
    hMidStep L_m4 L₂ A₄ C₄
      (hEq_m3 ▸ hS_m3) (hEq_m3 ▸ hV_m3)
      (hEq_m3 ▸ hPl_m3) (by rw [← hEq_m3]; exact hTri_m3)
  have hEq_m4 : L_m4 ++ [A₄, M₄, C₄] ++ L₂ = W_mid := by
    rw [hWmid_eq]
    simp [L_m4, List.append_assoc]
  rw [hEq_m4, ← hEq_m3] at hBwd_4
  have hChain_mid : Relation.ReflTransGen (AvoidPLStep avoid_BG) W_mid V_after :=
    Relation.ReflTransGen.head hBwd_4
      (Relation.ReflTransGen.head hBwd_3
        (Relation.ReflTransGen.head hBwd_2
          (Relation.ReflTransGen.head hBwd_1 Relation.ReflTransGen.refl)))
  have hDisj_mid_pl : Disjoint (plPolyImage W_mid) avoid_BG := by
    rw [(hWrem_all 1).2.1]
    exact hDisj_after_pl
  have hDisj_mid_tri : ∀ k : Fin W_mid.length, Disjoint (cornerTri W_mid ε₀ k) avoid_BG :=
    (hWrem_all 1).2.2.2
  have hIso_mid_fn : ∀ (G_mid G_raw : Knot),
      G_mid.curve = smoothCornerRound W_mid ε₀ →
      G_raw.curve = smoothCornerRound V_after ε₀ →
      ∃ Ψ_mid : AmbientIsotopy,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid_BG, Ψ_mid.H t x = x) ∧
        Ψ_mid.H 1 '' Set.range G_mid.curve = Set.range G_raw.curve := by
    intro G_mid G_raw hGmid hGraw
    let P_mid : PLKnot := ⟨W_mid, hSimp_mid.1⟩
    let P_after : PLKnot := ⟨V_after, hSimp_after.1⟩
    have hP_mid : P_mid.IsSimple := fun s t hs ht h => hSimp_mid.2 s hs t ht h
    have hP_after : P_after.IsSimple := fun s t hs ht h => hSimp_after.2 s hs t ht h
    exact hAvoidIso avoid_BG hClosed_avoid P_mid P_after hP_mid hP_after
      hDisj_mid_pl hChain_mid ε₀ ε₀ hValid_mid hValid_after
      hDisj_mid_tri hDisj_after_tri G_mid G_raw hGmid hGraw

  exact ⟨hClosed_tor, hClosed_avoid, hLen_rot, hSimp_rot, hValid_rot, hDisj_rot_avoid,
    hBox_avoid, hBvt_far, hCollar_rot, hEta_out, hIso_rot_fn,
    hZip_buf, hWbuf_valid,
    ⟨W_mid, Γ_rem, hSimp_mid, hValid_mid, hFam_rem, hDisj_rem, hRem0, hRem1, hIso_mid_fn⟩⟩


theorem equatorial_ribbon_collar_band_attachment (hBand : GeneralBandSumStepProp)
    (B_vt G_rot : Knot) (L₁ L₂ : List R3) (gx gy ε_s η_out : ℝ)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hMiter : BlueMiterTubeSpec B_vt)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hSlot : ValidEquatorialSlideSlot L₁ L₂ gx gy ε_s)
    (hClosed_tor : IsClosed rbgTorus3)
    (hLen_rot : 6 ≤ (riserRotVerts L₁ L₂ gx gy ε_s).length)
    (hSimp_rot : IsSimplePoly (riserRotVerts L₁ L₂ gx gy ε_s))
    (hValid_rot : ValidRoundingRadius (riserRotVerts L₁ L₂ gx gy ε_s) (1 / 65536 : ℝ))
    (hGrot_eq : G_rot.curve = smoothCornerRound (riserRotVerts L₁ L₂ gx gy ε_s) (1 / 65536 : ℝ))
    (hDisj_rot : Disjoint (Set.range G_rot.curve) (rbgTorus3 ∪ Set.range B_vt.curve))
    (hBvt_far : ∀ φ ∈ Set.Icc (Real.pi / 28) (2 * Real.pi - Real.pi / 28),
      ∀ y ∈ eqRibbonThickBox gx gy, (1 / 128 : ℝ) ≤ ‖B_vt.curve φ - y‖)
    (hCollar_rot :
      let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
      let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
      ∀ φ ∈ Set.Icc (-(2 * δ₁)) (2 * δ₁),
        G_rot.curve φ =
          BraidClosure.mkR3 gx gy 0 +
            φ • (((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ))))
    (hEta_pos : 0 < η_out)
    (hEta_out :
      let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
      let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
      ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁),
        ∀ x : R3, ‖x - G_rot.curve θ‖ < η_out →
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2|)
    (hLk_rot : gaussLinking G_rot.curve B_vt.curve = 0) :
    let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
    let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
    let δ₂ := (2 * Real.pi / 245 : ℝ)
    ∃ (r_G r_B : ℝ) (τ₁ τ_B τ_sum : ℝ × (ℝ × ℝ) → R3)
      (K_sum : Knot) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
      0 < r_G ∧
      r_G ≤ 1 / 65536 ∧
      0 < r_B ∧
      r_B ≤ 5 / 4096 ∧
      (∀ θ : ℝ,
        τ_B (θ, (1 / 4, 0)) =
          smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ) θ) ∧
      IsFramedBandSum G_rot 0 B_vt 0 K_sum 0 rbgTorus3 ∧
      gaussLinking K_sum.curve B_vt.curve = 0 ∧
      IsRBGBandSumWitness G_rot 0 B_vt 0 K_sum 0 rbgTorus3
        τ₁ τ_B τ_sum ε_s (eqRibbonBetaBox gx gy ε_s r_G r_B)
        δ₁ δ₂ (Real.pi / 2) Real.pi (3 * Real.pi / 2) σ₁ σ₂ γ₁ γ₂ :=
by
  clear hBvt
  dsimp only
  
  have h_s1 :
      ContDiff ℝ (⊤ : ℕ∞) symmStep ∧
      (∀ x : ℝ, x ≤ 0 → symmStep x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → symmStep x = 1) ∧
      (∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ deriv symmStep x) ∧
      ContDiff ℝ (⊤ : ℕ∞) bandPhiU ∧
      (∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), bandPhiU u = u) ∧
      (∀ u : ℝ, 1 / 16 ≤ deriv bandPhiU u) ∧
      (∀ u ∈ Set.Ioo (-2 : ℝ) 2, |bandPhiU u| < 211 / 128) := by
    clear hBand B_vt G_rot L₁ L₂ gx gy ε_s η_out hMiter hEps hSlot hClosed_tor
      hLen_rot hSimp_rot hValid_rot hGrot_eq hDisj_rot hBvt_far hCollar_rot
      hEta_pos hEta_out hLk_rot
    have hSmoothSymm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hDiffSymm : Differentiable ℝ symmStep := hSmoothSymm.differentiable (by decide)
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
      have h0 := Real.smoothTransition.nonneg x
      have h1 := Real.smoothTransition.le_one x
      have h0' := Real.smoothTransition.nonneg (1 - x)
      have h1' := Real.smoothTransition.le_one (1 - x)
      exact ⟨by linarith, by linarith⟩
    have hMonoSymm : Monotone symmStep := by
      intro a b hab
      unfold symmStep
      have h1 : Real.smoothTransition a ≤ Real.smoothTransition b :=
        Real.smoothTransition.monotone hab
      have h2 : Real.smoothTransition (1 - b) ≤ Real.smoothTransition (1 - a) :=
        Real.smoothTransition.monotone (by linarith)
      linarith
    have hDerivSymm_nonneg : ∀ x : ℝ, 0 ≤ deriv symmStep x := fun _ => hMonoSymm.deriv_nonneg
    have hPhi_smooth : ContDiff ℝ (⊤ : ℕ∞) bandPhiU := by
      unfold bandPhiU
      have hA : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => symmStep (8 * u - 12)) :=
        hSmoothSymm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      have hB : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => symmStep (-8 * u - 12)) :=
        hSmoothSymm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      exact (contDiff_id.add ((hA.mul contDiff_const).mul (contDiff_const.sub contDiff_id))).sub
        ((hB.mul contDiff_const).mul (contDiff_const.add contDiff_id))
    have hDiffPhi : Differentiable ℝ bandPhiU := hPhi_smooth.differentiable (by decide)
    have hPhi_id : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), bandPhiU u = u := by
      intro u hu
      unfold bandPhiU
      rw [hSymm_zero (8 * u - 12) (by linarith [hu.2]),
        hSymm_zero (-8 * u - 12) (by linarith [hu.1])]
      ring
    have hPhi_odd : ∀ u : ℝ, bandPhiU (-u) = -bandPhiU u := by
      intro u
      unfold bandPhiU
      have h1 : 8 * (-u) - 12 = -8 * u - 12 := by ring
      have h2 : -8 * (-u) - 12 = 8 * u - 12 := by ring
      rw [h1, h2]
      ring
    have hPhi_deriv_even : ∀ u : ℝ, deriv bandPhiU (-u) = deriv bandPhiU u := by
      intro u
      have hd1 : HasDerivAt (fun x : ℝ => bandPhiU (-x)) (deriv bandPhiU (-u) * (-1)) u :=
        HasDerivAt.comp u (hDiffPhi (-u)).hasDerivAt (hasDerivAt_id u).neg
      have hfn : (fun x : ℝ => bandPhiU (-x)) = (fun x : ℝ => -bandPhiU x) := by
        funext x
        exact hPhi_odd x
      have hd2 : HasDerivAt (fun x : ℝ => bandPhiU (-x)) (-deriv bandPhiU u) u := by
        rw [hfn]
        exact (hDiffPhi u).hasDerivAt.neg
      linarith [hd1.unique hd2]
    have hPhi_deriv_nonneg : ∀ u : ℝ, 0 ≤ u → 1 / 16 ≤ deriv bandPhiU u := by
      intro u hu
      rcases lt_or_ge (13 / 8 : ℝ) u with hu_gt | hu_le
      · let f_hi : ℝ → ℝ := fun y => (1 / 16 : ℝ) * y + 195 / 128
        have hEqOn : Set.EqOn bandPhiU f_hi (Set.Ioi (13 / 8 : ℝ)) := by
          intro y hy
          have hy' : (13 / 8 : ℝ) < y := hy
          dsimp [f_hi]
          unfold bandPhiU
          rw [hSymm_one (8 * y - 12) (by linarith),
            hSymm_zero (-8 * y - 12) (by linarith)]
          ring
        have hEv : bandPhiU =ᶠ[nhds u] f_hi :=
          Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu_gt) hEqOn
        rw [hEv.deriv_eq]
        have hdf_hi : HasDerivAt f_hi ((1 / 16 : ℝ) * 1) u :=
          ((hasDerivAt_id' u).const_mul (1 / 16 : ℝ)).add_const (195 / 128 : ℝ)
        rw [hdf_hi.deriv]
        norm_num
      · let f_lo : ℝ → ℝ := fun y => y + (symmStep (8 * y - 12) * (15 / 16 : ℝ)) * (13 / 8 - y)
        have hEqOn : Set.EqOn bandPhiU f_lo (Set.Ioi (-3 / 2 : ℝ)) := by
          intro y hy
          have hy' : (-3 / 2 : ℝ) < y := hy
          dsimp [f_lo]
          unfold bandPhiU
          rw [hSymm_zero (-8 * y - 12) (by linarith)]
          ring
        have hu_nhd : u ∈ Set.Ioi (-3 / 2 : ℝ) := show (-3 / 2 : ℝ) < u by linarith
        have hEv : bandPhiU =ᶠ[nhds u] f_lo :=
          Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu_nhd) hEqOn
        rw [hEv.deriv_eq]
        have hd_lin : HasDerivAt (fun y : ℝ => (8 : ℝ) * y - 12) ((8 : ℝ) * 1) u :=
          ((hasDerivAt_id' u).const_mul (8 : ℝ)).sub_const (12 : ℝ)
        have hd_sym : HasDerivAt (fun y : ℝ => symmStep (8 * y - 12))
            (deriv symmStep (8 * u - 12) * ((8 : ℝ) * 1)) u := by
          change HasDerivAt (symmStep ∘ fun y : ℝ => (8 : ℝ) * y - 12) _ u
          exact HasDerivAt.comp u (hDiffSymm (8 * u - 12)).hasDerivAt hd_lin
        have hd_sym15 : HasDerivAt (fun y : ℝ => symmStep (8 * y - 12) * (15 / 16 : ℝ))
            ((deriv symmStep (8 * u - 12) * ((8 : ℝ) * 1)) * (15 / 16 : ℝ)) u :=
          hd_sym.mul_const (15 / 16 : ℝ)
        have hd_sub : HasDerivAt (fun y : ℝ => (13 / 8 : ℝ) - y) (0 - 1) u :=
          (hasDerivAt_const u (13 / 8 : ℝ)).sub (hasDerivAt_id' u)
        have hd_f_lo : HasDerivAt f_lo
            (1 + (((deriv symmStep (8 * u - 12) * ((8 : ℝ) * 1)) * (15 / 16 : ℝ)) * (13 / 8 - u) +
              (symmStep (8 * u - 12) * (15 / 16 : ℝ)) * (0 - 1))) u :=
          (hasDerivAt_id' u).add (hd_sym15.mul hd_sub)
        rw [hd_f_lo.deriv]
        have hds := hDerivSymm_nonneg (8 * u - 12)
        have hsb := (hSymm_bounds (8 * u - 12)).2
        nlinarith
    have hPhi_deriv : ∀ u : ℝ, 1 / 16 ≤ deriv bandPhiU u := by
      intro u
      rcases le_or_gt 0 u with hu | hu
      · exact hPhi_deriv_nonneg u hu
      · rw [← hPhi_deriv_even u]
        exact hPhi_deriv_nonneg (-u) (by linarith)
    have hPhi_mono : StrictMono bandPhiU :=
      strictMono_of_deriv_pos (fun u => by linarith [hPhi_deriv u])
    have hPhi_two : bandPhiU 2 = 211 / 128 := by
      unfold bandPhiU
      rw [hSymm_one (8 * 2 - 12) (by norm_num), hSymm_zero (-8 * 2 - 12) (by norm_num)]
      norm_num
    have hPhi_neg_two : bandPhiU (-2) = -211 / 128 := by
      have h := hPhi_odd 2
      linarith [hPhi_two]
    have hPhi_bound : ∀ u ∈ Set.Ioo (-2 : ℝ) 2, |bandPhiU u| < 211 / 128 := by
      intro u hu
      have hlo : -211 / 128 < bandPhiU u := by
        calc (-211 / 128 : ℝ) = bandPhiU (-2) := hPhi_neg_two.symm
          _ < bandPhiU u := hPhi_mono hu.1
      have hhi : bandPhiU u < 211 / 128 := by
        calc bandPhiU u < bandPhiU 2 := hPhi_mono hu.2
          _ = 211 / 128 := hPhi_two
      exact abs_lt.mpr ⟨by linarith, hhi⟩
    exact ⟨hSmoothSymm, hSymm_zero, hSymm_one, hSymm_bounds, hDerivSymm_nonneg,
      hPhi_smooth, hPhi_id, hPhi_deriv, hPhi_bound⟩

  obtain ⟨hSmoothSymm, hSymm_zero, hSymm_one, hSymm_bounds, hDerivSymm_nonneg,
    hPhi_smooth, hPhi_id, hPhi_deriv, hPhi_bound⟩ := h_s1

  
  have h_s3 :
      let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
      let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
      let δ₂ := (2 * Real.pi / 245 : ℝ)
      let M_G0 := BraidClosure.mkR3 gx gy 0
      let M_B0 := q4096ToR3 (-2470, -896, 0)
      let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
      let u_B := (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)
      0 < δ₁ ∧ δ₁ < Real.pi / 2 ∧
      0 < δ₂ ∧ δ₂ < Real.pi / 2 ∧
      ∃ (r_G r_B : ℝ) (τ₁ τ_B : ℝ × (ℝ × ℝ) → R3),
        0 < r_G ∧ r_G ≤ 1 / 65536 ∧
        0 < r_B ∧ r_B ≤ 5 / 4096 ∧
        IsFramedTube G_rot 0 τ₁ ∧
        IsFramedTube B_vt 0 τ_B ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
          (τ_B '' Set.prod Set.univ (openDisk2 1)) ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 ∧
        Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 ∧
        (∀ θ : ℝ,
          τ_B (θ, (1 / 4, 0)) =
            smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ) θ) ∧
        (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
          τ₁ (θ, w) =
            M_G0 +
              θ • (((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ))) +
              (r_G * w.1) • (-n_B0) +
              (r_G * w.2) • BraidClosure.mkR3 (-(3 / 5) * ε_s) ((4 / 5) * ε_s) 0) ∧
        (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
          τ_B (ε_s * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε_s * w.2)) =
            M_B0 + (ε_s * θ) • u_B +
              (r_B * (1 / 4 + (1 / 8) * w.1)) • n_B0 +
              (r_B * ((1 / 8) * ε_s * w.2)) • crossR3 u_B n_B0) ∧
        (∀ y ∈ τ_B '' Set.prod Set.univ (openDisk2 (1 / 16)),
          y ∈ eqRibbonThickBox gx gy →
          inner ℝ (M_B0 - M_G0) (-n_B0) - r_B / 16 ≤ inner ℝ (y - M_G0) (-n_B0)) ∧
        (∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
          let x := τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2))
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2|) ∧
        (∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
          let x := τ_B (ε_s * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε_s * w.2))
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2|) := by
    clear hSlot hLk_rot hSmoothSymm hSymm_zero hSymm_one hSymm_bounds
      hDerivSymm_nonneg hPhi_smooth hPhi_id hPhi_deriv hPhi_bound
    dsimp only
    let V_rot := riserRotVerts L₁ L₂ gx gy ε_s
    let n_G := V_rot.length
    let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
    let δ₂ := (2 * Real.pi / 245 : ℝ)
    let M_G0 := BraidClosure.mkR3 gx gy 0
    let M_B0 := q4096ToR3 (-2470, -896, 0)
    let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
    let f₁ := -n_B0
    let f₂ := BraidClosure.mkR3 (-(3 / 5) * ε_s) ((4 / 5) * ε_s) 0
    let u_B := (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)
    let u_G := ((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ))

    have hnG_ge6 : (6 : ℝ) ≤ (n_G : ℝ) := by exact_mod_cast hLen_rot
    have hnG_pos : (0 : ℝ) < (n_G : ℝ) := by linarith
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
    have hδ₁_lt_pi4 : δ₁ < Real.pi / 4 := by
      dsimp [δ₁]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hδ₁_lt_pi2 : δ₁ < Real.pi / 2 := by linarith
    have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
    have hδ₂_lt_pi2 : δ₂ < Real.pi / 2 := by
      dsimp [δ₂]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith

    have hDisj_G_tor : Disjoint (Set.range G_rot.curve) rbgTorus3 :=
      Disjoint.mono_right Set.subset_union_left hDisj_rot
    have hDisj_G_B : Disjoint (Set.range G_rot.curve) (Set.range B_vt.curve) :=
      Disjoint.mono_right Set.subset_union_right hDisj_rot

    let K_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hComp_sq : IsCompact K_sq := isCompact_Icc.prod isCompact_Icc
    have hNe_sq : K_sq.Nonempty :=
      ⟨(0, 0), ⟨le_rfl, le_of_lt h2pi_pos⟩, ⟨le_rfl, le_of_lt h2pi_pos⟩⟩
    let distFn : ℝ × ℝ → ℝ := fun q => ‖G_rot.curve q.1 - B_vt.curve q.2‖
    have hCont_dist : Continuous distFn :=
      ((G_rot.smooth.continuous.comp continuous_fst).sub
        (B_vt.smooth.continuous.comp continuous_snd)).norm
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hComp_sq.exists_isMinOn hNe_sq hCont_dist.continuousOn
    let d_GB : ℝ := distFn q₀
    have hd_GB_pos : 0 < d_GB := by
      dsimp [d_GB, distFn]
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      exact Set.disjoint_left.mp hDisj_G_B ⟨q₀.1, rfl⟩ ⟨q₀.2, heq.symm⟩
    have hSep_GB : ∀ s t : ℝ, d_GB ≤ ‖G_rot.curve s - B_vt.curve t‖ := by
      intro s t
      let ks : ℤ := Int.floor (s / (2 * Real.pi))
      let s' : ℝ := s - (ks : ℝ) * (2 * Real.pi)
      let kt : ℤ := Int.floor (t / (2 * Real.pi))
      let t' : ℝ := t - (kt : ℝ) * (2 * Real.pi)
      have hPerG : Function.Periodic G_rot.curve (2 * Real.pi) := G_rot.periodic
      have hPerB : Function.Periodic B_vt.curve (2 * Real.pi) := B_vt.periodic
      have hs_eq : G_rot.curve s' = G_rot.curve s := hPerG.sub_int_mul_eq ks
      have ht_eq : B_vt.curve t' = B_vt.curve t := hPerB.sub_int_mul_eq kt
      have hs'_mem : s' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        constructor
        · have hle : (ks : ℝ) ≤ s / (2 * Real.pi) := Int.floor_le _
          have hmul : (ks : ℝ) * (2 * Real.pi) ≤ s := (le_div_iff₀ h2pi_pos).mp hle
          dsimp [s']
          linarith
        · have hlt : s / (2 * Real.pi) < (ks : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : s < ((ks : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hlt
          dsimp [s']
          linarith
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        constructor
        · have hle : (kt : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
          have hmul : (kt : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi_pos).mp hle
          dsimp [t']
          linarith
        · have hlt : t / (2 * Real.pi) < (kt : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : t < ((kt : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hlt
          dsimp [t']
          linarith
      rw [← hs_eq, ← ht_eq]
      exact isMinOn_iff.mp hq₀_min (s', t') ⟨hs'_mem, ht'_mem⟩

    let r_max_B : ℝ := min (1 / 4096 : ℝ) (d_GB / 3)
    have hr_max_B_pos : 0 < r_max_B := lt_min (by norm_num) (by linarith)
    obtain ⟨r_B, τ_B, hrB_pos, hrB_le_max, hrB_le, hTube_B, hDisj_B_tor, hDist_B, hPush_B, hColB_raw⟩ :=
      hMiter.2.2.2.2 rbgTorus3 r_max_B hClosed_tor hMiter.2.2.1 hr_max_B_pos

    let r_max_G : ℝ := min (1 / 65536 : ℝ) (min η_out (d_GB / 3))
    have hr_max_G_pos : 0 < r_max_G := lt_min (by norm_num) (lt_min hEta_pos (by linarith))

    have hf1_norm : ‖f₁‖ = 1 := by
      have hsq : ‖f₁‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp [f₁, n_B0, BraidClosure.mkR3]
        norm_num
      nlinarith [norm_nonneg f₁]
    have hf2_norm : ‖f₂‖ = 1 := by
      have hsq : ‖f₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        rcases hEps with rfl | rfl <;>
          simp [f₂, BraidClosure.mkR3] <;>
          norm_num
      nlinarith [norm_nonneg f₂]
    have huG_f1 : inner ℝ u_G f₁ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [u_G, f₁, n_B0, BraidClosure.mkR3]
    have huG_f2 : inner ℝ u_G f₂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [u_G, f₂, BraidClosure.mkR3]
    have hf1_f2 : inner ℝ f₁ f₂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [f₁, n_B0, f₂, BraidClosure.mkR3]
      ring
    have hdet_uG : 0 < det3Vec u_G f₁ f₂ := by
      have heq : det3Vec u_G f₁ f₂ = ((n_G : ℝ) / (2 * Real.pi)) * (80 / 1024 : ℝ) := by
        rcases hEps with rfl | rfl <;>
          simp [det3Vec, u_G, f₁, n_B0, f₂, BraidClosure.mkR3] <;>
          ring
      rw [heq]
      positivity
    have hCollar_rot_0 : ∀ φ ∈ Set.Icc (-2 * δ₁) (2 * δ₁), G_rot.curve (0 + φ) = M_G0 + φ • u_G := by
      intro φ hφ
      rw [zero_add]
      exact hCollar_rot φ ⟨by linarith [hφ.1], hφ.2⟩

    obtain ⟨r_G, τ₁, hrG_pos, hrG_le_max, hDist_G, hTube_1, hDisj_1_tor, hCol1_raw⟩ :=
      hBand.2 G_rot V_rot (1 / 65536 : ℝ) 0 rbgTorus3 0 δ₁ r_max_G M_G0 u_G f₁ f₂
        hSimp_rot hValid_rot hGrot_eq hClosed_tor hDisj_G_tor
        hδ₁_pos hδ₁_lt_pi4 hr_max_G_pos hCollar_rot_0
        huG_f1 huG_f2 hf1_f2 hf1_norm hf2_norm hdet_uG
    have hrG_le : r_G ≤ 1 / 65536 := le_trans hrG_le_max (min_le_left _ _)

    have hDisj_1_B : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
        (τ_B '' Set.prod Set.univ (openDisk2 1)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨s, w₁⟩, ⟨_, hw₁⟩, rfl⟩ ⟨⟨t, w₂⟩, ⟨_, hw₂⟩, heq⟩
      have hd1 : ‖G_rot.curve s - τ₁ (s, w₁)‖ < d_GB / 3 := by
        rw [norm_sub_rev]
        exact lt_of_lt_of_le (hDist_G s w₁ hw₁)
          (le_trans (min_le_right _ _) (min_le_right _ _))
      have hd2 : ‖τ_B (t, w₂) - B_vt.curve t‖ < d_GB / 3 :=
        lt_of_lt_of_le (hDist_B t w₂ hw₂) (min_le_right _ _)
      have hsplit : G_rot.curve s - B_vt.curve t =
          (G_rot.curve s - τ₁ (s, w₁)) + (τ_B (t, w₂) - B_vt.curve t) := by
        rw [heq]
        abel
      have htri : ‖G_rot.curve s - B_vt.curve t‖ ≤
          ‖G_rot.curve s - τ₁ (s, w₁)‖ + ‖τ_B (t, w₂) - B_vt.curve t‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      have hlo := hSep_GB s t
      linarith

    have hCol1_τ : ∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        τ₁ (θ, w) = M_G0 + θ • u_G + (r_G * w.1) • f₁ + (r_G * w.2) • f₂ := by
      intro θ hθ w hw
      have h := hCol1_raw θ hθ w hw
      rwa [zero_add] at h

    have hCol2_τ : ∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
        τ_B (ε_s * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε_s * w.2)) =
          M_B0 + (ε_s * θ) • u_B +
            (r_B * (1 / 4 + (1 / 8) * w.1)) • n_B0 +
            (r_B * ((1 / 8) * ε_s * w.2)) • crossR3 u_B n_B0 := by
      intro θ hθ w hw
      let w' : ℝ × ℝ := (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε_s * w.2)
      have hw0 : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
      have hw_eps2 : ε_s ^ 2 = 1 := by rcases hEps with rfl | rfl <;> norm_num
      have hw1_lt : w.1 < 1 := by nlinarith
      have hw'_mem : w' ∈ openDisk2 1 := by
        change (1 / 4 + (1 / 8) * w.1) ^ 2 + ((1 / 8) * ε_s * w.2) ^ 2 < 1 ^ 2
        have hsq : ((1 / 8) * ε_s * w.2) ^ 2 = (1 / 64 : ℝ) * (ε_s ^ 2) * w.2 ^ 2 := by ring
        rw [hsq, hw_eps2]
        nlinarith
      have hφ_mem : ε_s * θ ∈ Set.Icc (-(Real.pi / 28)) (Real.pi / 28) := by
        dsimp [δ₂] at hθ
        rcases hEps with rfl | rfl <;> exact ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
      exact hColB_raw (ε_s * θ) hφ_mem w' hw'_mem

    have hPer_τB : ∀ w : ℝ × ℝ, Function.Periodic (fun θ => τ_B (θ, w)) (2 * Real.pi) :=
      fun w θ => hTube_B.2.1 θ w

    have hDisk16_B : ∀ y ∈ τ_B '' Set.prod Set.univ (openDisk2 (1 / 16)),
        y ∈ eqRibbonThickBox gx gy →
        inner ℝ (M_B0 - M_G0) f₁ - r_B / 16 ≤ inner ℝ (y - M_G0) f₁ := by
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw16⟩, rfl⟩ hy_box
      have hw16' : w.1 ^ 2 + w.2 ^ 2 < (1 / 16 : ℝ) ^ 2 := hw16
      have hw1 : w ∈ openDisk2 1 := by
        change w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
        nlinarith
      have hw1_lt : w.1 < 1 / 16 := by nlinarith
      let k : ℤ := Int.floor ((θ + Real.pi / 28) / (2 * Real.pi))
      let φ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hτ_eq : τ_B (φ, w) = τ_B (θ, w) := (hPer_τB w).sub_int_mul_eq k
      have hφ_lo : -(Real.pi / 28) ≤ φ := by
        have hle : (k : ℝ) ≤ (θ + Real.pi / 28) / (2 * Real.pi) := Int.floor_le _
        have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ + Real.pi / 28 := (le_div_iff₀ h2pi_pos).mp hle
        dsimp [φ]
        linarith
      have hφ_hi : φ ≤ 2 * Real.pi - Real.pi / 28 := by
        have hlt : (θ + Real.pi / 28) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : θ + Real.pi / 28 < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hlt
        dsimp [φ]
        linarith
      have hφ_le_pi28 : φ ≤ Real.pi / 28 := by
        by_contra hgt
        have hgt' : Real.pi / 28 < φ := not_le.mp hgt
        have hfar : (1 / 128 : ℝ) ≤ ‖B_vt.curve φ - τ_B (θ, w)‖ :=
          hBvt_far φ ⟨le_of_lt hgt', hφ_hi⟩ _ hy_box
        rw [← hτ_eq, norm_sub_rev] at hfar
        have hclose : ‖τ_B (φ, w) - B_vt.curve φ‖ < 1 / 4096 :=
          lt_of_lt_of_le (hDist_B φ w hw1) (min_le_left _ _)
        linarith
      have hcol := hColB_raw φ ⟨hφ_lo, hφ_le_pi28⟩ w hw1
      rw [← hτ_eq, hcol]
      have h_inner :
          inner ℝ ((M_B0 + φ • u_B + (r_B * w.1) • n_B0 + (r_B * w.2) • crossR3 u_B n_B0) - M_G0) f₁ =
            inner ℝ (M_B0 - M_G0) f₁ - r_B * w.1 := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [M_B0, M_G0, u_B, n_B0, f₁, crossR3, BraidClosure.mkR3, q4096ToR3]
        field_simp [hpi_ne]
        ring
      rw [h_inner]
      nlinarith

    have hExt_1 : ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁),
        ∀ w ∈ openDisk2 1,
          let x := τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2))
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2| := by
      intro θ hθ w hw
      have hw' : ((1 / 2) * w.1, (1 / 2) * w.2) ∈ openDisk2 1 := by
        have hw0 : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
        change ((1 / 2) * w.1) ^ 2 + ((1 / 2) * w.2) ^ 2 < 1 ^ 2
        nlinarith
      have hlt : ‖τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) - G_rot.curve θ‖ < η_out :=
        lt_of_lt_of_le (hDist_G θ _ hw')
          (le_trans (min_le_right _ _) (min_le_left _ _))
      exact hEta_out θ hθ _ hlt

    have hExt_2 : ∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂),
        ∀ w ∈ openDisk2 1,
          let x := τ_B (ε_s * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε_s * w.2))
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2| := by
      intro θ hθ w hw
      dsimp only
      let w'' : ℝ × ℝ := (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε_s * w.2)
      have hw0 : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
      have hw_eps2 : ε_s ^ 2 = 1 := by rcases hEps with rfl | rfl <;> norm_num
      have hw1_abs : w.1 < 1 ∧ -1 < w.1 := ⟨by nlinarith, by nlinarith⟩
      have hw2_abs : w.2 < 1 ∧ -1 < w.2 := ⟨by nlinarith, by nlinarith⟩
      have hw''_mem : w'' ∈ openDisk2 1 := by
        change (1 / 4 + (1 / 16) * w.1) ^ 2 + ((1 / 16) * ε_s * w.2) ^ 2 < 1 ^ 2
        have hsq : ((1 / 16) * ε_s * w.2) ^ 2 = (1 / 256 : ℝ) * (ε_s ^ 2) * w.2 ^ 2 := by ring
        rw [hsq, hw_eps2]
        nlinarith
      have hw''2_abs : |w''.2| < 1 / 16 := by
        dsimp [w'']
        rcases hEps with rfl | rfl
        · exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hφ_ex : ∃ φ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂),
          τ_B (ε_s * θ, w'') = τ_B (φ, w'') := by
        rcases hEps with rfl | rfl
        · exact ⟨θ, hθ, by simp⟩
        · refine ⟨2 * Real.pi - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
          have hper := hTube_B.2.1 (-θ) w''
          have harg : (-1 : ℝ) * θ = -θ := by ring
          have harg2 : -θ + 2 * Real.pi = 2 * Real.pi - θ := by ring
          rw [harg, ← hper, harg2]
      rcases hφ_ex with ⟨φ, hφ_mem, hτ_φ⟩
      rw [hτ_φ]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hc2048_pos : (0 : ℝ) < 35 / (2048 * Real.pi) := by positivity
      have hterm2_bound : |r_B * w''.2 * (35 / (2048 * Real.pi))| < 1 / (7 * 1024) := by
        rw [abs_mul, abs_mul, abs_of_pos hrB_pos, abs_of_pos hc2048_pos]
        let P : ℝ := r_B * |w''.2|
        have hP_nn : 0 ≤ P := mul_nonneg (le_of_lt hrB_pos) (abs_nonneg _)
        have hP_le : P ≤ (5 / 4096 : ℝ) * (1 / 16) := by
          dsimp [P]
          nlinarith [abs_nonneg w''.2]
        have h2 : (35 / (2048 * Real.pi) : ℝ) < 35 / (2048 * 3) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        change P * (35 / (2048 * Real.pi)) < 1 / (7 * 1024)
        nlinarith
      rcases lt_or_ge φ (Real.pi / 28) with hφ_lt | hφ_ge
      · right
        have hcol := hColB_raw φ ⟨by linarith [hφ_mem.1, hδ₂_pos], le_of_lt hφ_lt⟩ w'' hw''_mem
        have hz_eq : (τ_B (φ, w'')) 2 =
            φ * (35 / (32 * Real.pi)) + r_B * w''.2 * (35 / (2048 * Real.pi)) := by
          rw [hcol]
          simp [crossR3, q4096ToR3, BraidClosure.mkR3]
          field_simp [hpi_ne]
          ring
        have hterm1 : (96 / (7 * 1024) : ℝ) ≤ φ * (35 / (32 * Real.pi)) := by
          have hlo : (3 * Real.pi / 245 : ℝ) ≤ φ := by
            dsimp [δ₂] at hφ_mem
            linarith [hφ_mem.1]
          have hpos : (0 : ℝ) ≤ 35 / (32 * Real.pi) := by positivity
          calc (96 / (7 * 1024) : ℝ)
              = (3 * Real.pi / 245) * (35 / (32 * Real.pi)) := by field_simp [hpi_ne]; ring
            _ ≤ φ * (35 / (32 * Real.pi)) := mul_le_mul_of_nonneg_right hlo hpos
        have hterm2_lo := (abs_lt.mp hterm2_bound).1
        have hz_pos : (12 / 1024 : ℝ) < (τ_B (φ, w'')) 2 := by
          rw [hz_eq]
          linarith
        exact lt_of_lt_of_le hz_pos (le_abs_self _)
      · rcases le_or_gt φ (2 * Real.pi - Real.pi / 28) with hφ_le | hφ_gt
        · left
          intro hx_box
          have hfar := hBvt_far φ ⟨hφ_ge, hφ_le⟩ _ hx_box
          rw [norm_sub_rev] at hfar
          have hclose : ‖τ_B (φ, w'') - B_vt.curve φ‖ < 1 / 4096 :=
            lt_of_lt_of_le (hDist_B φ w'' hw''_mem) (min_le_left _ _)
          linarith
        · right
          let φ' : ℝ := φ - 2 * Real.pi
          have hτ_φ' : τ_B (φ, w'') = τ_B (φ', w'') := by
            have hper := hTube_B.2.1 φ' w''
            have harg : φ' + 2 * Real.pi = φ := by dsimp [φ']; ring
            rw [← hper, harg]
          rw [hτ_φ']
          have hφ'_mem : φ' ∈ Set.Icc (-(Real.pi / 28)) (Real.pi / 28) := by
            dsimp [φ', δ₂] at hφ_mem ⊢
            exact ⟨by linarith, by linarith [hφ_mem.2]⟩
          have hcol := hColB_raw φ' hφ'_mem w'' hw''_mem
          have hz_eq : (τ_B (φ', w'')) 2 =
              φ' * (35 / (32 * Real.pi)) + r_B * w''.2 * (35 / (2048 * Real.pi)) := by
            rw [hcol]
            simp [crossR3, q4096ToR3, BraidClosure.mkR3]
            field_simp [hpi_ne]
            ring
          have hterm1 : φ' * (35 / (32 * Real.pi)) ≤ -(96 / (7 * 1024) : ℝ) := by
            have hhi : φ' ≤ -(3 * Real.pi / 245 : ℝ) := by
              dsimp [φ', δ₂] at hφ_mem ⊢
              linarith [hφ_mem.2]
            have hpos : (0 : ℝ) ≤ 35 / (32 * Real.pi) := by positivity
            calc φ' * (35 / (32 * Real.pi))
                ≤ (-(3 * Real.pi / 245)) * (35 / (32 * Real.pi)) :=
                  mul_le_mul_of_nonneg_right hhi hpos
              _ = -(96 / (7 * 1024) : ℝ) := by field_simp [hpi_ne]; ring
          have hterm2_hi := (abs_lt.mp hterm2_bound).2
          have hz_neg : (τ_B (φ', w'')) 2 < -(12 / 1024 : ℝ) := by
            rw [hz_eq]
            linarith
          exact lt_of_lt_of_le (by linarith : (12 / 1024 : ℝ) < -(τ_B (φ', w'')) 2) (neg_le_abs _)

    exact ⟨hδ₁_pos, hδ₁_lt_pi2, hδ₂_pos, hδ₂_lt_pi2,
      r_G, r_B, τ₁, τ_B, hrG_pos, hrG_le, hrB_pos, hrB_le,
      hTube_1, hTube_B, hDisj_1_B, hDisj_1_tor, hDisj_B_tor,
      hPush_B, hCol1_τ, hCol2_τ, hDisk16_B, hExt_1, hExt_2⟩

  obtain ⟨hδ₁_pos, hδ₁_lt_pi2, hδ₂_pos, hδ₂_lt_pi2,
    r_G, r_B, τ₁, τ_B, hrG_pos, hrG_le, hrB_pos, hrB_le,
    hTube_1, hTube_B, hDisj_1_B, hDisj_1_tor, hDisj_B_tor,
    hPush_B, hCol1_τ, hCol2_τ, hDisk16_B, hExt_1, hExt_2⟩ := h_s3

  have hL1_ge :
      (1 / 4 : ℝ) ≤ inner ℝ (q4096ToR3 (-2470, -896, 0) - BraidClosure.mkR3 gx gy 0)
        (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0) := hSlot.2.2.2.2.1
  have hBox_tor : Disjoint (eqRibbonThickBox gx gy) rbgTorus3 := hSlot.2.2.2.2.2.1

  
  have h_s2 :
      let β_box := eqRibbonBetaBox gx gy ε_s r_G r_B
      let M_G0 := BraidClosure.mkR3 gx gy 0
      let M_B0 := q4096ToR3 (-2470, -896, 0)
      let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
      let u_B := (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)
      let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
      let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
      let δ₂ := (2 * Real.pi / 245 : ℝ)
      ContDiff ℝ (⊤ : ℕ∞) β_box ∧
      Set.InjOn β_box openBandBox3 ∧
      (∀ p ∈ openBandBox3,
        let L := fderiv ℝ β_box p
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
      β_box '' openBandBox3 ⊆ eqRibbonThickBox gx gy ∧
      (∀ p ∈ openBandBox3,
        inner ℝ (β_box p - M_G0) (-n_B0) < inner ℝ (M_B0 - M_G0) (-n_B0) - r_B / 16) ∧
      (∀ p ∈ Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
        |(β_box p) 2| < 12 / 1024) ∧
      (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) =
          M_G0 +
            θ • (((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ))) +
            (r_G * w.1) • (-n_B0) +
            (r_G * w.2) • BraidClosure.mkR3 (-(3 / 5) * ε_s) ((4 / 5) * ε_s) 0) ∧
      (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
        β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2)) =
          M_B0 + (ε_s * θ) • u_B +
            (r_B * (1 / 4 + (1 / 8) * w.1)) • n_B0 +
            (r_B * ((1 / 8) * ε_s * w.2)) • crossR3 u_B n_B0) := by
    clear hBand B_vt G_rot η_out hMiter hSlot hClosed_tor hSimp_rot hValid_rot
      hGrot_eq hDisj_rot hBvt_far hCollar_rot hEta_pos hEta_out hLk_rot
      τ₁ τ_B hTube_1 hTube_B hDisj_1_B hDisj_1_tor hDisj_B_tor hPush_B
      hCol1_τ hCol2_τ hDisk16_B hExt_1 hExt_2 hBox_tor
    dsimp only
    let β_box := eqRibbonBetaBox gx gy ε_s r_G r_B
    let M_G0 := BraidClosure.mkR3 gx gy 0
    let M_B0 := q4096ToR3 (-2470, -896, 0)
    let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
    let f₁ := -n_B0
    let f₂ := BraidClosure.mkR3 (-(3 / 5) * ε_s) ((4 / 5) * ε_s) 0
    let f₃ := BraidClosure.mkR3 0 0 (-ε_s)
    let u_B := (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)
    let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
    let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
    let δ₂ := (2 * Real.pi / 245 : ℝ)
    let L₁_coord := inner ℝ (M_B0 - M_G0) f₁
    let L₂_coord := inner ℝ (M_B0 - M_G0) f₂
    let τ_v : ℝ → ℝ := fun v => symmStep ((v + 9 / 16) / (9 / 8))
    let x₁ : ℝ → ℝ := fun v =>
      (1 - τ_v v) * (8 * r_G * (v + 3 / 4)) + τ_v v * (L₁_coord - r_B / 4 + r_B * (v - 3 / 4))
    let E₁₂ : ℝ → ℝ := fun v => τ_v v / (7 * 1024)
    let E₁₃ : ℝ := 64 / (7 * 1024)
    let E₃₂ : ℝ → ℝ := fun v => (1 - τ_v v) * (8 * r_G) + τ_v v * (35 * r_B / (32 * Real.pi))
    let E₃₃ : ℝ → ℝ := fun v => -τ_v v * (35 * r_B / (2048 * Real.pi))
    let C₂ : ℝ → ℝ → ℝ → ℝ := fun u v s => τ_v v * L₂_coord + bandPhiU u * E₁₂ v + s * E₃₂ v
    let C₃ : ℝ → ℝ → ℝ → ℝ := fun u v s => bandPhiU u * E₁₃ + s * E₃₃ v

    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hnG_pos : (0 : ℝ) < (n_G : ℝ) := by
      have h6 : (6 : ℝ) ≤ (n_G : ℝ) := by exact_mod_cast hLen_rot
      linarith
    have hDiffSymm : Differentiable ℝ symmStep := hSmoothSymm.differentiable (by decide)
    have hDiffPhi : Differentiable ℝ bandPhiU := hPhi_smooth.differentiable (by decide)
    have hPhi_mono : StrictMono bandPhiU :=
      strictMono_of_deriv_pos (fun u => by linarith [hPhi_deriv u])

    have hβ_eq : ∀ p : ℝ × (ℝ × ℝ),
        β_box p = M_G0 + (x₁ p.2.1) • f₁ + (C₂ p.1 p.2.1 p.2.2) • f₂ + (C₃ p.1 p.2.1 p.2.2) • f₃ := by
      intro p
      ext i
      fin_cases i <;>
      · dsimp [β_box, eqRibbonBetaBox, x₁, C₂, C₃, E₁₂, E₁₃, E₃₂, E₃₃, τ_v]
        rcases hEps with rfl | rfl <;>
          simp [M_G0, M_B0, n_B0, f₁, f₂, f₃, L₁_coord, L₂_coord,
            BraidClosure.mkR3, q4096ToR3, crossR3, PiLp.inner_apply, Fin.sum_univ_three] <;>
          field_simp [hpi_ne] <;>
          ring

    have hSmooth_τv : ContDiff ℝ (⊤ : ℕ∞) τ_v :=
      hSmoothSymm.comp ((contDiff_id.add contDiff_const).div_const (9 / 8))
    have hSmooth_x1 : ContDiff ℝ (⊤ : ℕ∞) x₁ :=
      ((contDiff_const.sub hSmooth_τv).mul
        (contDiff_const.mul (contDiff_id.add contDiff_const))).add
        (hSmooth_τv.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    have hDiff_x1 : Differentiable ℝ x₁ := hSmooth_x1.differentiable (by decide)
    have hSmooth_E12 : ContDiff ℝ (⊤ : ℕ∞) E₁₂ := hSmooth_τv.div_const (7 * 1024)
    have hSmooth_E32 : ContDiff ℝ (⊤ : ℕ∞) E₃₂ :=
      ((contDiff_const.sub hSmooth_τv).mul contDiff_const).add (hSmooth_τv.mul contDiff_const)
    have hSmooth_E33 : ContDiff ℝ (⊤ : ℕ∞) E₃₃ := hSmooth_τv.neg.mul contDiff_const

    have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β_box := by
      have hfn : β_box = fun p : ℝ × (ℝ × ℝ) =>
          M_G0 + (x₁ p.2.1) • f₁ + (C₂ p.1 p.2.1 p.2.2) • f₂ + (C₃ p.1 p.2.1 p.2.2) • f₃ := by
        funext p
        exact hβ_eq p
      rw [hfn]
      have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.1) := contDiff_fst
      have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.1) := contDiff_fst.comp contDiff_snd
      have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.2) := contDiff_snd.comp contDiff_snd
      have hx1p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => x₁ p.2.1) := hSmooth_x1.comp hv
      have hC2p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => C₂ p.1 p.2.1 p.2.2) :=
        (((hSmooth_τv.comp hv).mul contDiff_const).add
          ((hPhi_smooth.comp hu).mul (hSmooth_E12.comp hv))).add
          (hs.mul (hSmooth_E32.comp hv))
      have hC3p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => C₃ p.1 p.2.1 p.2.2) :=
        ((hPhi_smooth.comp hu).mul contDiff_const).add (hs.mul (hSmooth_E33.comp hv))
      exact ((contDiff_const.add (hx1p.smul contDiff_const)).add (hC2p.smul contDiff_const)).add
        (hC3p.smul contDiff_const)

    have hx1_deriv_pos : ∀ v : ℝ, 0 < deriv x₁ v := by
      intro v
      rcases lt_trichotomy v (-9 / 16 : ℝ) with hv_lt | hv_eq_or_gt
      · let gL : ℝ → ℝ := fun y => (8 * r_G) * (y + 3 / 4)
        have hEqOn : Set.EqOn x₁ gL (Set.Iio (-9 / 16 : ℝ)) := by
          intro y hy
          have hy' : y < -9 / 16 := hy
          dsimp [x₁, gL, τ_v]
          rw [hSymm_zero ((y + 9 / 16) / (9 / 8)) (by linarith)]
          ring
        have hEv : x₁ =ᶠ[nhds v] gL :=
          Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hv_lt) hEqOn
        rw [hEv.deriv_eq]
        have hdgL : HasDerivAt gL ((8 * r_G) * 1) v :=
          ((hasDerivAt_id' v).add_const (3 / 4 : ℝ)).const_mul (8 * r_G)
        rw [hdgL.deriv]
        linarith
      · rcases lt_or_ge (9 / 16 : ℝ) v with hv_gt | hv_le
        · let gR : ℝ → ℝ := fun y => (L₁_coord - r_B / 4) + r_B * (y - 3 / 4)
          have hEqOn : Set.EqOn x₁ gR (Set.Ioi (9 / 16 : ℝ)) := by
            intro y hy
            have hy' : (9 / 16 : ℝ) < y := hy
            dsimp [x₁, gR, τ_v]
            rw [hSymm_one ((y + 9 / 16) / (9 / 8)) (by linarith)]
            ring
          have hEv : x₁ =ᶠ[nhds v] gR :=
            Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hv_gt) hEqOn
          rw [hEv.deriv_eq]
          have hdgR : HasDerivAt gR (r_B * 1) v :=
            (((hasDerivAt_id' v).sub_const (3 / 4 : ℝ)).const_mul r_B).const_add (L₁_coord - r_B / 4)
          rw [hdgR.deriv]
          linarith
        · have hv_ge : -9 / 16 ≤ v := by
            rcases hv_eq_or_gt with rfl | hgt
            · exact le_rfl
            · exact le_of_lt hgt
          have hd_arg : HasDerivAt (fun y : ℝ => (y + 9 / 16) / (9 / 8)) ((8 / 9 : ℝ) * 1) v := by
            have hfn : (fun y : ℝ => (y + 9 / 16) / (9 / 8)) =
                (fun y : ℝ => (8 / 9 : ℝ) * y + 1 / 2) := by
              funext y
              ring
            rw [hfn]
            exact ((hasDerivAt_id' v).const_mul (8 / 9 : ℝ)).add_const (1 / 2 : ℝ)
          have hd_τ : HasDerivAt τ_v (deriv symmStep ((v + 9 / 16) / (9 / 8)) * ((8 / 9 : ℝ) * 1)) v := by
            change HasDerivAt (symmStep ∘ fun y : ℝ => (y + 9 / 16) / (9 / 8)) _ v
            exact HasDerivAt.comp v (hDiffSymm ((v + 9 / 16) / (9 / 8))).hasDerivAt hd_arg
          have hfn_x1 : x₁ = fun y =>
              (8 * r_G) * (y + 3 / 4) +
                τ_v y * (((L₁_coord - r_B / 4) + r_B * (y - 3 / 4)) - (8 * r_G) * (y + 3 / 4)) := by
            funext y
            dsimp [x₁]
            ring
          have hd_L : HasDerivAt (fun y : ℝ => (8 * r_G) * (y + 3 / 4)) ((8 * r_G) * 1) v :=
            ((hasDerivAt_id' v).add_const (3 / 4 : ℝ)).const_mul (8 * r_G)
          have hd_R : HasDerivAt (fun y : ℝ => (L₁_coord - r_B / 4) + r_B * (y - 3 / 4))
              (r_B * 1) v :=
            (((hasDerivAt_id' v).sub_const (3 / 4 : ℝ)).const_mul r_B).const_add (L₁_coord - r_B / 4)
          have hd_diff : HasDerivAt
              (fun y : ℝ => ((L₁_coord - r_B / 4) + r_B * (y - 3 / 4)) - (8 * r_G) * (y + 3 / 4))
              (r_B * 1 - (8 * r_G) * 1) v :=
            hd_R.sub hd_L
          have hd_tot : HasDerivAt x₁
              ((8 * r_G) * 1 +
                ((deriv symmStep ((v + 9 / 16) / (9 / 8)) * ((8 / 9 : ℝ) * 1)) *
                  (((L₁_coord - r_B / 4) + r_B * (v - 3 / 4)) - (8 * r_G) * (v + 3 / 4)) +
                τ_v v * (r_B * 1 - (8 * r_G) * 1))) v := by
            rw [hfn_x1]
            exact hd_L.add (hd_τ.mul hd_diff)
          rw [hd_tot.deriv]
          have hds := hDerivSymm_nonneg ((v + 9 / 16) / (9 / 8))
          obtain ⟨hτ0, hτ1⟩ := hSymm_bounds ((v + 9 / 16) / (9 / 8))
          have hτ0' : 0 ≤ τ_v v := hτ0
          have hτ1' : τ_v v ≤ 1 := hτ1
          have hgap : 0 < ((L₁_coord - r_B / 4) + r_B * (v - 3 / 4)) - (8 * r_G) * (v + 3 / 4) := by
            dsimp [L₁_coord, f₁, n_B0, M_B0, M_G0]
            nlinarith
          have hbase : 0 < (1 - τ_v v) * (8 * r_G) + τ_v v * r_B := by
            rcases eq_or_lt_of_le hτ0' with h0 | hpos
            · rw [← h0]
              linarith
            · nlinarith
          nlinarith

    have hx1_mono : StrictMono x₁ := strictMono_of_deriv_pos hx1_deriv_pos

    have hD2_pos : ∀ v : ℝ, 0 < E₁₃ * E₃₂ v - E₁₂ v * E₃₃ v := by
      intro v
      obtain ⟨hτ0, hτ1⟩ := hSymm_bounds ((v + 9 / 16) / (9 / 8))
      have hτ0' : 0 ≤ τ_v v := hτ0
      have hτ1' : τ_v v ≤ 1 := hτ1
      have hE32_pos : 0 < E₃₂ v := by
        dsimp [E₃₂]
        have hrb_term : 0 < 35 * r_B / (32 * Real.pi) := by positivity
        rcases eq_or_lt_of_le hτ0' with h0 | hpos
        · rw [← h0]
          linarith
        · nlinarith
      have hprod_nonpos : E₁₂ v * E₃₃ v ≤ 0 := by
        dsimp [E₁₂, E₃₃]
        have h1 : 0 ≤ τ_v v / (7 * 1024) := by positivity
        have h2 : -τ_v v * (35 * r_B / (2048 * Real.pi)) ≤ 0 := by
          have hp : 0 ≤ 35 * r_B / (2048 * Real.pi) := by positivity
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      have hE13_pos : 0 < E₁₃ := by dsimp [E₁₃]; norm_num
      nlinarith

    have hCoord_proj : ∀ (a b c : ℝ),
        inner ℝ (a • f₁ + b • f₂ + c • f₃) f₁ = a ∧
        inner ℝ (a • f₁ + b • f₂ + c • f₃) f₂ = b ∧
        inner ℝ (a • f₁ + b • f₂ + c • f₃) f₃ = c := by
      intro a b c
      refine ⟨?_, ?_, ?_⟩ <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_three]
        rcases hEps with rfl | rfl <;>
          simp [f₁, n_B0, f₂, f₃, BraidClosure.mkR3] <;>
          ring

    have hβ_coords : ∀ p : ℝ × (ℝ × ℝ),
        inner ℝ (β_box p - M_G0) f₁ = x₁ p.2.1 ∧
        inner ℝ (β_box p - M_G0) f₂ = C₂ p.1 p.2.1 p.2.2 ∧
        inner ℝ (β_box p - M_G0) f₃ = C₃ p.1 p.2.1 p.2.2 := by
      intro p
      have hsub : β_box p - M_G0 =
          (x₁ p.2.1) • f₁ + (C₂ p.1 p.2.1 p.2.2) • f₂ + (C₃ p.1 p.2.1 p.2.2) • f₃ := by
        rw [hβ_eq p]
        abel
      rw [hsub]
      exact hCoord_proj _ _ _

    have hβ_inj : Set.InjOn β_box openBandBox3 := by
      rintro ⟨ua, va, sa⟩ _ ⟨ub, vb, sb⟩ _ hab
      have h1a := (hβ_coords (ua, (va, sa))).1
      have h1b := (hβ_coords (ub, (vb, sb))).1
      have hv_eq : va = vb := hx1_mono.injective (by rw [← h1a, ← h1b, hab])
      subst hv_eq
      have h2 : C₂ ua va sa = C₂ ub va sb := by
        rw [← (hβ_coords (ua, (va, sa))).2.1, ← (hβ_coords (ub, (va, sb))).2.1, hab]
      have h3 : C₃ ua va sa = C₃ ub va sb := by
        rw [← (hβ_coords (ua, (va, sa))).2.2, ← (hβ_coords (ub, (va, sb))).2.2, hab]
      dsimp [C₂, C₃] at h2 h3
      have hD2 := hD2_pos va
      have hds_zero : (sa - sb) * (E₁₃ * E₃₂ va - E₁₂ va * E₃₃ va) = 0 := by
        calc (sa - sb) * (E₁₃ * E₃₂ va - E₁₂ va * E₃₃ va)
            = E₁₃ * ((τ_v va * L₂_coord + bandPhiU ua * E₁₂ va + sa * E₃₂ va) -
                (τ_v va * L₂_coord + bandPhiU ub * E₁₂ va + sb * E₃₂ va)) -
              E₁₂ va * ((bandPhiU ua * E₁₃ + sa * E₃₃ va) -
                (bandPhiU ub * E₁₃ + sb * E₃₃ va)) := by ring
          _ = 0 := by rw [h2, h3]; ring
      have hsa_eq : sa = sb := by nlinarith
      have hdphi_zero : (bandPhiU ua - bandPhiU ub) * (E₁₃ * E₃₂ va - E₁₂ va * E₃₃ va) = 0 := by
        calc (bandPhiU ua - bandPhiU ub) * (E₁₃ * E₃₂ va - E₁₂ va * E₃₃ va)
            = E₃₂ va * ((bandPhiU ua * E₁₃ + sa * E₃₃ va) -
                (bandPhiU ub * E₁₃ + sb * E₃₃ va)) -
              E₃₃ va * ((τ_v va * L₂_coord + bandPhiU ua * E₁₂ va + sa * E₃₂ va) -
                (τ_v va * L₂_coord + bandPhiU ub * E₁₂ va + sb * E₃₂ va)) := by ring
          _ = 0 := by rw [h2, h3]; ring
      have hphi_eq : bandPhiU ua = bandPhiU ub := by nlinarith
      have hua_eq : ua = ub := hPhi_mono.injective hphi_eq
      rw [hua_eq, hsa_eq]

    have hβ_det : ∀ p ∈ openBandBox3,
        let L := fderiv ℝ β_box p
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
      rintro ⟨u, v, s⟩ _
      dsimp only
      let L := fderiv ℝ β_box (u, (v, s))
      have hFDeriv : HasFDerivAt β_box L (u, (v, s)) :=
        ((hβ_smooth.differentiable (by decide)).differentiableAt).hasFDerivAt
      let γ_u : ℝ → ℝ × (ℝ × ℝ) := fun t => (t, (v, s))
      have hd_γu : HasDerivAt γ_u (1, (0, 0)) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u (v, s))
      have hd_comp_u : HasDerivAt (β_box ∘ γ_u) (L (1, (0, 0))) u :=
        hFDeriv.comp_hasDerivAt u hd_γu
      have hfn_u : β_box ∘ γ_u = fun t =>
          (M_G0 + (x₁ v) • f₁ + (τ_v v * L₂_coord + s * E₃₂ v) • f₂ + (s * E₃₃ v) • f₃) +
            (bandPhiU t) • (E₁₂ v • f₂ + E₁₃ • f₃) := by
        funext t
        change β_box (t, (v, s)) = _
        rw [hβ_eq (t, (v, s))]
        dsimp [C₂, C₃]
        ext i
        simp
        ring
      have hd_rhs_u : HasDerivAt (β_box ∘ γ_u)
          ((deriv bandPhiU u) • (E₁₂ v • f₂ + E₁₃ • f₃)) u := by
        rw [hfn_u]
        exact ((hDiffPhi u).hasDerivAt.smul_const (E₁₂ v • f₂ + E₁₃ • f₃)).const_add _
      have hLu : L (1, (0, 0)) = (deriv bandPhiU u) • (E₁₂ v • f₂ + E₁₃ • f₃) :=
        hd_comp_u.unique hd_rhs_u
      let γ_s : ℝ → ℝ × (ℝ × ℝ) := fun t => (u, (v, t))
      have hd_γs : HasDerivAt γ_s (0, (0, 1)) s :=
        (hasDerivAt_const s u).prodMk ((hasDerivAt_const s v).prodMk (hasDerivAt_id s))
      have hd_comp_s : HasDerivAt (β_box ∘ γ_s) (L (0, (0, 1))) s :=
        hFDeriv.comp_hasDerivAt s hd_γs
      have hfn_s : β_box ∘ γ_s = fun t =>
          (M_G0 + (x₁ v) • f₁ + (τ_v v * L₂_coord + bandPhiU u * E₁₂ v) • f₂ +
            (bandPhiU u * E₁₃) • f₃) + t • (E₃₂ v • f₂ + E₃₃ v • f₃) := by
        funext t
        change β_box (u, (v, t)) = _
        rw [hβ_eq (u, (v, t))]
        dsimp [C₂, C₃]
        ext i
        simp
        ring
      have hd_rhs_s : HasDerivAt (β_box ∘ γ_s) ((1 : ℝ) • (E₃₂ v • f₂ + E₃₃ v • f₃)) s := by
        rw [hfn_s]
        exact ((hasDerivAt_id s).smul_const (E₃₂ v • f₂ + E₃₃ v • f₃)).const_add _
      have hLs : L (0, (0, 1)) = E₃₂ v • f₂ + E₃₃ v • f₃ := by
        rw [hd_comp_s.unique hd_rhs_s, one_smul]
      let γ_v : ℝ → ℝ × (ℝ × ℝ) := fun t => (u, (t, s))
      have hd_γv : HasDerivAt γ_v (0, (1, 0)) v :=
        (hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v s))
      have hd_comp_v : HasDerivAt (β_box ∘ γ_v) (L (0, (1, 0))) v :=
        hFDeriv.comp_hasDerivAt v hd_γv
      let g_C2 : ℝ → ℝ := fun t => C₂ u t s
      let g_C3 : ℝ → ℝ := fun t => C₃ u t s
      have hSmooth_gC2 : ContDiff ℝ (⊤ : ℕ∞) g_C2 :=
        ((hSmooth_τv.mul contDiff_const).add (contDiff_const.mul hSmooth_E12)).add
          (contDiff_const.mul hSmooth_E32)
      have hSmooth_gC3 : ContDiff ℝ (⊤ : ℕ∞) g_C3 :=
        contDiff_const.add (contDiff_const.mul hSmooth_E33)
      have hfn_v : β_box ∘ γ_v = fun t =>
          M_G0 + (x₁ t) • f₁ + (g_C2 t) • f₂ + (g_C3 t) • f₃ := by
        funext t
        exact hβ_eq (u, (t, s))
      have hd_rhs_v : HasDerivAt (β_box ∘ γ_v)
          ((deriv x₁ v) • f₁ + (deriv g_C2 v) • f₂ + (deriv g_C3 v) • f₃) v := by
        rw [hfn_v]
        have hd1 := ((hDiff_x1 v).hasDerivAt.smul_const f₁).const_add M_G0
        have hd2 := (hSmooth_gC2.differentiable (by decide) v).hasDerivAt.smul_const f₂
        have hd3 := (hSmooth_gC3.differentiable (by decide) v).hasDerivAt.smul_const f₃
        exact (hd1.add hd2).add hd3
      have hLv : L (0, (1, 0)) =
          (deriv x₁ v) • f₁ + (deriv g_C2 v) • f₂ + (deriv g_C3 v) • f₃ :=
        hd_comp_v.unique hd_rhs_v
      have hdet_eq : det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) =
          (deriv x₁ v) * (deriv bandPhiU u) * (E₁₃ * E₃₂ v - E₁₂ v * E₃₃ v) := by
        rw [hLu, hLv, hLs]
        rcases hEps with rfl | rfl <;>
          simp [det3Vec, f₁, n_B0, f₂, f₃, BraidClosure.mkR3] <;>
          ring
      rw [hdet_eq]
      have hdu : 0 < deriv bandPhiU u := by linarith [hPhi_deriv u]
      exact mul_pos (mul_pos (hx1_deriv_pos v) hdu) (hD2_pos v)

    have hM_B0_decomp : M_B0 = M_G0 + L₁_coord • f₁ + L₂_coord • f₂ := by
      ext i
      fin_cases i <;>
        rcases hEps with rfl | rfl <;>
        simp [M_G0, M_B0, L₁_coord, L₂_coord, f₁, n_B0, f₂,
          BraidClosure.mkR3, q4096ToR3, PiLp.inner_apply, Fin.sum_univ_three] <;>
        ring

    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hc_e13_pos : (0 : ℝ) < 64 / (7 * 1024) := by norm_num
    have hc_e33_pos : (0 : ℝ) < 35 * r_B / (2048 * Real.pi) := by positivity
    have he33_bound : 35 * r_B / (2048 * Real.pi) < 1 / (14 * 1024) := by
      have h1 : (35 * r_B / (2048 * Real.pi) : ℝ) < 35 * r_B / (2048 * 3) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      nlinarith

    have hβ_sub_box : β_box '' openBandBox3 ⊆ eqRibbonThickBox gx gy := by
      rintro _ ⟨⟨u, v, s⟩, ⟨hu, hv, hs⟩, rfl⟩
      have hv_lo : -15 / 16 < v := hv.1
      have hv_hi : v < 15 / 16 := hv.2
      have hphi_lt : |bandPhiU u| < 211 / 128 := hPhi_bound u hu
      obtain ⟨hτ0, hτ1⟩ := hSymm_bounds ((v + 9 / 16) / (9 / 8))
      have hτ0' : 0 ≤ τ_v v := hτ0
      have hτ1' : τ_v v ≤ 1 := hτ1
      have hs_abs : |s| < 1 := abs_lt.mpr hs
      constructor
      · have hz_eq : |(β_box (u, (v, s))) 2| = |C₃ u v s| := by
          rw [hβ_eq (u, (v, s))]
          rcases hEps with rfl | rfl <;>
            simp [M_G0, f₁, n_B0, f₂, f₃, BraidClosure.mkR3, abs_neg]
        rw [hz_eq]
        dsimp [C₃, E₁₃, E₃₃]
        have htri : |bandPhiU u * (64 / (7 * 1024)) + s * (-τ_v v * (35 * r_B / (2048 * Real.pi)))| ≤
            |bandPhiU u| * (64 / (7 * 1024)) + |s| * (τ_v v * (35 * r_B / (2048 * Real.pi))) := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hc_e13_pos]
          · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ0', abs_of_pos hc_e33_pos]
        have hτ_le : τ_v v * (35 * r_B / (2048 * Real.pi)) ≤ 1 / (14 * 1024) := by nlinarith
        have hprod : |s| * (τ_v v * (35 * r_B / (2048 * Real.pi))) ≤ 1 / (14 * 1024) := by
          nlinarith [abs_nonneg s]
        linarith
      · let p_seg : R3 := (1 - τ_v v) • M_G0 + (τ_v v) • M_B0
        have hp_mem : p_seg ∈ segment ℝ M_G0 M_B0 := by
          rw [segment_eq_image]
          exact ⟨τ_v v, ⟨hτ0', hτ1'⟩, rfl⟩
        refine ⟨p_seg, hp_mem, ?_⟩
        let d₁ : ℝ := x₁ v - τ_v v * L₁_coord
        let d₂ : ℝ := bandPhiU u * E₁₂ v + s * E₃₂ v
        have hxy_eq : ((β_box (u, (v, s))) 0 - p_seg 0) ^ 2 +
            ((β_box (u, (v, s))) 1 - p_seg 1) ^ 2 = d₁ ^ 2 + d₂ ^ 2 := by
          rw [hβ_eq (u, (v, s))]
          dsimp [p_seg, d₁, d₂, C₂]
          rw [hM_B0_decomp]
          rcases hEps with rfl | rfl <;>
            simp [M_G0, f₁, n_B0, f₂, f₃, BraidClosure.mkR3] <;>
            ring
        rw [hxy_eq]
        have hd1_abs : |d₁| < 3 / 1024 := by
          let A_G : ℝ := 8 * r_G * (v + 3 / 4)
          let A_B : ℝ := r_B * (v - 1)
          have hd1_form : d₁ = (1 - τ_v v) * A_G + τ_v v * A_B := by
            dsimp [d₁, x₁, A_G, A_B]
            ring
          rw [hd1_form]
          have hAG_lo : -(2 * r_G) ≤ A_G := by dsimp [A_G]; nlinarith
          have hAG_hi : A_G ≤ 14 * r_G := by dsimp [A_G]; nlinarith
          have hAB_lo : -(2 * r_B) ≤ A_B := by dsimp [A_B]; nlinarith
          have hAB_hi : A_B ≤ 0 := by dsimp [A_B]; nlinarith
          have ht1_lo : -(2 * r_G) ≤ (1 - τ_v v) * A_G := by nlinarith
          have ht1_hi : (1 - τ_v v) * A_G ≤ 14 * r_G := by nlinarith
          have ht2_lo : -(2 * r_B) ≤ τ_v v * A_B := by nlinarith
          have ht2_hi : τ_v v * A_B ≤ 0 := by nlinarith
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hd2_abs : |d₂| < 2 / 1024 := by
          dsimp [d₂, E₁₂, E₃₂]
          have hc_7168 : (0 : ℝ) ≤ τ_v v / (7 * 1024) := by positivity
          have hτ_div : τ_v v / (7 * 1024) ≤ 1 / (7 * 1024) := by linarith
          have hE12_le : |bandPhiU u * (τ_v v / (7 * 1024))| < 1 / (4 * 1024) := by
            rw [abs_mul, abs_of_nonneg hc_7168]
            nlinarith [abs_nonneg (bandPhiU u)]
          have hrb32 : 35 * r_B / (32 * Real.pi) < 35 * r_B / (32 * 3) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          let B_32 : ℝ := (1 - τ_v v) * (8 * r_G) + τ_v v * (35 * r_B / (32 * Real.pi))
          have hB32_le : B_32 < 1 / 1024 := by dsimp [B_32]; nlinarith
          have hB32_nn : 0 ≤ B_32 := by
            dsimp [B_32]
            have hp : 0 ≤ 35 * r_B / (32 * Real.pi) := by positivity
            nlinarith
          have hsE32 : |s * B_32| < 1 / 1024 := by
            rw [abs_mul, abs_of_nonneg hB32_nn]
            nlinarith [abs_nonneg s]
          have hsum := abs_add_le (bandPhiU u * (τ_v v / (7 * 1024))) (s * B_32)
          dsimp [B_32] at hsE32 hsum
          linarith
        obtain ⟨hd1_lo, hd1_hi⟩ := abs_lt.mp hd1_abs
        obtain ⟨hd2_lo, hd2_hi⟩ := abs_lt.mp hd2_abs
        nlinarith

    have hβ_x1_lt : ∀ p ∈ openBandBox3,
        inner ℝ (β_box p - M_G0) f₁ < L₁_coord - r_B / 16 := by
      rintro ⟨u, v, s⟩ ⟨_, hv, _⟩
      rw [(hβ_coords (u, (v, s))).1]
      have hx1_end : x₁ (15 / 16 : ℝ) = L₁_coord - r_B / 16 := by
        dsimp [x₁, τ_v]
        rw [hSymm_one ((15 / 16 + 9 / 16) / (9 / 8)) (by norm_num)]
        ring
      rw [← hx1_end]
      exact hx1_mono hv.2

    have hβ_core_z : ∀ p ∈ Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
        |(β_box p) 2| < 12 / 1024 := by
      rintro ⟨u, v, s⟩ ⟨hu, _, hs⟩
      have hphi_eq : bandPhiU u = u := hPhi_id u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨hτ0, hτ1⟩ := hSymm_bounds ((v + 9 / 16) / (9 / 8))
      have hτ0' : 0 ≤ τ_v v := hτ0
      have hτ1' : τ_v v ≤ 1 := hτ1
      have hu_abs : |u| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have hz_eq : |(β_box (u, (v, s))) 2| = |C₃ u v s| := by
        rw [hβ_eq (u, (v, s))]
        rcases hEps with rfl | rfl <;>
          simp [M_G0, f₁, n_B0, f₂, f₃, BraidClosure.mkR3, abs_neg]
      rw [hz_eq]
      dsimp [C₃, E₁₃, E₃₃]
      rw [hphi_eq]
      have htri : |u * (64 / (7 * 1024)) + s * (-τ_v v * (35 * r_B / (2048 * Real.pi)))| ≤
          |u| * (64 / (7 * 1024)) + |s| * (τ_v v * (35 * r_B / (2048 * Real.pi))) := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hc_e13_pos]
        · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ0', abs_of_pos hc_e33_pos]
      have hτ_le : τ_v v * (35 * r_B / (2048 * Real.pi)) ≤ 1 / (14 * 1024) := by nlinarith
      have hprod : |s| * (τ_v v * (35 * r_B / (2048 * Real.pi))) ≤ 1 / (28 * 1024) := by
        nlinarith [abs_nonneg s]
      linarith

    have hβ_col1 : ∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
        β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) =
          M_G0 +
            θ • (((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ))) +
            (r_G * w.1) • f₁ + (r_G * w.2) • f₂ := by
      intro θ hθ w hw
      have hu_mem : θ / δ₁ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
        constructor
        · rw [le_div_iff₀ hδ₁_pos]
          linarith [hθ.1]
        · rw [div_le_iff₀ hδ₁_pos]
          linarith [hθ.2]
      have hphi_u : bandPhiU (θ / δ₁) = θ / δ₁ := hPhi_id _ hu_mem
      have hw1_lt : w.1 < 1 := by
        have hw0 : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
        nlinarith
      have hτ_zero : symmStep (((-3 / 4 + (1 / 8) * w.1) + 9 / 16) / (9 / 8)) = 0 :=
        hSymm_zero _ (by linarith)
      dsimp [β_box, eqRibbonBetaBox]
      rw [hphi_u, hτ_zero]
      have hnG_ne : (n_G : ℝ) ≠ 0 := ne_of_gt hnG_pos
      ext i
      fin_cases i <;>
        simp [M_G0, f₁, n_B0, f₂, δ₁, BraidClosure.mkR3] <;>
        field_simp [hpi_ne, hnG_ne] <;>
        ring

    have hβ_col2 : ∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
        β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2)) =
          M_B0 + (ε_s * θ) • u_B +
            (r_B * (1 / 4 + (1 / 8) * w.1)) • n_B0 +
            (r_B * ((1 / 8) * ε_s * w.2)) • crossR3 u_B n_B0 := by
      intro θ hθ w hw
      have hu_mem : -θ / δ₂ ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
        dsimp [δ₂] at hθ ⊢
        constructor
        · rw [le_div_iff₀ hδ₂_pos]
          linarith [hθ.2]
        · rw [div_le_iff₀ hδ₂_pos]
          linarith [hθ.1]
      have hphi_u : bandPhiU (-θ / δ₂) = -θ / δ₂ := hPhi_id _ hu_mem
      have hw1_lt : w.1 < 1 := by
        have hw0 : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
        nlinarith
      have hτ_one : symmStep (((3 / 4 - (1 / 8) * w.1) + 9 / 16) / (9 / 8)) = 1 :=
        hSymm_one _ (by linarith)
      dsimp [β_box, eqRibbonBetaBox]
      rw [hphi_u, hτ_one]
      have hδ₂_ne : δ₂ ≠ 0 := ne_of_gt hδ₂_pos
      have hspine_eq :
          BraidClosure.mkR3 gx gy 0 +
            ((1 - 1) * (8 * r_G * (3 / 4 - 1 / 8 * w.1 + 3 / 4)) +
              1 * (L₁_coord - r_B / 4 + r_B * (3 / 4 - 1 / 8 * w.1 - 3 / 4))) • f₁ +
            (1 * L₂_coord) • f₂ =
            M_B0 + (r_B * (1 / 4 + 1 / 8 * w.1)) • n_B0 := by
        rw [hM_B0_decomp]
        ext i
        simp [f₁]
        ring
      change BraidClosure.mkR3 gx gy 0 +
            ((1 - 1) * (8 * r_G * (3 / 4 - 1 / 8 * w.1 + 3 / 4)) +
              1 * (L₁_coord - r_B / 4 + r_B * (3 / 4 - 1 / 8 * w.1 - 3 / 4))) • f₁ +
            (1 * L₂_coord) • f₂ +
          (-θ / δ₂) • ((1 - 1) • (64 / (7 * 1024) : ℝ) • f₃ + 1 • (-ε_s * δ₂) • u_B) +
          (1 / 8 * w.2) • ((1 - 1) • (8 * r_G) • f₂ + 1 • (ε_s * r_B) • crossR3 u_B n_B0) =
        M_B0 + (ε_s * θ) • u_B + (r_B * (1 / 4 + 1 / 8 * w.1)) • n_B0 +
          (r_B * (1 / 8 * ε_s * w.2)) • crossR3 u_B n_B0
      rw [hspine_eq]
      ext i
      simp
      field_simp [hδ₂_ne]
      ring

    exact ⟨hβ_smooth, hβ_inj, hβ_det, hβ_sub_box, hβ_x1_lt, hβ_core_z, hβ_col1, hβ_col2⟩

  obtain ⟨hβ_smooth, hβ_inj, hβ_det, hβ_sub_box, hβ_x1_lt, hβ_core_z, hβ_col1, hβ_col2⟩ := h_s2

  
  let β_box := eqRibbonBetaBox gx gy ε_s r_G r_B
  let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
  let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
  let δ₂ := (2 * Real.pi / 245 : ℝ)

  have hDisj_β_tor : Disjoint (β_box '' openBandBox3) rbgTorus3 :=
    Disjoint.mono_left hβ_sub_box hBox_tor

  have hDisj_β_B16 : Disjoint (β_box '' openBandBox3)
      (τ_B '' Set.prod Set.univ (openDisk2 (1 / 16))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hy_B16
    have hy_box : β_box p ∈ eqRibbonThickBox gx gy := hβ_sub_box ⟨p, hp, rfl⟩
    have hge := hDisk16_B (β_box p) hy_B16 hy_box
    have hlt := hβ_x1_lt p hp
    linarith

  have hCol1 : ∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
      τ₁ (θ, w) = β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) := by
    intro θ hθ w hw
    exact (hCol1_τ θ hθ w hw).trans (hβ_col1 θ hθ w hw).symm

  have hCol2 : ∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
      τ_B (ε_s * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε_s * w.2)) =
        β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2)) := by
    intro θ hθ w hw
    exact (hCol2_τ θ hθ w hw).trans (hβ_col2 θ hθ w hw).symm

  have hCore_sub_open :
      Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
        (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ⊆
        openBandBox3 := by
    rintro ⟨u, v, s⟩ ⟨hu, hv, hs⟩
    exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
      ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

  have hNonRe1 : ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁),
      ∀ w ∈ openDisk2 1,
        τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rintro θ hθ w hw ⟨p, hp, hp_eq⟩
    have hx_box : β_box p ∈ eqRibbonThickBox gx gy :=
      hβ_sub_box ⟨p, hCore_sub_open hp, rfl⟩
    have hx_z : |(β_box p) 2| < 12 / 1024 := hβ_core_z p hp
    rcases hExt_1 θ hθ w hw with h_out | h_zgt
    · exact h_out (hp_eq ▸ hx_box)
    · rw [← hp_eq] at h_zgt
      linarith

  have hNonRe2 : ∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂),
      ∀ w ∈ openDisk2 1,
        τ_B (ε_s * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε_s * w.2)) ∉
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rintro θ hθ w hw ⟨p, hp, hp_eq⟩
    have hx_box : β_box p ∈ eqRibbonThickBox gx gy :=
      hβ_sub_box ⟨p, hCore_sub_open hp, rfl⟩
    have hx_z : |(β_box p) 2| < 12 / 1024 := hβ_core_z p hp
    rcases hExt_2 θ hθ w hw with h_out | h_zgt
    · exact h_out (hp_eq ▸ hx_box)
    · rw [← hp_eq] at h_zgt
      linarith

  have hLk_rot_cast : gaussLinking G_rot.curve B_vt.curve = ((0 : ℤ) : ℝ) := by
    simpa using hLk_rot

  obtain ⟨K_sum, hBandSum_raw, ⟨τ_sum, σ₁, σ₂, γ₁, γ₂, hWit_raw⟩, hLk_sum_raw, _⟩ :=
    hBand.1 G_rot B_vt 0 0 0 ε_s rbgTorus3 τ₁ τ_B β_box δ₁ δ₂
      hEps hClosed_tor hTube_1 hTube_B hLk_rot_cast
      hβ_smooth hβ_inj hβ_det
      hδ₁_pos hδ₁_lt_pi2 hδ₂_pos hδ₂_lt_pi2
      hDisj_1_B hDisj_1_tor hDisj_B_tor hDisj_β_tor hDisj_β_B16
      hCol1 hNonRe1 hCol2 hNonRe2

  have hBandSum : IsFramedBandSum G_rot 0 B_vt 0 K_sum 0 rbgTorus3 := by
    simpa using hBandSum_raw
  have hWit : IsRBGBandSumWitness G_rot 0 B_vt 0 K_sum 0 rbgTorus3
      τ₁ τ_B τ_sum ε_s β_box
      δ₁ δ₂ (Real.pi / 2) Real.pi (3 * Real.pi / 2) σ₁ σ₂ γ₁ γ₂ := by
    simpa using hWit_raw
  have hLk_sum : gaussLinking K_sum.curve B_vt.curve = 0 := by
    simpa using hLk_sum_raw

  exact ⟨r_G, r_B, τ₁, τ_B, τ_sum, K_sum, σ₁, σ₂, γ₁, γ₂,
    hrG_pos, hrG_le, hrB_pos, hrB_le, hPush_B, hBandSum, hLk_sum, hWit⟩


theorem uturn78_half_angle_radial_engine : let ε₀ : ℝ := 1 / 65536
    ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit ∧
    (∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w) ∧
    (∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w) ∧
    (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
    (∀ w : ℝ, |w| ≤ 1 → |w| ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1) ∧
    (∀ x y : ℝ, 0 < Real.sqrt (x ^ 2 + y ^ 2) + x →
      let r := Real.sqrt (x ^ 2 + y ^ 2)
      let q := uturnHalfTan x y
      x = r * (1 - q ^ 2) / (1 + q ^ 2) ∧ y = r * (2 * q) / (1 + q ^ 2)) ∧
    (∀ (x y : ℝ → ℝ) (x' y' t : ℝ),
      HasDerivAt x x' t →
      HasDerivAt y y' t →
      0 < Real.sqrt (x t ^ 2 + y t ^ 2) →
      0 < Real.sqrt (x t ^ 2 + y t ^ 2) + x t →
      HasDerivAt (fun τ => uturnHalfTan (x τ) (y τ))
        ((x t * y' - y t * x') /
          (Real.sqrt (x t ^ 2 + y t ^ 2) * (Real.sqrt (x t ^ 2 + y t ^ 2) + x t))) t) ∧
    (∀ (ρ q : ℝ → ℝ) (ρ' q' t : ℝ),
      HasDerivAt ρ ρ' t →
      HasDerivAt q q' t →
      0 < ρ t →
      q' ≠ 0 →
      deriv (fun τ => ρ τ * (1 - q τ ^ 2) / (1 + q τ ^ 2)) t ≠ 0 ∨
        deriv (fun τ => ρ τ * (2 * q τ) / (1 + q τ ^ 2)) t ≠ 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) uturn78U ∧
    ContDiff ℝ (⊤ : ℕ∞) uturn78V ∧
    (∀ s : ℝ, s ≤ 1 - ε₀ →
      uturn78U s = -7 / 8 + (63 / 8) * (s - 1) ∧ uturn78V s = -3 / 4) ∧
    (∀ s : ℝ, 1 + ε₀ ≤ s → s ≤ 2 - ε₀ →
      uturn78U s = -7 / 8 ∧ uturn78V s = -3 / 4 + (3 / 2) * (s - 1)) ∧
    (∀ s : ℝ, 2 + ε₀ ≤ s →
      uturn78U s = -7 / 8 - (63 / 8) * (s - 2) ∧ uturn78V s = 3 / 4) ∧
    (∀ s ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
      uturn78U s ∈ Set.Icc (-3 / 2 : ℝ) (-7 / 8) ∧
      uturn78V s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
    (∀ s ∈ Set.Ioo (62 / 63 : ℝ) (127 / 63),
      0 < uturn78U s + 1 ∧ uturn78U s + 1 ≤ 1 / 8) ∧
    (∀ s ∈ Set.Ioo (1 - ε₀) (2 + ε₀),
      |uturn78U s| ∈ Set.Icc (7 / 8 : ℝ) (7 / 8 + (63 / 8) * ε₀) ∧
      uturn78V s ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) ∧
    (∀ s : ℝ,
      (s ≤ 1 → (63 / 16 : ℝ) ≤ deriv uturn78U s) ∧
      (2 ≤ s → deriv uturn78U s ≤ -(63 / 16 : ℝ)) ∧
      (s ∈ Set.Icc (1 : ℝ) 2 → (3 / 4 : ℝ) ≤ deriv uturn78V s)) ∧
    (∀ s : ℝ,
      0 < Real.sqrt ((uturn78U s + 1) ^ 2 + (uturn78V s) ^ 2) + (uturn78U s + 1)) ∧
    Function.Injective (fun s : ℝ => (uturn78U s, uturn78V s)) ∧
    (∃ S_poly : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) S_poly ∧
      StrictMono S_poly ∧
      (∀ s : ℝ, S_poly (uturnHalfTan (uturn78U s + 1) (uturn78V s)) = s) ∧
      (∀ q : ℝ, uturnHalfTan (uturn78U (S_poly q) + 1) (uturn78V (S_poly q)) = q) ∧
      S_poly (-1) = 62 / 63 ∧
      S_poly 1 = 127 / 63 ∧
      S_poly (uturnHalfTan (-1 / 2) (-3 / 4)) = 58 / 63 ∧
      S_poly (uturnHalfTan (-1 / 2) (3 / 4)) = 131 / 63 ∧
      (∀ x : ℝ, x ≤ 0 →
        uturn78U (S_poly (uturnHalfTan x (-3 / 4))) + 1 = x ∧
        uturn78V (S_poly (uturnHalfTan x (-3 / 4))) = -3 / 4 ∧
        uturn78U (S_poly (uturnHalfTan x (3 / 4))) + 1 = x ∧
        uturn78V (S_poly (uturnHalfTan x (3 / 4))) = 3 / 4)) :=
by
  dsimp only
  have hε₀_pos : (0 : ℝ) < 1 / 65536 := by norm_num
  have hε₀_ne : (1 / 65536 : ℝ) ≠ 0 := ne_of_gt hε₀_pos
  
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    rw [sub_sub_cancel]
    ring
  have hSymmZero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    have h := hSymmRefl x
    rw [hSymmZero (1 - x) (by linarith)] at h
    linarith
  have hSymmPos : ∀ x : ℝ, 0 < x → 0 < symmStep x := by
    intro x hx
    unfold symmStep
    have h1 := Real.smoothTransition.pos_of_pos hx
    have h2 := Real.smoothTransition.le_one (1 - x)
    linarith
  have hSymmLtOne : ∀ x : ℝ, x < 1 → symmStep x < 1 := by
    intro x hx
    have h := hSymmRefl x
    have hp := hSymmPos (1 - x) (by linarith)
    linarith
  have hSymmIcc : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩
  have hSymmMono : Monotone symmStep := by
    intro x y hxy
    unfold symmStep
    have h1 := Real.smoothTransition.monotone hxy
    have h2 := Real.smoothTransition.monotone (show 1 - y ≤ 1 - x by linarith)
    linarith
  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    dsimp only [ψ]
    exact (contDiff_const.mul
      (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_odd : ∀ w : ℝ, ψ (-w) = -ψ w := by
    intro w
    dsimp only [ψ]
    have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
    rw [harg, hSymmRefl]
    ring
  have hψ_zero : ψ 0 = 0 := by
    have h := hψ_odd 0
    rw [neg_zero] at h
    linarith
  have hψ_mono : Monotone ψ := by
    intro x y hxy
    dsimp only [ψ]
    have hm := hSymmMono (show (x + 1) / 2 ≤ (y + 1) / 2 by linarith)
    linarith
  have hψ_nonpos : ∀ w : ℝ, w ≤ 0 → ψ w ≤ 0 := by
    intro w hw
    calc ψ w ≤ ψ 0 := hψ_mono hw
      _ = 0 := hψ_zero
  have hψ_nonneg : ∀ w : ℝ, 0 ≤ w → 0 ≤ ψ w := by
    intro w hw
    calc 0 = ψ 0 := hψ_zero.symm
      _ ≤ ψ w := hψ_mono hw
  have hψ_Icc : ∀ w : ℝ, -1 ≤ ψ w ∧ ψ w ≤ 1 := by
    intro w
    dsimp only [ψ]
    obtain ⟨h0, h1⟩ := hSymmIcc ((w + 1) / 2)
    exact ⟨by linarith, by linarith⟩
  have hψ_eq_neg_one : ∀ w : ℝ, w ≤ -1 → ψ w = -1 := by
    intro w hw
    dsimp only [ψ]
    rw [hSymmZero ((w + 1) / 2) (by linarith)]
    ring
  have hψ_eq_one : ∀ w : ℝ, 1 ≤ w → ψ w = 1 := by
    intro w hw
    dsimp only [ψ]
    rw [hSymmOne ((w + 1) / 2) (by linarith)]
    ring
  have hψ_gt_neg_one : ∀ w : ℝ, -1 < w → -1 < ψ w := by
    intro w hw
    dsimp only [ψ]
    have hp := hSymmPos ((w + 1) / 2) (by linarith)
    linarith
  have hψ_lt_one : ∀ w : ℝ, w < 1 → ψ w < 1 := by
    intro w hw
    dsimp only [ψ]
    have hp := hSymmLtOne ((w + 1) / 2) (by linarith)
    linarith
  
  have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    exact (intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable (-1) w)
      (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hψ_cont.continuousAt).const_add 1
  have hUnitDiff : Differentiable ℝ smoothAbsUnit := fun w => (hUnitDeriv w).differentiableAt
  have hUnitDerivEq : deriv smoothAbsUnit = ψ := by
    funext w
    exact (hUnitDeriv w).deriv
  have hC1 : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    cases m with
    | zero => exact contDiff_zero.mpr hUnitDiff.continuous
    | succ k =>
        rw [Nat.cast_add, Nat.cast_one]
        refine contDiff_succ_iff_deriv.mpr ⟨hUnitDiff, ?_, ?_⟩
        · intro hk
          exact absurd hk WithTop.coe_ne_top
        · rw [hUnitDerivEq]
          exact hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hC2 : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let f_even : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hf_deriv : ∀ w : ℝ, HasDerivAt f_even 0 w := by
      intro w
      have h1 := HasDerivAt.comp_of_eq w (hUnitDeriv (-w)) (hasDerivAt_id w).neg rfl
      exact (h1.sub (hUnitDeriv w)).congr_deriv (by rw [hψ_odd w]; ring)
    have hf_diff : Differentiable ℝ f_even := fun w => (hf_deriv w).differentiableAt
    have hf_zero : ∀ w : ℝ, deriv f_even w = 0 := fun w => (hf_deriv w).deriv
    intro w
    have hconst := is_const_of_deriv_eq_zero hf_diff hf_zero w 0
    dsimp only [f_even] at hconst
    rw [neg_zero, sub_self] at hconst
    linarith
  have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]
  have hUnitOne : smoothAbsUnit 1 = 1 := by
    have h := hC2 1
    linarith
  have hC4_and_ge : (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧ (∀ w : ℝ, w ≤ smoothAbsUnit w) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hg_deriv : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
    have hg_diff : Differentiable ℝ g := fun w => (hg_deriv w).differentiableAt
    have hg_mono : Monotone g := by
      refine monotone_of_hasDerivAt_nonneg hg_deriv ?_
      intro w
      change 0 ≤ 1 - ψ w
      linarith [(hψ_Icc w).2]
    have hg_anti : AntitoneOn g (Set.Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn ?_
      intro w hw
      rw [interior_Ici, Set.mem_Ioi] at hw
      rw [(hg_deriv w).deriv, hψ_eq_one w (le_of_lt hw)]
      norm_num
    have hg1 : g 1 = 0 := by
      dsimp only [g]
      rw [hUnitOne, sub_self]
    have hC4' : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have hle1 : g 1 ≤ g w := hg_mono hw
      have hle2 : g w ≤ g 1 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have hgw : g w = 0 := by linarith
      dsimp only [g] at hgw
      linarith
    refine ⟨hC4', ?_⟩
    intro w
    rcases le_total w 1 with hw | hw
    · have hle : g w ≤ g 1 := hg_mono hw
      dsimp only [g] at hle
      linarith
    · rw [hC4' w hw]
  have hC4 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := hC4_and_ge.1
  have hC3 : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
    intro w hw
    rw [← hC2 w, hC4 (-w) (by linarith)]
  have hUnitLower : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
    intro w
    refine abs_le.mpr ⟨?_, hC4_and_ge.2 w⟩
    have h := hC4_and_ge.2 (-w)
    rw [hC2 w] at h
    linarith
  have hUnitMonoNonneg : MonotoneOn smoothAbsUnit (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hUnitDiff.continuous.continuousOn
      hUnitDiff.differentiableOn ?_
    intro w hw
    rw [interior_Ici, Set.mem_Ioi] at hw
    rw [hUnitDerivEq]
    exact hψ_nonneg w (le_of_lt hw)
  have hC5 : ∀ w : ℝ, |w| ≤ 1 → |w| ≤ smoothAbsUnit w ∧ smoothAbsUnit w ≤ 1 := by
    intro w hw
    refine ⟨hUnitLower w, ?_⟩
    have h_abs_eq : smoothAbsUnit |w| = smoothAbsUnit w := by
      rcases abs_choice w with h | h <;> rw [h]
      exact hC2 w
    rw [← h_abs_eq, ← hUnitOne]
    exact hUnitMonoNonneg (Set.mem_Ici.mpr (abs_nonneg w)) (Set.mem_Ici.mpr (by norm_num)) hw
  have hAbsEq : ∀ u : ℝ, smoothAbs (1 / 65536) u = (1 / 65536 : ℝ) * smoothAbsUnit (u / (1 / 65536)) := by
    intro u
    unfold smoothAbs
    simp only [not_le.mpr hε₀_pos, ↓reduceIte]
  have hAbsSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs (1 / 65536)) := by
    have hfn : smoothAbs (1 / 65536) = fun u => (1 / 65536 : ℝ) * smoothAbsUnit (u / (1 / 65536)) :=
      funext hAbsEq
    rw [hfn]
    exact contDiff_const.mul (hC1.comp (contDiff_id.div_const (1 / 65536)))
  have hAbsEven : ∀ u : ℝ, smoothAbs (1 / 65536) (-u) = smoothAbs (1 / 65536) u := by
    intro u
    rw [hAbsEq (-u), hAbsEq u, neg_div, hC2 (u / (1 / 65536))]
  have hAbsPos : ∀ u : ℝ, 1 / 65536 ≤ u → smoothAbs (1 / 65536) u = u := by
    intro u hu
    rw [hAbsEq u, hC4 (u / (1 / 65536)) ((one_le_div hε₀_pos).mpr hu), mul_div_cancel₀ u hε₀_ne]
  have hAbsNeg : ∀ u : ℝ, u ≤ -(1 / 65536 : ℝ) → smoothAbs (1 / 65536) u = -u := by
    intro u hu
    have h := hAbsEven u
    rw [hAbsPos (-u) (by linarith)] at h
    linarith
  have hAbsLower : ∀ u : ℝ, |u| ≤ smoothAbs (1 / 65536) u := by
    intro u
    rw [hAbsEq u]
    have h := mul_le_mul_of_nonneg_left (hUnitLower (u / (1 / 65536))) (le_of_lt hε₀_pos)
    rwa [abs_div, abs_of_pos hε₀_pos, mul_div_cancel₀ |u| hε₀_ne] at h
  have hAbsUpper : ∀ u : ℝ, |u| ≤ 1 / 65536 → smoothAbs (1 / 65536) u ≤ 1 / 65536 := by
    intro u hu
    rw [hAbsEq u]
    have hdiv : |u / (1 / 65536)| ≤ 1 := by
      rw [abs_div, abs_of_pos hε₀_pos]
      exact (div_le_one hε₀_pos).mpr hu
    have h1 := (hC5 (u / (1 / 65536)) hdiv).2
    linarith
  have hAbsDeriv : ∀ u : ℝ, HasDerivAt (smoothAbs (1 / 65536)) (ψ (u / (1 / 65536))) u := by
    intro u
    have hfn : smoothAbs (1 / 65536) = fun w => (1 / 65536 : ℝ) * smoothAbsUnit (w / (1 / 65536)) :=
      funext hAbsEq
    rw [hfn]
    have hd := HasDerivAt.comp_of_eq u (hUnitDeriv (u / (1 / 65536))) ((hasDerivAt_id u).div_const (1 / 65536)) rfl
    exact (hd.const_mul (1 / 65536 : ℝ)).congr_deriv (by field_simp [hε₀_ne])
  
  have hRayPos : ∀ X Y : ℝ, 0 < X ∨ Y ≠ 0 →
      0 < Real.sqrt (X ^ 2 + Y ^ 2) ∧ 0 < Real.sqrt (X ^ 2 + Y ^ 2) + X := by
    intro X Y hXY
    have hsum_pos : 0 < X ^ 2 + Y ^ 2 := by
      rcases hXY with hX | hY
      · have hX2 : 0 < X ^ 2 := sq_pos_of_pos hX
        positivity
      · have hY2 : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
        positivity
    have hR_pos : 0 < Real.sqrt (X ^ 2 + Y ^ 2) := Real.sqrt_pos.mpr hsum_pos
    have hR_sq : Real.sqrt (X ^ 2 + Y ^ 2) ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
    refine ⟨hR_pos, ?_⟩
    by_contra! hle
    have hR_nonneg : 0 ≤ Real.sqrt (X ^ 2 + Y ^ 2) := Real.sqrt_nonneg _
    have hX_nonpos : X ≤ 0 := by linarith
    have hR_le : Real.sqrt (X ^ 2 + Y ^ 2) ≤ -X := by linarith
    have hsq_le : Real.sqrt (X ^ 2 + Y ^ 2) ^ 2 ≤ (-X) ^ 2 := by nlinarith
    rw [hR_sq] at hsq_le
    have hY0 : Y = 0 := by nlinarith
    rcases hXY with hX | hY
    · linarith
    · exact hY hY0
  have hC6 : ∀ x y : ℝ, 0 < Real.sqrt (x ^ 2 + y ^ 2) + x →
      let r := Real.sqrt (x ^ 2 + y ^ 2)
      let q := uturnHalfTan x y
      x = r * (1 - q ^ 2) / (1 + q ^ 2) ∧ y = r * (2 * q) / (1 + q ^ 2) := by
    intro x y hd
    dsimp only
    set r := Real.sqrt (x ^ 2 + y ^ 2)
    set q := uturnHalfTan x y
    set d := r + x
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have h1q2_pos : 0 < 1 + q ^ 2 := by positivity
    have h1q2_ne : 1 + q ^ 2 ≠ 0 := ne_of_gt h1q2_pos
    have hqd : q * d = y := by
      change (y / d) * d = y
      exact div_mul_cancel₀ y hd_ne
    have h1p_d2 : (1 + q ^ 2) * d * d = (2 * r) * d := by
      calc (1 + q ^ 2) * d * d = d ^ 2 + (q * d) ^ 2 := by ring
        _ = (r + x) ^ 2 + y ^ 2 := by rw [hqd]
        _ = (2 * r) * (r + x) := by linear_combination -hr_sq
    have h1m_d2 : (1 - q ^ 2) * d * d = (2 * x) * d := by
      calc (1 - q ^ 2) * d * d = d ^ 2 - (q * d) ^ 2 := by ring
        _ = (r + x) ^ 2 - y ^ 2 := by rw [hqd]
        _ = (2 * x) * (r + x) := by linear_combination hr_sq
    have h1p : (1 + q ^ 2) * d = 2 * r := mul_right_cancel₀ hd_ne h1p_d2
    have h1m : (1 - q ^ 2) * d = 2 * x := mul_right_cancel₀ hd_ne h1m_d2
    refine ⟨(eq_div_iff h1q2_ne).mpr ?_, (eq_div_iff h1q2_ne).mpr ?_⟩
    · apply mul_right_cancel₀ hd_ne
      calc x * (1 + q ^ 2) * d = x * ((1 + q ^ 2) * d) := by ring
        _ = x * (2 * r) := by rw [h1p]
        _ = r * (2 * x) := by ring
        _ = r * ((1 - q ^ 2) * d) := by rw [← h1m]
        _ = r * (1 - q ^ 2) * d := by ring
    · apply mul_right_cancel₀ hd_ne
      calc y * (1 + q ^ 2) * d = y * ((1 + q ^ 2) * d) := by ring
        _ = y * (2 * r) := by rw [h1p]
        _ = r * (2 * y) := by ring
        _ = r * (2 * (q * d)) := by rw [← hqd]
        _ = r * (2 * q) * d := by ring
  
  have hC7 : ∀ (x y : ℝ → ℝ) (x' y' t : ℝ),
      HasDerivAt x x' t →
      HasDerivAt y y' t →
      0 < Real.sqrt (x t ^ 2 + y t ^ 2) →
      0 < Real.sqrt (x t ^ 2 + y t ^ 2) + x t →
      HasDerivAt (fun τ => uturnHalfTan (x τ) (y τ))
        ((x t * y' - y t * x') /
          (Real.sqrt (x t ^ 2 + y t ^ 2) * (Real.sqrt (x t ^ 2 + y t ^ 2) + x t))) t := by
    intro x y x' y' t hx hy hR_pos hRX_pos
    set X := x t
    set Y := y t
    set R := Real.sqrt (X ^ 2 + Y ^ 2)
    have hsum_pos : 0 < X ^ 2 + Y ^ 2 := Real.sqrt_pos.mp hR_pos
    have hR_sq : R ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
    have hR_ne : R ≠ 0 := ne_of_gt hR_pos
    have hRX_ne : R + X ≠ 0 := ne_of_gt hRX_pos
    have hsq_deriv : HasDerivAt (fun τ => x τ ^ 2 + y τ ^ 2) (2 * X * x' + 2 * Y * y') t := by
      exact ((hx.pow 2).add (hy.pow 2)).congr_deriv (by push_cast; ring)
    have hR_deriv : HasDerivAt (fun τ => Real.sqrt (x τ ^ 2 + y τ ^ 2))
        ((2 * X * x' + 2 * Y * y') / (2 * R)) t :=
      hsq_deriv.sqrt (ne_of_gt hsum_pos)
    have hd_deriv : HasDerivAt (fun τ => Real.sqrt (x τ ^ 2 + y τ ^ 2) + x τ)
        ((2 * X * x' + 2 * Y * y') / (2 * R) + x') t :=
      hR_deriv.add hx
    have hq_deriv : HasDerivAt (fun τ => uturnHalfTan (x τ) (y τ))
        ((y' * (R + X) - Y * ((2 * X * x' + 2 * Y * y') / (2 * R) + x')) / (R + X) ^ 2) t := by
      unfold uturnHalfTan
      exact hy.div hd_deriv hRX_ne
    refine hq_deriv.congr_deriv ?_
    calc (y' * (R + X) - Y * ((2 * X * x' + 2 * Y * y') / (2 * R) + x')) / (R + X) ^ 2
        = (y' * (R + X) * (2 * R) - Y * (2 * X * x' + 2 * Y * y' + x' * (2 * R))) /
            (2 * R * (R + X) ^ 2) := by field_simp [hR_ne, hRX_ne]
      _ = (2 * (R + X) * (X * y' - Y * x') + 2 * y' * (R ^ 2 - (X ^ 2 + Y ^ 2))) /
            (2 * R * (R + X) ^ 2) := by ring
      _ = (2 * (R + X) * (X * y' - Y * x') + 2 * y' * 0) / (2 * R * (R + X) ^ 2) := by
            rw [hR_sq, sub_self]
      _ = (X * y' - Y * x') / (R * (R + X)) := by field_simp [hR_ne, hRX_ne]; ring
  have hC8 : ∀ (ρ q : ℝ → ℝ) (ρ' q' t : ℝ),
      HasDerivAt ρ ρ' t →
      HasDerivAt q q' t →
      0 < ρ t →
      q' ≠ 0 →
      deriv (fun τ => ρ τ * (1 - q τ ^ 2) / (1 + q τ ^ 2)) t ≠ 0 ∨
        deriv (fun τ => ρ τ * (2 * q τ) / (1 + q τ ^ 2)) t ≠ 0 := by
    intro ρ q ρ' q' t hρ hq hρ_pos hq'_ne
    set R := ρ t
    set Q := q t
    set D := 1 + Q ^ 2
    have hD_pos : 0 < D := by positivity
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hq2 : HasDerivAt (fun τ => q τ ^ 2) (2 * Q * q') t :=
      (hq.pow 2).congr_deriv (by push_cast; ring)
    have hD_deriv : HasDerivAt (fun τ => 1 + q τ ^ 2) (2 * Q * q') t := hq2.const_add 1
    have h1m_deriv : HasDerivAt (fun τ => 1 - q τ ^ 2) (-(2 * Q * q')) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hq2).congr_deriv (zero_sub _)
    have hnum1 : HasDerivAt (fun τ => ρ τ * (1 - q τ ^ 2))
        (ρ' * (1 - Q ^ 2) + R * (-(2 * Q * q'))) t :=
      hρ.mul h1m_deriv
    have hnum2 : HasDerivAt (fun τ => ρ τ * (2 * q τ))
        (ρ' * (2 * Q) + R * (2 * q')) t :=
      hρ.mul (hq.const_mul 2)
    let f1 : ℝ → ℝ := fun τ => ρ τ * (1 - q τ ^ 2) / (1 + q τ ^ 2)
    let f2 : ℝ → ℝ := fun τ => ρ τ * (2 * q τ) / (1 + q τ ^ 2)
    have hf1 : HasDerivAt f1
        (((ρ' * (1 - Q ^ 2) + R * (-(2 * Q * q'))) * D - R * (1 - Q ^ 2) * (2 * Q * q')) / D ^ 2) t :=
      hnum1.div hD_deriv hD_ne
    have hf2 : HasDerivAt f2
        (((ρ' * (2 * Q) + R * (2 * q')) * D - R * (2 * Q) * (2 * Q * q')) / D ^ 2) t :=
      hnum2.div hD_deriv hD_ne
    have hW : f1 t * deriv f2 t - f2 t * deriv f1 t = 2 * R ^ 2 * q' / D := by
      rw [hf1.deriv, hf2.deriv]
      dsimp only [f1, f2, R, Q, D]
      field_simp [hD_ne]
      ring
    by_contra! hboth
    rw [hboth.1, hboth.2, mul_zero, mul_zero, sub_self] at hW
    have hne : 2 * R ^ 2 * q' / D ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne_of_gt hρ_pos))) hq'_ne) hD_ne
    exact hne hW.symm
  
  have hU_eq : ∀ s : ℝ, uturn78U s =
      (-(7 / 8 : ℝ)) + (63 / 16 : ℝ) * ((s - 1) - smoothAbs (1 / 65536) (s - 1)) -
        (63 / 16 : ℝ) * ((s - 2) + smoothAbs (1 / 65536) (s - 2)) := fun _ => rfl
  have hV_eq : ∀ s : ℝ, uturn78V s =
      (-(3 / 4 : ℝ)) + (3 / 4 : ℝ) * ((s - 1) + smoothAbs (1 / 65536) (s - 1)) -
        (3 / 4 : ℝ) * ((s - 2) + smoothAbs (1 / 65536) (s - 2)) := fun _ => rfl
  have hC9 : ContDiff ℝ (⊤ : ℕ∞) uturn78U := by
    unfold uturn78U
    dsimp only
    have hs1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s - 1) := contDiff_id.sub contDiff_const
    have hs2 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s - 2) := contDiff_id.sub contDiff_const
    exact (contDiff_const.add (contDiff_const.mul (hs1.sub (hAbsSmooth.comp hs1)))).sub
      (contDiff_const.mul (hs2.add (hAbsSmooth.comp hs2)))
  have hC10 : ContDiff ℝ (⊤ : ℕ∞) uturn78V := by
    unfold uturn78V
    dsimp only
    have hs1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s - 1) := contDiff_id.sub contDiff_const
    have hs2 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s - 2) := contDiff_id.sub contDiff_const
    exact (contDiff_const.add (contDiff_const.mul (hs1.add (hAbsSmooth.comp hs1)))).sub
      (contDiff_const.mul (hs2.add (hAbsSmooth.comp hs2)))
  have hU_symm : ∀ s : ℝ, uturn78U (3 - s) = uturn78U s := by
    intro s
    rw [hU_eq (3 - s), hU_eq s]
    have h1 : (3 - s) - 1 = -(s - 2) := by ring
    have h2 : (3 - s) - 2 = -(s - 1) := by ring
    rw [h1, h2, hAbsEven (s - 2), hAbsEven (s - 1)]
    ring
  have hV_symm : ∀ s : ℝ, uturn78V (3 - s) = -uturn78V s := by
    intro s
    rw [hV_eq (3 - s), hV_eq s]
    have h1 : (3 - s) - 1 = -(s - 2) := by ring
    have h2 : (3 - s) - 2 = -(s - 1) := by ring
    rw [h1, h2, hAbsEven (s - 2), hAbsEven (s - 1)]
    ring
  have hC11 : ∀ s : ℝ, s ≤ 1 - 1 / 65536 →
      uturn78U s = -7 / 8 + (63 / 8) * (s - 1) ∧ uturn78V s = -3 / 4 := by
    intro s hs
    rw [hU_eq s, hV_eq s, hAbsNeg (s - 1) (by linarith), hAbsNeg (s - 2) (by linarith)]
    exact ⟨by ring, by ring⟩
  have hC12 : ∀ s : ℝ, 1 + 1 / 65536 ≤ s → s ≤ 2 - 1 / 65536 →
      uturn78U s = -7 / 8 ∧ uturn78V s = -3 / 4 + (3 / 2) * (s - 1) := by
    intro s hs1 hs2
    rw [hU_eq s, hV_eq s, hAbsPos (s - 1) (by linarith), hAbsNeg (s - 2) (by linarith)]
    exact ⟨by ring, by ring⟩
  have hC13 : ∀ s : ℝ, 2 + 1 / 65536 ≤ s →
      uturn78U s = -7 / 8 - (63 / 8) * (s - 2) ∧ uturn78V s = 3 / 4 := by
    intro s hs
    rw [hU_eq s, hV_eq s, hAbsPos (s - 1) (by linarith), hAbsPos (s - 2) (by linarith)]
    exact ⟨by ring, by ring⟩
  have hU_deriv : ∀ s : ℝ,
      HasDerivAt uturn78U (-(63 / 16 : ℝ) * (ψ ((s - 1) / (1 / 65536)) + ψ ((s - 2) / (1 / 65536)))) s := by
    intro s
    have hs1 : HasDerivAt (fun τ => τ - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hs2 : HasDerivAt (fun τ => τ - 2) 1 s := (hasDerivAt_id s).sub_const 2
    have ha1 := HasDerivAt.comp_of_eq s (hAbsDeriv (s - 1)) hs1 rfl
    have ha2 := HasDerivAt.comp_of_eq s (hAbsDeriv (s - 2)) hs2 rfl
    have hd : HasDerivAt uturn78U
        ((63 / 16 : ℝ) * (1 - ψ ((s - 1) / (1 / 65536)) * 1) -
          (63 / 16 : ℝ) * (1 + ψ ((s - 2) / (1 / 65536)) * 1)) s :=
      (((hs1.sub ha1).const_mul (63 / 16 : ℝ)).const_add (-(7 / 8 : ℝ))).sub
        ((hs2.add ha2).const_mul (63 / 16 : ℝ))
    exact hd.congr_deriv (by ring)
  have hV_deriv : ∀ s : ℝ,
      HasDerivAt uturn78V ((3 / 4 : ℝ) * (ψ ((s - 1) / (1 / 65536)) - ψ ((s - 2) / (1 / 65536)))) s := by
    intro s
    have hs1 : HasDerivAt (fun τ => τ - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hs2 : HasDerivAt (fun τ => τ - 2) 1 s := (hasDerivAt_id s).sub_const 2
    have ha1 := HasDerivAt.comp_of_eq s (hAbsDeriv (s - 1)) hs1 rfl
    have ha2 := HasDerivAt.comp_of_eq s (hAbsDeriv (s - 2)) hs2 rfl
    have hd : HasDerivAt uturn78V
        ((3 / 4 : ℝ) * (1 + ψ ((s - 1) / (1 / 65536)) * 1) -
          (3 / 4 : ℝ) * (1 + ψ ((s - 2) / (1 / 65536)) * 1)) s :=
      (((hs1.add ha1).const_mul (3 / 4 : ℝ)).const_add (-(3 / 4 : ℝ))).sub
        ((hs2.add ha2).const_mul (3 / 4 : ℝ))
    exact hd.congr_deriv (by ring)
  have hC17 : ∀ s : ℝ,
      (s ≤ 1 → (63 / 16 : ℝ) ≤ deriv uturn78U s) ∧
      (2 ≤ s → deriv uturn78U s ≤ -(63 / 16 : ℝ)) ∧
      (s ∈ Set.Icc (1 : ℝ) 2 → (3 / 4 : ℝ) ≤ deriv uturn78V s) := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · intro hs
      rw [(hU_deriv s).deriv]
      have hp1 : ψ ((s - 1) / (1 / 65536)) ≤ 0 :=
        hψ_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε₀_pos))
      have hp2 : ψ ((s - 2) / (1 / 65536)) = -1 := by
        apply hψ_eq_neg_one
        rw [div_le_iff₀ hε₀_pos]
        linarith
      linarith
    · intro hs
      rw [(hU_deriv s).deriv]
      have hp1 : ψ ((s - 1) / (1 / 65536)) = 1 := by
        apply hψ_eq_one
        rw [le_div_iff₀ hε₀_pos]
        linarith
      have hp2 : 0 ≤ ψ ((s - 2) / (1 / 65536)) :=
        hψ_nonneg _ (div_nonneg (by linarith) (le_of_lt hε₀_pos))
      linarith
    · rintro ⟨hs1, hs2⟩
      rw [(hV_deriv s).deriv]
      rcases le_total s (3 / 2) with hmid | hmid
      · have hp1 : 0 ≤ ψ ((s - 1) / (1 / 65536)) :=
          hψ_nonneg _ (div_nonneg (by linarith) (le_of_lt hε₀_pos))
        have hp2 : ψ ((s - 2) / (1 / 65536)) = -1 := by
          apply hψ_eq_neg_one
          rw [div_le_iff₀ hε₀_pos]
          linarith
        linarith
      · have hp1 : ψ ((s - 1) / (1 / 65536)) = 1 := by
          apply hψ_eq_one
          rw [le_div_iff₀ hε₀_pos]
          linarith
        have hp2 : ψ ((s - 2) / (1 / 65536)) ≤ 0 :=
          hψ_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε₀_pos))
        linarith
  
  have hU_le_global : ∀ s : ℝ, uturn78U s ≤ -7 / 8 := by
    intro s
    rw [hU_eq s]
    have h1 : s - 1 ≤ smoothAbs (1 / 65536) (s - 1) := le_trans (le_abs_self _) (hAbsLower (s - 1))
    have h2 : -(s - 2) ≤ smoothAbs (1 / 65536) (s - 2) := le_trans (neg_le_abs _) (hAbsLower (s - 2))
    linarith
  have hU_mono_left : MonotoneOn uturn78U (Set.Iic (3 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic (3 / 2)) hC9.continuous.continuousOn
      (fun s _ => (hU_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Iic, Set.mem_Iio] at hs
    rw [(hU_deriv s).deriv]
    have hp1 : ψ ((s - 1) / (1 / 65536)) ≤ 1 := (hψ_Icc _).2
    have hp2 : ψ ((s - 2) / (1 / 65536)) = -1 := by
      apply hψ_eq_neg_one
      rw [div_le_iff₀ hε₀_pos]
      linarith
    linarith
  have hU_strictMono_left : StrictMonoOn uturn78U (Set.Iic (1 + 1 / 65536)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic (1 + 1 / 65536)) hC9.continuous.continuousOn ?_
    intro s hs
    rw [interior_Iic, Set.mem_Iio] at hs
    rw [(hU_deriv s).deriv]
    have hp1 : ψ ((s - 1) / (1 / 65536)) < 1 := by
      apply hψ_lt_one
      rw [div_lt_iff₀ hε₀_pos]
      linarith
    have hp2 : ψ ((s - 2) / (1 / 65536)) = -1 := by
      apply hψ_eq_neg_one
      rw [div_le_iff₀ hε₀_pos]
      linarith
    linarith
  have hV_mono : Monotone uturn78V := by
    refine monotone_of_hasDerivAt_nonneg hV_deriv ?_
    intro s
    change 0 ≤ (3 / 4 : ℝ) * (ψ ((s - 1) / (1 / 65536)) - ψ ((s - 2) / (1 / 65536)))
    have hle : ψ ((s - 2) / (1 / 65536)) ≤ ψ ((s - 1) / (1 / 65536)) :=
      hψ_mono ((div_le_div_iff_of_pos_right hε₀_pos).mpr (by linarith))
    linarith
  have hV_Icc_global : ∀ s : ℝ, uturn78V s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    intro s
    have hV0 : uturn78V 0 = -3 / 4 := (hC11 0 (by norm_num)).2
    have hV3 : uturn78V 3 = 3 / 4 := (hC13 3 (by norm_num)).2
    refine ⟨?_, ?_⟩
    · rcases le_total s 0 with hs | hs
      · rw [(hC11 s (by linarith)).2]
      · calc (-3 / 4 : ℝ) = uturn78V 0 := hV0.symm
          _ ≤ uturn78V s := hV_mono hs
    · rcases le_total 3 s with hs | hs
      · rw [(hC13 s (by linarith)).2]
      · calc uturn78V s ≤ uturn78V 3 := hV_mono hs
          _ = 3 / 4 := hV3
  have hV_strictMono_core : StrictMonoOn uturn78V (Set.Icc (1 - 1 / 65536) (2 + 1 / 65536)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hC10.continuous.continuousOn ?_
    intro s hs
    rw [interior_Icc, Set.mem_Ioo] at hs
    rw [(hV_deriv s).deriv]
    rcases le_total s (3 / 2) with hmid | hmid
    · have hp1 : -1 < ψ ((s - 1) / (1 / 65536)) := by
        apply hψ_gt_neg_one
        rw [lt_div_iff₀ hε₀_pos]
        linarith [hs.1]
      have hp2 : ψ ((s - 2) / (1 / 65536)) = -1 := by
        apply hψ_eq_neg_one
        rw [div_le_iff₀ hε₀_pos]
        linarith
      linarith
    · have hp1 : ψ ((s - 1) / (1 / 65536)) = 1 := by
        apply hψ_eq_one
        rw [le_div_iff₀ hε₀_pos]
        linarith
      have hp2 : ψ ((s - 2) / (1 / 65536)) < 1 := by
        apply hψ_lt_one
        rw [div_lt_iff₀ hε₀_pos]
        linarith [hs.2]
      linarith
  have hUV_58 : uturn78U (58 / 63) = -3 / 2 ∧ uturn78V (58 / 63) = -3 / 4 := by
    obtain ⟨hU, hV⟩ := hC11 (58 / 63) (by norm_num)
    exact ⟨by linarith, hV⟩
  have hUV_62 : uturn78U (62 / 63) = -1 ∧ uturn78V (62 / 63) = -3 / 4 := by
    obtain ⟨hU, hV⟩ := hC11 (62 / 63) (by norm_num)
    exact ⟨by linarith, hV⟩
  have hUV_127 : uturn78U (127 / 63) = -1 ∧ uturn78V (127 / 63) = 3 / 4 := by
    obtain ⟨hU, hV⟩ := hC13 (127 / 63) (by norm_num)
    exact ⟨by linarith, hV⟩
  have hUV_131 : uturn78U (131 / 63) = -3 / 2 ∧ uturn78V (131 / 63) = 3 / 4 := by
    obtain ⟨hU, hV⟩ := hC13 (131 / 63) (by norm_num)
    exact ⟨by linarith, hV⟩
  have hC14 : ∀ s ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
      uturn78U s ∈ Set.Icc (-3 / 2 : ℝ) (-7 / 8) ∧
      uturn78V s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4) := by
    rintro s ⟨hs1, hs2⟩
    refine ⟨⟨?_, hU_le_global s⟩, hV_Icc_global s⟩
    rcases le_total s (3 / 2) with hmid | hmid
    · calc (-3 / 2 : ℝ) = uturn78U (58 / 63) := hUV_58.1.symm
        _ ≤ uturn78U s := hU_mono_left (Set.mem_Iic.mpr (by norm_num)) (Set.mem_Iic.mpr hmid) hs1
    · rw [← hU_symm s]
      calc (-3 / 2 : ℝ) = uturn78U (58 / 63) := hUV_58.1.symm
        _ ≤ uturn78U (3 - s) :=
          hU_mono_left (Set.mem_Iic.mpr (by norm_num)) (Set.mem_Iic.mpr (by linarith)) (by linarith)
  have hU_gt_neg1_left : ∀ s : ℝ, 62 / 63 < s → s ≤ 3 / 2 → -1 < uturn78U s := by
    intro s hs1 hs2
    rcases lt_or_ge s (1 + 1 / 65536) with hlt | hge
    · calc (-1 : ℝ) = uturn78U (62 / 63) := hUV_62.1.symm
        _ < uturn78U s :=
          hU_strictMono_left (Set.mem_Iic.mpr (by norm_num)) (Set.mem_Iic.mpr (le_of_lt hlt)) hs1
    · rw [(hC12 s hge (by linarith)).1]
      norm_num
  have hC15 : ∀ s ∈ Set.Ioo (62 / 63 : ℝ) (127 / 63),
      0 < uturn78U s + 1 ∧ uturn78U s + 1 ≤ 1 / 8 := by
    rintro s ⟨hs1, hs2⟩
    refine ⟨?_, by linarith [hU_le_global s]⟩
    rcases le_total s (3 / 2) with hmid | hmid
    · linarith [hU_gt_neg1_left s hs1 hmid]
    · have hsym := hU_gt_neg1_left (3 - s) (by linarith) (by linarith)
      rw [hU_symm s] at hsym
      linarith
  have hC16 : ∀ s ∈ Set.Ioo (1 - (1 / 65536 : ℝ)) (2 + 1 / 65536),
      |uturn78U s| ∈ Set.Icc (7 / 8 : ℝ) (7 / 8 + (63 / 8) * (1 / 65536)) ∧
      uturn78V s ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) := by
    rintro s ⟨hs1, hs2⟩
    have hU_lo : -(7 / 8 + (63 / 8) * (1 / 65536 : ℝ)) ≤ uturn78U s := by
      have h_end : uturn78U (1 - 1 / 65536) = -(7 / 8 + (63 / 8) * (1 / 65536 : ℝ)) := by
        have h := (hC11 (1 - 1 / 65536) le_rfl).1
        linarith
      rcases le_total s (3 / 2) with hmid | hmid
      · calc -(7 / 8 + (63 / 8) * (1 / 65536 : ℝ)) = uturn78U (1 - 1 / 65536) := h_end.symm
          _ ≤ uturn78U s :=
            hU_mono_left (Set.mem_Iic.mpr (by norm_num)) (Set.mem_Iic.mpr hmid) (le_of_lt hs1)
      · rw [← hU_symm s]
        calc -(7 / 8 + (63 / 8) * (1 / 65536 : ℝ)) = uturn78U (1 - 1 / 65536) := h_end.symm
          _ ≤ uturn78U (3 - s) :=
            hU_mono_left (Set.mem_Iic.mpr (by norm_num)) (Set.mem_Iic.mpr (by linarith)) (by linarith)
    have hU_hi : uturn78U s ≤ -7 / 8 := hU_le_global s
    have hU_abs : |uturn78U s| = -uturn78U s := abs_of_neg (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have hV_lo_end : uturn78V (1 - 1 / 65536) = -3 / 4 := (hC11 (1 - 1 / 65536) le_rfl).2
    have hV_hi_end : uturn78V (2 + 1 / 65536) = 3 / 4 := (hC13 (2 + 1 / 65536) le_rfl).2
    have hlo_mem : (1 - 1 / 65536 : ℝ) ∈ Set.Icc (1 - 1 / 65536) (2 + 1 / 65536) := ⟨le_rfl, by norm_num⟩
    have hhi_mem : (2 + 1 / 65536 : ℝ) ∈ Set.Icc (1 - 1 / 65536) (2 + 1 / 65536) := ⟨by norm_num, le_rfl⟩
    have hs_mem : s ∈ Set.Icc (1 - 1 / 65536) (2 + 1 / 65536) := ⟨le_of_lt hs1, le_of_lt hs2⟩
    exact ⟨by rw [← hV_lo_end]; exact hV_strictMono_core hlo_mem hs_mem hs1,
      by rw [← hV_hi_end]; exact hV_strictMono_core hs_mem hhi_mem hs2⟩
  have hR78_and_C18 : ∀ s : ℝ,
      0 < Real.sqrt ((uturn78U s + 1) ^ 2 + (uturn78V s) ^ 2) ∧
      0 < Real.sqrt ((uturn78U s + 1) ^ 2 + (uturn78V s) ^ 2) + (uturn78U s + 1) := by
    intro s
    apply hRayPos
    rcases le_or_gt s (1 - 1 / 65536) with hs1 | hs1
    · right
      rw [(hC11 s hs1).2]
      norm_num
    · rcases le_or_gt (2 + 1 / 65536) s with hs2 | hs2
      · right
        rw [(hC13 s hs2).2]
        norm_num
      · left
        exact (hC15 s ⟨by linarith, by linarith⟩).1
  have hC18 : ∀ s : ℝ,
      0 < Real.sqrt ((uturn78U s + 1) ^ 2 + (uturn78V s) ^ 2) + (uturn78U s + 1) :=
    fun s => (hR78_and_C18 s).2
  
  let x78 : ℝ → ℝ := fun s => uturn78U s + 1
  let y78 : ℝ → ℝ := uturn78V
  let r78 : ℝ → ℝ := fun s => Real.sqrt (x78 s ^ 2 + y78 s ^ 2)
  let q78 : ℝ → ℝ := fun s => uturnHalfTan (x78 s) (y78 s)
  have hx78_smooth : ContDiff ℝ (⊤ : ℕ∞) x78 := hC9.add contDiff_const
  have hy78_smooth : ContDiff ℝ (⊤ : ℕ∞) y78 := hC10
  have hr78_pos : ∀ s : ℝ, 0 < r78 s := fun s => (hR78_and_C18 s).1
  have hr78_smooth : ContDiff ℝ (⊤ : ℕ∞) r78 := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have hsum_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun τ => x78 τ ^ 2 + y78 τ ^ 2) :=
      (hx78_smooth.pow 2).add (hy78_smooth.pow 2)
    have hsum_ne : x78 s ^ 2 + y78 s ^ 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mp (hr78_pos s))
    exact hsum_smooth.contDiffAt.sqrt hsum_ne
  have hq78_smooth : ContDiff ℝ (⊤ : ℕ∞) q78 := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun s => y78 s / (r78 s + x78 s))
    exact hy78_smooth.div (hr78_smooth.add hx78_smooth) (fun s => ne_of_gt (hC18 s))
  let x78' : ℝ → ℝ := fun s => -(63 / 16 : ℝ) * (ψ ((s - 1) / (1 / 65536)) + ψ ((s - 2) / (1 / 65536)))
  let y78' : ℝ → ℝ := fun s => (3 / 4 : ℝ) * (ψ ((s - 1) / (1 / 65536)) - ψ ((s - 2) / (1 / 65536)))
  let W78 : ℝ → ℝ := fun s => x78 s * y78' s - y78 s * x78' s
  have hW78_symm : ∀ s : ℝ, W78 (3 - s) = W78 s := by
    intro s
    dsimp only [W78, x78, y78, x78', y78']
    rw [hU_symm s, hV_symm s]
    have h1 : ((3 - s) - 1) / (1 / 65536 : ℝ) = -((s - 2) / (1 / 65536 : ℝ)) := by ring
    have h2 : ((3 - s) - 2) / (1 / 65536 : ℝ) = -((s - 1) / (1 / 65536 : ℝ)) := by ring
    rw [h1, h2, hψ_odd ((s - 2) / (1 / 65536)), hψ_odd ((s - 1) / (1 / 65536))]
    ring
  have hW78_left : ∀ s : ℝ, s ≤ 3 / 2 → (1 / 8 : ℝ) ≤ W78 s := by
    intro s hs
    dsimp only [W78, x78, y78, x78', y78']
    rw [hU_eq s, hV_eq s]
    have ha2 : smoothAbs (1 / 65536) (s - 2) = -(s - 2) := hAbsNeg (s - 2) (by linarith)
    have hp2 : ψ ((s - 2) / (1 / 65536)) = -1 := by
      apply hψ_eq_neg_one
      rw [div_le_iff₀ hε₀_pos]
      linarith
    rw [ha2, hp2]
    set u := s - 1
    set a := smoothAbs (1 / 65536) u
    set p := ψ (u / (1 / 65536))
    have hw_alg :
        ((-(7 / 8 : ℝ) + (63 / 16 : ℝ) * (u - a) - (63 / 16 : ℝ) * ((s - 2) + -(s - 2)) + 1) *
          ((3 / 4 : ℝ) * (p - -1)) -
        (-(3 / 4 : ℝ) + (3 / 4 : ℝ) * (u + a) - (3 / 4 : ℝ) * ((s - 2) + -(s - 2))) *
          (-(63 / 16 : ℝ) * (p + -1))) =
        (195 - 183 * p) / 64 + (189 / 32 : ℝ) * (u * p - a) := by ring
    rw [hw_alg]
    obtain ⟨hp_lo, hp_hi⟩ := hψ_Icc (u / (1 / 65536))
    have hp_hi' : p ≤ 1 := hp_hi
    have hp_lo' : -1 ≤ p := hp_lo
    rcases le_or_gt u (-(1 / 65536 : ℝ)) with hu_neg | hu_gt
    · have ha_eq : a = -u := hAbsNeg u hu_neg
      have hp_eq : p = -1 := by
        apply hψ_eq_neg_one
        rw [div_le_iff₀ hε₀_pos]
        linarith
      rw [ha_eq, hp_eq]
      norm_num
    · rcases le_or_gt (1 / 65536 : ℝ) u with hu_pos | hu_lt
      · have ha_eq : a = u := hAbsPos u hu_pos
        have hp_eq : p = 1 := by
          apply hψ_eq_one
          rw [le_div_iff₀ hε₀_pos]
          linarith
        rw [ha_eq, hp_eq]
        norm_num
      · have hu_abs : |u| ≤ 1 / 65536 := abs_le.mpr ⟨le_of_lt hu_gt, le_of_lt hu_lt⟩
        have ha_hi : a ≤ 1 / 65536 := hAbsUpper u hu_abs
        have hup_lo : -(1 / 65536 : ℝ) ≤ u * p := by
          rcases le_total 0 u with hu0 | hu0
          · nlinarith
          · nlinarith
        linarith
  have hW78_ge : ∀ s : ℝ, (1 / 8 : ℝ) ≤ W78 s := by
    intro s
    rcases le_total s (3 / 2) with hs | hs
    · exact hW78_left s hs
    · rw [← hW78_symm s]
      exact hW78_left (3 - s) (by linarith)
  have hq78_deriv : ∀ s : ℝ, HasDerivAt q78 (W78 s / (r78 s * (r78 s + x78 s))) s := by
    intro s
    exact hC7 x78 y78 (x78' s) (y78' s) s
      ((hU_deriv s).add_const 1) (hV_deriv s) (hr78_pos s) (hC18 s)
  have hq78_deriv_pos : ∀ s : ℝ, 0 < W78 s / (r78 s * (r78 s + x78 s)) := by
    intro s
    have hW_pos : 0 < W78 s := by linarith [hW78_ge s]
    exact div_pos hW_pos (mul_pos (hr78_pos s) (hC18 s))
  have hq78_mono : StrictMono q78 := strictMono_of_hasDerivAt_pos hq78_deriv hq78_deriv_pos
  have hC19 : Function.Injective (fun s : ℝ => (uturn78U s, uturn78V s)) := by
    intro s1 s2 hpair
    have hU : uturn78U s1 = uturn78U s2 := congrArg Prod.fst hpair
    have hV : uturn78V s1 = uturn78V s2 := congrArg Prod.snd hpair
    have hq_eq : q78 s1 = q78 s2 := by
      dsimp only [q78, x78, y78]
      rw [hU, hV]
    exact hq78_mono.injective hq_eq
  have hq78_anti : ∀ s : ℝ, q78 (3 - s) = -q78 s := by
    intro s
    dsimp only [q78, uturnHalfTan, x78, y78]
    rw [hU_symm s, hV_symm s, neg_sq]
    ring
  have hq78_growth : ∀ s : ℝ, 3 ≤ s → (21 / 2 : ℝ) * (s - 2) - 1 / 6 ≤ q78 s := by
    intro s hs
    obtain ⟨hU, hV⟩ := hC13 s (by norm_num; linarith)
    have hx_val : x78 s = 1 / 8 - (63 / 8) * (s - 2) := by
      dsimp only [x78]
      linarith
    have hy_val : y78 s = 3 / 4 := hV
    have hr_nonneg : 0 ≤ r78 s := Real.sqrt_nonneg _
    have hr_sq : r78 s ^ 2 = x78 s ^ 2 + 9 / 16 := by
      dsimp only [r78]
      rw [Real.sq_sqrt (by positivity), hy_val]
      ring
    have hq_rat : q78 s = (4 / 3 : ℝ) * (r78 s - x78 s) := by
      change y78 s / (r78 s + x78 s) = (4 / 3 : ℝ) * (r78 s - x78 s)
      rw [div_eq_iff (ne_of_gt (hC18 s)), hy_val]
      linear_combination -(4 / 3 : ℝ) * hr_sq
    rw [hq_rat]
    linarith
  have hq78_surj : Function.Surjective q78 := by
    intro q0
    let M : ℝ := max 3 (|q0| + 3)
    have hM3 : 3 ≤ M := le_max_left 3 (|q0| + 3)
    have hMq : |q0| + 3 ≤ M := le_max_right 3 (|q0| + 3)
    have hqM : |q0| ≤ q78 M := by
      have hg := hq78_growth M hM3
      have habs : 0 ≤ |q0| := abs_nonneg q0
      linarith
    have h_hi : q0 ≤ q78 M := le_trans (le_abs_self q0) hqM
    have h_lo : q78 (3 - M) ≤ q0 := by
      rw [hq78_anti M]
      have h := neg_abs_le q0
      linarith
    have h_iv := intermediate_value_Icc (by linarith : 3 - M ≤ M) hq78_smooth.continuous.continuousOn
      ⟨h_lo, h_hi⟩
    rcases h_iv with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  
  let e_ord : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective q78 hq78_mono hq78_surj
  let h_hom : ℝ ≃ₜ ℝ := e_ord.toHomeomorph
  let S_poly : ℝ → ℝ := h_hom.symm
  have h_coe : (h_hom : ℝ → ℝ) = q78 :=
    (OrderIso.coe_toHomeomorph e_ord).trans
      (StrictMono.coe_orderIsoOfSurjective q78 hq78_mono hq78_surj)
  have h_symm_coe : S_poly = (e_ord.symm : ℝ → ℝ) := OrderIso.coe_toHomeomorph_symm e_ord
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S_poly := by
    refine Homeomorph.contDiff_symm_deriv h_hom
      (f' := fun s => W78 s / (r78 s * (r78 s + x78 s)))
      (fun s => ne_of_gt (hq78_deriv_pos s)) ?_ ?_
    · intro s
      rw [h_coe]
      exact hq78_deriv s
    · rw [h_coe]
      exact hq78_smooth
  have hS_mono : StrictMono S_poly := by
    rw [h_symm_coe]
    exact e_ord.symm.strictMono
  have hS_left : ∀ s : ℝ, S_poly (q78 s) = s := by
    intro s
    change h_hom.symm (q78 s) = s
    rw [← h_coe]
    exact h_hom.symm_apply_apply s
  have hS_right : ∀ q : ℝ, q78 (S_poly q) = q := by
    intro q
    change q78 (h_hom.symm q) = q
    rw [← h_coe]
    exact h_hom.apply_symm_apply q
  have hq_62 : q78 (62 / 63) = -1 := by
    dsimp only [q78, uturnHalfTan, x78, y78]
    rw [hUV_62.1, hUV_62.2]
    have hsq : ((-1 : ℝ) + 1) ^ 2 + (-3 / 4 : ℝ) ^ 2 = (3 / 4 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hq_127 : q78 (127 / 63) = 1 := by
    have h : (127 / 63 : ℝ) = 3 - 62 / 63 := by norm_num
    rw [h, hq78_anti, hq_62]
    norm_num
  have hS_neg1 : S_poly (-1) = 62 / 63 := by
    rw [← hq_62, hS_left]
  have hS_pos1 : S_poly 1 = 127 / 63 := by
    rw [← hq_127, hS_left]
  have hS_in : S_poly (uturnHalfTan (-1 / 2) (-3 / 4)) = 58 / 63 := by
    have hq_58 : q78 (58 / 63) = uturnHalfTan (-1 / 2) (-3 / 4) := by
      dsimp only [q78, x78, y78]
      rw [hUV_58.1, hUV_58.2]
      norm_num
    rw [← hq_58, hS_left]
  have hS_out : S_poly (uturnHalfTan (-1 / 2) (3 / 4)) = 131 / 63 := by
    have hq_131 : q78 (131 / 63) = uturnHalfTan (-1 / 2) (3 / 4) := by
      dsimp only [q78, x78, y78]
      rw [hUV_131.1, hUV_131.2]
      norm_num
    rw [← hq_131, hS_left]
  have hS_collar : ∀ x : ℝ, x ≤ 0 →
      uturn78U (S_poly (uturnHalfTan x (-3 / 4))) + 1 = x ∧
      uturn78V (S_poly (uturnHalfTan x (-3 / 4))) = -3 / 4 ∧
      uturn78U (S_poly (uturnHalfTan x (3 / 4))) + 1 = x ∧
      uturn78V (S_poly (uturnHalfTan x (3 / 4))) = 3 / 4 := by
    intro x hx
    let s1 : ℝ := 1 + (8 / 63 : ℝ) * (x - 1 / 8)
    let s2 : ℝ := 2 - (8 / 63 : ℝ) * (x - 1 / 8)
    obtain ⟨hU1, hV1⟩ := hC11 s1 (by dsimp only [s1]; linarith)
    obtain ⟨hU2, hV2⟩ := hC13 s2 (by dsimp only [s2]; linarith)
    have hx1 : uturn78U s1 + 1 = x := by
      rw [hU1]
      dsimp only [s1]
      ring
    have hx2 : uturn78U s2 + 1 = x := by
      rw [hU2]
      dsimp only [s2]
      ring
    have hq1 : uturnHalfTan x (-3 / 4) = q78 s1 := by
      dsimp only [q78, x78, y78]
      rw [hx1, hV1]
    have hq2 : uturnHalfTan x (3 / 4) = q78 s2 := by
      dsimp only [q78, x78, y78]
      rw [hx2, hV2]
    rw [hq1, hq2, hS_left s1, hS_left s2]
    exact ⟨hx1, hV1, hx2, hV2⟩
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13,
    hC14, hC15, hC16, hC17, hC18, hC19,
    ⟨S_poly, hS_smooth, hS_mono, hS_left, hS_right, hS_neg1, hS_pos1, hS_in, hS_out, hS_collar⟩⟩

