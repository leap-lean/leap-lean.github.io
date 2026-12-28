import ChallengeDeps
import Mathlib
import Submission.Shared.Part03
import Submission.TraceSibling.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem moment_curve_so3_regular_poly_projection : ∀ (V : List R3) (ε_r : ℝ),
      SegmentSimple V →
      ValidRoundingRadius V ε_r →
      ∃ (Q : R3 →L[ℝ] R3) (e₃' : R3),
        let W := V.map Q
        (∀ x : R3, ‖Q x‖ = ‖x‖) ∧
        (∀ u v w : R3, det3Vec (Q u) (Q v) (Q w) = det3Vec u v w) ∧
        ‖e₃'‖ = 1 ∧
        (∀ x : R3, Q (crossR3 e₃' x) = crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) ∧
        ValidRoundingRadius W ε_r ∧
        (∀ θ : ℝ, smoothCornerRound W ε_r θ = Q (smoothCornerRound V ε_r θ)) ∧
        (∀ ε' ∈ Set.Ioc (0 : ℝ) ε_r, ∀ θ : ℝ,
          deriv (projXY ∘ smoothCornerRound W ε') θ ≠ (0, 0)) ∧
        (∀ (i j : Fin W.length),
          i.val ≠ j.val → (j.val + 1) % W.length ≠ i.val →
          projXY (W[i.val]'i.isLt) ∉
            segment ℝ (projXY (W[j.val]'j.isLt))
              (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) ∧
        (∀ (i j : Fin W.length),
          i.val ≠ j.val → (i.val + 1) % W.length ≠ j.val → (j.val + 1) % W.length ≠ i.val →
          (segment ℝ (projXY (W[i.val]'i.isLt))
              (projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∩
            segment ℝ (projXY (W[j.val]'j.isLt))
              (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))).Nonempty →
          let di := projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
            projXY (W[i.val]'i.isLt)
          let dj := projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
            projXY (W[j.val]'j.isLt)
          di.1 * dj.2 - di.2 * dj.1 ≠ 0) :=
by
  intro V ε_r hSeg hValid
  let n : ℕ := V.length
  have hn_ge3 : 3 ≤ n := hSeg.1
  have hn_pos : 0 < n := by omega
  have hn_ne : n ≠ 0 := by omega

  
  
  
  have hPillar1 : ∀ (L : List R3), ∃ (Q : R3 →L[ℝ] R3) (e₃' : R3),
      (∀ x : R3, ‖Q x‖ = ‖x‖) ∧
      (∀ u v w : R3, det3Vec (Q u) (Q v) (Q w) = det3Vec u v w) ∧
      ‖e₃'‖ = 1 ∧
      (∀ x : R3, Q (crossR3 e₃' x) = crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) ∧
      (∀ a : R3, projXY (Q a) = (0, 0) → ∃ μ : ℝ, a = μ • e₃') ∧
      (∀ a b : R3, (projXY (Q a)).1 * (projXY (Q b)).2 - (projXY (Q a)).2 * (projXY (Q b)).1 =
        inner ℝ (crossR3 a b) e₃') ∧
      (∀ w ∈ L, w ≠ 0 → inner ℝ w e₃' ≠ 0) := by
    intro L
    let ν : ℝ → R3 := fun a => BraidClosure.mkR3 a (a ^ 2) 1
    have h_inner_ν : ∀ (w : R3) (a : ℝ), inner ℝ w (ν a) = w 0 * a + w 1 * a ^ 2 + w 2 := by
      intro w a
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ν, BraidClosure.mkR3]
      ring
    have hVand : ∀ (w : R3) (a₁ a₂ a₃ : ℝ),
        a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
        inner ℝ w (ν a₁) = 0 → inner ℝ w (ν a₂) = 0 → inner ℝ w (ν a₃) = 0 → w = 0 := by
      intro w a₁ a₂ a₃ h12 h13 h23 hr1 hr2 hr3
      rw [h_inner_ν] at hr1 hr2 hr3
      have hw1_mul : (a₂ - a₁) * (a₃ - a₁) * (a₃ - a₂) * w 1 = 0 := by
        linear_combination (a₂ - a₁) * (hr3 - hr1) - (a₃ - a₁) * (hr2 - hr1)
      have hprod_ne : (a₂ - a₁) * (a₃ - a₁) * (a₃ - a₂) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h13.symm))
          (sub_ne_zero.mpr h23.symm)
      have hw1 : w 1 = 0 := (mul_eq_zero.mp hw1_mul).resolve_left hprod_ne
      have hw0_mul : (a₂ - a₁) * w 0 = 0 := by
        linear_combination (hr2 - hr1) - (a₂ ^ 2 - a₁ ^ 2) * hw1
      have hw0 : w 0 = 0 := (mul_eq_zero.mp hw0_mul).resolve_left (sub_ne_zero.mpr h12.symm)
      have hw2 : w 2 = 0 := by linear_combination hr1 - a₁ * hw0 - a₁ ^ 2 * hw1
      ext i
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
    have hCover : ∀ (M : List R3), ∃ S : List ℝ,
        ∀ α : ℝ, α ∉ S → ∀ w ∈ M, w ≠ 0 → inner ℝ w (ν α) ≠ 0 := by
      intro M
      induction M with
      | nil => exact ⟨[], by intro _ _ _ hw; cases hw⟩
      | cons w₀ M' ih =>
        rcases ih with ⟨S', hS'⟩
        by_cases hw₀ : w₀ = 0
        · refine ⟨S', ?_⟩
          intro α hα w hw hne
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact False.elim (hne hw₀)
          · exact hS' α hα w hw' hne
        · by_cases hex1 : ∃ a₁ : ℝ, inner ℝ w₀ (ν a₁) = 0
          · rcases hex1 with ⟨a₁, ha₁⟩
            by_cases hex2 : ∃ a₂ : ℝ, a₂ ≠ a₁ ∧ inner ℝ w₀ (ν a₂) = 0
            · rcases hex2 with ⟨a₂, ha₂_ne, ha₂⟩
              refine ⟨a₁ :: a₂ :: S', ?_⟩
              intro α hα w hw hne
              have hα1 : α ≠ a₁ := fun h => hα (by simp [h])
              have hα2 : α ≠ a₂ := fun h => hα (by simp [h])
              have hαS' : α ∉ S' := fun h => hα (by simp [h])
              rcases List.mem_cons.mp hw with rfl | hw'
              · intro h0
                exact hw₀ (hVand w a₁ a₂ α ha₂_ne.symm hα1.symm hα2.symm ha₁ ha₂ h0)
              · exact hS' α hαS' w hw' hne
            · refine ⟨a₁ :: S', ?_⟩
              intro α hα w hw hne
              have hα1 : α ≠ a₁ := fun h => hα (by simp [h])
              have hαS' : α ∉ S' := fun h => hα (by simp [h])
              rcases List.mem_cons.mp hw with rfl | hw'
              · intro h0
                exact hex2 ⟨α, hα1, h0⟩
              · exact hS' α hαS' w hw' hne
          · refine ⟨S', ?_⟩
            intro α hα w hw hne
            rcases List.mem_cons.mp hw with rfl | hw'
            · intro h0
              exact hex1 ⟨α, h0⟩
            · exact hS' α hα w hw' hne
    rcases hCover L with ⟨S, hS⟩
    have hFoldLt : ∀ (T : List ℝ), ∀ y ∈ T, y < T.foldr (fun x acc => max (x + 1) acc) 1 := by
      intro T
      induction T with
      | nil => intro _ hy; cases hy
      | cons x xs ih =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact lt_of_lt_of_le (lt_add_one y) (le_max_left _ _)
        · exact lt_of_lt_of_le (ih y hy') (le_max_right _ _)
    let α : ℝ := S.foldr (fun x acc => max (x + 1) acc) 1
    have hα_not_mem : α ∉ S := fun hm => lt_irrefl α (hFoldLt S α hm)
    have hα_avoid : ∀ w ∈ L, w ≠ 0 → inner ℝ w (ν α) ≠ 0 := hS α hα_not_mem

    let s₁ : ℝ := Real.sqrt (1 + α ^ 2)
    let s₃ : ℝ := Real.sqrt (1 + α ^ 2 + α ^ 4)
    have hs₁_arg : 0 < 1 + α ^ 2 := by positivity
    have hs₃_arg : 0 < 1 + α ^ 2 + α ^ 4 := by positivity
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hs₁_arg
    have hs₃_pos : 0 < s₃ := Real.sqrt_pos.mpr hs₃_arg
    have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁_pos
    have hs₃_ne : s₃ ≠ 0 := ne_of_gt hs₃_pos
    have hs₁_sq : s₁ ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (le_of_lt hs₁_arg)
    have hs₃_sq : s₃ ^ 2 = 1 + α ^ 2 + α ^ 4 := Real.sq_sqrt (le_of_lt hs₃_arg)

    let e₃' : R3 := s₃⁻¹ • ν α
    let L₀ : R3 →L[ℝ] ℝ := (-α * s₁⁻¹) • inscribedProjR3 0 + s₁⁻¹ • inscribedProjR3 1
    let L₁ : R3 →L[ℝ] ℝ :=
      (-(s₁⁻¹ * s₃⁻¹)) • inscribedProjR3 0 +
      (-α * (s₁⁻¹ * s₃⁻¹)) • inscribedProjR3 1 +
      ((α + α ^ 3) * (s₁⁻¹ * s₃⁻¹)) • inscribedProjR3 2
    let L₂ : R3 →L[ℝ] ℝ :=
      (α * s₃⁻¹) • inscribedProjR3 0 +
      (α ^ 2 * s₃⁻¹) • inscribedProjR3 1 +
      s₃⁻¹ • inscribedProjR3 2
    let Q : R3 →L[ℝ] R3 :=
      L₀.smulRight (BraidClosure.mkR3 1 0 0) +
      L₁.smulRight (BraidClosure.mkR3 0 1 0) +
      L₂.smulRight (BraidClosure.mkR3 0 0 1)

    have hProj : ∀ (j : Fin 3) (x : R3), inscribedProjR3 j x = x j := fun _ _ => rfl
    have hQ0 : ∀ x : R3, Q x 0 = s₁⁻¹ * (-α * x 0 + x 1) := by
      intro x
      simp [Q, L₀, L₁, L₂, hProj, BraidClosure.mkR3]
      ring
    have hQ1 : ∀ x : R3, Q x 1 = s₁⁻¹ * s₃⁻¹ * (-x 0 - α * x 1 + (α + α ^ 3) * x 2) := by
      intro x
      simp [Q, L₀, L₁, L₂, hProj, BraidClosure.mkR3]
      ring
    have hQ2 : ∀ x : R3, Q x 2 = s₃⁻¹ * (α * x 0 + α ^ 2 * x 1 + x 2) := by
      intro x
      simp [Q, L₀, L₁, L₂, hProj, BraidClosure.mkR3]
      ring
    have hQs0 : ∀ x : R3, s₁ * Q x 0 = -α * x 0 + x 1 := by
      intro x
      rw [hQ0 x, ← mul_assoc, mul_inv_cancel₀ hs₁_ne, one_mul]
    have hQs1 : ∀ x : R3, (s₁ * s₃) * Q x 1 = -x 0 - α * x 1 + (α + α ^ 3) * x 2 := by
      intro x
      rw [hQ1 x]
      have hmul : (s₁ * s₃) * (s₁⁻¹ * s₃⁻¹) = 1 := by
        calc (s₁ * s₃) * (s₁⁻¹ * s₃⁻¹) = (s₁ * s₁⁻¹) * (s₃ * s₃⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hs₁_ne, mul_inv_cancel₀ hs₃_ne, mul_one]
      calc (s₁ * s₃) * (s₁⁻¹ * s₃⁻¹ * (-x 0 - α * x 1 + (α + α ^ 3) * x 2))
          = ((s₁ * s₃) * (s₁⁻¹ * s₃⁻¹)) * (-x 0 - α * x 1 + (α + α ^ 3) * x 2) := by ring
        _ = -x 0 - α * x 1 + (α + α ^ 3) * x 2 := by rw [hmul, one_mul]
    have hQs2 : ∀ x : R3, s₃ * Q x 2 = α * x 0 + α ^ 2 * x 1 + x 2 := by
      intro x
      rw [hQ2 x, ← mul_assoc, mul_inv_cancel₀ hs₃_ne, one_mul]

    have hQ_norm : ∀ x : R3, ‖Q x‖ = ‖x‖ := by
      intro x
      have hsq : ‖Q x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have hscale : (s₁ ^ 2 * s₃ ^ 2) * (Q x 0 ^ 2 + Q x 1 ^ 2 + Q x 2 ^ 2) =
            (s₁ ^ 2 * s₃ ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
          calc (s₁ ^ 2 * s₃ ^ 2) * (Q x 0 ^ 2 + Q x 1 ^ 2 + Q x 2 ^ 2)
              = s₃ ^ 2 * (s₁ * Q x 0) ^ 2 + ((s₁ * s₃) * Q x 1) ^ 2 + s₁ ^ 2 * (s₃ * Q x 2) ^ 2 := by ring
            _ = (1 + α ^ 2 + α ^ 4) * (-α * x 0 + x 1) ^ 2 +
                  (-x 0 - α * x 1 + (α + α ^ 3) * x 2) ^ 2 +
                  (1 + α ^ 2) * (α * x 0 + α ^ 2 * x 1 + x 2) ^ 2 := by
                  rw [hQs0, hQs1, hQs2, hs₁_sq, hs₃_sq]
            _ = (1 + α ^ 2) * (1 + α ^ 2 + α ^ 4) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by ring
            _ = (s₁ ^ 2 * s₃ ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by rw [hs₁_sq, hs₃_sq]
        exact mul_left_cancel₀ (by positivity) hscale
      calc ‖Q x‖ = Real.sqrt (‖Q x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (‖x‖ ^ 2) := by rw [hsq]
        _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

    have hQ_inj : Function.Injective Q := by
      intro x y hxy
      have h0 : Q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hn0 : ‖x - y‖ = 0 := by rw [← hQ_norm (x - y), h0, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

    have hQ_det : ∀ u v w : R3, det3Vec (Q u) (Q v) (Q w) = det3Vec u v w := by
      intro u v w
      have hscale : (s₁ ^ 2 * s₃ ^ 2) * det3Vec (Q u) (Q v) (Q w) =
          (s₁ ^ 2 * s₃ ^ 2) * det3Vec u v w := by
        calc (s₁ ^ 2 * s₃ ^ 2) * det3Vec (Q u) (Q v) (Q w)
            = (s₁ * Q u 0) * (((s₁ * s₃) * Q v 1) * (s₃ * Q w 2) - (s₃ * Q v 2) * ((s₁ * s₃) * Q w 1)) -
              ((s₁ * s₃) * Q u 1) * ((s₁ * Q v 0) * (s₃ * Q w 2) - (s₃ * Q v 2) * (s₁ * Q w 0)) +
              (s₃ * Q u 2) * ((s₁ * Q v 0) * ((s₁ * s₃) * Q w 1) - ((s₁ * s₃) * Q v 1) * (s₁ * Q w 0)) := by
                unfold det3Vec; ring
          _ = (1 + α ^ 2) * (1 + α ^ 2 + α ^ 4) * det3Vec u v w := by
                rw [hQs0, hQs0, hQs0, hQs1, hQs1, hQs1, hQs2, hQs2, hQs2]
                unfold det3Vec; ring
          _ = (s₁ ^ 2 * s₃ ^ 2) * det3Vec u v w := by rw [hs₁_sq, hs₃_sq]
      exact mul_left_cancel₀ (by positivity) hscale

    have he₃_coords : e₃' 0 = s₃⁻¹ * α ∧ e₃' 1 = s₃⁻¹ * α ^ 2 ∧ e₃' 2 = s₃⁻¹ := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [e₃', ν, BraidClosure.mkR3]

    have he₃_norm : ‖e₃'‖ = 1 := by
      have hsq : ‖e₃'‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, he₃_coords.1, he₃_coords.2.1, he₃_coords.2.2]
        have hscale : s₃ ^ 2 * ((s₃⁻¹ * α) ^ 2 + (s₃⁻¹ * α ^ 2) ^ 2 + s₃⁻¹ ^ 2) = s₃ ^ 2 * 1 := by
          calc s₃ ^ 2 * ((s₃⁻¹ * α) ^ 2 + (s₃⁻¹ * α ^ 2) ^ 2 + s₃⁻¹ ^ 2)
              = (s₃ * s₃⁻¹) ^ 2 * (1 + α ^ 2 + α ^ 4) := by ring
            _ = s₃ ^ 2 * 1 := by rw [mul_inv_cancel₀ hs₃_ne, hs₃_sq]; ring
        exact mul_left_cancel₀ (by positivity) hscale
      calc ‖e₃'‖ = Real.sqrt (‖e₃'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = 1 := by rw [hsq, Real.sqrt_one]

    have hQe₃ : Q e₃' = BraidClosure.mkR3 0 0 1 := by
      ext i
      fin_cases i
      · change Q e₃' 0 = (BraidClosure.mkR3 0 0 1) 0
        have hrhs : (BraidClosure.mkR3 0 0 1) 0 = 0 := by simp [BraidClosure.mkR3]
        rw [hQ0 e₃', he₃_coords.1, he₃_coords.2.1, hrhs]
        ring
      · change Q e₃' 1 = (BraidClosure.mkR3 0 0 1) 1
        have hrhs : (BraidClosure.mkR3 0 0 1) 1 = 0 := by simp [BraidClosure.mkR3]
        rw [hQ1 e₃', he₃_coords.1, he₃_coords.2.1, he₃_coords.2.2, hrhs]
        ring
      · change Q e₃' 2 = (BraidClosure.mkR3 0 0 1) 2
        have hrhs : (BraidClosure.mkR3 0 0 1) 2 = 1 := by simp [BraidClosure.mkR3]
        have h2 : s₃ * Q e₃' 2 = s₃ * 1 := by
          rw [hQs2 e₃', he₃_coords.1, he₃_coords.2.1, he₃_coords.2.2]
          calc α * (s₃⁻¹ * α) + α ^ 2 * (s₃⁻¹ * α ^ 2) + s₃⁻¹
              = s₃⁻¹ * (1 + α ^ 2 + α ^ 4) := by ring
            _ = s₃⁻¹ * s₃ ^ 2 := by rw [hs₃_sq]
            _ = (s₃⁻¹ * s₃) * s₃ := by ring
            _ = s₃ * 1 := by rw [inv_mul_cancel₀ hs₃_ne]; ring
        rw [hrhs]
        exact mul_left_cancel₀ hs₃_ne h2

    have hQ_cross : ∀ x : R3, Q (crossR3 e₃' x) = crossR3 (BraidClosure.mkR3 0 0 1) (Q x) := by
      intro x
      have hc0 : (crossR3 e₃' x) 0 = s₃⁻¹ * (α ^ 2 * x 2 - x 1) := by
        simp [crossR3, BraidClosure.mkR3, he₃_coords.2.1, he₃_coords.2.2]; ring
      have hc1 : (crossR3 e₃' x) 1 = s₃⁻¹ * (x 0 - α * x 2) := by
        simp [crossR3, BraidClosure.mkR3, he₃_coords.1, he₃_coords.2.2]; ring
      have hc2 : (crossR3 e₃' x) 2 = s₃⁻¹ * (α * x 1 - α ^ 2 * x 0) := by
        simp [crossR3, BraidClosure.mkR3, he₃_coords.1, he₃_coords.2.1]; ring
      ext i
      fin_cases i
      · change Q (crossR3 e₃' x) 0 = (crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) 0
        have hrhs : (crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) 0 = -(Q x 1) := by
          simp [crossR3, BraidClosure.mkR3]
        rw [hQ0, hc0, hc1, hrhs, hQ1 x]
        ring
      · change Q (crossR3 e₃' x) 1 = (crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) 1
        have hrhs : (crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) 1 = Q x 0 := by
          simp [crossR3, BraidClosure.mkR3]
        have hmul : (s₁ * s₃ ^ 2) * Q (crossR3 e₃' x) 1 = (s₁ * s₃ ^ 2) * Q x 0 := by
          calc (s₁ * s₃ ^ 2) * Q (crossR3 e₃' x) 1
              = s₃ * ((s₁ * s₃) * Q (crossR3 e₃' x) 1) := by ring
            _ = s₃ * (- (s₃⁻¹ * (α ^ 2 * x 2 - x 1)) - α * (s₃⁻¹ * (x 0 - α * x 2)) +
                  (α + α ^ 3) * (s₃⁻¹ * (α * x 1 - α ^ 2 * x 0))) := by
                  rw [hQs1, hc0, hc1, hc2]
            _ = (s₃ * s₃⁻¹) * ((1 + α ^ 2 + α ^ 4) * (-α * x 0 + x 1)) := by ring
            _ = s₃ ^ 2 * (s₁ * Q x 0) := by rw [mul_inv_cancel₀ hs₃_ne, one_mul, ← hs₃_sq, hQs0]
            _ = (s₁ * s₃ ^ 2) * Q x 0 := by ring
        rw [hrhs]
        exact mul_left_cancel₀ (by positivity) hmul
      · change Q (crossR3 e₃' x) 2 = (crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) 2
        have hrhs : (crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) 2 = 0 := by
          simp [crossR3, BraidClosure.mkR3]
        rw [hQ2, hc0, hc1, hc2, hrhs]
        ring

    have hKer : ∀ a : R3, projXY (Q a) = (0, 0) → ∃ μ : ℝ, a = μ • e₃' := by
      intro a ha
      have ha0 : Q a 0 = 0 := congrArg Prod.fst ha
      have ha1 : Q a 1 = 0 := congrArg Prod.snd ha
      refine ⟨Q a 2, hQ_inj ?_⟩
      rw [map_smul, hQe₃]
      ext i
      fin_cases i
      · simp [BraidClosure.mkR3, ha0]
      · simp [BraidClosure.mkR3, ha1]
      · simp [BraidClosure.mkR3]

    have hDet2 : ∀ a b : R3,
        (projXY (Q a)).1 * (projXY (Q b)).2 - (projXY (Q a)).2 * (projXY (Q b)).1 =
          inner ℝ (crossR3 a b) e₃' := by
      intro a b
      have h1 : (projXY (Q a)).1 * (projXY (Q b)).2 - (projXY (Q a)).2 * (projXY (Q b)).1 =
          det3Vec (Q a) (Q b) (BraidClosure.mkR3 0 0 1) := by
        simp [projXY, det3Vec, BraidClosure.mkR3]
      rw [h1, ← hQe₃, hQ_det a b e₃', PiLp.inner_apply, Fin.sum_univ_three]
      simp [det3Vec, crossR3, BraidClosure.mkR3]
      ring

    have hAvoid_e₃ : ∀ w ∈ L, w ≠ 0 → inner ℝ w e₃' ≠ 0 := by
      intro w hw_mem hw_ne
      change inner ℝ w (s₃⁻¹ • ν α) ≠ 0
      rw [inner_smul_right]
      exact mul_ne_zero (inv_ne_zero hs₃_ne) (hα_avoid w hw_mem hw_ne)

    exact ⟨Q, e₃', hQ_norm, hQ_det, he₃_norm, hQ_cross, hKer, hDet2, hAvoid_e₃⟩

  
  
  
  have hPillar2 : ∀ (W : List R3) (ε' : ℝ) (θ : ℝ),
      3 ≤ W.length → 0 < ε' → ε' ≤ 1 / 4 →
      ∃ (k : Fin W.length) (t₀ : ℝ),
        t₀ ∈ Set.Icc (0 : ℝ) 1 ∧
        HasDerivAt (smoothCornerRound W ε')
          (((W.length : ℝ) / (2 * Real.pi)) •
            ((1 - t₀) • (W[k.val]'k.isLt -
                W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) +
             t₀ • (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
                W[k.val]'k.isLt))) θ := by
    intro W ε' θ hW_len hε'_pos hε'_le
    let mW : ℕ := W.length
    have hmW_pos : 0 < mW := by omega
    have hε'_ne : ε' ≠ 0 := ne_of_gt hε'_pos
    have hε'_not_le0 : ¬ (ε' ≤ 0) := not_le.mpr hε'_pos

    let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      (contDiff_const.mul (hSymm_smooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
        contDiff_const
    have hg_cont : Continuous g := hg_smooth.continuous
    have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (g w) w := by
      intro w
      unfold smoothAbsUnit
      exact (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (-1) w)
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
        hg_cont.continuousAt).const_add 1
    have hg_bounds : ∀ σ : ℝ, -1 ≤ g σ ∧ g σ ≤ 1 := by
      intro σ
      dsimp [g, symmStep]
      have h0a : 0 ≤ Real.smoothTransition ((σ + 1) / 2) := Real.smoothTransition.nonneg _
      have h1a : Real.smoothTransition ((σ + 1) / 2) ≤ 1 := Real.smoothTransition.le_one _
      have h0b : 0 ≤ Real.smoothTransition (1 - (σ + 1) / 2) := Real.smoothTransition.nonneg _
      have h1b : Real.smoothTransition (1 - (σ + 1) / 2) ≤ 1 := Real.smoothTransition.le_one _
      exact ⟨by linarith, by linarith⟩
    have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
      intro σ
      dsimp [g, symmStep]
      have harg1 : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
      have harg2 : 1 - (1 - (σ + 1) / 2) = (σ + 1) / 2 := by ring
      rw [harg1, harg2]
      ring
    have hg_int_zero : intervalIntegral g (-1) 1 MeasureTheory.volume = 0 := by
      have hcomp : intervalIntegral (fun x => g (-x)) (-1) 1 MeasureTheory.volume =
          intervalIntegral g (-(1 : ℝ)) (-(-1 : ℝ)) MeasureTheory.volume :=
        intervalIntegral.integral_comp_neg g
      have hneg_eq : intervalIntegral (fun x => g (-x)) (-1) 1 MeasureTheory.volume =
          -intervalIntegral g (-1) 1 MeasureTheory.volume := by
        have hfun : (fun x => g (-x)) = (fun x => -g x) := funext hg_odd
        rw [hfun, intervalIntegral.integral_neg]
      have hlim : (-(1 : ℝ)) = -1 ∧ (-(-1 : ℝ)) = 1 := by constructor <;> norm_num
      rw [hlim.1, hlim.2, hneg_eq] at hcomp
      linarith
    have hSAU_left : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      unfold smoothAbsUnit
      have hcongr : Set.EqOn g (fun _ => (-1 : ℝ)) (Set.uIcc (-1) w) := by
        intro σ hσ
        rw [Set.uIcc_of_ge (by linarith)] at hσ
        dsimp [g, symmStep]
        have hle0 : (σ + 1) / 2 ≤ 0 := by linarith [hσ.2]
        have hge1 : 1 ≤ 1 - (σ + 1) / 2 := by linarith [hσ.2]
        rw [Real.smoothTransition.zero_of_nonpos hle0, Real.smoothTransition.one_of_one_le hge1]
        norm_num
      change 1 + intervalIntegral g (-1) w MeasureTheory.volume = -w
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have hSAU_right : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      unfold smoothAbsUnit
      change 1 + intervalIntegral g (-1) w MeasureTheory.volume = w
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-1) 1) (hg_cont.intervalIntegrable 1 w),
        hg_int_zero, zero_add]
      have hcongr : Set.EqOn g (fun _ => (1 : ℝ)) (Set.uIcc 1 w) := by
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        dsimp [g, symmStep]
        have hge1 : 1 ≤ (σ + 1) / 2 := by linarith [hσ.1]
        have hle0 : 1 - (σ + 1) / 2 ≤ 0 := by linarith [hσ.1]
        rw [Real.smoothTransition.one_of_one_le hge1, Real.smoothTransition.zero_of_nonpos hle0]
        norm_num
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

    let c_spd : ℝ := (mW : ℝ) / (2 * Real.pi)
    let s : ℝ → ℝ := fun τ => (mW : ℝ) * τ / (2 * Real.pi)
    have hs_eq : ∀ τ : ℝ, s τ = c_spd * τ := fun τ => by dsimp [s, c_spd]; ring
    have hs_cont : Continuous s := by
      have hfun : s = fun τ => c_spd * τ := funext hs_eq
      rw [hfun]
      exact continuous_const.mul continuous_id
    have hs_deriv : ∀ τ : ℝ, HasDerivAt s c_spd τ := by
      intro τ
      have hfun : s = fun x => c_spd * x := funext hs_eq
      rw [hfun]
      simpa using (hasDerivAt_id τ).const_mul c_spd

    let s₀ : ℝ := s θ
    let m₀ : ℤ := Int.floor s₀
    have hm₀_le : (m₀ : ℝ) ≤ s₀ := Int.floor_le s₀
    have hs₀_lt : s₀ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one s₀

    by_cases hRegA : s₀ - (m₀ : ℝ) < 3 / 8 ∨ 5 / 8 < s₀ - (m₀ : ℝ)
    · 
      let k₀ : ℤ := if s₀ - (m₀ : ℝ) < 3 / 8 then m₀ else m₀ + 1
      have hk₀_dist : |s₀ - (k₀ : ℝ)| < 3 / 8 := by
        dsimp [k₀]
        split_ifs with hlt
        · rw [abs_lt]; exact ⟨by linarith, hlt⟩
        · rcases hRegA with h1 | h2
          · exact False.elim (hlt h1)
          · push_cast; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      let U_A : Set ℝ := {τ : ℝ | |s τ - (k₀ : ℝ)| < 7 / 16}
      have hUA_open : IsOpen U_A :=
        isOpen_lt ((hs_cont.sub continuous_const).abs) continuous_const
      have hθ_UA : θ ∈ U_A := by
        show |s₀ - (k₀ : ℝ)| < 7 / 16
        linarith
      have hr0 : 0 ≤ k₀ % (mW : ℤ) := Int.emod_nonneg k₀ (by positivity)
      have hr_lt : k₀ % (mW : ℤ) < (mW : ℤ) := Int.emod_lt_of_pos k₀ (by positivity)
      let idx : ℕ := (k₀ % (mW : ℤ)).toNat
      have hidx_cast : (idx : ℤ) = k₀ % (mW : ℤ) := Int.toNat_of_nonneg hr0
      have hidx_lt : idx < mW := by omega
      have hidx_mod : (k₀ % (mW : ℤ)).toNat % mW = idx := Nat.mod_eq_of_lt hidx_lt
      let k_fin : Fin W.length := ⟨idx, hidx_lt⟩
      let d_in : R3 := W[k_fin.val]'k_fin.isLt -
        W[(k_fin.val + W.length - 1) % W.length]'(Nat.mod_lt _ hmW_pos)
      let d_out : R3 := W[(k_fin.val + 1) % W.length]'(Nat.mod_lt _ hmW_pos) -
        W[k_fin.val]'k_fin.isLt
      let w₀ : ℝ := (s₀ - (k₀ : ℝ)) / ε'
      let t₀ : ℝ := (1 + g w₀) / 2
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [t₀]
        obtain ⟨hlo, hhi⟩ := hg_bounds w₀
        exact ⟨by linarith, by linarith⟩
      let F_A : ℝ → R3 := fun τ =>
        W[k_fin.val]'k_fin.isLt +
          ((s τ - (k₀ : ℝ)) / 2) • (d_in + d_out) +
          ((ε' * smoothAbsUnit ((s τ - (k₀ : ℝ)) / ε')) / 2) • (d_out - d_in)
      have hW_ne : W.length ≠ 0 := by omega
      have hEqOnA : ∀ τ ∈ U_A, smoothCornerRound W ε' τ = F_A τ := by
        intro τ hτ
        have hτ_abs : |s τ - (k₀ : ℝ)| < 7 / 16 := hτ
        rw [abs_lt] at hτ_abs
        have hfl : Int.floor (s τ + 1 / 2) = k₀ := by
          rw [Int.floor_eq_iff]
          exact ⟨by linarith, by linarith⟩
        unfold smoothCornerRound
        simp only [hW_ne, ↓reduceDIte]
        change (let k : ℤ := Int.floor (s τ + 1 / 2)
          let u : ℝ := s τ - (k : ℝ)
          let idx' : ℕ := (k % (mW : ℤ)).toNat
          let v_prev : R3 := W[(idx' + mW - 1) % mW]'(Nat.mod_lt _ hmW_pos)
          let v_curr : R3 := W[idx' % mW]'(Nat.mod_lt _ hmW_pos)
          let v_next : R3 := W[(idx' + 1) % mW]'(Nat.mod_lt _ hmW_pos)
          v_curr + (u / 2) • ((v_curr - v_prev) + (v_next - v_curr)) +
            (smoothAbs ε' u / 2) • ((v_next - v_curr) - (v_curr - v_prev))) = F_A τ
        rw [hfl]
        dsimp only [F_A, d_in, d_out, k_fin, smoothAbs]
        simp only [hε'_not_le0, ↓reduceIte, hidx_mod]
        rfl
      have hEvEqA : smoothCornerRound W ε' =ᶠ[nhds θ] F_A :=
        Filter.eventuallyEq_of_mem (hUA_open.mem_nhds hθ_UA) hEqOnA
      have hu_deriv : HasDerivAt (fun τ => s τ - (k₀ : ℝ)) c_spd θ :=
        (hs_deriv θ).sub_const (k₀ : ℝ)
      have hu2_deriv : HasDerivAt (fun τ => (s τ - (k₀ : ℝ)) / 2) (c_spd / 2) θ :=
        hu_deriv.div_const 2
      have hw_deriv : HasDerivAt (fun τ => (s τ - (k₀ : ℝ)) / ε') (c_spd / ε') θ :=
        hu_deriv.div_const ε'
      have hsau_comp : HasDerivAt (fun τ => smoothAbsUnit ((s τ - (k₀ : ℝ)) / ε'))
          (g w₀ * (c_spd / ε')) θ :=
        HasDerivAt.comp (h₂ := smoothAbsUnit) (h := fun τ => (s τ - (k₀ : ℝ)) / ε')
          θ (hSAU_deriv w₀) hw_deriv
      have hsa2_deriv : HasDerivAt
          (fun τ => (ε' * smoothAbsUnit ((s τ - (k₀ : ℝ)) / ε')) / 2)
          ((ε' * (g w₀ * (c_spd / ε'))) / 2) θ :=
        (hsau_comp.const_mul ε').div_const 2
      have hFA_deriv : HasDerivAt F_A
          ((c_spd / 2) • (d_in + d_out) + ((ε' * (g w₀ * (c_spd / ε'))) / 2) • (d_out - d_in)) θ :=
        ((hu2_deriv.smul_const (d_in + d_out)).const_add
          (W[k_fin.val]'k_fin.isLt)).add (hsa2_deriv.smul_const (d_out - d_in))
      have hVecEqA :
          (c_spd / 2) • (d_in + d_out) + ((ε' * (g w₀ * (c_spd / ε'))) / 2) • (d_out - d_in) =
          c_spd • ((1 - t₀) • d_in + t₀ • d_out) := by
        have hsc : (ε' * (g w₀ * (c_spd / ε'))) / 2 = c_spd * g w₀ / 2 := by
          field_simp [hε'_ne]
        rw [hsc]
        ext i
        simp [t₀]
        ring
      rw [hVecEqA] at hFA_deriv
      exact ⟨k_fin, t₀, ht₀_mem, hEvEqA.hasDerivAt_iff.mpr hFA_deriv⟩
    · 
      rw [not_or, not_lt, not_lt] at hRegA
      let U_B : Set ℝ := {τ : ℝ | (m₀ : ℝ) + 5 / 16 < s τ ∧ s τ < (m₀ : ℝ) + 11 / 16}
      have hUB_open : IsOpen U_B :=
        (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
      have hθ_UB : θ ∈ U_B := ⟨by show (m₀ : ℝ) + 5 / 16 < s₀; linarith,
        by show s₀ < (m₀ : ℝ) + 11 / 16; linarith⟩
      have hr0 : 0 ≤ m₀ % (mW : ℤ) := Int.emod_nonneg m₀ (by positivity)
      have hr_lt : m₀ % (mW : ℤ) < (mW : ℤ) := Int.emod_lt_of_pos m₀ (by positivity)
      let idx₀ : ℕ := (m₀ % (mW : ℤ)).toNat
      have hidx₀_cast : (idx₀ : ℤ) = m₀ % (mW : ℤ) := Int.toNat_of_nonneg hr0
      have hidx₀_lt : idx₀ < mW := by omega
      have hidx₀_mod : (m₀ % (mW : ℤ)).toNat % mW = idx₀ := Nat.mod_eq_of_lt hidx₀_lt
      let k_fin : Fin W.length := ⟨idx₀, hidx₀_lt⟩
      let v₀ : R3 := W[idx₀]'hidx₀_lt
      let v₁ : R3 := W[(idx₀ + 1) % mW]'(Nat.mod_lt _ hmW_pos)
      let d_in : R3 := W[k_fin.val]'k_fin.isLt -
        W[(k_fin.val + W.length - 1) % W.length]'(Nat.mod_lt _ hmW_pos)
      let d_out : R3 := v₁ - v₀
      let F_B : ℝ → R3 := fun τ => v₀ + (s τ - (m₀ : ℝ)) • d_out
      have hW_ne : W.length ≠ 0 := by omega
      have hEqOnB : ∀ τ ∈ U_B, smoothCornerRound W ε' τ = F_B τ := by
        intro τ ⟨hτ_lo, hτ_hi⟩
        unfold smoothCornerRound
        simp only [hW_ne, ↓reduceDIte]
        change (let k : ℤ := Int.floor (s τ + 1 / 2)
          let u : ℝ := s τ - (k : ℝ)
          let idx' : ℕ := (k % (mW : ℤ)).toNat
          let v_prev : R3 := W[(idx' + mW - 1) % mW]'(Nat.mod_lt _ hmW_pos)
          let v_curr : R3 := W[idx' % mW]'(Nat.mod_lt _ hmW_pos)
          let v_next : R3 := W[(idx' + 1) % mW]'(Nat.mod_lt _ hmW_pos)
          v_curr + (u / 2) • ((v_curr - v_prev) + (v_next - v_curr)) +
            (smoothAbs ε' u / 2) • ((v_next - v_curr) - (v_curr - v_prev))) = F_B τ
        by_cases hhalf : s τ < (m₀ : ℝ) + 1 / 2
        · have hfl : Int.floor (s τ + 1 / 2) = m₀ := by
            rw [Int.floor_eq_iff]
            exact ⟨by linarith, by linarith⟩
          rw [hfl]
          have hw_ge1 : 1 ≤ (s τ - (m₀ : ℝ)) / ε' := by
            rw [le_div_iff₀ hε'_pos]
            linarith
          have hsa_eq : smoothAbs ε' (s τ - (m₀ : ℝ)) = s τ - (m₀ : ℝ) := by
            dsimp [smoothAbs]
            simp only [hε'_not_le0, ↓reduceIte]
            rw [hSAU_right _ hw_ge1, mul_div_cancel₀ _ hε'_ne]
          dsimp only [F_B, v₀, v₁, d_out]
          rw [hsa_eq]
          simp only [hidx₀_mod]
          ext i
          simp
          ring
        · have hfl : Int.floor (s τ + 1 / 2) = m₀ + 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            exact ⟨by linarith, by linarith⟩
          rw [hfl]
          let idx₁ : ℕ := ((m₀ + 1) % (mW : ℤ)).toNat
          have h1_mod : (1 : ℤ) % (mW : ℤ) = 1 :=
            Int.emod_eq_of_lt (by norm_num) (by omega)
          have hm1_mod : (m₀ + 1) % (mW : ℤ) = ((idx₀ : ℤ) + 1) % (mW : ℤ) := by
            rw [Int.add_emod, ← hidx₀_cast, h1_mod]
          have hidx₁_eq : idx₁ = (idx₀ + 1) % mW ∧ (idx₁ + mW - 1) % mW = idx₀ := by
            by_cases hlast : idx₀ + 1 < mW
            · have hm1_val : (m₀ + 1) % (mW : ℤ) = ((idx₀ + 1 : ℕ) : ℤ) := by
                rw [hm1_mod]
                exact Int.emod_eq_of_lt (by positivity) (by omega)
              have hi1 : idx₁ = idx₀ + 1 := by
                dsimp [idx₁]
                rw [hm1_val]
                exact Int.toNat_natCast (idx₀ + 1)
              refine ⟨?_, ?_⟩
              · rw [hi1, Nat.mod_eq_of_lt hlast]
              · rw [hi1]
                have hsum : idx₀ + 1 + mW - 1 = idx₀ + mW := by omega
                rw [hsum, Nat.add_mod_right, hidx₀_mod]
            · have hlast_eq : idx₀ + 1 = mW := by omega
              have hm1_val : (m₀ + 1) % (mW : ℤ) = 0 := by
                rw [hm1_mod]
                have hcast_eq : (idx₀ : ℤ) + 1 = (mW : ℤ) := by exact_mod_cast hlast_eq
                rw [hcast_eq, Int.emod_self]
              have hi1 : idx₁ = 0 := by
                dsimp [idx₁]
                rw [hm1_val]
                rfl
              refine ⟨?_, ?_⟩
              · rw [hi1, hlast_eq, Nat.mod_self]
              · rw [hi1]
                have hsub : 0 + mW - 1 = idx₀ := by omega
                rw [hsub, hidx₀_mod]
          have hidx₁_lt : idx₁ < mW := by
            rw [hidx₁_eq.1]
            exact Nat.mod_lt _ hmW_pos
          have hidx₁_mod : idx₁ % mW = (idx₀ + 1) % mW := by
            rw [Nat.mod_eq_of_lt hidx₁_lt, hidx₁_eq.1]
          have hw_le_neg1 : (s τ - ((m₀ + 1 : ℤ) : ℝ)) / ε' ≤ -1 := by
            rw [div_le_iff₀ hε'_pos]
            push_cast
            linarith
          have hsa_eq : smoothAbs ε' (s τ - ((m₀ + 1 : ℤ) : ℝ)) = -(s τ - ((m₀ + 1 : ℤ) : ℝ)) := by
            dsimp [smoothAbs]
            simp only [hε'_not_le0, ↓reduceIte]
            rw [hSAU_left _ hw_le_neg1, mul_neg, mul_div_cancel₀ _ hε'_ne]
          dsimp only [F_B, v₀, v₁, d_out]
          rw [hsa_eq]
          change W[idx₁ % mW]'(Nat.mod_lt _ hmW_pos) +
              ((s τ - ((m₀ + 1 : ℤ) : ℝ)) / 2) •
                ((W[idx₁ % mW]'(Nat.mod_lt _ hmW_pos) -
                    W[(idx₁ + mW - 1) % mW]'(Nat.mod_lt _ hmW_pos)) +
                 (W[(idx₁ + 1) % mW]'(Nat.mod_lt _ hmW_pos) -
                    W[idx₁ % mW]'(Nat.mod_lt _ hmW_pos))) +
              (-(s τ - ((m₀ + 1 : ℤ) : ℝ)) / 2) •
                ((W[(idx₁ + 1) % mW]'(Nat.mod_lt _ hmW_pos) -
                    W[idx₁ % mW]'(Nat.mod_lt _ hmW_pos)) -
                 (W[idx₁ % mW]'(Nat.mod_lt _ hmW_pos) -
                    W[(idx₁ + mW - 1) % mW]'(Nat.mod_lt _ hmW_pos))) =
              W[idx₀]'hidx₀_lt + (s τ - (m₀ : ℝ)) •
                (W[(idx₀ + 1) % mW]'(Nat.mod_lt _ hmW_pos) - W[idx₀]'hidx₀_lt)
          have hcurr_eq : W[idx₁ % mW]'(Nat.mod_lt _ hmW_pos) =
              W[(idx₀ + 1) % mW]'(Nat.mod_lt _ hmW_pos) := by
            simp only [hidx₁_mod]
          have hprev_eq : W[(idx₁ + mW - 1) % mW]'(Nat.mod_lt _ hmW_pos) =
              W[idx₀]'hidx₀_lt := by
            simp only [hidx₁_eq.2]
          rw [hcurr_eq, hprev_eq]
          push_cast
          ext i
          simp
          ring
      have hEvEqB : smoothCornerRound W ε' =ᶠ[nhds θ] F_B :=
        Filter.eventuallyEq_of_mem (hUB_open.mem_nhds hθ_UB) hEqOnB
      have hFB_deriv : HasDerivAt F_B (c_spd • d_out) θ := by
        unfold F_B
        exact (((hs_deriv θ).sub_const (m₀ : ℝ)).smul_const d_out).const_add v₀
      have hVecEqB : c_spd • d_out = c_spd • ((1 - (1 : ℝ)) • d_in + (1 : ℝ) • d_out) := by
        simp
      rw [hVecEqB] at hFB_deriv
      exact ⟨k_fin, 1, ⟨by norm_num, by norm_num⟩, hEvEqB.hasDerivAt_iff.mpr hFB_deriv⟩

  
  
  
  let perpNonzero : R3 → R3 := fun d =>
    if d 0 = 0 ∧ d 1 = 0 then BraidClosure.mkR3 1 0 0
    else BraidClosure.mkR3 (-(d 1)) (d 0) 0
  have hPerp_ne : ∀ d : R3, d ≠ 0 → perpNonzero d ≠ 0 := by
    intro d _hd h0
    dsimp [perpNonzero] at h0
    split_ifs at h0 with h01
    · have hc := congrFun (congrArg WithLp.ofLp h0) 0
      simp [BraidClosure.mkR3] at hc
    · have hc0 := congrFun (congrArg WithLp.ofLp h0) 0
      have hc1 := congrFun (congrArg WithLp.ofLp h0) 1
      simp [BraidClosure.mkR3] at hc0 hc1
      exact h01 ⟨hc1, hc0⟩
  have hPerp_orth : ∀ d : R3, inner ℝ (perpNonzero d) d = 0 := by
    intro d
    dsimp [perpNonzero]
    split_ifs with h01
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3, h01.1]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
      ring

  let edgeVec : Fin n → R3 := fun j =>
    V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[j.val]'j.isLt
  let prevEdgeVec : Fin n → R3 := fun k =>
    V[k.val]'k.isLt - V[(k.val + n - 1) % n]'(Nat.mod_lt _ hn_pos)
  let finN : List (Fin n) := List.finRange n
  let L₁ : List R3 := finN.map (fun j => perpNonzero (edgeVec j))
  let L₂ : List R3 := finN.map (fun k => crossR3 (prevEdgeVec k) (edgeVec k))
  let L₃ : List R3 := finN.flatMap (fun i =>
    finN.map (fun j => crossR3 (V[i.val]'i.isLt - V[j.val]'j.isLt) (edgeVec j)))
  let L₄ : List R3 := finN.flatMap (fun i =>
    finN.map (fun j => crossR3 (edgeVec i) (edgeVec j)))
  let L : List R3 := L₁ ++ L₂ ++ L₃ ++ L₄

  obtain ⟨Q, e₃', hQ_norm, hQ_det, he₃_norm, hQ_cross, hKer, hDet2, hAvoid⟩ := hPillar1 L

  have hEdge_ne : ∀ j : Fin n, edgeVec j ≠ 0 := by
    intro j h0
    exact hSeg.2.1 j (sub_eq_zero.mp h0).symm
  have hNoPar : ∀ j : Fin n, ∀ μ : ℝ, edgeVec j ≠ μ • e₃' := by
    intro j μ hpar
    have hμ_ne : μ ≠ 0 := by
      intro hμ0
      rw [hμ0, zero_smul] at hpar
      exact hEdge_ne j hpar
    have hp_mem : perpNonzero (edgeVec j) ∈ L := by
      simp only [L, List.mem_append]
      left; left; left
      exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hp_avoid : inner ℝ (perpNonzero (edgeVec j)) e₃' ≠ 0 :=
      hAvoid _ hp_mem (hPerp_ne (edgeVec j) (hEdge_ne j))
    have horth : μ * inner ℝ (perpNonzero (edgeVec j)) e₃' = 0 := by
      calc μ * inner ℝ (perpNonzero (edgeVec j)) e₃'
          = inner ℝ (perpNonzero (edgeVec j)) (μ • e₃') := (inner_smul_right _ _ _).symm
        _ = inner ℝ (perpNonzero (edgeVec j)) (edgeVec j) := by rw [← hpar]
        _ = 0 := hPerp_orth (edgeVec j)
    exact mul_ne_zero hμ_ne hp_avoid horth
  have hCornerAvoid : ∀ k : Fin n,
      crossR3 (prevEdgeVec k) (edgeVec k) ≠ 0 →
      inner ℝ (crossR3 (prevEdgeVec k) (edgeVec k)) e₃' ≠ 0 := by
    intro k hne
    apply hAvoid _ _ hne
    simp only [L, List.mem_append]
    left; left; right
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hVertEdgeAvoid : ∀ (i j : Fin n),
      crossR3 (V[i.val]'i.isLt - V[j.val]'j.isLt) (edgeVec j) ≠ 0 →
      inner ℝ (crossR3 (V[i.val]'i.isLt - V[j.val]'j.isLt) (edgeVec j)) e₃' ≠ 0 := by
    intro i j hne
    apply hAvoid _ _ hne
    simp only [L, List.mem_append]
    left; right
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have hEdgeEdgeAvoid : ∀ (i j : Fin n),
      crossR3 (edgeVec i) (edgeVec j) ≠ 0 →
      inner ℝ (crossR3 (edgeVec i) (edgeVec j)) e₃' ≠ 0 := by
    intro i j hne
    apply hAvoid _ _ hne
    simp only [L, List.mem_append]
    right
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

  
  
  
  let W : List R3 := V.map Q
  have hW_len : W.length = n := by simp [W, n]

  have hLagrange : ∀ (u v : R3), crossR3 u v = 0 → v ≠ 0 → ∃ c : ℝ, u = c • v := by
    intro u v hcr hv_ne
    let w : R3 := (‖v‖ ^ 2) • u - (inner ℝ u v) • v
    have hw_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 * ‖crossR3 u v‖ ^ 2 := by
      dsimp only [w]
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp [crossR3, BraidClosure.mkR3]
      ring
    rw [hcr, norm_zero] at hw_sq
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hw_sq))
    have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    refine ⟨inner ℝ u v / ‖v‖ ^ 2, ?_⟩
    have h_eq : (‖v‖ ^ 2) • u = (inner ℝ u v) • v := sub_eq_zero.mp hw0
    calc u = (‖v‖ ^ 2)⁻¹ • ((‖v‖ ^ 2) • u) := by
            rw [smul_smul, inv_mul_cancel₀ hv_sq_ne, one_smul]
      _ = (inner ℝ u v / ‖v‖ ^ 2) • v := by
            rw [h_eq, smul_smul, div_eq_mul_inv, mul_comm]

  have hProjEdge_ne : ∀ j : Fin n, projXY (Q (edgeVec j)) ≠ (0, 0) := by
    intro j h0
    rcases hKer (edgeVec j) h0 with ⟨μ, hμ⟩
    exact hNoPar j μ hμ

  have hCrossSpanZero : ∀ (d : R3) (a μ : ℝ),
      inner ℝ (crossR3 (a • d + μ • e₃') d) e₃' = 0 := by
    intro d a μ
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3]
    ring

  have hProj_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := fun _ _ => rfl
  have hProj_sub : ∀ x y : R3, projXY (x - y) = projXY x - projXY y := fun _ _ => rfl
  have hProj_smul : ∀ (c : ℝ) (x : R3), projXY (c • x) = c • projXY x := fun _ _ => rfl

  
  have hConvVel_ne : ∀ (k : Fin W.length) (t₀ : ℝ),
      t₀ ∈ Set.Icc (0 : ℝ) 1 →
      projXY ((1 - t₀) • (W[k.val]'k.isLt -
          W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) +
        t₀ • (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
          W[k.val]'k.isLt)) ≠ (0, 0) := by
    intro k t₀ ht₀ h0
    let k' : Fin n := ⟨k.val, by simpa [W, n] using k.isLt⟩
    let prev_val : ℕ := (k'.val + n - 1) % n
    have hprev_lt : prev_val < n := Nat.mod_lt _ hn_pos
    let prev : Fin n := ⟨prev_val, hprev_lt⟩
    have hprev_succ : (prev.val + 1) % n = k'.val ∧ (prev.val + 2) % n = (k'.val + 1) % n := by
      dsimp [prev, prev_val]
      by_cases hk0 : k'.val = 0
      · have hm : (k'.val + n - 1) % n = n - 1 := by
          rw [hk0, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm, hk0]
        refine ⟨?_, ?_⟩
        · have h1 : n - 1 + 1 = n := by omega
          rw [h1, Nat.mod_self]
        · have h2 : n - 1 + 2 = 1 + n := by omega
          rw [h2, Nat.add_mod_right, zero_add]
      · have hsum : k'.val + n - 1 = (k'.val - 1) + n := by omega
        have hm : (k'.val + n - 1) % n = k'.val - 1 := by
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        have h1 : k'.val - 1 + 1 = k'.val := by omega
        have h2 : k'.val - 1 + 2 = k'.val + 1 := by omega
        rw [h1, h2, Nat.mod_eq_of_lt k'.isLt]
        exact ⟨rfl, rfl⟩
    have hdin_eq_prev : prevEdgeVec k' = edgeVec prev := by
      dsimp only [prevEdgeVec, edgeVec]
      simp only [hprev_succ.1]
      rfl
    have hdin_ne : prevEdgeVec k' ≠ 0 := by
      rw [hdin_eq_prev]
      exact hEdge_ne prev
    have hProj_din_ne : projXY (Q (prevEdgeVec k')) ≠ (0, 0) := by
      rw [hdin_eq_prev]
      exact hProjEdge_ne prev
    have hW_din : W[k.val]'k.isLt -
        W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
        Q (prevEdgeVec k') := by
      dsimp [W, prevEdgeVec, k']
      simp only [List.length_map, List.getElem_map, map_sub]
      rfl
    have hW_dout : W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
        W[k.val]'k.isLt = Q (edgeVec k') := by
      dsimp [W, edgeVec, k']
      simp only [List.length_map, List.getElem_map, map_sub]
      rfl
    rw [hW_din, hW_dout, hProj_add, hProj_smul, hProj_smul] at h0
    let p : ℝ × ℝ := projXY (Q (prevEdgeVec k'))
    let q : ℝ × ℝ := projXY (Q (edgeVec k'))
    have hpq0 : (1 - t₀) * p.1 + t₀ * q.1 = 0 := congrArg Prod.fst h0
    have hpq1 : (1 - t₀) * p.2 + t₀ * q.2 = 0 := congrArg Prod.snd h0
    by_cases hcr : crossR3 (prevEdgeVec k') (edgeVec k') = 0
    · rcases hLagrange (edgeVec k') (prevEdgeVec k')
        (by
          have hskew : crossR3 (edgeVec k') (prevEdgeVec k') = -crossR3 (prevEdgeVec k') (edgeVec k') := by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
          rw [hskew, hcr, neg_zero])
        hdin_ne with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc
        exact hEdge_ne k' hc
      have hc_pos : 0 < c := by
        by_contra hc_le
        rw [not_lt] at hc_le
        have hc_lt : c < 0 := lt_of_le_of_ne hc_le hc_ne
        let v_prev : R3 := V[prev.val]'prev.isLt
        let v_curr : R3 := V[k'.val]'k'.isLt
        let v_next : R3 := V[(k'.val + 1) % n]'(Nat.mod_lt _ hn_pos)
        have hadj_sub : segment ℝ v_prev v_curr ∩ segment ℝ v_curr v_next ⊆ {v_curr} := by
          have hadj := hSeg.2.2.1 prev
          change segment ℝ (V[prev.val]'prev.isLt)
              (V[(prev.val + 1) % n]'(Nat.mod_lt _ hn_pos)) ∩
            segment ℝ (V[(prev.val + 1) % n]'(Nat.mod_lt _ hn_pos))
              (V[(prev.val + 2) % n]'(Nat.mod_lt _ hn_pos)) ⊆
            {V[(prev.val + 1) % n]'(Nat.mod_lt _ hn_pos)} at hadj
          dsimp only [v_prev, v_curr, v_next]
          simpa only [hprev_succ.1, hprev_succ.2] using hadj
        have hv_rel : v_next - v_curr = c • (v_curr - v_prev) := hc
        by_cases hc_ge_neg1 : -1 ≤ c
        · have hmem1 : v_next ∈ segment ℝ v_prev v_curr := by
            refine ⟨-c, 1 + c, by linarith, by linarith, by ring, ?_⟩
            ext i
            have hi := congrFun (congrArg WithLp.ofLp hv_rel) i
            simp at hi ⊢
            linarith
          have hmem2 : v_next ∈ segment ℝ v_curr v_next := right_mem_segment ℝ v_curr v_next
          have heq : v_next = v_curr := Set.mem_singleton_iff.mp (hadj_sub ⟨hmem1, hmem2⟩)
          exact hEdge_ne k' (sub_eq_zero.mpr heq)
        · rw [not_le] at hc_ge_neg1
          have hcinv_neg : c⁻¹ < 0 := inv_lt_zero.mpr hc_lt
          have hcinv_gt_neg1 : -1 < c⁻¹ := by
            have h1 : (1 : ℝ) < -c := by linarith
            have h2 : (-c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
            have h3 : (-c)⁻¹ = -c⁻¹ := inv_neg
            linarith
          have hmem2 : v_prev ∈ segment ℝ v_curr v_next := by
            refine ⟨1 + c⁻¹, -c⁻¹, by linarith, by linarith, by ring, ?_⟩
            have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_ne
            ext i
            have hi := congrFun (congrArg WithLp.ofLp hv_rel) i
            simp at hi ⊢
            linear_combination -c⁻¹ * hi - (v_curr i - v_prev i) * hcc
          have hmem1 : v_prev ∈ segment ℝ v_prev v_curr := left_mem_segment ℝ v_prev v_curr
          have heq : v_prev = v_curr := Set.mem_singleton_iff.mp (hadj_sub ⟨hmem1, hmem2⟩)
          exact hEdge_ne prev (by
            dsimp only [edgeVec]
            simp only [hprev_succ.1]
            exact sub_eq_zero.mpr heq.symm)
      have hq_eq : q = c • p := by
        dsimp [q, p]
        rw [hc, map_smul, hProj_smul]
      have hcomb_pos : 0 < (1 - t₀) + t₀ * c := by
        rcases eq_or_lt_of_le ht₀.1 with ht0 | ht0
        · rw [← ht0]; norm_num
        · linarith [ht₀.2, mul_pos ht0 hc_pos]
      have hcomb_ne : (1 - t₀) + t₀ * c ≠ 0 := ne_of_gt hcomb_pos
      have hp_zero : p = (0, 0) := by
        rw [hq_eq] at hpq0 hpq1
        dsimp at hpq0 hpq1
        have hp1 : p.1 = 0 := (mul_eq_zero.mp (by linear_combination hpq0 : ((1 - t₀) + t₀ * c) * p.1 = 0)).resolve_left hcomb_ne
        have hp2 : p.2 = 0 := (mul_eq_zero.mp (by linear_combination hpq1 : ((1 - t₀) + t₀ * c) * p.2 = 0)).resolve_left hcomb_ne
        exact Prod.ext hp1 hp2
      exact hProj_din_ne hp_zero
    · have hdet_ne : p.1 * q.2 - p.2 * q.1 ≠ 0 := by
        dsimp [p, q]
        rw [hDet2]
        exact hCornerAvoid k' hcr
      have hdet_zero : p.1 * q.2 - p.2 * q.1 = 0 := by
        linear_combination (q.2 - p.2) * hpq0 - (q.1 - p.1) * hpq1
      exact hdet_ne hdet_zero

  
  have hVertNoHit : ∀ (i j : Fin W.length),
      i.val ≠ j.val → (j.val + 1) % W.length ≠ i.val →
      projXY (W[i.val]'i.isLt) ∉
        segment ℝ (projXY (W[j.val]'j.isLt))
          (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
    intro i j hij hj1i hmem
    let i' : Fin n := ⟨i.val, by simpa [W, n] using i.isLt⟩
    let j' : Fin n := ⟨j.val, by simpa [W, n] using j.isLt⟩
    rcases hmem with ⟨a', b', ha'0, hb'0, hab1, hseg_eq⟩
    have hWi : W[i.val]'i.isLt = Q (V[i'.val]'i'.isLt) := by simp [W, i']
    have hWj : W[j.val]'j.isLt = Q (V[j'.val]'j'.isLt) := by simp [W, j']
    have hWj1 : W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        Q (V[(j'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      dsimp [W, j', n]
      simp only [List.length_map, List.getElem_map]
    rw [hWi, hWj, hWj1] at hseg_eq
    have hker_arg : projXY (Q (V[i'.val]'i'.isLt - V[j'.val]'j'.isLt - b' • edgeVec j')) = (0, 0) := by
      rw [map_sub, map_sub, map_smul, hProj_sub, hProj_sub, hProj_smul]
      dsimp [edgeVec]
      rw [map_sub, hProj_sub]
      ext
      · have h1 := congrArg Prod.fst hseg_eq
        dsimp at h1 ⊢
        linear_combination -h1 + (projXY (Q (V[j'.val]'j'.isLt))).1 * hab1
      · have h2 := congrArg Prod.snd hseg_eq
        dsimp at h2 ⊢
        linear_combination -h2 + (projXY (Q (V[j'.val]'j'.isLt))).2 * hab1
    rcases hKer _ hker_arg with ⟨μ, hμ⟩
    have hdiff_eq : V[i'.val]'i'.isLt - V[j'.val]'j'.isLt = b' • edgeVec j' + μ • e₃' := by
      ext m
      have hm := congrFun (congrArg WithLp.ofLp hμ) m
      simp at hm ⊢
      linarith
    have hcr_zero : crossR3 (V[i'.val]'i'.isLt - V[j'.val]'j'.isLt) (edgeVec j') = 0 := by
      by_contra hcr_ne
      have hav := hVertEdgeAvoid i' j' hcr_ne
      rw [hdiff_eq, hCrossSpanZero] at hav
      exact hav rfl
    rcases hLagrange _ _ hcr_zero (hEdge_ne j') with ⟨c, hc⟩
    have hcb_proj : (c - b') • projXY (Q (edgeVec j')) = (0, 0) := by
      have hsub : V[i'.val]'i'.isLt - V[j'.val]'j'.isLt - b' • edgeVec j' = (c - b') • edgeVec j' := by
        rw [hc, sub_smul]
      rw [← hProj_smul, ← map_smul, ← hsub]
      exact hker_arg
    have hcb : c = b' := sub_eq_zero.mp ((smul_eq_zero.mp hcb_proj).resolve_right (hProjEdge_ne j'))
    have hVi_mem : V[i'.val]'i'.isLt ∈
        segment ℝ (V[j'.val]'j'.isLt) (V[(j'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      refine ⟨a', b', ha'0, hb'0, hab1, ?_⟩
      rw [hcb] at hc
      ext m
      have hm := congrFun (congrArg WithLp.ofLp hc) m
      dsimp [edgeVec] at hm
      simp at hm ⊢
      linear_combination -hm + ((V[j'.val]'j'.isLt) m) * hab1
    have hj1i' : (j'.val + 1) % n ≠ i'.val := by simpa [i', j', hW_len] using hj1i
    by_cases hi1j : (i'.val + 1) % n = j'.val
    · have hi2_eq : (i'.val + 2) % n = (j'.val + 1) % n := by
        have hadd : i'.val + 2 = (i'.val + 1) + 1 := by omega
        rw [hadd, Nat.add_mod, hi1j, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hadj := hSeg.2.2.1 i'
      change segment ℝ (V[i'.val]'i'.isLt)
          (V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) ∩
        segment ℝ (V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos))
          (V[(i'.val + 2) % n]'(Nat.mod_lt _ hn_pos)) ⊆
        {V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos)} at hadj
      have hmem_i : V[i'.val]'i'.isLt ∈
          segment ℝ (V[i'.val]'i'.isLt) (V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) :=
        left_mem_segment ℝ _ _
      have hmem_j : V[i'.val]'i'.isLt ∈
          segment ℝ (V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos))
            (V[(i'.val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
        simpa only [hi1j, hi2_eq] using hVi_mem
      have heq := Set.mem_singleton_iff.mp (hadj ⟨hmem_i, hmem_j⟩)
      exact hSeg.2.1 i' heq
    · have hdisj := hSeg.2.2.2 i' j' hij hi1j hj1i'
      exact Set.disjoint_left.mp hdisj (left_mem_segment ℝ _ _) hVi_mem

  
  have hTransv : ∀ (i j : Fin W.length),
      i.val ≠ j.val → (i.val + 1) % W.length ≠ j.val → (j.val + 1) % W.length ≠ i.val →
      (segment ℝ (projXY (W[i.val]'i.isLt))
          (projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∩
        segment ℝ (projXY (W[j.val]'j.isLt))
          (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))).Nonempty →
      let di := projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
        projXY (W[i.val]'i.isLt)
      let dj := projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
        projXY (W[j.val]'j.isLt)
      di.1 * dj.2 - di.2 * dj.1 ≠ 0 := by
    intro i j hij hi1j hj1i hne_inter
    let i' : Fin n := ⟨i.val, by simpa [W, n] using i.isLt⟩
    let j' : Fin n := ⟨j.val, by simpa [W, n] using j.isLt⟩
    have hi1j' : (i'.val + 1) % n ≠ j'.val := by simpa [i', j', hW_len] using hi1j
    have hj1i' : (j'.val + 1) % n ≠ i'.val := by simpa [i', j', hW_len] using hj1i
    have hdi_eq : projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
        projXY (W[i.val]'i.isLt) = projXY (Q (edgeVec i')) := by
      dsimp [W, edgeVec, i', n]
      simp only [List.length_map, List.getElem_map, ← hProj_sub, ← map_sub]
    have hdj_eq : projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
        projXY (W[j.val]'j.isLt) = projXY (Q (edgeVec j')) := by
      dsimp [W, edgeVec, j', n]
      simp only [List.length_map, List.getElem_map, ← hProj_sub, ← map_sub]
    dsimp only
    rw [hdi_eq, hdj_eq, hDet2]
    by_cases hcr : crossR3 (edgeVec i') (edgeVec j') = 0
    · exfalso
      rcases hLagrange (edgeVec i') (edgeVec j') hcr (hEdge_ne j') with ⟨c, hc⟩
      rcases hne_inter with ⟨p_int, ⟨ai, bi, hai0, hbi0, habi, hpi⟩, ⟨aj, bj, haj0, hbj0, habj, hpj⟩⟩
      have hWi : W[i.val]'i.isLt = Q (V[i'.val]'i'.isLt) := by simp [W, i']
      have hWi1 : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q (V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        dsimp [W, i', n]; simp only [List.length_map, List.getElem_map]
      have hWj : W[j.val]'j.isLt = Q (V[j'.val]'j'.isLt) := by simp [W, j']
      have hWj1 : W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          Q (V[(j'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        dsimp [W, j', n]; simp only [List.length_map, List.getElem_map]
      rw [hWi, hWi1] at hpi
      rw [hWj, hWj1] at hpj
      have hp_eq : ai • projXY (Q (V[i'.val]'i'.isLt)) +
            bi • projXY (Q (V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos))) =
          aj • projXY (Q (V[j'.val]'j'.isLt)) +
            bj • projXY (Q (V[(j'.val + 1) % n]'(Nat.mod_lt _ hn_pos))) :=
        hpi.trans hpj.symm
      have hker_arg : projXY (Q (V[i'.val]'i'.isLt - V[j'.val]'j'.isLt +
          (bi * c - bj) • edgeVec j')) = (0, 0) := by
        have hbc : (bi * c - bj) • edgeVec j' = bi • edgeVec i' - bj • edgeVec j' := by
          rw [hc, sub_smul, mul_smul]
        rw [hbc]
        dsimp [edgeVec]
        simp only [map_add, map_sub, map_smul, hProj_add, hProj_sub, hProj_smul]
        ext
        · have h1 := congrArg Prod.fst hp_eq
          dsimp at h1 ⊢
          linear_combination h1 - (projXY (Q (V[i'.val]'i'.isLt))).1 * habi +
            (projXY (Q (V[j'.val]'j'.isLt))).1 * habj
        · have h2 := congrArg Prod.snd hp_eq
          dsimp at h2 ⊢
          linear_combination h2 - (projXY (Q (V[i'.val]'i'.isLt))).2 * habi +
            (projXY (Q (V[j'.val]'j'.isLt))).2 * habj
      rcases hKer _ hker_arg with ⟨μ, hμ⟩
      have hdiff_eq : V[i'.val]'i'.isLt - V[j'.val]'j'.isLt =
          (bj - bi * c) • edgeVec j' + μ • e₃' := by
        ext m
        have hm := congrFun (congrArg WithLp.ofLp hμ) m
        simp at hm ⊢
        linarith
      have hcr_ve_zero : crossR3 (V[i'.val]'i'.isLt - V[j'.val]'j'.isLt) (edgeVec j') = 0 := by
        by_contra hcr_ve_ne
        have hav := hVertEdgeAvoid i' j' hcr_ve_ne
        rw [hdiff_eq, hCrossSpanZero] at hav
        exact hav rfl
      rcases hLagrange _ _ hcr_ve_zero (hEdge_ne j') with ⟨β, hβ⟩
      have hcomb_proj : (β + (bi * c - bj)) • projXY (Q (edgeVec j')) = (0, 0) := by
        have hcomb : V[i'.val]'i'.isLt - V[j'.val]'j'.isLt + (bi * c - bj) • edgeVec j' =
            (β + (bi * c - bj)) • edgeVec j' := by
          rw [hβ, add_smul]
        rw [← hProj_smul, ← map_smul, ← hcomb]
        exact hker_arg
      have hcomb_zero : β + (bi * c - bj) = 0 :=
        (smul_eq_zero.mp hcomb_proj).resolve_right (hProjEdge_ne j')
      have h3d_eq : ai • V[i'.val]'i'.isLt + bi • V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos) =
          aj • V[j'.val]'j'.isLt + bj • V[(j'.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        ext m
        have hm_β := congrFun (congrArg WithLp.ofLp hβ) m
        have hm_c := congrFun (congrArg WithLp.ofLp hc) m
        dsimp [edgeVec] at hm_β hm_c
        simp at hm_β hm_c ⊢
        linear_combination hm_β + bi * hm_c +
          ((V[(j'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) m - (V[j'.val]'j'.isLt) m) * hcomb_zero +
          ((V[i'.val]'i'.isLt) m) * habi - ((V[j'.val]'j'.isLt) m) * habj
      let q3d : R3 := ai • V[i'.val]'i'.isLt + bi • V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos)
      have hq_i : q3d ∈ segment ℝ (V[i'.val]'i'.isLt) (V[(i'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) :=
        ⟨ai, bi, hai0, hbi0, habi, rfl⟩
      have hq_j : q3d ∈ segment ℝ (V[j'.val]'j'.isLt) (V[(j'.val + 1) % n]'(Nat.mod_lt _ hn_pos)) :=
        ⟨aj, bj, haj0, hbj0, habj, h3d_eq.symm⟩
      exact Set.disjoint_left.mp (hSeg.2.2.2 i' j' hij hi1j' hj1i') hq_i hq_j
    · exact hEdgeEdgeAvoid i' j' hcr

  
  
  
  have hQ_inj : Function.Injective Q := by
    intro x y hxy
    have h0 : Q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hn0 : ‖x - y‖ = 0 := by rw [← hQ_norm (x - y), h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

  let G_aff : R3 →ᵃ[ℝ] R3 := Q.toLinearMap.toAffineMap
  have hG_apply : ∀ x : R3, G_aff x = Q x := fun _ => rfl
  have hG_inj : Function.Injective G_aff := hQ_inj

  have hV_ne : V.length ≠ 0 := hn_ne

  have hPlCurve_eq : ∀ t : ℝ, plCurve W t = Q (plCurve V t) := by
    intro t
    unfold plCurve
    simp only [W, List.length_map, hV_ne, ↓reduceDIte, List.getElem_map, map_add, map_smul]

  have hCornerTri_eq : ∀ k : Fin W.length,
      cornerTri W ε_r k = G_aff '' cornerTri V ε_r ⟨k.val, by simpa [W] using k.isLt⟩ := by
    intro k
    unfold cornerTri
    rw [AffineMap.image_convexHull]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, hPlCurve_eq, hG_apply]
    simp [W]

  have hTruncSeg_eq : ∀ j : Fin W.length,
      truncSeg W ε_r j = G_aff '' truncSeg V ε_r ⟨j.val, by simpa [W] using j.isLt⟩ := by
    intro j
    unfold truncSeg
    rw [image_segment ℝ G_aff, hPlCurve_eq, hPlCurve_eq, hG_apply, hG_apply]

  have hValidW : ValidRoundingRadius W ε_r := by
    rcases hValid with ⟨hLen, hEpsPos, hEpsLe, hTriTri, hTriSeg⟩
    refine ⟨by simpa [W] using hLen, hEpsPos, hEpsLe, ?_, ?_⟩
    · intro i j hij
      rw [hCornerTri_eq i, hCornerTri_eq j]
      apply Set.disjoint_image_of_injective hG_inj
      apply hTriTri
      intro heq
      apply hij
      exact Fin.ext (Fin.mk.inj heq)
    · intro k j hjk hmod
      rw [hCornerTri_eq k, hTruncSeg_eq j]
      apply Set.disjoint_image_of_injective hG_inj
      apply hTriSeg ⟨k.val, by simpa [W] using k.isLt⟩ ⟨j.val, by simpa [W] using j.isLt⟩ hjk
      simpa [W] using hmod

  have hRound_eq : ∀ θ : ℝ, smoothCornerRound W ε_r θ = Q (smoothCornerRound V ε_r θ) := by
    intro θ
    unfold smoothCornerRound
    simp only [W, List.length_map, hV_ne, ↓reduceDIte, List.getElem_map,
      map_add, map_sub, map_smul]

  let projXY_CLM : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
  have hRegW : ∀ ε' ∈ Set.Ioc (0 : ℝ) ε_r, ∀ θ : ℝ,
      deriv (projXY ∘ smoothCornerRound W ε') θ ≠ (0, 0) := by
    intro ε' hε' θ
    have hW_ge3 : 3 ≤ W.length := by rw [hW_len]; exact hn_ge3
    have hε'_le : ε' ≤ 1 / 4 := le_trans hε'.2 hValid.2.2.1
    obtain ⟨k, t₀, ht₀, hDer⟩ := hPillar2 W ε' θ hW_ge3 hε'.1 hε'_le
    have hComp : HasDerivAt (projXY_CLM ∘ smoothCornerRound W ε')
        (projXY_CLM (((W.length : ℝ) / (2 * Real.pi)) •
          ((1 - t₀) • (W[k.val]'k.isLt -
              W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) +
           t₀ • (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
              W[k.val]'k.isLt)))) θ :=
      projXY_CLM.hasFDerivAt.comp_hasDerivAt θ hDer
    have hFunEq : (projXY_CLM ∘ smoothCornerRound W ε' : ℝ → ℝ × ℝ) =
        projXY ∘ smoothCornerRound W ε' := rfl
    rw [hFunEq] at hComp
    rw [hComp.deriv, map_smul]
    have hspd_pos : 0 < (W.length : ℝ) / (2 * Real.pi) :=
      div_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : 0 < 3) hW_ge3)) Real.two_pi_pos
    exact smul_ne_zero (ne_of_gt hspd_pos) (hConvVel_ne k t₀ ht₀)

  exact ⟨Q, e₃', hQ_norm, hQ_det, he₃_norm, hQ_cross, hValidW, hRound_eq,
    hRegW, hVertNoHit, hTransv⟩


theorem pulled_back_frame_alignment_and_so3_linking : ∀ (K K_W : Knot) (Q : R3 →L[ℝ] R3) (e₃' : R3)
      (θ₀ δ : ℝ) (p₀ u_tan n₁ n₂ : R3),
      (∀ x : R3, ‖Q x‖ = ‖x‖) →
      (∀ u v w : R3, det3Vec (Q u) (Q v) (Q w) = det3Vec u v w) →
      (∀ x : R3, Q (crossR3 e₃' x) = crossR3 (BraidClosure.mkR3 0 0 1) (Q x)) →
      K_W.curve = (fun θ => Q (K.curve θ)) →
      (∀ θ : ℝ, deriv (projXY ∘ K_W.curve) θ ≠ (0, 0)) →
      0 < δ →
      (∀ φ ∈ Set.Icc (-2 * δ) (2 * δ), K.curve (θ₀ + φ) = p₀ + φ • u_tan) →
      inner ℝ u_tan n₁ = 0 → inner ℝ u_tan n₂ = 0 → inner ℝ n₁ n₂ = 0 →
      ‖n₁‖ = 1 → ‖n₂‖ = 1 → 0 < det3Vec u_tan n₁ n₂ →
      ∃ (e₁_al e₂_al : ℝ → R3) (β₀ : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) e₁_al ∧
        ContDiff ℝ (⊤ : ℕ∞) e₂_al ∧
        (∀ θ : ℝ, e₁_al (θ + 2 * Real.pi) = e₁_al θ ∧ e₂_al (θ + 2 * Real.pi) = e₂_al θ) ∧
        (∀ θ : ℝ,
          ‖e₁_al θ‖ = 1 ∧ ‖e₂_al θ‖ = 1 ∧
          inner ℝ (deriv K.curve θ) (e₁_al θ) = 0 ∧
          inner ℝ (deriv K.curve θ) (e₂_al θ) = 0 ∧
          inner ℝ (e₁_al θ) (e₂_al θ) = 0 ∧
          det3Vec (deriv K.curve θ) (e₁_al θ) (e₂_al θ) = ‖deriv K.curve θ‖) ∧
        (∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ),
          e₁_al (θ₀ + φ) = n₁ ∧ e₂_al (θ₀ + φ) = n₂) ∧
        (let e₁_bb := fun θ : ℝ =>
          (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)‖) •
            crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)
         ∀ θ : ℝ, e₁_bb θ = Q (Real.cos β₀ • e₁_al θ - Real.sin β₀ • e₂_al θ)) ∧
        (∀ (γ₁ γ₂ : ℝ → R3),
          ContDiff ℝ (⊤ : ℕ∞) γ₁ →
          ContDiff ℝ (⊤ : ℕ∞) γ₂ →
          gaussLinking (fun s => Q (γ₁ s)) (fun t => Q (γ₂ t)) = gaussLinking γ₁ γ₂) :=
by
  intro K K_W Q e₃' θ₀ δ p₀ u_tan n₁ n₂
    hQ_norm hQ_det hQ_cross hKW_eq hReg hδ_pos hK_aff
    hun₁ hun₂ hn₁n₂ hn₁_norm hn₂_norm hdet_un
  
  have h_ext3 : ∀ x y : R3, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have h_norm_sq : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h_inner_eq : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = x 0 * y 0 + x 1 * y 1 + x 2 * y 2
    ring
  have h_orthonormal_inner2 : ∀ (a₁ b₁ a₂ b₂ : ℝ) (u v : R3),
      ‖u‖ ^ 2 = 1 → ‖v‖ ^ 2 = 1 → inner ℝ u v = 0 →
      inner ℝ (a₁ • u + b₁ • v) (a₂ • u + b₂ • v) = a₁ * a₂ + b₁ * b₂ := by
    intro a₁ b₁ a₂ b₂ u v hu_n hv_n huv_i
    have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← h_norm_sq]; exact hu_n
    have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← h_norm_sq]; exact hv_n
    have huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by rw [← h_inner_eq]; exact huv_i
    rw [h_inner_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (a₁ * a₂) * hu + (b₁ * b₂) * hv + (a₁ * b₂ + b₁ * a₂) * huv
  have hc0 : ∀ u v : R3, (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hc1 : ∀ u v : R3, (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hc2 : ∀ u v : R3, (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have h_det_right : ∀ u v w : R3, det3Vec u v w = inner ℝ u (crossR3 v w) := by
    intro u v w; unfold det3Vec; rw [h_inner_eq, hc0, hc1, hc2]; ring
  have h_det_left : ∀ u v w : R3, det3Vec u v w = inner ℝ (crossR3 u v) w := by
    intro u v w; unfold det3Vec; rw [h_inner_eq, hc0, hc1, hc2]; ring
  have h_orth_left : ∀ a b : R3, inner ℝ a (crossR3 a b) = 0 := by
    intro a b; rw [h_inner_eq, hc0, hc1, hc2]; ring
  have h_orth_right : ∀ a b : R3, inner ℝ b (crossR3 a b) = 0 := by
    intro a b; rw [h_inner_eq, hc0, hc1, hc2]; ring
  have h_lagrange : ∀ a b : R3, ‖crossR3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
    intro a b; rw [h_norm_sq, h_norm_sq, h_norm_sq, h_inner_eq, hc0, hc1, hc2]; ring
  have h_cross_smul_left : ∀ (r : ℝ) (a b : R3), crossR3 (r • a) b = r • crossR3 a b := by
    intro r a b
    apply h_ext3 <;> simp only [hc0, hc1, hc2, PiLp.smul_apply, smul_eq_mul] <;> ring
  have h_cross_smul_right : ∀ (r : ℝ) (a b : R3), crossR3 a (r • b) = r • crossR3 a b := by
    intro r a b
    apply h_ext3 <;> simp only [hc0, hc1, hc2, PiLp.smul_apply, smul_eq_mul] <;> ring
  have h_cross_add_right : ∀ a b c : R3, crossR3 a (b + c) = crossR3 a b + crossR3 a c := by
    intro a b c
    apply h_ext3 <;> simp only [hc0, hc1, hc2, PiLp.add_apply] <;> ring
  have h_cross_rot : ∀ (co si : ℝ) (a b : R3),
      crossR3 (co • a + si • b) ((-si) • a + co • b) = (co ^ 2 + si ^ 2) • crossR3 a b := by
    intro co si a b
    apply h_ext3 <;>
      simp only [hc0, hc1, hc2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have h_bac_cab : ∀ a b : R3, ‖a‖ ^ 2 = 1 → inner ℝ a b = 0 →
      crossR3 a (crossR3 a b) = -b := by
    intro a b ha_n hab_i
    have ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← h_norm_sq]; exact ha_n
    have hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by rw [← h_inner_eq]; exact hab_i
    apply h_ext3
    · simp only [hc0, hc1, hc2, PiLp.neg_apply]
      linear_combination (a 0) * hab - (b 0) * ha
    · simp only [hc0, hc1, hc2, PiLp.neg_apply]
      linear_combination (a 1) * hab - (b 1) * ha
    · simp only [hc0, hc1, hc2, PiLp.neg_apply]
      linear_combination (a 2) * hab - (b 2) * ha
  have h_expand : ∀ a b x : R3, ‖a‖ ^ 2 = 1 → ‖b‖ ^ 2 = 1 → inner ℝ a b = 0 →
      x = inner ℝ a x • a + inner ℝ b x • b + inner ℝ (crossR3 a b) x • crossR3 a b := by
    intro a b x ha_n hb_n hab_i
    have ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← h_norm_sq]; exact ha_n
    have hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by rw [← h_norm_sq]; exact hb_n
    have hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by rw [← h_inner_eq]; exact hab_i
    apply h_ext3
    · symm
      simp only [h_inner_eq, hc0, hc1, hc2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        ((b 1 ^ 2 + b 2 ^ 2) * x 0 - b 0 * b 1 * x 1 - b 0 * b 2 * x 2) * ha +
        ((1 - a 0 ^ 2) * x 0 - a 0 * a 1 * x 1 - a 0 * a 2 * x 2) * hb +
        (-(a 1 * b 1 + a 2 * b 2 - a 0 * b 0) * x 0 +
          (a 1 * b 0 + a 0 * b 1) * x 1 + (a 2 * b 0 + a 0 * b 2) * x 2) * hab
    · symm
      simp only [h_inner_eq, hc0, hc1, hc2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        (-b 1 * b 0 * x 0 + (b 2 ^ 2 + b 0 ^ 2) * x 1 - b 1 * b 2 * x 2) * ha +
        (-a 1 * a 0 * x 0 + (1 - a 1 ^ 2) * x 1 - a 1 * a 2 * x 2) * hb +
        ((a 0 * b 1 + a 1 * b 0) * x 0 -
          (a 2 * b 2 + a 0 * b 0 - a 1 * b 1) * x 1 + (a 2 * b 1 + a 1 * b 2) * x 2) * hab
    · symm
      simp only [h_inner_eq, hc0, hc1, hc2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        (-b 2 * b 0 * x 0 - b 2 * b 1 * x 1 + (b 0 ^ 2 + b 1 ^ 2) * x 2) * ha +
        (-a 2 * a 0 * x 0 - a 2 * a 1 * x 1 + (1 - a 2 ^ 2) * x 2) * hb +
        ((a 0 * b 2 + a 2 * b 0) * x 0 +
          (a 1 * b 2 + a 2 * b 1) * x 1 - (a 0 * b 0 + a 1 * b 1 - a 2 * b 2) * x 2) * hab
  
  have contDiff_crossR3 : ∀ {A B : ℝ → R3},
      ContDiff ℝ (⊤ : ℕ∞) A → ContDiff ℝ (⊤ : ℕ∞) B →
      ContDiff ℝ (⊤ : ℕ∞) (fun θ => crossR3 (A θ) (B θ)) := by
    intro A B hA hB
    have hA0 : ContDiff ℝ (⊤ : ℕ∞) (fun θ => A θ 0) := (inscribedProjR3 0).contDiff.comp hA
    have hA1 : ContDiff ℝ (⊤ : ℕ∞) (fun θ => A θ 1) := (inscribedProjR3 1).contDiff.comp hA
    have hA2 : ContDiff ℝ (⊤ : ℕ∞) (fun θ => A θ 2) := (inscribedProjR3 2).contDiff.comp hA
    have hB0 : ContDiff ℝ (⊤ : ℕ∞) (fun θ => B θ 0) := (inscribedProjR3 0).contDiff.comp hB
    have hB1 : ContDiff ℝ (⊤ : ℕ∞) (fun θ => B θ 1) := (inscribedProjR3 1).contDiff.comp hB
    have hB2 : ContDiff ℝ (⊤ : ℕ∞) (fun θ => B θ 2) := (inscribedProjR3 2).contDiff.comp hB
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun θ => (crossR3 (A θ) (B θ)) 0)
      simp only [hc0]
      exact (hA1.mul hB2).sub (hA2.mul hB1)
    · change ContDiff ℝ (⊤ : ℕ∞) (fun θ => (crossR3 (A θ) (B θ)) 1)
      simp only [hc1]
      exact (hA2.mul hB0).sub (hA0.mul hB2)
    · change ContDiff ℝ (⊤ : ℕ∞) (fun θ => (crossR3 (A θ) (B θ)) 2)
      simp only [hc2]
      exact (hA0.mul hB1).sub (hA1.mul hB0)
  have contDiff_unitNorm : ∀ {V : ℝ → R3},
      ContDiff ℝ (⊤ : ℕ∞) V → (∀ θ : ℝ, V θ ≠ 0) →
      ContDiff ℝ (⊤ : ℕ∞) (fun θ => ‖V θ‖⁻¹ • V θ) := by
    intro V hV hV_ne
    have hN : ContDiff ℝ (⊤ : ℕ∞) (fun θ => ‖V θ‖) := hV.norm ℝ hV_ne
    have hN_ne : ∀ θ : ℝ, ‖V θ‖ ≠ 0 := fun θ => norm_ne_zero_iff.mpr (hV_ne θ)
    exact (hN.inv hN_ne).smul hV
  let d_K : ℝ → R3 := deriv K.curve
  have hdK_smooth : ContDiff ℝ (⊤ : ℕ∞) d_K := by
    rw [contDiff_infty]
    intro n
    have h1 : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) K.curve :=
      K.smooth.of_le (by exact_mod_cast le_top)
    exact h1.deriv'
  have hdK_per : ∀ θ : ℝ, d_K (θ + 2 * Real.pi) = d_K θ := by
    intro θ
    dsimp [d_K]
    rw [← deriv_comp_add_const K.curve (2 * Real.pi) θ]
    have hfun : (fun x => K.curve (x + 2 * Real.pi)) = K.curve := funext K.periodic
    rw [hfun]
  have hdK_ne : ∀ θ : ℝ, d_K θ ≠ 0 := K.immersion
  have hdKW : ∀ θ : ℝ, deriv K_W.curve θ = Q (d_K θ) := by
    intro θ
    have hK_diff : DifferentiableAt ℝ K.curve θ :=
      (K.smooth.differentiable (by decide)).differentiableAt
    have hComp : HasDerivAt (fun s => Q (K.curve s)) (Q (d_K θ)) θ :=
      Q.hasFDerivAt.comp_hasDerivAt θ hK_diff.hasDerivAt
    rw [hKW_eq]
    exact hComp.deriv
  let e₃_std : R3 := BraidClosure.mkR3 0 0 1
  let c_pull : ℝ → R3 := fun θ => crossR3 e₃' (d_K θ)
  let c_bb : ℝ → R3 := fun θ => crossR3 e₃_std (deriv K_W.curve θ)
  have hQ_cpull : ∀ θ : ℝ, Q (c_pull θ) = c_bb θ := by
    intro θ
    dsimp [c_pull, c_bb, e₃_std]
    rw [hQ_cross (d_K θ), hdKW θ]
  let projXY_CLM : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
  have hc_bb_ne : ∀ θ : ℝ, c_bb θ ≠ 0 := by
    intro θ h0
    have hKW_diff : DifferentiableAt ℝ K_W.curve θ :=
      (K_W.smooth.differentiable (by decide)).differentiableAt
    have hComp : HasDerivAt (projXY_CLM ∘ K_W.curve) (projXY_CLM (deriv K_W.curve θ)) θ :=
      projXY_CLM.hasFDerivAt.comp_hasDerivAt θ hKW_diff.hasDerivAt
    have hEqProj : (projXY_CLM ∘ K_W.curve : ℝ → ℝ × ℝ) = projXY ∘ K_W.curve := rfl
    rw [hEqProj] at hComp
    have hDerivXY : deriv (projXY ∘ K_W.curve) θ = (deriv K_W.curve θ 0, deriv K_W.curve θ 1) :=
      hComp.deriv
    have hc_0 : (c_bb θ) 0 = 0 := by rw [h0]; rfl
    have hc_1 : (c_bb θ) 1 = 0 := by rw [h0]; rfl
    have hv1 : deriv K_W.curve θ 1 = 0 := by
      dsimp [c_bb, e₃_std] at hc_0
      simp [crossR3, BraidClosure.mkR3] at hc_0
      exact hc_0
    have hv0 : deriv K_W.curve θ 0 = 0 := by
      dsimp [c_bb, e₃_std] at hc_1
      simp [crossR3, BraidClosure.mkR3] at hc_1
      exact hc_1
    apply hReg θ
    rw [hDerivXY, hv0, hv1]
  have hc_pull_ne : ∀ θ : ℝ, c_pull θ ≠ 0 := by
    intro θ h0
    apply hc_bb_ne θ
    rw [← hQ_cpull θ, h0, map_zero]
  
  let f₁ : ℝ → R3 := fun θ => ‖c_pull θ‖⁻¹ • c_pull θ
  let T_hat : ℝ → R3 := fun θ => ‖d_K θ‖⁻¹ • d_K θ
  let f₂ : ℝ → R3 := fun θ => crossR3 (T_hat θ) (f₁ θ)
  have hc_pull_smooth : ContDiff ℝ (⊤ : ℕ∞) c_pull :=
    contDiff_crossR3 contDiff_const hdK_smooth
  have hf₁_smooth : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
    contDiff_unitNorm hc_pull_smooth hc_pull_ne
  have hT_smooth : ContDiff ℝ (⊤ : ℕ∞) T_hat :=
    contDiff_unitNorm hdK_smooth hdK_ne
  have hf₂_smooth : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
    contDiff_crossR3 hT_smooth hf₁_smooth
  have hf₁_per : ∀ θ : ℝ, f₁ (θ + 2 * Real.pi) = f₁ θ := by
    intro θ
    dsimp [f₁, c_pull]
    rw [hdK_per θ]
  have hf₂_per : ∀ θ : ℝ, f₂ (θ + 2 * Real.pi) = f₂ θ := by
    intro θ
    dsimp [f₂, T_hat]
    rw [hdK_per θ, hf₁_per θ]
  have hf₁_norm : ∀ θ : ℝ, ‖f₁ θ‖ = 1 := by
    intro θ
    have hpos : 0 < ‖c_pull θ‖ := norm_pos_iff.mpr (hc_pull_ne θ)
    dsimp [f₁]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hT_norm : ∀ θ : ℝ, ‖T_hat θ‖ = 1 := by
    intro θ
    have hpos : 0 < ‖d_K θ‖ := norm_pos_iff.mpr (hdK_ne θ)
    dsimp [T_hat]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hdK_f₁ : ∀ θ : ℝ, inner ℝ (d_K θ) (f₁ θ) = 0 := by
    intro θ
    dsimp [f₁, c_pull]
    rw [inner_smul_right, h_orth_right e₃' (d_K θ), mul_zero]
  have hT_f₁ : ∀ θ : ℝ, inner ℝ (T_hat θ) (f₁ θ) = 0 := by
    intro θ
    dsimp [T_hat]
    rw [inner_smul_left]
    simp only [conj_trivial, hdK_f₁ θ, mul_zero]
  have hf₂_norm : ∀ θ : ℝ, ‖f₂ θ‖ = 1 := by
    intro θ
    have hsq : ‖f₂ θ‖ ^ 2 = 1 := by
      dsimp [f₂]
      rw [h_lagrange, hT_norm θ, hf₁_norm θ, hT_f₁ θ]
      ring
    have hnn : 0 ≤ ‖f₂ θ‖ := norm_nonneg _
    nlinarith
  have hT_f₂ : ∀ θ : ℝ, inner ℝ (T_hat θ) (f₂ θ) = 0 := by
    intro θ
    exact h_orth_left (T_hat θ) (f₁ θ)
  have hf₁_f₂ : ∀ θ : ℝ, inner ℝ (f₁ θ) (f₂ θ) = 0 := by
    intro θ
    exact h_orth_right (T_hat θ) (f₁ θ)
  have hdK_eq_smul_T : ∀ θ : ℝ, d_K θ = ‖d_K θ‖ • T_hat θ := by
    intro θ
    have hne : ‖d_K θ‖ ≠ 0 := norm_ne_zero_iff.mpr (hdK_ne θ)
    dsimp [T_hat]
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hdK_f₂ : ∀ θ : ℝ, inner ℝ (d_K θ) (f₂ θ) = 0 := by
    intro θ
    rw [hdK_eq_smul_T θ, inner_smul_left]
    simp only [conj_trivial, hT_f₂ θ, mul_zero]
  have hf_det : ∀ θ : ℝ, det3Vec (d_K θ) (f₁ θ) (f₂ θ) = ‖d_K θ‖ := by
    intro θ
    conv_lhs => rw [h_det_left, hdK_eq_smul_T θ, h_cross_smul_left]
    change inner ℝ (‖d_K θ‖ • f₂ θ) (f₂ θ) = ‖d_K θ‖
    rw [inner_smul_left]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, hf₂_norm θ, one_pow, mul_one]
  have hQ_f₁ : ∀ θ : ℝ,
      (1 / ‖c_bb θ‖) • c_bb θ = Q (f₁ θ) := by
    intro θ
    dsimp [f₁]
    rw [map_smul, hQ_cpull θ, ← hQ_norm (c_pull θ), hQ_cpull θ, one_div]
  
  have hdK_col : ∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ), d_K (θ₀ + φ) = u_tan := by
    intro φ hφ
    let g_aff : ℝ → R3 := fun x => p₀ + (x - θ₀) • u_tan
    have hEqOn : Set.EqOn K.curve g_aff (Set.Ioo (θ₀ - 2 * δ) (θ₀ + 2 * δ)) := by
      intro x hx
      have hx_mem : x - θ₀ ∈ Set.Icc (-2 * δ) (2 * δ) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_add : θ₀ + (x - θ₀) = x := add_sub_cancel θ₀ x
      calc K.curve x = K.curve (θ₀ + (x - θ₀)) := by rw [hx_add]
        _ = p₀ + (x - θ₀) • u_tan := hK_aff (x - θ₀) hx_mem
    have hMem : Set.Ioo (θ₀ - 2 * δ) (θ₀ + 2 * δ) ∈ nhds (θ₀ + φ) :=
      Ioo_mem_nhds (by linarith [hφ.1, hδ_pos]) (by linarith [hφ.2, hδ_pos])
    have hEv : K.curve =ᶠ[nhds (θ₀ + φ)] g_aff := hEqOn.eventuallyEq_of_mem hMem
    have hDerivG : HasDerivAt g_aff ((1 : ℝ) • u_tan) (θ₀ + φ) :=
      (((hasDerivAt_id (θ₀ + φ)).sub_const θ₀).smul_const u_tan).const_add p₀
    dsimp [d_K]
    rw [hEv.deriv_eq, hDerivG.deriv, one_smul]
  have h0_col : (0 : ℝ) ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ) :=
    ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
  have hdK_θ₀ : d_K θ₀ = u_tan := by
    have h := hdK_col 0 h0_col
    rw [add_zero] at h
    exact h
  have hu_ne : u_tan ≠ 0 := by
    rw [← hdK_θ₀]
    exact hdK_ne θ₀
  have hf₁_col : ∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ), f₁ (θ₀ + φ) = f₁ θ₀ := by
    intro φ hφ
    dsimp [f₁, c_pull]
    rw [hdK_col φ hφ, hdK_θ₀]
  have hf₂_col : ∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ), f₂ (θ₀ + φ) = f₂ θ₀ := by
    intro φ hφ
    dsimp [f₂, T_hat]
    rw [hdK_col φ hφ, hdK_θ₀, hf₁_col φ hφ]
  let T₀ : R3 := T_hat θ₀
  let f₁₀ : R3 := f₁ θ₀
  let f₂₀ : R3 := f₂ θ₀
  have hT₀_eq : T₀ = ‖u_tan‖⁻¹ • u_tan := by
    dsimp [T₀, T_hat]
    rw [hdK_θ₀]
  have hT₀_n₁ : inner ℝ T₀ n₁ = 0 := by
    rw [hT₀_eq, inner_smul_left]
    simp only [conj_trivial, hun₁, mul_zero]
  have hT₀_n₂ : inner ℝ T₀ n₂ = 0 := by
    rw [hT₀_eq, inner_smul_left]
    simp only [conj_trivial, hun₂, mul_zero]
  have hT₀_sq : ‖T₀‖ ^ 2 = 1 := by rw [hT_norm θ₀, one_pow]
  have hf₁₀_sq : ‖f₁₀‖ ^ 2 = 1 := by rw [hf₁_norm θ₀, one_pow]
  have hf₂₀_sq : ‖f₂₀‖ ^ 2 = 1 := by rw [hf₂_norm θ₀, one_pow]
  have hn₁_sq : ‖n₁‖ ^ 2 = 1 := by rw [hn₁_norm, one_pow]
  have hn₂_sq : ‖n₂‖ ^ 2 = 1 := by rw [hn₂_norm, one_pow]
  let c₀ : ℝ := inner ℝ f₁₀ n₁
  let s₀ : ℝ := inner ℝ f₂₀ n₁
  have hn₁_exp : n₁ = c₀ • f₁₀ + s₀ • f₂₀ := by
    have hexp := h_expand T₀ f₁₀ n₁ hT₀_sq hf₁₀_sq (hT_f₁ θ₀)
    change n₁ = inner ℝ T₀ n₁ • T₀ + c₀ • f₁₀ + s₀ • f₂₀ at hexp
    rw [hT₀_n₁, zero_smul, zero_add] at hexp
    exact hexp
  have hcs_sq : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    have h1 : inner ℝ n₁ n₁ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁_sq]
    rw [hn₁_exp, h_orthonormal_inner2 c₀ s₀ c₀ s₀ f₁₀ f₂₀ hf₁₀_sq hf₂₀_sq (hf₁_f₂ θ₀)] at h1
    linear_combination h1
  let lam : ℝ := inner ℝ (crossR3 T₀ n₁) n₂
  have hn₂_lam : n₂ = lam • crossR3 T₀ n₁ := by
    have hexp := h_expand T₀ n₁ n₂ hT₀_sq hn₁_sq hT₀_n₁
    rw [hT₀_n₂, hn₁n₂, zero_smul, zero_smul, add_zero, zero_add] at hexp
    exact hexp
  have hlam_sq : lam ^ 2 = 1 := by
    have hcr_sq : ‖crossR3 T₀ n₁‖ ^ 2 = 1 := by
      rw [h_lagrange, hT₀_sq, hn₁_sq, hT₀_n₁]
      ring
    have h2 : ‖n₂‖ ^ 2 = lam ^ 2 * ‖crossR3 T₀ n₁‖ ^ 2 := by
      rw [hn₂_lam, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hn₂_sq, hcr_sq, mul_one] at h2
    exact h2.symm
  have hlam_pos : 0 < lam := by
    have hdet_T₀ : lam = ‖u_tan‖⁻¹ * det3Vec u_tan n₁ n₂ := by
      dsimp [lam]
      rw [← h_det_left, hT₀_eq]
      unfold det3Vec
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet_T₀]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu_ne)) hdet_un
  have hlam_one : lam = 1 := by
    rcases sq_eq_one_iff.mp hlam_sq with h1 | hm1
    · exact h1
    · linarith
  have hn₂_exp : n₂ = (-s₀) • f₁₀ + c₀ • f₂₀ := by
    rw [hn₂_lam, hlam_one, one_smul, hn₁_exp, h_cross_add_right,
      h_cross_smul_right c₀ T₀ f₁₀, h_cross_smul_right s₀ T₀ f₂₀]
    have hcr1 : crossR3 T₀ f₁₀ = f₂₀ := rfl
    have hcr2 : crossR3 T₀ f₂₀ = -f₁₀ := h_bac_cab T₀ f₁₀ hT₀_sq (hT_f₁ θ₀)
    rw [hcr1, hcr2, smul_neg, neg_smul, add_comm]
  
  have hc_lo : -1 ≤ c₀ := by nlinarith [sq_nonneg s₀]
  have hc_hi : c₀ ≤ 1 := by nlinarith [sq_nonneg s₀]
  let β₀ : ℝ := if 0 ≤ s₀ then Real.arccos c₀ else -Real.arccos c₀
  have hcos : Real.cos β₀ = c₀ := by
    dsimp [β₀]
    split_ifs with hs
    · exact Real.cos_arccos hc_lo hc_hi
    · rw [Real.cos_neg]
      exact Real.cos_arccos hc_lo hc_hi
  have hsin : Real.sin β₀ = s₀ := by
    dsimp [β₀]
    split_ifs with hs
    · have h1mc : 1 - c₀ ^ 2 = s₀ ^ 2 := by linear_combination -hcs_sq
      rw [Real.sin_arccos, h1mc, Real.sqrt_sq hs]
    · have hs_neg : 0 ≤ -s₀ := by linarith
      have h1mc : 1 - c₀ ^ 2 = (-s₀) ^ 2 := by linear_combination -hcs_sq
      rw [Real.sin_neg, Real.sin_arccos, h1mc, Real.sqrt_sq hs_neg, neg_neg]
  let e₁_al : ℝ → R3 := fun θ => Real.cos β₀ • f₁ θ + Real.sin β₀ • f₂ θ
  let e₂_al : ℝ → R3 := fun θ => (-Real.sin β₀) • f₁ θ + Real.cos β₀ • f₂ θ
  have he₁_smooth : ContDiff ℝ (⊤ : ℕ∞) e₁_al :=
    ((contDiff_const (c := Real.cos β₀)).smul hf₁_smooth).add
      ((contDiff_const (c := Real.sin β₀)).smul hf₂_smooth)
  have he₂_smooth : ContDiff ℝ (⊤ : ℕ∞) e₂_al :=
    ((contDiff_const (c := -Real.sin β₀)).smul hf₁_smooth).add
      ((contDiff_const (c := Real.cos β₀)).smul hf₂_smooth)
  have he_per : ∀ θ : ℝ, e₁_al (θ + 2 * Real.pi) = e₁_al θ ∧ e₂_al (θ + 2 * Real.pi) = e₂_al θ := by
    intro θ
    dsimp [e₁_al, e₂_al]
    rw [hf₁_per θ, hf₂_per θ]
    exact ⟨rfl, rfl⟩
  have he_frame : ∀ θ : ℝ,
      ‖e₁_al θ‖ = 1 ∧ ‖e₂_al θ‖ = 1 ∧
      inner ℝ (deriv K.curve θ) (e₁_al θ) = 0 ∧
      inner ℝ (deriv K.curve θ) (e₂_al θ) = 0 ∧
      inner ℝ (e₁_al θ) (e₂_al θ) = 0 ∧
      det3Vec (deriv K.curve θ) (e₁_al θ) (e₂_al θ) = ‖deriv K.curve θ‖ := by
    intro θ
    have hcs_β : Real.cos β₀ ^ 2 + Real.sin β₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq β₀
    have hf₁_sq : ‖f₁ θ‖ ^ 2 = 1 := by rw [hf₁_norm θ, one_pow]
    have hf₂_sq : ‖f₂ θ‖ ^ 2 = 1 := by rw [hf₂_norm θ, one_pow]
    have he₁_norm : ‖e₁_al θ‖ = 1 := by
      have hsq : ‖e₁_al θ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [e₁_al]
        rw [h_orthonormal_inner2 _ _ _ _ (f₁ θ) (f₂ θ) hf₁_sq hf₂_sq (hf₁_f₂ θ)]
        linear_combination hcs_β
      have hnn : 0 ≤ ‖e₁_al θ‖ := norm_nonneg _
      nlinarith
    have he₂_norm : ‖e₂_al θ‖ = 1 := by
      have hsq : ‖e₂_al θ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [e₂_al]
        rw [h_orthonormal_inner2 _ _ _ _ (f₁ θ) (f₂ θ) hf₁_sq hf₂_sq (hf₁_f₂ θ)]
        linear_combination hcs_β
      have hnn : 0 ≤ ‖e₂_al θ‖ := norm_nonneg _
      nlinarith
    have hd_e₁ : inner ℝ (deriv K.curve θ) (e₁_al θ) = 0 := by
      change inner ℝ (d_K θ) (Real.cos β₀ • f₁ θ + Real.sin β₀ • f₂ θ) = 0
      rw [inner_add_right, inner_smul_right (d_K θ) (f₁ θ), inner_smul_right (d_K θ) (f₂ θ),
        hdK_f₁ θ, hdK_f₂ θ]
      ring
    have hd_e₂ : inner ℝ (deriv K.curve θ) (e₂_al θ) = 0 := by
      change inner ℝ (d_K θ) ((-Real.sin β₀) • f₁ θ + Real.cos β₀ • f₂ θ) = 0
      rw [inner_add_right, inner_smul_right (d_K θ) (f₁ θ), inner_smul_right (d_K θ) (f₂ θ),
        hdK_f₁ θ, hdK_f₂ θ]
      ring
    have he₁_e₂ : inner ℝ (e₁_al θ) (e₂_al θ) = 0 := by
      dsimp [e₁_al, e₂_al]
      rw [h_orthonormal_inner2 _ _ _ _ (f₁ θ) (f₂ θ) hf₁_sq hf₂_sq (hf₁_f₂ θ)]
      ring
    have hdet_e : det3Vec (deriv K.curve θ) (e₁_al θ) (e₂_al θ) = ‖deriv K.curve θ‖ := by
      change det3Vec (d_K θ) (e₁_al θ) (e₂_al θ) = ‖d_K θ‖
      rw [h_det_right]
      dsimp [e₁_al, e₂_al]
      rw [h_cross_rot, hcs_β, one_smul, ← h_det_right]
      exact hf_det θ
    exact ⟨he₁_norm, he₂_norm, hd_e₁, hd_e₂, he₁_e₂, hdet_e⟩
  have he_col : ∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ),
      e₁_al (θ₀ + φ) = n₁ ∧ e₂_al (θ₀ + φ) = n₂ := by
    intro φ hφ
    dsimp [e₁_al, e₂_al]
    rw [hf₁_col φ hφ, hf₂_col φ hφ, hcos, hsin]
    exact ⟨hn₁_exp.symm, hn₂_exp.symm⟩
  have he₁_bb_eq :
      let e₁_bb := fun θ : ℝ =>
        (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)‖) •
          crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)
      ∀ θ : ℝ, e₁_bb θ = Q (Real.cos β₀ • e₁_al θ - Real.sin β₀ • e₂_al θ) := by
    intro e₁_bb θ
    have h_inv_rot : Real.cos β₀ • e₁_al θ - Real.sin β₀ • e₂_al θ = f₁ θ := by
      have hcs_β : Real.cos β₀ ^ 2 + Real.sin β₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq β₀
      apply h_ext3 <;>
        simp only [e₁_al, e₂_al, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · linear_combination (f₁ θ 0) * hcs_β
      · linear_combination (f₁ θ 1) * hcs_β
      · linear_combination (f₁ θ 2) * hcs_β
    rw [h_inv_rot]
    exact hQ_f₁ θ
  
  have hQ_lk : ∀ (γ₁ γ₂ : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ → ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      gaussLinking (fun s => Q (γ₁ s)) (fun t => Q (γ₂ t)) = gaussLinking γ₁ γ₂ := by
    intro γ₁ γ₂ hγ₁ hγ₂
    have hd₁ : ∀ s : ℝ, deriv (fun x => Q (γ₁ x)) s = Q (deriv γ₁ s) := by
      intro s
      have hdiff : DifferentiableAt ℝ γ₁ s :=
        (hγ₁.differentiable (by decide)).differentiableAt
      exact (Q.hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv
    have hd₂ : ∀ t : ℝ, deriv (fun y => Q (γ₂ y)) t = Q (deriv γ₂ t) := by
      intro t
      have hdiff : DifferentiableAt ℝ γ₂ t :=
        (hγ₂.differentiable (by decide)).differentiableAt
      exact (Q.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
    unfold gaussLinking
    congr 1
    congr 1
    funext s
    congr 1
    funext t
    rw [hd₁ s, hd₂ t, ← map_sub Q (γ₁ s) (γ₂ t),
      hQ_det (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t),
      hQ_norm (γ₁ s - γ₂ t)]
  exact ⟨e₁_al, e₂_al, β₀, he₁_smooth, he₂_smooth, he_per, he_frame, he_col, he₁_bb_eq, hQ_lk⟩


theorem thin_orthonormal_tube_family_regularity : ∀ (K : Knot) (e₁ e₂ : ℝ → R3) (v_min c_ch M₂ : ℝ) (avoid : Set R3) (r_max : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) e₁ →
      ContDiff ℝ (⊤ : ℕ∞) e₂ →
      (∀ θ : ℝ, e₁ (θ + 2 * Real.pi) = e₁ θ ∧ e₂ (θ + 2 * Real.pi) = e₂ θ) →
      (∀ θ : ℝ,
        ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
        inner ℝ (deriv K.curve θ) (e₁ θ) = 0 ∧
        inner ℝ (deriv K.curve θ) (e₂ θ) = 0 ∧
        inner ℝ (e₁ θ) (e₂ θ) = 0 ∧
        det3Vec (deriv K.curve θ) (e₁ θ) (e₂ θ) = ‖deriv K.curve θ‖) →
      0 < v_min → 0 < c_ch → 0 < M₂ →
      (∀ t : ℝ, v_min ≤ ‖deriv K.curve t‖) →
      (∀ t : ℝ, ∀ h ∈ Set.Icc (-Real.pi) Real.pi, c_ch * |h| ≤ ‖K.curve (t + h) - K.curve t‖) →
      (∀ t u : ℝ, ‖K.curve (t + u) - K.curve t - u • deriv K.curve t‖ ≤ M₂ * u ^ 2) →
      IsClosed avoid →
      Disjoint (Set.range K.curve) avoid →
      0 < r_max →
      ∃ r_tube : ℝ,
        0 < r_tube ∧
        r_tube ≤ r_max ∧
        ∀ (k : ℤ) (α : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) α →
          (∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + (k : ℝ) * (2 * Real.pi)) →
          let τ := fun p : ℝ × (ℝ × ℝ) =>
            K.curve p.1 + r_tube •
              ((p.2.1 * Real.cos (α p.1) - p.2.2 * Real.sin (α p.1)) • e₁ p.1 +
               (p.2.1 * Real.sin (α p.1) + p.2.2 * Real.cos (α p.1)) • e₂ p.1)
          ContDiff ℝ (⊤ : ℕ∞) τ ∧
          (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) ∧
          (∀ θ, τ (θ, (0, 0)) = K.curve θ) ∧
          Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
          (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
            let L := fderiv ℝ τ (θ, w)
            0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
          (∀ θ : ℝ, ∀ w ∈ openDisk2 1, ‖τ (θ, w) - K.curve θ‖ < r_max) ∧
          Disjoint (τ '' Set.prod Set.univ (openDisk2 1)) avoid :=
by
  intro K e₁ e₂ v_min c_ch M₂ avoid r_max
    he₁ he₂ he_per he_frame
    hv_pos hc_pos hM₂_pos hv_bd hChord hTay
    hClosed hDisjK hrmax_pos
  have hex_av : ∃ r_av : ℝ,
      0 < r_av ∧ ∀ (θ : ℝ) (y : R3), ‖y - K.curve θ‖ < r_av → y ∉ avoid := by
    by_cases hav : avoid.Nonempty
    · let I : Set ℝ := Set.Icc 0 (2 * Real.pi)
      let C : Set R3 := K.curve '' I
      have hC_comp : IsCompact C := isCompact_Icc.image K.smooth.continuous
      have hC_ne : C.Nonempty := ⟨K.curve 0, 0, ⟨le_rfl, le_of_lt Real.two_pi_pos⟩, rfl⟩
      obtain ⟨x₀, ⟨θ₀, _, rfl⟩, hx₀_min⟩ :=
        hC_comp.exists_isMinOn hC_ne (Metric.continuous_infDist_pt avoid).continuousOn
      let r_av : ℝ := Metric.infDist (K.curve θ₀) avoid
      have hnot_in : K.curve θ₀ ∉ avoid := Set.disjoint_left.mp hDisjK ⟨θ₀, rfl⟩
      have hr_av_pos : 0 < r_av := (hClosed.notMem_iff_infDist_pos hav).mp hnot_in
      refine ⟨r_av, hr_av_pos, ?_⟩
      intro θ y hy_lt hy_av
      have hK_per : Function.Periodic K.curve (2 * Real.pi) := K.periodic
      obtain ⟨s, hs, hKs⟩ := hK_per.exists_mem_Ico₀ Real.two_pi_pos θ
      have hsC : K.curve s ∈ C := ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩
      have hmin_le : r_av ≤ Metric.infDist (K.curve s) avoid :=
        isMinOn_iff.mp hx₀_min _ hsC
      rw [← hKs] at hmin_le
      have hdist_le : Metric.infDist (K.curve θ) avoid ≤ ‖y - K.curve θ‖ := by
        calc Metric.infDist (K.curve θ) avoid
          _ ≤ dist (K.curve θ) y := Metric.infDist_le_dist_of_mem hy_av
          _ = ‖y - K.curve θ‖ := by rw [dist_comm, dist_eq_norm]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hav
      refine ⟨1, zero_lt_one, ?_⟩
      intro _ y _ hy_av
      rw [hav] at hy_av
      exact hy_av
  obtain ⟨r_av, hr_av_pos, hr_av⟩ := hex_av

  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hde₁_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv e₁) := (htop ▸ he₁).deriv'
  have hde₂_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv e₂) := (htop ▸ he₂).deriv'
  have hde₁_per : Function.Periodic (deriv e₁) (2 * Real.pi) := by
    intro t
    have hfun : (fun s => e₁ (s + 2 * Real.pi)) = e₁ := funext (fun s => (he_per s).1)
    calc deriv e₁ (t + 2 * Real.pi)
      _ = deriv (fun s => e₁ (s + 2 * Real.pi)) t :=
          (deriv_comp_add_const e₁ (2 * Real.pi) t).symm
      _ = deriv e₁ t := by rw [hfun]
  have hde₂_per : Function.Periodic (deriv e₂) (2 * Real.pi) := by
    intro t
    have hfun : (fun s => e₂ (s + 2 * Real.pi)) = e₂ := funext (fun s => (he_per s).2)
    calc deriv e₂ (t + 2 * Real.pi)
      _ = deriv (fun s => e₂ (s + 2 * Real.pi)) t :=
          (deriv_comp_add_const e₂ (2 * Real.pi) t).symm
      _ = deriv e₂ t := by rw [hfun]
  let Φ_e : ℝ → ℝ := fun t => ‖deriv e₁ t‖ + ‖deriv e₂ t‖
  have hΦ_cont : Continuous Φ_e :=
    hde₁_smooth.continuous.norm.add hde₂_smooth.continuous.norm
  have hΦ_per : Function.Periodic Φ_e (2 * Real.pi) := by
    intro t
    dsimp only [Φ_e]
    rw [hde₁_per t, hde₂_per t]
  have hI_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_rfl, le_of_lt Real.two_pi_pos⟩
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hΦ_cont.continuousOn
  let M_e : ℝ := max 1 (Φ_e t_max)
  have hMe_pos : 0 < M_e := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hde_bd : ∀ θ : ℝ, ‖deriv e₁ θ‖ ≤ M_e ∧ ‖deriv e₂ θ‖ ≤ M_e := by
    intro θ
    obtain ⟨s, hs, hΦs⟩ := hΦ_per.exists_mem_Ico₀ Real.two_pi_pos θ
    have hle : Φ_e θ ≤ M_e := by
      rw [hΦs]
      exact le_trans (isMaxOn_iff.mp ht_max s (Set.Ico_subset_Icc_self hs)) (le_max_right _ _)
    dsimp only [Φ_e] at hle
    exact ⟨by linarith [norm_nonneg (deriv e₂ θ)], by linarith [norm_nonneg (deriv e₁ θ)]⟩
  have he₁_diff : Differentiable ℝ e₁ := he₁.differentiable (by simp)
  have he₂_diff : Differentiable ℝ e₂ := he₂.differentiable (by simp)
  have he_lip : ∀ (θ h : ℝ),
      ‖e₁ (θ + h) - e₁ θ‖ ≤ M_e * |h| ∧ ‖e₂ (θ + h) - e₂ θ‖ ≤ M_e * |h| := by
    intro θ h
    constructor
    · have h1 : ‖e₁ (θ + h) - e₁ θ‖ ≤ M_e * ‖(θ + h) - θ‖ :=
        (convex_uIcc θ (θ + h)).norm_image_sub_le_of_norm_deriv_le
          (fun t _ => he₁_diff t) (fun t _ => (hde_bd t).1) Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [add_sub_cancel_left, Real.norm_eq_abs] using h1
    · have h2 : ‖e₂ (θ + h) - e₂ θ‖ ≤ M_e * ‖(θ + h) - θ‖ :=
        (convex_uIcc θ (θ + h)).norm_image_sub_le_of_norm_deriv_le
          (fun t _ => he₂_diff t) (fun t _ => (hde_bd t).2) Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [add_sub_cancel_left, Real.norm_eq_abs] using h2

  have norm_orth_sq : ∀ (θ a b : ℝ), ‖a • e₁ θ + b • e₂ θ‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro θ a b
    obtain ⟨he₁_n, he₂_n, _, _, he₁₂_orth, _⟩ := he_frame θ
    have h21 : inner ℝ (e₂ θ) (e₁ θ) = 0 := by rw [real_inner_comm, he₁₂_orth]
    have he₁_self : inner ℝ (e₁ θ) (e₁ θ) = 1 := by
      rw [real_inner_self_eq_norm_sq, he₁_n]
      norm_num
    have he₂_self : inner ℝ (e₂ θ) (e₂ θ) = 1 := by
      rw [real_inner_self_eq_norm_sq, he₂_n]
      norm_num
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he₁_self, he₂_self, he₁₂_orth, h21]
    ring
  have rot_sq : ∀ (w : ℝ × ℝ) (φ : ℝ),
      (w.1 * Real.cos φ - w.2 * Real.sin φ) ^ 2 +
        (w.1 * Real.sin φ + w.2 * Real.cos φ) ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
    intro w φ
    have hcs := Real.cos_sq_add_sin_sq φ
    linear_combination (w.1 ^ 2 + w.2 ^ 2) * hcs

  let r_tube : ℝ :=
    min (min r_max r_av) (min (c_ch * v_min / (8 * M₂)) (v_min / (8 * M_e)))
  have hr_pos : 0 < r_tube :=
    lt_min (lt_min hrmax_pos hr_av_pos) (lt_min (by positivity) (by positivity))
  have hr_le_max : r_tube ≤ r_max := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_av : r_tube ≤ r_av := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_ch : r_tube ≤ c_ch * v_min / (8 * M₂) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_me : r_tube ≤ v_min / (8 * M_e) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h8M₂_r : 8 * M₂ * r_tube ≤ c_ch * v_min := by
    have hden : 0 < 8 * M₂ := by positivity
    have := (le_div_iff₀ hden).mp hr_le_ch
    linarith
  have h8Me_r : 8 * M_e * r_tube ≤ v_min := by
    have hden : 0 < 8 * M_e := by positivity
    have := (le_div_iff₀ hden).mp hr_le_me
    linarith

  refine ⟨r_tube, hr_pos, hr_le_max, ?_⟩
  intro k α hα_smooth hα_per τ
  have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ := by
    have hw₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hw₂ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hα_p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => α p.1) :=
      hα_smooth.comp contDiff_fst
    have hu₁ : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (ℝ × ℝ) => p.2.1 * Real.cos (α p.1) - p.2.2 * Real.sin (α p.1)) :=
      (hw₁.mul hα_p.cos).sub (hw₂.mul hα_p.sin)
    have hu₂ : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (ℝ × ℝ) => p.2.1 * Real.sin (α p.1) + p.2.2 * Real.cos (α p.1)) :=
      (hw₁.mul hα_p.sin).add (hw₂.mul hα_p.cos)
    exact (K.smooth.comp contDiff_fst).add
      ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × (ℝ × ℝ) => r_tube)).smul
        ((hu₁.smul (he₁.comp contDiff_fst)).add (hu₂.smul (he₂.comp contDiff_fst))))
  have hτ_per : ∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w) := by
    intro θ w
    dsimp only [τ]
    rw [K.periodic θ, hα_per θ, Real.cos_add_int_mul_two_pi (α θ) k,
      Real.sin_add_int_mul_two_pi (α θ) k, (he_per θ).1, (he_per θ).2]
  have hτ_core : ∀ θ, τ (θ, (0, 0)) = K.curve θ := by
    intro θ
    dsimp only [τ]
    simp
  have hτ_rad_lt : ∀ (θ : ℝ), ∀ w ∈ openDisk2 1, ‖τ (θ, w) - K.curve θ‖ < r_tube := by
    intro θ w hw
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
    let u₁ : ℝ := w.1 * Real.cos (α θ) - w.2 * Real.sin (α θ)
    let u₂ : ℝ := w.1 * Real.sin (α θ) + w.2 * Real.cos (α θ)
    have hnorm_sq : ‖u₁ • e₁ θ + u₂ • e₂ θ‖ ^ 2 < 1 := by
      rw [norm_orth_sq θ u₁ u₂]
      dsimp only [u₁, u₂]
      rw [rot_sq w (α θ)]
      linarith
    have hnorm_lt : ‖u₁ • e₁ θ + u₂ • e₂ θ‖ < 1 := by
      have hnn : 0 ≤ ‖u₁ • e₁ θ + u₂ • e₂ θ‖ := norm_nonneg _
      nlinarith
    have hsub : τ (θ, w) - K.curve θ = r_tube • (u₁ • e₁ θ + u₂ • e₂ θ) := by
      dsimp only [τ, u₁, u₂]
      exact add_sub_cancel_left _ _
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    nlinarith

  have hτ_inj : Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) := by
    rintro ⟨θ₁, w⟩ ⟨hθ₁, hw⟩ ⟨θ₂, w'⟩ ⟨hθ₂, hw'⟩ hEq
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
    have hw'_sq : w'.1 ^ 2 + w'.2 ^ 2 < 1 ^ 2 := hw'
    let u₁ : ℝ := w.1 * Real.cos (α θ₁) - w.2 * Real.sin (α θ₁)
    let u₂ : ℝ := w.1 * Real.sin (α θ₁) + w.2 * Real.cos (α θ₁)
    let u₁' : ℝ := w'.1 * Real.cos (α θ₂) - w'.2 * Real.sin (α θ₂)
    let u₂' : ℝ := w'.1 * Real.sin (α θ₂) + w'.2 * Real.cos (α θ₂)
    have hu_sq : u₁ ^ 2 + u₂ ^ 2 < 1 := by
      dsimp only [u₁, u₂]; rw [rot_sq w (α θ₁)]; linarith
    have hu'_sq : u₁' ^ 2 + u₂' ^ 2 < 1 := by
      dsimp only [u₁', u₂']; rw [rot_sq w' (α θ₂)]; linarith
    have hu₁'_abs : |u₁'| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u₂'], by nlinarith [sq_nonneg u₂']⟩
    have hu₂'_abs : |u₂'| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u₁'], by nlinarith [sq_nonneg u₁']⟩
    let v₁ : ℝ := r_tube * u₁
    let v₂ : ℝ := r_tube * u₂
    let v₁' : ℝ := r_tube * u₁'
    let v₂' : ℝ := r_tube * u₂'
    have hv₁'_abs : |v₁'| ≤ r_tube := by
      dsimp only [v₁']; rw [abs_mul, abs_of_pos hr_pos]; nlinarith
    have hv₂'_abs : |v₂'| ≤ r_tube := by
      dsimp only [v₂']; rw [abs_mul, abs_of_pos hr_pos]; nlinarith
    have hv_norm : ∀ θ : ℝ, ‖v₁ • e₁ θ + v₂ • e₂ θ‖ ≤ r_tube := by
      intro θ
      have hsq : ‖v₁ • e₁ θ + v₂ • e₂ θ‖ ^ 2 ≤ r_tube ^ 2 := by
        rw [norm_orth_sq θ v₁ v₂]
        dsimp only [v₁, v₂]
        nlinarith [sq_pos_of_pos hr_pos]
      nlinarith [norm_nonneg (v₁ • e₁ θ + v₂ • e₂ θ)]
    have hv'_norm : ∀ θ : ℝ, ‖v₁' • e₁ θ + v₂' • e₂ θ‖ ≤ r_tube := by
      intro θ
      have hsq : ‖v₁' • e₁ θ + v₂' • e₂ θ‖ ^ 2 ≤ r_tube ^ 2 := by
        rw [norm_orth_sq θ v₁' v₂']
        dsimp only [v₁', v₂']
        nlinarith [sq_pos_of_pos hr_pos]
      nlinarith [norm_nonneg (v₁' • e₁ θ + v₂' • e₂ θ)]
    have hWrap : ∃ h ∈ Set.Icc (-Real.pi) Real.pi,
        K.curve (θ₁ + h) = K.curve θ₂ ∧
        e₁ (θ₁ + h) = e₁ θ₂ ∧
        e₂ (θ₁ + h) = e₂ θ₂ ∧
        (h = 0 → θ₁ = θ₂) := by
      by_cases hlt : θ₂ - θ₁ < -Real.pi
      · refine ⟨θ₂ - θ₁ + 2 * Real.pi, ⟨by linarith [hθ₁.2, hθ₂.1], by linarith⟩, ?_, ?_, ?_, ?_⟩
        · have hsh : θ₁ + (θ₂ - θ₁ + 2 * Real.pi) = θ₂ + 2 * Real.pi := by ring
          rw [hsh, K.periodic θ₂]
        · have hsh : θ₁ + (θ₂ - θ₁ + 2 * Real.pi) = θ₂ + 2 * Real.pi := by ring
          rw [hsh, (he_per θ₂).1]
        · have hsh : θ₁ + (θ₂ - θ₁ + 2 * Real.pi) = θ₂ + 2 * Real.pi := by ring
          rw [hsh, (he_per θ₂).2]
        · intro hh0; linarith [hθ₁.2, hθ₂.1]
      · by_cases hgt : Real.pi < θ₂ - θ₁
        · refine ⟨θ₂ - θ₁ - 2 * Real.pi, ⟨by linarith, by linarith [hθ₁.1, hθ₂.2]⟩, ?_, ?_, ?_, ?_⟩
          · have hsh : (θ₁ + (θ₂ - θ₁ - 2 * Real.pi)) + 2 * Real.pi = θ₂ := by ring
            rw [← K.periodic (θ₁ + (θ₂ - θ₁ - 2 * Real.pi)), hsh]
          · have hsh : (θ₁ + (θ₂ - θ₁ - 2 * Real.pi)) + 2 * Real.pi = θ₂ := by ring
            rw [← (he_per (θ₁ + (θ₂ - θ₁ - 2 * Real.pi))).1, hsh]
          · have hsh : (θ₁ + (θ₂ - θ₁ - 2 * Real.pi)) + 2 * Real.pi = θ₂ := by ring
            rw [← (he_per (θ₁ + (θ₂ - θ₁ - 2 * Real.pi))).2, hsh]
          · intro hh0; linarith [hθ₁.1, hθ₂.2]
        · refine ⟨θ₂ - θ₁, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
          · rw [add_sub_cancel]
          · rw [add_sub_cancel]
          · rw [add_sub_cancel]
          · intro hh0; linarith
    obtain ⟨h, hh_Icc, hK_sh, he₁_sh, he₂_sh, hh_zero⟩ := hWrap
    have hDiff : K.curve (θ₁ + h) - K.curve θ₁ =
        (v₁ • e₁ θ₁ + v₂ • e₂ θ₁) - (v₁' • e₁ (θ₁ + h) + v₂' • e₂ (θ₁ + h)) := by
      have hEq' : K.curve θ₁ + (v₁ • e₁ θ₁ + v₂ • e₂ θ₁) =
          K.curve (θ₁ + h) + (v₁' • e₁ (θ₁ + h) + v₂' • e₂ (θ₁ + h)) := by
        rw [hK_sh, he₁_sh, he₂_sh]
        simpa only [τ, u₁, u₂, u₁', u₂', v₁, v₂, v₁', v₂', smul_add, smul_smul] using hEq
      ext i
      have hi := congrArg (fun x : R3 => x i) hEq'
      simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
      linarith
    have hch_bd : c_ch * |h| ≤ 2 * r_tube := by
      calc c_ch * |h|
        _ ≤ ‖K.curve (θ₁ + h) - K.curve θ₁‖ := hChord θ₁ h hh_Icc
        _ = ‖(v₁ • e₁ θ₁ + v₂ • e₂ θ₁) - (v₁' • e₁ (θ₁ + h) + v₂' • e₂ (θ₁ + h))‖ := by
            rw [hDiff]
        _ ≤ ‖v₁ • e₁ θ₁ + v₂ • e₂ θ₁‖ + ‖v₁' • e₁ (θ₁ + h) + v₂' • e₂ (θ₁ + h)‖ :=
            norm_sub_le _ _
        _ ≤ r_tube + r_tube := add_le_add (hv_norm θ₁) (hv'_norm (θ₁ + h))
        _ = 2 * r_tube := by ring
    have h4M₂_h : 4 * M₂ * |h| ≤ v_min := by
      have h1 : c_ch * (4 * M₂ * |h|) ≤ c_ch * v_min := by
        calc c_ch * (4 * M₂ * |h|)
          _ = 4 * M₂ * (c_ch * |h|) := by ring
          _ ≤ 4 * M₂ * (2 * r_tube) := mul_le_mul_of_nonneg_left hch_bd (by positivity)
          _ = 8 * M₂ * r_tube := by ring
          _ ≤ c_ch * v_min := h8M₂_r
      nlinarith
    let T₁ : R3 := deriv K.curve θ₁
    let Z : R3 := h • T₁ + (v₁' - v₁) • e₁ θ₁ + (v₂' - v₂) • e₂ θ₁
    have hZ_alt : Z = -(K.curve (θ₁ + h) - K.curve θ₁ - h • T₁) -
        v₁' • (e₁ (θ₁ + h) - e₁ θ₁) - v₂' • (e₂ (θ₁ + h) - e₂ θ₁) := by
      dsimp only [Z]
      rw [hDiff]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hZ_lo : v_min * |h| ≤ ‖Z‖ := by
      obtain ⟨_, _, hTe₁, hTe₂, _, _⟩ := he_frame θ₁
      have hT₁_norm : v_min ≤ ‖T₁‖ := hv_bd θ₁
      have hT₁_pos : 0 < ‖T₁‖ := lt_of_lt_of_le hv_pos hT₁_norm
      have h_inner : inner ℝ T₁ Z = h * ‖T₁‖ ^ 2 := by
        dsimp only [Z, T₁]
        simp only [inner_add_right, inner_smul_right, hTe₁, hTe₂, real_inner_self_eq_norm_sq]
        ring
      have hcs : ‖T₁‖ * (‖T₁‖ * |h|) ≤ ‖T₁‖ * ‖Z‖ := by
        calc ‖T₁‖ * (‖T₁‖ * |h|)
          _ = |h| * ‖T₁‖ ^ 2 := by ring
          _ = |h * ‖T₁‖ ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖T₁‖)]
          _ = |inner ℝ T₁ Z| := by rw [h_inner]
          _ ≤ ‖T₁‖ * ‖Z‖ := abs_real_inner_le_norm T₁ Z
      have hTh_le : ‖T₁‖ * |h| ≤ ‖Z‖ := le_of_mul_le_mul_left hcs hT₁_pos
      exact le_trans (mul_le_mul_of_nonneg_right hT₁_norm (abs_nonneg h)) hTh_le
    have hZ_hi : 4 * ‖Z‖ ≤ 2 * v_min * |h| := by
      obtain ⟨he₁_lip, he₂_lip⟩ := he_lip θ₁ h
      have htri : ‖Z‖ ≤ M₂ * h ^ 2 + |v₁'| * (M_e * |h|) + |v₂'| * (M_e * |h|) := by
        rw [hZ_alt]
        calc ‖-(K.curve (θ₁ + h) - K.curve θ₁ - h • T₁) -
                v₁' • (e₁ (θ₁ + h) - e₁ θ₁) - v₂' • (e₂ (θ₁ + h) - e₂ θ₁)‖
          _ ≤ ‖-(K.curve (θ₁ + h) - K.curve θ₁ - h • T₁) - v₁' • (e₁ (θ₁ + h) - e₁ θ₁)‖ +
                ‖v₂' • (e₂ (θ₁ + h) - e₂ θ₁)‖ := norm_sub_le _ _
          _ ≤ ‖-(K.curve (θ₁ + h) - K.curve θ₁ - h • T₁)‖ +
                ‖v₁' • (e₁ (θ₁ + h) - e₁ θ₁)‖ + ‖v₂' • (e₂ (θ₁ + h) - e₂ θ₁)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ = ‖K.curve (θ₁ + h) - K.curve θ₁ - h • T₁‖ +
                |v₁'| * ‖e₁ (θ₁ + h) - e₁ θ₁‖ + |v₂'| * ‖e₂ (θ₁ + h) - e₂ θ₁‖ := by
              simp only [norm_neg, norm_smul, Real.norm_eq_abs]
          _ ≤ M₂ * h ^ 2 + |v₁'| * (M_e * |h|) + |v₂'| * (M_e * |h|) :=
              add_le_add (add_le_add (hTay θ₁ h)
                (mul_le_mul_of_nonneg_left he₁_lip (abs_nonneg v₁')))
                (mul_le_mul_of_nonneg_left he₂_lip (abs_nonneg v₂'))
      have hh_sq : h ^ 2 = |h| * |h| := by rw [← sq, sq_abs]
      have hv₁'_mul : |v₁'| * (M_e * |h|) ≤ r_tube * (M_e * |h|) :=
        mul_le_mul_of_nonneg_right hv₁'_abs (by positivity)
      have hv₂'_mul : |v₂'| * (M_e * |h|) ≤ r_tube * (M_e * |h|) :=
        mul_le_mul_of_nonneg_right hv₂'_abs (by positivity)
      rw [hh_sq] at htri
      nlinarith [abs_nonneg h]
    have hh_eq0 : h = 0 := by
      have habs0 : |h| = 0 := by nlinarith [abs_nonneg h]
      exact abs_eq_zero.mp habs0
    have hθ_eq : θ₁ = θ₂ := hh_zero hh_eq0
    have hEq1 : τ (θ₁, w) = τ (θ₁, w') := by
      simpa only [← hθ_eq] using hEq
    let u₁'' : ℝ := w'.1 * Real.cos (α θ₁) - w'.2 * Real.sin (α θ₁)
    let u₂'' : ℝ := w'.1 * Real.sin (α θ₁) + w'.2 * Real.cos (α θ₁)
    have h0_vec : r_tube • ((u₁ - u₁'') • e₁ θ₁ + (u₂ - u₂'') • e₂ θ₁) = 0 := by
      ext i
      have hi := congrArg (fun x : R3 => x i) hEq1
      simp only [τ, u₁, u₂, u₁'', u₂'', PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul] at hi ⊢
      linarith
    have h0_sq : r_tube ^ 2 * ((u₁ - u₁'') ^ 2 + (u₂ - u₂'') ^ 2) = 0 := by
      have hn : ‖r_tube • ((u₁ - u₁'') • e₁ θ₁ + (u₂ - u₂'') • e₂ θ₁)‖ ^ 2 = 0 := by
        rw [h0_vec, norm_zero]
        norm_num
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_orth_sq] at hn
      exact hn
    have hsum_sq0 : (u₁ - u₁'') ^ 2 + (u₂ - u₂'') ^ 2 = 0 :=
      (mul_eq_zero.mp h0_sq).resolve_left (ne_of_gt (sq_pos_of_pos hr_pos))
    have hu₁_eq : u₁ - u₁'' = 0 := by
      nlinarith [sq_nonneg (u₁ - u₁''), sq_nonneg (u₂ - u₂'')]
    have hu₂_eq : u₂ - u₂'' = 0 := by
      nlinarith [sq_nonneg (u₁ - u₁''), sq_nonneg (u₂ - u₂'')]
    have hcs1 := Real.cos_sq_add_sin_sq (α θ₁)
    have hw₁_eq : w.1 = w'.1 := by
      have hdiff1 : w.1 - w'.1 = 0 := by
        dsimp only [u₁, u₂, u₁'', u₂''] at hu₁_eq hu₂_eq
        linear_combination Real.cos (α θ₁) * hu₁_eq + Real.sin (α θ₁) * hu₂_eq -
          (w.1 - w'.1) * hcs1
      linarith
    have hw₂_eq : w.2 = w'.2 := by
      have hdiff2 : w.2 - w'.2 = 0 := by
        dsimp only [u₁, u₂, u₁'', u₂''] at hu₁_eq hu₂_eq
        linear_combination -Real.sin (α θ₁) * hu₁_eq + Real.cos (α θ₁) * hu₂_eq -
          (w.2 - w'.2) * hcs1
      linarith
    exact Prod.ext hθ_eq (Prod.ext hw₁_eq hw₂_eq)

  have hτ_det : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
      let L := fderiv ℝ τ (θ, w)
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    intro θ w hw L
    have hF : HasFDerivAt τ L (θ, w) :=
      (hτ_smooth.differentiable (by simp) (θ, w)).hasFDerivAt
    let c : ℝ := Real.cos (α θ)
    let s : ℝ := Real.sin (α θ)
    let V₁ : R3 := r_tube • (c • e₁ θ + s • e₂ θ)
    let V₂ : R3 := r_tube • (-s • e₁ θ + c • e₂ θ)
    have hL₁ : L (0, (1, 0)) = V₁ := by
      let φ₁ : ℝ → ℝ × (ℝ × ℝ) := fun t => (θ, (w.1 + t, w.2))
      have hφ₁_0 : φ₁ 0 = (θ, w) := by ext <;> simp [φ₁]
      have hφ₁_d : HasDerivAt φ₁ (0, (1, 0)) 0 :=
        (hasDerivAt_const (0 : ℝ) θ).prodMk
          (((hasDerivAt_id (0 : ℝ)).const_add w.1).prodMk (hasDerivAt_const (0 : ℝ) w.2))
      have hcomp : HasDerivAt (τ ∘ φ₁) (L (0, (1, 0))) 0 :=
        (hφ₁_0.symm ▸ hF).comp_hasDerivAt 0 hφ₁_d
      have hfun : (τ ∘ φ₁) = fun t => τ (θ, w) + t • V₁ := by
        funext t
        ext i
        simp only [Function.comp_apply, τ, φ₁, V₁, c, s,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfun] at hcomp
      have hlin : HasDerivAt (fun t : ℝ => τ (θ, w) + t • V₁) V₁ 0 := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const V₁).const_add (τ (θ, w))
      exact hcomp.unique hlin
    have hL₂ : L (0, (0, 1)) = V₂ := by
      let φ₂ : ℝ → ℝ × (ℝ × ℝ) := fun t => (θ, (w.1, w.2 + t))
      have hφ₂_0 : φ₂ 0 = (θ, w) := by ext <;> simp [φ₂]
      have hφ₂_d : HasDerivAt φ₂ (0, (0, 1)) 0 :=
        (hasDerivAt_const (0 : ℝ) θ).prodMk
          ((hasDerivAt_const (0 : ℝ) w.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add w.2))
      have hcomp : HasDerivAt (τ ∘ φ₂) (L (0, (0, 1))) 0 :=
        (hφ₂_0.symm ▸ hF).comp_hasDerivAt 0 hφ₂_d
      have hfun : (τ ∘ φ₂) = fun t => τ (θ, w) + t • V₂ := by
        funext t
        ext i
        simp only [Function.comp_apply, τ, φ₂, V₂, c, s,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfun] at hcomp
      have hlin : HasDerivAt (fun t : ℝ => τ (θ, w) + t • V₂) V₂ 0 := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const V₂).const_add (τ (θ, w))
      exact hcomp.unique hlin
    let u₁ : ℝ := w.1 * c - w.2 * s
    let u₂ : ℝ := w.1 * s + w.2 * c
    let b₁ : ℝ := r_tube * (-w.1 * s - w.2 * c) * deriv α θ
    let b₂ : ℝ := r_tube * (w.1 * c - w.2 * s) * deriv α θ
    let D : R3 := u₁ • deriv e₁ θ + u₂ • deriv e₂ θ
    have hL₀ : L (1, (0, 0)) = deriv K.curve θ + b₁ • e₁ θ + b₂ • e₂ θ + r_tube • D := by
      have hφ₀_d : HasDerivAt (fun t : ℝ => (t, w)) (1, (0, 0)) θ :=
        (hasDerivAt_id θ).prodMk (hasDerivAt_const θ w)
      have hcomp0 : HasDerivAt (τ ∘ fun t : ℝ => (t, w)) (L (1, (0, 0))) θ :=
        hF.comp_hasDerivAt θ hφ₀_d
      have hcomp : HasDerivAt (fun t : ℝ => τ (t, w)) (L (1, (0, 0))) θ := hcomp0
      have hK_d : HasDerivAt K.curve (deriv K.curve θ) θ :=
        (K.smooth.differentiable (by simp) θ).hasDerivAt
      have he₁_d : HasDerivAt e₁ (deriv e₁ θ) θ := (he₁_diff θ).hasDerivAt
      have he₂_d : HasDerivAt e₂ (deriv e₂ θ) θ := (he₂_diff θ).hasDerivAt
      have hα_d : HasDerivAt α (deriv α θ) θ :=
        (hα_smooth.differentiable (by simp) θ).hasDerivAt
      have hc₁ : HasDerivAt (fun t => w.1 * Real.cos (α t) - w.2 * Real.sin (α t))
          (w.1 * (-Real.sin (α θ) * deriv α θ) - w.2 * (Real.cos (α θ) * deriv α θ)) θ :=
        (hα_d.cos.const_mul w.1).sub (hα_d.sin.const_mul w.2)
      have hc₂ : HasDerivAt (fun t => w.1 * Real.sin (α t) + w.2 * Real.cos (α t))
          (w.1 * (Real.cos (α θ) * deriv α θ) + w.2 * (-Real.sin (α θ) * deriv α θ)) θ :=
        (hα_d.sin.const_mul w.1).add (hα_d.cos.const_mul w.2)
      have hraw :=
        hK_d.add (((hc₁.fun_smul he₁_d).add (hc₂.fun_smul he₂_d)).const_smul r_tube)
      rw [hcomp.unique hraw]
      ext i
      simp only [u₁, u₂, b₁, b₂, D, c, s,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hdet_alg :
        det3Vec (deriv K.curve θ + b₁ • e₁ θ + b₂ • e₂ θ + r_tube • D) V₁ V₂ =
          r_tube ^ 2 * (c ^ 2 + s ^ 2) *
            (det3Vec (deriv K.curve θ) (e₁ θ) (e₂ θ) + r_tube * det3Vec D (e₁ θ) (e₂ θ)) := by
      dsimp only [V₁, V₂]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    obtain ⟨he₁_n, he₂_n, _, _, he₁₂_orth, hdet_K⟩ := he_frame θ
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (α θ)
    rw [hL₀, hL₁, hL₂, hdet_alg, hcs, mul_one, hdet_K]
    let N : R3 := BraidClosure.mkR3
      (e₁ θ 1 * e₂ θ 2 - e₁ θ 2 * e₂ θ 1)
      (e₁ θ 2 * e₂ θ 0 - e₁ θ 0 * e₂ θ 2)
      (e₁ θ 0 * e₂ θ 1 - e₁ θ 1 * e₂ θ 0)
    have hdet_inner : det3Vec D (e₁ θ) (e₂ θ) = inner ℝ D N := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [N, BraidClosure.mkR3, det3Vec]
      ring
    have hN_sq : ‖N‖ ^ 2 = ‖e₁ θ‖ ^ 2 * ‖e₂ θ‖ ^ 2 - (inner ℝ (e₁ θ) (e₂ θ)) ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      simp [N, BraidClosure.mkR3]
      ring
    rw [he₁_n, he₂_n, he₁₂_orth] at hN_sq
    have hN_norm : ‖N‖ = 1 := by nlinarith [norm_nonneg N]
    have hdetD_abs : |det3Vec D (e₁ θ) (e₂ θ)| ≤ ‖D‖ := by
      calc |det3Vec D (e₁ θ) (e₂ θ)|
        _ = |inner ℝ D N| := by rw [hdet_inner]
        _ ≤ ‖D‖ * ‖N‖ := abs_real_inner_le_norm D N
        _ = ‖D‖ := by rw [hN_norm, mul_one]
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
    have hu_sq : u₁ ^ 2 + u₂ ^ 2 < 1 := by
      dsimp only [u₁, u₂, c, s]; rw [rot_sq w (α θ)]; linarith
    have hu₁_abs : |u₁| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u₂], by nlinarith [sq_nonneg u₂]⟩
    have hu₂_abs : |u₂| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u₁], by nlinarith [sq_nonneg u₁]⟩
    have hD_norm : ‖D‖ ≤ 2 * M_e := by
      obtain ⟨hde₁_le, hde₂_le⟩ := hde_bd θ
      calc ‖D‖
        _ ≤ ‖u₁ • deriv e₁ θ‖ + ‖u₂ • deriv e₂ θ‖ := norm_add_le _ _
        _ = |u₁| * ‖deriv e₁ θ‖ + |u₂| * ‖deriv e₂ θ‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * M_e + 1 * M_e :=
            add_le_add (mul_le_mul hu₁_abs hde₁_le (norm_nonneg _) zero_le_one)
              (mul_le_mul hu₂_abs hde₂_le (norm_nonneg _) zero_le_one)
        _ = 2 * M_e := by ring
    have hdetD_lo : -(2 * M_e) ≤ det3Vec D (e₁ θ) (e₂ θ) :=
      (abs_le.mp (le_trans hdetD_abs hD_norm)).1
    have hK_lo : v_min ≤ ‖deriv K.curve θ‖ := hv_bd θ
    have hinner_pos : 0 < ‖deriv K.curve θ‖ + r_tube * det3Vec D (e₁ θ) (e₂ θ) := by
      nlinarith
    exact mul_pos (sq_pos_of_pos hr_pos) hinner_pos

  refine ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, ?_, ?_⟩
  · intro θ w hw
    exact lt_of_lt_of_le (hτ_rad_lt θ w hw) hr_le_max
  · rw [Set.disjoint_left]
    rintro y ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    exact hr_av θ (τ (θ, w)) (lt_of_lt_of_le (hτ_rad_lt θ w hw) hr_le_av)


theorem polygonal_regular_projection_and_thin_tube : RBGGaussHomotopyInv →
    ∀ (K : Knot) (V : List R3) (ε_r : ℝ) (avoid : Set R3)
      (θ₀ δ r_max : ℝ) (p₀ u_tan n₁ n₂ : R3),
      IsSimplePoly V →
      ValidRoundingRadius V ε_r →
      K.curve = smoothCornerRound V ε_r →
      IsClosed avoid →
      Disjoint (Set.range K.curve) avoid →
      0 < δ → δ < Real.pi / 4 →
      0 < r_max →
      (∀ φ ∈ Set.Icc (-2 * δ) (2 * δ), K.curve (θ₀ + φ) = p₀ + φ • u_tan) →
      inner ℝ u_tan n₁ = 0 → inner ℝ u_tan n₂ = 0 → inner ℝ n₁ n₂ = 0 →
      ‖n₁‖ = 1 → ‖n₂‖ = 1 → 0 < det3Vec u_tan n₁ n₂ →
      ∃ (W : List R3) (K_W : Knot) (e₁_al e₂_al : ℝ → R3) (r_tube : ℝ),
        IsSimplePoly W ∧
        ValidRoundingRadius W ε_r ∧
        K_W.curve = smoothCornerRound W ε_r ∧
        (∀ ε' ∈ Set.Ioc (0 : ℝ) ε_r, ∀ θ : ℝ,
          deriv (projXY ∘ smoothCornerRound W ε') θ ≠ (0, 0)) ∧
        (∀ (i j : Fin W.length),
          i.val ≠ j.val → (j.val + 1) % W.length ≠ i.val →
          projXY (W[i.val]'i.isLt) ∉
            segment ℝ (projXY (W[j.val]'j.isLt))
              (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) ∧
        (∀ (i j : Fin W.length),
          i.val ≠ j.val → (i.val + 1) % W.length ≠ j.val → (j.val + 1) % W.length ≠ i.val →
          (segment ℝ (projXY (W[i.val]'i.isLt))
              (projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∩
            segment ℝ (projXY (W[j.val]'j.isLt))
              (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))).Nonempty →
          let di := projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
            projXY (W[i.val]'i.isLt)
          let dj := projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
            projXY (W[j.val]'j.isLt)
          di.1 * dj.2 - di.2 * dj.1 ≠ 0) ∧
        0 < r_tube ∧
        r_tube ≤ r_max ∧
        (let e₁_bb := fun θ : ℝ =>
          (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)‖) •
            crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)
         (∀ ρ' ∈ Set.Ioc (0 : ℝ) (r_tube / 2), ∀ s t : ℝ,
           K_W.curve s ≠ K_W.curve t + ρ' • e₁_bb t) ∧
         gaussLinking K.curve (fun θ => K.curve θ + (r_tube / 2) • e₁_al θ) =
           gaussLinking K_W.curve (fun θ => K_W.curve θ + (r_tube / 2) • e₁_bb θ)) ∧
        (∀ (k : ℤ) (α : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) α →
          (∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + (k : ℝ) * (2 * Real.pi)) →
          (∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ), α (θ₀ + φ) = 0) →
          let τ := fun p : ℝ × (ℝ × ℝ) =>
            K.curve p.1 + r_tube •
              ((p.2.1 * Real.cos (α p.1) - p.2.2 * Real.sin (α p.1)) • e₁_al p.1 +
               (p.2.1 * Real.sin (α p.1) + p.2.2 * Real.cos (α p.1)) • e₂_al p.1)
          ContDiff ℝ (⊤ : ℕ∞) τ ∧
          (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) ∧
          (∀ θ, τ (θ, (0, 0)) = K.curve θ) ∧
          Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
          (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
            let L := fderiv ℝ τ (θ, w)
            0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
          (∀ θ : ℝ, ∀ w ∈ openDisk2 1, ‖τ (θ, w) - K.curve θ‖ < r_max) ∧
          Disjoint (τ '' Set.prod Set.univ (openDisk2 1)) avoid ∧
          (∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ), ∀ w ∈ openDisk2 1,
            τ (θ₀ + φ, w) = p₀ + φ • u_tan + (r_tube * w.1) • n₁ + (r_tube * w.2) • n₂)) :=
by
  intro hGauss K V ε_r avoid θ₀ δ r_max p₀ u_tan n₁ n₂
    hSimpV hValidV hK_eq hClosed hDisjK hδ_pos _hδ_lt hrmax_pos
    hK_aff hun₁ hun₂ hn₁n₂ hn₁_norm hn₂_norm hdet_un
  have hSegV : SegmentSimple V :=
    (pl_curve_iff_segment_simple V hValidV.1).2.1.mp hSimpV
  obtain ⟨Q, e₃', hQ_norm, hQ_det, _he₃_norm, hQ_cross,
      hValidW, hRound_eq, hRegW, hVertNoHit, hTransv⟩ :=
    moment_curve_so3_regular_poly_projection V ε_r hSegV hValidV
  let W : List R3 := V.map Q
  have hQ_inj : Function.Injective Q := by
    intro x y hxy
    have h0 : Q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm : ‖x - y‖ = 0 := by rw [← hQ_norm (x - y), h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  let G_aff : R3 →ᵃ[ℝ] R3 := Q.toLinearMap.toAffineMap
  have hG_inj : Function.Injective G_aff := hQ_inj
  have hSimpW : IsSimplePoly W :=
    pl_affine_and_cyclic_invariance.1 V G_aff hG_inj hSimpV
  let K_W : Knot := {
    curve := fun θ => Q (K.curve θ)
    smooth := Q.contDiff.comp K.smooth
    periodic := by
      intro t
      rw [K.periodic t]
    injOn := by
      intro s hs t ht hst
      exact K.injOn hs ht (hQ_inj hst)
    immersion := by
      intro t h0
      have hK_diff : DifferentiableAt ℝ K.curve t :=
        (K.smooth.differentiable (by decide)).differentiableAt
      have hComp : HasDerivAt (Q ∘ K.curve) (Q (deriv K.curve t)) t :=
        Q.hasFDerivAt.comp_hasDerivAt t hK_diff.hasDerivAt
      have hDeriv : deriv (fun s => Q (K.curve s)) t = Q (deriv K.curve t) := hComp.deriv
      change deriv (fun s => Q (K.curve s)) t = 0 at h0
      rw [hDeriv] at h0
      have hDerivK0 : deriv K.curve t = 0 := hQ_inj (by rw [h0, map_zero])
      exact K.immersion t hDerivK0
  }
  have hKW_eq : K_W.curve = smoothCornerRound W ε_r := by
    funext θ
    change Q (K.curve θ) = smoothCornerRound W ε_r θ
    rw [hK_eq, hRound_eq θ]
  have hRegKW : ∀ θ : ℝ, deriv (projXY ∘ K_W.curve) θ ≠ (0, 0) := by
    intro θ
    rw [hKW_eq]
    exact hRegW ε_r ⟨hValidV.2.1, le_rfl⟩ θ
  obtain ⟨e₁_al, e₂_al, β₀,
      he₁_smooth, he₂_smooth, he_per, he_frame, he_col, he₁_bb_eq, hQ_lk⟩ :=
    pulled_back_frame_alignment_and_so3_linking K K_W Q e₃' θ₀ δ p₀ u_tan n₁ n₂
      hQ_norm hQ_det hQ_cross rfl hRegKW hδ_pos hK_aff
      hun₁ hun₂ hn₁n₂ hn₁_norm hn₂_norm hdet_un
  obtain ⟨v_min, c_ch, _M₁, M₂, _M₃,
      hv_pos, hc_pos, _, hM₂_pos, _, hv_bd, _, _, _, hChord, hTay0, _⟩ :=
    rbg_knot_chord_arc_and_taylor2 K
  obtain ⟨r_tube, hr_pos, hr_le, hFam⟩ :=
    thin_orthonormal_tube_family_regularity K e₁_al e₂_al v_min c_ch M₂ avoid r_max
      he₁_smooth he₂_smooth he_per he_frame
      hv_pos hc_pos hM₂_pos (fun t => (hv_bd t).1) hChord hTay0
      hClosed hDisjK hrmax_pos
  obtain ⟨hτ₀_smooth, hτ₀_per, hτ₀_core, hτ₀_inj, _, _, _⟩ :=
    hFam 0 (fun _ => 0) contDiff_const (by intro _; simp)
  let τ₀ : ℝ × (ℝ × ℝ) → R3 := fun p =>
    K.curve p.1 + r_tube •
      ((p.2.1 * Real.cos 0 - p.2.2 * Real.sin 0) • e₁_al p.1 +
       (p.2.1 * Real.sin 0 + p.2.2 * Real.cos 0) • e₂_al p.1)
  have hτ₀_simp : ∀ (θ : ℝ) (w : ℝ × ℝ),
      τ₀ (θ, w) = K.curve θ + r_tube • (w.1 • e₁_al θ + w.2 • e₂_al θ) := by
    intro θ w
    dsimp [τ₀]
    rw [Real.cos_zero, Real.sin_zero]
    simp only [mul_one, mul_zero, sub_zero, zero_add]
  have hCore_ne_τ₀ : ∀ (w : ℝ × ℝ), w ∈ openDisk2 1 → w ≠ (0, 0) →
      ∀ (s t : ℝ), K.curve s ≠ τ₀ (t, w) := by
    intro w hw_mem hw_ne s t hEq
    have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    let ks : ℤ := Int.floor (s / (2 * Real.pi))
    let s₀ : ℝ := s - (ks : ℝ) * (2 * Real.pi)
    let kt : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (kt : ℝ) * (2 * Real.pi)
    have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have hle : (ks : ℝ) ≤ s / (2 * Real.pi) := Int.floor_le _
        have hmul : (ks : ℝ) * (2 * Real.pi) ≤ s := (le_div_iff₀ hp).mp hle
        linarith
      · have hlt : s / (2 * Real.pi) < (ks : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : s < ((ks : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
        linarith
    have ht₀_mem : t₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have hle : (kt : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
        have hmul : (kt : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ hp).mp hle
        linarith
      · have hlt : t / (2 * Real.pi) < (kt : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : t < ((kt : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
        linarith
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
      show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2
      norm_num
    have hPer_0 : Function.Periodic (fun x => τ₀ (x, (0, 0))) (2 * Real.pi) :=
      fun x => hτ₀_per x (0, 0)
    have hPer_w : Function.Periodic (fun x => τ₀ (x, w)) (2 * Real.pi) :=
      fun x => hτ₀_per x w
    have hτ₀_eq : τ₀ (s₀, (0, 0)) = τ₀ (t₀, w) := by
      calc τ₀ (s₀, (0, 0)) = τ₀ (s, (0, 0)) := hPer_0.sub_int_mul_eq ks
        _ = K.curve s := hτ₀_core s
        _ = τ₀ (t, w) := hEq
        _ = τ₀ (t₀, w) := (hPer_w.sub_int_mul_eq kt).symm
    have hPair_eq := hτ₀_inj ⟨hs₀_mem, h0_mem⟩ ⟨ht₀_mem, hw_mem⟩ hτ₀_eq
    exact hw_ne (congrArg Prod.snd hPair_eq).symm
  let e₁_bb : ℝ → R3 := fun θ =>
    (1 / ‖crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)‖) •
      crossR3 (BraidClosure.mkR3 0 0 1) (deriv K_W.curve θ)
  have hr_ne : r_tube ≠ 0 := ne_of_gt hr_pos
  let w_rad : ℝ → ℝ × ℝ := fun ρ' =>
    ((ρ' / r_tube) * Real.cos β₀, -((ρ' / r_tube) * Real.sin β₀))
  have hw_rad_sq : ∀ ρ' : ℝ, (w_rad ρ').1 ^ 2 + (w_rad ρ').2 ^ 2 = (ρ' / r_tube) ^ 2 := by
    intro ρ'
    dsimp [w_rad]
    have hcs := Real.cos_sq_add_sin_sq β₀
    linear_combination (ρ' / r_tube) ^ 2 * hcs
  have hQ_τ₀_rad : ∀ (ρ' t : ℝ),
      Q (τ₀ (t, w_rad ρ')) = K_W.curve t + ρ' • e₁_bb t := by
    intro ρ' t
    rw [hτ₀_simp]
    dsimp [w_rad]
    have hc1 : r_tube * ((ρ' / r_tube) * Real.cos β₀) = ρ' * Real.cos β₀ := by
      field_simp [hr_ne]
    have hc2 : r_tube * -((ρ' / r_tube) * Real.sin β₀) = -(ρ' * Real.sin β₀) := by
      field_simp [hr_ne]
    have hlin : r_tube •
        (((ρ' / r_tube) * Real.cos β₀) • e₁_al t +
         (-((ρ' / r_tube) * Real.sin β₀)) • e₂_al t) =
        ρ' • (Real.cos β₀ • e₁_al t - Real.sin β₀ • e₂_al t) := by
      calc r_tube •
          (((ρ' / r_tube) * Real.cos β₀) • e₁_al t +
           (-((ρ' / r_tube) * Real.sin β₀)) • e₂_al t)
          = (ρ' * Real.cos β₀) • e₁_al t - (ρ' * Real.sin β₀) • e₂_al t := by
              rw [smul_add, smul_smul, smul_smul, hc1, hc2, neg_smul, ← sub_eq_add_neg]
        _ = ρ' • (Real.cos β₀ • e₁_al t - Real.sin β₀ • e₂_al t) := by
              rw [smul_sub, smul_smul, smul_smul]
    rw [hlin, map_add, map_smul, ← he₁_bb_eq t]
  have hDisj_bb_rad : ∀ ρ' ∈ Set.Ioc (0 : ℝ) (r_tube / 2), ∀ s t : ℝ,
      K_W.curve s ≠ K_W.curve t + ρ' • e₁_bb t := by
    intro ρ' hρ' s t hEq
    have hq_pos : 0 < ρ' / r_tube := div_pos hρ'.1 hr_pos
    have hq_le : ρ' / r_tube ≤ 1 / 2 := by
      calc ρ' / r_tube ≤ (r_tube / 2) / r_tube :=
            div_le_div_of_nonneg_right hρ'.2 (le_of_lt hr_pos)
        _ = 1 / 2 := by field_simp [hr_ne]
    have hsq_pos : 0 < (ρ' / r_tube) ^ 2 := sq_pos_of_pos hq_pos
    have hsq_lt : (ρ' / r_tube) ^ 2 < 1 ^ 2 := by nlinarith
    have hw_mem : w_rad ρ' ∈ openDisk2 1 := by
      show (w_rad ρ').1 ^ 2 + (w_rad ρ').2 ^ 2 < 1 ^ 2
      rw [hw_rad_sq ρ']
      exact hsq_lt
    have hw_ne : w_rad ρ' ≠ (0, 0) := by
      intro h0
      have hsq0 := hw_rad_sq ρ'
      rw [h0] at hsq0
      norm_num at hsq0
      linarith
    have hQ_eq : Q (K.curve s) = Q (τ₀ (t, w_rad ρ')) := by
      calc Q (K.curve s) = K_W.curve s := rfl
        _ = K_W.curve t + ρ' • e₁_bb t := hEq
        _ = Q (τ₀ (t, w_rad ρ')) := (hQ_τ₀_rad ρ' t).symm
    exact hCore_ne_τ₀ (w_rad ρ') hw_mem hw_ne s t (hQ_inj hQ_eq)
  have hLk_al_bb :
      gaussLinking K.curve (fun θ => K.curve θ + (r_tube / 2) • e₁_al θ) =
        gaussLinking K_W.curve (fun θ => K_W.curve θ + (r_tube / 2) • e₁_bb θ) := by
    let w_hom : ℝ → ℝ × ℝ := fun u =>
      ((1 / 2) * Real.cos (u * β₀), -((1 / 2) * Real.sin (u * β₀)))
    have hw_hom_smooth : ContDiff ℝ (⊤ : ℕ∞) w_hom :=
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))).prodMk
        ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))).neg)
    let γ₁_hom : ℝ × ℝ → R3 := fun p => K.curve p.2
    let γ₂_hom : ℝ × ℝ → R3 := fun p => τ₀ (p.2, w_hom p.1)
    have hγ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₁_hom := K.smooth.comp contDiff_snd
    have hγ₁_per : ∀ u s : ℝ, γ₁_hom (u, s + 2 * Real.pi) = γ₁_hom (u, s) :=
      fun _ s => K.periodic s
    have hγ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂_hom :=
      hτ₀_smooth.comp (contDiff_snd.prodMk (hw_hom_smooth.comp contDiff_fst))
    have hγ₂_per : ∀ u t : ℝ, γ₂_hom (u, t + 2 * Real.pi) = γ₂_hom (u, t) :=
      fun u t => hτ₀_per t (w_hom u)
    have h_hom_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁_hom (u, s) ≠ γ₂_hom (u, t) := by
      intro u _ s t
      have hw_sq : (w_hom u).1 ^ 2 + (w_hom u).2 ^ 2 = 1 / 4 := by
        dsimp [w_hom]
        have hcs := Real.cos_sq_add_sin_sq (u * β₀)
        linear_combination (1 / 4 : ℝ) * hcs
      have hw_mem : w_hom u ∈ openDisk2 1 := by
        show (w_hom u).1 ^ 2 + (w_hom u).2 ^ 2 < 1 ^ 2
        rw [hw_sq]
        norm_num
      have hw_ne : w_hom u ≠ (0, 0) := by
        intro h0
        rw [h0] at hw_sq
        norm_num at hw_sq
      exact hCore_ne_τ₀ (w_hom u) hw_mem hw_ne s t
    have h_hom_eq :=
      hGauss γ₁_hom γ₂_hom hγ₁_smooth hγ₁_per hγ₂_smooth hγ₂_per h_hom_disj
    have hγ₂_0 : (fun t => γ₂_hom (0, t)) = fun θ => K.curve θ + (r_tube / 2) • e₁_al θ := by
      funext θ
      dsimp [γ₂_hom, w_hom]
      rw [hτ₀_simp, zero_mul, Real.cos_zero, Real.sin_zero]
      simp only [mul_one, mul_zero, neg_zero, zero_smul, add_zero, smul_smul]
      have hr2 : r_tube * (1 / 2 : ℝ) = r_tube / 2 := by ring
      rw [hr2]
    have hw_hom_1 : w_hom 1 = w_rad (r_tube / 2) := by
      dsimp [w_hom, w_rad]
      have hdiv : (r_tube / 2) / r_tube = 1 / 2 := by field_simp [hr_ne]
      rw [one_mul, hdiv]
    have hKW_push_eq : (fun θ => K_W.curve θ + (r_tube / 2) • e₁_bb θ) =
        fun t => Q (γ₂_hom (1, t)) := by
      funext t
      rw [← hQ_τ₀_rad (r_tube / 2) t, ← hw_hom_1]
    have hγ₂_1_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t => γ₂_hom (1, t)) :=
      hγ₂_smooth.comp (contDiff_const.prodMk contDiff_id)
    rw [hKW_push_eq]
    change gaussLinking K.curve (fun θ => K.curve θ + (r_tube / 2) • e₁_al θ) =
      gaussLinking (fun s => Q (K.curve s)) (fun t => Q (γ₂_hom (1, t)))
    rw [hQ_lk K.curve (fun t => γ₂_hom (1, t)) K.smooth hγ₂_1_smooth]
    change gaussLinking (fun s => γ₁_hom (0, s)) (fun θ => K.curve θ + (r_tube / 2) • e₁_al θ) =
      gaussLinking (fun s => γ₁_hom (1, s)) (fun t => γ₂_hom (1, t))
    rw [← hγ₂_0]
    exact h_hom_eq.symm
  refine ⟨W, K_W, e₁_al, e₂_al, r_tube,
    hSimpW, hValidW, hKW_eq, hRegW, hVertNoHit, hTransv,
    hr_pos, hr_le, ⟨hDisj_bb_rad, hLk_al_bb⟩, ?_⟩
  intro k α hα_smooth hα_per hα_col
  obtain ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_norm, hτ_disj⟩ :=
    hFam k α hα_smooth hα_per
  refine ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_norm, hτ_disj, ?_⟩
  intro φ hφ w _hw
  have hφ_wide : φ ∈ Set.Icc (-2 * δ) (2 * δ) :=
    ⟨by linarith [hφ.1, hδ_pos], by linarith [hφ.2, hδ_pos]⟩
  obtain ⟨he₁_φ, he₂_φ⟩ := he_col φ hφ
  dsimp only
  rw [hK_aff φ hφ_wide, hα_col φ hφ, Real.cos_zero, Real.sin_zero, he₁_φ, he₂_φ]
  simp only [mul_one, mul_zero, sub_zero, zero_add]
  rw [smul_add, smul_smul, smul_smul, ← add_assoc]


theorem rbg_bb_small_radius_crossing_isolation : RBGGaussHomotopyInv →
    ∀ (W : List R3) (ε_r : ℝ),
      IsSimplePoly W →
      ValidRoundingRadius W ε_r →
      (∀ ε_sm ∈ Set.Ioc (0 : ℝ) ε_r,
        IsSmoothKnotFamily
          (fun u θ => smoothCornerRound W ((1 - symmStep u) * ε_r + symmStep u * ε_sm) θ)) →
      (∀ ε' ∈ Set.Ioc (0 : ℝ) ε_r, ∀ θ : ℝ,
        deriv (projXY ∘ smoothCornerRound W ε') θ ≠ (0, 0)) →
      (∀ (i j : Fin W.length),
        i.val ≠ j.val → (j.val + 1) % W.length ≠ i.val →
        projXY (W[i.val]'i.isLt) ∉
          segment ℝ (projXY (W[j.val]'j.isLt))
            (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) →
      (∀ (i j : Fin W.length),
        i.val ≠ j.val → (i.val + 1) % W.length ≠ j.val → (j.val + 1) % W.length ≠ i.val →
        (segment ℝ (projXY (W[i.val]'i.isLt))
            (projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∩
          segment ℝ (projXY (W[j.val]'j.isLt))
            (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))).Nonempty →
        let di := projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
          projXY (W[i.val]'i.isLt)
        let dj := projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
          projXY (W[j.val]'j.isLt)
        di.1 * dj.2 - di.2 * dj.1 ≠ 0) →
      ∃ (γ_sm : ℝ → R3) (ρ_rd : ℝ) (M : ℕ) (θ_cr : Fin M → ℝ) (v_cr : Fin M → ℝ × ℝ) (η : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) γ_sm ∧
        (∀ θ : ℝ, γ_sm (θ + 2 * Real.pi) = γ_sm θ) ∧
        0 < ρ_rd ∧
        (∀ ρ_v ∈ Set.Ioc (0 : ℝ) ρ_rd,
          gaussLinking (smoothCornerRound W ε_r)
            (fun θ => smoothCornerRound W ε_r θ + BraidClosure.mkR3 0 0 ρ_v) =
            gaussLinking γ_sm (fun θ => γ_sm θ + BraidClosure.mkR3 0 0 ρ_v)) ∧
        0 < η ∧
        η < Real.pi / 2 ∧
        (∀ m : Fin M, 2 * η < θ_cr m ∧ θ_cr m < 2 * Real.pi - 2 * η) ∧
        (∀ a b : Fin M, a ≠ b → 4 * η ≤ |θ_cr a - θ_cr b|) ∧
        (∀ m : Fin M, ∀ ξ ∈ Set.Icc (-η) η,
          projXY (γ_sm (θ_cr m + ξ)) =
            ((projXY (γ_sm (θ_cr m))).1 + ξ * (v_cr m).1,
             (projXY (γ_sm (θ_cr m))).2 + ξ * (v_cr m).2)) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
          s ≠ t → projXY (γ_sm s) = projXY (γ_sm t) →
          ∃ a b : Fin M, a ≠ b ∧ s = θ_cr a ∧ t = θ_cr b) ∧
        (∀ a b : Fin M, a ≠ b →
          projXY (γ_sm (θ_cr a)) = projXY (γ_sm (θ_cr b)) →
          γ_sm (θ_cr a) 2 ≠ γ_sm (θ_cr b) 2 ∧
          (v_cr a).1 * (v_cr b).2 - (v_cr a).2 * (v_cr b).1 ≠ 0) :=
by
  have h_s1 : RBGGaussHomotopyInv → ∀ (Γ : ℝ → ℝ → R3), IsSmoothKnotFamily Γ →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, deriv (projXY ∘ Γ u) θ ≠ (0, 0)) →
      ContDiff ℝ (⊤ : ℕ∞) (Γ 1) ∧
      (∀ θ : ℝ, Γ 1 (θ + 2 * Real.pi) = Γ 1 θ) ∧
      ∃ ρ_rd : ℝ, 0 < ρ_rd ∧
        ∀ ρ_v ∈ Set.Ioc (0 : ℝ) ρ_rd,
          gaussLinking (Γ 0) (fun θ => Γ 0 θ + BraidClosure.mkR3 0 0 ρ_v) =
            gaussLinking (Γ 1) (fun θ => Γ 1 θ + BraidClosure.mkR3 0 0 ρ_v) := by
    intro hGauss Γ hFam hReg
    rcases hFam with ⟨hSmooth, hPer, hInj, _hImm⟩
    have hΓ1_smooth : ContDiff ℝ (⊤ : ℕ∞) (Γ 1) :=
      hSmooth.comp (contDiff_const.prodMk contDiff_id)
    have hΓ1_per : ∀ θ : ℝ, Γ 1 (θ + 2 * Real.pi) = Γ 1 θ :=
      hPer 1 ⟨zero_le_one, le_rfl⟩
    let projXY_CLM : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
    let F : ℝ × ℝ → ℝ × ℝ := projXY_CLM ∘ Function.uncurry Γ
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := projXY_CLM.contDiff.comp hSmooth
    let V : ℝ × ℝ → ℝ × ℝ := fun p => (fderiv ℝ F p) (0, 1)
    have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V :=
      (hF_smooth.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
    let A : ℝ × ℝ → ℝ × ℝ := fun p => (fderiv ℝ V p) (0, 1)
    have hA_smooth : ContDiff ℝ (⊤ : ℕ∞) A :=
      (hV_smooth.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
    have hF_hasDeriv : ∀ u θ : ℝ, HasDerivAt (fun τ => F (u, τ)) (V (u, θ)) θ := by
      intro u θ
      have hF_diff : DifferentiableAt ℝ F (u, θ) :=
        (hF_smooth.differentiable (by decide)).differentiableAt
      have hPair : HasDerivAt (fun τ : ℝ => (u, τ)) (0, 1) θ :=
        (hasDerivAt_const θ u).prodMk (hasDerivAt_id θ)
      exact HasFDerivAt.comp_hasDerivAt θ hF_diff.hasFDerivAt hPair
    have hV_eq_deriv : ∀ u θ : ℝ, V (u, θ) = deriv (projXY ∘ Γ u) θ := by
      intro u θ
      have hEqFn : (fun τ => F (u, τ)) = projXY ∘ Γ u := rfl
      have hd := (hF_hasDeriv u θ).deriv
      rw [hEqFn] at hd
      exact hd.symm
    have hV_hasDeriv : ∀ u θ : ℝ, HasDerivAt (fun τ => V (u, τ)) (A (u, θ)) θ := by
      intro u θ
      have hV_diff : DifferentiableAt ℝ V (u, θ) :=
        (hV_smooth.differentiable (by decide)).differentiableAt
      have hPair : HasDerivAt (fun τ : ℝ => (u, τ)) (0, 1) θ :=
        (hasDerivAt_const θ u).prodMk (hasDerivAt_id θ)
      exact HasFDerivAt.comp_hasDerivAt θ hV_diff.hasFDerivAt hPair
    have hV_per : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, V (u, θ + 2 * Real.pi) = V (u, θ) := by
      intro u hu θ
      rw [hV_eq_deriv u (θ + 2 * Real.pi), hV_eq_deriv u θ]
      rw [← deriv_comp_add_const (projXY ∘ Γ u) (2 * Real.pi) θ]
      have hfn : (fun x => (projXY ∘ Γ u) (x + 2 * Real.pi)) = projXY ∘ Γ u := by
        funext x
        exact congrArg projXY (hPer u hu x)
      rw [hfn]
    have hA_per : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, A (u, θ + 2 * Real.pi) = A (u, θ) := by
      intro u hu θ
      have hA_eq : ∀ τ : ℝ, A (u, τ) = deriv (fun x => V (u, x)) τ :=
        fun τ => (hV_hasDeriv u τ).deriv.symm
      rw [hA_eq (θ + 2 * Real.pi), hA_eq θ]
      rw [← deriv_comp_add_const (fun x => V (u, x)) (2 * Real.pi) θ]
      have hfn : (fun x => V (u, x + 2 * Real.pi)) = fun x => V (u, x) :=
        funext (hV_per u hu)
      rw [hfn]
    let K_box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hK_box_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    have hK_box_ne : K_box.Nonempty :=
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, le_of_lt Real.two_pi_pos⟩⟩
    obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
      hK_box_comp.exists_isMinOn hK_box_ne hV_smooth.continuous.norm.continuousOn
    let c_v : ℝ := ‖V p_min‖
    have hc_v_pos : 0 < c_v := by
      dsimp [c_v]
      rw [norm_pos_iff]
      have heq : V p_min = V (p_min.1, p_min.2) := rfl
      rw [heq, hV_eq_deriv p_min.1 p_min.2]
      exact hReg p_min.1 hp_min_mem.1 p_min.2
    have hc_v_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, c_v ≤ ‖V (u, θ)‖ := by
      intro u hu θ
      have hper_norm : Function.Periodic (fun τ => ‖V (u, τ)‖) (2 * Real.pi) := by
        intro τ
        dsimp only
        rw [hV_per u hu τ]
      obtain ⟨y, hy, hVy⟩ := hper_norm.exists_mem_Ico₀ Real.two_pi_pos θ
      calc c_v ≤ ‖V (u, y)‖ :=
            isMinOn_iff.mp hp_min (u, y) ⟨hu, Set.Ico_subset_Icc_self hy⟩
        _ = ‖V (u, θ)‖ := hVy.symm
    obtain ⟨p_max, _, hp_max⟩ :=
      hK_box_comp.exists_isMaxOn hK_box_ne hA_smooth.continuous.norm.continuousOn
    let M₂ : ℝ := max ‖A p_max‖ 0 + 1
    have hM₂_pos : 0 < M₂ := by
      dsimp [M₂]
      linarith [le_max_right ‖A p_max‖ 0]
    have hA_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ‖A (u, θ)‖ ≤ M₂ := by
      intro u hu θ
      have hper_norm : Function.Periodic (fun τ => ‖A (u, τ)‖) (2 * Real.pi) := by
        intro τ
        dsimp only
        rw [hA_per u hu τ]
      obtain ⟨y, hy, hAy⟩ := hper_norm.exists_mem_Ico₀ Real.two_pi_pos θ
      have h1 : ‖A (u, y)‖ ≤ ‖A p_max‖ :=
        isMaxOn_iff.mp hp_max (u, y) ⟨hu, Set.Ico_subset_Icc_self hy⟩
      rw [hAy]
      dsimp [M₂]
      linarith [le_max_left ‖A p_max‖ 0]
    have hTaylorF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t h : ℝ,
        ‖F (u, t + h) - F (u, t) - h • V (u, t)‖ ≤ M₂ * h ^ 2 := by
      intro u hu t h
      have hV_lip : ∀ τ ∈ Set.uIcc t (t + h), ‖V (u, τ) - V (u, t)‖ ≤ M₂ * |h| := by
        intro τ hτ
        have h1 : ‖V (u, τ) - V (u, t)‖ ≤ M₂ * ‖τ - t‖ := by
          apply Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x => V (u, x))
            (s := Set.uIcc t (t + h))
          · intro x _
            exact (hV_hasDeriv u x).differentiableAt
          · intro x _
            rw [(hV_hasDeriv u x).deriv]
            exact hA_le u hu x
          · exact convex_uIcc t (t + h)
          · exact Set.left_mem_uIcc
          · exact hτ
        have h_sub : |τ - t| ≤ |h| := by
          rcases le_total 0 h with hh | hh
          · rw [Set.uIcc_of_le (by linarith)] at hτ
            rw [abs_of_nonneg (by linarith [hτ.1]), abs_of_nonneg hh]
            linarith [hτ.2]
          · rw [Set.uIcc_of_ge (by linarith)] at hτ
            rw [abs_of_nonpos (by linarith [hτ.2]), abs_of_nonpos hh]
            linarith [hτ.1]
        rw [Real.norm_eq_abs] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left h_sub (le_of_lt hM₂_pos))
      let g : ℝ → ℝ × ℝ := fun τ => F (u, τ) - (τ - t) • V (u, t)
      have hg_deriv : ∀ τ : ℝ, HasDerivAt g (V (u, τ) - V (u, t)) τ := by
        intro τ
        have hd1 := hF_hasDeriv u τ
        have hd2 : HasDerivAt (fun x : ℝ => (x - t) • V (u, t)) ((1 : ℝ) • V (u, t)) τ :=
          ((hasDerivAt_id τ).sub_const t).smul_const (V (u, t))
        rw [one_smul] at hd2
        exact hd1.sub hd2
      have h2 : ‖g (t + h) - g t‖ ≤ (M₂ * |h|) * ‖(t + h) - t‖ := by
        apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.uIcc t (t + h))
        · intro x _
          exact (hg_deriv x).differentiableAt
        · intro x hx
          rw [(hg_deriv x).deriv]
          exact hV_lip x hx
        · exact convex_uIcc t (t + h)
        · exact Set.left_mem_uIcc
        · exact Set.right_mem_uIcc
      have hg_diff : g (t + h) - g t = F (u, t + h) - F (u, t) - h • V (u, t) := by
        dsimp [g]
        have hth : t + h - t = h := by ring
        rw [hth, sub_self, zero_smul, sub_zero]
        abel
      have h_norm_th : ‖(t + h) - t‖ = |h| := by
        have hth : t + h - t = h := by ring
        rw [hth, Real.norm_eq_abs]
      rw [hg_diff, h_norm_th] at h2
      calc ‖F (u, t + h) - F (u, t) - h • V (u, t)‖
          ≤ (M₂ * |h|) * |h| := h2
        _ = M₂ * |h| ^ 2 := by ring
        _ = M₂ * h ^ 2 := by rw [sq_abs]
    let δ_loc : ℝ := min Real.pi (c_v / (2 * M₂))
    have hδ_loc_pos : 0 < δ_loc :=
      lt_min Real.pi_pos (div_pos hc_v_pos (mul_pos zero_lt_two hM₂_pos))
    have hδ_loc_le_pi : δ_loc ≤ Real.pi := min_le_left _ _
    have hδ_loc_le_cv : δ_loc ≤ c_v / (2 * M₂) := min_le_right _ _
    have hNearNoHit : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t h : ℝ,
        0 < |h| → |h| ≤ δ_loc → F (u, t + h) ≠ F (u, t) := by
      intro u hu t h hh_pos hh_le hEq
      have htay := hTaylorF u hu t h
      rw [hEq, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at htay
      have hv_ge : |h| * c_v ≤ |h| * ‖V (u, t)‖ :=
        mul_le_mul_of_nonneg_left (hc_v_le u hu t) (le_of_lt hh_pos)
      have hM_le : M₂ * |h| ≤ c_v / 2 := by
        have h1 : M₂ * |h| ≤ M₂ * (c_v / (2 * M₂)) :=
          mul_le_mul_of_nonneg_left (le_trans hh_le hδ_loc_le_cv) (le_of_lt hM₂_pos)
        have h2 : M₂ * (c_v / (2 * M₂)) = c_v / 2 := by
          field_simp [ne_of_gt hM₂_pos]
        linarith
      have hsq : M₂ * h ^ 2 ≤ (c_v / 2) * |h| := by
        calc M₂ * h ^ 2 = (M₂ * |h|) * |h| := by rw [← sq_abs h]; ring
          _ ≤ (c_v / 2) * |h| := mul_le_mul_of_nonneg_right hM_le (le_of_lt hh_pos)
      nlinarith
    let H_far : Set ℝ := Set.Icc (-Real.pi) (-δ_loc) ∪ Set.Icc δ_loc Real.pi
    let K_far : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ H_far)
    have hK_far_comp : IsCompact K_far :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))
    have hK_far_ne : K_far.Nonempty :=
      ⟨(0, (0, δ_loc)), ⟨le_rfl, zero_le_one⟩,
        ⟨le_rfl, le_of_lt Real.two_pi_pos⟩, Or.inr ⟨le_rfl, hδ_loc_le_pi⟩⟩
    let Φ : ℝ × (ℝ × ℝ) → ℝ := fun q => ‖Γ q.1 (q.2.1 + q.2.2) - Γ q.1 q.2.1‖
    have hΦ_cont : Continuous Φ := by
      have hc1 : Continuous (fun q : ℝ × (ℝ × ℝ) => Function.uncurry Γ (q.1, q.2.1 + q.2.2)) :=
        hSmooth.continuous.comp
          (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add
            (continuous_snd.comp continuous_snd)))
      have hc2 : Continuous (fun q : ℝ × (ℝ × ℝ) => Function.uncurry Γ (q.1, q.2.1)) :=
        hSmooth.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      exact (hc1.sub hc2).norm
    have hΦ_pos_on : ∀ q ∈ K_far, 0 < Φ q := by
      rintro ⟨u, t, h⟩ ⟨hu, _, hh_mem⟩
      have hh_bounds : δ_loc ≤ |h| ∧ |h| ≤ Real.pi := by
        rcases hh_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith)]
          exact ⟨by linarith, by linarith⟩
        · rw [abs_of_nonneg (by linarith)]
          exact ⟨h1, h2⟩
      dsimp [Φ]
      rw [norm_pos_iff, sub_ne_zero]
      intro hEq
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      have hPer_u : Function.Periodic (Γ u) (2 * Real.pi) := hPer u hu
      let ks : ℤ := Int.floor ((t + h) / (2 * Real.pi))
      let s₀ : ℝ := (t + h) - (ks : ℝ) * (2 * Real.pi)
      let kt : ℤ := Int.floor (t / (2 * Real.pi))
      let t₀ : ℝ := t - (kt : ℝ) * (2 * Real.pi)
      have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        refine ⟨?_, ?_⟩
        · have := (le_div_iff₀ hp).mp (Int.floor_le ((t + h) / (2 * Real.pi)))
          dsimp [s₀]; linarith
        · have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((t + h) / (2 * Real.pi)))
          dsimp [s₀]; linarith
      have ht₀_mem : t₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        refine ⟨?_, ?_⟩
        · have := (le_div_iff₀ hp).mp (Int.floor_le (t / (2 * Real.pi)))
          dsimp [t₀]; linarith
        · have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
          dsimp [t₀]; linarith
      have hΓ_eq : Γ u s₀ = Γ u t₀ := by
        calc Γ u s₀ = Γ u (t + h) := hPer_u.sub_int_mul_eq ks
          _ = Γ u t := hEq
          _ = Γ u t₀ := (hPer_u.sub_int_mul_eq kt).symm
      have hst_eq : s₀ = t₀ := hInj u hu hs₀_mem ht₀_mem hΓ_eq
      have hh_mul : h = ((ks - kt : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [s₀, t₀] at hst_eq
        push_cast
        linarith
      rcases eq_or_ne (ks - kt) 0 with hzero | hne
      · rw [hzero, Int.cast_zero, zero_mul] at hh_mul
        rw [hh_mul, abs_zero] at hh_bounds
        linarith
      · have habs1 : (1 : ℝ) ≤ |(ks - kt : ℤ)| := by
          exact_mod_cast Int.one_le_abs hne
        have habs_h : |h| = |(ks - kt : ℤ)| * (2 * Real.pi) := by
          rw [hh_mul, abs_mul, abs_of_pos hp, Int.cast_abs]
        nlinarith [Real.pi_pos, hh_bounds.2]
    obtain ⟨q_min, hq_min_mem, hq_min⟩ :=
      hK_far_comp.exists_isMinOn hK_far_ne hΦ_cont.continuousOn
    let d_far : ℝ := Φ q_min
    have hd_far_pos : 0 < d_far := hΦ_pos_on q_min hq_min_mem
    have hd_far_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t h : ℝ,
        δ_loc ≤ |h| → |h| ≤ Real.pi → d_far ≤ ‖Γ u (t + h) - Γ u t‖ := by
      intro u hu t h hh1 hh2
      have hh_mem : h ∈ H_far := by
        rcases le_total 0 h with hh0 | hh0
        · rw [abs_of_nonneg hh0] at hh1 hh2
          exact Or.inr ⟨hh1, hh2⟩
        · rw [abs_of_nonpos hh0] at hh1 hh2
          exact Or.inl ⟨by linarith, by linarith⟩
      have hPer_diff : Function.Periodic (fun τ => ‖Γ u (τ + h) - Γ u τ‖) (2 * Real.pi) := by
        intro τ
        dsimp only
        have harg : τ + 2 * Real.pi + h = (τ + h) + 2 * Real.pi := by ring
        rw [harg, hPer u hu (τ + h), hPer u hu τ]
      obtain ⟨y, hy, hGy⟩ := hPer_diff.exists_mem_Ico₀ Real.two_pi_pos t
      calc d_far ≤ Φ (u, (y, h)) :=
            isMinOn_iff.mp hq_min (u, (y, h)) ⟨hu, Set.Ico_subset_Icc_self hy, hh_mem⟩
        _ = ‖Γ u (y + h) - Γ u y‖ := rfl
        _ = ‖Γ u (t + h) - Γ u t‖ := hGy.symm
    let ρ_rd : ℝ := d_far / 2
    have hρ_rd_pos : 0 < ρ_rd := half_pos hd_far_pos
    refine ⟨hΓ1_smooth, hΓ1_per, ρ_rd, hρ_rd_pos, ?_⟩
    intro ρ_v ⟨hρ_v_pos, hρ_v_le⟩
    have hmk_norm : ‖BraidClosure.mkR3 0 0 ρ_v‖ = ρ_v := by
      have hsq : ‖BraidClosure.mkR3 0 0 ρ_v‖ ^ 2 = ρ_v ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (le_of_lt hρ_v_pos)]
    have hNoHit : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ,
        Γ v s ≠ Γ v t + BraidClosure.mkR3 0 0 ρ_v := by
      intro v hv s t hEq
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      have hPer_v : Function.Periodic (Γ v) (2 * Real.pi) := hPer v hv
      let k : ℤ := Int.floor ((s - t + Real.pi) / (2 * Real.pi))
      let h : ℝ := s - t - (k : ℝ) * (2 * Real.pi)
      have hh_icc : h ∈ Set.Icc (-Real.pi) Real.pi := by
        refine ⟨?_, ?_⟩
        · have := (le_div_iff₀ hp).mp (Int.floor_le ((s - t + Real.pi) / (2 * Real.pi)))
          dsimp [h]; linarith
        · have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((s - t + Real.pi) / (2 * Real.pi)))
          dsimp [h]; linarith
      have hΓ_th : Γ v (t + h) = Γ v t + BraidClosure.mkR3 0 0 ρ_v := by
        have harg : t + h = s - (k : ℝ) * (2 * Real.pi) := by dsimp [h]; ring
        rw [harg, hPer_v.sub_int_mul_eq k, hEq]
      rcases eq_or_ne h 0 with hh0 | hh_ne
      · rw [hh0, add_zero] at hΓ_th
        have hc2 := congrArg (fun x : R3 => x 2) hΓ_th
        simp [BraidClosure.mkR3] at hc2
        linarith
      · have hh_pos : 0 < |h| := abs_pos.mpr hh_ne
        have hh_pi : |h| ≤ Real.pi := abs_le.mpr hh_icc
        rcases le_or_gt |h| δ_loc with hh_le | hh_gt
        · have hxy0 := congrArg (fun x : R3 => x 0) hΓ_th
          have hxy1 := congrArg (fun x : R3 => x 1) hΓ_th
          simp [BraidClosure.mkR3] at hxy0 hxy1
          have hFeq : F (v, t + h) = F (v, t) := Prod.ext hxy0 hxy1
          exact hNearNoHit v hv t h hh_pos hh_le hFeq
        · have hfar := hd_far_le v hv t h (le_of_lt hh_gt) hh_pi
          have hdiff : Γ v (t + h) - Γ v t = BraidClosure.mkR3 0 0 ρ_v := by
            rw [hΓ_th, add_sub_cancel_left]
          rw [hdiff, hmk_norm] at hfar
          dsimp [ρ_rd] at hρ_v_le
          linarith
    have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
    have hSymm0 : symmStep 0 = 0 := by
      unfold symmStep
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero,
        Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    have hSymm1 : symmStep 1 = 1 := by
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le (by norm_num), sub_self,
        Real.smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num
    have hSymm_mem : ∀ u : ℝ, symmStep u ∈ Set.Icc (0 : ℝ) 1 := by
      intro u
      unfold symmStep
      have h1 := Real.smoothTransition.nonneg u
      have h2 := Real.smoothTransition.le_one u
      have h3 := Real.smoothTransition.nonneg (1 - u)
      have h4 := Real.smoothTransition.le_one (1 - u)
      exact ⟨by linarith, by linarith⟩
    let γ₁ : ℝ × ℝ → R3 := fun p => Function.uncurry Γ (symmStep p.1, p.2)
    let γ₂ : ℝ × ℝ → R3 := fun p => γ₁ p + BraidClosure.mkR3 0 0 ρ_v
    have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ :=
      hSmooth.comp ((hSymm_sm.comp contDiff_fst).prodMk contDiff_snd)
    have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ := hγ₁_sm.add contDiff_const
    have hγ₁_per : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) :=
      fun u s => hPer (symmStep u) (hSymm_mem u) s
    have hγ₂_per : ∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t) := by
      intro u t
      dsimp [γ₂]
      rw [hγ₁_per u t]
    have hDisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂ (u, t) :=
      fun u _ s t => hNoHit (symmStep u) (hSymm_mem u) s t
    have hHom := (hGauss γ₁ γ₂ hγ₁_sm hγ₁_per hγ₂_sm hγ₂_per hDisj).symm
    have h0_1 : (fun s => γ₁ (0, s)) = Γ 0 := by
      funext s; dsimp [γ₁]; rw [hSymm0]
    have h0_2 : (fun t => γ₂ (0, t)) = fun θ => Γ 0 θ + BraidClosure.mkR3 0 0 ρ_v := by
      funext t; dsimp [γ₂, γ₁]; rw [hSymm0]
    have h1_1 : (fun s => γ₁ (1, s)) = Γ 1 := by
      funext s; dsimp [γ₁]; rw [hSymm1]
    have h1_2 : (fun t => γ₂ (1, t)) = fun θ => Γ 1 θ + BraidClosure.mkR3 0 0 ρ_v := by
      funext t; dsimp [γ₂, γ₁]; rw [hSymm1]
    rw [h0_1, h0_2, h1_1, h1_2] at hHom
    exact hHom
  have h_s2 : ∀ (W : List R3), 3 ≤ W.length →
      (∀ (i j : Fin W.length),
        i.val ≠ j.val → (j.val + 1) % W.length ≠ i.val →
        projXY (W[i.val]'i.isLt) ∉
          segment ℝ (projXY (W[j.val]'j.isLt))
            (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) →
      (∀ (i j : Fin W.length),
        i.val ≠ j.val → (i.val + 1) % W.length ≠ j.val → (j.val + 1) % W.length ≠ i.val →
        (segment ℝ (projXY (W[i.val]'i.isLt))
            (projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∩
          segment ℝ (projXY (W[j.val]'j.isLt))
            (projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))).Nonempty →
        let di := projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
          projXY (W[i.val]'i.isLt)
        let dj := projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
          projXY (W[j.val]'j.isLt)
        di.1 * dj.2 - di.2 * dj.1 ≠ 0) →
      (∀ k : Fin W.length,
        let d_in := projXY (W[k.val]'k.isLt) -
          projXY (W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let d_out := projXY (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
          projXY (W[k.val]'k.isLt)
        ∃ b₁ b₂ : ℝ, 0 < b₁ * d_in.1 + b₂ * d_in.2 ∧ 0 < b₁ * d_out.1 + b₂ * d_out.2) ∧
      ∃ ε_safe : ℝ, 0 < ε_safe ∧ ε_safe ≤ 1 / 16 ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) ε_safe, ValidPlanar2DClearance W ε) ∧
        (∀ (i j : Fin W.length),
          i.val ≠ j.val → (i.val + 1) % W.length ≠ j.val → (j.val + 1) % W.length ≠ i.val →
          ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
            (1 - α) • projXY (W[i.val]'i.isLt) +
              α • projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            (1 - β) • projXY (W[j.val]'j.isLt) +
              β • projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
            let di := projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) -
              projXY (W[i.val]'i.isLt)
            let dj := projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) -
              projXY (W[j.val]'j.isLt)
            let D := di.1 * dj.2 - di.2 * dj.1
            D ≠ 0 ∧ 2 * ε_safe ≤ α ∧ α ≤ 1 - 2 * ε_safe ∧
            α = (((projXY (W[j.val]'j.isLt)).1 - (projXY (W[i.val]'i.isLt)).1) * dj.2 -
                 ((projXY (W[j.val]'j.isLt)).2 - (projXY (W[i.val]'i.isLt)).2) * dj.1) / D) := by
    clear h_s1
    classical
    intro W hn3 hVertNoHit hTransv
    set n : ℕ := W.length
    have hn_pos : 0 < n := by omega
    have hn_ne : n ≠ 0 := by omega
    let nextFin : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
    let prevFin : Fin n → Fin n := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
    let P : Fin n → ℝ × ℝ := fun i => projXY (W[i.val]'i.isLt)
    let d2D : Fin n → ℝ × ℝ := fun i => P (nextFin i) - P i
    let E2D : Fin n → Set (ℝ × ℝ) := fun i => segment ℝ (P i) (P (nextFin i))
    have hproj_aff : ∀ (a b : ℝ) (u v : R3),
        projXY (a • u + b • v) = a • projXY u + b • projXY v := by
      intro a b u v
      ext <;> simp [projXY]
    have hNext_ne_self : ∀ i : Fin n, (nextFin i).val ≠ i.val := by
      intro i
      dsimp [nextFin]
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : i.val + 1 = n := by have := i.isLt; omega
        rw [heq, Nat.mod_self]; omega
    have hNext_inj : ∀ i j : Fin n, (nextFin i).val = (nextFin j).val → i = j := by
      intro i j hEq
      dsimp [nextFin] at hEq
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      by_cases hi1 : i.val + 1 < n <;> by_cases hj1 : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hEq; omega
      · have hj_eq : j.val + 1 = n := by omega
        rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hEq; omega
      · have hi_eq : i.val + 1 = n := by omega
        rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hEq; omega
      · omega
    have hPrev_next : ∀ k : Fin n, nextFin (prevFin k) = k := by
      intro k
      apply Fin.ext
      dsimp [nextFin, prevFin]
      have hk := k.isLt
      by_cases hk0 : k.val = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have h1 : n - 1 + 1 = n := by omega
        rw [h1, Nat.mod_self]
      · have h1 : k.val + n - 1 = n + (k.val - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val - 1 < n)]
        have h2 : k.val - 1 + 1 = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt hk]
    have hStep2_ne : ∀ k : Fin n, (nextFin (nextFin k)).val ≠ k.val := by
      intro k
      dsimp [nextFin]
      have hk := k.isLt
      by_cases hk1 : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hk1]
        by_cases hk2 : k.val + 1 + 1 < n
        · rw [Nat.mod_eq_of_lt hk2]; omega
        · have heq : k.val + 1 + 1 = n := by omega
          rw [heq, Nat.mod_self]; omega
      · have heq : k.val + 1 = n := by omega
        rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
        omega
    have hP_inj : ∀ i k : Fin n, i ≠ k → P i ≠ P k := by
      intro i k hik hEq
      have hik_val : i.val ≠ k.val := fun h => hik (Fin.ext h)
      by_cases hmod : (k.val + 1) % n = i.val
      · have hni : nextFin k = i := Fin.ext hmod
        have hmod2 : (i.val + 1) % n ≠ k.val := by
          rw [← hni]
          exact hStep2_ne k
        have hnh : P k ∉ E2D i := hVertNoHit k i hik_val.symm hmod2
        have hmem : P k ∈ E2D i := by
          rw [← hEq]
          exact left_mem_segment ℝ (P i) (P (nextFin i))
        exact hnh hmem
      · have hnh : P i ∉ E2D k := hVertNoHit i k hik_val hmod
        have hmem : P i ∈ E2D k := by
          rw [hEq]
          exact left_mem_segment ℝ (P k) (P (nextFin k))
        exact hnh hmem
    have hNoBacktrack : ∀ (k : Fin n) (c : ℝ), 0 < c →
        P (nextFin k) - P k ≠ (-c) • (P k - P (prevFin k)) := by
      intro k c hc_pos hEq
      have hpn : nextFin (prevFin k) = k := hPrev_next k
      have h_np_ne : (nextFin k).val ≠ (prevFin k).val := by
        intro hval
        have heq_fin : nextFin k = prevFin k := Fin.ext hval
        have h2 : nextFin (nextFin k) = k := by rw [heq_fin, hpn]
        exact hStep2_ne k (congrArg Fin.val h2)
      rcases le_or_gt c 1 with hc_le | hc_gt
      · let θ : ℝ := 1 - c
        have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
        have hcomb : (1 - θ) • P (prevFin k) + θ • P k = P (nextFin k) := by
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          dsimp [θ] at h1 h2 ⊢
          ext <;> dsimp <;> linarith
        have hmem : P (nextFin k) ∈ segment ℝ (P (prevFin k)) (P (nextFin (prevFin k))) := by
          rw [hpn, segment_eq_image]
          exact ⟨θ, hθ_mem, hcomb⟩
        have hmod_ne : ((prevFin k).val + 1) % n ≠ (nextFin k).val := by
          have h1 : ((prevFin k).val + 1) % n = k.val := congrArg Fin.val hpn
          rw [h1]
          exact (hNext_ne_self k).symm
        exact hVertNoHit (nextFin k) (prevFin k) h_np_ne hmod_ne hmem
      · let μ : ℝ := 1 / c
        have hμ_pos : 0 < μ := one_div_pos.mpr hc_pos
        have hμ_le : μ ≤ 1 := by
          dsimp [μ]
          rw [div_le_one hc_pos]
          exact le_of_lt hc_gt
        have hμc : μ * c = 1 := one_div_mul_cancel (ne_of_gt hc_pos)
        have hcomb : (1 - μ) • P k + μ • P (nextFin k) = P (prevFin k) := by
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
          ext
          · dsimp
            linear_combination μ * h1 - ((P k).1 - (P (prevFin k)).1) * hμc
          · dsimp
            linear_combination μ * h2 - ((P k).2 - (P (prevFin k)).2) * hμc
        have hmem : P (prevFin k) ∈ segment ℝ (P k) (P (nextFin k)) := by
          rw [segment_eq_image]
          exact ⟨μ, ⟨le_of_lt hμ_pos, hμ_le⟩, hcomb⟩
        have h_pk_ne : (prevFin k).val ≠ k.val := by
          intro hval
          apply hNext_ne_self (prevFin k)
          rw [hpn]
          exact hval.symm
        exact hVertNoHit (prevFin k) k h_pk_ne h_np_ne hmem
    have hCovec : ∀ k : Fin n,
        let d_in := P k - P (prevFin k)
        let d_out := P (nextFin k) - P k
        ∃ b₁ b₂ : ℝ, 0 < b₁ * d_in.1 + b₂ * d_in.2 ∧ 0 < b₁ * d_out.1 + b₂ * d_out.2 := by
      intro k
      dsimp only
      set u : ℝ × ℝ := P k - P (prevFin k)
      set v : ℝ × ℝ := P (nextFin k) - P k
      let Δ : ℝ := u.1 * v.2 - u.2 * v.1
      rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
      · refine ⟨u.2 - v.2, v.1 - u.1, ?_, ?_⟩
        · have : (u.2 - v.2) * u.1 + (v.1 - u.1) * u.2 = -Δ := by dsimp [Δ]; ring
          linarith
        · have : (u.2 - v.2) * v.1 + (v.1 - u.1) * v.2 = -Δ := by dsimp [Δ]; ring
          linarith
      · have hu_ne : u ≠ (0, 0) := by
          have hpk_ne : k ≠ prevFin k := by
            intro heq
            have h1 := congrArg nextFin heq
            rw [hPrev_next k] at h1
            exact hNext_ne_self k (congrArg Fin.val h1)
          exact sub_ne_zero.mpr (hP_inj k (prevFin k) hpk_ne)
        have hv_ne : v ≠ (0, 0) := by
          have hnk_ne : nextFin k ≠ k := fun h => hNext_ne_self k (congrArg Fin.val h)
          exact sub_ne_zero.mpr (hP_inj (nextFin k) k hnk_ne)
        have hu_sq : 0 < u.1 ^ 2 + u.2 ^ 2 := by
          by_contra hle
          rw [not_lt] at hle
          have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
          have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
          exact hu_ne (Prod.ext h1 h2)
        have hv_sq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
          by_contra hle
          rw [not_lt] at hle
          have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
          have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
          exact hv_ne (Prod.ext h1 h2)
        refine ⟨u.1, u.2, by linarith, ?_⟩
        have hLag : (u.1 * v.1 + u.2 * v.2) ^ 2 =
            (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) - Δ ^ 2 := by
          dsimp [Δ]; ring
        have hdot_sq_pos : 0 < (u.1 * v.1 + u.2 * v.2) ^ 2 := by
          rw [hLag, hΔ_zero]
          nlinarith [mul_pos hu_sq hv_sq]
        by_contra hle
        rw [not_lt] at hle
        have hdot_neg : u.1 * v.1 + u.2 * v.2 < 0 := by
          rcases eq_or_lt_of_le hle with h0 | hlt
          · rw [h0] at hdot_sq_pos; norm_num at hdot_sq_pos
          · exact hlt
        let c : ℝ := -(u.1 * v.1 + u.2 * v.2) / (u.1 ^ 2 + u.2 ^ 2)
        have hc_pos : 0 < c := div_pos (neg_pos.mpr hdot_neg) hu_sq
        have hu_sq_ne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := ne_of_gt hu_sq
        have hv1 : v.1 = -c * u.1 := by
          have hid : (u.1 ^ 2 + u.2 ^ 2) * (v.1 + c * u.1) = -u.2 * Δ := by
            dsimp [c, Δ]
            field_simp [hu_sq_ne]
            ring
          rw [hΔ_zero, mul_zero] at hid
          have h0 := (mul_eq_zero.mp hid).resolve_left hu_sq_ne
          linarith
        have hv2 : v.2 = -c * u.2 := by
          have hid : (u.1 ^ 2 + u.2 ^ 2) * (v.2 + c * u.2) = u.1 * Δ := by
            dsimp [c, Δ]
            field_simp [hu_sq_ne]
            ring
          rw [hΔ_zero, mul_zero] at hid
          have h0 := (mul_eq_zero.mp hid).resolve_left hu_sq_ne
          linarith
        have hv_eq : v = (-c) • u := Prod.ext hv1 hv2
        exact hNoBacktrack k c hc_pos hv_eq
      · refine ⟨v.2 - u.2, u.1 - v.1, ?_, ?_⟩
        · have : (v.2 - u.2) * u.1 + (u.1 - v.1) * u.2 = Δ := by dsimp [Δ]; ring
          linarith
        · have : (v.2 - u.2) * v.1 + (u.1 - v.1) * v.2 = Δ := by dsimp [Δ]; ring
          linarith
    let IsNonAdj : Fin n → Fin n → Prop := fun i j =>
      i.val ≠ j.val ∧ (i.val + 1) % n ≠ j.val ∧ (j.val + 1) % n ≠ i.val
    let αCross : Fin n → Fin n → ℝ := fun i j =>
      (((P j).1 - (P i).1) * (d2D j).2 - ((P j).2 - (P i).2) * (d2D j).1) /
        ((d2D i).1 * (d2D j).2 - (d2D i).2 * (d2D j).1)
    have hCramerCore : ∀ (i j : Fin n), IsNonAdj i j →
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
          (1 - α) • P i + α • P (nextFin i) = (1 - β) • P j + β • P (nextFin j) →
          ((d2D i).1 * (d2D j).2 - (d2D i).2 * (d2D j).1 ≠ 0) ∧
          α = αCross i j ∧ 0 < α ∧ α < 1 := by
      intro i j ⟨hij, hij_next, hji_next⟩ α hα β hβ hEq
      let q : ℝ × ℝ := (1 - α) • P i + α • P (nextFin i)
      have hq_i : q ∈ E2D i := by
        dsimp [E2D]; rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
      have hq_j : q ∈ E2D j := by
        dsimp [E2D]; rw [segment_eq_image]; exact ⟨β, hβ, hEq.symm⟩
      have hD_ne : (d2D i).1 * (d2D j).2 - (d2D i).2 * (d2D j).1 ≠ 0 :=
        hTransv i j hij hij_next hji_next ⟨q, hq_i, hq_j⟩
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hαD : α * ((d2D i).1 * (d2D j).2 - (d2D i).2 * (d2D j).1) =
          ((P j).1 - (P i).1) * (d2D j).2 - ((P j).2 - (P i).2) * (d2D j).1 := by
        dsimp [d2D]
        linear_combination ((P (nextFin j)).2 - (P j).2) * h1 -
          ((P (nextFin j)).1 - (P j).1) * h2
      have hα_eq : α = αCross i j := by
        dsimp [αCross]
        exact (eq_div_iff hD_ne).mpr hαD
      have hα_ne0 : α ≠ 0 := by
        intro h0
        have hPi_eq : P i = q := by
          dsimp [q]; rw [h0, sub_zero, one_smul, zero_smul, add_zero]
        have hnh : P i ∉ E2D j := hVertNoHit i j hij hji_next
        have hmem : P i ∈ E2D j := by rw [hPi_eq]; exact hq_j
        exact hnh hmem
      have hα_ne1 : α ≠ 1 := by
        intro h1_eq
        have hPn_eq : P (nextFin i) = q := by
          dsimp [q]; rw [h1_eq, sub_self, zero_smul, one_smul, zero_add]
        have hmod_ne : (j.val + 1) % n ≠ (nextFin i).val := by
          intro hmod
          exact hij (congrArg Fin.val (hNext_inj j i hmod)).symm
        have hnh : P (nextFin i) ∉ E2D j := hVertNoHit (nextFin i) j hij_next hmod_ne
        have hmem : P (nextFin i) ∈ E2D j := by rw [hPn_eq]; exact hq_j
        exact hnh hmem
      exact ⟨hD_ne, hα_eq, lt_of_le_of_ne hα.1 hα_ne0.symm, lt_of_le_of_ne hα.2 hα_ne1⟩
    let M_edge : ℝ := 1 + Finset.fold max (0 : ℝ) (fun i : Fin n => ‖d2D i‖) Finset.univ
    have hM_edge_ge1 : 1 ≤ M_edge := by
      have h0 : (0 : ℝ) ≤ Finset.fold max (0 : ℝ) (fun i : Fin n => ‖d2D i‖) Finset.univ :=
        (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)
      dsimp [M_edge]; linarith
    have hM_edge_pos : 0 < M_edge := lt_of_lt_of_le zero_lt_one hM_edge_ge1
    have hd2D_lt_M : ∀ i : Fin n, ‖d2D i‖ < M_edge := by
      intro i
      have hle : ‖d2D i‖ ≤ Finset.fold max (0 : ℝ) (fun k : Fin n => ‖d2D k‖) Finset.univ :=
        (Finset.le_fold_max ‖d2D i‖).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      dsimp [M_edge]; linarith
    let f_vv : Fin n × Fin n → ℝ := fun p =>
      if p.1 = p.2 then 1 else dist (P p.1) (P p.2) / 2
    let δ_vv : ℝ := Finset.fold min (1 : ℝ) f_vv Finset.univ
    have hδ_vv_pos : 0 < δ_vv := by
      rw [Finset.lt_fold_min]
      refine ⟨zero_lt_one, ?_⟩
      rintro ⟨i, j⟩ _
      dsimp [f_vv]
      split_ifs with hij
      · exact zero_lt_one
      · exact half_pos (dist_pos.mpr (hP_inj i j hij))
    have hδ_vv_le : ∀ i j : Fin n, i ≠ j → 2 * δ_vv ≤ dist (P i) (P j) := by
      intro i j hij
      have h1 : δ_vv ≤ f_vv (i, j) :=
        (Finset.fold_min_le (f_vv (i, j))).mpr (Or.inr ⟨(i, j), Finset.mem_univ _, le_rfl⟩)
      dsimp [f_vv] at h1
      simp only [hij, ↓reduceIte] at h1
      linarith
    have hE2D_comp : ∀ j : Fin n, IsCompact (E2D j) := by
      intro j
      dsimp [E2D]
      rw [segment_eq_image]
      exact isCompact_Icc.image (by continuity)
    have hE2D_ne : ∀ j : Fin n, (E2D j).Nonempty :=
      fun j => ⟨P j, left_mem_segment ℝ (P j) (P (nextFin j))⟩
    have hMinVE_ex : ∀ p : Fin n × Fin n,
        ∃ y₀ ∈ E2D p.2, IsMinOn (fun y => dist (P p.1) y) (E2D p.2) y₀ :=
      fun p => (hE2D_comp p.2).exists_isMinOn (hE2D_ne p.2)
        (continuous_const.dist continuous_id).continuousOn
    let f_ve : Fin n × Fin n → ℝ := fun p =>
      if p.2.val ≠ p.1.val ∧ (p.2.val + 1) % n ≠ p.1.val then
        dist (P p.1) (Classical.choose (hMinVE_ex p)) / 2
      else 1
    let δ_ve : ℝ := Finset.fold min (1 : ℝ) f_ve Finset.univ
    have hδ_ve_pos : 0 < δ_ve := by
      rw [Finset.lt_fold_min]
      refine ⟨zero_lt_one, ?_⟩
      rintro ⟨k, j⟩ _
      dsimp [f_ve]
      split_ifs with hcond
      · obtain ⟨hy_mem, _⟩ := Classical.choose_spec (hMinVE_ex (k, j))
        have hne : P k ≠ Classical.choose (hMinVE_ex (k, j)) := by
          intro heq
          have hnh : P k ∉ E2D j := hVertNoHit k j (Ne.symm hcond.1) hcond.2
          have hm : P k ∈ E2D j := by rw [heq]; exact hy_mem
          exact hnh hm
        exact half_pos (dist_pos.mpr hne)
      · exact zero_lt_one
    have hδ_ve_le : ∀ (k j : Fin n), j.val ≠ k.val → (j.val + 1) % n ≠ k.val →
        ∀ y ∈ E2D j, 2 * δ_ve ≤ dist (P k) y := by
      intro k j hjk hmod y hy
      have h1 : δ_ve ≤ f_ve (k, j) :=
        (Finset.fold_min_le (f_ve (k, j))).mpr (Or.inr ⟨(k, j), Finset.mem_univ _, le_rfl⟩)
      dsimp [f_ve] at h1
      simp only [hjk, hmod, not_false_eq_true, and_self, ↓reduceIte] at h1
      obtain ⟨_, hy_min⟩ := Classical.choose_spec (hMinVE_ex (k, j))
      have h2 : dist (P k) (Classical.choose (hMinVE_ex (k, j))) ≤ dist (P k) y :=
        isMinOn_iff.mp hy_min y hy
      linarith
    let f_α : Fin n × Fin n → ℝ := fun p =>
      if IsNonAdj p.1 p.2 ∧ (E2D p.1 ∩ E2D p.2).Nonempty then
        min (αCross p.1 p.2) (1 - αCross p.1 p.2)
      else 1 / 4
    let δ_α : ℝ := Finset.fold min (1 / 4 : ℝ) f_α Finset.univ
    have hδ_α_pos : 0 < δ_α := by
      rw [Finset.lt_fold_min]
      refine ⟨by norm_num, ?_⟩
      rintro ⟨i, j⟩ _
      dsimp [f_α]
      split_ifs with hcond
      · obtain ⟨hna, q, hqi, hqj⟩ := hcond
        dsimp [E2D] at hqi hqj
        rw [segment_eq_image] at hqi hqj
        rcases hqi with ⟨α, hα, hqα⟩
        rcases hqj with ⟨β, hβ, hqβ⟩
        obtain ⟨_, hα_eq, hα0, hα1⟩ := hCramerCore i j hna α hα β hβ (hqα.trans hqβ.symm)
        rw [← hα_eq]
        exact lt_min hα0 (sub_pos.mpr hα1)
      · norm_num
    let ε_safe : ℝ := min (1 / 16 : ℝ) (min (δ_α / 2) (min δ_vv δ_ve / M_edge))
    have hε_safe_pos : 0 < ε_safe :=
      lt_min (by norm_num) (lt_min (half_pos hδ_α_pos) (div_pos (lt_min hδ_vv_pos hδ_ve_pos) hM_edge_pos))
    have hε_safe_le16 : ε_safe ≤ 1 / 16 := min_le_left _ _
    have hPlCell : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α < 1 →
        let idx_m : ℕ := (m % (n : ℤ)).toNat
        plCurve W ((m : ℝ) + α) =
          (1 - α) • W[idx_m]'(by
            have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hn_pos)
            have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by exact_mod_cast hn_ne)
            exact (Int.toNat_lt hnn).mpr hlt) +
          α • W[(idx_m + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      intro m α hα0 hα1
      dsimp only
      let q : ℤ := m / (n : ℤ)
      let r : ℤ := m % (n : ℤ)
      have hn_zpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
      have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hr_nn : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hn_zpos)
      have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos m hn_zpos
      have hm_div : (n : ℤ) * q + r = m := Int.mul_ediv_add_emod m (n : ℤ)
      have hm_real : (m : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hm_div
        push_cast at this
        exact this.symm
      have hr_le : (r : ℝ) ≤ (n : ℝ) - 1 := by
        have : r ≤ (n : ℤ) - 1 := by omega
        exact_mod_cast this
      have hfl_div : Int.floor (((m : ℝ) + α) / (n : ℝ)) = q := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hn_rpos, hm_real]
          have : (0 : ℝ) ≤ r := by exact_mod_cast hr_nn
          linarith
        · rw [div_lt_iff₀ hn_rpos, hm_real]
          linarith
      unfold plCurve
      simp only [show W.length ≠ 0 from hn_ne, ↓reduceDIte]
      change (let s : ℝ := ((m : ℝ) + α) - (n : ℝ) * (Int.floor (((m : ℝ) + α) / (n : ℝ)) : ℝ)
        let k : ℕ := (Int.floor s).toNat
        let α' : ℝ := s - (k : ℝ)
        (1 - α') • W[k % n]'(Nat.mod_lt _ hn_pos) +
          α' • W[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) = _
      rw [hfl_div]
      have hs_eq : ((m : ℝ) + α) - (n : ℝ) * (q : ℝ) = (r : ℝ) + α := by
        rw [hm_real]; ring
      rw [hs_eq]
      dsimp only
      have hfl_s : Int.floor ((r : ℝ) + α) = r := by
        rw [Int.floor_eq_iff]
        exact ⟨by linarith, by linarith⟩
      rw [hfl_s]
      have hr_nat : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
        have := Int.toNat_of_nonneg hr_nn
        exact_mod_cast this
      have hr_lt_nat : r.toNat < n := (Int.toNat_lt hr_nn).mpr hr_lt
      simp only [hr_nat, add_sub_cancel_left, Nat.mod_eq_of_lt hr_lt_nat]
      rfl
    refine ⟨hCovec, ε_safe, hε_safe_pos, hε_safe_le16, ?_, ?_⟩
    · intro ε ⟨hε_pos, hε_le⟩
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (le_trans hε_le hε_safe_le16) (by norm_num)
      have hεM_le : ε * M_edge ≤ min δ_vv δ_ve := by
        have h1 : ε ≤ min δ_vv δ_ve / M_edge :=
          le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
        exact (le_div_iff₀ hM_edge_pos).mp h1
      let projXY_LM : R3 →ₗ[ℝ] ℝ × ℝ := ((inscribedProjR3 0).prod (inscribedProjR3 1)).toLinearMap
      have hLM_eq : (projXY : R3 → ℝ × ℝ) = ⇑projXY_LM := rfl
      have hPl_plus : ∀ k : Fin n, projXY (plCurve W ((k.val : ℝ) + ε)) =
          P k + ε • d2D k := by
        intro k
        have hk_eq : ((k.val : ℝ) + ε) = (((k.val : ℤ) : ℝ) + ε) := by norm_cast
        rw [hk_eq, hPlCell (k.val : ℤ) ε (le_of_lt hε_pos) hε_lt1]
        have hidx : ((k.val : ℤ) % (n : ℤ)).toNat = k.val := by
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt), Int.toNat_natCast]
        simp only [hidx]
        rw [hproj_aff]
        ext <;> dsimp [P, d2D, nextFin] <;> ring
      have hPl_minus : ∀ k : Fin n, projXY (plCurve W ((k.val : ℝ) - ε)) =
          P k - ε • d2D (prevFin k) := by
        intro k
        have hk_eq : ((k.val : ℝ) - ε) = ((((k.val : ℤ) - 1 : ℤ) : ℝ) + (1 - ε)) := by
          push_cast; ring
        rw [hk_eq, hPlCell ((k.val : ℤ) - 1) (1 - ε) (by linarith) (by linarith)]
        have hidx : (((k.val : ℤ) - 1) % (n : ℤ)).toNat = (prevFin k).val := by
          apply Nat.cast_injective (R := ℤ)
          have hnn : 0 ≤ ((k.val : ℤ) - 1) % (n : ℤ) :=
            Int.emod_nonneg _ (by exact_mod_cast hn_ne)
          rw [Int.toNat_of_nonneg hnn]
          simp only [prevFin]
          have hsub : ((k.val + n - 1 : ℕ) : ℤ) = (k.val : ℤ) - 1 + 1 * (n : ℤ) := by omega
          rw [Int.natCast_emod, hsub, Int.add_mul_emod_self_right]
        have hnext_prev : ((prevFin k).val + 1) % n = k.val := congrArg Fin.val (hPrev_next k)
        simp only [hidx, hnext_prev]
        rw [hproj_aff]
        have hpn : nextFin (prevFin k) = k := hPrev_next k
        dsimp [d2D]
        rw [hpn]
        ext <;> dsimp [P] <;> ring
      have hPl_one_minus : ∀ j : Fin n, projXY (plCurve W ((j.val : ℝ) + 1 - ε)) =
          ε • P j + (1 - ε) • P (nextFin j) := by
        intro j
        have hj_eq : ((j.val : ℝ) + 1 - ε) = (((j.val : ℤ) : ℝ) + (1 - ε)) := by
          push_cast; ring
        rw [hj_eq, hPlCell (j.val : ℤ) (1 - ε) (by linarith) (by linarith)]
        have hidx : ((j.val : ℤ) % (n : ℤ)).toNat = j.val := by
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt), Int.toNat_natCast]
        simp only [hidx]
        rw [hproj_aff]
        ext <;> dsimp [P, nextFin] <;> ring
      have hTriBall : ∀ k : Fin n,
          projXY '' cornerTri W ε k ⊆ Metric.ball (P k) (ε * M_edge) := by
        intro k
        unfold cornerTri
        rw [hLM_eq, projXY_LM.image_convexHull]
        apply convexHull_min _ (convex_ball (P k) (ε * M_edge))
        rintro y ⟨x, hx, rfl⟩
        change projXY x ∈ Metric.ball (P k) (ε * M_edge)
        rw [Metric.mem_ball, dist_eq_norm]
        rcases hx with rfl | rfl | rfl
        · rw [hPl_minus k, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos hε_pos]
          exact mul_lt_mul_of_pos_left (hd2D_lt_M (prevFin k)) hε_pos
        · change ‖P k - P k‖ < ε * M_edge
          rw [sub_self, norm_zero]
          exact mul_pos hε_pos hM_edge_pos
        · rw [hPl_plus k, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          exact mul_lt_mul_of_pos_left (hd2D_lt_M k) hε_pos
      have hTruncSub : ∀ j : Fin n, projXY '' truncSeg W ε j ⊆ E2D j := by
        intro j
        rintro y ⟨x, hx, rfl⟩
        unfold truncSeg at hx
        rw [segment_eq_image] at hx
        rcases hx with ⟨θ, hθ, rfl⟩
        dsimp only
        rw [hproj_aff, hPl_plus j, hPl_one_minus j]
        have hq1 : P j + ε • d2D j ∈ E2D j := by
          dsimp [E2D, d2D]
          rw [segment_eq_image]
          refine ⟨ε, ⟨le_of_lt hε_pos, le_of_lt hε_lt1⟩, ?_⟩
          ext <;> dsimp <;> ring
        have hq2 : ε • P j + (1 - ε) • P (nextFin j) ∈ E2D j := by
          dsimp [E2D]
          rw [segment_eq_image]
          refine ⟨1 - ε, ⟨by linarith, by linarith⟩, ?_⟩
          ext <;> dsimp <;> ring
        exact (convex_segment (P j) (P (nextFin j))) hq1 hq2 (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
      refine ⟨?_, ?_⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro y hyi hyj
        have hbi := Metric.mem_ball.mp (hTriBall i hyi)
        have hbj := Metric.mem_ball.mp (hTriBall j hyj)
        have htri : dist (P i) (P j) ≤ dist (P i) y + dist y (P j) := dist_triangle (P i) y (P j)
        rw [dist_comm (P i) y] at htri
        have hvv := hδ_vv_le i j hij
        have hbd : ε * M_edge ≤ δ_vv := le_trans hεM_le (min_le_left _ _)
        linarith
      · intro k j hjk hmod
        rw [Set.disjoint_left]
        intro y hyk hyj
        have hbk := Metric.mem_ball.mp (hTriBall k hyk)
        have hy_seg := hTruncSub j hyj
        have hve := hδ_ve_le k j hjk hmod y hy_seg
        rw [dist_comm y (P k)] at hbk
        have hbd : ε * M_edge ≤ δ_ve := le_trans hεM_le (min_le_right _ _)
        linarith
    · intro i j hij hij_next hji_next α hα β hβ hEq
      dsimp only
      have hna : IsNonAdj i j := ⟨hij, hij_next, hji_next⟩
      obtain ⟨hD_ne, hα_eq, _, _⟩ := hCramerCore i j hna α hα β hβ hEq
      have hne_seg : (E2D i ∩ E2D j).Nonempty := by
        refine ⟨(1 - α) • P i + α • P (nextFin i), ?_, ?_⟩
        · dsimp [E2D]; rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
        · dsimp [E2D]; rw [segment_eq_image]; exact ⟨β, hβ, hEq.symm⟩
      have h1 : δ_α ≤ f_α (i, j) :=
        (Finset.fold_min_le (f_α (i, j))).mpr (Or.inr ⟨(i, j), Finset.mem_univ _, le_rfl⟩)
      dsimp [f_α] at h1
      simp only [hna, hne_seg, and_self, ↓reduceIte, ← hα_eq] at h1
      have h2 : 2 * ε_safe ≤ δ_α := by
        have : ε_safe ≤ δ_α / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      refine ⟨hD_ne, le_trans h2 (le_trans h1 (min_le_left _ _)), ?_, hα_eq⟩
      have h3 : 2 * ε_safe ≤ 1 - α := le_trans h2 (le_trans h1 (min_le_right _ _))
      linarith
  have h_s3 : ∀ (W : List R3) (ε : ℝ),
      3 ≤ W.length → 0 < ε → ε ≤ 1 / 16 → ValidPlanar2DClearance W ε →
      (∀ k : Fin W.length,
        let d_in := projXY (W[k.val]'k.isLt) -
          projXY (W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let d_out := projXY (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
          projXY (W[k.val]'k.isLt)
        ∃ b₁ b₂ : ℝ, 0 < b₁ * d_in.1 + b₂ * d_in.2 ∧ 0 < b₁ * d_out.1 + b₂ * d_out.2) →
      (∀ (i : Fin W.length) (θ : ℝ),
        (i.val : ℝ) + ε ≤ (W.length : ℝ) * θ / (2 * Real.pi) →
        (W.length : ℝ) * θ / (2 * Real.pi) ≤ (i.val : ℝ) + 1 - ε →
        let α := (W.length : ℝ) * θ / (2 * Real.pi) - (i.val : ℝ)
        smoothCornerRound W ε θ =
          (1 - α) • W[i.val]'i.isLt +
          α • W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        s ≠ t → projXY (smoothCornerRound W ε s) = projXY (smoothCornerRound W ε t) →
        ∃ (i j : Fin W.length) (α β : ℝ),
          i.val ≠ j.val ∧
          (i.val + 1) % W.length ≠ j.val ∧
          (j.val + 1) % W.length ≠ i.val ∧
          ε < α ∧ α < 1 - ε ∧
          ε < β ∧ β < 1 - ε ∧
          s = (2 * Real.pi / (W.length : ℝ)) * ((i.val : ℝ) + α) ∧
          t = (2 * Real.pi / (W.length : ℝ)) * ((j.val : ℝ) + β) ∧
          (1 - α) • projXY (W[i.val]'i.isLt) +
            α • projXY (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          (1 - β) • projXY (W[j.val]'j.isLt) +
            β • projXY (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
    clear h_s1 h_s2
    intro W ε hn3 hε_pos hε_le16 hClear hCovec
    let f_step : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hf_eq : ∀ σ : ℝ, f_step σ =
        Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
      intro σ
      dsimp [f_step, symmStep]
      have h1 : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
      rw [h1]
      ring
    have hf_cont : Continuous f_step := by
      have hfn : f_step = fun σ =>
          Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := funext hf_eq
      rw [hfn]
      exact (Real.smoothTransition.continuous.comp (by continuity)).sub
        (Real.smoothTransition.continuous.comp (by continuity))
    have hf_odd : ∀ σ : ℝ, f_step (-σ) = -f_step σ := by
      intro σ
      rw [hf_eq, hf_eq]
      have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
      have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
      rw [h1, h2]
      ring
    have hf_bounds : ∀ σ : ℝ, -1 ≤ f_step σ ∧ f_step σ ≤ 1 := by
      intro σ
      rw [hf_eq]
      have h1 := Real.smoothTransition.nonneg ((σ + 1) / 2)
      have h2 := Real.smoothTransition.le_one ((σ + 1) / 2)
      have h3 := Real.smoothTransition.nonneg ((1 - σ) / 2)
      have h4 := Real.smoothTransition.le_one ((1 - σ) / 2)
      exact ⟨by linarith, by linarith⟩
    have hf_le_m1 : ∀ σ : ℝ, σ ≤ -1 → f_step σ = -1 := by
      intro σ hσ
      rw [hf_eq, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have hf_ge_p1 : ∀ σ : ℝ, 1 ≤ σ → f_step σ = 1 := by
      intro σ hσ
      rw [hf_eq, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hf_nonpos : ∀ σ : ℝ, σ ≤ 0 → f_step σ ≤ 0 := by
      intro σ hσ
      rw [hf_eq]
      have hm : Real.smoothTransition ((σ + 1) / 2) ≤ Real.smoothTransition ((1 - σ) / 2) :=
        Real.smoothTransition.monotone (by linarith)
      linarith
    have hf_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ f_step σ := by
      intro σ hσ
      rw [hf_eq]
      have hm : Real.smoothTransition ((1 - σ) / 2) ≤ Real.smoothTransition ((σ + 1) / 2) :=
        Real.smoothTransition.monotone (by linarith)
      linarith
    have hInt0 : intervalIntegral f_step (-1) 1 MeasureTheory.volume = 0 := by
      have h1 : intervalIntegral (fun σ => f_step (-σ)) (-1) 1 MeasureTheory.volume =
          intervalIntegral f_step (-1) (-(-1 : ℝ)) MeasureTheory.volume :=
        intervalIntegral.integral_comp_neg f_step
      have hnn : -(-1 : ℝ) = 1 := by ring
      rw [hnn] at h1
      have hfn : (fun σ => f_step (-σ)) = fun σ => -f_step σ := funext hf_odd
      rw [hfn, intervalIntegral.integral_neg] at h1
      linarith
    have hsau_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (f_step w) w := by
      intro w
      unfold smoothAbsUnit
      have hd := (hasDerivAt_const w (1 : ℝ)).add
        (intervalIntegral.integral_hasDerivAt_right
          (hf_cont.intervalIntegrable (-1) w)
          (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
          hf_cont.continuousAt)
      rwa [zero_add] at hd
    have hsau_diff : Differentiable ℝ smoothAbsUnit :=
      fun w => (hsau_deriv w).differentiableAt
    have hsau_m1 : smoothAbsUnit (-1) = 1 := by
      unfold smoothAbsUnit
      rw [intervalIntegral.integral_same, add_zero]
    have hsau_p1 : smoothAbsUnit 1 = 1 := by
      unfold smoothAbsUnit
      change 1 + intervalIntegral f_step (-1) 1 MeasureTheory.volume = 1
      rw [hInt0, add_zero]
    have hsau_le_m1 : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      unfold smoothAbsUnit
      change 1 + intervalIntegral f_step (-1) w MeasureTheory.volume = -w
      have hcongr : Set.EqOn f_step (fun _ => (-1 : ℝ)) (Set.uIcc (-1) w) := by
        intro σ hσ
        rw [Set.uIcc_of_ge hw] at hσ
        exact hf_le_m1 σ hσ.2
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have hsau_ge_p1 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      unfold smoothAbsUnit
      change 1 + intervalIntegral f_step (-1) w MeasureTheory.volume = w
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-1) 1) (hf_cont.intervalIntegrable 1 w), hInt0, zero_add]
      have hcongr : Set.EqOn f_step (fun _ => (1 : ℝ)) (Set.uIcc 1 w) := by
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hf_ge_p1 σ hσ.1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have hsau_abs_le : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
      have hmono1 : Monotone (fun w => smoothAbsUnit w + w) := by
        apply monotone_of_deriv_nonneg (hsau_diff.add differentiable_id)
        intro x
        have hd := (hsau_deriv x).add (hasDerivAt_id x)
        rw [hd.deriv]
        linarith [(hf_bounds x).1]
      have hanti2 : Antitone (fun w => smoothAbsUnit w - w) := by
        apply antitone_of_deriv_nonpos (hsau_diff.sub differentiable_id)
        intro x
        have hd := (hsau_deriv x).sub (hasDerivAt_id x)
        rw [hd.deriv]
        linarith [(hf_bounds x).2]
      intro w
      have h_neg : -w ≤ smoothAbsUnit w := by
        rcases le_or_gt w (-1) with hw | hw
        · rw [hsau_le_m1 w hw]
        · have h1 := hmono1 (le_of_lt hw)
          dsimp only at h1
          rw [hsau_m1] at h1
          linarith
      have h_pos : w ≤ smoothAbsUnit w := by
        rcases le_or_gt 1 w with hw | hw
        · rw [hsau_ge_p1 w hw]
        · have h1 := hanti2 (le_of_lt hw)
          dsimp only at h1
          rw [hsau_p1] at h1
          linarith
      exact abs_le.mpr ⟨by linarith, h_pos⟩
    have hsau_le_one : ∀ w ∈ Set.Icc (-1 : ℝ) 1, smoothAbsUnit w ≤ 1 := by
      have hanti_neg : AntitoneOn smoothAbsUnit (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hsau_diff.continuous.continuousOn
          hsau_diff.differentiableOn
        intro x hx
        rw [(hsau_deriv x).deriv]
        have hx' : x ∈ Set.Iic (0 : ℝ) := interior_subset hx
        exact hf_nonpos x hx'
      have hmono_pos : MonotoneOn smoothAbsUnit (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hsau_diff.continuous.continuousOn
          hsau_diff.differentiableOn
        intro x hx
        rw [(hsau_deriv x).deriv]
        have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
        exact hf_nonneg x hx'
      rintro w ⟨hw1, hw2⟩
      rcases le_total w 0 with hw0 | hw0
      · calc smoothAbsUnit w ≤ smoothAbsUnit (-1) :=
              hanti_neg (show (-1 : ℝ) ≤ 0 by norm_num) hw0 hw1
          _ = 1 := hsau_m1
      · calc smoothAbsUnit w ≤ smoothAbsUnit 1 :=
              hmono_pos hw0 (show (0 : ℝ) ≤ 1 by norm_num) hw2
          _ = 1 := hsau_p1
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have hε_not_le : ¬ (ε ≤ 0) := not_le.mpr hε_pos
    have hsa_eq : ∀ u : ℝ, smoothAbs ε u = ε * smoothAbsUnit (u / ε) := by
      intro u
      simp [smoothAbs, hε_not_le]
    have hsa_deriv : ∀ u : ℝ, HasDerivAt (smoothAbs ε) (f_step (u / ε)) u := by
      intro u
      have hfn : smoothAbs ε = fun x => ε * smoothAbsUnit (x / ε) := funext hsa_eq
      rw [hfn]
      have hd := ((hsau_deriv (u / ε)).comp u ((hasDerivAt_id u).div_const ε)).const_mul ε
      convert hd using 1
      · funext x; rfl
      · field_simp [hε_ne]
    have hsa_ge : ∀ u : ℝ, ε ≤ u → smoothAbs ε u = u := by
      intro u hu
      rw [hsa_eq u, hsau_ge_p1 (u / ε) ((one_le_div hε_pos).mpr hu), mul_div_cancel₀ u hε_ne]
    have hsa_le : ∀ u : ℝ, u ≤ -ε → smoothAbs ε u = -u := by
      intro u hu
      have hdiv : u / ε ≤ -1 := by
        rw [div_le_iff₀ hε_pos]
        linarith
      rw [hsa_eq u, hsau_le_m1 (u / ε) hdiv]
      field_simp [hε_ne]
    have hsa_abs_le : ∀ u : ℝ, |u| ≤ smoothAbs ε u := by
      intro u
      rw [hsa_eq u]
      have h1 := mul_le_mul_of_nonneg_left (hsau_abs_le (u / ε)) (le_of_lt hε_pos)
      have h2 : ε * |u / ε| = |u| := by
        rw [abs_div, abs_of_pos hε_pos, mul_div_cancel₀ _ hε_ne]
      rwa [h2] at h1
    have hsa_le_eps : ∀ u : ℝ, |u| ≤ ε → smoothAbs ε u ≤ ε := by
      intro u hu
      rw [hsa_eq u]
      have hmem : u / ε ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases abs_le.mp hu with ⟨h1, h2⟩
        exact ⟨(le_div_iff₀ hε_pos).mpr (by linarith), (div_le_iff₀ hε_pos).mpr (by linarith)⟩
      have h1 := mul_le_mul_of_nonneg_left (hsau_le_one (u / ε) hmem) (le_of_lt hε_pos)
      linarith
    set n : ℕ := W.length
    have hn_pos : 0 < n := by omega
    have hn_ne : n ≠ 0 := by omega
    have hn_zpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
    let N : ℝ := (n : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr hn_pos
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
    let idx : ℤ → ℕ := fun k => (k % (n : ℤ)).toNat
    have hIdx_lt : ∀ k : ℤ, idx k < n := by
      intro k
      dsimp [idx]
      exact (Int.toNat_lt (Int.emod_nonneg k (ne_of_gt hn_zpos))).mpr
        (Int.emod_lt_of_pos k hn_zpos)
    have hIdx_cast : ∀ k : ℤ, (idx k : ℤ) = k % (n : ℤ) :=
      fun k => Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hn_zpos))
    have hIdx_mod : ∀ k : ℤ, idx k % n = idx k :=
      fun k => Nat.mod_eq_of_lt (hIdx_lt k)
    have hIdx_succ : ∀ k : ℤ, (idx k + 1) % n = idx (k + 1) := by
      intro k
      apply Nat.cast_injective (R := ℤ)
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_one, hIdx_cast k, hIdx_cast (k + 1),
        Int.emod_add_emod]
    have hIdx_pred : ∀ k : ℤ, (idx k + n - 1) % n = idx (k - 1) := by
      intro k
      apply Nat.cast_injective (R := ℤ)
      have hsub : ((idx k + n - 1 : ℕ) : ℤ) = (idx k : ℤ) + (n : ℤ) - 1 := by omega
      rw [Int.natCast_emod, hsub, hIdx_cast k, hIdx_cast (k - 1)]
      have h1 : k % (n : ℤ) + (n : ℤ) - 1 = k % (n : ℤ) + ((n : ℤ) - 1) := by ring
      have h2 : k + ((n : ℤ) - 1) = (k - 1) + 1 * (n : ℤ) := by ring
      rw [h1, Int.emod_add_emod, h2, Int.add_mul_emod_self_right]
    have hIdx_nat : ∀ i : ℕ, i < n → idx (i : ℤ) = i := by
      intro i hi
      dsimp [idx]
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi), Int.toNat_natCast]
    have hIdx_add_mul : ∀ (k q : ℤ), idx (k + q * (n : ℤ)) = idx k := by
      intro k q
      dsimp [idx]
      rw [Int.add_mul_emod_self_right]
    let γ : ℝ → R3 := smoothCornerRound W ε
    let v_prev : ℤ → R3 := fun k => W[(idx k + n - 1) % n]'(Nat.mod_lt _ hn_pos)
    let v_curr : ℤ → R3 := fun k => W[idx k]'(hIdx_lt k)
    let v_next : ℤ → R3 := fun k => W[(idx k + 1) % n]'(Nat.mod_lt _ hn_pos)
    have hv_prev_eq : ∀ k : ℤ, v_prev k = v_curr (k - 1) := by
      intro k
      dsimp [v_prev, v_curr]
      congr 1
      exact hIdx_pred k
    have hv_next_eq : ∀ k : ℤ, v_next k = v_curr (k + 1) := by
      intro k
      dsimp [v_next, v_curr]
      congr 1
      exact hIdx_succ k
    let localCorner : ℤ → ℝ → R3 := fun k θ =>
      let u := N * θ / (2 * Real.pi) - (k : ℝ)
      let d_in := v_curr k - v_prev k
      let d_out := v_next k - v_curr k
      v_curr k + (u / 2) • (d_in + d_out) + (smoothAbs ε u / 2) • (d_out - d_in)
    have hγ_eval : ∀ θ : ℝ, γ θ = localCorner (Int.floor (N * θ / (2 * Real.pi) + 1 / 2)) θ := by
      intro θ
      dsimp [γ]
      unfold smoothCornerRound
      simp only [show W.length ≠ 0 from hn_ne, ↓reduceDIte]
      let m : ℤ := Int.floor (N * θ / (2 * Real.pi) + 1 / 2)
      have hcurr : W[idx m % n]'(Nat.mod_lt _ hn_pos) = v_curr m := by
        dsimp [v_curr]
        congr 1
        exact hIdx_mod m
      dsimp [localCorner, v_prev, v_next]
      rw [hcurr]
    have hWideAgree : ∀ (k : ℤ) (θ : ℝ),
        (k : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) →
        N * θ / (2 * Real.pi) ≤ (k : ℝ) + 1 - ε →
        γ θ = localCorner k θ := by
      intro k θ hlo hhi
      rw [hγ_eval θ]
      set s : ℝ := N * θ / (2 * Real.pi)
      set m : ℤ := Int.floor (s + 1 / 2)
      have hm_lo : k - 1 ≤ m := by
        have h1 : ((k - 1 : ℤ) : ℝ) ≤ s + 1 / 2 := by push_cast; linarith
        exact Int.le_floor.mpr h1
      have hm_hi : m < k + 2 := by
        apply Int.floor_lt.mpr
        push_cast
        linarith
      have hm_cases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
      rcases hm_cases with hm_eq | rfl | hm_eq
      · rw [hm_eq]
        have hs_lt : s + 1 / 2 < ((k - 1 : ℤ) : ℝ) + 1 := by
          rw [← hm_eq]
          exact Int.lt_floor_add_one (s + 1 / 2)
        have huk_le : s - (k : ℝ) ≤ -ε := by push_cast at hs_lt; linarith
        have hum_ge : ε ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
        have h_curr_m : v_curr (k - 1) = v_prev k := (hv_prev_eq k).symm
        have h_next_m : v_next (k - 1) = v_curr k := by
          rw [hv_next_eq (k - 1)]
          congr 1; ring
        dsimp [localCorner]
        rw [hsa_ge _ hum_ge, hsa_le _ huk_le, h_curr_m, h_next_m]
        have hu_rel : s - ((k - 1 : ℤ) : ℝ) = (s - (k : ℝ)) + 1 := by push_cast; ring
        rw [hu_rel]
        module
      · rfl
      · rw [hm_eq]
        have hs_ge : ((k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 := by
          rw [← hm_eq]
          exact Int.floor_le (s + 1 / 2)
        have huk_ge : ε ≤ s - (k : ℝ) := by push_cast at hs_ge; linarith
        have hum_le : s - ((k + 1 : ℤ) : ℝ) ≤ -ε := by push_cast; linarith
        have h_curr_m : v_curr (k + 1) = v_next k := (hv_next_eq k).symm
        have h_prev_m : v_prev (k + 1) = v_curr k := by
          rw [hv_prev_eq (k + 1)]
          congr 1; ring
        dsimp [localCorner]
        rw [hsa_le _ hum_le, hsa_ge _ huk_ge, h_curr_m, h_prev_m]
        have hu_rel : s - ((k + 1 : ℤ) : ℝ) = (s - (k : ℝ)) - 1 := by push_cast; ring
        rw [hu_rel]
        module
    have hEdgeAgreeInt : ∀ (m : ℤ) (θ : ℝ),
        (m : ℝ) + ε ≤ N * θ / (2 * Real.pi) →
        N * θ / (2 * Real.pi) ≤ (m : ℝ) + 1 - ε →
        let α := N * θ / (2 * Real.pi) - (m : ℝ)
        γ θ = (1 - α) • v_curr m + α • v_next m := by
      intro m θ hlo hhi
      dsimp only
      rw [hWideAgree m θ (by linarith) hhi]
      dsimp [localCorner]
      rw [hsa_ge _ (by linarith)]
      module
    have hConj1 : ∀ (i : Fin W.length) (θ : ℝ),
        (i.val : ℝ) + ε ≤ (W.length : ℝ) * θ / (2 * Real.pi) →
        (W.length : ℝ) * θ / (2 * Real.pi) ≤ (i.val : ℝ) + 1 - ε →
        let α := (W.length : ℝ) * θ / (2 * Real.pi) - (i.val : ℝ)
        smoothCornerRound W ε θ =
          (1 - α) • W[i.val]'i.isLt +
          α • W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
      intro i θ hlo hhi
      dsimp only
      have hlo' : ((i.val : ℤ) : ℝ) + ε ≤ N * θ / (2 * Real.pi) := by exact_mod_cast hlo
      have hhi' : N * θ / (2 * Real.pi) ≤ ((i.val : ℤ) : ℝ) + 1 - ε := by exact_mod_cast hhi
      have h1 := hEdgeAgreeInt (i.val : ℤ) θ hlo' hhi'
      dsimp only [γ, v_curr, v_next] at h1
      have hidx_i : idx (i.val : ℤ) = i.val := hIdx_nat i.val i.isLt
      simp only [Int.cast_natCast, hidx_i] at h1
      exact h1
    have hPlCell : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α < 1 →
        plCurve W ((m : ℝ) + α) = (1 - α) • v_curr m + α • v_next m := by
      intro m α hα0 hα1
      let q : ℤ := m / (n : ℤ)
      let r : ℤ := m % (n : ℤ)
      have hr_nn : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hn_zpos)
      have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos m hn_zpos
      have hm_div : (n : ℤ) * q + r = m := Int.mul_ediv_add_emod m (n : ℤ)
      have hm_real : (m : ℝ) = N * (q : ℝ) + (r : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hm_div
        push_cast at this
        exact this.symm
      have hr_le : (r : ℝ) ≤ N - 1 := by
        have hr1 : r + 1 ≤ (n : ℤ) := hr_lt
        have hr1_real : (r : ℝ) + 1 ≤ N := by dsimp [N]; exact_mod_cast hr1
        linarith
      have hfl_div : Int.floor (((m : ℝ) + α) / N) = q := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hN_pos, hm_real]
          have : (0 : ℝ) ≤ r := by exact_mod_cast hr_nn
          linarith
        · rw [div_lt_iff₀ hN_pos, hm_real]
          linarith
      unfold plCurve
      simp only [show W.length ≠ 0 from hn_ne, ↓reduceDIte]
      change (let s : ℝ := ((m : ℝ) + α) - N * (Int.floor (((m : ℝ) + α) / N) : ℝ)
        let k : ℕ := (Int.floor s).toNat
        let α' : ℝ := s - (k : ℝ)
        (1 - α') • W[k % n]'(Nat.mod_lt _ hn_pos) +
          α' • W[(k + 1) % n]'(Nat.mod_lt _ hn_pos)) = _
      rw [hfl_div]
      have hs_eq : ((m : ℝ) + α) - N * (q : ℝ) = (r : ℝ) + α := by rw [hm_real]; ring
      rw [hs_eq]
      dsimp only
      have hfl_s : Int.floor ((r : ℝ) + α) = r := by
        rw [Int.floor_eq_iff]
        exact ⟨by linarith, by linarith⟩
      rw [hfl_s]
      have hr_nat : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
        have := Int.toNat_of_nonneg hr_nn
        exact_mod_cast this
      have hr_idx : r.toNat = idx m := rfl
      simp only [hr_nat, add_sub_cancel_left]
      simp only [hr_idx, hIdx_mod m]
      rfl
    have hCellTrunc : ∀ (m : ℤ) (θ : ℝ),
        (m : ℝ) + ε ≤ N * θ / (2 * Real.pi) →
        N * θ / (2 * Real.pi) ≤ (m : ℝ) + 1 - ε →
        γ θ ∈ truncSeg W ε ⟨idx m, hIdx_lt m⟩ := by
      intro m θ hlo hhi
      rw [hEdgeAgreeInt m θ hlo hhi]
      set α : ℝ := N * θ / (2 * Real.pi) - (m : ℝ)
      have hε_lt1 : ε < 1 := lt_of_le_of_lt hε_le16 (by norm_num)
      have hidx_eq : idx (idx m : ℤ) = idx m := hIdx_nat (idx m) (hIdx_lt m)
      have hq0 : plCurve W ((idx m : ℝ) + ε) = (1 - ε) • v_curr m + ε • v_next m := by
        have h1 := hPlCell (idx m : ℤ) ε (le_of_lt hε_pos) hε_lt1
        dsimp [v_curr, v_next] at h1 ⊢
        simp only [Int.cast_natCast, hidx_eq] at h1
        exact h1
      have hq1 : plCurve W ((idx m : ℝ) + 1 - ε) = ε • v_curr m + (1 - ε) • v_next m := by
        have harg : ((idx m : ℝ) + 1 - ε) = ((idx m : ℤ) : ℝ) + (1 - ε) := by push_cast; ring
        rw [harg]
        have h1 := hPlCell (idx m : ℤ) (1 - ε) (by linarith) (by linarith)
        dsimp [v_curr, v_next] at h1 ⊢
        simp only [hidx_eq] at h1
        rw [h1]
        module
      unfold truncSeg
      dsimp only
      rw [hq0, hq1, segment_eq_image]
      let μ : ℝ := (α - ε) / (1 - 2 * ε)
      have hden_pos : 0 < 1 - 2 * ε := by linarith
      have hden_ne : 1 - 2 * ε ≠ 0 := ne_of_gt hden_pos
      have hμ0 : 0 ≤ μ := div_nonneg (by dsimp [α]; linarith) (le_of_lt hden_pos)
      have hμ1 : μ ≤ 1 := (div_le_one hden_pos).mpr (by dsimp [α]; linarith)
      refine ⟨μ, ⟨hμ0, hμ1⟩, ?_⟩
      have hμ_mul : μ * (1 - 2 * ε) = α - ε := div_mul_cancel₀ (α - ε) hden_ne
      have hc1 : (1 - μ) * (1 - ε) + μ * ε = 1 - α := by linear_combination -hμ_mul
      have hc2 : (1 - μ) * ε + μ * (1 - ε) = α := by linear_combination hμ_mul
      calc (1 - μ) • ((1 - ε) • v_curr m + ε • v_next m) +
            μ • (ε • v_curr m + (1 - ε) • v_next m)
          = ((1 - μ) * (1 - ε) + μ * ε) • v_curr m +
            ((1 - μ) * ε + μ * (1 - ε)) • v_next m := by module
        _ = (1 - α) • v_curr m + α • v_next m := by rw [hc1, hc2]
    have hCellTri : ∀ (k : ℤ) (θ : ℝ),
        (k : ℝ) - ε ≤ N * θ / (2 * Real.pi) →
        N * θ / (2 * Real.pi) ≤ (k : ℝ) + ε →
        γ θ ∈ cornerTri W ε ⟨idx k, hIdx_lt k⟩ := by
      intro k θ hlo hhi
      rw [hWideAgree k θ (by linarith) (by linarith)]
      have hε_lt1 : ε < 1 := lt_of_le_of_lt hε_le16 (by norm_num)
      have hidx_eq : idx (idx k : ℤ) = idx k := hIdx_nat (idx k) (hIdx_lt k)
      have hp_plus : plCurve W ((idx k : ℝ) + ε) = v_curr k + ε • (v_next k - v_curr k) := by
        have h1 := hPlCell (idx k : ℤ) ε (le_of_lt hε_pos) hε_lt1
        dsimp [v_curr, v_next] at h1 ⊢
        simp only [Int.cast_natCast, hidx_eq] at h1
        rw [h1]
        module
      have hp_minus : plCurve W ((idx k : ℝ) - ε) = v_curr k - ε • (v_curr k - v_prev k) := by
        have harg : ((idx k : ℝ) - ε) = (((idx k : ℤ) - 1 : ℤ) : ℝ) + (1 - ε) := by
          push_cast; ring
        rw [harg, hPlCell ((idx k : ℤ) - 1) (1 - ε) (by linarith) (by linarith)]
        have h_prev_idx : idx ((idx k : ℤ) - 1) = (idx k + n - 1) % n := by
          rw [← hIdx_pred (idx k : ℤ), hidx_eq]
        have h_curr_m : v_curr ((idx k : ℤ) - 1) = v_prev k := by
          dsimp [v_curr, v_prev]
          simp only [h_prev_idx]
        have h_next_m : v_next ((idx k : ℤ) - 1) = v_curr k := by
          rw [hv_next_eq ((idx k : ℤ) - 1), sub_add_cancel]
          dsimp [v_curr]
          simp only [hidx_eq]
        rw [h_curr_m, h_next_m]
        module
      set u : ℝ := N * θ / (2 * Real.pi) - (k : ℝ)
      set a : ℝ := smoothAbs ε u
      have hu_abs : |u| ≤ ε := abs_le.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      have hua : |u| ≤ a := hsa_abs_le u
      have ha_le : a ≤ ε := hsa_le_eps u hu_abs
      rcases abs_le.mp hua with ⟨hu_lo, hu_hi⟩
      let w : Fin 3 → ℝ := ![(a - u) / (2 * ε), 1 - a / ε, (a + u) / (2 * ε)]
      let pts : Fin 3 → R3 :=
        ![plCurve W ((idx k : ℝ) - ε), v_curr k, plCurve W ((idx k : ℝ) + ε)]
      have hw_nn : ∀ r : Fin 3, 0 ≤ w r := by
        intro r
        fin_cases r
        · exact div_nonneg (by linarith) (by positivity)
        · dsimp [w]
          have : a / ε ≤ 1 := (div_le_one hε_pos).mpr ha_le
          linarith
        · exact div_nonneg (by linarith) (by positivity)
      have hw_sum : ∑ r : Fin 3, w r = 1 := by
        rw [Fin.sum_univ_three]
        dsimp [w]
        field_simp [hε_ne]
        ring
      have hpts_mem : ∀ r : Fin 3, pts r ∈
          ({plCurve W ((idx k : ℝ) - ε), W[idx k]'(hIdx_lt k), plCurve W ((idx k : ℝ) + ε)} :
            Set R3) := by
        intro r
        fin_cases r <;> simp [pts, v_curr]
      have hconv_eq : ∑ r : Fin 3, w r • pts r = localCorner k θ := by
        rw [Fin.sum_univ_three]
        dsimp [w, pts, localCorner]
        rw [hp_minus, hp_plus]
        have hc0 : (a - u) / (2 * ε) + (1 - a / ε) + (a + u) / (2 * ε) = 1 := by
          field_simp [hε_ne]; ring
        have hc1 : (a - u) / (2 * ε) * ε = (a - u) / 2 := by field_simp [hε_ne]
        have hc2 : (a + u) / (2 * ε) * ε = (a + u) / 2 := by field_simp [hε_ne]
        calc ((a - u) / (2 * ε)) • (v_curr k - ε • (v_curr k - v_prev k)) +
              (1 - a / ε) • v_curr k +
              ((a + u) / (2 * ε)) • (v_curr k + ε • (v_next k - v_curr k))
            = (((a - u) / (2 * ε) + (1 - a / ε) + (a + u) / (2 * ε))) • v_curr k -
              ((a - u) / (2 * ε) * ε) • (v_curr k - v_prev k) +
              ((a + u) / (2 * ε) * ε) • (v_next k - v_curr k) := by module
          _ = (1 : ℝ) • v_curr k - ((a - u) / 2) • (v_curr k - v_prev k) +
              ((a + u) / 2) • (v_next k - v_curr k) := by rw [hc0, hc1, hc2]
          _ = v_curr k + (u / 2) • (v_curr k - v_prev k + (v_next k - v_curr k)) +
              (a / 2) • (v_next k - v_curr k - (v_curr k - v_prev k)) := by module
      unfold cornerTri
      dsimp only
      exact mem_convexHull_of_exists_fintype w pts hw_nn hw_sum hpts_mem hconv_eq
    have hγ_per_mul : ∀ (θ : ℝ) (q : ℤ), γ (θ + (q : ℝ) * (2 * Real.pi)) = γ θ := by
      intro θ q
      have hs_shift : N * (θ + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
          N * θ / (2 * Real.pi) + ((q * (n : ℤ) : ℤ) : ℝ) := by
        push_cast [N]
        field_simp [h2pi_ne]
      have hs_half : N * θ / (2 * Real.pi) + ((q * (n : ℤ) : ℤ) : ℝ) + 1 / 2 =
          (N * θ / (2 * Real.pi) + 1 / 2) + ((q * (n : ℤ) : ℤ) : ℝ) := by ring
      let m₀ : ℤ := Int.floor (N * θ / (2 * Real.pi) + 1 / 2)
      have hfl : Int.floor (N * (θ + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) + 1 / 2) =
          m₀ + q * (n : ℤ) := by
        rw [hs_shift, hs_half, Int.floor_add_intCast]
      rw [hγ_eval (θ + (q : ℝ) * (2 * Real.pi)), hγ_eval θ, hfl]
      have hvc : v_curr (m₀ + q * (n : ℤ)) = v_curr m₀ := by
        dsimp [v_curr]; simp only [hIdx_add_mul m₀ q]
      have hvp : v_prev (m₀ + q * (n : ℤ)) = v_prev m₀ := by
        dsimp [v_prev]; simp only [hIdx_add_mul m₀ q]
      have hvn : v_next (m₀ + q * (n : ℤ)) = v_next m₀ := by
        dsimp [v_next]; simp only [hIdx_add_mul m₀ q]
      have hu_eq : N * (θ + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) -
          ((m₀ + q * (n : ℤ) : ℤ) : ℝ) = N * θ / (2 * Real.pi) - (m₀ : ℝ) := by
        rw [hs_shift]; push_cast; ring
      dsimp only [localCorner]
      rw [hvc, hvp, hvn, hu_eq]
    have hWideInj2D : ∀ (k : ℤ) (θ₁ θ₂ : ℝ),
        (k : ℝ) - 1 + ε ≤ N * θ₁ / (2 * Real.pi) →
        N * θ₁ / (2 * Real.pi) ≤ (k : ℝ) + 1 - ε →
        (k : ℝ) - 1 + ε ≤ N * θ₂ / (2 * Real.pi) →
        N * θ₂ / (2 * Real.pi) ≤ (k : ℝ) + 1 - ε →
        projXY (γ θ₁) = projXY (γ θ₂) →
        θ₁ = θ₂ := by
      intro k θ₁ θ₂ h1_lo h1_hi h2_lo h2_hi hxy
      obtain ⟨b₁, b₂, hb_in, hb_out⟩ := hCovec ⟨idx k, hIdx_lt k⟩
      let din_xy : ℝ × ℝ := projXY (v_curr k) - projXY (v_prev k)
      let dout_xy : ℝ × ℝ := projXY (v_next k) - projXY (v_curr k)
      have hdin_pos : 0 < b₁ * din_xy.1 + b₂ * din_xy.2 := hb_in
      have hdout_pos : 0 < b₁ * dout_xy.1 + b₂ * dout_xy.2 := hb_out
      let Cin : ℝ := b₁ * din_xy.1 + b₂ * din_xy.2
      let Cout : ℝ := b₁ * dout_xy.1 + b₂ * dout_xy.2
      let C0 : ℝ := b₁ * (projXY (v_curr k)).1 + b₂ * (projXY (v_curr k)).2
      let u_fn : ℝ → ℝ := fun θ => N * θ / (2 * Real.pi) - (k : ℝ)
      let φ : ℝ → ℝ := fun θ =>
        b₁ * (projXY (localCorner k θ)).1 + b₂ * (projXY (localCorner k θ)).2
      have hφ_formula : ∀ θ : ℝ, φ θ =
          C0 + (u_fn θ / 2) * (Cin + Cout) + (smoothAbs ε (u_fn θ) / 2) * (Cout - Cin) := by
        intro θ
        have h0 : (localCorner k θ) 0 =
            (v_curr k) 0 + (u_fn θ / 2) * (((v_curr k) 0 - (v_prev k) 0) + ((v_next k) 0 - (v_curr k) 0)) +
            (smoothAbs ε (u_fn θ) / 2) * (((v_next k) 0 - (v_curr k) 0) - ((v_curr k) 0 - (v_prev k) 0)) := by
          dsimp [localCorner, u_fn]
        have h1 : (localCorner k θ) 1 =
            (v_curr k) 1 + (u_fn θ / 2) * (((v_curr k) 1 - (v_prev k) 1) + ((v_next k) 1 - (v_curr k) 1)) +
            (smoothAbs ε (u_fn θ) / 2) * (((v_next k) 1 - (v_curr k) 1) - ((v_curr k) 1 - (v_prev k) 1)) := by
          dsimp [localCorner, u_fn]
        dsimp [φ, C0, Cin, Cout, din_xy, dout_xy, projXY]
        rw [h0, h1]
        ring
      have hu_deriv : ∀ θ : ℝ, HasDerivAt u_fn (N / (2 * Real.pi)) θ := by
        intro θ
        have hfn : u_fn = fun x => (N / (2 * Real.pi)) * x - (k : ℝ) := by
          funext x; dsimp [u_fn]; ring
        rw [hfn]
        convert ((hasDerivAt_id θ).const_mul (N / (2 * Real.pi))).sub_const (k : ℝ) using 1
        · funext x; rfl
        · ring
      have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ
          ((N / (2 * Real.pi)) *
            ((1 - (1 + f_step (u_fn θ / ε)) / 2) * Cin +
             ((1 + f_step (u_fn θ / ε)) / 2) * Cout)) θ := by
        intro θ
        have hfn : φ = fun x =>
            C0 + (u_fn x / 2) * (Cin + Cout) + (smoothAbs ε (u_fn x) / 2) * (Cout - Cin) :=
          funext hφ_formula
        rw [hfn]
        have hd_sa : HasDerivAt (fun x => smoothAbs ε (u_fn x))
            (f_step (u_fn θ / ε) * (N / (2 * Real.pi))) θ :=
          (hsa_deriv (u_fn θ)).comp θ (hu_deriv θ)
        have hd1 := ((hu_deriv θ).div_const 2).mul_const (Cin + Cout)
        have hd2 := (hd_sa.div_const 2).mul_const (Cout - Cin)
        have hd := ((hasDerivAt_const θ C0).add hd1).add hd2
        convert hd using 1
        ring
      have hφ_strict : StrictMono φ := by
        apply strictMono_of_deriv_pos
        intro θ
        rw [(hφ_deriv θ).deriv]
        let lam : ℝ := (1 + f_step (u_fn θ / ε)) / 2
        have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith [(hf_bounds (u_fn θ / ε)).1]
        have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith [(hf_bounds (u_fn θ / ε)).2]
        have hcomb_pos : 0 < (1 - lam) * Cin + lam * Cout := by
          rcases le_or_gt lam (1 / 2) with hle | hgt
          · nlinarith [hdin_pos, hdout_pos]
          · nlinarith [hdin_pos, hdout_pos]
        exact mul_pos (div_pos hN_pos h2pi_pos) hcomb_pos
      have hφ_eq : φ θ₁ = φ θ₂ := by
        dsimp [φ]
        rw [← hWideAgree k θ₁ h1_lo h1_hi, ← hWideAgree k θ₂ h2_lo h2_hi, hxy]
      exact hφ_strict.injective hφ_eq
    have hNoPerShift : ∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        s ≠ t → ∀ q : ℤ, s ≠ t + (q : ℝ) * (2 * Real.pi) := by
      intro s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ hst q hEq
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · have hq_le : (q : ℝ) ≤ -1 := by
          have : q ≤ -1 := by omega
          exact_mod_cast this
        nlinarith
      · rw [Int.cast_zero, zero_mul, add_zero] at hEq
        exact hst hEq
      · have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by
          have : 1 ≤ q := by omega
          exact_mod_cast this
        nlinarith
    have hNoCorner : ∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        s ≠ t → projXY (γ s) = projXY (γ t) →
        ∀ k₁ : ℤ, ¬ ((k₁ : ℝ) - ε ≤ N * s / (2 * Real.pi) ∧ N * s / (2 * Real.pi) ≤ (k₁ : ℝ) + ε) := by
      intro s hs t ht hst hxy k₁ ⟨hs_lo, hs_hi⟩
      let i₁ : Fin n := ⟨idx k₁, hIdx_lt k₁⟩
      have hγs_tri : projXY (γ s) ∈ projXY '' cornerTri W ε i₁ :=
        ⟨γ s, hCellTri k₁ s hs_lo hs_hi, rfl⟩
      let xt : ℝ := N * t / (2 * Real.pi)
      let e₂ : ℤ := Int.floor xt
      have he₂_lo : (e₂ : ℝ) ≤ xt := Int.floor_le xt
      have he₂_hi : xt < (e₂ : ℝ) + 1 := Int.lt_floor_add_one xt
      have hCornerVsCorner : ∀ k₂ : ℤ,
          (k₂ : ℝ) - ε ≤ xt → xt ≤ (k₂ : ℝ) + ε → False := by
        intro k₂ ht_lo ht_hi
        let i₂ : Fin n := ⟨idx k₂, hIdx_lt k₂⟩
        have hγt_tri : projXY (γ t) ∈ projXY '' cornerTri W ε i₂ :=
          ⟨γ t, hCellTri k₂ t ht_lo ht_hi, rfl⟩
        by_cases hi12 : i₁ = i₂
        · have hmod_eq : k₁ % (n : ℤ) = k₂ % (n : ℤ) := by
            have hval : idx k₁ = idx k₂ := congrArg Fin.val hi12
            rw [← hIdx_cast k₁, ← hIdx_cast k₂, hval]
          let q : ℤ := k₁ / (n : ℤ) - k₂ / (n : ℤ)
          have hshift_k : k₂ + q * (n : ℤ) = k₁ := by
            have hd1 := Int.mul_ediv_add_emod k₁ (n : ℤ)
            have hd2 := Int.mul_ediv_add_emod k₂ (n : ℤ)
            dsimp [q]
            linarith
          let t' : ℝ := t + (q : ℝ) * (2 * Real.pi)
          have hxt' : N * t' / (2 * Real.pi) = xt + (q : ℝ) * N := by
            dsimp [t', xt]
            field_simp [h2pi_ne]
          have hk_cast : (k₁ : ℝ) = (k₂ : ℝ) + (q : ℝ) * N := by
            have := congrArg (fun z : ℤ => (z : ℝ)) hshift_k.symm
            push_cast at this
            exact this
          have ht'_lo : (k₁ : ℝ) - 1 + ε ≤ N * t' / (2 * Real.pi) := by linarith
          have ht'_hi : N * t' / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε := by linarith
          have hxy' : projXY (γ s) = projXY (γ t') := by
            rw [hγ_per_mul t q]
            exact hxy
          have hEq_st' := hWideInj2D k₁ s t' (by linarith) (by linarith) ht'_lo ht'_hi hxy'
          exact hNoPerShift s hs t ht hst q hEq_st'
        · rw [hxy] at hγs_tri
          exact Set.disjoint_left.mp (hClear.1 i₁ i₂ hi12) hγs_tri hγt_tri
      by_cases ht_left : xt ≤ (e₂ : ℝ) + ε
      · exact hCornerVsCorner e₂ (by linarith) ht_left
      · by_cases ht_right : (e₂ : ℝ) + 1 - ε ≤ xt
        · exact hCornerVsCorner (e₂ + 1) (by push_cast; linarith) (by push_cast; linarith)
        · have ht_mid1 : (e₂ : ℝ) + ε < xt := not_le.mp ht_left
          have ht_mid2 : xt < (e₂ : ℝ) + 1 - ε := not_le.mp ht_right
          let j₂ : Fin n := ⟨idx e₂, hIdx_lt e₂⟩
          have hγt_trunc : projXY (γ t) ∈ projXY '' truncSeg W ε j₂ :=
            ⟨γ t, hCellTrunc e₂ t (le_of_lt ht_mid1) (le_of_lt ht_mid2), rfl⟩
          by_cases hj_eq : j₂.val = i₁.val
          · have hmod_eq : e₂ % (n : ℤ) = k₁ % (n : ℤ) := by
              rw [← hIdx_cast e₂, ← hIdx_cast k₁]
              exact congrArg (fun m : ℕ => (m : ℤ)) hj_eq
            let q : ℤ := k₁ / (n : ℤ) - e₂ / (n : ℤ)
            have hshift_e : e₂ + q * (n : ℤ) = k₁ := by
              have hd1 := Int.mul_ediv_add_emod k₁ (n : ℤ)
              have hd2 := Int.mul_ediv_add_emod e₂ (n : ℤ)
              dsimp [q]
              linarith
            let t' : ℝ := t + (q : ℝ) * (2 * Real.pi)
            have hxt' : N * t' / (2 * Real.pi) = xt + (q : ℝ) * N := by
              dsimp [t', xt]
              field_simp [h2pi_ne]
            have hk_cast : (k₁ : ℝ) = (e₂ : ℝ) + (q : ℝ) * N := by
              have := congrArg (fun z : ℤ => (z : ℝ)) hshift_e.symm
              push_cast at this
              exact this
            have ht'_lo : (k₁ : ℝ) - 1 + ε ≤ N * t' / (2 * Real.pi) := by linarith
            have ht'_hi : N * t' / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε := by linarith
            have hxy' : projXY (γ s) = projXY (γ t') := by
              rw [hγ_per_mul t q]; exact hxy
            exact hNoPerShift s hs t ht hst q
              (hWideInj2D k₁ s t' (by linarith) (by linarith) ht'_lo ht'_hi hxy')
          · by_cases hj_next : (j₂.val + 1) % n = i₁.val
            · have hidx_eq : idx (e₂ + 1) = idx k₁ := by
                rw [← hIdx_succ e₂]
                exact hj_next
              have hmod_eq : (e₂ + 1) % (n : ℤ) = k₁ % (n : ℤ) := by
                rw [← hIdx_cast (e₂ + 1), ← hIdx_cast k₁, hidx_eq]
              let q : ℤ := k₁ / (n : ℤ) - (e₂ + 1) / (n : ℤ)
              have hshift_e : e₂ + q * (n : ℤ) = k₁ - 1 := by
                have hd1 := Int.mul_ediv_add_emod k₁ (n : ℤ)
                have hd2 := Int.mul_ediv_add_emod (e₂ + 1) (n : ℤ)
                dsimp [q]
                linarith
              let t' : ℝ := t + (q : ℝ) * (2 * Real.pi)
              have hxt' : N * t' / (2 * Real.pi) = xt + (q : ℝ) * N := by
                dsimp [t', xt]
                field_simp [h2pi_ne]
              have hk_cast : (k₁ : ℝ) - 1 = (e₂ : ℝ) + (q : ℝ) * N := by
                have := congrArg (fun z : ℤ => (z : ℝ)) hshift_e.symm
                push_cast at this
                exact this
              have ht'_lo : (k₁ : ℝ) - 1 + ε ≤ N * t' / (2 * Real.pi) := by linarith
              have ht'_hi : N * t' / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε := by linarith
              have hxy' : projXY (γ s) = projXY (γ t') := by
                rw [hγ_per_mul t q]; exact hxy
              exact hNoPerShift s hs t ht hst q
                (hWideInj2D k₁ s t' (by linarith) (by linarith) ht'_lo ht'_hi hxy')
            · rw [hxy] at hγs_tri
              exact Set.disjoint_left.mp (hClear.2 i₁ j₂ hj_eq hj_next) hγs_tri hγt_trunc
    refine ⟨hConj1, ?_⟩
    intro s hs t ht hst hxy
    let xs : ℝ := N * s / (2 * Real.pi)
    let xt : ℝ := N * t / (2 * Real.pi)
    have hxs_lo0 : 0 ≤ xs := div_nonneg (mul_nonneg (le_of_lt hN_pos) hs.1) (le_of_lt h2pi_pos)
    have hxs_ltN : xs < N := by
      dsimp [xs]
      rw [div_lt_iff₀ h2pi_pos]
      nlinarith [hs.2]
    have hxt_lo0 : 0 ≤ xt := div_nonneg (mul_nonneg (le_of_lt hN_pos) ht.1) (le_of_lt h2pi_pos)
    have hxt_ltN : xt < N := by
      dsimp [xt]
      rw [div_lt_iff₀ h2pi_pos]
      nlinarith [ht.2]
    let ms : ℤ := Int.floor xs
    let mt : ℤ := Int.floor xt
    have hms_nn : 0 ≤ ms := Int.floor_nonneg.mpr hxs_lo0
    have hms_lt : ms < (n : ℤ) := Int.floor_lt.mpr hxs_ltN
    have hmt_nn : 0 ≤ mt := Int.floor_nonneg.mpr hxt_lo0
    have hmt_lt : mt < (n : ℤ) := Int.floor_lt.mpr hxt_ltN
    let i : Fin n := ⟨ms.toNat, (Int.toNat_lt hms_nn).mpr hms_lt⟩
    let j : Fin n := ⟨mt.toNat, (Int.toNat_lt hmt_nn).mpr hmt_lt⟩
    have hi_cast : (i.val : ℝ) = (ms : ℝ) := by
      dsimp [i]
      exact_mod_cast Int.toNat_of_nonneg hms_nn
    have hj_cast : (j.val : ℝ) = (mt : ℝ) := by
      dsimp [j]
      exact_mod_cast Int.toNat_of_nonneg hmt_nn
    have hxs_gt : (ms : ℝ) + ε < xs := by
      by_contra hle
      rw [not_lt] at hle
      exact hNoCorner s hs t ht hst hxy ms ⟨by linarith [Int.floor_le xs], hle⟩
    have hxs_lt : xs < (ms : ℝ) + 1 - ε := by
      by_contra hge
      rw [not_lt] at hge
      exact hNoCorner s hs t ht hst hxy (ms + 1)
        ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one xs]⟩
    have hxt_gt : (mt : ℝ) + ε < xt := by
      by_contra hle
      rw [not_lt] at hle
      exact hNoCorner t ht s hs hst.symm hxy.symm mt ⟨by linarith [Int.floor_le xt], hle⟩
    have hxt_lt : xt < (mt : ℝ) + 1 - ε := by
      by_contra hge
      rw [not_lt] at hge
      exact hNoCorner t ht s hs hst.symm hxy.symm (mt + 1)
        ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one xt]⟩
    let α : ℝ := xs - (i.val : ℝ)
    let β : ℝ := xt - (j.val : ℝ)
    have hα_lo : ε < α := by dsimp [α]; rw [hi_cast]; linarith
    have hα_hi : α < 1 - ε := by dsimp [α]; rw [hi_cast]; linarith
    have hβ_lo : ε < β := by dsimp [β]; rw [hj_cast]; linarith
    have hβ_hi : β < 1 - ε := by dsimp [β]; rw [hj_cast]; linarith
    have hs_eq : s = (2 * Real.pi / N) * ((i.val : ℝ) + α) := by
      dsimp [α, xs]
      field_simp [hN_ne, h2pi_ne]
      ring
    have ht_eq : t = (2 * Real.pi / N) * ((j.val : ℝ) + β) := by
      dsimp [β, xt]
      field_simp [hN_ne, h2pi_ne]
      ring
    let projXY_LM : R3 →ₗ[ℝ] ℝ × ℝ := ((inscribedProjR3 0).prod (inscribedProjR3 1)).toLinearMap
    have hAff_s : projXY (γ s) =
        (1 - α) • projXY (W[i.val]'i.isLt) +
        α • projXY (W[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      have h1 := hConj1 i s (by dsimp [xs] at hxs_gt; rw [hi_cast]; linarith)
        (by dsimp [xs] at hxs_lt; rw [hi_cast]; linarith)
      dsimp only at h1
      change projXY_LM (smoothCornerRound W ε s) = _
      rw [h1, map_add, map_smul, map_smul]
      rfl
    have hAff_t : projXY (γ t) =
        (1 - β) • projXY (W[j.val]'j.isLt) +
        β • projXY (W[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      have h1 := hConj1 j t (by dsimp [xt] at hxt_gt; rw [hj_cast]; linarith)
        (by dsimp [xt] at hxt_lt; rw [hj_cast]; linarith)
      dsimp only at h1
      change projXY_LM (smoothCornerRound W ε t) = _
      rw [h1, map_add, map_smul, map_smul]
      rfl
    have hij_ne : i.val ≠ j.val := by
      intro hij_eq
      have heq_s := hWideInj2D (i.val : ℤ) s t
        (by push_cast; dsimp [xs] at hxs_gt; rw [← hi_cast] at hxs_gt; linarith)
        (by push_cast; dsimp [xs] at hxs_lt; rw [← hi_cast] at hxs_lt; linarith)
        (by push_cast; rw [hij_eq]; dsimp [xt] at hxt_gt; rw [← hj_cast] at hxt_gt; linarith)
        (by push_cast; rw [hij_eq]; dsimp [xt] at hxt_lt; rw [← hj_cast] at hxt_lt; linarith)
        hxy
      exact hst heq_s
    have hNoAdj : ∀ (a_p b_p : ℝ) (ia ib : Fin n),
        a_p ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
        b_p ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
        a_p ≠ b_p →
        projXY (γ a_p) = projXY (γ b_p) →
        (ia.val : ℝ) + ε < N * a_p / (2 * Real.pi) →
        N * a_p / (2 * Real.pi) < (ia.val : ℝ) + 1 - ε →
        (ib.val : ℝ) + ε < N * b_p / (2 * Real.pi) →
        N * b_p / (2 * Real.pi) < (ib.val : ℝ) + 1 - ε →
        (ia.val + 1) % n ≠ ib.val := by
      intro a_p b_p ia ib ha hb hab hxy_ab ha_lo ha_hi hb_lo hb_hi hmod
      by_cases hlt : ia.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        have hib_cast : (ib.val : ℝ) = (ia.val : ℝ) + 1 := by exact_mod_cast hmod.symm
        have heq_ab := hWideInj2D ((ia.val + 1 : ℕ) : ℤ) a_p b_p
          (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith)
          hxy_ab
        exact hab heq_ab
      · have hia_eq : ia.val + 1 = n := by have := ia.isLt; omega
        rw [hia_eq, Nat.mod_self] at hmod
        have hib0 : ib.val = 0 := hmod.symm
        let b' : ℝ := b_p + (1 : ℤ) * (2 * Real.pi)
        have hb'_sc : N * b' / (2 * Real.pi) = N * b_p / (2 * Real.pi) + N := by
          dsimp [b']; push_cast; field_simp [h2pi_ne]
        have hia_real : (ia.val : ℝ) + 1 = N := by
          dsimp [N]; exact_mod_cast hia_eq
        have hxy_b' : projXY (γ a_p) = projXY (γ b') := by
          dsimp [b']; rw [hγ_per_mul b_p 1]; exact hxy_ab
        have heq_ab' := hWideInj2D (n : ℤ) a_p b'
          (by push_cast [N]; linarith)
          (by push_cast [N]; linarith)
          (by rw [hb'_sc]; rw [hib0, Nat.cast_zero, zero_add] at hb_lo; push_cast [N]; linarith)
          (by rw [hb'_sc]; rw [hib0, Nat.cast_zero, zero_add] at hb_hi; push_cast [N]; linarith)
          hxy_b'
        exact hNoPerShift a_p ha b_p hb hab 1 heq_ab'
    have hij_next : (i.val + 1) % n ≠ j.val :=
      hNoAdj s t i j hs ht hst hxy
        (by rw [hi_cast]; exact hxs_gt) (by rw [hi_cast]; exact hxs_lt)
        (by rw [hj_cast]; exact hxt_gt) (by rw [hj_cast]; exact hxt_lt)
    have hji_next : (j.val + 1) % n ≠ i.val :=
      hNoAdj t s j i ht hs hst.symm hxy.symm
        (by rw [hj_cast]; exact hxt_gt) (by rw [hj_cast]; exact hxt_lt)
        (by rw [hi_cast]; exact hxs_gt) (by rw [hi_cast]; exact hxs_lt)
    exact ⟨i, j, α, β, hij_ne, hij_next, hji_next, hα_lo, hα_hi, hβ_lo, hβ_hi,
      hs_eq, ht_eq, by rw [← hAff_s, ← hAff_t, hxy]⟩
  classical
  intro hGauss W ε_r hSimp hValid hFam_gen hReg hVertNoHit hTransv
  set n : ℕ := W.length
  have hn3 : 3 ≤ n := hSimp.1
  have hn_pos : 0 < n := by omega
  let N : ℝ := (n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hn_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  obtain ⟨hCovec, ε_safe, hε_safe_pos, hε_safe_le16, hClear_all, hCramer⟩ :=
    h_s2 W hn3 hVertNoHit hTransv
  have hε_r_pos : 0 < ε_r := hValid.2.1
  let ε_sm : ℝ := min ε_r ε_safe
  have hε_sm_pos : 0 < ε_sm := lt_min hε_r_pos hε_safe_pos
  have hε_sm_le_r : ε_sm ≤ ε_r := min_le_left _ _
  have hε_sm_le_safe : ε_sm ≤ ε_safe := min_le_right _ _
  have hε_sm_le16 : ε_sm ≤ 1 / 16 := le_trans hε_sm_le_safe hε_safe_le16
  let γ_sm : ℝ → R3 := smoothCornerRound W ε_sm
  let Γ : ℝ → ℝ → R3 :=
    fun u θ => smoothCornerRound W ((1 - symmStep u) * ε_r + symmStep u * ε_sm) θ
  have hFam : IsSmoothKnotFamily Γ := hFam_gen ε_sm ⟨hε_sm_pos, hε_sm_le_r⟩
  have hSymm0 : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero,
      Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm1 : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le (by norm_num), sub_self,
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hSymm_bd : ∀ u : ℝ, 0 ≤ symmStep u ∧ symmStep u ≤ 1 := by
    intro u
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    have h3 := Real.smoothTransition.nonneg (1 - u)
    have h4 := Real.smoothTransition.le_one (1 - u)
    exact ⟨by linarith, by linarith⟩
  have hΓ0 : Γ 0 = smoothCornerRound W ε_r := by
    funext θ; dsimp [Γ]; rw [hSymm0]
    have : (1 - (0 : ℝ)) * ε_r + 0 * ε_sm = ε_r := by ring
    rw [this]
  have hΓ1 : Γ 1 = γ_sm := by
    funext θ; dsimp [Γ, γ_sm]; rw [hSymm1]
    have : (1 - (1 : ℝ)) * ε_r + 1 * ε_sm = ε_sm := by ring
    rw [this]
  have hInj_γ : Set.InjOn γ_sm (Set.Ico 0 (2 * Real.pi)) := by
    rw [← hΓ1]
    exact hFam.2.2.1 1 ⟨zero_le_one, le_rfl⟩
  have hReg_Γ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, deriv (projXY ∘ Γ u) θ ≠ (0, 0) := by
    intro u _ θ
    obtain ⟨hs0, hs1⟩ := hSymm_bd u
    let ε_u : ℝ := (1 - symmStep u) * ε_r + symmStep u * ε_sm
    have hε_u_pos : 0 < ε_u := by
      have hge : ε_sm ≤ ε_u := by
        dsimp [ε_u]
        calc ε_sm = (1 - symmStep u) * ε_sm + symmStep u * ε_sm := by ring
          _ ≤ (1 - symmStep u) * ε_r + symmStep u * ε_sm :=
              add_le_add (mul_le_mul_of_nonneg_left hε_sm_le_r (by linarith)) le_rfl
      exact lt_of_lt_of_le hε_sm_pos hge
    have hε_u_le : ε_u ≤ ε_r := by
      dsimp [ε_u]
      calc (1 - symmStep u) * ε_r + symmStep u * ε_sm
          ≤ (1 - symmStep u) * ε_r + symmStep u * ε_r :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hε_sm_le_r hs0)
        _ = ε_r := by ring
    exact hReg ε_u ⟨hε_u_pos, hε_u_le⟩ θ
  obtain ⟨hΓ1_smooth, hΓ1_per, ρ_rd, hρ_rd_pos, hLk_raw⟩ := h_s1 hGauss Γ hFam hReg_Γ
  rw [hΓ1] at hΓ1_smooth hΓ1_per
  have hLk_rd : ∀ ρ_v ∈ Set.Ioc (0 : ℝ) ρ_rd,
      gaussLinking (smoothCornerRound W ε_r)
        (fun θ => smoothCornerRound W ε_r θ + BraidClosure.mkR3 0 0 ρ_v) =
        gaussLinking γ_sm (fun θ => γ_sm θ + BraidClosure.mkR3 0 0 ρ_v) := by
    intro ρ_v hρ_v
    have h := hLk_raw ρ_v hρ_v
    rwa [hΓ0, hΓ1] at h
  obtain ⟨hAffEdge, hDouble⟩ :=
    h_s3 W ε_sm hn3 hε_sm_pos hε_sm_le16 (hClear_all ε_sm ⟨hε_sm_pos, hε_sm_le_safe⟩) hCovec
  let P : Fin n → ℝ × ℝ := fun i => projXY (W[i.val]'i.isLt)
  let P_next : Fin n → ℝ × ℝ := fun i => projXY (W[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))
  let d2D : Fin n → ℝ × ℝ := fun i => P_next i - P i
  let E2D : Fin n → Set (ℝ × ℝ) := fun i => segment ℝ (P i) (P_next i)
  let IsNonAdj : Fin n → Fin n → Prop := fun i j =>
    i.val ≠ j.val ∧ (i.val + 1) % n ≠ j.val ∧ (j.val + 1) % n ≠ i.val
  let αCross : Fin n → Fin n → ℝ := fun i j =>
    (((P j).1 - (P i).1) * (d2D j).2 - ((P j).2 - (P i).2) * (d2D j).1) /
      ((d2D i).1 * (d2D j).2 - (d2D i).2 * (d2D j).1)
  let allPairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))
  have hAllPairs_mem : ∀ i j : Fin n, (i, j) ∈ allPairs := by
    intro i j
    dsimp [allPairs]
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  let rawPairs : List (Fin n × Fin n) :=
    allPairs.filter (fun p => decide (IsNonAdj p.1 p.2 ∧ (E2D p.1 ∩ E2D p.2).Nonempty))
  let paramOf : Fin n × Fin n → ℝ := fun p =>
    (2 * Real.pi / N) * ((p.1.val : ℝ) + αCross p.1 p.2)
  let L_cr : List ℝ := (rawPairs.map paramOf).dedup
  let M : ℕ := L_cr.length
  let θ_cr : Fin M → ℝ := fun m => L_cr[m.val]'m.isLt
  have hNodup : L_cr.Nodup := List.nodup_dedup _
  have hθ_inj : ∀ a b : Fin M, a ≠ b → θ_cr a ≠ θ_cr b := by
    intro a b hab hEq
    apply hab
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hNodup).mp hEq
  have hθ_unpack : ∀ m : Fin M,
      ∃ i j : Fin n,
        IsNonAdj i j ∧
        (E2D i ∩ E2D j).Nonempty ∧
        θ_cr m = (2 * Real.pi / N) * ((i.val : ℝ) + αCross i j) ∧
        2 * ε_sm ≤ αCross i j ∧
        αCross i j ≤ 1 - 2 * ε_sm := by
    intro m
    have hmem : θ_cr m ∈ L_cr := List.getElem_mem m.isLt
    dsimp [L_cr] at hmem
    rw [List.mem_dedup, List.mem_map] at hmem
    rcases hmem with ⟨⟨i, j⟩, hp_raw, hp_eq⟩
    dsimp [rawPairs] at hp_raw
    rw [List.mem_filter, decide_eq_true_eq] at hp_raw
    rcases hp_raw with ⟨_, hna, hne_seg⟩
    rcases hne_seg with ⟨q, hqi, hqj⟩
    have hne_copy : (E2D i ∩ E2D j).Nonempty := ⟨q, hqi, hqj⟩
    dsimp [E2D] at hqi hqj
    rw [segment_eq_image] at hqi hqj
    rcases hqi with ⟨α, hα, hqα⟩
    rcases hqj with ⟨β, hβ, hqβ⟩
    obtain ⟨_, h2lo, h2hi, hα_eq⟩ :=
      hCramer i j hna.1 hna.2.1 hna.2.2 α hα β hβ (hqα.trans hqβ.symm)
    have hα_eq' : α = αCross i j := hα_eq
    refine ⟨i, j, hna, hne_copy, hp_eq.symm, ?_, ?_⟩
    · rw [← hα_eq']; linarith
    · rw [← hα_eq']; linarith
  have hFloor_cr : ∀ m : Fin M,
      0 ≤ Int.floor (N * θ_cr m / (2 * Real.pi)) ∧
      Int.floor (N * θ_cr m / (2 * Real.pi)) < (n : ℤ) := by
    intro m
    obtain ⟨i, j, _, _, hθ_eq, hα_lo, hα_hi⟩ := hθ_unpack m
    have hsc : N * θ_cr m / (2 * Real.pi) = (i.val : ℝ) + αCross i j := by
      rw [hθ_eq]
      field_simp [hN_ne, h2pi_ne]
    have hfl : Int.floor (N * θ_cr m / (2 * Real.pi)) = (i.val : ℤ) := by
      rw [hsc, Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl]
    exact ⟨by omega, by exact_mod_cast i.isLt⟩
  let i_cr : Fin M → Fin n := fun m =>
    ⟨(Int.floor (N * θ_cr m / (2 * Real.pi))).toNat,
     (Int.toNat_lt (hFloor_cr m).1).mpr (hFloor_cr m).2⟩
  let v_cr : Fin M → ℝ × ℝ := fun m =>
    ((N / (2 * Real.pi)) * (d2D (i_cr m)).1, (N / (2 * Real.pi)) * (d2D (i_cr m)).2)
  let f_sep : Fin M × Fin M → ℝ := fun p =>
    if p.1 = p.2 then 2 * Real.pi else |θ_cr p.1 - θ_cr p.2|
  let δ_sep : ℝ := Finset.fold min (2 * Real.pi) f_sep Finset.univ
  have hδ_sep_pos : 0 < δ_sep := by
    rw [Finset.lt_fold_min]
    refine ⟨h2pi_pos, ?_⟩
    rintro ⟨a, b⟩ _
    dsimp [f_sep]
    split_ifs with hab
    · exact h2pi_pos
    · exact abs_pos.mpr (sub_ne_zero.mpr (hθ_inj a b hab))
  let η : ℝ := min (Real.pi / 4) (min (Real.pi * ε_sm / N) (δ_sep / 4))
  have hη_pos : 0 < η :=
    lt_min (by positivity) (lt_min (div_pos (mul_pos Real.pi_pos hε_sm_pos) hN_pos) (by linarith))
  have hη_lt_pi2 : η < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hη_le_eps : η ≤ Real.pi * ε_sm / N :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_sep : 4 * η ≤ δ_sep := by
    have : η ≤ δ_sep / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hθ_bounds : ∀ m : Fin M, 2 * η < θ_cr m ∧ θ_cr m < 2 * Real.pi - 2 * η := by
    intro m
    obtain ⟨i, j, _, _, hθ_eq, hα_lo, hα_hi⟩ := hθ_unpack m
    have h_step_pos : 0 < Real.pi * ε_sm / N :=
      div_pos (mul_pos Real.pi_pos hε_sm_pos) hN_pos
    have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi_le : (i.val : ℝ) ≤ N - 1 := by
      have : i.val + 1 ≤ n := i.isLt
      have hr : (i.val : ℝ) + 1 ≤ N := by dsimp [N]; exact_mod_cast this
      linarith
    have h2piN_pos : 0 < 2 * Real.pi / N := div_pos h2pi_pos hN_pos
    refine ⟨?_, ?_⟩
    · have hlo1 : (2 * Real.pi / N) * (2 * ε_sm) ≤ θ_cr m := by
        rw [hθ_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h2piN_pos)
      have hlo2 : (2 * Real.pi / N) * (2 * ε_sm) = 4 * (Real.pi * ε_sm / N) := by ring
      linarith
    · have hhi1 : θ_cr m ≤ (2 * Real.pi / N) * (N - 2 * ε_sm) := by
        rw [hθ_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h2piN_pos)
      have hhi2 : (2 * Real.pi / N) * (N - 2 * ε_sm) =
          2 * Real.pi - 4 * (Real.pi * ε_sm / N) := by
        field_simp [hN_ne]; ring
      linarith
  have hθ_sep : ∀ a b : Fin M, a ≠ b → 4 * η ≤ |θ_cr a - θ_cr b| := by
    intro a b hab
    have h1 : δ_sep ≤ f_sep (a, b) :=
      (Finset.fold_min_le (f_sep (a, b))).mpr (Or.inr ⟨(a, b), Finset.mem_univ _, le_rfl⟩)
    dsimp [f_sep] at h1
    simp only [hab, ↓reduceIte] at h1
    linarith
  have hproj_aff : ∀ (a b : ℝ) (u v : R3),
      projXY (a • u + b • v) = a • projXY u + b • projXY v := by
    intro a b u v
    ext <;> simp [projXY]
  refine ⟨γ_sm, ρ_rd, M, θ_cr, v_cr, η,
    hΓ1_smooth, hΓ1_per, hρ_rd_pos, hLk_rd,
    hη_pos, hη_lt_pi2, hθ_bounds, hθ_sep, ?_, ?_, ?_⟩
  · intro m ξ ⟨hξ_lo, hξ_hi⟩
    obtain ⟨i, j, _, _, hθ_eq, hα_lo, hα_hi⟩ := hθ_unpack m
    set α₀ : ℝ := αCross i j
    have hsc0 : N * θ_cr m / (2 * Real.pi) = (i.val : ℝ) + α₀ := by
      rw [hθ_eq]
      field_simp [hN_ne, h2pi_ne]
    have hicr_eq : i_cr m = i := by
      apply Fin.ext
      dsimp [i_cr]
      have hfl : Int.floor (N * θ_cr m / (2 * Real.pi)) = (i.val : ℤ) := by
        rw [hsc0, Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl, Int.toNat_natCast]
    have hNξ_bd : |N * ξ / (2 * Real.pi)| ≤ ε_sm / 2 := by
      have hξ_abs : |ξ| ≤ Real.pi * ε_sm / N := le_trans (abs_le.mpr ⟨hξ_lo, hξ_hi⟩) hη_le_eps
      have hpos : 0 ≤ N / (2 * Real.pi) := le_of_lt (div_pos hN_pos h2pi_pos)
      have h1 : |N * ξ / (2 * Real.pi)| = (N / (2 * Real.pi)) * |ξ| := by
        have : N * ξ / (2 * Real.pi) = (N / (2 * Real.pi)) * ξ := by ring
        rw [this, abs_mul, abs_of_nonneg hpos]
      rw [h1]
      calc (N / (2 * Real.pi)) * |ξ|
          ≤ (N / (2 * Real.pi)) * (Real.pi * ε_sm / N) :=
            mul_le_mul_of_nonneg_left hξ_abs hpos
        _ = ε_sm / 2 := by field_simp [hN_ne, ne_of_gt Real.pi_pos]
    rcases abs_le.mp hNξ_bd with ⟨hd_lo, hd_hi⟩
    have hsc_ξ : N * (θ_cr m + ξ) / (2 * Real.pi) =
        (i.val : ℝ) + α₀ + N * ξ / (2 * Real.pi) := by
      have hadd : N * (θ_cr m + ξ) / (2 * Real.pi) =
          N * θ_cr m / (2 * Real.pi) + N * ξ / (2 * Real.pi) := by ring
      rw [hadd, hsc0]
    have hγ0_eq := hAffEdge i (θ_cr m) (by linarith) (by linarith)
    have hγξ_eq := hAffEdge i (θ_cr m + ξ) (by linarith) (by linarith)
    dsimp only at hγ0_eq hγξ_eq
    change projXY (smoothCornerRound W ε_sm (θ_cr m + ξ)) =
      ((projXY (smoothCornerRound W ε_sm (θ_cr m))).1 + ξ * (v_cr m).1,
       (projXY (smoothCornerRound W ε_sm (θ_cr m))).2 + ξ * (v_cr m).2)
    rw [hγ0_eq, hγξ_eq, hproj_aff, hproj_aff]
    dsimp [v_cr]
    rw [hicr_eq]
    ext
    · dsimp [P, P_next, d2D]
      rw [hsc0, hsc_ξ]
      ring
    · dsimp [P, P_next, d2D]
      rw [hsc0, hsc_ξ]
      ring
  · intro s hs t ht hst hxy
    obtain ⟨i, j, α, β, hij, hij_n, hji_n, hα_lo, hα_hi, hβ_lo, hβ_hi, hs_eq, ht_eq, hseg_eq⟩ :=
      hDouble s hs t ht hst hxy
    have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hβ_icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hne_ij : (E2D i ∩ E2D j).Nonempty := by
      refine ⟨(1 - α) • P i + α • P_next i, ?_, ?_⟩
      · dsimp [E2D]; rw [segment_eq_image]; exact ⟨α, hα_icc, rfl⟩
      · dsimp [E2D]; rw [segment_eq_image]; exact ⟨β, hβ_icc, hseg_eq.symm⟩
    have hne_ji : (E2D j ∩ E2D i).Nonempty := by
      rcases hne_ij with ⟨q, h1, h2⟩
      exact ⟨q, h2, h1⟩
    obtain ⟨_, _, _, hα_cr⟩ := hCramer i j hij hij_n hji_n α hα_icc β hβ_icc hseg_eq
    obtain ⟨_, _, _, hβ_cr⟩ := hCramer j i hij.symm hji_n hij_n β hβ_icc α hα_icc hseg_eq.symm
    have hα_cr' : α = αCross i j := hα_cr
    have hβ_cr' : β = αCross j i := hβ_cr
    have hs_mem : s ∈ L_cr := by
      dsimp [L_cr]
      rw [List.mem_dedup, List.mem_map]
      refine ⟨(i, j), ?_, ?_⟩
      · dsimp [rawPairs]
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨hAllPairs_mem i j, ⟨hij, hij_n, hji_n⟩, hne_ij⟩
      · dsimp [paramOf, N]
        rw [← hα_cr', ← hs_eq]
    have ht_mem : t ∈ L_cr := by
      dsimp [L_cr]
      rw [List.mem_dedup, List.mem_map]
      refine ⟨(j, i), ?_, ?_⟩
      · dsimp [rawPairs]
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨hAllPairs_mem j i, ⟨hij.symm, hji_n, hij_n⟩, hne_ji⟩
      · dsimp [paramOf, N]
        rw [← hβ_cr', ← ht_eq]
    obtain ⟨ia, hia_lt, hsa⟩ := List.mem_iff_getElem.mp hs_mem
    obtain ⟨ib, hib_lt, htb⟩ := List.mem_iff_getElem.mp ht_mem
    let a : Fin M := ⟨ia, hia_lt⟩
    let b : Fin M := ⟨ib, hib_lt⟩
    have hab_ne : a ≠ b := by
      intro heq
      apply hst
      calc s = θ_cr a := hsa.symm
        _ = θ_cr b := by rw [heq]
        _ = t := htb
    exact ⟨a, b, hab_ne, hsa.symm, htb.symm⟩
  · intro a b hab hxy
    have hθ_ne : θ_cr a ≠ θ_cr b := hθ_inj a b hab
    have ha_ico : θ_cr a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [(hθ_bounds a).1], by linarith [(hθ_bounds a).2]⟩
    have hb_ico : θ_cr b ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [(hθ_bounds b).1], by linarith [(hθ_bounds b).2]⟩
    have h3d_ne : γ_sm (θ_cr a) ≠ γ_sm (θ_cr b) := hInj_γ.ne ha_ico hb_ico hθ_ne
    have hz_ne : γ_sm (θ_cr a) 2 ≠ γ_sm (θ_cr b) 2 := by
      intro hz_eq
      apply h3d_ne
      ext k
      fin_cases k
      · exact congrArg Prod.fst hxy
      · exact congrArg Prod.snd hxy
      · exact hz_eq
    obtain ⟨i', j', α', β', hij', hij'_n, hji'_n,
        hα'_lo, hα'_hi, hβ'_lo, hβ'_hi, ha_eq, hb_eq, hseg'_eq⟩ :=
      hDouble (θ_cr a) ha_ico (θ_cr b) hb_ico hθ_ne hxy
    have hicr_a : i_cr a = i' := by
      apply Fin.ext
      dsimp [i_cr]
      have hsc : N * θ_cr a / (2 * Real.pi) = (i'.val : ℝ) + α' := by
        rw [ha_eq]
        change N * (2 * Real.pi / N * ((i'.val : ℝ) + α')) / (2 * Real.pi) = (i'.val : ℝ) + α'
        field_simp [hN_ne, h2pi_ne]
      have hfl : Int.floor (N * θ_cr a / (2 * Real.pi)) = (i'.val : ℤ) := by
        rw [hsc, Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl, Int.toNat_natCast]
    have hicr_b : i_cr b = j' := by
      apply Fin.ext
      dsimp [i_cr]
      have hsc : N * θ_cr b / (2 * Real.pi) = (j'.val : ℝ) + β' := by
        rw [hb_eq]
        change N * (2 * Real.pi / N * ((j'.val : ℝ) + β')) / (2 * Real.pi) = (j'.val : ℝ) + β'
        field_simp [hN_ne, h2pi_ne]
      have hfl : Int.floor (N * θ_cr b / (2 * Real.pi)) = (j'.val : ℤ) := by
        rw [hsc, Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl, Int.toNat_natCast]
    obtain ⟨hD'_ne, _, _, _⟩ :=
      hCramer i' j' hij' hij'_n hji'_n α' ⟨by linarith, by linarith⟩
        β' ⟨by linarith, by linarith⟩ hseg'_eq
    refine ⟨hz_ne, ?_⟩
    dsimp [v_cr]
    rw [hicr_a, hicr_b]
    have hdet_eq :
        ((N / (2 * Real.pi)) * (d2D i').1) * ((N / (2 * Real.pi)) * (d2D j').2) -
        ((N / (2 * Real.pi)) * (d2D i').2) * ((N / (2 * Real.pi)) * (d2D j').1) =
        (N / (2 * Real.pi)) ^ 2 * ((d2D i').1 * (d2D j').2 - (d2D i').2 * (d2D j').1) := by
      ring
    rw [hdet_eq]
    exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero hN_ne h2pi_ne)) hD'_ne


theorem rbg_bb_flat_bump_lowering_integrality : RBGGaussHomotopyInv →
    (∀ (vo vu : ℝ × ℝ) (δ : ℝ),
      vo.1 * vu.2 - vo.2 * vu.1 ≠ 0 →
      0 < δ →
      let D := vo.1 * vu.2 - vo.2 * vu.1
      let sgn : ℤ := if 0 < D then 1 else -1
      Filter.Tendsto
        (fun h : ℝ =>
          (1 / (2 * Real.pi)) *
            intervalIntegral
              (fun ξ =>
                intervalIntegral
                  (fun ζ =>
                    (D * h) /
                      ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
                  (-δ) δ MeasureTheory.volume)
              (-δ) δ MeasureTheory.volume)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sgn : ℝ))) →
    ∀ (γ_sm : ℝ → R3) (M : ℕ) (θ_cr : Fin M → ℝ) (v_cr : Fin M → ℝ × ℝ) (η : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ_sm →
      (∀ θ : ℝ, γ_sm (θ + 2 * Real.pi) = γ_sm θ) →
      0 < η →
      η < Real.pi / 2 →
      (∀ m : Fin M, 2 * η < θ_cr m ∧ θ_cr m < 2 * Real.pi - 2 * η) →
      (∀ a b : Fin M, a ≠ b → 4 * η ≤ |θ_cr a - θ_cr b|) →
      (∀ m : Fin M, ∀ ξ ∈ Set.Icc (-η) η,
        projXY (γ_sm (θ_cr m + ξ)) =
          ((projXY (γ_sm (θ_cr m))).1 + ξ * (v_cr m).1,
           (projXY (γ_sm (θ_cr m))).2 + ξ * (v_cr m).2)) →
      (∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        s ≠ t → projXY (γ_sm s) = projXY (γ_sm t) →
        ∃ a b : Fin M, a ≠ b ∧ s = θ_cr a ∧ t = θ_cr b) →
      (∀ a b : Fin M, a ≠ b →
        projXY (γ_sm (θ_cr a)) = projXY (γ_sm (θ_cr b)) →
        γ_sm (θ_cr a) 2 ≠ γ_sm (θ_cr b) 2 ∧
        (v_cr a).1 * (v_cr b).2 - (v_cr a).2 * (v_cr b).1 ≠ 0) →
      ∃ ρ_int : ℝ, 0 < ρ_int ∧
        ∀ ρ_v ∈ Set.Ioc (0 : ℝ) ρ_int,
          ∃ w₀ : ℤ,
            gaussLinking γ_sm (fun θ => γ_sm θ + BraidClosure.mkR3 0 0 ρ_v) = (w₀ : ℝ) :=
by
  intro hGauss hJump
  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hmkR3_0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmkR3_1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmkR3_2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hmkR3_self : ∀ p : R3, BraidClosure.mkR3 (p 0) (p 1) (p 2) = p := by
    intro p; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  have hmkR3_basis : ∀ x y z : ℝ, BraidClosure.mkR3 x y z = x • e₀ + y • e₁ + z • e₂ := by
    intro x y z; ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
  have hmkR3_sm : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {fx fy fz : X → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) fx → ContDiff ℝ (⊤ : ℕ∞) fy → ContDiff ℝ (⊤ : ℕ∞) fz →
      ContDiff ℝ (⊤ : ℕ∞) (fun p => BraidClosure.mkR3 (fx p) (fy p) (fz p)) := by
    intro X _ _ fx fy fz hx hy hz
    have hfn : (fun p => BraidClosure.mkR3 (fx p) (fy p) (fz p)) =
        fun p => fx p • e₀ + fy p • e₁ + fz p • e₂ :=
      funext fun p => hmkR3_basis (fx p) (fy p) (fz p)
    rw [hfn]
    exact ((hx.smul contDiff_const).add (hy.smul contDiff_const)).add (hz.smul contDiff_const)

  
  have hs1 : ∀ (M : ℕ) (θ_cr : Fin M → ℝ) (η : ℝ),
      0 < η → η < Real.pi / 2 →
      (∀ m : Fin M, 2 * η < θ_cr m ∧ θ_cr m < 2 * Real.pi - 2 * η) →
      (∀ a b : Fin M, a ≠ b → 4 * η ≤ |θ_cr a - θ_cr b|) →
      ∃ ψ : Fin M → ℝ → ℝ,
        (∀ m : Fin M, ContDiff ℝ (⊤ : ℕ∞) (ψ m)) ∧
        (∀ m : Fin M, ∀ θ : ℝ, ψ m (θ + 2 * Real.pi) = ψ m θ) ∧
        (∀ m : Fin M, ∀ θ : ℝ, 0 ≤ ψ m θ ∧ ψ m θ ≤ 1) ∧
        (∀ m : Fin M, ∀ ξ ∈ Set.Icc (-(3 / 4) * η) ((3 / 4) * η), ψ m (θ_cr m + ξ) = 1) ∧
        (∀ a b : Fin M, a ≠ b → ∀ ξ ∈ Set.Icc (-η) η, ψ b (θ_cr a + ξ) = 0) := by
    intro M θ_cr η hη_pos hη_lt hθ_bd hθ_sep
    have hΔ_pos : 0 < Real.cos ((3 / 4) * η) - Real.cos η := by
      have hlt : Real.cos η < Real.cos ((3 / 4) * η) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
      linarith
    let Δ_cos : ℝ := Real.cos ((3 / 4) * η) - Real.cos η
    let ψ : Fin M → ℝ → ℝ := fun m θ =>
      1 - Real.smoothTransition ((Real.cos ((3 / 4) * η) - Real.cos (θ - θ_cr m)) / Δ_cos)
    have hψ_far : ∀ m : Fin M, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        η ≤ |θ - θ_cr m| → ψ m θ = 0 := by
      intro m θ ⟨hθ_lo, hθ_hi⟩ h_abs_ge
      have hm_bd := hθ_bd m
      let u : ℝ := |θ - θ_cr m|
      have hu_hi : u ≤ 2 * Real.pi - η := by
        dsimp [u]
        exact abs_le.mpr ⟨by linarith [hm_bd.2], by linarith [hm_bd.1]⟩
      have hcos_le : Real.cos u ≤ Real.cos η := by
        rcases le_total u Real.pi with hu_pi | hu_pi
        · exact Real.antitoneOn_cos
            ⟨le_of_lt hη_pos, by linarith [Real.pi_pos]⟩
            ⟨abs_nonneg _, hu_pi⟩
            h_abs_ge
        · have hu'_ge : η ≤ 2 * Real.pi - u := by linarith
          have hu'_le : 2 * Real.pi - u ≤ Real.pi := by linarith
          have h1 : Real.cos (2 * Real.pi - u) ≤ Real.cos η :=
            Real.antitoneOn_cos
              ⟨le_of_lt hη_pos, by linarith [Real.pi_pos]⟩
              ⟨by linarith, hu'_le⟩
              hu'_ge
          rwa [Real.cos_two_pi_sub u] at h1
      have hcos_eq : Real.cos (θ - θ_cr m) = Real.cos u := (Real.cos_abs (θ - θ_cr m)).symm
      have harg_ge : 1 ≤ (Real.cos ((3 / 4) * η) - Real.cos (θ - θ_cr m)) / Δ_cos := by
        rw [le_div_iff₀ hΔ_pos, hcos_eq]
        linarith
      dsimp [ψ]
      rw [Real.smoothTransition.one_of_one_le harg_ge, sub_self]
    refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      dsimp [ψ]
      exact contDiff_const.sub
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))).div_const
            Δ_cos))
    · intro m θ
      dsimp [ψ]
      have hsub : θ + 2 * Real.pi - θ_cr m = (θ - θ_cr m) + 2 * Real.pi := by ring
      rw [hsub, Real.cos_add_two_pi]
    · intro m θ
      dsimp [ψ]
      have h0 := Real.smoothTransition.nonneg
        ((Real.cos ((3 / 4) * η) - Real.cos (θ - θ_cr m)) / Δ_cos)
      have h1 := Real.smoothTransition.le_one
        ((Real.cos ((3 / 4) * η) - Real.cos (θ - θ_cr m)) / Δ_cos)
      exact ⟨by linarith, by linarith⟩
    · intro m ξ ⟨hξ_lo, hξ_hi⟩
      have hsub : θ_cr m + ξ - θ_cr m = ξ := by ring
      have habs : |ξ| ≤ (3 / 4) * η := abs_le.mpr ⟨by linarith, hξ_hi⟩
      have hcos_ge : Real.cos ((3 / 4) * η) ≤ Real.cos ξ := by
        have h1 : Real.cos ((3 / 4) * η) ≤ Real.cos |ξ| :=
          Real.antitoneOn_cos
            ⟨abs_nonneg ξ, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith [Real.pi_pos]⟩
            habs
        rwa [Real.cos_abs] at h1
      have harg_le : (Real.cos ((3 / 4) * η) - Real.cos ξ) / Δ_cos ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hΔ_pos)
      dsimp [ψ]
      rw [hsub, Real.smoothTransition.zero_of_nonpos harg_le, sub_zero]
    · intro a b hab ξ ⟨hξ_lo, hξ_hi⟩
      have ha_bd := hθ_bd a
      have hθ_mem : θ_cr a + ξ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [ha_bd.1], by linarith [ha_bd.2]⟩
      have hsep := hθ_sep a b hab
      have hξ_abs : |-ξ| ≤ η := by
        rw [abs_neg]
        exact abs_le.mpr ⟨hξ_lo, hξ_hi⟩
      have htri : |θ_cr a - θ_cr b| ≤ |(θ_cr a + ξ) - θ_cr b| + |-ξ| := by
        have heq : θ_cr a - θ_cr b = ((θ_cr a + ξ) - θ_cr b) + (-ξ) := by ring
        rw [heq]
        exact abs_add_le _ _
      exact hψ_far b (θ_cr a + ξ) hθ_mem (by linarith)

  
  have hs2_flat : ∀ (γ_sm : ℝ → R3) (M : ℕ) (θ_cr : Fin M → ℝ) (Z₁ : ℝ → ℝ) (C_z ρ_v : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ_sm →
      (∀ θ : ℝ, γ_sm (θ + 2 * Real.pi) = γ_sm θ) →
      (∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        s ≠ t → projXY (γ_sm s) = projXY (γ_sm t) →
        ∃ a b : Fin M, a ≠ b ∧ s = θ_cr a ∧ t = θ_cr b) →
      ContDiff ℝ (⊤ : ℕ∞) Z₁ →
      (∀ θ : ℝ, Z₁ (θ + 2 * Real.pi) = Z₁ θ) →
      0 < ρ_v →
      (∀ m : Fin M, Z₁ (θ_cr m) = γ_sm (θ_cr m) 2 + C_z) →
      (∀ a b : Fin M, a ≠ b → projXY (γ_sm (θ_cr a)) = projXY (γ_sm (θ_cr b)) →
        γ_sm (θ_cr a) 2 - γ_sm (θ_cr b) 2 ≠ ρ_v) →
      gaussLinking γ_sm (fun θ => γ_sm θ + BraidClosure.mkR3 0 0 ρ_v) =
        gaussLinking
          (fun θ => BraidClosure.mkR3 (γ_sm θ 0) (γ_sm θ 1) (Z₁ θ))
          (fun θ => BraidClosure.mkR3 (γ_sm θ 0) (γ_sm θ 1) (Z₁ θ + ρ_v)) := by
    intro γ_sm M θ_cr Z₁ C_z ρ_v hγ_sm hγ_per hExhaust hZ₁_sm hZ₁_per hρ_pos hZ₁_cr hZGap
    have hx_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γ_sm p.2 0) :=
      ((inscribedProjR3 0).contDiff.comp hγ_sm).comp contDiff_snd
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γ_sm p.2 1) :=
      ((inscribedProjR3 1).contDiff.comp hγ_sm).comp contDiff_snd
    have hz0_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γ_sm p.2 2) :=
      ((inscribedProjR3 2).contDiff.comp hγ_sm).comp contDiff_snd
    let Z_flat : ℝ × ℝ → ℝ := fun p => (1 - p.1) * (γ_sm p.2 2) + p.1 * Z₁ p.2
    have hZf_sm : ContDiff ℝ (⊤ : ℕ∞) Z_flat :=
      ((contDiff_const.sub contDiff_fst).mul hz0_sm).add
        (contDiff_fst.mul (hZ₁_sm.comp contDiff_snd))
    let Γ₁ : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 (γ_sm p.2 0) (γ_sm p.2 1) (Z_flat p)
    let Γ₂ : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 (γ_sm p.2 0) (γ_sm p.2 1) (Z_flat p + ρ_v)
    have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁ := hmkR3_sm hx_sm hy_sm hZf_sm
    have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂ := hmkR3_sm hx_sm hy_sm (hZf_sm.add contDiff_const)
    have hΓ₁_per : ∀ u s : ℝ, Γ₁ (u, s + 2 * Real.pi) = Γ₁ (u, s) := by
      intro u s; dsimp [Γ₁, Z_flat]; rw [hγ_per s, hZ₁_per s]
    have hΓ₂_per : ∀ u t : ℝ, Γ₂ (u, t + 2 * Real.pi) = Γ₂ (u, t) := by
      intro u t; dsimp [Γ₂, Z_flat]; rw [hγ_per t, hZ₁_per t]
    have hDisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) := by
      intro u _ s t hEq
      have hp1 : Function.Periodic (fun s' => Γ₁ (u, s')) (2 * Real.pi) := fun s' => hΓ₁_per u s'
      have hp2 : Function.Periodic (fun t' => Γ₂ (u, t')) (2 * Real.pi) := fun t' => hΓ₂_per u t'
      obtain ⟨s₀, hs₀, heq1⟩ := hp1.exists_mem_Ico₀ Real.two_pi_pos s
      obtain ⟨t₀, ht₀, heq2⟩ := hp2.exists_mem_Ico₀ Real.two_pi_pos t
      have hEq₀ : Γ₁ (u, s₀) = Γ₂ (u, t₀) := heq1.symm.trans (hEq.trans heq2)
      have hx₀ : γ_sm s₀ 0 = γ_sm t₀ 0 := by
        have h := congrArg (fun p : R3 => p 0) hEq₀
        simpa [Γ₁, Γ₂, hmkR3_0] using h
      have hy₀ : γ_sm s₀ 1 = γ_sm t₀ 1 := by
        have h := congrArg (fun p : R3 => p 1) hEq₀
        simpa [Γ₁, Γ₂, hmkR3_1] using h
      have hz₀ : Z_flat (u, s₀) = Z_flat (u, t₀) + ρ_v := by
        have h := congrArg (fun p : R3 => p 2) hEq₀
        simpa [Γ₁, Γ₂, hmkR3_2] using h
      by_cases hst : s₀ = t₀
      · subst hst
        linarith
      · have hxy : projXY (γ_sm s₀) = projXY (γ_sm t₀) := Prod.ext hx₀ hy₀
        obtain ⟨a, b, hab, rfl, rfl⟩ := hExhaust s₀ hs₀ t₀ ht₀ hst hxy
        have hza : Z_flat (u, θ_cr a) = γ_sm (θ_cr a) 2 + u * C_z := by
          dsimp [Z_flat]; rw [hZ₁_cr a]; ring
        have hzb : Z_flat (u, θ_cr b) = γ_sm (θ_cr b) 2 + u * C_z := by
          dsimp [Z_flat]; rw [hZ₁_cr b]; ring
        have hdiff : γ_sm (θ_cr a) 2 - γ_sm (θ_cr b) 2 = ρ_v := by linarith
        exact hZGap a b hab hxy hdiff
    have hHom := hGauss Γ₁ Γ₂ hΓ₁_sm hΓ₁_per hΓ₂_sm hΓ₂_per hDisj
    have hΓ₁_0 : (fun θ => Γ₁ (0, θ)) = γ_sm := by
      funext θ; dsimp [Γ₁, Z_flat]; simp [hmkR3_self]
    have hΓ₂_0 : (fun θ => Γ₂ (0, θ)) = fun θ => γ_sm θ + BraidClosure.mkR3 0 0 ρ_v := by
      funext θ; dsimp [Γ₂, Z_flat]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hΓ₁_1 : (fun θ => Γ₁ (1, θ)) =
        fun θ => BraidClosure.mkR3 (γ_sm θ 0) (γ_sm θ 1) (Z₁ θ) := by
      funext θ; dsimp [Γ₁, Z_flat]; simp
    have hΓ₂_1 : (fun θ => Γ₂ (1, θ)) =
        fun θ => BraidClosure.mkR3 (γ_sm θ 0) (γ_sm θ 1) (Z₁ θ + ρ_v) := by
      funext θ; dsimp [Γ₂, Z_flat]; simp
    rw [hΓ₁_1, hΓ₂_1, hΓ₁_0, hΓ₂_0] at hHom
    exact hHom.symm

  
  have hs2_zero : ∀ (γ₁ γ₂ : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ θ : ℝ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ θ : ℝ, γ₂ (θ + 2 * Real.pi) = γ₂ θ) →
      (∀ θ : ℝ, γ₁ θ 2 = 0) →
      (∀ θ : ℝ, 0 < γ₂ θ 2) →
      gaussLinking γ₁ γ₂ = 0 := by
    intro γ₁ γ₂ hγ₁_sm hγ₁_per hγ₂_sm hγ₂_per hγ₁_z hγ₂_z
    let Γ₁ : ℝ × ℝ → R3 := fun p => (1 - p.1) • γ₁ p.2
    let Γ₂ : ℝ × ℝ → R3 := fun p => γ₂ p.2
    have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁ :=
      (contDiff_const.sub contDiff_fst).smul (hγ₁_sm.comp contDiff_snd)
    have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂ := hγ₂_sm.comp contDiff_snd
    have hΓ₁_per : ∀ u s : ℝ, Γ₁ (u, s + 2 * Real.pi) = Γ₁ (u, s) := by
      intro u s; dsimp [Γ₁]; rw [hγ₁_per s]
    have hΓ₂_per : ∀ u t : ℝ, Γ₂ (u, t + 2 * Real.pi) = Γ₂ (u, t) := fun _ t => hγ₂_per t
    have hDisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁ (u, s) ≠ Γ₂ (u, t) := by
      intro u _ s t hEq
      have hz : ((1 - u) • γ₁ s) 2 = γ₂ t 2 := congrArg (fun p : R3 => p 2) hEq
      simp only [PiLp.smul_apply, smul_eq_mul, hγ₁_z s, mul_zero] at hz
      linarith [hγ₂_z t]
    have hHom := hGauss Γ₁ Γ₂ hΓ₁_sm hΓ₁_per hΓ₂_sm hΓ₂_per hDisj
    have h0 : (fun s => Γ₁ (0, s)) = γ₁ := by funext s; dsimp [Γ₁]; simp
    have h1 : (fun s => Γ₁ (1, s)) = fun _ => (0 : R3) := by funext s; dsimp [Γ₁]; simp
    rw [h0, h1] at hHom
    rw [← hHom]
    unfold gaussLinking
    have hderiv0 : ∀ s : ℝ, deriv (fun _ : ℝ => (0 : R3)) s = 0 :=
      fun s => deriv_const s (0 : R3)
    have hdet0 : ∀ v w : R3, det3Vec 0 v w = 0 := by
      intro v w; simp [det3Vec]
    simp only [hderiv0, hdet0, zero_div, intervalIntegral.integral_zero, mul_zero]

  
  have hs3 : ∀ (γ₁ : ℝ × ℝ → R3) (γ₂ : ℝ → R3)
      (a_lo a_hi c_star H θ_o θ_u δ r_aff z_star : ℝ) (p_xy vo vu : ℝ × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      (∀ c s : ℝ, γ₁ (c, s + 2 * Real.pi) = γ₁ (c, s)) →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ t : ℝ, γ₂ (t + 2 * Real.pi) = γ₂ t) →
      a_lo < c_star → c_star < a_hi → 0 < H → 0 < δ → δ < r_aff →
      δ < θ_o → θ_o < 2 * Real.pi - δ → δ < θ_u → θ_u < 2 * Real.pi - δ →
      vo.1 * vu.2 - vo.2 * vu.1 ≠ 0 →
      (∀ c ∈ Set.Icc a_lo a_hi, ∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        γ₁ (c, s) = γ₂ t → c = c_star ∧ s = θ_o ∧ t = θ_u) →
      (∀ c : ℝ, ∀ ξ ∈ Set.Ioo (-r_aff) r_aff,
        γ₁ (c, θ_o + ξ) =
          BraidClosure.mkR3 (p_xy.1 + ξ * vo.1) (p_xy.2 + ξ * vo.2) (z_star + (c - c_star) * H)) →
      (∀ ζ ∈ Set.Ioo (-r_aff) r_aff,
        γ₂ (θ_u + ζ) =
          BraidClosure.mkR3 (p_xy.1 + ζ * vu.1) (p_xy.2 + ζ * vu.2) z_star) →
      let sgn : ℤ := if 0 < vo.1 * vu.2 - vo.2 * vu.1 then 1 else -1
      gaussLinking (fun s => γ₁ (a_hi, s)) γ₂ - gaussLinking (fun s => γ₁ (a_lo, s)) γ₂ =
        (sgn : ℝ) := by
    intro γ₁ γ₂ a_lo a_hi c_star H θ_o θ_u δ r_aff z_star p_xy vo vu
      hγ₁ hγ₁_per hγ₂ hγ₂_per ha_lo ha_hi hH hδ hδ_r
      hθo_lo hθo_hi hθu_lo hθu_hi hD hUnique hAff₁ hAff₂
    dsimp only
    let D : ℝ := vo.1 * vu.2 - vo.2 * vu.1
    let sgn : ℤ := if 0 < D then 1 else -1
    let L : ℝ → ℝ := fun c => gaussLinking (fun s => γ₁ (c, s)) γ₂
    have hH_ne : H ≠ 0 := ne_of_gt hH
    
    have hDisj_c : ∀ {c : ℝ}, c ∈ Set.Icc a_lo a_hi → c ≠ c_star →
        ∀ s t : ℝ, γ₁ (c, s) ≠ γ₂ t := by
      intro c hc hc_ne s t hEq
      have hp1 : Function.Periodic (fun s' => γ₁ (c, s')) (2 * Real.pi) := fun s' => hγ₁_per c s'
      have hp2 : Function.Periodic γ₂ (2 * Real.pi) := hγ₂_per
      obtain ⟨s₀, hs₀, heq1⟩ := hp1.exists_mem_Ico₀ Real.two_pi_pos s
      obtain ⟨t₀, ht₀, heq2⟩ := hp2.exists_mem_Ico₀ Real.two_pi_pos t
      have hEq₀ : γ₁ (c, s₀) = γ₂ t₀ := heq1.symm.trans (hEq.trans heq2)
      exact hc_ne (hUnique c hc s₀ hs₀ t₀ ht₀ hEq₀).1
    let h₀ : ℝ := H * min (c_star - a_lo) (a_hi - c_star)
    have hh₀_pos : 0 < h₀ :=
      mul_pos hH (lt_min (sub_pos.mpr ha_lo) (sub_pos.mpr ha_hi))
    let c_p : ℝ → ℝ := fun h => c_star + h / H
    let c_m : ℝ → ℝ := fun h => c_star - h / H
    have hcp_bounds : ∀ {h : ℝ}, h ∈ Set.Ioo (0 : ℝ) h₀ →
        c_star < c_p h ∧ c_p h < a_hi ∧ c_p h ∈ Set.Icc a_lo a_hi := by
      intro h ⟨hh_pos, hh_lt⟩
      have hdiv_pos : 0 < h / H := div_pos hh_pos hH
      have hlt_min : h < H * (a_hi - c_star) :=
        lt_of_lt_of_le hh_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hH))
      have hdiv_lt : h / H < a_hi - c_star := by
        rw [div_lt_iff₀ hH]
        linarith
      dsimp [c_p]
      exact ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩⟩
    have hcm_bounds : ∀ {h : ℝ}, h ∈ Set.Ioo (0 : ℝ) h₀ →
        a_lo < c_m h ∧ c_m h < c_star ∧ c_m h ∈ Set.Icc a_lo a_hi := by
      intro h ⟨hh_pos, hh_lt⟩
      have hdiv_pos : 0 < h / H := div_pos hh_pos hH
      have hlt_min : h < H * (c_star - a_lo) :=
        lt_of_lt_of_le hh_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hH))
      have hdiv_lt : h / H < c_star - a_lo := by
        rw [div_lt_iff₀ hH]
        linarith
      dsimp [c_m]
      exact ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩⟩
    have hL_step : ∀ {c₁ c₂ : ℝ},
        a_lo ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ a_hi →
        (c₂ < c_star ∨ c_star < c₁) →
        L c₂ = L c₁ := by
      intro c₁ c₂ hc₁ hc₁₂ hc₂ hside
      let Γ₁_s : ℝ × ℝ → R3 := fun p => γ₁ ((1 - p.1) * c₁ + p.1 * c₂, p.2)
      let Γ₂_s : ℝ × ℝ → R3 := fun p => γ₂ p.2
      have hΓ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁_s :=
        hγ₁.comp
          ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
      have hΓ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂_s := hγ₂.comp contDiff_snd
      have hΓ₁_p : ∀ u s : ℝ, Γ₁_s (u, s + 2 * Real.pi) = Γ₁_s (u, s) :=
        fun u s => hγ₁_per _ s
      have hΓ₂_p : ∀ u t : ℝ, Γ₂_s (u, t + 2 * Real.pi) = Γ₂_s (u, t) :=
        fun _ t => hγ₂_per t
      have hDisj_s : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁_s (u, s) ≠ Γ₂_s (u, t) := by
        intro u ⟨hu0, hu1⟩ s t
        let cu : ℝ := (1 - u) * c₁ + u * c₂
        have hcu_lo : c₁ ≤ cu := by dsimp [cu]; nlinarith
        have hcu_hi : cu ≤ c₂ := by dsimp [cu]; nlinarith
        have hcu_mem : cu ∈ Set.Icc a_lo a_hi := ⟨le_trans hc₁ hcu_lo, le_trans hcu_hi hc₂⟩
        have hcu_ne : cu ≠ c_star := by
          rcases hside with hlt | hgt <;> linarith
        exact hDisj_c hcu_mem hcu_ne s t
      have hHom := hGauss Γ₁_s Γ₂_s hΓ₁_sm hΓ₁_p hΓ₂_sm hΓ₂_p hDisj_s
      have h_at0 : (fun s => Γ₁_s (0, s)) = fun s => γ₁ (c₁, s) := by
        funext s; dsimp [Γ₁_s]; ring_nf
      have h_at1 : (fun s => Γ₁_s (1, s)) = fun s => γ₁ (c₂, s) := by
        funext s; dsimp [Γ₁_s]; ring_nf
      dsimp [L]
      rw [← h_at1, ← h_at0]
      exact hHom
    have hL_eq_diff : ∀ {h : ℝ}, h ∈ Set.Ioo (0 : ℝ) h₀ →
        L a_hi - L a_lo = L (c_p h) - L (c_m h) := by
      intro h hh
      obtain ⟨hcp_gt, hcp_lt, _⟩ := hcp_bounds hh
      obtain ⟨hcm_gt, hcm_lt, _⟩ := hcm_bounds hh
      have h1 : L (c_m h) = L a_lo :=
        hL_step le_rfl (le_of_lt hcm_gt) (by linarith) (Or.inl hcm_lt)
      have h2 : L a_hi = L (c_p h) :=
        hL_step (by linarith) (le_of_lt hcp_lt) le_rfl (Or.inr hcp_gt)
      rw [h1, h2]

    
    have hUnique_closed : ∀ c ∈ Set.Icc a_lo a_hi,
        ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        γ₁ (c, s) = γ₂ t → s = θ_o ∧ t = θ_u := by
      intro c hc s ⟨hs0, hs2pi⟩ t ⟨ht0, ht2pi⟩ hEq
      let s₀ : ℝ := if s = 2 * Real.pi then 0 else s
      let t₀ : ℝ := if t = 2 * Real.pi then 0 else t
      have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        dsimp [s₀]
        split_ifs with hs_eq
        · exact ⟨le_rfl, Real.two_pi_pos⟩
        · exact ⟨hs0, lt_of_le_of_ne hs2pi hs_eq⟩
      have ht₀_mem : t₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        dsimp [t₀]
        split_ifs with ht_eq
        · exact ⟨le_rfl, Real.two_pi_pos⟩
        · exact ⟨ht0, lt_of_le_of_ne ht2pi ht_eq⟩
      have hs₀_eq : γ₁ (c, s₀) = γ₁ (c, s) := by
        dsimp [s₀]
        split_ifs with hs_eq
        · rw [hs_eq]
          have := hγ₁_per c 0
          rw [zero_add] at this
          exact this.symm
        · rfl
      have ht₀_eq : γ₂ t₀ = γ₂ t := by
        dsimp [t₀]
        split_ifs with ht_eq
        · rw [ht_eq]
          have := hγ₂_per 0
          rw [zero_add] at this
          exact this.symm
        · rfl
      have hEq₀ : γ₁ (c, s₀) = γ₂ t₀ := by rw [hs₀_eq, hEq, ← ht₀_eq]
      obtain ⟨_, hso, htu⟩ := hUnique c hc s₀ hs₀_mem t₀ ht₀_mem hEq₀
      have hs_not_2pi : s ≠ 2 * Real.pi := by
        intro hs_eq
        simp only [s₀, hs_eq, ↓reduceIte] at hso
        linarith
      have ht_not_2pi : t ≠ 2 * Real.pi := by
        intro ht_eq
        simp only [t₀, ht_eq, ↓reduceIte] at htu
        linarith
      simp only [s₀, hs_not_2pi, ↓reduceIte] at hso
      simp only [t₀, ht_not_2pi, ↓reduceIte] at htu
      exact ⟨hso, htu⟩

    have hd₁_eq : ∀ c s : ℝ, deriv (fun s' => γ₁ (c, s')) s = fderiv ℝ γ₁ (c, s) (0, 1) := by
      intro c s
      have h1 : DifferentiableAt ℝ γ₁ (c, s) := (hγ₁.differentiable (by decide)).differentiableAt
      have h2 : HasDerivAt (fun s' : ℝ => (c, s')) (0, 1) s :=
        (hasDerivAt_const s c).prodMk (hasDerivAt_id s)
      exact (HasFDerivAt.comp_hasDerivAt s h1.hasFDerivAt h2).deriv
    have hd₁_cont : Continuous (fun p : ℝ × ℝ => deriv (fun s' => γ₁ (p.1, s')) p.2) := by
      have hfn : (fun p : ℝ × ℝ => deriv (fun s' => γ₁ (p.1, s')) p.2) =
          fun p : ℝ × ℝ => fderiv ℝ γ₁ p (0, 1) := funext fun p => hd₁_eq p.1 p.2
      rw [hfn]
      exact (hγ₁.continuous_fderiv_apply (by decide)).comp (continuous_id.prodMk continuous_const)
    have hd₂_cont : Continuous (deriv γ₂) := hγ₂.continuous_deriv (by decide)
    have hdet3_cont : ∀ {Y : Type} [TopologicalSpace Y] {fu fv fw : Y → R3},
        Continuous fu → Continuous fv → Continuous fw →
        Continuous (fun y => det3Vec (fu y) (fv y) (fw y)) := by
      intro Y _ fu fv fw hu hv hw
      have hc : ∀ {g : Y → R3}, Continuous g → ∀ j : Fin 3, Continuous (fun y => g y j) :=
        fun hg j => (inscribedProjR3 j).continuous.comp hg
      unfold det3Vec
      exact (((hc hu 0).mul (((hc hv 1).mul (hc hw 2)).sub ((hc hv 2).mul (hc hw 1)))).sub
        ((hc hu 1).mul (((hc hv 0).mul (hc hw 2)).sub ((hc hv 2).mul (hc hw 0))))).add
        ((hc hu 2).mul (((hc hv 0).mul (hc hw 1)).sub ((hc hv 1).mul (hc hw 0))))

    let K : ℝ → ℝ → ℝ → ℝ := fun c s t =>
      det3Vec (deriv (fun s' => γ₁ (c, s')) s) (deriv γ₂ t) (γ₁ (c, s) - γ₂ t) /
        ‖γ₁ (c, s) - γ₂ t‖ ^ 3
    let I_rect : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun s₁ s₂ t₁ t₂ c =>
      intervalIntegral
        (fun s => intervalIntegral (fun t => K c s t) t₁ t₂ MeasureTheory.volume)
        s₁ s₂ MeasureTheory.volume

    
    let cl : ℝ → ℝ → ℝ → ℝ := fun a b x => max a (min b x)
    have hcl_cont : ∀ a b : ℝ, Continuous (cl a b) :=
      fun a b => continuous_const.max (continuous_const.min continuous_id)
    have hcl_mem : ∀ {a b : ℝ}, a ≤ b → ∀ x : ℝ, cl a b x ∈ Set.Icc a b :=
      fun hab x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hcl_id : ∀ {a b x : ℝ}, x ∈ Set.Icc a b → cl a b x = x := by
      intro a b x ⟨hax, hxb⟩
      dsimp [cl]
      rw [min_eq_right hxb, max_eq_right hax]
    have hOuter_zero : ∀ {s₁ s₂ t₁ t₂ : ℝ},
        s₁ ≤ s₂ → t₁ ≤ t₂ →
        (∀ c ∈ Set.Icc a_lo a_hi, ∀ s ∈ Set.Icc s₁ s₂, ∀ t ∈ Set.Icc t₁ t₂, γ₁ (c, s) ≠ γ₂ t) →
        Filter.Tendsto
          (fun h : ℝ => I_rect s₁ s₂ t₁ t₂ (c_p h) - I_rect s₁ s₂ t₁ t₂ (c_m h))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0) := by
      intro s₁ s₂ t₁ t₂ hs₁₂ ht₁₂ hNoHit
      have ha_le : a_lo ≤ a_hi := by linarith
      let K_cl : ℝ → ℝ → ℝ → ℝ := fun c s t =>
        K (cl a_lo a_hi c) (cl s₁ s₂ s) (cl t₁ t₂ t)
      have hK_cl_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => K_cl q.1.1 q.1.2 q.2) := by
        let fc : (ℝ × ℝ) × ℝ → ℝ := fun q => cl a_lo a_hi q.1.1
        let fs : (ℝ × ℝ) × ℝ → ℝ := fun q => cl s₁ s₂ q.1.2
        let ft : (ℝ × ℝ) × ℝ → ℝ := fun q => cl t₁ t₂ q.2
        have hfc : Continuous fc := (hcl_cont a_lo a_hi).comp (continuous_fst.comp continuous_fst)
        have hfs : Continuous fs := (hcl_cont s₁ s₂).comp (continuous_snd.comp continuous_fst)
        have hft : Continuous ft := (hcl_cont t₁ t₂).comp continuous_snd
        have hfu : Continuous (fun q : (ℝ × ℝ) × ℝ => deriv (fun s' => γ₁ (fc q, s')) (fs q)) :=
          hd₁_cont.comp (hfc.prodMk hfs)
        have hfv : Continuous (fun q : (ℝ × ℝ) × ℝ => deriv γ₂ (ft q)) := hd₂_cont.comp hft
        have hfw : Continuous (fun q : (ℝ × ℝ) × ℝ => γ₁ (fc q, fs q) - γ₂ (ft q)) :=
          (hγ₁.continuous.comp (hfc.prodMk hfs)).sub (hγ₂.continuous.comp hft)
        have hnum : Continuous (fun q : (ℝ × ℝ) × ℝ =>
            det3Vec (deriv (fun s' => γ₁ (fc q, s')) (fs q)) (deriv γ₂ (ft q))
              (γ₁ (fc q, fs q) - γ₂ (ft q))) :=
          hdet3_cont hfu hfv hfw
        have hden : Continuous (fun q : (ℝ × ℝ) × ℝ => ‖γ₁ (fc q, fs q) - γ₂ (ft q)‖ ^ 3) :=
          (hfw.norm).pow 3
        have hden_ne : ∀ q : (ℝ × ℝ) × ℝ, ‖γ₁ (fc q, fs q) - γ₂ (ft q)‖ ^ 3 ≠ 0 := by
          intro q
          have hne : γ₁ (fc q, fs q) ≠ γ₂ (ft q) :=
            hNoHit (fc q) (hcl_mem ha_le _) (fs q) (hcl_mem hs₁₂ _) (ft q) (hcl_mem ht₁₂ _)
          exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
        exact hnum.div hden hden_ne
      have hg_cont : Continuous (fun p : ℝ × ℝ =>
          intervalIntegral (fun t => K_cl p.1 p.2 t) t₁ t₂ MeasureTheory.volume) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × ℝ) (t : ℝ) => K_cl p.1 p.2 t) hK_cl_cont t₁ t₂
      let I_cl : ℝ → ℝ := fun c =>
        intervalIntegral
          (fun s => intervalIntegral (fun t => K_cl c s t) t₁ t₂ MeasureTheory.volume)
          s₁ s₂ MeasureTheory.volume
      have hI_cl_cont : Continuous I_cl :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (c : ℝ) (s : ℝ) =>
            intervalIntegral (fun t => K_cl c s t) t₁ t₂ MeasureTheory.volume) hg_cont s₁ s₂
      have hI_cl_eq : ∀ {c : ℝ}, c ∈ Set.Icc a_lo a_hi → I_cl c = I_rect s₁ s₂ t₁ t₂ c := by
        intro c hc
        dsimp [I_cl, I_rect]
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hs₁₂] at hs
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le ht₁₂] at ht
        dsimp [K_cl]
        rw [hcl_id hc, hcl_id hs, hcl_id ht]
      have hcp_lim : Filter.Tendsto c_p (nhdsWithin 0 (Set.Ioi 0)) (nhds c_star) := by
        have h0 : Filter.Tendsto c_p (nhds 0) (nhds (c_star + 0 / H)) :=
          tendsto_const_nhds.add (Filter.Tendsto.div_const Filter.tendsto_id H)
        rw [zero_div, add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hcm_lim : Filter.Tendsto c_m (nhdsWithin 0 (Set.Ioi 0)) (nhds c_star) := by
        have h0 : Filter.Tendsto c_m (nhds 0) (nhds (c_star - 0 / H)) :=
          tendsto_const_nhds.sub (Filter.Tendsto.div_const Filter.tendsto_id H)
        rw [zero_div, sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hLim_cl : Filter.Tendsto (fun h => I_cl (c_p h) - I_cl (c_m h))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 := (hI_cl_cont.continuousAt.tendsto.comp hcp_lim).sub
          (hI_cl_cont.continuousAt.tendsto.comp hcm_lim)
        simpa [sub_self] using h1
      have hEv : (fun h => I_cl (c_p h) - I_cl (c_m h)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun h => I_rect s₁ s₂ t₁ t₂ (c_p h) - I_rect s₁ s₂ t₁ t₂ (c_m h) := by
        filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h hh
        rw [hI_cl_eq (hcp_bounds hh).2.2, hI_cl_eq (hcm_bounds hh).2.2]
      exact hLim_cl.congr' hEv

    have hR₁_zero : Filter.Tendsto
        (fun h => I_rect 0 (θ_o - δ) 0 (2 * Real.pi) (c_p h) -
          I_rect 0 (θ_o - δ) 0 (2 * Real.pi) (c_m h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply hOuter_zero (by linarith) (le_of_lt Real.two_pi_pos)
      intro c hc s hs t ht hEq
      have hs_all : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hs.1, by linarith [hs.2]⟩
      have hso := (hUnique_closed c hc s hs_all t ht hEq).1
      linarith [hs.2]
    have hR₂_zero : Filter.Tendsto
        (fun h => I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) (c_p h) -
          I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) (c_m h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply hOuter_zero (by linarith) (le_of_lt Real.two_pi_pos)
      intro c hc s hs t ht hEq
      have hs_all : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hs.1], hs.2⟩
      have hso := (hUnique_closed c hc s hs_all t ht hEq).1
      linarith [hs.1]
    have hR₃_zero : Filter.Tendsto
        (fun h => I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) (c_p h) -
          I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) (c_m h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply hOuter_zero (by linarith) (by linarith)
      intro c hc s hs t ht hEq
      have hs_all : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht_all : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht.1, by linarith [ht.2]⟩
      have htu := (hUnique_closed c hc s hs_all t ht_all hEq).2
      linarith [ht.2]
    have hR₄_zero : Filter.Tendsto
        (fun h => I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) (c_p h) -
          I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) (c_m h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply hOuter_zero (by linarith) (by linarith)
      intro c hc s hs t ht hEq
      have hs_all : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht_all : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ht.1], ht.2⟩
      have htu := (hUnique_closed c hc s hs_all t ht_all hEq).2
      linarith [ht.1]

    
    have hSplit5 : ∀ {c : ℝ}, c ∈ Set.Icc a_lo a_hi → c ≠ c_star →
        L c = (1 / (4 * Real.pi)) *
          (I_rect 0 (θ_o - δ) 0 (2 * Real.pi) c +
           I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) c +
           I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) c +
           I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) c) +
          (1 / (4 * Real.pi)) * I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) c := by
      intro c hc hc_ne
      have hKc_cont : Continuous (fun p : ℝ × ℝ => K c p.1 p.2) := by
        have hfu : Continuous (fun p : ℝ × ℝ => deriv (fun s' => γ₁ (c, s')) p.1) :=
          hd₁_cont.comp (continuous_const.prodMk continuous_fst)
        have hfv : Continuous (fun p : ℝ × ℝ => deriv γ₂ p.2) := hd₂_cont.comp continuous_snd
        have hfw : Continuous (fun p : ℝ × ℝ => γ₁ (c, p.1) - γ₂ p.2) :=
          (hγ₁.continuous.comp (continuous_const.prodMk continuous_fst)).sub
            (hγ₂.continuous.comp continuous_snd)
        have hden_ne : ∀ p : ℝ × ℝ, ‖γ₁ (c, p.1) - γ₂ p.2‖ ^ 3 ≠ 0 :=
          fun p => pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hDisj_c hc hc_ne p.1 p.2)))
        exact (hdet3_cont hfu hfv hfw).div ((hfw.norm).pow 3) hden_ne
      have hKt_int : ∀ s a b : ℝ, IntervalIntegrable (fun t => K c s t) MeasureTheory.volume a b :=
        fun s a b => (hKc_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      have hInner_cont : ∀ t₁ t₂ : ℝ, Continuous (fun s =>
          intervalIntegral (fun t => K c s t) t₁ t₂ MeasureTheory.volume) :=
        fun t₁ t₂ => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => K c s t) hKc_cont t₁ t₂
      have hOuter_int : ∀ t₁ t₂ s₁ s₂ : ℝ,
          IntervalIntegrable
            (fun s => intervalIntegral (fun t => K c s t) t₁ t₂ MeasureTheory.volume)
            MeasureTheory.volume s₁ s₂ :=
        fun t₁ t₂ s₁ s₂ => (hInner_cont t₁ t₂).intervalIntegrable s₁ s₂
      have hs_split : I_rect 0 (2 * Real.pi) 0 (2 * Real.pi) c =
          I_rect 0 (θ_o - δ) 0 (2 * Real.pi) c +
          I_rect (θ_o - δ) (θ_o + δ) 0 (2 * Real.pi) c +
          I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) c := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hOuter_int 0 (2 * Real.pi) 0 (θ_o - δ))
          (hOuter_int 0 (2 * Real.pi) (θ_o - δ) (θ_o + δ))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hOuter_int 0 (2 * Real.pi) 0 (θ_o + δ))
          (hOuter_int 0 (2 * Real.pi) (θ_o + δ) (2 * Real.pi))
        dsimp [I_rect]
        rw [← h2, ← h1]
      have ht_pt : ∀ s : ℝ,
          intervalIntegral (fun t => K c s t) 0 (2 * Real.pi) MeasureTheory.volume =
            (intervalIntegral (fun t => K c s t) 0 (θ_u - δ) MeasureTheory.volume +
             intervalIntegral (fun t => K c s t) (θ_u - δ) (θ_u + δ) MeasureTheory.volume) +
            intervalIntegral (fun t => K c s t) (θ_u + δ) (2 * Real.pi) MeasureTheory.volume := by
        intro s
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hKt_int s 0 (θ_u - δ)) (hKt_int s (θ_u - δ) (θ_u + δ))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hKt_int s 0 (θ_u + δ)) (hKt_int s (θ_u + δ) (2 * Real.pi))
        rw [← h2, ← h1]
      have hmid_split : I_rect (θ_o - δ) (θ_o + δ) 0 (2 * Real.pi) c =
          (I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) c +
           I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) c) +
          I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) c := by
        dsimp [I_rect]
        simp_rw [ht_pt]
        rw [intervalIntegral.integral_add
              ((hOuter_int 0 (θ_u - δ) (θ_o - δ) (θ_o + δ)).add
                (hOuter_int (θ_u - δ) (θ_u + δ) (θ_o - δ) (θ_o + δ)))
              (hOuter_int (θ_u + δ) (2 * Real.pi) (θ_o - δ) (θ_o + δ)),
            intervalIntegral.integral_add
              (hOuter_int 0 (θ_u - δ) (θ_o - δ) (θ_o + δ))
              (hOuter_int (θ_u - δ) (θ_u + δ) (θ_o - δ) (θ_o + δ))]
      have hL_def : L c = (1 / (4 * Real.pi)) * I_rect 0 (2 * Real.pi) 0 (2 * Real.pi) c := rfl
      rw [hL_def, hs_split, hmid_split]
      ring

    
    have hDeriv_o : ∀ (c ξ : ℝ), ξ ∈ Set.Icc (-δ) δ →
        deriv (fun s => γ₁ (c, s)) (θ_o + ξ) = BraidClosure.mkR3 vo.1 vo.2 0 := by
      intro c ξ ⟨hξ_lo, hξ_hi⟩
      let g₁ : ℝ → R3 := fun s =>
        BraidClosure.mkR3 p_xy.1 p_xy.2 (z_star + (c - c_star) * H) +
          (s - θ_o) • BraidClosure.mkR3 vo.1 vo.2 0
      have hEv : (fun s => γ₁ (c, s)) =ᶠ[nhds (θ_o + ξ)] g₁ := by
        apply Filter.eventuallyEq_of_mem
          (Ioo_mem_nhds (by linarith : θ_o - r_aff < θ_o + ξ)
            (by linarith : θ_o + ξ < θ_o + r_aff))
        intro s ⟨hs_lo, hs_hi⟩
        have h_arg : θ_o + (s - θ_o) = s := by ring
        have h_aff := hAff₁ c (s - θ_o) ⟨by linarith, by linarith⟩
        rw [h_arg] at h_aff
        dsimp only
        rw [h_aff]
        ext i; fin_cases i <;> simp [g₁, BraidClosure.mkR3]
      rw [hEv.deriv_eq]
      have hd_sub : HasDerivAt (fun s : ℝ => s - θ_o) 1 (θ_o + ξ) :=
        (hasDerivAt_id (θ_o + ξ)).sub_const θ_o
      have hd_g₁ : HasDerivAt g₁
          ((0 : R3) + (1 : ℝ) • BraidClosure.mkR3 vo.1 vo.2 0) (θ_o + ξ) :=
        (hasDerivAt_const (θ_o + ξ) _).add (hd_sub.smul_const _)
      rw [zero_add, one_smul] at hd_g₁
      exact hd_g₁.deriv
    have hDeriv_u : ∀ ζ : ℝ, ζ ∈ Set.Icc (-δ) δ →
        deriv γ₂ (θ_u + ζ) = BraidClosure.mkR3 vu.1 vu.2 0 := by
      intro ζ ⟨hζ_lo, hζ_hi⟩
      let g₂ : ℝ → R3 := fun t =>
        BraidClosure.mkR3 p_xy.1 p_xy.2 z_star +
          (t - θ_u) • BraidClosure.mkR3 vu.1 vu.2 0
      have hEv : γ₂ =ᶠ[nhds (θ_u + ζ)] g₂ := by
        apply Filter.eventuallyEq_of_mem
          (Ioo_mem_nhds (by linarith : θ_u - r_aff < θ_u + ζ)
            (by linarith : θ_u + ζ < θ_u + r_aff))
        intro t ⟨ht_lo, ht_hi⟩
        have h_arg : θ_u + (t - θ_u) = t := by ring
        have h_aff := hAff₂ (t - θ_u) ⟨by linarith, by linarith⟩
        rw [h_arg] at h_aff
        rw [h_aff]
        ext i; fin_cases i <;> simp [g₂, BraidClosure.mkR3]
      rw [hEv.deriv_eq]
      have hd_sub : HasDerivAt (fun t : ℝ => t - θ_u) 1 (θ_u + ζ) :=
        (hasDerivAt_id (θ_u + ζ)).sub_const θ_u
      have hd_g₂ : HasDerivAt g₂
          ((0 : R3) + (1 : ℝ) • BraidClosure.mkR3 vu.1 vu.2 0) (θ_u + ζ) :=
        (hasDerivAt_const (θ_u + ζ) _).add (hd_sub.smul_const _)
      rw [zero_add, one_smul] at hd_g₂
      exact hd_g₂.deriv

    have hSq_eval : ∀ c : ℝ,
        I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) c =
          intervalIntegral
            (fun ξ =>
              intervalIntegral
                (fun ζ =>
                  (D * ((c - c_star) * H)) /
                    ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2)
                      ((c - c_star) * H)‖ ^ 3)
                (-δ) δ MeasureTheory.volume)
            (-δ) δ MeasureTheory.volume := by
      intro c
      have h_o_shift : θ_o - δ = θ_o + (-δ) := by ring
      have h_u_shift : θ_u - δ = θ_u + (-δ) := by ring
      dsimp [I_rect]
      rw [h_o_shift, ← intervalIntegral.integral_comp_add_left (a := -δ) (b := δ) _ θ_o]
      apply intervalIntegral.integral_congr
      intro ξ hξ
      dsimp only
      rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)] at hξ
      rw [h_u_shift, ← intervalIntegral.integral_comp_add_left (a := -δ) (b := δ) _ θ_u]
      apply intervalIntegral.integral_congr
      intro ζ hζ
      dsimp only
      rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)] at hζ
      dsimp [K]
      rw [hDeriv_o c ξ hξ, hDeriv_u ζ hζ,
          hAff₁ c ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩,
          hAff₂ ζ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩]
      have hdiff_vec :
          BraidClosure.mkR3 (p_xy.1 + ξ * vo.1) (p_xy.2 + ξ * vo.2) (z_star + (c - c_star) * H) -
            BraidClosure.mkR3 (p_xy.1 + ζ * vu.1) (p_xy.2 + ζ * vu.2) z_star =
          BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) ((c - c_star) * H) := by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      rw [hdiff_vec]
      congr 1
      dsimp [det3Vec, BraidClosure.mkR3, D]
      norm_num
      ring

    have hnorm_neg : ∀ dx dy h : ℝ,
        ‖BraidClosure.mkR3 dx dy (-h)‖ = ‖BraidClosure.mkR3 dx dy h‖ := by
      intro dx dy h
      have hsq : ‖BraidClosure.mkR3 dx dy (-h)‖ ^ 2 = ‖BraidClosure.mkR3 dx dy h‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg (BraidClosure.mkR3 dx dy (-h))),
          ← Real.sqrt_sq (norm_nonneg (BraidClosure.mkR3 dx dy h)), hsq]

    have hSq_diff : ∀ h : ℝ,
        (1 / (4 * Real.pi)) * I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) (c_p h) -
          (1 / (4 * Real.pi)) * I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) (c_m h) =
        (1 / (2 * Real.pi)) *
          intervalIntegral
            (fun ξ =>
              intervalIntegral
                (fun ζ =>
                  (D * h) /
                    ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
                (-δ) δ MeasureTheory.volume)
            (-δ) δ MeasureTheory.volume := by
      intro h
      rw [hSq_eval (c_p h), hSq_eval (c_m h)]
      have hp_h : (c_p h - c_star) * H = h := by
        dsimp [c_p]; field_simp [hH_ne]; ring
      have hm_h : (c_m h - c_star) * H = -h := by
        dsimp [c_m]; field_simp [hH_ne]; ring
      rw [hp_h, hm_h]
      have hneg_int :
          intervalIntegral
            (fun ξ =>
              intervalIntegral
                (fun ζ =>
                  (D * (-h)) /
                    ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) (-h)‖ ^ 3)
                (-δ) δ MeasureTheory.volume)
            (-δ) δ MeasureTheory.volume =
          -intervalIntegral
            (fun ξ =>
              intervalIntegral
                (fun ζ =>
                  (D * h) /
                    ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
                (-δ) δ MeasureTheory.volume)
            (-δ) δ MeasureTheory.volume := by
        have h_pt : ∀ ξ ζ : ℝ,
            (D * (-h)) /
              ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) (-h)‖ ^ 3 =
            -((D * h) /
              ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3) := by
          intro ξ ζ
          rw [hnorm_neg]
          ring
        simp_rw [h_pt, intervalIntegral.integral_neg]
      rw [hneg_int]
      generalize
        intervalIntegral
          (fun ξ =>
            intervalIntegral
              (fun ζ =>
                (D * h) /
                  ‖BraidClosure.mkR3 (ξ * vo.1 - ζ * vu.1) (ξ * vo.2 - ζ * vu.2) h‖ ^ 3)
              (-δ) δ MeasureTheory.volume)
          (-δ) δ MeasureTheory.volume = J
      field_simp [ne_of_gt Real.pi_pos]
      ring

    
    have hOuter_sum_zero : Filter.Tendsto
        (fun h => (1 / (4 * Real.pi)) *
          ((I_rect 0 (θ_o - δ) 0 (2 * Real.pi) (c_p h) -
            I_rect 0 (θ_o - δ) 0 (2 * Real.pi) (c_m h)) +
           (I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) (c_p h) -
            I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) (c_m h)) +
           (I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) (c_p h) -
            I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) (c_m h)) +
           (I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) (c_p h) -
            I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) (c_m h))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h4 := (((hR₁_zero.add hR₂_zero).add hR₃_zero).add hR₄_zero).const_mul
        (1 / (4 * Real.pi))
      simpa using h4
    have hSq_lim : Filter.Tendsto
        (fun h =>
          (1 / (4 * Real.pi)) * I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) (c_p h) -
            (1 / (4 * Real.pi)) * I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) (c_m h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sgn : ℝ)) := by
      simp_rw [hSq_diff]
      exact hJump vo vu δ hD hδ
    have hTot_lim := hOuter_sum_zero.add hSq_lim
    rw [zero_add] at hTot_lim
    have hEv_const :
        (fun h =>
          (1 / (4 * Real.pi)) *
            ((I_rect 0 (θ_o - δ) 0 (2 * Real.pi) (c_p h) -
              I_rect 0 (θ_o - δ) 0 (2 * Real.pi) (c_m h)) +
             (I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) (c_p h) -
              I_rect (θ_o + δ) (2 * Real.pi) 0 (2 * Real.pi) (c_m h)) +
             (I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) (c_p h) -
              I_rect (θ_o - δ) (θ_o + δ) 0 (θ_u - δ) (c_m h)) +
             (I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) (c_p h) -
              I_rect (θ_o - δ) (θ_o + δ) (θ_u + δ) (2 * Real.pi) (c_m h))) +
          ((1 / (4 * Real.pi)) * I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) (c_p h) -
            (1 / (4 * Real.pi)) * I_rect (θ_o - δ) (θ_o + δ) (θ_u - δ) (θ_u + δ) (c_m h)))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => L a_hi - L a_lo := by
      filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h hh
      obtain ⟨hcp_gt, _, hcp_mem⟩ := hcp_bounds hh
      obtain ⟨_, hcm_lt, hcm_mem⟩ := hcm_bounds hh
      rw [hL_eq_diff hh,
          hSplit5 hcp_mem (ne_of_gt hcp_gt),
          hSplit5 hcm_mem (ne_of_lt hcm_lt)]
      ring
    have hConst_lim : Filter.Tendsto (fun _ : ℝ => L a_hi - L a_lo)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sgn : ℝ)) :=
      hTot_lim.congr' hEv_const
    have hConst_self : Filter.Tendsto (fun _ : ℝ => L a_hi - L a_lo)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (L a_hi - L a_lo)) := tendsto_const_nhds
    exact tendsto_nhds_unique hConst_self hConst_lim

  
  intro γ_sm M θ_cr v_cr η hγ_sm hγ_per hη_pos hη_lt hθ_bounds hθ_sep hAffXY hExhaust hZTransv
  classical
  obtain ⟨ψ, hψ_sm, hψ_per, hψ_bd, hψ_plat, hψ_disj⟩ :=
    hs1 M θ_cr η hη_pos hη_lt hθ_bounds hθ_sep
  have hψ_kron : ∀ a b : Fin M, ψ b (θ_cr a) = if a = b then 1 else 0 := by
    intro a b
    split_ifs with hab
    · subst hab
      simpa using hψ_plat a 0 ⟨by linarith, by linarith⟩
    · simpa using hψ_disj a b hab 0 ⟨by linarith, by linarith⟩

  let P_cr : Finset (Fin M × Fin M) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ projXY (γ_sm (θ_cr p.1)) = projXY (γ_sm (θ_cr p.2)))
  let Δz_min : ℝ :=
    if hP : P_cr.Nonempty then
      P_cr.inf' hP (fun p => |γ_sm (θ_cr p.1) 2 - γ_sm (θ_cr p.2) 2|)
    else 1
  have hΔz_pos : 0 < Δz_min := by
    dsimp [Δz_min]
    split_ifs with hP
    · rw [Finset.lt_inf'_iff]
      intro p hp
      rw [Finset.mem_filter] at hp
      have hne := (hZTransv p.1 p.2 hp.2.1 hp.2.2).1
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    · exact zero_lt_one
  have hΔz_le : ∀ a b : Fin M, a ≠ b →
      projXY (γ_sm (θ_cr a)) = projXY (γ_sm (θ_cr b)) →
      Δz_min ≤ |γ_sm (θ_cr a) 2 - γ_sm (θ_cr b) 2| := by
    intro a b hab hxy
    have hmem : (a, b) ∈ P_cr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hxy⟩
    have hP : P_cr.Nonempty := ⟨(a, b), hmem⟩
    simp only [Δz_min, hP, ↓reduceDIte]
    exact Finset.inf'_le (fun p => |γ_sm (θ_cr p.1) 2 - γ_sm (θ_cr p.2) 2|) hmem

  refine ⟨Δz_min / 5, by linarith, ?_⟩
  intro ρ_v ⟨hρ_pos, hρ_le⟩

  let C_z : ℝ := 1 + ∑ m : Fin M, |γ_sm (θ_cr m) 2|
  let H : Fin M → ℝ := fun m => γ_sm (θ_cr m) 2 + C_z
  have hH_ge1 : ∀ m : Fin M, 1 ≤ H m := by
    intro m
    have hle_sum : |γ_sm (θ_cr m) 2| ≤ ∑ j : Fin M, |γ_sm (θ_cr j) 2| :=
      Finset.single_le_sum (f := fun j : Fin M => |γ_sm (θ_cr j) 2|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ m)
    have hneg : -|γ_sm (θ_cr m) 2| ≤ γ_sm (θ_cr m) 2 := neg_abs_le _
    dsimp [H, C_z]
    linarith
  have hH_diff : ∀ a b : Fin M, H a - H b = γ_sm (θ_cr a) 2 - γ_sm (θ_cr b) 2 := by
    intro a b; dsimp [H]; ring

  let Z_tail : ℕ → ℝ → ℝ := fun k s =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), H j * ψ j s
  have hZ_tail_sm : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (Z_tail k) := by
    intro k
    exact ContDiff.sum fun j _ => contDiff_const.mul (hψ_sm j)
  have hZ_tail_per : ∀ (k : ℕ) (s : ℝ), Z_tail k (s + 2 * Real.pi) = Z_tail k s := by
    intro k s
    dsimp [Z_tail]
    apply Finset.sum_congr rfl
    intro j _; rw [hψ_per j s]

  let γ_k : ℕ → ℝ → R3 := fun k s =>
    BraidClosure.mkR3 (γ_sm s 0) (γ_sm s 1) (Z_tail k s)
  let γ₂ : ℝ → R3 := fun t =>
    BraidClosure.mkR3 (γ_sm t 0) (γ_sm t 1) (Z_tail 0 t + ρ_v)
  have hx_1d : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => γ_sm s 0) :=
    (inscribedProjR3 0).contDiff.comp hγ_sm
  have hy_1d : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => γ_sm s 1) :=
    (inscribedProjR3 1).contDiff.comp hγ_sm
  have hγ_k_sm : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (γ_k k) :=
    fun k => hmkR3_sm hx_1d hy_1d (hZ_tail_sm k)
  have hγ_k_per : ∀ (k : ℕ) (s : ℝ), γ_k k (s + 2 * Real.pi) = γ_k k s := by
    intro k s; dsimp [γ_k]; rw [hγ_per s, hZ_tail_per k s]
  have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
    hmkR3_sm hx_1d hy_1d ((hZ_tail_sm 0).add contDiff_const)
  have hγ₂_per : ∀ t : ℝ, γ₂ (t + 2 * Real.pi) = γ₂ t := by
    intro t; dsimp [γ₂]; rw [hγ_per t, hZ_tail_per 0 t]

  have hZ0_eq : ∀ s : ℝ, Z_tail 0 s = ∑ j : Fin M, H j * ψ j s := by
    intro s
    dsimp [Z_tail]
    have hflt : Finset.univ.filter (fun j : Fin M => 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [hflt]
  have hZ0_cr : ∀ m : Fin M, Z_tail 0 (θ_cr m) = γ_sm (θ_cr m) 2 + C_z := by
    intro m
    rw [hZ0_eq, Finset.sum_eq_single m]
    · simp [hψ_kron, H]
    · intro j _ hjm
      simp [hψ_kron, Ne.symm hjm]
    · intro hm; exact absurd (Finset.mem_univ m) hm

  
  have hStageA :
      gaussLinking γ_sm (fun θ => γ_sm θ + BraidClosure.mkR3 0 0 ρ_v) =
        gaussLinking (γ_k 0) γ₂ := by
    apply hs2_flat γ_sm M θ_cr (Z_tail 0) C_z ρ_v
      hγ_sm hγ_per hExhaust (hZ_tail_sm 0) (hZ_tail_per 0) hρ_pos hZ0_cr
    intro a b hab hxy h_eq
    have hge := hΔz_le a b hab hxy
    have habs : |γ_sm (θ_cr a) 2 - γ_sm (θ_cr b) 2| = ρ_v := by
      rw [h_eq, abs_of_pos hρ_pos]
    linarith

  
  have hLk_M : gaussLinking (γ_k M) γ₂ = 0 := by
    apply hs2_zero (γ_k M) γ₂ (hγ_k_sm M) (hγ_k_per M) hγ₂_sm hγ₂_per
    · intro θ
      dsimp [γ_k]
      rw [hmkR3_2]
      dsimp [Z_tail]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_filter] at hj
      omega
    · intro θ
      dsimp [γ₂]
      rw [hmkR3_2, hZ0_eq]
      have hsum_nonneg : 0 ≤ ∑ j : Fin M, H j * ψ j θ :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (by linarith [hH_ge1 j]) (hψ_bd j θ).1
      linarith

  
  have hBumpStep : ∀ m : Fin M,
      ∃ w_m : ℤ, gaussLinking (γ_k m.val) γ₂ - gaussLinking (γ_k (m.val + 1)) γ₂ = (w_m : ℝ) := by
    intro m
    have hHm_pos : 0 < H m := by linarith [hH_ge1 m]
    have hHm_ne : H m ≠ 0 := ne_of_gt hHm_pos
    let Z₁_m : ℝ → ℝ → ℝ := fun c s => c * H m * ψ m s + Z_tail (m.val + 1) s
    let Γ_m : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3 (γ_sm p.2 0) (γ_sm p.2 1) (Z₁_m p.1 p.2)
    have hΓ_m_sm : ContDiff ℝ (⊤ : ℕ∞) Γ_m :=
      hmkR3_sm (hx_1d.comp contDiff_snd) (hy_1d.comp contDiff_snd)
        (((contDiff_fst.mul contDiff_const).mul ((hψ_sm m).comp contDiff_snd)).add
          ((hZ_tail_sm (m.val + 1)).comp contDiff_snd))
    have hΓ_m_per : ∀ c s : ℝ, Γ_m (c, s + 2 * Real.pi) = Γ_m (c, s) := by
      intro c s; dsimp [Γ_m, Z₁_m]; rw [hγ_per s, hψ_per m s, hZ_tail_per (m.val + 1) s]
    have hΓ_m_0 : (fun s => Γ_m (0, s)) = γ_k (m.val + 1) := by
      funext s; dsimp [Γ_m, Z₁_m, γ_k]; simp
    have hΓ_m_1 : (fun s => Γ_m (1, s)) = γ_k m.val := by
      funext s
      dsimp [Γ_m, Z₁_m, γ_k]
      congr 1
      dsimp [Z_tail]
      have hflt : Finset.univ.filter (fun j : Fin M => m.val ≤ j.val) =
          insert m (Finset.univ.filter (fun j : Fin M => m.val + 1 ≤ j.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          rcases eq_or_lt_of_le hj with h_eq | h_lt
          · exact Or.inl (Fin.ext h_eq.symm)
          · exact Or.inr h_lt
        · rintro (rfl | hj)
          · exact le_rfl
          · omega
      have hm_notin : m ∉ Finset.univ.filter (fun j : Fin M => m.val + 1 ≤ j.val) := by
        simp
      rw [hflt, Finset.sum_insert hm_notin, one_mul]

    let c_crit : Fin M → ℝ := fun b => (H b + ρ_v) / H m
    let B_m : Finset (Fin M) :=
      Finset.univ.filter (fun b : Fin M =>
        b ≠ m ∧ projXY (γ_sm (θ_cr b)) = projXY (γ_sm (θ_cr m)) ∧ H b < H m)

    have hc_in_01 : ∀ {b : Fin M}, b ∈ B_m → 0 < c_crit b ∧ c_crit b < 1 := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨_, hb_ne, hb_xy, hb_lt⟩ := hb
      have hgap : Δz_min ≤ |H m - H b| := by
        rw [hH_diff]
        exact hΔz_le m b (Ne.symm hb_ne) hb_xy.symm
      have habs : |H m - H b| = H m - H b := abs_of_pos (sub_pos.mpr hb_lt)
      have hnum_pos : 0 < H b + ρ_v := by linarith [hH_ge1 b]
      have hnum_lt : H b + ρ_v < H m := by linarith
      dsimp [c_crit]
      exact ⟨div_pos hnum_pos hHm_pos, (div_lt_one hHm_pos).mpr hnum_lt⟩

    have hc_inj : ∀ {b₁ b₂ : Fin M}, b₁ ∈ B_m → b₂ ∈ B_m →
        c_crit b₁ = c_crit b₂ → b₁ = b₂ := by
      intro b₁ b₂ hb₁ hb₂ hce
      by_contra hne
      rw [Finset.mem_filter] at hb₁ hb₂
      have hxy12 : projXY (γ_sm (θ_cr b₁)) = projXY (γ_sm (θ_cr b₂)) :=
        hb₁.2.2.1.trans hb₂.2.2.1.symm
      have hHb_eq : H b₁ = H b₂ := by
        dsimp [c_crit] at hce
        have hmul : ((H b₁ + ρ_v) / H m) * H m = ((H b₂ + ρ_v) / H m) * H m :=
          congrArg (· * H m) hce
        rw [div_mul_cancel₀ _ hHm_ne, div_mul_cancel₀ _ hHm_ne] at hmul
        linarith
      have hgap : Δz_min ≤ |H b₁ - H b₂| := by
        rw [hH_diff]
        exact hΔz_le b₁ b₂ hne hxy12
      rw [hHb_eq, sub_self, abs_zero] at hgap
      linarith

    
    have hCollide : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {s : ℝ}, s ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
        ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
        Γ_m (c, s) = γ₂ t →
        ∃ b ∈ B_m, s = θ_cr m ∧ t = θ_cr b ∧ c = c_crit b := by
      intro c ⟨hc0, hc1⟩ s hs t ht hEq
      have hx : γ_sm s 0 = γ_sm t 0 := by
        have h := congrArg (fun p : R3 => p 0) hEq
        simpa [Γ_m, γ₂, hmkR3_0] using h
      have hy : γ_sm s 1 = γ_sm t 1 := by
        have h := congrArg (fun p : R3 => p 1) hEq
        simpa [Γ_m, γ₂, hmkR3_1] using h
      have hz : Z₁_m c s = Z_tail 0 t + ρ_v := by
        have h := congrArg (fun p : R3 => p 2) hEq
        simpa [Γ_m, γ₂, hmkR3_2] using h
      have hxy : projXY (γ_sm s) = projXY (γ_sm t) := Prod.ext hx hy
      have hst : s ≠ t := by
        intro h_eq
        subst h_eq
        have hZ1_le : Z₁_m c s ≤ Z_tail 0 s := by
          rw [hZ0_eq]
          dsimp [Z₁_m, Z_tail]
          rw [Finset.sum_filter]
          have h_single : c * H m * ψ m s = ∑ j : Fin M, if j = m then c * H m * ψ m s else 0 := by
            rw [Finset.sum_ite_eq' Finset.univ m]
            simp
          rw [h_single, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro j _
          have hHj_pos : 0 ≤ H j := by linarith [hH_ge1 j]
          have hψj_nn : 0 ≤ ψ j s := (hψ_bd j s).1
          split_ifs with hjm hge
          · subst hjm; omega
          · subst hjm
            rw [add_zero]
            have hprod_nn : 0 ≤ H j * ψ j s := mul_nonneg hHj_pos hψj_nn
            nlinarith
          · rw [zero_add]
          · rw [add_zero]
            exact mul_nonneg hHj_pos hψj_nn
        rw [hZ0_eq] at hZ1_le hz
        linarith
      obtain ⟨a, b, hab, rfl, rfl⟩ := hExhaust s hs t ht hst hxy
      have hZ2_val : Z_tail 0 (θ_cr b) + ρ_v = H b + ρ_v := by
        rw [hZ0_cr b]
      rw [hZ2_val] at hz
      rcases lt_trichotomy a.val m.val with ha_lt | ha_eq | ha_gt
      · have ham : a ≠ m := fun h => by subst h; omega
        have h1 : ψ m (θ_cr a) = 0 := by simp [hψ_kron, ham]
        have h2 : Z_tail (m.val + 1) (θ_cr a) = 0 := by
          dsimp [Z_tail]
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_filter] at hj
          have haj : a ≠ j := fun h => by subst h; omega
          simp [hψ_kron, haj]
        dsimp [Z₁_m] at hz
        rw [h1, h2, mul_zero, add_zero] at hz
        linarith [hH_ge1 b]
      · have ham : a = m := Fin.ext ha_eq
        subst ham
        have h1 : ψ a (θ_cr a) = 1 := by simp [hψ_kron]
        have h2 : Z_tail (a.val + 1) (θ_cr a) = 0 := by
          dsimp [Z_tail]
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_filter] at hj
          have haj : a ≠ j := fun h => by subst h; omega
          simp [hψ_kron, haj]
        dsimp [Z₁_m] at hz
        rw [h1, h2, mul_one, add_zero] at hz
        have hc_eq : c = c_crit b := by
          dsimp [c_crit]
          rw [eq_div_iff hHm_ne]
          exact hz
        have hHb_lt : H b < H a := by nlinarith
        have hb_mem : b ∈ B_m :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, Ne.symm hab, hxy.symm, hHb_lt⟩
        exact ⟨b, hb_mem, rfl, rfl, hc_eq⟩
      · have ham : a ≠ m := fun h => by subst h; omega
        have h1 : ψ m (θ_cr a) = 0 := by simp [hψ_kron, ham]
        have h2 : Z_tail (m.val + 1) (θ_cr a) = H a := by
          dsimp [Z_tail]
          rw [Finset.sum_eq_single a]
          · simp [hψ_kron]
          · intro j _ hja
            simp [hψ_kron, Ne.symm hja]
          · intro ha_not
            rw [Finset.mem_filter] at ha_not
            exact absurd ⟨Finset.mem_univ a, ha_gt⟩ ha_not
        dsimp [Z₁_m] at hz
        rw [h1, h2, mul_zero, zero_add] at hz
        have hgap : Δz_min ≤ |H a - H b| := by
          rw [hH_diff]
          exact hΔz_le a b hab hxy
        have hdiff : H a - H b = ρ_v := by linarith
        rw [hdiff, abs_of_pos hρ_pos] at hgap
        linarith

    
    have hSingleJump : ∀ {a_lo a_hi : ℝ} {b₀ : Fin M},
        a_lo < c_crit b₀ → c_crit b₀ < a_hi → b₀ ∈ B_m →
        (∀ c ∈ Set.Icc a_lo a_hi, ∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
          ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
          Γ_m (c, s) = γ₂ t → c = c_crit b₀ ∧ s = θ_cr m ∧ t = θ_cr b₀) →
        ∃ sgn₀ : ℤ,
          gaussLinking (fun s => Γ_m (a_hi, s)) γ₂ -
            gaussLinking (fun s => Γ_m (a_lo, s)) γ₂ = (sgn₀ : ℝ) := by
      intro a_lo a_hi b₀ hlo hhi hb₀ hUniq_sub
      have hb₀_f := Finset.mem_filter.mp hb₀
      obtain ⟨_, hb₀_ne, hb₀_xy, _⟩ := hb₀_f
      have hD_mb : (v_cr m).1 * (v_cr b₀).2 - (v_cr m).2 * (v_cr b₀).1 ≠ 0 :=
        (hZTransv m b₀ (Ne.symm hb₀_ne) hb₀_xy.symm).2
      let p_xy : ℝ × ℝ := projXY (γ_sm (θ_cr m))
      let z_star : ℝ := H b₀ + ρ_v
      have hm_bd := hθ_bounds m
      have hb_bd := hθ_bounds b₀
      refine ⟨if 0 < (v_cr m).1 * (v_cr b₀).2 - (v_cr m).2 * (v_cr b₀).1 then 1 else -1, ?_⟩
      exact hs3 Γ_m γ₂ a_lo a_hi (c_crit b₀) (H m) (θ_cr m) (θ_cr b₀)
        (η / 2) ((3 / 4) * η) z_star p_xy (v_cr m) (v_cr b₀)
        hΓ_m_sm hΓ_m_per hγ₂_sm hγ₂_per
        hlo hhi hHm_pos (by linarith) (by linarith)
        (by linarith [hm_bd.1]) (by linarith [hm_bd.2])
        (by linarith [hb_bd.1]) (by linarith [hb_bd.2])
        hD_mb hUniq_sub
        (by
          intro c ξ ⟨hξ_lo, hξ_hi⟩
          have hξ_η : ξ ∈ Set.Icc (-η) η := ⟨by linarith, by linarith⟩
          have hξ_34 : ξ ∈ Set.Icc (-(3 / 4) * η) ((3 / 4) * η) := ⟨by linarith, by linarith⟩
          have hxy_aff := hAffXY m ξ hξ_η
          have hx_aff : γ_sm (θ_cr m + ξ) 0 = p_xy.1 + ξ * (v_cr m).1 :=
            congrArg Prod.fst hxy_aff
          have hy_aff : γ_sm (θ_cr m + ξ) 1 = p_xy.2 + ξ * (v_cr m).2 :=
            congrArg Prod.snd hxy_aff
          have hψ_m1 : ψ m (θ_cr m + ξ) = 1 := hψ_plat m ξ hξ_34
          have htail0 : Z_tail (m.val + 1) (θ_cr m + ξ) = 0 := by
            dsimp [Z_tail]
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_filter] at hj
            have hmj : m ≠ j := fun h => by subst h; omega
            rw [hψ_disj m j hmj ξ hξ_η, mul_zero]
          have hz_aff : Z₁_m c (θ_cr m + ξ) = z_star + (c - c_crit b₀) * H m := by
            dsimp [Z₁_m, z_star, c_crit]
            rw [hψ_m1, htail0]
            field_simp [hHm_ne]
            ring
          dsimp [Γ_m]
          rw [hx_aff, hy_aff, hz_aff])
        (by
          intro ζ ⟨hζ_lo, hζ_hi⟩
          have hζ_η : ζ ∈ Set.Icc (-η) η := ⟨by linarith, by linarith⟩
          have hζ_34 : ζ ∈ Set.Icc (-(3 / 4) * η) ((3 / 4) * η) := ⟨by linarith, by linarith⟩
          have hxy_aff := hAffXY b₀ ζ hζ_η
          rw [hb₀_xy] at hxy_aff
          have hx_aff : γ_sm (θ_cr b₀ + ζ) 0 = p_xy.1 + ζ * (v_cr b₀).1 :=
            congrArg Prod.fst hxy_aff
          have hy_aff : γ_sm (θ_cr b₀ + ζ) 1 = p_xy.2 + ζ * (v_cr b₀).2 :=
            congrArg Prod.snd hxy_aff
          have hz_aff : Z_tail 0 (θ_cr b₀ + ζ) + ρ_v = z_star := by
            rw [hZ0_eq, Finset.sum_eq_single b₀]
            · rw [hψ_plat b₀ ζ hζ_34, mul_one]
            · intro j _ hjb
              rw [hψ_disj b₀ j (Ne.symm hjb) ζ hζ_η, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ b₀) hnot
          dsimp [γ₂]
          rw [hx_aff, hy_aff, hz_aff])

    
    have hSub : ∀ (n : ℕ) (a_lo a_hi : ℝ),
        0 ≤ a_lo → a_lo < a_hi → a_hi ≤ 1 →
        (∀ b ∈ B_m, c_crit b ≠ a_lo ∧ c_crit b ≠ a_hi) →
        (B_m.filter (fun b => c_crit b ∈ Set.Ioo a_lo a_hi)).card = n →
        ∃ w : ℤ,
          gaussLinking (fun s => Γ_m (a_hi, s)) γ₂ -
            gaussLinking (fun s => Γ_m (a_lo, s)) γ₂ = (w : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro a_lo a_hi ha0 halh ha1 hNoEnd hCard
        have hEmp : B_m.filter (fun b => c_crit b ∈ Set.Ioo a_lo a_hi) = ∅ :=
          Finset.card_eq_zero.mp hCard
        let Γ₁_sub : ℝ × ℝ → R3 := fun p => Γ_m ((1 - p.1) * a_lo + p.1 * a_hi, p.2)
        let Γ₂_sub : ℝ × ℝ → R3 := fun p => γ₂ p.2
        have hΓ₁_s_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₁_sub :=
          hΓ_m_sm.comp
            ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
              (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
        have hΓ₂_s_sm : ContDiff ℝ (⊤ : ℕ∞) Γ₂_sub := hγ₂_sm.comp contDiff_snd
        have hDisj_sub : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, Γ₁_sub (u, s) ≠ Γ₂_sub (u, t) := by
          intro u ⟨hu0, hu1⟩ s t hEq
          let cu : ℝ := (1 - u) * a_lo + u * a_hi
          have hcu_lo : a_lo ≤ cu := by dsimp [cu]; nlinarith
          have hcu_hi : cu ≤ a_hi := by dsimp [cu]; nlinarith
          have hcu_01 : cu ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 hcu_lo, le_trans hcu_hi ha1⟩
          have hp1 : Function.Periodic (fun s' => Γ_m (cu, s')) (2 * Real.pi) :=
            fun s' => hΓ_m_per cu s'
          have hp2 : Function.Periodic γ₂ (2 * Real.pi) := hγ₂_per
          obtain ⟨s₀, hs₀, heq1⟩ := hp1.exists_mem_Ico₀ Real.two_pi_pos s
          obtain ⟨t₀, ht₀, heq2⟩ := hp2.exists_mem_Ico₀ Real.two_pi_pos t
          have hEq₀ : Γ_m (cu, s₀) = γ₂ t₀ := heq1.symm.trans (hEq.trans heq2)
          obtain ⟨b, hb, _, _, hcu_eq⟩ := hCollide hcu_01 hs₀ ht₀ hEq₀
          obtain ⟨hne_lo, hne_hi⟩ := hNoEnd b hb
          have hb_ioo : c_crit b ∈ Set.Ioo a_lo a_hi :=
            ⟨lt_of_le_of_ne (hcu_eq ▸ hcu_lo) hne_lo.symm,
             lt_of_le_of_ne (hcu_eq ▸ hcu_hi) hne_hi⟩
          have hmem : b ∈ B_m.filter (fun b => c_crit b ∈ Set.Ioo a_lo a_hi) :=
            Finset.mem_filter.mpr ⟨hb, hb_ioo⟩
          rw [hEmp] at hmem
          exact Finset.notMem_empty b hmem
        have hHom := hGauss Γ₁_sub Γ₂_sub hΓ₁_s_sm (fun u s => hΓ_m_per _ s)
          hΓ₂_s_sm (fun _ t => hγ₂_per t) hDisj_sub
        have hat0 : (fun s => Γ₁_sub (0, s)) = fun s => Γ_m (a_lo, s) := by
          funext s; dsimp [Γ₁_sub]; ring_nf
        have hat1 : (fun s => Γ₁_sub (1, s)) = fun s => Γ_m (a_hi, s) := by
          funext s; dsimp [Γ₁_sub]; ring_nf
        rw [hat0, hat1] at hHom
        refine ⟨0, ?_⟩
        rw [hHom, sub_self, Int.cast_zero]
      | succ n ih =>
        intro a_lo a_hi ha0 halh ha1 hNoEnd hCard
        let S : Finset (Fin M) := B_m.filter (fun b => c_crit b ∈ Set.Ioo a_lo a_hi)
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; omega)
        obtain ⟨b₀, hb₀_S, hb₀_min⟩ := Finset.exists_min_image S c_crit hS_ne
        obtain ⟨hb₀_B, hb₀_ioo⟩ := Finset.mem_filter.mp hb₀_S
        let S' : Finset (Fin M) := S.erase b₀
        have hS'_card : S'.card = n := by
          dsimp [S', S]
          rw [Finset.card_erase_of_mem hb₀_S, hCard]
          rfl
        have hS'_gt : ∀ {b : Fin M}, b ∈ S' → c_crit b₀ < c_crit b := by
          intro b hb
          obtain ⟨hb_ne, hb_S⟩ := Finset.mem_erase.mp hb
          have hle := hb₀_min b hb_S
          have hne_c : c_crit b₀ ≠ c_crit b := fun hce =>
            hb_ne (hc_inj hb₀_B (Finset.mem_filter.mp hb_S).1 hce).symm
          exact lt_of_le_of_ne hle hne_c
        rcases S'.eq_empty_or_nonempty with hS'_emp | hS'_ne
        · apply hSingleJump hb₀_ioo.1 hb₀_ioo.2 hb₀_B
          intro c ⟨hc_lo, hc_hi⟩ s hs t ht hEq
          obtain ⟨b, hb_B, rfl, rfl, rfl⟩ :=
            hCollide ⟨le_trans ha0 hc_lo, le_trans hc_hi ha1⟩ hs ht hEq
          obtain ⟨hne_lo, hne_hi⟩ := hNoEnd b hb_B
          have hb_S : b ∈ S := Finset.mem_filter.mpr
            ⟨hb_B, lt_of_le_of_ne hc_lo hne_lo.symm, lt_of_le_of_ne hc_hi hne_hi⟩
          have hb_eq : b = b₀ := by
            by_contra hne
            have hmem : b ∈ S' := Finset.mem_erase.mpr ⟨hne, hb_S⟩
            rw [hS'_emp] at hmem
            exact Finset.notMem_empty b hmem
          subst hb_eq
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨b₁, hb₁_S', hb₁_min⟩ := Finset.exists_min_image S' c_crit hS'_ne
          have hb₀₁_lt : c_crit b₀ < c_crit b₁ := hS'_gt hb₁_S'
          have hb₁_hi : c_crit b₁ < a_hi :=
            (Finset.mem_filter.mp (Finset.mem_erase.mp hb₁_S').2).2.2
          let a_mid : ℝ := (c_crit b₀ + c_crit b₁) / 2
          have hmid_gt : c_crit b₀ < a_mid := by dsimp [a_mid]; linarith
          have hmid_lt : a_mid < c_crit b₁ := by dsimp [a_mid]; linarith
          have hNoMid : ∀ b ∈ B_m, c_crit b ≠ a_mid := by
            intro b hb hce
            have hb_S : b ∈ S := Finset.mem_filter.mpr
              ⟨hb, by linarith [hb₀_ioo.1], by linarith⟩
            by_cases hbb₀ : b = b₀
            · subst hbb₀; linarith
            · have hb_S' : b ∈ S' := Finset.mem_erase.mpr ⟨hbb₀, hb_S⟩
              have hle := hb₁_min b hb_S'
              linarith
          obtain ⟨sgn₀, hsgn₀⟩ := hSingleJump hb₀_ioo.1 hmid_gt hb₀_B (by
            intro c ⟨hc_lo, hc_hi⟩ s hs t ht hEq
            obtain ⟨b, hb_B, rfl, rfl, rfl⟩ :=
              hCollide ⟨le_trans ha0 hc_lo, by linarith⟩ hs ht hEq
            have hne_lo := (hNoEnd b hb_B).1
            have hne_mid := hNoMid b hb_B
            have hc_lt_mid : c_crit b < a_mid := lt_of_le_of_ne hc_hi hne_mid
            have hb_S : b ∈ S := Finset.mem_filter.mpr
              ⟨hb_B, lt_of_le_of_ne hc_lo hne_lo.symm, by linarith⟩
            have hb_eq : b = b₀ := by
              by_contra hne
              have hb_S' : b ∈ S' := Finset.mem_erase.mpr ⟨hne, hb_S⟩
              have hle := hb₁_min b hb_S'
              linarith
            subst hb_eq
            exact ⟨rfl, rfl, rfl⟩)
          have hFilter_eq : B_m.filter (fun b => c_crit b ∈ Set.Ioo a_mid a_hi) = S' := by
            ext b
            simp only [S', S, Finset.mem_filter, Finset.mem_erase, Set.mem_Ioo]
            constructor
            · rintro ⟨hb_B, hgt_mid, hlt_hi⟩
              refine ⟨?_, hb_B, by linarith [hb₀_ioo.1], hlt_hi⟩
              intro h_eq; subst h_eq; linarith
            · rintro ⟨hne, hb_B, hgt_lo, hlt_hi⟩
              have hb_S' : b ∈ S' :=
                Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hb_B, hgt_lo, hlt_hi⟩⟩
              have hle := hb₁_min b hb_S'
              exact ⟨hb_B, by linarith, hlt_hi⟩
          obtain ⟨w', hw'⟩ := ih a_mid a_hi
            (by linarith [hb₀_ioo.1]) (by linarith) ha1
            (fun b hb => ⟨hNoMid b hb, (hNoEnd b hb).2⟩)
            (by rw [hFilter_eq, hS'_card])
          refine ⟨w' + sgn₀, ?_⟩
          push_cast
          linarith

    obtain ⟨w_m, hw_m⟩ := hSub
      (B_m.filter (fun b => c_crit b ∈ Set.Ioo (0 : ℝ) 1)).card 0 1
      le_rfl zero_lt_one le_rfl
      (fun b hb => ⟨ne_of_gt (hc_in_01 hb).1, ne_of_lt (hc_in_01 hb).2⟩)
      rfl
    rw [hΓ_m_0, hΓ_m_1] at hw_m
    exact ⟨w_m, hw_m⟩

  
  have hTele : ∀ k : ℕ, k ≤ M →
      ∃ w : ℤ, gaussLinking (γ_k 0) γ₂ - gaussLinking (γ_k k) γ₂ = (w : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, by simp⟩
    | succ k ih =>
      intro hkM
      obtain ⟨w₁, hw₁⟩ := ih (by omega)
      obtain ⟨w₂, hw₂⟩ := hBumpStep ⟨k, hkM⟩
      refine ⟨w₁ + w₂, ?_⟩
      push_cast
      linarith

  obtain ⟨w₀, hw₀⟩ := hTele M le_rfl
  refine ⟨w₀, ?_⟩
  rw [hStageA]
  linarith [hLk_M]

