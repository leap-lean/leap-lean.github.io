import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pl_solid_torus_framing_twists (Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : R3 → R3)
    (hPL₁ : IsPLHomeoOn (plSolidTorus 1) (Ψ₁ '' plSolidTorus 1) Ψ₁ Ψ₁_inv)
    (hPL₂ : IsPLHomeoOn (plSolidTorus 1) (Ψ₂ '' plSolidTorus 1) Ψ₂ Ψ₂_inv)
    (ε₁ ε₂ m : ℤ) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ∃ F_core : R3 → R3,
      (∀ x ∈ Ψ₁ '' plSolidTorus (1 / 4), F_core x = Ψ₂ (modelTorusTwist ε₁ ε₂ m (Ψ₁_inv x))) ∧
      IsPiecewiseAffineMapOn (Ψ₁ '' plSolidTorus (1 / 4)) F_core ∧
      Set.InjOn F_core (Ψ₁ '' plSolidTorus (1 / 4)) ∧
      F_core '' (Ψ₁ '' plSolidTorus (1 / 4)) = Ψ₂ '' plSolidTorus (1 / 4) ∧
      F_core '' (Ψ₁ '' plTorusBdry (1 / 4)) = Ψ₂ '' plTorusBdry (1 / 4) ∧
      F_core '' (Ψ₁ '' plCoreSquare) = Ψ₂ '' plCoreSquare :=
by
  
  
  have hS1 :
      (∀ w₁ w₂ : ℝ, sqPerimParam (sqPerimCoord w₁ w₂).1 (sqPerimCoord w₁ w₂).2 = (w₁, w₂)) ∧
      (∀ w₁ w₂ : ℝ, (sqPerimCoord w₁ w₂).1 = max (|w₁|) (|w₂|)) ∧
      (∀ {r : ℝ}, 0 ≤ r → ∀ s : ℝ,
        (-(sqPerimParam r s).2, (sqPerimParam r s).1) = sqPerimParam r (s + 2 * r)) ∧
      (∀ t w₁ w₂ : ℝ,
        twist90SubBox 1 t (-w₂) w₁ =
          (-(twist90SubBox 1 t w₁ w₂).2, (twist90SubBox 1 t w₁ w₂).1)) ∧
      (∀ x : R3, reflectZ (plEastDehnTwistStep 1 (reflectZ x)) = plEastDehnTwistStep (-1) x) ∧
      (∀ x : R3, plEastDehnTwistStep (-1) (plEastDehnTwistStep 1 x) = x) ∧
      (∀ x : R3, plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) x) = x) ∧
      (∀ x : R3, plTorusDist (plEastDehnTwistStep 1 x) = plTorusDist x) ∧
      (∀ (ε₁' ε₂' m' : ℤ),
        Function.Bijective (modelTorusTwist ε₁' ε₂' m') ∧
        (∀ u : R3, plTorusDist (modelTorusTwist ε₁' ε₂' m' u) = plTorusDist u) ∧
        modelTorusTwist ε₁' ε₂' m' '' plSolidTorus (1 / 4) = plSolidTorus (1 / 4) ∧
        modelTorusTwist ε₁' ε₂' m' '' plTorusBdry (1 / 4) = plTorusBdry (1 / 4) ∧
        modelTorusTwist ε₁' ε₂' m' '' plCoreSquare = plCoreSquare) := by
    clear Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPL₁ hPL₂ ε₁ ε₂ m hε₁ hε₂
    have hParam_per : ∀ (r s : ℝ) (z : ℤ), sqPerimParam r (s + (z : ℝ) * (8 * r)) = sqPerimParam r s := by
      intro r s z
      dsimp only [sqPerimParam]
      by_cases hr : r ≤ 0
      · simp only [hr, ↓reduceIte]
      · have hr_pos : 0 < r := not_le.mp hr
        have hp_ne : 8 * r ≠ 0 := by linarith
        have hdiv : (s + (z : ℝ) * (8 * r)) / (8 * r) = s / (8 * r) + (z : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hp_ne]
        have hfl : Int.floor ((s + (z : ℝ) * (8 * r)) / (8 * r)) = Int.floor (s / (8 * r)) + z := by
          rw [hdiv, Int.floor_add_intCast]
        have hu_eq :
            (s + (z : ℝ) * (8 * r)) - 8 * r * (Int.floor ((s + (z : ℝ) * (8 * r)) / (8 * r)) : ℝ) =
              s - 8 * r * (Int.floor (s / (8 * r)) : ℝ) := by
          rw [hfl]; push_cast; ring
        simp only [hr, ↓reduceIte, hu_eq]
    have hParam_Ico : ∀ {r u : ℝ}, 0 < r → 0 ≤ u → u < 8 * r →
        sqPerimParam r u =
          if u < 2 * r then (r, -r + u)
          else if u < 4 * r then (3 * r - u, r)
          else if u < 6 * r then (-r, 5 * r - u)
          else (-7 * r + u, -r) := by
      intro r u hr hu0 hu8
      have hnr : ¬ r ≤ 0 := not_le.mpr hr
      have hp_pos : 0 < 8 * r := by linarith
      have hfl : Int.floor (u / (8 * r)) = 0 := by
        rw [Int.floor_eq_iff]
        simp only [Int.cast_zero, zero_add]
        exact ⟨div_nonneg hu0 (le_of_lt hp_pos), (div_lt_one hp_pos).mpr hu8⟩
      have hu_sub : u - 8 * r * (Int.floor (u / (8 * r)) : ℝ) = u := by
        rw [hfl]; norm_num
      simp only [sqPerimParam, hnr, ↓reduceIte, hu_sub]
    have hParam_mod : ∀ {r : ℝ} (s : ℝ), 0 < r →
        let u := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
        0 ≤ u ∧ u < 8 * r ∧ sqPerimParam r s = sqPerimParam r u := by
      intro r s hr
      have hp_pos : 0 < 8 * r := by linarith
      have h1 : (Int.floor (s / (8 * r)) : ℝ) * (8 * r) ≤ s :=
        (le_div_iff₀ hp_pos).mp (Int.floor_le (s / (8 * r)))
      have h2 : s < ((Int.floor (s / (8 * r)) : ℝ) + 1) * (8 * r) :=
        (div_lt_iff₀ hp_pos).mp (Int.lt_floor_add_one (s / (8 * r)))
      refine ⟨by linarith, by linarith, ?_⟩
      have hs_eq : (s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)) +
          (Int.floor (s / (8 * r)) : ℝ) * (8 * r) = s := by ring
      conv_lhs => rw [← hs_eq]
      exact hParam_per r _ (Int.floor (s / (8 * r)))
    have hParam_norm : ∀ {r : ℝ}, 0 ≤ r → ∀ s : ℝ,
        max (|(sqPerimParam r s).1|) (|(sqPerimParam r s).2|) = r := by
      intro r hr s
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [sqPerimParam]
      · obtain ⟨hu0, hu8, heq⟩ := hParam_mod s hr_pos
        rw [heq, hParam_Ico hr_pos hu0 hu8]
        split_ifs with c1 c2 c3
        · dsimp only; rw [abs_of_pos hr_pos]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · dsimp only; rw [abs_of_pos hr_pos]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · dsimp only; rw [abs_neg, abs_of_pos hr_pos]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · dsimp only; rw [abs_neg, abs_of_pos hr_pos]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hCoord_fst : ∀ w₁ w₂ : ℝ, (sqPerimCoord w₁ w₂).1 = max (|w₁|) (|w₂|) := by
      intro w₁ w₂
      unfold sqPerimCoord
      dsimp only
      split_ifs with h0 <;> simp [h0]
    have hParam_coord : ∀ w₁ w₂ : ℝ,
        sqPerimParam (sqPerimCoord w₁ w₂).1 (sqPerimCoord w₁ w₂).2 = (w₁, w₂) := by
      intro w₁ w₂
      let r : ℝ := max (|w₁|) (|w₂|)
      have hr0 : 0 ≤ r := le_trans (abs_nonneg w₁) (le_max_left _ _)
      by_cases hz : r = 0
      · have hw1 : w₁ = 0 := abs_nonpos_iff.mp (hz ▸ le_max_left (|w₁|) (|w₂|))
        have hw2 : w₂ = 0 := abs_nonpos_iff.mp (hz ▸ le_max_right (|w₁|) (|w₂|))
        subst hw1 hw2
        simp [sqPerimCoord, sqPerimParam]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hz)
        rcases abs_le.mp (le_max_left (|w₁|) (|w₂|)) with ⟨hw1_lo, hw1_hi⟩
        rcases abs_le.mp (le_max_right (|w₁|) (|w₂|)) with ⟨hw2_lo, hw2_hi⟩
        change sqPerimParam
          (if r = 0 then (0 : ℝ × ℝ)
           else if w₁ = r ∧ w₂ < r then (r, r + w₂)
           else if w₂ = r ∧ -r < w₁ then (r, 3 * r - w₁)
           else if w₁ = -r ∧ -r < w₂ then (r, 5 * r - w₂)
           else (r, 7 * r + w₁)).1
          (if r = 0 then (0 : ℝ × ℝ)
           else if w₁ = r ∧ w₂ < r then (r, r + w₂)
           else if w₂ = r ∧ -r < w₁ then (r, 3 * r - w₁)
           else if w₁ = -r ∧ -r < w₂ then (r, 5 * r - w₂)
           else (r, 7 * r + w₁)).2 = (w₁, w₂)
        simp only [hz, ↓reduceIte]
        split_ifs with h1 h2 h3
        · dsimp only
          rw [hParam_Ico hr_pos (by linarith [h1.1]) (by linarith [h1.2])]
          have hc : r + w₂ < 2 * r := by linarith [h1.2]
          simp only [hc, ↓reduceIte]
          exact Prod.ext h1.1.symm (by ring)
        · dsimp only
          rw [hParam_Ico hr_pos (by linarith) (by linarith [h2.2])]
          have hc1 : ¬ (3 * r - w₁ < 2 * r) := by linarith
          have hc2 : 3 * r - w₁ < 4 * r := by linarith [h2.2]
          simp only [hc1, hc2, ↓reduceIte]
          exact Prod.ext (by ring) h2.1.symm
        · dsimp only
          rw [hParam_Ico hr_pos (by linarith) (by linarith [h3.2])]
          have hc1 : ¬ (5 * r - w₂ < 2 * r) := by linarith
          have hc2 : ¬ (5 * r - w₂ < 4 * r) := by linarith
          have hc3 : 5 * r - w₂ < 6 * r := by linarith [h3.2]
          simp only [hc1, hc2, hc3, ↓reduceIte]
          exact Prod.ext h3.1.symm (by ring)
        · dsimp only
          have hw2_ne_r : w₂ ≠ r := by
            intro heq
            have hw1_le : w₁ ≤ -r := not_lt.mp (fun hlt => h2 ⟨heq, hlt⟩)
            have hw1_eq : w₁ = -r := le_antisymm hw1_le hw1_lo
            exact h3 ⟨hw1_eq, by linarith⟩
          have hw2_lt : w₂ < r := lt_of_le_of_ne hw2_hi hw2_ne_r
          have hw1_ne_r : w₁ ≠ r := fun heq => h1 ⟨heq, hw2_lt⟩
          have hw1_lt : w₁ < r := lt_of_le_of_ne hw1_hi hw1_ne_r
          have hw2_eq : w₂ = -r := by
            rcases max_choice (|w₁|) (|w₂|) with h_abs1 | h_abs2
            · have h_abs1' : |w₁| = r := h_abs1.symm
              rcases (abs_eq (le_of_lt hr_pos)).mp h_abs1' with hpos | hneg
              · exact absurd hpos hw1_ne_r
              · exact le_antisymm (not_lt.mp (fun hlt => h3 ⟨hneg, hlt⟩)) hw2_lo
            · have h_abs2' : |w₂| = r := h_abs2.symm
              rcases (abs_eq (le_of_lt hr_pos)).mp h_abs2' with hpos | hneg
              · exact absurd hpos hw2_ne_r
              · exact hneg
          rw [hParam_Ico hr_pos (by linarith) (by linarith)]
          have hc1 : ¬ (7 * r + w₁ < 2 * r) := by linarith
          have hc2 : ¬ (7 * r + w₁ < 4 * r) := by linarith
          have hc3 : ¬ (7 * r + w₁ < 6 * r) := by linarith
          simp only [hc1, hc2, hc3, ↓reduceIte]
          exact Prod.ext (by ring) hw2_eq.symm
    have hCoord_param : ∀ {r : ℝ}, 0 < r → ∀ s : ℝ,
        sqPerimCoord (sqPerimParam r s).1 (sqPerimParam r s).2 =
          (r, s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)) := by
      intro r hr s
      obtain ⟨hu0, hu8, heq⟩ := hParam_mod s hr
      set u := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
      rw [heq]
      have hnz : r ≠ 0 := ne_of_gt hr
      rw [hParam_Ico hr hu0 hu8]
      by_cases c1 : u < 2 * r
      · simp only [c1, ↓reduceIte]
        unfold sqPerimCoord; dsimp only
        have hm : max (|r|) (|-r + u|) = r := by
          rw [abs_of_pos hr]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        have b1 : r = r ∧ -r + u < r := ⟨rfl, by linarith⟩
        simp only [hm, hnz, b1, and_self, ↓reduceIte]
        exact Prod.ext rfl (by ring)
      · by_cases c2 : u < 4 * r
        · simp only [c1, c2, ↓reduceIte]
          unfold sqPerimCoord; dsimp only
          have hm : max (|3 * r - u|) (|r|) = r := by
            rw [abs_of_pos hr]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          have nb1 : ¬ (3 * r - u = r ∧ r < r) := fun h => lt_irrefl r h.2
          have b2 : r = r ∧ -r < 3 * r - u := ⟨rfl, by linarith⟩
          simp only [hm, hnz, nb1, b2, and_self, ↓reduceIte]
          exact Prod.ext rfl (by ring)
        · by_cases c3 : u < 6 * r
          · simp only [c1, c2, c3, ↓reduceIte]
            unfold sqPerimCoord; dsimp only
            have hm : max (|-r|) (|5 * r - u|) = r := by
              rw [abs_neg, abs_of_pos hr]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
            have nb1 : ¬ (-r = r ∧ 5 * r - u < r) := fun h => by linarith [h.1]
            have nb2 : ¬ (5 * r - u = r ∧ -r < -r) := fun h => lt_irrefl (-r) h.2
            have b3 : -r = -r ∧ -r < 5 * r - u := ⟨rfl, by linarith⟩
            simp only [hm, hnz, nb1, nb2, b3, and_self, ↓reduceIte]
            exact Prod.ext rfl (by ring)
          · simp only [c1, c2, c3, ↓reduceIte]
            unfold sqPerimCoord; dsimp only
            have hm : max (|-7 * r + u|) (|-r|) = r := by
              rw [abs_neg, abs_of_pos hr]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
            have nb1 : ¬ (-7 * r + u = r ∧ -r < r) := fun h => by linarith [h.1]
            have nb2 : ¬ (-r = r ∧ -r < -7 * r + u) := fun h => by linarith [h.1]
            have nb3 : ¬ (-7 * r + u = -r ∧ -r < -r) := fun h => lt_irrefl (-r) h.2
            simp only [hm, hnz, nb1, nb2, nb3, ↓reduceIte]
            exact Prod.ext rfl (by ring)
    have hCoord_param_shift : ∀ {r : ℝ}, 0 ≤ r → ∀ (s δ : ℝ),
        sqPerimParam (sqPerimCoord (sqPerimParam r s).1 (sqPerimParam r s).2).1
          ((sqPerimCoord (sqPerimParam r s).1 (sqPerimParam r s).2).2 + δ) =
        sqPerimParam r (s + δ) := by
      intro r hr s δ
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [sqPerimParam, sqPerimCoord]
      · rw [hCoord_param hr_pos s]
        dsimp only
        have heq : (s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)) + δ =
            (s + δ) + ((-Int.floor (s / (8 * r)) : ℤ) : ℝ) * (8 * r) := by push_cast; ring
        rw [heq, hParam_per]
    have hParam_rot_pos : ∀ {r : ℝ}, 0 ≤ r → ∀ s : ℝ,
        (-(sqPerimParam r s).2, (sqPerimParam r s).1) = sqPerimParam r (s + 2 * r) := by
      intro r hr s
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [sqPerimParam]
      · obtain ⟨hu0, hu8, heq⟩ := hParam_mod s hr_pos
        set u := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
        have heq2 : sqPerimParam r (s + 2 * r) = sqPerimParam r (u + 2 * r) := by
          have hs : s + 2 * r = (u + 2 * r) + (Int.floor (s / (8 * r)) : ℝ) * (8 * r) := by
            dsimp only [u]; ring
          rw [hs, hParam_per]
        rw [heq, heq2, hParam_Ico hr_pos hu0 hu8]
        split_ifs with c1 c2 c3
        · dsimp only
          rw [hParam_Ico hr_pos (by linarith) (by linarith)]
          have d1 : ¬ (u + 2 * r < 2 * r) := by linarith
          have d2 : u + 2 * r < 4 * r := by linarith
          simp only [d1, d2, ↓reduceIte]
          exact Prod.ext (by ring) rfl
        · dsimp only
          rw [hParam_Ico hr_pos (by linarith) (by linarith)]
          have d1 : ¬ (u + 2 * r < 2 * r) := by linarith
          have d2 : ¬ (u + 2 * r < 4 * r) := by linarith
          have d3 : u + 2 * r < 6 * r := by linarith
          simp only [d1, d2, d3, ↓reduceIte]
          exact Prod.ext rfl (by ring)
        · dsimp only
          rw [hParam_Ico hr_pos (by linarith) (by linarith)]
          have d1 : ¬ (u + 2 * r < 2 * r) := by linarith
          have d2 : ¬ (u + 2 * r < 4 * r) := by linarith
          have d3 : ¬ (u + 2 * r < 6 * r) := by linarith
          simp only [d1, d2, d3, ↓reduceIte]
          exact Prod.ext (by ring) rfl
        · dsimp only
          have hper : sqPerimParam r (u + 2 * r) = sqPerimParam r (u - 6 * r) := by
            have hs : u + 2 * r = (u - 6 * r) + ((1 : ℤ) : ℝ) * (8 * r) := by norm_num; ring
            rw [hs, hParam_per]
          rw [hper, hParam_Ico hr_pos (by linarith) (by linarith)]
          have d1 : u - 6 * r < 2 * r := by linarith
          simp only [d1, ↓reduceIte]
          exact Prod.ext (by ring) (by ring)
    have hParam_rot_neg : ∀ {r : ℝ}, 0 ≤ r → ∀ s : ℝ,
        ((sqPerimParam r s).2, -(sqPerimParam r s).1) = sqPerimParam r (s - 2 * r) := by
      intro r hr s
      have h1 := hParam_rot_pos hr (s - 2 * r)
      have h2 : s - 2 * r + 2 * r = s := by ring
      rw [h2] at h1
      have hfst := congr_arg Prod.fst h1
      have hsnd := congr_arg Prod.snd h1
      dsimp only at hfst hsnd
      exact Prod.ext (by linarith) (by linarith)
    have hParam_refl : ∀ {r : ℝ}, 0 ≤ r → ∀ s : ℝ,
        ((sqPerimParam r s).1, -(sqPerimParam r s).2) = sqPerimParam r (2 * r - s) := by
      intro r hr s
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [sqPerimParam]
      · obtain ⟨hu0, hu8, heq⟩ := hParam_mod s hr_pos
        set u := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
        have heq_r : sqPerimParam r (2 * r - s) = sqPerimParam r (2 * r - u) := by
          have hs : 2 * r - s = (2 * r - u) + ((-Int.floor (s / (8 * r)) : ℤ) : ℝ) * (8 * r) := by
            dsimp only [u]; push_cast; ring
          rw [hs, hParam_per]
        rw [heq, heq_r, hParam_Ico hr_pos hu0 hu8]
        split_ifs with c1 c2 c3
        · dsimp only
          rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
          · rw [← hu_zero]
            have h20 : (2 * r - 0 : ℝ) = 2 * r := by ring
            rw [h20, hParam_Ico hr_pos (by linarith) (by linarith)]
            have d1 : ¬ (2 * r < 2 * r) := lt_irrefl _
            have d2 : 2 * r < 4 * r := by linarith
            simp only [d1, d2, ↓reduceIte]
            exact Prod.ext (by ring) (by ring)
          · rw [hParam_Ico hr_pos (by linarith) (by linarith)]
            have d1 : 2 * r - u < 2 * r := by linarith
            simp only [d1, ↓reduceIte]
            exact Prod.ext rfl (by ring)
        · dsimp only
          have hu2 : 2 * r ≤ u := not_lt.mp c1
          rcases eq_or_lt_of_le hu2 with hu_eq2 | hu_gt2
          · rw [← hu_eq2]
            have h0 : 2 * r - 2 * r = 0 := by ring
            rw [h0, hParam_Ico hr_pos le_rfl (by linarith)]
            simp only [show (0 : ℝ) < 2 * r by linarith, ↓reduceIte]
            exact Prod.ext (by ring) (by ring)
          · have hper : sqPerimParam r (2 * r - u) = sqPerimParam r (10 * r - u) := by
              have hs : 10 * r - u = (2 * r - u) + ((1 : ℤ) : ℝ) * (8 * r) := by norm_num; ring
              rw [hs, hParam_per]
            rw [hper, hParam_Ico hr_pos (by linarith) (by linarith)]
            have d1 : ¬ (10 * r - u < 2 * r) := by linarith
            have d2 : ¬ (10 * r - u < 4 * r) := by linarith
            have d3 : ¬ (10 * r - u < 6 * r) := by linarith
            simp only [d1, d2, d3, ↓reduceIte]
            exact Prod.ext (by ring) rfl
        · dsimp only
          have hu4 : 4 * r ≤ u := not_lt.mp c2
          have hper : sqPerimParam r (2 * r - u) = sqPerimParam r (10 * r - u) := by
            have hs : 10 * r - u = (2 * r - u) + ((1 : ℤ) : ℝ) * (8 * r) := by norm_num; ring
            rw [hs, hParam_per]
          rw [hper, hParam_Ico hr_pos (by linarith) (by linarith)]
          rcases eq_or_lt_of_le hu4 with hu_eq4 | hu_gt4
          · rw [← hu_eq4]
            have d1 : ¬ (10 * r - 4 * r < 2 * r) := by linarith
            have d2 : ¬ (10 * r - 4 * r < 4 * r) := by linarith
            have d3 : ¬ (10 * r - 4 * r < 6 * r) := by linarith
            simp only [d1, d2, d3, ↓reduceIte]
            exact Prod.ext (by ring) (by ring)
          · have d1 : ¬ (10 * r - u < 2 * r) := by linarith
            have d2 : ¬ (10 * r - u < 4 * r) := by linarith
            have d3 : 10 * r - u < 6 * r := by linarith
            simp only [d1, d2, d3, ↓reduceIte]
            exact Prod.ext rfl (by ring)
        · dsimp only
          have hu6 : 6 * r ≤ u := not_lt.mp c3
          have hper : sqPerimParam r (2 * r - u) = sqPerimParam r (10 * r - u) := by
            have hs : 10 * r - u = (2 * r - u) + ((1 : ℤ) : ℝ) * (8 * r) := by norm_num; ring
            rw [hs, hParam_per]
          rw [hper, hParam_Ico hr_pos (by linarith) (by linarith)]
          rcases eq_or_lt_of_le hu6 with hu_eq6 | hu_gt6
          · rw [← hu_eq6]
            have d1 : ¬ (10 * r - 6 * r < 2 * r) := by linarith
            have d2 : ¬ (10 * r - 6 * r < 4 * r) := by linarith
            have d3 : 10 * r - 6 * r < 6 * r := by linarith
            simp only [d1, d2, d3, ↓reduceIte]
            exact Prod.ext (by ring) (by ring)
          · have d1 : ¬ (10 * r - u < 2 * r) := by linarith
            have d2 : 10 * r - u < 4 * r := by linarith
            simp only [d1, d2, ↓reduceIte]
            exact Prod.ext (by ring) (by ring)
    have hTwist_rot : ∀ t w₁ w₂ : ℝ,
        twist90SubBox 1 t (-w₂) w₁ =
          (-(twist90SubBox 1 t w₁ w₂).2, (twist90SubBox 1 t w₁ w₂).1) := by
      intro t w₁ w₂
      let r := (sqPerimCoord w₁ w₂).1
      let s := (sqPerimCoord w₁ w₂).2
      have hr_eq : r = max (|w₁|) (|w₂|) := hCoord_fst w₁ w₂
      have hr0 : 0 ≤ r := hr_eq ▸ le_trans (abs_nonneg w₁) (le_max_left _ _)
      have hw : sqPerimParam r s = (w₁, w₂) := hParam_coord w₁ w₂
      have hrot_w : (-w₂, w₁) = sqPerimParam r (s + 2 * r) := by
        have h := hParam_rot_pos hr0 s
        rwa [hw] at h
      have hr_rot : (sqPerimCoord (-w₂) w₁).1 = r := by
        rw [hCoord_fst, hr_eq, abs_neg, max_comm]
      unfold twist90SubBox
      dsimp only
      rw [one_mul, one_mul]
      set delta := max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
      have hdelta_eq : max (0 : ℝ) (min (2 * (sqPerimCoord (-w₂) w₁).1) (2 * t + (sqPerimCoord (-w₂) w₁).1 - 1)) = delta := by
        rw [hr_rot]
      rw [hdelta_eq]
      have hlhs : sqPerimParam (sqPerimCoord (-w₂) w₁).1 ((sqPerimCoord (-w₂) w₁).2 + delta) =
          sqPerimParam r ((s + 2 * r) + delta) := by
        have h1 : (-w₂) = (sqPerimParam r (s + 2 * r)).1 := congr_arg Prod.fst hrot_w
        have h2 : w₁ = (sqPerimParam r (s + 2 * r)).2 := congr_arg Prod.snd hrot_w
        conv_lhs => rw [h1, h2]
        exact hCoord_param_shift hr0 (s + 2 * r) delta
      rw [hlhs, hParam_rot_pos hr0 (s + delta)]
      exact congr_arg (sqPerimParam r) (by ring)
    have hIter_pos : ∀ (k : ℕ) {r : ℝ}, 0 ≤ r → ∀ z : ℝ,
        (((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (sqPerimParam r z)) =
          sqPerimParam r (z + 2 * (k : ℝ) * r) := by
      intro k
      induction k with
      | zero => intro r _ z; simp
      | succ k ih =>
        intro r hr z
        rw [Function.iterate_succ_apply', ih hr z, hParam_rot_pos hr]
        exact congr_arg (sqPerimParam r) (by push_cast; ring)
    have hIter_neg : ∀ (k : ℕ) {r : ℝ}, 0 ≤ r → ∀ z : ℝ,
        (((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (sqPerimParam r z)) =
          sqPerimParam r (z - 2 * (k : ℝ) * r) := by
      intro k
      induction k with
      | zero => intro r _ z; simp
      | succ k ih =>
        intro r hr z
        rw [Function.iterate_succ_apply', ih hr z, hParam_rot_neg hr]
        exact congr_arg (sqPerimParam r) (by push_cast; ring)
    have hSubBox_pos : ∀ (k : ℕ) (t w₁ w₂ : ℝ),
        let r := (sqPerimCoord w₁ w₂).1
        let s := (sqPerimCoord w₁ w₂).2
        let delta := max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        let base := ((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (w₁, w₂)
        twist90SubBox 1 t base.1 base.2 = sqPerimParam r (s + (2 * (k : ℝ) * r + delta)) := by
      intro k t w₁ w₂
      let r := (sqPerimCoord w₁ w₂).1
      let s := (sqPerimCoord w₁ w₂).2
      have hr0 : 0 ≤ r := by
        dsimp only [r]; rw [hCoord_fst]; exact le_trans (abs_nonneg w₁) (le_max_left _ _)
      have hw : (w₁, w₂) = sqPerimParam r s := (hParam_coord w₁ w₂).symm
      have hbase : ((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (w₁, w₂) = sqPerimParam r (s + 2 * (k : ℝ) * r) := by
        conv_lhs => rw [hw]
        exact hIter_pos k hr0 s
      dsimp only
      rw [hbase]
      unfold twist90SubBox
      dsimp only
      have hr_base : (sqPerimCoord (sqPerimParam r (s + 2 * (k : ℝ) * r)).1
          (sqPerimParam r (s + 2 * (k : ℝ) * r)).2).1 = r := by
        rw [hCoord_fst, hParam_norm hr0]
      have hsh := hCoord_param_shift hr0 (s + 2 * (k : ℝ) * r) (max 0 (min (2 * r) (2 * t + r - 1)))
      rw [one_mul, hr_base]
      rw [hr_base] at hsh
      rw [hsh]
      exact congr_arg (sqPerimParam r) (by ring)
    have hSubBox_neg : ∀ (k : ℕ) (t w₁ w₂ : ℝ),
        let r := (sqPerimCoord w₁ w₂).1
        let s := (sqPerimCoord w₁ w₂).2
        let delta := max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        let base := ((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (w₁, w₂)
        twist90SubBox (-1) t base.1 base.2 = sqPerimParam r (s - (2 * (k : ℝ) * r + delta)) := by
      intro k t w₁ w₂
      let r := (sqPerimCoord w₁ w₂).1
      let s := (sqPerimCoord w₁ w₂).2
      have hr0 : 0 ≤ r := by
        dsimp only [r]; rw [hCoord_fst]; exact le_trans (abs_nonneg w₁) (le_max_left _ _)
      have hw : (w₁, w₂) = sqPerimParam r s := (hParam_coord w₁ w₂).symm
      have hbase : ((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (w₁, w₂) = sqPerimParam r (s - 2 * (k : ℝ) * r) := by
        conv_lhs => rw [hw]
        exact hIter_neg k hr0 s
      dsimp only
      rw [hbase]
      unfold twist90SubBox
      dsimp only
      have hr_base : (sqPerimCoord (sqPerimParam r (s - 2 * (k : ℝ) * r)).1
          (sqPerimParam r (s - 2 * (k : ℝ) * r)).2).1 = r := by
        rw [hCoord_fst, hParam_norm hr0]
      have hneg_mul : ∀ d : ℝ, (-1 : ℝ) * d = -d := fun d => by ring
      have hsh := hCoord_param_shift hr0 (s - 2 * (k : ℝ) * r) (-max 0 (min (2 * r) (2 * t + r - 1)))
      rw [hneg_mul, hr_base]
      rw [hr_base] at hsh
      rw [hsh]
      exact congr_arg (sqPerimParam r) (by ring)
    let B_east : Set R3 :=
      {x : R3 | 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4}
    have hRefl_coords : ∀ x : R3, (reflectZ x) 0 = x 0 ∧ (reflectZ x) 1 = x 1 ∧ (reflectZ x) 2 = -x 2 :=
      fun _ => ⟨rfl, rfl, rfl⟩
    have hRefl_inv : ∀ x : R3, reflectZ (reflectZ x) = x := by
      intro x; ext i; fin_cases i <;> simp [reflectZ]
    have hStep_pos_Beast : ∀ x ∈ B_east,
        let w₁ := 4 * (x 0 - 2)
        let w₂ := 4 * x 2
        let r := (sqPerimCoord w₁ w₂).1
        let s := (sqPerimCoord w₁ w₂).2
        let u := 2 * (x 1 + 1)
        let k := min 3 (Int.floor u).toNat
        let t := u - (k : ℝ)
        let theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        let out := sqPerimParam r (s + theta)
        plEastDehnTwistStep 1 x = BraidClosure.mkR3 (2 + out.1 / 4) (x 1) (out.2 / 4) ∧
        plEastDehnTwistStep 1 x ∈ B_east := by
      intro x hx
      have hcond : 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4 := hx
      have hstepFn : (fun p : ℝ × ℝ => if (1 : ℝ) ≥ 0 then (-p.2, p.1) else (p.2, -p.1)) =
          (fun p : ℝ × ℝ => (-p.2, p.1)) := by
        funext p; norm_num
      have hEq : plEastDehnTwistStep 1 x =
          let w₁ := 4 * (x 0 - 2)
          let w₂ := 4 * x 2
          let r := (sqPerimCoord w₁ w₂).1
          let s := (sqPerimCoord w₁ w₂).2
          let u := 2 * (x 1 + 1)
          let k := min 3 (Int.floor u).toNat
          let t := u - (k : ℝ)
          let theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
          let out := sqPerimParam r (s + theta)
          BraidClosure.mkR3 (2 + out.1 / 4) (x 1) (out.2 / 4) := by
        unfold plEastDehnTwistStep
        simp only [hcond, and_self, ↓reduceIte, hstepFn]
        rw [hSubBox_pos]
      refine ⟨hEq, ?_⟩
      rw [hEq]
      set w₁ := 4 * (x 0 - 2)
      set w₂ := 4 * x 2
      set r := (sqPerimCoord w₁ w₂).1
      set s := (sqPerimCoord w₁ w₂).2
      set u := 2 * (x 1 + 1)
      set k := min 3 (Int.floor u).toNat
      set t := u - (k : ℝ)
      set theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
      set out := sqPerimParam r (s + theta)
      have hr_eq : r = max (|w₁|) (|w₂|) := hCoord_fst w₁ w₂
      have hr0 : 0 ≤ r := hr_eq ▸ le_trans (abs_nonneg w₁) (le_max_left _ _)
      have hr1 : r ≤ 1 := by
        rw [hr_eq]
        exact max_le (abs_le.mpr ⟨by linarith [hcond.1], by linarith [hcond.2.1]⟩)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hcond.2.2.2.2])
      have hout_norm : max (|out.1|) (|out.2|) = r := hParam_norm hr0 (s + theta)
      have ho1 : |out.1| ≤ 1 := le_trans (le_max_left _ _) (hout_norm.le.trans hr1)
      have ho2 : |out.2| ≤ 1 := le_trans (le_max_right _ _) (hout_norm.le.trans hr1)
      rcases abs_le.mp ho1 with ⟨ho1_lo, ho1_hi⟩
      rcases abs_le.mp ho2 with ⟨ho2_lo, ho2_hi⟩
      change 7 / 4 ≤ 2 + out.1 / 4 ∧ 2 + out.1 / 4 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |out.2 / 4| ≤ 1 / 4
      exact ⟨by linarith, by linarith, hcond.2.2.1, hcond.2.2.2.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hStep_neg_Beast : ∀ x ∈ B_east,
        let w₁ := 4 * (x 0 - 2)
        let w₂ := 4 * x 2
        let r := (sqPerimCoord w₁ w₂).1
        let s := (sqPerimCoord w₁ w₂).2
        let u := 2 * (x 1 + 1)
        let k := min 3 (Int.floor u).toNat
        let t := u - (k : ℝ)
        let theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        let out := sqPerimParam r (s - theta)
        plEastDehnTwistStep (-1) x = BraidClosure.mkR3 (2 + out.1 / 4) (x 1) (out.2 / 4) := by
      intro x hx
      have hcond : 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4 := hx
      have hstepFn : (fun p : ℝ × ℝ => if (-1 : ℝ) ≥ 0 then (-p.2, p.1) else (p.2, -p.1)) =
          (fun p : ℝ × ℝ => (p.2, -p.1)) := by
        funext p; norm_num
      unfold plEastDehnTwistStep
      simp only [hcond, and_self, ↓reduceIte, hstepFn]
      rw [hSubBox_neg]
    have hConj : ∀ x : R3, reflectZ (plEastDehnTwistStep 1 (reflectZ x)) = plEastDehnTwistStep (-1) x := by
      intro x
      by_cases hx : x ∈ B_east
      · have hrx : reflectZ x ∈ B_east := by
          rcases hx with ⟨h0a, h0b, h1a, h1b, h2⟩
          exact ⟨h0a, h0b, h1a, h1b, by change |-x 2| ≤ 1 / 4; rwa [abs_neg]⟩
        rw [(hStep_pos_Beast (reflectZ x) hrx).1, hStep_neg_Beast x hx]
        have hrc := hRefl_coords x
        rw [hrc.1, hrc.2.1, hrc.2.2]
        set w₁ := 4 * (x 0 - 2)
        set w₂ := 4 * x 2
        have hw2_neg : 4 * (-x 2) = -w₂ := by dsimp only [w₂]; ring
        rw [hw2_neg]
        set r := (sqPerimCoord w₁ w₂).1
        set s := (sqPerimCoord w₁ w₂).2
        have hr_eq : r = max (|w₁|) (|w₂|) := hCoord_fst w₁ w₂
        have hr0 : 0 ≤ r := hr_eq ▸ le_trans (abs_nonneg w₁) (le_max_left _ _)
        have hr_neg : (sqPerimCoord w₁ (-w₂)).1 = r := by
          rw [hCoord_fst, hr_eq, abs_neg]
        rw [hr_neg]
        set u := 2 * (x 1 + 1)
        set k := min 3 (Int.floor u).toNat
        set t := u - (k : ℝ)
        set theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        have hw_refl : (w₁, -w₂) = sqPerimParam r (2 * r - s) := by
          have h := hParam_refl hr0 s
          rwa [hParam_coord w₁ w₂] at h
        have hout_refl : sqPerimParam r ((sqPerimCoord w₁ (-w₂)).2 + theta) =
            sqPerimParam r ((2 * r - s) + theta) := by
          have h1 : w₁ = (sqPerimParam r (2 * r - s)).1 := congr_arg Prod.fst hw_refl
          have h2 : (-w₂) = (sqPerimParam r (2 * r - s)).2 := congr_arg Prod.snd hw_refl
          have hsh := hCoord_param_shift hr0 (2 * r - s) theta
          rw [← h1, ← h2, hr_neg] at hsh
          exact hsh
        rw [hout_refl]
        set out_pos := sqPerimParam r (2 * r - s + theta)
        set out_neg := sqPerimParam r (s - theta)
        have hrefl2 : (out_pos.1, -out_pos.2) = out_neg := by
          have h := hParam_refl hr0 (2 * r - s + theta)
          have harg : 2 * r - (2 * r - s + theta) = s - theta := by ring
          rwa [harg] at h
        have ho1 : out_pos.1 = out_neg.1 := by
          change (out_pos.1, -out_pos.2).1 = out_neg.1
          exact congr_arg Prod.fst hrefl2
        have ho2 : -out_pos.2 = out_neg.2 := by
          change (out_pos.1, -out_pos.2).2 = out_neg.2
          exact congr_arg Prod.snd hrefl2
        ext i
        fin_cases i
        · change 2 + out_pos.1 / 4 = 2 + out_neg.1 / 4; rw [ho1]
        · rfl
        · change -(out_pos.2 / 4) = out_neg.2 / 4; linarith
      · have hnrx : ¬ (7 / 4 ≤ (reflectZ x) 0 ∧ (reflectZ x) 0 ≤ 9 / 4 ∧ -1 ≤ (reflectZ x) 1 ∧ (reflectZ x) 1 ≤ 1 ∧ |(reflectZ x) 2| ≤ 1 / 4) := by
          intro hrx
          rcases hrx with ⟨h0a, h0b, h1a, h1b, h2⟩
          have h2' : |x 2| ≤ 1 / 4 := by
            have h := h2; change |-x 2| ≤ 1 / 4 at h; rwa [abs_neg] at h
          exact hx ⟨h0a, h0b, h1a, h1b, h2'⟩
        have hx' : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) := hx
        have h1 : plEastDehnTwistStep 1 (reflectZ x) = reflectZ x := by
          unfold plEastDehnTwistStep; simp only [hnrx, ↓reduceIte]
        have h2 : plEastDehnTwistStep (-1) x = x := by
          unfold plEastDehnTwistStep; simp only [hx', ↓reduceIte]
        rw [h1, h2, hRefl_inv]
    have hInv_left : ∀ x : R3, plEastDehnTwistStep (-1) (plEastDehnTwistStep 1 x) = x := by
      intro x
      by_cases hx : x ∈ B_east
      · obtain ⟨hy_eq, hy_mem⟩ := hStep_pos_Beast x hx
        rw [hStep_neg_Beast (plEastDehnTwistStep 1 x) hy_mem]
        set w₁ := 4 * (x 0 - 2)
        set w₂ := 4 * x 2
        set r := (sqPerimCoord w₁ w₂).1
        set s := (sqPerimCoord w₁ w₂).2
        set u := 2 * (x 1 + 1)
        set k := min 3 (Int.floor u).toNat
        set t := u - (k : ℝ)
        set theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        set out := sqPerimParam r (s + theta)
        have hy0 : (plEastDehnTwistStep 1 x) 0 = 2 + out.1 / 4 := by rw [hy_eq]; rfl
        have hy1 : (plEastDehnTwistStep 1 x) 1 = x 1 := by rw [hy_eq]; rfl
        have hy2 : (plEastDehnTwistStep 1 x) 2 = out.2 / 4 := by rw [hy_eq]; rfl
        have hw1' : 4 * ((plEastDehnTwistStep 1 x) 0 - 2) = out.1 := by rw [hy0]; ring
        have hw2' : 4 * (plEastDehnTwistStep 1 x) 2 = out.2 := by rw [hy2]; ring
        have hr0 : 0 ≤ r := by
          dsimp only [r]; rw [hCoord_fst]; exact le_trans (abs_nonneg w₁) (le_max_left _ _)
        have hr' : (sqPerimCoord out.1 out.2).1 = r := by
          rw [hCoord_fst, hParam_norm hr0]
        dsimp only
        rw [hw1', hw2', hy1, hr']
        have hsh : sqPerimParam r ((sqPerimCoord out.1 out.2).2 - theta) = sqPerimParam r s := by
          have h := hCoord_param_shift hr0 (s + theta) (-theta)
          rw [hr'] at h
          have hring : (sqPerimCoord out.1 out.2).2 + -theta = (sqPerimCoord out.1 out.2).2 - theta := by ring
          have hring2 : s + theta + -theta = s := by ring
          rw [hring, hring2] at h
          exact h
        rw [hsh, hParam_coord w₁ w₂]
        ext i
        fin_cases i
        · change 2 + w₁ / 4 = x 0; dsimp only [w₁]; ring
        · rfl
        · change w₂ / 4 = x 2; dsimp only [w₂]; ring
      · have hx' : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) := hx
        have h1 : plEastDehnTwistStep 1 x = x := by unfold plEastDehnTwistStep; simp only [hx', ↓reduceIte]
        have h2 : plEastDehnTwistStep (-1) x = x := by unfold plEastDehnTwistStep; simp only [hx', ↓reduceIte]
        rw [h1, h2]
    have hInv_right : ∀ x : R3, plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) x) = x := by
      intro x
      have h1 : reflectZ (plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) x)) = reflectZ x := by
        calc reflectZ (plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) x))
            = reflectZ (plEastDehnTwistStep 1 (reflectZ (plEastDehnTwistStep 1 (reflectZ x)))) := by rw [← hConj x]
          _ = plEastDehnTwistStep (-1) (plEastDehnTwistStep 1 (reflectZ x)) := hConj _
          _ = reflectZ x := hInv_left (reflectZ x)
      calc plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) x)
          = reflectZ (reflectZ (plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) x))) := (hRefl_inv _).symm
        _ = reflectZ (reflectZ x) := by rw [h1]
        _ = x := hRefl_inv x
    have hDist_Beast : ∀ z ∈ B_east, plTorusDist z = (1 / 4) * max (|4 * (z 0 - 2)|) (|4 * z 2|) := by
      intro z ⟨hz0a, _, hz1a, hz1b, _⟩
      have hz0_pos : 0 ≤ z 0 := by linarith
      have hz1_abs : |z 1| ≤ 1 := abs_le.mpr ⟨hz1a, hz1b⟩
      have hmax01 : max (|z 0|) (|z 1|) = z 0 := by
        rw [abs_of_nonneg hz0_pos]
        exact max_eq_left (by linarith)
      unfold plTorusDist
      rw [hmax01]
      have h1 : |4 * (z 0 - 2)| = 4 * |z 0 - 2| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have h2 : |4 * z 2| = 4 * |z 2| := by rw [abs_mul, abs_of_pos (by norm_num)]
      rw [h1, h2, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      ring
    have hDist_step : ∀ x : R3, plTorusDist (plEastDehnTwistStep 1 x) = plTorusDist x := by
      intro x
      by_cases hx : x ∈ B_east
      · obtain ⟨hy_eq, hy_mem⟩ := hStep_pos_Beast x hx
        rw [hDist_Beast _ hy_mem, hDist_Beast x hx]
        set w₁ := 4 * (x 0 - 2)
        set w₂ := 4 * x 2
        set r := (sqPerimCoord w₁ w₂).1
        set s := (sqPerimCoord w₁ w₂).2
        set u := 2 * (x 1 + 1)
        set k := min 3 (Int.floor u).toNat
        set t := u - (k : ℝ)
        set theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        set out := sqPerimParam r (s + theta)
        have hr0 : 0 ≤ r := by
          dsimp only [r]; rw [hCoord_fst]; exact le_trans (abs_nonneg w₁) (le_max_left _ _)
        have hy0 : (plEastDehnTwistStep 1 x) 0 = 2 + out.1 / 4 := by rw [hy_eq]; rfl
        have hy2 : (plEastDehnTwistStep 1 x) 2 = out.2 / 4 := by rw [hy_eq]; rfl
        have hw1' : 4 * ((plEastDehnTwistStep 1 x) 0 - 2) = out.1 := by rw [hy0]; ring
        have hw2' : 4 * (plEastDehnTwistStep 1 x) 2 = out.2 := by rw [hy2]; ring
        rw [hw1', hw2', hParam_norm hr0 (s + theta)]
        dsimp only [r]; rw [hCoord_fst]
      · have hx' : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) := hx
        have h1 : plEastDehnTwistStep 1 x = x := by unfold plEastDehnTwistStep; simp only [hx', ↓reduceIte]
        rw [h1]
    have hDist_refl : ∀ x : R3, plTorusDist (reflectZ x) = plTorusDist x := by
      intro x
      unfold plTorusDist
      have hrc := hRefl_coords x
      rw [hrc.1, hrc.2.1, hrc.2.2, abs_neg]
    have hDist_step_neg : ∀ x : R3, plTorusDist (plEastDehnTwistStep (-1) x) = plTorusDist x := by
      intro x
      rw [← hConj, hDist_refl, hDist_step, hDist_refl]
    have hIter_inv : ∀ {f g : R3 → R3}, (∀ z, g (f z) = z) → ∀ (n : ℕ) (z : R3),
        (g^[n]) ((f^[n]) z) = z := by
      intro f g hfg n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hfg, ih]
    have hIter_dist : ∀ {f : R3 → R3}, (∀ z, plTorusDist (f z) = plTorusDist z) →
        ∀ (n : ℕ) (z : R3), plTorusDist ((f^[n]) z) = plTorusDist z := by
      intro f hf n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', hf, ih]
    refine ⟨hParam_coord, hCoord_fst, @hParam_rot_pos, hTwist_rot,
      hConj, hInv_left, hInv_right, hDist_step, ?_⟩
    intro ε₁' ε₂' m'
    let s₁ : ℝ := if ε₁' < 0 then -1 else 1
    let s₂ : ℝ := if ε₂' < 0 then -1 else 1
    have hs₁_sq : s₁ * s₁ = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
    have hs₂_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
    have hs₂_abs : |s₂| = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    let diagSign : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (s₁ * x 1) (s₂ * x 2)
    have hDiag_inv : ∀ x : R3, diagSign (diagSign x) = x := by
      intro x
      ext i
      fin_cases i
      · rfl
      · change s₁ * (s₁ * x 1) = x 1; rw [← mul_assoc, hs₁_sq, one_mul]
      · change s₂ * (s₂ * x 2) = x 2; rw [← mul_assoc, hs₂_sq, one_mul]
    have hDiag_dist : ∀ x : R3, plTorusDist (diagSign x) = plTorusDist x := by
      intro x
      unfold plTorusDist
      change max (|max (|x 0|) (|s₁ * x 1|) - 2|) (|s₂ * x 2|) = _
      rw [abs_mul, abs_mul, hs₁_abs, hs₂_abs, one_mul, one_mul]
    let twistInv : R3 → R3 := fun y =>
      diagSign (if 0 ≤ m' then ((plEastDehnTwistStep (-1))^[m'.natAbs]) y
                else ((plEastDehnTwistStep 1)^[m'.natAbs]) y)
    have hModel_eq : ∀ u : R3, modelTorusTwist ε₁' ε₂' m' u =
        if 0 ≤ m' then ((plEastDehnTwistStep 1)^[m'.natAbs]) (diagSign u)
        else ((plEastDehnTwistStep (-1))^[m'.natAbs]) (diagSign u) := fun _ => rfl
    have hTwist_left : ∀ x : R3, twistInv (modelTorusTwist ε₁' ε₂' m' x) = x := by
      intro x
      dsimp only [twistInv]
      rw [hModel_eq]
      by_cases hm : 0 ≤ m'
      · simp only [hm, ↓reduceIte, hIter_inv hInv_left, hDiag_inv]
      · simp only [hm, ↓reduceIte, hIter_inv hInv_right, hDiag_inv]
    have hTwist_right : ∀ y : R3, modelTorusTwist ε₁' ε₂' m' (twistInv y) = y := by
      intro y
      rw [hModel_eq]
      dsimp only [twistInv]
      rw [hDiag_inv]
      by_cases hm : 0 ≤ m'
      · simp only [hm, ↓reduceIte, hIter_inv hInv_right]
      · simp only [hm, ↓reduceIte, hIter_inv hInv_left]
    have hBij : Function.Bijective (modelTorusTwist ε₁' ε₂' m') :=
      ⟨Function.LeftInverse.injective hTwist_left, Function.RightInverse.surjective hTwist_right⟩
    have hDist_twist : ∀ u : R3, plTorusDist (modelTorusTwist ε₁' ε₂' m' u) = plTorusDist u := by
      intro u
      rw [hModel_eq]
      by_cases hm : 0 ≤ m'
      · simp only [hm, ↓reduceIte, hIter_dist hDist_step, hDiag_dist]
      · simp only [hm, ↓reduceIte, hIter_dist hDist_step_neg, hDiag_dist]
    have hLevel : ∀ (P : ℝ → Prop),
        modelTorusTwist ε₁' ε₂' m' '' {u : R3 | P (plTorusDist u)} = {u : R3 | P (plTorusDist u)} := by
      intro P
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        change P (plTorusDist (modelTorusTwist ε₁' ε₂' m' u))
        rw [hDist_twist]
        exact hu
      · intro hy
        refine ⟨twistInv y, ?_, hTwist_right y⟩
        change P (plTorusDist (twistInv y))
        have hd : plTorusDist (twistInv y) = plTorusDist y := by
          calc plTorusDist (twistInv y)
              = plTorusDist (modelTorusTwist ε₁' ε₂' m' (twistInv y)) := (hDist_twist _).symm
            _ = plTorusDist y := by rw [hTwist_right]
        rw [hd]
        exact hy
    have hCore_eq : plCoreSquare = {u : R3 | plTorusDist u = 0} := by
      ext u
      change (max (|u 0|) (|u 1|) = 2 ∧ u 2 = 0) ↔ max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = 0
      constructor
      · rintro ⟨hm, h2⟩; simp [hm, h2]
      · intro hd
        have hle1 : |max (|u 0|) (|u 1|) - 2| ≤ 0 := by
          linarith [le_max_left (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
        have hle2 : |u 2| ≤ 0 := by
          linarith [le_max_right (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
        have heq1 : |max (|u 0|) (|u 1|) - 2| = 0 := le_antisymm hle1 (abs_nonneg _)
        have heq2 : |u 2| = 0 := le_antisymm hle2 (abs_nonneg _)
        exact ⟨by linarith [abs_eq_zero.mp heq1], abs_eq_zero.mp heq2⟩
    refine ⟨hBij, hDist_twist, hLevel (· ≤ 1 / 4), hLevel (· = 1 / 4), ?_⟩
    rw [hCore_eq]
    exact hLevel (· = 0)
  obtain ⟨hParam_coord, hCoord_fst, hParam_rot_pos, hTwist_rot,
    hConj, hInv_left, hInv_right, hDist_step, hTwist_props⟩ := hS1
  
  have hPA_pos : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) (plEastDehnTwistStep 1) := by
    clear Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPL₁ hPL₂ ε₁ ε₂ m hε₁ hε₂ hConj hInv_left hInv_right hDist_step hTwist_props
    have hInnerMk : ∀ (a b c : ℝ) (x : R3),
        inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
      intro a b c x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * a + x 1 * b + x 2 * c = a * x 0 + b * x 1 + c * x 2
      ring
    have hStrictOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
      intro H
      induction H with
      | nil =>
        have heq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
          ext x; simp
        rw [heq]; exact isOpen_univ
      | cons p rest ih =>
        have heq : {x : R3 | ∀ q ∈ p :: rest, inner ℝ q.1 x < q.2} =
            {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ rest, inner ℝ q.1 x < q.2} := by
          ext x; simp
        rw [heq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
    have hStrictInt : ∀ (H : PolyCell3) (x₀ : R3),
        (∀ p ∈ H, inner ℝ p.1 x₀ < p.2) → (interior (polyCellSet H)).Nonempty := by
      intro H x₀ hx₀
      refine ⟨x₀, interior_maximal ?_ (hStrictOpen H) hx₀⟩
      intro x hx p hp
      exact le_of_lt (hx p hp)
    have hSepLin : ∀ {S₁ S₂ : Set R3} (n₀ n₁ n₂ c : ℝ),
        0 < n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 →
        (∀ x ∈ S₁, n₀ * x 0 + n₁ * x 1 + n₂ * x 2 ≤ c) →
        (∀ x ∈ S₂, c ≤ n₀ * x 0 + n₁ * x 1 + n₂ * x 2) →
        Disjoint (interior S₁) (interior S₂) := by
      intro S₁ S₂ n₀ n₁ n₂ c hn_sq h₁ h₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      let n : R3 := BraidClosure.mkR3 n₀ n₁ n₂
      have hnorm_sq : ‖n‖ ^ 2 = n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hInnerMk]
        change n₀ * n₀ + n₁ * n₁ + n₂ * n₂ = n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2
        ring
      have hn_ne : n ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm_sq
        linarith
      have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
      obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
      obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₂
      have hε_min : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
      let δ : ℝ := min ε₁ ε₂ / (2 * ‖n‖)
      have hδ_pos : 0 < δ := div_pos hε_min (by linarith)
      have hδ_norm : δ * ‖n‖ = min ε₁ ε₂ / 2 := by
        dsimp only [δ]; field_simp [ne_of_gt hn_pos]
      have hx_plus : x + δ • n ∈ S₁ := by
        refine interior_subset (hB₁ ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos), hδ_norm]
        linarith [min_le_left ε₁ ε₂]
      have hx_minus : x - δ • n ∈ S₂ := by
        refine interior_subset (hB₂ ?_)
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos), hδ_norm]
        linarith [min_le_right ε₁ ε₂]
      have hi₁ : inner ℝ n (x + δ • n) ≤ c := by rw [hInnerMk]; exact h₁ _ hx_plus
      have hi₂ : c ≤ inner ℝ n (x - δ • n) := by rw [hInnerMk]; exact h₂ _ hx_minus
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hi₁
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hi₂
      have hpos_prod : 0 < δ * ‖n‖ ^ 2 := mul_pos hδ_pos (hnorm_sq ▸ hn_sq)
      linarith
    have hParam_Ico : ∀ {r u : ℝ}, 0 < r → 0 ≤ u → u < 8 * r →
        sqPerimParam r u =
          if u < 2 * r then (r, -r + u)
          else if u < 4 * r then (3 * r - u, r)
          else if u < 6 * r then (-r, 5 * r - u)
          else (-7 * r + u, -r) := by
      intro r u hr hu0 hu8
      have hnr : ¬ r ≤ 0 := not_le.mpr hr
      have hp_pos : 0 < 8 * r := by linarith
      have hfl : Int.floor (u / (8 * r)) = 0 := by
        rw [Int.floor_eq_iff]
        simp only [Int.cast_zero, zero_add]
        exact ⟨div_nonneg hu0 (le_of_lt hp_pos), (div_lt_one hp_pos).mpr hu8⟩
      have hu_sub : u - 8 * r * (Int.floor (u / (8 * r)) : ℝ) = u := by
        rw [hfl]; norm_num
      simp only [sqPerimParam, hnr, ↓reduceIte, hu_sub]
    let sel4 : ∀ {α : Type}, α → α → α → α → ℕ → α :=
      fun v0 v1 v2 v3 n =>
        Nat.casesOn n v0 fun n1 =>
          Nat.casesOn n1 v1 fun n2 =>
            Nat.casesOn n2 v2 fun _ => v3
    let sel4P : Prop → Prop → Prop → Prop → ℕ → Prop :=
      fun v0 v1 v2 v3 n =>
        Nat.casesOn n v0 fun n1 =>
          Nat.casesOn n1 v1 fun n2 =>
            Nat.casesOn n2 v2 fun _ => v3
    let sel5 : ∀ {α : Type}, α → α → α → α → α → ℕ → α :=
      fun v0 v1 v2 v3 v4 n =>
        Nat.casesOn n v0 fun n1 =>
          Nat.casesOn n1 v1 fun n2 =>
            Nat.casesOn n2 v2 fun n3 =>
              Nat.casesOn n3 v3 fun _ => v4
    have hS4_0 : ∀ {α : Type} (a b c d : α), sel4 a b c d 0 = a := fun _ _ _ _ => rfl
    have hS4_1 : ∀ {α : Type} (a b c d : α), sel4 a b c d 1 = b := fun _ _ _ _ => rfl
    have hS4_2 : ∀ {α : Type} (a b c d : α), sel4 a b c d 2 = c := fun _ _ _ _ => rfl
    have hS4_3 : ∀ {α : Type} (a b c d : α), sel4 a b c d 3 = d := fun _ _ _ _ => rfl
    have hS4P_0 : ∀ (a b c d : Prop), sel4P a b c d 0 = a := fun _ _ _ _ => rfl
    have hS4P_1 : ∀ (a b c d : Prop), sel4P a b c d 1 = b := fun _ _ _ _ => rfl
    have hS4P_2 : ∀ (a b c d : Prop), sel4P a b c d 2 = c := fun _ _ _ _ => rfl
    have hS4P_3 : ∀ (a b c d : Prop), sel4P a b c d 3 = d := fun _ _ _ _ => rfl
    have hS5_0 : ∀ {α : Type} (a b c d e : α), sel5 a b c d e 0 = a := fun _ _ _ _ _ => rfl
    have hS5_1 : ∀ {α : Type} (a b c d e : α), sel5 a b c d e 1 = b := fun _ _ _ _ _ => rfl
    have hS5_2 : ∀ {α : Type} (a b c d e : α), sel5 a b c d e 2 = c := fun _ _ _ _ _ => rfl
    have hS5_3 : ∀ {α : Type} (a b c d e : α), sel5 a b c d e 3 = d := fun _ _ _ _ _ => rfl
    have hS5_4 : ∀ {α : Type} (a b c d e : α), sel5 a b c d e 4 = e := fun _ _ _ _ _ => rfl
    let rotVec : Fin 4 → ℝ × ℝ → ℝ × ℝ := fun m p =>
      sel4 (p.1, p.2) (-p.2, p.1) (-p.1, -p.2) (p.2, -p.1) m.val
    have hRot_add_idx : ∀ (m n : Fin 4) (p : ℝ × ℝ),
        rotVec m (rotVec n p) = rotVec ⟨(m.val + n.val) % 4, Nat.mod_lt _ (by decide)⟩ p := by
      intro m n p
      fin_cases m <;> fin_cases n <;> ext <;>
        simp (config := { failIfUnchanged := false }) only [rotVec, Fin.zero_eta, Fin.mk_one,
          Fin.val_zero, Fin.val_one, Nat.mod_succ, Nat.add_zero, hS4_0, hS4_1, hS4_2, hS4_3] <;> ring
    have hRot_iter : ∀ (k : Fin 4) (p : ℝ × ℝ),
        ((fun q : ℝ × ℝ => (-q.2, q.1))^[k.val]) p = rotVec k p := by
      intro k p
      fin_cases k <;> ext <;>
        simp (config := { failIfUnchanged := false }) only [rotVec, Fin.zero_eta, Fin.mk_one,
          Fin.val_zero, Fin.val_one, Function.iterate_zero_apply, Function.iterate_succ_apply',
          hS4_0, hS4_1, hS4_2, hS4_3] <;> ring
    have hRot_transpose : ∀ (m : Fin 4) (c w : ℝ × ℝ),
        let cw := rotVec ⟨(4 - m.val) % 4, Nat.mod_lt _ (by decide)⟩ c
        let y := rotVec m w
        cw.1 * w.1 + cw.2 * w.2 = c.1 * y.1 + c.2 * y.2 := by
      intro m c w
      fin_cases m <;>
        simp (config := { failIfUnchanged := false }) only [rotVec, Fin.zero_eta, Fin.mk_one,
          Fin.val_zero, Fin.val_one, Nat.mod_succ, hS4_0, hS4_1, hS4_2, hS4_3] <;> ring
    have hTwist_rotVec : ∀ (s : Fin 4) (t y₁ y₂ : ℝ),
        let z := rotVec s (y₁, y₂)
        twist90SubBox 1 t z.1 z.2 = rotVec s (twist90SubBox 1 t y₁ y₂) := by
      intro s t y₁ y₂
      fin_cases s
      · rfl
      · exact hTwist_rot t y₁ y₂
      · simp only [rotVec, hS4_2]
        have h1 := hTwist_rot t (-y₂) y₁
        have h2 := hTwist_rot t y₁ y₂
        rw [h1, h2]
      · simp only [rotVec, hS4_3]
        have h1 := hTwist_rot t y₂ (-y₁)
        have hneg : -(-y₁) = y₁ := neg_neg y₁
        rw [hneg] at h1
        have hfst := congr_arg Prod.fst h1
        have hsnd := congr_arg Prod.snd h1
        dsimp only at hfst hsnd
        exact Prod.ext hsnd.symm (by linarith)
    let baseIneqs : Fin 4 → List ((ℝ × ℝ × ℝ) × ℝ) := fun b =>
      sel4
        [((-1, 0, 0), 0), ((2, 1, 0), 1), ((0, -1, -1), 0), ((0, -1, 1), 0)]
        [((1, 0, 0), 1), ((-2, 1, 0), -1), ((0, -1, -1), 0), ((0, -1, 1), 0)]
        [((0, 1, 0), 1), ((-2, -1, 0), -1), ((0, -1, -1), 0), ((2, 0, 1), 1)]
        [((0, 1, 0), 1), ((2, -1, 0), 1), ((0, -1, 1), 0), ((-2, 0, -1), -1)]
        b.val
    let evalIneq3 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ → ℝ → ℝ → ℝ :=
      fun q t y₁ y₂ => q.1.1 * t + q.1.2.1 * y₁ + q.1.2.2 * y₂
    let inBaseSet : Fin 4 → ℝ → ℝ → ℝ → Prop :=
      fun b t y₁ y₂ => ∀ q ∈ baseIneqs b, evalIneq3 q t y₁ y₂ ≤ q.2
    let baseIntPt : Fin 4 → ℝ × ℝ × ℝ := fun b =>
      sel4 (1 / 8, 1 / 2, 0) (7 / 8, 1 / 2, 0) (3 / 8, 3 / 4, 0) (5 / 8, 3 / 4, 0) b.val
    let baseAff : Fin 4 → ℝ → ℝ → ℝ → ℝ × ℝ := fun b t y₁ y₂ =>
      sel4 (y₁, y₂) (-y₂, y₁) (y₁, 2 * t + y₁ + y₂ - 1) (-2 * t + y₁ - y₂ + 1, y₁) b.val
    have hBaseStrict : ∀ b : Fin 4, ∀ q ∈ baseIneqs b,
        evalIneq3 q (baseIntPt b).1 (baseIntPt b).2.1 (baseIntPt b).2.2 < q.2 := by
      intro b
      fin_cases b <;>
        simp only [baseIneqs, baseIntPt, evalIneq3, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
          Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] <;> norm_num
    have hBaseBounds : ∀ (b : Fin 4) {t y₁ y₂ : ℝ}, inBaseSet b t y₁ y₂ →
        0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y₁ ∧ y₁ ≤ 1 ∧ -y₁ ≤ y₂ ∧ y₂ ≤ y₁ := by
      intro b t y₁ y₂ h
      fin_cases b <;>
        simp only [inBaseSet, baseIneqs, evalIneq3, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
          Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at h <;>
        rcases h with ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hBaseCover : ∀ {t y₁ y₂ : ℝ},
        0 ≤ t → t ≤ 1 → 0 ≤ y₁ → y₁ ≤ 1 → -y₁ ≤ y₂ → y₂ ≤ y₁ →
        ∃ b : Fin 4, inBaseSet b t y₁ y₂ := by
      intro t y₁ y₂ ht0 ht1 hy1_0 hy1_1 hy2_lo hy2_hi
      by_cases c1 : 2 * t + y₁ ≤ 1
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp only [inBaseSet, baseIneqs, evalIneq3, hS4_0, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · by_cases c2 : -2 * t + y₁ ≤ -1
        · refine ⟨⟨1, by decide⟩, ?_⟩
          simp only [inBaseSet, baseIneqs, evalIneq3, hS4_1, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · by_cases c3 : 2 * t + y₂ ≤ 1
          · refine ⟨⟨2, by decide⟩, ?_⟩
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_2, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · refine ⟨⟨3, by decide⟩, ?_⟩
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_3, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hBaseTwist : ∀ (b : Fin 4) {t y₁ y₂ : ℝ}, inBaseSet b t y₁ y₂ →
        twist90SubBox 1 t y₁ y₂ = baseAff b t y₁ y₂ := by
      intro b t y₁ y₂ hb
      obtain ⟨ht0, ht1, hy1_0, hy1_1, hy2_lo, hy2_hi⟩ := hBaseBounds b hb
      rcases eq_or_lt_of_le hy1_0 with rfl | hy1_pos
      · have hy2_0 : y₂ = 0 := by linarith
        subst hy2_0
        have htw0 : twist90SubBox 1 t 0 0 = (0, 0) := by
          simp [twist90SubBox, sqPerimCoord, sqPerimParam]
        rw [htw0]
        fin_cases b <;>
          simp only [inBaseSet, baseIneqs, evalIneq3, baseAff, Fin.zero_eta, Fin.mk_one,
            Fin.val_zero, Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq] at hb ⊢ <;>
          exact Prod.ext (by linarith) (by linarith)
      · have hcoord : sqPerimCoord y₁ y₂ = (y₁, y₁ + y₂) := by
          unfold sqPerimCoord
          dsimp only
          have hm : max (|y₁|) (|y₂|) = y₁ := by
            rw [abs_of_pos hy1_pos]
            exact max_eq_left (abs_le.mpr ⟨hy2_lo, hy2_hi⟩)
          have hnz : y₁ ≠ 0 := ne_of_gt hy1_pos
          simp only [hm, hnz, ↓reduceIte]
          by_cases hlt : y₂ < y₁
          · have b1 : y₁ = y₁ ∧ y₂ < y₁ := ⟨rfl, hlt⟩
            simp only [b1, and_self, ↓reduceIte]
          · have hy2_eq : y₂ = y₁ := le_antisymm hy2_hi (not_lt.mp hlt)
            rw [hy2_eq]
            have hb2 : -y₁ < y₁ := by linarith
            simp only [lt_irrefl, and_false, ↓reduceIte, hb2, and_self]
            exact Prod.ext rfl (by ring)
        unfold twist90SubBox
        dsimp only
        rw [hcoord, one_mul]
        dsimp only
        fin_cases b <;>
          simp only [inBaseSet, baseIneqs, evalIneq3, baseAff, Fin.zero_eta, Fin.mk_one,
            Fin.val_zero, Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq] at hb ⊢
        · rcases hb with ⟨_, h2, _, _⟩
          have hmin : min (2 * y₁) (2 * t + y₁ - 1) = 2 * t + y₁ - 1 := min_eq_right (by linarith)
          have hmax : max (0 : ℝ) (2 * t + y₁ - 1) = 0 := max_eq_left (by linarith)
          rw [hmin, hmax, add_zero, hParam_Ico hy1_pos (by linarith) (by linarith)]
          by_cases hlt : y₁ + y₂ < 2 * y₁
          · simp only [hlt, ↓reduceIte]; exact Prod.ext rfl (by ring)
          · have heq : y₂ = y₁ := by linarith
            have hlt4 : y₁ + y₂ < 4 * y₁ := by linarith
            simp only [hlt, hlt4, ↓reduceIte]; exact Prod.ext (by linarith) heq.symm
        · rcases hb with ⟨_, h2, _, _⟩
          have hmin : min (2 * y₁) (2 * t + y₁ - 1) = 2 * y₁ := min_eq_left (by linarith)
          have hmax : max (0 : ℝ) (2 * y₁) = 2 * y₁ := max_eq_right (by linarith)
          rw [hmin, hmax, hParam_Ico hy1_pos (by linarith) (by linarith)]
          have hn2 : ¬ (y₁ + y₂ + 2 * y₁ < 2 * y₁) := by linarith
          by_cases hlt4 : y₁ + y₂ + 2 * y₁ < 4 * y₁
          · simp only [hn2, hlt4, ↓reduceIte]; exact Prod.ext (by ring) rfl
          · have heq : y₂ = y₁ := by linarith
            have hlt6 : y₁ + y₂ + 2 * y₁ < 6 * y₁ := by linarith
            simp only [hn2, hlt4, hlt6, ↓reduceIte]; exact Prod.ext (by linarith) (by linarith)
        · rcases hb with ⟨_, h2, _, h4⟩
          have hmin : min (2 * y₁) (2 * t + y₁ - 1) = 2 * t + y₁ - 1 := min_eq_right (by linarith)
          have hmax : max (0 : ℝ) (2 * t + y₁ - 1) = 2 * t + y₁ - 1 := max_eq_right (by linarith)
          rw [hmin, hmax, hParam_Ico hy1_pos (by linarith) (by linarith)]
          by_cases hlt2 : y₁ + y₂ + (2 * t + y₁ - 1) < 2 * y₁
          · simp only [hlt2, ↓reduceIte]; exact Prod.ext rfl (by ring)
          · have heq : 2 * t + y₂ = 1 := by linarith
            have hlt4 : y₁ + y₂ + (2 * t + y₁ - 1) < 4 * y₁ := by linarith
            simp only [hlt2, hlt4, ↓reduceIte]; exact Prod.ext (by linarith) (by linarith)
        · rcases hb with ⟨_, h2, _, h4⟩
          have hmin : min (2 * y₁) (2 * t + y₁ - 1) = 2 * t + y₁ - 1 := min_eq_right (by linarith)
          have hmax : max (0 : ℝ) (2 * t + y₁ - 1) = 2 * t + y₁ - 1 := max_eq_right (by linarith)
          rw [hmin, hmax, hParam_Ico hy1_pos (by linarith) (by linarith)]
          have hn2 : ¬ (y₁ + y₂ + (2 * t + y₁ - 1) < 2 * y₁) := by linarith
          by_cases hlt4 : y₁ + y₂ + (2 * t + y₁ - 1) < 4 * y₁
          · simp only [hn2, hlt4, ↓reduceIte]; exact Prod.ext (by ring) rfl
          · have hlt6 : y₁ + y₂ + (2 * t + y₁ - 1) < 6 * y₁ := by linarith
            simp only [hn2, hlt4, hlt6, ↓reduceIte]; exact Prod.ext (by linarith) (by linarith)
    have hTwist_t0 : ∀ z₁ z₂ : ℝ, max (|z₁|) (|z₂|) ≤ 1 → twist90SubBox 1 0 z₁ z₂ = (z₁, z₂) := by
      intro z₁ z₂ hz
      unfold twist90SubBox
      dsimp only
      have hr1 : (sqPerimCoord z₁ z₂).1 ≤ 1 := by rw [hCoord_fst]; exact hz
      have hr0 : 0 ≤ (sqPerimCoord z₁ z₂).1 := by
        rw [hCoord_fst]; exact le_trans (abs_nonneg z₁) (le_max_left _ _)
      have hmin : min (2 * (sqPerimCoord z₁ z₂).1) (2 * 0 + (sqPerimCoord z₁ z₂).1 - 1) =
          2 * 0 + (sqPerimCoord z₁ z₂).1 - 1 := min_eq_right (by linarith)
      have hmax : max (0 : ℝ) (2 * 0 + (sqPerimCoord z₁ z₂).1 - 1) = 0 := max_eq_left (by linarith)
      rw [hmin, hmax, mul_zero, add_zero]
      exact hParam_coord z₁ z₂
    have hTwist_t1 : ∀ z₁ z₂ : ℝ, max (|z₁|) (|z₂|) ≤ 1 → twist90SubBox 1 1 z₁ z₂ = (-z₂, z₁) := by
      intro z₁ z₂ hz
      unfold twist90SubBox
      dsimp only
      let r := (sqPerimCoord z₁ z₂).1
      let s := (sqPerimCoord z₁ z₂).2
      have hr1 : r ≤ 1 := by dsimp only [r]; rw [hCoord_fst]; exact hz
      have hr0 : 0 ≤ r := by
        dsimp only [r]; rw [hCoord_fst]; exact le_trans (abs_nonneg z₁) (le_max_left _ _)
      have hmin : min (2 * r) (2 * 1 + r - 1) = 2 * r := min_eq_left (by linarith)
      have hmax : max (0 : ℝ) (2 * r) = 2 * r := max_eq_right (by linarith)
      change sqPerimParam r (s + 1 * max 0 (min (2 * r) (2 * 1 + r - 1))) = (-z₂, z₁)
      rw [hmin, hmax, one_mul, ← hParam_rot_pos hr0 s, hParam_coord z₁ z₂]
    let mIdx : Fin 4 → Fin 4 → Fin 4 :=
      fun k s => ⟨(k.val + 4 - s.val) % 4, Nat.mod_lt _ (by decide)⟩
    let eastCoords : Fin 4 → Fin 4 → R3 → ℝ × ℝ × ℝ := fun k s x =>
      let t := 2 * x 1 + 2 - (k.val : ℝ)
      let y := rotVec (mIdx k s) (4 * (x 0 - 2), 4 * x 2)
      (t, y.1, y.2)
    let eastIneqToR3 : Fin 4 → Fin 4 → ((ℝ × ℝ × ℝ) × ℝ) → R3 × ℝ := fun k s q =>
      let m := mIdx k s
      let cw := rotVec ⟨(4 - m.val) % 4, Nat.mod_lt _ (by decide)⟩ (q.1.2.1, q.1.2.2)
      (BraidClosure.mkR3 (4 * cw.1) (2 * q.1.1) (4 * cw.2),
        q.2 - q.1.1 * (2 - (k.val : ℝ)) + 8 * cw.1)
    let eastCell : Fin 4 → Fin 4 → Fin 4 → PolyCell3 :=
      fun k s b => (baseIneqs b).map (eastIneqToR3 k s)
    have hEastIneqEval : ∀ (k s : Fin 4) (q : (ℝ × ℝ × ℝ) × ℝ) (x : R3),
        inner ℝ (eastIneqToR3 k s q).1 x - (eastIneqToR3 k s q).2 =
          evalIneq3 q (eastCoords k s x).1 (eastCoords k s x).2.1 (eastCoords k s x).2.2 - q.2 := by
      intro k s q x
      dsimp only [eastIneqToR3, eastCoords, evalIneq3]
      rw [hInnerMk]
      have htr := hRot_transpose (mIdx k s) (q.1.2.1, q.1.2.2) (4 * (x 0 - 2), 4 * x 2)
      dsimp only at htr
      linarith
    have hEastMem : ∀ (k s b : Fin 4) (x : R3),
        x ∈ polyCellSet (eastCell k s b) ↔
          inBaseSet b (eastCoords k s x).1 (eastCoords k s x).2.1 (eastCoords k s x).2.2 := by
      intro k s b x
      simp only [polyCellSet, eastCell, inBaseSet, List.mem_map, Set.mem_ofPred_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun q _ => ?_
      have hev := hEastIneqEval k s q x
      constructor <;> intro h <;> linarith
    let eastIntPt : Fin 4 → Fin 4 → Fin 4 → R3 := fun k s b =>
      let m := mIdx k s
      let p₀ := baseIntPt b
      let w₀ := rotVec ⟨(4 - m.val) % 4, Nat.mod_lt _ (by decide)⟩ (p₀.2.1, p₀.2.2)
      BraidClosure.mkR3 (2 + w₀.1 / 4) ((p₀.1 + (k.val : ℝ) - 2) / 2) (w₀.2 / 4)
    have hEastCoordsInt : ∀ k s b : Fin 4, eastCoords k s (eastIntPt k s b) = baseIntPt b := by
      intro k s b
      dsimp only [eastCoords, eastIntPt]
      set m := mIdx k s
      set p₀ := baseIntPt b
      set w₀ := rotVec ⟨(4 - m.val) % 4, Nat.mod_lt _ (by decide)⟩ (p₀.2.1, p₀.2.2)
      have hx0 : 4 * ((2 + w₀.1 / 4) - 2) = w₀.1 := by ring
      have hx1 : 2 * ((p₀.1 + (k.val : ℝ) - 2) / 2) + 2 - (k.val : ℝ) = p₀.1 := by ring
      have hx2 : 4 * (w₀.2 / 4) = w₀.2 := by ring
      change (2 * ((p₀.1 + (k.val : ℝ) - 2) / 2) + 2 - (k.val : ℝ),
        (rotVec m (4 * ((2 + w₀.1 / 4) - 2), 4 * (w₀.2 / 4))).1,
        (rotVec m (4 * ((2 + w₀.1 / 4) - 2), 4 * (w₀.2 / 4))).2) = p₀
      rw [hx0, hx1, hx2]
      have hrot_inv : rotVec m w₀ = (p₀.2.1, p₀.2.2) := by
        have hMod4 : ∀ n : Fin 4, (n.val + (4 - n.val) % 4) % 4 = 0 := by
          intro n; fin_cases n <;> decide
        dsimp only [w₀]
        rw [hRot_add_idx]
        have hfin : (⟨(m.val + (4 - m.val) % 4) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 :=
          Fin.ext (hMod4 m)
        rw [hfin]
        rfl
      rw [hrot_inv]
    have hEastNonempty : ∀ k s b : Fin 4, (interior (polyCellSet (eastCell k s b))).Nonempty := by
      intro k s b
      refine hStrictInt (eastCell k s b) (eastIntPt k s b) ?_
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hev := hEastIneqEval k s q (eastIntPt k s b)
      rw [hEastCoordsInt k s b] at hev
      have hlt := hBaseStrict b q hq
      linarith
    let eastAffFn : Fin 4 → Fin 4 → Fin 4 → R3 → R3 := fun k s b x =>
      let c := eastCoords k s x
      let out := rotVec s (baseAff b c.1 c.2.1 c.2.2)
      BraidClosure.mkR3 (2 + out.1 / 4) (x 1) (out.2 / 4)
    have hEastIsAff : ∀ k s b : Fin 4, ∃ A : R3 →ᵃ[ℝ] R3, ∀ x : R3, eastAffFn k s b x = A x := by
      have hRotAdd : ∀ (n : Fin 4) (p q : ℝ × ℝ),
          rotVec n (p + q) = rotVec n p + rotVec n q := by
        intro n p q; fin_cases n <;> ext <;>
          simp (config := { failIfUnchanged := false }) only [rotVec, Fin.zero_eta, Fin.mk_one,
            Fin.val_zero, Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3, Prod.fst_add, Prod.snd_add] <;> ring
      have hRotSub : ∀ (n : Fin 4) (p q : ℝ × ℝ),
          rotVec n (p - q) = rotVec n p - rotVec n q := by
        intro n p q; fin_cases n <;> ext <;>
          simp (config := { failIfUnchanged := false }) only [rotVec, Fin.zero_eta, Fin.mk_one,
            Fin.val_zero, Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3, Prod.fst_sub, Prod.snd_sub] <;> ring
      have hRotSmul : ∀ (n : Fin 4) (r : ℝ) (p : ℝ × ℝ),
          rotVec n (r • p) = r • rotVec n p := by
        intro n r p; fin_cases n <;> ext <;>
          simp (config := { failIfUnchanged := false }) only [rotVec, Fin.zero_eta, Fin.mk_one,
            Fin.val_zero, Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hBaseSub : ∀ (b : Fin 4) (t₁ y₁₁ y₁₂ t₀ y₀₁ y₀₂ : ℝ),
          baseAff b t₁ y₁₁ y₁₂ - baseAff b t₀ y₀₁ y₀₂ =
            sel4 (y₁₁ - y₀₁, y₁₂ - y₀₂)
                 (-(y₁₂ - y₀₂), y₁₁ - y₀₁)
                 (y₁₁ - y₀₁, 2 * (t₁ - t₀) + (y₁₁ - y₀₁) + (y₁₂ - y₀₂))
                 (-2 * (t₁ - t₀) + (y₁₁ - y₀₁) - (y₁₂ - y₀₂), y₁₁ - y₀₁) b.val := by
        intro b t₁ y₁₁ y₁₂ t₀ y₀₁ y₀₂
        fin_cases b <;> ext <;>
          simp (config := { failIfUnchanged := false }) only [baseAff, Fin.zero_eta, Fin.mk_one,
            Fin.val_zero, Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3, Prod.fst_sub, Prod.snd_sub] <;> ring
      intro k s b
      let m := mIdx k s
      let yLin : R3 → ℝ × ℝ := fun x => rotVec m (4 * x 0, 4 * x 2)
      have hyLin_add : ∀ x z : R3, yLin (x + z) = yLin x + yLin z := by
        intro x z
        dsimp only [yLin]
        have hpair : (4 * (x + z) 0, 4 * (x + z) 2) = (4 * x 0, 4 * x 2) + (4 * z 0, 4 * z 2) := by
          ext <;> simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
        rw [hpair, hRotAdd]
      have hyLin_smul : ∀ (r : ℝ) (x : R3), yLin (r • x) = r • yLin x := by
        intro r x
        dsimp only [yLin]
        have hpair : (4 * (r • x) 0, 4 * (r • x) 2) = r • (4 * x 0, 4 * x 2) := by
          ext <;> simp only [PiLp.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;> ring
        rw [hpair, hRotSmul]
      let baseLin : R3 → ℝ × ℝ := fun x =>
        let y := yLin x
        sel4 (y.1, y.2) (-y.2, y.1) (y.1, 4 * x 1 + y.1 + y.2) (-4 * x 1 + y.1 - y.2, y.1) b.val
      have hBaseLin_add : ∀ x z : R3, baseLin (x + z) = baseLin x + baseLin z := by
        intro x z
        dsimp only [baseLin]
        rw [hyLin_add]
        fin_cases b <;> ext <;>
          simp (config := { failIfUnchanged := false }) only [hS4_0, hS4_1, hS4_2, hS4_3,
            PiLp.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
      have hBaseLin_smul : ∀ (r : ℝ) (x : R3), baseLin (r • x) = r • baseLin x := by
        intro r x
        dsimp only [baseLin]
        rw [hyLin_smul]
        fin_cases b <;> ext <;>
          simp (config := { failIfUnchanged := false }) only [hS4_0, hS4_1, hS4_2, hS4_3,
            PiLp.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;> ring
      let F := eastAffFn k s b
      have hF_diff : ∀ x : R3, F x - F 0 =
          let o := rotVec s (baseLin x)
          BraidClosure.mkR3 (o.1 / 4) (x 1) (o.2 / 4) := by
        intro x
        have hc_diff : (eastCoords k s x).1 - (eastCoords k s 0).1 = 2 * x 1 ∧
            ((eastCoords k s x).2.1 - (eastCoords k s 0).2.1,
             (eastCoords k s x).2.2 - (eastCoords k s 0).2.2) = yLin x := by
          dsimp only [eastCoords, yLin]
          refine ⟨by simp only [PiLp.zero_apply]; ring, ?_⟩
          have hsub_pair : (4 * (x 0 - 2), 4 * x 2) - (4 * ((0 : R3) 0 - 2), 4 * (0 : R3) 2) =
              (4 * x 0, 4 * x 2) := by
            ext <;> simp only [PiLp.zero_apply, Prod.fst_sub, Prod.snd_sub] <;> ring
          have hr := hRotSub m (4 * (x 0 - 2), 4 * x 2) (4 * ((0 : R3) 0 - 2), 4 * (0 : R3) 2)
          rw [hsub_pair] at hr
          exact hr.symm
        have hb_diff : baseAff b (eastCoords k s x).1 (eastCoords k s x).2.1 (eastCoords k s x).2.2 -
            baseAff b (eastCoords k s 0).1 (eastCoords k s 0).2.1 (eastCoords k s 0).2.2 = baseLin x := by
          rw [hBaseSub, hc_diff.1]
          have hy1 : (eastCoords k s x).2.1 - (eastCoords k s 0).2.1 = (yLin x).1 :=
            congr_arg Prod.fst hc_diff.2
          have hy2 : (eastCoords k s x).2.2 - (eastCoords k s 0).2.2 = (yLin x).2 :=
            congr_arg Prod.snd hc_diff.2
          rw [hy1, hy2]
          dsimp only [baseLin]
          fin_cases b <;> ext <;>
            simp (config := { failIfUnchanged := false }) only [hS4_0, hS4_1, hS4_2, hS4_3] <;> ring
        have hout_diff : rotVec s (baseAff b (eastCoords k s x).1 (eastCoords k s x).2.1 (eastCoords k s x).2.2) -
            rotVec s (baseAff b (eastCoords k s 0).1 (eastCoords k s 0).2.1 (eastCoords k s 0).2.2) =
            rotVec s (baseLin x) := by
          rw [← hRotSub, hb_diff]
        ext i
        have ho1 := congr_arg Prod.fst hout_diff
        have ho2 := congr_arg Prod.snd hout_diff
        dsimp only [Prod.fst_sub, Prod.snd_sub] at ho1 ho2
        fin_cases i <;> dsimp only [F, eastAffFn]
        · change (2 + _ / 4) - (2 + _ / 4) = (rotVec s (baseLin x)).1 / 4; linarith
        · change x 1 - 0 = x 1; ring
        · change _ / 4 - _ / 4 = (rotVec s (baseLin x)).2 / 4; linarith
      let L : R3 →ₗ[ℝ] R3 := {
        toFun := fun x => F x - F 0
        map_add' := fun x z => by
          rw [hF_diff (x + z), hF_diff x, hF_diff z, hBaseLin_add, hRotAdd]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r x => by
          rw [hF_diff (r • x), hF_diff x, hBaseLin_smul, hRotSmul]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      }
      refine ⟨L.toAffineMap + AffineMap.const ℝ R3 (F 0), fun x => ?_⟩
      change F x = (F x - F 0) + F 0
      exact (sub_add_cancel (F x) (F 0)).symm
    have hRot_norm : ∀ (n : Fin 4) (p : ℝ × ℝ),
        max (|(rotVec n p).1|) (|(rotVec n p).2|) = max (|p.1|) (|p.2|) := by
      intro n p
      fin_cases n <;>
        simp only [rotVec, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
          hS4_0, hS4_1, hS4_2, hS4_3]
      · rw [abs_neg, max_comm]
      · rw [abs_neg, abs_neg]
      · rw [abs_neg, max_comm]
    let B_east : Set R3 :=
      {x : R3 | 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4}
    have hEastSubBeast : ∀ k s b : Fin 4, polyCellSet (eastCell k s b) ⊆ B_east := by
      intro k s b x hx
      rw [hEastMem] at hx
      obtain ⟨ht0, ht1, _, hy1_1, hy2_lo, hy2_hi⟩ := hBaseBounds b hx
      have hk_lo : (0 : ℝ) ≤ k.val := Nat.cast_nonneg k.val
      have hk_hi : (k.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have ht_def : (eastCoords k s x).1 = 2 * x 1 + 2 - (k.val : ℝ) := rfl
      have hx1_lo : -1 ≤ x 1 := by linarith
      have hx1_hi : x 1 ≤ 1 := by linarith
      have hy_max : max (|(eastCoords k s x).2.1|) (|(eastCoords k s x).2.2|) ≤ 1 :=
        max_le (abs_le.mpr ⟨by linarith, hy1_1⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hw_max : max (|4 * (x 0 - 2)|) (|4 * x 2|) ≤ 1 := by
        have hrn := hRot_norm (mIdx k s) (4 * (x 0 - 2), 4 * x 2)
        exact hrn ▸ hy_max
      rcases abs_le.mp (le_trans (le_max_left _ _) hw_max) with ⟨hw1_a, hw1_b⟩
      rcases abs_le.mp (le_trans (le_max_right _ _) hw_max) with ⟨hw2_a, hw2_b⟩
      exact ⟨by linarith, by linarith, hx1_lo, hx1_hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hEastEqOn : ∀ k s b : Fin 4,
        Set.EqOn (plEastDehnTwistStep 1) (eastAffFn k s b) (polyCellSet (eastCell k s b)) := by
      intro k s b x hx
      have hxB : x ∈ B_east := hEastSubBeast k s b hx
      have hcond : 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4 := hxB
      rw [hEastMem] at hx
      obtain ⟨ht0, ht1, _, hy1_1, hy2_lo, hy2_hi⟩ := hBaseBounds b hx
      set t_x := 2 * x 1 + 2 - (k.val : ℝ)
      change 0 ≤ t_x at ht0
      change t_x ≤ 1 at ht1
      set w := (4 * (x 0 - 2), 4 * x 2)
      set m := mIdx k s
      set y := rotVec m w
      have hsm : rotVec s y = rotVec k w := by
        dsimp only [y]
        rw [hRot_add_idx]
        have hmod : (s.val + m.val) % 4 = k.val := by
          dsimp only [m, mIdx]; fin_cases k <;> fin_cases s <;> decide
        have hfin : (⟨(s.val + m.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = k := Fin.ext hmod
        rw [hfin]
      have htw_eq : twist90SubBox 1 t_x (rotVec k w).1 (rotVec k w).2 =
          rotVec s (baseAff b t_x y.1 y.2) := by
        rw [← hsm, hTwist_rotVec s t_x y.1 y.2, hBaseTwist b hx]
      have hstepFn : (fun p : ℝ × ℝ => if (1 : ℝ) ≥ 0 then (-p.2, p.1) else (p.2, -p.1)) =
          (fun p : ℝ × ℝ => (-p.2, p.1)) := by funext p; norm_num
      unfold plEastDehnTwistStep
      simp only [hcond, and_self, ↓reduceIte, hstepFn]
      set u := 2 * (x 1 + 1)
      have hu_eq : u = t_x + (k.val : ℝ) := by dsimp only [u, t_x]; ring
      rcases lt_or_eq_of_le ht1 with hlt1 | heq1
      · have hfl : Int.floor u = (k.val : ℤ) := by
          rw [Int.floor_eq_iff]
          simp only [Int.cast_natCast]
          exact ⟨by linarith, by linarith⟩
        have hk_nat : min 3 (Int.floor u).toNat = k.val := by
          rw [hfl, Int.toNat_natCast]
          exact min_eq_right (Nat.le_of_lt_succ k.isLt)
        have ht_sub : u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ) = t_x := by
          rw [hk_nat, hu_eq]; ring
        change BraidClosure.mkR3 (2 + (twist90SubBox 1 (u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ))
            (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).1
            (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).2).1 / 4) (x 1)
          ((twist90SubBox 1 (u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ))
            (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).1
            (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).2).2 / 4) =
          eastAffFn k s b x
        rw [ht_sub, hk_nat, hRot_iter k w, htw_eq]
      · have hu_nat : u = ((k.val + 1 : ℕ) : ℝ) := by rw [hu_eq, heq1]; push_cast; ring
        have hfl : Int.floor u = ((k.val + 1 : ℕ) : ℤ) := by rw [hu_nat, Int.floor_natCast]
        have htoNat : (Int.floor u).toNat = k.val + 1 := by rw [hfl, Int.toNat_natCast]
        have hw_norm : max (|w.1|) (|w.2|) ≤ 1 := by
          rcases hcond with ⟨h0a, h0b, _, _, h2⟩
          exact max_le (abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
            (by dsimp [w]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
        by_cases hk3 : k.val < 3
        · have hk_min : min 3 (Int.floor u).toNat = k.val + 1 := by
            rw [htoNat]; exact min_eq_right hk3
          have ht_sub : u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ) = 0 := by
            rw [hk_min, hu_nat]; ring
          have hiter_succ : ((fun p : ℝ × ℝ => (-p.2, p.1))^[k.val + 1]) w =
              (-(rotVec k w).2, (rotVec k w).1) := by
            rw [Function.iterate_succ_apply', hRot_iter k w]
          have hrot_norm : max (|-(rotVec k w).2|) (|(rotVec k w).1|) ≤ 1 := by
            rw [abs_neg, max_comm, hRot_norm k w]; exact hw_norm
          have hrot_k_norm : max (|(rotVec k w).1|) (|(rotVec k w).2|) ≤ 1 := by
            rw [hRot_norm k w]; exact hw_norm
          have hmatch : twist90SubBox 1 0 (-(rotVec k w).2) (rotVec k w).1 =
              twist90SubBox 1 t_x (rotVec k w).1 (rotVec k w).2 := by
            rw [hTwist_t0 _ _ hrot_norm, heq1, hTwist_t1 _ _ hrot_k_norm]
          change BraidClosure.mkR3 (2 + (twist90SubBox 1 (u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ))
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).1
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).2).1 / 4) (x 1)
            ((twist90SubBox 1 (u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ))
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).1
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).2).2 / 4) =
            eastAffFn k s b x
          rw [ht_sub, hk_min, hiter_succ, hmatch, htw_eq]
        · have hk_eq3 : k.val = 3 := by omega
          have hk_min : min 3 (Int.floor u).toNat = k.val := by rw [htoNat, hk_eq3]; decide
          have ht_sub : u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ) = t_x := by
            rw [hk_min, hu_eq]; ring
          change BraidClosure.mkR3 (2 + (twist90SubBox 1 (u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ))
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).1
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).2).1 / 4) (x 1)
            ((twist90SubBox 1 (u - ((min 3 (Int.floor u).toNat : ℕ) : ℝ))
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).1
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[min 3 (Int.floor u).toNat]) w).2).2 / 4) =
            eastAffFn k s b x
          rw [ht_sub, hk_min, hRot_iter k w, htw_eq]
    let mkBoxCell : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PolyCell3 :=
      fun a₀ b₀ a₁ b₁ a₂ b₂ =>
        [(BraidClosure.mkR3 (-1) 0 0, -a₀), (BraidClosure.mkR3 1 0 0, b₀),
         (BraidClosure.mkR3 0 (-1) 0, -a₁), (BraidClosure.mkR3 0 1 0, b₁),
         (BraidClosure.mkR3 0 0 (-1), -a₂), (BraidClosure.mkR3 0 0 1, b₂)]
    have hBoxMem : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (x : R3),
        x ∈ polyCellSet (mkBoxCell a₀ b₀ a₁ b₁ a₂ b₂) ↔
          a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂ := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ x
      simp only [polyCellSet, mkBoxCell, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMk]
      constructor
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hBoxNonempty : ∀ {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ},
        a₀ < b₀ → a₁ < b₁ → a₂ < b₂ →
        (interior (polyCellSet (mkBoxCell a₀ b₀ a₁ b₁ a₂ b₂))).Nonempty := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ h0 h1 h2
      refine hStrictInt _ (BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)) ?_
      simp only [mkBoxCell, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, hInnerMk]
      change (-1) * ((a₀ + b₀) / 2) + 0 * ((a₁ + b₁) / 2) + 0 * ((a₂ + b₂) / 2) < -a₀ ∧
        1 * ((a₀ + b₀) / 2) + 0 * ((a₁ + b₁) / 2) + 0 * ((a₂ + b₂) / 2) < b₀ ∧
        0 * ((a₀ + b₀) / 2) + (-1) * ((a₁ + b₁) / 2) + 0 * ((a₂ + b₂) / 2) < -a₁ ∧
        0 * ((a₀ + b₀) / 2) + 1 * ((a₁ + b₁) / 2) + 0 * ((a₂ + b₂) / 2) < b₁ ∧
        0 * ((a₀ + b₀) / 2) + 0 * ((a₁ + b₁) / 2) + (-1) * ((a₂ + b₂) / 2) < -a₂ ∧
        0 * ((a₀ + b₀) / 2) + 0 * ((a₁ + b₁) / 2) + 1 * ((a₂ + b₂) / 2) < b₂
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    let extBox : Fin 5 → PolyCell3 := fun j =>
      sel5
        (mkBoxCell (7 / 4) (9 / 4) 1 (9 / 4) (-(1 / 4)) (1 / 4))
        (mkBoxCell (7 / 4) (9 / 4) (-(9 / 4)) (-1) (-(1 / 4)) (1 / 4))
        (mkBoxCell (-(9 / 4)) (-(7 / 4)) (-(9 / 4)) (9 / 4) (-(1 / 4)) (1 / 4))
        (mkBoxCell (-(7 / 4)) (7 / 4) (7 / 4) (9 / 4) (-(1 / 4)) (1 / 4))
        (mkBoxCell (-(7 / 4)) (7 / 4) (-(9 / 4)) (-(7 / 4)) (-(1 / 4)) (1 / 4))
        j.val
    have hExtNonempty : ∀ j : Fin 5, (interior (polyCellSet (extBox j))).Nonempty := by
      intro j
      fin_cases j <;>
        simp only [extBox, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
          hS5_0, hS5_1, hS5_2, hS5_3, hS5_4] <;>
        exact hBoxNonempty (by norm_num) (by norm_num) (by norm_num)
    have hExtEqId : ∀ j : Fin 5,
        Set.EqOn (plEastDehnTwistStep 1) (AffineMap.id ℝ R3) (polyCellSet (extBox j)) := by
      intro j x hx
      change plEastDehnTwistStep 1 x = x
      fin_cases j <;>
        simp only [extBox, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
          hS5_0, hS5_1, hS5_2, hS5_3, hS5_4] at hx <;> rw [hBoxMem] at hx
      · rcases hx with ⟨h0a, h0b, h1a, _, h2a, h2b⟩
        by_cases h1_le : x 1 ≤ 1
        · have hx1_eq : x 1 = 1 := le_antisymm h1_le h1a
          have hcond : 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4 :=
            ⟨h0a, h0b, by linarith, h1_le, abs_le.mpr ⟨h2a, h2b⟩⟩
          have hstepFn : (fun p : ℝ × ℝ => if (1 : ℝ) ≥ 0 then (-p.2, p.1) else (p.2, -p.1)) =
              (fun p : ℝ × ℝ => (-p.2, p.1)) := by funext p; norm_num
          unfold plEastDehnTwistStep
          simp only [hcond, and_self, ↓reduceIte, hstepFn]
          rw [hx1_eq]
          have hu4 : (2 * ((1 : ℝ) + 1)) = ((4 : ℕ) : ℝ) := by norm_num
          have hfl4 : Int.floor (2 * ((1 : ℝ) + 1)) = 4 := by rw [hu4, Int.floor_natCast]; rfl
          have hk3 : min 3 (Int.floor (2 * ((1 : ℝ) + 1))).toNat = 3 := by rw [hfl4]; decide
          have ht1 : 2 * ((1 : ℝ) + 1) - ((min 3 (Int.floor (2 * ((1 : ℝ) + 1))).toNat : ℕ) : ℝ) = 1 := by
            rw [hk3]; norm_num
          set w := (4 * (x 0 - 2), 4 * x 2)
          have hrot3 : ((fun p : ℝ × ℝ => (-p.2, p.1))^[3]) w = (w.2, -w.1) := by
            dsimp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
            exact Prod.ext (neg_neg w.2) rfl
          have hnorm3 : max (|w.2|) (|-w.1|) ≤ 1 := by
            rw [abs_neg, max_comm]
            exact max_le (abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
              (abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
          change BraidClosure.mkR3 (2 + (twist90SubBox 1 _ _ _).1 / 4) 1 ((twist90SubBox 1 _ _ _).2 / 4) = x
          rw [ht1, hk3, hrot3, hTwist_t1 w.2 (-w.1) hnorm3, neg_neg]
          ext i
          fin_cases i
          · change 2 + (4 * (x 0 - 2)) / 4 = x 0; ring
          · exact hx1_eq.symm
          · change (4 * x 2) / 4 = x 2; ring
        · unfold plEastDehnTwistStep
          have hn : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) :=
            fun hc => h1_le hc.2.2.2.1
          simp only [hn, ↓reduceIte]
      · rcases hx with ⟨h0a, h0b, _, h1b, h2a, h2b⟩
        by_cases h1_ge : -1 ≤ x 1
        · have hx1_eq : x 1 = -1 := le_antisymm h1b h1_ge
          have hcond : 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4 :=
            ⟨h0a, h0b, h1_ge, by linarith, abs_le.mpr ⟨h2a, h2b⟩⟩
          have hstepFn : (fun p : ℝ × ℝ => if (1 : ℝ) ≥ 0 then (-p.2, p.1) else (p.2, -p.1)) =
              (fun p : ℝ × ℝ => (-p.2, p.1)) := by funext p; norm_num
          unfold plEastDehnTwistStep
          simp only [hcond, and_self, ↓reduceIte, hstepFn]
          rw [hx1_eq]
          have hu0 : (2 * ((-1 : ℝ) + 1)) = ((0 : ℕ) : ℝ) := by norm_num
          have hfl0 : Int.floor (2 * ((-1 : ℝ) + 1)) = 0 := by rw [hu0, Int.floor_natCast]; rfl
          have hk0 : min 3 (Int.floor (2 * ((-1 : ℝ) + 1))).toNat = 0 := by rw [hfl0]; decide
          have ht0 : 2 * ((-1 : ℝ) + 1) - ((min 3 (Int.floor (2 * ((-1 : ℝ) + 1))).toNat : ℕ) : ℝ) = 0 := by
            rw [hk0]; norm_num
          set w := (4 * (x 0 - 2), 4 * x 2)
          have hnorm0 : max (|w.1|) (|w.2|) ≤ 1 :=
            max_le (abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
              (abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩)
          change BraidClosure.mkR3 (2 + (twist90SubBox 1 _ _ _).1 / 4) (-1) ((twist90SubBox 1 _ _ _).2 / 4) = x
          rw [ht0, hk0, Function.iterate_zero_apply, hTwist_t0 w.1 w.2 hnorm0]
          ext i
          fin_cases i
          · change 2 + (4 * (x 0 - 2)) / 4 = x 0; ring
          · exact hx1_eq.symm
          · change (4 * x 2) / 4 = x 2; ring
        · unfold plEastDehnTwistStep
          have hn : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) :=
            fun hc => h1_ge hc.2.2.1
          simp only [hn, ↓reduceIte]
      · unfold plEastDehnTwistStep
        have hn : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) :=
          fun hc => by linarith [hx.2.1, hc.1]
        simp only [hn, ↓reduceIte]
      · unfold plEastDehnTwistStep
        have hn : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) :=
          fun hc => by linarith [hx.2.2.1, hc.2.2.2.1]
        simp only [hn, ↓reduceIte]
      · unfold plEastDehnTwistStep
        have hn : ¬ (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) :=
          fun hc => by linarith [hx.2.2.2.1, hc.2.2.1]
        simp only [hn, ↓reduceIte]
    let cellOfIdx : ((Fin 4 × Fin 4) × Fin 4) ⊕ Fin 5 → PolyCell3
      | Sum.inl ⟨⟨k, s⟩, b⟩ => eastCell k s b
      | Sum.inr j => extBox j
    have hExtDisj : ∀ j₁ j₂ : Fin 5, j₁ ≠ j₂ →
        Disjoint (interior (polyCellSet (extBox j₁))) (interior (polyCellSet (extBox j₂))) := by
      intro j₁ j₂ hne
      fin_cases j₁ <;> fin_cases j₂
      all_goals try exact absurd rfl hne
      all_goals simp only [extBox, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
        hS5_0, hS5_1, hS5_2, hS5_3, hS5_4]
      · exact hSepLin 0 (-1) 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin (-1) 0 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin (-1) 0 0 (-7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 (-1) 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 1 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin (-1) 0 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 1 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin (-1) 0 0 (-7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 1 0 0 (-7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 1 0 0 (-7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 1 0 0 (-7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 1 0 0 (-7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 1 0 0 (7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 (-1) 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin (-1) 0 0 (7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 (-1) 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 1 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 1 0 0 (7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin (-1) 0 0 (7 / 4) (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 1 0 0 (by norm_num)
          (fun x hx => by rw [hBoxMem] at hx; linarith) (fun x hx => by rw [hBoxMem] at hx; linarith)
    have hBeastExtDisj : ∀ j : Fin 5, Disjoint (interior B_east) (interior (polyCellSet (extBox j))) := by
      intro j
      fin_cases j <;>
        simp only [extBox, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
          hS5_0, hS5_1, hS5_2, hS5_3, hS5_4]
      · exact hSepLin 0 1 0 1 (by norm_num)
          (fun x hx => by linarith [hx.2.2.2.1]) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 (-1) 0 1 (by norm_num)
          (fun x hx => by linarith [hx.2.2.1]) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin (-1) 0 0 0 (by norm_num)
          (fun x hx => by linarith [hx.1]) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 1 0 1 (by norm_num)
          (fun x hx => by linarith [hx.2.2.2.1]) (fun x hx => by rw [hBoxMem] at hx; linarith)
      · exact hSepLin 0 (-1) 0 1 (by norm_num)
          (fun x hx => by linarith [hx.2.2.1]) (fun x hx => by rw [hBoxMem] at hx; linarith)
    have hEastDisj : ∀ (k₁ s₁ b₁ k₂ s₂ b₂ : Fin 4),
        ((k₁, s₁), b₁) ≠ ((k₂, s₂), b₂) →
        Disjoint (interior (polyCellSet (eastCell k₁ s₁ b₁)))
          (interior (polyCellSet (eastCell k₂ s₂ b₂))) := by
      have hK_lt : ∀ {k₁ k₂ : Fin 4} (s₁ b₁ s₂ b₂ : Fin 4), k₁.val < k₂.val →
          Disjoint (interior (polyCellSet (eastCell k₁ s₁ b₁)))
            (interior (polyCellSet (eastCell k₂ s₂ b₂))) := by
        intro k₁ k₂ s₁ b₁ s₂ b₂ hlt
        have hle : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
        refine hSepLin 0 2 0 ((k₁.val : ℝ) - 1) (by norm_num) ?_ ?_
        · intro x hx
          rw [hEastMem] at hx
          have ht1 := (hBaseBounds b₁ hx).2.1
          change 2 * x 1 + 2 - (k₁.val : ℝ) ≤ 1 at ht1
          linarith
        · intro x hx
          rw [hEastMem] at hx
          have ht0 := (hBaseBounds b₂ hx).1
          change 0 ≤ 2 * x 1 + 2 - (k₂.val : ℝ) at ht0
          linarith
      have hSectorSigns : ∀ (k s b : Fin 4) (x : R3),
          x ∈ polyCellSet (eastCell k s b) →
          let z := rotVec k (4 * (x 0 - 2), 4 * x 2)
          sel4P
            (0 ≤ z.1 - z.2 ∧ 0 ≤ z.1 + z.2)
            (z.1 - z.2 ≤ 0 ∧ 0 ≤ z.1 + z.2)
            (z.1 - z.2 ≤ 0 ∧ z.1 + z.2 ≤ 0)
            (0 ≤ z.1 - z.2 ∧ z.1 + z.2 ≤ 0)
            s.val := by
        intro k s b x hx
        rw [hEastMem] at hx
        obtain ⟨_, _, _, _, hy2_lo, hy2_hi⟩ := hBaseBounds b hx
        have hsm : rotVec s ((eastCoords k s x).2.1, (eastCoords k s x).2.2) =
            rotVec k (4 * (x 0 - 2), 4 * x 2) := by
          dsimp only [eastCoords]
          rw [hRot_add_idx]
          have hmod : (s.val + (mIdx k s).val) % 4 = k.val := by
            dsimp only [mIdx]; fin_cases k <;> fin_cases s <;> decide
          have hfin : (⟨(s.val + (mIdx k s).val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = k :=
            Fin.ext hmod
          rw [hfin]
        dsimp only
        rw [← hsm]
        fin_cases s <;>
          dsimp (config := { failIfUnchanged := false }) only at hy2_lo hy2_hi ⊢ <;>
          simp (config := { failIfUnchanged := false }) only [rotVec, Fin.zero_eta, Fin.mk_one,
            Fin.val_zero, Fin.val_one, hS4_0, hS4_1, hS4_2, hS4_3,
            hS4P_0, hS4P_1, hS4P_2, hS4P_3] at hy2_lo hy2_hi ⊢ <;>
          exact ⟨by linarith, by linarith⟩
      have hSepZDiff : ∀ (k : Fin 4) {S₁ S₂ : Set R3},
          (∀ x ∈ S₁, (rotVec k (4 * (x 0 - 2), 4 * x 2)).1 -
            (rotVec k (4 * (x 0 - 2), 4 * x 2)).2 ≤ 0) →
          (∀ x ∈ S₂, 0 ≤ (rotVec k (4 * (x 0 - 2), 4 * x 2)).1 -
            (rotVec k (4 * (x 0 - 2), 4 * x 2)).2) →
          Disjoint (interior S₁) (interior S₂) := by
        intro k S₁ S₂ h1 h2
        fin_cases k <;>
          simp only [rotVec, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
            hS4_0, hS4_1, hS4_2, hS4_3] at h1 h2
        · exact hSepLin 4 0 (-4) 8 (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
        · exact hSepLin (-4) 0 (-4) (-8) (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
        · exact hSepLin (-4) 0 4 (-8) (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
        · exact hSepLin 4 0 4 8 (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
      have hSepZSum : ∀ (k : Fin 4) {S₁ S₂ : Set R3},
          (∀ x ∈ S₁, (rotVec k (4 * (x 0 - 2), 4 * x 2)).1 +
            (rotVec k (4 * (x 0 - 2), 4 * x 2)).2 ≤ 0) →
          (∀ x ∈ S₂, 0 ≤ (rotVec k (4 * (x 0 - 2), 4 * x 2)).1 +
            (rotVec k (4 * (x 0 - 2), 4 * x 2)).2) →
          Disjoint (interior S₁) (interior S₂) := by
        intro k S₁ S₂ h1 h2
        fin_cases k <;>
          simp only [rotVec, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
            hS4_0, hS4_1, hS4_2, hS4_3] at h1 h2
        · exact hSepLin 4 0 4 8 (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
        · exact hSepLin 4 0 (-4) 8 (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
        · exact hSepLin (-4) 0 (-4) (-8) (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
        · exact hSepLin (-4) 0 4 (-8) (by norm_num)
            (fun x hx => by linarith [h1 x hx]) (fun x hx => by linarith [h2 x hx])
      have hSepBaseForm : ∀ (k s : Fin 4) (q : (ℝ × ℝ × ℝ) × ℝ) {S₁ S₂ : Set R3},
          q.1.1 ≠ 0 →
          (∀ x ∈ S₁, evalIneq3 q (eastCoords k s x).1 (eastCoords k s x).2.1 (eastCoords k s x).2.2 ≤ q.2) →
          (∀ x ∈ S₂, q.2 ≤ evalIneq3 q (eastCoords k s x).1 (eastCoords k s x).2.1 (eastCoords k s x).2.2) →
          Disjoint (interior S₁) (interior S₂) := by
        intro k s q S₁ S₂ hq1 h1 h2
        let p := eastIneqToR3 k s q
        have hn_pos : 0 < (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 := by
          have hp1 : p.1 1 = 2 * q.1.1 := rfl
          have hsq1 : 0 < (p.1 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hq1)
          nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 2)]
        refine hSepLin (p.1 0) (p.1 1) (p.1 2) p.2 hn_pos ?_ ?_
        · intro x hx
          have hev := hEastIneqEval k s q x
          have hin : inner ℝ p.1 x = (p.1 0) * x 0 + (p.1 1) * x 1 + (p.1 2) * x 2 := hInnerMk _ _ _ x
          linarith [h1 x hx]
        · intro x hx
          have hev := hEastIneqEval k s q x
          have hin : inner ℝ p.1 x = (p.1 0) * x 0 + (p.1 1) * x 1 + (p.1 2) * x 2 := hInnerMk _ _ _ x
          linarith [h2 x hx]
      have hB_lt : ∀ (k s : Fin 4) {b₁ b₂ : Fin 4}, b₁.val < b₂.val →
          Disjoint (interior (polyCellSet (eastCell k s b₁)))
            (interior (polyCellSet (eastCell k s b₂))) := by
        intro k s b₁ b₂ hlt
        fin_cases b₁ <;> fin_cases b₂
        all_goals dsimp only at hlt ⊢
        all_goals try omega
        · refine hSepBaseForm k s ((2, 1, 0), 1) (by norm_num) ?_ ?_
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, Fin.zero_eta, Fin.val_zero, hS4_0,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
          · intro x hx; rw [hEastMem] at hx
            have hb := hBaseBounds ⟨1, by decide⟩ hx
            simp only [inBaseSet, baseIneqs, evalIneq3, Fin.mk_one, Fin.val_one, hS4_1,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
        · refine hSepBaseForm k s ((2, 1, 0), 1) (by norm_num) ?_ ?_
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, Fin.zero_eta, Fin.val_zero, hS4_0,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_2,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
        · refine hSepBaseForm k s ((2, 1, 0), 1) (by norm_num) ?_ ?_
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, Fin.zero_eta, Fin.val_zero, hS4_0,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_3,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
        · refine hSepBaseForm k s ((-2, 1, 0), -1) (by norm_num) ?_ ?_
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, Fin.mk_one, Fin.val_one, hS4_1,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_2,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
        · refine hSepBaseForm k s ((-2, 1, 0), -1) (by norm_num) ?_ ?_
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, Fin.mk_one, Fin.val_one, hS4_1,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_3,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
        · refine hSepBaseForm k s ((2, 0, 1), 1) (by norm_num) ?_ ?_
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_2,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
          · intro x hx; rw [hEastMem] at hx
            simp only [inBaseSet, baseIneqs, evalIneq3, hS4_3,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx ⊢
            linarith
      intro k₁ s₁ b₁ k₂ s₂ b₂ hne
      by_cases hk : k₁ = k₂
      · subst hk
        by_cases hs : s₁ = s₂
        · subst hs
          have hb_ne : b₁ ≠ b₂ := fun hb => hne (by rw [hb])
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb_ne) with hlt | hgt
          · exact hB_lt k₁ s₁ hlt
          · exact (hB_lt k₁ s₁ hgt).symm
        · fin_cases s₁ <;> fin_cases s₂
          all_goals try exact absurd rfl hs
          · exact (hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨1, by decide⟩ b₂ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨0, by decide⟩ b₁ x hx).1)).symm
          · exact (hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨2, by decide⟩ b₂ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨0, by decide⟩ b₁ x hx).1)).symm
          · exact (hSepZSum k₁
              (fun x hx => (hSectorSigns k₁ ⟨3, by decide⟩ b₂ x hx).2)
              (fun x hx => (hSectorSigns k₁ ⟨0, by decide⟩ b₁ x hx).2)).symm
          · exact hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨1, by decide⟩ b₁ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨0, by decide⟩ b₂ x hx).1)
          · exact (hSepZSum k₁
              (fun x hx => (hSectorSigns k₁ ⟨2, by decide⟩ b₂ x hx).2)
              (fun x hx => (hSectorSigns k₁ ⟨1, by decide⟩ b₁ x hx).2)).symm
          · exact hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨1, by decide⟩ b₁ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨3, by decide⟩ b₂ x hx).1)
          · exact hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨2, by decide⟩ b₁ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨0, by decide⟩ b₂ x hx).1)
          · exact hSepZSum k₁
              (fun x hx => (hSectorSigns k₁ ⟨2, by decide⟩ b₁ x hx).2)
              (fun x hx => (hSectorSigns k₁ ⟨1, by decide⟩ b₂ x hx).2)
          · exact hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨2, by decide⟩ b₁ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨3, by decide⟩ b₂ x hx).1)
          · exact hSepZSum k₁
              (fun x hx => (hSectorSigns k₁ ⟨3, by decide⟩ b₁ x hx).2)
              (fun x hx => (hSectorSigns k₁ ⟨0, by decide⟩ b₂ x hx).2)
          · exact (hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨1, by decide⟩ b₂ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨3, by decide⟩ b₁ x hx).1)).symm
          · exact (hSepZDiff k₁
              (fun x hx => (hSectorSigns k₁ ⟨2, by decide⟩ b₂ x hx).1)
              (fun x hx => (hSectorSigns k₁ ⟨3, by decide⟩ b₁ x hx).1)).symm
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
        · exact hK_lt s₁ b₁ s₂ b₂ hlt
        · exact (hK_lt s₂ b₂ s₁ b₁ hgt).symm
    have hProdNodup : ∀ {α β : Type} {l₁ : List α} {l₂ : List β},
        l₁.Nodup → l₂.Nodup → (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).Nodup := by
      intro α β l₁ l₂ hn1 hn2
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => hn2.map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
      refine hn1.pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    let eastIdxs : List ((Fin 4 × Fin 4) × Fin 4) :=
      ((List.finRange 4).flatMap (fun k => (List.finRange 4).map (fun s => (k, s)))).flatMap
        (fun ks => (List.finRange 4).map (fun b => (ks, b)))
    have hEastIdxs_mem : ∀ x : (Fin 4 × Fin 4) × Fin 4, x ∈ eastIdxs := by
      rintro ⟨⟨k, s⟩, b⟩
      dsimp only [eastIdxs]
      refine List.mem_flatMap.mpr ⟨(k, s), ?_, List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩⟩
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
        List.mem_map.mpr ⟨s, List.mem_finRange _, rfl⟩⟩
    let idxList69 : List (((Fin 4 × Fin 4) × Fin 4) ⊕ Fin 5) :=
      eastIdxs.map Sum.inl ++ (List.finRange 5).map Sum.inr
    have hIdx69_nodup : idxList69.Nodup := by
      have hnE : eastIdxs.Nodup :=
        hProdNodup (hProdNodup (List.nodup_finRange 4) (List.nodup_finRange 4)) (List.nodup_finRange 4)
      refine List.nodup_append.mpr ⟨hnE.map Sum.inl_injective,
        (List.nodup_finRange 5).map Sum.inr_injective, ?_⟩
      intro a ha1 b hb2 heq
      rcases List.mem_map.mp ha1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb2 with ⟨_, _, hcontra⟩
      cases (hcontra.trans heq.symm)
    have hIdx69_mem : ∀ idx : ((Fin 4 × Fin 4) × Fin 4) ⊕ Fin 5, idx ∈ idxList69 := by
      rintro (ksb | j)
      · exact List.mem_append_left _ (List.mem_map_of_mem (hEastIdxs_mem ksb))
      · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))
    let cells69 : List PolyCell3 := idxList69.map cellOfIdx
    have hCover69 : plSolidTorus (1 / 4) = {x : R3 | ∃ H ∈ cells69, x ∈ polyCellSet H} := by
      ext x
      simp only [cells69, List.mem_map, Set.mem_ofPred_eq]
      constructor
      · intro hx
        have hd : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ 1 / 4 := hx
        have hm_abs : |max (|x 0|) (|x 1|) - 2| ≤ 1 / 4 := le_trans (le_max_left _ _) hd
        have hx2_abs : |x 2| ≤ 1 / 4 := le_trans (le_max_right _ _) hd
        have hm_lo : 7 / 4 ≤ max (|x 0|) (|x 1|) := by linarith [(abs_le.mp hm_abs).1]
        have hm_hi : max (|x 0|) (|x 1|) ≤ 9 / 4 := by linarith [(abs_le.mp hm_abs).2]
        rcases abs_le.mp (le_trans (le_max_left _ _) hm_hi) with ⟨hx0_lo, hx0_hi⟩
        rcases abs_le.mp (le_trans (le_max_right _ _) hm_hi) with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx2_abs with ⟨hx2_lo, hx2_hi⟩
        by_cases hx0_west : x 0 ≤ -(7 / 4)
        · refine ⟨extBox ⟨2, by decide⟩, ⟨Sum.inr ⟨2, by decide⟩, hIdx69_mem _, rfl⟩, ?_⟩
          simp only [extBox, hS5_2]; rw [hBoxMem]
          exact ⟨hx0_lo, hx0_west, hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩
        · by_cases hx0_mid : x 0 < 7 / 4
          · have hx0_abs_lt : |x 0| < 7 / 4 := abs_lt.mpr ⟨by linarith, hx0_mid⟩
            have hx1_abs_ge : 7 / 4 ≤ |x 1| := by
              rcases le_max_iff.mp hm_lo with h0 | h1
              · linarith
              · exact h1
            rcases le_abs.mp hx1_abs_ge with hx1_pos | hx1_neg
            · refine ⟨extBox ⟨3, by decide⟩, ⟨Sum.inr ⟨3, by decide⟩, hIdx69_mem _, rfl⟩, ?_⟩
              simp only [extBox, hS5_3]; rw [hBoxMem]
              exact ⟨by linarith, le_of_lt hx0_mid, hx1_pos, hx1_hi, hx2_lo, hx2_hi⟩
            · refine ⟨extBox ⟨4, by decide⟩, ⟨Sum.inr ⟨4, by decide⟩, hIdx69_mem _, rfl⟩, ?_⟩
              simp only [extBox, hS5_4]; rw [hBoxMem]
              exact ⟨by linarith, le_of_lt hx0_mid, hx1_lo, by linarith, hx2_lo, hx2_hi⟩
          · have hx0_east : 7 / 4 ≤ x 0 := not_lt.mp hx0_mid
            by_cases hx1_south : x 1 ≤ -1
            · refine ⟨extBox ⟨1, by decide⟩, ⟨Sum.inr ⟨1, by decide⟩, hIdx69_mem _, rfl⟩, ?_⟩
              simp only [extBox, hS5_1]; rw [hBoxMem]
              exact ⟨hx0_east, hx0_hi, hx1_lo, hx1_south, hx2_lo, hx2_hi⟩
            · by_cases hx1_north : 1 ≤ x 1
              · refine ⟨extBox ⟨0, by decide⟩, ⟨Sum.inr ⟨0, by decide⟩, hIdx69_mem _, rfl⟩, ?_⟩
                simp only [extBox, hS5_0]; rw [hBoxMem]
                exact ⟨hx0_east, hx0_hi, hx1_north, hx1_hi, hx2_lo, hx2_hi⟩
              · let u := 2 * (x 1 + 1)
                have hu0 : 0 ≤ u := by dsimp only [u]; linarith
                have hu4 : u ≤ 4 := by dsimp only [u]; linarith
                have hk_ex : ∃ k : Fin 4, (k.val : ℝ) ≤ u ∧ u ≤ (k.val : ℝ) + 1 := by
                  by_cases c1 : u ≤ 1
                  · exact ⟨⟨0, by decide⟩, by norm_num; exact ⟨hu0, c1⟩⟩
                  · by_cases c2 : u ≤ 2
                    · exact ⟨⟨1, by decide⟩, by norm_num; exact ⟨by linarith, c2⟩⟩
                    · by_cases c3 : u ≤ 3
                      · exact ⟨⟨2, by decide⟩, by norm_num; exact ⟨by linarith, c3⟩⟩
                      · exact ⟨⟨3, by decide⟩, by norm_num; exact ⟨by linarith, hu4⟩⟩
                obtain ⟨k, hku_lo, hku_hi⟩ := hk_ex
                let z := rotVec k (4 * (x 0 - 2), 4 * x 2)
                have hz_max : max (|z.1|) (|z.2|) ≤ 1 := by
                  rw [hRot_norm k]
                  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                    (abs_le.mpr ⟨by linarith, by linarith⟩)
                rcases abs_le.mp (le_trans (le_max_left _ _) hz_max) with ⟨hz1_lo, hz1_hi⟩
                rcases abs_le.mp (le_trans (le_max_right _ _) hz_max) with ⟨hz2_lo, hz2_hi⟩
                have hs_ex : ∃ s : Fin 4,
                    let y := rotVec (mIdx k s) (4 * (x 0 - 2), 4 * x 2)
                    0 ≤ y.1 ∧ y.1 ≤ 1 ∧ -y.1 ≤ y.2 ∧ y.2 ≤ y.1 := by
                  have hy_eq_s : ∀ s : Fin 4,
                      rotVec (mIdx k s) (4 * (x 0 - 2), 4 * x 2) =
                        rotVec ⟨(4 - s.val) % 4, Nat.mod_lt _ (by decide)⟩ z := by
                    intro s
                    dsimp only [z]
                    rw [hRot_add_idx]
                    have hmod : (((4 - s.val) % 4) + k.val) % 4 = (mIdx k s).val := by
                      dsimp only [mIdx]; fin_cases k <;> fin_cases s <;> decide
                    have hfin : (⟨(((4 - s.val) % 4) + k.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                        mIdx k s := Fin.ext hmod
                    rw [hfin]
                  by_cases d1 : z.2 ≤ z.1
                  · by_cases d2 : -z.1 ≤ z.2
                    · refine ⟨⟨0, by decide⟩, ?_⟩; dsimp only; rw [hy_eq_s ⟨0, by decide⟩]
                      simp only [rotVec, Nat.mod_self, hS4_0]
                      exact ⟨by linarith, hz1_hi, d2, d1⟩
                    · refine ⟨⟨3, by decide⟩, ?_⟩; dsimp only; rw [hy_eq_s ⟨3, by decide⟩]
                      simp only [rotVec, show (4 - 3) % 4 = 1 by decide, hS4_1]
                      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                  · by_cases d2 : -z.2 ≤ z.1
                    · refine ⟨⟨1, by decide⟩, ?_⟩; dsimp only; rw [hy_eq_s ⟨1, by decide⟩]
                      simp only [rotVec, show (4 - 1) % 4 = 3 by decide, hS4_3]
                      exact ⟨by linarith, hz2_hi, by linarith, by linarith⟩
                    · refine ⟨⟨2, by decide⟩, ?_⟩; dsimp only; rw [hy_eq_s ⟨2, by decide⟩]
                      simp only [rotVec, show (4 - 2) % 4 = 2 by decide, hS4_2]
                      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
                obtain ⟨s, hy1_0, hy1_1, hy2_lo, hy2_hi⟩ := hs_ex
                have ht0 : 0 ≤ (eastCoords k s x).1 := by
                  change 0 ≤ 2 * x 1 + 2 - (k.val : ℝ); dsimp only [u] at hku_lo; linarith
                have ht1 : (eastCoords k s x).1 ≤ 1 := by
                  change 2 * x 1 + 2 - (k.val : ℝ) ≤ 1; dsimp only [u] at hku_hi; linarith
                obtain ⟨b, hb⟩ := hBaseCover ht0 ht1 hy1_0 hy1_1 hy2_lo hy2_hi
                refine ⟨eastCell k s b, ⟨Sum.inl ((k, s), b), hIdx69_mem _, rfl⟩, ?_⟩
                rwa [hEastMem]
      · rintro ⟨_, ⟨idx, _, rfl⟩, hx⟩
        change max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ 1 / 4
        rcases idx with ⟨⟨k, s⟩, b⟩ | j
        · rcases hEastSubBeast k s b hx with ⟨h0a, h0b, h1a, h1b, h2⟩
          have hm_eq : max (|x 0|) (|x 1|) = x 0 := by
            rw [abs_of_nonneg (by linarith)]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          rw [hm_eq]
          exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h2
        · dsimp only [cellOfIdx] at hx
          fin_cases j <;>
            simp only [extBox, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
              hS5_0, hS5_1, hS5_2, hS5_3, hS5_4] at hx <;>
            rw [hBoxMem] at hx <;>
            rcases hx with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          · have hm1 : 7 / 4 ≤ max (|x 0|) (|x 1|) :=
              le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _)
            have hm2 : max (|x 0|) (|x 1|) ≤ 9 / 4 :=
              max_le (abs_le.mpr ⟨by linarith, h0b⟩) (abs_le.mpr ⟨by linarith, h1b⟩)
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩)
          · have hm1 : 7 / 4 ≤ max (|x 0|) (|x 1|) :=
              le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _)
            have hm2 : max (|x 0|) (|x 1|) ≤ 9 / 4 :=
              max_le (abs_le.mpr ⟨by linarith, h0b⟩) (abs_le.mpr ⟨h1a, by linarith⟩)
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩)
          · have hm1 : 7 / 4 ≤ max (|x 0|) (|x 1|) :=
              le_trans (by linarith [neg_le_abs (x 0)]) (le_max_left _ _)
            have hm2 : max (|x 0|) (|x 1|) ≤ 9 / 4 :=
              max_le (abs_le.mpr ⟨h0a, by linarith⟩) (abs_le.mpr ⟨h1a, h1b⟩)
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩)
          · have hm1 : 7 / 4 ≤ max (|x 0|) (|x 1|) :=
              le_trans (by linarith [le_abs_self (x 1)]) (le_max_right _ _)
            have hm2 : max (|x 0|) (|x 1|) ≤ 9 / 4 :=
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h1b⟩)
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩)
          · have hm1 : 7 / 4 ≤ max (|x 0|) (|x 1|) :=
              le_trans (by linarith [neg_le_abs (x 1)]) (le_max_right _ _)
            have hm2 : max (|x 0|) (|x 1|) ≤ 9 / 4 :=
              max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1a, by linarith⟩)
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩)
    have hAffCells69 : ∀ H ∈ cells69,
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (plEastDehnTwistStep 1) A (polyCellSet H) := by
      intro H hH
      rcases List.mem_map.mp hH with ⟨⟨⟨k, s⟩, b⟩ | j, _, rfl⟩
      · obtain ⟨A, hA⟩ := hEastIsAff k s b
        exact ⟨A, (hEastEqOn k s b).trans (fun x _ => hA x)⟩
      · exact ⟨AffineMap.id ℝ R3, hExtEqId j⟩
    have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have heq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [heq]; exact isClosed_univ
      | cons p rest ih =>
        have heq : polyCellSet (p :: rest) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
          ext x; simp [polyCellSet]
        rw [heq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hContUnion : ∀ L : List PolyCell3,
        (∀ H ∈ L, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (plEastDehnTwistStep 1) A (polyCellSet H)) →
        IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
        ContinuousOn (plEastDehnTwistStep 1) {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
      intro L
      induction L with
      | nil =>
        intro _
        have heq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by ext x; simp
        rw [heq]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      | cons H rest ih =>
        intro hL
        obtain ⟨hClosedRest, hContRest⟩ := ih (fun C hC => hL C (List.mem_cons_of_mem H hC))
        obtain ⟨A, hA⟩ := hL H List.mem_cons_self
        have hContH : ContinuousOn (plEastDehnTwistStep 1) (polyCellSet H) :=
          A.continuous_of_finiteDimensional.continuousOn.congr hA
        have heq : {x : R3 | ∃ C ∈ H :: rest, x ∈ polyCellSet C} =
            polyCellSet H ∪ {x : R3 | ∃ C ∈ rest, x ∈ polyCellSet C} := by
          ext x; simp [or_and_right, exists_or]
        rw [heq]
        exact ⟨(hCellClosed H).union hClosedRest,
          hContH.union_of_isClosed hContRest (hCellClosed H) hClosedRest⟩
    have hContOn : ContinuousOn (plEastDehnTwistStep 1) (plSolidTorus (1 / 4)) := by
      rw [hCover69]
      exact (hContUnion cells69 hAffCells69).2
    refine ⟨hContOn, cells69, ⟨?_, ?_, hCover69⟩, hAffCells69⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨⟨⟨k, s⟩, b⟩ | j, _, rfl⟩
      · exact hEastNonempty k s b
      · exact hExtNonempty j
    · intro i j hij
      have hi : i.val < idxList69.length := by simpa [cells69] using i.isLt
      have hj : j.val < idxList69.length := by simpa [cells69] using j.isLt
      change Disjoint (interior (polyCellSet ((idxList69.map cellOfIdx)[i.val]'i.isLt)))
        (interior (polyCellSet ((idxList69.map cellOfIdx)[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      set α := idxList69[i.val]'hi
      set β := idxList69[j.val]'hj
      have hne : α ≠ β := fun heq => hij (Fin.ext ((hIdx69_nodup.getElem_inj_iff).mp heq))
      rcases α with ⟨⟨k₁, s₁⟩, b₁⟩ | j₁ <;> rcases β with ⟨⟨k₂, s₂⟩, b₂⟩ | j₂
      · exact hEastDisj k₁ s₁ b₁ k₂ s₂ b₂ (fun h => hne (congr_arg Sum.inl h))
      · exact (hBeastExtDisj j₂).mono (interior_mono (hEastSubBeast k₁ s₁ b₁)) le_rfl
      · exact ((hBeastExtDisj j₁).mono (interior_mono (hEastSubBeast k₂ s₂ b₂)) le_rfl).symm
      · exact hExtDisj j₁ j₂ (fun h => hne (congr_arg Sum.inr h))
  
  have hS3 : ∀ (D X_big : Set R3), D ⊆ X_big → D ⊆ closure (interior D) →
      (∀ (f g : R3 → R3),
        IsPiecewiseAffineMapOn D f → Set.InjOn f D → Set.MapsTo f D D →
        IsPiecewiseAffineMapOn D g → IsPiecewiseAffineMapOn D (g ∘ f)) ∧
      (∀ (Ψ₁' Ψ₁'_inv Ψ₂' Ψ₂'_inv T : R3 → R3),
        IsPLHomeoOn X_big (Ψ₁' '' X_big) Ψ₁' Ψ₁'_inv →
        IsPLHomeoOn X_big (Ψ₂' '' X_big) Ψ₂' Ψ₂'_inv →
        IsPiecewiseAffineMapOn D T → Set.InjOn T D → Set.MapsTo T D D →
        IsPiecewiseAffineMapOn (Ψ₁' '' D) (fun x => Ψ₂' (T (Ψ₁'_inv x)))) := by
    clear Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPL₁ hPL₂ ε₁ ε₂ m hε₁ hε₂
      hParam_coord hCoord_fst hParam_rot_pos hTwist_rot
      hConj hInv_left hInv_right hDist_step hTwist_props hPA_pos
    intro D X_big hSub hReg
    classical
    have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
        have heq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [heq]; exact isClosed_univ
      | cons p rest ih =>
        have heq : polyCellSet (p :: rest) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
          ext x; simp [polyCellSet]
        rw [heq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hCellAppend : ∀ H K : PolyCell3, polyCellSet (H ++ K) = polyCellSet H ∩ polyCellSet K := by
      intro H K
      ext x
      simp only [polyCellSet, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
        fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
    have hUnionClosed : ∀ L : List PolyCell3, IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
      intro L
      induction L with
      | nil =>
        have heq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by ext x; simp
        rw [heq]; exact isClosed_empty
      | cons H rest ih =>
        have heq : {x : R3 | ∃ C ∈ H :: rest, x ∈ polyCellSet C} =
            polyCellSet H ∪ {x : R3 | ∃ C ∈ rest, x ∈ polyCellSet C} := by
          ext x; simp [or_and_right, exists_or]
        rw [heq]
        exact (hCellClosed H).union ih
    have hEmptyIntUnion : ∀ L : List PolyCell3,
        (∀ H ∈ L, interior (polyCellSet H) = ∅) →
        interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
      intro L
      induction L with
      | nil =>
        intro _
        have heq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by ext x; simp
        rw [heq, interior_empty]
      | cons H rest ih =>
        intro hL
        let A := polyCellSet H
        let B := {x : R3 | ∃ C ∈ rest, x ∈ polyCellSet C}
        have heq : {x : R3 | ∃ C ∈ H :: rest, x ∈ polyCellSet C} = A ∪ B := by
          ext x; simp [A, B, or_and_right, exists_or]
        rw [heq]
        have hIntA : interior A = ∅ := hL H List.mem_cons_self
        have hIntB : interior B = ∅ := ih (fun C hC => hL C (List.mem_cons_of_mem H hC))
        have hClosedA : IsClosed A := hCellClosed H
        ext z
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hz
        by_cases hSubA : interior (A ∪ B) ⊆ A
        · have hzA : z ∈ interior A := interior_maximal hSubA isOpen_interior hz
          rw [hIntA] at hzA
          exact hzA
        · obtain ⟨w, hw_int, hw_nA⟩ := Set.not_subset.mp hSubA
          have hOpenV : IsOpen (interior (A ∪ B) \ A) := isOpen_interior.sdiff hClosedA
          have hSubB : interior (A ∪ B) \ A ⊆ B := by
            rintro y ⟨hy_int, hy_nA⟩
            rcases interior_subset hy_int with hyA | hyB
            · exact absurd hyA hy_nA
            · exact hyB
          have hwB : w ∈ interior B := interior_maximal hSubB hOpenV ⟨hw_int, hw_nA⟩
          rw [hIntB] at hwB
          exact hwB
    have hFilterCover : ∀ {α : Type} (idxs : List α) (cellFn : α → PolyCell3),
        D = {x : R3 | ∃ a ∈ idxs, x ∈ polyCellSet (cellFn a)} →
        D = {x : R3 | ∃ a ∈ idxs.filter (fun a => decide (interior (polyCellSet (cellFn a))).Nonempty),
          x ∈ polyCellSet (cellFn a)} := by
      intro α idxs cellFn hD_eq
      let good := idxs.filter (fun a => decide (interior (polyCellSet (cellFn a))).Nonempty)
      let bad := idxs.filter (fun a => !decide (interior (polyCellSet (cellFn a))).Nonempty)
      let U_pos := {x : R3 | ∃ a ∈ good, x ∈ polyCellSet (cellFn a)}
      let U_zero := {x : R3 | ∃ a ∈ bad, x ∈ polyCellSet (cellFn a)}
      have hPos_eq : U_pos = {x : R3 | ∃ H ∈ good.map cellFn, x ∈ polyCellSet H} := by
        ext x; simp [U_pos]
      have hZero_eq : U_zero = {x : R3 | ∃ H ∈ bad.map cellFn, x ∈ polyCellSet H} := by
        ext x; simp [U_zero]
      have hClosed_pos : IsClosed U_pos := hPos_eq ▸ hUnionClosed (good.map cellFn)
      have hInt_zero : interior U_zero = ∅ := by
        rw [hZero_eq]
        refine hEmptyIntUnion (bad.map cellFn) ?_
        intro H hH
        rcases List.mem_map.mp hH with ⟨a, ha_bad, rfl⟩
        have hndec : (!decide (interior (polyCellSet (cellFn a))).Nonempty) = true :=
          (List.mem_filter.mp ha_bad).2
        have hnot : ¬ (interior (polyCellSet (cellFn a))).Nonempty := by
          simpa using hndec
        exact Set.not_nonempty_iff_eq_empty.mp hnot
      have hSub_zero : interior D \ U_pos ⊆ U_zero := by
        rintro x ⟨hx_int, hx_npos⟩
        have hxD : x ∈ D := interior_subset hx_int
        rw [hD_eq] at hxD
        rcases hxD with ⟨a, ha, hxa⟩
        by_cases hne : (interior (polyCellSet (cellFn a))).Nonempty
        · exfalso
          exact hx_npos ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hne⟩, hxa⟩
        · exact ⟨a, List.mem_filter.mpr ⟨ha, by simp [hne]⟩, hxa⟩
      have hOpen_diff : IsOpen (interior D \ U_pos) := isOpen_interior.sdiff hClosed_pos
      have hInt_sub : interior D ⊆ U_pos := by
        intro x hx
        by_contra hnx
        have hx_z : x ∈ interior U_zero := interior_maximal hSub_zero hOpen_diff ⟨hx, hnx⟩
        rw [hInt_zero] at hx_z
        exact hx_z
      have hD_sub_pos : D ⊆ U_pos := le_trans hReg (closure_minimal hInt_sub hClosed_pos)
      have hPos_sub_D : U_pos ⊆ D := by
        rintro x ⟨a, ha_good, hxa⟩
        rw [hD_eq]
        exact ⟨a, (List.mem_filter.mp ha_good).1, hxa⟩
      exact Set.Subset.antisymm hD_sub_pos hPos_sub_D
    let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun B K =>
      K.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))
    have hAff_decomp : ∀ (B : R3 →ᵃ[ℝ] R3) (x : R3), B x = B.linear x + B 0 := by
      intro B x
      simpa only [vadd_eq_add, add_zero] using B.map_vadd (0 : R3) x
    have hPullbackSet : ∀ (B : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
        polyCellSet (pullbackCell B K) = B ⁻¹' polyCellSet K := by
      intro B K
      ext x
      simp only [polyCellSet, pullbackCell, List.mem_map, Set.mem_ofPred_eq, Set.mem_preimage,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun p _ => ?_
      rw [LinearMap.adjoint_inner_left, hAff_decomp B x, inner_add_right]
      constructor <;> intro h <;> linarith
    have hUpgradeAff : ∀ (A : R3 →ᵃ[ℝ] R3) (S : Set R3),
        (interior S).Nonempty → Set.InjOn A S →
        ∃ (e : R3 ≃ᵃ[ℝ] R3) (h : R3 ≃ₜ R3),
          e.toAffineMap = A ∧ (∀ x, h x = e x) ∧ (∀ y, h.symm y = e.symm y) := by
      intro A S ⟨x₀, hx₀⟩ hInjS
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
      have hInjLin : Function.Injective A.linear := by
        intro v₁ v₂ hEqL
        by_contra hne
        let v : R3 := v₁ - v₂
        have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let t : ℝ := δ / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
        have hx₀_S : x₀ ∈ S := interior_subset (hBall (Metric.mem_ball_self hδ_pos))
        have hxt_S : x₀ + t • v ∈ S := by
          refine interior_subset (hBall ?_)
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hcalc : t * ‖v‖ = δ / 2 := by
            dsimp only [t]
            field_simp [ne_of_gt hv_pos]
          linarith
        have hLv : A.linear v = 0 := by
          dsimp only [v]
          rw [map_sub, hEqL, sub_self]
        have hA_eq : A (x₀ + t • v) = A x₀ := by
          rw [hAff_decomp A (x₀ + t • v), hAff_decomp A x₀, map_add, map_smul, hLv, smul_zero, add_zero]
        have heq_x : x₀ + t • v = x₀ := hInjS hxt_S hx₀_S hA_eq
        have htv : t • v = 0 := by simpa only [add_sub_cancel_left] using sub_eq_zero.mpr heq_x
        rcases smul_eq_zero.mp htv with ht0 | hv0
        · linarith
        · exact hv_ne hv0
      let e_lin : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInjLin
      have hBijA : Function.Bijective A := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          rw [hAff_decomp A x, hAff_decomp A y] at hxy
          exact hInjLin (add_right_cancel hxy)
        · intro z
          refine ⟨e_lin.symm (z - A 0), ?_⟩
          rw [hAff_decomp A]
          have he_apply : A.linear (e_lin.symm (z - A 0)) = e_lin (e_lin.symm (z - A 0)) := rfl
          rw [he_apply, e_lin.apply_symm_apply, sub_add_cancel]
      let e : R3 ≃ᵃ[ℝ] R3 := AffineEquiv.ofBijective hBijA
      have he_aff : e.toAffineMap = A := AffineMap.ext (fun x => AffineEquiv.ofBijective_apply hBijA x)
      let h : R3 ≃ₜ R3 := {
        toEquiv := e.toEquiv
        continuous_toFun := e.toAffineMap.continuous_of_finiteDimensional
        continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional
      }
      exact ⟨e, h, he_aff, fun _ => rfl, fun _ => rfl⟩
    have hProdNodup : ∀ {α β : Type} {l₁ : List α} {l₂ : List β},
        l₁.Nodup → l₂.Nodup → (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).Nodup := by
      intro α β l₁ l₂ hn1 hn2
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => hn2.map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
      refine hn1.pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    refine ⟨?_, ?_⟩
    · intro f g hPA_f hInj_f hMaps_f hPA_g
      obtain ⟨hCont_f, cells_f, hPart_f, hAff_f⟩ := hPA_f
      obtain ⟨hCont_g, cells_g, hPart_g, hAff_g⟩ := hPA_g
      have hCont_gf : ContinuousOn (g ∘ f) D := hCont_g.comp hCont_f hMaps_f
      have hSub_f : ∀ i : Fin cells_f.length, polyCellSet cells_f[i] ⊆ D := by
        intro i x hx
        rw [hPart_f.2.2]
        exact ⟨cells_f[i], List.getElem_mem _, hx⟩
      have hUp_f : ∀ i : Fin cells_f.length,
          ∃ (e : R3 ≃ᵃ[ℝ] R3) (h : R3 ≃ₜ R3),
            Set.EqOn f e.toAffineMap (polyCellSet cells_f[i]) ∧
            (∀ x, h x = e x) ∧ (∀ y, h.symm y = e.symm y) := by
        intro i
        obtain ⟨A, hA⟩ := hAff_f cells_f[i] (List.getElem_mem _)
        have hInjA : Set.InjOn A (polyCellSet cells_f[i]) :=
          (hInj_f.mono (hSub_f i)).congr hA
        obtain ⟨e, h, he_eq, hh1, hh2⟩ :=
          hUpgradeAff A (polyCellSet cells_f[i]) (hPart_f.1 _ (List.getElem_mem _)) hInjA
        exact ⟨e, h, he_eq ▸ hA, hh1, hh2⟩
      choose ef hf hef hhf1 _ using hUp_f
      choose Bg hBg using fun j : Fin cells_g.length => hAff_g cells_g[j] (List.getElem_mem _)
      let all_pairs : List (Fin cells_f.length × Fin cells_g.length) :=
        (List.finRange cells_f.length).flatMap (fun i =>
          (List.finRange cells_g.length).map (fun j => (i, j)))
      have hNodup_pairs : all_pairs.Nodup :=
        hProdNodup (List.nodup_finRange _) (List.nodup_finRange _)
      let pairCell : Fin cells_f.length × Fin cells_g.length → PolyCell3 :=
        fun p => cells_f[p.1] ++ pullbackCell (ef p.1).toAffineMap cells_g[p.2]
      have hPairSet : ∀ p, polyCellSet (pairCell p) =
          polyCellSet cells_f[p.1] ∩ (hf p.1) ⁻¹' polyCellSet cells_g[p.2] := by
        intro p
        rw [hCellAppend, hPullbackSet]
        have hfun : ((ef p.1).toAffineMap : R3 → R3) = hf p.1 := funext (fun x => (hhf1 p.1 x).symm)
        rw [hfun]
      have hAllCover : D = {x : R3 | ∃ p ∈ all_pairs, x ∈ polyCellSet (pairCell p)} := by
        ext x
        constructor
        · intro hxD
          have hxD' := hxD
          rw [hPart_f.2.2] at hxD'
          rcases hxD' with ⟨H, hH, hxH⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
          let idx_i : Fin cells_f.length := ⟨i, hi⟩
          have hfxD : f x ∈ D := hMaps_f hxD
          rw [hPart_g.2.2] at hfxD
          rcases hfxD with ⟨K, hK, hfxK⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hK
          let idx_j : Fin cells_g.length := ⟨j, hj⟩
          refine ⟨(idx_i, idx_j), ?_, ?_⟩
          · dsimp only [all_pairs]
            exact List.mem_flatMap.mpr ⟨idx_i, List.mem_finRange _,
              List.mem_map.mpr ⟨idx_j, List.mem_finRange _, rfl⟩⟩
          · rw [hPairSet]
            refine ⟨hxH, ?_⟩
            change hf idx_i x ∈ polyCellSet cells_g[idx_j]
            rw [hhf1 idx_i x]
            have hfeq : f x = ef idx_i x := hef idx_i hxH
            rwa [← hfeq]
        · rintro ⟨p, _, hxp⟩
          rw [hPairSet] at hxp
          exact hSub_f p.1 hxp.1
      let good_pairs := all_pairs.filter
        (fun p => decide (interior (polyCellSet (pairCell p))).Nonempty)
      have hGoodNodup : good_pairs.Nodup := hNodup_pairs.filter _
      have hGoodCover : D = {x : R3 | ∃ p ∈ good_pairs, x ∈ polyCellSet (pairCell p)} :=
        hFilterCover all_pairs pairCell hAllCover
      refine ⟨hCont_gf, good_pairs.map pairCell, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨p, hp, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hp).2
      · intro a b hab
        have ha : a.val < good_pairs.length := by simpa using a.isLt
        have hb : b.val < good_pairs.length := by simpa using b.isLt
        change Disjoint (interior (polyCellSet ((good_pairs.map pairCell)[a.val]'a.isLt)))
          (interior (polyCellSet ((good_pairs.map pairCell)[b.val]'b.isLt)))
        rw [List.getElem_map, List.getElem_map]
        set p₁ := good_pairs[a.val]'ha
        set p₂ := good_pairs[b.val]'hb
        have hp_ne : p₁ ≠ p₂ := by
          intro heq
          have hidx : a.val = b.val := (hGoodNodup.getElem_inj_iff).mp heq
          exact hab (Fin.ext hidx)
        rw [hPairSet p₁, hPairSet p₂]
        by_cases hi_eq : p₁.1 = p₂.1
        · have hj_ne : p₁.2 ≠ p₂.2 := fun hj => hp_ne (Prod.ext hi_eq hj)
          have hDisjG := hPart_g.2.1 p₁.2 p₂.2 hj_ne
          have hPreDisj : Disjoint ((hf p₁.1) ⁻¹' interior (polyCellSet cells_g[p₁.2]))
              ((hf p₁.1) ⁻¹' interior (polyCellSet cells_g[p₂.2])) :=
            hDisjG.preimage (hf p₁.1)
          rw [(hf p₁.1).preimage_interior, (hf p₁.1).preimage_interior] at hPreDisj
          exact hPreDisj.mono (interior_mono Set.inter_subset_right)
            (interior_mono (fun u hu => hi_eq ▸ hu.2))
        · exact (hPart_f.2.1 p₁.1 p₂.1 hi_eq).mono
            (interior_mono Set.inter_subset_left) (interior_mono Set.inter_subset_left)
      · rw [hGoodCover]
        ext x; simp
      · intro H hH
        rcases List.mem_map.mp hH with ⟨p, _, rfl⟩
        refine ⟨(Bg p.2).comp (ef p.1).toAffineMap, ?_⟩
        intro x hx
        rw [hPairSet] at hx
        change g (f x) = Bg p.2 ((ef p.1).toAffineMap x)
        have hfx : f x = (ef p.1).toAffineMap x := hef p.1 hx.1
        rw [hfx]
        refine hBg p.2 ?_
        have hmem : hf p.1 x ∈ polyCellSet cells_g[p.2] := hx.2
        rwa [hhf1 p.1 x] at hmem
    · intro Ψ₁' Ψ₁'_inv Ψ₂' Ψ₂'_inv T hPL₁' hPL₂' hPA_T hInj_T hMaps_T
      have hInj_Ψ₁ : Set.InjOn Ψ₁' X_big := by
        intro u₁ hu₁ u₂ hu₂ hEq
        calc u₁ = Ψ₁'_inv (Ψ₁' u₁) := (hPL₁'.2.2.2.2.1 u₁ hu₁).symm
          _ = Ψ₁'_inv (Ψ₁' u₂) := by rw [hEq]
          _ = u₂ := hPL₁'.2.2.2.2.1 u₂ hu₂
      have hMaps_inv : Set.MapsTo Ψ₁'_inv (Ψ₁' '' D) D := by
        rintro _ ⟨u, huD, rfl⟩
        rw [hPL₁'.2.2.2.2.1 u (hSub huD)]
        exact huD
      have hCont_conj : ContinuousOn (fun x => Ψ₂' (T (Ψ₁'_inv x))) (Ψ₁' '' D) := by
        have hCont_inv : ContinuousOn Ψ₁'_inv (Ψ₁' '' D) :=
          hPL₁'.2.1.1.mono (Set.image_mono hSub)
        have hCont_Tinv : ContinuousOn (fun x => T (Ψ₁'_inv x)) (Ψ₁' '' D) :=
          hPA_T.1.comp hCont_inv hMaps_inv
        exact hPL₂'.1.1.comp hCont_Tinv (fun x hx => hSub (hMaps_T (hMaps_inv hx)))
      obtain ⟨_, cells₁, hPart₁, hAff₁⟩ := hPL₁'.1
      obtain ⟨_, cells₂, hPart₂, hAff₂⟩ := hPL₂'.1
      obtain ⟨_, cells_T, hPart_T, hAff_T⟩ := hPA_T
      have hSub₁ : ∀ i : Fin cells₁.length, polyCellSet cells₁[i] ⊆ X_big := by
        intro i u hu; rw [hPart₁.2.2]; exact ⟨cells₁[i], List.getElem_mem _, hu⟩
      have hSub_T : ∀ j : Fin cells_T.length, polyCellSet cells_T[j] ⊆ D := by
        intro j u hu; rw [hPart_T.2.2]; exact ⟨cells_T[j], List.getElem_mem _, hu⟩
      have hUp₁ : ∀ i : Fin cells₁.length,
          ∃ (e : R3 ≃ᵃ[ℝ] R3) (h : R3 ≃ₜ R3),
            Set.EqOn Ψ₁' e.toAffineMap (polyCellSet cells₁[i]) ∧
            (∀ x, h x = e x) ∧ (∀ y, h.symm y = e.symm y) := by
        intro i
        obtain ⟨A, hA⟩ := hAff₁ cells₁[i] (List.getElem_mem _)
        obtain ⟨e, h, he_eq, hh1, hh2⟩ :=
          hUpgradeAff A (polyCellSet cells₁[i]) (hPart₁.1 _ (List.getElem_mem _))
            ((hInj_Ψ₁.mono (hSub₁ i)).congr hA)
        exact ⟨e, h, he_eq ▸ hA, hh1, hh2⟩
      have hUp_T : ∀ j : Fin cells_T.length,
          ∃ (e : R3 ≃ᵃ[ℝ] R3) (h : R3 ≃ₜ R3),
            Set.EqOn T e.toAffineMap (polyCellSet cells_T[j]) ∧
            (∀ x, h x = e x) ∧ (∀ y, h.symm y = e.symm y) := by
        intro j
        obtain ⟨A, hA⟩ := hAff_T cells_T[j] (List.getElem_mem _)
        obtain ⟨e, h, he_eq, hh1, hh2⟩ :=
          hUpgradeAff A (polyCellSet cells_T[j]) (hPart_T.1 _ (List.getElem_mem _))
            ((hInj_T.mono (hSub_T j)).congr hA)
        exact ⟨e, h, he_eq ▸ hA, hh1, hh2⟩
      choose e₁ h₁ he₁ hh₁_1 hh₁_2 using hUp₁
      choose eT hT heT hhT_1 _ using hUp_T
      choose A₂ hA₂ using fun k : Fin cells₂.length => hAff₂ cells₂[k] (List.getElem_mem _)
      let pairs_1T := (List.finRange cells₁.length).flatMap (fun i =>
        (List.finRange cells_T.length).map (fun j => (i, j)))
      let all_triples : List ((Fin cells₁.length × Fin cells_T.length) × Fin cells₂.length) :=
        pairs_1T.flatMap (fun ij => (List.finRange cells₂.length).map (fun k => (ij, k)))
      have hNodup_triples : all_triples.Nodup :=
        hProdNodup (hProdNodup (List.nodup_finRange _) (List.nodup_finRange _))
          (List.nodup_finRange _)
      let modCell : (Fin cells₁.length × Fin cells_T.length) × Fin cells₂.length → PolyCell3 :=
        fun t => (cells₁[t.1.1] ++ cells_T[t.1.2]) ++ pullbackCell (eT t.1.2).toAffineMap cells₂[t.2]
      have hModSet : ∀ t, polyCellSet (modCell t) =
          (polyCellSet cells₁[t.1.1] ∩ polyCellSet cells_T[t.1.2]) ∩
            (hT t.1.2) ⁻¹' polyCellSet cells₂[t.2] := by
        intro t
        rw [hCellAppend, hCellAppend, hPullbackSet]
        have hfun : ((eT t.1.2).toAffineMap : R3 → R3) = hT t.1.2 :=
          funext (fun u => (hhT_1 t.1.2 u).symm)
        rw [hfun]
      have hModCover : D = {u : R3 | ∃ t ∈ all_triples, u ∈ polyCellSet (modCell t)} := by
        ext u
        constructor
        · intro huD
          have huX : u ∈ X_big := hSub huD
          rw [hPart₁.2.2] at huX
          rcases huX with ⟨H₁, hH₁, huH₁⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH₁
          let idx_i : Fin cells₁.length := ⟨i, hi⟩
          have huD' := huD
          rw [hPart_T.2.2] at huD'
          rcases huD' with ⟨HT, hHT, huHT⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hHT
          let idx_j : Fin cells_T.length := ⟨j, hj⟩
          have hTuX : T u ∈ X_big := hSub (hMaps_T huD)
          rw [hPart₂.2.2] at hTuX
          rcases hTuX with ⟨H₂, hH₂, hTuH₂⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hH₂
          let idx_k : Fin cells₂.length := ⟨k, hk⟩
          refine ⟨((idx_i, idx_j), idx_k), ?_, ?_⟩
          · dsimp only [all_triples, pairs_1T]
            refine List.mem_flatMap.mpr ⟨(idx_i, idx_j), ?_,
              List.mem_map.mpr ⟨idx_k, List.mem_finRange _, rfl⟩⟩
            exact List.mem_flatMap.mpr ⟨idx_i, List.mem_finRange _,
              List.mem_map.mpr ⟨idx_j, List.mem_finRange _, rfl⟩⟩
          · rw [hModSet]
            refine ⟨⟨huH₁, huHT⟩, ?_⟩
            change hT idx_j u ∈ polyCellSet cells₂[idx_k]
            rw [hhT_1 idx_j u]
            have hTeq : T u = eT idx_j u := heT idx_j huHT
            rwa [← hTeq]
        · rintro ⟨t, _, hut⟩
          rw [hModSet] at hut
          exact hSub_T t.1.2 hut.1.2
      let good_triples := all_triples.filter
        (fun t => decide (interior (polyCellSet (modCell t))).Nonempty)
      have hGoodNodup : good_triples.Nodup := hNodup_triples.filter _
      have hGoodCover : D = {u : R3 | ∃ t ∈ good_triples, u ∈ polyCellSet (modCell t)} :=
        hFilterCover all_triples modCell hModCover
      have hModDisj : ∀ {t₁ t₂}, t₁ ≠ t₂ →
          Disjoint (interior (polyCellSet (modCell t₁))) (interior (polyCellSet (modCell t₂))) := by
        intro t₁ t₂ hne
        rw [hModSet t₁, hModSet t₂]
        by_cases hi : t₁.1.1 = t₂.1.1
        · by_cases hj : t₁.1.2 = t₂.1.2
          · have hk : t₁.2 ≠ t₂.2 := fun hk_eq => hne (Prod.ext (Prod.ext hi hj) hk_eq)
            have hDisj2 := (hPart₂.2.1 t₁.2 t₂.2 hk).preimage (hT t₁.1.2)
            rw [(hT t₁.1.2).preimage_interior, (hT t₁.1.2).preimage_interior] at hDisj2
            exact hDisj2.mono (interior_mono Set.inter_subset_right)
              (interior_mono (fun u hu => hj ▸ hu.2))
          · exact (hPart_T.2.1 t₁.1.2 t₂.1.2 hj).mono
              (interior_mono (Set.inter_subset_left.trans Set.inter_subset_right))
              (interior_mono (Set.inter_subset_left.trans Set.inter_subset_right))
        · exact (hPart₁.2.1 t₁.1.1 t₂.1.1 hi).mono
            (interior_mono (Set.inter_subset_left.trans Set.inter_subset_left))
            (interior_mono (Set.inter_subset_left.trans Set.inter_subset_left))
      let pushCell : (Fin cells₁.length × Fin cells_T.length) × Fin cells₂.length → PolyCell3 :=
        fun t => pullbackCell (e₁ t.1.1).symm.toAffineMap (modCell t)
      have hPushSet_h : ∀ t, polyCellSet (pushCell t) = (h₁ t.1.1) '' polyCellSet (modCell t) := by
        intro t
        dsimp only [pushCell]
        rw [hPullbackSet]
        have hfun : (((e₁ t.1.1).symm.toAffineMap : R3 → R3)) = (h₁ t.1.1).symm :=
          funext (fun y => (hh₁_2 t.1.1 y).symm)
        rw [hfun]
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · exact fun hy => ⟨(h₁ t.1.1).symm y, hy, (h₁ t.1.1).apply_symm_apply y⟩
        · rintro ⟨u, hu, rfl⟩
          rwa [(h₁ t.1.1).symm_apply_apply]
      have hPushSet_Ψ : ∀ t, polyCellSet (pushCell t) = Ψ₁' '' polyCellSet (modCell t) := by
        intro t
        rw [hPushSet_h t]
        refine Set.EqOn.image_eq (fun u hu => ?_)
        rw [hh₁_1 t.1.1 u]
        rw [hModSet] at hu
        exact (he₁ t.1.1 hu.1.1).symm
      have hPushInt : ∀ t, interior (polyCellSet (pushCell t)) =
          Ψ₁' '' interior (polyCellSet (modCell t)) := by
        intro t
        rw [hPushSet_h t, ← (h₁ t.1.1).image_interior]
        refine Set.EqOn.image_eq (fun u hu => ?_)
        rw [hh₁_1 t.1.1 u]
        have hu_mod : u ∈ polyCellSet (modCell t) := interior_subset hu
        rw [hModSet] at hu_mod
        exact (he₁ t.1.1 hu_mod.1.1).symm
      refine ⟨hCont_conj, good_triples.map pushCell, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨t, ht, rfl⟩
        rw [hPushInt t]
        exact (of_decide_eq_true (List.mem_filter.mp ht).2).image Ψ₁'
      · intro a b hab
        have ha : a.val < good_triples.length := by simpa using a.isLt
        have hb : b.val < good_triples.length := by simpa using b.isLt
        change Disjoint (interior (polyCellSet ((good_triples.map pushCell)[a.val]'a.isLt)))
          (interior (polyCellSet ((good_triples.map pushCell)[b.val]'b.isLt)))
        rw [List.getElem_map, List.getElem_map]
        set t₁ := good_triples[a.val]'ha
        set t₂ := good_triples[b.val]'hb
        have ht_ne : t₁ ≠ t₂ := by
          intro heq
          exact hab (Fin.ext ((hGoodNodup.getElem_inj_iff).mp heq))
        rw [hPushInt t₁, hPushInt t₂, Set.disjoint_left]
        rintro y ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEqΨ⟩
        have hu₁_X : u₁ ∈ X_big := by
          have hm := interior_subset hu₁; rw [hModSet] at hm; exact hSub₁ t₁.1.1 hm.1.1
        have hu₂_X : u₂ ∈ X_big := by
          have hm := interior_subset hu₂; rw [hModSet] at hm; exact hSub₁ t₂.1.1 hm.1.1
        have hu_eq : u₁ = u₂ := (hInj_Ψ₁ hu₂_X hu₁_X hEqΨ).symm
        exact Set.disjoint_left.mp (hModDisj ht_ne) hu₁ (hu_eq ▸ hu₂)
      · ext y
        simp only [List.mem_map, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨u, huD, rfl⟩
          rw [hGoodCover] at huD
          rcases huD with ⟨t, ht, hut⟩
          refine ⟨pushCell t, ⟨t, ht, rfl⟩, ?_⟩
          rw [hPushSet_Ψ t]
          exact Set.mem_image_of_mem _ hut
        · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
          rw [hPushSet_Ψ t] at hy
          rcases hy with ⟨u, hut, rfl⟩
          refine Set.mem_image_of_mem _ ?_
          rw [hGoodCover]
          exact ⟨t, ht, hut⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨t, _, rfl⟩
        refine ⟨((A₂ t.2).comp (eT t.1.2).toAffineMap).comp (e₁ t.1.1).symm.toAffineMap, ?_⟩
        intro y hy
        rw [hPushSet_Ψ t] at hy
        rcases hy with ⟨u, hut, rfl⟩
        have hut' := hut
        rw [hModSet t] at hut'
        have hu_X : u ∈ X_big := hSub₁ t.1.1 hut'.1.1
        change Ψ₂' (T (Ψ₁'_inv (Ψ₁' u))) =
          A₂ t.2 ((eT t.1.2).toAffineMap ((e₁ t.1.1).symm.toAffineMap (Ψ₁' u)))
        rw [hPL₁'.2.2.2.2.1 u hu_X]
        have hΨ1_eq : Ψ₁' u = e₁ t.1.1 u := he₁ t.1.1 hut'.1.1
        have he1_symm : (e₁ t.1.1).symm.toAffineMap (Ψ₁' u) = u := by
          rw [hΨ1_eq]
          exact (e₁ t.1.1).symm_apply_apply u
        rw [he1_symm]
        have hTu_eq : T u = (eT t.1.2).toAffineMap u := heT t.1.2 hut'.1.2
        rw [hTu_eq]
        refine hA₂ t.2 ?_
        have hmem2 : hT t.1.2 u ∈ polyCellSet cells₂[t.2] := hut'.2
        rwa [hhT_1 t.1.2 u] at hmem2
  
  
  clear hParam_coord hCoord_fst hParam_rot_pos hTwist_rot
  let D : Set R3 := plSolidTorus (1 / 4)
  let X_big : Set R3 := plSolidTorus 1
  have hSub : D ⊆ X_big := fun _ hu => le_trans hu (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hOpen_sub_int : plOpenSolidTorus (1 / 4) ⊆ interior D :=
    interior_maximal (fun _ (hu : plTorusDist _ < 1 / 4) => le_of_lt hu)
      (isOpen_lt hCont_dist continuous_const)
  have hReg : D ⊆ closure (interior D) := by
    intro u hu
    let M : ℝ := max (|u 0|) (|u 1|)
    have hd : max (|M - 2|) (|u 2|) ≤ 1 / 4 := hu
    have hM_abs : |M - 2| ≤ 1 / 4 := le_trans (le_max_left _ _) hd
    have hM_lo : 7 / 4 ≤ M := by linarith [(abs_le.mp hM_abs).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hd_nonneg : 0 ≤ plTorusDist u := le_trans (abs_nonneg _) (le_max_left _ _)
    let γ : ℝ → R3 := fun lam =>
      let c : ℝ := (2 + lam * (M - 2)) / M
      BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)
    have hγ1 : γ 1 = u := by
      ext i
      have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
        have hnum : 2 + (1 : ℝ) * (M - 2) = M := by ring
        rw [hnum, div_self hM_ne]
      fin_cases i
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
      · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
    have hγ_cont : Continuous γ := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [γ, BraidClosure.mkR3]
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact continuous_id.mul continuous_const
    have hγ_dist : ∀ lam : ℝ, 1 / 2 ≤ lam → lam < 1 → γ lam ∈ interior D := by
      intro lam hlam_lo hlam_hi
      refine hOpen_sub_int ?_
      change plTorusDist (γ lam) < 1 / 4
      have hlam_pos : 0 < lam := by linarith
      have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
      have hM2_lo : -(1 / 4 : ℝ) ≤ M - 2 := by linarith [(abs_le.mp hM_abs).1]
      have hnum_pos : 0 < 2 + lam * (M - 2) := by nlinarith
      have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
      have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
      let c : ℝ := (2 + lam * (M - 2)) / M
      have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c, M]
        exact div_mul_cancel₀ _ hM_ne
      have hd_lam : plTorusDist (γ lam) = lam * plTorusDist u := by
        dsimp only [plTorusDist]
        change max (|max (|c * u 0|) (|c * u 1|) - 2|) (|lam * u 2|) = lam * plTorusDist u
        rw [hmax_c]
        have hsub_eq : 2 + lam * (M - 2) - 2 = lam * (M - 2) := by ring
        rw [hsub_eq, abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
          ← mul_max_of_nonneg _ _ hlam_nonneg]
        rfl
      rw [hd_lam]
      have hu_le : plTorusDist u ≤ 1 / 4 := hu
      nlinarith
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hNhds : γ ⁻¹' Metric.ball u ε ∈ nhds (1 : ℝ) := by
      refine hγ_cont.continuousAt.preimage_mem_nhds ?_
      rw [← hγ1]
      exact Metric.ball_mem_nhds _ hε
    obtain ⟨δ₀, hδ₀_pos, hBall₀⟩ := Metric.mem_nhds_iff.mp hNhds
    let δ : ℝ := min (δ₀ / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ δ₀ / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    have hInBall : (1 : ℝ) - δ ∈ Metric.ball (1 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - δ - 1 = -δ by ring, abs_neg,
        abs_of_pos hδ_pos]
      linarith
    refine ⟨γ (1 - δ), hγ_dist (1 - δ) (by linarith) (by linarith), ?_⟩
    rw [dist_comm]
    exact hBall₀ hInBall
  obtain ⟨hComp, hChart⟩ := hS3 D X_big hSub hReg
  rcases hPA_pos.2 with ⟨cells_D, hPart_D, _⟩
  have hAffPA : ∀ A : R3 →ᵃ[ℝ] R3, IsPiecewiseAffineMapOn D A := fun A =>
    ⟨A.continuous_of_finiteDimensional.continuousOn, cells_D, hPart_D,
      fun _ _ => ⟨A, fun _ _ => rfl⟩⟩
  let diagSignLin : ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun s₁ s₂ => {
    toFun := fun x => BraidClosure.mkR3 (x 0) (s₁ * x 1) (s₂ * x 2)
    map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
  }
  have hRefl_eq_aff : (reflectZ : R3 → R3) = (diagSignLin 1 (-1)).toAffineMap := by
    funext x
    ext i
    fin_cases i <;> simp [reflectZ, diagSignLin, BraidClosure.mkR3]
  have hPA_refl : IsPiecewiseAffineMapOn D reflectZ := by
    rw [hRefl_eq_aff]
    exact hAffPA _
  have hRefl_inv : ∀ x : R3, reflectZ (reflectZ x) = x := by
    intro x; ext i; fin_cases i <;> simp [reflectZ]
  have hInj_refl : Set.InjOn reflectZ D :=
    (Function.LeftInverse.injective hRefl_inv).injOn
  have hMaps_refl : Set.MapsTo reflectZ D D := by
    intro u hu
    change plTorusDist (reflectZ u) ≤ 1 / 4
    have hd : plTorusDist (reflectZ u) = plTorusDist u := by
      unfold plTorusDist
      change max (|max (|u 0|) (|u 1|) - 2|) (|-u 2|) = _
      rw [abs_neg]
    rw [hd]; exact hu
  have hInj_pos : Set.InjOn (plEastDehnTwistStep 1) D :=
    (Function.LeftInverse.injective hInv_left).injOn
  have hMaps_pos : Set.MapsTo (plEastDehnTwistStep 1) D D := by
    intro u hu
    change plTorusDist (plEastDehnTwistStep 1 u) ≤ 1 / 4
    rw [hDist_step]; exact hu
  have hPA_neg : IsPiecewiseAffineMapOn D (plEastDehnTwistStep (-1)) := by
    have hfun : plEastDehnTwistStep (-1) = (reflectZ ∘ plEastDehnTwistStep 1) ∘ reflectZ :=
      funext (fun x => (hConj x).symm)
    rw [hfun]
    exact hComp reflectZ (reflectZ ∘ plEastDehnTwistStep 1) hPA_refl hInj_refl hMaps_refl
      (hComp (plEastDehnTwistStep 1) reflectZ hPA_pos hInj_pos hMaps_pos hPA_refl)
  have hInj_neg : Set.InjOn (plEastDehnTwistStep (-1)) D :=
    (Function.LeftInverse.injective hInv_right).injOn
  have hMaps_neg : Set.MapsTo (plEastDehnTwistStep (-1)) D D := by
    intro u hu
    change plTorusDist (plEastDehnTwistStep (-1) u) ≤ 1 / 4
    rw [← hConj u]
    exact hMaps_refl (hMaps_pos (hMaps_refl hu))
  have hIterPA : ∀ {f : R3 → R3}, IsPiecewiseAffineMapOn D f → Set.InjOn f D → Set.MapsTo f D D →
      ∀ n : ℕ, IsPiecewiseAffineMapOn D (f^[n]) ∧ Set.InjOn (f^[n]) D ∧ Set.MapsTo (f^[n]) D D := by
    intro f hPAf hInjf hMapsf n
    induction n with
    | zero =>
      refine ⟨?_, Set.injOn_id D, Set.mapsTo_id D⟩
      exact hAffPA (AffineMap.id ℝ R3)
    | succ n ih =>
      rw [Function.iterate_succ']
      exact ⟨hComp _ f ih.1 ih.2.1 ih.2.2 hPAf,
        hInjf.comp ih.2.1 ih.2.2, hMapsf.comp ih.2.2⟩
  let s₁ : ℝ := if ε₁ < 0 then -1 else 1
  let s₂ : ℝ := if ε₂ < 0 then -1 else 1
  have hs₁_sq : s₁ * s₁ = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hs₂_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
  have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hs₂_abs : |s₂| = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
  let A_sign : R3 →ᵃ[ℝ] R3 := (diagSignLin s₁ s₂).toAffineMap
  have hPA_sign : IsPiecewiseAffineMapOn D A_sign := hAffPA A_sign
  have hSign_inv : ∀ x : R3, A_sign (A_sign x) = x := by
    intro x; ext i; fin_cases i
    · rfl
    · change s₁ * (s₁ * x 1) = x 1; rw [← mul_assoc, hs₁_sq, one_mul]
    · change s₂ * (s₂ * x 2) = x 2; rw [← mul_assoc, hs₂_sq, one_mul]
  have hInj_sign : Set.InjOn A_sign D := (Function.LeftInverse.injective hSign_inv).injOn
  have hMaps_sign : Set.MapsTo A_sign D D := by
    intro u hu
    change max (|max (|u 0|) (|s₁ * u 1|) - 2|) (|s₂ * u 2|) ≤ 1 / 4
    rw [abs_mul, abs_mul, hs₁_abs, hs₂_abs, one_mul, one_mul]
    exact hu
  let T : R3 → R3 := modelTorusTwist ε₁ ε₂ m
  have hPA_T : IsPiecewiseAffineMapOn D T := by
    by_cases hm : 0 ≤ m
    · have hTeq : T = ((plEastDehnTwistStep 1)^[m.natAbs]) ∘ A_sign := by
        funext u; dsimp only [T, modelTorusTwist]; simp only [hm, ↓reduceIte]; rfl
      rw [hTeq]
      exact hComp A_sign _ hPA_sign hInj_sign hMaps_sign
        (hIterPA hPA_pos hInj_pos hMaps_pos m.natAbs).1
    · have hTeq : T = ((plEastDehnTwistStep (-1))^[m.natAbs]) ∘ A_sign := by
        funext u; dsimp only [T, modelTorusTwist]; simp only [hm, ↓reduceIte]; rfl
      rw [hTeq]
      exact hComp A_sign _ hPA_sign hInj_sign hMaps_sign
        (hIterPA hPA_neg hInj_neg hMaps_neg m.natAbs).1
  obtain ⟨hBij_T, _, hImgT_torus, hImgT_bdry, hImgT_core⟩ := hTwist_props ε₁ ε₂ m
  have hMaps_T : Set.MapsTo T D D := by
    intro u hu
    have hmem : T u ∈ T '' D := Set.mem_image_of_mem T hu
    rwa [hImgT_torus] at hmem
  let F_core : R3 → R3 := fun x => Ψ₂ (T (Ψ₁_inv x))
  have hPA_Fcore : IsPiecewiseAffineMapOn (Ψ₁ '' D) F_core :=
    hChart Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv T hPL₁ hPL₂ hPA_T hBij_T.1.injOn hMaps_T
  have hInj_Fcore : Set.InjOn F_core (Ψ₁ '' D) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hFeq
    change Ψ₂ (T (Ψ₁_inv (Ψ₁ u₁))) = Ψ₂ (T (Ψ₁_inv (Ψ₁ u₂))) at hFeq
    rw [hPL₁.2.2.2.2.1 u₁ (hSub hu₁), hPL₁.2.2.2.2.1 u₂ (hSub hu₂)] at hFeq
    have hTu₁_X : T u₁ ∈ X_big := hSub (hMaps_T hu₁)
    have hTu₂_X : T u₂ ∈ X_big := hSub (hMaps_T hu₂)
    have hTeq : T u₁ = T u₂ := by
      calc T u₁ = Ψ₂_inv (Ψ₂ (T u₁)) := (hPL₂.2.2.2.2.1 _ hTu₁_X).symm
        _ = Ψ₂_inv (Ψ₂ (T u₂)) := by rw [hFeq]
        _ = T u₂ := hPL₂.2.2.2.2.1 _ hTu₂_X
    rw [hBij_T.1 hTeq]
  have hImgEq : ∀ {S : Set R3}, S ⊆ X_big → T '' S = S → F_core '' (Ψ₁ '' S) = Ψ₂ '' S := by
    intro S hS_sub hTS
    rw [← Set.image_comp]
    have hEqOn : Set.EqOn (F_core ∘ Ψ₁) (Ψ₂ ∘ T) S := by
      intro u hu
      change Ψ₂ (T (Ψ₁_inv (Ψ₁ u))) = Ψ₂ (T u)
      rw [hPL₁.2.2.2.2.1 u (hS_sub hu)]
    rw [hEqOn.image_eq, Set.image_comp, hTS]
  have hSub_bdry : plTorusBdry (1 / 4) ⊆ X_big := by
    intro u hu
    change plTorusDist u ≤ 1
    have heq : plTorusDist u = 1 / 4 := hu
    linarith
  have hSub_core : plCoreSquare ⊆ X_big := by
    intro u ⟨hm_u, h2_u⟩
    change max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) ≤ 1
    rw [hm_u, h2_u]
    norm_num
  exact ⟨F_core, fun _ _ => rfl, hPA_Fcore, hInj_Fcore,
    hImgEq hSub hImgT_torus, hImgEq hSub_bdry hImgT_bdry, hImgEq hSub_core hImgT_core⟩


theorem torus2_covering_degree_and_nullhomotopy : (∀ g : Torus2 → Torus2, Continuous g → ∃ b₁₁ b₁₂ b₂₁ b₂₂ : ℤ, HasTorusDeg g b₁₁ b₁₂ b₂₁ b₂₂) ∧
    (∀ (f g : Torus2 → Torus2) (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℤ),
      HasTorusDeg f a₁₁ a₁₂ a₂₁ a₂₂ →
      HasTorusDeg g b₁₁ b₁₂ b₂₁ b₂₂ →
      HasTorusDeg (f ∘ g)
        (a₁₁ * b₁₁ + a₁₂ * b₂₁) (a₁₁ * b₁₂ + a₁₂ * b₂₂)
        (a₂₁ * b₁₁ + a₂₂ * b₂₁) (a₂₁ * b₁₂ + a₂₂ * b₂₂)) ∧
    (∀ (g : Torus2 → Torus2) (H : ℝ × Torus2 → Torus2) (b₁₁ b₁₂ b₂₁ b₂₂ : ℤ),
      ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) →
      (∀ z : Torus2, H (0, z) = z) →
      (∀ z : Torus2, H (1, z) = g z) →
      HasTorusDeg g b₁₁ b₁₂ b₂₁ b₂₂ →
      b₁₁ = 1 ∧ b₁₂ = 0 ∧ b₂₁ = 0 ∧ b₂₂ = 1) ∧
    (∀ (g : Torus2 → Torus2) (K_mer : ℝ × AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
        (b₁₁ b₁₂ b₂₁ b₂₂ : ℤ),
      ContinuousOn K_mer (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) →
      (∀ z₂ : AddCircle (1 : ℝ), K_mer (0, z₂) = K_mer (0, 0)) →
      (∀ z₂ : AddCircle (1 : ℝ), K_mer (1, z₂) = (g (0, z₂)).1) →
      HasTorusDeg g b₁₁ b₁₂ b₂₁ b₂₂ →
      b₁₂ = 0) ∧
    (∀ g : Torus2 → Torus2, HasTorusDeg g 1 0 0 1 →
      ∃ H_tw : ℝ × Torus2 → Torus2,
        Continuous H_tw ∧
        (∀ z : Torus2, H_tw (0, z) = z) ∧
        (∀ z : Torus2, H_tw (1, z) = g z)) :=
by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let q₁ : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  let q₂ : ℝ × ℝ → Torus2 := Prod.map q₁ q₁
  have hCont_q₁ : Continuous q₁ := AddCircle.continuous_mk' (1 : ℝ)
  have cov : IsCoveringMap q₁ := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hMk_zero : q₁ (0 : ℝ) = (0 : AddCircle (1 : ℝ)) :=
    QuotientAddGroup.mk_zero (AddSubgroup.zmultiples (1 : ℝ))
  have hMk_add_int : ∀ (a : ℝ) (k : ℤ), q₁ (a + (k : ℝ)) = q₁ a := by
    intro a k
    dsimp only [q₁]
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
    simp only [zsmul_eq_mul, Int.cast_neg]
    ring
  have hMk_one_eq_zero : q₁ (1 : ℝ) = q₁ (0 : ℝ) := by
    simpa using hMk_add_int 0 1
  have hMk_eq_int : ∀ {a b : ℝ}, q₁ a = q₁ b → ∃ k : ℤ, a = b + (k : ℝ) := by
    intro a b hEq
    dsimp only [q₁] at hEq
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hEq)
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul] at hn
    push_cast
    linarith
  have hMk_sub_zero : ∀ {a b : ℝ}, q₁ a = q₁ b → q₁ (a - b) = q₁ 0 := by
    intro a b hEq
    dsimp only [q₁] at hEq ⊢
    have hmem := QuotientAddGroup.eq.mp hEq
    refine QuotientAddGroup.eq.mpr ?_
    have hring : -(a - b) + 0 = -a + b := by ring
    rwa [hring]
  have hConstDiff : ∀ {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
      (ψ φ : A → ℝ), Continuous ψ → Continuous φ →
      (∀ a : A, q₁ (ψ a) = q₁ (φ a)) → ∀ a a' : A, ψ a - φ a = ψ a' - φ a' := by
    intro A _ _ ψ φ hψ hφ hEq a a'
    refine cov.const_of_comp (hψ.sub hφ) ?_ a a'
    intro x y
    change q₁ (ψ x - φ x) = q₁ (ψ y - φ y)
    rw [hMk_sub_zero (hEq x), hMk_sub_zero (hEq y)]
  have hIntConstDiff : ∀ {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
      (a₀ : A) (ψ φ : A → ℝ), Continuous ψ → Continuous φ →
      (∀ a : A, q₁ (ψ a) = q₁ (φ a)) → ∃ k : ℤ, ∀ a : A, ψ a = φ a + (k : ℝ) := by
    intro A _ _ a₀ ψ φ hψ hφ hEq
    obtain ⟨k, hk⟩ := hMk_eq_int (hEq a₀)
    refine ⟨k, fun a => ?_⟩
    have hdiff := hConstDiff ψ φ hψ hφ hEq a a₀
    linarith
  have hIntShift : ∀ (F : ℝ × ℝ → ℝ × ℝ) (c₁₁ c₁₂ c₂₁ c₂₂ : ℤ),
      (∀ x y : ℝ, F (x + 1, y) = ((F (x, y)).1 + (c₁₁ : ℝ), (F (x, y)).2 + (c₂₁ : ℝ))) →
      (∀ x y : ℝ, F (x, y + 1) = ((F (x, y)).1 + (c₁₂ : ℝ), (F (x, y)).2 + (c₂₂ : ℝ))) →
      ∀ (m₁ m₂ : ℤ) (x y : ℝ),
        F (x + (m₁ : ℝ), y + (m₂ : ℝ)) =
          ((F (x, y)).1 + (m₁ : ℝ) * (c₁₁ : ℝ) + (m₂ : ℝ) * (c₁₂ : ℝ),
           (F (x, y)).2 + (m₁ : ℝ) * (c₂₁ : ℝ) + (m₂ : ℝ) * (c₂₂ : ℝ)) := by
    intro F c₁₁ c₁₂ c₂₁ c₂₂ hFx hFy
    have hShift_x : ∀ (m₁ : ℤ) (x y : ℝ),
        F (x + (m₁ : ℝ), y) =
          ((F (x, y)).1 + (m₁ : ℝ) * (c₁₁ : ℝ), (F (x, y)).2 + (m₁ : ℝ) * (c₂₁ : ℝ)) := by
      intro m₁
      refine Int.induction_on m₁ ?_ ?_ ?_
      · intro x y
        simp
      · intro i ih x y
        push_cast at ih ⊢
        rw [show x + ((i : ℝ) + 1) = (x + (i : ℝ)) + 1 by ring, hFx, ih]
        ext <;> dsimp <;> ring
      · intro i ih x y
        have hstep := hFx (x + ((- (i : ℤ) - 1 : ℤ) : ℝ)) y
        have harg : x + ((- (i : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((- (i : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [harg, ih] at hstep
        have hfst := congr_arg Prod.fst hstep
        have hsnd := congr_arg Prod.snd hstep
        dsimp only at hfst hsnd
        ext <;> dsimp
        · push_cast at hfst ⊢; linarith
        · push_cast at hsnd ⊢; linarith
    have hShift_y : ∀ (m₂ : ℤ) (x y : ℝ),
        F (x, y + (m₂ : ℝ)) =
          ((F (x, y)).1 + (m₂ : ℝ) * (c₁₂ : ℝ), (F (x, y)).2 + (m₂ : ℝ) * (c₂₂ : ℝ)) := by
      intro m₂
      refine Int.induction_on m₂ ?_ ?_ ?_
      · intro x y
        simp
      · intro i ih x y
        push_cast at ih ⊢
        rw [show y + ((i : ℝ) + 1) = (y + (i : ℝ)) + 1 by ring, hFy, ih]
        ext <;> dsimp <;> ring
      · intro i ih x y
        have hstep := hFy x (y + ((- (i : ℤ) - 1 : ℤ) : ℝ))
        have harg : y + ((- (i : ℤ) - 1 : ℤ) : ℝ) + 1 = y + ((- (i : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [harg, ih] at hstep
        have hfst := congr_arg Prod.fst hstep
        have hsnd := congr_arg Prod.snd hstep
        dsimp only at hfst hsnd
        ext <;> dsimp
        · push_cast at hfst ⊢; linarith
        · push_cast at hsnd ⊢; linarith
    intro m₁ m₂ x y
    rw [hShift_y m₂ (x + (m₁ : ℝ)) y, hShift_x m₁ x y]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · 
    intro g hg
    obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, q₁ c₁ = (g (0, 0)).1 := QuotientAddGroup.mk_surjective _
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, q₁ c₂ = (g (0, 0)).2 := QuotientAddGroup.mk_surjective _
    let rad : ↑unitInterval × (ℝ × ℝ) → Torus2 :=
      fun tp => (q₁ ((tp.1 : ℝ) * tp.2.1), q₁ ((tp.1 : ℝ) * tp.2.2))
    have hCont_rad : Continuous rad :=
      (hCont_q₁.comp ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp continuous_snd))).prodMk
      (hCont_q₁.comp ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_snd.comp continuous_snd)))
    let H₁ : C(↑unitInterval × (ℝ × ℝ), AddCircle (1 : ℝ)) :=
      ⟨fun tp => (g (rad tp)).1, continuous_fst.comp (hg.comp hCont_rad)⟩
    let H₂ : C(↑unitInterval × (ℝ × ℝ), AddCircle (1 : ℝ)) :=
      ⟨fun tp => (g (rad tp)).2, continuous_snd.comp (hg.comp hCont_rad)⟩
    let f₁₀ : C(ℝ × ℝ, ℝ) := ContinuousMap.const (ℝ × ℝ) c₁
    let f₂₀ : C(ℝ × ℝ, ℝ) := ContinuousMap.const (ℝ × ℝ) c₂
    have hrad_0 : ∀ p : ℝ × ℝ, rad (0, p) = (0, 0) := by
      intro p
      dsimp only [rad]
      rw [Set.Icc.coe_zero, zero_mul, zero_mul, hMk_zero]
    have hH₁_0 : ∀ p : ℝ × ℝ, H₁ (0, p) = q₁ (f₁₀ p) := by
      intro p
      change (g (rad (0, p))).1 = q₁ c₁
      rw [hrad_0 p, hc₁]
    have hH₂_0 : ∀ p : ℝ × ℝ, H₂ (0, p) = q₁ (f₂₀ p) := by
      intro p
      change (g (rad (0, p))).2 = q₁ c₂
      rw [hrad_0 p, hc₂]
    let H1_lift := cov.liftHomotopy H₁ f₁₀ hH₁_0
    let H2_lift := cov.liftHomotopy H₂ f₂₀ hH₂_0
    let g_tilde : ℝ × ℝ → ℝ × ℝ := fun p => (H1_lift (1, p), H2_lift (1, p))
    have hg_tilde_cont : Continuous g_tilde :=
      (H1_lift.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      (H2_lift.continuous.comp (continuous_const.prodMk continuous_id))
    have hrad_1 : ∀ x y : ℝ, rad (1, (x, y)) = (q₁ x, q₁ y) := by
      intro x y
      dsimp only [rad]
      rw [Set.Icc.coe_one, one_mul, one_mul]
    have hg_lift : ∀ x y : ℝ,
        (q₁ (g_tilde (x, y)).1, q₁ (g_tilde (x, y)).2) = g (q₁ x, q₁ y) := by
      intro x y
      have h1 := congr_fun (cov.liftHomotopy_lifts H₁ f₁₀ hH₁_0) (1, (x, y))
      have h2 := congr_fun (cov.liftHomotopy_lifts H₂ f₂₀ hH₂_0) (1, (x, y))
      dsimp only [Function.comp_apply, g_tilde] at h1 h2 ⊢
      rw [h1, h2]
      change ((g (rad (1, (x, y)))).1, (g (rad (1, (x, y)))).2) = g (q₁ x, q₁ y)
      rw [hrad_1 x y, Prod.mk.eta]
    have hCont_sx : Continuous (fun p : ℝ × ℝ => (p.1 + 1, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hCont_sy : Continuous (fun p : ℝ × ℝ => (p.1, p.2 + 1)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    obtain ⟨b₁₁, hb₁₁⟩ := hIntConstDiff ((0 : ℝ), (0 : ℝ))
      (fun p : ℝ × ℝ => (g_tilde (p.1 + 1, p.2)).1)
      (fun p : ℝ × ℝ => (g_tilde p).1)
      (continuous_fst.comp (hg_tilde_cont.comp hCont_sx))
      (continuous_fst.comp hg_tilde_cont)
      (fun p => by
        have hL := congr_arg Prod.fst (hg_lift (p.1 + 1) p.2)
        have hR := congr_arg Prod.fst (hg_lift p.1 p.2)
        dsimp only at hL hR
        have hx1 : q₁ (p.1 + 1) = q₁ p.1 := by simpa using hMk_add_int p.1 1
        rw [hL, hx1, ← hR])
    obtain ⟨b₂₁, hb₂₁⟩ := hIntConstDiff ((0 : ℝ), (0 : ℝ))
      (fun p : ℝ × ℝ => (g_tilde (p.1 + 1, p.2)).2)
      (fun p : ℝ × ℝ => (g_tilde p).2)
      (continuous_snd.comp (hg_tilde_cont.comp hCont_sx))
      (continuous_snd.comp hg_tilde_cont)
      (fun p => by
        have hL := congr_arg Prod.snd (hg_lift (p.1 + 1) p.2)
        have hR := congr_arg Prod.snd (hg_lift p.1 p.2)
        dsimp only at hL hR
        have hx1 : q₁ (p.1 + 1) = q₁ p.1 := by simpa using hMk_add_int p.1 1
        rw [hL, hx1, ← hR])
    obtain ⟨b₁₂, hb₁₂⟩ := hIntConstDiff ((0 : ℝ), (0 : ℝ))
      (fun p : ℝ × ℝ => (g_tilde (p.1, p.2 + 1)).1)
      (fun p : ℝ × ℝ => (g_tilde p).1)
      (continuous_fst.comp (hg_tilde_cont.comp hCont_sy))
      (continuous_fst.comp hg_tilde_cont)
      (fun p => by
        have hL := congr_arg Prod.fst (hg_lift p.1 (p.2 + 1))
        have hR := congr_arg Prod.fst (hg_lift p.1 p.2)
        dsimp only at hL hR
        have hy1 : q₁ (p.2 + 1) = q₁ p.2 := by simpa using hMk_add_int p.2 1
        rw [hL, hy1, ← hR])
    obtain ⟨b₂₂, hb₂₂⟩ := hIntConstDiff ((0 : ℝ), (0 : ℝ))
      (fun p : ℝ × ℝ => (g_tilde (p.1, p.2 + 1)).2)
      (fun p : ℝ × ℝ => (g_tilde p).2)
      (continuous_snd.comp (hg_tilde_cont.comp hCont_sy))
      (continuous_snd.comp hg_tilde_cont)
      (fun p => by
        have hL := congr_arg Prod.snd (hg_lift p.1 (p.2 + 1))
        have hR := congr_arg Prod.snd (hg_lift p.1 p.2)
        dsimp only at hL hR
        have hy1 : q₁ (p.2 + 1) = q₁ p.2 := by simpa using hMk_add_int p.2 1
        rw [hL, hy1, ← hR])
    exact ⟨b₁₁, b₁₂, b₂₁, b₂₂, g_tilde, hg_tilde_cont, hg_lift,
      fun x y => Prod.ext (hb₁₁ (x, y)) (hb₂₁ (x, y)),
      fun x y => Prod.ext (hb₁₂ (x, y)) (hb₂₂ (x, y))⟩
  · 
    intro f g a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ hf hg
    obtain ⟨f_tilde, hf_cont, hf_lift, hf_x, hf_y⟩ := hf
    obtain ⟨g_tilde, hg_cont, hg_lift, hg_x, hg_y⟩ := hg
    refine ⟨fun p => f_tilde (g_tilde p), hf_cont.comp hg_cont, ?_, ?_, ?_⟩
    · intro x y
      dsimp only [Function.comp_apply]
      rw [hf_lift (g_tilde (x, y)).1 (g_tilde (x, y)).2, hg_lift x y]
    · intro x y
      dsimp only
      rw [hg_x x y,
        hIntShift f_tilde a₁₁ a₁₂ a₂₁ a₂₂ hf_x hf_y b₁₁ b₂₁ (g_tilde (x, y)).1 (g_tilde (x, y)).2,
        Prod.mk.eta]
      ext <;> dsimp <;> push_cast <;> ring
    · intro x y
      dsimp only
      rw [hg_y x y,
        hIntShift f_tilde a₁₁ a₁₂ a₂₁ a₂₂ hf_x hf_y b₁₂ b₂₂ (g_tilde (x, y)).1 (g_tilde (x, y)).2,
        Prod.mk.eta]
      ext <;> dsimp <;> push_cast <;> ring
  · 
    intro g H b₁₁ b₁₂ b₂₁ b₂₂ hH_cont hH0 hH1 hg
    obtain ⟨g_tilde, hg_cont, hg_lift, hg_x, hg_y⟩ := hg
    let ι : ↑unitInterval × (ℝ × ℝ) → ℝ × Torus2 :=
      fun tp => ((tp.1 : ℝ), q₂ tp.2)
    have hCont_ι : Continuous ι :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((hCont_q₁.prodMap hCont_q₁).comp continuous_snd)
    have hH_pull : Continuous (H ∘ ι) :=
      hH_cont.comp_continuous hCont_ι (fun tp => ⟨tp.1.2, Set.mem_univ _⟩)
    let H₁ : C(↑unitInterval × (ℝ × ℝ), AddCircle (1 : ℝ)) :=
      ⟨fun tp => ((H ∘ ι) tp).1, continuous_fst.comp hH_pull⟩
    let H₂ : C(↑unitInterval × (ℝ × ℝ), AddCircle (1 : ℝ)) :=
      ⟨fun tp => ((H ∘ ι) tp).2, continuous_snd.comp hH_pull⟩
    let f₁₀ : C(ℝ × ℝ, ℝ) := ⟨Prod.fst, continuous_fst⟩
    let f₂₀ : C(ℝ × ℝ, ℝ) := ⟨Prod.snd, continuous_snd⟩
    have hH₁_0 : ∀ p : ℝ × ℝ, H₁ (0, p) = q₁ (f₁₀ p) := by
      rintro ⟨x, y⟩
      change (H ((0 : ↑unitInterval), (q₁ x, q₁ y))).1 = q₁ x
      rw [Set.Icc.coe_zero, hH0]
    have hH₂_0 : ∀ p : ℝ × ℝ, H₂ (0, p) = q₁ (f₂₀ p) := by
      rintro ⟨x, y⟩
      change (H ((0 : ↑unitInterval), (q₁ x, q₁ y))).2 = q₁ y
      rw [Set.Icc.coe_zero, hH0]
    let H1_lift := cov.liftHomotopy H₁ f₁₀ hH₁_0
    let H2_lift := cov.liftHomotopy H₂ f₂₀ hH₂_0
    have hEq_H1_1 : ∀ p : ℝ × ℝ, q₁ ((g_tilde p).1) = q₁ (H1_lift (1, p)) := by
      rintro ⟨x, y⟩
      have hL := congr_arg Prod.fst (hg_lift x y)
      have hR := congr_fun (cov.liftHomotopy_lifts H₁ f₁₀ hH₁_0) (1, (x, y))
      dsimp only [Function.comp_apply, q₁, H1_lift] at hL hR ⊢
      rw [hL, hR]
      change (g (q₁ x, q₁ y)).1 = (H ((1 : ↑unitInterval), (q₁ x, q₁ y))).1
      rw [Set.Icc.coe_one, hH1]
    have hEq_H2_1 : ∀ p : ℝ × ℝ, q₁ ((g_tilde p).2) = q₁ (H2_lift (1, p)) := by
      rintro ⟨x, y⟩
      have hL := congr_arg Prod.snd (hg_lift x y)
      have hR := congr_fun (cov.liftHomotopy_lifts H₂ f₂₀ hH₂_0) (1, (x, y))
      dsimp only [Function.comp_apply, q₁, H2_lift] at hL hR ⊢
      rw [hL, hR]
      change (g (q₁ x, q₁ y)).2 = (H ((1 : ↑unitInterval), (q₁ x, q₁ y))).2
      rw [Set.Icc.coe_one, hH1]
    have hCont_H1_1 : Continuous (fun p : ℝ × ℝ => H1_lift (1, p)) :=
      H1_lift.continuous.comp (continuous_const.prodMk continuous_id)
    have hCont_H2_1 : Continuous (fun p : ℝ × ℝ => H2_lift (1, p)) :=
      H2_lift.continuous.comp (continuous_const.prodMk continuous_id)
    have hd1_10 := hConstDiff (fun p : ℝ × ℝ => (g_tilde p).1) (fun p => H1_lift (1, p))
      (continuous_fst.comp hg_cont) hCont_H1_1 hEq_H1_1 (1, 0) (0, 0)
    have hd1_01 := hConstDiff (fun p : ℝ × ℝ => (g_tilde p).1) (fun p => H1_lift (1, p))
      (continuous_fst.comp hg_cont) hCont_H1_1 hEq_H1_1 (0, 1) (0, 0)
    have hd2_10 := hConstDiff (fun p : ℝ × ℝ => (g_tilde p).2) (fun p => H2_lift (1, p))
      (continuous_snd.comp hg_cont) hCont_H2_1 hEq_H2_1 (1, 0) (0, 0)
    have hd2_01 := hConstDiff (fun p : ℝ × ℝ => (g_tilde p).2) (fun p => H2_lift (1, p))
      (continuous_snd.comp hg_cont) hCont_H2_1 hEq_H2_1 (0, 1) (0, 0)
    have hq₂_10 : q₂ (1, 0) = q₂ (0, 0) := Prod.ext hMk_one_eq_zero rfl
    have hq₂_01 : q₂ (0, 1) = q₂ (0, 0) := Prod.ext rfl hMk_one_eq_zero
    have ht1_10 := hConstDiff
      (fun t : ↑unitInterval => H1_lift (t, (1, 0)))
      (fun t : ↑unitInterval => H1_lift (t, (0, 0)))
      (H1_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (H1_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => by
        have hL := congr_fun (cov.liftHomotopy_lifts H₁ f₁₀ hH₁_0) (t, (1, 0))
        have hR := congr_fun (cov.liftHomotopy_lifts H₁ f₁₀ hH₁_0) (t, (0, 0))
        dsimp only [Function.comp_apply] at hL hR
        rw [hL, hR]
        change (H ((t : ℝ), q₂ (1, 0))).1 = (H ((t : ℝ), q₂ (0, 0))).1
        rw [hq₂_10])
      1 0
    have ht1_01 := hConstDiff
      (fun t : ↑unitInterval => H1_lift (t, (0, 1)))
      (fun t : ↑unitInterval => H1_lift (t, (0, 0)))
      (H1_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (H1_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => by
        have hL := congr_fun (cov.liftHomotopy_lifts H₁ f₁₀ hH₁_0) (t, (0, 1))
        have hR := congr_fun (cov.liftHomotopy_lifts H₁ f₁₀ hH₁_0) (t, (0, 0))
        dsimp only [Function.comp_apply] at hL hR
        rw [hL, hR]
        change (H ((t : ℝ), q₂ (0, 1))).1 = (H ((t : ℝ), q₂ (0, 0))).1
        rw [hq₂_01])
      1 0
    have ht2_10 := hConstDiff
      (fun t : ↑unitInterval => H2_lift (t, (1, 0)))
      (fun t : ↑unitInterval => H2_lift (t, (0, 0)))
      (H2_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (H2_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => by
        have hL := congr_fun (cov.liftHomotopy_lifts H₂ f₂₀ hH₂_0) (t, (1, 0))
        have hR := congr_fun (cov.liftHomotopy_lifts H₂ f₂₀ hH₂_0) (t, (0, 0))
        dsimp only [Function.comp_apply] at hL hR
        rw [hL, hR]
        change (H ((t : ℝ), q₂ (1, 0))).2 = (H ((t : ℝ), q₂ (0, 0))).2
        rw [hq₂_10])
      1 0
    have ht2_01 := hConstDiff
      (fun t : ↑unitInterval => H2_lift (t, (0, 1)))
      (fun t : ↑unitInterval => H2_lift (t, (0, 0)))
      (H2_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (H2_lift.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => by
        have hL := congr_fun (cov.liftHomotopy_lifts H₂ f₂₀ hH₂_0) (t, (0, 1))
        have hR := congr_fun (cov.liftHomotopy_lifts H₂ f₂₀ hH₂_0) (t, (0, 0))
        dsimp only [Function.comp_apply] at hL hR
        rw [hL, hR]
        change (H ((t : ℝ), q₂ (0, 1))).2 = (H ((t : ℝ), q₂ (0, 0))).2
        rw [hq₂_01])
      1 0
    rw [cov.liftHomotopy_zero H₁ f₁₀ hH₁_0 (1, 0),
        cov.liftHomotopy_zero H₁ f₁₀ hH₁_0 (0, 0)] at ht1_10
    rw [cov.liftHomotopy_zero H₁ f₁₀ hH₁_0 (0, 1),
        cov.liftHomotopy_zero H₁ f₁₀ hH₁_0 (0, 0)] at ht1_01
    rw [cov.liftHomotopy_zero H₂ f₂₀ hH₂_0 (1, 0),
        cov.liftHomotopy_zero H₂ f₂₀ hH₂_0 (0, 0)] at ht2_10
    rw [cov.liftHomotopy_zero H₂ f₂₀ hH₂_0 (0, 1),
        cov.liftHomotopy_zero H₂ f₂₀ hH₂_0 (0, 0)] at ht2_01
    dsimp only [f₁₀, f₂₀, ContinuousMap.coe_mk] at ht1_10 ht1_01 ht2_10 ht2_01
    have hgx0 := hg_x 0 0
    have hgy0 := hg_y 0 0
    rw [zero_add] at hgx0 hgy0
    have hgx1 := congr_arg Prod.fst hgx0
    have hgx2 := congr_arg Prod.snd hgx0
    have hgy1 := congr_arg Prod.fst hgy0
    have hgy2 := congr_arg Prod.snd hgy0
    dsimp only at hgx1 hgx2 hgy1 hgy2 hd1_10 hd1_01 hd2_10 hd2_01
    have hb₁₁_r : (b₁₁ : ℝ) = (1 : ℤ) := by push_cast; linarith
    have hb₁₂_r : (b₁₂ : ℝ) = (0 : ℤ) := by push_cast; linarith
    have hb₂₁_r : (b₂₁ : ℝ) = (0 : ℤ) := by push_cast; linarith
    have hb₂₂_r : (b₂₂ : ℝ) = (1 : ℤ) := by push_cast; linarith
    exact ⟨Int.cast_injective hb₁₁_r, Int.cast_injective hb₁₂_r,
      Int.cast_injective hb₂₁_r, Int.cast_injective hb₂₂_r⟩
  · 
    intro g K_mer b₁₁ b₁₂ b₂₁ b₂₂ hK_cont hK0 hK1 hg
    obtain ⟨g_tilde, hg_cont, hg_lift, _, hg_y⟩ := hg
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, q₁ c₀ = K_mer (0, 0) := QuotientAddGroup.mk_surjective _
    let ι₁ : ↑unitInterval × ℝ → ℝ × AddCircle (1 : ℝ) :=
      fun ty => ((ty.1 : ℝ), q₁ ty.2)
    have hCont_ι₁ : Continuous ι₁ :=
      (continuous_subtype_val.comp continuous_fst).prodMk (hCont_q₁.comp continuous_snd)
    let K_map : C(↑unitInterval × ℝ, AddCircle (1 : ℝ)) :=
      ⟨K_mer ∘ ι₁, hK_cont.comp_continuous hCont_ι₁ (fun ty => ⟨ty.1.2, Set.mem_univ _⟩)⟩
    let k₀ : C(ℝ, ℝ) := ContinuousMap.const ℝ c₀
    have hK_map0 : ∀ y : ℝ, K_map (0, y) = q₁ (k₀ y) := by
      intro y
      change K_mer ((0 : ↑unitInterval), q₁ y) = q₁ c₀
      rw [Set.Icc.coe_zero, hK0 (q₁ y), hc₀]
    let K_lift := cov.liftHomotopy K_map k₀ hK_map0
    have ht_K : K_lift (1, 1) - K_lift (1, 0) = K_lift (0, 1) - K_lift (0, 0) :=
      hConstDiff
        (fun t : ↑unitInterval => K_lift (t, 1))
        (fun t : ↑unitInterval => K_lift (t, 0))
        (K_lift.continuous.comp (continuous_id.prodMk continuous_const))
        (K_lift.continuous.comp (continuous_id.prodMk continuous_const))
        (fun t => by
          have hL := congr_fun (cov.liftHomotopy_lifts K_map k₀ hK_map0) (t, 1)
          have hR := congr_fun (cov.liftHomotopy_lifts K_map k₀ hK_map0) (t, 0)
          dsimp only [Function.comp_apply] at hL hR
          rw [hL, hR]
          change K_mer ((t : ℝ), q₁ 1) = K_mer ((t : ℝ), q₁ 0)
          rw [hMk_one_eq_zero])
        1 0
    rw [cov.liftHomotopy_zero K_map k₀ hK_map0 1,
        cov.liftHomotopy_zero K_map k₀ hK_map0 0] at ht_K
    dsimp only [k₀, ContinuousMap.const_apply] at ht_K
    have hy_K : (g_tilde (0, 1)).1 - K_lift (1, 1) = (g_tilde (0, 0)).1 - K_lift (1, 0) :=
      hConstDiff
        (fun y : ℝ => (g_tilde (0, y)).1)
        (fun y : ℝ => K_lift (1, y))
        (continuous_fst.comp (hg_cont.comp (continuous_const.prodMk continuous_id)))
        (K_lift.continuous.comp (continuous_const.prodMk continuous_id))
        (fun y => by
          have hL := congr_arg Prod.fst (hg_lift 0 y)
          have hR := congr_fun (cov.liftHomotopy_lifts K_map k₀ hK_map0) (1, y)
          dsimp only [Function.comp_apply, q₁, K_lift] at hL hR ⊢
          rw [hL, hR]
          change (g (q₁ 0, q₁ y)).1 = K_mer ((1 : ↑unitInterval), q₁ y)
          rw [hMk_zero, Set.Icc.coe_one, hK1 (q₁ y)])
        1 0
    have hgy1 := congr_arg Prod.fst (hg_y 0 0)
    rw [zero_add] at hgy1
    dsimp only at hgy1
    have hb₁₂_r : (b₁₂ : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp hb₁₂_r
  · 
    intro g hg
    obtain ⟨g_tilde, hg_cont, hg_lift, hg_x, hg_y⟩ := hg
    let H_tilde : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
      fun tp =>
        ((1 - tp.1) * tp.2.1 + tp.1 * (g_tilde tp.2).1,
         (1 - tp.1) * tp.2.2 + tp.1 * (g_tilde tp.2).2)
    have hCont_Htilde : Continuous H_tilde :=
      (((continuous_const.sub continuous_fst).mul (continuous_fst.comp continuous_snd)).add
        (continuous_fst.mul (continuous_fst.comp (hg_cont.comp continuous_snd)))).prodMk
      (((continuous_const.sub continuous_fst).mul (continuous_snd.comp continuous_snd)).add
        (continuous_fst.mul (continuous_snd.comp (hg_cont.comp continuous_snd))))
    have hOQ₁ : IsOpenQuotientMap q₁ :=
      ⟨QuotientAddGroup.mk_surjective, hCont_q₁, QuotientAddGroup.isOpenMap_coe⟩
    have hOQ₂ : IsOpenQuotientMap q₂ := hOQ₁.prodMap hOQ₁
    have hOQ_Q : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) q₂) := IsOpenQuotientMap.id.prodMap hOQ₂
    let sec₂ : Torus2 → ℝ × ℝ := Function.surjInv hOQ₂.surjective
    let H_tw : ℝ × Torus2 → Torus2 := fun tz => q₂ (H_tilde (tz.1, sec₂ tz.2))
    have hHtw_comp : ∀ (t x y : ℝ), H_tw (t, q₂ (x, y)) = q₂ (H_tilde (t, (x, y))) := by
      intro t x y
      have hsec : q₂ (sec₂ (q₂ (x, y))) = q₂ (x, y) :=
        Function.surjInv_eq hOQ₂.surjective (q₂ (x, y))
      obtain ⟨m₁, hm₁⟩ := hMk_eq_int (congr_arg Prod.fst hsec)
      obtain ⟨m₂, hm₂⟩ := hMk_eq_int (congr_arg Prod.snd hsec)
      have hsec_eq : sec₂ (q₂ (x, y)) = (x + (m₁ : ℝ), y + (m₂ : ℝ)) :=
        Prod.ext hm₁ hm₂
      dsimp only [H_tw]
      rw [hsec_eq]
      have hg_shift := hIntShift g_tilde 1 0 0 1 hg_x hg_y m₁ m₂ x y
      have hH_shift : H_tilde (t, (x + (m₁ : ℝ), y + (m₂ : ℝ))) =
          ((H_tilde (t, (x, y))).1 + (m₁ : ℝ), (H_tilde (t, (x, y))).2 + (m₂ : ℝ)) := by
        dsimp only [H_tilde]
        rw [hg_shift]
        ext <;> dsimp <;> push_cast <;> ring
      rw [hH_shift]
      exact Prod.ext (hMk_add_int _ m₁) (hMk_add_int _ m₂)
    have hCont_Htw : Continuous H_tw := by
      rw [hOQ_Q.isQuotientMap.continuous_iff]
      have hEqComp : H_tw ∘ Prod.map (id : ℝ → ℝ) q₂ = q₂ ∘ H_tilde := by
        funext ⟨t, x, y⟩
        exact hHtw_comp t x y
      rw [hEqComp]
      exact hOQ₂.continuous.comp hCont_Htilde
    refine ⟨H_tw, hCont_Htw, ?_, ?_⟩
    · intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := hOQ₂.surjective z
      rw [hHtw_comp 0 x y]
      dsimp only [H_tilde]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
    · intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := hOQ₂.surjective z
      rw [hHtw_comp 1 x y]
      have h1 : H_tilde (1, (x, y)) = g_tilde (x, y) := by
        dsimp only [H_tilde]
        ext <;> simp
      rw [h1]
      exact hg_lift x y


theorem model_torus_twist_bdry_lift_and_inv (ε₁ ε₂ m : ℤ)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    (∀ u : R3, modelTorusTwistInv ε₁ ε₂ m (modelTorusTwist ε₁ ε₂ m u) = u) ∧
    (∀ u : R3, modelTorusTwist ε₁ ε₂ m (modelTorusTwistInv ε₁ ε₂ m u) = u) ∧
    (∀ u : R3, plTorusDist (modelTorusTwist ε₁ ε₂ m u) = plTorusDist u) ∧
    (∀ u : R3, plTorusDist (modelTorusTwistInv ε₁ ε₂ m u) = plTorusDist u) ∧
    ∃ (T_tilde T_inv_tilde : ℝ × ℝ → ℝ × ℝ),
      Continuous T_tilde ∧
      Continuous T_inv_tilde ∧
      (∀ x y : ℝ,
        modelTorusParam (1 / 4)
          (QuotientAddGroup.mk (T_tilde (x, y)).1, QuotientAddGroup.mk (T_tilde (x, y)).2) =
          modelTorusTwist ε₁ ε₂ m
            (modelTorusParam (1 / 4) (QuotientAddGroup.mk x, QuotientAddGroup.mk y))) ∧
      (∀ x y : ℝ,
        modelTorusParam (1 / 4)
          (QuotientAddGroup.mk (T_inv_tilde (x, y)).1, QuotientAddGroup.mk (T_inv_tilde (x, y)).2) =
          modelTorusTwistInv ε₁ ε₂ m
            (modelTorusParam (1 / 4) (QuotientAddGroup.mk x, QuotientAddGroup.mk y))) ∧
      (∀ x y : ℝ,
        T_tilde (x + 1, y) =
          ((T_tilde (x, y)).1 + (ε₁ : ℝ), (T_tilde (x, y)).2 + ((ε₁ * m : ℤ) : ℝ))) ∧
      (∀ x y : ℝ,
        T_tilde (x, y + 1) =
          ((T_tilde (x, y)).1, (T_tilde (x, y)).2 + (ε₂ : ℝ))) ∧
      (∀ x y : ℝ,
        T_inv_tilde (x + 1, y) =
          ((T_inv_tilde (x, y)).1 + (ε₁ : ℝ), (T_inv_tilde (x, y)).2 - ((ε₂ * m : ℤ) : ℝ))) ∧
      (∀ x y : ℝ,
        T_inv_tilde (x, y + 1) =
          ((T_inv_tilde (x, y)).1, (T_inv_tilde (x, y)).2 + (ε₂ : ℝ))) :=
by
  classical
  have hS1S2 :
      (∀ (r s : ℝ) (z : ℤ), sqPerimParam r (s + (z : ℝ) * (8 * r)) = sqPerimParam r s) ∧
      (∀ r s : ℝ, 0 ≤ r → max (|(sqPerimParam r s).1|) (|(sqPerimParam r s).2|) = r) ∧
      (∀ r s : ℝ, 0 < r →
        sqPerimCoord (sqPerimParam r s).1 (sqPerimParam r s).2 =
          (r, s - 8 * r * (Int.floor (s / (8 * r)) : ℝ))) ∧
      (∀ r s : ℝ, 0 ≤ r →
        (-(sqPerimParam r s).2, (sqPerimParam r s).1) = sqPerimParam r (s + 2 * r) ∧
        ((sqPerimParam r s).2, -(sqPerimParam r s).1) = sqPerimParam r (s - 2 * r) ∧
        ((sqPerimParam r s).1, -(sqPerimParam r s).2) = sqPerimParam r (2 * r - s)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 2, sqPerimParam 1 u = (1, -1 + u)) ∧
      (∀ u ∈ Set.Icc (2 : ℝ) 4, sqPerimParam 1 u = (3 - u, 1)) ∧
      (∀ u ∈ Set.Icc (4 : ℝ) 6, sqPerimParam 1 u = (-1, 5 - u)) ∧
      (∀ u ∈ Set.Icc (6 : ℝ) 8, sqPerimParam 1 u = (-7 + u, -1)) ∧
      Continuous sqCircleMap ∧
      (∀ x : ℝ, sqCircleMap (QuotientAddGroup.mk x) = sqPerimParam 1 (8 * x)) ∧
      (∀ x : R3,
        (7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4) →
        let w₁ := 4 * (x 0 - 2)
        let w₂ := 4 * x 2
        let r := (sqPerimCoord w₁ w₂).1
        let s := (sqPerimCoord w₁ w₂).2
        let u := 2 * (x 1 + 1)
        let k : ℕ := min 3 (Int.floor u).toNat
        let t := u - (k : ℝ)
        let theta := 2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
        0 < r →
        plEastDehnTwistStep 1 x =
          BraidClosure.mkR3 (2 + (sqPerimParam r (s + theta)).1 / 4) (x 1)
            ((sqPerimParam r (s + theta)).2 / 4)) ∧
      (∀ u : R3,
        reflectZ (plEastDehnTwistStep 1 (reflectZ u)) = plEastDehnTwistStep (-1) u) ∧
      (∀ u : R3, plEastDehnTwistStep (-1) (plEastDehnTwistStep 1 u) = u) ∧
      (∀ u : R3, plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) u) = u) ∧
      (∀ u : R3, plTorusDist (plEastDehnTwistStep 1 u) = plTorusDist u) := by
    
    have hFloorZero : ∀ {x p : ℝ}, 0 < p → 0 ≤ x → x < p → Int.floor (x / p) = 0 := by
      intro x p hp hx0 hxp
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simpa using div_nonneg hx0 (le_of_lt hp)
      · simpa using (div_lt_one hp).mpr hxp
    have hModBounds : ∀ {s p : ℝ}, 0 < p →
        0 ≤ s - p * (Int.floor (s / p) : ℝ) ∧ s - p * (Int.floor (s / p) : ℝ) < p := by
      intro s p hp
      have hle : p * (Int.floor (s / p) : ℝ) ≤ s := by
        have h := mul_le_mul_of_nonneg_left (Int.floor_le (s / p)) (le_of_lt hp)
        rwa [mul_div_cancel₀ s (ne_of_gt hp)] at h
      have hlt : s < p * ((Int.floor (s / p) : ℝ) + 1) := by
        have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (s / p)) hp
        rwa [mul_div_cancel₀ s (ne_of_gt hp)] at h
      exact ⟨by linarith, by linarith⟩
    have hPer : ∀ (r s : ℝ) (z : ℤ), sqPerimParam r (s + (z : ℝ) * (8 * r)) = sqPerimParam r s := by
      intro r s z
      unfold sqPerimParam
      by_cases hr : r ≤ 0
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have hp : (8 * r : ℝ) ≠ 0 := by linarith
        have hdiv : (s + (z : ℝ) * (8 * r)) / (8 * r) = s / (8 * r) + (z : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ (z : ℝ) hp]
        have hred :
            s + (z : ℝ) * (8 * r) - 8 * r * (Int.floor ((s + (z : ℝ) * (8 * r)) / (8 * r)) : ℝ) =
              s - 8 * r * (Int.floor (s / (8 * r)) : ℝ) := by
          rw [hdiv, Int.floor_add_intCast]
          push_cast
          ring
        simp only [hred]
    have hSideE : ∀ u ∈ Set.Icc (0 : ℝ) 2, sqPerimParam 1 u = (1, -1 + u) := by
      rintro u ⟨hu0, hu2⟩
      have hf : Int.floor (u / 8) = 0 := hFloorZero (by norm_num) hu0 (by linarith)
      unfold sqPerimParam
      dsimp only
      simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, mul_one, hf, Int.cast_zero, mul_zero,
        sub_zero]
      by_cases hlt : u < 2
      · simp only [hlt, ↓reduceIte]
      · have heq : u = 2 := by linarith
        subst heq
        norm_num
    have hSideN : ∀ u ∈ Set.Icc (2 : ℝ) 4, sqPerimParam 1 u = (3 - u, 1) := by
      rintro u ⟨hu2, hu4⟩
      have hf : Int.floor (u / 8) = 0 := hFloorZero (by norm_num) (by linarith) (by linarith)
      unfold sqPerimParam
      dsimp only
      simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, mul_one, hf, Int.cast_zero, mul_zero,
        sub_zero, show ¬(u < 2) by linarith]
      by_cases hlt : u < 4
      · simp only [hlt, ↓reduceIte]
      · have heq : u = 4 := by linarith
        subst heq
        norm_num
    have hSideW : ∀ u ∈ Set.Icc (4 : ℝ) 6, sqPerimParam 1 u = (-1, 5 - u) := by
      rintro u ⟨hu4, hu6⟩
      have hf : Int.floor (u / 8) = 0 := hFloorZero (by norm_num) (by linarith) (by linarith)
      unfold sqPerimParam
      dsimp only
      simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, mul_one, hf, Int.cast_zero, mul_zero,
        sub_zero, show ¬(u < 2) by linarith, show ¬(u < 4) by linarith]
      by_cases hlt : u < 6
      · simp only [hlt, ↓reduceIte]
      · have heq : u = 6 := by linarith
        subst heq
        norm_num
    have hSideS : ∀ u ∈ Set.Icc (6 : ℝ) 8, sqPerimParam 1 u = (-7 + u, -1) := by
      rintro u ⟨hu6, hu8⟩
      by_cases hlt : u < 8
      · have hf : Int.floor (u / 8) = 0 := hFloorZero (by norm_num) (by linarith) (by linarith)
        unfold sqPerimParam
        dsimp only
        simp only [show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, mul_one, hf, Int.cast_zero, mul_zero,
          sub_zero, show ¬(u < 2) by linarith, show ¬(u < 4) by linarith, show ¬(u < 6) by linarith]
      · have heq : u = 8 := by linarith
        subst heq
        have hp8 := hPer 1 0 1
        have hs0 := hSideE 0 ⟨le_rfl, by norm_num⟩
        norm_num at hp8 hs0 ⊢
        exact hp8.trans hs0
    have hScale : ∀ (r t : ℝ), 0 ≤ r →
        sqPerimParam r (r * t) = (r * (sqPerimParam 1 t).1, r * (sqPerimParam 1 t).2) := by
      intro r t hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [sqPerimParam]
      · unfold sqPerimParam
        simp only [not_le.mpr hr_pos, show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, mul_one]
        have hdiv : (r * t) / (8 * r) = t / 8 := by
          rw [show (8 * r : ℝ) = r * 8 by ring, mul_div_mul_left t 8 (ne_of_gt hr_pos)]
        rw [hdiv]
        set u₁ : ℝ := t - 8 * (Int.floor (t / 8) : ℝ)
        have hru : r * t - 8 * r * (Int.floor (t / 8) : ℝ) = r * u₁ := by
          dsimp only [u₁]
          ring
        rw [hru]
        have hc : ∀ c : ℝ, (r * u₁ < c * r) ↔ (u₁ < c) := fun c =>
          ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        simp only [hc 2, hc 4, hc 6]
        split_ifs <;> ext <;> dsimp <;> ring
    have hFourCover : ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ 8 →
        t₀ ∈ Set.Icc (0 : ℝ) 2 ∨ t₀ ∈ Set.Icc (2 : ℝ) 4 ∨
        t₀ ∈ Set.Icc (4 : ℝ) 6 ∨ t₀ ∈ Set.Icc (6 : ℝ) 8 := by
      intro t₀ ht0 ht8
      rcases le_total t₀ 2 with h2 | h2
      · exact Or.inl ⟨ht0, h2⟩
      · rcases le_total t₀ 4 with h4 | h4
        · exact Or.inr (Or.inl ⟨h2, h4⟩)
        · rcases le_total t₀ 6 with h6 | h6
          · exact Or.inr (Or.inr (Or.inl ⟨h4, h6⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h6, ht8⟩))
    have hNorm1 : ∀ t : ℝ, max (|(sqPerimParam 1 t).1|) (|(sqPerimParam 1 t).2|) = 1 := by
      intro t
      let k : ℤ := Int.floor (t / 8)
      let t₀ : ℝ := t - 8 * (k : ℝ)
      have htb := hModBounds (s := t) (p := 8) (by norm_num)
      have ht_eq : sqPerimParam 1 t = sqPerimParam 1 t₀ := by
        have h := hPer 1 t₀ k
        have harg : t₀ + (k : ℝ) * (8 * 1) = t := by dsimp only [t₀]; ring
        rwa [harg] at h
      rw [ht_eq]
      rcases hFourCover t₀ htb.1 (le_of_lt htb.2) with hE | hN | hW | hS
      · rw [hSideE t₀ hE]
        dsimp
        rw [abs_one, max_eq_left (abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩)]
      · rw [hSideN t₀ hN]
        dsimp
        rw [abs_one, max_eq_right (abs_le.mpr ⟨by linarith [hN.2], by linarith [hN.1]⟩)]
      · rw [hSideW t₀ hW]
        dsimp
        rw [show |(-1 : ℝ)| = 1 by norm_num,
          max_eq_left (abs_le.mpr ⟨by linarith [hW.2], by linarith [hW.1]⟩)]
      · rw [hSideS t₀ hS]
        dsimp
        rw [show |(-1 : ℝ)| = 1 by norm_num,
          max_eq_right (abs_le.mpr ⟨by linarith [hS.1], by linarith [hS.2]⟩)]
    have hRotPos1 : ∀ t : ℝ, (-(sqPerimParam 1 t).2, (sqPerimParam 1 t).1) = sqPerimParam 1 (t + 2) := by
      intro t
      let k : ℤ := Int.floor (t / 8)
      let t₀ : ℝ := t - 8 * (k : ℝ)
      have htb := hModBounds (s := t) (p := 8) (by norm_num)
      have ht1 : sqPerimParam 1 t = sqPerimParam 1 t₀ := by
        have h := hPer 1 t₀ k
        have harg : t₀ + (k : ℝ) * (8 * 1) = t := by dsimp only [t₀]; ring
        rwa [harg] at h
      have ht2 : sqPerimParam 1 (t + 2) = sqPerimParam 1 (t₀ + 2) := by
        have h := hPer 1 (t₀ + 2) k
        have harg : t₀ + 2 + (k : ℝ) * (8 * 1) = t + 2 := by dsimp only [t₀]; ring
        rwa [harg] at h
      rw [ht1, ht2]
      rcases hFourCover t₀ htb.1 (le_of_lt htb.2) with hE | hN | hW | hS
      · rw [hSideE t₀ hE, hSideN (t₀ + 2) ⟨by linarith [hE.1], by linarith [hE.2]⟩]
        ext <;> dsimp <;> ring
      · rw [hSideN t₀ hN, hSideW (t₀ + 2) ⟨by linarith [hN.1], by linarith [hN.2]⟩]
        ext <;> dsimp <;> ring
      · rw [hSideW t₀ hW, hSideS (t₀ + 2) ⟨by linarith [hW.1], by linarith [hW.2]⟩]
        ext <;> dsimp <;> ring
      · have hsh : sqPerimParam 1 (t₀ + 2) = sqPerimParam 1 (t₀ - 6) := by
          have h := hPer 1 (t₀ - 6) 1
          have harg : t₀ - 6 + ((1 : ℤ) : ℝ) * (8 * 1) = t₀ + 2 := by push_cast; ring
          rwa [harg] at h
        rw [hSideS t₀ hS, hsh, hSideE (t₀ - 6) ⟨by linarith [hS.1], by linarith [hS.2]⟩]
        ext <;> dsimp <;> ring
    have hRotNeg1 : ∀ t : ℝ, ((sqPerimParam 1 t).2, -(sqPerimParam 1 t).1) = sqPerimParam 1 (t - 2) := by
      intro t
      have h := hRotPos1 (t - 2)
      rw [show t - 2 + 2 = t by ring] at h
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      dsimp only at h1 h2
      ext <;> dsimp <;> linarith
    have hRefl1 : ∀ t : ℝ, ((sqPerimParam 1 t).1, -(sqPerimParam 1 t).2) = sqPerimParam 1 (2 - t) := by
      intro t
      let k : ℤ := Int.floor (t / 8)
      let t₀ : ℝ := t - 8 * (k : ℝ)
      have htb := hModBounds (s := t) (p := 8) (by norm_num)
      have ht1 : sqPerimParam 1 t = sqPerimParam 1 t₀ := by
        have h := hPer 1 t₀ k
        have harg : t₀ + (k : ℝ) * (8 * 1) = t := by dsimp only [t₀]; ring
        rwa [harg] at h
      have ht2 : sqPerimParam 1 (2 - t) = sqPerimParam 1 (2 - t₀) := by
        have h := hPer 1 (2 - t₀) (-k)
        have harg : 2 - t₀ + ((-k : ℤ) : ℝ) * (8 * 1) = 2 - t := by dsimp only [t₀]; push_cast; ring
        rwa [harg] at h
      have hsh10 : sqPerimParam 1 (2 - t₀) = sqPerimParam 1 (10 - t₀) := by
        have h := hPer 1 (10 - t₀) (-1)
        have harg : 10 - t₀ + ((-1 : ℤ) : ℝ) * (8 * 1) = 2 - t₀ := by push_cast; ring
        rwa [harg] at h
      rw [ht1, ht2]
      rcases hFourCover t₀ htb.1 (le_of_lt htb.2) with hE | hN | hW | hS
      · rw [hSideE t₀ hE, hSideE (2 - t₀) ⟨by linarith [hE.2], by linarith [hE.1]⟩]
        ext <;> dsimp <;> ring
      · rw [hSideN t₀ hN, hsh10, hSideS (10 - t₀) ⟨by linarith [hN.2], by linarith [hN.1]⟩]
        ext <;> dsimp <;> ring
      · rw [hSideW t₀ hW, hsh10, hSideW (10 - t₀) ⟨by linarith [hW.2], by linarith [hW.1]⟩]
        ext <;> dsimp <;> ring
      · rw [hSideS t₀ hS, hsh10, hSideN (10 - t₀) ⟨by linarith [hS.2], by linarith [hS.1]⟩]
        ext <;> dsimp <;> ring
    have hNorm : ∀ r s : ℝ, 0 ≤ r → max (|(sqPerimParam r s).1|) (|(sqPerimParam r s).2|) = r := by
      intro r s hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [sqPerimParam]
      · have hs : s = r * (s / r) := (mul_div_cancel₀ s (ne_of_gt hr_pos)).symm
        rw [hs, hScale r (s / r) hr]
        dsimp only
        rw [abs_mul, abs_mul, abs_of_pos hr_pos, ← mul_max_of_nonneg _ _ hr, hNorm1 (s / r), mul_one]
    have hSymm : ∀ r s : ℝ, 0 ≤ r →
        (-(sqPerimParam r s).2, (sqPerimParam r s).1) = sqPerimParam r (s + 2 * r) ∧
        ((sqPerimParam r s).2, -(sqPerimParam r s).1) = sqPerimParam r (s - 2 * r) ∧
        ((sqPerimParam r s).1, -(sqPerimParam r s).2) = sqPerimParam r (2 * r - s) := by
      intro r s hr
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [sqPerimParam]
      · have hne : r ≠ 0 := ne_of_gt hr_pos
        have hs0 : sqPerimParam r s = (r * (sqPerimParam 1 (s / r)).1, r * (sqPerimParam 1 (s / r)).2) := by
          conv_lhs => rw [show s = r * (s / r) from (mul_div_cancel₀ s hne).symm]
          exact hScale r (s / r) hr
        have hs1 : sqPerimParam r (s + 2 * r) =
            (r * (sqPerimParam 1 (s / r + 2)).1, r * (sqPerimParam 1 (s / r + 2)).2) := by
          conv_lhs => rw [show s + 2 * r = r * (s / r + 2) by rw [mul_add, mul_div_cancel₀ s hne]; ring]
          exact hScale r (s / r + 2) hr
        have hs2 : sqPerimParam r (s - 2 * r) =
            (r * (sqPerimParam 1 (s / r - 2)).1, r * (sqPerimParam 1 (s / r - 2)).2) := by
          conv_lhs => rw [show s - 2 * r = r * (s / r - 2) by rw [mul_sub, mul_div_cancel₀ s hne]; ring]
          exact hScale r (s / r - 2) hr
        have hs3 : sqPerimParam r (2 * r - s) =
            (r * (sqPerimParam 1 (2 - s / r)).1, r * (sqPerimParam 1 (2 - s / r)).2) := by
          conv_lhs => rw [show 2 * r - s = r * (2 - s / r) by rw [mul_sub, mul_div_cancel₀ s hne]; ring]
          exact hScale r (2 - s / r) hr
        rw [hs0, hs1, hs2, hs3, ← hRotPos1 (s / r), ← hRotNeg1 (s / r), ← hRefl1 (s / r)]
        refine ⟨?_, ?_, ?_⟩ <;> (ext <;> dsimp <;> ring)
    have hRightInv : ∀ r s : ℝ, 0 < r →
        sqPerimCoord (sqPerimParam r s).1 (sqPerimParam r s).2 =
          (r, s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)) := by
      intro r s hr
      have hnr : max (|(sqPerimParam r s).1|) (|(sqPerimParam r s).2|) = r := hNorm r s (le_of_lt hr)
      have hr_ne : r ≠ 0 := ne_of_gt hr
      unfold sqPerimCoord
      dsimp only
      rw [hnr, if_neg hr_ne]
      have hub := hModBounds (s := s) (p := 8 * r) (by linarith)
      set u : ℝ := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
      have hparam : sqPerimParam r s =
          if u < 2 * r then (r, -r + u)
          else if u < 4 * r then (3 * r - u, r)
          else if u < 6 * r then (-r, 5 * r - u)
          else (-7 * r + u, -r) := by
        unfold sqPerimParam
        simp only [not_le.mpr hr, ↓reduceIte]
        rfl
      rw [hparam]
      by_cases h2 : u < 2 * r
      · simp only [h2, ↓reduceIte, true_and, show -r + u < r by linarith]
        ext <;> dsimp <;> ring
      · by_cases h4 : u < 4 * r
        · simp only [h2, h4, ↓reduceIte, lt_irrefl, and_false, true_and,
            show -r < 3 * r - u by linarith]
          ext <;> dsimp <;> ring
        · by_cases h6 : u < 6 * r
          · simp only [h2, h4, h6, ↓reduceIte, show (-r : ℝ) ≠ r by linarith, false_and,
              lt_irrefl, and_false, true_and, show -r < 5 * r - u by linarith]
            ext <;> dsimp <;> ring
          · simp only [h2, h4, h6, ↓reduceIte, show -7 * r + u ≠ r by linarith, false_and,
              show (-r : ℝ) ≠ r by linarith, lt_irrefl, and_false]
            ext <;> dsimp <;> ring
    have hLeftInv : ∀ w₁ w₂ : ℝ,
        sqPerimParam (sqPerimCoord w₁ w₂).1 (sqPerimCoord w₁ w₂).2 = (w₁, w₂) := by
      intro w₁ w₂
      unfold sqPerimCoord
      dsimp only
      set r : ℝ := max (|w₁|) (|w₂|)
      have hr0 : 0 ≤ r := le_trans (abs_nonneg w₁) (le_max_left _ _)
      have hw1_abs : |w₁| ≤ r := le_max_left _ _
      have hw2_abs : |w₂| ≤ r := le_max_right _ _
      rcases abs_le.mp hw1_abs with ⟨hw1_lo, hw1_hi⟩
      rcases abs_le.mp hw2_abs with ⟨hw2_lo, hw2_hi⟩
      by_cases hr_zero : r = 0
      · have hw1 : w₁ = 0 := by linarith
        have hw2 : w₂ = 0 := by linarith
        simp [hr_zero, hw1, hw2, sqPerimParam]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        rw [if_neg hr_zero]
        by_cases hB1 : w₁ = r ∧ w₂ < r
        · rw [if_pos hB1]
          dsimp only
          have hf : Int.floor ((r + w₂) / (8 * r)) = 0 :=
            hFloorZero (by linarith) (by linarith) (by linarith [hB1.2])
          unfold sqPerimParam
          dsimp only
          simp only [not_le.mpr hr_pos, ↓reduceIte, hf, Int.cast_zero, mul_zero, sub_zero,
            show r + w₂ < 2 * r by linarith [hB1.2]]
          ext <;> dsimp <;> linarith [hB1.1]
        · rw [if_neg hB1]
          by_cases hB2 : w₂ = r ∧ -r < w₁
          · rw [if_pos hB2]
            dsimp only
            have hf : Int.floor ((3 * r - w₁) / (8 * r)) = 0 :=
              hFloorZero (by linarith) (by linarith) (by linarith [hB2.2])
            unfold sqPerimParam
            dsimp only
            simp only [not_le.mpr hr_pos, ↓reduceIte, hf, Int.cast_zero, mul_zero, sub_zero,
              show ¬(3 * r - w₁ < 2 * r) by linarith, show 3 * r - w₁ < 4 * r by linarith [hB2.2]]
            ext <;> dsimp <;> linarith [hB2.1]
          · rw [if_neg hB2]
            by_cases hB3 : w₁ = -r ∧ -r < w₂
            · rw [if_pos hB3]
              dsimp only
              have hf : Int.floor ((5 * r - w₂) / (8 * r)) = 0 :=
                hFloorZero (by linarith) (by linarith) (by linarith [hB3.2])
              unfold sqPerimParam
              dsimp only
              simp only [not_le.mpr hr_pos, ↓reduceIte, hf, Int.cast_zero, mul_zero, sub_zero,
                show ¬(5 * r - w₂ < 2 * r) by linarith, show ¬(5 * r - w₂ < 4 * r) by linarith,
                show 5 * r - w₂ < 6 * r by linarith [hB3.2]]
              ext <;> dsimp <;> linarith [hB3.1]
            · rw [if_neg hB3]
              dsimp only
              have hw1_lt : w₁ < r := by
                rcases lt_or_eq_of_le hw1_hi with hlt | heq
                · exact hlt
                · exfalso
                  rcases lt_or_eq_of_le hw2_hi with h2lt | h2eq
                  · exact hB1 ⟨heq, h2lt⟩
                  · exact hB2 ⟨h2eq, by linarith⟩
              have hw2_ne_r : w₂ ≠ r := by
                intro h2eq
                rcases eq_or_lt_of_le hw1_lo with h1eq | h1gt
                · exact hB3 ⟨h1eq.symm, by linarith⟩
                · exact hB2 ⟨h2eq, h1gt⟩
              have hw2_eq : w₂ = -r := by
                rcases max_choice (|w₁|) (|w₂|) with hmax1 | hmax2
                · have habs1 : |w₁| = r := hmax1.symm
                  rcases eq_or_eq_neg_of_abs_eq habs1 with h1pos | h1neg
                  · linarith
                  · rcases eq_or_lt_of_le hw2_lo with h2neg | h2gt
                    · exact h2neg.symm
                    · exfalso; exact hB3 ⟨h1neg, h2gt⟩
                · have habs2 : |w₂| = r := hmax2.symm
                  rcases eq_or_eq_neg_of_abs_eq habs2 with h2pos | h2neg
                  · exact absurd h2pos hw2_ne_r
                  · exact h2neg
              have hf : Int.floor ((7 * r + w₁) / (8 * r)) = 0 :=
                hFloorZero (by linarith) (by linarith) (by linarith)
              unfold sqPerimParam
              dsimp only
              simp only [not_le.mpr hr_pos, ↓reduceIte, hf, Int.cast_zero, mul_zero, sub_zero,
                show ¬(7 * r + w₁ < 2 * r) by linarith, show ¬(7 * r + w₁ < 4 * r) by linarith,
                show ¬(7 * r + w₁ < 6 * r) by linarith]
              ext <;> dsimp <;> linarith [hw2_eq]
    have hCont_sq_and_mk : Continuous sqCircleMap ∧
        (∀ x : ℝ, sqCircleMap (QuotientAddGroup.mk x) = sqPerimParam 1 (8 * x)) := by
      letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
      let g : ℝ → ℝ × ℝ := fun s => sqPerimParam 1 (8 * s)
      have hg01 : g 0 = g 1 := by
        dsimp only [g]
        rw [show (8 : ℝ) * 0 = 0 by ring, show (8 : ℝ) * 1 = 8 by ring,
          hSideE 0 ⟨le_rfl, by norm_num⟩, hSideS 8 ⟨by norm_num, le_rfl⟩]
        norm_num
      have hI1 : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 4)) := by
        have hc : Continuous (fun s : ℝ => ((1 : ℝ), -1 + 8 * s)) :=
          continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
        exact hc.continuousOn.congr (fun s hs => hSideE (8 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hI2 : ContinuousOn g (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
        have hc : Continuous (fun s : ℝ => (3 - 8 * s, (1 : ℝ))) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const
        exact hc.continuousOn.congr (fun s hs => hSideN (8 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hI3 : ContinuousOn g (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
        have hc : Continuous (fun s : ℝ => ((-1 : ℝ), 5 - 8 * s)) :=
          continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
        exact hc.continuousOn.congr (fun s hs => hSideW (8 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hI4 : ContinuousOn g (Set.Icc (3 / 4 : ℝ) 1) := by
        have hc : Continuous (fun s : ℝ => (-7 + 8 * s, (-1 : ℝ))) :=
          (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
        exact hc.continuousOn.congr (fun s hs => hSideS (8 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hIccEq : Set.Icc (0 : ℝ) 1 =
          ((Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Icc (1 / 4) (1 / 2)) ∪ Set.Icc (1 / 2) (3 / 4)) ∪
            Set.Icc (3 / 4) 1 := by
        ext s
        simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨hs0, hs1⟩
          rcases le_total s (1 / 4) with h1 | h1
          · exact Or.inl (Or.inl (Or.inl ⟨hs0, h1⟩))
          · rcases le_total s (1 / 2) with h2 | h2
            · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
            · rcases le_total s (3 / 4) with h3 | h3
              · exact Or.inl (Or.inr ⟨h2, h3⟩)
              · exact Or.inr ⟨h3, hs1⟩
        · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
      have hContG : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
        rw [hIccEq]
        exact ((hI1.union_of_isClosed hI2 isClosed_Icc isClosed_Icc).union_of_isClosed hI3
          (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed hI4
          ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
      refine ⟨AddCircle.liftIco_zero_continuous hg01 hContG, ?_⟩
      intro x
      let n : ℤ := Int.floor x
      let x₀ : ℝ := x - (n : ℝ)
      have hx₀_mem : x₀ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp only [x₀]; linarith [Int.floor_le x],
         by dsimp only [x₀]; linarith [Int.lt_floor_add_one x]⟩
      have hmk_eq : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x₀ := by
        refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩)
        dsimp only [x₀]
        simp only [zsmul_eq_mul, Int.cast_neg]
        ring
      rw [hmk_eq]
      change AddCircle.liftIco (1 : ℝ) 0 g ↑x₀ = sqPerimParam 1 (8 * x)
      rw [AddCircle.liftIco_zero_coe_apply hx₀_mem]
      dsimp only [g]
      have hper := hPer 1 (8 * x₀) n
      have harg : 8 * x₀ + (n : ℝ) * (8 * 1) = 8 * x := by dsimp only [x₀]; ring
      rw [harg] at hper
      exact hper.symm
    
    let B_east : Set R3 :=
      {x : R3 | 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4}
    let eastTheta : ℝ → ℝ → ℝ := fun x₁ r =>
      let u : ℝ := 2 * (x₁ + 1)
      let k : ℕ := min 3 (Int.floor u).toNat
      let t : ℝ := u - (k : ℝ)
      2 * (k : ℝ) * r + max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
    have hCoordFst : ∀ w₁ w₂ : ℝ, (sqPerimCoord w₁ w₂).1 = max (|w₁|) (|w₂|) := by
      intro w₁ w₂
      unfold sqPerimCoord
      dsimp only
      split_ifs with h0 <;> simp [h0]
    have hStepPos : ∀ (k : ℕ),
        (((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (0, 0) = (0, 0)) ∧
        (∀ (r s : ℝ), 0 ≤ r →
          ((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (sqPerimParam r s) =
            sqPerimParam r (s + 2 * (k : ℝ) * r)) := by
      intro k
      induction k with
      | zero =>
        refine ⟨rfl, fun r s _ => ?_⟩
        simp
      | succ k ih =>
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ', Function.comp_apply, ih.1]
          norm_num
        · intro r s hr
          rw [Function.iterate_succ', Function.comp_apply, ih.2 r s hr,
            (hSymm r (s + 2 * (k : ℝ) * r) hr).1]
          congr 1
          push_cast
          ring
    have hStepNeg : ∀ (k : ℕ),
        (((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (0, 0) = (0, 0)) ∧
        (∀ (r s : ℝ), 0 ≤ r →
          ((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (sqPerimParam r s) =
            sqPerimParam r (s - 2 * (k : ℝ) * r)) := by
      intro k
      induction k with
      | zero =>
        refine ⟨rfl, fun r s _ => ?_⟩
        simp
      | succ k ih =>
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ', Function.comp_apply, ih.1]
          norm_num
        · intro r s hr
          rw [Function.iterate_succ', Function.comp_apply, ih.2 r s hr,
            (hSymm r (s - 2 * (k : ℝ) * r) hr).2.1]
          congr 1
          push_cast
          ring
    have hEastEval : ∀ x ∈ B_east,
        let w₁ := 4 * (x 0 - 2)
        let w₂ := 4 * x 2
        let r := (sqPerimCoord w₁ w₂).1
        let s := (sqPerimCoord w₁ w₂).2
        (0 ≤ r ∧ r ≤ 1) ∧
        (r = 0 → plEastDehnTwistStep 1 x = x ∧ plEastDehnTwistStep (-1) x = x) ∧
        (0 < r →
          (plEastDehnTwistStep 1 x =
            BraidClosure.mkR3 (2 + (sqPerimParam r (s + eastTheta (x 1) r)).1 / 4) (x 1)
              ((sqPerimParam r (s + eastTheta (x 1) r)).2 / 4) ∧
           plEastDehnTwistStep 1 x ∈ B_east) ∧
          (plEastDehnTwistStep (-1) x =
            BraidClosure.mkR3 (2 + (sqPerimParam r (s - eastTheta (x 1) r)).1 / 4) (x 1)
              ((sqPerimParam r (s - eastTheta (x 1) r)).2 / 4) ∧
           plEastDehnTwistStep (-1) x ∈ B_east)) := by
      intro x hx
      rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2⟩
      rcases abs_le.mp hx2 with ⟨hx2a, hx2b⟩
      dsimp only
      set w₁ : ℝ := 4 * (x 0 - 2)
      set w₂ : ℝ := 4 * x 2
      set r : ℝ := (sqPerimCoord w₁ w₂).1
      set s : ℝ := (sqPerimCoord w₁ w₂).2
      have hr_eq : r = max (|w₁|) (|w₂|) := hCoordFst w₁ w₂
      have hr_nonneg : 0 ≤ r := by rw [hr_eq]; exact le_trans (abs_nonneg w₁) (le_max_left _ _)
      have hr_le_one : r ≤ 1 := by
        rw [hr_eq]
        exact max_le (abs_le.mpr ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩)
          (abs_le.mpr ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩)
      have hGuard : 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4 :=
        ⟨hx0a, hx0b, hx1a, hx1b, abs_le.mpr ⟨hx2a, hx2b⟩⟩
      have hStepFn1 : (fun p : ℝ × ℝ => if (1 : ℝ) ≥ 0 then (-p.2, p.1) else (p.2, -p.1)) =
          (fun p : ℝ × ℝ => (-p.2, p.1)) := by
        ext p <;> simp
      have hStepFnNeg1 : (fun p : ℝ × ℝ => if (-1 : ℝ) ≥ 0 then (-p.2, p.1) else (p.2, -p.1)) =
          (fun p : ℝ × ℝ => (p.2, -p.1)) := by
        ext p <;> simp [show ¬((-1 : ℝ) ≥ 0) by norm_num]
      refine ⟨⟨hr_nonneg, hr_le_one⟩, ?_, ?_⟩
      · intro hr0
        have hw1_0 : w₁ = 0 := by
          have h : |w₁| ≤ 0 := hr0 ▸ hr_eq ▸ le_max_left _ _
          exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
        have hw2_0 : w₂ = 0 := by
          have h : |w₂| ≤ 0 := hr0 ▸ hr_eq ▸ le_max_right _ _
          exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
        have hx0_eq : x 0 = 2 := by dsimp [w₁] at hw1_0; linarith
        have hx2_eq : x 2 = 0 := by dsimp [w₂] at hw2_0; linarith
        have htw0 : ∀ sgn t : ℝ, twist90SubBox sgn t 0 0 = (0, 0) := by
          intro sgn t
          unfold twist90SubBox sqPerimCoord sqPerimParam
          simp
        refine ⟨?_, ?_⟩
        · unfold plEastDehnTwistStep
          simp only [hGuard, ↓reduceIte, hStepFn1]
          change BraidClosure.mkR3
            (2 + (twist90SubBox 1 _ (((fun p : ℝ × ℝ => (-p.2, p.1))^[_]) (w₁, w₂)).1
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[_]) (w₁, w₂)).2).1 / 4) (x 1)
            ((twist90SubBox 1 _ (((fun p : ℝ × ℝ => (-p.2, p.1))^[_]) (w₁, w₂)).1
              (((fun p : ℝ × ℝ => (-p.2, p.1))^[_]) (w₁, w₂)).2).2 / 4) = x
          rw [hw1_0, hw2_0, (hStepPos _).1, htw0]
          ext i; fin_cases i
          · change (2 : ℝ) + 0 / 4 = x 0; linarith
          · rfl
          · change (0 : ℝ) / 4 = x 2; linarith
        · unfold plEastDehnTwistStep
          simp only [hGuard, ↓reduceIte, hStepFnNeg1]
          change BraidClosure.mkR3
            (2 + (twist90SubBox (-1) _ (((fun p : ℝ × ℝ => (p.2, -p.1))^[_]) (w₁, w₂)).1
              (((fun p : ℝ × ℝ => (p.2, -p.1))^[_]) (w₁, w₂)).2).1 / 4) (x 1)
            ((twist90SubBox (-1) _ (((fun p : ℝ × ℝ => (p.2, -p.1))^[_]) (w₁, w₂)).1
              (((fun p : ℝ × ℝ => (p.2, -p.1))^[_]) (w₁, w₂)).2).2 / 4) = x
          rw [hw1_0, hw2_0, (hStepNeg _).1, htw0]
          ext i; fin_cases i
          · change (2 : ℝ) + 0 / 4 = x 0; linarith
          · rfl
          · change (0 : ℝ) / 4 = x 2; linarith
      · intro hr_pos
        have hw_param : (w₁, w₂) = sqPerimParam r s := (hLeftInv w₁ w₂).symm
        let u_val : ℝ := 2 * (x 1 + 1)
        let k : ℕ := min 3 (Int.floor u_val).toNat
        let t_val : ℝ := u_val - (k : ℝ)
        let delta : ℝ := max (0 : ℝ) (min (2 * r) (2 * t_val + r - 1))
        have hOutInB : ∀ s' : ℝ,
            BraidClosure.mkR3 (2 + (sqPerimParam r s').1 / 4) (x 1) ((sqPerimParam r s').2 / 4) ∈
              B_east := by
          intro s'
          have hn := hNorm r s' (le_of_lt hr_pos)
          have h1 : |(sqPerimParam r s').1| ≤ 1 :=
            le_trans (le_max_left _ _) (hn.trans_le hr_le_one)
          have h2 : |(sqPerimParam r s').2| ≤ 1 :=
            le_trans (le_max_right _ _) (hn.trans_le hr_le_one)
          rcases abs_le.mp h1 with ⟨h1a, h1b⟩
          rcases abs_le.mp h2 with ⟨h2a, h2b⟩
          refine ⟨?_, ?_, hx1a, hx1b, ?_⟩
          · change 7 / 4 ≤ 2 + (sqPerimParam r s').1 / 4; linarith
          · change 2 + (sqPerimParam r s').1 / 4 ≤ 9 / 4; linarith
          · change |(sqPerimParam r s').2 / 4| ≤ 1 / 4
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        refine ⟨?_, ?_⟩
        · have hEq1 : plEastDehnTwistStep 1 x =
              BraidClosure.mkR3 (2 + (sqPerimParam r (s + eastTheta (x 1) r)).1 / 4) (x 1)
                ((sqPerimParam r (s + eastTheta (x 1) r)).2 / 4) := by
            unfold plEastDehnTwistStep
            simp only [hGuard, ↓reduceIte, hStepFn1]
            change BraidClosure.mkR3
              (2 + (twist90SubBox 1 t_val (((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (w₁, w₂)).1
                (((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (w₁, w₂)).2).1 / 4) (x 1)
              ((twist90SubBox 1 t_val (((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (w₁, w₂)).1
                (((fun p : ℝ × ℝ => (-p.2, p.1))^[k]) (w₁, w₂)).2).2 / 4) = _
            rw [hw_param, (hStepPos k).2 r s (le_of_lt hr_pos)]
            unfold twist90SubBox
            dsimp only
            rw [hRightInv r (s + 2 * (k : ℝ) * r) hr_pos]
            dsimp only
            have hout : sqPerimParam r
                (s + 2 * (k : ℝ) * r -
                  8 * r * (Int.floor ((s + 2 * (k : ℝ) * r) / (8 * r)) : ℝ) +
                  1 * max 0 (min (2 * r) (2 * t_val + r - 1))) =
                sqPerimParam r (s + eastTheta (x 1) r) := by
              have hp := hPer r (s + eastTheta (x 1) r)
                (-Int.floor ((s + 2 * (k : ℝ) * r) / (8 * r)))
              convert hp using 2
              dsimp only [eastTheta, u_val, k, t_val]
              push_cast
              ring
            rw [hout]
          exact ⟨hEq1, hEq1 ▸ hOutInB _⟩
        · have hEqNeg1 : plEastDehnTwistStep (-1) x =
              BraidClosure.mkR3 (2 + (sqPerimParam r (s - eastTheta (x 1) r)).1 / 4) (x 1)
                ((sqPerimParam r (s - eastTheta (x 1) r)).2 / 4) := by
            unfold plEastDehnTwistStep
            simp only [hGuard, ↓reduceIte, hStepFnNeg1]
            change BraidClosure.mkR3
              (2 + (twist90SubBox (-1) t_val (((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (w₁, w₂)).1
                (((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (w₁, w₂)).2).1 / 4) (x 1)
              ((twist90SubBox (-1) t_val (((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (w₁, w₂)).1
                (((fun p : ℝ × ℝ => (p.2, -p.1))^[k]) (w₁, w₂)).2).2 / 4) = _
            rw [hw_param, (hStepNeg k).2 r s (le_of_lt hr_pos)]
            unfold twist90SubBox
            dsimp only
            rw [hRightInv r (s - 2 * (k : ℝ) * r) hr_pos]
            dsimp only
            have hout : sqPerimParam r
                (s - 2 * (k : ℝ) * r -
                  8 * r * (Int.floor ((s - 2 * (k : ℝ) * r) / (8 * r)) : ℝ) +
                  (-1) * max 0 (min (2 * r) (2 * t_val + r - 1))) =
                sqPerimParam r (s - eastTheta (x 1) r) := by
              have hp := hPer r (s - eastTheta (x 1) r)
                (-Int.floor ((s - 2 * (k : ℝ) * r) / (8 * r)))
              convert hp using 2
              dsimp only [eastTheta, u_val, k, t_val]
              push_cast
              ring
            rw [hout]
          exact ⟨hEqNeg1, hEqNeg1 ▸ hOutInB _⟩
    have hReflInv : ∀ u : R3, reflectZ (reflectZ u) = u := by
      intro u
      ext i; fin_cases i <;> simp [reflectZ]
    have hReflCoord : ∀ u : R3,
        (reflectZ u) 0 = u 0 ∧ (reflectZ u) 1 = u 1 ∧ (reflectZ u) 2 = -(u 2) :=
      fun u => ⟨rfl, rfl, rfl⟩
    have hReflEast : ∀ u : R3, reflectZ u ∈ B_east ↔ u ∈ B_east := by
      intro u
      simp only [B_east, Set.mem_ofPred_eq]
      rw [(hReflCoord u).1, (hReflCoord u).2.1, (hReflCoord u).2.2, abs_neg]
    have hOutNotEast : ∀ (sgn : ℝ) (u : R3), u ∉ B_east → plEastDehnTwistStep sgn u = u := by
      intro sgn u hnu
      unfold plEastDehnTwistStep
      exact if_neg hnu
    have hConjRefl : ∀ u : R3,
        reflectZ (plEastDehnTwistStep 1 (reflectZ u)) = plEastDehnTwistStep (-1) u := by
      intro u
      by_cases hu : u ∈ B_east
      · have hru : reflectZ u ∈ B_east := (hReflEast u).mpr hu
        obtain ⟨⟨hr0, _⟩, hZero_u, hPos_u⟩ := hEastEval u hu
        obtain ⟨_, hZero_ru, hPos_ru⟩ := hEastEval (reflectZ u) hru
        set w₁ : ℝ := 4 * (u 0 - 2)
        set w₂ : ℝ := 4 * u 2
        set r : ℝ := (sqPerimCoord w₁ w₂).1
        set s : ℝ := (sqPerimCoord w₁ w₂).2
        have hr_ru : (sqPerimCoord (4 * ((reflectZ u) 0 - 2)) (4 * (reflectZ u) 2)).1 = r := by
          rw [(hReflCoord u).1, (hReflCoord u).2.2, hCoordFst,
            show 4 * -u 2 = -w₂ by dsimp [w₂]; ring, abs_neg, ← hCoordFst]
        rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
        · rw [(hZero_ru (hr_ru.trans hr_eq0.symm)).1, (hZero_u hr_eq0.symm).2, hReflInv]
        · have hr_ru_pos : 0 < (sqPerimCoord (4 * ((reflectZ u) 0 - 2)) (4 * (reflectZ u) 2)).1 :=
            hr_ru.symm ▸ hr_pos
          rw [(hPos_ru hr_ru_pos).1.1, (hPos_u hr_pos).2.1]
          have hw_ru : (4 * ((reflectZ u) 0 - 2), 4 * (reflectZ u) 2) = sqPerimParam r (2 * r - s) := by
            rw [(hReflCoord u).1, (hReflCoord u).2.2]
            change (w₁, 4 * -u 2) = sqPerimParam r (2 * r - s)
            rw [show 4 * -u 2 = -w₂ by dsimp [w₂]; ring]
            have hli := hLeftInv w₁ w₂
            have h1 : w₁ = (sqPerimParam r s).1 := by simpa using (congr_arg Prod.fst hli).symm
            have h2 : w₂ = (sqPerimParam r s).2 := by simpa using (congr_arg Prod.snd hli).symm
            rw [h1, h2]
            exact (hSymm r s (le_of_lt hr_pos)).2.2
          have hw_ru1 : 4 * ((reflectZ u) 0 - 2) = (sqPerimParam r (2 * r - s)).1 := by
            simpa using congr_arg Prod.fst hw_ru
          have hw_ru2 : 4 * (reflectZ u) 2 = (sqPerimParam r (2 * r - s)).2 := by
            simpa using congr_arg Prod.snd hw_ru
          have hcoord_ru : sqPerimCoord (4 * ((reflectZ u) 0 - 2)) (4 * (reflectZ u) 2) =
              (r, (2 * r - s) - 8 * r * (Int.floor ((2 * r - s) / (8 * r)) : ℝ)) := by
            rw [hw_ru1, hw_ru2]
            exact hRightInv r (2 * r - s) hr_pos
          have hr_ru' : (sqPerimCoord (4 * ((reflectZ u) 0 - 2)) (4 * (reflectZ u) 2)).1 = r := by
            simpa using congr_arg Prod.fst hcoord_ru
          have hs_ru' : (sqPerimCoord (4 * ((reflectZ u) 0 - 2)) (4 * (reflectZ u) 2)).2 =
              (2 * r - s) - 8 * r * (Int.floor ((2 * r - s) / (8 * r)) : ℝ) := by
            simpa using congr_arg Prod.snd hcoord_ru
          rw [hr_ru', hs_ru', (hReflCoord u).2.1]
          have hper_ru : sqPerimParam r
              ((2 * r - s) - 8 * r * (Int.floor ((2 * r - s) / (8 * r)) : ℝ) + eastTheta (u 1) r) =
              sqPerimParam r ((2 * r - s) + eastTheta (u 1) r) := by
            have hp := hPer r ((2 * r - s) + eastTheta (u 1) r)
              (-Int.floor ((2 * r - s) / (8 * r)))
            convert hp using 2
            push_cast
            ring
          rw [hper_ru]
          have hrefl_out := (hSymm r ((2 * r - s) + eastTheta (u 1) r) (le_of_lt hr_pos)).2.2
          rw [show 2 * r - (2 * r - s + eastTheta (u 1) r) = s - eastTheta (u 1) r by ring] at hrefl_out
          have hout1 := congr_arg Prod.fst hrefl_out
          have hout2 := congr_arg Prod.snd hrefl_out
          dsimp only at hout1 hout2
          ext i; fin_cases i
          · change 2 + (sqPerimParam r (2 * r - s + eastTheta (u 1) r)).1 / 4 =
              2 + (sqPerimParam r (s - eastTheta (u 1) r)).1 / 4
            rw [hout1]
          · rfl
          · change -((sqPerimParam r (2 * r - s + eastTheta (u 1) r)).2 / 4) =
              (sqPerimParam r (s - eastTheta (u 1) r)).2 / 4
            linarith [hout2]
      · have hnru : reflectZ u ∉ B_east := mt (hReflEast u).mp hu
        rw [hOutNotEast 1 (reflectZ u) hnru, hReflInv, hOutNotEast (-1) u hu]
    have hInvNegPos : ∀ u : R3, plEastDehnTwistStep (-1) (plEastDehnTwistStep 1 u) = u := by
      intro u
      by_cases hu : u ∈ B_east
      · obtain ⟨⟨hr0, _⟩, hZero_u, hPos_u⟩ := hEastEval u hu
        set w₁ : ℝ := 4 * (u 0 - 2)
        set w₂ : ℝ := 4 * u 2
        set r : ℝ := (sqPerimCoord w₁ w₂).1
        set s : ℝ := (sqPerimCoord w₁ w₂).2
        rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
        · rw [(hZero_u hr_eq0.symm).1, (hZero_u hr_eq0.symm).2]
        · obtain ⟨hy_eq, hy_east⟩ := (hPos_u hr_pos).1
          set y : R3 := plEastDehnTwistStep 1 u
          obtain ⟨_, _, hPos_y⟩ := hEastEval y hy_east
          have hy_coords : 4 * (y 0 - 2) = (sqPerimParam r (s + eastTheta (u 1) r)).1 ∧
              y 1 = u 1 ∧ 4 * y 2 = (sqPerimParam r (s + eastTheta (u 1) r)).2 := by
            rw [hy_eq]
            refine ⟨?_, rfl, ?_⟩
            · change 4 * ((2 + (sqPerimParam r (s + eastTheta (u 1) r)).1 / 4) - 2) = _; ring
            · change 4 * ((sqPerimParam r (s + eastTheta (u 1) r)).2 / 4) = _; ring
          have hy_sc : sqPerimCoord (4 * (y 0 - 2)) (4 * y 2) =
              (r, (s + eastTheta (u 1) r) -
                8 * r * (Int.floor ((s + eastTheta (u 1) r) / (8 * r)) : ℝ)) := by
            rw [hy_coords.1, hy_coords.2.2]
            exact hRightInv r (s + eastTheta (u 1) r) hr_pos
          have hr_y : (sqPerimCoord (4 * (y 0 - 2)) (4 * y 2)).1 = r := by
            simpa using congr_arg Prod.fst hy_sc
          have hs_y : (sqPerimCoord (4 * (y 0 - 2)) (4 * y 2)).2 =
              (s + eastTheta (u 1) r) -
                8 * r * (Int.floor ((s + eastTheta (u 1) r) / (8 * r)) : ℝ) := by
            simpa using congr_arg Prod.snd hy_sc
          rw [(hPos_y (hr_y.symm ▸ hr_pos)).2.1, hr_y, hs_y, hy_coords.2.1]
          have hout : sqPerimParam r
              (s + eastTheta (u 1) r -
                8 * r * (Int.floor ((s + eastTheta (u 1) r) / (8 * r)) : ℝ) -
                eastTheta (u 1) r) = (w₁, w₂) := by
            have hp := hPer r s (-Int.floor ((s + eastTheta (u 1) r) / (8 * r)))
            have harg : s + ((-Int.floor ((s + eastTheta (u 1) r) / (8 * r)) : ℤ) : ℝ) * (8 * r) =
                s + eastTheta (u 1) r -
                  8 * r * (Int.floor ((s + eastTheta (u 1) r) / (8 * r)) : ℝ) -
                  eastTheta (u 1) r := by push_cast; ring
            rw [← harg, hp]
            exact hLeftInv w₁ w₂
          rw [hout]
          ext i; fin_cases i
          · change 2 + w₁ / 4 = u 0; dsimp [w₁]; ring
          · rfl
          · change w₂ / 4 = u 2; dsimp [w₂]; ring
      · rw [hOutNotEast 1 u hu, hOutNotEast (-1) u hu]
    have hInvPosNeg : ∀ u : R3, plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) u) = u := by
      intro u
      calc plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) u)
          = reflectZ (reflectZ (plEastDehnTwistStep 1 (reflectZ (plEastDehnTwistStep 1 (reflectZ u))))) := by
              rw [← hConjRefl u, hReflInv]
        _ = reflectZ (plEastDehnTwistStep (-1) (plEastDehnTwistStep 1 (reflectZ u))) := by
              rw [hConjRefl (plEastDehnTwistStep 1 (reflectZ u))]
        _ = reflectZ (reflectZ u) := by rw [hInvNegPos]
        _ = u := hReflInv u
    have hDistEast : ∀ z ∈ B_east,
        plTorusDist z = (1 / 4) * max (|4 * (z 0 - 2)|) (|4 * z 2|) := by
      rintro z ⟨hz0a, _, hz1a, hz1b, _⟩
      unfold plTorusDist
      have hz0_abs : |z 0| = z 0 := abs_of_nonneg (by linarith)
      have hz1_abs : |z 1| ≤ 1 := abs_le.mpr ⟨hz1a, hz1b⟩
      have hmax01 : max (|z 0|) (|z 1|) = z 0 := by
        rw [hz0_abs]
        exact max_eq_left (by linarith)
      rw [hmax01, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h1 : (1 / 4 : ℝ) * |4 * (z 0 - 2)| = |z 0 - 2| := by
        rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        ring
      have h2 : (1 / 4 : ℝ) * |4 * z 2| = |z 2| := by
        rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        ring
      rw [h1, h2]
    have hDistPos : ∀ u : R3, plTorusDist (plEastDehnTwistStep 1 u) = plTorusDist u := by
      intro u
      by_cases hu : u ∈ B_east
      · obtain ⟨⟨hr0, _⟩, hZero_u, hPos_u⟩ := hEastEval u hu
        set r : ℝ := (sqPerimCoord (4 * (u 0 - 2)) (4 * u 2)).1
        set s : ℝ := (sqPerimCoord (4 * (u 0 - 2)) (4 * u 2)).2
        rcases eq_or_lt_of_le hr0 with hr_eq0 | hr_pos
        · rw [(hZero_u hr_eq0.symm).1]
        · obtain ⟨hy_eq, hy_east⟩ := (hPos_u hr_pos).1
          rw [hDistEast (plEastDehnTwistStep 1 u) hy_east, hDistEast u hu]
          have hy_c1 : 4 * ((plEastDehnTwistStep 1 u) 0 - 2) =
              (sqPerimParam r (s + eastTheta (u 1) r)).1 := by
            rw [hy_eq]
            change 4 * ((2 + (sqPerimParam r (s + eastTheta (u 1) r)).1 / 4) - 2) = _
            ring
          have hy_c2 : 4 * (plEastDehnTwistStep 1 u) 2 =
              (sqPerimParam r (s + eastTheta (u 1) r)).2 := by
            rw [hy_eq]
            change 4 * ((sqPerimParam r (s + eastTheta (u 1) r)).2 / 4) = _
            ring
          rw [hy_c1, hy_c2, hNorm r _ (le_of_lt hr_pos), ← hCoordFst]
      · rw [hOutNotEast 1 u hu]
    exact ⟨hPer, hNorm, hRightInv, hSymm, hSideE, hSideN, hSideW, hSideS,
      hCont_sq_and_mk.1, hCont_sq_and_mk.2,
      fun x hx hr => ((hEastEval x hx).2.2 hr).1.1,
      hConjRefl, hInvNegPos, hInvPosNeg, hDistPos⟩
  obtain ⟨hPer, hNorm, hRightInv, hSymm, hSideE, hSideN, hSideW, hSideS,
    hCont_sq, hSq_mk, hEastPos1, hConjRefl, hInvNegPos, hInvPosNeg, hDistPos⟩ := hS1S2
  
  let π₁ : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_π₁ : Continuous π₁ := AddCircle.continuous_mk' (1 : ℝ)
  have hπ₁_int : ∀ (a : ℝ) (k : ℤ), π₁ (a + (k : ℝ)) = π₁ a := by
    intro a k
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
    simp only [zsmul_eq_mul, Int.cast_neg]
    ring
  have hπ₁_add1 : ∀ a : ℝ, π₁ (a + 1) = π₁ a := fun a => by simpa using hπ₁_int a 1
  let p_fn : ℝ × ℝ → ℝ × ℝ := fun ξ => sqCircleMap (π₁ ξ.1)
  let q_fn : ℝ × ℝ → ℝ × ℝ := fun ξ => sqCircleMap (π₁ ξ.2)
  let u₀_fn : ℝ × ℝ → ℝ := fun ξ => 2 + (q_fn ξ).1 / 4
  let u₁_fn : ℝ × ℝ → ℝ := fun ξ => u₀_fn ξ * (p_fn ξ).2
  let Δ_fn : ℝ × ℝ → ℝ := fun ξ => max (0 : ℝ) (min 1 ((u₁_fn ξ + 1) / 2))
  let q'_fn : ℝ × ℝ → ℝ × ℝ := fun ξ => sqCircleMap (π₁ (ξ.2 + Δ_fn ξ))
  let u'₀_fn : ℝ × ℝ → ℝ := fun ξ => 2 + (q'_fn ξ).1 / 4
  have hp_norm : ∀ ξ : ℝ × ℝ, max (|(p_fn ξ).1|) (|(p_fn ξ).2|) = 1 := by
    intro ξ; dsimp only [p_fn]; rw [hSq_mk]; exact hNorm 1 _ zero_le_one
  have hq_norm : ∀ ξ : ℝ × ℝ, max (|(q_fn ξ).1|) (|(q_fn ξ).2|) = 1 := by
    intro ξ; dsimp only [q_fn]; rw [hSq_mk]; exact hNorm 1 _ zero_le_one
  have hq'_norm : ∀ ξ : ℝ × ℝ, max (|(q'_fn ξ).1|) (|(q'_fn ξ).2|) = 1 := by
    intro ξ; dsimp only [q'_fn]; rw [hSq_mk]; exact hNorm 1 _ zero_le_one
  have hu₀_bounds : ∀ ξ : ℝ × ℝ, 7 / 4 ≤ u₀_fn ξ ∧ u₀_fn ξ ≤ 9 / 4 := by
    intro ξ
    have h1 : |(q_fn ξ).1| ≤ 1 := (le_max_left _ _).trans_eq (hq_norm ξ)
    rcases abs_le.mp h1 with ⟨ha, hb⟩
    dsimp only [u₀_fn]
    exact ⟨by linarith, by linarith⟩
  have hu'₀_bounds : ∀ ξ : ℝ × ℝ, 7 / 4 ≤ u'₀_fn ξ ∧ u'₀_fn ξ ≤ 9 / 4 := by
    intro ξ
    have h1 : |(q'_fn ξ).1| ≤ 1 := (le_max_left _ _).trans_eq (hq'_norm ξ)
    rcases abs_le.mp h1 with ⟨ha, hb⟩
    dsimp only [u'₀_fn]
    exact ⟨by linarith, by linarith⟩
  have hu₀_ne : ∀ ξ : ℝ × ℝ, u₀_fn ξ ≠ 0 := fun ξ => by linarith [(hu₀_bounds ξ).1]
  have hu'₀_ne : ∀ ξ : ℝ × ℝ, u'₀_fn ξ ≠ 0 := fun ξ => by linarith [(hu'₀_bounds ξ).1]
  let C_E : Set (ℝ × ℝ) := {ξ | |(p_fn ξ).2| ≤ (p_fn ξ).1}
  let C_N : Set (ℝ × ℝ) := {ξ | |(p_fn ξ).1| ≤ (p_fn ξ).2}
  let C_W : Set (ℝ × ℝ) := {ξ | |(p_fn ξ).2| ≤ -(p_fn ξ).1}
  let C_S : Set (ℝ × ℝ) := {ξ | |(p_fn ξ).1| ≤ -(p_fn ξ).2}
  have hPinE : ∀ ξ ∈ C_E, (p_fn ξ).1 = 1 := by
    intro ξ hξ
    have hle : |(p_fn ξ).2| ≤ (p_fn ξ).1 := hξ
    have h0 : 0 ≤ (p_fn ξ).1 := le_trans (abs_nonneg _) hle
    have hm := hp_norm ξ
    rw [abs_of_nonneg h0, max_eq_left hle] at hm
    exact hm
  have hPinN : ∀ ξ ∈ C_N, (p_fn ξ).2 = 1 := by
    intro ξ hξ
    have hle : |(p_fn ξ).1| ≤ (p_fn ξ).2 := hξ
    have h0 : 0 ≤ (p_fn ξ).2 := le_trans (abs_nonneg _) hle
    have hm := hp_norm ξ
    rw [abs_of_nonneg h0, max_eq_right hle] at hm
    exact hm
  have hPinW : ∀ ξ ∈ C_W, (p_fn ξ).1 = -1 := by
    intro ξ hξ
    have hle : |(p_fn ξ).2| ≤ -(p_fn ξ).1 := hξ
    have h0 : (p_fn ξ).1 ≤ 0 := by linarith [abs_nonneg (p_fn ξ).2]
    have hm := hp_norm ξ
    rw [abs_of_nonpos h0, max_eq_left hle] at hm
    linarith
  have hPinS : ∀ ξ ∈ C_S, (p_fn ξ).2 = -1 := by
    intro ξ hξ
    have hle : |(p_fn ξ).1| ≤ -(p_fn ξ).2 := hξ
    have h0 : (p_fn ξ).2 ≤ 0 := by linarith [abs_nonneg (p_fn ξ).1]
    have hm := hp_norm ξ
    rw [abs_of_nonpos h0, max_eq_right hle] at hm
    linarith
  let φ_E : ℝ × ℝ → ℝ × ℝ := fun ξ =>
    ((u₁_fn ξ / u'₀_fn ξ - (p_fn ξ).2) / 8, Δ_fn ξ - ((p_fn ξ).2 + 1) / 8)
  let φ_N : ℝ × ℝ → ℝ × ℝ := fun ξ => (0, (5 + (p_fn ξ).1) / 8)
  let φ_W : ℝ × ℝ → ℝ × ℝ := fun ξ => (0, (3 + (p_fn ξ).2) / 8)
  let φ_S : ℝ × ℝ → ℝ × ℝ := fun ξ => (0, (1 - (p_fn ξ).1) / 8)
  let φ : ℝ × ℝ → ℝ × ℝ := fun ξ =>
    if ξ ∈ C_E then φ_E ξ
    else if ξ ∈ C_N then φ_N ξ
    else if ξ ∈ C_W then φ_W ξ
    else φ_S ξ
  let D_tilde_1 : ℝ × ℝ → ℝ × ℝ := fun ξ =>
    (ξ.1 + (φ ξ).1, ξ.1 + ξ.2 + (φ ξ).2)
  have hEqOn_E : Set.EqOn φ φ_E C_E := fun ξ hE => if_pos hE
  have hEqOn_N : Set.EqOn φ φ_N C_N := by
    intro ξ hN
    have hp2 : (p_fn ξ).2 = 1 := hPinN ξ hN
    by_cases hE : ξ ∈ C_E
    · have hp1 : (p_fn ξ).1 = 1 := hPinE ξ hE
      dsimp only [φ]
      rw [if_pos hE]
      have hu1_eq : u₁_fn ξ = u₀_fn ξ := by dsimp only [u₁_fn]; rw [hp2, mul_one]
      have hΔ1 : Δ_fn ξ = 1 := by
        dsimp only [Δ_fn]
        rw [hu1_eq, min_eq_left (by linarith [(hu₀_bounds ξ).1]), max_eq_right zero_le_one]
      have hq'_eq : q'_fn ξ = q_fn ξ := by
        dsimp only [q'_fn, q_fn]
        rw [hΔ1, hπ₁_add1]
      have hu'₀_eq : u'₀_fn ξ = u₀_fn ξ := by dsimp only [u'₀_fn, u₀_fn]; rw [hq'_eq]
      dsimp only [φ_E, φ_N]
      rw [hu1_eq, hu'₀_eq, div_self (hu₀_ne ξ), hp1, hp2, hΔ1]
      norm_num
    · dsimp only [φ]
      rw [if_neg hE, if_pos hN]
  have hEqOn_W : Set.EqOn φ φ_W C_W := by
    intro ξ hW
    have hp1 : (p_fn ξ).1 = -1 := hPinW ξ hW
    have hnE : ξ ∉ C_E := fun hE => by linarith [hPinE ξ hE]
    by_cases hN : ξ ∈ C_N
    · have hp2 : (p_fn ξ).2 = 1 := hPinN ξ hN
      dsimp only [φ, φ_N, φ_W]
      rw [if_neg hnE, if_pos hN, hp1, hp2]
      norm_num
    · dsimp only [φ]
      rw [if_neg hnE, if_neg hN, if_pos hW]
  have hEqOn_S : Set.EqOn φ φ_S C_S := by
    intro ξ hS
    have hp2 : (p_fn ξ).2 = -1 := hPinS ξ hS
    have hnN : ξ ∉ C_N := fun hN => by linarith [hPinN ξ hN]
    by_cases hE : ξ ∈ C_E
    · have hp1 : (p_fn ξ).1 = 1 := hPinE ξ hE
      dsimp only [φ]
      rw [if_pos hE]
      have hu1_eq : u₁_fn ξ = -u₀_fn ξ := by dsimp only [u₁_fn]; rw [hp2]; ring
      have hΔ0 : Δ_fn ξ = 0 := by
        dsimp only [Δ_fn]
        rw [hu1_eq, min_eq_right (by linarith [(hu₀_bounds ξ).1]),
          max_eq_left (by linarith [(hu₀_bounds ξ).1])]
      have hq'_eq : q'_fn ξ = q_fn ξ := by
        dsimp only [q'_fn, q_fn]
        rw [hΔ0, add_zero]
      have hu'₀_eq : u'₀_fn ξ = u₀_fn ξ := by dsimp only [u'₀_fn, u₀_fn]; rw [hq'_eq]
      dsimp only [φ_E, φ_S]
      rw [hu1_eq, hu'₀_eq, neg_div, div_self (hu₀_ne ξ), hp1, hp2, hΔ0]
      norm_num
    · by_cases hW : ξ ∈ C_W
      · have hp1 : (p_fn ξ).1 = -1 := hPinW ξ hW
        dsimp only [φ, φ_W, φ_S]
        rw [if_neg hE, if_neg hnN, if_pos hW, hp1, hp2]
        norm_num
      · dsimp only [φ]
        rw [if_neg hE, if_neg hnN, if_neg hW]
  have hCont_p : Continuous p_fn := hCont_sq.comp (hCont_π₁.comp continuous_fst)
  have hCont_q : Continuous q_fn := hCont_sq.comp (hCont_π₁.comp continuous_snd)
  have hCont_p1 : Continuous (fun ξ : ℝ × ℝ => (p_fn ξ).1) := continuous_fst.comp hCont_p
  have hCont_p2 : Continuous (fun ξ : ℝ × ℝ => (p_fn ξ).2) := continuous_snd.comp hCont_p
  have hCont_u₀ : Continuous u₀_fn :=
    continuous_const.add ((continuous_fst.comp hCont_q).div_const 4)
  have hCont_u₁ : Continuous u₁_fn := hCont_u₀.mul hCont_p2
  have hCont_Δ : Continuous Δ_fn :=
    continuous_const.max (continuous_const.min ((hCont_u₁.add continuous_const).div_const 2))
  have hCont_q' : Continuous q'_fn :=
    hCont_sq.comp (hCont_π₁.comp (continuous_snd.add hCont_Δ))
  have hCont_u'₀ : Continuous u'₀_fn :=
    continuous_const.add ((continuous_fst.comp hCont_q').div_const 4)
  have hCont_φE : Continuous φ_E :=
    (((hCont_u₁.div hCont_u'₀ hu'₀_ne).sub hCont_p2).div_const 8).prodMk
      (hCont_Δ.sub ((hCont_p2.add continuous_const).div_const 8))
  have hCont_φN : Continuous φ_N :=
    continuous_const.prodMk ((continuous_const.add hCont_p1).div_const 8)
  have hCont_φW : Continuous φ_W :=
    continuous_const.prodMk ((continuous_const.add hCont_p2).div_const 8)
  have hCont_φS : Continuous φ_S :=
    continuous_const.prodMk ((continuous_const.sub hCont_p1).div_const 8)
  have hClosed_CE : IsClosed C_E := isClosed_le hCont_p2.abs hCont_p1
  have hClosed_CN : IsClosed C_N := isClosed_le hCont_p1.abs hCont_p2
  have hClosed_CW : IsClosed C_W := isClosed_le hCont_p2.abs hCont_p1.neg
  have hClosed_CS : IsClosed C_S := isClosed_le hCont_p1.abs hCont_p2.neg
  have hCover_C : ((C_E ∪ C_N) ∪ C_W) ∪ C_S = Set.univ := by
    ext ξ
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases le_total (|(p_fn ξ).2|) (|(p_fn ξ).1|) with h21 | h12
    · rcases le_total 0 ((p_fn ξ).1) with hpos | hneg
      · left; left; left; change |(p_fn ξ).2| ≤ (p_fn ξ).1
        rwa [abs_of_nonneg hpos] at h21
      · left; right; change |(p_fn ξ).2| ≤ -(p_fn ξ).1
        rwa [abs_of_nonpos hneg] at h21
    · rcases le_total 0 ((p_fn ξ).2) with hpos | hneg
      · left; left; right; change |(p_fn ξ).1| ≤ (p_fn ξ).2
        rwa [abs_of_nonneg hpos] at h12
      · right; change |(p_fn ξ).1| ≤ -(p_fn ξ).2
        rwa [abs_of_nonpos hneg] at h12
  have hCont_φ : Continuous φ := by
    rw [← continuousOn_univ, ← hCover_C]
    exact (((hCont_φE.continuousOn.congr hEqOn_E).union_of_isClosed
      (hCont_φN.continuousOn.congr hEqOn_N) hClosed_CE hClosed_CN).union_of_isClosed
      (hCont_φW.continuousOn.congr hEqOn_W) (hClosed_CE.union hClosed_CN) hClosed_CW).union_of_isClosed
      (hCont_φS.continuousOn.congr hEqOn_S)
      ((hClosed_CE.union hClosed_CN).union hClosed_CW) hClosed_CS
  have hCont_D1 : Continuous D_tilde_1 :=
    (continuous_fst.add (continuous_fst.comp hCont_φ)).prodMk
      ((continuous_fst.add continuous_snd).add (continuous_snd.comp hCont_φ))
  have hφ_per : ∀ (k₁ k₂ : ℤ) (x y : ℝ), φ (x + (k₁ : ℝ), y + (k₂ : ℝ)) = φ (x, y) := by
    intro k₁ k₂ x y
    have hp_eq : p_fn (x + (k₁ : ℝ), y + (k₂ : ℝ)) = p_fn (x, y) := by
      dsimp only [p_fn]; rw [hπ₁_int x k₁]
    have hq_eq : q_fn (x + (k₁ : ℝ), y + (k₂ : ℝ)) = q_fn (x, y) := by
      dsimp only [q_fn]; rw [hπ₁_int y k₂]
    have hu₀_eq : u₀_fn (x + (k₁ : ℝ), y + (k₂ : ℝ)) = u₀_fn (x, y) := by
      dsimp only [u₀_fn]; rw [hq_eq]
    have hu₁_eq : u₁_fn (x + (k₁ : ℝ), y + (k₂ : ℝ)) = u₁_fn (x, y) := by
      dsimp only [u₁_fn]; rw [hu₀_eq, hp_eq]
    have hΔ_eq : Δ_fn (x + (k₁ : ℝ), y + (k₂ : ℝ)) = Δ_fn (x, y) := by
      dsimp only [Δ_fn]; rw [hu₁_eq]
    have hq'_eq : q'_fn (x + (k₁ : ℝ), y + (k₂ : ℝ)) = q'_fn (x, y) := by
      dsimp only [q'_fn]
      rw [hΔ_eq, show y + (k₂ : ℝ) + Δ_fn (x, y) = (y + Δ_fn (x, y)) + (k₂ : ℝ) by ring,
        hπ₁_int (y + Δ_fn (x, y)) k₂]
    have hu'₀_eq : u'₀_fn (x + (k₁ : ℝ), y + (k₂ : ℝ)) = u'₀_fn (x, y) := by
      dsimp only [u'₀_fn]; rw [hq'_eq]
    have hCE_iff : (x + (k₁ : ℝ), y + (k₂ : ℝ)) ∈ C_E ↔ (x, y) ∈ C_E := by
      simp only [C_E, Set.mem_ofPred_eq, hp_eq]
    have hCN_iff : (x + (k₁ : ℝ), y + (k₂ : ℝ)) ∈ C_N ↔ (x, y) ∈ C_N := by
      simp only [C_N, Set.mem_ofPred_eq, hp_eq]
    have hCW_iff : (x + (k₁ : ℝ), y + (k₂ : ℝ)) ∈ C_W ↔ (x, y) ∈ C_W := by
      simp only [C_W, Set.mem_ofPred_eq, hp_eq]
    dsimp only [φ, φ_E, φ_N, φ_W, φ_S]
    simp only [hCE_iff, hCN_iff, hCW_iff, hp_eq, hu₁_eq, hu'₀_eq, hΔ_eq]
  have hShift_D1_int : ∀ (k₁ k₂ : ℤ) (x y : ℝ),
      D_tilde_1 (x + (k₁ : ℝ), y + (k₂ : ℝ)) =
        ((D_tilde_1 (x, y)).1 + (k₁ : ℝ),
         (D_tilde_1 (x, y)).2 + (k₁ : ℝ) + (k₂ : ℝ)) := by
    intro k₁ k₂ x y
    dsimp only [D_tilde_1]
    rw [hφ_per k₁ k₂ x y]
    ext <;> dsimp <;> ring
  have hShift_D1x : ∀ x y : ℝ,
      D_tilde_1 (x + 1, y) = ((D_tilde_1 (x, y)).1 + 1, (D_tilde_1 (x, y)).2 + 1) := by
    intro x y
    simpa using hShift_D1_int 1 0 x y
  have hShift_D1y : ∀ x y : ℝ,
      D_tilde_1 (x, y + 1) = ((D_tilde_1 (x, y)).1, (D_tilde_1 (x, y)).2 + 1) := by
    intro x y
    simpa using hShift_D1_int 0 1 x y
  have hLift_D1_Ico : ∀ x y : ℝ, 0 ≤ x → x < 1 →
      modelTorusParam (1 / 4) (π₁ (D_tilde_1 (x, y)).1, π₁ (D_tilde_1 (x, y)).2) =
        plEastDehnTwistStep 1 (modelTorusParam (1 / 4) (π₁ x, π₁ y)) := by
    intro x y hx0 hx1
    let u : R3 := modelTorusParam (1 / 4) (π₁ x, π₁ y)
    have hu_coords : u 0 = u₀_fn (x, y) * (p_fn (x, y)).1 ∧
        u 1 = u₁_fn (x, y) ∧ u 2 = (q_fn (x, y)).2 / 4 := by
      refine ⟨?_, ?_, ?_⟩
      · change (2 + (1 / 4) * (q_fn (x, y)).1) * (p_fn (x, y)).1 = u₀_fn (x, y) * (p_fn (x, y)).1
        dsimp only [u₀_fn]; ring
      · change (2 + (1 / 4) * (q_fn (x, y)).1) * (p_fn (x, y)).2 = u₀_fn (x, y) * (p_fn (x, y)).2
        dsimp only [u₀_fn]; ring
      · change (1 / 4 : ℝ) * (q_fn (x, y)).2 = (q_fn (x, y)).2 / 4; ring
    have hOutNotEast : ¬(7 / 4 ≤ u 0 ∧ u 0 ≤ 9 / 4 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ |u 2| ≤ 1 / 4) →
        plEastDehnTwistStep 1 u = u := fun hneg => by
      unfold plEastDehnTwistStep; exact if_neg hneg
    rcases le_total x (1 / 4) with hxE | hxNWS
    · 
      have hp_eq : p_fn (x, y) = (1, -1 + 8 * x) := by
        dsimp only [p_fn]
        rw [hSq_mk x]
        exact hSideE (8 * x) ⟨by linarith, by linarith⟩
      have hmemE : (x, y) ∈ C_E := by
        change |(p_fn (x, y)).2| ≤ (p_fn (x, y)).1
        rw [hp_eq]; dsimp
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hD1_E : D_tilde_1 (x, y) = ((1 + u₁_fn (x, y) / u'₀_fn (x, y)) / 8, y + Δ_fn (x, y)) := by
        dsimp only [D_tilde_1]
        rw [hEqOn_E hmemE]
        dsimp only [φ_E]
        rw [hp_eq]
        ext <;> dsimp <;> ring
      rw [hD1_E]
      dsimp only
      set u₁ : ℝ := u₁_fn (x, y)
      have hu1_def : u₁ = u₀_fn (x, y) * (-1 + 8 * x) := by
        dsimp only [u₁, u₁_fn]; rw [hp_eq]
      by_cases hlt_neg1 : u₁ < -1
      · have hΔ0 : Δ_fn (x, y) = 0 := by
          dsimp only [Δ_fn]
          change max 0 (min 1 ((u₁ + 1) / 2)) = 0
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        have hq'_eq : q'_fn (x, y) = q_fn (x, y) := by
          dsimp only [q'_fn, q_fn]; rw [hΔ0, add_zero]
        have hu'₀_eq : u'₀_fn (x, y) = u₀_fn (x, y) := by
          dsimp only [u'₀_fn, u₀_fn]; rw [hq'_eq]
        have hx'_eq : (1 + u₁ / u'₀_fn (x, y)) / 8 = x := by
          rw [hu'₀_eq, hu1_def, mul_div_cancel_left₀ _ (hu₀_ne (x, y))]
          ring
        rw [hx'_eq, hΔ0, add_zero]
        have hnot : ¬(7 / 4 ≤ u 0 ∧ u 0 ≤ 9 / 4 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ |u 2| ≤ 1 / 4) := by
          rintro ⟨_, _, h1a, _, _⟩
          linarith [hu_coords.2.1]
        exact (hOutNotEast hnot).symm
      · by_cases hgt_pos1 : 1 < u₁
        · have hΔ1 : Δ_fn (x, y) = 1 := by
            dsimp only [Δ_fn]
            change max 0 (min 1 ((u₁ + 1) / 2)) = 1
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          have hq'_eq : q'_fn (x, y) = q_fn (x, y) := by
            dsimp only [q'_fn, q_fn]; rw [hΔ1, hπ₁_add1]
          have hu'₀_eq : u'₀_fn (x, y) = u₀_fn (x, y) := by
            dsimp only [u'₀_fn, u₀_fn]; rw [hq'_eq]
          have hx'_eq : (1 + u₁ / u'₀_fn (x, y)) / 8 = x := by
            rw [hu'₀_eq, hu1_def, mul_div_cancel_left₀ _ (hu₀_ne (x, y))]
            ring
          rw [hx'_eq, hΔ1, hπ₁_add1]
          have hnot : ¬(7 / 4 ≤ u 0 ∧ u 0 ≤ 9 / 4 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ |u 2| ≤ 1 / 4) := by
            rintro ⟨_, _, _, h1b, _⟩
            linarith [hu_coords.2.1]
          exact (hOutNotEast hnot).symm
        · 
          have hu1_lo : -1 ≤ u₁ := not_lt.mp hlt_neg1
          have hu1_hi : u₁ ≤ 1 := not_lt.mp hgt_pos1
          have hΔ_mid : Δ_fn (x, y) = (u₁ + 1) / 2 := by
            dsimp only [Δ_fn]
            change max 0 (min 1 ((u₁ + 1) / 2)) = (u₁ + 1) / 2
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          have hu'₀_pos : 0 < u'₀_fn (x, y) := by linarith [(hu'₀_bounds (x, y)).1]
          have hdiv_lo : -1 ≤ u₁ / u'₀_fn (x, y) := by
            rw [le_div_iff₀ hu'₀_pos]
            linarith [(hu'₀_bounds (x, y)).1]
          have hdiv_hi : u₁ / u'₀_fn (x, y) ≤ 1 := by
            rw [div_le_iff₀ hu'₀_pos]
            linarith [(hu'₀_bounds (x, y)).1]
          have hp'_eq : sqCircleMap (π₁ ((1 + u₁ / u'₀_fn (x, y)) / 8)) =
              (1, u₁ / u'₀_fn (x, y)) := by
            rw [hSq_mk, show 8 * ((1 + u₁ / u'₀_fn (x, y)) / 8) = 1 + u₁ / u'₀_fn (x, y) by ring,
              hSideE (1 + u₁ / u'₀_fn (x, y)) ⟨by linarith, by linarith⟩]
            ext <;> dsimp; ring
          have hq'_val : sqCircleMap (π₁ (y + Δ_fn (x, y))) =
              sqPerimParam 1 (8 * y + 4 * (u₁ + 1)) := by
            rw [hΔ_mid, hSq_mk]
            congr 1
            ring
          have hq'_def : sqCircleMap (π₁ (y + Δ_fn (x, y))) = q'_fn (x, y) := rfl
          have hu_in_east : 7 / 4 ≤ u 0 ∧ u 0 ≤ 9 / 4 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ |u 2| ≤ 1 / 4 := by
            have hq2_abs : |(q_fn (x, y)).2| ≤ 1 := (le_max_right _ _).trans_eq (hq_norm (x, y))
            rcases abs_le.mp hq2_abs with ⟨hq2a, hq2b⟩
            rw [hu_coords.1, hp_eq, mul_one, hu_coords.2.1, hu_coords.2.2]
            exact ⟨(hu₀_bounds (x, y)).1, (hu₀_bounds (x, y)).2, hu1_lo, hu1_hi,
              abs_le.mpr ⟨by linarith, by linarith⟩⟩
          have hw_u : 4 * (u 0 - 2) = (sqPerimParam 1 (8 * y)).1 ∧
              4 * u 2 = (sqPerimParam 1 (8 * y)).2 := by
            have hq_val : q_fn (x, y) = sqPerimParam 1 (8 * y) := hSq_mk y
            rw [hu_coords.1, hp_eq, mul_one, hu_coords.2.2]
            dsimp only [u₀_fn]
            rw [hq_val]
            exact ⟨by ring, by ring⟩
          have hsc_u : sqPerimCoord (4 * (u 0 - 2)) (4 * u 2) =
              (1, 8 * y - 8 * 1 * (Int.floor ((8 * y) / (8 * 1)) : ℝ)) := by
            rw [hw_u.1, hw_u.2]
            exact hRightInv 1 (8 * y) one_pos
          have hr_u : (sqPerimCoord (4 * (u 0 - 2)) (4 * u 2)).1 = 1 :=
            congr_arg Prod.fst hsc_u
          have hs_u : (sqPerimCoord (4 * (u 0 - 2)) (4 * u 2)).2 =
              8 * y - 8 * 1 * (Int.floor ((8 * y) / (8 * 1)) : ℝ) :=
            congr_arg Prod.snd hsc_u
          have hRHS := hEastPos1 u hu_in_east (hr_u.symm ▸ one_pos)
          dsimp only at hRHS
          rw [hr_u, hs_u, hu_coords.2.1] at hRHS
          let u_tilde : ℝ := 2 * (u₁ + 1)
          let k_u : ℕ := min 3 (Int.floor u_tilde).toNat
          let t_u : ℝ := u_tilde - (k_u : ℝ)
          have ht_bounds : 0 ≤ t_u ∧ t_u ≤ 1 := by
            have hf0 : 0 ≤ Int.floor u_tilde :=
              Int.floor_nonneg.mpr (by dsimp [u_tilde]; linarith)
            rcases lt_or_eq_of_le (show u_tilde ≤ 4 by dsimp [u_tilde]; linarith) with hlt4 | heq4
            · have hf_lt4 : Int.floor u_tilde < 4 := by
                by_contra hge
                have h4le : (4 : ℝ) ≤ (Int.floor u_tilde : ℝ) := by exact_mod_cast not_lt.mp hge
                linarith [Int.floor_le u_tilde]
              have hk_toNat : ((Int.floor u_tilde).toNat : ℤ) = Int.floor u_tilde :=
                Int.toNat_of_nonneg hf0
              have hk_le3 : (Int.floor u_tilde).toNat ≤ 3 := by omega
              have hk_eq : k_u = (Int.floor u_tilde).toNat := Nat.min_eq_right hk_le3
              have hk_real : (k_u : ℝ) = (Int.floor u_tilde : ℝ) := by
                rw [hk_eq]; exact_mod_cast hk_toNat
              dsimp only [t_u]
              rw [hk_real]
              exact ⟨by linarith [Int.floor_le u_tilde],
                by linarith [Int.lt_floor_add_one u_tilde]⟩
            · have hf4 : Int.floor u_tilde = 4 := by rw [heq4]; norm_num
              have hk3 : k_u = 3 := by dsimp [k_u]; rw [hf4]; rfl
              have ht1 : t_u = 1 := by dsimp [t_u]; rw [heq4, hk3]; norm_num
              rw [ht1]; exact ⟨zero_le_one, le_rfl⟩
          have htheta_eq :
              2 * (k_u : ℝ) * 1 + max (0 : ℝ) (min (2 * 1) (2 * t_u + 1 - 1)) =
                4 * (u₁ + 1) := by
            rw [min_eq_right (by linarith [ht_bounds.2]),
              max_eq_right (by linarith [ht_bounds.1])]
            dsimp only [t_u, u_tilde]
            ring
          change _ = plEastDehnTwistStep 1 u
          rw [hRHS]
          have hout_eq : sqPerimParam 1
              (8 * y - 8 * 1 * (Int.floor ((8 * y) / (8 * 1)) : ℝ) +
                (2 * (k_u : ℝ) * 1 + max 0 (min (2 * 1) (2 * t_u + 1 - 1)))) =
              q'_fn (x, y) := by
            rw [htheta_eq, ← hq'_def, hq'_val]
            have hp := hPer 1 (8 * y + 4 * (u₁ + 1)) (-Int.floor ((8 * y) / (8 * 1)))
            convert hp using 2
            push_cast
            ring
          change modelTorusParam (1 / 4) _ = _
          unfold modelTorusParam
          dsimp only
          rw [hp'_eq, hq'_def, hout_eq]
          ext i; fin_cases i
          · change (2 + (1 / 4) * (q'_fn (x, y)).1) * 1 = 2 + (q'_fn (x, y)).1 / 4; ring
          · change (2 + (1 / 4) * (q'_fn (x, y)).1) * (u₁ / u'₀_fn (x, y)) = u₁
            have hcoef : 2 + (1 / 4 : ℝ) * (q'_fn (x, y)).1 = u'₀_fn (x, y) := by
              dsimp only [u'₀_fn]; ring
            rw [hcoef, mul_div_cancel₀ u₁ (hu'₀_ne (x, y))]
          · change (1 / 4 : ℝ) * (q'_fn (x, y)).2 = (q'_fn (x, y)).2 / 4; ring
    · 
      rcases le_total x (1 / 2) with hxN | hxWS
      · 
        have hp_eq : p_fn (x, y) = (3 - 8 * x, 1) := by
          dsimp only [p_fn]; rw [hSq_mk x]
          exact hSideN (8 * x) ⟨by linarith, by linarith⟩
        have hmemN : (x, y) ∈ C_N := by
          change |(p_fn (x, y)).1| ≤ (p_fn (x, y)).2
          rw [hp_eq]; dsimp
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hD1_N : D_tilde_1 (x, y) = (x, y + 1) := by
          dsimp only [D_tilde_1]
          rw [hEqOn_N hmemN]
          dsimp only [φ_N]; rw [hp_eq]
          ext <;> dsimp <;> ring
        rw [hD1_N, hπ₁_add1]
        have hnot : ¬(7 / 4 ≤ u 0 ∧ u 0 ≤ 9 / 4 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ |u 2| ≤ 1 / 4) := by
          rintro ⟨_, _, _, h1b, _⟩
          have hu1_ge : 7 / 4 ≤ u 1 := by
            rw [hu_coords.2.1]; dsimp only [u₁_fn]; rw [hp_eq, mul_one]
            exact (hu₀_bounds (x, y)).1
          linarith
        exact (hOutNotEast hnot).symm
      · rcases le_total x (3 / 4) with hxW | hxS
        · 
          have hp_eq : p_fn (x, y) = (-1, 5 - 8 * x) := by
            dsimp only [p_fn]; rw [hSq_mk x]
            exact hSideW (8 * x) ⟨by linarith, by linarith⟩
          have hmemW : (x, y) ∈ C_W := by
            change |(p_fn (x, y)).2| ≤ -(p_fn (x, y)).1
            rw [hp_eq]; dsimp
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hD1_W : D_tilde_1 (x, y) = (x, y + 1) := by
            dsimp only [D_tilde_1]
            rw [hEqOn_W hmemW]
            dsimp only [φ_W]; rw [hp_eq]
            ext <;> dsimp <;> ring
          rw [hD1_W, hπ₁_add1]
          have hnot : ¬(7 / 4 ≤ u 0 ∧ u 0 ≤ 9 / 4 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ |u 2| ≤ 1 / 4) := by
            rintro ⟨h0a, _, _, _, _⟩
            have hu0_le : u 0 ≤ -(7 / 4) := by
              rw [hu_coords.1, hp_eq]; dsimp
              linarith [(hu₀_bounds (x, y)).1]
            linarith
          exact (hOutNotEast hnot).symm
        · 
          have hp_eq : p_fn (x, y) = (-7 + 8 * x, -1) := by
            dsimp only [p_fn]; rw [hSq_mk x]
            exact hSideS (8 * x) ⟨by linarith, by linarith⟩
          have hmemS : (x, y) ∈ C_S := by
            change |(p_fn (x, y)).1| ≤ -(p_fn (x, y)).2
            rw [hp_eq]; dsimp
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hD1_S : D_tilde_1 (x, y) = (x, y + 1) := by
            dsimp only [D_tilde_1]
            rw [hEqOn_S hmemS]
            dsimp only [φ_S]; rw [hp_eq]
            ext <;> dsimp <;> ring
          rw [hD1_S, hπ₁_add1]
          have hnot : ¬(7 / 4 ≤ u 0 ∧ u 0 ≤ 9 / 4 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ |u 2| ≤ 1 / 4) := by
            rintro ⟨_, _, h1a, _, _⟩
            have hu1_le : u 1 ≤ -(7 / 4) := by
              rw [hu_coords.2.1]; dsimp only [u₁_fn]; rw [hp_eq]; dsimp
              linarith [(hu₀_bounds (x, y)).1]
            linarith
          exact (hOutNotEast hnot).symm
  have hLift_D1 : ∀ x y : ℝ,
      modelTorusParam (1 / 4) (π₁ (D_tilde_1 (x, y)).1, π₁ (D_tilde_1 (x, y)).2) =
        plEastDehnTwistStep 1 (modelTorusParam (1 / 4) (π₁ x, π₁ y)) := by
    intro x y
    let k : ℤ := Int.floor x
    let x₀ : ℝ := x - (k : ℝ)
    have hx₀_lo : 0 ≤ x₀ := by dsimp [x₀]; linarith [Int.floor_le x]
    have hx₀_hi : x₀ < 1 := by dsimp [x₀]; linarith [Int.lt_floor_add_one x]
    have hx_decomp : x = x₀ + (k : ℝ) := by dsimp [x₀]; ring
    have hD_eq : D_tilde_1 (x, y) =
        ((D_tilde_1 (x₀, y)).1 + (k : ℝ), (D_tilde_1 (x₀, y)).2 + (k : ℝ)) := by
      have h := hShift_D1_int k 0 x₀ y
      rw [Int.cast_zero, add_zero, add_zero, ← hx_decomp] at h
      exact h
    rw [hD_eq, hπ₁_int _ k, hπ₁_int _ k,
      show π₁ x = π₁ x₀ by conv_lhs => rw [hx_decomp, hπ₁_int x₀ k]]
    exact hLift_D1_Ico x₀ y hx₀_lo hx₀_hi
  
  let sgnOf : ℤ → ℝ := fun ε => if ε < 0 then (-1 : ℝ) else 1
  let diagSign : ℤ → ℤ → R3 → R3 := fun a b u =>
    BraidClosure.mkR3 (u 0) (sgnOf a * u 1) (sgnOf b * u 2)
  have hsgn_props : ∀ {ε : ℤ}, (ε = 1 ∨ ε = -1) →
      sgnOf ε = (ε : ℝ) ∧ sgnOf ε * sgnOf ε = 1 ∧ |sgnOf ε| = 1 := by
    rintro ε (rfl | rfl) <;> norm_num [sgnOf]
  obtain ⟨hsgn1_cast, hsgn1_sq, hsgn1_abs⟩ := hsgn_props hε₁
  obtain ⟨hsgn2_cast, hsgn2_sq, hsgn2_abs⟩ := hsgn_props hε₂
  have hDiagInv : ∀ u : R3, diagSign ε₁ ε₂ (diagSign ε₁ ε₂ u) = u := by
    intro u
    ext i; fin_cases i
    · rfl
    · change sgnOf ε₁ * (sgnOf ε₁ * u 1) = u 1
      rw [← mul_assoc, hsgn1_sq, one_mul]
    · change sgnOf ε₂ * (sgnOf ε₂ * u 2) = u 2
      rw [← mul_assoc, hsgn2_sq, one_mul]
  have hDiagDist : ∀ u : R3, plTorusDist (diagSign ε₁ ε₂ u) = plTorusDist u := by
    intro u
    unfold plTorusDist
    have h0 : (diagSign ε₁ ε₂ u) 0 = u 0 := rfl
    have h1 : |(diagSign ε₁ ε₂ u) 1| = |u 1| := by
      change |sgnOf ε₁ * u 1| = |u 1|
      rw [abs_mul, hsgn1_abs, one_mul]
    have h2 : |(diagSign ε₁ ε₂ u) 2| = |u 2| := by
      change |sgnOf ε₂ * u 2| = |u 2|
      rw [abs_mul, hsgn2_abs, one_mul]
    rw [h0, h1, h2]
  have hDiagRefl : ∀ u : R3, diagSign 1 (-1) u = reflectZ u := by
    intro u
    ext i; fin_cases i <;> simp [diagSign, sgnOf, reflectZ, BraidClosure.mkR3]
  have hDistNeg : ∀ u : R3, plTorusDist (plEastDehnTwistStep (-1) u) = plTorusDist u := by
    intro u
    calc plTorusDist (plEastDehnTwistStep (-1) u)
        = plTorusDist (plEastDehnTwistStep 1 (plEastDehnTwistStep (-1) u)) :=
            (hDistPos _).symm
      _ = plTorusDist u := by rw [hInvPosNeg]
  have hIterInv : ∀ {f g : R3 → R3}, (∀ z : R3, g (f z) = z) →
      ∀ (n : ℕ) (z : R3), (g^[n]) ((f^[n]) z) = z := by
    intro f g hgf n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ', Function.iterate_succ, Function.comp_apply,
        Function.comp_apply, ih, hgf]
  have hIterDist : ∀ {f : R3 → R3}, (∀ z : R3, plTorusDist (f z) = plTorusDist z) →
      ∀ (n : ℕ) (z : R3), plTorusDist ((f^[n]) z) = plTorusDist z := by
    intro f hf n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ', Function.comp_apply, hf, ih]
  have hTwistDef : ∀ x : R3, modelTorusTwist ε₁ ε₂ m x =
      if 0 ≤ m then ((plEastDehnTwistStep 1)^[m.natAbs]) (diagSign ε₁ ε₂ x)
      else ((plEastDehnTwistStep (-1))^[m.natAbs]) (diagSign ε₁ ε₂ x) :=
    fun _ => rfl
  have hTwistInvDef : ∀ y : R3, modelTorusTwistInv ε₁ ε₂ m y =
      diagSign ε₁ ε₂
        (if 0 ≤ m then ((plEastDehnTwistStep (-1))^[m.natAbs]) y
         else ((plEastDehnTwistStep 1)^[m.natAbs]) y) :=
    fun _ => rfl
  have hConj1 : ∀ u : R3, modelTorusTwistInv ε₁ ε₂ m (modelTorusTwist ε₁ ε₂ m u) = u := by
    intro u
    rw [hTwistDef, hTwistInvDef]
    by_cases hm : 0 ≤ m <;> simp only [hm, ↓reduceIte]
    · rw [hIterInv hInvNegPos m.natAbs (diagSign ε₁ ε₂ u), hDiagInv]
    · rw [hIterInv hInvPosNeg m.natAbs (diagSign ε₁ ε₂ u), hDiagInv]
  have hConj2 : ∀ u : R3, modelTorusTwist ε₁ ε₂ m (modelTorusTwistInv ε₁ ε₂ m u) = u := by
    intro u
    rw [hTwistInvDef, hTwistDef, hDiagInv]
    by_cases hm : 0 ≤ m <;> simp only [hm, ↓reduceIte]
    · exact hIterInv hInvPosNeg m.natAbs u
    · exact hIterInv hInvNegPos m.natAbs u
  have hConj3 : ∀ u : R3, plTorusDist (modelTorusTwist ε₁ ε₂ m u) = plTorusDist u := by
    intro u
    rw [hTwistDef]
    by_cases hm : 0 ≤ m <;> simp only [hm, ↓reduceIte]
    · rw [hIterDist hDistPos m.natAbs _, hDiagDist]
    · rw [hIterDist hDistNeg m.natAbs _, hDiagDist]
  have hConj4 : ∀ u : R3, plTorusDist (modelTorusTwistInv ε₁ ε₂ m u) = plTorusDist u := by
    intro u
    rw [hTwistInvDef, hDiagDist]
    by_cases hm : 0 ≤ m <;> simp only [hm, ↓reduceIte]
    · exact hIterDist hDistNeg m.natAbs u
    · exact hIterDist hDistPos m.natAbs u
  let S_1d : ℤ → ℝ → ℝ := fun ε t => if ε < 0 then 1 / 4 - t else t
  let S_tilde : ℤ → ℤ → ℝ × ℝ → ℝ × ℝ := fun a b p => (S_1d a p.1, S_1d b p.2)
  have hS1d_cont : ∀ ε : ℤ, Continuous (S_1d ε) := by
    intro ε
    dsimp only [S_1d]
    by_cases h : ε < 0
    · simp only [h, ↓reduceIte]; exact continuous_const.sub continuous_id
    · simp only [h, ↓reduceIte]; exact continuous_id
  have hS1d_add : ∀ {ε : ℤ}, (ε = 1 ∨ ε = -1) → ∀ t d : ℝ,
      S_1d ε (t + d) = S_1d ε t + (ε : ℝ) * d := by
    rintro ε (rfl | rfl) t d
    · simp [S_1d]
    · simp [S_1d]; ring
  have hS1d_sq : ∀ {ε : ℤ}, (ε = 1 ∨ ε = -1) → ∀ t : ℝ,
      sqCircleMap (π₁ (S_1d ε t)) = ((sqCircleMap (π₁ t)).1, sgnOf ε * (sqCircleMap (π₁ t)).2) := by
    rintro ε (rfl | rfl) t
    · simp [S_1d, sgnOf]
    · simp only [S_1d, sgnOf, show (-1 : ℤ) < 0 by omega, ↓reduceIte]
      rw [hSq_mk (1 / 4 - t), hSq_mk t,
        show 8 * (1 / 4 - t) = 2 * 1 - 8 * t by ring,
        ← (hSymm 1 (8 * t) zero_le_one).2.2]
      ext <;> dsimp; ring
  have hStilde_cont : ∀ a b : ℤ, Continuous (S_tilde a b) := fun a b =>
    ((hS1d_cont a).comp continuous_fst).prodMk ((hS1d_cont b).comp continuous_snd)
  have hStilde_lift : ∀ {a b : ℤ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∀ x y : ℝ,
      modelTorusParam (1 / 4) (π₁ (S_tilde a b (x, y)).1, π₁ (S_tilde a b (x, y)).2) =
        diagSign a b (modelTorusParam (1 / 4) (π₁ x, π₁ y)) := by
    intro a b ha hb x y
    unfold modelTorusParam
    dsimp only [S_tilde]
    rw [hS1d_sq ha x, hS1d_sq hb y]
    ext i; fin_cases i
    · rfl
    · change (2 + (1 / 4) * (sqCircleMap (π₁ y)).1) * (sgnOf a * (sqCircleMap (π₁ x)).2) =
        sgnOf a * ((2 + (1 / 4) * (sqCircleMap (π₁ y)).1) * (sqCircleMap (π₁ x)).2)
      ring
    · change (1 / 4) * (sgnOf b * (sqCircleMap (π₁ y)).2) =
        sgnOf b * ((1 / 4) * (sqCircleMap (π₁ y)).2)
      ring
  let D_tilde_neg1 : ℝ × ℝ → ℝ × ℝ := fun p => S_tilde 1 (-1) (D_tilde_1 (S_tilde 1 (-1) p))
  have hCont_Dneg1 : Continuous D_tilde_neg1 :=
    (hStilde_cont 1 (-1)).comp (hCont_D1.comp (hStilde_cont 1 (-1)))
  have hLift_Dneg1 : ∀ x y : ℝ,
      modelTorusParam (1 / 4) (π₁ (D_tilde_neg1 (x, y)).1, π₁ (D_tilde_neg1 (x, y)).2) =
        plEastDehnTwistStep (-1) (modelTorusParam (1 / 4) (π₁ x, π₁ y)) := by
    intro x y
    dsimp only [D_tilde_neg1]
    rw [hStilde_lift (Or.inl rfl) (Or.inr rfl) (D_tilde_1 (S_tilde 1 (-1) (x, y))).1
      (D_tilde_1 (S_tilde 1 (-1) (x, y))).2,
      hDiagRefl, hLift_D1, hStilde_lift (Or.inl rfl) (Or.inr rfl) x y, hDiagRefl, hConjRefl]
  have hShift_Dneg1x : ∀ x y : ℝ,
      D_tilde_neg1 (x + 1, y) =
        ((D_tilde_neg1 (x, y)).1 + 1, (D_tilde_neg1 (x, y)).2 + ((-1 : ℤ) : ℝ)) := by
    intro x y
    dsimp only [D_tilde_neg1, S_tilde, S_1d]
    simp only [show ¬((1 : ℤ) < 0) by omega, show (-1 : ℤ) < 0 by omega, ↓reduceIte]
    rw [hShift_D1x x (1 / 4 - y)]
    ext <;> dsimp; push_cast; ring
  have hShift_Dneg1y : ∀ x y : ℝ,
      D_tilde_neg1 (x, y + 1) =
        ((D_tilde_neg1 (x, y)).1, (D_tilde_neg1 (x, y)).2 + 1) := by
    intro x y
    dsimp only [D_tilde_neg1, S_tilde, S_1d]
    simp only [show ¬((1 : ℤ) < 0) by omega, show (-1 : ℤ) < 0 by omega, ↓reduceIte]
    have hsh := hShift_D1_int 0 (-1) x (1 / 4 - y)
    have harg : (x + ((0 : ℤ) : ℝ), 1 / 4 - y + ((-1 : ℤ) : ℝ)) = (x, 1 / 4 - (y + 1)) := by
      ext <;> dsimp <;> (push_cast; ring)
    rw [harg] at hsh
    rw [hsh]
    ext <;> dsimp
    · ring
    · push_cast; ring
  have hIterEquiv : ∀ (G : ℝ × ℝ → ℝ × ℝ) (F : R3 → R3) (σ : ℤ),
      Continuous G →
      (∀ x y : ℝ, modelTorusParam (1 / 4) (π₁ (G (x, y)).1, π₁ (G (x, y)).2) =
        F (modelTorusParam (1 / 4) (π₁ x, π₁ y))) →
      (∀ x y : ℝ, G (x + 1, y) = ((G (x, y)).1 + 1, (G (x, y)).2 + (σ : ℝ))) →
      (∀ x y : ℝ, G (x, y + 1) = ((G (x, y)).1, (G (x, y)).2 + 1)) →
      ∀ n : ℕ,
        Continuous (G^[n]) ∧
        (∀ x y : ℝ,
          modelTorusParam (1 / 4) (π₁ ((G^[n]) (x, y)).1, π₁ ((G^[n]) (x, y)).2) =
            (F^[n]) (modelTorusParam (1 / 4) (π₁ x, π₁ y))) ∧
        (∀ (k₁ k₂ : ℤ) (x y : ℝ),
          (G^[n]) (x + (k₁ : ℝ), y + (k₂ : ℝ)) =
            (((G^[n]) (x, y)).1 + (k₁ : ℝ),
             ((G^[n]) (x, y)).2 + (k₁ : ℝ) * (((n : ℤ) * σ : ℤ) : ℝ) + (k₂ : ℝ))) := by
    intro G F σ hContG hLiftG hGx hGy
    have hGy_int : ∀ (k₂ : ℤ) (x y : ℝ),
        G (x, y + (k₂ : ℝ)) = ((G (x, y)).1, (G (x, y)).2 + (k₂ : ℝ)) := by
      intro k₂
      refine Int.induction_on k₂ ?_ ?_ ?_
      · intro x y; simp
      · intro i ih x y
        push_cast at ih ⊢
        rw [show y + ((i : ℝ) + 1) = (y + (i : ℝ)) + 1 by ring, hGy, ih]
        ext <;> dsimp; ring
      · intro i ih x y
        have hstep := hGy x (y + ((-i - 1 : ℤ) : ℝ))
        have harg : y + ((-i - 1 : ℤ) : ℝ) + 1 = y + ((-i : ℤ) : ℝ) := by push_cast; ring
        rw [harg, ih] at hstep
        have h1 := congr_arg Prod.fst hstep
        have h2 := congr_arg Prod.snd hstep
        dsimp only at h1 h2
        ext <;> dsimp
        · exact h1.symm
        · push_cast at h2 ⊢; linarith
    have hGx_int : ∀ (k₁ : ℤ) (x y : ℝ),
        G (x + (k₁ : ℝ), y) = ((G (x, y)).1 + (k₁ : ℝ), (G (x, y)).2 + (k₁ : ℝ) * (σ : ℝ)) := by
      intro k₁
      refine Int.induction_on k₁ ?_ ?_ ?_
      · intro x y; simp
      · intro i ih x y
        push_cast at ih ⊢
        rw [show x + ((i : ℝ) + 1) = (x + (i : ℝ)) + 1 by ring, hGx, ih]
        ext <;> dsimp <;> ring
      · intro i ih x y
        have hstep := hGx (x + ((-i - 1 : ℤ) : ℝ)) y
        have harg : x + ((-i - 1 : ℤ) : ℝ) + 1 = x + ((-i : ℤ) : ℝ) := by push_cast; ring
        rw [harg, ih] at hstep
        have h1 := congr_arg Prod.fst hstep
        have h2 := congr_arg Prod.snd hstep
        dsimp only at h1 h2
        ext <;> dsimp
        · push_cast at h1 ⊢; linarith
        · push_cast at h2 ⊢; linarith
    have hG_int : ∀ (k₁ k₂ : ℤ) (x y : ℝ),
        G (x + (k₁ : ℝ), y + (k₂ : ℝ)) =
          ((G (x, y)).1 + (k₁ : ℝ), (G (x, y)).2 + (k₁ : ℝ) * (σ : ℝ) + (k₂ : ℝ)) := by
      intro k₁ k₂ x y
      rw [hGy_int k₂ (x + (k₁ : ℝ)) y, hGx_int k₁ x y]
    intro n
    induction n with
    | zero =>
      refine ⟨continuous_id, fun _ _ => rfl, ?_⟩
      intro k₁ k₂ x y
      simp
    | succ n ih =>
      rcases ih with ⟨ih_cont, ih_lift, ih_shift⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ']; exact hContG.comp ih_cont
      · intro x y
        rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply,
          Function.comp_apply, hLiftG, ih_lift]
      · intro k₁ k₂ x y
        rw [Function.iterate_succ', Function.comp_apply, ih_shift k₁ k₂ x y]
        have h2_eq : ((G^[n]) (x, y)).2 + (k₁ : ℝ) * (((n : ℤ) * σ : ℤ) : ℝ) + (k₂ : ℝ) =
            ((G^[n]) (x, y)).2 + ((k₁ * ((n : ℤ) * σ) + k₂ : ℤ) : ℝ) := by
          push_cast; ring
        rw [h2_eq, hG_int k₁ (k₁ * ((n : ℤ) * σ) + k₂) ((G^[n]) (x, y)).1 ((G^[n]) (x, y)).2]
        ext <;> dsimp; push_cast; ring
  obtain ⟨hCont_D1_iter, hLift_D1_iter, hShift_D1_iter⟩ :=
    hIterEquiv D_tilde_1 (plEastDehnTwistStep 1) 1 hCont_D1 hLift_D1
      (fun x y => by simpa using hShift_D1x x y) hShift_D1y m.natAbs
  obtain ⟨hCont_Dneg1_iter, hLift_Dneg1_iter, hShift_Dneg1_iter⟩ :=
    hIterEquiv D_tilde_neg1 (plEastDehnTwistStep (-1)) (-1) hCont_Dneg1 hLift_Dneg1
      hShift_Dneg1x hShift_Dneg1y m.natAbs
  let G_fwd : ℝ × ℝ → ℝ × ℝ :=
    if 0 ≤ m then (D_tilde_1^[m.natAbs]) else (D_tilde_neg1^[m.natAbs])
  let G_inv : ℝ × ℝ → ℝ × ℝ :=
    if 0 ≤ m then (D_tilde_neg1^[m.natAbs]) else (D_tilde_1^[m.natAbs])
  have hGfwd_props : Continuous G_fwd ∧
      (∀ x y : ℝ, modelTorusParam (1 / 4) (π₁ (G_fwd (x, y)).1, π₁ (G_fwd (x, y)).2) =
        (if 0 ≤ m then (plEastDehnTwistStep 1)^[m.natAbs]
         else (plEastDehnTwistStep (-1))^[m.natAbs])
          (modelTorusParam (1 / 4) (π₁ x, π₁ y))) ∧
      (∀ (k₁ k₂ : ℤ) (x y : ℝ),
        G_fwd (x + (k₁ : ℝ), y + (k₂ : ℝ)) =
          ((G_fwd (x, y)).1 + (k₁ : ℝ),
           (G_fwd (x, y)).2 + (k₁ : ℝ) * (m : ℝ) + (k₂ : ℝ))) := by
    by_cases hm : 0 ≤ m
    · have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
      dsimp only [G_fwd]
      simp only [hm, ↓reduceIte]
      refine ⟨hCont_D1_iter, hLift_D1_iter, fun k₁ k₂ x y => ?_⟩
      rw [hShift_D1_iter k₁ k₂ x y, hm_abs, mul_one]
    · have hm_abs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
      dsimp only [G_fwd]
      simp only [hm, ↓reduceIte]
      refine ⟨hCont_Dneg1_iter, hLift_Dneg1_iter, fun k₁ k₂ x y => ?_⟩
      rw [hShift_Dneg1_iter k₁ k₂ x y, hm_abs, show (-m) * (-1 : ℤ) = m by ring]
  have hGinv_props : Continuous G_inv ∧
      (∀ x y : ℝ, modelTorusParam (1 / 4) (π₁ (G_inv (x, y)).1, π₁ (G_inv (x, y)).2) =
        (if 0 ≤ m then (plEastDehnTwistStep (-1))^[m.natAbs]
         else (plEastDehnTwistStep 1)^[m.natAbs])
          (modelTorusParam (1 / 4) (π₁ x, π₁ y))) ∧
      (∀ (k₁ k₂ : ℤ) (x y : ℝ),
        G_inv (x + (k₁ : ℝ), y + (k₂ : ℝ)) =
          ((G_inv (x, y)).1 + (k₁ : ℝ),
           (G_inv (x, y)).2 - (k₁ : ℝ) * (m : ℝ) + (k₂ : ℝ))) := by
    by_cases hm : 0 ≤ m
    · have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
      dsimp only [G_inv]
      simp only [hm, ↓reduceIte]
      refine ⟨hCont_Dneg1_iter, hLift_Dneg1_iter, fun k₁ k₂ x y => ?_⟩
      rw [hShift_Dneg1_iter k₁ k₂ x y, hm_abs]
      ext <;> dsimp; push_cast; ring
    · have hm_abs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
      dsimp only [G_inv]
      simp only [hm, ↓reduceIte]
      refine ⟨hCont_D1_iter, hLift_D1_iter, fun k₁ k₂ x y => ?_⟩
      rw [hShift_D1_iter k₁ k₂ x y, hm_abs]
      ext <;> dsimp; push_cast; ring
  let T_tilde : ℝ × ℝ → ℝ × ℝ := fun p => G_fwd (S_tilde ε₁ ε₂ p)
  let T_inv_tilde : ℝ × ℝ → ℝ × ℝ := fun p => S_tilde ε₁ ε₂ (G_inv p)
  refine ⟨hConj1, hConj2, hConj3, hConj4, T_tilde, T_inv_tilde,
    hGfwd_props.1.comp (hStilde_cont ε₁ ε₂),
    (hStilde_cont ε₁ ε₂).comp hGinv_props.1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [T_tilde]
    rw [hGfwd_props.2.1, hStilde_lift hε₁ hε₂ x y, hTwistDef]
    by_cases hm : 0 ≤ m <;> simp [hm, π₁]
  · intro x y
    dsimp only [T_inv_tilde]
    rw [hStilde_lift hε₁ hε₂, hGinv_props.2.1, hTwistInvDef]
    by_cases hm : 0 ≤ m <;> simp [hm, π₁]
  · intro x y
    dsimp only [T_tilde, S_tilde]
    rw [hS1d_add hε₁ x 1, mul_one,
      show S_1d ε₂ y = S_1d ε₂ y + ((0 : ℤ) : ℝ) by simp,
      hGfwd_props.2.2 ε₁ 0 (S_1d ε₁ x) (S_1d ε₂ y)]
    simp only [Int.cast_zero, add_zero]
    ext <;> dsimp; push_cast; ring
  · intro x y
    dsimp only [T_tilde, S_tilde]
    have hx0 : S_1d ε₁ x = S_1d ε₁ x + ((0 : ℤ) : ℝ) := by simp
    rw [hS1d_add hε₂ y 1, mul_one]
    conv_lhs => rw [hx0]
    rw [hGfwd_props.2.2 0 ε₂ (S_1d ε₁ x) (S_1d ε₂ y)]
    simp only [Int.cast_zero, add_zero, zero_mul]
  · intro x y
    dsimp only [T_inv_tilde, S_tilde]
    have hg := hGinv_props.2.2 1 0 x y
    simp only [Int.cast_one, Int.cast_zero, add_zero, one_mul] at hg
    rw [hg]
    dsimp only
    rw [show (G_inv (x, y)).2 - (m : ℝ) = (G_inv (x, y)).2 + -(m : ℝ) by ring,
      hS1d_add hε₁ _ 1, hS1d_add hε₂ _ (-(m : ℝ))]
    ext <;> dsimp
    · ring
    · push_cast; ring
  · intro x y
    dsimp only [T_inv_tilde, S_tilde]
    have hg := hGinv_props.2.2 0 1 x y
    simp only [Int.cast_zero, Int.cast_one, add_zero, zero_mul, sub_zero] at hg
    rw [hg]
    dsimp only
    rw [hS1d_add hε₂ _ 1]
    ext <;> dsimp; ring


theorem collar_pasted_shell_homotopy_equiv (hCont_param : Continuous (Function.uncurry modelTorusParam))
    (hCont_proj : ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare))
    (hDist_param : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ z : Torus2, plTorusDist (modelTorusParam r z) = r)
    (hProj_param : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z)
    (hParam_proj : ∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
      0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u)
    (r_col : ℝ) (hr_col : r_col ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2))
    (f f_inv T_bdry T_bdry_inv : R3 → R3)
    (hf_cont : ContinuousOn f (plSolidTorus r_col))
    (hfinv_cont : ContinuousOn f_inv (f '' plSolidTorus r_col))
    (hf_maps : Set.MapsTo f (plSolidTorus r_col) (plOpenSolidTorus (1 / 2)))
    (hf_left : ∀ v ∈ plSolidTorus r_col, f_inv (f v) = v)
    (hf_core : f '' plCoreSquare = plCoreSquare)
    (hf_open14 : IsOpen (f '' plOpenSolidTorus (1 / 4)))
    (hf_open_col : IsOpen (f '' plOpenSolidTorus r_col))
    (hTinv_cont : ContinuousOn T_bdry_inv (plTorusBdry (1 / 4)))
    (hT_maps : Set.MapsTo T_bdry (plTorusBdry (1 / 4)) (plTorusBdry (1 / 4)))
    (hTinv_maps : Set.MapsTo T_bdry_inv (plTorusBdry (1 / 4)) (plTorusBdry (1 / 4)))
    (hT_left : ∀ v ∈ plTorusBdry (1 / 4), T_bdry_inv (T_bdry v) = v)
    (hT_right : ∀ v ∈ plTorusBdry (1 / 4), T_bdry (T_bdry_inv v) = v)
    (H_tw : ℝ × Torus2 → Torus2)
    (hCont_Htw : Continuous H_tw)
    (hHtw_0 : ∀ z : Torus2, H_tw (0, z) = z)
    (hHtw_1 : ∀ z : Torus2,
      H_tw (1, z) = modelTorusProj (f (T_bdry (modelTorusParam (1 / 4) z)))) :
    ∃ (Φ₀ J₀ : R3 → R3) (K₁₀ K₂₀ : ℝ × R3 → R3),
      ContinuousOn Φ₀ (plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4))) ∧
      Set.MapsTo Φ₀ (plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4)))
        (plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ u ∈ plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4)),
        Φ₀ u ∈ plTorusBdry (1 / 2) ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4)),
        Φ₀ u ∈ plTorusBdry (1 / 4) ↔ u ∈ f '' plTorusBdry (1 / 4)) ∧
      (∀ u ∈ plTorusBdry (1 / 2), Φ₀ u = u) ∧
      (∀ v ∈ plTorusBdry (1 / 4), Φ₀ (f (T_bdry v)) = v) ∧
      ContinuousOn J₀ (plTorusShell (1 / 4) (1 / 2)) ∧
      Set.MapsTo J₀ (plTorusShell (1 / 4) (1 / 2))
        (plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4))) ∧
      ContinuousOn K₁₀ (Set.Icc (0 : ℝ) 1 ×ˢ plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        K₁₀ (t, u) ∈ plTorusShell (1 / 4) (1 / 2)) ∧
      (∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        K₁₀ (0, u) = Φ₀ (J₀ u) ∧ K₁₀ (1, u) = u) ∧
      ContinuousOn K₂₀
        (Set.Icc (0 : ℝ) 1 ×ˢ (plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4)))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ u ∈ plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4)),
          K₂₀ (t, u) ∈ plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4))) ∧
      (∀ u ∈ plSolidTorus (1 / 2) \ (f '' plOpenSolidTorus (1 / 4)),
        K₂₀ (0, u) = J₀ (Φ₀ u) ∧ K₂₀ (1, u) = u) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hCore_iff : ∀ u : R3, u ∈ plCoreSquare ↔ plTorusDist u = 0 := by
    intro u
    dsimp only [plCoreSquare, plTorusDist]
    change (max (|u 0|) (|u 1|) = 2 ∧ u 2 = 0) ↔
      max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = 0
    constructor
    · rintro ⟨hm, h2⟩
      simp [hm, h2]
    · intro hd
      have hnonneg1 : 0 ≤ |max (|u 0|) (|u 1|) - 2| := abs_nonneg _
      have hnonneg2 : 0 ≤ |u 2| := abs_nonneg _
      have hle1 : |max (|u 0|) (|u 1|) - 2| ≤ 0 := by
        linarith [le_max_left (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have hle2 : |u 2| ≤ 0 := by
        linarith [le_max_right (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have heq1 : |max (|u 0|) (|u 1|) - 2| = 0 := le_antisymm hle1 hnonneg1
      have heq2 : |u 2| = 0 := le_antisymm hle2 hnonneg2
      exact ⟨by linarith [abs_eq_zero.mp heq1], abs_eq_zero.mp heq2⟩
  have hCompactTorus : ∀ r : ℝ, 0 ≤ r → IsCompact (plSolidTorus r) := by
    intro r hr
    have hClosed : IsClosed (plSolidTorus r) := isClosed_le hCont_dist continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (4 + 2 * r)) hClosed ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ r := le_trans (le_max_left _ _) hu
    have h2 : |u 2| ≤ r := le_trans (le_max_right _ _) hu
    have hm : max (|u 0|) (|u 1|) ≤ 2 + r := by linarith [(abs_le.mp h1).2]
    have hu0 : |u 0| ≤ 2 + r := le_trans (le_max_left _ _) hm
    have hu1 : |u 1| ≤ 2 + r := le_trans (le_max_right _ _) hm
    have hu2 : |u 2| ≤ 2 + r := by linarith
    have hsq0 : |u 0| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (u 0)]
    have hsq1 : |u 1| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (u 1)]
    have hsq2 : |u 2| ^ 2 ≤ (2 + r) ^ 2 := by nlinarith [abs_nonneg (u 2)]
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    simp only [Real.norm_eq_abs] at hnorm_sq
    nlinarith [norm_nonneg u]
  have hCompactBdry : ∀ r : ℝ, 0 ≤ r → IsCompact (plTorusBdry r) := by
    intro r hr
    exact IsCompact.of_isClosed_subset (hCompactTorus r hr)
      (isClosed_eq hCont_dist continuous_const) (fun _ hx => le_of_eq hx)
  have hCompactShell : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → IsCompact (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₂
    exact IsCompact.of_isClosed_subset (hCompactTorus r₂ hr₂)
      ((isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const))
      (fun _ hx => hx.2)

  let U_punc : Set R3 := plSolidTorus (1 / 2) \ plCoreSquare
  let U_in : Set R3 := f '' plOpenSolidTorus (1 / 4)
  let U_col : Set R3 := f '' plOpenSolidTorus r_col
  let W₀ : Set R3 := plSolidTorus (1 / 2) \ U_in
  let W_ext : Set R3 := plSolidTorus (1 / 2) \ U_col

  have hf_inj : Set.InjOn f (plSolidTorus r_col) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    calc v₁ = f_inv (f v₁) := (hf_left v₁ hv₁).symm
      _ = f_inv (f v₂) := by rw [hEq]
      _ = v₂ := hf_left v₂ hv₂
  have hCore_sub_torus : ∀ r : ℝ, 0 ≤ r → plCoreSquare ⊆ plSolidTorus r := by
    intro r hr u hu
    change plTorusDist u ≤ r
    rw [(hCore_iff u).mp hu]
    exact hr
  have hCore_sub_open : ∀ r : ℝ, 0 < r → plCoreSquare ⊆ plOpenSolidTorus r := by
    intro r hr u hu
    change plTorusDist u < r
    rw [(hCore_iff u).mp hu]
    exact hr
  have hSub_14_col : plSolidTorus (1 / 4) ⊆ plSolidTorus r_col :=
    fun _ hv => le_trans hv (le_of_lt hr_col.1)
  have hSub_bdry14_14 : plTorusBdry (1 / 4) ⊆ plSolidTorus (1 / 4) :=
    fun v (hv : plTorusDist v = 1 / 4) => show plTorusDist v ≤ 1 / 4 from le_of_eq hv
  have hSub_bdry14_col : plTorusBdry (1 / 4) ⊆ plSolidTorus r_col :=
    Set.Subset.trans hSub_bdry14_14 hSub_14_col
  have hSub_open14_14 : plOpenSolidTorus (1 / 4) ⊆ plSolidTorus (1 / 4) :=
    fun v (hv : plTorusDist v < 1 / 4) => show plTorusDist v ≤ 1 / 4 from le_of_lt hv
  have hSub_open14_open_col : plOpenSolidTorus (1 / 4) ⊆ plOpenSolidTorus r_col :=
    fun v (hv : plTorusDist v < 1 / 4) => show plTorusDist v < r_col from lt_trans hv hr_col.1
  have hSub_open12_12 : plOpenSolidTorus (1 / 2) ⊆ plSolidTorus (1 / 2) :=
    fun v (hv : plTorusDist v < 1 / 2) => show plTorusDist v ≤ 1 / 2 from le_of_lt hv
  have hSub_bdry14_punc : plTorusBdry (1 / 4) ⊆ U_punc := by
    intro v hv
    have hv_eq : plTorusDist v = 1 / 4 := hv
    refine ⟨show plTorusDist v ≤ 1 / 2 by linarith, ?_⟩
    intro hc
    rw [(hCore_iff v).mp hc] at hv_eq
    norm_num at hv_eq
  have hSub_bdry12_punc : plTorusBdry (1 / 2) ⊆ U_punc := by
    intro u hu
    have hu_eq : plTorusDist u = 1 / 2 := hu
    refine ⟨show plTorusDist u ≤ 1 / 2 from le_of_eq hu_eq, ?_⟩
    intro hc
    rw [(hCore_iff u).mp hc] at hu_eq
    norm_num at hu_eq
  have hSub_shell_punc : plTorusShell (1 / 4) (1 / 2) ⊆ U_punc := by
    intro u hu
    refine ⟨hu.2, ?_⟩
    intro hc
    have h0 : plTorusDist u = 0 := (hCore_iff u).mp hc
    have hlo : 1 / 4 ≤ plTorusDist u := hu.1
    linarith
  have hCore_sub_Uin : plCoreSquare ⊆ U_in := by
    rw [← hf_core]
    exact Set.image_mono (hCore_sub_open (1 / 4) (by norm_num))
  have hSub_Uin_Ucol : U_in ⊆ U_col := Set.image_mono hSub_open14_open_col
  have hSub_W₀_punc : W₀ ⊆ U_punc :=
    fun _ hu => ⟨hu.1, fun hc => hu.2 (hCore_sub_Uin hc)⟩
  have hSub_Wext_W₀ : W_ext ⊆ W₀ :=
    fun _ hu => ⟨hu.1, fun hin => hu.2 (hSub_Uin_Ucol hin)⟩
  have hSub_Wext_punc : W_ext ⊆ U_punc := Set.Subset.trans hSub_Wext_W₀ hSub_W₀_punc
  have hf_punc : ∀ v ∈ plSolidTorus r_col, 0 < plTorusDist v → f v ∈ U_punc := by
    intro v hv hpos
    refine ⟨hSub_open12_12 (hf_maps hv), ?_⟩
    intro hc
    rw [← hf_core] at hc
    rcases hc with ⟨c, hc_core, hc_eq⟩
    have hvc : v = c :=
      hf_inj hv (hCore_sub_torus r_col (by linarith [hr_col.1]) hc_core) hc_eq.symm
    rw [hvc, (hCore_iff c).mp hc_core] at hpos
    linarith
  have hBdry12_sub_W₀ : plTorusBdry (1 / 2) ⊆ W₀ := by
    intro u hu
    have hu_eq : plTorusDist u = 1 / 2 := hu
    refine ⟨show plTorusDist u ≤ 1 / 2 from le_of_eq hu_eq, ?_⟩
    rintro ⟨v, hv, rfl⟩
    have hv_col : v ∈ plSolidTorus r_col := hSub_14_col (hSub_open14_14 hv)
    have hlt : plTorusDist (f v) < 1 / 2 := hf_maps hv_col
    linarith
  have hTin_sub_W₀ : f '' plTorusBdry (1 / 4) ⊆ W₀ := by
    rintro _ ⟨v, hv, rfl⟩
    have hv_col : v ∈ plSolidTorus r_col := hSub_bdry14_col hv
    refine ⟨hSub_open12_12 (hf_maps hv_col), ?_⟩
    rintro ⟨w, hw, hw_eq⟩
    have hw_col : w ∈ plSolidTorus r_col := hSub_14_col (hSub_open14_14 hw)
    have hvw : w = v := hf_inj hw_col hv_col hw_eq
    have hv_eq : plTorusDist v = 1 / 4 := hv
    have hw_lt : plTorusDist w < 1 / 4 := hw
    rw [hvw, hv_eq] at hw_lt
    linarith
  have hClosed_W₀ : IsClosed W₀ :=
    (isClosed_le hCont_dist continuous_const).sdiff hf_open14

  
  let T_in : Set R3 := f '' plTorusBdry (1 / 4)
  let T_out : Set R3 := plTorusBdry (1 / 2)
  have hClosed_Tin : IsClosed T_in :=
    ((hCompactBdry (1 / 4) (by norm_num)).image_of_continuousOn
      (hf_cont.mono hSub_bdry14_col)).isClosed
  have hClosed_Tout : IsClosed T_out := isClosed_eq hCont_dist continuous_const
  have hv₀_bdry : BraidClosure.mkR3 (9 / 4) 0 0 ∈ plTorusBdry (1 / 4) := by
    change max (|max (|(BraidClosure.mkR3 (9 / 4) 0 0) 0|)
      (|(BraidClosure.mkR3 (9 / 4) 0 0) 1|) - 2|) (|(BraidClosure.mkR3 (9 / 4) 0 0) 2|) = 1 / 4
    simp [BraidClosure.mkR3]
    norm_num
  have hu₀_bdry : BraidClosure.mkR3 (5 / 2) 0 0 ∈ T_out := by
    change max (|max (|(BraidClosure.mkR3 (5 / 2) 0 0) 0|)
      (|(BraidClosure.mkR3 (5 / 2) 0 0) 1|) - 2|) (|(BraidClosure.mkR3 (5 / 2) 0 0) 2|) = 1 / 2
    simp [BraidClosure.mkR3]
    norm_num
  have hNe_Tin : T_in.Nonempty := ⟨f (BraidClosure.mkR3 (9 / 4) 0 0), Set.mem_image_of_mem _ hv₀_bdry⟩
  have hNe_Tout : T_out.Nonempty := ⟨BraidClosure.mkR3 (5 / 2) 0 0, hu₀_bdry⟩
  let d_in : R3 → ℝ := fun u => Metric.infDist u T_in
  let d_out : R3 → ℝ := fun u => Metric.infDist u T_out
  have hCont_din : Continuous d_in := Metric.continuous_infDist_pt T_in
  have hCont_dout : Continuous d_out := Metric.continuous_infDist_pt T_out
  have hMem_Tin_iff : ∀ u : R3, u ∈ T_in ↔ d_in u = 0 :=
    fun _ => hClosed_Tin.mem_iff_infDist_zero hNe_Tin
  have hMem_Tout_iff : ∀ u : R3, u ∈ T_out ↔ d_out u = 0 :=
    fun _ => hClosed_Tout.mem_iff_infDist_zero hNe_Tout
  have hSum_pos : ∀ u : R3, 0 < d_in u + d_out u := by
    intro u
    have h1 : 0 ≤ d_in u := Metric.infDist_nonneg
    have h2 : 0 ≤ d_out u := Metric.infDist_nonneg
    by_contra hle
    have hd1 : d_in u = 0 := by linarith
    have hd2 : d_out u = 0 := by linarith
    rcases (hMem_Tin_iff u).mpr hd1 with ⟨v, hv, rfl⟩
    have hu_out : plTorusDist (f v) = 1 / 2 := (hMem_Tout_iff (f v)).mpr hd2
    have hu_lt : plTorusDist (f v) < 1 / 2 := hf_maps (hSub_bdry14_col hv)
    linarith
  let r_map_0 : R3 → ℝ := fun u => 1 / 4 + (1 / 4) * (d_in u / (d_in u + d_out u))
  have hCont_rmap : Continuous r_map_0 :=
    continuous_const.add (continuous_const.mul
      (hCont_din.div (hCont_din.add hCont_dout) (fun u => ne_of_gt (hSum_pos u))))
  have hBounds_rmap : ∀ u : R3, r_map_0 u ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    intro u
    have h1 : 0 ≤ d_in u := Metric.infDist_nonneg
    have h2 : 0 ≤ d_out u := Metric.infDist_nonneg
    have hpos : 0 < d_in u + d_out u := hSum_pos u
    have hdiv_lo : 0 ≤ d_in u / (d_in u + d_out u) := div_nonneg h1 (le_of_lt hpos)
    have hdiv_hi : d_in u / (d_in u + d_out u) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    dsimp only [r_map_0]
    exact ⟨by linarith, by linarith⟩
  have hRmap_in : ∀ u : R3, r_map_0 u = 1 / 4 ↔ u ∈ T_in := by
    intro u
    have hne : d_in u + d_out u ≠ 0 := ne_of_gt (hSum_pos u)
    rw [hMem_Tin_iff u]
    dsimp only [r_map_0]
    constructor
    · intro hEq
      have hdiv : d_in u / (d_in u + d_out u) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hne
    · intro hd0
      rw [hd0, zero_div, mul_zero, add_zero]
  have hRmap_out : ∀ u : R3, r_map_0 u = 1 / 2 ↔ u ∈ T_out := by
    intro u
    have hne : d_in u + d_out u ≠ 0 := ne_of_gt (hSum_pos u)
    rw [hMem_Tout_iff u]
    dsimp only [r_map_0]
    constructor
    · intro hEq
      have hdiv : d_in u / (d_in u + d_out u) = 1 := by linarith
      have hnum : d_in u = 1 * (d_in u + d_out u) := (div_eq_iff hne).mp hdiv
      linarith
    · intro hd0
      have hdin_ne : d_in u ≠ 0 := by rwa [hd0, add_zero] at hne
      rw [hd0, add_zero, div_self hdin_ne]
      norm_num

  
  let S_sh : Set R3 := plTorusShell (1 / 4) r_col
  let C₀ : Set R3 := f '' S_sh
  have hSub_Ssh_col : S_sh ⊆ plSolidTorus r_col := fun _ hw => hw.2
  have hSub_Ssh_punc : S_sh ⊆ U_punc := by
    intro w hw
    have hw_lo : 1 / 4 ≤ plTorusDist w := hw.1
    have hw_hi : plTorusDist w ≤ r_col := hw.2
    refine ⟨show plTorusDist w ≤ 1 / 2 by linarith [hr_col.2], ?_⟩
    intro hc
    rw [(hCore_iff w).mp hc] at hw_lo
    linarith
  have hClosed_Ssh : IsClosed S_sh :=
    (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
  have hClosed_C₀ : IsClosed C₀ :=
    ((hCompactShell (1 / 4) r_col (by linarith [hr_col.1])).image_of_continuousOn
      (hf_cont.mono hSub_Ssh_col)).isClosed
  have hClosed_Wext : IsClosed W_ext :=
    (isClosed_le hCont_dist continuous_const).sdiff hf_open_col
  have hW₀_union : W₀ = C₀ ∪ W_ext := by
    ext u
    constructor
    · intro hu
      by_cases hu_col : u ∈ U_col
      · rcases hu_col with ⟨w, hw_col, rfl⟩
        have hw_lt : plTorusDist w < r_col := hw_col
        left
        have hw_sh : w ∈ S_sh := by
          refine ⟨?_, le_of_lt hw_lt⟩
          by_contra hlt
          exact hu.2 (Set.mem_image_of_mem f (show w ∈ plOpenSolidTorus (1 / 4) from not_le.mp hlt))
        exact Set.mem_image_of_mem f hw_sh
      · exact Or.inr ⟨hu.1, hu_col⟩
    · rintro (⟨w, hw, rfl⟩ | hu_ext)
      · refine ⟨hSub_open12_12 (hf_maps (hSub_Ssh_col hw)), ?_⟩
        rintro ⟨v, hv, hv_eq⟩
        have hvw : v = w := hf_inj (hSub_14_col (hSub_open14_14 hv)) (hSub_Ssh_col hw) hv_eq
        have hv_lt : plTorusDist v < 1 / 4 := hv
        have hw_ge : 1 / 4 ≤ plTorusDist w := hw.1
        rw [hvw] at hv_lt
        linarith
      · exact hSub_Wext_W₀ hu_ext

  let w₀ : R3 → R3 := fun w => modelTorusParam (1 / 4) (modelTorusProj w)
  let z₀ : R3 → Torus2 := fun w => modelTorusProj (T_bdry_inv (w₀ w))
  let ρ_col : ℝ × R3 → ℝ :=
    fun p => (2 - 2 * p.1) * (1 / 4) + (2 * p.1 - 1) * plTorusDist p.2
  let Θ₁ : ℝ × R3 → Torus2 := fun p => H_tw (2 * p.1, z₀ p.2)
  let inner_Θ : ℝ × R3 → R3 := fun p => modelTorusParam (ρ_col p) (modelTorusProj p.2)
  let Θ₂ : ℝ × R3 → Torus2 := fun p => modelTorusProj (f (inner_Θ p))
  let Θ_col : ℝ × R3 → Torus2 := fun p => if p.1 ≤ 1 / 2 then Θ₁ p else Θ₂ p

  have hw₀_bdry : ∀ w : R3, w₀ w ∈ plTorusBdry (1 / 4) :=
    fun w => hDist_param (1 / 4) ⟨by norm_num, by norm_num⟩ (modelTorusProj w)
  have hCont_w₀ : ContinuousOn w₀ S_sh := by
    change ContinuousOn ((Function.uncurry modelTorusParam) ∘
      fun w : R3 => ((1 / 4 : ℝ), modelTorusProj w)) S_sh
    exact hCont_param.comp_continuousOn
      (continuousOn_const.prodMk (hCont_proj.mono hSub_Ssh_punc))
  have hCont_Tinv_w₀ : ContinuousOn (fun w : R3 => T_bdry_inv (w₀ w)) S_sh :=
    hTinv_cont.comp hCont_w₀ (fun w _ => hw₀_bdry w)
  have hCont_z₀ : ContinuousOn z₀ S_sh :=
    hCont_proj.comp hCont_Tinv_w₀
      (fun w _ => hSub_bdry14_punc (hTinv_maps (hw₀_bdry w)))

  let A₁ : Set (ℝ × R3) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ S_sh
  let A₂ : Set (ℝ × R3) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ S_sh
  have hClosed_A₁ : IsClosed A₁ := isClosed_Icc.prod hClosed_Ssh
  have hClosed_A₂ : IsClosed A₂ := isClosed_Icc.prod hClosed_Ssh
  have hUnion_A : Set.Icc (0 : ℝ) 1 ×ˢ S_sh = A₁ ∪ A₂ := by
    ext ⟨ξ, w⟩
    simp only [A₁, A₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨⟨h0, h1⟩, hw⟩
      rcases le_total ξ (1 / 2) with hle | hge
      · exact Or.inl ⟨⟨h0, hle⟩, hw⟩
      · exact Or.inr ⟨⟨hge, h1⟩, hw⟩
    · rintro (⟨⟨h0, hle⟩, hw⟩ | ⟨⟨hge, h1⟩, hw⟩)
      · exact ⟨⟨h0, by linarith⟩, hw⟩
      · exact ⟨⟨by linarith, h1⟩, hw⟩

  have hCont_Θ₁ : ContinuousOn Θ₁ A₁ :=
    hCont_Htw.comp_continuousOn
      ((continuousOn_const.mul continuousOn_fst).prodMk
        (hCont_z₀.comp continuousOn_snd (fun _ hp => hp.2)))
  have hCont_Θ_A₁ : ContinuousOn Θ_col A₁ := by
    refine hCont_Θ₁.congr ?_
    rintro ⟨ξ, w⟩ ⟨⟨_, hξ⟩, _⟩
    dsimp only [Θ_col]
    simp only [hξ, ↓reduceIte]

  have hCont_ρ : Continuous ρ_col :=
    (((continuous_const.sub (continuous_const.mul continuous_fst)).mul continuous_const).add
      (((continuous_const.mul continuous_fst).sub continuous_const).mul
        (hCont_dist.comp continuous_snd)))
  have hBounds_ρ : ∀ p ∈ A₂, 1 / 4 ≤ ρ_col p ∧ ρ_col p ≤ r_col := by
    rintro ⟨ξ, w⟩ ⟨⟨hξ_lo, hξ_hi⟩, hw_lo, hw_hi⟩
    dsimp only [ρ_col]
    exact ⟨by nlinarith, by nlinarith⟩
  have hCont_innerΘ : ContinuousOn inner_Θ A₂ := by
    change ContinuousOn ((Function.uncurry modelTorusParam) ∘
      fun p : ℝ × R3 => (ρ_col p, modelTorusProj p.2)) A₂
    exact hCont_param.comp_continuousOn
      (hCont_ρ.continuousOn.prodMk
        ((hCont_proj.mono hSub_Ssh_punc).comp continuousOn_snd (fun _ hp => hp.2)))
  have hInnerΘ_props : ∀ p ∈ A₂,
      inner_Θ p ∈ plSolidTorus r_col ∧ 0 < plTorusDist (inner_Θ p) := by
    intro p hp
    rcases hBounds_ρ p hp with ⟨hlo, hhi⟩
    have hd : plTorusDist (inner_Θ p) = ρ_col p :=
      hDist_param (ρ_col p) ⟨by linarith, by linarith [hr_col.2]⟩ (modelTorusProj p.2)
    exact ⟨show plTorusDist (inner_Θ p) ≤ r_col by linarith, by linarith⟩
  have hCont_Θ₂ : ContinuousOn Θ₂ A₂ :=
    hCont_proj.comp
      (hf_cont.comp hCont_innerΘ (fun p hp => (hInnerΘ_props p hp).1))
      (fun p hp => hf_punc (inner_Θ p) (hInnerΘ_props p hp).1 (hInnerΘ_props p hp).2)
  have hCont_Θ_A₂ : ContinuousOn Θ_col A₂ := by
    refine hCont_Θ₂.congr ?_
    rintro ⟨ξ, w⟩ ⟨⟨hξ_lo, _⟩, _⟩
    by_cases hle : ξ ≤ 1 / 2
    · have hξ_eq : ξ = 1 / 2 := le_antisymm hle hξ_lo
      subst hξ_eq
      dsimp only [Θ_col, Θ₁, Θ₂, inner_Θ, ρ_col, z₀]
      simp only [le_rfl, ↓reduceIte]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      have hρ_eq : (2 - 2 * (1 / 2 : ℝ)) * (1 / 4) +
          (2 * (1 / 2 : ℝ) - 1) * plTorusDist w = 1 / 4 := by ring
      rw [hρ_eq, h1, hHtw_1]
      let q : R3 := T_bdry_inv (w₀ w)
      have hq_bdry : q ∈ plTorusBdry (1 / 4) := hTinv_maps (hw₀_bdry w)
      have hq_dist : plTorusDist q = 1 / 4 := hq_bdry
      have hq_param : modelTorusParam (1 / 4) (modelTorusProj q) = q := by
        rw [← hq_dist]
        exact (hParam_proj q (hSub_bdry14_punc hq_bdry)).2
      change modelTorusProj (f (T_bdry (modelTorusParam (1 / 4) (modelTorusProj q)))) =
        modelTorusProj (f (w₀ w))
      rw [hq_param, hT_right (w₀ w) (hw₀_bdry w)]
    · dsimp only [Θ_col]
      simp only [hle, ↓reduceIte]

  have hCont_Θcol : ContinuousOn Θ_col (Set.Icc (0 : ℝ) 1 ×ˢ S_sh) := by
    rw [hUnion_A]
    exact hCont_Θ_A₁.union_of_isClosed hCont_Θ_A₂ hClosed_A₁ hClosed_A₂
  have hΘcol_1 : ∀ w ∈ S_sh, Θ_col (1, w) = modelTorusProj (f w) := by
    intro w hw
    have hnle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    dsimp only [Θ_col, Θ₂, inner_Θ, ρ_col]
    simp only [hnle, ↓reduceIte]
    have hρ1 : (2 - 2 * (1 : ℝ)) * (1 / 4) + (2 * (1 : ℝ) - 1) * plTorusDist w =
        plTorusDist w := by ring
    rw [hρ1, (hParam_proj w (hSub_Ssh_punc hw)).2]
  have hΘcol_0 : ∀ w ∈ plTorusBdry (1 / 4), Θ_col (0, w) = modelTorusProj (T_bdry_inv w) := by
    intro w hw
    have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
    dsimp only [Θ_col, Θ₁, z₀, w₀]
    simp only [hle, ↓reduceIte, mul_zero, hHtw_0]
    have hw_dist : plTorusDist w = 1 / 4 := hw
    have hw_param : modelTorusParam (1 / 4) (modelTorusProj w) = w := by
      rw [← hw_dist]
      exact (hParam_proj w (hSub_bdry14_punc hw)).2
    rw [hw_param]

  let σ_col : R3 → ℝ := fun w => (plTorusDist w - 1 / 4) / (r_col - 1 / 4)
  let ϑ_in : ℝ × R3 → Torus2 :=
    fun p => Θ_col ((1 - p.1) * σ_col (f_inv p.2) + p.1, f_inv p.2)
  let ϑ : ℝ × R3 → Torus2 :=
    fun p => if p.2 ∈ C₀ then ϑ_in p else modelTorusProj p.2

  have hC₀_inv : ∀ u ∈ C₀, f_inv u ∈ S_sh ∧ f (f_inv u) = u := by
    rintro u ⟨w, hw, rfl⟩
    rw [hf_left w (hSub_Ssh_col hw)]
    exact ⟨hw, rfl⟩
  have hCont_σ : Continuous σ_col :=
    (hCont_dist.sub continuous_const).div_const (r_col - 1 / 4)
  have hBounds_σ : ∀ w ∈ S_sh, σ_col w ∈ Set.Icc (0 : ℝ) 1 := by
    intro w ⟨hw_lo, hw_hi⟩
    have hden : 0 < r_col - 1 / 4 := by linarith [hr_col.1]
    dsimp only [σ_col]
    exact ⟨div_nonneg (by linarith) (le_of_lt hden),
      (div_le_one hden).mpr (by linarith)⟩

  let B₁ : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ C₀
  let B₂ : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ W_ext
  have hClosed_B₁ : IsClosed B₁ := isClosed_Icc.prod hClosed_C₀
  have hClosed_B₂ : IsClosed B₂ := isClosed_Icc.prod hClosed_Wext
  have hUnion_B : Set.Icc (0 : ℝ) 1 ×ˢ W₀ = B₁ ∪ B₂ := by
    ext ⟨s, u⟩
    simp only [B₁, B₂, hW₀_union, Set.mem_prod, Set.mem_union]
    tauto

  have hCont_finv_C₀ : ContinuousOn f_inv C₀ :=
    hfinv_cont.mono (Set.image_mono hSub_Ssh_col)
  let step_ϑ : ℝ × R3 → ℝ × R3 :=
    fun p => ((1 - p.1) * σ_col (f_inv p.2) + p.1, f_inv p.2)
  have hCont_stepϑ : ContinuousOn step_ϑ B₁ := by
    have hCont_finv_B₁ : ContinuousOn (fun p : ℝ × R3 => f_inv p.2) B₁ :=
      hCont_finv_C₀.comp continuousOn_snd (fun _ hp => hp.2)
    exact ((((continuousOn_const.sub continuousOn_fst).mul
      (hCont_σ.comp_continuousOn hCont_finv_B₁)).add continuousOn_fst)).prodMk hCont_finv_B₁
  have hMaps_stepϑ : Set.MapsTo step_ϑ B₁ (Set.Icc (0 : ℝ) 1 ×ˢ S_sh) := by
    rintro ⟨s, u⟩ ⟨⟨hs0, hs1⟩, hu⟩
    have hw_sh : f_inv u ∈ S_sh := (hC₀_inv u hu).1
    rcases hBounds_σ (f_inv u) hw_sh with ⟨hσ0, hσ1⟩
    dsimp only [step_ϑ]
    exact ⟨⟨by nlinarith, by nlinarith⟩, hw_sh⟩
  have hCont_ϑ_B₁ : ContinuousOn ϑ B₁ := by
    refine (hCont_Θcol.comp hCont_stepϑ hMaps_stepϑ).congr ?_
    rintro ⟨s, u⟩ ⟨_, hu⟩
    dsimp only [ϑ]
    simp only [hu, ↓reduceIte]
    rfl
  have hCont_ϑ_B₂ : ContinuousOn ϑ B₂ := by
    have hCont_proj_B₂ : ContinuousOn (fun p : ℝ × R3 => modelTorusProj p.2) B₂ :=
      (hCont_proj.mono hSub_Wext_punc).comp continuousOn_snd (fun _ hp => hp.2)
    refine hCont_proj_B₂.congr ?_
    rintro ⟨s, u⟩ ⟨_, hu_ext⟩
    by_cases hu_C₀ : u ∈ C₀
    · obtain ⟨hw_sh, hfw⟩ := hC₀_inv u hu_C₀
      have hw_dist : plTorusDist (f_inv u) = r_col := by
        have hhi : plTorusDist (f_inv u) ≤ r_col := hw_sh.2
        rcases lt_or_eq_of_le hhi with hlt | heq
        · exfalso
          have hmem : f (f_inv u) ∈ U_col :=
            Set.mem_image_of_mem f (show f_inv u ∈ plOpenSolidTorus r_col from hlt)
          rw [hfw] at hmem
          exact hu_ext.2 hmem
        · exact heq
      have hσ_eq : σ_col (f_inv u) = 1 := by
        dsimp only [σ_col]
        rw [hw_dist]
        exact div_self (by linarith [hr_col.1])
      dsimp only [ϑ, ϑ_in]
      simp only [hu_C₀, ↓reduceIte]
      rw [hσ_eq, mul_one, sub_add_cancel, hΘcol_1 (f_inv u) hw_sh, hfw]
    · dsimp only [ϑ]
      simp only [hu_C₀, ↓reduceIte]

  have hCont_ϑ : ContinuousOn ϑ (Set.Icc (0 : ℝ) 1 ×ˢ W₀) := by
    rw [hUnion_B]
    exact hCont_ϑ_B₁.union_of_isClosed hCont_ϑ_B₂ hClosed_B₁ hClosed_B₂
  have hϑ_1 : ∀ u ∈ W₀, ϑ (1, u) = modelTorusProj u := by
    intro u _
    by_cases hu_C₀ : u ∈ C₀
    · obtain ⟨hw_sh, hfw⟩ := hC₀_inv u hu_C₀
      dsimp only [ϑ, ϑ_in]
      simp only [hu_C₀, ↓reduceIte, sub_self, zero_mul, zero_add]
      rw [hΘcol_1 (f_inv u) hw_sh, hfw]
    · dsimp only [ϑ]
      simp only [hu_C₀, ↓reduceIte]
  have hϑ_out : ∀ u ∈ plTorusBdry (1 / 2), ϑ (0, u) = modelTorusProj u := by
    intro u hu
    have hu_not_C₀ : u ∉ C₀ := by
      rintro ⟨w, hw, rfl⟩
      have hlt : plTorusDist (f w) < 1 / 2 := hf_maps (hSub_Ssh_col hw)
      have heq : plTorusDist (f w) = 1 / 2 := hu
      linarith
    dsimp only [ϑ]
    simp only [hu_not_C₀, ↓reduceIte]
  have hϑ_in : ∀ v ∈ plTorusBdry (1 / 4), ϑ (0, f (T_bdry v)) = modelTorusProj v := by
    intro v hv
    let w : R3 := T_bdry v
    have hw_bdry : w ∈ plTorusBdry (1 / 4) := hT_maps hv
    have hw_dist : plTorusDist w = 1 / 4 := hw_bdry
    have hw_sh : w ∈ S_sh := ⟨le_of_eq hw_dist.symm, by linarith [hr_col.1]⟩
    have hfw_C₀ : f w ∈ C₀ := Set.mem_image_of_mem f hw_sh
    have hfinv_fw : f_inv (f w) = w := hf_left w (hSub_Ssh_col hw_sh)
    have hσ0 : σ_col w = 0 := by
      dsimp only [σ_col]
      rw [hw_dist, sub_self, zero_div]
    change ϑ (0, f w) = modelTorusProj v
    dsimp only [ϑ, ϑ_in]
    simp only [hfw_C₀, ↓reduceIte]
    rw [hfinv_fw, hσ0, mul_zero, add_zero, hΘcol_0 w hw_bdry]
    dsimp only [w]
    rw [hT_left v hv]

  
  let N₀ : Set R3 := f '' plSolidTorus (1 / 4)
  have hClosed_N₀ : IsClosed N₀ :=
    ((hCompactTorus (1 / 4) (by norm_num)).image_of_continuousOn
      (hf_cont.mono hSub_14_col)).isClosed
  let P_in_branch : R3 → R3 :=
    fun z => f (modelTorusParam (1 / 4) (modelTorusProj (f_inv z)))
  let P_out : R3 → R3 := fun z => if z ∈ N₀ then P_in_branch z else z

  have hN₀_inv : ∀ z ∈ N₀, f_inv z ∈ plSolidTorus (1 / 4) ∧ f (f_inv z) = z := by
    rintro z ⟨v, hv, rfl⟩
    rw [hf_left v (hSub_14_col hv)]
    exact ⟨hv, rfl⟩
  have hPout_id : ∀ u ∈ W₀, P_out u = u := by
    intro u hu
    by_cases hu_N₀ : u ∈ N₀
    · obtain ⟨hv_14, hfv⟩ := hN₀_inv u hu_N₀
      have hv_dist : plTorusDist (f_inv u) = 1 / 4 := by
        have hhi : plTorusDist (f_inv u) ≤ 1 / 4 := hv_14
        rcases lt_or_eq_of_le hhi with hlt | heq
        · exfalso
          have hmem : f (f_inv u) ∈ U_in :=
            Set.mem_image_of_mem f (show f_inv u ∈ plOpenSolidTorus (1 / 4) from hlt)
          rw [hfv] at hmem
          exact hu.2 hmem
        · exact heq
      have hv_punc : f_inv u ∈ U_punc := hSub_bdry14_punc hv_dist
      have hv_param : modelTorusParam (1 / 4) (modelTorusProj (f_inv u)) = f_inv u := by
        rw [← hv_dist]
        exact (hParam_proj (f_inv u) hv_punc).2
      dsimp only [P_out, P_in_branch]
      simp only [hu_N₀, ↓reduceIte]
      rw [hv_param, hfv]
    · dsimp only [P_out]
      simp only [hu_N₀, ↓reduceIte]
  have hMaps_Pout : Set.MapsTo P_out U_punc W₀ := by
    intro z hz
    by_cases hz_N₀ : z ∈ N₀
    · dsimp only [P_out, P_in_branch]
      simp only [hz_N₀, ↓reduceIte]
      have hq_bdry : modelTorusParam (1 / 4) (modelTorusProj (f_inv z)) ∈ plTorusBdry (1 / 4) :=
        hDist_param (1 / 4) ⟨by norm_num, by norm_num⟩ _
      exact hTin_sub_W₀ (Set.mem_image_of_mem f hq_bdry)
    · dsimp only [P_out]
      simp only [hz_N₀, ↓reduceIte]
      exact ⟨hz.1, fun hin => hz_N₀ (Set.image_mono hSub_open14_14 hin)⟩
  have hCont_Pout : ContinuousOn P_out U_punc := by
    let N' : Set U_punc := (Subtype.val : U_punc → R3) ⁻¹' N₀
    let W' : Set U_punc := (Subtype.val : U_punc → R3) ⁻¹' W₀
    have hClosed_N' : IsClosed N' := IsClosed.preimage continuous_subtype_val hClosed_N₀
    have hClosed_W' : IsClosed W' := IsClosed.preimage continuous_subtype_val hClosed_W₀
    have hUnion_NW' : (Set.univ : Set U_punc) = N' ∪ W' := by
      ext x
      simp only [N', W', Set.mem_univ, Set.mem_union, Set.mem_preimage, true_iff]
      by_cases hxin : x.1 ∈ U_in
      · exact Or.inl (Set.image_mono hSub_open14_14 hxin)
      · exact Or.inr ⟨x.2.1, hxin⟩
    have hMaps_finv_N' : Set.MapsTo (fun x : U_punc => f_inv x.1) N' U_punc := by
      intro x hx
      obtain ⟨hv_14, hfv⟩ := hN₀_inv x.1 hx
      refine ⟨show plTorusDist (f_inv x.1) ≤ 1 / 2 by
        have hle : plTorusDist (f_inv x.1) ≤ 1 / 4 := hv_14; linarith, ?_⟩
      intro hc
      apply x.2.2
      rw [← hfv, ← hf_core]
      exact Set.mem_image_of_mem f hc
    have hCont_finv_N' : ContinuousOn (fun x : U_punc => f_inv x.1) N' :=
      (hfinv_cont.mono (Set.image_mono hSub_14_col)).comp
        continuous_subtype_val.continuousOn (fun _ hx => hx)
    have hCont_proj_N' : ContinuousOn (fun x : U_punc => modelTorusProj (f_inv x.1)) N' :=
      hCont_proj.comp hCont_finv_N' hMaps_finv_N'
    have hCont_param_N' : ContinuousOn
        (fun x : U_punc => modelTorusParam (1 / 4) (modelTorusProj (f_inv x.1))) N' := by
      change ContinuousOn ((Function.uncurry modelTorusParam) ∘
        fun x : U_punc => ((1 / 4 : ℝ), modelTorusProj (f_inv x.1))) N'
      exact hCont_param.comp_continuousOn (continuousOn_const.prodMk hCont_proj_N')
    have hCont_Pin_N' : ContinuousOn (fun x : U_punc => P_in_branch x.1) N' :=
      hf_cont.comp hCont_param_N' (fun x _ =>
        hSub_bdry14_col (hDist_param (1 / 4) ⟨by norm_num, by norm_num⟩ _))
    have hCont_dom_N' : ContinuousOn (U_punc.domRestrict P_out) N' := by
      refine hCont_Pin_N'.congr ?_
      intro x hx
      change P_out x.1 = P_in_branch x.1
      dsimp only [P_out]
      simp only [show x.1 ∈ N₀ from hx, ↓reduceIte]
    have hCont_dom_W' : ContinuousOn (U_punc.domRestrict P_out) W' := by
      refine continuous_subtype_val.continuousOn.congr ?_
      intro x hx
      exact hPout_id x.1 hx
    have hCont_dom_univ : ContinuousOn (U_punc.domRestrict P_out) Set.univ := by
      rw [hUnion_NW']
      exact hCont_dom_N'.union_of_isClosed hCont_dom_W' hClosed_N' hClosed_W'
    exact continuousOn_iff_continuous_domRestrict.mpr (continuousOn_univ.mp hCont_dom_univ)

  let r_ray : ℝ × R3 → ℝ := fun p => (1 - p.1) * (1 / 2) + p.1 * plTorusDist p.2
  let ray : ℝ × R3 → R3 := fun p => modelTorusParam (r_ray p) (modelTorusProj p.2)
  let R_push : ℝ × R3 → R3 := fun p => P_out (ray p)

  have hCont_rray : Continuous r_ray :=
    ((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul (hCont_dist.comp continuous_snd))
  have hCont_ray_W₀ : ContinuousOn ray (Set.Icc (0 : ℝ) 1 ×ˢ W₀) := by
    change ContinuousOn ((Function.uncurry modelTorusParam) ∘
      fun p : ℝ × R3 => (r_ray p, modelTorusProj p.2)) (Set.Icc (0 : ℝ) 1 ×ˢ W₀)
    exact hCont_param.comp_continuousOn
      (hCont_rray.continuousOn.prodMk
        ((hCont_proj.mono hSub_W₀_punc).comp continuousOn_snd (fun _ hp => hp.2)))
  have hMaps_ray_W₀ : Set.MapsTo ray (Set.Icc (0 : ℝ) 1 ×ˢ W₀) U_punc := by
    rintro ⟨s, u⟩ ⟨⟨hs0, hs1⟩, hu⟩
    have hu_pos : 0 < plTorusDist u := (hParam_proj u (hSub_W₀_punc hu)).1
    have hu_le : plTorusDist u ≤ 1 / 2 := hu.1
    have hr_pos : 0 < r_ray (s, u) := by
      dsimp only [r_ray]
      nlinarith
    have hr_le : r_ray (s, u) ≤ 1 / 2 := by
      dsimp only [r_ray]
      nlinarith
    have hd : plTorusDist (ray (s, u)) = r_ray (s, u) :=
      hDist_param (r_ray (s, u)) ⟨le_of_lt hr_pos, by linarith⟩ (modelTorusProj u)
    refine ⟨show plTorusDist (ray (s, u)) ≤ 1 / 2 by linarith, ?_⟩
    intro hc
    rw [(hCore_iff _).mp hc] at hd
    linarith
  have hCont_Rpush : ContinuousOn R_push (Set.Icc (0 : ℝ) 1 ×ˢ W₀) :=
    hCont_Pout.comp hCont_ray_W₀ hMaps_ray_W₀
  have hMaps_Rpush : Set.MapsTo R_push (Set.Icc (0 : ℝ) 1 ×ˢ W₀) W₀ :=
    hMaps_Pout.comp hMaps_ray_W₀
  have hRpush_0 : ∀ u ∈ W₀, R_push (0, u) = modelTorusParam (1 / 2) (modelTorusProj u) := by
    intro u _
    have hr0 : r_ray (0, u) = 1 / 2 := by dsimp only [r_ray]; ring
    have hray0_bdry : modelTorusParam (1 / 2) (modelTorusProj u) ∈ plTorusBdry (1 / 2) :=
      hDist_param (1 / 2) ⟨by norm_num, by norm_num⟩ (modelTorusProj u)
    dsimp only [R_push, ray]
    rw [hr0]
    exact hPout_id _ (hBdry12_sub_W₀ hray0_bdry)
  have hRpush_1 : ∀ u ∈ W₀, R_push (1, u) = u := by
    intro u hu
    have hr1 : r_ray (1, u) = plTorusDist u := by dsimp only [r_ray]; ring
    dsimp only [R_push, ray]
    rw [hr1, (hParam_proj u (hSub_W₀_punc hu)).2, hPout_id u hu]

  
  let Φ₀ : R3 → R3 := fun u => modelTorusParam (r_map_0 u) (ϑ (0, u))
  let J₀ : R3 → R3 := fun u => modelTorusParam (1 / 2) (modelTorusProj u)
  let K₁₀ : ℝ × R3 → R3 := ray
  let K₂₀ : ℝ × R3 → R3 :=
    fun p => if p.1 ≤ 1 / 2 then modelTorusParam (1 / 2) (ϑ (2 * p.1, p.2)) else R_push (2 * p.1 - 1, p.2)

  have hDist_Φ₀ : ∀ u : R3, plTorusDist (Φ₀ u) = r_map_0 u := by
    intro u
    rcases hBounds_rmap u with ⟨hlo, hhi⟩
    exact hDist_param (r_map_0 u) ⟨by linarith, by linarith⟩ (ϑ (0, u))
  have hΦ₀_out : ∀ u ∈ plTorusBdry (1 / 2), Φ₀ u = u := by
    intro u hu
    dsimp only [Φ₀]
    rw [(hRmap_out u).mpr hu, hϑ_out u hu]
    have hu_dist : plTorusDist u = 1 / 2 := hu
    rw [← hu_dist]
    exact (hParam_proj u (hSub_bdry12_punc hu)).2
  have hJ₀_bdry : ∀ u : R3, J₀ u ∈ plTorusBdry (1 / 2) :=
    fun u => hDist_param (1 / 2) ⟨by norm_num, by norm_num⟩ (modelTorusProj u)

  refine ⟨Φ₀, J₀, K₁₀, K₂₀, ?_, ?_, ?_, ?_, hΦ₀_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    have hCont_ϑ0 : ContinuousOn (fun u : R3 => ϑ (0, u)) W₀ :=
      hCont_ϑ.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hu => ⟨⟨by norm_num, by norm_num⟩, hu⟩)
    change ContinuousOn ((Function.uncurry modelTorusParam) ∘
      fun u : R3 => (r_map_0 u, ϑ (0, u))) W₀
    exact hCont_param.comp_continuousOn (hCont_rmap.continuousOn.prodMk hCont_ϑ0)
  · 
    intro u _
    change 1 / 4 ≤ plTorusDist (Φ₀ u) ∧ plTorusDist (Φ₀ u) ≤ 1 / 2
    rw [hDist_Φ₀ u]
    exact hBounds_rmap u
  · 
    intro u _
    change plTorusDist (Φ₀ u) = 1 / 2 ↔ u ∈ plTorusBdry (1 / 2)
    rw [hDist_Φ₀ u]
    exact hRmap_out u
  · 
    intro u _
    change plTorusDist (Φ₀ u) = 1 / 4 ↔ u ∈ f '' plTorusBdry (1 / 4)
    rw [hDist_Φ₀ u]
    exact hRmap_in u
  · 
    intro v hv
    have hTv_bdry : T_bdry v ∈ plTorusBdry (1 / 4) := hT_maps hv
    have hfTv_in : f (T_bdry v) ∈ T_in := Set.mem_image_of_mem f hTv_bdry
    dsimp only [Φ₀]
    rw [(hRmap_in _).mpr hfTv_in, hϑ_in v hv]
    have hv_dist : plTorusDist v = 1 / 4 := hv
    rw [← hv_dist]
    exact (hParam_proj v (hSub_bdry14_punc hv)).2
  · 
    change ContinuousOn ((Function.uncurry modelTorusParam) ∘
      fun u : R3 => ((1 / 2 : ℝ), modelTorusProj u)) (plTorusShell (1 / 4) (1 / 2))
    exact hCont_param.comp_continuousOn
      (continuousOn_const.prodMk (hCont_proj.mono hSub_shell_punc))
  · 
    intro u _
    exact hBdry12_sub_W₀ (hJ₀_bdry u)
  · 
    change ContinuousOn ((Function.uncurry modelTorusParam) ∘
      fun p : ℝ × R3 => (r_ray p, modelTorusProj p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ plTorusShell (1 / 4) (1 / 2))
    exact hCont_param.comp_continuousOn
      (hCont_rray.continuousOn.prodMk
        ((hCont_proj.mono hSub_shell_punc).comp continuousOn_snd (fun _ hp => hp.2)))
  · 
    rintro t ⟨ht0, ht1⟩ u ⟨hu_lo, hu_hi⟩
    have hr_lo : 1 / 4 ≤ r_ray (t, u) := by dsimp only [r_ray]; nlinarith
    have hr_hi : r_ray (t, u) ≤ 1 / 2 := by dsimp only [r_ray]; nlinarith
    change 1 / 4 ≤ plTorusDist (ray (t, u)) ∧ plTorusDist (ray (t, u)) ≤ 1 / 2
    rw [hDist_param (r_ray (t, u)) ⟨by linarith, by linarith⟩ (modelTorusProj u)]
    exact ⟨hr_lo, hr_hi⟩
  · 
    intro u hu
    refine ⟨?_, ?_⟩
    · have hr0 : r_ray (0, u) = 1 / 2 := by dsimp only [r_ray]; ring
      dsimp only [K₁₀, ray]
      rw [hr0]
      exact (hΦ₀_out (J₀ u) (hJ₀_bdry u)).symm
    · have hr1 : r_ray (1, u) = plTorusDist u := by dsimp only [r_ray]; ring
      dsimp only [K₁₀, ray]
      rw [hr1, (hParam_proj u (hSub_shell_punc hu)).2]
  · 
    let D₁ : Set (ℝ × R3) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ W₀
    let D₂ : Set (ℝ × R3) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ W₀
    have hClosed_D₁ : IsClosed D₁ := isClosed_Icc.prod hClosed_W₀
    have hClosed_D₂ : IsClosed D₂ := isClosed_Icc.prod hClosed_W₀
    have hUnion_D : Set.Icc (0 : ℝ) 1 ×ˢ W₀ = D₁ ∪ D₂ := by
      ext ⟨t, u⟩
      simp only [D₁, D₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨h0, h1⟩, hu⟩
        rcases le_total t (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨h0, hle⟩, hu⟩
        · exact Or.inr ⟨⟨hge, h1⟩, hu⟩
      · rintro (⟨⟨h0, hle⟩, hu⟩ | ⟨⟨hge, h1⟩, hu⟩)
        · exact ⟨⟨h0, by linarith⟩, hu⟩
        · exact ⟨⟨by linarith, h1⟩, hu⟩
    have hCont_ϑ2t : ContinuousOn (fun p : ℝ × R3 => ϑ (2 * p.1, p.2)) D₁ :=
      hCont_ϑ.comp ((continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd)
        (fun ⟨t, u⟩ ⟨⟨ht0, ht12⟩, hu⟩ => ⟨⟨by linarith, by linarith⟩, hu⟩)
    have hCont_K₂₀_b1 : ContinuousOn
        (fun p : ℝ × R3 => modelTorusParam (1 / 2) (ϑ (2 * p.1, p.2))) D₁ := by
      change ContinuousOn ((Function.uncurry modelTorusParam) ∘
        fun p : ℝ × R3 => ((1 / 2 : ℝ), ϑ (2 * p.1, p.2))) D₁
      exact hCont_param.comp_continuousOn (continuousOn_const.prodMk hCont_ϑ2t)
    have hCont_K₂₀_D₁ : ContinuousOn K₂₀ D₁ := by
      refine hCont_K₂₀_b1.congr ?_
      rintro ⟨t, u⟩ ⟨⟨_, hle⟩, _⟩
      dsimp only [K₂₀]
      simp only [hle, ↓reduceIte]
    have hCont_K₂₀_b2 : ContinuousOn
        (fun p : ℝ × R3 => R_push (2 * p.1 - 1, p.2)) D₂ :=
      hCont_Rpush.comp
        (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).prodMk continuousOn_snd)
        (fun ⟨t, u⟩ ⟨⟨ht12, ht1⟩, hu⟩ => ⟨⟨by linarith, by linarith⟩, hu⟩)
    have hCont_K₂₀_D₂ : ContinuousOn K₂₀ D₂ := by
      refine hCont_K₂₀_b2.congr ?_
      rintro ⟨t, u⟩ ⟨⟨hge, _⟩, hu⟩
      by_cases hle : t ≤ 1 / 2
      · have ht_eq : t = 1 / 2 := le_antisymm hle hge
        subst ht_eq
        dsimp only [K₂₀]
        simp only [le_rfl, ↓reduceIte]
        have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        rw [h0, h1, hϑ_1 u hu, hRpush_0 u hu]
      · dsimp only [K₂₀]
        simp only [hle, ↓reduceIte]
    rw [hUnion_D]
    exact hCont_K₂₀_D₁.union_of_isClosed hCont_K₂₀_D₂ hClosed_D₁ hClosed_D₂
  · 
    rintro t ⟨ht0, ht1⟩ u hu
    by_cases hle : t ≤ 1 / 2
    · dsimp only [K₂₀]
      simp only [hle, ↓reduceIte]
      exact hBdry12_sub_W₀ (hDist_param (1 / 2) ⟨by norm_num, by norm_num⟩ _)
    · dsimp only [K₂₀]
      simp only [hle, ↓reduceIte]
      exact hMaps_Rpush ⟨⟨by linarith, by linarith⟩, hu⟩
  · 
    intro u hu
    refine ⟨?_, ?_⟩
    · have hle0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      dsimp only [K₂₀, J₀, Φ₀]
      simp only [hle0, ↓reduceIte, mul_zero]
      rcases hBounds_rmap u with ⟨hlo, hhi⟩
      rw [hProj_param (r_map_0 u) ⟨by linarith, by linarith⟩ (ϑ (0, u))]
    · have hnle1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      dsimp only [K₂₀]
      simp only [hnle1, ↓reduceIte]
      have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
      rw [h1, hRpush_1 u hu]

