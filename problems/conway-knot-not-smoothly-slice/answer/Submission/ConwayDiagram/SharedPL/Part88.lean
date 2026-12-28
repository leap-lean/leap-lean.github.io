import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cap_seam_perim_sort_and_bdry_cycle_dichotomy (E_Δ : R3 → R3) (c₂ : ℝ) (V_pin : List R3)
    (B_seam : List (R3 × R3))
    (hc₂ : c₂ = 1 ∨ c₂ = -1)
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hSeam : sreIsCapSeamEdges E_Δ c₂ V_pin B_seam) :
    ∃ (U_cap Q_cap : List R3),
      4 ≤ U_cap.length ∧
      U_cap.Nodup ∧
      (∀ u ∈ U_cap, u ∈ sreCubeCapBdry c₂) ∧
      List.Pairwise (· < ·) (U_cap.map srePerimCoord) ∧
      (∀ c : R3, (c 0 = 1 ∨ c 0 = -1) → (c 1 = 1 ∨ c 1 = -1) → c 2 = c₂ → c ∈ U_cap) ∧
      (∀ u ∈ V_pin, u ∈ sreCubeCapBdry c₂ → u ∈ U_cap) ∧
      (∀ B : List (R3 × R3),
        B.Nodup →
        (∀ e ∈ B, e.1 ∈ U_cap ∧ e.2 ∈ U_cap ∧ e.1 ≠ e.2 ∧
          segment ℝ e.1 e.2 ⊆ sreCubeCapBdry c₂ ∧
          (∀ w ∈ U_cap, w ∉ openSegment ℝ e.1 e.2) ∧
          (e.2, e.1) ∉ B) →
        (∀ z ∈ sreCubeCapBdry c₂, ∃ e ∈ B, z ∈ segment ℝ e.1 e.2) →
        (∀ e₁ ∈ B, ∀ e₂ ∈ B, (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂)) →
        B.Perm (compCycEdges U_cap) ∨ B.Perm (compRevCycEdges U_cap)) ∧
      (Q_cap = U_cap.map E_Δ ∨ Q_cap = sreRevCycle (U_cap.map E_Δ)) ∧
      3 ≤ Q_cap.length ∧
      Q_cap.Nodup ∧
      B_seam.Perm (compRevCycEdges Q_cap) ∧
      (((compCycEdges (U_cap.map E_Δ)).Perm (compCycEdges Q_cap) ∨
        (compCycEdges (U_cap.map E_Δ)).Perm (compRevCycEdges Q_cap)) ∧
       ((compRevCycEdges (U_cap.map E_Δ)).Perm (compCycEdges Q_cap) ∨
        (compRevCycEdges (U_cap.map E_Δ)).Perm (compRevCycEdges Q_cap))) :=
by
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hGetEq : ∀ (L : List R3) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    intro L i j hi hj hij
    subst hij
    rfl

  have hc₂_abs : |c₂| = 1 := by
    rcases hc₂ with rfl | rfl <;> norm_num

  
  let Ψ : ℝ → R3 := fun u =>
    if u < 2 then BraidClosure.mkR3 1 (-1 + u) c₂
    else if u < 4 then BraidClosure.mkR3 (3 - u) 1 c₂
    else if u < 6 then BraidClosure.mkR3 (-1) (5 - u) c₂
    else BraidClosure.mkR3 (-7 + u) (-1) c₂

  have hBdryMk : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → max (|a|) (|b|) = 1 →
      BraidClosure.mkR3 a b c₂ ∈ sreCubeCapBdry c₂ := by
    intro a b ha hb hm
    refine ⟨fun i => ?_, hm, rfl⟩
    fin_cases i
    · change |a| ≤ 1; exact ha
    · change |b| ≤ 1; exact hb
    · change |c₂| ≤ 1; exact le_of_eq hc₂_abs

  have hΨ_side0 : ∀ u ∈ Set.Icc (0 : ℝ) 2, Ψ u = BraidClosure.mkR3 1 (-1 + u) c₂ := by
    rintro u ⟨_, hu2⟩
    dsimp only [Ψ]
    rcases lt_or_eq_of_le hu2 with hlt | rfl
    · rw [if_pos hlt]
    · rw [if_neg (by norm_num), if_pos (by norm_num)]
      exact hR3_ext (by change (3 : ℝ) - 2 = 1; norm_num)
        (by change (1 : ℝ) = -1 + 2; norm_num) rfl

  have hΨ_side1 : ∀ u ∈ Set.Icc (2 : ℝ) 4, Ψ u = BraidClosure.mkR3 (3 - u) 1 c₂ := by
    rintro u ⟨hu2, hu4⟩
    dsimp only [Ψ]
    rw [if_neg (by linarith)]
    rcases lt_or_eq_of_le hu4 with hlt | rfl
    · rw [if_pos hlt]
    · rw [if_neg (by norm_num), if_pos (by norm_num)]
      exact hR3_ext (by change (-1 : ℝ) = 3 - 4; norm_num)
        (by change (5 : ℝ) - 4 = 1; norm_num) rfl

  have hΨ_side2 : ∀ u ∈ Set.Icc (4 : ℝ) 6, Ψ u = BraidClosure.mkR3 (-1) (5 - u) c₂ := by
    rintro u ⟨hu4, hu6⟩
    dsimp only [Ψ]
    rw [if_neg (by linarith), if_neg (by linarith)]
    rcases lt_or_eq_of_le hu6 with hlt | rfl
    · rw [if_pos hlt]
    · rw [if_neg (by norm_num)]
      exact hR3_ext (by change (-7 : ℝ) + 6 = -1; norm_num)
        (by change (-1 : ℝ) = 5 - 6; norm_num) rfl

  have hΨ_side3 : ∀ u ∈ Set.Icc (6 : ℝ) 8, Ψ u = BraidClosure.mkR3 (-7 + u) (-1) c₂ := by
    rintro u ⟨hu6, _⟩
    dsimp only [Ψ]
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]

  have hConvIcc : ∀ {lo hi a b α : ℝ},
      a ∈ Set.Icc lo hi → b ∈ Set.Icc lo hi → α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) * a + α * b ∈ Set.Icc lo hi := by
    rintro lo hi a b α ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ⟨hα0, hα1⟩
    have h1α : 0 ≤ 1 - α := by linarith
    refine ⟨?_, ?_⟩
    · calc lo = (1 - α) * lo + α * lo := by ring
        _ ≤ (1 - α) * a + α * b :=
          add_le_add (mul_le_mul_of_nonneg_left ha0 h1α) (mul_le_mul_of_nonneg_left hb0 hα0)
    · calc (1 - α) * a + α * b
          ≤ (1 - α) * hi + α * hi :=
            add_le_add (mul_le_mul_of_nonneg_left ha1 h1α) (mul_le_mul_of_nonneg_left hb1 hα0)
        _ = hi := by ring

  have hΨ_aff : ∀ {a b α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      ((a ∈ Set.Icc (0 : ℝ) 2 ∧ b ∈ Set.Icc (0 : ℝ) 2) ∨
       (a ∈ Set.Icc (2 : ℝ) 4 ∧ b ∈ Set.Icc (2 : ℝ) 4) ∨
       (a ∈ Set.Icc (4 : ℝ) 6 ∧ b ∈ Set.Icc (4 : ℝ) 6) ∨
       (a ∈ Set.Icc (6 : ℝ) 8 ∧ b ∈ Set.Icc (6 : ℝ) 8)) →
      Ψ ((1 - α) * a + α * b) = (1 - α) • Ψ a + α • Ψ b := by
    rintro a b α hα (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have hab := hConvIcc ha hb hα
      rw [hΨ_side0 a ha, hΨ_side0 b hb, hΨ_side0 _ hab]
      exact hR3_ext (by change (1 : ℝ) = (1 - α) * 1 + α * 1; ring)
        (by change -1 + ((1 - α) * a + α * b) = (1 - α) * (-1 + a) + α * (-1 + b); ring)
        (by change c₂ = (1 - α) * c₂ + α * c₂; ring)
    · have hab := hConvIcc ha hb hα
      rw [hΨ_side1 a ha, hΨ_side1 b hb, hΨ_side1 _ hab]
      exact hR3_ext
        (by change 3 - ((1 - α) * a + α * b) = (1 - α) * (3 - a) + α * (3 - b); ring)
        (by change (1 : ℝ) = (1 - α) * 1 + α * 1; ring)
        (by change c₂ = (1 - α) * c₂ + α * c₂; ring)
    · have hab := hConvIcc ha hb hα
      rw [hΨ_side2 a ha, hΨ_side2 b hb, hΨ_side2 _ hab]
      exact hR3_ext (by change (-1 : ℝ) = (1 - α) * (-1) + α * (-1); ring)
        (by change 5 - ((1 - α) * a + α * b) = (1 - α) * (5 - a) + α * (5 - b); ring)
        (by change c₂ = (1 - α) * c₂ + α * c₂; ring)
    · have hab := hConvIcc ha hb hα
      rw [hΨ_side3 a ha, hΨ_side3 b hb, hΨ_side3 _ hab]
      exact hR3_ext
        (by change -7 + ((1 - α) * a + α * b) = (1 - α) * (-7 + a) + α * (-7 + b); ring)
        (by change (-1 : ℝ) = (1 - α) * (-1) + α * (-1); ring)
        (by change c₂ = (1 - α) * c₂ + α * c₂; ring)

  have hΨ_left : ∀ u : ℝ, 0 ≤ u → u < 8 →
      Ψ u ∈ sreCubeCapBdry c₂ ∧ srePerimCoord (Ψ u) = u := by
    intro u hu0 hu8
    by_cases h2 : u < 2
    · dsimp only [Ψ]
      rw [if_pos h2]
      have hb : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨hBdryMk 1 (-1 + u) (by norm_num) hb (by rw [abs_one]; exact max_eq_left hb), ?_⟩
      dsimp only [srePerimCoord]
      have hB1 : (BraidClosure.mkR3 1 (-1 + u) c₂) 0 = 1 ∧
          (BraidClosure.mkR3 1 (-1 + u) c₂) 1 < 1 :=
        ⟨rfl, by change -1 + u < 1; linarith⟩
      rw [if_pos hB1]
      change 1 + (-1 + u) = u
      ring
    · by_cases h4 : u < 4
      · dsimp only [Ψ]
        rw [if_neg h2, if_pos h4]
        have ha : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine ⟨hBdryMk (3 - u) 1 ha (by norm_num) (by rw [abs_one]; exact max_eq_right ha), ?_⟩
        dsimp only [srePerimCoord]
        have hnB1 : ¬ ((BraidClosure.mkR3 (3 - u) 1 c₂) 0 = 1 ∧
            (BraidClosure.mkR3 (3 - u) 1 c₂) 1 < 1) :=
          fun h => lt_irrefl (1 : ℝ) h.2
        have hB2 : (BraidClosure.mkR3 (3 - u) 1 c₂) 1 = 1 ∧
            -1 < (BraidClosure.mkR3 (3 - u) 1 c₂) 0 :=
          ⟨rfl, by change -1 < 3 - u; linarith⟩
        rw [if_neg hnB1, if_pos hB2]
        change 3 - (3 - u) = u
        ring
      · by_cases h6 : u < 6
        · dsimp only [Ψ]
          rw [if_neg h2, if_neg h4, if_pos h6]
          have hb : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨hBdryMk (-1) (5 - u) (by norm_num) hb
            (by rw [abs_neg, abs_one]; exact max_eq_left hb), ?_⟩
          dsimp only [srePerimCoord]
          have hnB1 : ¬ ((BraidClosure.mkR3 (-1) (5 - u) c₂) 0 = 1 ∧
              (BraidClosure.mkR3 (-1) (5 - u) c₂) 1 < 1) := by
            rintro ⟨h, _⟩; change (-1 : ℝ) = 1 at h; norm_num at h
          have hnB2 : ¬ ((BraidClosure.mkR3 (-1) (5 - u) c₂) 1 = 1 ∧
              -1 < (BraidClosure.mkR3 (-1) (5 - u) c₂) 0) :=
            fun h => lt_irrefl (-1 : ℝ) h.2
          have hB3 : (BraidClosure.mkR3 (-1) (5 - u) c₂) 0 = -1 ∧
              -1 < (BraidClosure.mkR3 (-1) (5 - u) c₂) 1 :=
            ⟨rfl, by change -1 < 5 - u; linarith⟩
          rw [if_neg hnB1, if_neg hnB2, if_pos hB3]
          change 5 - (5 - u) = u
          ring
        · dsimp only [Ψ]
          rw [if_neg h2, if_neg h4, if_neg h6]
          have ha : |-7 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨hBdryMk (-7 + u) (-1) ha (by norm_num)
            (by rw [abs_neg, abs_one]; exact max_eq_right ha), ?_⟩
          dsimp only [srePerimCoord]
          have hnB1 : ¬ ((BraidClosure.mkR3 (-7 + u) (-1) c₂) 0 = 1 ∧
              (BraidClosure.mkR3 (-7 + u) (-1) c₂) 1 < 1) := by
            rintro ⟨h, _⟩; change -7 + u = 1 at h; linarith
          have hnB2 : ¬ ((BraidClosure.mkR3 (-7 + u) (-1) c₂) 1 = 1 ∧
              -1 < (BraidClosure.mkR3 (-7 + u) (-1) c₂) 0) := by
            rintro ⟨h, _⟩; change (-1 : ℝ) = 1 at h; norm_num at h
          have hnB3 : ¬ ((BraidClosure.mkR3 (-7 + u) (-1) c₂) 0 = -1 ∧
              -1 < (BraidClosure.mkR3 (-7 + u) (-1) c₂) 1) :=
            fun h => lt_irrefl (-1 : ℝ) h.2
          rw [if_neg hnB1, if_neg hnB2, if_neg hnB3]
          change 7 + (-7 + u) = u
          ring

  have hPerim_inv : ∀ x ∈ sreCubeCapBdry c₂,
      0 ≤ srePerimCoord x ∧ srePerimCoord x < 8 ∧ Ψ (srePerimCoord x) = x := by
    rintro x ⟨hx_cube, hx_max, hx2⟩
    rcases abs_le.mp (hx_cube 0) with ⟨hx0_lo, hx0_hi⟩
    rcases abs_le.mp (hx_cube 1) with ⟨hx1_lo, hx1_hi⟩
    dsimp only [srePerimCoord]
    by_cases hB1 : x 0 = 1 ∧ x 1 < 1
    · rw [if_pos hB1]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hΨ_side0 (1 + x 1) ⟨by linarith, by linarith⟩]
      exact hR3_ext hB1.1.symm (by change -1 + (1 + x 1) = x 1; ring) hx2.symm
    · rw [if_neg hB1]
      by_cases hB2 : x 1 = 1 ∧ -1 < x 0
      · rw [if_pos hB2]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [hΨ_side1 (3 - x 0) ⟨by linarith, by linarith⟩]
        exact hR3_ext (by change 3 - (3 - x 0) = x 0; ring) hB2.1.symm hx2.symm
      · rw [if_neg hB2]
        by_cases hB3 : x 0 = -1 ∧ -1 < x 1
        · rw [if_pos hB3]
          refine ⟨by linarith, by linarith, ?_⟩
          rw [hΨ_side2 (5 - x 1) ⟨by linarith, by linarith⟩]
          exact hR3_ext hB3.1.symm (by change 5 - (5 - x 1) = x 1; ring) hx2.symm
        · rw [if_neg hB3]
          have hx0_lt1 : x 0 < 1 := by
            rcases lt_or_eq_of_le hx0_hi with hlt | heq
            · exact hlt
            · exfalso
              rcases lt_or_eq_of_le hx1_hi with h1lt | h1eq
              · exact hB1 ⟨heq, h1lt⟩
              · exact hB2 ⟨h1eq, by linarith⟩
          have hx1_lt1 : x 1 < 1 := by
            rcases lt_or_eq_of_le hx1_hi with hlt | heq
            · exact hlt
            · exfalso
              rcases lt_or_eq_of_le hx0_lo with h0gt | h0eq
              · exact hB2 ⟨heq, h0gt⟩
              · exact hB3 ⟨h0eq.symm, by linarith⟩
          have hx1_eq : x 1 = -1 := by
            rcases max_choice (|x 0|) (|x 1|) with hm0 | hm1
            · rw [hm0] at hx_max
              rcases eq_or_eq_neg_of_abs_eq hx_max with h0p | h0n
              · linarith
              · rcases lt_or_eq_of_le hx1_lo with h1gt | h1eq
                · exact False.elim (hB3 ⟨h0n, h1gt⟩)
                · exact h1eq.symm
            · rw [hm1] at hx_max
              rcases eq_or_eq_neg_of_abs_eq hx_max with h1p | h1n
              · linarith
              · exact h1n
          refine ⟨by linarith, by linarith, ?_⟩
          rw [hΨ_side3 (7 + x 0) ⟨by linarith, by linarith⟩]
          exact hR3_ext (by change -7 + (7 + x 0) = x 0; ring) hx1_eq.symm hx2.symm

  have hPerim_inj : ∀ {x y : R3}, x ∈ sreCubeCapBdry c₂ → y ∈ sreCubeCapBdry c₂ →
      srePerimCoord x = srePerimCoord y → x = y := by
    intro x y hx hy hEq
    calc x = Ψ (srePerimCoord x) := ((hPerim_inv x hx).2.2).symm
      _ = Ψ (srePerimCoord y) := by rw [hEq]
      _ = y := (hPerim_inv y hy).2.2

  have hPerim_east : ∀ {x : R3}, x ∈ sreCubeCapBdry c₂ → x 0 = 1 →
      srePerimCoord x = 1 + x 1 := by
    intro x hx hx0
    have hx1_hi : x 1 ≤ 1 := (abs_le.mp (hx.1 1)).2
    dsimp only [srePerimCoord]
    rcases lt_or_eq_of_le hx1_hi with h1lt | h1eq
    · rw [if_pos ⟨hx0, h1lt⟩]
    · rw [if_neg (by rintro ⟨_, h2⟩; linarith),
        if_pos ⟨h1eq, by linarith⟩, hx0, h1eq]
      norm_num

  have hPerim_north : ∀ {x : R3}, x ∈ sreCubeCapBdry c₂ → x 1 = 1 →
      srePerimCoord x = 3 - x 0 := by
    intro x hx hx1
    have hx0_lo : -1 ≤ x 0 := (abs_le.mp (hx.1 0)).1
    dsimp only [srePerimCoord]
    rw [if_neg (by rintro ⟨_, h2⟩; linarith)]
    rcases lt_or_eq_of_le hx0_lo with h0gt | h0eq
    · rw [if_pos ⟨hx1, h0gt⟩]
    · rw [if_neg (fun h => ne_of_lt h.2 h0eq),
        if_pos ⟨h0eq.symm, by linarith⟩, ← h0eq, hx1]
      norm_num

  have hPerim_west : ∀ {x : R3}, x ∈ sreCubeCapBdry c₂ → x 0 = -1 →
      srePerimCoord x = 5 - x 1 := by
    intro x hx hx0
    have hx1_lo : -1 ≤ x 1 := (abs_le.mp (hx.1 1)).1
    dsimp only [srePerimCoord]
    rw [if_neg (by rintro ⟨h, _⟩; linarith), if_neg (by rintro ⟨_, h2⟩; linarith)]
    rcases lt_or_eq_of_le hx1_lo with h1gt | h1eq
    · rw [if_pos ⟨hx0, h1gt⟩]
    · rw [if_neg (fun h => ne_of_lt h.2 h1eq), hx0, ← h1eq]
      norm_num

  have hPerim_south : ∀ {x : R3}, x 1 = -1 → x 0 < 1 →
      srePerimCoord x = 7 + x 0 := by
    intro x hx1 hx0
    dsimp only [srePerimCoord]
    rw [if_neg (fun h => ne_of_lt hx0 h.1),
      if_neg (by rintro ⟨h, _⟩; linarith),
      if_neg (by rintro ⟨_, h2⟩; linarith)]

  have hCommonSide : ∀ {u v : R3}, u ∈ sreCubeCapBdry c₂ → v ∈ sreCubeCapBdry c₂ →
      segment ℝ u v ⊆ sreCubeCapBdry c₂ →
      (u 0 = 1 ∧ v 0 = 1) ∨ (u 1 = 1 ∧ v 1 = 1) ∨
      (u 0 = -1 ∧ v 0 = -1) ∨ (u 1 = -1 ∧ v 1 = -1) := by
    intro u v hu hv hseg
    rcases abs_le.mp (hu.1 0) with ⟨hu0_lo, hu0_hi⟩
    rcases abs_le.mp (hu.1 1) with ⟨hu1_lo, hu1_hi⟩
    rcases abs_le.mp (hv.1 0) with ⟨hv0_lo, hv0_hi⟩
    rcases abs_le.mp (hv.1 1) with ⟨hv1_lo, hv1_hi⟩
    let q : R3 := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hq_seg : q ∈ segment ℝ u v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hq_max : max (|q 0|) (|q 1|) = 1 := (hseg hq_seg).2.1
    have hq0 : q 0 = (1 / 2 : ℝ) * u 0 + (1 / 2 : ℝ) * v 0 := rfl
    have hq1 : q 1 = (1 / 2 : ℝ) * u 1 + (1 / 2 : ℝ) * v 1 := rfl
    rcases max_choice (|q 0|) (|q 1|) with hm0 | hm1
    · rw [hm0] at hq_max
      rcases eq_or_eq_neg_of_abs_eq hq_max with h0p | h0n
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · rw [hm1] at hq_max
      rcases eq_or_eq_neg_of_abs_eq hq_max with h1p | h1n
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

  
  letI : DecidableEq R3 := Classical.decEq R3
  obtain ⟨hNodup_Bs, hMem_Bs, hCov_Bs, hInter_Bs, hDeg_Bs, hSucc_Bs, hPin_Bs⟩ := hSeam

  let invE : R3 → R3 := Function.invFunOn E_Δ (closedCube3 1)
  have hLeftInv : ∀ x ∈ closedCube3 1, invE (E_Δ x) = x :=
    fun x hx => Set.InjOn.leftInvOn_invFunOn hInj_E hx

  let pullEdge : R3 × R3 → R3 × R3 := fun e => (invE e.1, invE e.2)
  let pushEdge : R3 × R3 → R3 × R3 := fun d => (E_Δ d.1, E_Δ d.2)
  let B_dom : List (R3 × R3) := B_seam.map pullEdge

  have hPull_Bs : ∀ e ∈ B_seam,
      let d := pullEdge e
      d.1 ∈ sreCubeCapBdry c₂ ∧ d.2 ∈ sreCubeCapBdry c₂ ∧
      d.1 ≠ d.2 ∧ segment ℝ d.1 d.2 ⊆ sreCubeCapBdry c₂ ∧
      pushEdge d = e ∧ E_Δ '' segment ℝ d.1 d.2 = segment ℝ e.1 e.2 := by
    intro e he
    obtain ⟨u, hu, v, hv, huv_ne, hseg, he_eq, himg⟩ := hMem_Bs e he
    have hd1 : (pullEdge e).1 = u := by
      dsimp only [pullEdge]; rw [he_eq]; exact hLeftInv u hu.1
    have hd2 : (pullEdge e).2 = v := by
      dsimp only [pullEdge]; rw [he_eq]; exact hLeftInv v hv.1
    have hpush : pushEdge (pullEdge e) = e := by
      dsimp only [pushEdge]
      rw [hd1, hd2, he_eq]
    dsimp only
    rw [hd1, hd2]
    exact ⟨hu, hv, huv_ne, hseg, hpush, himg⟩

  have hDom_spec : ∀ d ∈ B_dom,
      d.1 ∈ sreCubeCapBdry c₂ ∧ d.2 ∈ sreCubeCapBdry c₂ ∧
      d.1 ≠ d.2 ∧ segment ℝ d.1 d.2 ⊆ sreCubeCapBdry c₂ ∧
      pushEdge d ∈ B_seam ∧
      E_Δ '' segment ℝ d.1 d.2 = segment ℝ (E_Δ d.1) (E_Δ d.2) := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
    obtain ⟨h1, h2, hne, hseg, hpush, himg⟩ := hPull_Bs e he
    have he_mem : pushEdge (pullEdge e) ∈ B_seam := hpush.symm ▸ he
    have himg' : E_Δ '' segment ℝ (pullEdge e).1 (pullEdge e).2 =
        segment ℝ (E_Δ (pullEdge e).1) (E_Δ (pullEdge e).2) := by
      calc E_Δ '' segment ℝ (pullEdge e).1 (pullEdge e).2
          = segment ℝ e.1 e.2 := himg
        _ = segment ℝ (pushEdge (pullEdge e)).1 (pushEdge (pullEdge e)).2 := by rw [hpush]
    exact ⟨h1, h2, hne, hseg, he_mem, himg'⟩

  have hPush_inj : ∀ {d₁ d₂ : R3 × R3}, d₁ ∈ B_dom → d₂ ∈ B_dom →
      pushEdge d₁ = pushEdge d₂ → d₁ = d₂ := by
    intro d₁ d₂ hd₁ hd₂ hEq
    have h1 : E_Δ d₁.1 = E_Δ d₂.1 := congrArg Prod.fst hEq
    have h2 : E_Δ d₁.2 = E_Δ d₂.2 := congrArg Prod.snd hEq
    exact Prod.ext
      (hInj_E (hDom_spec d₁ hd₁).1.1 (hDom_spec d₂ hd₂).1.1 h1)
      (hInj_E (hDom_spec d₁ hd₁).2.1.1 (hDom_spec d₂ hd₂).2.1.1 h2)

  have hMap_Bs : B_seam = B_dom.map pushEdge := by
    dsimp only [B_dom]
    rw [List.map_map]
    symm
    calc List.map (pushEdge ∘ pullEdge) B_seam
        = List.map id B_seam :=
          List.map_congr_left (fun e he => (hPull_Bs e he).2.2.2.2.1)
      _ = B_seam := List.map_id B_seam

  have hNodup_Bd : B_dom.Nodup :=
    List.Nodup.of_map pushEdge (hMap_Bs ▸ hNodup_Bs)

  let V_dom : Finset R3 := (B_dom.map Prod.fst).toFinset
  let S_coords : Finset ℝ := V_dom.image srePerimCoord
  let L_coords : List ℝ := S_coords.sort (· ≤ ·)
  let U_cap : List R3 := L_coords.map Ψ

  have hVdom_bdry : ∀ w ∈ V_dom, w ∈ sreCubeCapBdry c₂ := by
    intro w hw
    rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨d, hd, rfl⟩
    exact (hDom_spec d hd).1

  have hLcoords_range : ∀ s ∈ L_coords, 0 ≤ s ∧ s < 8 := by
    intro s hs
    have hs_S : s ∈ S_coords := (Finset.mem_sort (· ≤ ·)).mp hs
    rcases Finset.mem_image.mp hs_S with ⟨w, hw, rfl⟩
    have hp := hPerim_inv w (hVdom_bdry w hw)
    exact ⟨hp.1, hp.2.1⟩

  have hMem_U : ∀ u ∈ U_cap, u ∈ sreCubeCapBdry c₂ := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨s, hs, rfl⟩
    obtain ⟨hs0, hs8⟩ := hLcoords_range s hs
    exact (hΨ_left s hs0 hs8).1

  have hMap_perim_U : U_cap.map srePerimCoord = L_coords := by
    dsimp only [U_cap]
    rw [List.map_map]
    calc List.map (srePerimCoord ∘ Ψ) L_coords
        = List.map id L_coords :=
          List.map_congr_left (fun s hs =>
            (hΨ_left s (hLcoords_range s hs).1 (hLcoords_range s hs).2).2)
      _ = L_coords := List.map_id L_coords

  have hNodup_Lc : L_coords.Nodup := S_coords.sort_nodup (· ≤ ·)

  have hSort_U : List.Pairwise (· < ·) (U_cap.map srePerimCoord) := by
    rw [hMap_perim_U, List.pairwise_iff_getElem]
    have hPairLe := List.pairwise_iff_getElem.mp (S_coords.pairwise_sort (· ≤ ·))
    intro i j hi hj hij
    have hle : L_coords[i]'hi ≤ L_coords[j]'hj := hPairLe i j hi hj hij
    have hne : L_coords[i]'hi ≠ L_coords[j]'hj := fun hEq =>
      ne_of_lt hij ((List.Nodup.getElem_inj_iff hNodup_Lc).mp hEq)
    exact lt_of_le_of_ne hle hne

  have hNodup_U : U_cap.Nodup :=
    List.Nodup.of_map srePerimCoord (hMap_perim_U ▸ hNodup_Lc)

  have hMem_U_iff : ∀ w : R3, w ∈ U_cap ↔ w ∈ V_dom := by
    intro w
    constructor
    · intro hw
      rcases List.mem_map.mp hw with ⟨s, hs, rfl⟩
      have hs_S : s ∈ S_coords := (Finset.mem_sort (· ≤ ·)).mp hs
      rcases Finset.mem_image.mp hs_S with ⟨v, hv, rfl⟩
      rw [(hPerim_inv v (hVdom_bdry v hv)).2.2]
      exact hv
    · intro hw
      have hw_bdry := hVdom_bdry w hw
      have hs_S : srePerimCoord w ∈ S_coords := Finset.mem_image_of_mem srePerimCoord hw
      have hs_L : srePerimCoord w ∈ L_coords := (Finset.mem_sort (· ≤ ·)).mpr hs_S
      exact List.mem_map.mpr ⟨srePerimCoord w, hs_L, (hPerim_inv w hw_bdry).2.2⟩

  have hPin_U : ∀ u ∈ V_pin, u ∈ sreCubeCapBdry c₂ → u ∈ U_cap := by
    intro u hu_pin hu_bdry
    obtain ⟨e, he, hEu⟩ := hPin_Bs u hu_pin hu_bdry
    have hd_mem : pullEdge e ∈ B_dom := List.mem_map_of_mem he
    have hpush_e : pushEdge (pullEdge e) = e := (hPull_Bs e he).2.2.2.2.1
    have hEu' : E_Δ u = E_Δ (pullEdge e).1 := by
      calc E_Δ u = e.1 := hEu
        _ = (pushEdge (pullEdge e)).1 := by rw [hpush_e]
        _ = E_Δ (pullEdge e).1 := rfl
    have hu_eq : u = (pullEdge e).1 :=
      hInj_E hu_bdry.1 (hPull_Bs e he).1.1 hEu'
    rw [hMem_U_iff, hu_eq]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hd_mem)

  have hCov_Bd : ∀ z ∈ sreCubeCapBdry c₂, ∃ d ∈ B_dom, z ∈ segment ℝ d.1 d.2 := by
    intro z hz
    have hEz : E_Δ z ∈ {y : R3 | ∃ e ∈ B_seam, y ∈ segment ℝ e.1 e.2} := by
      rw [hCov_Bs]
      exact ⟨z, hz, rfl⟩
    rcases hEz with ⟨e, he, hEz_seg⟩
    refine ⟨pullEdge e, List.mem_map_of_mem he, ?_⟩
    rw [← (hPull_Bs e he).2.2.2.2.2] at hEz_seg
    rcases hEz_seg with ⟨y, hy_seg, hy_eq⟩
    have hy_bdry : y ∈ sreCubeCapBdry c₂ := (hPull_Bs e he).2.2.2.1 hy_seg
    have hyz : y = z := hInj_E hy_bdry.1 hz.1 hy_eq
    rwa [← hyz]

  have hDeg_Bd : ∀ d₁ ∈ B_dom, ∀ d₂ ∈ B_dom,
      (d₁.1 = d₂.1 → d₁ = d₂) ∧ (d₁.2 = d₂.2 → d₁ = d₂) := by
    intro d₁ hd₁ d₂ hd₂
    have he₁ := (hDom_spec d₁ hd₁).2.2.2.2.1
    have he₂ := (hDom_spec d₂ hd₂).2.2.2.2.1
    constructor
    · intro h1
      exact hPush_inj hd₁ hd₂
        ((hDeg_Bs _ he₁ _ he₂).1 (congrArg E_Δ h1))
    · intro h2
      exact hPush_inj hd₁ hd₂
        ((hDeg_Bs _ he₁ _ he₂).2 (congrArg E_Δ h2))

  have hEdges_Bd : ∀ d ∈ B_dom,
      d.1 ∈ U_cap ∧ d.2 ∈ U_cap ∧ d.1 ≠ d.2 ∧
      segment ℝ d.1 d.2 ⊆ sreCubeCapBdry c₂ ∧
      (∀ w ∈ U_cap, w ∉ openSegment ℝ d.1 d.2) ∧
      (d.2, d.1) ∉ B_dom := by
    intro d hd
    obtain ⟨hd1_b, hd2_b, hd_ne, hd_seg, he_mem, himg⟩ := hDom_spec d hd
    have hd1_U : d.1 ∈ U_cap :=
      (hMem_U_iff d.1).mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hd))
    have hd2_U : d.2 ∈ U_cap := by
      obtain ⟨e', he', he_succ⟩ := hSucc_Bs (pushEdge d) he_mem
      have hd'_mem : pullEdge e' ∈ B_dom := List.mem_map_of_mem he'
      have hpush' : pushEdge (pullEdge e') = e' := (hPull_Bs e' he').2.2.2.2.1
      have hEd2 : E_Δ d.2 = E_Δ (pullEdge e').1 := by
        calc E_Δ d.2 = (pushEdge d).2 := rfl
          _ = e'.1 := he_succ
          _ = (pushEdge (pullEdge e')).1 := by rw [hpush']
          _ = E_Δ (pullEdge e').1 := rfl
      have hd2_eq : d.2 = (pullEdge e').1 :=
        hInj_E hd2_b.1 (hPull_Bs e' he').1.1 hEd2
      rw [hMem_U_iff, hd2_eq]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hd'_mem)
    refine ⟨hd1_U, hd2_U, hd_ne, hd_seg, ?_, ?_⟩
    · intro w hw_U hw_open
      rcases hw_open with ⟨a, b, ha0, hb0, hab, hw_eq⟩
      have hw_ne1 : w ≠ d.1 := by
        intro hEq
        have hsub : b • (d.2 - d.1) = 0 := by
          have h1 : a • d.1 + b • d.2 = a • d.1 + b • d.1 := by
            calc a • d.1 + b • d.2 = d.1 := hw_eq.trans hEq
              _ = (1 : ℝ) • d.1 := (one_smul ℝ d.1).symm
              _ = (a + b) • d.1 := by rw [hab]
              _ = a • d.1 + b • d.1 := add_smul a b d.1
          rw [smul_sub, sub_eq_zero]
          exact add_left_cancel h1
        rcases smul_eq_zero.mp hsub with hb_z | hdiff
        · linarith
        · exact hd_ne (sub_eq_zero.mp hdiff).symm
      have hw_ne2 : w ≠ d.2 := by
        intro hEq
        have hsub : a • (d.1 - d.2) = 0 := by
          have h1 : a • d.1 + b • d.2 = a • d.2 + b • d.2 := by
            calc a • d.1 + b • d.2 = d.2 := hw_eq.trans hEq
              _ = (1 : ℝ) • d.2 := (one_smul ℝ d.2).symm
              _ = (a + b) • d.2 := by rw [hab]
              _ = a • d.2 + b • d.2 := add_smul a b d.2
          rw [smul_sub, sub_eq_zero]
          exact add_right_cancel h1
        rcases smul_eq_zero.mp hsub with ha_z | hdiff
        · linarith
        · exact hd_ne (sub_eq_zero.mp hdiff)
      have hw_V : w ∈ V_dom := (hMem_U_iff w).mp hw_U
      rcases List.mem_map.mp (List.mem_toFinset.mp hw_V) with ⟨d', hd', hfst⟩
      have he'_mem : pushEdge d' ∈ B_seam := (hDom_spec d' hd').2.2.2.2.1
      have hw_bdry : w ∈ sreCubeCapBdry c₂ := hMem_U w hw_U
      have he_ne : pushEdge d ≠ pushEdge d' := by
        intro hEq
        have h1 : E_Δ d.1 = E_Δ w := by
          calc E_Δ d.1 = (pushEdge d).1 := rfl
            _ = (pushEdge d').1 := by rw [hEq]
            _ = E_Δ d'.1 := rfl
            _ = E_Δ w := by rw [hfst]
        exact hw_ne1 (hInj_E hd1_b.1 hw_bdry.1 h1).symm
      have hw_seg : w ∈ segment ℝ d.1 d.2 := ⟨a, b, le_of_lt ha0, le_of_lt hb0, hab, hw_eq⟩
      have hEw_seg1 : E_Δ w ∈ segment ℝ (pushEdge d).1 (pushEdge d).2 := by
        change E_Δ w ∈ segment ℝ (E_Δ d.1) (E_Δ d.2)
        rw [← himg]
        exact ⟨w, hw_seg, rfl⟩
      have hEw_seg2 : E_Δ w ∈ segment ℝ (pushEdge d').1 (pushEdge d').2 := by
        have hEw_eq : E_Δ w = (pushEdge d').1 := by
          change E_Δ w = E_Δ d'.1
          rw [hfst]
        rw [hEw_eq]
        exact left_mem_segment ℝ _ _
      have hEnd := ((hInter_Bs _ he_mem _ he'_mem he_ne).2 ⟨hEw_seg1, hEw_seg2⟩).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hEnd
      rcases hEnd with hE1 | hE2
      · exact hw_ne1 (hInj_E hw_bdry.1 hd1_b.1 hE1)
      · exact hw_ne2 (hInj_E hw_bdry.1 hd2_b.1 hE2)
    · intro hrev
      have he₂_mem : pushEdge (d.2, d.1) ∈ B_seam := (hDom_spec (d.2, d.1) hrev).2.2.2.2.1
      have he_ne : pushEdge d ≠ pushEdge (d.2, d.1) := by
        intro hEq
        have h1 : E_Δ d.1 = E_Δ d.2 := congrArg Prod.fst hEq
        exact hd_ne (hInj_E hd1_b.1 hd2_b.1 h1)
      have hPairNe := (hInter_Bs _ he_mem _ he₂_mem he_ne).1
      exact hPairNe (Set.pair_comm (E_Δ d.1) (E_Δ d.2))

  have hCorners_U : ∀ c : R3, (c 0 = 1 ∨ c 0 = -1) → (c 1 = 1 ∨ c 1 = -1) →
      c 2 = c₂ → c ∈ U_cap := by
    intro c hc0 hc1 hc2
    have hc0_abs : |c 0| = 1 := by rcases hc0 with h | h <;> rw [h] <;> norm_num
    have hc1_abs : |c 1| = 1 := by rcases hc1 with h | h <;> rw [h] <;> norm_num
    have hc_bdry : c ∈ sreCubeCapBdry c₂ := by
      refine ⟨fun i => ?_, by rw [hc0_abs, hc1_abs]; norm_num, hc2⟩
      fin_cases i
      · change |c 0| ≤ 1; exact le_of_eq hc0_abs
      · change |c 1| ≤ 1; exact le_of_eq hc1_abs
      · change |c 2| ≤ 1; rw [hc2]; exact le_of_eq hc₂_abs
    obtain ⟨d, hd, hc_seg⟩ := hCov_Bd c hc_bdry
    obtain ⟨hd1_U, hd2_U, hd_ne, _, _, _⟩ := hEdges_Bd d hd
    obtain ⟨hd1_b, hd2_b, _, _, _, _⟩ := hDom_spec d hd
    rcases hc_seg with ⟨a, b, ha0, hb0, hab, hc_eq⟩
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [← hc_eq, zero_smul, zero_add, hb1, one_smul]
      exact hd2_U
    · rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        rw [← hc_eq, zero_smul, add_zero, ha1, one_smul]
        exact hd1_U
      · exfalso
        rcases abs_le.mp (hd1_b.1 0) with ⟨hu0_lo, hu0_hi⟩
        rcases abs_le.mp (hd2_b.1 0) with ⟨hv0_lo, hv0_hi⟩
        rcases abs_le.mp (hd1_b.1 1) with ⟨hu1_lo, hu1_hi⟩
        rcases abs_le.mp (hd2_b.1 1) with ⟨hv1_lo, hv1_hi⟩
        have hcomb0 : a * d.1 0 + b * d.2 0 = c 0 := congrArg (fun x : R3 => x 0) hc_eq
        have hcomb1 : a * d.1 1 + b * d.2 1 = c 1 := congrArg (fun x : R3 => x 1) hc_eq
        have heq0 : d.1 0 = d.2 0 := by
          rcases hc0 with h0 | h0 <;> nlinarith
        have heq1 : d.1 1 = d.2 1 := by
          rcases hc1 with h1 | h1 <;> nlinarith
        have heq2 : d.1 2 = d.2 2 := hd1_b.2.2.trans hd2_b.2.2.symm
        exact hd_ne (hR3_ext heq0 heq1 heq2)

  
  let C₀ : R3 := BraidClosure.mkR3 1 (-1) c₂
  let C₁ : R3 := BraidClosure.mkR3 1 1 c₂
  let C₂ : R3 := BraidClosure.mkR3 (-1) 1 c₂
  let C₃ : R3 := BraidClosure.mkR3 (-1) (-1) c₂

  have hC₀_mem : C₀ ∈ U_cap := hCorners_U C₀ (Or.inl rfl) (Or.inr rfl) rfl
  have hC₁_mem : C₁ ∈ U_cap := hCorners_U C₁ (Or.inl rfl) (Or.inl rfl) rfl
  have hC₂_mem : C₂ ∈ U_cap := hCorners_U C₂ (Or.inr rfl) (Or.inl rfl) rfl
  have hC₃_mem : C₃ ∈ U_cap := hCorners_U C₃ (Or.inr rfl) (Or.inr rfl) rfl

  have hC₀_coord : srePerimCoord C₀ = 0 := by
    have hEq : Ψ 0 = C₀ := by
      rw [hΨ_side0 0 ⟨le_rfl, by norm_num⟩]
      exact hR3_ext rfl (by change (-1 : ℝ) + 0 = -1; ring) rfl
    rw [← hEq]
    exact (hΨ_left 0 le_rfl (by norm_num)).2

  have hC₁_coord : srePerimCoord C₁ = 2 := by
    have hEq : Ψ 2 = C₁ := by
      rw [hΨ_side1 2 ⟨le_rfl, by norm_num⟩]
      exact hR3_ext (by change (3 : ℝ) - 2 = 1; ring) rfl rfl
    rw [← hEq]
    exact (hΨ_left 2 (by norm_num) (by norm_num)).2

  have hC₂_coord : srePerimCoord C₂ = 4 := by
    have hEq : Ψ 4 = C₂ := by
      rw [hΨ_side2 4 ⟨le_rfl, by norm_num⟩]
      exact hR3_ext rfl (by change (5 : ℝ) - 4 = 1; ring) rfl
    rw [← hEq]
    exact (hΨ_left 4 (by norm_num) (by norm_num)).2

  have hC₃_coord : srePerimCoord C₃ = 6 := by
    have hEq : Ψ 6 = C₃ := by
      rw [hΨ_side3 6 ⟨le_rfl, by norm_num⟩]
      exact hR3_ext (by change (-7 : ℝ) + 6 = -1; ring) rfl rfl
    rw [← hEq]
    exact (hΨ_left 6 (by norm_num) (by norm_num)).2

  set m : ℕ := U_cap.length

  let s : ℕ → ℝ := fun k =>
    if hk : k < m then srePerimCoord (U_cap[k]'hk) else 8

  have hs_mem : ∀ (k : ℕ) (hk : k < m),
      0 ≤ s k ∧ s k < 8 ∧ Ψ (s k) = U_cap[k]'hk := by
    intro k hk
    dsimp only [s]
    rw [dif_pos hk]
    exact hPerim_inv (U_cap[k]'hk) (hMem_U _ (List.getElem_mem hk))

  have hs_m : s m = 8 := by
    dsimp only [s]
    rw [dif_neg (Nat.lt_irrefl m)]

  have hs_strict : ∀ {i j : ℕ}, i < j → j ≤ m → s i < s j := by
    intro i j hij hjm
    rcases lt_or_eq_of_le hjm with hlt | rfl
    · have hi_lt : i < m := Nat.lt_trans hij hlt
      have hp := List.pairwise_iff_getElem.mp hSort_U i j
        (by rw [List.length_map]; exact hi_lt)
        (by rw [List.length_map]; exact hlt) hij
      rw [List.getElem_map (f := srePerimCoord),
        List.getElem_map (f := srePerimCoord)] at hp
      dsimp only [s]
      rw [dif_pos hi_lt, dif_pos hlt]
      exact hp
    · rw [hs_m]
      exact (hs_mem i hij).2.1

  have hs_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ m → s i ≤ s j := by
    intro i j hij hjm
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hs_strict hlt hjm)

  have hLen4_U : 4 ≤ m := by
    obtain ⟨i₀, hi₀, hUi₀⟩ := List.mem_iff_getElem.mp hC₀_mem
    obtain ⟨i₁, hi₁, hUi₁⟩ := List.mem_iff_getElem.mp hC₁_mem
    obtain ⟨i₂, hi₂, hUi₂⟩ := List.mem_iff_getElem.mp hC₂_mem
    obtain ⟨i₃, hi₃, hUi₃⟩ := List.mem_iff_getElem.mp hC₃_mem
    have hs_i₀ : s i₀ = 0 := by dsimp only [s]; rw [dif_pos hi₀, hUi₀, hC₀_coord]
    have hs_i₁ : s i₁ = 2 := by dsimp only [s]; rw [dif_pos hi₁, hUi₁, hC₁_coord]
    have hs_i₂ : s i₂ = 4 := by dsimp only [s]; rw [dif_pos hi₂, hUi₂, hC₂_coord]
    have hs_i₃ : s i₃ = 6 := by dsimp only [s]; rw [dif_pos hi₃, hUi₃, hC₃_coord]
    have h01 : i₀ < i₁ := by
      by_contra hle; have := hs_mono (Nat.le_of_not_lt hle) (le_of_lt hi₀); linarith
    have h12 : i₁ < i₂ := by
      by_contra hle; have := hs_mono (Nat.le_of_not_lt hle) (le_of_lt hi₁); linarith
    have h23 : i₂ < i₃ := by
      by_contra hle; have := hs_mono (Nat.le_of_not_lt hle) (le_of_lt hi₂); linarith
    omega

  have hm_pos : 0 < m := by omega

  have hs0_and_U0 : s 0 = 0 ∧ U_cap[0]'hm_pos = C₀ := by
    obtain ⟨i₀, hi₀, hUi₀⟩ := List.mem_iff_getElem.mp hC₀_mem
    have hsi₀ : s i₀ = 0 := by
      dsimp only [s]
      rw [dif_pos hi₀, hUi₀, hC₀_coord]
    have hi₀_zero : i₀ = 0 := by
      rcases Nat.eq_zero_or_pos i₀ with rfl | hpos
      · rfl
      · exfalso
        have hlt := hs_strict hpos (le_of_lt hi₀)
        have h0 := (hs_mem 0 hm_pos).1
        linarith
    subst hi₀_zero
    exact ⟨hsi₀, hUi₀⟩

  have hΨ8 : Ψ 8 = U_cap[0]'hm_pos := by
    rw [hs0_and_U0.2, hΨ_side3 8 ⟨by norm_num, le_rfl⟩]
    exact hR3_ext (by change (-7 : ℝ) + 8 = 1; norm_num) rfl rfl

  have hΨ_succ : ∀ (k : ℕ) (hk : k < m),
      Ψ (s (k + 1)) = U_cap[(k + 1) % m]'(Nat.mod_lt _ hm_pos) := by
    intro k hk
    have hk_le : k + 1 ≤ m := by omega
    rcases lt_or_eq_of_le hk_le with hk1 | hk1
    · rw [(hs_mem (k + 1) hk1).2.2]
      exact hGetEq U_cap hk1 (Nat.mod_lt _ hm_pos) (Nat.mod_eq_of_lt hk1).symm
    · rw [hk1, hs_m, hΨ8]
      exact hGetEq U_cap hm_pos (Nat.mod_lt _ hm_pos) (Nat.mod_self m).symm

  have hNoStraddle : ∀ {b : ℝ} {C : R3}, C ∈ U_cap → srePerimCoord C = b →
      ∀ k < m, b ≤ s k ∨ s (k + 1) ≤ b := by
    intro b C hC hCb k hk
    obtain ⟨j, hj, hUj⟩ := List.mem_iff_getElem.mp hC
    have hsj : s j = b := by
      dsimp only [s]
      rw [dif_pos hj, hUj, hCb]
    rcases le_or_gt j k with hjk | hkj
    · left; rw [← hsj]; exact hs_mono hjk (le_of_lt hk)
    · right; rw [← hsj]; exact hs_mono hkj (le_of_lt hj)

  have hSegSide : ∀ k < m,
      (s k ∈ Set.Icc (0 : ℝ) 2 ∧ s (k + 1) ∈ Set.Icc (0 : ℝ) 2) ∨
      (s k ∈ Set.Icc (2 : ℝ) 4 ∧ s (k + 1) ∈ Set.Icc (2 : ℝ) 4) ∨
      (s k ∈ Set.Icc (4 : ℝ) 6 ∧ s (k + 1) ∈ Set.Icc (4 : ℝ) 6) ∨
      (s k ∈ Set.Icc (6 : ℝ) 8 ∧ s (k + 1) ∈ Set.Icc (6 : ℝ) 8) := by
    intro k hk
    have hlo : 0 ≤ s k := (hs_mem k hk).1
    have hle : s k ≤ s (k + 1) := hs_mono (Nat.le_succ k) (Nat.succ_le_of_lt hk)
    have hhi : s (k + 1) ≤ 8 := by
      rw [← hs_m]; exact hs_mono (Nat.succ_le_of_lt hk) le_rfl
    have hns2 := hNoStraddle hC₁_mem hC₁_coord k hk
    have hns4 := hNoStraddle hC₂_mem hC₂_coord k hk
    have hns6 := hNoStraddle hC₃_mem hC₃_coord k hk
    by_cases h2 : s k < 2
    · have h2' : s (k + 1) ≤ 2 := hns2.resolve_left (by linarith)
      exact Or.inl ⟨⟨hlo, by linarith⟩, ⟨by linarith, h2'⟩⟩
    · by_cases h4 : s k < 4
      · have h4' : s (k + 1) ≤ 4 := hns4.resolve_left (by linarith)
        exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h4'⟩⟩)
      · by_cases h6 : s k < 6
        · have h6' : s (k + 1) ≤ 6 := hns6.resolve_left (by linarith)
          exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h6'⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hhi⟩⟩))

  have hConsecInterp : ∀ (i : ℕ) (hi : i < m) (α : ℝ), 0 ≤ α → α < 1 →
      let z := (1 - α) • (U_cap[i]'hi) + α • (U_cap[(i + 1) % m]'(Nat.mod_lt _ hm_pos))
      z ∈ sreCubeCapBdry c₂ ∧ srePerimCoord z = (1 - α) * s i + α * s (i + 1) := by
    intro i hi α hα0 hα1
    have hsi0 : 0 ≤ s i := (hs_mem i hi).1
    have hsi_lt : s i < s (i + 1) := hs_strict (Nat.lt_succ_self i) (Nat.succ_le_of_lt hi)
    have hsi1_le : s (i + 1) ≤ 8 := by
      rw [← hs_m]; exact hs_mono (Nat.succ_le_of_lt hi) le_rfl
    have h1α_pos : 0 < 1 - α := by linarith
    have hu_lo : 0 ≤ (1 - α) * s i + α * s (i + 1) := by nlinarith
    have hu_hi : (1 - α) * s i + α * s (i + 1) < 8 := by nlinarith
    have hz_eq : (1 - α) • (U_cap[i]'hi) + α • (U_cap[(i + 1) % m]'(Nat.mod_lt _ hm_pos)) =
        Ψ ((1 - α) * s i + α * s (i + 1)) := by
      rw [hΨ_aff ⟨hα0, le_of_lt hα1⟩ (hSegSide i hi), (hs_mem i hi).2.2, hΨ_succ i hi]
    dsimp only
    rw [hz_eq]
    exact hΨ_left _ hu_lo hu_hi

  have hUnordConsec : ∀ {a b : ℕ} (ha : a < m) (hb : b < m), a < b →
      segment ℝ (U_cap[a]'ha) (U_cap[b]'hb) ⊆ sreCubeCapBdry c₂ →
      (∀ w ∈ U_cap, w ∉ openSegment ℝ (U_cap[a]'ha) (U_cap[b]'hb)) →
      b = a + 1 ∨ (a = 0 ∧ b = m - 1) := by
    intro a b ha hb hab hseg havoid
    let p : R3 := U_cap[a]'ha
    let q : R3 := U_cap[b]'hb
    have hp_b : p ∈ sreCubeCapBdry c₂ := hMem_U p (List.getElem_mem ha)
    have hq_b : q ∈ sreCubeCapBdry c₂ := hMem_U q (List.getElem_mem hb)
    have hsa_eq : s a = srePerimCoord p := by dsimp only [s, p]; rw [dif_pos ha]
    have hsb_eq : s b = srePerimCoord q := by dsimp only [s, q]; rw [dif_pos hb]
    have hNotC₀_of_pos : ∀ {idx : ℕ} (hidx : idx < m), 0 < idx →
        (U_cap[idx]'hidx) 1 = -1 → (U_cap[idx]'hidx) 0 < 1 := by
      intro idx hidx hpos hy1
      have hx0_hi : (U_cap[idx]'hidx) 0 ≤ 1 :=
        (abs_le.mp ((hMem_U _ (List.getElem_mem hidx)).1 0)).2
      rcases lt_or_eq_of_le hx0_hi with hlt | heq
      · exact hlt
      · exfalso
        have hEqC₀ : U_cap[idx]'hidx = C₀ :=
          hR3_ext heq hy1 (hMem_U _ (List.getElem_mem hidx)).2.2
        have hs_idx : s idx = 0 := by
          dsimp only [s]; rw [dif_pos hidx, hEqC₀, hC₀_coord]
        have hgt := hs_strict hpos (le_of_lt hidx)
        linarith [hs0_and_U0.1]
    have hCloseLinear : (∀ α : ℝ, 0 < α → α < 1 →
        srePerimCoord ((1 - α) • p + α • q) = (1 - α) * s a + α * s b) → b = a + 1 := by
      intro hLin
      by_contra hne
      have hr_lt_b : a + 1 < b := by omega
      let r : ℕ := a + 1
      have hr : r < m := Nat.lt_trans hr_lt_b hb
      have hsa_r : s a < s r := hs_strict (Nat.lt_succ_self a) (le_of_lt hr)
      have hsr_b : s r < s b := hs_strict hr_lt_b (le_of_lt hb)
      have hden_pos : 0 < s b - s a := by linarith
      let α : ℝ := (s r - s a) / (s b - s a)
      have hα0 : 0 < α := div_pos (by linarith) hden_pos
      have hα1 : α < 1 := (div_lt_one hden_pos).mpr (by linarith)
      let z : R3 := (1 - α) • p + α • q
      have hz_open : z ∈ openSegment ℝ p q := ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩
      have hz_bdry : z ∈ sreCubeCapBdry c₂ := hseg (openSegment_subset_segment ℝ p q hz_open)
      have hz_coord : srePerimCoord z = srePerimCoord (U_cap[r]'hr) := by
        have hsr_eq : s r = srePerimCoord (U_cap[r]'hr) := by dsimp only [s]; rw [dif_pos hr]
        rw [← hsr_eq, hLin α hα0 hα1]
        have hmul : α * (s b - s a) = s r - s a := div_mul_cancel₀ (s r - s a) (ne_of_gt hden_pos)
        linarith
      have hz_eq_Ur : z = U_cap[r]'hr :=
        hPerim_inj hz_bdry (hMem_U _ (List.getElem_mem hr)) hz_coord
      exact havoid (U_cap[r]'hr) (List.getElem_mem hr) (hz_eq_Ur ▸ hz_open)
    rcases hCommonSide hp_b hq_b hseg with ⟨hp0, hq0⟩ | ⟨hp1, hq1⟩ | ⟨hp0, hq0⟩ | ⟨hp1, hq1⟩
    · refine Or.inl (hCloseLinear fun α hα0 hα1 => ?_)
      let z : R3 := (1 - α) • p + α • q
      have hz_b : z ∈ sreCubeCapBdry c₂ :=
        hseg (openSegment_subset_segment ℝ p q ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩)
      have hz0 : z 0 = 1 := by
        change (1 - α) * p 0 + α * q 0 = 1; rw [hp0, hq0]; ring
      rw [hPerim_east hz_b hz0, hsa_eq, hPerim_east hp_b hp0, hsb_eq, hPerim_east hq_b hq0]
      change 1 + ((1 - α) * p 1 + α * q 1) = (1 - α) * (1 + p 1) + α * (1 + q 1)
      ring
    · refine Or.inl (hCloseLinear fun α hα0 hα1 => ?_)
      let z : R3 := (1 - α) • p + α • q
      have hz_b : z ∈ sreCubeCapBdry c₂ :=
        hseg (openSegment_subset_segment ℝ p q ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩)
      have hz1 : z 1 = 1 := by
        change (1 - α) * p 1 + α * q 1 = 1; rw [hp1, hq1]; ring
      rw [hPerim_north hz_b hz1, hsa_eq, hPerim_north hp_b hp1, hsb_eq, hPerim_north hq_b hq1]
      change 3 - ((1 - α) * p 0 + α * q 0) = (1 - α) * (3 - p 0) + α * (3 - q 0)
      ring
    · refine Or.inl (hCloseLinear fun α hα0 hα1 => ?_)
      let z : R3 := (1 - α) • p + α • q
      have hz_b : z ∈ sreCubeCapBdry c₂ :=
        hseg (openSegment_subset_segment ℝ p q ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩)
      have hz0 : z 0 = -1 := by
        change (1 - α) * p 0 + α * q 0 = -1; rw [hp0, hq0]; ring
      rw [hPerim_west hz_b hz0, hsa_eq, hPerim_west hp_b hp0, hsb_eq, hPerim_west hq_b hq0]
      change 5 - ((1 - α) * p 1 + α * q 1) = (1 - α) * (5 - p 1) + α * (5 - q 1)
      ring
    · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · right
        refine ⟨rfl, ?_⟩
        by_contra hne_m1
        have hb_pos : 0 < b := hab
        have hq0_lt1 : q 0 < 1 := hNotC₀_of_pos hb hb_pos hq1
        have hq0_lo : -1 ≤ q 0 := (abs_le.mp (hq_b.1 0)).1
        have hsb_south : s b = 7 + q 0 := hsb_eq.trans (hPerim_south hq1 hq0_lt1)
        let r : ℕ := m - 1
        have hr : r < m := by omega
        have hb_lt_r : b < r := by omega
        have hsb_lt_sr : s b < s r := hs_strict hb_lt_r (le_of_lt hr)
        have hsr_lt_8 : s r < 8 := (hs_mem r hr).2.1
        have hUr_eq : U_cap[r]'hr = BraidClosure.mkR3 (-7 + s r) (-1) c₂ := by
          rw [← (hs_mem r hr).2.2, hΨ_side3 (s r) ⟨by linarith, le_of_lt hsr_lt_8⟩]
        have hden_pos : 0 < 8 - s b := by linarith
        let α : ℝ := (8 - s r) / (8 - s b)
        have hα0 : 0 < α := div_pos (by linarith) hden_pos
        have hα1 : α < 1 := (div_lt_one hden_pos).mpr (by linarith)
        let z : R3 := (1 - α) • p + α • q
        have hz_open : z ∈ openSegment ℝ p q := ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩
        have hp_eq_C₀ : p = C₀ := hs0_and_U0.2
        have hmul : α * (8 - s b) = 8 - s r := div_mul_cancel₀ (8 - s r) (ne_of_gt hden_pos)
        have hz_eq_Ur : z = U_cap[r]'hr := by
          rw [hUr_eq]
          refine hR3_ext ?_ ?_ ?_
          · change (1 - α) * p 0 + α * q 0 = -7 + s r
            have hp0_val : p 0 = 1 := by rw [hp_eq_C₀]; rfl
            have hq0_eq : q 0 = s b - 7 := by linarith [hsb_south]
            calc (1 - α) * p 0 + α * q 0
                = 1 - α * (8 - s b) := by rw [hp0_val, hq0_eq]; ring
              _ = 1 - (8 - s r) := by rw [hmul]
              _ = -7 + s r := by ring
          · change (1 - α) * p 1 + α * q 1 = -1
            rw [hp1, hq1]; ring
          · change (1 - α) * p 2 + α * q 2 = c₂
            rw [hp_b.2.2, hq_b.2.2]; ring
        exact havoid (U_cap[r]'hr) (List.getElem_mem hr) (hz_eq_Ur ▸ hz_open)
      · refine Or.inl (hCloseLinear fun α hα0 hα1 => ?_)
        have hp0_lt1 : p 0 < 1 := hNotC₀_of_pos ha ha_pos hp1
        have hq0_lt1 : q 0 < 1 := hNotC₀_of_pos hb (Nat.lt_trans ha_pos hab) hq1
        let z : R3 := (1 - α) • p + α • q
        have hz1 : z 1 = -1 := by
          change (1 - α) * p 1 + α * q 1 = -1; rw [hp1, hq1]; ring
        have hz0_lt1 : z 0 < 1 := by
          change (1 - α) * p 0 + α * q 0 < 1
          have h1α_pos : 0 < 1 - α := by linarith
          nlinarith
        rw [hPerim_south hz1 hz0_lt1, hsa_eq, hPerim_south hp1 hp0_lt1,
          hsb_eq, hPerim_south hq1 hq0_lt1]
        change 7 + ((1 - α) * p 0 + α * q 0) = (1 - α) * (7 + p 0) + α * (7 + q 0)
        ring

  have hNodup_cyc_of : ∀ {P : List R3}, P.Nodup → (compCycEdges P).Nodup := by
    intro P hNP
    dsimp only [compCycEdges]
    refine List.Nodup.map ?_ (List.nodup_finRange P.length)
    intro i j hEq
    have h1 : P[i.val]'i.isLt = P[j.val]'j.isLt := congrArg Prod.fst hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNP).mp h1)

  have hNodup_rev_of : ∀ {P : List R3}, P.Nodup → (compRevCycEdges P).Nodup := by
    intro P hNP
    exact List.Nodup.map Prod.swap_injective (hNodup_cyc_of hNP)

  have hCycleRec : ∀ B : List (R3 × R3),
      B.Nodup →
      (∀ e ∈ B, e.1 ∈ U_cap ∧ e.2 ∈ U_cap ∧ e.1 ≠ e.2 ∧
        segment ℝ e.1 e.2 ⊆ sreCubeCapBdry c₂ ∧
        (∀ w ∈ U_cap, w ∉ openSegment ℝ e.1 e.2) ∧
        (e.2, e.1) ∉ B) →
      (∀ z ∈ sreCubeCapBdry c₂, ∃ e ∈ B, z ∈ segment ℝ e.1 e.2) →
      (∀ e₁ ∈ B, ∀ e₂ ∈ B, (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂)) →
      B.Perm (compCycEdges U_cap) ∨ B.Perm (compRevCycEdges U_cap) := by
    intro B hNodup_B hEdges_B hCov_B hDeg_B
    let fwdEdge : (i : ℕ) → i < m → R3 × R3 := fun i hi =>
      (U_cap[i]'hi, U_cap[(i + 1) % m]'(Nat.mod_lt _ hm_pos))
    let revEdge : (i : ℕ) → i < m → R3 × R3 := fun i hi =>
      (U_cap[(i + 1) % m]'(Nat.mod_lt _ hm_pos), U_cap[i]'hi)
    have hMem_cyc_iff : ∀ e : R3 × R3,
        e ∈ compCycEdges U_cap ↔ ∃ (i : ℕ) (hi : i < m), e = fwdEdge i hi := by
      intro e
      dsimp only [compCycEdges, fwdEdge]
      rw [List.mem_map]
      constructor
      · rintro ⟨idx, _, rfl⟩
        exact ⟨idx.val, idx.isLt, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    have hMem_rev_iff : ∀ e : R3 × R3,
        e ∈ compRevCycEdges U_cap ↔ ∃ (i : ℕ) (hi : i < m), e = revEdge i hi := by
      intro e
      dsimp only [compRevCycEdges]
      rw [List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (hMem_cyc_iff a).mp ha
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨fwdEdge i hi, (hMem_cyc_iff _).mpr ⟨i, hi, rfl⟩, rfl⟩
    have hEdgeConsec : ∀ e ∈ B, ∃ (i : ℕ) (hi : i < m),
        e = fwdEdge i hi ∨ e = revEdge i hi := by
      intro e he
      obtain ⟨he1_U, he2_U, hne_e, hseg_e, havoid_e, _⟩ := hEdges_B e he
      obtain ⟨j, hj, hUj⟩ := List.mem_iff_getElem.mp he1_U
      obtain ⟨k, hk, hUk⟩ := List.mem_iff_getElem.mp he2_U
      have hjk_ne : j ≠ k := by
        intro hEq; subst hEq; exact hne_e (hUj.symm.trans hUk)
      rcases lt_or_gt_of_ne hjk_ne with hjk | hkj
      · have hseg_jk : segment ℝ (U_cap[j]'hj) (U_cap[k]'hk) ⊆ sreCubeCapBdry c₂ := by
          rwa [hUj, hUk]
        have havoid_jk : ∀ w ∈ U_cap, w ∉ openSegment ℝ (U_cap[j]'hj) (U_cap[k]'hk) := by
          rwa [hUj, hUk]
        rcases hUnordConsec hj hk hjk hseg_jk havoid_jk with rfl | ⟨rfl, rfl⟩
        · refine ⟨j, hj, Or.inl ?_⟩
          exact Prod.ext hUj.symm
            (hUk.symm.trans (hGetEq U_cap hk _ (Nat.mod_eq_of_lt hk).symm))
        · have hm1 : m - 1 < m := by omega
          refine ⟨m - 1, hm1, Or.inr ?_⟩
          have hmod0 : (m - 1 + 1) % m = 0 := by
            rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          exact Prod.ext
            (hUj.symm.trans (hGetEq U_cap hj _ hmod0.symm)) hUk.symm
      · have hseg_kj : segment ℝ (U_cap[k]'hk) (U_cap[j]'hj) ⊆ sreCubeCapBdry c₂ := by
          rw [hUk, hUj, segment_symm ℝ]; exact hseg_e
        have havoid_kj : ∀ w ∈ U_cap, w ∉ openSegment ℝ (U_cap[k]'hk) (U_cap[j]'hj) := by
          rw [hUk, hUj, openSegment_symm ℝ]; exact havoid_e
        rcases hUnordConsec hk hj hkj hseg_kj havoid_kj with rfl | ⟨rfl, rfl⟩
        · refine ⟨k, hk, Or.inr ?_⟩
          exact Prod.ext
            (hUj.symm.trans (hGetEq U_cap hj _ (Nat.mod_eq_of_lt hj).symm)) hUk.symm
        · refine ⟨m - 1, hj, Or.inl ?_⟩
          have hmod0 : (m - 1 + 1) % m = 0 := by
            rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          exact Prod.ext hUj.symm
            (hUk.symm.trans (hGetEq U_cap hk _ hmod0.symm))
    have hMidCov : ∀ (i : ℕ) (hi : i < m), fwdEdge i hi ∈ B ∨ revEdge i hi ∈ B := by
      intro i hi
      let mid : R3 :=
        (1 - (1 / 2 : ℝ)) • (U_cap[i]'hi) + (1 / 2 : ℝ) • (U_cap[(i + 1) % m]'(Nat.mod_lt _ hm_pos))
      obtain ⟨hmid_b, hmid_c⟩ := hConsecInterp i hi (1 / 2) (by norm_num) (by norm_num)
      change mid ∈ sreCubeCapBdry c₂ at hmid_b
      change srePerimCoord mid = (1 - (1 / 2 : ℝ)) * s i + (1 / 2 : ℝ) * s (i + 1) at hmid_c
      have hsi_lt : s i < s (i + 1) := hs_strict (Nat.lt_succ_self i) (Nat.succ_le_of_lt hi)
      have hmid_gt_i : s i < srePerimCoord mid := by linarith
      have hmid_lt_i1 : srePerimCoord mid < s (i + 1) := by linarith
      have hmid_not_U : mid ∉ U_cap := by
        intro hmem
        obtain ⟨q_idx, hq_lt, hUq⟩ := List.mem_iff_getElem.mp hmem
        have hsq : s q_idx = srePerimCoord mid := by
          dsimp only [s]; rw [dif_pos hq_lt, hUq]
        rcases le_or_gt q_idx i with hle | hgt
        · have := hs_mono hle (le_of_lt hi); linarith
        · have := hs_mono hgt (le_of_lt hq_lt); linarith
      obtain ⟨e, he, hmid_seg⟩ := hCov_B mid hmid_b
      obtain ⟨r, hr, he_cases⟩ := hEdgeConsec e he
      have hmid_seg_r : mid ∈ segment ℝ (U_cap[r]'hr)
          (U_cap[(r + 1) % m]'(Nat.mod_lt _ hm_pos)) := by
        rcases he_cases with rfl | rfl
        · exact hmid_seg
        · dsimp only [revEdge] at hmid_seg
          rwa [segment_symm ℝ] at hmid_seg
      rcases hmid_seg_r with ⟨a, b, ha0, hb0, hab, hmid_eq⟩
      have ha_eq : a = 1 - b := by linarith
      have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb0 with rfl | hpos
        · exfalso
          have ha1 : a = 1 := by linarith
          rw [ha1, one_smul, zero_smul, add_zero] at hmid_eq
          exact hmid_not_U (hmid_eq ▸ List.getElem_mem hr)
        · exact hpos
      have hb_lt1 : b < 1 := by
        have hb_le1 : b ≤ 1 := by linarith
        rcases lt_or_eq_of_le hb_le1 with hlt | rfl
        · exact hlt
        · exfalso
          have ha_z : a = 0 := by linarith
          rw [ha_z, zero_smul, zero_add, one_smul] at hmid_eq
          exact hmid_not_U (hmid_eq ▸ List.getElem_mem _)
      have hmid_r : srePerimCoord mid = (1 - b) * s r + b * s (r + 1) := by
        have hEqZ : mid = (1 - b) • (U_cap[r]'hr) +
            b • (U_cap[(r + 1) % m]'(Nat.mod_lt _ hm_pos)) := by
          rw [← hmid_eq, ha_eq]
        rw [hEqZ]
        exact (hConsecInterp r hr b (le_of_lt hb_pos) hb_lt1).2
      have hsr_lt : s r < s (r + 1) := hs_strict (Nat.lt_succ_self r) (Nat.succ_le_of_lt hr)
      have hmid_gt_r : s r < srePerimCoord mid := by
        have h1b : 0 < 1 - b := by linarith
        nlinarith
      have hmid_lt_r1 : srePerimCoord mid < s (r + 1) := by
        have h1b : 0 < 1 - b := by linarith
        nlinarith
      have hri : r = i := by
        rcases lt_trichotomy r i with hlt | heq | hgt
        · exfalso; have := hs_mono (Nat.succ_le_of_lt hlt) (le_of_lt hi); linarith
        · exact heq
        · exfalso; have := hs_mono (Nat.succ_le_of_lt hgt) (le_of_lt hr); linarith
      subst hri
      rcases he_cases with rfl | rfl
      · exact Or.inl he
      · exact Or.inr he
    have hNoSkip2 : ∀ k : ℕ, k + 1 < m → k ≠ (k + 2) % m := by
      intro k hk1 hEq
      by_cases hk2 : k + 2 < m
      · rw [Nat.mod_eq_of_lt hk2] at hEq
        omega
      · have hm_eq : k + 2 = m := by omega
        rw [hm_eq, Nat.mod_self] at hEq
        omega
    rcases hMidCov 0 hm_pos with h0_fwd | h0_rev
    · left
      have hAllFwd : ∀ (k : ℕ) (hk : k < m), fwdEdge k hk ∈ B := by
        intro k
        induction k with
        | zero => intro _; exact h0_fwd
        | succ k ih =>
          intro hk1
          have hk : k < m := Nat.lt_of_succ_lt hk1
          have hfwd_k : fwdEdge k hk ∈ B := ih hk
          rcases hMidCov (k + 1) hk1 with hfwd_k1 | hrev_k1
          · exact hfwd_k1
          · exfalso
            have hsnd_eq : (fwdEdge k hk).2 = (revEdge (k + 1) hk1).2 :=
              hGetEq U_cap _ hk1 (Nat.mod_eq_of_lt hk1)
            have he_eq := (hDeg_B _ hfwd_k _ hrev_k1).2 hsnd_eq
            have hfst_eq : U_cap[k]'hk = U_cap[(k + 2) % m]'(Nat.mod_lt _ hm_pos) :=
              congrArg Prod.fst he_eq
            exact hNoSkip2 k hk1 ((List.Nodup.getElem_inj_iff hNodup_U).mp hfst_eq)
      refine (List.perm_ext_iff_of_nodup hNodup_B (hNodup_cyc_of hNodup_U)).mpr (fun e => ?_)
      constructor
      · intro he
        obtain ⟨i, hi, hcases⟩ := hEdgeConsec e he
        rcases hcases with rfl | rfl
        · exact (hMem_cyc_iff _).mpr ⟨i, hi, rfl⟩
        · exfalso
          exact (hEdges_B _ he).2.2.2.2.2 (hAllFwd i hi)
      · intro he_cyc
        obtain ⟨i, hi, rfl⟩ := (hMem_cyc_iff e).mp he_cyc
        exact hAllFwd i hi
    · right
      have hAllRev : ∀ (k : ℕ) (hk : k < m), revEdge k hk ∈ B := by
        intro k
        induction k with
        | zero => intro _; exact h0_rev
        | succ k ih =>
          intro hk1
          have hk : k < m := Nat.lt_of_succ_lt hk1
          have hrev_k : revEdge k hk ∈ B := ih hk
          rcases hMidCov (k + 1) hk1 with hfwd_k1 | hrev_k1
          · exfalso
            have hfst_eq : (revEdge k hk).1 = (fwdEdge (k + 1) hk1).1 :=
              hGetEq U_cap _ hk1 (Nat.mod_eq_of_lt hk1)
            have he_eq := (hDeg_B _ hrev_k _ hfwd_k1).1 hfst_eq
            have hsnd_eq : U_cap[k]'hk = U_cap[(k + 2) % m]'(Nat.mod_lt _ hm_pos) :=
              congrArg Prod.snd he_eq
            exact hNoSkip2 k hk1 ((List.Nodup.getElem_inj_iff hNodup_U).mp hsnd_eq)
          · exact hrev_k1
      refine (List.perm_ext_iff_of_nodup hNodup_B (hNodup_rev_of hNodup_U)).mpr (fun e => ?_)
      constructor
      · intro he
        obtain ⟨i, hi, hcases⟩ := hEdgeConsec e he
        rcases hcases with rfl | rfl
        · exfalso
          exact (hEdges_B _ he).2.2.2.2.2 (hAllRev i hi)
        · exact (hMem_rev_iff _).mpr ⟨i, hi, rfl⟩
      · intro he_rev
        obtain ⟨i, hi, rfl⟩ := (hMem_rev_iff e).mp he_rev
        exact hAllRev i hi

  
  have hDom_dichot :
      B_dom.Perm (compCycEdges U_cap) ∨ B_dom.Perm (compRevCycEdges U_cap) :=
    hCycleRec B_dom hNodup_Bd hEdges_Bd hCov_Bd hDeg_Bd

  let L : List R3 := U_cap.map E_Δ
  have hLen_L : L.length = m := List.length_map E_Δ
  have hInj_U : Set.InjOn E_Δ {x : R3 | x ∈ U_cap} :=
    hInj_E.mono (fun x hx => (hMem_U x hx).1)
  have hNodup_L : L.Nodup :=
    (List.nodup_map_iff_inj_on hNodup_U).mpr (fun x hx y hy hEq => hInj_U hx hy hEq)

  have hMap_cyc : (compCycEdges U_cap).map pushEdge = compCycEdges L := by
    apply List.ext_getElem
    · simp [compCycEdges, L]
    · intro i h₁ h₂
      simp [compCycEdges, pushEdge, L]

  have hMap_rev : (compRevCycEdges U_cap).map pushEdge = compRevCycEdges L := by
    dsimp only [compRevCycEdges]
    rw [List.map_map, ← hMap_cyc, List.map_map]
    rfl

  have hSeam_dichot :
      B_seam.Perm (compCycEdges L) ∨ B_seam.Perm (compRevCycEdges L) := by
    rcases hDom_dichot with hP | hP
    · left
      rw [hMap_Bs, ← hMap_cyc]
      exact hP.map pushEdge
    · right
      rw [hMap_Bs, ← hMap_rev]
      exact hP.map pushEdge

  have hRev_spec : ∀ (P : List R3), 0 < P.length → P.Nodup →
      let R := sreRevCycle P
      R.length = P.length ∧ R.Nodup ∧
      (compCycEdges R).Perm (compRevCycEdges P) ∧
      (compRevCycEdges R).Perm (compCycEdges P) := by
    intro P hPos_P hNodup_P
    cases P with
    | nil =>
      simp at hPos_P
    | cons x₀ xs =>
      dsimp only [sreRevCycle]
      let P' : List R3 := x₀ :: xs
      let R : List R3 := x₀ :: xs.reverse
      let n : ℕ := P'.length
      have hn_eq : n = xs.length + 1 := rfl
      have hPos_L : 0 < P'.length := by simp [P']
      have hLen_R : R.length = n := by simp [R, P', n]
      have hPos_R : 0 < R.length := by omega
      rcases List.nodup_cons.mp hNodup_P with ⟨hx₀_not, hNodup_xs⟩
      have hNodup_R : R.Nodup :=
        List.nodup_cons.mpr ⟨mt List.mem_reverse.mp hx₀_not, List.nodup_reverse.mpr hNodup_xs⟩
      have hR_idx : ∀ j : ℕ, j ≤ n →
          R[j % R.length]'(Nat.mod_lt _ hPos_R) =
            P'[(n - j) % P'.length]'(Nat.mod_lt _ hPos_L) := by
        intro j hj
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
        · rw [hGetEq R (Nat.mod_lt _ hPos_R) hPos_R (Nat.zero_mod _),
            hGetEq P' (Nat.mod_lt _ hPos_L) hPos_L
              (by change (n - 0) % n = 0; rw [Nat.sub_zero, Nat.mod_self])]
          rfl
        · rcases lt_or_eq_of_le hj with hj_lt | rfl
          · cases j with
            | zero => omega
            | succ d =>
              have hd_lt : d < xs.length := by omega
              have hd_rev : d < xs.reverse.length := by simp [hd_lt]
              have h1_lt : d + 1 < R.length := by omega
              have h2_lt : (xs.length - 1 - d) + 1 < P'.length := by dsimp only [P']; simp; omega
              have hmod1 : (d + 1) % R.length = d + 1 := by
                rw [hLen_R]; exact Nat.mod_eq_of_lt hj_lt
              have hmod2 : (n - (d + 1)) % P'.length = (xs.length - 1 - d) + 1 := by
                change (n - (d + 1)) % n = (xs.length - 1 - d) + 1
                rw [Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hGetEq R (Nat.mod_lt _ hPos_R) h1_lt hmod1,
                hGetEq P' (Nat.mod_lt _ hPos_L) h2_lt hmod2]
              dsimp only [R, P']
              rw [List.getElem_cons_succ, List.getElem_reverse hd_rev, List.getElem_cons_succ]
          · rw [hGetEq R (Nat.mod_lt _ hPos_R) hPos_R (by rw [hLen_R]; exact Nat.mod_self n),
              hGetEq P' (Nat.mod_lt _ hPos_L) hPos_L (by rw [Nat.sub_self, Nat.zero_mod])]
            rfl
      have hPerm_CR : (compCycEdges R).Perm (compRevCycEdges P') := by
        refine (List.perm_ext_iff_of_nodup (hNodup_cyc_of hNodup_R)
          (hNodup_rev_of hNodup_P)).mpr (fun e => ?_)
        constructor
        · intro he
          dsimp only [compCycEdges] at he
          rcases List.mem_map.mp he with ⟨j, _, rfl⟩
          have hj_n : j.val < n := by have h := j.isLt; omega
          let r : ℕ := n - 1 - j.val
          have hr_c : r < P'.length := by change r < n; omega
          have h1 : R[j.val]'j.isLt =
              P'[(r + 1) % P'.length]'(Nat.mod_lt _ hPos_L) := by
            calc R[j.val]'j.isLt
                = R[j.val % R.length]'(Nat.mod_lt _ hPos_R) :=
                  hGetEq R j.isLt (Nat.mod_lt _ hPos_R) (Nat.mod_eq_of_lt j.isLt).symm
              _ = P'[(n - j.val) % P'.length]'(Nat.mod_lt _ hPos_L) :=
                  hR_idx j.val (le_of_lt hj_n)
              _ = P'[(r + 1) % P'.length]'(Nat.mod_lt _ hPos_L) :=
                  hGetEq P' (Nat.mod_lt _ hPos_L) (Nat.mod_lt _ hPos_L) (by congr 1; omega)
          have h2 : R[(j.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              P'[r]'hr_c := by
            calc R[(j.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
                = P'[(n - (j.val + 1)) % P'.length]'(Nat.mod_lt _ hPos_L) :=
                  hR_idx (j.val + 1) (by omega)
              _ = P'[r]'hr_c :=
                  hGetEq P' (Nat.mod_lt _ hPos_L) hr_c (by
                    have hsub : n - (j.val + 1) = r := by omega
                    rw [hsub]
                    exact Nat.mod_eq_of_lt hr_c)
          rw [h1, h2]
          dsimp only [compRevCycEdges, compCycEdges]
          rw [List.mem_map]
          refine ⟨(P'[r]'hr_c,
            P'[(r + 1) % P'.length]'(Nat.mod_lt _ hPos_L)), ?_, rfl⟩
          rw [List.mem_map]
          exact ⟨⟨r, hr_c⟩, List.mem_finRange _, rfl⟩
        · intro he
          dsimp only [compRevCycEdges, compCycEdges] at he
          rcases List.mem_map.mp he with ⟨a, ha, rfl⟩
          rcases List.mem_map.mp ha with ⟨r, _, rfl⟩
          have hr_n : r.val < n := r.isLt
          let j : ℕ := n - 1 - r.val
          have hj_R : j < R.length := by rw [hLen_R]; omega
          have h1 : P'[(r.val + 1) % P'.length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt r.isLt)) = R[j]'hj_R := by
            symm
            calc R[j]'hj_R
                = R[j % R.length]'(Nat.mod_lt _ hPos_R) :=
                  hGetEq R hj_R (Nat.mod_lt _ hPos_R) (Nat.mod_eq_of_lt hj_R).symm
              _ = P'[(n - j) % P'.length]'(Nat.mod_lt _ hPos_L) :=
                  hR_idx j (by omega)
              _ = P'[(r.val + 1) % P'.length]'(Nat.mod_lt _
                    (Nat.zero_lt_of_lt r.isLt)) :=
                  hGetEq P' (Nat.mod_lt _ hPos_L) (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
                    (by congr 1; omega)
          have h2 : P'[r.val]'r.isLt =
              R[(j + 1) % R.length]'(Nat.mod_lt _ hPos_R) := by
            symm
            calc R[(j + 1) % R.length]'(Nat.mod_lt _ hPos_R)
                = P'[(n - (j + 1)) % P'.length]'(Nat.mod_lt _ hPos_L) :=
                  hR_idx (j + 1) (by omega)
              _ = P'[r.val]'r.isLt :=
                  hGetEq P' (Nat.mod_lt _ hPos_L) r.isLt (by
                    have hsub : n - (j + 1) = r.val := by omega
                    rw [hsub]
                    exact Nat.mod_eq_of_lt r.isLt)
          dsimp only [Prod.swap]
          rw [h1, h2]
          dsimp only [compCycEdges]
          rw [List.mem_map]
          exact ⟨⟨j, hj_R⟩, List.mem_finRange _, rfl⟩
      have hPerm_RC : (compRevCycEdges R).Perm (compCycEdges P') := by
        have hSwap := hPerm_CR.map Prod.swap
        have hSwapId : (compRevCycEdges P').map Prod.swap = compCycEdges P' := by
          dsimp only [compRevCycEdges]
          rw [List.map_map]
          exact List.map_id (compCycEdges P')
        rwa [hSwapId] at hSwap
      exact ⟨hLen_R, hNodup_R, hPerm_CR, hPerm_RC⟩

  let R : List R3 := sreRevCycle L
  obtain ⟨hLen_R, hNodup_R, hPerm_CR, hPerm_RC⟩ :=
    hRev_spec L (by rw [hLen_L]; exact hm_pos) hNodup_L
  have hLen_R_m : R.length = m := hLen_R.trans hLen_L

  rcases hSeam_dichot with hBs_cyc | hBs_rev
  · refine ⟨U_cap, R, hLen4_U, hNodup_U, hMem_U, hSort_U, hCorners_U, hPin_U,
      hCycleRec, Or.inr rfl, by omega, hNodup_R, hBs_cyc.trans hPerm_RC.symm,
      ⟨Or.inr hPerm_RC.symm, Or.inl hPerm_CR.symm⟩⟩
  · refine ⟨U_cap, L, hLen4_U, hNodup_U, hMem_U, hSort_U, hCorners_U, hPin_U,
      hCycleRec, Or.inl rfl, by omega, hNodup_L, hBs_rev,
      ⟨Or.inl (List.Perm.refl _), Or.inr (List.Perm.refl _)⟩⟩


theorem oriented_surf_iterated_bdry_edge_split (T : List AnnTri3) (U : List R3)
    (hNe : T ≠ [])
    (hOri : IsOrientedTriSurf2 T)
    (hU : ∀ u ∈ U, u ∈ annBdryCarrier T) :
    ∃ T₁ : List AnnTri3,
      T₁ ≠ [] ∧
      IsOrientedTriSurf2 T₁ ∧
      annSurfCarrier T₁ = annSurfCarrier T ∧
      annBdryCarrier T₁ = annBdryCarrier T ∧
      annNegTwoChi T₁ = annNegTwoChi T ∧
      (∀ v : R3, v ∈ annSurfVerts T₁ ↔ v ∈ U ∨ v ∈ annSurfVerts T) ∧
      (∀ t₁ ∈ T₁, ∃ τ ∈ T, annTriSet t₁ ⊆ annTriSet τ) ∧
      (annBdryEdges T₁).Nodup ∧
      (∀ e ∈ annBdryEdges T₁,
        e.1 ∈ annSurfVerts T₁ ∧
        e.2 ∈ annSurfVerts T₁ ∧
        e.1 ≠ e.2 ∧
        segment ℝ e.1 e.2 ⊆ annBdryCarrier T₁ ∧
        (∀ w ∈ annSurfVerts T₁, w ∉ openSegment ℝ e.1 e.2) ∧
        (e.2, e.1) ∉ annBdryEdges T₁) ∧
      (∀ e₁ ∈ annBdryEdges T₁, ∀ e₂ ∈ annBdryEdges T₁,
        (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂)) :=
by
  have hDirFlatMapPerm : ∀ {A B : List AnnTri3},
      A.Perm B → (annDirEdges A).Perm (annDirEdges B) := by
    intro A B hPerm
    dsimp only [annDirEdges]
    induction hPerm with
    | nil => exact List.Perm.refl _
    | cons a _ ih => exact ih.append_left _
    | swap a b l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

  have hSetCyc : ∀ (a b c : R3), ({b, c, a} : Set R3) = {a, b, c} := by
    intro a b c
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun
      | Or.inl h => Or.inr (Or.inl h)
      | Or.inr (Or.inl h) => Or.inr (Or.inr h)
      | Or.inr (Or.inr h) => Or.inl h,
      fun
      | Or.inl h => Or.inr (Or.inr h)
      | Or.inr (Or.inl h) => Or.inl h
      | Or.inr (Or.inr h) => Or.inr (Or.inl h)⟩

  have hNonColDist : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) → A ≠ B ∧ B ≠ C ∧ C ≠ A := by
    intro A B C hNC
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      refine hNC ((collinear_pair ℝ A C).subset fun q hq => ?_)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      rcases hq with h | h | h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    · rintro rfl
      refine hNC ((collinear_pair ℝ A B).subset fun q hq => ?_)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      rcases hq with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · rintro rfl
      refine hNC ((collinear_pair ℝ C B).subset fun q hq => ?_)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      rcases hq with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h

  
  
  
  have hPillar1 : ∀ (K : List AnnTri3), IsOrientedTriSurf2 K →
      (∀ e ∈ annDirEdges K,
        e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K ∧ e.1 ≠ e.2 ∧
        (∀ w ∈ annSurfVerts K, w ∉ openSegment ℝ e.1 e.2)) ∧
      (∀ (K₁ K₂ : List AnnTri3) (t₀ : AnnTri3) (x y z u : R3),
        K = K₁ ++ t₀ :: K₂ →
        (t₀ = (x, y, z) ∨ t₀ = (y, z, x) ∨ t₀ = (z, x, y)) →
        (x, y) ∈ annBdryEdges K →
        u ∈ openSegment ℝ x y →
        (let K' : List AnnTri3 := (x, u, z) :: (u, y, z) :: (K₁ ++ K₂)
         ¬ Collinear ℝ ({x, u, z} : Set R3) ∧
         ¬ Collinear ℝ ({u, y, z} : Set R3) ∧
         annTriSet (x, u, z) ∪ annTriSet (u, y, z) = annTriSet t₀ ∧
         segment ℝ x u ∪ segment ℝ u y = segment ℝ x y ∧
         annSurfCarrier K' = annSurfCarrier K ∧
         (∀ t' ∈ K', ∃ τ ∈ K, annTriSet t' ⊆ annTriSet τ) ∧
         (∀ t₁ ∈ K', ∀ t₂ ∈ K',
           annTriSet t₁ ∩ annTriSet t₂ =
             convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩
               ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))))) := by
    intro K hOriK
    obtain ⟨_, hNodupDir, hNonCol, hConf, _⟩ := hOriK
    have hColOfComb : ∀ {A B p : R3} {a b : ℝ},
        a + b = 1 → a • A + b • B = p → Collinear ℝ ({A, B, p} : Set R3) := by
      intro A B p a b hab hp
      rw [collinear_iff_of_mem (Set.mem_insert A _)]
      refine ⟨B - A, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      · refine ⟨1, ?_⟩
        rw [vadd_eq_add, one_smul, sub_add_cancel]
      · refine ⟨b, ?_⟩
        rw [vadd_eq_add, ← hp, show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
        abel
    have hMemVerts : ∀ {L : List AnnTri3} {t : AnnTri3},
        t ∈ L → t.1 ∈ annSurfVerts L ∧ t.2.1 ∈ annSurfVerts L ∧ t.2.2 ∈ annSurfVerts L := by
      intro L t ht
      dsimp only [annSurfVerts]
      simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    have hMemInterOfHull : ∀ {t' : AnnTri3} {S : Set R3} {w : R3},
        ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) →
        w ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) →
        w ∈ convexHull ℝ (S ∩ ({t'.1, t'.2.1, t'.2.2} : Set R3)) →
        w ∈ S := by
      intro t' S w hNC hw hch
      by_contra hnw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · have hsub : S ∩ ({t'.1, t'.2.1, t'.2.2} : Set R3) ⊆ ({t'.2.1, t'.2.2} : Set R3) := by
          rintro q ⟨hqS, hqt⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqt ⊢
          rcases hqt with rfl | hrest
          · exact False.elim (hnw hqS)
          · exact hrest
        have hseg : t'.1 ∈ segment ℝ t'.2.1 t'.2.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub hch
        rcases hseg with ⟨a, b, _, _, hab, hp⟩
        rw [← hSetCyc t'.1 t'.2.1 t'.2.2] at hNC
        exact hNC (hColOfComb hab hp)
      · have hsub : S ∩ ({t'.1, t'.2.1, t'.2.2} : Set R3) ⊆ ({t'.1, t'.2.2} : Set R3) := by
          rintro q ⟨hqS, hqt⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqt ⊢
          rcases hqt with h1 | rfl | h3
          · exact Or.inl h1
          · exact False.elim (hnw hqS)
          · exact Or.inr h3
        have hseg : t'.2.1 ∈ segment ℝ t'.1 t'.2.2 := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub hch
        rcases hseg with ⟨a, b, _, _, hab, hp⟩
        refine hNC ((hColOfComb hab hp).subset fun q hq => ?_)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        rcases hq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · have hsub : S ∩ ({t'.1, t'.2.1, t'.2.2} : Set R3) ⊆ ({t'.1, t'.2.1} : Set R3) := by
          rintro q ⟨hqS, hqt⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqt ⊢
          rcases hqt with h1 | h2 | rfl
          · exact Or.inl h1
          · exact Or.inr h2
          · exact False.elim (hnw hqS)
        have hseg : t'.2.2 ∈ segment ℝ t'.1 t'.2.1 := by
          rw [← convexHull_pair]
          exact convexHull_mono hsub hch
        rcases hseg with ⟨a, b, _, _, hab, hp⟩
        exact hNC (hColOfComb hab hp)
    have hPart1 : ∀ e ∈ annDirEdges K,
        e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K ∧ e.1 ≠ e.2 ∧
        (∀ w ∈ annSurfVerts K, w ∉ openSegment ℝ e.1 e.2) := by
      intro e he
      dsimp only [annDirEdges] at he
      obtain ⟨t₀, ht₀, he_t₀⟩ := List.mem_flatMap.mp he
      have hVt₀ := hMemVerts ht₀
      have hNC_t₀ := hNonCol t₀ ht₀
      have hDist_t₀ := hNonColDist hNC_t₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t₀
      have hEdgeData : e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K ∧ e.1 ≠ e.2 ∧
          ∃ z₀ : R3, ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = {e.1, e.2, z₀} := by
        rcases he_t₀ with rfl | rfl | rfl
        · exact ⟨hVt₀.1, hVt₀.2.1, hDist_t₀.1, t₀.2.2, rfl⟩
        · exact ⟨hVt₀.2.1, hVt₀.2.2, hDist_t₀.2.1, t₀.1, (hSetCyc t₀.1 t₀.2.1 t₀.2.2).symm⟩
        · exact ⟨hVt₀.2.2, hVt₀.1, hDist_t₀.2.2, t₀.2.1, hSetCyc t₀.2.2 t₀.1 t₀.2.1⟩
      obtain ⟨he1_V, he2_V, hne_e, z₀, hSetEq⟩ := hEdgeData
      refine ⟨he1_V, he2_V, hne_e, ?_⟩
      intro w hw_V hw_open
      dsimp only [annSurfVerts] at hw_V
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hw_V
      obtain ⟨t', ht', hw_t'⟩ := hw_V
      have hw_set' : w ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_t'
        exact hw_t'
      have he1_t0 : e.1 ∈ annTriSet t₀ :=
        subset_convexHull ℝ _ (by rw [hSetEq]; exact Set.mem_insert e.1 _)
      have he2_t0 : e.2 ∈ annTriSet t₀ :=
        subset_convexHull ℝ _ (by
          rw [hSetEq]; exact Set.mem_insert_of_mem e.1 (Set.mem_insert e.2 _))
      have hw_t0 : w ∈ annTriSet t₀ :=
        (convex_convexHull ℝ _).segment_subset he1_t0 he2_t0
          (openSegment_subset_segment ℝ e.1 e.2 hw_open)
      have hw_inter : w ∈ annTriSet t₀ ∩ annTriSet t' :=
        ⟨hw_t0, subset_convexHull ℝ _ hw_set'⟩
      rw [hConf t₀ ht₀ t' ht'] at hw_inter
      have hw_in_t0 : w ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) :=
        hMemInterOfHull (hNonCol t' ht') hw_set' hw_inter
      rw [hSetEq] at hw_in_t0
      have hNC₀ : ¬ Collinear ℝ ({e.1, e.2, z₀} : Set R3) := by rwa [← hSetEq]
      rcases hw_open with ⟨a, b, ha, hb, hab, hw_eq⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_in_t0
      rcases hw_in_t0 with rfl | rfl | rfl
      · have hsub : b • (e.2 - e.1) = 0 := by
          calc b • (e.2 - e.1)
              = ((1 - b) • e.1 + b • e.2) - e.1 := by
                rw [sub_smul, one_smul, smul_sub]; abel
            _ = (a • e.1 + b • e.2) - e.1 := by rw [show 1 - b = a by linarith]
            _ = e.1 - e.1 := by rw [hw_eq]
            _ = 0 := sub_self _
        rcases smul_eq_zero.mp hsub with hb0 | heq
        · linarith
        · exact hne_e (sub_eq_zero.mp heq).symm
      · have hsub : a • (e.1 - e.2) = 0 := by
          calc a • (e.1 - e.2)
              = (a • e.1 + (1 - a) • e.2) - e.2 := by
                rw [sub_smul, one_smul, smul_sub]; abel
            _ = (a • e.1 + b • e.2) - e.2 := by rw [show 1 - a = b by linarith]
            _ = e.2 - e.2 := by rw [hw_eq]
            _ = 0 := sub_self _
        rcases smul_eq_zero.mp hsub with ha0 | heq
        · linarith
        · exact hne_e (sub_eq_zero.mp heq)
      · exact hNC₀ (hColOfComb hab hw_eq)
    refine ⟨hPart1, ?_⟩
    intro K₁ K₂ t₀ x y z u hK_eq ht₀_cyc hxy_bdry hu_open K'
    have ht₀_mem : t₀ ∈ K := by
      rw [hK_eq]
      exact List.mem_append_right K₁ List.mem_cons_self
    have hSet_t₀ : ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = {x, y, z} := by
      rcases ht₀_cyc with rfl | rfl | rfl
      · rfl
      · exact hSetCyc x y z
      · exact (hSetCyc z x y).symm
    have hNC_xyz : ¬ Collinear ℝ ({x, y, z} : Set R3) := by
      rw [← hSet_t₀]
      exact hNonCol t₀ ht₀_mem
    have hDist : x ≠ y ∧ y ≠ z ∧ z ≠ x := hNonColDist hNC_xyz
    have hxy_dir : (x, y) ∈ annDirEdges K := (List.mem_filter.mp hxy_bdry).1
    have hyx_ndir : (y, x) ∉ annDirEdges K :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hxy_bdry).2
    obtain ⟨α, β, hα, hβ, hαβ, hu_eq⟩ := hu_open
    have hSubSupport : ∀ {A B C : R3} {F : Set R3},
        F ⊆ ({A, B, C} : Set R3) →
        ∀ p ∈ convexHull ℝ F,
          ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            (w₀ ≠ 0 → A ∈ F) ∧ (w₁ ≠ 0 → B ∈ F) ∧ (w₂ ≠ 0 → C ∈ F) ∧
            w₀ • A + w₁ • B + w₂ • C = p := by
      intro A B C F hF
      refine convexHull_min (fun q hq => ?_) ?_
      · have hq3 := hF hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq3
        rcases hq3 with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
            fun _ => hq, fun h => False.elim (h rfl), fun h => False.elim (h rfl), by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
            fun h => False.elim (h rfl), fun _ => hq, fun h => False.elim (h rfl), by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
            fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun _ => hq, by simp⟩
      · rintro p₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, hA₁, hB₁, hC₁, rfl⟩
          p₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, hA₂, hB₂, hC₂, rfl⟩ s t hs ht hst
        refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂,
          add_nonneg (mul_nonneg hs ha₀) (mul_nonneg ht hb₀),
          add_nonneg (mul_nonneg hs ha₁) (mul_nonneg ht hb₁),
          add_nonneg (mul_nonneg hs ha₂) (mul_nonneg ht hb₂),
          ?_, ?_, ?_, ?_, ?_⟩
        · calc (s * a₀ + t * b₀) + (s * a₁ + t * b₁) + (s * a₂ + t * b₂)
              = s * (a₀ + a₁ + a₂) + t * (b₀ + b₁ + b₂) := by ring
            _ = s * 1 + t * 1 := by rw [hasum, hbsum]
            _ = 1 := by linarith
        · intro hne
          by_cases ha : a₀ = 0
          · exact hA₂ (by intro hb; apply hne; rw [ha, hb]; ring)
          · exact hA₁ ha
        · intro hne
          by_cases ha : a₁ = 0
          · exact hB₂ (by intro hb; apply hne; rw [ha, hb]; ring)
          · exact hB₁ ha
        · intro hne
          by_cases ha : a₂ = 0
          · exact hC₂ (by intro hb; apply hne; rw [ha, hb]; ring)
          · exact hC₁ ha
        · simp only [add_smul, smul_add, mul_smul]
          abel
    have hBaryMemHull : ∀ {A B C : R3} {w₀ w₁ w₂ : ℝ},
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • A + w₁ • B + w₂ • C ∈ convexHull ℝ ({A, B, C} : Set R3) := by
      intro A B C w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum
      have hConv := convex_convexHull ℝ ({A, B, C} : Set R3)
      have hA : A ∈ convexHull ℝ ({A, B, C} : Set R3) :=
        subset_convexHull ℝ _ (Set.mem_insert A _)
      have hB : B ∈ convexHull ℝ ({A, B, C} : Set R3) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem A (Set.mem_insert B _))
      have hC : C ∈ convexHull ℝ ({A, B, C} : Set R3) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem A
          (Set.mem_insert_of_mem B (Set.mem_singleton C)))
      by_cases h01 : w₀ + w₁ = 0
      · have hw₀' : w₀ = 0 := by linarith
        have hw₁' : w₁ = 0 := by linarith
        have hw₂' : w₂ = 1 := by linarith
        rw [hw₀', hw₁', hw₂', zero_smul, zero_smul, one_smul, zero_add, zero_add]
        exact hC
      · have hpos : 0 < w₀ + w₁ := lt_of_le_of_ne (by linarith) (Ne.symm h01)
        have hq : (w₀ / (w₀ + w₁)) • A + (w₁ / (w₀ + w₁)) • B ∈
            convexHull ℝ ({A, B, C} : Set R3) := by
          refine hConv hA hB (div_nonneg hw₀ (le_of_lt hpos))
            (div_nonneg hw₁ (le_of_lt hpos)) ?_
          rw [← add_div, div_self h01]
        have hcomb := hConv hq hC (le_of_lt hpos) hw₂ hwsum
        have hEq : (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • A + (w₁ / (w₀ + w₁)) • B) + w₂ • C =
            w₀ • A + w₁ • B + w₂ • C := by
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ h01, mul_div_cancel₀ _ h01]
        rwa [hEq] at hcomb
    have hBaryUniq : ∀ {w₀ w₁ w₂ u₀ u₁ u₂ : ℝ},
        w₀ + w₁ + w₂ = 1 → u₀ + u₁ + u₂ = 1 →
        w₀ • x + w₁ • y + w₂ • z = u₀ • x + u₁ • y + u₂ • z →
        w₀ = u₀ ∧ w₁ = u₁ ∧ w₂ = u₂ := by
      intro w₀ w₁ w₂ u₀ u₁ u₂ hw hu hEq
      have hRel : (w₁ - u₁) • (y - x) + (w₂ - u₂) • (z - x) = 0 := by
        calc (w₁ - u₁) • (y - x) + (w₂ - u₂) • (z - x)
            = (-(w₁ - u₁ + (w₂ - u₂))) • x + (w₁ - u₁) • y + (w₂ - u₂) • z := by
              simp only [smul_sub, neg_smul, add_smul]
              abel
          _ = (w₀ - u₀) • x + (w₁ - u₁) • y + (w₂ - u₂) • z := by
              rw [show -(w₁ - u₁ + (w₂ - u₂)) = w₀ - u₀ by linarith]
          _ = (w₀ • x + w₁ • y + w₂ • z) - (u₀ • x + u₁ • y + u₂ • z) := by
              simp only [sub_smul]
              abel
          _ = 0 := sub_eq_zero.mpr hEq
      have hd₁ : w₁ - u₁ = 0 := by
        by_contra hne₁
        have hy_eq : y = (-(w₂ - u₂) / (w₁ - u₁)) • (z - x) + x := by
          have h1 : (w₁ - u₁) • (y - x) = (-(w₂ - u₂)) • (z - x) := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_left hRel
          have h2 : y - x = (-(w₂ - u₂) / (w₁ - u₁)) • (z - x) := by
            calc y - x = ((w₁ - u₁)⁻¹ * (w₁ - u₁)) • (y - x) := by
                  rw [inv_mul_cancel₀ hne₁, one_smul]
              _ = (w₁ - u₁)⁻¹ • ((w₁ - u₁) • (y - x)) := by rw [mul_smul]
              _ = (w₁ - u₁)⁻¹ • ((-(w₂ - u₂)) • (z - x)) := by rw [h1]
              _ = (-(w₂ - u₂) / (w₁ - u₁)) • (z - x) := by
                  rw [smul_smul, show (w₁ - u₁)⁻¹ * -(w₂ - u₂) = -(w₂ - u₂) / (w₁ - u₁) by ring]
          calc y = (y - x) + x := (sub_add_cancel y x).symm
            _ = (-(w₂ - u₂) / (w₁ - u₁)) • (z - x) + x := by rw [h2]
        apply hNC_xyz
        rw [collinear_iff_of_mem (Set.mem_insert x _)]
        refine ⟨z - x, fun q hq => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
        · exact ⟨-(w₂ - u₂) / (w₁ - u₁), by rw [vadd_eq_add]; exact hy_eq⟩
        · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
      rw [hd₁, zero_smul, zero_add] at hRel
      have hd₂ : w₂ - u₂ = 0 := by
        rcases smul_eq_zero.mp hRel with hd₂ | hzx
        · exact hd₂
        · exact False.elim (hDist.2.2 (sub_eq_zero.mp hzx))
      exact ⟨by linarith, by linarith, by linarith⟩
    have hNC_xuz : ¬ Collinear ℝ ({x, u, z} : Set R3) := by
      intro hCol
      rw [collinear_iff_of_mem (Set.mem_insert x _)] at hCol
      obtain ⟨v, hv⟩ := hCol
      obtain ⟨r_u, hru⟩ := hv u (Set.mem_insert_of_mem x (Set.mem_insert u _))
      obtain ⟨r_z, hrz⟩ := hv z (Set.mem_insert_of_mem x
        (Set.mem_insert_of_mem u (Set.mem_singleton z)))
      rw [vadd_eq_add] at hru hrz
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      have hy_diff : β • (y - x) = r_u • v := by
        calc β • (y - x) = ((1 - β) • x + β • y) - x := by
              rw [sub_smul, one_smul, smul_sub]; abel
          _ = (α • x + β • y) - x := by rw [show 1 - β = α by linarith]
          _ = u - x := by rw [hu_eq]
          _ = (r_u • v + x) - x := by rw [hru]
          _ = r_u • v := add_sub_cancel_right _ _
      have hy_eq : y = (β⁻¹ * r_u) • v + x := by
        have h1 : y - x = (β⁻¹ * r_u) • v := by
          calc y - x = (β⁻¹ * β) • (y - x) := by rw [inv_mul_cancel₀ hβ_ne, one_smul]
            _ = β⁻¹ • (β • (y - x)) := by rw [mul_smul]
            _ = β⁻¹ • (r_u • v) := by rw [hy_diff]
            _ = (β⁻¹ * r_u) • v := by rw [smul_smul]
        calc y = (y - x) + x := (sub_add_cancel y x).symm
          _ = (β⁻¹ * r_u) • v + x := by rw [h1]
      apply hNC_xyz
      rw [collinear_iff_of_mem (Set.mem_insert x _)]
      refine ⟨v, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      · exact ⟨β⁻¹ * r_u, by rw [vadd_eq_add]; exact hy_eq⟩
      · exact ⟨r_z, by rw [vadd_eq_add]; exact hrz⟩
    have hNC_uyz : ¬ Collinear ℝ ({u, y, z} : Set R3) := by
      intro hCol
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem u (Set.mem_insert y _))] at hCol
      obtain ⟨v, hv⟩ := hCol
      obtain ⟨r_u, hru⟩ := hv u (Set.mem_insert u _)
      obtain ⟨r_z, hrz⟩ := hv z (Set.mem_insert_of_mem u
        (Set.mem_insert_of_mem y (Set.mem_singleton z)))
      rw [vadd_eq_add] at hru hrz
      have hα_ne : α ≠ 0 := ne_of_gt hα
      have hx_diff : α • (x - y) = r_u • v := by
        calc α • (x - y) = (α • x + (1 - α) • y) - y := by
              rw [sub_smul, one_smul, smul_sub]; abel
          _ = (α • x + β • y) - y := by rw [show 1 - α = β by linarith]
          _ = u - y := by rw [hu_eq]
          _ = (r_u • v + y) - y := by rw [hru]
          _ = r_u • v := add_sub_cancel_right _ _
      have hx_eq : x = (α⁻¹ * r_u) • v + y := by
        have h1 : x - y = (α⁻¹ * r_u) • v := by
          calc x - y = (α⁻¹ * α) • (x - y) := by rw [inv_mul_cancel₀ hα_ne, one_smul]
            _ = α⁻¹ • (α • (x - y)) := by rw [mul_smul]
            _ = α⁻¹ • (r_u • v) := by rw [hx_diff]
            _ = (α⁻¹ * r_u) • v := by rw [smul_smul]
        calc x = (x - y) + y := (sub_add_cancel x y).symm
          _ = (α⁻¹ * r_u) • v + y := by rw [h1]
      apply hNC_xyz
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem x (Set.mem_insert y _))]
      refine ⟨v, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨α⁻¹ * r_u, by rw [vadd_eq_add]; exact hx_eq⟩
      · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      · exact ⟨r_z, by rw [vadd_eq_add]; exact hrz⟩
    have hu_seg : u ∈ segment ℝ x y :=
      openSegment_subset_segment ℝ x y ⟨α, β, hα, hβ, hαβ, hu_eq⟩
    have hSegSplit : segment ℝ x u ∪ segment ℝ u y = segment ℝ x y := by
      apply Set.Subset.antisymm
      · rintro p (hp | hp)
        · exact (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hu_seg hp
        · exact (convex_segment x y).segment_subset hu_seg (right_mem_segment ℝ x y) hp
      · rintro p ⟨a, b, ha, hb, hab, rfl⟩
        have hα_ne : α ≠ 0 := ne_of_gt hα
        have hβ_ne : β ≠ 0 := ne_of_gt hβ
        rcases le_total b β with hbβ | hβb
        · left
          let s : ℝ := b / β
          have hs0 : 0 ≤ s := div_nonneg hb (le_of_lt hβ)
          have hs1 : s ≤ 1 := (div_le_one hβ).mpr hbβ
          refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
          have h2 : s * β = b := div_mul_cancel₀ b hβ_ne
          have h1 : 1 - s + s * α = a := by
            calc 1 - s + s * α = 1 - s * (1 - α) := by ring
              _ = 1 - s * β := by rw [show 1 - α = β by linarith]
              _ = 1 - b := by rw [h2]
              _ = a := by linarith
          rw [← hu_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, h1, h2]
        · right
          have haα : a ≤ α := by linarith
          let s : ℝ := a / α
          have hs0 : 0 ≤ s := div_nonneg ha (le_of_lt hα)
          have hs1 : s ≤ 1 := (div_le_one hα).mpr haα
          refine ⟨s, 1 - s, hs0, by linarith, by ring, ?_⟩
          have h1 : s * α = a := div_mul_cancel₀ a hα_ne
          have h2 : s * β + (1 - s) = b := by
            calc s * β + (1 - s) = 1 - s * (1 - β) := by ring
              _ = 1 - s * α := by rw [show 1 - β = α by linarith]
              _ = 1 - a := by rw [h1]
              _ = b := by linarith
          rw [← hu_eq, smul_add, smul_smul, smul_smul, add_assoc ((s * α) • x),
            ← add_smul, h1, h2]
    have hTriSub1 : annTriSet (x, u, z) ⊆ annTriSet t₀ := by
      dsimp only [annTriSet]
      rw [hSet_t₀]
      refine convexHull_min (fun q hq => ?_) (convex_convexHull ℝ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hqx | hqu | hqz
      · rw [hqx]; exact subset_convexHull ℝ _ (Set.mem_insert x _)
      · rw [hqu]; exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (Set.mem_insert x _))
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem x (Set.mem_insert y _))) hu_seg
      · rw [hqz]; exact subset_convexHull ℝ _ (Set.mem_insert_of_mem x
          (Set.mem_insert_of_mem y (Set.mem_singleton z)))
    have hTriSub2 : annTriSet (u, y, z) ⊆ annTriSet t₀ := by
      dsimp only [annTriSet]
      rw [hSet_t₀]
      refine convexHull_min (fun q hq => ?_) (convex_convexHull ℝ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hqu | hqy | hqz
      · rw [hqu]; exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (Set.mem_insert x _))
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem x (Set.mem_insert y _))) hu_seg
      · rw [hqy]; exact subset_convexHull ℝ _ (Set.mem_insert_of_mem x (Set.mem_insert y _))
      · rw [hqz]; exact subset_convexHull ℝ _ (Set.mem_insert_of_mem x
          (Set.mem_insert_of_mem y (Set.mem_singleton z)))
    have hTriSplit : annTriSet (x, u, z) ∪ annTriSet (u, y, z) = annTriSet t₀ := by
      apply Set.Subset.antisymm (Set.union_subset hTriSub1 hTriSub2)
      intro p hp
      dsimp only [annTriSet] at hp
      rw [hSet_t₀] at hp
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, _, _, _, rfl⟩ :=
        hSubSupport Set.Subset.rfl p hp
      have hα_ne : α ≠ 0 := ne_of_gt hα
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      rcases le_total w₁ (β * (w₀ + w₁)) with hle | hge
      · left
        let b' : ℝ := w₁ / β
        let a' : ℝ := (w₀ + w₁) - b'
        have hb' : 0 ≤ b' := div_nonneg hw₁ (le_of_lt hβ)
        have hb'_le : b' ≤ w₀ + w₁ := (div_le_iff₀ hβ).mpr (by linarith)
        have ha' : 0 ≤ a' := sub_nonneg.mpr hb'_le
        have hmem := hBaryMemHull (A := x) (B := u) (C := z) ha' hb' hw₂
          (by dsimp only [a', b']; linarith)
        have hEq : a' • x + b' • u + w₂ • z = w₀ • x + w₁ • y + w₂ • z := by
          have hbβ : b' * β = w₁ := div_mul_cancel₀ w₁ hβ_ne
          have haα : a' + b' * α = w₀ := by
            calc a' + b' * α = (w₀ + w₁) - b' * (1 - α) := by dsimp only [a']; ring
              _ = (w₀ + w₁) - b' * β := by rw [show 1 - α = β by linarith]
              _ = w₀ := by rw [hbβ]; ring
          rw [← hu_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, haα, hbβ]
        rwa [hEq] at hmem
      · right
        have hsum_αβ : α * (w₀ + w₁) + β * (w₀ + w₁) = w₀ + w₁ := by
          rw [← add_mul, hαβ, one_mul]
        have hw₀_le : w₀ ≤ α * (w₀ + w₁) := by linarith
        let a' : ℝ := w₀ / α
        let b' : ℝ := (w₀ + w₁) - a'
        have ha' : 0 ≤ a' := div_nonneg hw₀ (le_of_lt hα)
        have ha'_le : a' ≤ w₀ + w₁ := (div_le_iff₀ hα).mpr (by linarith)
        have hb' : 0 ≤ b' := sub_nonneg.mpr ha'_le
        have hmem := hBaryMemHull (A := u) (B := y) (C := z) ha' hb' hw₂
          (by dsimp only [a', b']; linarith)
        have hEq : a' • u + b' • y + w₂ • z = w₀ • x + w₁ • y + w₂ • z := by
          have haα : a' * α = w₀ := div_mul_cancel₀ w₀ hα_ne
          have hbβ : a' * β + b' = w₁ := by
            calc a' * β + b' = (w₀ + w₁) - a' * (1 - β) := by dsimp only [b']; ring
              _ = (w₀ + w₁) - a' * α := by rw [show 1 - β = α by linarith]
              _ = w₁ := by rw [haα]; ring
          rw [← hu_eq, smul_add, smul_smul, smul_smul, add_assoc ((a' * α) • x),
            ← add_smul, haα, hbβ]
        rwa [hEq] at hmem
    have hK_perm : K.Perm (t₀ :: (K₁ ++ K₂)) := by
      rw [hK_eq]
      exact List.perm_middle
    have hCarrierEq : annSurfCarrier K' = annSurfCarrier K := by
      ext p
      dsimp only [annSurfCarrier, K']
      constructor
      · rintro ⟨t', ht', hp⟩
        simp only [List.mem_cons] at ht'
        rcases ht' with rfl | rfl | ht_rest
        · exact ⟨t₀, ht₀_mem, hTriSub1 hp⟩
        · exact ⟨t₀, ht₀_mem, hTriSub2 hp⟩
        · exact ⟨t', hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht_rest), hp⟩
      · rintro ⟨τ, hτ, hp⟩
        have hτ' := hK_perm.subset hτ
        simp only [List.mem_cons] at hτ'
        rcases hτ' with rfl | hτ_rest
        · rw [← hTriSplit] at hp
          rcases hp with hp1 | hp2
          · exact ⟨(x, u, z), List.mem_cons_self, hp1⟩
          · exact ⟨(u, y, z), List.mem_cons_of_mem _ List.mem_cons_self, hp2⟩
        · exact ⟨τ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hτ_rest), hp⟩
    have hRefines : ∀ t' ∈ K', ∃ τ ∈ K, annTriSet t' ⊆ annTriSet τ := by
      intro t' ht'
      dsimp only [K'] at ht'
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | rfl | ht_rest
      · exact ⟨t₀, ht₀_mem, hTriSub1⟩
      · exact ⟨t₀, ht₀_mem, hTriSub2⟩
      · exact ⟨t', hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht_rest), Set.Subset.rfl⟩
    have hDirPerm0 : (annDirEdges K).Perm
        ([(t₀.1, t₀.2.1), (t₀.2.1, t₀.2.2), (t₀.2.2, t₀.1)] ++ annDirEdges (K₁ ++ K₂)) :=
      hDirFlatMapPerm hK_perm
    have hxy_in_t0 : (x, y) ∈ [(t₀.1, t₀.2.1), (t₀.2.1, t₀.2.2), (t₀.2.2, t₀.1)] := by
      rcases ht₀_cyc with rfl | rfl | rfl <;> simp
    have hxy_ndir_rest : (x, y) ∉ annDirEdges (K₁ ++ K₂) := by
      have hnd := hDirPerm0.nodup_iff.mp hNodupDir
      exact fun h => (List.nodup_append.mp hnd).2.2 (x, y) hxy_in_t0 (x, y) h rfl
    have hExclXY : ∀ t₂ ∈ K₁ ++ K₂,
        ¬ (x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      rintro t₂ ht₂ ⟨hx_t₂, hy_t₂⟩
      have hEdge_t₂ : (x, y) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] ∨
          (y, x) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_t₂ hy_t₂
        rcases hx_t₂ with rfl | rfl | rfl <;> rcases hy_t₂ with rfl | rfl | rfl
        · exact False.elim (hDist.1 rfl)
        · exact Or.inl (List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact Or.inr (List.mem_cons_self)
        · exact False.elim (hDist.1 rfl)
        · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact False.elim (hDist.1 rfl)
      rcases hEdge_t₂ with hxy2 | hyx2
      · exact hxy_ndir_rest (List.mem_flatMap.mpr ⟨t₂, ht₂, hxy2⟩)
      · have ht₂_K : t₂ ∈ K := hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht₂)
        exact hyx_ndir (List.mem_flatMap.mpr ⟨t₂, ht₂_K, hyx2⟩)
    have hSubPair12 : annTriSet (x, u, z) ∩ annTriSet (u, y, z) ⊆
        convexHull ℝ (({x, u, z} : Set R3) ∩ ({u, y, z} : Set R3)) := by
      rintro p ⟨hp1, hp2⟩
      obtain ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, _, _, _, hp_eq₁⟩ :=
        hSubSupport Set.Subset.rfl p hp1
      obtain ⟨b₂, a₂, c₂, hb₂, ha₂, hc₂, hsum₂, _, _, _, hp_eq₂⟩ :=
        hSubSupport Set.Subset.rfl p hp2
      have hExpand₁ : a₁ • x + b₁ • u + c₁ • z =
          (a₁ + b₁ * α) • x + (b₁ * β) • y + c₁ • z := by
        rw [← hu_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have hExpand₂ : b₂ • u + a₂ • y + c₂ • z =
          (b₂ * α) • x + (a₂ + b₂ * β) • y + c₂ • z := by
        rw [← hu_eq, smul_add, smul_smul, smul_smul, add_assoc ((b₂ * α) • x), ← add_smul,
          add_comm (b₂ * β) a₂]
      have hWsum₁ : (a₁ + b₁ * α) + b₁ * β + c₁ = 1 := by
        calc (a₁ + b₁ * α) + b₁ * β + c₁ = a₁ + b₁ * (α + β) + c₁ := by ring
          _ = a₁ + b₁ * 1 + c₁ := by rw [hαβ]
          _ = 1 := by linarith
      have hWsum₂ : b₂ * α + (a₂ + b₂ * β) + c₂ = 1 := by
        calc b₂ * α + (a₂ + b₂ * β) + c₂ = b₂ * (α + β) + a₂ + c₂ := by ring
          _ = b₂ * 1 + a₂ + c₂ := by rw [hαβ]
          _ = 1 := by linarith
      have hUniq := hBaryUniq
        (w₀ := a₁ + b₁ * α) (w₁ := b₁ * β) (w₂ := c₁)
        (u₀ := b₂ * α) (u₁ := a₂ + b₂ * β) (u₂ := c₂)
        hWsum₁ hWsum₂ (by rw [← hExpand₁, ← hExpand₂, hp_eq₁, hp_eq₂])
      have hb_diff_β : 0 ≤ (b₁ - b₂) * β := by
        have hEq : (b₁ - b₂) * β = a₂ := by
          calc (b₁ - b₂) * β = b₁ * β - b₂ * β := sub_mul b₁ b₂ β
            _ = a₂ := by linarith [hUniq.2.1]
        linarith
      have hb_ge : 0 ≤ b₁ - b₂ := (mul_nonneg_iff_of_pos_right hβ).mp hb_diff_β
      have hb_diff_α : 0 ≤ (b₁ - b₂) * α := mul_nonneg hb_ge (le_of_lt hα)
      have ha₁_zero : a₁ = 0 := by
        have hEq : a₁ + (b₁ - b₂) * α = 0 := by
          calc a₁ + (b₁ - b₂) * α = (a₁ + b₁ * α) - b₂ * α := by ring
            _ = 0 := by linarith [hUniq.1]
        linarith
      have hseg_uz : p ∈ segment ℝ u z := by
        refine ⟨b₁, c₁, hb₁, hc₁, by linarith, ?_⟩
        rw [← hp_eq₁, ha₁_zero, zero_smul, zero_add]
      rw [← convexHull_pair] at hseg_uz
      refine convexHull_mono ?_ hseg_uz
      intro q hq
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      rcases hq with hqu | hqz
      · exact ⟨Or.inr (Or.inl hqu), Or.inl hqu⟩
      · exact ⟨Or.inr (Or.inr hqz), Or.inr (Or.inr hqz)⟩
    have hSub1Rest : ∀ t₂ ∈ K₁ ++ K₂,
        annTriSet (x, u, z) ∩ annTriSet t₂ ⊆
          convexHull ℝ (({x, u, z} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₂ ht₂ p ⟨hp1, hp2⟩
      have ht₂_K : t₂ ∈ K := hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht₂)
      have hp_inter : p ∈ annTriSet t₀ ∩ annTriSet t₂ := ⟨hTriSub1 hp1, hp2⟩
      rw [hConf t₀ ht₀_mem t₂ ht₂_K, hSet_t₀] at hp_inter
      by_cases hy_t₂ : y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
      · have hnx_t₂ : x ∉ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
          fun hx_t₂ => hExclXY t₂ ht₂ ⟨hx_t₂, hy_t₂⟩
        obtain ⟨w₀, w₁, w₂, _, _, _, hwsum, hSuppX, _, hSuppZ, hp_w⟩ :=
          hSubSupport (A := x) (B := y) (C := z) Set.inter_subset_left p hp_inter
        have hw₀_zero : w₀ = 0 := by
          by_contra hne
          exact hnx_t₂ (hSuppX hne).2
        obtain ⟨a, b, c, ha, hb, _, hsum_abc, _, _, _, hp_abc⟩ :=
          hSubSupport Set.Subset.rfl p hp1
        have hExpand : a • x + b • u + c • z = (a + b * α) • x + (b * β) • y + c • z := by
          rw [← hu_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        have hWsum_abc : (a + b * α) + b * β + c = 1 := by
          calc (a + b * α) + b * β + c = a + b * (α + β) + c := by ring
            _ = a + b * 1 + c := by rw [hαβ]
            _ = 1 := by linarith
        have hUniq := hBaryUniq
          (w₀ := a + b * α) (w₁ := b * β) (w₂ := c)
          (u₀ := w₀) (u₁ := w₁) (u₂ := w₂)
          hWsum_abc hwsum (by rw [← hExpand, hp_abc, hp_w])
        have hbα_nonneg : 0 ≤ b * α := mul_nonneg hb (le_of_lt hα)
        have ha0 : a = 0 := by linarith [hUniq.1, hw₀_zero]
        have hbα0 : b * α = 0 := by linarith [hUniq.1, hw₀_zero]
        have hb0 : b = 0 := by
          rcases mul_eq_zero.mp hbα0 with hb0 | hα0
          · exact hb0
          · linarith
        have hc1 : c = 1 := by linarith
        have hw₂_ne : w₂ ≠ 0 := by linarith [hUniq.2.2]
        have hz_t₂ : z ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := (hSuppZ hw₂_ne).2
        have hp_z : p = z := by
          rw [← hp_abc, ha0, hb0, hc1, zero_smul, zero_smul, one_smul, zero_add, zero_add]
        rw [hp_z]
        exact subset_convexHull ℝ _ ⟨Set.mem_insert_of_mem x
          (Set.mem_insert_of_mem u (Set.mem_singleton z)), hz_t₂⟩
      · refine convexHull_mono ?_ hp_inter
        rintro q ⟨hq1, hq2⟩
        refine ⟨?_, hq2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 ⊢
        rcases hq1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hy_t₂ hq2)
        · exact Or.inr (Or.inr rfl)
    have hSub2Rest : ∀ t₂ ∈ K₁ ++ K₂,
        annTriSet (u, y, z) ∩ annTriSet t₂ ⊆
          convexHull ℝ (({u, y, z} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₂ ht₂ p ⟨hp1, hp2⟩
      have ht₂_K : t₂ ∈ K := hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht₂)
      have hp_inter : p ∈ annTriSet t₀ ∩ annTriSet t₂ := ⟨hTriSub2 hp1, hp2⟩
      rw [hConf t₀ ht₀_mem t₂ ht₂_K, hSet_t₀] at hp_inter
      by_cases hx_t₂ : x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
      · have hny_t₂ : y ∉ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
          fun hy_t₂ => hExclXY t₂ ht₂ ⟨hx_t₂, hy_t₂⟩
        obtain ⟨w₀, w₁, w₂, _, _, _, hwsum, _, hSuppY, hSuppZ, hp_w⟩ :=
          hSubSupport (A := x) (B := y) (C := z) Set.inter_subset_left p hp_inter
        have hw₁_zero : w₁ = 0 := by
          by_contra hne
          exact hny_t₂ (hSuppY hne).2
        obtain ⟨b, a, c, hb, ha, _, hsum_abc, _, _, _, hp_abc⟩ :=
          hSubSupport Set.Subset.rfl p hp1
        have hExpand : b • u + a • y + c • z = (b * α) • x + (a + b * β) • y + c • z := by
          rw [← hu_eq, smul_add, smul_smul, smul_smul, add_assoc ((b * α) • x), ← add_smul,
            add_comm (b * β) a]
        have hWsum_abc : b * α + (a + b * β) + c = 1 := by
          calc b * α + (a + b * β) + c = b * (α + β) + a + c := by ring
            _ = b * 1 + a + c := by rw [hαβ]
            _ = 1 := by linarith
        have hUniq := hBaryUniq
          (w₀ := b * α) (w₁ := a + b * β) (w₂ := c)
          (u₀ := w₀) (u₁ := w₁) (u₂ := w₂)
          hWsum_abc hwsum (by rw [← hExpand, hp_abc, hp_w])
        have hbβ_nonneg : 0 ≤ b * β := mul_nonneg hb (le_of_lt hβ)
        have ha0 : a = 0 := by linarith [hUniq.2.1, hw₁_zero]
        have hbβ0 : b * β = 0 := by linarith [hUniq.2.1, hw₁_zero]
        have hb0 : b = 0 := by
          rcases mul_eq_zero.mp hbβ0 with hb0 | hβ0
          · exact hb0
          · linarith
        have hc1 : c = 1 := by linarith
        have hw₂_ne : w₂ ≠ 0 := by linarith [hUniq.2.2]
        have hz_t₂ : z ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := (hSuppZ hw₂_ne).2
        have hp_z : p = z := by
          rw [← hp_abc, ha0, hb0, hc1, zero_smul, zero_smul, one_smul, zero_add, zero_add]
        rw [hp_z]
        exact subset_convexHull ℝ _ ⟨Set.mem_insert_of_mem u
          (Set.mem_insert_of_mem y (Set.mem_singleton z)), hz_t₂⟩
      · refine convexHull_mono ?_ hp_inter
        rintro q ⟨hq1, hq2⟩
        refine ⟨?_, hq2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq1 ⊢
        rcases hq1 with rfl | rfl | rfl
        · exact False.elim (hx_t₂ hq2)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    refine ⟨hNC_xuz, hNC_uyz, hTriSplit, hSegSplit, hCarrierEq, hRefines, ?_⟩
    intro t₁ ht₁ t₂ ht₂
    apply Set.Subset.antisymm
    · dsimp only [K'] at ht₁ ht₂
      simp only [List.mem_cons] at ht₁ ht₂
      rcases ht₁ with rfl | rfl | ht₁_rest
      · rcases ht₂ with rfl | rfl | ht₂_rest
        · rw [Set.inter_self, Set.inter_self]; rfl
        · exact hSubPair12
        · exact hSub1Rest t₂ ht₂_rest
      · rcases ht₂ with rfl | rfl | ht₂_rest
        · rw [Set.inter_comm, Set.inter_comm ({u, y, z} : Set R3)]
          exact hSubPair12
        · rw [Set.inter_self, Set.inter_self]; rfl
        · exact hSub2Rest t₂ ht₂_rest
      · rcases ht₂ with rfl | rfl | ht₂_rest
        · rw [Set.inter_comm, Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
          exact hSub1Rest t₁ ht₁_rest
        · rw [Set.inter_comm, Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
          exact hSub2Rest t₁ ht₁_rest
        · have h1K : t₁ ∈ K := hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht₁_rest)
          have h2K : t₂ ∈ K := hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht₂_rest)
          exact (hConf t₁ h1K t₂ h2K).subset
    · exact convexHull_min
        (fun q hq => ⟨subset_convexHull ℝ _ hq.1, subset_convexHull ℝ _ hq.2⟩)
        ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  
  
  
  have hPillar2 : ∀ (K K₁ K₂ : List AnnTri3) (t₀ : AnnTri3) (x y z u : R3),
      K.Nodup →
      (annDirEdges K).Nodup →
      K = K₁ ++ t₀ :: K₂ →
      (t₀ = (x, y, z) ∨ t₀ = (y, z, x) ∨ t₀ = (z, x, y)) →
      (x ≠ y ∧ y ≠ z ∧ z ≠ x) →
      (x, y) ∈ annBdryEdges K →
      u ∉ annSurfVerts K →
      segment ℝ x u ∪ segment ℝ u y = segment ℝ x y →
      (let K' : List AnnTri3 := (x, u, z) :: (u, y, z) :: (K₁ ++ K₂)
       K'.Nodup ∧
       (annDirEdges K').Nodup ∧
       annBdryCarrier K' = annBdryCarrier K ∧
       (∀ v : R3, v ∈ annSurfVerts K' ↔ v = u ∨ v ∈ annSurfVerts K) ∧
       annNegTwoChi K' = annNegTwoChi K) := by
    intro K K₁ K₂ t₀ x y z u hNodupK hNodupDir hK_eq ht₀_cyc hDist hxy_bdry hu_nmem hSegSplit K'
    let K_rest : List AnnTri3 := K₁ ++ K₂
    have hK_perm : K.Perm (t₀ :: K_rest) := by
      rw [hK_eq]
      exact List.perm_middle
    have hNodupRest : K_rest.Nodup :=
      (List.nodup_cons.mp (hK_perm.nodup_iff.mp hNodupK)).2
    have hMemVertsK : ∀ {t : AnnTri3}, t ∈ K →
        t.1 ∈ annSurfVerts K ∧ t.2.1 ∈ annSurfVerts K ∧ t.2.2 ∈ annSurfVerts K := by
      intro t ht
      dsimp only [annSurfVerts]
      simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    have ht₀_mem : t₀ ∈ K := hK_perm.symm.subset List.mem_cons_self
    have hXYZ_in_V : x ∈ annSurfVerts K ∧ y ∈ annSurfVerts K ∧ z ∈ annSurfVerts K := by
      have hv := hMemVertsK ht₀_mem
      rcases ht₀_cyc with rfl | rfl | rfl
      · exact hv
      · exact ⟨hv.2.2, hv.1, hv.2.1⟩
      · exact ⟨hv.2.1, hv.2.2, hv.1⟩
    have hux : u ≠ x := fun h => hu_nmem (h ▸ hXYZ_in_V.1)
    have huy : u ≠ y := fun h => hu_nmem (h ▸ hXYZ_in_V.2.1)
    have huz : u ≠ z := fun h => hu_nmem (h ▸ hXYZ_in_V.2.2)
    have hu_not_in_rest : ∀ t ∈ K_rest, t.1 ≠ u ∧ t.2.1 ≠ u ∧ t.2.2 ≠ u := by
      intro t ht
      have hv := hMemVertsK (hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht))
      exact ⟨fun h => hu_nmem (h ▸ hv.1),
             fun h => hu_nmem (h ▸ hv.2.1),
             fun h => hu_nmem (h ▸ hv.2.2)⟩
    have hNodupK' : K'.Nodup := by
      dsimp only [K']
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hNodupRest⟩
      · simp only [List.mem_cons]
        rintro (hEq | hmem)
        · exact hux (Prod.mk.inj hEq).1.symm
        · exact (hu_not_in_rest _ hmem).2.1 rfl
      · intro hmem
        exact (hu_not_in_rest _ hmem).1 rfl
    have hTriEdgesPerm : [(t₀.1, t₀.2.1), (t₀.2.1, t₀.2.2), (t₀.2.2, t₀.1)].Perm
        [(x, y), (y, z), (z, x)] := by
      rcases ht₀_cyc with ht₀_eq | ht₀_eq | ht₀_eq
      · rw [ht₀_eq]
      · rw [ht₀_eq]
        exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      · rw [ht₀_eq]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    have hDirPermK0 : (annDirEdges K).Perm
        ([(x, y), (y, z), (z, x)] ++ annDirEdges K_rest) :=
      (hDirFlatMapPerm hK_perm).trans (hTriEdgesPerm.append_right _)
    let L_keep : List (R3 × R3) := (z, x) :: (y, z) :: annDirEdges K_rest
    have hDirPermK : (annDirEdges K).Perm ((x, y) :: L_keep) := by
      refine hDirPermK0.trans ?_
      dsimp only [L_keep]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    have hNodupDirUnpack := hDirPermK0.nodup_iff.mp hNodupDir
    have hNodupDirRest : (annDirEdges K_rest).Nodup :=
      (List.nodup_append.mp hNodupDirUnpack).2.1
    have hyz_nrest : (y, z) ∉ annDirEdges K_rest :=
      fun h => (List.nodup_append.mp hNodupDirUnpack).2.2 (y, z)
        (List.mem_cons_of_mem _ List.mem_cons_self) (y, z) h rfl
    have hzx_nrest : (z, x) ∉ annDirEdges K_rest :=
      fun h => (List.nodup_append.mp hNodupDirUnpack).2.2 (z, x)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (z, x) h rfl
    have hDirK_no_u : ∀ e ∈ annDirEdges K, e.1 ≠ u ∧ e.2 ≠ u := by
      intro e he
      obtain ⟨t, ht, het⟩ := List.mem_flatMap.mp he
      have hv := hMemVertsK ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with rfl | rfl | rfl
      · exact ⟨fun h => hu_nmem (h ▸ hv.1), fun h => hu_nmem (h ▸ hv.2.1)⟩
      · exact ⟨fun h => hu_nmem (h ▸ hv.2.1), fun h => hu_nmem (h ▸ hv.2.2)⟩
      · exact ⟨fun h => hu_nmem (h ▸ hv.2.2), fun h => hu_nmem (h ▸ hv.1)⟩
    have hDirRest_no_u : ∀ e ∈ annDirEdges K_rest, e.1 ≠ u ∧ e.2 ≠ u := by
      intro e he
      exact hDirK_no_u e (hDirPermK.symm.subset (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))))
    have hDirK'_eq : annDirEdges K' =
        [(x, u), (u, z), (z, x), (u, y), (y, z), (z, u)] ++ annDirEdges K_rest := rfl
    have hNodupDirK' : (annDirEdges K').Nodup := by
      rw [hDirK'_eq, List.nodup_append]
      refine ⟨?_, hNodupDirRest, ?_⟩
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_false_eq_true, and_self, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact hux h.symm
          · exact hDist.2.2 h.symm
          · exact hux h.symm
          · exact hDist.1 h
          · exact hDist.2.2 h.symm
        · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact huz h
          · exact hDist.2.1 h.symm
          · exact huy h
          · exact huz h
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · exact huz h.symm
          · exact hDist.2.1 h.symm
          · exact hux h.symm
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact huy h
          · exact huz h
        · exact ⟨fun ⟨h, _⟩ => hDist.2.1 h, trivial⟩
      · intro e he e' he' hEq
        subst hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hDirRest_no_u _ he').2 rfl
        · exact (hDirRest_no_u _ he').1 rfl
        · exact hzx_nrest he'
        · exact (hDirRest_no_u _ he').1 rfl
        · exact hyz_nrest he'
        · exact (hDirRest_no_u _ he').2 rfl
    have hDirPermK' : (annDirEdges K').Perm
        ((x, u) :: (u, y) :: (u, z) :: (z, u) :: L_keep) := by
      rw [hDirK'_eq]
      dsimp only [L_keep]
      apply List.Perm.cons
      have h1 : ([(u, z), (z, x), (u, y), (y, z), (z, u)] ++ annDirEdges K_rest).Perm
          ((u, z) :: (u, y) :: (z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest) :=
        List.Perm.cons _ (List.Perm.swap _ _ _)
      have h2 : ((u, z) :: (u, y) :: (z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest).Perm
          ((u, y) :: (u, z) :: (z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest) :=
        List.Perm.swap _ _ _
      have h3 : ((z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest).Perm
          ((z, u) :: (z, x) :: (y, z) :: annDirEdges K_rest) :=
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      exact (h1.trans h2).trans (List.Perm.cons _ (List.Perm.cons _ h3))
    let pK : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)
    let pK' : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges K') (Classical.propDecidable _)
    have hyx_ndir : (y, x) ∉ annDirEdges K :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hxy_bdry).2
    have hLkeep_sub : ∀ e ∈ L_keep, e ∈ annDirEdges K :=
      fun e he => hDirPermK.symm.subset (List.mem_cons_of_mem _ he)
    have hpK_xy : pK (x, y) = true :=
      @decide_eq_true _ (Classical.propDecidable _) hyx_ndir
    have hpK'_xu : pK' (x, u) = true := by
      dsimp only [pK']
      apply @decide_eq_true _ (Classical.propDecidable _)
      intro hmem
      have hmem' := hDirPermK'.subset hmem
      simp only [List.mem_cons, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | hL
      · exact hux h
      · exact hDist.1 h
      · exact hDist.2.2 h.symm
      · exact huz h
      · exact (hDirK_no_u _ (hLkeep_sub _ hL)).1 rfl
    have hpK'_uy : pK' (u, y) = true := by
      dsimp only [pK']
      apply @decide_eq_true _ (Classical.propDecidable _)
      intro hmem
      have hmem' := hDirPermK'.subset hmem
      simp only [List.mem_cons, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hL
      · exact hDist.1 h.symm
      · exact huy h.symm
      · exact huy h.symm
      · exact hDist.2.1 h
      · exact (hDirK_no_u _ (hLkeep_sub _ hL)).2 rfl
    have hpK'_uz : pK' (u, z) = false := by
      dsimp only [pK']
      apply @decide_eq_false _ (Classical.propDecidable _)
      exact fun h => h (hDirPermK'.symm.subset
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hpK'_zu : pK' (z, u) = false := by
      dsimp only [pK']
      apply @decide_eq_false _ (Classical.propDecidable _)
      exact fun h => h (hDirPermK'.symm.subset
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hFilterCongr : List.filter pK' L_keep = List.filter pK L_keep := by
      refine List.filter_congr (fun e he => ?_)
      have heK : e ∈ annDirEdges K := hLkeep_sub e he
      have hnu := hDirK_no_u e heK
      have hne_yx : e ≠ (y, x) := fun h => hyx_ndir (h ▸ heK)
      have hRevEquiv : (e.2, e.1) ∈ annDirEdges K' ↔ (e.2, e.1) ∈ annDirEdges K := by
        rw [hDirPermK'.mem_iff, hDirPermK.mem_iff]
        simp only [List.mem_cons]
        constructor
        · rintro (h | h | h | h | hL)
          · exact False.elim (hnu.1 (Prod.mk.inj h).2)
          · exact False.elim (hnu.2 (Prod.mk.inj h).1)
          · exact False.elim (hnu.2 (Prod.mk.inj h).1)
          · exact False.elim (hnu.1 (Prod.mk.inj h).2)
          · exact Or.inr hL
        · rintro (h | hL)
          · exfalso
            exact hne_yx (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          · exact Or.inr (Or.inr (Or.inr (Or.inr hL)))
      dsimp only [pK', pK]
      by_cases hIn : (e.2, e.1) ∈ annDirEdges K
      · rw [@decide_eq_false _ (Classical.propDecidable _) (not_not.mpr (hRevEquiv.mpr hIn)),
            @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hIn)]
      · rw [@decide_eq_true _ (Classical.propDecidable _) (fun h => hIn (hRevEquiv.mp h)),
            @decide_eq_true _ (Classical.propDecidable _) hIn]
    let B_keep : List (R3 × R3) := L_keep.filter pK
    have hBdryPermK : (annBdryEdges K).Perm ((x, y) :: B_keep) := by
      have h1 : (annBdryEdges K).Perm (((x, y) :: L_keep).filter pK) :=
        hDirPermK.filter pK
      simpa only [List.filter_cons, hpK_xy, ↓reduceIte, B_keep] using h1
    have hBdryPermK' : (annBdryEdges K').Perm ((x, u) :: (u, y) :: B_keep) := by
      have h1 : (annBdryEdges K').Perm
          (((x, u) :: (u, y) :: (u, z) :: (z, u) :: L_keep).filter pK') :=
        hDirPermK'.filter pK'
      simpa only [List.filter_cons, hpK'_xu, hpK'_uy, hpK'_uz, hpK'_zu,
        ↓reduceIte, Bool.false_eq_true, hFilterCongr, B_keep] using h1
    have hBdryCarEq : annBdryCarrier K' = annBdryCarrier K := by
      ext q
      dsimp only [annBdryCarrier]
      constructor
      · rintro ⟨e, he, hq⟩
        have he' := hBdryPermK'.subset he
        simp only [List.mem_cons] at he'
        rcases he' with rfl | rfl | heB
        · refine ⟨(x, y), hBdryPermK.symm.subset List.mem_cons_self, ?_⟩
          rw [← hSegSplit]; exact Or.inl hq
        · refine ⟨(x, y), hBdryPermK.symm.subset List.mem_cons_self, ?_⟩
          rw [← hSegSplit]; exact Or.inr hq
        · exact ⟨e, hBdryPermK.symm.subset (List.mem_cons_of_mem _ heB), hq⟩
      · rintro ⟨e, he, hq⟩
        have he' := hBdryPermK.subset he
        simp only [List.mem_cons] at he'
        rcases he' with rfl | heB
        · dsimp only at hq
          rw [← hSegSplit] at hq
          rcases hq with hq1 | hq2
          · exact ⟨(x, u), hBdryPermK'.symm.subset List.mem_cons_self, hq1⟩
          · exact ⟨(u, y), hBdryPermK'.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self), hq2⟩
        · exact ⟨e, hBdryPermK'.symm.subset
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ heB)), hq⟩
    have hSet_t₀ : ∀ v : R3,
        (v = t₀.1 ∨ v = t₀.2.1 ∨ v = t₀.2.2) ↔ (v = x ∨ v = y ∨ v = z) := by
      intro v
      rcases ht₀_cyc with rfl | rfl | rfl
      · exact Iff.rfl
      · exact ⟨fun
          | Or.inl h => Or.inr (Or.inl h)
          | Or.inr (Or.inl h) => Or.inr (Or.inr h)
          | Or.inr (Or.inr h) => Or.inl h,
          fun
          | Or.inl h => Or.inr (Or.inr h)
          | Or.inr (Or.inl h) => Or.inl h
          | Or.inr (Or.inr h) => Or.inr (Or.inl h)⟩
      · exact ⟨fun
          | Or.inl h => Or.inr (Or.inr h)
          | Or.inr (Or.inl h) => Or.inl h
          | Or.inr (Or.inr h) => Or.inr (Or.inl h),
          fun
          | Or.inl h => Or.inr (Or.inl h)
          | Or.inr (Or.inl h) => Or.inr (Or.inr h)
          | Or.inr (Or.inr h) => Or.inl h⟩
    have hVertsIff : ∀ v : R3, v ∈ annSurfVerts K' ↔ v = u ∨ v ∈ annSurfVerts K := by
      intro v
      dsimp only [annSurfVerts, K']
      rw [@List.mem_dedup R3 (Classical.decEq R3), @List.mem_dedup R3 (Classical.decEq R3),
        List.mem_flatMap, List.mem_flatMap]
      constructor
      · rintro ⟨t', ht', hvt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht' hvt
        rcases ht' with ht'_eq | ht'_eq | ht_rest
        · rw [ht'_eq] at hvt
          rcases hvt with hvx | hvu | hvz
          · rw [hvx]
            exact Or.inr ⟨t₀, ht₀_mem, by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact (hSet_t₀ x).mpr (Or.inl rfl)⟩
          · exact Or.inl hvu
          · rw [hvz]
            exact Or.inr ⟨t₀, ht₀_mem, by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact (hSet_t₀ z).mpr (Or.inr (Or.inr rfl))⟩
        · rw [ht'_eq] at hvt
          rcases hvt with hvu | hvy | hvz
          · exact Or.inl hvu
          · rw [hvy]
            exact Or.inr ⟨t₀, ht₀_mem, by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact (hSet_t₀ y).mpr (Or.inr (Or.inl rfl))⟩
          · rw [hvz]
            exact Or.inr ⟨t₀, ht₀_mem, by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact (hSet_t₀ z).mpr (Or.inr (Or.inr rfl))⟩
        · exact Or.inr ⟨t', hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht_rest),
            by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hvt⟩
      · rintro (hvu | ⟨t, ht, hvt⟩)
        · rw [hvu]
          exact ⟨(x, u, z), List.mem_cons_self,
            List.mem_cons_of_mem _ List.mem_cons_self⟩
        · have ht' := hK_perm.subset ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht' hvt
          rcases ht' with ht_eq | ht_rest
          · rw [ht_eq] at hvt
            rcases (hSet_t₀ v).mp hvt with hvx | hvy | hvz
            · rw [hvx]
              exact ⟨(x, u, z), List.mem_cons_self, List.mem_cons_self⟩
            · rw [hvy]
              exact ⟨(u, y, z), List.mem_cons_of_mem _ List.mem_cons_self,
                List.mem_cons_of_mem _ List.mem_cons_self⟩
            · rw [hvz]
              exact ⟨(x, u, z), List.mem_cons_self,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          · exact ⟨t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht_rest),
              by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hvt⟩
    have hNodupVK' : (annSurfVerts K').Nodup :=
      @List.nodup_dedup R3 (Classical.decEq R3) _
    have hNodupVK : (annSurfVerts K).Nodup :=
      @List.nodup_dedup R3 (Classical.decEq R3) _
    have hPermVerts : (annSurfVerts K').Perm (u :: annSurfVerts K) := by
      rw [List.perm_ext_iff_of_nodup hNodupVK' (List.nodup_cons.mpr ⟨hu_nmem, hNodupVK⟩)]
      intro v
      rw [hVertsIff, List.mem_cons]
    have hLenK : K.length = K_rest.length + 1 := by
      simpa using hK_perm.length_eq
    have hLenK' : K'.length = K.length + 1 := by
      change K_rest.length + 2 = K.length + 1
      omega
    have hLenB : (annBdryEdges K).length = B_keep.length + 1 := by
      simpa using hBdryPermK.length_eq
    have hLenB' : (annBdryEdges K').length = B_keep.length + 2 := by
      simpa using hBdryPermK'.length_eq
    have hLenV' : (annSurfVerts K').length = (annSurfVerts K).length + 1 := by
      simpa using hPermVerts.length_eq
    have hChiEq : annNegTwoChi K' = annNegTwoChi K := by
      dsimp only [annNegTwoChi]
      rw [hLenK', hLenB', hLenB, hLenV']
      omega
    exact ⟨hNodupK', hNodupDirK', hBdryCarEq, hVertsIff, hChiEq⟩

  
  
  
  have hPillar3 : ∀ (K : List AnnTri3), IsOrientedTriSurf2 K →
      (∀ e₁ ∈ annBdryEdges K, ∀ e₂ ∈ annBdryEdges K,
        (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂)) ∧
      (∀ (K₁ K₂ : List AnnTri3) (t₀ : AnnTri3) (x y z u : R3),
        K = K₁ ++ t₀ :: K₂ →
        (t₀ = (x, y, z) ∨ t₀ = (y, z, x) ∨ t₀ = (z, x, y)) →
        (x, y) ∈ annBdryEdges K →
        u ∉ annSurfVerts K →
        (let K' : List AnnTri3 := (x, u, z) :: (u, y, z) :: (K₁ ++ K₂)
         ∀ v : R3, v = u ∨ v ∈ annSurfVerts K → IsValidVertexFan (annLinkArrows K' v) v)) := by
    intro K hOriK
    obtain ⟨_, _, hNonCol, _, hFans⟩ := hOriK
    have hTriDist : ∀ {t : AnnTri3}, t ∈ K → t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
      fun ht => hNonColDist (hNonCol _ ht)
    let adjPairs : List R3 → List (R3 × R3) := fun L => L.zip L.tail
    have hLinBridge : ∀ us : List R3,
        ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))) = adjPairs us := by
      intro us
      apply List.ext_getElem
      · simp [adjPairs, List.length_zip, List.length_tail]
      · intro i h1 h2
        simp [adjPairs, List.getElem_zip, List.getElem_tail]
    have hCycBridge : ∀ (a : R3) (tl : List R3),
        let us := a :: tl
        ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        adjPairs (us ++ [a]) := by
      intro a tl us
      apply List.ext_getElem
      · simp [us, adjPairs, List.length_zip]
      · intro i h1 h2
        simp only [List.length_map, List.length_finRange] at h1
        have hfin_val : ((List.finRange us.length)[i]'(by simp [h1])).val = i := by simp
        simp only [List.getElem_map, hfin_val, adjPairs, List.getElem_zip, List.getElem_tail]
        congr 1
        · exact (List.getElem_append_left h1).symm
        · by_cases hi : i + 1 < us.length
          · simp only [Nat.mod_eq_of_lt hi, List.getElem_append_left hi]
          · have hEq : i + 1 = us.length := by omega
            simp only [hEq, Nat.mod_self, List.getElem_append_right (le_refl us.length),
              Nat.sub_self]
            rfl
    have hAdjSndCons : ∀ (a : R3) (tl : List R3),
        (adjPairs (a :: tl)).map Prod.snd = tl := by
      intro a tl
      induction tl generalizing a with
      | nil => rfl
      | cons b tl' ih => exact congrArg (b :: ·) (ih b)
    have hAdjFstSnoc : ∀ (L : List R3) (b : R3),
        (adjPairs (L ++ [b])).map Prod.fst = L := by
      intro L b
      induction L with
      | nil => rfl
      | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons c tl' => exact congrArg (a :: ·) ih
    have hAdjMem : ∀ {L : List R3} {p : R3 × R3},
        p ∈ adjPairs L → p.1 ∈ L ∧ p.2 ∈ L := by
      intro L
      induction L with
      | nil => intro p hp; cases hp
      | cons a tl ih =>
        cases tl with
        | nil => intro p hp; cases hp
        | cons b tl' =>
          intro p hp
          simp only [adjPairs, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
          · obtain ⟨h1, h2⟩ := ih hp'
            exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    have hAdjSnoc2 : ∀ (L : List R3) (a b : R3),
        adjPairs (L ++ [a, b]) = adjPairs (L ++ [a]) ++ [(a, b)] := by
      intro L a b
      induction L with
      | nil => rfl
      | cons c tl ih =>
        cases tl with
        | nil => rfl
        | cons d tl' => exact congrArg ((c, d) :: ·) ih
    have hAdjSplit : ∀ {L : List R3} {a b : R3},
        (a, b) ∈ adjPairs L → ∃ L₁ L₂ : List R3, L = L₁ ++ a :: b :: L₂ := by
      intro L a b
      induction L with
      | nil => intro h; cases h
      | cons c tl ih =>
        cases tl with
        | nil => intro h; cases h
        | cons d tl' =>
          intro h
          simp only [adjPairs, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
          rcases h with hEq | hrest
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨[], tl', rfl⟩
          · obtain ⟨L₁', L₂, hEq⟩ := ih hrest
            exact ⟨c :: L₁', L₂, by rw [hEq, List.cons_append]⟩
    have hAdjSplicePerm : ∀ (L₁ L₂ : List R3) (a b m : R3),
        ∃ M : List (R3 × R3),
          (adjPairs (L₁ ++ a :: b :: L₂)).Perm ((a, b) :: M) ∧
          (adjPairs (L₁ ++ a :: m :: b :: L₂)).Perm ((a, m) :: (m, b) :: M) := by
      intro L₁ L₂ a b m
      induction L₁ with
      | nil =>
        exact ⟨adjPairs (b :: L₂), List.Perm.refl _, List.Perm.refl _⟩
      | cons c L₁' ih =>
        obtain ⟨M', hP1, hP2⟩ := ih
        cases L₁' with
        | nil =>
          refine ⟨(c, a) :: adjPairs (b :: L₂), List.Perm.swap _ _ _, ?_⟩
          exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
        | cons d tl =>
          refine ⟨(c, d) :: M', ?_, ?_⟩
          · exact (List.Perm.cons (c, d) hP1).trans (List.Perm.swap _ _ _)
          · exact (List.Perm.cons (c, d) hP2).trans
              ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
    let linkStep : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    have hLinkStepEval : ∀ {a b c : R3}, a ≠ b → b ≠ c → c ≠ a →
        linkStep a (a, b, c) = some (b, c) ∧
        linkStep b (a, b, c) = some (c, a) ∧
        linkStep c (a, b, c) = some (a, b) ∧
        (∀ v : R3, v ≠ a → v ≠ b → v ≠ c → linkStep v (a, b, c) = none) := by
      intro a b c hab hbc hca
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [linkStep]
        rw [@decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
      · dsimp only [linkStep]
        rw [@decide_eq_false _ (Classical.propDecidable _) hab.symm,
            @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
      · dsimp only [linkStep]
        rw [@decide_eq_false _ (Classical.propDecidable _) hca,
            @decide_eq_false _ (Classical.propDecidable _) hbc.symm,
            @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
      · intro v hva hvb hvc
        dsimp only [linkStep]
        rw [@decide_eq_false _ (Classical.propDecidable _) hva,
            @decide_eq_false _ (Classical.propDecidable _) hvb,
            @decide_eq_false _ (Classical.propDecidable _) hvc]; rfl
    have hLinkFst : ∀ v w : R3,
        (v, w) ∈ annDirEdges K ↔ w ∈ (annLinkArrows K v).map Prod.fst := by
      intro v w
      dsimp only [annDirEdges, annLinkArrows]
      rw [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨t, ht, hmem⟩
        have hd := hTriDist ht
        have hs := hLinkStepEval hd.1 hd.2.1 hd.2.2
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(t.2.1, t.2.2), List.mem_filterMap.mpr ⟨t, ht, hs.1⟩, rfl⟩
        · exact ⟨(t.2.2, t.1), List.mem_filterMap.mpr ⟨t, ht, hs.2.1⟩, rfl⟩
        · exact ⟨(t.1, t.2.1), List.mem_filterMap.mpr ⟨t, ht, hs.2.2.1⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨t, ht, hstep⟩ := List.mem_filterMap.mp hp
        have hstep' : linkStep v (t.1, t.2.1, t.2.2) = some p := hstep
        have hd := hTriDist ht
        have hs := hLinkStepEval hd.1 hd.2.1 hd.2.2
        refine ⟨t, ht, ?_⟩
        by_cases h1 : v = t.1
        · rw [h1, hs.1] at hstep'; injection hstep' with hEq; rw [h1, ← hEq]
          exact List.mem_cons_self
        · by_cases h2 : v = t.2.1
          · rw [h2, hs.2.1] at hstep'; injection hstep' with hEq; rw [h2, ← hEq]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · by_cases h3 : v = t.2.2
            · rw [h3, hs.2.2.1] at hstep'; injection hstep' with hEq; rw [h3, ← hEq]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [hs.2.2.2 v h1 h2 h3] at hstep'; cases hstep'
    have hLinkSnd : ∀ v w : R3,
        (w, v) ∈ annDirEdges K ↔ w ∈ (annLinkArrows K v).map Prod.snd := by
      intro v w
      dsimp only [annDirEdges, annLinkArrows]
      rw [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨t, ht, hmem⟩
        have hd := hTriDist ht
        have hs := hLinkStepEval hd.1 hd.2.1 hd.2.2
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(t.2.2, t.1), List.mem_filterMap.mpr ⟨t, ht, hs.2.1⟩, rfl⟩
        · exact ⟨(t.1, t.2.1), List.mem_filterMap.mpr ⟨t, ht, hs.2.2.1⟩, rfl⟩
        · exact ⟨(t.2.1, t.2.2), List.mem_filterMap.mpr ⟨t, ht, hs.1⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨t, ht, hstep⟩ := List.mem_filterMap.mp hp
        have hstep' : linkStep v (t.1, t.2.1, t.2.2) = some p := hstep
        have hd := hTriDist ht
        have hs := hLinkStepEval hd.1 hd.2.1 hd.2.2
        refine ⟨t, ht, ?_⟩
        by_cases h1 : v = t.1
        · rw [h1, hs.1] at hstep'; injection hstep' with hEq; rw [h1, ← hEq]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · by_cases h2 : v = t.2.1
          · rw [h2, hs.2.1] at hstep'; injection hstep' with hEq; rw [h2, ← hEq]
            exact List.mem_cons_self
          · by_cases h3 : v = t.2.2
            · rw [h3, hs.2.2.1] at hstep'; injection hstep' with hEq; rw [h3, ← hEq]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [hs.2.2.2 v h1 h2 h3] at hstep'; cases hstep'
    have hLinkVerts : ∀ (v : R3) (p : R3 × R3),
        p ∈ annLinkArrows K v → p.1 ∈ annSurfVerts K ∧ p.2 ∈ annSurfVerts K := by
      intro v p hp
      obtain ⟨t, ht, hstep⟩ := List.mem_filterMap.mp hp
      have hstep' : linkStep v (t.1, t.2.1, t.2.2) = some p := hstep
      have hd := hTriDist ht
      have hs := hLinkStepEval hd.1 hd.2.1 hd.2.2
      have hV : t.1 ∈ annSurfVerts K ∧ t.2.1 ∈ annSurfVerts K ∧ t.2.2 ∈ annSurfVerts K := by
        dsimp only [annSurfVerts]
        simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap,
          List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
      by_cases h1 : v = t.1
      · rw [h1, hs.1] at hstep'; injection hstep' with hEq; rw [← hEq]; exact ⟨hV.2.1, hV.2.2⟩
      · by_cases h2 : v = t.2.1
        · rw [h2, hs.2.1] at hstep'; injection hstep' with hEq; rw [← hEq]; exact ⟨hV.2.2, hV.1⟩
        · by_cases h3 : v = t.2.2
          · rw [h3, hs.2.2.1] at hstep'; injection hstep' with hEq; rw [← hEq]; exact ⟨hV.1, hV.2.1⟩
          · rw [hs.2.2.2 v h1 h2 h3] at hstep'; cases hstep'
    have hBdryEndpointsInV : ∀ {e : R3 × R3}, e ∈ annBdryEdges K →
        e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
      intro e he
      have he_dir : e ∈ annDirEdges K := (List.mem_filter.mp he).1
      obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp he_dir
      dsimp only [annSurfVerts]
      simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with rfl | rfl | rfl
      · exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
      · exact ⟨⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
      · exact ⟨⟨t, ht, Or.inr (Or.inr rfl)⟩, ⟨t, ht, Or.inl rfl⟩⟩
    have hOutFanHead : ∀ {x y : R3}, (x, y) ∈ annBdryEdges K →
        ∀ {us : List R3}, us.Nodup →
        ((3 ≤ us.length ∧
            (annLinkArrows K x).Perm ((List.finRange us.length).map fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
         (2 ≤ us.length ∧
            (annLinkArrows K x).Perm ((List.finRange (us.length - 1)).map fun i =>
              (us[i.val]'(by omega), us[i.val + 1]'(by omega))))) →
        ∃ tl : List R3, 1 ≤ tl.length ∧ us = y :: tl ∧
          (annLinkArrows K x).Perm (adjPairs (y :: tl)) := by
      intro x y hxy us hNodupUs hBranches
      have hxy_dir : (x, y) ∈ annDirEdges K := (List.mem_filter.mp hxy).1
      have hyx_ndir : (y, x) ∉ annDirEdges K :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hxy).2
      have hy_fst : y ∈ (annLinkArrows K x).map Prod.fst := (hLinkFst x y).mp hxy_dir
      have hy_nsnd : y ∉ (annLinkArrows K x).map Prod.snd := fun h => hyx_ndir ((hLinkSnd x y).mpr h)
      rcases hBranches with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
      · exfalso
        cases us with
        | nil => simp at hLen3
        | cons a tl =>
          rw [hCycBridge a tl] at hPermCyc
          have hy_in_fst : y ∈ (adjPairs ((a :: tl) ++ [a])).map Prod.fst :=
            (hPermCyc.map Prod.fst).subset hy_fst
          rw [hAdjFstSnoc (a :: tl) a] at hy_in_fst
          have hy_in_snd : y ∈ (adjPairs (a :: (tl ++ [a]))).map Prod.snd := by
            rw [hAdjSndCons a (tl ++ [a])]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_in_fst ⊢
            rcases hy_in_fst with hya | htl
            · exact Or.inr hya
            · exact Or.inl htl
          exact hy_nsnd ((hPermCyc.map Prod.snd).symm.subset hy_in_snd)
      · rw [hLinBridge us] at hPermLin
        cases us with
        | nil => simp at hLen2
        | cons u₀ tl =>
          have hy_in_fst : y ∈ (adjPairs (u₀ :: tl)).map Prod.fst :=
            (hPermLin.map Prod.fst).subset hy_fst
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy_in_fst
          have hp_mem : p.1 ∈ u₀ :: tl := (hAdjMem hp).1
          have hy_not_tl : p.1 ∉ tl := by
            rw [← hAdjSndCons u₀ tl]
            exact fun h => hy_nsnd ((hPermLin.map Prod.snd).symm.subset h)
          simp only [List.mem_cons] at hp_mem
          rcases hp_mem with rfl | htl
          · exact ⟨tl, by simp only [List.length_cons] at hLen2; omega, rfl, hPermLin⟩
          · exact False.elim (hy_not_tl htl)
    have hInFanLast : ∀ {x y : R3}, (x, y) ∈ annBdryEdges K →
        ∀ {vs : List R3}, vs.Nodup →
        ((3 ≤ vs.length ∧
            (annLinkArrows K y).Perm ((List.finRange vs.length).map fun i =>
              (vs[i.val]'i.isLt,
               vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
         (2 ≤ vs.length ∧
            (annLinkArrows K y).Perm ((List.finRange (vs.length - 1)).map fun i =>
              (vs[i.val]'(by omega), vs[i.val + 1]'(by omega))))) →
        ∃ init : List R3, 1 ≤ init.length ∧ vs = init ++ [x] ∧
          (annLinkArrows K y).Perm (adjPairs (init ++ [x])) := by
      intro x y hxy vs hNodupVs hBranches
      have hxy_dir : (x, y) ∈ annDirEdges K := (List.mem_filter.mp hxy).1
      have hyx_ndir : (y, x) ∉ annDirEdges K :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hxy).2
      have hx_snd : x ∈ (annLinkArrows K y).map Prod.snd := (hLinkSnd y x).mp hxy_dir
      have hx_nfst : x ∉ (annLinkArrows K y).map Prod.fst := fun h => hyx_ndir ((hLinkFst y x).mpr h)
      rcases hBranches with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
      · exfalso
        cases vs with
        | nil => simp at hLen3
        | cons a tl =>
          rw [hCycBridge a tl] at hPermCyc
          have hx_in_snd : x ∈ (adjPairs (a :: (tl ++ [a]))).map Prod.snd :=
            (hPermCyc.map Prod.snd).subset hx_snd
          rw [hAdjSndCons a (tl ++ [a])] at hx_in_snd
          have hx_in_fst : x ∈ (adjPairs ((a :: tl) ++ [a])).map Prod.fst := by
            rw [hAdjFstSnoc (a :: tl) a]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx_in_snd ⊢
            rcases hx_in_snd with htl | hxa
            · exact Or.inr htl
            · exact Or.inl hxa
          exact hx_nfst ((hPermCyc.map Prod.fst).symm.subset hx_in_fst)
      · rw [hLinBridge vs] at hPermLin
        have hvs_ne : vs ≠ [] := by intro h; rw [h] at hLen2; simp at hLen2
        let init := vs.dropLast
        let v_last := vs.getLast hvs_ne
        have hvs_eq : vs = init ++ [v_last] := (List.dropLast_append_getLast hvs_ne).symm
        rw [hvs_eq] at hPermLin
        have hx_in_snd : x ∈ (adjPairs (init ++ [v_last])).map Prod.snd :=
          (hPermLin.map Prod.snd).subset hx_snd
        obtain ⟨p, hp, hp_snd⟩ := List.mem_map.mp hx_in_snd
        rw [← hp_snd] at hx_nfst ⊢
        have hp_mem : p.2 ∈ init ++ [v_last] := (hAdjMem hp).2
        have hx_not_init : p.2 ∉ init := by
          rw [← hAdjFstSnoc init v_last]
          exact fun h => hx_nfst ((hPermLin.map Prod.fst).symm.subset h)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
        rcases hp_mem with h_in | hp_eq
        · exact False.elim (hx_not_init h_in)
        · rw [hp_eq]
          refine ⟨init, ?_, hvs_eq, hPermLin⟩
          have hlen_init : init.length = vs.length - 1 := List.length_dropLast
          omega
    have hDeg1 : ∀ e₁ ∈ annBdryEdges K, ∀ e₂ ∈ annBdryEdges K,
        (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂) := by
      intro ⟨x₁, y₁⟩ he₁ ⟨x₂, y₂⟩ he₂
      constructor
      · intro hx_eq
        dsimp only at hx_eq
        subst hx_eq
        obtain ⟨us, hNodupUs, _, hBranches⟩ := hFans x₁ (hBdryEndpointsInV he₁).1
        obtain ⟨tl₁, _, hus₁, _⟩ := hOutFanHead he₁ hNodupUs hBranches
        obtain ⟨tl₂, _, hus₂, _⟩ := hOutFanHead he₂ hNodupUs hBranches
        rw [hus₁] at hus₂
        injection hus₂ with hy_eq _
        rw [hy_eq]
      · intro hy_eq
        dsimp only at hy_eq
        subst hy_eq
        obtain ⟨vs, hNodupVs, _, hBranches⟩ := hFans y₁ (hBdryEndpointsInV he₁).2
        obtain ⟨init₁, _, hvs₁, _⟩ := hInFanLast he₁ hNodupVs hBranches
        obtain ⟨init₂, _, hvs₂, _⟩ := hInFanLast he₂ hNodupVs hBranches
        rw [hvs₁] at hvs₂
        have hEqSing := List.append_inj_right' hvs₂ rfl
        injection hEqSing with hx_eq
        rw [hx_eq]
    refine ⟨hDeg1, ?_⟩
    intro K₁ K₂ t₀ x y z u hK_eq ht₀_cyc hxy_bdry hu_nmem K' v hv_cases
    let K_rest : List AnnTri3 := K₁ ++ K₂
    have hK_perm : K.Perm (t₀ :: K_rest) := by
      rw [hK_eq]
      exact List.perm_middle
    have ht₀_mem : t₀ ∈ K := hK_perm.symm.subset List.mem_cons_self
    have hDist : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
      have hd := hTriDist ht₀_mem
      rcases ht₀_cyc with ht₀_eq | ht₀_eq | ht₀_eq
      · rw [ht₀_eq] at hd; exact hd
      · rw [ht₀_eq] at hd; exact ⟨hd.2.2, hd.1, hd.2.1⟩
      · rw [ht₀_eq] at hd; exact ⟨hd.2.1, hd.2.2, hd.1⟩
    have hXYZ_in_V : x ∈ annSurfVerts K ∧ y ∈ annSurfVerts K ∧ z ∈ annSurfVerts K := by
      dsimp only [annSurfVerts]
      simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false]
      rcases ht₀_cyc with ht₀_eq | ht₀_eq | ht₀_eq
      · exact ⟨⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inl rfl⟩,
               ⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inr (Or.inl rfl)⟩,
               ⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inr (Or.inr rfl)⟩⟩
      · exact ⟨⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inr (Or.inr rfl)⟩,
               ⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inl rfl⟩,
               ⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inr (Or.inl rfl)⟩⟩
      · exact ⟨⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inr (Or.inl rfl)⟩,
               ⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inr (Or.inr rfl)⟩,
               ⟨t₀, ht₀_mem, by rw [ht₀_eq]; exact Or.inl rfl⟩⟩
    have hux : u ≠ x := fun h => hu_nmem (h ▸ hXYZ_in_V.1)
    have huy : u ≠ y := fun h => hu_nmem (h ▸ hXYZ_in_V.2.1)
    have huz : u ≠ z := fun h => hu_nmem (h ▸ hXYZ_in_V.2.2)
    have hStep1 : linkStep x (x, u, z) = some (u, z) ∧
        linkStep u (x, u, z) = some (z, x) ∧
        linkStep z (x, u, z) = some (x, u) ∧
        (∀ w : R3, w ≠ x → w ≠ u → w ≠ z → linkStep w (x, u, z) = none) :=
      hLinkStepEval hux.symm huz hDist.2.2
    have hStep2 : linkStep u (u, y, z) = some (y, z) ∧
        linkStep y (u, y, z) = some (z, u) ∧
        linkStep z (u, y, z) = some (u, y) ∧
        (∀ w : R3, w ≠ u → w ≠ y → w ≠ z → linkStep w (u, y, z) = none) :=
      hLinkStepEval huy hDist.2.1 huz.symm
    have hStep0 : linkStep x t₀ = some (y, z) ∧
        linkStep y t₀ = some (z, x) ∧
        linkStep z t₀ = some (x, y) ∧
        (∀ w : R3, w ≠ x → w ≠ y → w ≠ z → linkStep w t₀ = none) := by
      rcases ht₀_cyc with ht₀_eq | ht₀_eq | ht₀_eq
      · rw [ht₀_eq]; exact hLinkStepEval hDist.1 hDist.2.1 hDist.2.2
      · rw [ht₀_eq]
        obtain ⟨h1, h2, h3, h4⟩ := hLinkStepEval hDist.2.1 hDist.2.2 hDist.1
        exact ⟨h3, h1, h2, fun w hx hy hz => h4 w hy hz hx⟩
      · rw [ht₀_eq]
        obtain ⟨h1, h2, h3, h4⟩ := hLinkStepEval hDist.2.2 hDist.1 hDist.2.1
        exact ⟨h2, h3, h1, fun w hx hy hz => h4 w hz hx hy⟩
    have hArrowsKPerm : ∀ w : R3,
        (annLinkArrows K w).Perm (List.filterMap (linkStep w) (t₀ :: K_rest)) :=
      fun w => hK_perm.filterMap (linkStep w)
    have hFanVertsSub : ∀ {w : R3} {ws : List R3},
        2 ≤ ws.length → (annLinkArrows K w).Perm (adjPairs ws) →
        ∀ q ∈ ws, q ∈ annSurfVerts K := by
      intro w ws hLen2 hPerm q hq
      cases ws with
      | nil => simp at hLen2
      | cons a tl =>
        cases tl with
        | nil => simp at hLen2
        | cons b tl' =>
          simp only [List.mem_cons] at hq
          rcases hq with hqa | hq_tl
          · rw [hqa]
            have hab : (a, b) ∈ annLinkArrows K w := hPerm.symm.subset List.mem_cons_self
            exact (hLinkVerts w (a, b) hab).1
          · have hq_snd : q ∈ (adjPairs (a :: b :: tl')).map Prod.snd := by
              rw [hAdjSndCons a (b :: tl')]; exact List.mem_cons.mpr hq_tl
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hPerm.map Prod.snd).symm.subset hq_snd)
            exact (hLinkVerts w p hp).2
    by_cases hvu : v = u
    · rw [hvu]
      have hRestEmpty : annLinkArrows K_rest u = [] := by
        dsimp only [annLinkArrows]
        rw [List.filterMap_eq_nil_iff]
        intro t ht
        have htK : t ∈ K := hK_perm.symm.subset (List.mem_cons_of_mem t₀ ht)
        have hd := hTriDist htK
        have hV : t.1 ∈ annSurfVerts K ∧ t.2.1 ∈ annSurfVerts K ∧ t.2.2 ∈ annSurfVerts K := by
          dsimp only [annSurfVerts]
          simp only [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap,
            List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨⟨t, htK, Or.inl rfl⟩, ⟨t, htK, Or.inr (Or.inl rfl)⟩, ⟨t, htK, Or.inr (Or.inr rfl)⟩⟩
        exact (hLinkStepEval hd.1 hd.2.1 hd.2.2).2.2.2 u
          (fun h => hu_nmem (h ▸ hV.1))
          (fun h => hu_nmem (h ▸ hV.2.1))
          (fun h => hu_nmem (h ▸ hV.2.2))
      have hArrowsU : annLinkArrows K' u = [(z, x), (y, z)] := by
        change List.filterMap (linkStep u) ((x, u, z) :: (u, y, z) :: K_rest) = [(z, x), (y, z)]
        rw [List.filterMap_cons_some hStep1.2.1, List.filterMap_cons_some hStep2.1]
        exact congrArg (fun l => (z, x) :: (y, z) :: l) hRestEmpty
      refine ⟨[y, z, x], ?_, ?_, Or.inr ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_⟩⟩
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_false_eq_true, and_self, and_true, not_or]
        exact ⟨⟨hDist.2.1, hDist.1.symm⟩, hDist.2.2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨huy, huz, hux⟩
      · rw [hLinBridge [y, z, x], hArrowsU]
        exact List.Perm.swap (y, z) (z, x) []
    · have hvK : v ∈ annSurfVerts K := by
        rcases hv_cases with hvu' | hvK
        · exact False.elim (hvu hvu')
        · exact hvK
      by_cases hvx : v = x
      · rw [hvx]
        obtain ⟨us, hNodupUs, hx_nus, hBranches⟩ := hFans x (hvx ▸ hvK)
        obtain ⟨tl, hLenTl, hus_eq, hPermX⟩ := hOutFanHead hxy_bdry hNodupUs hBranches
        subst us
        cases tl with
        | nil => simp at hLenTl
        | cons u₁ rest =>
          have hu_nus : u ∉ y :: u₁ :: rest :=
            fun hu_in => hu_nmem (hFanVertsSub (by simp only [List.length_cons]; omega) hPermX u hu_in)
          have hArrowsKX : (annLinkArrows K x).Perm ((y, z) :: annLinkArrows K_rest x) := by
            have h1 := hArrowsKPerm x
            rw [List.filterMap_cons_some hStep0.1] at h1
            exact h1
          have hyz_mem : (y, z) ∈ (y, u₁) :: adjPairs (u₁ :: rest) :=
            (hArrowsKX.symm.trans hPermX).subset List.mem_cons_self
          have hu₁_eq : u₁ = z := by
            simp only [List.mem_cons, Prod.mk.injEq] at hyz_mem
            rcases hyz_mem with ⟨_, hEqZ⟩ | h_in_tl
            · exact hEqZ.symm
            · exfalso
              have hy_in_tl : y ∈ u₁ :: rest := (hAdjMem h_in_tl).1
              exact (List.nodup_cons.mp hNodupUs).1 hy_in_tl
          subst u₁
          have hPermRestX : (annLinkArrows K_rest x).Perm (adjPairs (z :: rest)) :=
            List.Perm.cons_inv (hArrowsKX.symm.trans hPermX)
          have hArrowsK'X : annLinkArrows K' x = (u, z) :: annLinkArrows K_rest x := by
            change List.filterMap (linkStep x) ((x, u, z) :: (u, y, z) :: K_rest) = _
            rw [List.filterMap_cons_some hStep1.1,
                List.filterMap_cons_none (hStep2.2.2.2 x hux.symm hDist.1 hDist.2.2.symm)]
            rfl
          refine ⟨u :: z :: rest, ?_, ?_, Or.inr ⟨by simp only [List.length_cons]; omega, ?_⟩⟩
          · rw [List.nodup_cons]
            exact ⟨fun h => hu_nus (List.mem_cons_of_mem y h),
              (List.nodup_cons.mp hNodupUs).2⟩
          · rw [List.mem_cons, not_or]
            exact ⟨hux.symm, fun h => hx_nus (List.mem_cons_of_mem y h)⟩
          · rw [hLinBridge (u :: z :: rest), hArrowsK'X]
            exact List.Perm.cons (u, z) hPermRestX
      · by_cases hvy : v = y
        · rw [hvy]
          obtain ⟨vs, hNodupVs, hy_nvs, hBranches⟩ := hFans y (hvy ▸ hvK)
          obtain ⟨init, hLenInit, hvs_eq, hPermY⟩ := hInFanLast hxy_bdry hNodupVs hBranches
          subst vs
          have hu_nvs : u ∉ init ++ [x] :=
            fun hu_in => hu_nmem (hFanVertsSub
              (by simp only [List.length_append, List.length_singleton]; omega) hPermY u hu_in)
          have hinit_ne : init ≠ [] := by intro h; rw [h] at hLenInit; simp at hLenInit
          let init' := init.dropLast
          let w_prev := init.getLast hinit_ne
          have hinit_eq : init = init' ++ [w_prev] := (List.dropLast_append_getLast hinit_ne).symm
          rw [hinit_eq, List.append_assoc] at hPermY hNodupVs hy_nvs hu_nvs
          simp only [List.cons_append, List.nil_append] at hPermY hNodupVs hy_nvs hu_nvs
          rw [hAdjSnoc2 init' w_prev x] at hPermY
          have hArrowsKY : (annLinkArrows K y).Perm ((z, x) :: annLinkArrows K_rest y) := by
            have h1 := hArrowsKPerm y
            rw [List.filterMap_cons_some hStep0.2.1] at h1
            exact h1
          have hPermY' : ((z, x) :: annLinkArrows K_rest y).Perm
              ((w_prev, x) :: adjPairs (init' ++ [w_prev])) :=
            (hArrowsKY.symm.trans hPermY).trans
              (List.perm_append_singleton (w_prev, x) (adjPairs (init' ++ [w_prev])))
          have hzx_mem : (z, x) ∈ (w_prev, x) :: adjPairs (init' ++ [w_prev]) :=
            hPermY'.subset List.mem_cons_self
          have hw_eq : w_prev = z := by
            simp only [List.mem_cons, Prod.mk.injEq] at hzx_mem
            rcases hzx_mem with ⟨hwz, _⟩ | h_in_pre
            · exact hwz.symm
            · exfalso
              have hx_in_pre : x ∈ init' ++ [w_prev] := (hAdjMem h_in_pre).2
              have hNodupApp : ((init' ++ [w_prev]) ++ [x]).Nodup := by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using hNodupVs
              exact (List.nodup_append.mp hNodupApp).2.2 x hx_in_pre x
                List.mem_cons_self rfl
          rw [hw_eq] at hPermY' hNodupVs
          have hPermRestY : (annLinkArrows K_rest y).Perm (adjPairs (init' ++ [z])) :=
            List.Perm.cons_inv hPermY'
          have hArrowsK'Y : annLinkArrows K' y = (z, u) :: annLinkArrows K_rest y := by
            change List.filterMap (linkStep y) ((x, u, z) :: (u, y, z) :: K_rest) = _
            rw [List.filterMap_cons_none (hStep1.2.2.2 y hDist.1.symm huy.symm hDist.2.1),
                List.filterMap_cons_some hStep2.2.1]
            rfl
          refine ⟨init' ++ [z, u], ?_, ?_,
            Or.inr ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩⟩
          · have hNodupInitZ : (init' ++ [z]).Nodup := by
              have hNodupApp : ((init' ++ [z]) ++ [x]).Nodup := by
                simpa only [List.append_assoc, List.cons_append, List.nil_append] using hNodupVs
              exact (List.nodup_append.mp hNodupApp).1
            have hEqApp : init' ++ [z, u] = (init' ++ [z]) ++ [u] := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [hEqApp, List.nodup_append]
            refine ⟨hNodupInitZ, List.nodup_singleton u, ?_⟩
            intro q hq q' hq' hqq'
            have hq_eq : q = u := hqq'.trans (List.mem_singleton.mp hq')
            rw [hq_eq] at hq
            rw [hw_eq] at hu_nvs
            apply hu_nvs
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
            rcases hq with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · rw [hw_eq] at hy_nvs
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy_nvs ⊢
            intro hy_in
            rcases hy_in with h1 | hyz | hyu
            · exact hy_nvs (Or.inl h1)
            · exact hy_nvs (Or.inr (Or.inl hyz))
            · exact huy.symm hyu
          · rw [hLinBridge (init' ++ [z, u]), hAdjSnoc2 init' z u, hArrowsK'Y]
            exact (List.Perm.cons (z, u) hPermRestY).trans
              (List.perm_append_singleton (z, u) (adjPairs (init' ++ [z]))).symm
        · by_cases hvz : v = z
          · rw [hvz]
            have hArrowsKZ : (annLinkArrows K z).Perm ((x, y) :: annLinkArrows K_rest z) := by
              have h1 := hArrowsKPerm z
              rw [List.filterMap_cons_some hStep0.2.2.1] at h1
              exact h1
            have hArrowsK'Z : annLinkArrows K' z =
                (x, u) :: (u, y) :: annLinkArrows K_rest z := by
              change List.filterMap (linkStep z) ((x, u, z) :: (u, y, z) :: K_rest) = _
              rw [List.filterMap_cons_some hStep1.2.2.1,
                  List.filterMap_cons_some hStep2.2.2.1]
              rfl
            obtain ⟨us, hNodupUs, hz_nus, hBranches⟩ := hFans z (hvz ▸ hvK)
            rcases hBranches with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
            · cases us with
              | nil => simp at hLen3
              | cons a tl =>
                rw [hCycBridge a tl] at hPermCyc
                have hu_nus : u ∉ a :: tl := by
                  intro hu_in
                  have hPermSub : ∀ q ∈ (a :: tl) ++ [a], q ∈ annSurfVerts K :=
                    hFanVertsSub
                      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
                      hPermCyc
                  exact hu_nmem (hPermSub u (List.mem_append_left [a] hu_in))
                have hxy_in_cyc : (x, y) ∈ adjPairs ((a :: tl) ++ [a]) :=
                  (hArrowsKZ.symm.trans hPermCyc).subset List.mem_cons_self
                obtain ⟨L₁, L₂, hSplitEq⟩ := hAdjSplit hxy_in_cyc
                obtain ⟨M, hPermM1, hPermM2⟩ := hAdjSplicePerm L₁ L₂ x y u
                rw [← hSplitEq] at hPermM1
                have hPermRestZ : (annLinkArrows K_rest z).Perm M :=
                  List.Perm.cons_inv ((hArrowsKZ.symm.trans hPermCyc).trans hPermM1)
                have hConstructCyc : ∃ tl' : List R3,
                    (a :: tl').Perm (u :: a :: tl) ∧
                    (a :: tl') ++ [a] = L₁ ++ x :: u :: y :: L₂ := by
                  by_cases hL₂ : L₂ = []
                  · subst L₂
                    have hEqApp : (a :: tl) ++ [a] = (L₁ ++ [x]) ++ [y] := by
                      simpa only [List.append_assoc, List.cons_append, List.nil_append]
                        using hSplitEq
                    have hSingEq : [a] = [y] := List.append_inj_right' hEqApp rfl
                    injection hSingEq with hay
                    have hPreEq : a :: tl = L₁ ++ [x] := by
                      have h1 := congrArg List.dropLast hEqApp
                      simpa only [List.dropLast_concat] using h1
                    refine ⟨tl ++ [u], ?_, ?_⟩
                    · change ((a :: tl) ++ [u]).Perm (u :: a :: tl)
                      exact List.perm_append_singleton u (a :: tl)
                    · calc (a :: (tl ++ [u])) ++ [a]
                          = (a :: tl) ++ [u, a] := by
                            simp only [List.cons_append, List.append_assoc, List.nil_append]
                        _ = (L₁ ++ [x]) ++ [u, y] := by rw [hPreEq, hay]
                        _ = L₁ ++ x :: u :: y :: [] := by
                            simp only [List.append_assoc, List.cons_append, List.nil_append]
                  · let L₂_init := L₂.dropLast
                    let b := L₂.getLast hL₂
                    have hL₂_eq : L₂ = L₂_init ++ [b] :=
                      (List.dropLast_append_getLast hL₂).symm
                    have hEqApp : (a :: tl) ++ [a] = (L₁ ++ x :: y :: L₂_init) ++ [b] := by
                      rw [hSplitEq, hL₂_eq]
                      simp only [List.append_assoc, List.cons_append]
                    have hSingEq : [a] = [b] := List.append_inj_right' hEqApp rfl
                    injection hSingEq with hab
                    have hPreEq : a :: tl = L₁ ++ x :: y :: L₂_init := by
                      have h1 := congrArg List.dropLast hEqApp
                      simpa only [List.dropLast_concat] using h1
                    cases L₁ with
                    | nil =>
                      simp only [List.nil_append, List.cons.injEq] at hPreEq
                      rcases hPreEq with ⟨hax, htl_eq⟩
                      refine ⟨u :: y :: L₂_init, ?_, ?_⟩
                      · rw [htl_eq]
                        exact List.Perm.swap u a (y :: L₂_init)
                      · rw [hL₂_eq, ← hab, hax]
                        simp only [List.nil_append, List.cons_append]
                    | cons c L₁' =>
                      simp only [List.cons_append, List.cons.injEq] at hPreEq
                      rcases hPreEq with ⟨hac, htl_eq⟩
                      refine ⟨L₁' ++ x :: u :: y :: L₂_init, ?_, ?_⟩
                      · rw [htl_eq]
                        apply (List.Perm.cons a ?_).trans (List.Perm.swap u a _)
                        have hMid : ((L₁' ++ [x]) ++ u :: (y :: L₂_init)).Perm
                            (u :: ((L₁' ++ [x]) ++ (y :: L₂_init))) := List.perm_middle
                        simpa only [List.append_assoc, List.cons_append, List.nil_append]
                          using hMid
                      · rw [hL₂_eq, ← hab, ← hac]
                        simp only [List.cons_append, List.append_assoc]
                obtain ⟨tl', hPermUs', hSnocEq⟩ := hConstructCyc
                refine ⟨a :: tl', ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
                · exact hPermUs'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_nus, hNodupUs⟩)
                · intro hz_in
                  have hz_in' := hPermUs'.subset hz_in
                  rw [List.mem_cons] at hz_in'
                  rcases hz_in' with hzu | hz_old
                  · exact huz.symm hzu
                  · exact hz_nus hz_old
                · have hlen := hPermUs'.length_eq
                  simp only [List.length_cons] at hLen3 hlen ⊢
                  omega
                · rw [hCycBridge a tl', hSnocEq, hArrowsK'Z]
                  exact (List.Perm.cons (x, u) (List.Perm.cons (u, y) hPermRestZ)).trans
                    hPermM2.symm
            · rw [hLinBridge us] at hPermLin
              have hu_nus : u ∉ us :=
                fun hu_in => hu_nmem (hFanVertsSub hLen2 hPermLin u hu_in)
              have hxy_in_lin : (x, y) ∈ adjPairs us :=
                (hArrowsKZ.symm.trans hPermLin).subset List.mem_cons_self
              obtain ⟨L₁, L₂, hSplitEq⟩ := hAdjSplit hxy_in_lin
              obtain ⟨M, hPermM1, hPermM2⟩ := hAdjSplicePerm L₁ L₂ x y u
              rw [← hSplitEq] at hPermM1
              have hPermRestZ : (annLinkArrows K_rest z).Perm M :=
                List.Perm.cons_inv ((hArrowsKZ.symm.trans hPermLin).trans hPermM1)
              let us' : List R3 := L₁ ++ x :: u :: y :: L₂
              have hPermUs' : us'.Perm (u :: us) := by
                have hMid : ((L₁ ++ [x]) ++ u :: (y :: L₂)).Perm
                    (u :: ((L₁ ++ [x]) ++ (y :: L₂))) := List.perm_middle
                simpa only [us', hSplitEq, List.append_assoc, List.cons_append, List.nil_append]
                  using hMid
              refine ⟨us', ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
              · exact hPermUs'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_nus, hNodupUs⟩)
              · intro hz_in
                have hz_in' := hPermUs'.subset hz_in
                simp only [List.mem_cons] at hz_in'
                rcases hz_in' with hzu | hz_old
                · exact huz.symm hzu
                · exact hz_nus hz_old
              · have hlen := hPermUs'.length_eq
                simp only [List.length_cons] at hlen
                omega
              · rw [hLinBridge us', hArrowsK'Z]
                exact (List.Perm.cons (x, u) (List.Perm.cons (u, y) hPermRestZ)).trans
                  hPermM2.symm
          · have hArrowsKV : (annLinkArrows K v).Perm (annLinkArrows K_rest v) := by
              have h1 := hArrowsKPerm v
              rw [List.filterMap_cons_none (hStep0.2.2.2 v hvx hvy hvz)] at h1
              exact h1
            have hArrowsK'V : annLinkArrows K' v = annLinkArrows K_rest v := by
              change List.filterMap (linkStep v) ((x, u, z) :: (u, y, z) :: K_rest) = _
              rw [List.filterMap_cons_none (hStep1.2.2.2 v hvx hvu hvz),
                  List.filterMap_cons_none (hStep2.2.2.2 v hvu hvy hvz)]
              rfl
            obtain ⟨us, hNodupUs, hv_nus, hBranches⟩ := hFans v hvK
            refine ⟨us, hNodupUs, hv_nus, ?_⟩
            rw [hArrowsK'V]
            rcases hBranches with ⟨hLen3, hP⟩ | ⟨hLen2, hP⟩
            · exact Or.inl ⟨hLen3, hArrowsKV.symm.trans hP⟩
            · exact Or.inr ⟨hLen2, hArrowsKV.symm.trans hP⟩

  
  
  
  have hBdryInvariants : ∀ (K : List AnnTri3), IsOrientedTriSurf2 K →
      (annBdryEdges K).Nodup ∧
      (∀ e ∈ annBdryEdges K,
        e.1 ∈ annSurfVerts K ∧
        e.2 ∈ annSurfVerts K ∧
        e.1 ≠ e.2 ∧
        segment ℝ e.1 e.2 ⊆ annBdryCarrier K ∧
        (∀ w ∈ annSurfVerts K, w ∉ openSegment ℝ e.1 e.2) ∧
        (e.2, e.1) ∉ annBdryEdges K) ∧
      (∀ e₁ ∈ annBdryEdges K, ∀ e₂ ∈ annBdryEdges K,
        (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂)) := by
    intro K hOriK
    refine ⟨hOriK.2.1.filter _, ?_, (hPillar3 K hOriK).1⟩
    intro e he
    have he_dir : e ∈ annDirEdges K := (List.mem_filter.mp he).1
    have he_nrev : (e.2, e.1) ∉ annDirEdges K :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he).2
    obtain ⟨he1_V, he2_V, hne_e, hopen⟩ := (hPillar1 K hOriK).1 e he_dir
    refine ⟨he1_V, he2_V, hne_e, fun q hq => ⟨e, he, hq⟩, hopen, ?_⟩
    intro hrev_bdry
    exact he_nrev (List.mem_filter.mp hrev_bdry).1

  have hInd : ∀ U' : List R3, (∀ u ∈ U', u ∈ annBdryCarrier T) →
      ∃ T₁ : List AnnTri3,
        T₁ ≠ [] ∧
        IsOrientedTriSurf2 T₁ ∧
        annSurfCarrier T₁ = annSurfCarrier T ∧
        annBdryCarrier T₁ = annBdryCarrier T ∧
        annNegTwoChi T₁ = annNegTwoChi T ∧
        (∀ v : R3, v ∈ annSurfVerts T₁ ↔ v ∈ U' ∨ v ∈ annSurfVerts T) ∧
        (∀ t₁ ∈ T₁, ∃ τ ∈ T, annTriSet t₁ ⊆ annTriSet τ) := by
    intro U'
    induction U' with
    | nil =>
      intro _
      exact ⟨T, hNe, hOri, rfl, rfl, rfl,
        fun v => by simp only [List.not_mem_nil, false_or],
        fun t₁ ht₁ => ⟨t₁, ht₁, Set.Subset.rfl⟩⟩
    | cons u us ih =>
      intro hU'
      obtain ⟨T_us, hNe_us, hOri_us, hCar_us, hBdry_us, hChi_us, hVerts_us, hRef_us⟩ :=
        ih (fun w hw => hU' w (List.mem_cons_of_mem u hw))
      by_cases hu_mem : u ∈ annSurfVerts T_us
      · refine ⟨T_us, hNe_us, hOri_us, hCar_us, hBdry_us, hChi_us, ?_, hRef_us⟩
        intro v
        rw [List.mem_cons]
        constructor
        · intro hv
          rcases (hVerts_us v).mp hv with hus | hT
          · exact Or.inl (Or.inr hus)
          · exact Or.inr hT
        · rintro ((rfl | hus) | hT)
          · exact hu_mem
          · exact (hVerts_us v).mpr (Or.inl hus)
          · exact (hVerts_us v).mpr (Or.inr hT)
      · have hu_bdry : u ∈ annBdryCarrier T_us := by
          rw [hBdry_us]
          exact hU' u List.mem_cons_self
        obtain ⟨⟨x, y⟩, hxy_bdry, hu_seg⟩ := hu_bdry
        have hxy_dir : (x, y) ∈ annDirEdges T_us := (List.mem_filter.mp hxy_bdry).1
        obtain ⟨hx_V, hy_V, _, _⟩ := (hPillar1 T_us hOri_us).1 (x, y) hxy_dir
        have hxu : x ≠ u := fun h => hu_mem (h ▸ hx_V)
        have hyu : y ≠ u := fun h => hu_mem (h ▸ hy_V)
        have hu_open : u ∈ openSegment ℝ x y :=
          mem_openSegment_of_ne_left_right hxu hyu hu_seg
        obtain ⟨t₀, ht₀, hxy_t₀⟩ := List.mem_flatMap.mp hxy_dir
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy_t₀
        have hex_z : ∃ z : R3, t₀ = (x, y, z) ∨ t₀ = (y, z, x) ∨ t₀ = (z, x, y) := by
          rcases hxy_t₀ with hEq | hEq | hEq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨t₀.2.2, Or.inl rfl⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨t₀.1, Or.inr (Or.inr rfl)⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨t₀.2.1, Or.inr (Or.inl rfl)⟩
        obtain ⟨z, ht₀_cyc⟩ := hex_z
        have hDist_xyz : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
          have hNC_t₀ := hOri_us.2.2.1 t₀ ht₀
          have hNC_xyz : ¬ Collinear ℝ ({x, y, z} : Set R3) := by
            rcases ht₀_cyc with rfl | rfl | rfl
            · exact hNC_t₀
            · rwa [← hSetCyc x y z]
            · rwa [hSetCyc z x y]
          exact hNonColDist hNC_xyz
        obtain ⟨K₁, K₂, hDecomp⟩ := List.mem_iff_append.mp ht₀
        let T₁ : List AnnTri3 := (x, u, z) :: (u, y, z) :: (K₁ ++ K₂)
        obtain ⟨hNC1, hNC2, _, hSegSplit, hCar1, hRef1, hConf1⟩ :=
          (hPillar1 T_us hOri_us).2 K₁ K₂ t₀ x y z u hDecomp ht₀_cyc hxy_bdry hu_open
        obtain ⟨hNodup1, hNodupDir1, hBdry1, hVerts1, hChi1⟩ :=
          hPillar2 T_us K₁ K₂ t₀ x y z u hOri_us.1 hOri_us.2.1 hDecomp ht₀_cyc
            hDist_xyz hxy_bdry hu_mem hSegSplit
        have hFans1 :=
          (hPillar3 T_us hOri_us).2 K₁ K₂ t₀ x y z u hDecomp ht₀_cyc hxy_bdry hu_mem
        have hNonCol1 : ∀ t' ∈ T₁, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
          intro t' ht'
          simp only [T₁, List.mem_cons] at ht'
          rcases ht' with rfl | rfl | ht_rest
          · exact hNC1
          · exact hNC2
          · have ht_in_us : t' ∈ T_us := by
              rw [hDecomp]
              simp only [List.mem_append] at ht_rest ⊢
              rcases ht_rest with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem t₀ h2)
            exact hOri_us.2.2.1 t' ht_in_us
        have hOri1 : IsOrientedTriSurf2 T₁ :=
          ⟨hNodup1, hNodupDir1, hNonCol1, hConf1,
            fun v hv => hFans1 v ((hVerts1 v).mp hv)⟩
        refine ⟨T₁, List.cons_ne_nil _ _, hOri1, hCar1.trans hCar_us,
          hBdry1.trans hBdry_us, hChi1.trans hChi_us, ?_, ?_⟩
        · intro v
          rw [hVerts1 v, hVerts_us v, List.mem_cons, or_assoc]
        · intro t₁ ht₁
          obtain ⟨τ₀, hτ₀, hsub₀⟩ := hRef1 t₁ ht₁
          obtain ⟨τ, hτ, hsub⟩ := hRef_us τ₀ hτ₀
          exact ⟨τ, hτ, hsub₀.trans hsub⟩

  obtain ⟨T₁, hNe1, hOri1, hCar1, hBdry1, hChi1, hVerts1, hRef1⟩ := hInd U hU
  obtain ⟨hNodupB1, hPropsB1, hDegB1⟩ := hBdryInvariants T₁ hOri1
  exact ⟨T₁, hNe1, hOri1, hCar1, hBdry1, hChi1, hVerts1, hRef1, hNodupB1, hPropsB1, hDegB1⟩


theorem oriented_surf_affine_inj_pushforward_and_rev (E_Δ : R3 → R3) (T : List AnnTri3)
    (hOri : IsOrientedTriSurf2 T)
    (hInj : Set.InjOn E_Δ (annSurfCarrier T))
    (hAff : ∀ t ∈ T, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet t)) :
    let D₀ : List AnnTri3 := T.map (fun t => (E_Δ t.1, E_Δ t.2.1, E_Δ t.2.2))
    let D_rev : List AnnTri3 := sreRevSurf D₀
    (T ≠ [] → D₀ ≠ []) ∧
    (T ≠ [] → D_rev ≠ []) ∧
    IsOrientedTriSurf2 D₀ ∧
    IsOrientedTriSurf2 D_rev ∧
    annSurfCarrier D₀ = E_Δ '' annSurfCarrier T ∧
    annSurfCarrier D_rev = E_Δ '' annSurfCarrier T ∧
    annBdryCarrier D₀ = E_Δ '' annBdryCarrier T ∧
    annBdryCarrier D_rev = E_Δ '' annBdryCarrier T ∧
    annNegTwoChi D₀ = annNegTwoChi T ∧
    annNegTwoChi D_rev = annNegTwoChi T ∧
    annBdryEdges D₀ = (annBdryEdges T).map (fun e => (E_Δ e.1, E_Δ e.2)) ∧
    (annBdryEdges D_rev).Perm ((annBdryEdges D₀).map Prod.swap) :=
by
  intro D₀ D_rev
  let mapTri : AnnTri3 → AnnTri3 := fun t => (E_Δ t.1, E_Δ t.2.1, E_Δ t.2.2)
  let mapEdge : R3 × R3 → R3 × R3 := fun e => (E_Δ e.1, E_Δ e.2)
  have hD0_def : D₀ = T.map mapTri := rfl
  have hTriSubCar : ∀ t ∈ T, annTriSet t ⊆ annSurfCarrier T :=
    fun t ht _ hy => ⟨t, ht, hy⟩
  have hVert1_tri : ∀ t : AnnTri3, t.1 ∈ annTriSet t :=
    fun t => subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
  have hVert2_tri : ∀ t : AnnTri3, t.2.1 ∈ annTriSet t :=
    fun t => subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
  have hVert3_tri : ∀ t : AnnTri3, t.2.2 ∈ annTriSet t :=
    fun t => subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
  have hVerts_car : ∀ t ∈ T,
      t.1 ∈ annSurfCarrier T ∧ t.2.1 ∈ annSurfCarrier T ∧ t.2.2 ∈ annSurfCarrier T :=
    fun t ht => ⟨hTriSubCar t ht (hVert1_tri t),
      hTriSubCar t ht (hVert2_tri t),
      hTriSubCar t ht (hVert3_tri t)⟩

  have hNodup_D0 : D₀.Nodup := by
    rw [hD0_def, List.nodup_map_iff_inj_on hOri.1]
    intro t₁ ht₁ t₂ ht₂ hEq
    have hv1 := hVerts_car t₁ ht₁
    have hv2 := hVerts_car t₂ ht₂
    dsimp only [mapTri] at hEq
    rcases Prod.mk.inj hEq with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (hInj hv1.1 hv2.1 h1)
      (Prod.ext (hInj hv1.2.1 hv2.2.1 h2) (hInj hv1.2.2 hv2.2.2 h3))

  have hDirEdges_D0 : annDirEdges D₀ = (annDirEdges T).map mapEdge := by
    dsimp only [annDirEdges, D₀]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hDirEdge_car : ∀ e ∈ annDirEdges T,
      e.1 ∈ annSurfCarrier T ∧ e.2 ∈ annSurfCarrier T := by
    intro e he
    dsimp only [annDirEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_mem⟩
    have hv := hVerts_car t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl
    · exact ⟨hv.1, hv.2.1⟩
    · exact ⟨hv.2.1, hv.2.2⟩
    · exact ⟨hv.2.2, hv.1⟩

  have hDirNodup_D0 : (annDirEdges D₀).Nodup := by
    rw [hDirEdges_D0, List.nodup_map_iff_inj_on hOri.2.1]
    intro e₁ he₁ e₂ he₂ hEq
    have hc1 := hDirEdge_car e₁ he₁
    have hc2 := hDirEdge_car e₂ he₂
    dsimp only [mapEdge] at hEq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext (hInj hc1.1 hc2.1 h1) (hInj hc1.2 hc2.2 h2)

  have hTriSet_map : ∀ t ∈ T, annTriSet (mapTri t) = E_Δ '' annTriSet t := by
    intro t ht
    obtain ⟨A, hA⟩ := hAff t ht
    have ha : E_Δ t.1 = A t.1 := hA (hVert1_tri t)
    have hb : E_Δ t.2.1 = A t.2.1 := hA (hVert2_tri t)
    have hc : E_Δ t.2.2 = A t.2.2 := hA (hVert3_tri t)
    rw [hA.image_eq]
    dsimp only [annTriSet, mapTri]
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, ha, hb, hc]

  have hCar_D0 : annSurfCarrier D₀ = E_Δ '' annSurfCarrier T := by
    ext y
    simp only [annSurfCarrier, D₀, List.mem_map, Set.mem_ofPred, Set.mem_image]
    constructor
    · rintro ⟨d, ⟨t, ht, rfl⟩, hy⟩
      rw [hTriSet_map t ht] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
    · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
      refine ⟨mapTri t, ⟨t, ht, rfl⟩, ?_⟩
      rw [hTriSet_map t ht]
      exact ⟨x, hx, rfl⟩

  have hNonCol_D0 : ∀ d ∈ D₀, ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) := by
    intro d hd hColImg
    rcases List.mem_map.mp hd with ⟨t, ht, rfl⟩
    have hNonCol : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hOri.2.2.1 t ht
    obtain ⟨A, hA⟩ := hAff t ht
    have hSubCar := hTriSubCar t ht
    let p₀ : R3 := E_Δ t.1
    have hp₀_mem : p₀ ∈ ({E_Δ t.1, E_Δ t.2.1, E_Δ t.2.2} : Set R3) := Set.mem_insert _ _
    obtain ⟨v, hv_line⟩ := (collinear_iff_of_mem hp₀_mem).mp hColImg
    obtain ⟨s₁, hs₁⟩ := hv_line (E_Δ t.2.1) (by simp)
    obtain ⟨s₂, hs₂⟩ := hv_line (E_Δ t.2.2) (by simp)
    have hAa : A t.1 = (0 : ℝ) • v + p₀ := by
      rw [zero_smul, zero_add, ← hA (hVert1_tri t)]
    have hAb : A t.2.1 = s₁ • v + p₀ := by
      rw [← hA (hVert2_tri t), hs₁, vadd_eq_add]
    have hAc : A t.2.2 = s₂ • v + p₀ := by
      rw [← hA (hVert3_tri t), hs₂, vadd_eq_add]
    have hOrd : ∀ (x y z : R3) (sx sy sz : ℝ),
        x ∈ annTriSet t → y ∈ annTriSet t → z ∈ annTriSet t →
        ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {x, y, z} →
        sx ≤ sy → sy ≤ sz →
        A x = sx • v + p₀ → A y = sy • v + p₀ → A z = sz • v + p₀ → False := by
      intro x y z sx sy sz hx hy hz hSub sxy syz hAx hAy hAz
      rcases lt_or_eq_of_le (le_trans sxy syz) with hlt | heq
      · let α : ℝ := (sy - sx) / (sz - sx)
        have hden_pos : 0 < sz - sx := sub_pos.mpr hlt
        have hden_ne : sz - sx ≠ 0 := ne_of_gt hden_pos
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr sxy) (le_of_lt hden_pos)
        have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right syz sx)
        let q : R3 := AffineMap.lineMap x z α
        have hq_mem : q ∈ annTriSet t :=
          (convex_convexHull ℝ _).lineMap_mem hx hz ⟨hα0, hα1⟩
        have h_comb : (1 - α) * sx + α * sz = sy := by
          dsimp only [α]
          field_simp
          ring
        have hp0_sum : (1 - α) • p₀ + α • p₀ = p₀ := by
          rw [← add_smul, sub_add_cancel, one_smul]
        have hv_sum : (1 - α) • (sx • v) + α • (sz • v) = sy • v := by
          rw [smul_smul, smul_smul, ← add_smul, h_comb]
        have hAq : A q = A y := by
          dsimp only [q]
          rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hAx, hAz, hAy]
          calc (1 - α) • (sx • v + p₀) + α • (sz • v + p₀)
              = ((1 - α) • (sx • v) + (1 - α) • p₀) + (α • (sz • v) + α • p₀) := by
                rw [smul_add, smul_add]
            _ = ((1 - α) • (sx • v) + α • (sz • v)) + ((1 - α) • p₀ + α • p₀) := by
                abel
            _ = sy • v + p₀ := by
                rw [hv_sum, hp0_sum]
        have hEq_q : E_Δ q = E_Δ y := by
          rw [hA hq_mem, hA hy, hAq]
        have hqy : q = y := hInj (hSubCar hq_mem) (hSubCar hy) hEq_q
        have hy_line : y = α • (z - x) + x := by
          rw [← hqy]
          dsimp only [q]
          rw [AffineMap.lineMap_apply_module]
          calc (1 - α) • x + α • z
              = x - α • x + α • z := by rw [sub_smul, one_smul]
            _ = x + (α • z - α • x) := by abel
            _ = α • (z - x) + x := by rw [← smul_sub, add_comm]
        have hCol_xyz : Collinear ℝ ({x, y, z} : Set R3) := by
          rw [collinear_iff_of_mem (Set.mem_insert x {y, z})]
          refine ⟨z - x, fun p hp => ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨α, by rw [vadd_eq_add, hy_line]⟩
          · exact ⟨1, by simp [vadd_eq_add]⟩
        exact hNonCol (hCol_xyz.subset hSub)
      · have hEq_xz : E_Δ x = E_Δ z := by
          rw [hA hx, hA hz, hAx, hAz, heq]
        have hxz : x = z := hInj (hSubCar hx) (hSubCar hz) hEq_xz
        have hSub_xy : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {x, y} := by
          intro u hu
          have hu' := hSub hu
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hxz] at hu' ⊢
          tauto
        exact hNonCol ((collinear_pair ℝ x y).subset hSub_xy)
    have h1 := hVert1_tri t
    have h2 := hVert2_tri t
    have h3 := hVert3_tri t
    rcases le_total (0 : ℝ) s₁ with h01 | h10
    · rcases le_total s₁ s₂ with h12 | h21
      · exact hOrd t.1 t.2.1 t.2.2 0 s₁ s₂ h1 h2 h3
          (fun u hu => by simp at hu ⊢; tauto) h01 h12 hAa hAb hAc
      · rcases le_total (0 : ℝ) s₂ with h02 | h20
        · exact hOrd t.1 t.2.2 t.2.1 0 s₂ s₁ h1 h3 h2
            (fun u hu => by simp at hu ⊢; tauto) h02 h21 hAa hAc hAb
        · exact hOrd t.2.2 t.1 t.2.1 s₂ 0 s₁ h3 h1 h2
            (fun u hu => by simp at hu ⊢; tauto) h20 h01 hAc hAa hAb
    · rcases le_total (0 : ℝ) s₂ with h02 | h20
      · exact hOrd t.2.1 t.1 t.2.2 s₁ 0 s₂ h2 h1 h3
          (fun u hu => by simp at hu ⊢; tauto) h10 h02 hAb hAa hAc
      · rcases le_total s₁ s₂ with h12 | h21
        · exact hOrd t.2.1 t.2.2 t.1 s₁ s₂ 0 h2 h3 h1
            (fun u hu => by simp at hu ⊢; tauto) h12 h20 hAb hAc hAa
        · exact hOrd t.2.2 t.2.1 t.1 s₂ s₁ 0 h3 h2 h1
            (fun u hu => by simp at hu ⊢; tauto) h21 h10 hAc hAb hAa

  have hConf_D0 : ∀ d₁ ∈ D₀, ∀ d₂ ∈ D₀,
      annTriSet d₁ ∩ annTriSet d₂ =
        convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)) := by
    intro d₁ hd₁ d₂ hd₂
    rcases List.mem_map.mp hd₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hd₂ with ⟨t₂, ht₂, rfl⟩
    obtain ⟨A₁, hA₁⟩ := hAff t₁ ht₁
    let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    have hV1_sub : V₁ ⊆ annSurfCarrier T :=
      (subset_convexHull ℝ V₁).trans (hTriSubCar t₁ ht₁)
    have hV2_sub : V₂ ⊆ annSurfCarrier T :=
      (subset_convexHull ℝ V₂).trans (hTriSubCar t₂ ht₂)
    have hHull_sub : convexHull ℝ (V₁ ∩ V₂) ⊆ annTriSet t₁ :=
      convexHull_mono Set.inter_subset_left
    have hInter_sub : V₁ ∩ V₂ ⊆ annTriSet t₁ :=
      Set.inter_subset_left.trans (subset_convexHull ℝ V₁)
    have hImgV1 : E_Δ '' V₁ = {E_Δ t₁.1, E_Δ t₁.2.1, E_Δ t₁.2.2} := by
      simp only [V₁, Set.image_insert_eq, Set.image_singleton]
    have hImgV2 : E_Δ '' V₂ = {E_Δ t₂.1, E_Δ t₂.2.1, E_Δ t₂.2.2} := by
      simp only [V₂, Set.image_insert_eq, Set.image_singleton]
    calc annTriSet (mapTri t₁) ∩ annTriSet (mapTri t₂)
        = (E_Δ '' annTriSet t₁) ∩ (E_Δ '' annTriSet t₂) := by
          rw [hTriSet_map t₁ ht₁, hTriSet_map t₂ ht₂]
      _ = E_Δ '' (annTriSet t₁ ∩ annTriSet t₂) :=
          (hInj.image_inter (hTriSubCar t₁ ht₁) (hTriSubCar t₂ ht₂)).symm
      _ = E_Δ '' convexHull ℝ (V₁ ∩ V₂) := by
          rw [hOri.2.2.2.1 t₁ ht₁ t₂ ht₂]
      _ = A₁ '' convexHull ℝ (V₁ ∩ V₂) :=
          (hA₁.mono hHull_sub).image_eq
      _ = convexHull ℝ (A₁ '' (V₁ ∩ V₂)) :=
          AffineMap.image_convexHull A₁ _
      _ = convexHull ℝ (E_Δ '' (V₁ ∩ V₂)) := by
          rw [← (hA₁.mono hInter_sub).image_eq]
      _ = convexHull ℝ ((E_Δ '' V₁) ∩ (E_Δ '' V₂)) := by
          rw [hInj.image_inter hV1_sub hV2_sub]
      _ = convexHull ℝ (({E_Δ t₁.1, E_Δ t₁.2.1, E_Δ t₁.2.2} : Set R3) ∩
            ({E_Δ t₂.1, E_Δ t₂.2.1, E_Δ t₂.2.2} : Set R3)) := by
          rw [hImgV1, hImgV2]

  have hBdryEdges_D0 : annBdryEdges D₀ = (annBdryEdges T).map mapEdge := by
    dsimp only [annBdryEdges]
    rw [hDirEdges_D0, List.filter_map]
    congr 1
    refine List.filter_congr fun e he => ?_
    have hc := hDirEdge_car e he
    have hIff : ((mapEdge e).2, (mapEdge e).1) ∈ (annDirEdges T).map mapEdge ↔
        (e.2, e.1) ∈ annDirEdges T := by
      rw [List.mem_map]
      constructor
      · rintro ⟨e', he', hEq⟩
        have hc' := hDirEdge_car e' he'
        dsimp only [mapEdge] at hEq
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        have h_eq : e' = (e.2, e.1) :=
          Prod.ext (hInj hc'.1 hc.2 h1) (hInj hc'.2 hc.1 h2)
        rwa [← h_eq]
      · intro hmem
        exact ⟨(e.2, e.1), hmem, rfl⟩
    simp only [Function.comp_apply, decide_eq_decide]
    exact not_congr hIff

  have hSeg_map : ∀ e ∈ annDirEdges T,
      segment ℝ (E_Δ e.1) (E_Δ e.2) = E_Δ '' segment ℝ e.1 e.2 := by
    intro e he
    dsimp only [annDirEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_mem⟩
    obtain ⟨A, hA⟩ := hAff t ht
    have hPair_sub : ({e.1, e.2} : Set R3) ⊆ annTriSet t := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
      rcases he_mem with rfl | rfl | rfl <;>
      · intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl <;>
          first | exact hVert1_tri t | exact hVert2_tri t | exact hVert3_tri t
    have hSeg_sub : segment ℝ e.1 e.2 ⊆ annTriSet t :=
      (convex_convexHull ℝ _).segment_subset (hPair_sub (by simp)) (hPair_sub (by simp))
    have he1 : E_Δ e.1 = A e.1 := hA (hPair_sub (by simp))
    have he2 : E_Δ e.2 = A e.2 := hA (hPair_sub (by simp))
    rw [hA.mono hSeg_sub |>.image_eq, ← convexHull_pair, ← convexHull_pair,
      AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, he1, he2]

  have hBdryCar_D0 : annBdryCarrier D₀ = E_Δ '' annBdryCarrier T := by
    ext y
    simp only [annBdryCarrier, hBdryEdges_D0, List.mem_map, Set.mem_ofPred, Set.mem_image]
    constructor
    · rintro ⟨d, ⟨e, he, rfl⟩, hy⟩
      have he_dir : e ∈ annDirEdges T := (List.mem_filter.mp he).1
      dsimp only [mapEdge] at hy
      rw [hSeg_map e he_dir] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨e, he, hx⟩, rfl⟩
    · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
      have he_dir : e ∈ annDirEdges T := (List.mem_filter.mp he).1
      refine ⟨mapEdge e, ⟨e, he, rfl⟩, ?_⟩
      dsimp only [mapEdge]
      rw [hSeg_map e he_dir]
      exact ⟨x, hx, rfl⟩

  have hNodup_verts : ∀ K : List AnnTri3, (annSurfVerts K).Nodup := by
    intro K
    dsimp only [annSurfVerts]
    exact @List.nodup_dedup R3 (Classical.decEq R3) _

  have hMem_verts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ [t.1, t.2.1, t.2.2] := by
    intro K v
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]

  have hVert_car : ∀ v ∈ annSurfVerts T, v ∈ annSurfCarrier T := by
    intro v hv
    rcases (hMem_verts T v).mp hv with ⟨t, ht, hv_mem⟩
    have hvc := hVerts_car t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · exact hvc.1
    · exact hvc.2.1
    · exact hvc.2.2

  have hVertsPerm_D0 : (annSurfVerts D₀).Perm ((annSurfVerts T).map E_Δ) := by
    have hNodup_rhs : ((annSurfVerts T).map E_Δ).Nodup := by
      rw [List.nodup_map_iff_inj_on (hNodup_verts T)]
      exact fun v₁ hv₁ v₂ hv₂ hEq => hInj (hVert_car v₁ hv₁) (hVert_car v₂ hv₂) hEq
    rw [List.perm_ext_iff_of_nodup (hNodup_verts D₀) hNodup_rhs]
    intro w
    rw [hMem_verts D₀ w, List.mem_map]
    constructor
    · rintro ⟨d, hd, hw_mem⟩
      rcases List.mem_map.mp hd with ⟨t, ht, rfl⟩
      dsimp only [mapTri] at hw_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem
      rcases hw_mem with rfl | rfl | rfl
      · exact ⟨t.1, (hMem_verts T t.1).mpr ⟨t, ht, by simp⟩, rfl⟩
      · exact ⟨t.2.1, (hMem_verts T t.2.1).mpr ⟨t, ht, by simp⟩, rfl⟩
      · exact ⟨t.2.2, (hMem_verts T t.2.2).mpr ⟨t, ht, by simp⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rcases (hMem_verts T v).mp hv with ⟨t, ht, hv_mem⟩
      refine ⟨mapTri t, List.mem_map_of_mem ht, ?_⟩
      dsimp only [mapTri]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem ⊢
      rcases hv_mem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

  have hChi_D0 : annNegTwoChi D₀ = annNegTwoChi T := by
    dsimp only [annNegTwoChi]
    have hL1 : D₀.length = T.length := List.length_map _
    have hL2 : (annBdryEdges D₀).length = (annBdryEdges T).length := by
      rw [hBdryEdges_D0, List.length_map]
    have hL3 : (annSurfVerts D₀).length = (annSurfVerts T).length := by
      rw [hVertsPerm_D0.length_eq, List.length_map]
    rw [hL1, hL2, hL3]

  have hLinkArrows_D0 : ∀ v ∈ annSurfVerts T,
      annLinkArrows D₀ (E_Δ v) = (annLinkArrows T v).map mapEdge := by
    intro v hv
    have hv_car := hVert_car v hv
    dsimp only [annLinkArrows, D₀]
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun t ht => ?_
    have htc := hVerts_car t ht
    have h1 : (E_Δ v = E_Δ t.1) ↔ (v = t.1) :=
      ⟨fun h => hInj hv_car htc.1 h, fun h => congrArg E_Δ h⟩
    have h2 : (E_Δ v = E_Δ t.2.1) ↔ (v = t.2.1) :=
      ⟨fun h => hInj hv_car htc.2.1 h, fun h => congrArg E_Δ h⟩
    have h3 : (E_Δ v = E_Δ t.2.2) ↔ (v = t.2.2) :=
      ⟨fun h => hInj hv_car htc.2.2 h, fun h => congrArg E_Δ h⟩
    simp only [Function.comp_apply, mapEdge, decide_eq_true_eq, h1, h2, h3]
    split_ifs <;> rfl

  have hArrow_car : ∀ v : R3, ∀ e ∈ annLinkArrows T v,
      e.1 ∈ annSurfCarrier T ∧ e.2 ∈ annSurfCarrier T := by
    intro v e he
    dsimp only [annLinkArrows] at he
    rw [List.mem_filterMap] at he
    rcases he with ⟨t, ht, hstep⟩
    have htc := hVerts_car t ht
    simp only [decide_eq_true_eq] at hstep
    split_ifs at hstep
    · injection hstep with hEq; rw [← hEq]; exact ⟨htc.2.1, htc.2.2⟩
    · injection hstep with hEq; rw [← hEq]; exact ⟨htc.2.2, htc.1⟩
    · injection hstep with hEq; rw [← hEq]; exact ⟨htc.1, htc.2.1⟩

  have hFans_D0 : ∀ w ∈ annSurfVerts D₀, IsValidVertexFan (annLinkArrows D₀ w) w := by
    intro w hw
    have hw_map : w ∈ (annSurfVerts T).map E_Δ := hVertsPerm_D0.subset hw
    rcases List.mem_map.mp hw_map with ⟨v, hv, rfl⟩
    have hv_car := hVert_car v hv
    obtain ⟨us, hus_nodup, hv_nmem, hBranch⟩ := hOri.2.2.2.2 v hv
    have hUs_car : ∀ u ∈ us, u ∈ annSurfCarrier T := by
      intro u hu
      rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
      rcases hBranch with ⟨hk, hPerm⟩ | ⟨hk, hPerm⟩
      · have h_arrow : (us[j]'hj, us[(j + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
            annLinkArrows T v := by
          rw [hPerm.mem_iff, List.mem_map]
          exact ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
        exact (hArrow_car v _ h_arrow).1
      · by_cases hj_last : j < us.length - 1
        · have h_arrow : (us[j]'hj, us[j + 1]'(by omega)) ∈ annLinkArrows T v := by
            rw [hPerm.mem_iff, List.mem_map]
            exact ⟨⟨j, hj_last⟩, List.mem_finRange _, rfl⟩
          exact (hArrow_car v _ h_arrow).1
        · have hj_prev : j - 1 < us.length - 1 := by omega
          have h_arrow : (us[j - 1]'(by omega), us[(j - 1) + 1]'(by omega)) ∈
              annLinkArrows T v := by
            rw [hPerm.mem_iff, List.mem_map]
            exact ⟨⟨j - 1, hj_prev⟩, List.mem_finRange _, rfl⟩
          have h_snd := (hArrow_car v _ h_arrow).2
          have h_idx : us[(j - 1) + 1]'(by omega) = us[j]'hj := by
            congr 1; omega
          rwa [← h_idx]
    let us' : List R3 := us.map E_Δ
    have hus'_nodup : us'.Nodup := by
      rw [List.nodup_map_iff_inj_on hus_nodup]
      exact fun u₁ hu₁ u₂ hu₂ hEq => hInj (hUs_car u₁ hu₁) (hUs_car u₂ hu₂) hEq
    have hv'_nmem : E_Δ v ∉ us' := by
      rw [List.mem_map]
      rintro ⟨u, hu, hEq⟩
      exact hv_nmem (hInj (hUs_car u hu) hv_car hEq ▸ hu)
    refine ⟨us', hus'_nodup, hv'_nmem, ?_⟩
    rw [hLinkArrows_D0 v hv]
    rcases hBranch with ⟨hk, hPerm⟩ | ⟨hk, hPerm⟩
    · left
      refine ⟨by simp [us', hk], ?_⟩
      refine (hPerm.map mapEdge).trans ?_
      have hEqList :
          ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map mapEdge =
          (List.finRange us'.length).map fun i =>
            (us'[i.val]'i.isLt,
             us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        apply List.ext_getElem
        · simp [us']
        · intro n h₁ h₂
          simp [us', mapEdge]
      rw [hEqList]
    · right
      refine ⟨by simp [us', hk], ?_⟩
      refine (hPerm.map mapEdge).trans ?_
      have hEqList :
          ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by omega), us[i.val + 1]'(by omega))).map mapEdge =
          (List.finRange (us'.length - 1)).map fun i =>
            (us'[i.val]'(by omega), us'[i.val + 1]'(by omega)) := by
        apply List.ext_getElem
        · simp [us']
        · intro n h₁ h₂
          simp [us', mapEdge]
      rw [hEqList]

  have hOri_D0 : IsOrientedTriSurf2 D₀ :=
    ⟨hNodup_D0, hDirNodup_D0, hNonCol_D0, hConf_D0, hFans_D0⟩

  let swapTri : AnnTri3 → AnnTri3 := fun d => (d.1, d.2.2, d.2.1)
  have hDrev_def : D_rev = D₀.map swapTri := rfl
  have hSwap_inv : Function.LeftInverse swapTri swapTri := fun _ => rfl
  have hSwap_inj : Function.Injective swapTri := hSwap_inv.injective
  have hNodup_Drev : D_rev.Nodup := hOri_D0.1.map hSwap_inj

  have hVertSet_swap : ∀ d : AnnTri3,
      ({(swapTri d).1, (swapTri d).2.1, (swapTri d).2.2} : Set R3) = {d.1, d.2.1, d.2.2} := by
    intro d
    ext x
    simp only [swapTri, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  have hTriSet_swap : ∀ d : AnnTri3, annTriSet (swapTri d) = annTriSet d := by
    intro d
    dsimp only [annTriSet]
    rw [hVertSet_swap d]

  have hCar_Drev0 : annSurfCarrier D_rev = annSurfCarrier D₀ := by
    ext y
    simp only [annSurfCarrier, hDrev_def, List.mem_map, Set.mem_ofPred]
    constructor
    · rintro ⟨d', ⟨d, hd, rfl⟩, hy⟩
      rw [hTriSet_swap d] at hy
      exact ⟨d, hd, hy⟩
    · rintro ⟨d, hd, hy⟩
      refine ⟨swapTri d, ⟨d, hd, rfl⟩, ?_⟩
      rwa [hTriSet_swap d]

  have hNonCol_Drev : ∀ d' ∈ D_rev, ¬ Collinear ℝ ({d'.1, d'.2.1, d'.2.2} : Set R3) := by
    intro d' hd'
    rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
    rw [hVertSet_swap d]
    exact hOri_D0.2.2.1 d hd

  have hConf_Drev : ∀ d₁' ∈ D_rev, ∀ d₂' ∈ D_rev,
      annTriSet d₁' ∩ annTriSet d₂' =
        convexHull ℝ (({d₁'.1, d₁'.2.1, d₁'.2.2} : Set R3) ∩
          ({d₂'.1, d₂'.2.1, d₂'.2.2} : Set R3)) := by
    intro d₁' hd₁' d₂' hd₂'
    rcases List.mem_map.mp hd₁' with ⟨d₁, hd₁, rfl⟩
    rcases List.mem_map.mp hd₂' with ⟨d₂, hd₂, rfl⟩
    rw [hTriSet_swap d₁, hTriSet_swap d₂, hVertSet_swap d₁, hVertSet_swap d₂]
    exact hOri_D0.2.2.2.1 d₁ hd₁ d₂ hd₂

  have hPerm3 : ∀ x y z : R3 × R3, [x, y, z].Perm [z, y, x] := by
    intro x y z
    exact (List.Perm.swap y x [z]).trans
      ((List.Perm.cons y (List.Perm.swap z x [])).trans (List.Perm.swap z y [x]))

  have hDirPerm_Drev : (annDirEdges D_rev).Perm ((annDirEdges D₀).map Prod.swap) := by
    dsimp only [annDirEdges, D_rev, sreRevSurf]
    rw [List.flatMap_map, List.map_flatMap]
    exact List.Perm.flatMap_left D₀ fun d _ => hPerm3 (d.1, d.2.2) (d.2.2, d.2.1) (d.2.1, d.1)

  have hDirNodup_Drev : (annDirEdges D_rev).Nodup :=
    hDirPerm_Drev.nodup_iff.mpr (hOri_D0.2.1.map Prod.swap_injective)

  have hEdges_Drev : (annBdryEdges D_rev).Perm ((annBdryEdges D₀).map Prod.swap) := by
    have hNodup_lhs : (annBdryEdges D_rev).Nodup := hDirNodup_Drev.filter _
    have hNodup_rhs : ((annBdryEdges D₀).map Prod.swap).Nodup :=
      (hOri_D0.2.1.filter _).map Prod.swap_injective
    rw [List.perm_ext_iff_of_nodup hNodup_lhs hNodup_rhs]
    intro ⟨u, v⟩
    have hDirMem : ∀ p q : R3, (p, q) ∈ annDirEdges D_rev ↔ (q, p) ∈ annDirEdges D₀ := by
      intro p q
      rw [hDirPerm_Drev.mem_iff, List.mem_map]
      constructor
      · rintro ⟨⟨a, b⟩, hab, hEq⟩
        dsimp only [Prod.swap] at hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hab
      · intro hqp
        exact ⟨(q, p), hqp, rfl⟩
    simp only [annBdryEdges, List.mem_filter, List.mem_map, decide_eq_true_eq,
      hDirMem u v, hDirMem v u]
    constructor
    · rintro ⟨hvu, hn_uv⟩
      exact ⟨(v, u), ⟨hvu, hn_uv⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hnba⟩, hEq⟩
      dsimp only [Prod.swap] at hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hab, hnba⟩

  have hBdry_Drev0 : annBdryCarrier D_rev = annBdryCarrier D₀ := by
    ext y
    simp only [annBdryCarrier, hEdges_Drev.mem_iff, List.mem_map, Set.mem_ofPred]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩
      dsimp only [Prod.swap] at hy
      rw [segment_symm ℝ e.2 e.1] at hy
      exact ⟨e, he, hy⟩
    · rintro ⟨e, he, hy⟩
      refine ⟨Prod.swap e, ⟨e, he, rfl⟩, ?_⟩
      dsimp only [Prod.swap]
      rwa [segment_symm ℝ e.2 e.1]

  have hVertsPerm_Drev : (annSurfVerts D_rev).Perm (annSurfVerts D₀) := by
    rw [List.perm_ext_iff_of_nodup (hNodup_verts D_rev) (hNodup_verts D₀)]
    intro v
    rw [hMem_verts D_rev v, hMem_verts D₀ v]
    constructor
    · rintro ⟨d', hd', hv⟩
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      refine ⟨d, hd, ?_⟩
      dsimp only [swapTri] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto
    · rintro ⟨d, hd, hv⟩
      refine ⟨swapTri d, List.mem_map_of_mem hd, ?_⟩
      dsimp only [swapTri]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto

  have hChi_Drev0 : annNegTwoChi D_rev = annNegTwoChi D₀ := by
    dsimp only [annNegTwoChi]
    have hL1 : D_rev.length = D₀.length := List.length_map _
    have hL2 : (annBdryEdges D_rev).length = (annBdryEdges D₀).length := by
      rw [hEdges_Drev.length_eq, List.length_map]
    have hL3 : (annSurfVerts D_rev).length = (annSurfVerts D₀).length :=
      hVertsPerm_Drev.length_eq
    rw [hL1, hL2, hL3]

  have hLinkArrows_Drev : ∀ v : R3,
      annLinkArrows D_rev v = (annLinkArrows D₀ v).map Prod.swap := by
    intro v
    dsimp only [annLinkArrows, D_rev, sreRevSurf]
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun d hd => ?_
    have hbc_ne : d.2.1 ≠ d.2.2 := by
      intro hEq
      apply hOri_D0.2.2.1 d hd
      have hSub : ({d.1, d.2.1, d.2.2} : Set R3) ⊆ {d.1, d.2.1} := by
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hEq] at hu ⊢
        tauto
      exact (collinear_pair ℝ d.1 d.2.1).subset hSub
    simp only [Function.comp_apply, decide_eq_true_eq]
    split_ifs with h1 h2 h3 <;> try rfl
    exact False.elim (hbc_ne (h3.symm.trans h2))

  have hFans_Drev : ∀ v ∈ annSurfVerts D_rev, IsValidVertexFan (annLinkArrows D_rev v) v := by
    intro v hv
    have hv0 : v ∈ annSurfVerts D₀ := hVertsPerm_Drev.subset hv
    obtain ⟨us, hus_nodup, hv_nmem, hBranch⟩ := hOri_D0.2.2.2.2 v hv0
    have hus_get : ∀ {a b : ℕ} (ha : a < us.length) (hb : b < us.length),
        a = b → us[a]'ha = us[b]'hb := by
      rintro a _ ha _ rfl; rfl
    refine ⟨us.reverse, List.nodup_reverse.mpr hus_nodup, by simpa using hv_nmem, ?_⟩
    rw [hLinkArrows_Drev v]
    rcases hBranch with ⟨hk, hPerm⟩ | ⟨hk, hPerm⟩
    · left
      refine ⟨by simp [hk], ?_⟩
      let f : Fin us.length → R3 × R3 := fun i =>
        (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)), us[i.val]'i.isLt)
      let σ : Fin us.length → Fin us.length := fun j =>
        if j.val + 1 < us.length then ⟨us.length - 2 - j.val, by omega⟩
        else ⟨us.length - 1, by omega⟩
      have hσ_val : ∀ j : Fin us.length,
          (σ j).val = if j.val + 1 < us.length then us.length - 2 - j.val else us.length - 1 := by
        intro j
        dsimp only [σ]
        split_ifs <;> rfl
      have hσ_inv : Function.LeftInverse σ σ := by
        intro j
        have hj := j.isLt
        ext
        rw [hσ_val, hσ_val]
        split_ifs <;> omega
      have hσ_inj : Function.Injective σ := hσ_inv.injective
      have hFinPerm : (List.finRange us.length).Perm ((List.finRange us.length).map σ) := by
        rw [List.perm_ext_iff_of_nodup (List.nodup_finRange us.length)
          ((List.nodup_finRange us.length).map hσ_inj)]
        intro i
        simp only [List.mem_finRange, List.mem_map, true_iff]
        exact ⟨σ i, trivial, hσ_inv i⟩
      have hSwapEq :
          ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
            Prod.swap = (List.finRange us.length).map f := by
        rw [List.map_map]
        rfl
      have hTargetEq :
          ((List.finRange us.length).map σ).map f =
          (List.finRange us.reverse.length).map fun j =>
            (us.reverse[j.val]'j.isLt,
             us.reverse[(j.val + 1) % us.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
        apply List.ext_getElem
        · simp
        · intro n h₁ h₂
          have hn : n < us.length := by simpa using h₁
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_reverse]
          dsimp only [f]
          rw [List.getElem_reverse, List.getElem_reverse]
          refine Prod.ext (hus_get _ _ ?_) (hus_get _ _ ?_)
          · rw [hσ_val]
            simp only [Fin.val_cast]
            split_ifs with hlt
            · rw [Nat.mod_eq_of_lt (by omega)]
              omega
            · rw [show us.length - 1 + 1 = us.length by omega, Nat.mod_self]
              omega
          · rw [hσ_val]
            simp only [Fin.val_cast]
            split_ifs with hlt
            · rw [Nat.mod_eq_of_lt hlt]
              omega
            · rw [show n + 1 = us.length by omega, Nat.mod_self]
              omega
      refine (hPerm.map Prod.swap).trans ?_
      rw [hSwapEq, ← hTargetEq]
      exact hFinPerm.map f
    · right
      refine ⟨by simp [hk], ?_⟩
      let M_lin : List (R3 × R3) :=
        ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))).map Prod.swap
      have hRevEq :
          M_lin.reverse =
          (List.finRange (us.reverse.length - 1)).map fun j =>
            (us.reverse[j.val]'(by omega), us.reverse[j.val + 1]'(by omega)) := by
        apply List.ext_getElem
        · simp [M_lin]
        · intro n h₁ h₂
          have hn : n < us.length - 1 := by simpa [M_lin] using h₁
          rw [List.getElem_reverse]
          have hM_len : M_lin.length = us.length - 1 := by simp [M_lin]
          simp only [hM_len, M_lin, List.getElem_map, List.getElem_finRange, Fin.val_cast,
            Prod.swap]
          rw [List.getElem_reverse, List.getElem_reverse]
          exact Prod.ext (hus_get _ _ (by omega)) (hus_get _ _ (by omega))
      refine (hPerm.map Prod.swap).trans ?_
      rw [← hRevEq]
      exact (List.reverse_perm M_lin).symm

  have hOri_Drev : IsOrientedTriSurf2 D_rev :=
    ⟨hNodup_Drev, hDirNodup_Drev, hNonCol_Drev, hConf_Drev, hFans_Drev⟩

  refine ⟨fun hNe hNil => hNe (List.map_eq_nil_iff.mp hNil),
    fun hNe hNil => hNe (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp hNil)),
    hOri_D0,
    hOri_Drev,
    hCar_D0,
    hCar_Drev0.trans hCar_D0,
    hBdryCar_D0,
    hBdry_Drev0.trans hBdryCar_D0,
    hChi_D0,
    hChi_Drev0.trans hChi_D0,
    hBdryEdges_D0,
    hEdges_Drev⟩


theorem cap_bdry_one_edge_split_and_cycle_pushforward (E_Δ : R3 → R3) (c₂ : ℝ) (T_cap : List AnnTri3)
    (V_pin : List R3) (B_seam : List (R3 × R3))
    (hc₂ : c₂ = 1 ∨ c₂ = -1)
    (hCont_E : ContinuousOn E_Δ (closedCube3 1))
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hNe_cap : T_cap ≠ [])
    (hOri_cap : IsOrientedTriSurf2 T_cap)
    (hConn_cap : IsPreconnected (annSurfCarrier T_cap))
    (hCar_cap : annSurfCarrier T_cap = sreCubeCapSet c₂)
    (hBdry_cap : annBdryCarrier T_cap = sreCubeCapBdry c₂)
    (hChi_cap : annNegTwoChi T_cap = -2)
    (hAff_E_cap : ∀ τ ∈ T_cap, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ))
    (hVerts_in_pin : ∀ u ∈ annSurfVerts T_cap, u ∈ sreCubeCapBdry c₂ → u ∈ V_pin)
    (hSeam : sreIsCapSeamEdges E_Δ c₂ V_pin B_seam) :
    ∃ (D_cap₁ : List AnnTri3) (U_cap Q_cap : List R3),
      D_cap₁ ≠ [] ∧
      IsOrientedTriSurf2 D_cap₁ ∧
      IsPreconnected (annSurfCarrier D_cap₁) ∧
      annNegTwoChi D_cap₁ = -2 ∧
      annSurfCarrier D_cap₁ = E_Δ '' sreCubeCapSet c₂ ∧
      annBdryCarrier D_cap₁ = E_Δ '' sreCubeCapBdry c₂ ∧
      4 ≤ U_cap.length ∧
      U_cap.Nodup ∧
      (∀ u ∈ U_cap, u ∈ sreCubeCapBdry c₂) ∧
      List.Pairwise (· < ·) (U_cap.map srePerimCoord) ∧
      (∀ c : R3, (c 0 = 1 ∨ c 0 = -1) → (c 1 = 1 ∨ c 1 = -1) → c 2 = c₂ → c ∈ U_cap) ∧
      (∀ i : Fin U_cap.length, ∃ A : R3 →ᵃ[ℝ] R3,
        Set.EqOn E_Δ A
          (segment ℝ (U_cap[i.val]'i.isLt)
            (U_cap[(i.val + 1) % U_cap.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∧
      (Q_cap = U_cap.map E_Δ ∨ Q_cap = sreRevCycle (U_cap.map E_Δ)) ∧
      3 ≤ Q_cap.length ∧
      Q_cap.Nodup ∧
      (annBdryEdges D_cap₁).Perm (compCycEdges Q_cap) ∧
      B_seam.Perm (compRevCycEdges Q_cap) :=
by
  obtain ⟨U_cap, Q_cap, hLen4_U, hNodup_U, hMem_U, hPairwise_U, hCorners_U, hPin_U,
      hCycleRec, hQ_cases, hLen3_Q, hNodup_Q, hSeam_Perm, hCyc_to_Q, hRev_to_Q⟩ :=
    cap_seam_perim_sort_and_bdry_cycle_dichotomy E_Δ c₂ V_pin B_seam hc₂ hInj_E hSeam
  have hU_bdry_cap : ∀ u ∈ U_cap, u ∈ annBdryCarrier T_cap := by
    rw [hBdry_cap]
    exact hMem_U
  obtain ⟨T₁, hNe_T1, hOri_T1, hCar_T1_eq, hBdry_T1_eq, hChi_T1_eq, hVerts_T1,
      hSub_T1, hNodup_B1, hProps_B1, hDeg_B1⟩ :=
    oriented_surf_iterated_bdry_edge_split T_cap U_cap hNe_cap hOri_cap hU_bdry_cap
  have hCar_T1 : annSurfCarrier T₁ = sreCubeCapSet c₂ := hCar_T1_eq.trans hCar_cap
  have hBdry_T1 : annBdryCarrier T₁ = sreCubeCapBdry c₂ := hBdry_T1_eq.trans hBdry_cap
  have hChi_T1 : annNegTwoChi T₁ = -2 := hChi_T1_eq.trans hChi_cap
  have hB1_dichot :
      (annBdryEdges T₁).Perm (compCycEdges U_cap) ∨
      (annBdryEdges T₁).Perm (compRevCycEdges U_cap) := by
    refine hCycleRec (annBdryEdges T₁) hNodup_B1 ?_ ?_ hDeg_B1
    · intro e he
      obtain ⟨he1_V1, he2_V1, hne_e, hseg_e, hopen_e, hrev_e⟩ := hProps_B1 e he
      have hseg_bdry : segment ℝ e.1 e.2 ⊆ sreCubeCapBdry c₂ := by
        rwa [hBdry_T1] at hseg_e
      have he1_bdry : e.1 ∈ sreCubeCapBdry c₂ := hseg_bdry (left_mem_segment ℝ e.1 e.2)
      have he2_bdry : e.2 ∈ sreCubeCapBdry c₂ := hseg_bdry (right_mem_segment ℝ e.1 e.2)
      have he1_U : e.1 ∈ U_cap := by
        rcases (hVerts_T1 e.1).mp he1_V1 with hU1 | hV1
        · exact hU1
        · exact hPin_U e.1 (hVerts_in_pin e.1 hV1 he1_bdry) he1_bdry
      have he2_U : e.2 ∈ U_cap := by
        rcases (hVerts_T1 e.2).mp he2_V1 with hU2 | hV2
        · exact hU2
        · exact hPin_U e.2 (hVerts_in_pin e.2 hV2 he2_bdry) he2_bdry
      refine ⟨he1_U, he2_U, hne_e, hseg_bdry, ?_, hrev_e⟩
      intro w hw_U
      exact hopen_e w ((hVerts_T1 w).mpr (Or.inl hw_U))
    · intro z hz
      rw [← hBdry_T1] at hz
      exact hz
  have hAff_segs : ∀ i : Fin U_cap.length, ∃ A : R3 →ᵃ[ℝ] R3,
      Set.EqOn E_Δ A
        (segment ℝ (U_cap[i.val]'i.isLt)
          (U_cap[(i.val + 1) % U_cap.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro i
    let a : R3 := U_cap[i.val]'i.isLt
    let b : R3 := U_cap[(i.val + 1) % U_cap.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hab_cyc : (a, b) ∈ compCycEdges U_cap :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hba_rev : (b, a) ∈ compRevCycEdges U_cap :=
      List.mem_map.mpr ⟨(a, b), hab_cyc, rfl⟩
    have hex_edge : ∃ e₀ ∈ annBdryEdges T₁, e₀ = (a, b) ∨ e₀ = (b, a) := by
      rcases hB1_dichot with hP | hP
      · exact ⟨(a, b), hP.mem_iff.mpr hab_cyc, Or.inl rfl⟩
      · exact ⟨(b, a), hP.mem_iff.mpr hba_rev, Or.inr rfl⟩
    obtain ⟨e₀, he₀_bdry, he₀_cases⟩ := hex_edge
    have he₀_dir : e₀ ∈ annDirEdges T₁ := (List.mem_filter.mp he₀_bdry).1
    obtain ⟨t₁, ht₁, he₀_tri⟩ := List.mem_flatMap.mp he₀_dir
    have he₀_verts :
        e₀.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
        e₀.2 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he₀_tri
      rcases he₀_tri with rfl | rfl | rfl
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    have hseg_t1 : segment ℝ e₀.1 e₀.2 ⊆ annTriSet t₁ :=
      (convex_convexHull ℝ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)).segment_subset
        (subset_convexHull ℝ _ he₀_verts.1)
        (subset_convexHull ℝ _ he₀_verts.2)
    have hseg_ab_t1 : segment ℝ a b ⊆ annTriSet t₁ := by
      rcases he₀_cases with rfl | rfl
      · exact hseg_t1
      · rw [segment_symm ℝ a b]
        exact hseg_t1
    obtain ⟨τ, hτ, hsub_τ⟩ := hSub_T1 t₁ ht₁
    obtain ⟨A, hA⟩ := hAff_E_cap τ hτ
    exact ⟨A, hA.mono (hseg_ab_t1.trans hsub_τ)⟩
  have hCap_sub_cube : sreCubeCapSet c₂ ⊆ closedCube3 1 := fun _ hx => hx.1
  have hInj_T1 : Set.InjOn E_Δ (annSurfCarrier T₁) := by
    rw [hCar_T1]
    exact hInj_E.mono hCap_sub_cube
  have hAff_T1 : ∀ t₁ ∈ T₁, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet t₁) := by
    intro t₁ ht₁
    obtain ⟨τ, hτ, hsub_τ⟩ := hSub_T1 t₁ ht₁
    obtain ⟨A, hA⟩ := hAff_E_cap τ hτ
    exact ⟨A, hA.mono hsub_τ⟩
  have hPush := oriented_surf_affine_inj_pushforward_and_rev E_Δ T₁ hOri_T1 hInj_T1 hAff_T1
  let D₀ : List AnnTri3 := T₁.map (fun t => (E_Δ t.1, E_Δ t.2.1, E_Δ t.2.2))
  let D_rev : List AnnTri3 := sreRevSurf D₀
  obtain ⟨hNe_D0_imp, hNe_Drev_imp, hOri_D0, hOri_Drev, hCar_D0, hCar_Drev,
      hBdry_D0, hBdry_Drev, hChi_D0, hChi_Drev, hEdges_D0, hEdges_Drev⟩ := hPush
  have hConn_img : IsPreconnected (E_Δ '' sreCubeCapSet c₂) := by
    have hConn_dom : IsPreconnected (sreCubeCapSet c₂) := by
      rwa [hCar_cap] at hConn_cap
    exact hConn_dom.image E_Δ (hCont_E.mono hCap_sub_cube)
  let mapEdge : R3 × R3 → R3 × R3 := fun e => (E_Δ e.1, E_Δ e.2)
  have hMap_cyc : (compCycEdges U_cap).map mapEdge = compCycEdges (U_cap.map E_Δ) := by
    apply List.ext_getElem
    · simp [compCycEdges]
    · intro i h₁ h₂
      simp [compCycEdges, mapEdge]
  have hMap_rev : (compRevCycEdges U_cap).map mapEdge = compRevCycEdges (U_cap.map E_Δ) := by
    dsimp only [compRevCycEdges]
    rw [List.map_map, ← hMap_cyc, List.map_map]
    rfl
  have hSwap_rev_Q : (compRevCycEdges Q_cap).map Prod.swap = compCycEdges Q_cap := by
    dsimp only [compRevCycEdges]
    rw [List.map_map]
    exact List.map_id (compCycEdges Q_cap)
  have hD0_dichot :
      (annBdryEdges D₀).Perm (compCycEdges Q_cap) ∨
      (annBdryEdges D₀).Perm (compRevCycEdges Q_cap) := by
    rcases hB1_dichot with hP | hP
    · have hP_map : (annBdryEdges D₀).Perm (compCycEdges (U_cap.map E_Δ)) := by
        rw [hEdges_D0, ← hMap_cyc]
        exact hP.map mapEdge
      rcases hCyc_to_Q with hQ1 | hQ2
      · exact Or.inl (hP_map.trans hQ1)
      · exact Or.inr (hP_map.trans hQ2)
    · have hP_map : (annBdryEdges D₀).Perm (compRevCycEdges (U_cap.map E_Δ)) := by
        rw [hEdges_D0, ← hMap_rev]
        exact hP.map mapEdge
      rcases hRev_to_Q with hQ1 | hQ2
      · exact Or.inl (hP_map.trans hQ1)
      · exact Or.inr (hP_map.trans hQ2)
  rcases hD0_dichot with hPerm_D0 | hPerm_D0_rev
  · refine ⟨D₀, U_cap, Q_cap, hNe_D0_imp hNe_T1, hOri_D0, ?_, ?_, ?_, ?_,
      hLen4_U, hNodup_U, hMem_U, hPairwise_U, hCorners_U, hAff_segs,
      hQ_cases, hLen3_Q, hNodup_Q, hPerm_D0, hSeam_Perm⟩
    · rw [hCar_D0, hCar_T1]
      exact hConn_img
    · exact hChi_D0.trans hChi_T1
    · rw [hCar_D0, hCar_T1]
    · rw [hBdry_D0, hBdry_T1]
  · have hPerm_Drev : (annBdryEdges D_rev).Perm (compCycEdges Q_cap) := by
      have hSwap : ((annBdryEdges D₀).map Prod.swap).Perm (compCycEdges Q_cap) := by
        rw [← hSwap_rev_Q]
        exact hPerm_D0_rev.map Prod.swap
      exact hEdges_Drev.trans hSwap
    refine ⟨D_rev, U_cap, Q_cap, hNe_Drev_imp hNe_T1, hOri_Drev, ?_, ?_, ?_, ?_,
      hLen4_U, hNodup_U, hMem_U, hPairwise_U, hCorners_U, hAff_segs,
      hQ_cases, hLen3_Q, hNodup_Q, hPerm_Drev, hSeam_Perm⟩
    · rw [hCar_Drev, hCar_T1]
      exact hConn_img
    · exact hChi_Drev.trans hChi_T1
    · rw [hCar_Drev, hCar_T1]
    · rw [hBdry_Drev, hBdry_T1]


theorem square_perim_mid_doubled_loop_essential_transfer (E_Δ : R3 → R3) (X_S : Set R3) (c₂ : ℝ) (U_cap Q_cap : List R3)
    (hc₂ : c₂ = 1 ∨ c₂ = -1)
    (hCont_E : ContinuousOn E_Δ (closedCube3 1))
    (hRim_sub : E_Δ '' sreCubeRimSet ⊆ X_S)
    (hEss_rim : ¬ IsNullhomotopicLoopIn X_S (cubeRimLoop E_Δ))
    (hLen_U : 4 ≤ U_cap.length)
    (hMem_U : ∀ u ∈ U_cap, u ∈ sreCubeCapBdry c₂)
    (hSort_U : List.Pairwise (· < ·) (U_cap.map srePerimCoord))
    (hCorners_U : ∀ c : R3, (c 0 = 1 ∨ c 0 = -1) → (c 1 = 1 ∨ c 1 = -1) → c 2 = c₂ → c ∈ U_cap)
    (hAff_seg : ∀ i : Fin U_cap.length, ∃ A : R3 →ᵃ[ℝ] R3,
      Set.EqOn E_Δ A
        (segment ℝ (U_cap[i.val]'i.isLt)
          (U_cap[(i.val + 1) % U_cap.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))))
    (hQ_cases : Q_cap = U_cap.map E_Δ ∨ Q_cap = sreRevCycle (U_cap.map E_Δ)) :
    ¬ IsNullhomotopicLoopIn X_S (compPolyLoop (sreMidDoubledCycle Q_cap)) :=
by
  classical
  have hGetEq : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro α L i _ hi _ rfl
    rfl

  have hPairFlat : ∀ {α β : Type} (f₁ f₂ : α → β) (L : List α),
      (L.flatMap fun a => [f₁ a, f₂ a]).length = 2 * L.length ∧
      ∀ (i : ℕ) (hi : i < L.length)
        (h0 : 2 * i < (L.flatMap fun a => [f₁ a, f₂ a]).length)
        (h1 : 2 * i + 1 < (L.flatMap fun a => [f₁ a, f₂ a]).length),
        (L.flatMap fun a => [f₁ a, f₂ a])[2 * i]'h0 = f₁ (L[i]'hi) ∧
        (L.flatMap fun a => [f₁ a, f₂ a])[2 * i + 1]'h1 = f₂ (L[i]'hi) := by
    intro α β f₁ f₂ L
    induction L with
    | nil =>
      exact ⟨by simp, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    | cons a as ih =>
      refine ⟨?_, ?_⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih.1]
        omega
      · intro i hi h0 h1
        cases i with
        | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.cons_append,
            List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ, and_self]
        | succ d =>
          have hd : d < as.length := Nat.lt_of_succ_lt_succ hi
          have hd0 : 2 * d < (as.flatMap fun x => [f₁ x, f₂ x]).length := by
            rw [ih.1]; omega
          have hd1 : 2 * d + 1 < (as.flatMap fun x => [f₁ x, f₂ x]).length := by
            rw [ih.1]; omega
          have hstep := ih.2 d hd hd0 hd1
          have hidx0 : ((a :: as).flatMap fun x => [f₁ x, f₂ x])[2 * (d + 1)]'h0 =
              (as.flatMap fun x => [f₁ x, f₂ x])[2 * d]'hd0 := by
            change (f₁ a :: f₂ a :: as.flatMap (fun x => [f₁ x, f₂ x]))[(2 * d + 1) + 1]'h0 = _
            simp only [List.getElem_cons_succ]
          have hidx1 : ((a :: as).flatMap fun x => [f₁ x, f₂ x])[2 * (d + 1) + 1]'h1 =
              (as.flatMap fun x => [f₁ x, f₂ x])[2 * d + 1]'hd1 := by
            change (f₁ a :: f₂ a :: as.flatMap (fun x => [f₁ x, f₂ x]))[((2 * d + 1) + 1) + 1]'h1 = _
            simp only [List.getElem_cons_succ]
          rw [hidx0, hidx1, List.getElem_cons_succ]
          exact hstep

  have hCompLoop_eval : ∀ (L : List R3) (hL : L.length ≠ 0) (t : ℝ),
      let s := (L.length : ℝ) * t - (L.length : ℝ) * (Int.floor t : ℝ)
      let k := (Int.floor s).toNat
      let α := s - (k : ℝ)
      compPolyLoop L t =
        (1 - α) • L[k % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL)) +
          α • L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL)) := by
    intro L hL t
    have hL_r : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    have hdiv : ((L.length : ℝ) * t) / (L.length : ℝ) = t := mul_div_cancel_left₀ t hL_r
    dsimp only [compPolyLoop, plCurve]
    simp only [hL, ↓reduceDIte, hdiv]

  have hMidLoopId : ∀ (Q : List R3) (t : ℝ),
      compPolyLoop (sreMidDoubledCycle Q) t = compPolyLoop Q t := by
    intro Q t
    by_cases hQ0 : Q.length = 0
    · have hP0 : (sreMidDoubledCycle Q).length = 0 := by
        simp [sreMidDoubledCycle, hQ0]
      simp [compPolyLoop, plCurve, hQ0, hP0]
    · let n : ℕ := Q.length
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hQ0
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      let f₁ : Fin n → R3 := fun i => Q[i.val]'i.isLt
      let f₂ : Fin n → R3 := fun i =>
        (1 / 2 : ℝ) • (Q[i.val]'i.isLt + Q[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))
      have hPF := hPairFlat f₁ f₂ (List.finRange n)
      have hP_def : sreMidDoubledCycle Q = (List.finRange n).flatMap (fun i => [f₁ i, f₂ i]) := rfl
      have hPlen : (sreMidDoubledCycle Q).length = 2 * n := by
        rw [hP_def, hPF.1, List.length_finRange]
      have hP_ne : (sreMidDoubledCycle Q).length ≠ 0 := by omega
      have hP_even : ∀ (i : ℕ) (hi : i < n) (h2i : 2 * i < (sreMidDoubledCycle Q).length),
          (sreMidDoubledCycle Q)[2 * i]'h2i = Q[i]'hi := by
        intro i hi h2i
        have hi_fr : i < (List.finRange n).length := by rw [List.length_finRange]; exact hi
        have h1 : 2 * i + 1 < ((List.finRange n).flatMap fun x => [f₁ x, f₂ x]).length := by
          rw [hPF.1, List.length_finRange]; omega
        have heq := (hPF.2 i hi_fr h2i h1).1
        rw [List.getElem_finRange] at heq
        exact heq
      have hP_odd : ∀ (i : ℕ) (hi : i < n) (h2i1 : 2 * i + 1 < (sreMidDoubledCycle Q).length),
          (sreMidDoubledCycle Q)[2 * i + 1]'h2i1 =
            (1 / 2 : ℝ) • (Q[i]'hi + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        intro i hi h2i1
        have hi_fr : i < (List.finRange n).length := by rw [List.length_finRange]; exact hi
        have h0 : 2 * i < ((List.finRange n).flatMap fun x => [f₁ x, f₂ x]).length := by
          rw [hPF.1, List.length_finRange]; omega
        have heq := (hPF.2 i hi_fr h0 h2i1).2
        rw [List.getElem_finRange] at heq
        exact heq
      rw [hCompLoop_eval (sreMidDoubledCycle Q) hP_ne t, hCompLoop_eval Q hQ0 t]
      set u : ℝ := t - (Int.floor t : ℝ)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Int.floor_le t]
      have hu1 : u < 1 := by dsimp only [u]; linarith [Int.lt_floor_add_one t]
      set sQ : ℝ := (Q.length : ℝ) * t - (Q.length : ℝ) * (Int.floor t : ℝ)
      have hsQ_eq : sQ = (n : ℝ) * u := by dsimp only [sQ, u, n]; ring
      have hsQ0 : 0 ≤ sQ := by rw [hsQ_eq]; exact mul_nonneg (le_of_lt hn_rpos) hu0
      have hsQn : sQ < (n : ℝ) := by rw [hsQ_eq]; nlinarith
      set i : ℕ := (Int.floor sQ).toNat
      have hfl_sQ0 : 0 ≤ Int.floor sQ := Int.floor_nonneg.mpr hsQ0
      have hfl_sQn : Int.floor sQ < (n : ℤ) := Int.floor_lt.mpr hsQn
      have hi_lt : i < n := (Int.toNat_lt hfl_sQ0).mpr hfl_sQn
      have hi_real : (i : ℝ) = (Int.floor sQ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_sQ0
      set β : ℝ := sQ - (i : ℝ)
      have hβ0 : 0 ≤ β := by dsimp only [β]; rw [hi_real]; linarith [Int.floor_le sQ]
      have hβ1 : β < 1 := by dsimp only [β]; rw [hi_real]; linarith [Int.lt_floor_add_one sQ]
      set sP : ℝ := ((sreMidDoubledCycle Q).length : ℝ) * t -
          ((sreMidDoubledCycle Q).length : ℝ) * (Int.floor t : ℝ)
      have hPlen_r : ((sreMidDoubledCycle Q).length : ℝ) = 2 * (n : ℝ) := by
        rw [hPlen]; push_cast; ring
      have hsP_eq : sP = 2 * (i : ℝ) + 2 * β := by
        dsimp only [sP, β, sQ, n]
        rw [hPlen_r]
        ring
      have hQi_eq : Q[i % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ0)) = Q[i]'hi_lt :=
        hGetEq Q _ hi_lt (Nat.mod_eq_of_lt hi_lt)
      rcases lt_or_ge β (1 / 2) with hβ_lo | hβ_hi
      · have hfl_sP : Int.floor sP = ((2 * i : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hkP : (Int.floor sP).toNat = 2 * i := by rw [hfl_sP]; rfl
        have hαP : sP - ((Int.floor sP).toNat : ℝ) = 2 * β := by
          rw [hkP]; push_cast; linarith
        have h2i_lt : 2 * i < (sreMidDoubledCycle Q).length := by omega
        have h2i1_lt : 2 * i + 1 < (sreMidDoubledCycle Q).length := by omega
        have hP0_eq : (sreMidDoubledCycle Q)[(Int.floor sP).toNat % (sreMidDoubledCycle Q).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hP_ne)) =
            Q[i]'hi_lt := by
          rw [hGetEq (sreMidDoubledCycle Q) _ h2i_lt (by rw [hkP]; exact Nat.mod_eq_of_lt h2i_lt)]
          exact hP_even i hi_lt h2i_lt
        have hP1_eq : (sreMidDoubledCycle Q)[((Int.floor sP).toNat + 1) % (sreMidDoubledCycle Q).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hP_ne)) =
            (1 / 2 : ℝ) • (Q[i]'hi_lt + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          rw [hGetEq (sreMidDoubledCycle Q) _ h2i1_lt (by rw [hkP]; exact Nat.mod_eq_of_lt h2i1_lt)]
          exact hP_odd i hi_lt h2i1_lt
        rw [hαP, hP0_eq, hP1_eq, hQi_eq]
        change (1 - 2 * β) • Q[i]'hi_lt + (2 * β) • ((1 / 2 : ℝ) • (Q[i]'hi_lt + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos))) =
          (1 - β) • Q[i]'hi_lt + β • Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)
        module
      · have hfl_sP : Int.floor sP = ((2 * i + 1 : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hkP : (Int.floor sP).toNat = 2 * i + 1 := by rw [hfl_sP]; rfl
        have hαP : sP - ((Int.floor sP).toNat : ℝ) = 2 * β - 1 := by
          rw [hkP]; push_cast; linarith
        have h2i1_lt : 2 * i + 1 < (sreMidDoubledCycle Q).length := by omega
        have hmod_lt : (i + 1) % n < n := Nat.mod_lt _ hn_pos
        have h2mod_lt : 2 * ((i + 1) % n) < (sreMidDoubledCycle Q).length := by omega
        have hP0_eq : (sreMidDoubledCycle Q)[(Int.floor sP).toNat % (sreMidDoubledCycle Q).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hP_ne)) =
            (1 / 2 : ℝ) • (Q[i]'hi_lt + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          rw [hGetEq (sreMidDoubledCycle Q) _ h2i1_lt (by rw [hkP]; exact Nat.mod_eq_of_lt h2i1_lt)]
          exact hP_odd i hi_lt h2i1_lt
        have hP1_eq : (sreMidDoubledCycle Q)[((Int.floor sP).toNat + 1) % (sreMidDoubledCycle Q).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hP_ne)) =
            Q[(i + 1) % n]'hmod_lt := by
          have hidx : ((Int.floor sP).toNat + 1) % (sreMidDoubledCycle Q).length = 2 * ((i + 1) % n) := by
            rw [hkP, hPlen, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
            exact Nat.mul_mod_mul_left 2 (i + 1) n
          rw [hGetEq (sreMidDoubledCycle Q) _ h2mod_lt hidx]
          exact hP_even ((i + 1) % n) hmod_lt h2mod_lt
        rw [hαP, hP0_eq, hP1_eq, hQi_eq]
        change (1 - (2 * β - 1)) • ((1 / 2 : ℝ) • (Q[i]'hi_lt + Q[(i + 1) % n]'hmod_lt)) +
            (2 * β - 1) • Q[(i + 1) % n]'hmod_lt =
          (1 - β) • Q[i]'hi_lt + β • Q[(i + 1) % n]'hmod_lt
        module

  have hRevLoopId : ∀ (Q : List R3) (t : ℝ),
      compPolyLoop (sreRevCycle Q) t = compPolyLoop Q (1 - t) := by
    intro Q t
    cases Q with
    | nil =>
      simp [sreRevCycle, compPolyLoop, plCurve]
    | cons x₀ xs =>
      let Q' : List R3 := x₀ :: xs
      let R : List R3 := x₀ :: xs.reverse
      let n : ℕ := Q'.length
      have hn_eq : n = xs.length + 1 := rfl
      have hn_pos : 0 < n := by omega
      have hn_ne : Q'.length ≠ 0 := by dsimp only [Q']; simp
      have hR_len : R.length = n := by simp [R, Q', n]
      have hR_ne : R.length ≠ 0 := by omega
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hR_len_r : (R.length : ℝ) = (n : ℝ) := by rw [hR_len]
      have hR_idx : ∀ (j : ℕ), j ≤ n →
          R[j % R.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hR_ne)) =
            Q'[(n - j) % Q'.length]'(Nat.mod_lt _ hn_pos) := by
        intro j hj
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
        · have h0R : 0 < R.length := by omega
          rw [hGetEq R _ h0R (by simp), hGetEq Q' _ hn_pos (by dsimp only [n]; simp)]
          rfl
        · rcases lt_or_eq_of_le hj with hj_lt | rfl
          · cases j with
            | zero => omega
            | succ d =>
              have hd_lt : d < xs.length := by omega
              have hd_rev : d < xs.reverse.length := by simp [hd_lt]
              have h1_lt : d + 1 < R.length := by omega
              have h2_lt : (xs.length - 1 - d) + 1 < Q'.length := by dsimp only [Q']; simp; omega
              have hmod1 : (d + 1) % R.length = d + 1 := by
                rw [hR_len]; exact Nat.mod_eq_of_lt hj_lt
              have hmod2 : (n - (d + 1)) % Q'.length = (xs.length - 1 - d) + 1 := by
                change (n - (d + 1)) % n = (xs.length - 1 - d) + 1
                rw [Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hGetEq R _ h1_lt hmod1, hGetEq Q' _ h2_lt hmod2]
              dsimp only [R, Q']
              rw [List.getElem_cons_succ, List.getElem_reverse hd_rev, List.getElem_cons_succ]
          · have h0R : 0 < R.length := by omega
            rw [hGetEq R _ h0R (by rw [hR_len]; simp),
              hGetEq Q' _ hn_pos (by dsimp only [n]; simp)]
            rfl
      change compPolyLoop R t = compPolyLoop Q' (1 - t)
      rw [hCompLoop_eval R hR_ne t, hCompLoop_eval Q' hn_ne (1 - t)]
      set u : ℝ := t - (Int.floor t : ℝ)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Int.floor_le t]
      have hu1 : u < 1 := by dsimp only [u]; linarith [Int.lt_floor_add_one t]
      rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
      · have ht_int : t = (Int.floor t : ℝ) := by dsimp only [u] at hu_zero; linarith
        have hfl_1t : Int.floor (1 - t) = 1 - Int.floor t := by
          rw [show 1 - t = ((1 - Int.floor t : ℤ) : ℝ) by push_cast; linarith, Int.floor_intCast]
        have hs1 : (R.length : ℝ) * t - (R.length : ℝ) * (Int.floor t : ℝ) = 0 := by
          rw [hR_len_r]; linarith [congrArg ((n : ℝ) * ·) ht_int]
        have hs2 : (Q'.length : ℝ) * (1 - t) - (Q'.length : ℝ) * (Int.floor (1 - t) : ℝ) = 0 := by
          change (n : ℝ) * (1 - t) - (n : ℝ) * (Int.floor (1 - t) : ℝ) = 0
          rw [hfl_1t]; push_cast; linarith [congrArg ((n : ℝ) * ·) ht_int]
        rw [hs1, hs2]
        simp only [Int.floor_zero, Int.toNat_zero, Nat.cast_zero, sub_zero, zero_smul,
          add_zero, one_smul]
        rw [hGetEq R _ (Nat.pos_of_ne_zero hR_ne) (Nat.zero_mod _),
          hGetEq Q' _ hn_pos (Nat.zero_mod _)]
        rfl
      · have hfl_1t : Int.floor (1 - t) = -Int.floor t := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by dsimp only [u] at hu1; linarith, by dsimp only [u] at hu_pos; linarith⟩
        set sR : ℝ := (R.length : ℝ) * t - (R.length : ℝ) * (Int.floor t : ℝ)
        set sQ : ℝ := (Q'.length : ℝ) * (1 - t) - (Q'.length : ℝ) * (Int.floor (1 - t) : ℝ)
        have hsR_eq : sR = (n : ℝ) * u := by dsimp only [sR, u]; rw [hR_len_r]; ring
        have hsR_pos : 0 < sR := by rw [hsR_eq]; exact mul_pos hn_rpos hu_pos
        have hsR_lt : sR < (n : ℝ) := by rw [hsR_eq]; nlinarith
        have hsQ_eq : sQ = (n : ℝ) - sR := by
          dsimp only [sQ, sR, n]
          rw [hfl_1t, hR_len_r]
          push_cast
          ring
        set j : ℕ := (Int.floor sR).toNat
        have hfl_sR0 : 0 ≤ Int.floor sR := Int.floor_nonneg.mpr (le_of_lt hsR_pos)
        have hj_lt : j < n := (Int.toNat_lt hfl_sR0).mpr (Int.floor_lt.mpr hsR_lt)
        have hj_real : (j : ℝ) = (Int.floor sR : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_sR0
        set β : ℝ := sR - (j : ℝ)
        have hβ0 : 0 ≤ β := by dsimp only [β]; rw [hj_real]; linarith [Int.floor_le sR]
        have hβ1 : β < 1 := by dsimp only [β]; rw [hj_real]; linarith [Int.lt_floor_add_one sR]
        rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
        · have hsR_j : sR = (j : ℝ) := by dsimp only [β] at hβ_zero; linarith
          have hsQ_nat : sQ = ((n - j : ℕ) : ℝ) := by
            rw [hsQ_eq, hsR_j, Nat.cast_sub (le_of_lt hj_lt)]
          have hfl_sQ : Int.floor sQ = ((n - j : ℕ) : ℤ) := by
            rw [hsQ_nat, Int.floor_natCast]
          have hkQ : (Int.floor sQ).toNat = n - j := by rw [hfl_sQ]; rfl
          have hαR : β = 0 := hβ_zero.symm
          have hαQ : sQ - ((Int.floor sQ).toNat : ℝ) = 0 := by rw [hkQ, hsQ_nat, sub_self]
          have hRj : R[j % R.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hR_ne)) =
              Q'[(n - j) % Q'.length]'(Nat.mod_lt _ hn_pos) := hR_idx j (le_of_lt hj_lt)
          have hQk : Q'[(Int.floor sQ).toNat % Q'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) =
              Q'[(n - j) % Q'.length]'(Nat.mod_lt _ hn_pos) :=
            hGetEq Q' _ _ (by rw [hkQ])
          rw [hαR, hαQ, hRj, hQk]
          simp only [sub_zero, zero_smul, add_zero, one_smul]
        · set kQ' : ℕ := n - (j + 1)
          have hkQ'_cast : (kQ' : ℝ) = (n : ℝ) - (j : ℝ) - 1 := by
            dsimp only [kQ']
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          have hsQ_decomp : sQ = (kQ' : ℝ) + (1 - β) := by
            rw [hsQ_eq, hkQ'_cast]
            dsimp only [β]
            ring
          have hfl_sQ : Int.floor sQ = (kQ' : ℤ) := by
            rw [Int.floor_eq_iff]
            push_cast
            exact ⟨by linarith, by linarith⟩
          have hkQ : (Int.floor sQ).toNat = kQ' := by rw [hfl_sQ]; rfl
          have hαQ : sQ - ((Int.floor sQ).toNat : ℝ) = 1 - β := by
            rw [hkQ, hsQ_decomp]; ring
          have hRj : R[j % R.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hR_ne)) =
              Q'[((Int.floor sQ).toNat + 1) % Q'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) := by
            rw [hR_idx j (le_of_lt hj_lt)]
            exact hGetEq Q' _ _ (by rw [hkQ]; dsimp only [kQ']; congr 1; omega)
          have hRj1 : R[(j + 1) % R.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hR_ne)) =
              Q'[(Int.floor sQ).toNat % Q'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)) := by
            rw [hR_idx (j + 1) (by omega)]
            exact hGetEq Q' _ _ (by rw [hkQ])
          rw [hαQ, hRj, hRj1]
          module

  have hSqMax : ∀ u : ℝ, max (|(sqPerimParam 1 u).1|) (|(sqPerimParam 1 u).2|) = 1 := by
    intro u
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul]
    set w : ℝ := u - 8 * (Int.floor (u / 8) : ℝ)
    have hw0 : 0 ≤ w := by dsimp only [w]; linarith [Int.floor_le (u / 8)]
    have hw8 : w < 8 := by dsimp only [w]; linarith [Int.lt_floor_add_one (u / 8)]
    by_cases h2 : w < 2
    · rw [if_pos h2, abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [if_neg h2]
      by_cases h4 : w < 4
      · rw [if_pos h4, abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [if_neg h4]
        by_cases h6 : w < 6
        · rw [if_pos h6, abs_neg, abs_one]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [if_neg h6, abs_neg, abs_one]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hSqIco : ∀ u : ℝ, 0 ≤ u → u < 8 →
      sqPerimParam 1 u =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
    intro u hu0 hu8
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hfl : Int.floor (u / 8) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul, hfl, Int.cast_zero, mul_zero, sub_zero]

  have hSq8 : sqPerimParam 1 8 = (1, -1) := by
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [sqPerimParam]
    rw [if_neg h1]
    simp only [mul_one, one_mul]
    rw [show (8 : ℝ) / 8 = 1 by norm_num, Int.floor_one]
    norm_num

  have hSq0 : sqPerimParam 1 0 = (1, -1) := by
    rw [hSqIco 0 le_rfl (by norm_num)]
    norm_num

  have hSide0 : ∀ u ∈ Set.Icc (0 : ℝ) 2, sqPerimParam 1 u = (1, -1 + u) := by
    rintro u ⟨hu0, hu2⟩
    rw [hSqIco u hu0 (by linarith)]
    rcases lt_or_eq_of_le hu2 with hlt | rfl
    · rw [if_pos hlt]
    · norm_num

  have hSide1 : ∀ u ∈ Set.Icc (2 : ℝ) 4, sqPerimParam 1 u = (3 - u, 1) := by
    rintro u ⟨hu2, hu4⟩
    rw [hSqIco u (by linarith) (by linarith), if_neg (by linarith)]
    rcases lt_or_eq_of_le hu4 with hlt | rfl
    · rw [if_pos hlt]
    · norm_num

  have hSide2 : ∀ u ∈ Set.Icc (4 : ℝ) 6, sqPerimParam 1 u = (-1, 5 - u) := by
    rintro u ⟨hu4, hu6⟩
    rw [hSqIco u (by linarith) (by linarith), if_neg (by linarith), if_neg (by linarith)]
    rcases lt_or_eq_of_le hu6 with hlt | rfl
    · rw [if_pos hlt]
    · norm_num

  have hSide3 : ∀ u ∈ Set.Icc (6 : ℝ) 8, sqPerimParam 1 u = (-7 + u, -1) := by
    rintro u ⟨hu6, hu8⟩
    rcases lt_or_eq_of_le hu8 with hlt | rfl
    · rw [hSqIco u (by linarith) hlt,
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    · rw [hSq8]; norm_num

  have hCont_sq8 : ContinuousOn (fun u : ℝ => sqPerimParam 1 u) (Set.Icc (0 : ℝ) 8) := by
    have hC0 : ContinuousOn (fun u : ℝ => sqPerimParam 1 u) (Set.Icc (0 : ℝ) 2) :=
      (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn.congr hSide0
    have hC1 : ContinuousOn (fun u : ℝ => sqPerimParam 1 u) (Set.Icc (2 : ℝ) 4) :=
      ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn.congr hSide1
    have hC2 : ContinuousOn (fun u : ℝ => sqPerimParam 1 u) (Set.Icc (4 : ℝ) 6) :=
      (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn.congr hSide2
    have hC3 : ContinuousOn (fun u : ℝ => sqPerimParam 1 u) (Set.Icc (6 : ℝ) 8) :=
      ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn.congr hSide3
    have hU : Set.Icc (0 : ℝ) 8 =
        ((Set.Icc (0 : ℝ) 2 ∪ Set.Icc (2 : ℝ) 4) ∪ Set.Icc (4 : ℝ) 6) ∪ Set.Icc (6 : ℝ) 8 := by
      ext u
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨h0, h8⟩
        rcases le_total u 2 with ha | ha
        · exact Or.inl (Or.inl (Or.inl ⟨h0, ha⟩))
        · rcases le_total u 4 with hb | hb
          · exact Or.inl (Or.inl (Or.inr ⟨ha, hb⟩))
          · rcases le_total u 6 with hc | hc
            · exact Or.inl (Or.inr ⟨hb, hc⟩)
            · exact Or.inr ⟨hc, h8⟩
      · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;>
          exact ⟨by linarith, by linarith⟩
    rw [hU]
    exact ((hC0.union_of_isClosed hC1 isClosed_Icc isClosed_Icc).union_of_isClosed hC2
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed hC3
      ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc

  let Ψ : ℝ → R3 := fun u =>
    BraidClosure.mkR3 (sqPerimParam 1 u).1 (sqPerimParam 1 u).2 c₂

  have hConvIcc : ∀ {lo hi a b α : ℝ},
      a ∈ Set.Icc lo hi → b ∈ Set.Icc lo hi → α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) * a + α * b ∈ Set.Icc lo hi := by
    rintro lo hi a b α ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ⟨hα0, hα1⟩
    have h1α : 0 ≤ 1 - α := by linarith
    refine ⟨?_, ?_⟩
    · calc lo = (1 - α) * lo + α * lo := by ring
        _ ≤ (1 - α) * a + α * b :=
          add_le_add (mul_le_mul_of_nonneg_left ha0 h1α) (mul_le_mul_of_nonneg_left hb0 hα0)
    · calc (1 - α) * a + α * b
          ≤ (1 - α) * hi + α * hi :=
            add_le_add (mul_le_mul_of_nonneg_left ha1 h1α) (mul_le_mul_of_nonneg_left hb1 hα0)
        _ = hi := by ring

  have hΨ_aff : ∀ {a b α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      ((a ∈ Set.Icc (0 : ℝ) 2 ∧ b ∈ Set.Icc (0 : ℝ) 2) ∨
       (a ∈ Set.Icc (2 : ℝ) 4 ∧ b ∈ Set.Icc (2 : ℝ) 4) ∨
       (a ∈ Set.Icc (4 : ℝ) 6 ∧ b ∈ Set.Icc (4 : ℝ) 6) ∨
       (a ∈ Set.Icc (6 : ℝ) 8 ∧ b ∈ Set.Icc (6 : ℝ) 8)) →
      Ψ ((1 - α) * a + α * b) = (1 - α) • Ψ a + α • Ψ b := by
    rintro a b α hα (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have hab := hConvIcc ha hb hα
      dsimp only [Ψ]
      rw [hSide0 a ha, hSide0 b hb, hSide0 _ hab]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    · have hab := hConvIcc ha hb hα
      dsimp only [Ψ]
      rw [hSide1 a ha, hSide1 b hb, hSide1 _ hab]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    · have hab := hConvIcc ha hb hα
      dsimp only [Ψ]
      rw [hSide2 a ha, hSide2 b hb, hSide2 _ hab]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    · have hab := hConvIcc ha hb hα
      dsimp only [Ψ]
      rw [hSide3 a ha, hSide3 b hb, hSide3 _ hab]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring

  have hPerim_inv : ∀ x ∈ sreCubeCapBdry c₂,
      0 ≤ srePerimCoord x ∧ srePerimCoord x < 8 ∧ Ψ (srePerimCoord x) = x := by
    rintro x ⟨hx_cube, hx_max, hx2⟩
    rcases abs_le.mp (hx_cube 0) with ⟨hx0_lo, hx0_hi⟩
    rcases abs_le.mp (hx_cube 1) with ⟨hx1_lo, hx1_hi⟩
    dsimp only [srePerimCoord]
    by_cases hB1 : x 0 = 1 ∧ x 1 < 1
    · rw [if_pos hB1]
      refine ⟨by linarith, by linarith, ?_⟩
      dsimp only [Ψ]
      rw [hSide0 (1 + x 1) ⟨by linarith, by linarith⟩]
      ext i; fin_cases i
      · change (1 : ℝ) = x 0; exact hB1.1.symm
      · change -1 + (1 + x 1) = x 1; ring
      · change c₂ = x 2; exact hx2.symm
    · rw [if_neg hB1]
      by_cases hB2 : x 1 = 1 ∧ -1 < x 0
      · rw [if_pos hB2]
        refine ⟨by linarith, by linarith, ?_⟩
        dsimp only [Ψ]
        rw [hSide1 (3 - x 0) ⟨by linarith, by linarith⟩]
        ext i; fin_cases i
        · change 3 - (3 - x 0) = x 0; ring
        · change (1 : ℝ) = x 1; exact hB2.1.symm
        · change c₂ = x 2; exact hx2.symm
      · rw [if_neg hB2]
        by_cases hB3 : x 0 = -1 ∧ -1 < x 1
        · rw [if_pos hB3]
          refine ⟨by linarith, by linarith, ?_⟩
          dsimp only [Ψ]
          rw [hSide2 (5 - x 1) ⟨by linarith, by linarith⟩]
          ext i; fin_cases i
          · change (-1 : ℝ) = x 0; exact hB3.1.symm
          · change 5 - (5 - x 1) = x 1; ring
          · change c₂ = x 2; exact hx2.symm
        · rw [if_neg hB3]
          have hx0_lt1 : x 0 < 1 := by
            rcases lt_or_eq_of_le hx0_hi with hlt | heq
            · exact hlt
            · exfalso
              rcases lt_or_eq_of_le hx1_hi with h1lt | h1eq
              · exact hB1 ⟨heq, h1lt⟩
              · exact hB2 ⟨h1eq, by linarith⟩
          have hx1_lt1 : x 1 < 1 := by
            rcases lt_or_eq_of_le hx1_hi with hlt | heq
            · exact hlt
            · exfalso
              rcases lt_or_eq_of_le hx0_lo with h0gt | h0eq
              · exact hB2 ⟨heq, h0gt⟩
              · exact hB3 ⟨h0eq.symm, by linarith⟩
          have hx1_eq : x 1 = -1 := by
            rcases max_choice (|x 0|) (|x 1|) with hm0 | hm1
            · rw [hm0] at hx_max
              rcases eq_or_eq_neg_of_abs_eq hx_max with h0p | h0n
              · linarith
              · rcases lt_or_eq_of_le hx1_lo with h1gt | h1eq
                · exact False.elim (hB3 ⟨h0n, h1gt⟩)
                · exact h1eq.symm
            · rw [hm1] at hx_max
              rcases eq_or_eq_neg_of_abs_eq hx_max with h1p | h1n
              · linarith
              · exact h1n
          refine ⟨by linarith, by linarith, ?_⟩
          dsimp only [Ψ]
          rw [hSide3 (7 + x 0) ⟨by linarith, by linarith⟩]
          ext i; fin_cases i
          · change -7 + (7 + x 0) = x 0; ring
          · change (-1 : ℝ) = x 1; exact hx1_eq.symm
          · change c₂ = x 2; exact hx2.symm

  set m : ℕ := U_cap.length
  have hm_pos : 0 < m := by omega
  have hm_ne : m ≠ 0 := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos

  let s : ℕ → ℝ := fun k =>
    if hk : k < m then srePerimCoord (U_cap[k]'hk) else 8

  have hs_mem : ∀ (k : ℕ) (hk : k < m),
      0 ≤ s k ∧ s k < 8 ∧ Ψ (s k) = U_cap[k]'hk := by
    intro k hk
    dsimp only [s]
    rw [dif_pos hk]
    exact hPerim_inv (U_cap[k]'hk) (hMem_U _ (List.getElem_mem hk))

  have hs_m : s m = 8 := by
    dsimp only [s]
    rw [dif_neg (Nat.lt_irrefl m)]

  have hs_strict : ∀ {i j : ℕ}, i < j → j ≤ m → s i < s j := by
    intro i j hij hjm
    rcases lt_or_eq_of_le hjm with hlt | rfl
    · have hi_lt : i < m := Nat.lt_trans hij hlt
      have hp := List.pairwise_iff_getElem.mp hSort_U i j
        (by rw [List.length_map]; exact hi_lt)
        (by rw [List.length_map]; exact hlt) hij
      rw [List.getElem_map, List.getElem_map] at hp
      dsimp only [s]
      rw [dif_pos hi_lt, dif_pos hlt]
      exact hp
    · rw [hs_m]
      exact (hs_mem i hij).2.1

  have hs_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ m → s i ≤ s j := by
    intro i j hij hjm
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hs_strict hlt hjm)

  let C₀ : R3 := BraidClosure.mkR3 1 (-1) c₂
  let C₁ : R3 := BraidClosure.mkR3 1 1 c₂
  let C₂ : R3 := BraidClosure.mkR3 (-1) 1 c₂
  let C₃ : R3 := BraidClosure.mkR3 (-1) (-1) c₂

  have hC₀_mem : C₀ ∈ U_cap := hCorners_U C₀ (Or.inl rfl) (Or.inr rfl) rfl
  have hC₁_mem : C₁ ∈ U_cap := hCorners_U C₁ (Or.inl rfl) (Or.inl rfl) rfl
  have hC₂_mem : C₂ ∈ U_cap := hCorners_U C₂ (Or.inr rfl) (Or.inl rfl) rfl
  have hC₃_mem : C₃ ∈ U_cap := hCorners_U C₃ (Or.inr rfl) (Or.inr rfl) rfl

  have hC₀_coord : srePerimCoord C₀ = 0 := by
    dsimp only [srePerimCoord]
    change (if (1 : ℝ) = 1 ∧ (-1 : ℝ) < 1 then 1 + (-1 : ℝ)
      else if (-1 : ℝ) = 1 ∧ (-1 : ℝ) < 1 then 3 - 1
      else if (1 : ℝ) = -1 ∧ (-1 : ℝ) < -1 then 5 - (-1)
      else 7 + 1) = 0
    norm_num

  have hC₁_coord : srePerimCoord C₁ = 2 := by
    dsimp only [srePerimCoord]
    change (if (1 : ℝ) = 1 ∧ (1 : ℝ) < 1 then 1 + (1 : ℝ)
      else if (1 : ℝ) = 1 ∧ (-1 : ℝ) < 1 then 3 - 1
      else if (1 : ℝ) = -1 ∧ (-1 : ℝ) < 1 then 5 - 1
      else 7 + 1) = 2
    norm_num

  have hC₂_coord : srePerimCoord C₂ = 4 := by
    dsimp only [srePerimCoord]
    change (if (-1 : ℝ) = 1 ∧ (1 : ℝ) < 1 then 1 + (1 : ℝ)
      else if (1 : ℝ) = 1 ∧ (-1 : ℝ) < -1 then 3 - (-1)
      else if (-1 : ℝ) = -1 ∧ (-1 : ℝ) < 1 then 5 - 1
      else 7 + (-1)) = 4
    norm_num

  have hC₃_coord : srePerimCoord C₃ = 6 := by
    dsimp only [srePerimCoord]
    change (if (-1 : ℝ) = 1 ∧ (-1 : ℝ) < 1 then 1 + (-1 : ℝ)
      else if (-1 : ℝ) = 1 ∧ (-1 : ℝ) < -1 then 3 - (-1)
      else if (-1 : ℝ) = -1 ∧ (-1 : ℝ) < -1 then 5 - (-1)
      else 7 + (-1)) = 6
    norm_num

  have hs0_and_U0 : s 0 = 0 ∧ U_cap[0]'hm_pos = C₀ := by
    obtain ⟨i₀, hi₀, hUi₀⟩ := List.mem_iff_getElem.mp hC₀_mem
    have hsi₀ : s i₀ = 0 := by
      dsimp only [s]
      rw [dif_pos hi₀, hUi₀, hC₀_coord]
    have hi₀_zero : i₀ = 0 := by
      rcases Nat.eq_zero_or_pos i₀ with rfl | hpos
      · rfl
      · exfalso
        have hlt := hs_strict hpos (le_of_lt hi₀)
        have h0 := (hs_mem 0 hm_pos).1
        linarith
    subst hi₀_zero
    exact ⟨hsi₀, hUi₀⟩

  have hs0 : s 0 = 0 := hs0_and_U0.1
  have hΨ8 : Ψ 8 = U_cap[0]'hm_pos := by
    rw [hs0_and_U0.2]
    dsimp only [Ψ, C₀]
    rw [hSq8]

  have hΨ_succ : ∀ (k : ℕ) (hk : k < m),
      Ψ (s (k + 1)) = U_cap[(k + 1) % m]'(Nat.mod_lt _ hm_pos) := by
    intro k hk
    have hk_le : k + 1 ≤ m := by omega
    rcases lt_or_eq_of_le hk_le with hk1 | hk1
    · rw [(hs_mem (k + 1) hk1).2.2]
      exact hGetEq U_cap hk1 _ (Nat.mod_eq_of_lt hk1).symm
    · rw [hk1, hs_m, hΨ8]
      exact hGetEq U_cap hm_pos _ (Nat.mod_self m).symm

  have hNoStraddle : ∀ {b : ℝ} {C : R3}, C ∈ U_cap → srePerimCoord C = b →
      ∀ k < m, b ≤ s k ∨ s (k + 1) ≤ b := by
    intro b C hC hCb k hk
    obtain ⟨j, hj, hUj⟩ := List.mem_iff_getElem.mp hC
    have hsj : s j = b := by
      dsimp only [s]
      rw [dif_pos hj, hUj, hCb]
    rcases le_or_gt j k with hjk | hkj
    · left; rw [← hsj]; exact hs_mono hjk (le_of_lt hk)
    · right; rw [← hsj]; exact hs_mono hkj (le_of_lt hj)

  have hSegSide : ∀ k < m,
      (s k ∈ Set.Icc (0 : ℝ) 2 ∧ s (k + 1) ∈ Set.Icc (0 : ℝ) 2) ∨
      (s k ∈ Set.Icc (2 : ℝ) 4 ∧ s (k + 1) ∈ Set.Icc (2 : ℝ) 4) ∨
      (s k ∈ Set.Icc (4 : ℝ) 6 ∧ s (k + 1) ∈ Set.Icc (4 : ℝ) 6) ∨
      (s k ∈ Set.Icc (6 : ℝ) 8 ∧ s (k + 1) ∈ Set.Icc (6 : ℝ) 8) := by
    intro k hk
    have hlo : 0 ≤ s k := (hs_mem k hk).1
    have hle : s k ≤ s (k + 1) := hs_mono (Nat.le_succ k) (Nat.succ_le_of_lt hk)
    have hhi : s (k + 1) ≤ 8 := by
      rw [← hs_m]; exact hs_mono (Nat.succ_le_of_lt hk) le_rfl
    have hns2 := hNoStraddle hC₁_mem hC₁_coord k hk
    have hns4 := hNoStraddle hC₂_mem hC₂_coord k hk
    have hns6 := hNoStraddle hC₃_mem hC₃_coord k hk
    by_cases h2 : s k < 2
    · have h2' : s (k + 1) ≤ 2 := hns2.resolve_left (by linarith)
      exact Or.inl ⟨⟨hlo, by linarith⟩, ⟨by linarith, h2'⟩⟩
    · by_cases h4 : s k < 4
      · have h4' : s (k + 1) ≤ 4 := hns4.resolve_left (by linarith)
        exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h4'⟩⟩)
      · by_cases h6 : s k < 6
        · have h6' : s (k + 1) ≤ 6 := hns6.resolve_left (by linarith)
          exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h6'⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hhi⟩⟩))

  let ramp : ℕ → ℝ → ℝ := fun j t => max (0 : ℝ) (min 1 ((m : ℝ) * t - (j : ℝ)))
  let θ : ℝ → ℝ := fun t => ∑ j ∈ Finset.range m, (s (j + 1) - s j) * ramp j t

  have hCont_θ : Continuous θ := by
    refine continuous_finsetSum (Finset.range m) fun j _ => ?_
    exact continuous_const.mul (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const)))

  have hθ_piece : ∀ (k : ℕ) (hk : k < m) (α t : ℝ),
      0 ≤ α → α ≤ 1 → (m : ℝ) * t = (k : ℝ) + α →
      θ t = (1 - α) * s k + α * s (k + 1) := by
    intro k hk α t hα0 hα1 hmt
    let term : ℕ → ℝ := fun j => (s (j + 1) - s j) * ramp j t
    change ∑ j ∈ Finset.range m, term j = (1 - α) * s k + α * s (k + 1)
    rw [← Finset.sum_range_add_sum_Ico term (Nat.succ_le_of_lt hk),
      Finset.sum_range_succ term k]
    have hIco_zero : ∑ j ∈ Finset.Ico (k + 1) m, term j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hkj : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hkj_r : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
      have hramp0 : ramp j t = 0 := by
        dsimp only [ramp]
        rw [hmt, max_eq_left (min_le_of_right_le (by linarith))]
      dsimp only [term]
      rw [hramp0, mul_zero]
    have hTerm_k : term k = (s (k + 1) - s k) * α := by
      dsimp only [term, ramp]
      rw [hmt, add_sub_cancel_left, min_eq_right hα1, max_eq_right hα0]
    have hRange_k : ∑ j ∈ Finset.range k, term j = s k := by
      have hcongr : ∑ j ∈ Finset.range k, term j = ∑ j ∈ Finset.range k, (s (j + 1) - s j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hjk_r : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
        have hramp1 : ramp j t = 1 := by
          dsimp only [ramp]
          rw [hmt, min_eq_left (by linarith), max_eq_right zero_le_one]
        dsimp only [term]
        rw [hramp1, mul_one]
      rw [hcongr, Finset.sum_range_sub s k, hs0, sub_zero]
    rw [hRange_k, hTerm_k, hIco_zero, add_zero]
    ring

  have hθ0 : θ 0 = 0 := by
    rw [hθ_piece 0 hm_pos 0 0 le_rfl zero_le_one (by simp), hs0]
    ring

  have hθ1 : θ 1 = 8 := by
    have hm1_lt : m - 1 < m := by omega
    have hm1_eq : (m : ℝ) * 1 = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [hθ_piece (m - 1) hm1_lt 1 1 zero_le_one le_rfl hm1_eq,
      show m - 1 + 1 = m by omega, hs_m]
    ring

  let Q_fwd : List R3 := U_cap.map E_Δ

  have hθ_and_loop : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      θ t ∈ Set.Icc (0 : ℝ) 8 ∧ compPolyLoop Q_fwd t = E_Δ (Ψ (θ t)) := by
    rintro t ⟨ht0, ht1⟩
    have hQlen : Q_fwd.length = m := List.length_map _
    have hQne : Q_fwd.length ≠ 0 := by omega
    rcases lt_or_eq_of_le ht1 with ht_lt1 | rfl
    · set s_val : ℝ := (m : ℝ) * t
      have hs0_val : 0 ≤ s_val := mul_nonneg (le_of_lt hm_rpos) ht0
      have hsm_val : s_val < (m : ℝ) := by
        dsimp only [s_val]; nlinarith
      set k : ℕ := (Int.floor s_val).toNat
      have hfl0 : 0 ≤ Int.floor s_val := Int.floor_nonneg.mpr hs0_val
      have hk : k < m := (Int.toNat_lt hfl0).mpr (Int.floor_lt.mpr hsm_val)
      have hk_real : (k : ℝ) = (Int.floor s_val : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl0
      set α : ℝ := s_val - (k : ℝ)
      have hα0 : 0 ≤ α := by dsimp only [α]; rw [hk_real]; linarith [Int.floor_le s_val]
      have hα1 : α < 1 := by dsimp only [α]; rw [hk_real]; linarith [Int.lt_floor_add_one s_val]
      have hθ_eq : θ t = (1 - α) * s k + α * s (k + 1) :=
        hθ_piece k hk α t hα0 (le_of_lt hα1) (by dsimp only [α, s_val]; ring)
      have hsk_icc : s k ∈ Set.Icc (0 : ℝ) 8 :=
        ⟨(hs_mem k hk).1, le_of_lt (hs_mem k hk).2.1⟩
      have hsk1_icc : s (k + 1) ∈ Set.Icc (0 : ℝ) 8 := by
        refine ⟨le_trans (hs_mem k hk).1 (hs_mono (Nat.le_succ k) (Nat.succ_le_of_lt hk)), ?_⟩
        rw [← hs_m]
        exact hs_mono (Nat.succ_le_of_lt hk) le_rfl
      have hθ_in : θ t ∈ Set.Icc (0 : ℝ) 8 := by
        rw [hθ_eq]
        exact hConvIcc hsk_icc hsk1_icc ⟨hα0, le_of_lt hα1⟩
      refine ⟨hθ_in, ?_⟩
      let u₀ : R3 := U_cap[k]'hk
      let u₁ : R3 := U_cap[(k + 1) % m]'(Nat.mod_lt _ hm_pos)
      have hΨ_theta : Ψ (θ t) = AffineMap.lineMap u₀ u₁ α := by
        rw [hθ_eq, hΨ_aff ⟨hα0, le_of_lt hα1⟩ (hSegSide k hk),
          (hs_mem k hk).2.2, hΨ_succ k hk, AffineMap.lineMap_apply_module]
      have hmem_seg : AffineMap.lineMap u₀ u₁ α ∈ segment ℝ u₀ u₁ := by
        rw [segment_eq_image_lineMap]
        exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
      obtain ⟨A, hA⟩ := hAff_seg ⟨k, hk⟩
      have hfl_t : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by norm_num; exact ht0, by norm_num; exact ht_lt1⟩
      have hQ_rne : (Q_fwd.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQne
      have hcomp_eq : compPolyLoop Q_fwd t = (1 - α) • E_Δ u₀ + α • E_Δ u₁ := by
        dsimp only [compPolyLoop, plCurve]
        simp only [hQne, ↓reduceDIte]
        have hdiv : ((Q_fwd.length : ℝ) * t) / (Q_fwd.length : ℝ) = t :=
          mul_div_cancel_left₀ t hQ_rne
        have hs_eq : (Q_fwd.length : ℝ) * t -
            (Q_fwd.length : ℝ) * (Int.floor (((Q_fwd.length : ℝ) * t) / (Q_fwd.length : ℝ)) : ℝ) =
              s_val := by
          rw [hdiv, hfl_t, Int.cast_zero, mul_zero, sub_zero, hQlen]
        simp only [hs_eq]
        have hQ0_eq : Q_fwd[k % Q_fwd.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQne)) = E_Δ u₀ := by
          have hkQ : k < Q_fwd.length := by omega
          rw [hGetEq Q_fwd _ hkQ (by rw [hQlen]; exact Nat.mod_eq_of_lt hk), List.getElem_map]
        have hQ1_eq : Q_fwd[(k + 1) % Q_fwd.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQne)) = E_Δ u₁ := by
          have hk1Q : (k + 1) % m < Q_fwd.length := by rw [hQlen]; exact Nat.mod_lt _ hm_pos
          rw [hGetEq Q_fwd _ hk1Q (by rw [hQlen]), List.getElem_map]
        rw [hQ0_eq, hQ1_eq]
      calc compPolyLoop Q_fwd t
          = (1 - α) • E_Δ u₀ + α • E_Δ u₁ := hcomp_eq
        _ = (1 - α) • A u₀ + α • A u₁ := by
            rw [hA (left_mem_segment ℝ u₀ u₁), hA (right_mem_segment ℝ u₀ u₁)]
        _ = AffineMap.lineMap (A u₀) (A u₁) α :=
            (AffineMap.lineMap_apply_module (A u₀) (A u₁) α).symm
        _ = A (AffineMap.lineMap u₀ u₁ α) :=
            (AffineMap.apply_lineMap A u₀ u₁ α).symm
        _ = E_Δ (AffineMap.lineMap u₀ u₁ α) := (hA hmem_seg).symm
        _ = E_Δ (Ψ (θ t)) := by rw [hΨ_theta]
    · have hQ_rne : (Q_fwd.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQne
      refine ⟨by rw [hθ1]; exact ⟨by norm_num, le_rfl⟩, ?_⟩
      dsimp only [compPolyLoop, plCurve]
      simp only [hQne, ↓reduceDIte, mul_one, div_self hQ_rne, Int.floor_one,
        Int.cast_one, sub_self, Int.floor_zero, Int.toNat_zero, Nat.zero_mod,
        Nat.cast_zero, sub_zero, zero_smul, add_zero, one_smul]
      rw [hθ1, hΨ8, List.getElem_map]

  have hRevRefl : ∀ γ : ℝ → R3,
      IsNullhomotopicLoopIn X_S (fun t => γ (1 - t)) → IsNullhomotopicLoopIn X_S γ := by
    rintro γ ⟨H, hContH, hMapsH, hEndH, hPerH⟩
    have hγ10 : γ 1 = γ 0 := by
      have h00 : H (0, 0) = γ (1 - 0) := (hEndH 0 ⟨le_rfl, zero_le_one⟩).1
      have h01 : H (0, 1) = γ (1 - 1) := (hEndH 1 ⟨zero_le_one, le_rfl⟩).1
      have hper0 : H (0, 0) = H (0, 1) := hPerH 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero] at h00
      rw [sub_self] at h01
      exact h00.symm.trans (hper0.trans h01)
    let flip₂ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 1 - p.2)
    have hCont_flip : Continuous flip₂ :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    refine ⟨H ∘ flip₂,
      hContH.comp hCont_flip.continuousOn (fun p hp =>
        ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩),
      fun r hr t ht => hMapsH r hr (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun t ht => ?_,
      fun r hr => ?_⟩
    · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp only [Function.comp_apply, flip₂]
      rw [(hEndH (1 - t) ht').1, (hEndH (1 - t) ht').2]
      dsimp only
      rw [sub_sub_cancel, sub_zero, hγ10]
      exact ⟨rfl, rfl⟩
    · simp only [Function.comp_apply, flip₂, sub_zero, sub_self]
      exact (hPerH r hr).symm

  intro hNull_mid
  have hNull_Q : IsNullhomotopicLoopIn X_S (compPolyLoop Q_cap) := by
    rwa [show compPolyLoop (sreMidDoubledCycle Q_cap) = compPolyLoop Q_cap from
      funext (hMidLoopId Q_cap)] at hNull_mid

  have hNull_fwd : IsNullhomotopicLoopIn X_S (compPolyLoop Q_fwd) := by
    rcases hQ_cases with hEq | hEq
    · rwa [hEq] at hNull_Q
    · rw [hEq, show compPolyLoop (sreRevCycle Q_fwd) = (fun t => compPolyLoop Q_fwd (1 - t)) from
        funext (hRevLoopId Q_fwd)] at hNull_Q
      exact hRevRefl (compPolyLoop Q_fwd) hNull_Q

  obtain ⟨H₀, hCont₀, hMaps₀, hEnd₀, hPer₀⟩ := hNull_fwd

  have hc₂_abs : |c₂| = 1 := by
    rcases hc₂ with rfl | rfl <;> norm_num

  let mkRimPt : (ℝ × ℝ) × ℝ → R3 := fun q => BraidClosure.mkR3 q.1.1 q.1.2 q.2
  have hCont_mkRimPt : Continuous mkRimPt := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkRimPt, BraidClosure.mkR3]
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd

  have hRimPt_mem : ∀ (u z : ℝ), |z| ≤ 1 →
      mkRimPt (sqPerimParam 1 u, z) ∈ sreCubeRimSet := by
    intro u z hz
    have hm := hSqMax u
    let pt : R3 := mkRimPt (sqPerimParam 1 u, z)
    have h0 : pt 0 = (sqPerimParam 1 u).1 := rfl
    have h1 : pt 1 = (sqPerimParam 1 u).2 := rfl
    have h2 : pt 2 = z := rfl
    refine ⟨fun i => ?_, by rw [h0, h1]; exact hm⟩
    fin_cases i
    · change |pt 0| ≤ 1; rw [h0]; exact le_trans (le_max_left _ _) (le_of_eq hm)
    · change |pt 1| ≤ 1; rw [h1]; exact le_trans (le_max_right _ _) (le_of_eq hm)
    · change |pt 2| ≤ 1; rw [h2]; exact hz

  let u_fn : ℝ × ℝ → ℝ := fun p => (1 - p.1) * θ p.2 + p.1 * (8 * p.2)
  have hCont_ufn : Continuous u_fn :=
    ((continuous_const.sub continuous_fst).mul (hCont_θ.comp continuous_snd)).add
      (continuous_fst.mul (continuous_const.mul continuous_snd))

  let Φ_rim : ℝ × ℝ → R3 := fun p => mkRimPt (sqPerimParam 1 (u_fn p), (1 - p.1) * c₂)
  let G : ℝ × ℝ → R3 := fun p => E_Δ (Φ_rim p)

  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

  have hUfn_Icc : ∀ p ∈ Q_sq, u_fn p ∈ Set.Icc (0 : ℝ) 8 := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    have hθt := (hθ_and_loop t ht).1
    have h8t : 8 * t ∈ Set.Icc (0 : ℝ) 8 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hConvIcc hθt h8t hr

  have hΦ_mem : ∀ p ∈ Q_sq, Φ_rim p ∈ sreCubeRimSet := by
    rintro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, _⟩
    refine hRimPt_mem (u_fn (r, t)) ((1 - r) * c₂) ?_
    rw [abs_mul, hc₂_abs, mul_one, abs_of_nonneg (by linarith)]
    linarith

  have hCont_Φ : ContinuousOn Φ_rim Q_sq := by
    have hPairCont : ContinuousOn
        (fun p : ℝ × ℝ => (sqPerimParam 1 (u_fn p), (1 - p.1) * c₂)) Q_sq :=
      (hCont_sq8.comp hCont_ufn.continuousOn hUfn_Icc).prodMk
        (((continuous_const.sub continuous_fst).mul continuous_const).continuousOn)
    exact hCont_mkRimPt.comp_continuousOn hPairCont

  have hCont_G : ContinuousOn G Q_sq :=
    hCont_E.comp hCont_Φ (fun p hp => (hΦ_mem p hp).1)

  have hG_sub : ∀ p ∈ Q_sq, G p ∈ X_S :=
    fun p hp => hRim_sub ⟨Φ_rim p, hΦ_mem p hp, rfl⟩

  have hG_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, G (0, t) = compPolyLoop Q_fwd t := by
    intro t ht
    rw [(hθ_and_loop t ht).2]
    dsimp only [G, Φ_rim, mkRimPt, u_fn, Ψ]
    have h1 : (1 - (0 : ℝ)) * θ t + 0 * (8 * t) = θ t := by ring
    have h2 : (1 - (0 : ℝ)) * c₂ = c₂ := by ring
    rw [h1, h2]

  have hG_1 : ∀ t : ℝ, G (1, t) = cubeRimLoop E_Δ t := by
    intro t
    dsimp only [G, Φ_rim, mkRimPt, u_fn, cubeRimLoop]
    have h1 : (1 - (1 : ℝ)) * θ t + 1 * (8 * t) = 8 * t := by ring
    have h2 : (1 - (1 : ℝ)) * c₂ = 0 := by ring
    rw [h1, h2]

  have hG_per : ∀ r : ℝ, G (r, 0) = G (r, 1) := by
    intro r
    dsimp only [G, Φ_rim, mkRimPt, u_fn]
    have hu0 : (1 - r) * θ 0 + r * (8 * 0) = 0 := by rw [hθ0]; ring
    have hu1 : (1 - r) * θ 1 + r * (8 * 1) = 8 := by rw [hθ1]; ring
    rw [hu0, hu1, hSq0, hSq8]

  have hQfwd_0 : compPolyLoop Q_fwd 0 = E_Δ (BraidClosure.mkR3 1 (-1) c₂) := by
    rw [(hθ_and_loop 0 ⟨le_rfl, zero_le_one⟩).2, hθ0]
    dsimp only [Ψ]
    rw [hSq0]

  let H₁ : ℝ × ℝ → R3 := fun p => G (1 - 3 * p.1, p.2)
  let H₂ : ℝ × ℝ → R3 := fun p => H₀ (3 * p.1 - 1, p.2)
  let H₃ : ℝ × ℝ → R3 := fun p => E_Δ (BraidClosure.mkR3 1 (-1) ((3 - 3 * p.1) * c₂))
  let H_rim : ℝ × ℝ → R3 := fun p =>
    if p.1 ≤ 1 / 3 then H₁ p
    else if p.1 ≤ 2 / 3 then H₂ p
    else H₃ p

  let S₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) 1
  let S₂ : Set (ℝ × ℝ) := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Icc (0 : ℝ) 1
  let S₃ : Set (ℝ × ℝ) := Set.Icc (2 / 3 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

  have hEqOn₁ : Set.EqOn H_rim H₁ S₁ := by
    rintro ⟨r, t⟩ ⟨⟨_, hr1⟩, _⟩
    dsimp only [H_rim]
    rw [if_pos hr1]

  have hEqOn₂ : Set.EqOn H_rim H₂ S₂ := by
    rintro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, ht⟩
    dsimp only [H_rim]
    rcases eq_or_lt_of_le hr0 with rfl | hgt
    · rw [if_pos le_rfl]
      dsimp only [H₁, H₂]
      rw [show (1 : ℝ) - 3 * (1 / 3) = 0 by ring,
        show (3 : ℝ) * (1 / 3) - 1 = 0 by ring,
        hG_0 t ht, (hEnd₀ t ht).1]
    · rw [if_neg (not_le.mpr hgt), if_pos hr1]

  have hEqOn₃ : Set.EqOn H_rim H₃ S₃ := by
    rintro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, ht⟩
    dsimp only [H_rim]
    have hnot1 : ¬ (r ≤ 1 / 3) := by linarith
    rw [if_neg hnot1]
    rcases eq_or_lt_of_le hr0 with rfl | hgt
    · rw [if_pos le_rfl]
      dsimp only [H₂, H₃]
      rw [show (3 : ℝ) * (2 / 3) - 1 = 1 by ring,
        show ((3 : ℝ) - 3 * (2 / 3)) * c₂ = c₂ by ring,
        (hEnd₀ t ht).2, hQfwd_0]
    · rw [if_neg (not_le.mpr hgt)]

  have hCont_S₁ : ContinuousOn H_rim S₁ := by
    have hMap₁ : Continuous (fun p : ℝ × ℝ => (1 - 3 * p.1, p.2)) :=
      (continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd
    refine (hCont_G.comp hMap₁.continuousOn ?_).congr hEqOn₁
    rintro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, ht⟩
    dsimp only at hr0 hr1 ht ⊢
    exact ⟨⟨by linarith, by linarith⟩, ht⟩

  have hCont_S₂ : ContinuousOn H_rim S₂ := by
    have hMap₂ : Continuous (fun p : ℝ × ℝ => (3 * p.1 - 1, p.2)) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
    refine (hCont₀.comp hMap₂.continuousOn ?_).congr hEqOn₂
    rintro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, ht⟩
    dsimp only at hr0 hr1 ht ⊢
    exact ⟨⟨by linarith, by linarith⟩, ht⟩

  have hH₃_dom_rim : ∀ p ∈ S₃,
      BraidClosure.mkR3 1 (-1) ((3 - 3 * p.1) * c₂) ∈ sreCubeRimSet := by
    rintro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, _⟩
    have hz : |(3 - 3 * r) * c₂| ≤ 1 := by
      rw [abs_mul, hc₂_abs, mul_one, abs_of_nonneg (by linarith)]
      linarith
    have hpt := hRimPt_mem 0 ((3 - 3 * r) * c₂) hz
    dsimp only [mkRimPt] at hpt
    rwa [hSq0] at hpt

  have hCont_S₃ : ContinuousOn H_rim S₃ := by
    have hCont_seg3 : Continuous (fun p : ℝ × ℝ =>
        BraidClosure.mkR3 1 (-1) ((3 - 3 * p.1) * c₂)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_const.sub (continuous_const.mul continuous_fst)).mul continuous_const
    exact (hCont_E.comp hCont_seg3.continuousOn
      (fun p hp => (hH₃_dom_rim p hp).1)).congr hEqOn₃

  have hQ_union : Q_sq = (S₁ ∪ S₂) ∪ S₃ := by
    ext ⟨r, t⟩
    simp only [Q_sq, S₁, S₂, S₃, Set.mem_prod, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨⟨hr0, hr1⟩, ht⟩
      rcases le_total r (1 / 3) with ha | ha
      · exact Or.inl (Or.inl ⟨⟨hr0, ha⟩, ht⟩)
      · rcases le_total r (2 / 3) with hb | hb
        · exact Or.inl (Or.inr ⟨⟨ha, hb⟩, ht⟩)
        · exact Or.inr ⟨⟨hb, hr1⟩, ht⟩
    · rintro ((⟨⟨h0, h1⟩, ht⟩ | ⟨⟨h0, h1⟩, ht⟩) | ⟨⟨h0, h1⟩, ht⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, ht⟩

  have hClosed_S₁ : IsClosed S₁ := isClosed_Icc.prod isClosed_Icc
  have hClosed_S₂ : IsClosed S₂ := isClosed_Icc.prod isClosed_Icc
  have hClosed_S₃ : IsClosed S₃ := isClosed_Icc.prod isClosed_Icc

  have hCont_Hrim : ContinuousOn H_rim Q_sq := by
    rw [hQ_union]
    exact (hCont_S₁.union_of_isClosed hCont_S₂ hClosed_S₁ hClosed_S₂).union_of_isClosed
      hCont_S₃ (hClosed_S₁.union hClosed_S₂) hClosed_S₃

  refine hEss_rim ⟨H_rim, hCont_Hrim, ?_, ?_, ?_⟩
  · intro r hr t ht
    have hp : (r, t) ∈ Q_sq := ⟨hr, ht⟩
    rw [hQ_union] at hp
    rcases hp with (hp1 | hp2) | hp3
    · rw [hEqOn₁ hp1]
      exact hG_sub (1 - 3 * r, t) ⟨⟨by linarith [hp1.1.2], by linarith [hp1.1.1]⟩, ht⟩
    · rw [hEqOn₂ hp2]
      exact hMaps₀ (3 * r - 1) ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩ t ht
    · rw [hEqOn₃ hp3]
      exact hRim_sub ⟨_, hH₃_dom_rim (r, t) hp3, rfl⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · have h0 : ((0 : ℝ), t) ∈ S₁ := ⟨⟨le_rfl, by norm_num⟩, ht⟩
      rw [hEqOn₁ h0]
      dsimp only [H₁]
      rw [show (1 : ℝ) - 3 * 0 = 1 by ring, hG_1 t]
    · have h1 : ((1 : ℝ), t) ∈ S₃ := ⟨⟨by norm_num, le_rfl⟩, ht⟩
      rw [hEqOn₃ h1]
      dsimp only [H₃, cubeRimLoop]
      rw [show ((3 : ℝ) - 3 * 1) * c₂ = 0 by ring, mul_zero, hSq0]
  · intro r hr
    dsimp only [H_rim]
    by_cases h13 : r ≤ 1 / 3
    · simp only [h13, ↓reduceIte, H₁]
      exact hG_per (1 - 3 * r)
    · simp only [h13, ↓reduceIte]
      by_cases h23 : r ≤ 2 / 3
      · simp only [h23, ↓reduceIte, H₂]
        exact hPer₀ (3 * r - 1) ⟨by linarith, by linarith⟩
      · simp only [h23, ↓reduceIte, H₃]

