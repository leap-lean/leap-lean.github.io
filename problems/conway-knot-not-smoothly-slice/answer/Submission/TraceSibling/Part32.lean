import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part30
import Submission.TraceSibling.Part31

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem stage_b_horizontal_sheet_straightening_family (B_vt G_rot : Knot) (L₁ L₂ : List R3) (gx gy ε_s r_G r_B : ℝ)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hBox_avoid : ∀ x ∈ eqRibbonThickBox gx gy,
      0 < inner ℝ (x - q4096ToR3 (-2470, -896, 0)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0) →
      x ∉ rbgTorus3 ∪ Set.range B_vt.curve)
    (hrG_pos : 0 < r_G) (hrB_pos : 0 < r_B)
    (hL1 : (1 / 4 : ℝ) ≤
      inner ℝ (q4096ToR3 (-2470, -896, 0) - BraidClosure.mkR3 gx gy 0)
        (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0))
    (hrB_le : r_B ≤ 5 / 4096) :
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
    G_rot.curve = smoothCornerRound V_rot ε₀ →
    IsSmoothKnotFamily (fun _ θ => smoothCornerRound W₀ ε₀ θ) →
    Disjoint (Set.range (smoothCornerRound W₀ ε₀)) (rbgTorus3 ∪ Set.range B_vt.curve) →
    ContDiff ℝ (⊤ : ℕ∞) (eqRibbonBetaBox gx gy ε_s r_G r_B) →
    Convex ℝ (eqRibbonThickBox gx gy) →
    ContDiff ℝ (⊤ : ℕ∞) (eqRibbonX1 gx gy r_G r_B) →
    (∀ v : ℝ, min (8 * r_G) r_B ≤ deriv (eqRibbonX1 gx gy r_G r_B) v) →
    (∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v : ℝ,
      (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0))) 2 = -(ε_s / 112) * u ∧
      inner ℝ (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) - M_G0) (-n_B0) =
        eqRibbonX1 gx gy r_G r_B v) →
    (∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
      eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) ∈ eqRibbonThickBox gx gy ∧
      r_B / 4 ≤ inner ℝ (eqRibbonBetaBox gx gy ε_s r_G r_B (u, (v, 0)) - M_B0) n_B0) →
    ContDiff ℝ (⊤ : ℕ∞) uturn78U →
    ContDiff ℝ (⊤ : ℕ∞) uturn78V →
    (∀ s ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
      uturn78U s ∈ Set.Icc (-3 / 2 : ℝ) (-7 / 8) ∧
      uturn78V s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
    (∀ s ∈ Set.Ioo (1 - ε₀) (2 + ε₀),
      |uturn78U s| ∈ Set.Icc (7 / 8 : ℝ) (7 / 8 + (63 / 8) * ε₀) ∧
      uturn78V s ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) →
    (∀ s : ℝ,
      (s ≤ 1 → (63 / 16 : ℝ) ≤ deriv uturn78U s) ∧
      (2 ≤ s → deriv uturn78U s ≤ -(63 / 16 : ℝ)) ∧
      (s ∈ Set.Icc (1 : ℝ) 2 → (3 / 4 : ℝ) ≤ deriv uturn78V s)) →
    Function.Injective (fun s : ℝ => (uturn78U s, uturn78V s)) →
    35 ≤ N →
    i₂ + 3 ≤ N →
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
      r_B / 4 ≤ inner ℝ (A₂ - M_B0) n_B0) →
    (∀ s₀ ∈ Set.Ico (0 : ℝ) (N : ℝ),
      s₀ ∉ Set.Ioo ((i₁ : ℝ) - 5 / 63) ((i₁ : ℝ) + 1 + 5 / 63) →
      s₀ ∉ Set.Ioo ((i₂ : ℝ) - 5 / 63) ((i₂ : ℝ) + 1 + 5 / 63) →
      let y := smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))
      y ∉ eqRibbonThickBox gx gy ∨ (9 / 1024 : ℝ) < |y 2|) →
    ((fun s₀ : ℝ => smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))) ''
        Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) - 5 / 63) =
      (fun φ : ℝ => smoothCornerRound (miterOffsetVerts (r_B / 4)) ε₀ (ε_s * φ)) ''
        Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) →
    ((fun s₀ : ℝ => smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))) ''
        Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) =
      smoothCornerRound V_rot ε₀ '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) →
    ∃ Γ_B : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ_B ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (Γ_B t)) (rbgTorus3 ∪ Set.range B_vt.curve)) ∧
      Set.range (Γ_B 0) =
        (G_rot.curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) ∪
        ((fun s => eqRibbonBetaBox gx gy ε_s r_G r_B (uturn78U s, (uturn78V s, 0))) ''
          Set.Icc (58 / 63 : ℝ) (131 / 63)) ∪
        ((fun φ => smoothCornerRound (miterOffsetVerts (r_B / 4)) ε₀ (ε_s * φ)) ''
          Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) ∪
        ((fun s => eqRibbonBetaBox gx gy ε_s r_G r_B (-uturn78U s, (-uturn78V s, 0))) ''
          Set.Icc (58 / 63 : ℝ) (131 / 63)) ∧
      Set.range (Γ_B 1) = Set.range (smoothCornerRound W₀ ε₀) :=
by
  have hCore : ∀
      (ε₀ δ₁ δ₂ L₁_coord : ℝ)
      (N i₁ i₂ : ℕ)
      (M_G0 M_B0 n_B0 : R3)
      (W_curve G_curve M_curve : ℝ → R3)
      (Beta : ℝ × (ℝ × ℝ) → R3)
      (X₁ U78 V78 σ_step : ℝ → ℝ)
      (ThickBox Avoid : Set R3)
      (_hEps0_val : ε₀ = 1 / 65536)
      (_hL1 : (1 / 4 : ℝ) ≤ L₁_coord)
      (_hi1_ge2 : 2 ≤ i₁)
      (_hi2_eq_i1 : i₂ = i₁ + 29)
      (_hN_ge : 35 ≤ N)
      (_hi2_le : i₂ + 3 ≤ N)
      (_hBox_avoid : ∀ x ∈ ThickBox, 0 < inner ℝ (x - M_B0) n_B0 → x ∉ Avoid)
      (_hFam_W0 : IsSmoothKnotFamily (fun _ θ => W_curve θ))
      (_hDisj_W0 : Disjoint (Set.range W_curve) Avoid)
      (_hSmoothSymm : ContDiff ℝ (⊤ : ℕ∞) σ_step)
      (_hSymm0 : σ_step 0 = 0)
      (_hSymm1 : σ_step 1 = 1)
      (_hSymm_bounds : ∀ t : ℝ, 0 ≤ σ_step t ∧ σ_step t ≤ 1)
      (_hBeta_smooth : ContDiff ℝ (⊤ : ℕ∞) Beta)
      (_hBox_conv : Convex ℝ ThickBox)
      (_hX1_smooth : ContDiff ℝ (⊤ : ℕ∞) X₁)
      (_hX1_deriv : ∀ v : ℝ, min (8 * r_G) r_B ≤ deriv X₁ v)
      (_hBeta_proj : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v : ℝ,
        (Beta (u, (v, 0))) 2 = -(ε_s / 112) * u ∧
        inner ℝ (Beta (u, (v, 0)) - M_G0) (-n_B0) = X₁ v)
      (_hBeta_box : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ∀ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
        Beta (u, (v, 0)) ∈ ThickBox ∧
        r_B / 4 ≤ inner ℝ (Beta (u, (v, 0)) - M_B0) n_B0)
      (_hU78_smooth : ContDiff ℝ (⊤ : ℕ∞) U78)
      (_hV78_smooth : ContDiff ℝ (⊤ : ℕ∞) V78)
      (_hUV78_Icc : ∀ s ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
        U78 s ∈ Set.Icc (-3 / 2 : ℝ) (-7 / 8) ∧
        V78 s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4))
      (_hUV78_core : ∀ s ∈ Set.Ioo (1 - ε₀) (2 + ε₀),
        |U78 s| ∈ Set.Icc (7 / 8 : ℝ) (7 / 8 + (63 / 8) * ε₀) ∧
        V78 s ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4))
      (_hUV78_deriv : ∀ s : ℝ,
        (s ≤ 1 → (63 / 16 : ℝ) ≤ deriv U78 s) ∧
        (2 ≤ s → deriv U78 s ≤ -(63 / 16 : ℝ)) ∧
        (s ∈ Set.Icc (1 : ℝ) 2 → (3 / 4 : ℝ) ≤ deriv V78 s))
      (_hUV78_inj : Function.Injective (fun s : ℝ => (U78 s, V78 s)))
      (_hUturn_W0 : ∀ s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63),
        let A₁ := W_curve ((((i₁ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ))
        let A₂ := W_curve ((((i₂ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ))
        ((s_loc ≤ 1 - ε₀ ∨ 2 + ε₀ ≤ s_loc) →
          A₁ = Beta (U78 s_loc, (V78 s_loc, 0)) ∧
          A₂ = Beta (-U78 s_loc, (-V78 s_loc, 0))) ∧
        A₁ 2 = -(ε_s / 112) * U78 s_loc ∧
        A₂ 2 = -(ε_s / 112) * (-U78 s_loc) ∧
        inner ℝ (A₁ - M_G0) (-n_B0) = (2 / 3) * (L₁_coord - r_B / 4) * (V78 s_loc + 3 / 4) ∧
        inner ℝ (A₂ - M_G0) (-n_B0) = (2 / 3) * (L₁_coord - r_B / 4) * (-V78 s_loc + 3 / 4) ∧
        A₁ ∈ ThickBox ∧
        A₂ ∈ ThickBox ∧
        r_B / 4 ≤ inner ℝ (A₁ - M_B0) n_B0 ∧
        r_B / 4 ≤ inner ℝ (A₂ - M_B0) n_B0)
      (_hEscape_W0 : ∀ s₀ ∈ Set.Ico (0 : ℝ) (N : ℝ),
        s₀ ∉ Set.Ioo ((i₁ : ℝ) - 5 / 63) ((i₁ : ℝ) + 1 + 5 / 63) →
        s₀ ∉ Set.Ioo ((i₂ : ℝ) - 5 / 63) ((i₂ : ℝ) + 1 + 5 / 63) →
        let y := W_curve (s₀ * (2 * Real.pi) / (N : ℝ))
        y ∉ ThickBox ∨ (9 / 1024 : ℝ) < |y 2|)
      (_hExt_B :
        ((fun s₀ : ℝ => W_curve (s₀ * (2 * Real.pi) / (N : ℝ))) ''
            Set.Icc ((i₁ : ℝ) + 1 + 5 / 63) ((i₂ : ℝ) - 5 / 63) =
          M_curve '' Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)))
      (_hExt_G :
        ((fun s₀ : ℝ => W_curve (s₀ * (2 * Real.pi) / (N : ℝ))) ''
            Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) =
          G_curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁))),
      ∃ Γ_B : ℝ → ℝ → R3,
        IsSmoothKnotFamily Γ_B ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_B t)) Avoid) ∧
        Set.range (Γ_B 0) =
          (G_curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) ∪
          ((fun s => Beta (U78 s, (V78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63)) ∪
          (M_curve '' Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) ∪
          ((fun s => Beta (-U78 s, (-V78 s, 0))) '' Set.Icc (58 / 63 : ℝ) (131 / 63)) ∧
        Set.range (Γ_B 1) = Set.range W_curve := by
    clear hBox_avoid hL1 L₁ L₂ B_vt G_rot gx gy
    intro ε₀ δ₁ δ₂ L₁_coord N i₁ i₂ M_G0 M_B0 n_B0 W_curve G_curve M_curve Beta X₁ U78 V78 σ_step ThickBox Avoid
    intro hEps0_val hL1 hi1_ge2 hi2_eq_i1 hN_ge hi2_le hBox_avoid
    intro hFam_W0 hDisj_W0 hSmoothSymm hSymm0 hSymm1 hSymm_bounds
    intro hBeta_smooth hBox_conv hX1_smooth hX1_deriv hBeta_proj hBeta_box
    intro hU78_smooth hV78_smooth hUV78_Icc hUV78_core hUV78_deriv hUV78_inj
    intro hUturn_W0 hEscape_W0 hExt_B hExt_G
    classical
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W_curve :=
      hFam_W0.1.comp ((show ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ)) from contDiff_const).prodMk contDiff_id)
    have hW_per : Function.Periodic W_curve (2 * Real.pi) := hFam_W0.2.1 0 h0_mem
    have hW_inj : Set.InjOn W_curve (Set.Ico 0 (2 * Real.pi)) := hFam_W0.2.2.1 0 h0_mem
    have hW_imm : ∀ θ : ℝ, deriv W_curve θ ≠ 0 := hFam_W0.2.2.2 0 h0_mem
    have hi1_ge1 : 1 ≤ i₁ := by omega
    have hi2_ge1 : 1 ≤ i₂ := by omega
    have hi1_sub : ((i₁ - 1 : ℕ) : ℝ) = (i₁ : ℝ) - 1 := by
      rw [Nat.cast_sub hi1_ge1, Nat.cast_one]
    have hi2_sub : ((i₂ - 1 : ℕ) : ℝ) = (i₂ : ℝ) - 1 := by
      rw [Nat.cast_sub hi2_ge1, Nat.cast_one]
    have hi1_real : (2 : ℝ) ≤ (i₁ : ℝ) := by exact_mod_cast hi1_ge2
    have hi2_real : (i₂ : ℝ) = (i₁ : ℝ) + 29 := by exact_mod_cast hi2_eq_i1
    have hi2_le_real : (i₂ : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hi2_le
    have hN_ge_real : (35 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
    have hEps0_pos : (0 : ℝ) < ε₀ := by rw [hEps0_val]; norm_num
    have hEps0_lt : ε₀ < 5 / 63 := by rw [hEps0_val]; norm_num
    have hEps_ne : ε_s ≠ 0 := by rcases hEps with h | h <;> linarith
    have hEps_abs : |ε_s| = 1 := by rcases hEps with rfl | rfl <;> norm_num

    let B₁ : ℝ → R3 := fun s => Beta (U78 s, (V78 s, 0))
    let B₂ : ℝ → R3 := fun s => Beta (-U78 s, (-V78 s, 0))
    have hB1_smooth : ContDiff ℝ (⊤ : ℕ∞) B₁ :=
      hBeta_smooth.comp (hU78_smooth.prodMk (hV78_smooth.prodMk contDiff_const))
    have hB2_smooth : ContDiff ℝ (⊤ : ℕ∞) B₂ :=
      hBeta_smooth.comp (hU78_smooth.neg.prodMk (hV78_smooth.neg.prodMk contDiff_const))
    let s_fn : ℝ → ℝ := fun θ => (N : ℝ) * θ / (2 * Real.pi)
    let s₀_fn : ℝ → ℝ := fun θ =>
      (N : ℝ) * (θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)) / (2 * Real.pi)
    have hs0_eq_sub : ∀ θ : ℝ,
        s₀_fn θ = s_fn θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (N : ℝ) := by
      intro θ
      dsimp only [s₀_fn, s_fn]
      field_simp [h2pi_ne]
    have hsfn_div : ∀ θ : ℝ, s_fn θ / (N : ℝ) = θ / (2 * Real.pi) := by
      intro θ
      dsimp only [s_fn]
      field_simp [hN_ne, h2pi_ne]
    have hFloor_of_bounds : ∀ (θ : ℝ) (k : ℤ),
        (k : ℝ) * (N : ℝ) ≤ s_fn θ →
        s_fn θ < ((k : ℝ) + 1) * (N : ℝ) →
        Int.floor (θ / (2 * Real.pi)) = k ∧ s₀_fn θ = s_fn θ - (k : ℝ) * (N : ℝ) := by
      intro θ k hlo hhi
      have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := by
        rw [← hsfn_div θ]
        exact (le_div_iff₀ hN_pos).mpr hlo
      have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := by
        rw [← hsfn_div θ]
        exact (div_lt_iff₀ hN_pos).mpr hhi
      have hfl : Int.floor (θ / (2 * Real.pi)) = k := Int.floor_eq_iff.mpr ⟨h1, h2⟩
      refine ⟨hfl, ?_⟩
      rw [hs0_eq_sub θ, hfl]
    have hs0_mem : ∀ θ : ℝ, s₀_fn θ ∈ Set.Ico (0 : ℝ) (N : ℝ) := by
      intro θ
      set k : ℤ := Int.floor (θ / (2 * Real.pi))
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
      have h2 : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
      dsimp only [s₀_fn]
      constructor
      · exact div_nonneg (mul_nonneg hN_pos.le (by linarith)) h2pi_pos.le
      · exact (div_lt_iff₀ h2pi_pos).mpr (mul_lt_mul_of_pos_left (by linarith) hN_pos)
    have hs0_of_Ico : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), s₀_fn θ = s_fn θ := by
      intro θ ⟨h0, h2pi⟩
      have hlo : ((0 : ℤ) : ℝ) * (N : ℝ) ≤ s_fn θ := by
        simp only [Int.cast_zero, zero_mul]
        exact div_nonneg (mul_nonneg hN_pos.le h0) h2pi_pos.le
      have hhi : s_fn θ < (((0 : ℤ) : ℝ) + 1) * (N : ℝ) := by
        simp only [Int.cast_zero, zero_add, one_mul]
        dsimp only [s_fn]
        exact (div_lt_iff₀ h2pi_pos).mpr (mul_lt_mul_of_pos_left h2pi hN_pos)
      have hfl := (hFloor_of_bounds θ 0 hlo hhi).2
      simpa using hfl
    have hs0_per : ∀ θ : ℝ, s₀_fn (θ + 2 * Real.pi) = s₀_fn θ := by
      intro θ
      have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        field_simp [h2pi_ne]
      dsimp only [s₀_fn]
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    have hW_s0 : ∀ θ : ℝ, W_curve (s₀_fn θ * (2 * Real.pi) / (N : ℝ)) = W_curve θ := by
      intro θ
      have harg : s₀_fn θ * (2 * Real.pi) / (N : ℝ) =
          θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by
        dsimp only [s₀_fn]
        field_simp [hN_ne, h2pi_ne]
      rw [harg]
      exact hW_per.sub_int_mul_eq (Int.floor (θ / (2 * Real.pi)))

    let J₁ : Set ℝ := Set.Ioo ((i₁ : ℝ) - 5 / 63) ((i₁ : ℝ) + 1 + 5 / 63)
    let J₂ : Set ℝ := Set.Ioo ((i₂ : ℝ) - 5 / 63) ((i₂ : ℝ) + 1 + 5 / 63)
    let C₁ : Set ℝ := Set.Ioo ((i₁ : ℝ) - ε₀) ((i₁ : ℝ) + 1 + ε₀)
    let C₂ : Set ℝ := Set.Ioo ((i₂ : ℝ) - ε₀) ((i₂ : ℝ) + 1 + ε₀)
    have hC1_sub_J1 : C₁ ⊆ J₁ := fun s ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    have hC2_sub_J2 : C₂ ⊆ J₂ := fun s ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    have hJ_disj : ∀ s : ℝ, s ∈ J₁ → s ∉ J₂ := by
      intro s ⟨_, h1⟩ ⟨h2, _⟩
      linarith

    let Γ_B : ℝ → ℝ → R3 := fun t θ =>
      if s₀_fn θ ∈ J₁ then
        (1 - σ_step t) • B₁ (s₀_fn θ - ((i₁ : ℝ) - 1)) + σ_step t • W_curve θ
      else if s₀_fn θ ∈ J₂ then
        (1 - σ_step t) • B₂ (s₀_fn θ - ((i₂ : ℝ) - 1)) + σ_step t • W_curve θ
      else
        W_curve θ

    have hPer_all : ∀ (t θ : ℝ), Γ_B t (θ + 2 * Real.pi) = Γ_B t θ := by
      intro t θ
      dsimp only [Γ_B]
      rw [hs0_per θ, hW_per θ]

    have hAffineSame : ∀ (c : ℝ) (X : R3), (1 - c) • X + c • X = X := by
      intro c X
      rw [← add_smul, sub_add_cancel, one_smul]

    have hΓ_outside_core : ∀ (t θ : ℝ), s₀_fn θ ∉ C₁ → s₀_fn θ ∉ C₂ → Γ_B t θ = W_curve θ := by
      intro t θ hnC1 hnC2
      dsimp only [Γ_B]
      split_ifs with hJ1 hJ2
      · set s_loc : ℝ := s₀_fn θ - ((i₁ : ℝ) - 1) with hs_loc_def
        have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
          ⟨by linarith [hJ1.1], by linarith [hJ1.2]⟩
        have h_col : s_loc ≤ 1 - ε₀ ∨ 2 + ε₀ ≤ s_loc := by
          by_contra h_not
          push Not at h_not
          exact hnC1 ⟨by linarith, by linarith⟩
        have hA1_eq := ((hUturn_W0 s_loc hs_loc).1 h_col).1
        have hArg : (((i₁ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) =
            s₀_fn θ * (2 * Real.pi) / (N : ℝ) := by
          rw [hi1_sub, hs_loc_def]; ring
        have hW_eq_B1 : W_curve θ = B₁ s_loc := by
          rw [← hW_s0 θ, ← hArg]
          exact hA1_eq
        rw [← hW_eq_B1]
        exact hAffineSame (σ_step t) (W_curve θ)
      · set s_loc : ℝ := s₀_fn θ - ((i₂ : ℝ) - 1) with hs_loc_def
        have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
          ⟨by linarith [hJ2.1], by linarith [hJ2.2]⟩
        have h_col : s_loc ≤ 1 - ε₀ ∨ 2 + ε₀ ≤ s_loc := by
          by_contra h_not
          push Not at h_not
          exact hnC2 ⟨by linarith, by linarith⟩
        have hA2_eq := ((hUturn_W0 s_loc hs_loc).1 h_col).2
        have hArg : (((i₂ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) =
            s₀_fn θ * (2 * Real.pi) / (N : ℝ) := by
          rw [hi2_sub, hs_loc_def]; ring
        have hW_eq_B2 : W_curve θ = B₂ s_loc := by
          rw [← hW_s0 θ, ← hArg]
          exact hA2_eq
        rw [← hW_eq_B2]
        exact hAffineSame (σ_step t) (W_curve θ)
      · rfl

    have hs_cont : Continuous s_fn := (continuous_const.mul continuous_id).div_const (2 * Real.pi)
    have hs_smooth : ContDiff ℝ (⊤ : ℕ∞) s_fn :=
      (contDiff_const.mul contDiff_id).div_const (2 * Real.pi)

    have hJ1_nhds : ∀ θ₀ : ℝ, s₀_fn θ₀ ∈ J₁ →
        let m : ℤ := Int.floor (θ₀ / (2 * Real.pi))
        ∃ O₁ : Set ℝ, IsOpen O₁ ∧ θ₀ ∈ O₁ ∧
          ∀ θ ∈ O₁, s₀_fn θ = s_fn θ - (m : ℝ) * (N : ℝ) ∧ s₀_fn θ ∈ J₁ := by
      intro θ₀ hJ1 m
      have hsfn0 : s_fn θ₀ = (m : ℝ) * (N : ℝ) + s₀_fn θ₀ := by
        dsimp only [m]; linarith [hs0_eq_sub θ₀]
      let O₁ : Set ℝ := s_fn ⁻¹' Set.Ioo
        ((m : ℝ) * (N : ℝ) + (i₁ : ℝ) - 5 / 63)
        ((m : ℝ) * (N : ℝ) + (i₁ : ℝ) + 1 + 5 / 63)
      refine ⟨O₁, IsOpen.preimage hs_cont isOpen_Ioo,
        ⟨by linarith [hJ1.1], by linarith [hJ1.2]⟩, ?_⟩
      intro θ ⟨hlo, hhi⟩
      have hfl := (hFloor_of_bounds θ m (by linarith) (by linarith)).2
      exact ⟨hfl, ⟨by linarith, by linarith⟩⟩

    have hJ2_nhds : ∀ θ₀ : ℝ, s₀_fn θ₀ ∈ J₂ →
        let m : ℤ := Int.floor (θ₀ / (2 * Real.pi))
        ∃ O₂ : Set ℝ, IsOpen O₂ ∧ θ₀ ∈ O₂ ∧
          ∀ θ ∈ O₂, s₀_fn θ = s_fn θ - (m : ℝ) * (N : ℝ) ∧ s₀_fn θ ∈ J₂ := by
      intro θ₀ hJ2 m
      have hsfn0 : s_fn θ₀ = (m : ℝ) * (N : ℝ) + s₀_fn θ₀ := by
        dsimp only [m]; linarith [hs0_eq_sub θ₀]
      let O₂ : Set ℝ := s_fn ⁻¹' Set.Ioo
        ((m : ℝ) * (N : ℝ) + (i₂ : ℝ) - 5 / 63)
        ((m : ℝ) * (N : ℝ) + (i₂ : ℝ) + 1 + 5 / 63)
      refine ⟨O₂, IsOpen.preimage hs_cont isOpen_Ioo,
        ⟨by linarith [hJ2.1], by linarith [hJ2.2]⟩, ?_⟩
      intro θ ⟨hlo, hhi⟩
      have hfl := (hFloor_of_bounds θ m (by linarith) (by linarith)).2
      exact ⟨hfl, ⟨by linarith, by linarith⟩⟩

    have hExt_nhds : ∀ θ₀ : ℝ, s₀_fn θ₀ ∉ J₁ → s₀_fn θ₀ ∉ J₂ →
        ∃ O : Set ℝ, IsOpen O ∧ θ₀ ∈ O ∧ ∀ (t : ℝ), ∀ θ ∈ O, Γ_B t θ = W_curve θ := by
      intro θ₀ hnJ1 hnJ2
      set m : ℤ := Int.floor (θ₀ / (2 * Real.pi))
      set s_base : ℝ := s₀_fn θ₀
      have hs_mem : s_base ∈ Set.Ico (0 : ℝ) (N : ℝ) := hs0_mem θ₀
      have hsfn0 : s_fn θ₀ = (m : ℝ) * (N : ℝ) + s_base := by
        dsimp only [m, s_base]; linarith [hs0_eq_sub θ₀]
      have hCases :
          ((i₁ : ℝ) + 1 + 5 / 63 ≤ s_base ∧ s_base ≤ (i₂ : ℝ) - 5 / 63) ∨
          (s_base ≤ (i₁ : ℝ) - 5 / 63 ∨ (i₂ : ℝ) + 1 + 5 / 63 ≤ s_base) := by
        by_cases h1 : s_base ≤ (i₁ : ℝ) - 5 / 63
        · exact Or.inr (Or.inl h1)
        · have h1' : (i₁ : ℝ) + 1 + 5 / 63 ≤ s_base := by
            by_contra hc
            exact hnJ1 ⟨by linarith, by linarith⟩
          by_cases h2 : s_base ≤ (i₂ : ℝ) - 5 / 63
          · exact Or.inl ⟨h1', h2⟩
          · have h2' : (i₂ : ℝ) + 1 + 5 / 63 ≤ s_base := by
              by_contra hc
              exact hnJ2 ⟨by linarith, by linarith⟩
            exact Or.inr (Or.inr h2')
      rcases hCases with ⟨hmid1, hmid2⟩ | hwrap
      · let O_mid : Set ℝ := s_fn ⁻¹' Set.Ioo
          ((m : ℝ) * (N : ℝ) + (i₁ : ℝ) + 1 + ε₀)
          ((m : ℝ) * (N : ℝ) + (i₂ : ℝ) - ε₀)
        refine ⟨O_mid, IsOpen.preimage hs_cont isOpen_Ioo,
          ⟨by linarith, by linarith⟩, ?_⟩
        intro t θ ⟨hlo, hhi⟩
        have hfl := (hFloor_of_bounds θ m (by linarith) (by linarith)).2
        apply hΓ_outside_core t θ
        · rintro ⟨_, hc1⟩; linarith
        · rintro ⟨hc2, _⟩; linarith
      · have hk_ex : ∃ k : ℤ,
            (k : ℝ) * (N : ℝ) + (i₂ : ℝ) + 1 + ε₀ < s_fn θ₀ ∧
            s_fn θ₀ < ((k : ℝ) + 1) * (N : ℝ) + (i₁ : ℝ) - ε₀ := by
          rcases hwrap with hleft | hright
          · refine ⟨m - 1, ?_, ?_⟩ <;> push_cast <;> linarith [hs_mem.1]
          · refine ⟨m, by linarith, by linarith [hs_mem.2]⟩
        rcases hk_ex with ⟨k, hk_lo, hk_hi⟩
        let O_wrap : Set ℝ := s_fn ⁻¹' Set.Ioo
          ((k : ℝ) * (N : ℝ) + (i₂ : ℝ) + 1 + ε₀)
          (((k : ℝ) + 1) * (N : ℝ) + (i₁ : ℝ) - ε₀)
        refine ⟨O_wrap, IsOpen.preimage hs_cont isOpen_Ioo,
          ⟨hk_lo, hk_hi⟩, ?_⟩
        intro t θ ⟨hlo, hhi⟩
        by_cases hsplit : s_fn θ < ((k : ℝ) + 1) * (N : ℝ)
        · have hfl := (hFloor_of_bounds θ k (by linarith) hsplit).2
          apply hΓ_outside_core t θ
          · rintro ⟨_, hc1⟩; linarith
          · rintro ⟨_, hc2⟩; linarith
        · have hge : ((k + 1 : ℤ) : ℝ) * (N : ℝ) ≤ s_fn θ := by push_cast; linarith
          have hlt : s_fn θ < (((k + 1 : ℤ) : ℝ) + 1) * (N : ℝ) := by push_cast; linarith
          have hfl : s₀_fn θ = s_fn θ - ((k : ℝ) + 1) * (N : ℝ) := by
            have := (hFloor_of_bounds θ (k + 1) hge hlt).2
            push_cast at this
            exact this
          apply hΓ_outside_core t θ
          · rintro ⟨hc1, _⟩; linarith
          · rintro ⟨hc2, _⟩; linarith

    have hContDiff : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ_B) := by
      rw [contDiff_iff_contDiffAt]
      intro p₀
      by_cases hJ1 : s₀_fn p₀.2 ∈ J₁
      · set m : ℤ := Int.floor (p₀.2 / (2 * Real.pi))
        obtain ⟨O₁, hO₁_open, hp₀_O₁, hO₁_prop⟩ := hJ1_nhds p₀.2 hJ1
        let f₁ : ℝ × ℝ → R3 := fun p =>
          (1 - σ_step p.1) • B₁ (s_fn p.2 - (m : ℝ) * (N : ℝ) - ((i₁ : ℝ) - 1)) +
            σ_step p.1 • W_curve p.2
        have hArg : ContDiff ℝ (⊤ : ℕ∞)
            (fun p : ℝ × ℝ => s_fn p.2 - (m : ℝ) * (N : ℝ) - ((i₁ : ℝ) - 1)) :=
          ((hs_smooth.comp contDiff_snd).sub contDiff_const).sub contDiff_const
        have hf₁_smooth : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
          ((contDiff_const.sub (hSmoothSymm.comp contDiff_fst)).smul (hB1_smooth.comp hArg)).add
            ((hSmoothSymm.comp contDiff_fst).smul (hW_smooth.comp contDiff_snd))
        have hU_open : IsOpen (Prod.snd ⁻¹' O₁ : Set (ℝ × ℝ)) :=
          IsOpen.preimage continuous_snd hO₁_open
        refine hf₁_smooth.contDiffAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp₀_O₁) ?_)
        intro p hp
        obtain ⟨hfl, hp_J1⟩ := hO₁_prop p.2 hp
        change Γ_B p.1 p.2 = f₁ p
        dsimp only [Γ_B, f₁]
        rw [if_pos hp_J1, hfl]
      · by_cases hJ2 : s₀_fn p₀.2 ∈ J₂
        · set m : ℤ := Int.floor (p₀.2 / (2 * Real.pi))
          obtain ⟨O₂, hO₂_open, hp₀_O₂, hO₂_prop⟩ := hJ2_nhds p₀.2 hJ2
          let f₂ : ℝ × ℝ → R3 := fun p =>
            (1 - σ_step p.1) • B₂ (s_fn p.2 - (m : ℝ) * (N : ℝ) - ((i₂ : ℝ) - 1)) +
              σ_step p.1 • W_curve p.2
          have hArg : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : ℝ × ℝ => s_fn p.2 - (m : ℝ) * (N : ℝ) - ((i₂ : ℝ) - 1)) :=
            ((hs_smooth.comp contDiff_snd).sub contDiff_const).sub contDiff_const
          have hf₂_smooth : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
            ((contDiff_const.sub (hSmoothSymm.comp contDiff_fst)).smul (hB2_smooth.comp hArg)).add
              ((hSmoothSymm.comp contDiff_fst).smul (hW_smooth.comp contDiff_snd))
          have hU_open : IsOpen (Prod.snd ⁻¹' O₂ : Set (ℝ × ℝ)) :=
            IsOpen.preimage continuous_snd hO₂_open
          refine hf₂_smooth.contDiffAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp₀_O₂) ?_)
          intro p hp
          obtain ⟨hfl, hp_J2⟩ := hO₂_prop p.2 hp
          have hp_nJ1 : s₀_fn p.2 ∉ J₁ := fun h1 => hJ_disj _ h1 hp_J2
          change Γ_B p.1 p.2 = f₂ p
          dsimp only [Γ_B, f₂]
          rw [if_neg hp_nJ1, if_pos hp_J2, hfl]
        · obtain ⟨O, hO_open, hp₀_O, hO_prop⟩ := hExt_nhds p₀.2 hJ1 hJ2
          have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => W_curve p.2) :=
            hW_smooth.comp contDiff_snd
          have hU_open : IsOpen (Prod.snd ⁻¹' O : Set (ℝ × ℝ)) :=
            IsOpen.preimage continuous_snd hO_open
          refine hf_smooth.contDiffAt.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp₀_O) ?_)
          intro p hp
          exact hO_prop p.1 p.2 hp

    have hZ_aff : ∀ (c : ℝ) (X Y : R3), ((1 - c) • X + c • Y) 2 = (1 - c) * X 2 + c * Y 2 := by
      intro c X Y
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hIn_aff : ∀ (c : ℝ) (X Y P V : R3),
        inner ℝ (((1 - c) • X + c • Y) - P) V =
          (1 - c) * inner ℝ (X - P) V + c * inner ℝ (Y - P) V := by
      intro c X Y P V
      have hsub : ((1 - c) • X + c • Y) - P = (1 - c) • (X - P) + c • (Y - P) := by
        rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
        abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]

    let ξ_t : ℝ → ℝ → ℝ := fun t v =>
      (1 - σ_step t) * X₁ v +
        σ_step t * ((2 / 3 : ℝ) * (L₁_coord - r_B / 4) * (v + 3 / 4))
    have hξ_smooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (ξ_t t) := fun t =>
      (contDiff_const.mul hX1_smooth).add
        (contDiff_const.mul (contDiff_const.mul (contDiff_id.add contDiff_const)))
    let c_min : ℝ := min (8 * r_G) r_B
    have hc_min_pos : 0 < c_min := lt_min (by linarith) hrB_pos
    have hξ_deriv_lo : ∀ (t v : ℝ), c_min ≤ deriv (ξ_t t) v := by
      intro t v
      have hX1_diff : DifferentiableAt ℝ X₁ v :=
        (hX1_smooth.differentiable (by decide)).differentiableAt
      have hd1 : HasDerivAt X₁ (deriv X₁ v) v := hX1_diff.hasDerivAt
      have hd2 : HasDerivAt (fun w : ℝ => (2 / 3 : ℝ) * (L₁_coord - r_B / 4) * (w + 3 / 4))
          ((2 / 3 : ℝ) * (L₁_coord - r_B / 4) * 1) v :=
        ((hasDerivAt_id v).add_const (3 / 4 : ℝ)).const_mul ((2 / 3 : ℝ) * (L₁_coord - r_B / 4))
      have hd_sum := (hd1.const_mul (1 - σ_step t)).add (hd2.const_mul (σ_step t))
      have hderiv_eq : deriv (ξ_t t) v =
          (1 - σ_step t) * deriv X₁ v +
            σ_step t * ((2 / 3 : ℝ) * (L₁_coord - r_B / 4) * 1) := hd_sum.deriv
      rw [hderiv_eq]
      have hX1_lo : c_min ≤ deriv X₁ v := hX1_deriv v
      have hc_le_rB : c_min ≤ r_B := min_le_right _ _
      obtain ⟨hs0, hs1⟩ := hSymm_bounds t
      have hAff_lo : c_min ≤ (2 / 3 : ℝ) * (L₁_coord - r_B / 4) * 1 := by linarith
      nlinarith
    have hξ_mono : ∀ t : ℝ, StrictMono (ξ_t t) := by
      intro t
      apply strictMono_of_deriv_pos
      intro v
      have hlo := hξ_deriv_lo t v
      linarith

    have hProj_J1 : ∀ (t θ : ℝ), s₀_fn θ ∈ J₁ →
        let s_loc : ℝ := s₀_fn θ - ((i₁ : ℝ) - 1)
        (Γ_B t θ) 2 = -(ε_s / 112) * U78 s_loc ∧
        inner ℝ (Γ_B t θ - M_G0) (-n_B0) = ξ_t t (V78 s_loc) := by
      intro t θ hJ1 s_loc
      have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
        ⟨by dsimp only [s_loc]; linarith [hJ1.1], by dsimp only [s_loc]; linarith [hJ1.2]⟩
      have hu_Icc : U78 s_loc ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
        have h := (hUV78_Icc s_loc hs_loc).1
        exact ⟨h.1, by linarith [h.2]⟩
      obtain ⟨hB1_z, hB1_in⟩ := hBeta_proj (U78 s_loc) hu_Icc (V78 s_loc)
      obtain ⟨_, hA1_z, _, hA1_in, _, _, _, _, _⟩ := hUturn_W0 s_loc hs_loc
      have hArg : (((i₁ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) =
          s₀_fn θ * (2 * Real.pi) / (N : ℝ) := by
        rw [hi1_sub]; dsimp only [s_loc]; ring
      have hW_z : (W_curve θ) 2 = -(ε_s / 112) * U78 s_loc := by
        rw [← hW_s0 θ, ← hArg]
        exact hA1_z
      have hW_in : inner ℝ (W_curve θ - M_G0) (-n_B0) =
          (2 / 3) * (L₁_coord - r_B / 4) * (V78 s_loc + 3 / 4) := by
        rw [← hW_s0 θ, ← hArg]
        exact hA1_in
      have hΓ_eq : Γ_B t θ = (1 - σ_step t) • B₁ s_loc + σ_step t • W_curve θ := by
        dsimp only [Γ_B, s_loc]
        rw [if_pos hJ1]
      rw [hΓ_eq]
      refine ⟨?_, ?_⟩
      · rw [hZ_aff, show (B₁ s_loc) 2 = -(ε_s / 112) * U78 s_loc from hB1_z, hW_z]
        ring
      · rw [hIn_aff, show inner ℝ (B₁ s_loc - M_G0) (-n_B0) = X₁ (V78 s_loc) from hB1_in, hW_in]

    have hProj_J2 : ∀ (t θ : ℝ), s₀_fn θ ∈ J₂ →
        let s_loc : ℝ := s₀_fn θ - ((i₂ : ℝ) - 1)
        (Γ_B t θ) 2 = -(ε_s / 112) * (-U78 s_loc) ∧
        inner ℝ (Γ_B t θ - M_G0) (-n_B0) = ξ_t t (-V78 s_loc) := by
      intro t θ hJ2 s_loc
      have hnJ1 : s₀_fn θ ∉ J₁ := fun h1 => hJ_disj _ h1 hJ2
      have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
        ⟨by dsimp only [s_loc]; linarith [hJ2.1], by dsimp only [s_loc]; linarith [hJ2.2]⟩
      have hu_Icc : -U78 s_loc ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
        have h := (hUV78_Icc s_loc hs_loc).1
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      obtain ⟨hB2_z, hB2_in⟩ := hBeta_proj (-U78 s_loc) hu_Icc (-V78 s_loc)
      obtain ⟨_, _, hA2_z, _, hA2_in, _, _, _, _⟩ := hUturn_W0 s_loc hs_loc
      have hArg : (((i₂ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) =
          s₀_fn θ * (2 * Real.pi) / (N : ℝ) := by
        rw [hi2_sub]; dsimp only [s_loc]; ring
      have hW_z : (W_curve θ) 2 = -(ε_s / 112) * (-U78 s_loc) := by
        rw [← hW_s0 θ, ← hArg]
        exact hA2_z
      have hW_in : inner ℝ (W_curve θ - M_G0) (-n_B0) =
          (2 / 3) * (L₁_coord - r_B / 4) * (-V78 s_loc + 3 / 4) := by
        rw [← hW_s0 θ, ← hArg]
        exact hA2_in
      have hΓ_eq : Γ_B t θ = (1 - σ_step t) • B₂ s_loc + σ_step t • W_curve θ := by
        dsimp only [Γ_B, s_loc]
        rw [if_neg hnJ1, if_pos hJ2]
      rw [hΓ_eq]
      refine ⟨?_, ?_⟩
      · rw [hZ_aff, show (B₂ s_loc) 2 = -(ε_s / 112) * (-U78 s_loc) from hB2_z, hW_z]
        ring
      · rw [hIn_aff, show inner ℝ (B₂ s_loc - M_G0) (-n_B0) = X₁ (-V78 s_loc) from hB2_in, hW_in]

    have hImm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₀ : ℝ, deriv (Γ_B t) θ₀ ≠ 0 := by
      intro t _ θ₀ h0
      have hΓt_smooth : ContDiff ℝ (⊤ : ℕ∞) (Γ_B t) :=
        hContDiff.comp ((show ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => t) from contDiff_const).prodMk contDiff_id)
      have hΓt_diff : DifferentiableAt ℝ (Γ_B t) θ₀ :=
        (hΓt_smooth.differentiable (by decide)).differentiableAt
      have hDeriv0 : HasDerivAt (Γ_B t) 0 θ₀ := by
        rw [← h0]
        exact hΓt_diff.hasDerivAt
      have hCompZ : HasDerivAt ((inscribedProjR3 2) ∘ (Γ_B t)) ((inscribedProjR3 2) 0) θ₀ :=
        HasFDerivAt.comp_hasDerivAt θ₀ (inscribedProjR3 2).hasFDerivAt hDeriv0
      rw [ContinuousLinearMap.map_zero] at hCompZ
      have hDerivZ0 : deriv (fun θ => (Γ_B t θ) 2) θ₀ = 0 := hCompZ.deriv
      have hCompIn : HasDerivAt (fun θ => inner ℝ (Γ_B t θ - M_G0) (-n_B0))
          (inner ℝ (Γ_B t θ₀ - M_G0) 0 + inner ℝ (0 : R3) (-n_B0)) θ₀ :=
        HasDerivAt.inner ℝ (hDeriv0.sub_const M_G0) (hasDerivAt_const θ₀ (-n_B0))
      rw [inner_zero_right, inner_zero_left, add_zero] at hCompIn
      have hDerivIn0 : deriv (fun θ => inner ℝ (Γ_B t θ - M_G0) (-n_B0)) θ₀ = 0 := hCompIn.deriv
      let c_N : ℝ := (N : ℝ) / (2 * Real.pi)
      have hc_N_pos : 0 < c_N := div_pos hN_pos h2pi_pos
      have hc_N_ne : c_N ≠ 0 := ne_of_gt hc_N_pos
      have hsfn_cN : ∀ θ : ℝ, s_fn θ = c_N * θ := fun θ => by dsimp only [s_fn, c_N]; ring
      by_cases hJ1 : s₀_fn θ₀ ∈ J₁
      · set m : ℤ := Int.floor (θ₀ / (2 * Real.pi))
        obtain ⟨O₁, hO₁_open, hθ₀_O₁, hO₁_prop⟩ := hJ1_nhds θ₀ hJ1
        let ℓ₁ : ℝ → ℝ := fun θ => c_N * θ - ((m : ℝ) * (N : ℝ) + ((i₁ : ℝ) - 1))
        have hℓ₁_deriv : HasDerivAt ℓ₁ c_N θ₀ := by
          have h1 := ((hasDerivAt_id θ₀).const_mul c_N).sub_const ((m : ℝ) * (N : ℝ) + ((i₁ : ℝ) - 1))
          rwa [mul_one] at h1
        have hU_diff : HasDerivAt U78 (deriv U78 (ℓ₁ θ₀)) (ℓ₁ θ₀) :=
          ((hU78_smooth.differentiable (by decide)).differentiableAt).hasDerivAt
        have hZ_model : HasDerivAt (fun θ => -(ε_s / 112) * U78 (ℓ₁ θ))
            (-(ε_s / 112) * (deriv U78 (ℓ₁ θ₀) * c_N)) θ₀ :=
          (HasDerivAt.comp θ₀ hU_diff hℓ₁_deriv).const_mul (-(ε_s / 112))
        have hZ_ev : (fun θ => (Γ_B t θ) 2) =ᶠ[nhds θ₀]
            (fun θ => -(ε_s / 112) * U78 (ℓ₁ θ)) := by
          refine Filter.eventuallyEq_of_mem (hO₁_open.mem_nhds hθ₀_O₁) (fun θ hθ => ?_)
          obtain ⟨hfl, hθ_J1⟩ := hO₁_prop θ hθ
          have heq_loc : s₀_fn θ - ((i₁ : ℝ) - 1) = ℓ₁ θ := by
            rw [hfl, hsfn_cN]; dsimp only [ℓ₁]; ring
          rw [(hProj_J1 t θ hθ_J1).1, heq_loc]
        have hZ_eq : -(ε_s / 112) * (deriv U78 (ℓ₁ θ₀) * c_N) = 0 := by
          rw [← hZ_model.deriv, ← hZ_ev.deriv_eq, hDerivZ0]
        have hU0 : deriv U78 (ℓ₁ θ₀) = 0 := by
          have hnz : -(ε_s / 112) ≠ 0 := by
            intro hc; apply hEps_ne; linarith
          rcases mul_eq_zero.mp hZ_eq with h1 | h2
          · exact False.elim (hnz h1)
          · rcases mul_eq_zero.mp h2 with h3 | h4
            · exact h3
            · exact False.elim (hc_N_ne h4)
        have hV_diff : HasDerivAt V78 (deriv V78 (ℓ₁ θ₀)) (ℓ₁ θ₀) :=
          ((hV78_smooth.differentiable (by decide)).differentiableAt).hasDerivAt
        have hV_comp : HasDerivAt (fun θ => V78 (ℓ₁ θ)) (deriv V78 (ℓ₁ θ₀) * c_N) θ₀ :=
          HasDerivAt.comp θ₀ hV_diff hℓ₁_deriv
        let d_ξ : ℝ := deriv (ξ_t t) (V78 (ℓ₁ θ₀))
        have hd_ξ_lo : c_min ≤ d_ξ := hξ_deriv_lo t (V78 (ℓ₁ θ₀))
        have hd_ξ : HasDerivAt (ξ_t t) d_ξ (V78 (ℓ₁ θ₀)) :=
          (((hξ_smooth t).differentiable (by decide)).differentiableAt).hasDerivAt
        have hIn_model : HasDerivAt (fun θ => ξ_t t (V78 (ℓ₁ θ)))
            (d_ξ * (deriv V78 (ℓ₁ θ₀) * c_N)) θ₀ :=
          HasDerivAt.comp_of_eq θ₀ hd_ξ hV_comp rfl
        have hIn_ev : (fun θ => inner ℝ (Γ_B t θ - M_G0) (-n_B0)) =ᶠ[nhds θ₀]
            (fun θ => ξ_t t (V78 (ℓ₁ θ))) := by
          refine Filter.eventuallyEq_of_mem (hO₁_open.mem_nhds hθ₀_O₁) (fun θ hθ => ?_)
          obtain ⟨hfl, hθ_J1⟩ := hO₁_prop θ hθ
          have heq_loc : s₀_fn θ - ((i₁ : ℝ) - 1) = ℓ₁ θ := by
            rw [hfl, hsfn_cN]; dsimp only [ℓ₁]; ring
          rw [(hProj_J1 t θ hθ_J1).2, heq_loc]
        have hIn_eq : d_ξ * (deriv V78 (ℓ₁ θ₀) * c_N) = 0 := by
          rw [← hIn_model.deriv, ← hIn_ev.deriv_eq, hDerivIn0]
        have hV0 : deriv V78 (ℓ₁ θ₀) = 0 := by
          have hd_nz : d_ξ ≠ 0 := by linarith
          rcases mul_eq_zero.mp hIn_eq with h1 | h2
          · exact False.elim (hd_nz h1)
          · rcases mul_eq_zero.mp h2 with h3 | h4
            · exact h3
            · exact False.elim (hc_N_ne h4)
        by_cases hs1 : ℓ₁ θ₀ ≤ 1
        · have := (hUV78_deriv (ℓ₁ θ₀)).1 hs1; linarith
        · by_cases hs2 : 2 ≤ ℓ₁ θ₀
          · have := (hUV78_deriv (ℓ₁ θ₀)).2.1 hs2; linarith
          · have := (hUV78_deriv (ℓ₁ θ₀)).2.2 ⟨by linarith, by linarith⟩; linarith
      · by_cases hJ2 : s₀_fn θ₀ ∈ J₂
        · set m : ℤ := Int.floor (θ₀ / (2 * Real.pi))
          obtain ⟨O₂, hO₂_open, hθ₀_O₂, hO₂_prop⟩ := hJ2_nhds θ₀ hJ2
          let ℓ₂ : ℝ → ℝ := fun θ => c_N * θ - ((m : ℝ) * (N : ℝ) + ((i₂ : ℝ) - 1))
          have hℓ₂_deriv : HasDerivAt ℓ₂ c_N θ₀ := by
            have h1 := ((hasDerivAt_id θ₀).const_mul c_N).sub_const ((m : ℝ) * (N : ℝ) + ((i₂ : ℝ) - 1))
            rwa [mul_one] at h1
          have hU_diff : HasDerivAt U78 (deriv U78 (ℓ₂ θ₀)) (ℓ₂ θ₀) :=
            ((hU78_smooth.differentiable (by decide)).differentiableAt).hasDerivAt
          have hZ_model : HasDerivAt (fun θ => -(ε_s / 112) * (-U78 (ℓ₂ θ)))
              (-(ε_s / 112) * -(deriv U78 (ℓ₂ θ₀) * c_N)) θ₀ :=
            ((HasDerivAt.comp θ₀ hU_diff hℓ₂_deriv).neg).const_mul (-(ε_s / 112))
          have hZ_ev : (fun θ => (Γ_B t θ) 2) =ᶠ[nhds θ₀]
              (fun θ => -(ε_s / 112) * (-U78 (ℓ₂ θ))) := by
            refine Filter.eventuallyEq_of_mem (hO₂_open.mem_nhds hθ₀_O₂) (fun θ hθ => ?_)
            obtain ⟨hfl, hθ_J2⟩ := hO₂_prop θ hθ
            have heq_loc : s₀_fn θ - ((i₂ : ℝ) - 1) = ℓ₂ θ := by
              rw [hfl, hsfn_cN]; dsimp only [ℓ₂]; ring
            rw [(hProj_J2 t θ hθ_J2).1, heq_loc]
          have hZ_eq : -(ε_s / 112) * -(deriv U78 (ℓ₂ θ₀) * c_N) = 0 := by
            rw [← hZ_model.deriv, ← hZ_ev.deriv_eq, hDerivZ0]
          have hU0 : deriv U78 (ℓ₂ θ₀) = 0 := by
            have hnz : -(ε_s / 112) ≠ 0 := by
              intro hc; apply hEps_ne; linarith
            rcases mul_eq_zero.mp hZ_eq with h1 | h2
            · exact False.elim (hnz h1)
            · have h2' : deriv U78 (ℓ₂ θ₀) * c_N = 0 := neg_eq_zero.mp h2
              rcases mul_eq_zero.mp h2' with h3 | h4
              · exact h3
              · exact False.elim (hc_N_ne h4)
          have hV_diff : HasDerivAt V78 (deriv V78 (ℓ₂ θ₀)) (ℓ₂ θ₀) :=
            ((hV78_smooth.differentiable (by decide)).differentiableAt).hasDerivAt
          have hV_comp : HasDerivAt (fun θ => -V78 (ℓ₂ θ)) (-(deriv V78 (ℓ₂ θ₀) * c_N)) θ₀ :=
            (HasDerivAt.comp θ₀ hV_diff hℓ₂_deriv).neg
          let d_ξ : ℝ := deriv (ξ_t t) (-V78 (ℓ₂ θ₀))
          have hd_ξ_lo : c_min ≤ d_ξ := hξ_deriv_lo t (-V78 (ℓ₂ θ₀))
          have hd_ξ : HasDerivAt (ξ_t t) d_ξ (-V78 (ℓ₂ θ₀)) :=
            (((hξ_smooth t).differentiable (by decide)).differentiableAt).hasDerivAt
          have hIn_model : HasDerivAt (fun θ => ξ_t t (-V78 (ℓ₂ θ)))
              (d_ξ * -(deriv V78 (ℓ₂ θ₀) * c_N)) θ₀ :=
            HasDerivAt.comp_of_eq θ₀ hd_ξ hV_comp rfl
          have hIn_ev : (fun θ => inner ℝ (Γ_B t θ - M_G0) (-n_B0)) =ᶠ[nhds θ₀]
              (fun θ => ξ_t t (-V78 (ℓ₂ θ))) := by
            refine Filter.eventuallyEq_of_mem (hO₂_open.mem_nhds hθ₀_O₂) (fun θ hθ => ?_)
            obtain ⟨hfl, hθ_J2⟩ := hO₂_prop θ hθ
            have heq_loc : s₀_fn θ - ((i₂ : ℝ) - 1) = ℓ₂ θ := by
              rw [hfl, hsfn_cN]; dsimp only [ℓ₂]; ring
            rw [(hProj_J2 t θ hθ_J2).2, heq_loc]
          have hIn_eq : d_ξ * -(deriv V78 (ℓ₂ θ₀) * c_N) = 0 := by
            rw [← hIn_model.deriv, ← hIn_ev.deriv_eq, hDerivIn0]
          have hV0 : deriv V78 (ℓ₂ θ₀) = 0 := by
            have hd_nz : d_ξ ≠ 0 := by linarith
            rcases mul_eq_zero.mp hIn_eq with h1 | h2
            · exact False.elim (hd_nz h1)
            · have h2' : deriv V78 (ℓ₂ θ₀) * c_N = 0 := neg_eq_zero.mp h2
              rcases mul_eq_zero.mp h2' with h3 | h4
              · exact h3
              · exact False.elim (hc_N_ne h4)
          by_cases hs1 : ℓ₂ θ₀ ≤ 1
          · have := (hUV78_deriv (ℓ₂ θ₀)).1 hs1; linarith
          · by_cases hs2 : 2 ≤ ℓ₂ θ₀
            · have := (hUV78_deriv (ℓ₂ θ₀)).2.1 hs2; linarith
            · have := (hUV78_deriv (ℓ₂ θ₀)).2.2 ⟨by linarith, by linarith⟩; linarith
        · obtain ⟨O, hO_open, hθ₀_O, hO_prop⟩ := hExt_nhds θ₀ hJ1 hJ2
          have hEv : Γ_B t =ᶠ[nhds θ₀] W_curve :=
            Filter.eventuallyEq_of_mem (hO_open.mem_nhds hθ₀_O) (fun θ hθ => hO_prop t θ hθ)
          rw [hEv.deriv_eq] at h0
          exact hW_imm θ₀ h0

    have hΓ_uturn_safe : ∀ (t θ : ℝ), (s₀_fn θ ∈ J₁ ∨ s₀_fn θ ∈ J₂) →
        Γ_B t θ ∈ ThickBox ∧ r_B / 4 ≤ inner ℝ (Γ_B t θ - M_B0) n_B0 := by
      intro t θ hJ12
      obtain ⟨hs0, hs1⟩ := hSymm_bounds t
      have hw1 : 0 ≤ 1 - σ_step t := by linarith
      have hw_sum : (1 - σ_step t) + σ_step t = 1 := sub_add_cancel 1 (σ_step t)
      rcases hJ12 with hJ1 | hJ2
      · set s_loc : ℝ := s₀_fn θ - ((i₁ : ℝ) - 1) with hs_loc_def
        have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
          ⟨by linarith [hJ1.1], by linarith [hJ1.2]⟩
        obtain ⟨hu_Icc, hv_Icc⟩ := hUV78_Icc s_loc hs_loc
        obtain ⟨hB1_box, hB1_hs⟩ :=
          hBeta_box (U78 s_loc) ⟨hu_Icc.1, by linarith [hu_Icc.2]⟩ (V78 s_loc) hv_Icc
        obtain ⟨_, _, _, _, _, hA1_box, _, hA1_hs, _⟩ := hUturn_W0 s_loc hs_loc
        have hArg : (((i₁ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) =
            s₀_fn θ * (2 * Real.pi) / (N : ℝ) := by
          rw [hi1_sub, hs_loc_def]; ring
        have hW_box : W_curve θ ∈ ThickBox := by
          rw [← hW_s0 θ, ← hArg]
          exact hA1_box
        have hW_hs : r_B / 4 ≤ inner ℝ (W_curve θ - M_B0) n_B0 := by
          rw [← hW_s0 θ, ← hArg]
          exact hA1_hs
        have hΓ_eq : Γ_B t θ = (1 - σ_step t) • B₁ s_loc + σ_step t • W_curve θ := by
          dsimp only [Γ_B]
          rw [if_pos hJ1, ← hs_loc_def]
        rw [hΓ_eq]
        refine ⟨hBox_conv hB1_box hW_box hw1 hs0 hw_sum, ?_⟩
        rw [hIn_aff]
        have hB1_hs' : r_B / 4 ≤ inner ℝ (B₁ s_loc - M_B0) n_B0 := hB1_hs
        nlinarith
      · have hnJ1 : s₀_fn θ ∉ J₁ := fun h1 => hJ_disj _ h1 hJ2
        set s_loc : ℝ := s₀_fn θ - ((i₂ : ℝ) - 1) with hs_loc_def
        have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
          ⟨by linarith [hJ2.1], by linarith [hJ2.2]⟩
        obtain ⟨hu_Icc, hv_Icc⟩ := hUV78_Icc s_loc hs_loc
        obtain ⟨hB2_box, hB2_hs⟩ :=
          hBeta_box (-U78 s_loc) ⟨by linarith [hu_Icc.2], by linarith [hu_Icc.1]⟩
            (-V78 s_loc) ⟨by linarith [hv_Icc.2], by linarith [hv_Icc.1]⟩
        obtain ⟨_, _, _, _, _, _, hA2_box, _, hA2_hs⟩ := hUturn_W0 s_loc hs_loc
        have hArg : (((i₂ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) =
            s₀_fn θ * (2 * Real.pi) / (N : ℝ) := by
          rw [hi2_sub, hs_loc_def]; ring
        have hW_box : W_curve θ ∈ ThickBox := by
          rw [← hW_s0 θ, ← hArg]
          exact hA2_box
        have hW_hs : r_B / 4 ≤ inner ℝ (W_curve θ - M_B0) n_B0 := by
          rw [← hW_s0 θ, ← hArg]
          exact hA2_hs
        have hΓ_eq : Γ_B t θ = (1 - σ_step t) • B₂ s_loc + σ_step t • W_curve θ := by
          dsimp only [Γ_B]
          rw [if_neg hnJ1, if_pos hJ2, ← hs_loc_def]
        rw [hΓ_eq]
        refine ⟨hBox_conv hB2_box hW_box hw1 hs0 hw_sum, ?_⟩
        rw [hIn_aff]
        have hB2_hs' : r_B / 4 ≤ inner ℝ (B₂ s_loc - M_B0) n_B0 := hB2_hs
        nlinarith

    have hDisj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_B t)) Avoid := by
      intro t _
      rw [Set.disjoint_left]
      rintro _ ⟨θ, rfl⟩
      by_cases hJ12 : s₀_fn θ ∈ J₁ ∨ s₀_fn θ ∈ J₂
      · obtain ⟨hbox, hhs⟩ := hΓ_uturn_safe t θ hJ12
        exact hBox_avoid (Γ_B t θ) hbox (by linarith)
      · push Not at hJ12
        have hnC1 : s₀_fn θ ∉ C₁ := fun hc => hJ12.1 (hC1_sub_J1 hc)
        have hnC2 : s₀_fn θ ∉ C₂ := fun hc => hJ12.2 (hC2_sub_J2 hc)
        rw [hΓ_outside_core t θ hnC1 hnC2]
        exact Set.disjoint_left.mp hDisj_W0 ⟨θ, rfl⟩

    have hAbsZ : ∀ u : ℝ, |-(ε_s / 112) * u| = |u| / 112 := by
      intro u
      rw [abs_mul, abs_neg, abs_div, hEps_abs, show |(112 : ℝ)| = 112 by norm_num]
      ring

    have hsfn_inj : Function.Injective s_fn := by
      intro α β hαβ
      dsimp only [s_fn] at hαβ
      have hmul : (N : ℝ) * α = (N : ℝ) * β := by
        have := congrArg (fun x => x * (2 * Real.pi)) hαβ
        rwa [div_mul_cancel₀ ((N : ℝ) * α) h2pi_ne, div_mul_cancel₀ ((N : ℝ) * β) h2pi_ne] at this
      exact mul_left_cancel₀ hN_ne hmul

    have hInj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (Γ_B t) (Set.Ico 0 (2 * Real.pi)) := by
      intro t _
      have h_core_left : ∀ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
          ∀ β ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
          (s_fn α ∈ C₁ ∨ s_fn α ∈ C₂) → Γ_B t α = Γ_B t β → α = β := by
        intro α hα β hβ hCore heq
        have hs0_α : s₀_fn α = s_fn α := hs0_of_Ico α hα
        have hs0_β : s₀_fn β = s_fn β := hs0_of_Ico β hβ
        have hz_eq : (Γ_B t α) 2 = (Γ_B t β) 2 := congrArg (fun x : R3 => x 2) heq
        have hin_eq : inner ℝ (Γ_B t α - M_G0) (-n_B0) = inner ℝ (Γ_B t β - M_G0) (-n_B0) := by
          rw [heq]
        have hcoef_ne : -(ε_s / 112) ≠ 0 := by intro hc; apply hEps_ne; linarith
        rcases hCore with hC1 | hC2
        · have hJ1_α : s₀_fn α ∈ J₁ := by rw [hs0_α]; exact hC1_sub_J1 hC1
          set s_a : ℝ := s₀_fn α - ((i₁ : ℝ) - 1) with hsa_def
          have hsa_core : s_a ∈ Set.Ioo (1 - ε₀) (2 + ε₀) :=
            ⟨by linarith [hC1.1], by linarith [hC1.2]⟩
          have hsa_Icc : s_a ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
            ⟨by linarith [hsa_core.1], by linarith [hsa_core.2]⟩
          obtain ⟨hza, hina⟩ := hProj_J1 t α hJ1_α
          by_cases hJ1_β : s₀_fn β ∈ J₁
          · set s_b : ℝ := s₀_fn β - ((i₁ : ℝ) - 1) with hsb_def
            obtain ⟨hzb, hinb⟩ := hProj_J1 t β hJ1_β
            rw [hza, hzb] at hz_eq
            rw [hina, hinb] at hin_eq
            have hu : U78 s_a = U78 s_b := mul_left_cancel₀ hcoef_ne hz_eq
            have hv : V78 s_a = V78 s_b := (hξ_mono t).injective hin_eq
            have hs_eq : s_a = s_b := hUV78_inj (Prod.ext hu hv)
            apply hsfn_inj
            linarith
          · by_cases hJ2_β : s₀_fn β ∈ J₂
            · set s_b : ℝ := s₀_fn β - ((i₂ : ℝ) - 1) with hsb_def
              have hsb_Icc : s_b ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
                ⟨by linarith [hJ2_β.1], by linarith [hJ2_β.2]⟩
              obtain ⟨hzb, _⟩ := hProj_J2 t β hJ2_β
              rw [hza, hzb] at hz_eq
              have hu : U78 s_a = -U78 s_b := mul_left_cancel₀ hcoef_ne hz_eq
              have hua := (hUV78_Icc s_a hsa_Icc).1.2
              have hub := (hUV78_Icc s_b hsb_Icc).1.2
              linarith
            · have hnC1_β : s₀_fn β ∉ C₁ := fun hc => hJ1_β (hC1_sub_J1 hc)
              have hnC2_β : s₀_fn β ∉ C₂ := fun hc => hJ2_β (hC2_sub_J2 hc)
              have hΓβ : Γ_B t β = W_curve β := hΓ_outside_core t β hnC1_β hnC2_β
              have hbox_α : Γ_B t α ∈ ThickBox :=
                (hΓ_uturn_safe t α (Or.inl hJ1_α)).1
              have hz_lt : |(Γ_B t α) 2| < 9 / 1024 := by
                rw [hza, hAbsZ]
                have hcore_hi := (hUV78_core s_a hsa_core).1.2
                rw [hEps0_val] at hcore_hi
                linarith
              have hEsc := hEscape_W0 (s₀_fn β) (hs0_mem β) hJ1_β hJ2_β
              dsimp only at hEsc
              rw [hW_s0 β, ← hΓβ, ← heq] at hEsc
              rcases hEsc with hnbox | hz_gt
              · exact False.elim (hnbox hbox_α)
              · linarith
        · have hJ2_α : s₀_fn α ∈ J₂ := by rw [hs0_α]; exact hC2_sub_J2 hC2
          set s_a : ℝ := s₀_fn α - ((i₂ : ℝ) - 1) with hsa_def
          have hsa_core : s_a ∈ Set.Ioo (1 - ε₀) (2 + ε₀) :=
            ⟨by linarith [hC2.1], by linarith [hC2.2]⟩
          have hsa_Icc : s_a ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
            ⟨by linarith [hsa_core.1], by linarith [hsa_core.2]⟩
          obtain ⟨hza, hina⟩ := hProj_J2 t α hJ2_α
          by_cases hJ1_β : s₀_fn β ∈ J₁
          · set s_b : ℝ := s₀_fn β - ((i₁ : ℝ) - 1) with hsb_def
            have hsb_Icc : s_b ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) :=
              ⟨by linarith [hJ1_β.1], by linarith [hJ1_β.2]⟩
            obtain ⟨hzb, _⟩ := hProj_J1 t β hJ1_β
            rw [hza, hzb] at hz_eq
            have hu : -U78 s_a = U78 s_b := mul_left_cancel₀ hcoef_ne hz_eq
            have hua := (hUV78_Icc s_a hsa_Icc).1.2
            have hub := (hUV78_Icc s_b hsb_Icc).1.2
            linarith
          · by_cases hJ2_β : s₀_fn β ∈ J₂
            · set s_b : ℝ := s₀_fn β - ((i₂ : ℝ) - 1) with hsb_def
              obtain ⟨hzb, hinb⟩ := hProj_J2 t β hJ2_β
              rw [hza, hzb] at hz_eq
              rw [hina, hinb] at hin_eq
              have hu : U78 s_a = U78 s_b :=
                neg_inj.mp (mul_left_cancel₀ hcoef_ne hz_eq)
              have hv : V78 s_a = V78 s_b :=
                neg_inj.mp ((hξ_mono t).injective hin_eq)
              have hs_eq : s_a = s_b := hUV78_inj (Prod.ext hu hv)
              apply hsfn_inj
              linarith
            · have hnC1_β : s₀_fn β ∉ C₁ := fun hc => hJ1_β (hC1_sub_J1 hc)
              have hnC2_β : s₀_fn β ∉ C₂ := fun hc => hJ2_β (hC2_sub_J2 hc)
              have hΓβ : Γ_B t β = W_curve β := hΓ_outside_core t β hnC1_β hnC2_β
              have hbox_α : Γ_B t α ∈ ThickBox :=
                (hΓ_uturn_safe t α (Or.inr hJ2_α)).1
              have hz_lt : |(Γ_B t α) 2| < 9 / 1024 := by
                rw [hza, hAbsZ, abs_neg]
                have hcore_hi := (hUV78_core s_a hsa_core).1.2
                rw [hEps0_val] at hcore_hi
                linarith
              have hEsc := hEscape_W0 (s₀_fn β) (hs0_mem β) hJ1_β hJ2_β
              dsimp only at hEsc
              rw [hW_s0 β, ← hΓβ, ← heq] at hEsc
              rcases hEsc with hnbox | hz_gt
              · exact False.elim (hnbox hbox_α)
              · linarith
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      by_cases h1 : s_fn θ₁ ∈ C₁ ∨ s_fn θ₁ ∈ C₂
      · exact h_core_left θ₁ hθ₁ θ₂ hθ₂ h1 heq
      · by_cases h2 : s_fn θ₂ ∈ C₁ ∨ s_fn θ₂ ∈ C₂
        · exact (h_core_left θ₂ hθ₂ θ₁ hθ₁ h2 heq.symm).symm
        · push Not at h1 h2
          have hΓ1 : Γ_B t θ₁ = W_curve θ₁ := by
            apply hΓ_outside_core t θ₁ <;> rw [hs0_of_Ico _ hθ₁]
            · exact h1.1
            · exact h1.2
          have hΓ2 : Γ_B t θ₂ = W_curve θ₂ := by
            apply hΓ_outside_core t θ₂ <;> rw [hs0_of_Ico _ hθ₂]
            · exact h2.1
            · exact h2.2
          rw [hΓ1, hΓ2] at heq
          exact hW_inj hθ₁ hθ₂ heq

    have hRange1 : Set.range (Γ_B 1) = Set.range W_curve := by
      have hEq1 : Γ_B 1 = W_curve := by
        funext θ
        dsimp only [Γ_B]
        split_ifs <;> simp [hSymm1]
      rw [hEq1]

    have hRange0 : Set.range (Γ_B 0) =
        (G_curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁)) ∪
        (B₁ '' Set.Icc (58 / 63 : ℝ) (131 / 63)) ∪
        (M_curve '' Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂)) ∪
        (B₂ '' Set.Icc (58 / 63 : ℝ) (131 / 63)) := by
      let θ_of : ℝ → ℝ := fun s => s * (2 * Real.pi) / (N : ℝ)
      let g₀ : ℝ → R3 := fun s => Γ_B 0 (θ_of s)
      have hθ_sfn : ∀ θ : ℝ, θ_of (s_fn θ) = θ := by
        intro θ
        dsimp only [θ_of, s_fn]
        field_simp [hN_ne, h2pi_ne]
      have hsfn_θ : ∀ s : ℝ, s_fn (θ_of s) = s := by
        intro s
        dsimp only [θ_of, s_fn]
        field_simp [hN_ne, h2pi_ne]
      have hs0_θ_of : ∀ s ∈ Set.Ico (0 : ℝ) (N : ℝ), s₀_fn (θ_of s) = s := by
        intro s ⟨hs0, hsN⟩
        have hlo : ((0 : ℤ) : ℝ) * (N : ℝ) ≤ s_fn (θ_of s) := by
          rw [hsfn_θ]; simp only [Int.cast_zero, zero_mul]; exact hs0
        have hhi : s_fn (θ_of s) < (((0 : ℤ) : ℝ) + 1) * (N : ℝ) := by
          rw [hsfn_θ]; simp only [Int.cast_zero, zero_add, one_mul]; exact hsN
        have hfl := (hFloor_of_bounds (θ_of s) 0 hlo hhi).2
        rw [hsfn_θ] at hfl
        simpa using hfl
      have hg₀_per : Function.Periodic g₀ (N : ℝ) := by
        intro s
        dsimp only [g₀]
        have hadd : θ_of (s + (N : ℝ)) = θ_of s + 2 * Real.pi := by
          dsimp only [θ_of]
          field_simp [hN_ne]
        rw [hadd]
        exact hPer_all 0 (θ_of s)
      set a : ℝ := (i₁ : ℝ) - 5 / 63 with ha_def
      set b : ℝ := (i₁ : ℝ) + 1 + 5 / 63 with hb_def
      set c : ℝ := (i₂ : ℝ) - 5 / 63 with hc_def
      set d : ℝ := (i₂ : ℝ) + 1 + 5 / 63 with hd_def
      set e : ℝ := (N : ℝ) + (i₁ : ℝ) - 5 / 63 with he_def
      have hab : a ≤ b := by linarith
      have hbc : b ≤ c := by linarith
      have hcd : c ≤ d := by linarith
      have hde : d ≤ e := by linarith
      have hRange_g0 : Set.range (Γ_B 0) = g₀ '' Set.Icc a e := by
        ext y
        constructor
        · rintro ⟨θ, rfl⟩
          let s : ℝ := s_fn θ
          let k : ℤ := Int.floor ((s - a) / (N : ℝ))
          set s' : ℝ := s - (k : ℝ) * (N : ℝ) with hs'_def
          have h1 : (k : ℝ) * (N : ℝ) ≤ s - a := (le_div_iff₀ hN_pos).mp (Int.floor_le _)
          have h2 : s - a < ((k : ℝ) + 1) * (N : ℝ) :=
            (div_lt_iff₀ hN_pos).mp (Int.lt_floor_add_one _)
          have hs'_mem : s' ∈ Set.Icc a e := ⟨by linarith, by linarith⟩
          refine ⟨s', hs'_mem, ?_⟩
          calc g₀ s' = g₀ s := hg₀_per.sub_int_mul_eq k
            _ = Γ_B 0 θ := by dsimp only [g₀, s]; rw [hθ_sfn]
        · rintro ⟨s, _, rfl⟩
          exact ⟨θ_of s, rfl⟩
      have hIcc_ae : Set.Icc a e = Set.Icc a b ∪ Set.Icc b c ∪ Set.Icc c d ∪ Set.Icc d e := by
        rw [Set.Icc_union_Icc_eq_Icc hab hbc,
          Set.Icc_union_Icc_eq_Icc (le_trans hab hbc) hcd,
          Set.Icc_union_Icc_eq_Icc (le_trans (le_trans hab hbc) hcd) hde]
      have hImg_ab : g₀ '' Set.Icc a b = B₁ '' Set.Icc (58 / 63 : ℝ) (131 / 63) := by
        have hEqOn : Set.EqOn g₀ (fun s => B₁ (s - ((i₁ : ℝ) - 1))) (Set.Icc a b) := by
          intro s ⟨hsa, hsb⟩
          have hs_mem : s ∈ Set.Ico (0 : ℝ) (N : ℝ) := ⟨by linarith, by linarith⟩
          have hs0 : s₀_fn (θ_of s) = s := hs0_θ_of s hs_mem
          set s_loc : ℝ := s - ((i₁ : ℝ) - 1) with hs_loc_def
          have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) := ⟨by linarith, by linarith⟩
          dsimp only [g₀, Γ_B]
          rw [hs0]
          by_cases hsJ1 : s ∈ J₁
          · rw [if_pos hsJ1, hSymm0, sub_zero, one_smul, zero_smul, add_zero]
          · have hnJ2 : s ∉ J₂ := fun ⟨h2, _⟩ => by linarith
            rw [if_neg hsJ1, if_neg hnJ2]
            have h_col : s_loc ≤ 1 - ε₀ ∨ 2 + ε₀ ≤ s_loc := by
              by_cases hlt : s ≤ a
              · left; linarith
              · have hge : b ≤ s := by
                  by_contra hc; exact hsJ1 ⟨by linarith, by linarith⟩
                right; linarith
            have hA1_eq := ((hUturn_W0 s_loc hs_loc).1 h_col).1
            have hArg : (((i₁ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) = θ_of s := by
              rw [hi1_sub, hs_loc_def]; dsimp only [θ_of]; ring
            rw [← hArg]
            exact hA1_eq
        rw [hEqOn.image_eq]
        ext y
        constructor
        · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
          exact ⟨s - ((i₁ : ℝ) - 1), ⟨by linarith, by linarith⟩, rfl⟩
        · rintro ⟨s_loc, ⟨hsl1, hsl2⟩, rfl⟩
          refine ⟨((i₁ : ℝ) - 1) + s_loc, ⟨by linarith, by linarith⟩, ?_⟩
          apply congrArg B₁
          ring
      have hImg_bc : g₀ '' Set.Icc b c =
          M_curve '' Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) := by
        have hEqOn : Set.EqOn g₀ (fun s₀ : ℝ => W_curve (s₀ * (2 * Real.pi) / (N : ℝ)))
            (Set.Icc b c) := by
          intro s ⟨hsb, hsc⟩
          have hs_mem : s ∈ Set.Ico (0 : ℝ) (N : ℝ) := ⟨by linarith, by linarith⟩
          have hs0 : s₀_fn (θ_of s) = s := hs0_θ_of s hs_mem
          have hnJ1 : s ∉ J₁ := fun ⟨_, h1⟩ => by linarith
          have hnJ2 : s ∉ J₂ := fun ⟨h2, _⟩ => by linarith
          dsimp only [g₀, Γ_B]
          rw [hs0, if_neg hnJ1, if_neg hnJ2]
        rw [hEqOn.image_eq]
        exact hExt_B
      have hImg_cd : g₀ '' Set.Icc c d = B₂ '' Set.Icc (58 / 63 : ℝ) (131 / 63) := by
        have hEqOn : Set.EqOn g₀ (fun s => B₂ (s - ((i₂ : ℝ) - 1))) (Set.Icc c d) := by
          intro s ⟨hsc, hsd⟩
          have hs_mem : s ∈ Set.Ico (0 : ℝ) (N : ℝ) := ⟨by linarith, by linarith⟩
          have hs0 : s₀_fn (θ_of s) = s := hs0_θ_of s hs_mem
          have hnJ1 : s ∉ J₁ := fun ⟨_, h1⟩ => by linarith
          set s_loc : ℝ := s - ((i₂ : ℝ) - 1) with hs_loc_def
          have hs_loc : s_loc ∈ Set.Icc (58 / 63 : ℝ) (131 / 63) := ⟨by linarith, by linarith⟩
          dsimp only [g₀, Γ_B]
          rw [hs0, if_neg hnJ1]
          by_cases hsJ2 : s ∈ J₂
          · rw [if_pos hsJ2, hSymm0, sub_zero, one_smul, zero_smul, add_zero]
          · rw [if_neg hsJ2]
            have h_col : s_loc ≤ 1 - ε₀ ∨ 2 + ε₀ ≤ s_loc := by
              by_cases hlt : s ≤ c
              · left; linarith
              · have hge : d ≤ s := by
                  by_contra hc; exact hsJ2 ⟨by linarith, by linarith⟩
                right; linarith
            have hA2_eq := ((hUturn_W0 s_loc hs_loc).1 h_col).2
            have hArg : (((i₂ - 1 : ℕ) : ℝ) + s_loc) * (2 * Real.pi) / (N : ℝ) = θ_of s := by
              rw [hi2_sub, hs_loc_def]; dsimp only [θ_of]; ring
            rw [← hArg]
            exact hA2_eq
        rw [hEqOn.image_eq]
        ext y
        constructor
        · rintro ⟨s, ⟨hsc, hsd⟩, rfl⟩
          exact ⟨s - ((i₂ : ℝ) - 1), ⟨by linarith, by linarith⟩, rfl⟩
        · rintro ⟨s_loc, ⟨hsl1, hsl2⟩, rfl⟩
          refine ⟨((i₂ : ℝ) - 1) + s_loc, ⟨by linarith, by linarith⟩, ?_⟩
          apply congrArg B₂
          ring
      have hImg_de : g₀ '' Set.Icc d e =
          G_curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) := by
        have hEqOn : Set.EqOn g₀ (fun s₀ : ℝ => W_curve (s₀ * (2 * Real.pi) / (N : ℝ)))
            (Set.Icc d e) := by
          intro s ⟨hsd, hse⟩
          by_cases hsN : s < (N : ℝ)
          · have hs0 : s₀_fn (θ_of s) = s := hs0_θ_of s ⟨by linarith, hsN⟩
            have hnJ1 : s ∉ J₁ := fun ⟨_, h1⟩ => by linarith
            have hnJ2 : s ∉ J₂ := fun ⟨_, h2⟩ => by linarith
            dsimp only [g₀, Γ_B]
            rw [hs0, if_neg hnJ1, if_neg hnJ2]
          · have hlo : ((1 : ℤ) : ℝ) * (N : ℝ) ≤ s_fn (θ_of s) := by
              rw [hsfn_θ]; simp only [Int.cast_one, one_mul]; linarith
            have hhi : s_fn (θ_of s) < (((1 : ℤ) : ℝ) + 1) * (N : ℝ) := by
              rw [hsfn_θ]; simp only [Int.cast_one]; linarith
            have hs0 : s₀_fn (θ_of s) = s - (N : ℝ) := by
              have hfl := (hFloor_of_bounds (θ_of s) 1 hlo hhi).2
              rw [hsfn_θ] at hfl
              simpa using hfl
            have hnJ1 : s - (N : ℝ) ∉ J₁ := fun ⟨h1, _⟩ => by linarith
            have hnJ2 : s - (N : ℝ) ∉ J₂ := fun ⟨h2, _⟩ => by linarith
            dsimp only [g₀, Γ_B]
            rw [hs0, if_neg hnJ1, if_neg hnJ2]
        rw [hEqOn.image_eq, hExt_G]
      rw [hRange_g0, hIcc_ae, Set.image_union, Set.image_union, Set.image_union,
        hImg_ab, hImg_bc, hImg_cd, hImg_de]
      ext x
      simp only [Set.mem_union]
      tauto

    exact ⟨Γ_B, ⟨hContDiff, fun t _ θ => hPer_all t θ, hInj, hImm⟩, hDisj, hRange0, hRange1⟩

  intro ε₀ V_rot n_G δ₁ δ₂ W₀ N i₁ i₂ M_G0 M_B0 n_B0 L₁_coord
  intro hGrot_eq hFam_W0 hDisj_W0 hBeta_smooth hBox_conv hX1_smooth hX1_deriv hBeta_proj hBeta_box
  intro hU78_smooth hV78_smooth hUV78_Icc hUV78_core hUV78_deriv hUV78_inj
  intro hN_ge hi2_le hUturn_W0 hEscape_W0 hExt_B hExt_G
  have hi1_ge2 : 2 ≤ i₁ := Nat.le_add_left 2 L₁.length
  have hi2_eq_i1 : i₂ = i₁ + 29 := by
    change L₁.length + 31 = (L₁.length + 2) + 29
    omega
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
  have hExt_G' :
      (fun s₀ : ℝ => smoothCornerRound W₀ ε₀ (s₀ * (2 * Real.pi) / (N : ℝ))) ''
        Set.Icc ((i₂ : ℝ) + 1 + 5 / 63) ((N : ℝ) + (i₁ : ℝ) - 5 / 63) =
      G_rot.curve '' Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) := by
    rw [hExt_G, ← hGrot_eq]
  exact hCore ε₀ δ₁ δ₂ L₁_coord N i₁ i₂ M_G0 M_B0 n_B0
    (smoothCornerRound W₀ ε₀) G_rot.curve
    (fun φ => smoothCornerRound (miterOffsetVerts (r_B / 4)) ε₀ (ε_s * φ))
    (eqRibbonBetaBox gx gy ε_s r_G r_B)
    (eqRibbonX1 gx gy r_G r_B) uturn78U uturn78V symmStep
    (eqRibbonThickBox gx gy) (rbgTorus3 ∪ Set.range B_vt.curve)
    rfl hL1 hi1_ge2 hi2_eq_i1 hN_ge hi2_le hBox_avoid
    hFam_W0 hDisj_W0 hSmoothSymm hSymm0 hSymm1 hSymm_bounds
    hBeta_smooth hBox_conv hX1_smooth hX1_deriv hBeta_proj hBeta_box
    hU78_smooth hV78_smooth hUV78_Icc hUV78_core hUV78_deriv hUV78_inj
    hUturn_W0 hEscape_W0 hExt_B hExt_G'


theorem band_uturn_polar_rounding_and_straightening (B_vt G_rot K_sum : Knot) (L₁ L₂ : List R3) (gx gy ε_s r_G r_B : ℝ)
    (τ₁ τ_B τ_sum : ℝ × (ℝ × ℝ) → R3) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hMiter : BlueMiterTubeSpec B_vt)
    (hEps : ε_s = 1 ∨ ε_s = -1)
    (hSlot : ValidEquatorialSlideSlot L₁ L₂ gx gy ε_s)
    (hBox_avoid : ∀ x ∈ eqRibbonThickBox gx gy,
      0 < inner ℝ (x - q4096ToR3 (-2470, -896, 0)) (BraidClosure.mkR3 (4 / 5) (3 / 5) 0) →
      x ∉ rbgTorus3 ∪ Set.range B_vt.curve)
    (hLen_rot : 6 ≤ (riserRotVerts L₁ L₂ gx gy ε_s).length)
    (hSimp_rot : IsSimplePoly (riserRotVerts L₁ L₂ gx gy ε_s))
    (hValid_rot : ValidRoundingRadius (riserRotVerts L₁ L₂ gx gy ε_s) (1 / 65536 : ℝ))
    (hGrot_eq : G_rot.curve = smoothCornerRound (riserRotVerts L₁ L₂ gx gy ε_s) (1 / 65536 : ℝ))
    (hDisj_rot : Disjoint (Set.range G_rot.curve) (rbgTorus3 ∪ Set.range B_vt.curve))
    (hrG_pos : 0 < r_G)
    (hrG_le : r_G ≤ 1 / 65536)
    (hrB_pos : 0 < r_B)
    (hrB_le : r_B ≤ 5 / 4096)
    (hSimp_W0 : IsSimplePoly (L₁ ++ splicedMiterBlockBufferedAt (r_B / 4) gx gy ε_s ++ L₂))
    (hValid_W0 : ValidRoundingRadius
      (L₁ ++ splicedMiterBlockBufferedAt (r_B / 4) gx gy ε_s ++ L₂) (1 / 65536 : ℝ))
    (hDisj_W0 : Disjoint
      (Set.range (smoothCornerRound
        (L₁ ++ splicedMiterBlockBufferedAt (r_B / 4) gx gy ε_s ++ L₂) (1 / 65536 : ℝ)))
      (rbgTorus3 ∪ Set.range B_vt.curve))
    (hPush_B : ∀ θ : ℝ,
      τ_B (θ, (1 / 4, 0)) =
        smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ) θ)
    (hWit :
      let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
      let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
      let δ₂ := (2 * Real.pi / 245 : ℝ)
      IsRBGBandSumWitness G_rot 0 B_vt 0 K_sum 0 rbgTorus3
        τ₁ τ_B τ_sum ε_s (eqRibbonBetaBox gx gy ε_s r_G r_B)
        δ₁ δ₂ (Real.pi / 2) Real.pi (3 * Real.pi / 2) σ₁ σ₂ γ₁ γ₂) :
    ∃ (Γ_A Γ_B : ℝ → ℝ → R3),
      IsSmoothKnotFamily Γ_A ∧
      IsSmoothKnotFamily Γ_B ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_A t)) (rbgTorus3 ∪ Set.range B_vt.curve)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_B t)) (rbgTorus3 ∪ Set.range B_vt.curve)) ∧
      Set.range (Γ_A 0) = Set.range K_sum.curve ∧
      Set.range (Γ_A 1) = Set.range (Γ_B 0) ∧
      Set.range (Γ_B 1) =
        Set.range (smoothCornerRound
          (L₁ ++ splicedMiterBlockBufferedAt (r_B / 4) gx gy ε_s ++ L₂) (1 / 65536 : ℝ)) :=
by
  have hL1 : (1 / 4 : ℝ) ≤
      inner ℝ (q4096ToR3 (-2470, -896, 0) - BraidClosure.mkR3 gx gy 0)
        (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0) :=
    hSlot.2.2.2.2.1
  have hBox_tor : Disjoint (eqRibbonThickBox gx gy) rbgTorus3 :=
    hSlot.2.2.2.2.2.1
  have hBeta_smooth : ContDiff ℝ (⊤ : ℕ∞) (eqRibbonBetaBox gx gy ε_s r_G r_B) :=
    hWit.2.1
  let W₀ : List R3 := L₁ ++ splicedMiterBlockBufferedAt (r_B / 4) gx gy ε_s ++ L₂
  have hFam_W0 : IsSmoothKnotFamily (fun _ θ => smoothCornerRound W₀ (1 / 65536 : ℝ) θ) :=
    parametric_corner_round_knot_family W₀.length (fun _ => W₀) (fun _ => (1 / 65536 : ℝ))
      (fun _ => rfl) (fun _ => contDiff_const) contDiff_const
      (fun _ => ⟨by norm_num, by norm_num⟩)
      (fun _ _ => hSimp_W0) (fun _ _ => hValid_W0)
  obtain ⟨hSA_smooth, hSA_even, hSA_neg, hSA_pos, hSA_mid,
      hHalf_rec, hHalf_deriv, hRad_imm,
      hU78_smooth, hV78_smooth,
      hUV78_left, _, hUV78_right,
      hUV78_Icc, hU78_Ioo, hUV78_core, hUV78_deriv,
      hPos78, hUV78_inj,
      ⟨S_poly, hS_smooth, hS_mono, _, hS_right, hS_neg1, hS_pos1, hS_in, hS_out, hS_collar⟩⟩ :=
    uturn78_half_angle_radial_engine
  obtain ⟨hBox_conv, hBox_x0, hX1_smooth, hX1_deriv, _, _,
      hBeta_proj, hBeta_box, ⟨V_inv, hVinv_smooth, _, hVinv_left, _⟩⟩ :=
    eq_ribbon_beta_box_sheet_inversions_and_bounds gx gy ε_s r_G r_B
      hEps hL1 hBox_tor hrG_pos hrG_le hrB_pos hrB_le
  obtain ⟨hN_ge, hi2_le, hUturn_W0, hEscape_W0, hExt_B, hExt_G⟩ :=
    buffered_miter_splice_arc_matching_and_escape L₁ L₂ gx gy ε_s r_G r_B
      hEps hSlot hrG_pos hrG_le hrB_pos hrB_le
      hSA_smooth hSA_even hSA_neg hSA_pos hSA_mid
      hUV78_left hUV78_right hUV78_Icc hBox_x0
  let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
  let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
  let δ₂ := (2 * Real.pi / 245 : ℝ)
  obtain ⟨Γ_A, hFam_A, hDisj_A, hR_A0, hR_A1⟩ :=
    stage_a_polar_uturn_rounding_family B_vt G_rot K_sum gx gy ε_s r_G r_B δ₁ δ₂
      τ₁ τ_B τ_sum σ₁ σ₂ γ₁ γ₂ S_poly V_inv
      hMiter hEps hDisj_rot hrG_pos hrB_pos hrB_le rfl hPush_B hWit
      hS_smooth hS_mono hS_right hS_neg1 hS_pos1 hS_in hS_out hS_collar
      hU78_smooth hV78_smooth hUV78_Icc hU78_Ioo hPos78
      hHalf_rec hHalf_deriv hRad_imm
      hX1_smooth hVinv_smooth hX1_deriv hVinv_left hBeta_proj
  obtain ⟨Γ_B, hFam_B, hDisj_B, hR_B0, hR_B1⟩ :=
    stage_b_horizontal_sheet_straightening_family B_vt G_rot L₁ L₂ gx gy ε_s r_G r_B
      hEps hBox_avoid hrG_pos hrB_pos hL1 hrB_le
      hGrot_eq hFam_W0 hDisj_W0 hBeta_smooth hBox_conv
      hX1_smooth hX1_deriv hBeta_proj hBeta_box
      hU78_smooth hV78_smooth hUV78_Icc hUV78_core hUV78_deriv hUV78_inj
      hN_ge hi2_le hUturn_W0 hEscape_W0 hExt_B hExt_G
  exact ⟨Γ_A, Γ_B, hFam_A, hFam_B, hDisj_A, hDisj_B, hR_A0, hR_A1.trans hR_B0.symm, hR_B1⟩


theorem single_miter_band_slide_and_rounding (hAvoidIso : AvoidPLChainIsoProp)
    (hBand : GeneralBandSumStepProp) :
    SingleMiterSlideProp :=
by
  intro B_vt G_cur L₁ L₂ gx gy ε_s hBvt hMiter hEps hSlot hGcur_eq hLk_cur
  have hGauss : RBGGaussHomotopyInv := rbg_annulus_gauss_shrink_birth_extract.1
  obtain ⟨hLiftFam, hZeroLk⟩ := smooth_family_isotopy_and_zero_linking
  have hFamKnot : ∀ (Γ : ℝ → ℝ → R3) (t₀ : ℝ),
      IsSmoothKnotFamily Γ → t₀ ∈ Set.Icc (0 : ℝ) 1 →
      ∃ K : Knot, K.curve = Γ t₀ := by
    intro Γ t₀ hFam ht₀
    refine ⟨{
      curve := Γ t₀
      smooth := hFam.1.comp (contDiff_const.prodMk contDiff_id)
      periodic := hFam.2.1 t₀ ht₀
      injOn := hFam.2.2.1 t₀ ht₀
      immersion := hFam.2.2.2 t₀ ht₀
    }, rfl⟩
  have hMkKnot : ∀ (V : List R3),
      IsSimplePoly V → ValidRoundingRadius V (1 / 65536 : ℝ) →
      ∃ K : Knot, K.curve = smoothCornerRound V (1 / 65536 : ℝ) := by
    intro V hS hV
    have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound V (1 / 65536 : ℝ) θ) :=
      parametric_corner_round_knot_family V.length (fun _ => V) (fun _ => (1 / 65536 : ℝ))
        (fun _ => rfl) (fun _ => contDiff_const) contDiff_const
        (fun _ => ⟨by norm_num, by norm_num⟩)
        (fun _ _ => hS) (fun _ _ => hV)
    exact hFamKnot _ 0 hFam ⟨le_rfl, zero_le_one⟩
  let avoid_BG : Set R3 := rbgTorus3 ∪ Set.range B_vt.curve
  have hIsoStep : ∀ (K₁ K₂ : Knot) (Ψ : AmbientIsotopy),
      Disjoint (Set.range K₁.curve) (Set.range B_vt.curve) →
      gaussLinking K₁.curve B_vt.curve = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid_BG, Ψ.H t x = x) →
      Ψ.H 1 '' Set.range K₁.curve = Set.range K₂.curve →
      RBGAnnulusStep B_vt 0 K₁ 0 B_vt 0 K₂ 0 ∧
      Disjoint (Set.range K₂.curve) (Set.range B_vt.curve) ∧
      gaussLinking K₂.curve B_vt.curve = 0 := by
    intro K₁ K₂ Ψ hDisj₁ hLk₁ hFix Ψ_img
    have hFix_tor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x :=
      fun t ht x hx => hFix t ht x (Or.inl hx)
    have hFix_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.range B_vt.curve, Ψ.H t x = x :=
      fun t ht x hx => hFix t ht x (Or.inr hx)
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hB_img : Ψ.H 1 '' Set.range B_vt.curve = Set.range B_vt.curve := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [hFix_B 1 h1_mem x hx]
      · intro hy
        exact ⟨y, hy, hFix_B 1 h1_mem y hy⟩
    have hStep : RBGAnnulusStep B_vt 0 K₁ 0 B_vt 0 K₂ 0 :=
      RBGAnnulusStep.isotopy B_vt 0 K₁ 0 B_vt K₂ Ψ hFix_tor hB_img Ψ_img
    have hDisj₂ : Disjoint (Set.range K₂.curve) (Set.range B_vt.curve) := by
      rw [Set.disjoint_left]
      intro y hyK₂ hyB
      rw [← Ψ_img] at hyK₂
      rcases hyK₂ with ⟨x, hxK₁, hy_eq⟩
      have hx_eq_y : x = y := by
        calc x = Ψ.Hinv 1 (Ψ.H 1 x) := (Ψ.inv_left 1 x).symm
          _ = Ψ.Hinv 1 y := by rw [hy_eq]
          _ = Ψ.Hinv 1 (Ψ.H 1 y) := by rw [hFix_B 1 h1_mem y hyB]
          _ = y := Ψ.inv_left 1 y
      subst hx_eq_y
      exact Set.disjoint_left.mp hDisj₁ hxK₁ hyB
    have hLk₂ : gaussLinking K₂.curve B_vt.curve = 0 :=
      hZeroLk hGauss K₁ K₂ B_vt Ψ hDisj₁ hFix_B Ψ_img hLk₁
    exact ⟨hStep, hDisj₂, hLk₂⟩
  obtain ⟨hClosed_tor, hClosed_avoid, hLen_rot, hSimp_rot, hValid_rot, hDisj_rot_avoid,
      hBox_avoid, hBvt_far, hCollar_rot_raw,
      ⟨η_out, hEta_pos, hEta_out_raw⟩, hIso_rot_fn,
      ⟨W_base, W_dir, hBaseDir, hZip⟩, hWbuf_valid,
      ⟨W_mid, Γ_rem, hSimp_mid, hValid_mid, hFam_rem, hDisj_rem, hRem0, hRem1, hIso_mid_fn⟩⟩ :=
    collinear_riser_and_buffer_splice_tools hAvoidIso B_vt L₁ L₂ gx gy ε_s
      hBvt hMiter hEps hSlot
  have hFamStep : ∀ (K₁ K₂ : Knot) (Γ : ℝ → ℝ → R3),
      IsSmoothKnotFamily Γ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ t)) avoid_BG) →
      Set.range (Γ 0) = Set.range K₁.curve →
      Set.range (Γ 1) = Set.range K₂.curve →
      gaussLinking K₁.curve B_vt.curve = 0 →
      RBGAnnulusStep B_vt 0 K₁ 0 B_vt 0 K₂ 0 ∧
      gaussLinking K₂.curve B_vt.curve = 0 := by
    intro K₁ K₂ Γ hFam hDisjFam hR0 hR1 hLk₁
    obtain ⟨Ψ, hFix, hImg⟩ := hLiftFam avoid_BG hClosed_avoid Γ hFam hDisjFam
    rw [hR0, hR1] at hImg
    have hDisj₁ : Disjoint (Set.range K₁.curve) (Set.range B_vt.curve) := by
      rw [← hR0]
      exact Disjoint.mono_right Set.subset_union_right (hDisjFam 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨hSt, _, hLk₂⟩ := hIsoStep K₁ K₂ Ψ hDisj₁ hLk₁ hFix hImg
    exact ⟨hSt, hLk₂⟩
  
  obtain ⟨G_rot, hGrot_eq⟩ := hMkKnot (riserRotVerts L₁ L₂ gx gy ε_s) hSimp_rot hValid_rot
  obtain ⟨Ψ_rot, hFix_rot, hImg_rot⟩ := hIso_rot_fn G_cur G_rot hGcur_eq hGrot_eq
  have hDisj_rot : Disjoint (Set.range G_rot.curve) avoid_BG := by
    rwa [hGrot_eq]
  have hDisj_cur : Disjoint (Set.range G_cur.curve) (Set.range B_vt.curve) := by
    rw [Set.disjoint_left]
    intro x hxCur hxB
    have hxFix : Ψ_rot.H 1 x = x := hFix_rot 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hxB)
    have hxRot : x ∈ Set.range G_rot.curve := by
      rw [← hImg_rot]
      exact ⟨x, hxCur, hxFix⟩
    exact Set.disjoint_left.mp hDisj_rot hxRot (Or.inr hxB)
  obtain ⟨hStep1, _, hLk_rot⟩ := hIsoStep G_cur G_rot Ψ_rot hDisj_cur hLk_cur hFix_rot hImg_rot
  
  have hCollar_rot :
      let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
      let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
      ∀ φ ∈ Set.Icc (-(2 * δ₁)) (2 * δ₁),
        G_rot.curve φ =
          BraidClosure.mkR3 gx gy 0 +
            φ • (((n_G : ℝ) / (2 * Real.pi)) • BraidClosure.mkR3 0 0 (-ε_s * (80 / 1024 : ℝ))) := by
    intro n_G δ₁ φ hφ
    rw [hGrot_eq]
    exact hCollar_rot_raw φ hφ
  have hEta_out :
      let n_G := (riserRotVerts L₁ L₂ gx gy ε_s).length
      let δ₁ := 8 * Real.pi / (35 * (n_G : ℝ))
      ∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁),
        ∀ x : R3, ‖x - G_rot.curve θ‖ < η_out →
          x ∉ eqRibbonThickBox gx gy ∨ (12 / 1024 : ℝ) < |x 2| := by
    intro n_G δ₁ θ hθ x hx
    rw [hGrot_eq] at hx
    exact hEta_out_raw θ hθ x hx
  obtain ⟨r_G, r_B, τ₁, τ_B, τ_sum, K_sum, σ₁, σ₂, γ₁, γ₂,
      hrG_pos, hrG_le, hrB_pos, hrB_le, hPush_B, hBandSum, hLk_sum, hWit⟩ :=
    equatorial_ribbon_collar_band_attachment hBand B_vt G_rot L₁ L₂ gx gy ε_s η_out
      hBvt hMiter hEps hSlot hClosed_tor hLen_rot hSimp_rot hValid_rot
      hGrot_eq hDisj_rot hBvt_far hCollar_rot hEta_pos hEta_out hLk_rot
  have hStep2 : RBGAnnulusStep B_vt 0 G_rot 0 B_vt 0 K_sum 0 :=
    RBGAnnulusStep.slide_G_over_B B_vt 0 G_rot 0 K_sum 0 hBandSum
  
  have hrB4_mem : r_B / 4 ∈ Set.Ioc (0 : ℝ) (5 / 16384) := ⟨by linarith, by linarith⟩
  obtain ⟨hSimp_W0, hValid_W0, hDisj_W0⟩ := hWbuf_valid (r_B / 4) hrB4_mem
  obtain ⟨G_buf0, hGbuf0_eq⟩ := hMkKnot _ hSimp_W0 hValid_W0
  obtain ⟨Γ_A, Γ_B, hFam_A, hFam_B, hDisj_A, hDisj_B, hRange_A0, hRange_A1, hRange_B1⟩ :=
    band_uturn_polar_rounding_and_straightening
      B_vt G_rot K_sum L₁ L₂ gx gy ε_s r_G r_B τ₁ τ_B τ_sum σ₁ σ₂ γ₁ γ₂
      hBvt hMiter hEps hSlot hBox_avoid hLen_rot hSimp_rot hValid_rot
      hGrot_eq hDisj_rot hrG_pos hrG_le hrB_pos hrB_le
      hSimp_W0 hValid_W0 hDisj_W0 hPush_B hWit
  obtain ⟨K_mid, hKmid_eq⟩ := hFamKnot Γ_A 1 hFam_A ⟨zero_le_one, le_rfl⟩
  have hR_A1 : Set.range (Γ_A 1) = Set.range K_mid.curve := by rw [hKmid_eq]
  obtain ⟨hStep3, hLk_mid⟩ := hFamStep K_sum K_mid Γ_A hFam_A hDisj_A hRange_A0 hR_A1 hLk_sum
  have hR_B0 : Set.range (Γ_B 0) = Set.range K_mid.curve := by rw [← hRange_A1, hKmid_eq]
  have hR_B1 : Set.range (Γ_B 1) = Set.range G_buf0.curve := by rw [hRange_B1, hGbuf0_eq]
  obtain ⟨hStep4, hLk_buf0⟩ := hFamStep K_mid G_buf0 Γ_B hFam_B hDisj_B hR_B0 hR_B1 hLk_mid
  
  have hu1_mem : (5 / 16384 : ℝ) ∈ Set.Ioc (0 : ℝ) (5 / 16384) := ⟨by norm_num, le_rfl⟩
  obtain ⟨hSimp_W1, hValid_W1, _⟩ := hWbuf_valid (5 / 16384) hu1_mem
  obtain ⟨G_buf1, hGbuf1_eq⟩ := hMkKnot _ hSimp_W1 hValid_W1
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
  let u_fn : ℝ → ℝ := fun t => (1 - symmStep t) * (r_B / 4) + symmStep t * (5 / 16384 : ℝ)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u_fn :=
    ((contDiff_const.sub hSmoothSymm).mul contDiff_const).add (hSmoothSymm.mul contDiff_const)
  have hu_mem : ∀ t : ℝ, u_fn t ∈ Set.Ioc (0 : ℝ) (5 / 16384) := by
    intro t
    obtain ⟨hs0, hs1⟩ := hSymm_bounds t
    dsimp only [u_fn]
    exact ⟨by nlinarith, by nlinarith⟩
  have hu0 : u_fn 0 = r_B / 4 := by
    dsimp only [u_fn]
    rw [hSymm0]
    ring
  have hu1 : u_fn 1 = 5 / 16384 := by
    dsimp only [u_fn]
    rw [hSymm1]
    ring
  let V_infl : ℝ → List R3 :=
    fun t => L₁ ++ splicedMiterBlockBufferedAt (u_fn t) gx gy ε_s ++ L₂
  have hZip' : ∀ u : ℝ,
      L₁ ++ splicedMiterBlockBufferedAt u gx gy ε_s ++ L₂ =
        List.zipWith (fun a b => a + u • b) W_base W_dir := hZip
  have hLen_infl : ∀ t : ℝ, (V_infl t).length = W_base.length := by
    intro t
    dsimp only [V_infl]
    rw [hZip' (u_fn t), List.length_zipWith, hBaseDir, min_self]
  have hGet_congr : ∀ {L_a L_b : List R3} (h : L_a = L_b) (k : ℕ) (hk : k < L_a.length),
      L_a[k]'hk = L_b[k]'(h ▸ hk) := by
    rintro L_a _ rfl k hk
    rfl
  have hVert_infl : ∀ i : Fin W_base.length,
      ContDiff ℝ (⊤ : ℕ∞) (fun t => (V_infl t)[i.val]'(by rw [hLen_infl t]; exact i.isLt)) := by
    intro i
    have h_eq_fn :
        (fun t => (V_infl t)[i.val]'(by rw [hLen_infl t]; exact i.isLt)) =
          fun t => W_base[i.val]'i.isLt + u_fn t • (W_dir[i.val]'(hBaseDir ▸ i.isLt)) := by
      funext t
      dsimp only [V_infl]
      rw [hGet_congr (hZip' (u_fn t)) i.val _]
      simp only [List.getElem_zipWith]
    rw [h_eq_fn]
    exact contDiff_const.add (hu_smooth.smul contDiff_const)
  have hFam_infl :
      IsSmoothKnotFamily (fun t θ => smoothCornerRound (V_infl t) (1 / 65536 : ℝ) θ) :=
    parametric_corner_round_knot_family W_base.length V_infl (fun _ => (1 / 65536 : ℝ))
      hLen_infl hVert_infl contDiff_const
      (fun _ => ⟨by norm_num, by norm_num⟩)
      (fun t _ => (hWbuf_valid (u_fn t) (hu_mem t)).1)
      (fun t _ => (hWbuf_valid (u_fn t) (hu_mem t)).2.1)
  have hDisj_infl : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Disjoint (Set.range (smoothCornerRound (V_infl t) (1 / 65536 : ℝ))) avoid_BG :=
    fun t _ => (hWbuf_valid (u_fn t) (hu_mem t)).2.2
  have hR_infl0 :
      Set.range (smoothCornerRound (V_infl 0) (1 / 65536 : ℝ)) = Set.range G_buf0.curve := by
    dsimp only [V_infl]
    rw [hu0, hGbuf0_eq]
  have hR_infl1 :
      Set.range (smoothCornerRound (V_infl 1) (1 / 65536 : ℝ)) = Set.range G_buf1.curve := by
    dsimp only [V_infl]
    rw [hu1, hGbuf1_eq]
  obtain ⟨hStep5, hLk_buf1⟩ :=
    hFamStep G_buf0 G_buf1 _ hFam_infl hDisj_infl hR_infl0 hR_infl1 hLk_buf0
  
  have ⟨_, _, _, _, _, _, _, _, _, hSimp_after, hValid_after, _, _⟩ := hSlot
  obtain ⟨G_mid, hGmid_eq⟩ := hMkKnot W_mid hSimp_mid hValid_mid
  obtain ⟨G_raw, hGraw_eq⟩ :=
    hMkKnot (L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂) hSimp_after hValid_after
  have hR_rem0 : Set.range (Γ_rem 0) = Set.range G_buf1.curve := by rw [hRem0, hGbuf1_eq]
  have hR_rem1 : Set.range (Γ_rem 1) = Set.range G_mid.curve := by rw [hRem1, hGmid_eq]
  obtain ⟨hStep6, hLk_gmid⟩ :=
    hFamStep G_buf1 G_mid Γ_rem hFam_rem hDisj_rem hR_rem0 hR_rem1 hLk_buf1
  obtain ⟨Ψ_mid, hFix_mid, hImg_mid⟩ := hIso_mid_fn G_mid G_raw hGmid_eq hGraw_eq
  have hDisj_gmid : Disjoint (Set.range G_mid.curve) (Set.range B_vt.curve) := by
    rw [← hR_rem1]
    exact Disjoint.mono_right Set.subset_union_right (hDisj_rem 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨hStep7, _, hLk_raw⟩ :=
    hIsoStep G_mid G_raw Ψ_mid hDisj_gmid hLk_gmid hFix_mid hImg_mid
  
  have hChain_all : RBGAnnulusChain B_vt 0 G_cur 0 B_vt 0 G_raw 0 :=
    RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep1
      (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep2
        (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep3
          (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep4
            (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep5
              (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep6
                (RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep7
                  (RBGAnnulusChain.refl B_vt 0 G_raw 0)))))))
  exact ⟨G_raw, hGraw_eq, hChain_all, hLk_raw⟩


theorem fle_bvh_interval_sat_soundness (Va_t2 Vb_t2 : List (ℤ × ℤ × ℤ)) (checkB : Bool)
    (hChk : fle_checkIntervalT2 Va_t2 Vb_t2 checkB = true) :
    let Va := Va_t2.map fle_q163840ToR3
    let Vb := Vb_t2.map fle_q163840ToR3
    let B_set := Set.range (smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    Va.length = Vb.length ∧
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let V_α := fle_lerpPoly Va Vb α
      IsSimplePoly V_α ∧
      ValidRoundingRadius V_α (1 / 65536 : ℝ) ∧
      Disjoint (plPolyImage V_α) rbgTorus3 ∧
      (∀ k : Fin V_α.length, Disjoint (cornerTri V_α (1 / 65536 : ℝ) k) rbgTorus3) ∧
      Disjoint (Set.range (smoothCornerRound V_α (1 / 65536 : ℝ))) rbgTorus3 ∧
      (checkB = true →
        Disjoint (plPolyImage V_α) B_set ∧
        (∀ k : Fin V_α.length, Disjoint (cornerTri V_α (1 / 65536 : ℝ) k) B_set) ∧
        Disjoint (Set.range (smoothCornerRound V_α (1 / 65536 : ℝ))) B_set) :=
by
  intro Va Vb B_set
  let qBigToR3 (p : ℤ × ℤ × ℤ) : R3 :=
    BraidClosure.mkR3
      ((p.1 : ℝ) / 10737418240)
      ((p.2.1 : ℝ) / 10737418240)
      ((p.2.2 : ℝ) / 10737418240)
  let listHullBig (S : List (ℤ × ℤ × ℤ)) : Set R3 :=
    convexHull ℝ (qBigToR3 '' {p | p ∈ S})
  let BBoxBoundsPts (b : fle_BBox3) (S : List (ℤ × ℤ × ℤ)) : Prop :=
    ∀ p ∈ S,
      b.xlo ≤ p.1 ∧ p.1 ≤ b.xhi ∧
      b.ylo ≤ p.2.1 ∧ p.2.1 ≤ b.yhi ∧
      b.zlo ≤ p.2.2 ∧ p.2.2 ≤ b.zhi

  
  
  
  have hCloneZ : ∀ z : ℤ, fle_cloneZ z = some z := by
    intro z; cases z <;> rfl
  have hCloneList : ∀ L : List (ℤ × ℤ × ℤ), fle_cloneZ3List L = some L := by
    intro L
    induction L with
    | nil => rfl
    | cons p rest ih =>
        simp only [fle_cloneZ3List, hCloneZ p.1, hCloneZ p.2.1, hCloneZ p.2.2, ih]
  have hForceBBox : ∀ b : fle_BBox3, fle_forceBBox b = some b := by
    intro b
    cases b
    simp only [fle_forceBBox, hCloneZ]
  have hNatBle : ∀ x y : ℕ, Nat.ble x y = decide (x ≤ y) := by
    intro x
    induction x with
    | zero => intro y; simp [Nat.ble]
    | succ x ih => intro y; cases y <;> simp [Nat.ble, ih]
  have hLtZ : ∀ a b : ℤ, fle_ltZ a b = true ↔ a < b := by
    intro a b
    cases a <;> cases b <;>
      simp [fle_ltZ, hNatBle, Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  have hMinZ : ∀ a b : ℤ, fle_minZ a b = min a b := by
    intro a b
    unfold fle_minZ
    cases hb : fle_ltZ a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : b ≤ a := by
        have h' : ¬ a < b := fun hab => by rw [(hLtZ a b).mpr hab] at hb; cases hb
        omega
      exact (min_eq_right hge).symm
    · simp only [↓reduceIte]
      exact (min_eq_left (le_of_lt ((hLtZ a b).mp hb))).symm
  have hMaxZ : ∀ a b : ℤ, fle_maxZ a b = max a b := by
    intro a b
    unfold fle_maxZ
    cases hb : fle_ltZ b a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : a ≤ b := by
        have h' : ¬ b < a := fun hba => by rw [(hLtZ b a).mpr hba] at hb; cases hb
        omega
      exact (max_eq_right hle).symm
    · simp only [↓reduceIte]
      exact (max_eq_left (le_of_lt ((hLtZ b a).mp hb))).symm

  have hSub_refl : ∀ b : fle_BBox3, fbs_BBoxSub b b :=
    fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hSub_trans : ∀ {b₁ b₂ b₃ : fle_BBox3},
      fbs_BBoxSub b₁ b₂ → fbs_BBoxSub b₂ b₃ → fbs_BBoxSub b₁ b₃ := by
    rintro b₁ b₂ b₃ ⟨x1, x2, y1, y2, z1, z2⟩ ⟨x1', x2', y1', y2', z1', z2'⟩
    exact ⟨le_trans x1' x1, le_trans x2 x2',
           le_trans y1' y1, le_trans y2 y2',
           le_trans z1' z1, le_trans z2 z2'⟩

  have hStep3_BVH :
      (∀ (S : List (ℤ × ℤ × ℤ)), BBoxBoundsPts (fle_bboxOf S) S) ∧
      (∀ (b₁ b₂ : fle_BBox3),
        fbs_BBoxSub b₁ (fle_unionBBox b₁ b₂) ∧ fbs_BBoxSub b₂ (fle_unionBBox b₁ b₂)) ∧
      (∀ {b₁' b₁ b₂' b₂ : fle_BBox3},
        fbs_BBoxSub b₁' b₁ → fbs_BBoxSub b₂' b₂ →
        fle_bboxDisj b₁ b₂ = true → fle_bboxDisj b₁' b₂' = true) ∧
      (∀ {α : Type} (p : α → Bool) (d : ℕ) (items : List (fle_BBox3 × α)),
        fle_bvhAll p (fle_buildBVHLoop d (items.map (fun x => fle_BVH.leaf x.1 x.2))) = true →
        ∀ x ∈ items, p x.2 = true) ∧
      (∀ {α β : Type} (f : α → β → Bool) (d₁ d₂ : ℕ)
          (items₁ : List (fle_BBox3 × α)) (items₂ : List (fle_BBox3 × β)),
        fle_bvhCross f
          (fle_buildBVHLoop d₁ (items₁.map (fun x => fle_BVH.leaf x.1 x.2)))
          (fle_buildBVHLoop d₂ (items₂.map (fun y => fle_BVH.leaf y.1 y.2))) = true →
        ∀ x ∈ items₁, ∀ y ∈ items₂, fle_bboxDisj x.1 y.1 = true ∨ f x.2 y.2 = true) ∧
      (∀ {α : Type} (f : α → α → Bool) (d : ℕ) (items : List (fle_BBox3 × α)),
        fle_bvhAllPairs f (fle_buildBVHLoop d (items.map (fun x => fle_BVH.leaf x.1 x.2))) = true →
        ∀ (i j : ℕ) (hi : i < items.length) (hj : j < items.length), i < j →
          fle_bboxDisj (items[i]'hi).1 (items[j]'hj).1 = true ∨
          f (items[i]'hi).2 (items[j]'hj).2 = true) := by
    have hLoop : ∀ (ps : List (ℤ × ℤ × ℤ)) (xlo xhi ylo yhi zlo zhi : ℤ),
        let b := fle_bboxLoop ps xlo xhi ylo yhi zlo zhi
        fbs_BBoxSub ⟨xlo, xhi, ylo, yhi, zlo, zhi⟩ b ∧ BBoxBoundsPts b ps := by
      intro ps
      induction ps with
      | nil =>
          intro xlo xhi ylo yhi zlo zhi
          exact ⟨hSub_refl _, fun _ h => nomatch h⟩
      | cons q qs ih =>
          intro xlo xhi ylo yhi zlo zhi
          simp only [fle_bboxLoop, hMinZ, hMaxZ]
          have hIH := ih (min q.1 xlo) (max q.1 xhi)
            (min q.2.1 ylo) (max q.2.1 yhi) (min q.2.2 zlo) (max q.2.2 zhi)
          refine ⟨hSub_trans ?_ hIH.1, ?_⟩
          · exact ⟨min_le_right _ _, le_max_right _ _,
                   min_le_right _ _, le_max_right _ _,
                   min_le_right _ _, le_max_right _ _⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hqs
            · have hqSub : fbs_BBoxSub ⟨p.1, p.1, p.2.1, p.2.1, p.2.2, p.2.2⟩
                  (fle_bboxLoop qs (min p.1 xlo) (max p.1 xhi)
                    (min p.2.1 ylo) (max p.2.1 yhi) (min p.2.2 zlo) (max p.2.2 zhi)) :=
                hSub_trans
                  ⟨min_le_left _ _, le_max_left _ _,
                   min_le_left _ _, le_max_left _ _,
                   min_le_left _ _, le_max_left _ _⟩
                  hIH.1
              exact ⟨hqSub.1, hqSub.2.1, hqSub.2.2.1, hqSub.2.2.2.1, hqSub.2.2.2.2.1, hqSub.2.2.2.2.2⟩
            · exact hIH.2 p hqs
    have hBBoxOf : ∀ S : List (ℤ × ℤ × ℤ), BBoxBoundsPts (fle_bboxOf S) S := by
      intro S
      rcases S with _ | ⟨p₀, ps⟩
      · intro _ h; nomatch h
      · simp only [fle_bboxOf]
        have hL := hLoop ps p₀.1 p₀.1 p₀.2.1 p₀.2.1 p₀.2.2 p₀.2.2
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hps
        · exact ⟨hL.1.1, hL.1.2.1, hL.1.2.2.1, hL.1.2.2.2.1, hL.1.2.2.2.2.1, hL.1.2.2.2.2.2⟩
        · exact hL.2 p hps
    have hUnion : ∀ b₁ b₂ : fle_BBox3,
        fbs_BBoxSub b₁ (fle_unionBBox b₁ b₂) ∧ fbs_BBoxSub b₂ (fle_unionBBox b₁ b₂) := by
      intro b₁ b₂
      simp only [fbs_BBoxSub, fle_unionBBox, hMinZ, hMaxZ]
      exact ⟨⟨min_le_left _ _, le_max_left _ _,
              min_le_left _ _, le_max_left _ _,
              min_le_left _ _, le_max_left _ _⟩,
             ⟨min_le_right _ _, le_max_right _ _,
              min_le_right _ _, le_max_right _ _,
              min_le_right _ _, le_max_right _ _⟩⟩
    have hDisjMono : ∀ {b₁' b₁ b₂' b₂ : fle_BBox3},
        fbs_BBoxSub b₁' b₁ → fbs_BBoxSub b₂' b₂ →
        fle_bboxDisj b₁ b₂ = true → fle_bboxDisj b₁' b₂' = true := by
      rintro b₁' b₁ b₂' b₂ ⟨x1, x2, y1, y2, z1, z2⟩ ⟨x1', x2', y1', y2', z1', z2'⟩ hD
      unfold fle_bboxDisj at hD ⊢
      simp only [Bool.or_eq_true, hLtZ] at hD ⊢
      omega
    have hLeafSub : ∀ {α : Type} (t : fle_BVH α),
        fbs_BoxConsistent t → ∀ x ∈ fbs_bvhLeafPairs t, fbs_BBoxSub x.1 (fle_bvhBox t) := by
      intro α t
      induction t with
      | empty => intro _ _ hx; nomatch hx
      | leaf b a =>
          intro _ x hx
          simp only [fbs_bvhLeafPairs, List.mem_singleton] at hx
          subst hx
          exact hSub_refl b
      | node b l r ihl ihr =>
          rintro ⟨hcl, hcr, hsl, hsr⟩ x hx
          rcases List.mem_append.mp hx with hxl | hxr
          · exact hSub_trans (ihl hcl x hxl) hsl
          · exact hSub_trans (ihr hcr x hxr) hsr
    have hMergeSpec : ∀ {α : Type} (k : ℕ) (ts : List (fle_BVH α)),
        ts.length = k →
        (∀ t ∈ ts, fbs_BoxConsistent t) →
        (fle_mergeBVHPairs ts).flatMap fbs_bvhLeafPairs = ts.flatMap fbs_bvhLeafPairs ∧
        (∀ t' ∈ fle_mergeBVHPairs ts, fbs_BoxConsistent t') := by
      intro α k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro ts hk hAll
          rcases ts with _ | ⟨t₁, _ | ⟨t₂, rest⟩⟩
          · exact ⟨rfl, fun _ h => nomatch h⟩
          · exact ⟨rfl, hAll⟩
          · simp only [fle_mergeBVHPairs, hForceBBox]
            have hRest := ih rest.length (by subst hk; simp) rest rfl
              (fun t ht => hAll t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
            refine ⟨?_, ?_⟩
            · simp only [List.flatMap_cons, fbs_bvhLeafPairs, hRest.1, List.append_assoc]
            · intro t' ht'
              rcases List.mem_cons.mp ht' with rfl | hmem
              · have hU := hUnion (fle_bvhBox t₁) (fle_bvhBox t₂)
                exact ⟨hAll t₁ (by simp),
                       hAll t₂ (by simp),
                       hU.1, hU.2⟩
              · exact hRest.2 t' hmem
    have hSeqSpec : ∀ {α : Type} (k : ℕ) (ts : List (fle_BVH α)),
        ts.length = k →
        (∀ t ∈ ts, fbs_BoxConsistent t) →
        fbs_bvhLeafPairs (fle_buildBVHSeq ts) = ts.flatMap fbs_bvhLeafPairs ∧
        fbs_BoxConsistent (fle_buildBVHSeq ts) := by
      intro α k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro ts hk hAll
          rcases ts with _ | ⟨t₁, _ | ⟨t₂, rest⟩⟩
          · exact ⟨rfl, trivial⟩
          · refine ⟨?_, hAll t₁ (by simp)⟩
            simp only [fle_buildBVHSeq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          · have hRest := ih (t₂ :: rest).length (by subst hk; simp) (t₂ :: rest) rfl
              (fun t ht => hAll t (List.mem_cons_of_mem _ ht))
            have hU := hUnion (fle_bvhBox t₁) (fle_bvhBox (fle_buildBVHSeq (t₂ :: rest)))
            change fbs_bvhLeafPairs (fle_BVH.node _ t₁ (fle_buildBVHSeq (t₂ :: rest))) = _ ∧
              fbs_BoxConsistent (fle_BVH.node _ t₁ (fle_buildBVHSeq (t₂ :: rest)))
            refine ⟨?_, hAll t₁ (by simp), hRest.2, hU.1, hU.2⟩
            simp only [fbs_bvhLeafPairs, hRest.1, List.flatMap_cons]
    have hLoopSpec : ∀ {α : Type} (d : ℕ) (ts : List (fle_BVH α)),
        (∀ t ∈ ts, fbs_BoxConsistent t) →
        fbs_bvhLeafPairs (fle_buildBVHLoop d ts) = ts.flatMap fbs_bvhLeafPairs ∧
        fbs_BoxConsistent (fle_buildBVHLoop d ts) := by
      intro α d
      induction d with
      | zero =>
          intro ts hAll
          exact hSeqSpec ts.length ts rfl hAll
      | succ d ih =>
          intro ts hAll
          rcases ts with _ | ⟨t₁, _ | ⟨t₂, rest⟩⟩
          · exact ⟨rfl, trivial⟩
          · refine ⟨?_, hAll t₁ (by simp)⟩
            simp only [fle_buildBVHLoop, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          · change fbs_bvhLeafPairs (fle_buildBVHLoop d (fle_mergeBVHPairs (t₁ :: t₂ :: rest))) = _ ∧
              fbs_BoxConsistent (fle_buildBVHLoop d (fle_mergeBVHPairs (t₁ :: t₂ :: rest)))
            have hM := hMergeSpec (t₁ :: t₂ :: rest).length (t₁ :: t₂ :: rest) rfl hAll
            have hIH := ih (fle_mergeBVHPairs (t₁ :: t₂ :: rest)) hM.2
            exact ⟨hIH.1.trans hM.1, hIH.2⟩
    have hLeavesFlat : ∀ {α : Type} (items : List (fle_BBox3 × α)),
        (items.map (fun x => fle_BVH.leaf x.1 x.2)).flatMap fbs_bvhLeafPairs = items ∧
        (∀ t ∈ items.map (fun x => fle_BVH.leaf x.1 x.2), fbs_BoxConsistent t) := by
      intro α items
      refine ⟨?_, ?_⟩
      · induction items with
        | nil => rfl
        | cons x xs ih =>
            rcases x with ⟨b, a⟩
            simpa [fbs_bvhLeafPairs] using ih
      · intro t ht
        rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
        exact trivial
    have hBuildItems : ∀ {α : Type} (d : ℕ) (items : List (fle_BBox3 × α)),
        let t := fle_buildBVHLoop d (items.map (fun x => fle_BVH.leaf x.1 x.2))
        fbs_bvhLeafPairs t = items ∧ fbs_BoxConsistent t := by
      intro α d items
      have hLF := hLeavesFlat items
      have hLS := hLoopSpec d (items.map (fun x => fle_BVH.leaf x.1 x.2)) hLF.2
      exact ⟨hLS.1.trans hLF.1, hLS.2⟩
    have hAllTree : ∀ {α : Type} (p : α → Bool) (t : fle_BVH α),
        fle_bvhAll p t = true → ∀ x ∈ fbs_bvhLeafPairs t, p x.2 = true := by
      intro α p t
      induction t with
      | empty => intro _ _ hx; nomatch hx
      | leaf b a =>
          intro h x hx
          simp only [fbs_bvhLeafPairs, List.mem_singleton] at hx
          subst hx
          exact h
      | node b l r ihl ihr =>
          intro h x hx
          simp only [fle_bvhAll, Bool.and_eq_true] at h
          rcases List.mem_append.mp hx with hxl | hxr
          · exact ihl h.1 x hxl
          · exact ihr h.2 x hxr
    have hCrossLeafTree : ∀ {α β : Type} (f : α → β → Bool) (bA : fle_BBox3) (a : α) (t₂ : fle_BVH β),
        fbs_BoxConsistent t₂ → fle_bvhCrossLeaf f bA a t₂ = true →
        ∀ y ∈ fbs_bvhLeafPairs t₂, fle_bboxDisj bA y.1 = true ∨ f a y.2 = true := by
      intro α β f bA a t₂
      induction t₂ with
      | empty => intro _ _ _ hy; nomatch hy
      | leaf bB b =>
          intro _ h y hy
          simp only [fbs_bvhLeafPairs, List.mem_singleton] at hy
          subst hy
          exact Bool.or_eq_true_iff.mp h
      | node bB r₁ r₂ ihr₁ ihr₂ =>
          intro hc h y hy
          simp only [fle_bvhCrossLeaf, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with hDisj | ⟨hr₁, hr₂⟩
          · exact Or.inl (hDisjMono (hSub_refl bA) (hLeafSub (fle_BVH.node bB r₁ r₂) hc y hy) hDisj)
          · rcases List.mem_append.mp hy with hy₁ | hy₂
            · exact ihr₁ hc.1 hr₁ y hy₁
            · exact ihr₂ hc.2.1 hr₂ y hy₂
    have hCrossTree : ∀ {α β : Type} (f : α → β → Bool) (t₁ : fle_BVH α) (t₂ : fle_BVH β),
        fbs_BoxConsistent t₁ → fbs_BoxConsistent t₂ → fle_bvhCross f t₁ t₂ = true →
        ∀ x ∈ fbs_bvhLeafPairs t₁, ∀ y ∈ fbs_bvhLeafPairs t₂,
          fle_bboxDisj x.1 y.1 = true ∨ f x.2 y.2 = true := by
      intro α β f t₁
      induction t₁ with
      | empty => intro _ _ _ _ _ hx; nomatch hx
      | leaf bA a =>
          intro t₂ _ hc₂ h x hx y hy
          simp only [fbs_bvhLeafPairs, List.mem_singleton] at hx
          subst hx
          exact hCrossLeafTree f bA a t₂ hc₂ h y hy
      | node bA l₁ l₂ ihl₁ ihl₂ =>
          intro t₂ hc₁ hc₂ h x hx y hy
          cases t₂ with
          | empty => nomatch hy
          | leaf bB b =>
              simp only [fle_bvhCross, Bool.or_eq_true, Bool.and_eq_true] at h
              rcases h with hDisj | ⟨h₁, h₂⟩
              · simp only [fbs_bvhLeafPairs, List.mem_singleton] at hy
                subst hy
                exact Or.inl (hDisjMono (hLeafSub (fle_BVH.node bA l₁ l₂) hc₁ x hx) (hSub_refl bB) hDisj)
              · rcases List.mem_append.mp hx with hx₁ | hx₂
                · exact ihl₁ _ hc₁.1 hc₂ h₁ x hx₁ y hy
                · exact ihl₂ _ hc₁.2.1 hc₂ h₂ x hx₂ y hy
          | node bB r₁ r₂ =>
              simp only [fle_bvhCross, Bool.or_eq_true, Bool.and_eq_true] at h
              rcases h with hDisj | ⟨⟨⟨h₁₁, h₁₂⟩, h₂₁⟩, h₂₂⟩
              · exact Or.inl (hDisjMono
                  (hLeafSub (fle_BVH.node bA l₁ l₂) hc₁ x hx)
                  (hLeafSub (fle_BVH.node bB r₁ r₂) hc₂ y hy) hDisj)
              · rcases List.mem_append.mp hx with hx₁ | hx₂
                · rcases List.mem_append.mp hy with hy₁ | hy₂
                  · exact ihl₁ r₁ hc₁.1 hc₂.1 h₁₁ x hx₁ y hy₁
                  · exact ihl₁ r₂ hc₁.1 hc₂.2.1 h₁₂ x hx₁ y hy₂
                · rcases List.mem_append.mp hy with hy₁ | hy₂
                  · exact ihl₂ r₁ hc₁.2.1 hc₂.1 h₂₁ x hx₂ y hy₁
                  · exact ihl₂ r₂ hc₁.2.1 hc₂.2.1 h₂₂ x hx₂ y hy₂
    have hPairsTree : ∀ {α : Type} (f : α → α → Bool) (t : fle_BVH α),
        fbs_BoxConsistent t → fle_bvhAllPairs f t = true →
        ∀ (i j : ℕ) (hi : i < (fbs_bvhLeafPairs t).length) (hj : j < (fbs_bvhLeafPairs t).length),
          i < j →
          fle_bboxDisj ((fbs_bvhLeafPairs t)[i]'hi).1 ((fbs_bvhLeafPairs t)[j]'hj).1 = true ∨
          f ((fbs_bvhLeafPairs t)[i]'hi).2 ((fbs_bvhLeafPairs t)[j]'hj).2 = true := by
      intro α f t
      induction t with
      | empty =>
          intro _ _ i _ hi
          simp [fbs_bvhLeafPairs] at hi
      | leaf b a =>
          intro _ _ i j hi hj hij
          simp [fbs_bvhLeafPairs] at hi hj
          omega
      | node b l r ihl ihr =>
          intro hc h i j hi hj hij
          simp only [fle_bvhAllPairs, Bool.and_eq_true] at h
          rcases h with ⟨⟨hL, hR⟩, hCr⟩
          let L := fbs_bvhLeafPairs l
          let R := fbs_bvhLeafPairs r
          have hi' : i < (L ++ R).length := hi
          have hj' : j < (L ++ R).length := hj
          change fle_bboxDisj ((L ++ R)[i]'hi').1 ((L ++ R)[j]'hj').1 = true ∨
            f ((L ++ R)[i]'hi').2 ((L ++ R)[j]'hj').2 = true
          by_cases hjL : j < L.length
          · have hiL : i < L.length := Nat.lt_trans hij hjL
            rw [List.getElem_append_left hiL, List.getElem_append_left hjL]
            exact ihl hc.1 hL i j hiL hjL hij
          · have hjGe : L.length ≤ j := Nat.le_of_not_lt hjL
            have hjR : j - L.length < R.length := by
              rw [List.length_append] at hj'; omega
            by_cases hiL : i < L.length
            · rw [List.getElem_append_left hiL, List.getElem_append_right hjGe]
              exact hCrossTree f l r hc.1 hc.2.1 hCr
                (L[i]'hiL) (List.getElem_mem _)
                (R[j - L.length]'hjR) (List.getElem_mem _)
            · have hiGe : L.length ≤ i := Nat.le_of_not_lt hiL
              have hiR : i - L.length < R.length := by
                rw [List.length_append] at hi'; omega
              rw [List.getElem_append_right hiGe, List.getElem_append_right hjGe]
              exact ihr hc.2.1 hR (i - L.length) (j - L.length) hiR hjR (by omega)
    refine ⟨hBBoxOf, hUnion, hDisjMono, ?_, ?_, ?_⟩
    · intro α p d items hAll x hx
      have hB := hBuildItems d items
      rw [← hB.1] at hx
      exact hAllTree p _ hAll x hx
    · intro α β f d₁ d₂ items₁ items₂ hCr x hx y hy
      have hB₁ := hBuildItems d₁ items₁
      have hB₂ := hBuildItems d₂ items₂
      rw [← hB₁.1] at hx
      rw [← hB₂.1] at hy
      exact hCrossTree f _ _ hB₁.2 hB₂.2 hCr x hx y hy
    · intro α f d items hPr i j hi hj hij
      have hB := hBuildItems d items
      have hiT : i < (fbs_bvhLeafPairs (fle_buildBVHLoop d (items.map (fun x => fle_BVH.leaf x.1 x.2)))).length := by
        rw [hB.1]; exact hi
      have hjT : j < (fbs_bvhLeafPairs (fle_buildBVHLoop d (items.map (fun x => fle_BVH.leaf x.1 x.2)))).length := by
        rw [hB.1]; exact hj
      have hRes := hPairsTree f _ hB.2 hPr i j hiT hjT hij
      have hEqI : (fbs_bvhLeafPairs (fle_buildBVHLoop d (items.map (fun x => fle_BVH.leaf x.1 x.2))))[i]'hiT =
          items[i]'hi := by
        congr 1; exact hB.1
      have hEqJ : (fbs_bvhLeafPairs (fle_buildBVHLoop d (items.map (fun x => fle_BVH.leaf x.1 x.2))))[j]'hjT =
          items[j]'hj := by
        congr 1; exact hB.1
      simpa only [hEqI, hEqJ] using hRes

  
  
  
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hStep4_Sep :
      (∀ (bP : fle_BBox3) (P : List (ℤ × ℤ × ℤ)) (bQ : fle_BBox3) (Q : List (ℤ × ℤ × ℤ))
          (p₀ p₁ q₀ q₁ : ℤ × ℤ × ℤ),
        BBoxBoundsPts bP P → BBoxBoundsPts bQ Q →
        (fle_bboxDisj bP bQ = true ∨ fle_sepWithBBox bP P bQ Q p₀ p₁ q₀ q₁ = true) →
        Disjoint (listHullBig P) (listHullBig Q)) ∧
      (∀ (A_s B_s C_s : List (ℤ × ℤ × ℤ)) (a₀ b₀ c₀ : ℤ × ℤ × ℤ),
        fle_adjSepBool A_s B_s C_s a₀ b₀ c₀ = true →
        ∀ {X Y Z : R3},
          X ∈ listHullBig A_s → Y ∈ listHullBig B_s → Z ∈ listHullBig C_s →
          X ≠ Y ∧ segment ℝ X Y ∩ segment ℝ Y Z ⊆ {Y}) ∧
      (∀ (bS : fle_BBox3) (S_pts : List (ℤ × ℤ × ℤ)),
        BBoxBoundsPts bS S_pts → fle_avoidsTorusBig bS S_pts = true →
        Disjoint (listHullBig S_pts) rbgTorus3) := by
    let sBigR : ℝ := 10737418240
    have hsBigR_pos : (0 : ℝ) < sBigR := by norm_num
    let linForm (w : ℤ × ℤ × ℤ) (x : R3) : ℝ :=
      (w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2
    have hLin : ∀ w : ℤ × ℤ × ℤ, IsLinearMap ℝ (linForm w) := by
      intro w
      refine ⟨?_, ?_⟩
      · intro x y
        change (w.1 : ℝ) * (x 0 + y 0) + (w.2.1 : ℝ) * (x 1 + y 1) + (w.2.2 : ℝ) * (x 2 + y 2) = _
        dsimp [linForm]; ring
      · intro c x
        change (w.1 : ℝ) * (c * x 0) + (w.2.1 : ℝ) * (c * x 1) + (w.2.2 : ℝ) * (c * x 2) = _
        dsimp [linForm]; ring
    have hLinPt : ∀ (w p : ℤ × ℤ × ℤ),
        linForm w (qBigToR3 p) = (fle_dotZ w p : ℝ) / sBigR := by
      intro w p
      dsimp [linForm, qBigToR3, fle_dotZ, sBigR]
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      push_cast
      ring
    have hHullNil : listHullBig [] = ∅ := by
      dsimp [listHullBig]
      have hemp : (qBigToR3 '' {p : ℤ × ℤ × ℤ | p ∈ ([] : List (ℤ × ℤ × ℤ))}) = ∅ := by
        ext x; simp
      rw [hemp, convexHull_empty]
    have hStrictSep : ∀ (w : ℤ × ℤ × ℤ) (M : ℤ) (P Q : List (ℤ × ℤ × ℤ)),
        (∀ p ∈ P, fle_dotZ w p ≤ M) →
        (∀ q ∈ Q, M < fle_dotZ w q) →
        ∀ x ∈ listHullBig P, ∀ y ∈ listHullBig Q, linForm w x < linForm w y := by
      intro w M P Q hP hQ x hx y hy
      have hSubP : listHullBig P ⊆ {u : R3 | linForm w u ≤ (M : ℝ) / sBigR} := by
        apply convexHull_min
        · rintro u ⟨p, hp, rfl⟩
          change linForm w (qBigToR3 p) ≤ (M : ℝ) / sBigR
          rw [hLinPt]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hP p hp) (le_of_lt hsBigR_pos)
        · exact convex_halfSpace_le (hLin w) ((M : ℝ) / sBigR)
      have hSubQ : listHullBig Q ⊆ {u : R3 | ((M + 1 : ℤ) : ℝ) / sBigR ≤ linForm w u} := by
        apply convexHull_min
        · rintro u ⟨q, hq, rfl⟩
          change ((M + 1 : ℤ) : ℝ) / sBigR ≤ linForm w (qBigToR3 q)
          rw [hLinPt]
          have hq1 : M + 1 ≤ fle_dotZ w q := by
            have := hQ q hq; omega
          exact div_le_div_of_nonneg_right (by exact_mod_cast hq1) (le_of_lt hsBigR_pos)
        · exact convex_halfSpace_ge (hLin w) (((M + 1 : ℤ) : ℝ) / sBigR)
      have hxle : linForm w x ≤ (M : ℝ) / sBigR := hSubP hx
      have hyge : ((M + 1 : ℤ) : ℝ) / sBigR ≤ linForm w y := hSubQ hy
      have hgap : (M : ℝ) / sBigR < ((M + 1 : ℤ) : ℝ) / sBigR := by
        apply div_lt_div_of_pos_right _ hsBigR_pos
        push_cast; linarith
      linarith
    have hDisjSep : ∀ (w : ℤ × ℤ × ℤ) (M : ℤ) (P Q : List (ℤ × ℤ × ℤ)),
        (∀ p ∈ P, fle_dotZ w p ≤ M) →
        (∀ q ∈ Q, M < fle_dotZ w q) →
        Disjoint (listHullBig P) (listHullBig Q) := by
      intro w M P Q hP hQ
      exact Set.disjoint_left.mpr (fun x hxP hxQ =>
        lt_irrefl _ (hStrictSep w M P Q hP hQ x hxP x hxQ))
    have hFoldMax : ∀ (f : (ℤ × ℤ × ℤ) → ℤ) (p₀ : ℤ × ℤ × ℤ) (ps : List (ℤ × ℤ × ℤ)),
        let m := (ps.map f).foldr max (f p₀)
        (∃ pStar ∈ p₀ :: ps, m = f pStar) ∧ (∀ p ∈ p₀ :: ps, f p ≤ m) := by
      intro f p₀ ps
      induction ps generalizing p₀ with
      | nil =>
          exact ⟨⟨p₀, by simp, rfl⟩,
            fun p hp => by rcases List.mem_cons.mp hp with rfl | h; exact le_rfl; nomatch h⟩
      | cons p₁ ps' ih =>
          have hIH := ih p₀
          let m' := (ps'.map f).foldr max (f p₀)
          change (∃ pStar ∈ p₀ :: p₁ :: ps', max (f p₁) m' = f pStar) ∧
            (∀ p ∈ p₀ :: p₁ :: ps', f p ≤ max (f p₁) m')
          refine ⟨?_, ?_⟩
          · by_cases hle : m' ≤ f p₁
            · exact ⟨p₁, by simp, max_eq_left hle⟩
            · rcases hIH.1 with ⟨pStar, hpStar, hm'⟩
              have hmem : pStar ∈ p₀ :: p₁ :: ps' := by
                rcases List.mem_cons.mp hpStar with rfl | htail
                · simp
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)
              exact ⟨pStar, hmem, (max_eq_right (by omega)).trans hm'⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact le_max_of_le_right (hIH.2 p (by simp))
            · rcases List.mem_cons.mp hp' with rfl | hps'
              · exact le_max_left _ _
              · exact le_max_of_le_right (hIH.2 p (List.mem_cons_of_mem _ hps'))
    have hFoldMin : ∀ (f : (ℤ × ℤ × ℤ) → ℤ) (p₀ : ℤ × ℤ × ℤ) (ps : List (ℤ × ℤ × ℤ)),
        let m := (ps.map f).foldr min (f p₀)
        (∃ pStar ∈ p₀ :: ps, m = f pStar) ∧ (∀ p ∈ p₀ :: ps, m ≤ f p) := by
      intro f p₀ ps
      induction ps generalizing p₀ with
      | nil =>
          exact ⟨⟨p₀, by simp, rfl⟩,
            fun p hp => by rcases List.mem_cons.mp hp with rfl | h; exact le_rfl; nomatch h⟩
      | cons p₁ ps' ih =>
          have hIH := ih p₀
          let m' := (ps'.map f).foldr min (f p₀)
          change (∃ pStar ∈ p₀ :: p₁ :: ps', min (f p₁) m' = f pStar) ∧
            (∀ p ∈ p₀ :: p₁ :: ps', min (f p₁) m' ≤ f p)
          refine ⟨?_, ?_⟩
          · by_cases hle : f p₁ ≤ m'
            · exact ⟨p₁, by simp, min_eq_left hle⟩
            · rcases hIH.1 with ⟨pStar, hpStar, hm'⟩
              have hmem : pStar ∈ p₀ :: p₁ :: ps' := by
                rcases List.mem_cons.mp hpStar with rfl | htail
                · simp
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)
              exact ⟨pStar, hmem, (min_eq_right (by omega)).trans hm'⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact min_le_of_right_le (hIH.2 p (by simp))
            · rcases List.mem_cons.mp hp' with rfl | hps'
              · exact min_le_left _ _
              · exact min_le_of_right_le (hIH.2 p (List.mem_cons_of_mem _ hps'))
    have hPairAllLt : ∀ (w : ℤ × ℤ × ℤ) (P Q : List (ℤ × ℤ × ℤ)),
        (P.all (fun p => Q.all (fun q => fle_ltZ (fle_dotZ w p) (fle_dotZ w q)))) = true →
        (∀ x ∈ listHullBig P, ∀ y ∈ listHullBig Q, linForm w x < linForm w y) ∧
        Disjoint (listHullBig P) (listHullBig Q) := by
      intro w P Q hAll
      rcases P with _ | ⟨p₀, ps⟩
      · rw [hHullNil]
        exact ⟨fun _ hx _ _ => False.elim (Set.notMem_empty _ hx), disjoint_bot_left⟩
      · have hMax := hFoldMax (fle_dotZ w) p₀ ps
        let M := (ps.map (fle_dotZ w)).foldr max (fle_dotZ w p₀)
        rcases hMax.1 with ⟨pStar, hpStar, hM_eq⟩
        have hQ : ∀ q ∈ Q, M < fle_dotZ w q := by
          intro q hq
          dsimp only [M]
          rw [hM_eq]
          exact (hLtZ _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp hAll pStar hpStar) q hq)
        exact ⟨hStrictSep w M (p₀ :: ps) Q hMax.2 hQ,
               hDisjSep w M (p₀ :: ps) Q hMax.2 hQ⟩
    have hBBoxDisjHull : ∀ (bP : fle_BBox3) (P : List (ℤ × ℤ × ℤ))
        (bQ : fle_BBox3) (Q : List (ℤ × ℤ × ℤ)),
        BBoxBoundsPts bP P → BBoxBoundsPts bQ Q →
        fle_bboxDisj bP bQ = true → Disjoint (listHullBig P) (listHullBig Q) := by
      intro bP P bQ Q hbP hbQ hD
      unfold fle_bboxDisj at hD
      simp only [Bool.or_eq_true, hLtZ] at hD
      rcases hD with (((((hx1 | hx2) | hy1) | hy2) | hz1) | hz2)
      · exact hDisjSep (1, 0, 0) bP.xhi P Q
          (fun p hp => by have h := hbP p hp; simp [fle_dotZ]; omega)
          (fun q hq => by have h := hbQ q hq; simp [fle_dotZ]; omega)
      · exact hDisjSep (-1, 0, 0) (-bP.xlo) P Q
          (fun p hp => by have h := hbP p hp; simp [fle_dotZ]; omega)
          (fun q hq => by have h := hbQ q hq; simp [fle_dotZ]; omega)
      · exact hDisjSep (0, 1, 0) bP.yhi P Q
          (fun p hp => by have h := hbP p hp; simp [fle_dotZ]; omega)
          (fun q hq => by have h := hbQ q hq; simp [fle_dotZ]; omega)
      · exact hDisjSep (0, -1, 0) (-bP.ylo) P Q
          (fun p hp => by have h := hbP p hp; simp [fle_dotZ]; omega)
          (fun q hq => by have h := hbQ q hq; simp [fle_dotZ]; omega)
      · exact hDisjSep (0, 0, 1) bP.zhi P Q
          (fun p hp => by have h := hbP p hp; simp [fle_dotZ]; omega)
          (fun q hq => by have h := hbQ q hq; simp [fle_dotZ]; omega)
      · exact hDisjSep (0, 0, -1) (-bP.zlo) P Q
          (fun p hp => by have h := hbP p hp; simp [fle_dotZ]; omega)
          (fun q hq => by have h := hbQ q hq; simp [fle_dotZ]; omega)
    refine ⟨?_, ?_, ?_⟩
    · intro bP P bQ Q p₀ p₁ q₀ q₁ hbP hbQ hOr
      rcases hOr with hD | hSep
      · exact hBBoxDisjHull bP P bQ Q hbP hbQ hD
      · unfold fle_sepWithBBox at hSep
        rcases Bool.or_eq_true_iff.mp hSep with hD | hAny
        · exact hBBoxDisjHull bP P bQ Q hbP hbQ hD
        · rcases List.any_eq_true.mp hAny with ⟨w, _, hw⟩
          unfold fle_sepByW at hw
          cases hZero : (fle_eqZ w.1 0 && fle_eqZ w.2.1 0 && fle_eqZ w.2.2 0)
          · rw [hZero] at hw
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            rcases Bool.or_eq_true_iff.mp hw with hPQ | hQP
            · exact (hPairAllLt w P Q hPQ).2
            · exact (hPairAllLt w Q P hQP).2.symm
          · rw [hZero] at hw
            simp only [↓reduceIte] at hw
            exact Bool.noConfusion hw
    · intro A_s B_s C_s a₀ b₀ c₀ hAdj X Y Z hX hY hZ
      unfold fle_adjSepBool at hAdj
      rcases List.any_eq_true.mp hAdj with ⟨w, _, hw⟩
      rcases Bool.and_eq_true_iff.mp hw with ⟨hAB, hBC⟩
      have hXY : linForm w X < linForm w Y := (hPairAllLt w A_s B_s hAB).1 X hX Y hY
      have hYZ : linForm w Y < linForm w Z := (hPairAllLt w B_s C_s hBC).1 Y hY Z hZ
      refine ⟨?_, ?_⟩
      · intro hEq; rw [hEq] at hXY; exact lt_irrefl _ hXY
      · rintro u ⟨hu1, hu2⟩
        rw [segment_eq_image] at hu1 hu2
        rcases hu1 with ⟨s, ⟨hs0, hs1⟩, hsu⟩
        rcases hu2 with ⟨t, ⟨ht0, ht1⟩, htu⟩
        have hEqU : (1 - s) • X + s • Y = (1 - t) • Y + t • Z := hsu.trans htu.symm
        have hLinEq := congrArg (linForm w) hEqU
        rw [(hLin w).map_add, (hLin w).map_add,
            (hLin w).map_smul, (hLin w).map_smul,
            (hLin w).map_smul, (hLin w).map_smul] at hLinEq
        simp only [smul_eq_mul] at hLinEq
        have ht_zero : t = 0 := by nlinarith
        simp [← htu, ht_zero]
    · intro bS S_pts hbS hAv
      rcases S_pts with _ | ⟨p₀, ps⟩
      · rw [hHullNil]; exact disjoint_bot_left
      · unfold fle_avoidsTorusBig at hAv
        simp only [Bool.or_eq_true, Bool.and_eq_true, hLtZ] at hAv
        rcases hAv with (((hzHi | hzLo) | hIn) | ⟨hWPos, hOut⟩)
        · have hSub : listHullBig (p₀ :: ps) ⊆ {x : R3 | (1 / 16 : ℝ) < linForm (0, 0, 1) x} := by
            apply convexHull_min
            · rintro u ⟨p, hp, rfl⟩
              change (1 / 16 : ℝ) < linForm (0, 0, 1) (qBigToR3 p)
              rw [hLinPt]
              have hpz : 671088640 < p.2.2 := lt_of_lt_of_le hzHi (hbS p hp).2.2.2.2.1
              have hpzR : (671088640 : ℝ) < (p.2.2 : ℝ) := by exact_mod_cast hpz
              have hdot : (fle_dotZ (0, 0, 1) p : ℝ) = (p.2.2 : ℝ) := by simp [fle_dotZ]
              rw [hdot]; dsimp [sBigR]; linarith
            · exact convex_halfSpace_gt (hLin (0, 0, 1)) (1 / 16)
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hx1 : (1 / 16 : ℝ) < x 2 := by simpa [linForm] using hSub hxS
          have hx2 : x 2 ≤ 1 / 16 := (abs_le.mp hxT.2.2).2
          linarith
        · have hSub : listHullBig (p₀ :: ps) ⊆ {x : R3 | linForm (0, 0, 1) x < -(1 / 16 : ℝ)} := by
            apply convexHull_min
            · rintro u ⟨p, hp, rfl⟩
              change linForm (0, 0, 1) (qBigToR3 p) < -(1 / 16 : ℝ)
              rw [hLinPt]
              have hpz : p.2.2 < -671088640 := lt_of_le_of_lt (hbS p hp).2.2.2.2.2 hzLo
              have hpzR : (p.2.2 : ℝ) < (-671088640 : ℝ) := by exact_mod_cast hpz
              have hdot : (fle_dotZ (0, 0, 1) p : ℝ) = (p.2.2 : ℝ) := by simp [fle_dotZ]
              rw [hdot]; dsimp [sBigR]; linarith
            · exact convex_halfSpace_lt (hLin (0, 0, 1)) (-(1 / 16 : ℝ))
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hx1 : x 2 < -(1 / 16 : ℝ) := by simpa [linForm] using hSub hxS
          have hx2 : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxT.2.2).1
          linarith
        · let D_in : Set R3 := {x : R3 | (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2}
          have hConvIn : Convex ℝ D_in := by
            intro x hx y hy a b ha hb hab
            change ((a • x + b • y) 0) ^ 2 + ((a • x + b • y) 1) ^ 2 < (7 / 8 : ℝ) ^ 2
            have hx' : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hx
            have hy' : (y 0) ^ 2 + (y 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hy
            have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
            have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
            rw [hc0, hc1]
            have hId : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 =
                a * (a + b) * ((x 0) ^ 2 + (x 1) ^ 2) +
                b * (a + b) * ((y 0) ^ 2 + (y 1) ^ 2) -
                a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
            rw [hId, hab, mul_one, mul_one]
            have hnn : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
              mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
            have hlin : a * ((x 0) ^ 2 + (x 1) ^ 2) + b * ((y 0) ^ 2 + (y 1) ^ 2) <
                (7 / 8 : ℝ) ^ 2 := by
              by_cases ha0 : a = 0
              · subst ha0
                have hb1 : b = 1 := by linarith
                rw [hb1]; linarith
              · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                have h1 := mul_lt_mul_of_pos_left hx' hap
                have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
                linarith
            linarith
          have hSub : listHullBig (p₀ :: ps) ⊆ D_in := by
            apply convexHull_min _ hConvIn
            rintro u ⟨p, hp, rfl⟩
            have hpIn := List.all_eq_true.mp hIn p hp
            rw [hLtZ] at hpIn
            have hpZ : p.1 * p.1 + p.2.1 * p.2.1 < 9395240960 * 9395240960 := hpIn
            have hpR : (p.1 : ℝ) * (p.1 : ℝ) + (p.2.1 : ℝ) * (p.2.1 : ℝ) <
                (9395240960 : ℝ) * 9395240960 := by
              exact_mod_cast hpZ
            change ((qBigToR3 p) 0) ^ 2 + ((qBigToR3 p) 1) ^ 2 < (7 / 8 : ℝ) ^ 2
            dsimp [qBigToR3]
            rw [hMkR3_0, hMkR3_1]
            nlinarith
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hx1 : (x 0) ^ 2 + (x 1) ^ 2 < (7 / 8 : ℝ) ^ 2 := hSub hxS
          have hx2 : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
          linarith
        · let wx : ℤ := (bS.xlo + bS.xhi) / 20971520
          let wy : ℤ := (bS.ylo + bS.yhi) / 20971520
          let wVec : ℤ × ℤ × ℤ := (wx, wy, 0)
          have hMin := hFoldMin (fle_dotZ wVec) p₀ ps
          let d_min : ℤ := (ps.map (fle_dotZ wVec)).foldr min (fle_dotZ wVec p₀)
          rcases hMin.1 with ⟨pStar, hpStar, hd_eq⟩
          have hpStarOut := List.all_eq_true.mp hOut pStar hpStar
          simp only [Bool.and_eq_true, hLtZ] at hpStarOut
          have hDotStar : (bS.xlo + bS.xhi) / 20971520 * pStar.1 +
              (bS.ylo + bS.yhi) / 20971520 * pStar.2.1 = d_min := by
            dsimp only [d_min]
            rw [hd_eq]
            simp [fle_dotZ, wVec, wx, wy]
          rw [hDotStar] at hpStarOut
          rcases hpStarOut with ⟨hdPosZ, hSqZ⟩
          have hdPosR : (0 : ℝ) < (d_min : ℝ) := by exact_mod_cast hdPosZ
          have hSqZ' : 81 * (10737418240 * 10737418240) * (wx * wx + wy * wy) <
              64 * (d_min * d_min) := hSqZ
          have hSqR : 81 * (sBigR * sBigR) * ((wx : ℝ) * (wx : ℝ) + (wy : ℝ) * (wy : ℝ)) <
              64 * ((d_min : ℝ) * (d_min : ℝ)) := by
            dsimp [sBigR]
            exact_mod_cast hSqZ'
          have hSub : listHullBig (p₀ :: ps) ⊆
              {x : R3 | (d_min : ℝ) / sBigR ≤ linForm wVec x} := by
            apply convexHull_min
            · rintro u ⟨p, hp, rfl⟩
              change (d_min : ℝ) / sBigR ≤ linForm wVec (qBigToR3 p)
              rw [hLinPt]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hMin.2 p hp) (le_of_lt hsBigR_pos)
            · exact convex_halfSpace_ge (hLin wVec) ((d_min : ℝ) / sBigR)
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hxGe : (d_min : ℝ) / sBigR ≤ (wx : ℝ) * x 0 + (wy : ℝ) * x 1 := by
            simpa [linForm, wVec] using hSub hxS
          have hdDivPos : (0 : ℝ) < (d_min : ℝ) / sBigR := div_pos hdPosR hsBigR_pos
          have hxSqGe : ((d_min : ℝ) / sBigR) ^ 2 ≤ ((wx : ℝ) * x 0 + (wy : ℝ) * x 1) ^ 2 := by
            nlinarith
          have hxTorLe : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
          have hLagrange : ((wx : ℝ) * x 0 + (wy : ℝ) * x 1) ^ 2 +
              ((wx : ℝ) * x 1 - (wy : ℝ) * x 0) ^ 2 =
              ((wx : ℝ) ^ 2 + (wy : ℝ) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
          have hLagrangeNn : 0 ≤ ((wx : ℝ) * x 1 - (wy : ℝ) * x 0) ^ 2 := sq_nonneg _
          have hW_nn : 0 ≤ (wx : ℝ) ^ 2 + (wy : ℝ) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hxUp : 64 * ((wx : ℝ) * x 0 + (wy : ℝ) * x 1) ^ 2 ≤
              81 * ((wx : ℝ) ^ 2 + (wy : ℝ) ^ 2) := by nlinarith
          have hxLo : 81 * ((wx : ℝ) ^ 2 + (wy : ℝ) ^ 2) <
              64 * (((d_min : ℝ) / sBigR) ^ 2) := by
            have hdiv : ((d_min : ℝ) / sBigR) ^ 2 * (sBigR * sBigR) = (d_min : ℝ) * (d_min : ℝ) := by
              field_simp [ne_of_gt hsBigR_pos]
            have hwx2 : (wx : ℝ) ^ 2 + (wy : ℝ) ^ 2 = (wx : ℝ) * (wx : ℝ) + (wy : ℝ) * (wy : ℝ) := by ring
            nlinarith
          linarith

  
  
  
  have hStep5_Prism :
      (∀ (U_a U_b : List (ℤ × ℤ × ℤ)) (α : ℝ),
        let n := U_a.length
        let W_α := fle_lerpPoly (U_a.map fle_q163840ToR3) (U_b.map fle_q163840ToR3) α
        3 ≤ n → U_b.length = n → α ∈ Set.Icc (0 : ℝ) 1 →
        W_α.length = n ∧
        (∀ i : Fin W_α.length,
          let a := U_a.getD i.val (0, 0, 0)
          let b := U_b.getD i.val (0, 0, 0)
          W_α[i.val]'i.isLt ∈ listHullBig
            [(65536 * a.1, 65536 * a.2.1, 65536 * a.2.2),
             (65536 * b.1, 65536 * b.2.1, 65536 * b.2.2)]) ∧
        (∀ i : Fin W_α.length,
          segment ℝ (W_α[i.val]'i.isLt)
            (W_α[(i.val + 1) % W_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
          listHullBig (fle_mkESeg2Big U_a i.val ++ fle_mkESeg2Big U_b i.val)) ∧
        (∀ k : Fin W_α.length,
          cornerTri W_α (1 / 65536 : ℝ) k ⊆
          listHullBig (fle_mkCorner3Big U_a k.val ++ fle_mkCorner3Big U_b k.val)) ∧
        (∀ j : Fin W_α.length,
          truncSeg W_α (1 / 65536 : ℝ) j ⊆
          listHullBig (fle_mkTSeg2Big U_a j.val ++ fle_mkTSeg2Big U_b j.val))) ∧
      (let B_t2 := frame10BlueVtQ4096.map (fun q => (40 * q.1, 40 * q.2.1, 40 * q.2.2))
       frame10BlueVtVerts.length = 28 ∧
       (∀ b : Fin frame10BlueVtVerts.length,
         segment ℝ (frame10BlueVtVerts[b.val]'b.isLt)
           (frame10BlueVtVerts[(b.val + 1) % frame10BlueVtVerts.length]'(
             Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt))) ⊆
         listHullBig (fle_mkESeg2Big B_t2 b.val)) ∧
       (∀ b : Fin frame10BlueVtVerts.length,
         cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) b ⊆
         listHullBig (fle_mkCorner3Big B_t2 b.val))) := by
    have hGetCongr : ∀ (L : List R3) {i j : ℕ} (hij : i = j) (hi : i < L.length) (hj : j < L.length),
        L[i]'hi = L[j]'hj := by
      rintro L i _ rfl _ _
      rfl
    have hCornerTri_congr : ∀ {V₁ V₂ : List R3} (hV : V₁ = V₂) (ε : ℝ) (k : Fin V₁.length),
        cornerTri V₁ ε k = cornerTri V₂ ε ⟨k.val, hV ▸ k.isLt⟩ := by
      rintro V₁ _ rfl _ _
      rfl
    have hPlAdd : ∀ (W : List R3), 3 ≤ W.length →
        ∀ (m : ℕ) (hm : m < W.length) (r : ℤ), 0 ≤ r → r < 65536 →
        plCurve W ((m : ℝ) + (r : ℝ) / 65536) =
          (1 - (r : ℝ) / 65536) • (W[m]'hm) +
          ((r : ℝ) / 65536) • (W[(m + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm))) := by
      intro W hWLen m hm r hr0 hr1
      have hWNe : W.length ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast (by omega : 0 < W.length)
      have hr_lo : (0 : ℝ) ≤ (r : ℝ) / 65536 := div_nonneg (by exact_mod_cast hr0) (by norm_num)
      have hr_hi : (r : ℝ) / 65536 < 1 :=
        (div_lt_one (by norm_num : (0 : ℝ) < 65536)).mpr (by exact_mod_cast hr1)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm1_le : (m : ℝ) + 1 ≤ (W.length : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ W.length)
      have hfl_div : Int.floor (((m : ℝ) + (r : ℝ) / 65536) / (W.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨div_nonneg (by linarith) (le_of_lt hn_pos),
               by rw [zero_add, div_lt_one hn_pos]; linarith⟩
      have hfl_s : Int.floor ((m : ℝ) + (r : ℝ) / 65536) = (m : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      unfold plCurve
      simp only [hWNe, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
        hfl_s, Int.toNat_natCast, add_sub_cancel_left]
      have hmod : m % W.length = m := Nat.mod_eq_of_lt hm
      rw [hGetCongr W hmod _ hm]
    have hPlSub : ∀ (W : List R3), 3 ≤ W.length →
        ∀ (m : ℕ) (hm : m < W.length),
        plCurve W ((m : ℝ) - 1 / 65536) =
          (65535 / 65536 : ℝ) • (W[m]'hm) +
          (1 / 65536 : ℝ) • (W[(m + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm))) := by
      intro W hWLen m hm
      let n := W.length
      by_cases hm0 : m = 0
      · subst hm0
        have hWNe : W.length ≠ 0 := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hWLen
        have hfl_div : Int.floor (((0 : ℝ) - 1 / 65536) / (W.length : ℝ)) = -1 := by
          change Int.floor (((0 : ℝ) - 1 / 65536) / (n : ℝ)) = -1
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by rw [le_div_iff₀ hn_pos]; linarith,
                 by rw [div_lt_iff₀ hn_pos]; linarith⟩
        let s0 : ℝ := ((0 : ℝ) - 1 / 65536) - (W.length : ℝ) * ((-1 : ℤ) : ℝ)
        have hs0_eq : s0 = ((n - 1 : ℕ) : ℝ) + (65535 : ℝ) / 65536 := by
          dsimp [s0, n]
          rw [Nat.cast_sub (by omega : 1 ≤ W.length)]
          push_cast; ring
        have hfl_s : Int.floor s0 = ((n - 1 : ℕ) : ℤ) := by
          rw [hs0_eq, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have htoNat : (Int.floor s0).toNat = n - 1 := by
          rw [hfl_s, Int.toNat_natCast]
        have halpha : s0 - (((n - 1 : ℕ) : ℝ)) = (65535 : ℝ) / 65536 := by
          rw [hs0_eq]; ring
        simp only [Nat.cast_zero]
        unfold plCurve
        simp only [hWNe, ↓reduceDIte, hfl_div]
        change (1 - (s0 - (((Int.floor s0).toNat : ℕ) : ℝ))) •
            W[(Int.floor s0).toNat % W.length]'_ +
          (s0 - (((Int.floor s0).toNat : ℕ) : ℝ)) •
            W[((Int.floor s0).toNat + 1) % W.length]'_ = _
        simp only [htoNat, halpha]
        have hSub1 : (1 : ℝ) - (65535 : ℝ) / 65536 = 1 / 65536 := by norm_num
        have hmod_prev : (n - 1) % W.length = (0 + W.length - 1) % W.length := by
          dsimp [n]; simp
        have hmod_curr : (n - 1 + 1) % W.length = 0 := by
          dsimp [n]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ W.length), Nat.mod_self]
        rw [hSub1, hGetCongr W hmod_prev _ _, hGetCongr W hmod_curr _ hm, add_comm]
      · have hm1 : 1 ≤ m := by omega
        have harg : (m : ℝ) - 1 / 65536 = ((m - 1 : ℕ) : ℝ) + ((65535 : ℤ) : ℝ) / 65536 := by
          rw [Nat.cast_sub hm1]; push_cast; ring
        rw [harg, hPlAdd W hWLen (m - 1) (by omega) 65535 (by omega) (by omega)]
        have hSub1 : (1 : ℝ) - ((65535 : ℤ) : ℝ) / 65536 = 1 / 65536 := by norm_num
        have hRat : ((65535 : ℤ) : ℝ) / 65536 = (65535 / 65536 : ℝ) := by norm_num
        have hmod_curr : (m - 1 + 1) % W.length = m := by
          rw [Nat.sub_add_cancel hm1]
          exact Nat.mod_eq_of_lt hm
        have hmod_prev : m - 1 = (m + W.length - 1) % W.length := by
          have heq : m + W.length - 1 = W.length + (m - 1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : m - 1 < W.length)]
        rw [hSub1, hRat, hGetCongr W hmod_prev _ _, hGetCongr W hmod_curr _ hm, add_comm]

    have hCombBig : ∀ (p q : ℤ × ℤ × ℤ) (c₁ c₂ : ℤ),
        ((c₁ : ℝ) / 65536) • fle_q163840ToR3 p + ((c₂ : ℝ) / 65536) • fle_q163840ToR3 q =
          qBigToR3 (c₁ * p.1 + c₂ * q.1, c₁ * p.2.1 + c₂ * q.2.1, c₁ * p.2.2 + c₂ * q.2.2) := by
      intro p q c₁ c₂
      apply PiLp.ext
      intro i
      fin_cases i <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [fle_q163840ToR3, qBigToR3, BraidClosure.mkR3]
          push_cast; ring
    have hScale65536 : ∀ (p : ℤ × ℤ × ℤ),
        fle_q163840ToR3 p = qBigToR3 (65536 * p.1, 65536 * p.2.1, 65536 * p.2.2) := by
      intro p
      have h := hCombBig p (0, 0, 0) 65536 0
      simpa using h
    have hLerpMemBig : ∀ {S_a S_b : List (ℤ × ℤ × ℤ)} {pa pb : ℤ × ℤ × ℤ} {α : ℝ},
        pa ∈ S_a → pb ∈ S_b → α ∈ Set.Icc (0 : ℝ) 1 →
        (1 - α) • qBigToR3 pa + α • qBigToR3 pb ∈ listHullBig (S_a ++ S_b) := by
      intro S_a S_b pa pb α hpa hpb hα
      have hSeg : (1 - α) • qBigToR3 pa + α • qBigToR3 pb ∈ segment ℝ (qBigToR3 pa) (qBigToR3 pb) := by
        rw [segment_eq_image]
        exact ⟨α, hα, rfl⟩
      have hpa_mem : qBigToR3 pa ∈ qBigToR3 '' {p | p ∈ S_a ++ S_b} :=
        ⟨pa, List.mem_append_left _ hpa, rfl⟩
      have hpb_mem : qBigToR3 pb ∈ qBigToR3 '' {p | p ∈ S_a ++ S_b} :=
        ⟨pb, List.mem_append_right _ hpb, rfl⟩
      exact segment_subset_convexHull hpa_mem hpb_mem hSeg
    have hDistBlend : ∀ (r₁ r₂ α : ℝ) (u_a u_b w_a w_b : R3),
        r₁ • ((1 - α) • u_a + α • u_b) + r₂ • ((1 - α) • w_a + α • w_b) =
          (1 - α) • (r₁ • u_a + r₂ • w_a) + α • (r₁ • u_b + r₂ • w_b) := by
      intro r₁ r₂ α u_a u_b w_a w_b
      module

    have hMainPrism : ∀ (U_a U_b : List (ℤ × ℤ × ℤ)) (α : ℝ),
        let n := U_a.length
        let W_α := fle_lerpPoly (U_a.map fle_q163840ToR3) (U_b.map fle_q163840ToR3) α
        3 ≤ n → U_b.length = n → α ∈ Set.Icc (0 : ℝ) 1 →
        W_α.length = n ∧
        (∀ i : Fin W_α.length,
          let a := U_a.getD i.val (0, 0, 0)
          let b := U_b.getD i.val (0, 0, 0)
          W_α[i.val]'i.isLt ∈ listHullBig
            [(65536 * a.1, 65536 * a.2.1, 65536 * a.2.2),
             (65536 * b.1, 65536 * b.2.1, 65536 * b.2.2)]) ∧
        (∀ i : Fin W_α.length,
          segment ℝ (W_α[i.val]'i.isLt)
            (W_α[(i.val + 1) % W_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
          listHullBig (fle_mkESeg2Big U_a i.val ++ fle_mkESeg2Big U_b i.val)) ∧
        (∀ k : Fin W_α.length,
          cornerTri W_α (1 / 65536 : ℝ) k ⊆
          listHullBig (fle_mkCorner3Big U_a k.val ++ fle_mkCorner3Big U_b k.val)) ∧
        (∀ j : Fin W_α.length,
          truncSeg W_α (1 / 65536 : ℝ) j ⊆
          listHullBig (fle_mkTSeg2Big U_a j.val ++ fle_mkTSeg2Big U_b j.val)) := by
      intro U_a U_b α n W_α hn3 hLenB hα
      have hLenW : W_α.length = n := by
        dsimp [W_α, fle_lerpPoly, n]
        rw [List.length_zipWith, List.length_map, List.length_map, hLenB, min_self]
      have hLenW3 : 3 ≤ W_α.length := by omega
      have hVertAt : ∀ (m : ℕ) (hm : m < W_α.length),
          W_α[m]'hm =
            (1 - α) • fle_q163840ToR3 (U_a.getD m (0, 0, 0)) +
            α • fle_q163840ToR3 (U_b.getD m (0, 0, 0)) := by
        intro m hm
        have hmA : m < U_a.length := by omega
        have hmB : m < U_b.length := by omega
        have hmZ : m < (List.zipWith (fun a b => (1 - α) • a + α • b)
            (U_a.map fle_q163840ToR3) (U_b.map fle_q163840ToR3)).length := hm
        change (List.zipWith (fun a b => (1 - α) • a + α • b)
            (U_a.map fle_q163840ToR3) (U_b.map fle_q163840ToR3))[m]'hmZ = _
        rw [List.getElem_zipWith, List.getElem_map, List.getElem_map,
            List.getD_eq_getElem U_a (0, 0, 0) hmA,
            List.getD_eq_getElem U_b (0, 0, 0) hmB]
      refine ⟨hLenW, ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        rw [hVertAt i.val i.isLt, hScale65536, hScale65536]
        simpa using hLerpMemBig
          (S_a := [(65536 * (U_a.getD i.val (0, 0, 0)).1,
                    65536 * (U_a.getD i.val (0, 0, 0)).2.1,
                    65536 * (U_a.getD i.val (0, 0, 0)).2.2)])
          (S_b := [(65536 * (U_b.getD i.val (0, 0, 0)).1,
                    65536 * (U_b.getD i.val (0, 0, 0)).2.1,
                    65536 * (U_b.getD i.val (0, 0, 0)).2.2)])
          (by simp) (by simp) hα
      · intro i
        let iv : ℕ := i.val
        have hi_modA : iv % U_a.length = iv := Nat.mod_eq_of_lt (by omega)
        have hi_modB : iv % U_b.length = iv := Nat.mod_eq_of_lt (by omega)
        have hi1_eqA : (iv + 1) % W_α.length = (iv + 1) % U_a.length := by rw [hLenW]
        have hi1_eqB : (iv + 1) % W_α.length = (iv + 1) % U_b.length := by rw [hLenW, hLenB]
        apply (convex_convexHull ℝ _).segment_subset
        · rw [hVertAt i.val i.isLt, hScale65536, hScale65536]
          apply hLerpMemBig _ _ hα
          · simp [fle_mkESeg2Big, iv, hi_modA]
          · simp [fle_mkESeg2Big, iv, hi_modB]
        · rw [hVertAt ((i.val + 1) % W_α.length) _, hScale65536, hScale65536]
          apply hLerpMemBig _ _ hα
          · simp [fle_mkESeg2Big, iv, hi1_eqA]
          · simp [fle_mkESeg2Big, iv, hi1_eqB]
      · intro k
        let kv : ℕ := k.val
        have hk_modA : kv % U_a.length = kv := Nat.mod_eq_of_lt (by omega)
        have hk_modB : kv % U_b.length = kv := Nat.mod_eq_of_lt (by omega)
        have hkp_eqA : (kv + W_α.length - 1) % W_α.length = (kv + U_a.length - 1) % U_a.length := by
          rw [hLenW]
        have hkp_eqB : (kv + W_α.length - 1) % W_α.length = (kv + U_b.length - 1) % U_b.length := by
          rw [hLenW, hLenB]
        have hkn_eqA : (kv + 1) % W_α.length = (kv + 1) % U_a.length := by rw [hLenW]
        have hkn_eqB : (kv + 1) % W_α.length = (kv + 1) % U_b.length := by rw [hLenW, hLenB]
        unfold cornerTri
        apply convexHull_min _ (convex_convexHull ℝ _)
        rintro x (rfl | rfl | rfl)
        · rw [hPlSub W_α hLenW3 k.val k.isLt, hVertAt, hVertAt, hDistBlend,
              show (65535 / 65536 : ℝ) = ((65535 : ℤ) : ℝ) / 65536 by norm_num,
              show (1 / 65536 : ℝ) = ((1 : ℤ) : ℝ) / 65536 by norm_num,
              hCombBig, hCombBig]
          apply hLerpMemBig _ _ hα
          · simp [fle_mkCorner3Big, kv, hk_modA, hkp_eqA]
          · simp [fle_mkCorner3Big, kv, hk_modB, hkp_eqB]
        · rw [hVertAt k.val k.isLt, hScale65536, hScale65536]
          apply hLerpMemBig _ _ hα
          · simp [fle_mkCorner3Big, kv, hk_modA]
          · simp [fle_mkCorner3Big, kv, hk_modB]
        · have hAdd1 : (k.val : ℝ) + (1 / 65536 : ℝ) = (k.val : ℝ) + ((1 : ℤ) : ℝ) / 65536 := by
            norm_num
          rw [hAdd1, hPlAdd W_α hLenW3 k.val k.isLt 1 (by omega) (by omega),
              show (1 : ℝ) - ((1 : ℤ) : ℝ) / 65536 = ((65535 : ℤ) : ℝ) / 65536 by norm_num,
              hVertAt, hVertAt, hDistBlend, hCombBig, hCombBig]
          apply hLerpMemBig _ _ hα
          · simp [fle_mkCorner3Big, kv, hk_modA, hkn_eqA]
          · simp [fle_mkCorner3Big, kv, hk_modB, hkn_eqB]
      · intro j
        let jv : ℕ := j.val
        have hj_modA : jv % U_a.length = jv := Nat.mod_eq_of_lt (by omega)
        have hj_modB : jv % U_b.length = jv := Nat.mod_eq_of_lt (by omega)
        have hjn_eqA : (jv + 1) % W_α.length = (jv + 1) % U_a.length := by rw [hLenW]
        have hjn_eqB : (jv + 1) % W_α.length = (jv + 1) % U_b.length := by rw [hLenW, hLenB]
        unfold truncSeg
        apply (convex_convexHull ℝ _).segment_subset
        · have hAdd1 : (j.val : ℝ) + (1 / 65536 : ℝ) = (j.val : ℝ) + ((1 : ℤ) : ℝ) / 65536 := by
            norm_num
          rw [hAdd1, hPlAdd W_α hLenW3 j.val j.isLt 1 (by omega) (by omega),
              show (1 : ℝ) - ((1 : ℤ) : ℝ) / 65536 = ((65535 : ℤ) : ℝ) / 65536 by norm_num,
              hVertAt, hVertAt, hDistBlend, hCombBig, hCombBig]
          apply hLerpMemBig _ _ hα
          · simp [fle_mkTSeg2Big, jv, hj_modA, hjn_eqA]
          · simp [fle_mkTSeg2Big, jv, hj_modB, hjn_eqB]
        · have hAdd2 : (j.val : ℝ) + 1 - (1 / 65536 : ℝ) = (j.val : ℝ) + ((65535 : ℤ) : ℝ) / 65536 := by
            norm_num; ring
          rw [hAdd2, hPlAdd W_α hLenW3 j.val j.isLt 65535 (by omega) (by omega),
              show (1 : ℝ) - ((65535 : ℤ) : ℝ) / 65536 = ((1 : ℤ) : ℝ) / 65536 by norm_num,
              hVertAt, hVertAt, hDistBlend, hCombBig, hCombBig]
          apply hLerpMemBig _ _ hα
          · simp [fle_mkTSeg2Big, jv, hj_modA, hjn_eqA]
          · simp [fle_mkTSeg2Big, jv, hj_modB, hjn_eqB]

    refine ⟨hMainPrism, ?_⟩
    let B_t2 := frame10BlueVtQ4096.map (fun q => (40 * q.1, 40 * q.2.1, 40 * q.2.2))
    have hBlueMap : B_t2.map fle_q163840ToR3 = frame10BlueVtVerts := by
      dsimp [B_t2, frame10BlueVtVerts]
      rw [List.map_map]
      congr 1
      funext q
      apply PiLp.ext
      intro i
      fin_cases i <;>
        · dsimp [Function.comp, fle_q163840ToR3, q4096ToR3, BraidClosure.mkR3]
          push_cast; ring
    have hBlueLenQ : frame10BlueVtQ4096.length = 28 := rfl
    have hBlueLenT2 : B_t2.length = 28 := by simp [B_t2, hBlueLenQ]
    have hBlueLenV : frame10BlueVtVerts.length = 28 := by simp [frame10BlueVtVerts, hBlueLenQ]
    have hLerpSelf0 : ∀ W : List R3, fle_lerpPoly W W 0 = W := by
      intro W
      induction W with
      | nil => rfl
      | cons w ws ih =>
          have hw : ((1 : ℝ) - 0) • w + (0 : ℝ) • w = w := by simp
          simpa only [fle_lerpPoly, List.zipWith_cons_cons, hw] using congrArg (w :: ·) ih
    have hHullDup : ∀ L : List (ℤ × ℤ × ℤ), listHullBig (L ++ L) = listHullBig L := by
      intro L
      dsimp [listHullBig]
      congr 2
      ext p
      simp [or_self]
    have hSpecB := hMainPrism B_t2 B_t2 0 (by omega) rfl ⟨le_refl 0, zero_le_one⟩
    have hW0_eq : fle_lerpPoly (B_t2.map fle_q163840ToR3) (B_t2.map fle_q163840ToR3) 0 =
        frame10BlueVtVerts := by
      rw [hBlueMap, hLerpSelf0]
    refine ⟨hBlueLenV, ?_, ?_⟩
    · intro b
      let b' : Fin (fle_lerpPoly (B_t2.map fle_q163840ToR3) (B_t2.map fle_q163840ToR3) 0).length :=
        ⟨b.val, by rw [hW0_eq]; exact b.isLt⟩
      have hSegB := hSpecB.2.2.1 b'
      rw [hHullDup] at hSegB
      simpa only [b', hW0_eq] using hSegB
    · intro b
      let b' : Fin (fle_lerpPoly (B_t2.map fle_q163840ToR3) (B_t2.map fle_q163840ToR3) 0).length :=
        ⟨b.val, hW0_eq.symm ▸ b.isLt⟩
      have hTriB := hSpecB.2.2.2.1 b'
      rw [hHullDup] at hTriB
      have hEqTri : cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) b =
          cornerTri (fle_lerpPoly (B_t2.map fle_q163840ToR3) (B_t2.map fle_q163840ToR3) 0)
            (1 / 65536 : ℝ) b' :=
        hCornerTri_congr hW0_eq.symm (1 / 65536 : ℝ) b
      rwa [← hEqTri] at hTriB

  
  
  
  let B_t2 := frame10BlueVtQ4096.map (fun q => (40 * q.1, 40 * q.2.1, 40 * q.2.2))
  let Vm := List.zipWith
    (fun a b => ((a.1 + b.1) / 2, (a.2.1 + b.2.1) / 2, (a.2.2 + b.2.2) / 2)) Va_t2 Vb_t2
  let n := Va_t2.length
  let mkItem (i : ℕ) : fle_ItemBig :=
    let es := fle_mkESeg2Big Va_t2 i ++ fle_mkESeg2Big Vb_t2 i
    let tr := fle_mkCorner3Big Va_t2 i ++ fle_mkCorner3Big Vb_t2 i
    let ts := fle_mkTSeg2Big Va_t2 i ++ fle_mkTSeg2Big Vb_t2 i
    let bes := fle_bboxOf es
    let btr := fle_bboxOf tr
    let bts := fle_bboxOf ts
    let ball := fle_unionBBox bes (fle_unionBBox btr bts)
    ⟨i, ball, bes, es, btr, tr, bts, ts, Vm.getD i (0, 0, 0), Vm.getD ((i + 1) % n) (0, 0, 0)⟩
  let mkBlue (b : ℕ) : fle_BlueItemBig :=
    let eb := fle_mkESeg2Big B_t2 b
    let tb := fle_mkCorner3Big B_t2 b
    let beb := fle_bboxOf eb
    let btb := fle_bboxOf tb
    let ball := fle_unionBBox beb btb
    ⟨ball, beb, eb, btb, tb, B_t2.getD b (0, 0, 0), B_t2.getD ((b + 1) % 28) (0, 0, 0)⟩

  have hMkItemAux : ∀ (k s : ℕ),
      fle_mkItemLeavesAux Va_t2 Vb_t2 Vm n s k =
        some (((List.range' s k).map (fun i => ((mkItem i).ball, mkItem i))).map
          (fun x => fle_BVH.leaf x.1 x.2)) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
        intro s
        simp only [fle_mkItemLeavesAux, hCloneList, ih (s + 1), hForceBBox, hCloneZ,
          List.range'_succ, List.map_cons]
        rfl
  have hMkBlueAux : ∀ (k s : ℕ),
      fle_mkBlueLeavesAux B_t2 s k =
        some (((List.range' s k).map (fun b => ((mkBlue b).ball, mkBlue b))).map
          (fun y => fle_BVH.leaf y.1 y.2)) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
        intro s
        simp only [fle_mkBlueLeavesAux, hCloneList, ih (s + 1), hForceBBox, hCloneZ,
          List.range'_succ, List.map_cons]
        rfl

  unfold fle_checkIntervalT2 at hChk
  rw [hCloneList Va_t2, hCloneList Vb_t2, hCloneList B_t2] at hChk
  dsimp only at hChk
  rw [hCloneList Vm] at hChk
  dsimp only at hChk
  change (Nat.ble 3 n && Nat.beq Vb_t2.length n && _ ) = true at hChk
  rw [hMkItemAux n 0, hMkBlueAux 28 0] at hChk
  dsimp only at hChk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at hChk
  rcases hChk with ⟨hn3, hLenB, hAdjOk, hBvhAll, hBvhCrossOr, hBvhPairs⟩

  have hLenVaVb : Va.length = Vb.length := by
    dsimp [Va, Vb]; simp [hLenB, n]
  refine ⟨hLenVaVb, ?_⟩

  let items : List (fle_BBox3 × fle_ItemBig) :=
    (List.range' 0 n).map (fun i => ((mkItem i).ball, mkItem i))
  let blueItems : List (fle_BBox3 × fle_BlueItemBig) :=
    (List.range' 0 28).map (fun b => ((mkBlue b).ball, mkBlue b))
  have hItemsLen : items.length = n := by simp [items]
  have hItemsGet : ∀ (i : ℕ) (hi : i < items.length),
      items[i]'hi = ((mkItem i).ball, mkItem i) := by
    intro i hi
    dsimp [items]
    rw [List.getElem_map, List.getElem_range'_1]
    simp
  have hItemMem : ∀ i < n, ((mkItem i).ball, mkItem i) ∈ items := by
    intro i hi
    have hi' : i < items.length := by rw [hItemsLen]; exact hi
    rw [← hItemsGet i hi']
    exact List.getElem_mem _
  have hBlueMem : ∀ b < 28, ((mkBlue b).ball, mkBlue b) ∈ blueItems := by
    intro b hb
    dsimp [blueItems]
    apply List.mem_map_of_mem
    rw [List.mem_range'_1]
    omega

  have hItemSub : ∀ i : ℕ,
      fbs_BBoxSub (mkItem i).bes (mkItem i).ball ∧
      fbs_BBoxSub (mkItem i).btr (mkItem i).ball ∧
      fbs_BBoxSub (mkItem i).bts (mkItem i).ball ∧
      BBoxBoundsPts (mkItem i).bes (mkItem i).es ∧
      BBoxBoundsPts (mkItem i).btr (mkItem i).tr ∧
      BBoxBoundsPts (mkItem i).bts (mkItem i).ts := by
    intro i
    have hU1 := hStep3_BVH.2.1 (mkItem i).bes (fle_unionBBox (mkItem i).btr (mkItem i).bts)
    have hU2 := hStep3_BVH.2.1 (mkItem i).btr (mkItem i).bts
    exact ⟨hU1.1, hSub_trans hU2.1 hU1.2, hSub_trans hU2.2 hU1.2,
           hStep3_BVH.1 _, hStep3_BVH.1 _, hStep3_BVH.1 _⟩
  have hBlueSub : ∀ b : ℕ,
      fbs_BBoxSub (mkBlue b).beb (mkBlue b).ball ∧
      fbs_BBoxSub (mkBlue b).btb (mkBlue b).ball ∧
      BBoxBoundsPts (mkBlue b).beb (mkBlue b).eb ∧
      BBoxBoundsPts (mkBlue b).btb (mkBlue b).tb := by
    intro b
    have hU := hStep3_BVH.2.1 (mkBlue b).beb (mkBlue b).btb
    exact ⟨hU.1, hU.2, hStep3_BVH.1 _, hStep3_BVH.1 _⟩

  intro α hα V_α
  have hP := hStep5_Prism.1 Va_t2 Vb_t2 α hn3 hLenB hα
  change V_α.length = n ∧ _ at hP
  rcases hP with ⟨hLenα, hVertHull, hEdgeHull, hTriHull, hTSegHull⟩
  have hLenα3 : 3 ≤ V_α.length := by omega
  have hn_pos : 0 < n := by omega

  
  have hPairAt : ∀ (i j : ℕ), i < j → j < n →
      let a := mkItem i
      let b := mkItem j
      fle_bboxDisj a.ball b.ball = true ∨
      (fle_sepWithBBox a.btr a.tr b.btr b.tr a.vm0 a.vm0 b.vm0 b.vm0 = true ∧
       ((!(!Nat.ble b.idx (a.idx + 1) && !(Nat.beq a.idx 0 && Nat.beq b.idx (n - 1)))) = true ∨
         fle_sepWithBBox a.bes a.es b.bes b.es a.vm0 a.vm1 b.vm0 b.vm1 = true) ∧
       (Nat.beq ((b.idx + 1) % n) a.idx = true ∨
         fle_sepWithBBox a.btr a.tr b.bts b.ts a.vm0 a.vm0 b.vm0 b.vm1 = true) ∧
       (Nat.beq ((a.idx + 1) % n) b.idx = true ∨
         fle_sepWithBBox b.btr b.tr a.bts a.ts b.vm0 b.vm0 a.vm0 a.vm1 = true)) := by
    intro i j hij hjn
    have hiI : i < items.length := by rw [hItemsLen]; omega
    have hjI : j < items.length := by rw [hItemsLen]; exact hjn
    have hRaw := hStep3_BVH.2.2.2.2.2 _ 8 items hBvhPairs i j hiI hjI hij
    rw [hItemsGet i hiI, hItemsGet j hjI] at hRaw
    dsimp only at hRaw
    rcases hRaw with hD | hF
    · exact Or.inl hD
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hF
      rcases hF with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact Or.inr ⟨h1, h2, h3, h4⟩

  
  let pts2 := (List.range n).map (fun m =>
    let a := Va_t2.getD m (0, 0, 0)
    let b := Vb_t2.getD m (0, 0, 0)
    [(65536 * a.1, 65536 * a.2.1, 65536 * a.2.2),
     (65536 * b.1, 65536 * b.2.1, 65536 * b.2.2)])
  have hPts2Get : ∀ m < n, pts2.getD m [] =
      let a := Va_t2.getD m (0, 0, 0)
      let b := Vb_t2.getD m (0, 0, 0)
      [(65536 * a.1, 65536 * a.2.1, 65536 * a.2.2),
       (65536 * b.1, 65536 * b.2.1, 65536 * b.2.2)] := by
    intro m hm
    have hmP : m < pts2.length := by simp [pts2, hm]
    rw [List.getD_eq_getElem pts2 [] hmP]
    simp [pts2]
  have hAdjAt : ∀ i : Fin V_α.length,
      V_α[i.val]'i.isLt ≠
        V_α[(i.val + 1) % V_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∧
      segment ℝ (V_α[i.val]'i.isLt)
          (V_α[(i.val + 1) % V_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∩
        segment ℝ (V_α[(i.val + 1) % V_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
          (V_α[(i.val + 2) % V_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
        {V_α[(i.val + 1) % V_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} := by
    intro i
    let iv : ℕ := i.val
    have hi_n : iv < n := by omega
    have hm1 : (iv + 1) % V_α.length = (iv + 1) % n := by rw [hLenα]
    have hm2 : (iv + 2) % V_α.length = (iv + 2) % n := by rw [hLenα]
    have hL0 : pts2.getD iv [] =
        [(65536 * (Va_t2.getD iv (0, 0, 0)).1,
          65536 * (Va_t2.getD iv (0, 0, 0)).2.1,
          65536 * (Va_t2.getD iv (0, 0, 0)).2.2),
         (65536 * (Vb_t2.getD iv (0, 0, 0)).1,
          65536 * (Vb_t2.getD iv (0, 0, 0)).2.1,
          65536 * (Vb_t2.getD iv (0, 0, 0)).2.2)] := hPts2Get iv hi_n
    have hL1 : pts2.getD ((iv + 1) % n) [] =
        [(65536 * (Va_t2.getD ((iv + 1) % V_α.length) (0, 0, 0)).1,
          65536 * (Va_t2.getD ((iv + 1) % V_α.length) (0, 0, 0)).2.1,
          65536 * (Va_t2.getD ((iv + 1) % V_α.length) (0, 0, 0)).2.2),
         (65536 * (Vb_t2.getD ((iv + 1) % V_α.length) (0, 0, 0)).1,
          65536 * (Vb_t2.getD ((iv + 1) % V_α.length) (0, 0, 0)).2.1,
          65536 * (Vb_t2.getD ((iv + 1) % V_α.length) (0, 0, 0)).2.2)] := by
      rw [hm1]; exact hPts2Get ((iv + 1) % n) (Nat.mod_lt _ hn_pos)
    have hL2 : pts2.getD ((iv + 2) % n) [] =
        [(65536 * (Va_t2.getD ((iv + 2) % V_α.length) (0, 0, 0)).1,
          65536 * (Va_t2.getD ((iv + 2) % V_α.length) (0, 0, 0)).2.1,
          65536 * (Va_t2.getD ((iv + 2) % V_α.length) (0, 0, 0)).2.2),
         (65536 * (Vb_t2.getD ((iv + 2) % V_α.length) (0, 0, 0)).1,
          65536 * (Vb_t2.getD ((iv + 2) % V_α.length) (0, 0, 0)).2.1,
          65536 * (Vb_t2.getD ((iv + 2) % V_α.length) (0, 0, 0)).2.2)] := by
      rw [hm2]; exact hPts2Get ((iv + 2) % n) (Nat.mod_lt _ hn_pos)
    have hAdjI := List.all_eq_true.mp hAdjOk iv (List.mem_range.mpr hi_n)
    change fle_adjSepBool (pts2.getD iv []) (pts2.getD ((iv + 1) % n) [])
      (pts2.getD ((iv + 2) % n) []) _ _ _ = true at hAdjI
    rw [hL0, hL1, hL2] at hAdjI
    let i1 : Fin V_α.length := ⟨(iv + 1) % V_α.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let i2 : Fin V_α.length := ⟨(iv + 2) % V_α.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    exact hStep4_Sep.2.1 _ _ _ _ _ _ hAdjI (hVertHull i) (hVertHull i1) (hVertHull i2)

  have hEdgeDisjLt : ∀ (i j : Fin V_α.length),
      i.val < j.val →
      (i.val + 1) % V_α.length ≠ j.val →
      (j.val + 1) % V_α.length ≠ i.val →
      Disjoint
        (segment ℝ (V_α[i.val]'i.isLt)
          (V_α[(i.val + 1) % V_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
        (segment ℝ (V_α[j.val]'j.isLt)
          (V_α[(j.val + 1) % V_α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
    intro i j hij hni hnj
    let iv : ℕ := i.val
    let jv : ℕ := j.val
    change (iv + 1) % V_α.length ≠ jv at hni
    change (jv + 1) % V_α.length ≠ iv at hnj
    have hjn : jv < n := by omega
    have hni' : iv + 1 < jv := by
      rw [hLenα, Nat.mod_eq_of_lt (by omega : iv + 1 < n)] at hni
      omega
    have hnj' : ¬ (iv = 0 ∧ jv = n - 1) := by
      rintro ⟨hi0, hj1⟩
      apply hnj
      rw [hLenα, hi0, hj1, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    have hSubI := hItemSub i.val
    have hSubJ := hItemSub j.val
    have hHullDisj : Disjoint (listHullBig (mkItem i.val).es) (listHullBig (mkItem j.val).es) := by
      rcases hPairAt i.val j.val hij hjn with hD | ⟨_, hC2, _, _⟩
      · exact hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0) hSubI.2.2.2.1 hSubJ.2.2.2.1
          (Or.inl (hStep3_BVH.2.2.1 hSubI.1 hSubJ.1 hD))
      · rcases hC2 with hGuard | hSep
        · exfalso
          change (!(!Nat.ble jv (iv + 1) && !(Nat.beq iv 0 && Nat.beq jv (n - 1)))) = true at hGuard
          simp only [Bool.not_and, Bool.not_or, Bool.not_not, Bool.or_eq_true, Bool.and_eq_true,
            hNatBle, decide_eq_true_eq, Nat.beq_eq] at hGuard
          rcases hGuard with hle | h01
          · omega
          · exact hnj' h01
        · exact hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubI.2.2.2.1 hSubJ.2.2.2.1 (Or.inr hSep)
    exact Disjoint.mono (hEdgeHull i) (hEdgeHull j) hHullDisj

  have hSegSimp : SegmentSimple V_α := by
    refine ⟨hLenα3, fun i => (hAdjAt i).1, fun i => (hAdjAt i).2, ?_⟩
    intro i j hij hni hnj
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact hEdgeDisjLt i j hlt hni hnj
    · exact (hEdgeDisjLt j i hgt hnj hni).symm
  have hPlIff := pl_curve_iff_segment_simple V_α hLenα3
  have hSimpα : IsSimplePoly V_α := hPlIff.2.1.mpr hSegSimp

  
  have hTriDisjLt : ∀ (i j : Fin V_α.length), i.val < j.val →
      Disjoint (cornerTri V_α (1 / 65536 : ℝ) i) (cornerTri V_α (1 / 65536 : ℝ) j) := by
    intro i j hij
    have hjn : j.val < n := by omega
    have hSubI := hItemSub i.val
    have hSubJ := hItemSub j.val
    have hHullDisj : Disjoint (listHullBig (mkItem i.val).tr) (listHullBig (mkItem j.val).tr) := by
      rcases hPairAt i.val j.val hij hjn with hD | ⟨hSep, _, _, _⟩
      · exact hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0) hSubI.2.2.2.2.1 hSubJ.2.2.2.2.1
          (Or.inl (hStep3_BVH.2.2.1 hSubI.2.1 hSubJ.2.1 hD))
      · exact hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubI.2.2.2.2.1 hSubJ.2.2.2.2.1 (Or.inr hSep)
    exact Disjoint.mono (hTriHull i) (hTriHull j) hHullDisj

  have hValidα : ValidRoundingRadius V_α (1 / 65536 : ℝ) := by
    refine ⟨hLenα3, by norm_num, by norm_num, ?_, ?_⟩
    · intro i j hij
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hTriDisjLt i j hlt
      · exact (hTriDisjLt j i hgt).symm
    · intro k j hjk hmod
      let kv : ℕ := k.val
      let jv : ℕ := j.val
      change (jv + 1) % V_α.length ≠ kv at hmod
      rw [hLenα] at hmod
      have hSubK := hItemSub k.val
      have hSubJ := hItemSub j.val
      have hHullDisj : Disjoint (listHullBig (mkItem k.val).tr) (listHullBig (mkItem j.val).ts) := by
        rcases Nat.lt_or_gt_of_ne hjk.symm with hkj | hjk_lt
        · rcases hPairAt k.val j.val hkj (by omega) with hD | ⟨_, _, hC3, _⟩
          · exact hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0)
              hSubK.2.2.2.2.1 hSubJ.2.2.2.2.2
              (Or.inl (hStep3_BVH.2.2.1 hSubK.2.1 hSubJ.2.2.1 hD))
          · rcases hC3 with hEqB | hSep
            · exact absurd (Nat.beq_eq.mp hEqB) hmod
            · exact hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubK.2.2.2.2.1 hSubJ.2.2.2.2.2 (Or.inr hSep)
        · rcases hPairAt j.val k.val hjk_lt (by omega) with hD | ⟨_, _, _, hC4⟩
          · exact (hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0)
              hSubJ.2.2.2.2.2 hSubK.2.2.2.2.1
              (Or.inl (hStep3_BVH.2.2.1 hSubJ.2.2.1 hSubK.2.1 hD))).symm
          · rcases hC4 with hEqB | hSep
            · exact absurd (Nat.beq_eq.mp hEqB) hmod
            · exact hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubK.2.2.2.2.1 hSubJ.2.2.2.2.2 (Or.inr hSep)
      exact Disjoint.mono (hTriHull k) (hTSegHull j) hHullDisj

  
  have hRangeSubα : Set.range (smoothCornerRound V_α (1 / 65536 : ℝ)) ⊆
      plPolyImage V_α ∪ ⋃ k : Fin V_α.length, cornerTri V_α (1 / 65536 : ℝ) k :=
    corner_round_avoidance_and_radius_tools.1 V_α (1 / 65536 : ℝ) hLenα3 (by norm_num) (by norm_num)

  have hAllItem : ∀ i < n,
      fle_avoidsTorusBig (mkItem i).bes (mkItem i).es = true ∧
      fle_avoidsTorusBig (mkItem i).btr (mkItem i).tr = true := by
    intro i hi
    have hBoth := hStep3_BVH.2.2.2.1 _ 8 items hBvhAll _ (hItemMem i hi)
    exact Bool.and_eq_true_iff.mp hBoth

  have hDisjPolyTor : Disjoint (plPolyImage V_α) rbgTorus3 := by
    rw [hPlIff.1]
    unfold plEdgeUnion
    rw [Set.disjoint_iUnion_left]
    intro i
    have hi_n : i.val < n := by omega
    exact Disjoint.mono_left (hEdgeHull i)
      (hStep4_Sep.2.2 _ _ (hItemSub i.val).2.2.2.1 (hAllItem i.val hi_n).1)

  have hDisjTriTor : ∀ k : Fin V_α.length,
      Disjoint (cornerTri V_α (1 / 65536 : ℝ) k) rbgTorus3 := by
    intro k
    have hk_n : k.val < n := by omega
    exact Disjoint.mono_left (hTriHull k)
      (hStep4_Sep.2.2 _ _ (hItemSub k.val).2.2.2.2.1 (hAllItem k.val hk_n).2)

  have hDisjRndTor : Disjoint (Set.range (smoothCornerRound V_α (1 / 65536 : ℝ))) rbgTorus3 :=
    Disjoint.mono_left hRangeSubα
      (Set.disjoint_union_left.mpr ⟨hDisjPolyTor, Set.disjoint_iUnion_left.mpr hDisjTriTor⟩)

  
  refine ⟨hSimpα, hValidα, hDisjPolyTor, hDisjTriTor, hDisjRndTor, ?_⟩
  intro hCheckB
  have hBvhCross : fle_bvhCross (fun it b =>
      fle_sepWithBBox it.bes it.es b.beb b.eb it.vm0 it.vm1 b.bp0 b.bp1 &&
      fle_sepWithBBox it.bes it.es b.btb b.tb it.vm0 it.vm1 b.bp0 b.bp0 &&
      fle_sepWithBBox it.btr it.tr b.beb b.eb it.vm0 it.vm0 b.bp0 b.bp1 &&
      fle_sepWithBBox it.btr it.tr b.btb b.tb it.vm0 it.vm0 b.bp0 b.bp0)
      (fle_buildBVHLoop 8 (items.map (fun x => fle_BVH.leaf x.1 x.2)))
      (fle_buildBVHLoop 5 (blueItems.map (fun y => fle_BVH.leaf y.1 y.2))) = true := by
    subst hCheckB
    rcases Bool.or_eq_true_iff.mp hBvhCrossOr with hF | hT
    · exact Bool.noConfusion hF
    · exact hT

  rcases hStep5_Prism.2 with ⟨hLenBlue, hBlueEdgeHull, hBlueTriHull⟩
  have hLenBlue3 : 3 ≤ frame10BlueVtVerts.length := by omega
  have hRangeSubBlue : B_set ⊆
      plPolyImage frame10BlueVtVerts ∪
      ⋃ b : Fin frame10BlueVtVerts.length, cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) b :=
    corner_round_avoidance_and_radius_tools.1 frame10BlueVtVerts (1 / 65536 : ℝ)
      hLenBlue3 (by norm_num) (by norm_num)
  have hPlBlueEq : plPolyImage frame10BlueVtVerts = plEdgeUnion frame10BlueVtVerts :=
    (pl_curve_iff_segment_simple frame10BlueVtVerts hLenBlue3).1

  have hCrossPair : ∀ (i : ℕ), i < n → ∀ (b : ℕ), b < 28 →
      Disjoint (listHullBig (mkItem i).es) (listHullBig (mkBlue b).eb) ∧
      Disjoint (listHullBig (mkItem i).es) (listHullBig (mkBlue b).tb) ∧
      Disjoint (listHullBig (mkItem i).tr) (listHullBig (mkBlue b).eb) ∧
      Disjoint (listHullBig (mkItem i).tr) (listHullBig (mkBlue b).tb) := by
    intro i hi b hb
    have hSubI := hItemSub i
    have hSubB := hBlueSub b
    have hCr := hStep3_BVH.2.2.2.2.1 _ 8 5 items blueItems hBvhCross
      _ (hItemMem i hi) _ (hBlueMem b hb)
    dsimp only at hCr
    rcases hCr with hD | hS4
    · exact ⟨hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0)
               hSubI.2.2.2.1 hSubB.2.2.1 (Or.inl (hStep3_BVH.2.2.1 hSubI.1 hSubB.1 hD)),
             hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0)
               hSubI.2.2.2.1 hSubB.2.2.2 (Or.inl (hStep3_BVH.2.2.1 hSubI.1 hSubB.2.1 hD)),
             hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0)
               hSubI.2.2.2.2.1 hSubB.2.2.1 (Or.inl (hStep3_BVH.2.2.1 hSubI.2.1 hSubB.1 hD)),
             hStep4_Sep.1 _ _ _ _ (0,0,0) (0,0,0) (0,0,0) (0,0,0)
               hSubI.2.2.2.2.1 hSubB.2.2.2 (Or.inl (hStep3_BVH.2.2.1 hSubI.2.1 hSubB.2.1 hD))⟩
    · simp only [Bool.and_eq_true] at hS4
      rcases hS4 with ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩
      exact ⟨hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubI.2.2.2.1 hSubB.2.2.1 (Or.inr hs1),
             hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubI.2.2.2.1 hSubB.2.2.2 (Or.inr hs2),
             hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubI.2.2.2.2.1 hSubB.2.2.1 (Or.inr hs3),
             hStep4_Sep.1 _ _ _ _ _ _ _ _ hSubI.2.2.2.2.1 hSubB.2.2.2 (Or.inr hs4)⟩

  have hDisjPolyB : Disjoint (plPolyImage V_α) B_set := by
    apply Disjoint.mono_right hRangeSubBlue
    rw [hPlIff.1, hPlBlueEq]
    unfold plEdgeUnion
    rw [Set.disjoint_union_right, Set.disjoint_iUnion_left, Set.disjoint_iUnion_left]
    refine ⟨fun i => Set.disjoint_iUnion_right.mpr (fun b => ?_),
            fun i => Set.disjoint_iUnion_right.mpr (fun b => ?_)⟩
    · exact Disjoint.mono (hEdgeHull i) (hBlueEdgeHull b)
        (hCrossPair i.val (by omega) b.val (by omega)).1
    · exact Disjoint.mono (hEdgeHull i) (hBlueTriHull b)
        (hCrossPair i.val (by omega) b.val (by omega)).2.1

  have hDisjTriB : ∀ k : Fin V_α.length, Disjoint (cornerTri V_α (1 / 65536 : ℝ) k) B_set := by
    intro k
    apply Disjoint.mono_right hRangeSubBlue
    rw [hPlBlueEq]
    unfold plEdgeUnion
    rw [Set.disjoint_union_right, Set.disjoint_iUnion_right, Set.disjoint_iUnion_right]
    exact ⟨fun b => Disjoint.mono (hTriHull k) (hBlueEdgeHull b)
             (hCrossPair k.val (by omega) b.val (by omega)).2.2.1,
           fun b => Disjoint.mono (hTriHull k) (hBlueTriHull b)
             (hCrossPair k.val (by omega) b.val (by omega)).2.2.2⟩

  have hDisjRndB : Disjoint (Set.range (smoothCornerRound V_α (1 / 65536 : ℝ))) B_set :=
    Disjoint.mono_left hRangeSubα
      (Set.disjoint_union_left.mpr ⟨hDisjPolyB, Set.disjoint_iUnion_left.mpr hDisjTriB⟩)

  exact ⟨hDisjPolyB, hDisjTriB, hDisjRndB⟩


theorem fle_ribbon_and_splice_u_soundness (B_vt : Knot)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hMiter : BlueMiterTubeSpec B_vt)
    (L₁_z L₂_z : List (ℤ × ℤ × ℤ)) (gxi gyi sgn : ℤ)
    (hSgn : sgn = 1 ∨ sgn = -1)
    (hAlign : 5120 ≤ (2470 + 4 * gxi) * 4 + (896 + 4 * gyi) * 3)
    (hRad : gxi * gxi + gyi * gyi ≤ 660 * 660)
    (hLenV : 3 ≤ (L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z).length)
    (hRib :
      let V_z := L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z
      let Vt2 := V_z.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))
      (List.range Vt2.length).all (fun k =>
        fle_ribbonSepBig (fle_mkCorner3Big Vt2 k) gxi gyi &&
        (Nat.beq k L₁_z.length || fle_ribbonSepBig (fle_mkESeg2Big Vt2 k) gxi gyi)) = true)
    (hAfterDisjB :
      Disjoint
        (Set.range (smoothCornerRound
          ((L₁_z ++ fle_splicedBlkZ81920 1 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3)
          (1 / 65536 : ℝ)))
        (Set.range (smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ)))) :
    let L₁ := L₁_z.map fle_q81920ToR3
    let L₂ := L₂_z.map fle_q81920ToR3
    let gx : ℝ := (gxi : ℝ) / 1024
    let gy : ℝ := (gyi : ℝ) / 1024
    let ε_s : ℝ := (sgn : ℝ)
    let V := L₁ ++ [riserEntryPt gx gy ε_s, riserExitPt gx gy ε_s] ++ L₂
    let B_set := Set.range (smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z).map
        fle_q81920ToR3 = V ∧
    (L₁_z ++ fle_splicedBlkZ81920 1 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3 =
      L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂ ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂ =
        fle_lerpPoly
          ((L₁_z ++ fle_splicedBlkZ81920 0 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3)
          ((L₁_z ++ fle_splicedBlkZ81920 1 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3)
          (u / (5 / 16384 : ℝ))) ∧
    (1 / 4 : ℝ) ≤ inner ℝ (q4096ToR3 (-2470, -896, 0) - BraidClosure.mkR3 gx gy 0)
      (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0) ∧
    Disjoint (eqRibbonThickBox gx gy) rbgTorus3 ∧
    (∀ k : Fin V.length, Disjoint (cornerTri V (1 / 65536 : ℝ) k) (eqRibbonThickBox gx gy)) ∧
    (∀ i : Fin V.length,
      i.val ≠ L₁.length →
      Disjoint
        (segment ℝ (V[i.val]'i.isLt)
          (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
        (eqRibbonThickBox gx gy)) ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      Disjoint
        (Set.range (smoothCornerRound (L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂) (1 / 65536 : ℝ)))
        B_set) :=
by
  intro L₁ L₂ gx gy ε_s V B_set
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMkR3_eq : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ},
      x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  have hMkR3_zero : BraidClosure.mkR3 0 0 0 = (0 : R3) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hMkR3_lin : ∀ (a b x₁ y₁ z₁ x₂ y₂ z₂ : ℝ),
      a • BraidClosure.mkR3 x₁ y₁ z₁ + b • BraidClosure.mkR3 x₂ y₂ z₂ =
        BraidClosure.mkR3 (a * x₁ + b * x₂) (a * y₁ + b * y₂) (a * z₁ + b * z₂) := by
    intro a b x₁ y₁ z₁ x₂ y₂ z₂
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hMkR3_add : ∀ (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ),
      BraidClosure.mkR3 x₁ y₁ z₁ + BraidClosure.mkR3 x₂ y₂ z₂ =
        BraidClosure.mkR3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
    intro x₁ y₁ z₁ x₂ y₂ z₂
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hMkR3_sub : ∀ (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ),
      BraidClosure.mkR3 x₁ y₁ z₁ - BraidClosure.mkR3 x₂ y₂ z₂ =
        BraidClosure.mkR3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
    intro x₁ y₁ z₁ x₂ y₂ z₂
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hMkR3_smul : ∀ (a x y z : ℝ),
      a • BraidClosure.mkR3 x y z = BraidClosure.mkR3 (a * x) (a * y) (a * z) := by
    intro a x y z
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hInnerR3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have hGetEq : ∀ {α : Type} (L : List α) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro _ L i _ hi _ rfl
    rfl
  have hLinGe : ∀ {a b c x y : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 → c ≤ x → c ≤ y → c ≤ a * x + b * y := by
    intro a b c x y ha hb hab hx hy
    have m1 := mul_le_mul_of_nonneg_left hx ha
    have m2 := mul_le_mul_of_nonneg_left hy hb
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    linarith
  have hLinLe : ∀ {a b c x y : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 → x ≤ c → y ≤ c → a * x + b * y ≤ c := by
    intro a b c x y ha hb hab hx hy
    have m1 := mul_le_mul_of_nonneg_left hx ha
    have m2 := mul_le_mul_of_nonneg_left hy hb
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    linarith
  have hLinGt : ∀ {a b c x y : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 → c < x → c < y → c < a * x + b * y := by
    intro a b c x y ha hb hab hx hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp at hab; subst hab; linarith
    · have m1 := mul_lt_mul_of_pos_left hx ha_pos
      have m2 := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      have hc : (a + b) * c = c := by rw [hab, one_mul]
      linarith
  have hLinLt : ∀ {a b c x y : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 → x < c → y < c → a * x + b * y < c := by
    intro a b c x y ha hb hab hx hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp at hab; subst hab; linarith
    · have m1 := mul_lt_mul_of_pos_left hx ha_pos
      have m2 := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      have hc : (a + b) * c = c := by rw [hab, one_mul]
      linarith

  
  
  
  have hC1 :
      (L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z).map
        fle_q81920ToR3 = V := by
    dsimp [V, L₁, L₂, gx, gy, ε_s, riserEntryPt, riserExitPt]
    simp only [List.map_append, List.map_cons, List.map_nil]
    congr 1
    congr 1
    have hEnt : fle_q81920ToR3 (80 * gxi, 80 * gyi, 12800 * sgn) =
        BraidClosure.mkR3 ((gxi : ℝ) / 1024) ((gyi : ℝ) / 1024) ((sgn : ℝ) * (160 / 1024 : ℝ)) := by
      unfold fle_q81920ToR3
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hExt : fle_q81920ToR3 (80 * gxi, 80 * gyi, -12800 * sgn) =
        BraidClosure.mkR3 ((gxi : ℝ) / 1024) ((gyi : ℝ) / 1024) (-(sgn : ℝ) * (160 / 1024 : ℝ)) := by
      unfold fle_q81920ToR3
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    rw [hEnt, hExt]

  have hZ3_eq : ∀ q : ℤ × ℤ × ℤ, z3ToR3 q = BraidClosure.mkR3 (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2 : ℝ) := by
    intro q
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [z3ToR3, BraidClosure.mkR3]

  have hZipScale : ∀ (u_flag : ℤ) (V_b M_b : List (ℤ × ℤ × ℤ)),
      (List.zipWith
        (fun v m => (20 * v.1 + 5 * u_flag * m.1,
                     20 * v.2.1 + 5 * u_flag * m.2.1,
                     20 * v.2.2 + 5 * u_flag * m.2.2)) V_b M_b).map fle_q81920ToR3 =
      List.zipWith (fun v m => v + ((u_flag : ℝ) * (5 / 16384 : ℝ)) • m)
        (V_b.map q4096ToR3) (M_b.map (fun q => (1 / 5 : ℝ) • z3ToR3 q)) := by
    intro u_flag V_b
    induction V_b with
    | nil => intro M_b; simp
    | cons v vs ih =>
        intro M_b
        cases M_b with
        | nil => simp
        | cons m ms =>
            simp only [List.zipWith_cons_cons, List.map_cons]
            congr 1
            · unfold fle_q81920ToR3 q4096ToR3
              rw [hZ3_eq m, hMkR3_smul, hMkR3_smul, hMkR3_add]
              exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
            · exact ih ms

  have hHeadD_q81920 : ∀ (L : List (ℤ × ℤ × ℤ)),
      (L.map fle_q81920ToR3).headD 0 = fle_q81920ToR3 (L.headD (0, 0, 0)) := by
    intro L
    cases L with
    | nil =>
        simp only [List.map_nil, List.headD_nil]
        unfold fle_q81920ToR3
        simp only [Int.cast_zero, zero_div]
        exact hMkR3_zero.symm
    | cons a as => simp

  have hMapBlkFlag : ∀ (u_flag : ℤ),
      (fle_splicedBlkZ81920 u_flag gxi gyi sgn).map fle_q81920ToR3 =
        splicedMiterBlockAt ((u_flag : ℝ) * (5 / 16384 : ℝ)) gx gy ε_s := by
    intro u_flag
    unfold fle_splicedBlkZ81920 splicedMiterBlockAt
    dsimp only
    have hBu : (List.zipWith
        (fun v m => (20 * v.1 + 5 * u_flag * m.1,
                     20 * v.2.1 + 5 * u_flag * m.2.1,
                     20 * v.2.2 + 5 * u_flag * m.2.2))
        frame10BlueVtQ4096 blueMiterInt5).map fle_q81920ToR3 =
        miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ)) := by
      unfold miterOffsetVerts frame10BlueVtVerts blueMiterVecs
      exact hZipScale u_flag frame10BlueVtQ4096 blueMiterInt5
    let B_z := List.zipWith
      (fun v m => (20 * v.1 + 5 * u_flag * m.1,
                   20 * v.2.1 + 5 * u_flag * m.2.1,
                   20 * v.2.2 + 5 * u_flag * m.2.2))
      frame10BlueVtQ4096 blueMiterInt5
    have hMB : fle_q81920ToR3 (B_z.headD (0, 0, 0)) =
        (miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ))).headD 0 := by
      rw [← hHeadD_q81920 B_z, hBu]
    have hDR : (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) = fle_q81920ToR3 (6, -8, 640) := by
      have hq : q1024ToR3 (3, -4, 320) = BraidClosure.mkR3 (3 / 1024) (-4 / 1024) (320 / 1024) := by
        apply PiLp.ext; intro i; fin_cases i <;> simp [q1024ToR3, BraidClosure.mkR3] <;> ring
      rw [hq, hMkR3_smul]
      unfold fle_q81920ToR3
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hNT : fle_q81920ToR3 ((B_z.headD (0, 0, 0)).1 + 6, (B_z.headD (0, 0, 0)).2.1 - 8, (B_z.headD (0, 0, 0)).2.2 + 640) =
        (miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ))).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) := by
      rw [← hMB, hDR]
      unfold fle_q81920ToR3
      rw [hMkR3_add]
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hNB : fle_q81920ToR3 ((B_z.headD (0, 0, 0)).1 - 6, (B_z.headD (0, 0, 0)).2.1 + 8, (B_z.headD (0, 0, 0)).2.2 - 640) =
        (miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ))).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) := by
      rw [← hMB, hDR]
      unfold fle_q81920ToR3
      rw [hMkR3_sub]
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hP0 : fle_q81920ToR3 (80 * gxi, 80 * gyi, 12800) = BraidClosure.mkR3 gx gy (160 / 1024 : ℝ) := by
      unfold fle_q81920ToR3; dsimp [gx, gy]
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hP1 : fle_q81920ToR3 (80 * gxi, 80 * gyi, 640) = BraidClosure.mkR3 gx gy (8 / 1024 : ℝ) := by
      unfold fle_q81920ToR3; dsimp [gx, gy]
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hP29 : fle_q81920ToR3 (80 * gxi, 80 * gyi, -640) = BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ) := by
      unfold fle_q81920ToR3; dsimp [gx, gy]
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hP30 : fle_q81920ToR3 (80 * gxi, 80 * gyi, -12800) = BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ) := by
      unfold fle_q81920ToR3; dsimp [gx, gy]
      exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hMid : ((B_z.drop 2).take 25).map fle_q81920ToR3 =
        ((miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ))).drop 2).take 25 := by
      rw [List.map_take, List.map_drop, hBu]
    have hPosEq : ([(80 * gxi, 80 * gyi, 12800), (80 * gxi, 80 * gyi, 640),
          ((B_z.headD (0, 0, 0)).1 + 6, (B_z.headD (0, 0, 0)).2.1 - 8, (B_z.headD (0, 0, 0)).2.2 + 640)] ++
        (B_z.drop 2).take 25 ++
        [((B_z.headD (0, 0, 0)).1 - 6, (B_z.headD (0, 0, 0)).2.1 + 8, (B_z.headD (0, 0, 0)).2.2 - 640),
         (80 * gxi, 80 * gyi, -640), (80 * gxi, 80 * gyi, -12800)]).map fle_q81920ToR3 =
        [BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
         BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
         (miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ))).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)] ++
        ((miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ))).drop 2).take 25 ++
        [(miterOffsetVerts ((u_flag : ℝ) * (5 / 16384 : ℝ))).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320),
         BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
         BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)] := by
      simp only [List.map_append, List.map_cons, List.map_nil, hP0, hP1, hNT, hMid, hNB, hP29, hP30]
    rcases hSgn with rfl | rfl
    · have hb1 : fle_leZ 0 1 = true := rfl
      have hr1 : (0 : ℝ) ≤ ε_s := by dsimp [ε_s]; norm_num
      simp only [hb1, ↓reduceIte, hr1]
      exact hPosEq
    · have hb2 : fle_leZ 0 (-1) = false := rfl
      have hr2 : ¬ ((0 : ℝ) ≤ ε_s) := by dsimp [ε_s]; norm_num
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, hr2, List.map_reverse]
      exact congrArg List.reverse hPosEq

  have hMapBlk0 : (fle_splicedBlkZ81920 0 gxi gyi sgn).map fle_q81920ToR3 =
      splicedMiterBlockAt 0 gx gy ε_s := by
    simpa using hMapBlkFlag 0
  have hMapBlk1 : (fle_splicedBlkZ81920 1 gxi gyi sgn).map fle_q81920ToR3 =
      splicedMiterBlock gx gy ε_s := by
    have h1 := hMapBlkFlag 1
    have hmul : ((1 : ℤ) : ℝ) * (5 / 16384 : ℝ) = (5 / 16384 : ℝ) := by norm_num
    rw [hmul] at h1
    exact h1

  have hC2 :
      (L₁_z ++ fle_splicedBlkZ81920 1 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3 =
        L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂ := by
    simp only [List.map_append, hMapBlk1]
    rfl

  have hLerpSelf : ∀ (W : List R3) (lam : ℝ), fle_lerpPoly W W lam = W := by
    intro W lam
    induction W with
    | nil => rfl
    | cons a as ih =>
        simp only [fle_lerpPoly, List.zipWith_cons_cons]
        exact congrArg₂ List.cons (by module) ih

  have hLerpAppend : ∀ {A₀ A₁ B₀ B₁ : List R3} (lam : ℝ),
      A₀.length = A₁.length →
      fle_lerpPoly (A₀ ++ B₀) (A₁ ++ B₁) lam = fle_lerpPoly A₀ A₁ lam ++ fle_lerpPoly B₀ B₁ lam := by
    intro A₀ A₁ B₀ B₁ lam hLen
    unfold fle_lerpPoly
    exact List.zipWith_append hLen

  have hLerpReverse : ∀ {A₀ A₁ : List R3} (lam : ℝ),
      A₀.length = A₁.length →
      fle_lerpPoly A₀.reverse A₁.reverse lam = (fle_lerpPoly A₀ A₁ lam).reverse := by
    intro A₀
    induction A₀ with
    | nil =>
        intro A₁ lam hLen
        cases A₁ with
        | nil => rfl
        | cons _ _ => simp at hLen
    | cons a as ih =>
        intro A₁ lam hLen
        cases A₁ with
        | nil => simp at hLen
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
            simp only [List.reverse_cons]
            have hLenR : as.reverse.length = bs.reverse.length := by
              simp [hLen]
            rw [hLerpAppend lam hLenR, ih lam hLen]
            simp [fle_lerpPoly]

  have hLerpMiter : ∀ (u : ℝ) (V_b M_b : List R3),
      fle_lerpPoly
        (List.zipWith (fun v m => v + (0 : ℝ) • m) V_b M_b)
        (List.zipWith (fun v m => v + (5 / 16384 : ℝ) • m) V_b M_b)
        (u / (5 / 16384 : ℝ)) =
      List.zipWith (fun v m => v + u • m) V_b M_b := by
    intro u V_b
    induction V_b with
    | nil => intro M_b; rfl
    | cons v vs ih =>
        intro M_b
        cases M_b with
        | nil => rfl
        | cons m ms =>
            simp only [fle_lerpPoly, List.zipWith_cons_cons]
            congr 1
            · have hlam : u / (5 / 16384 : ℝ) = (16384 / 5 : ℝ) * u := by ring
              rw [hlam]
              module
            · exact ih ms

  have hLenMiter : ∀ w : ℝ, (miterOffsetVerts w).length = 28 := by
    intro w
    unfold miterOffsetVerts frame10BlueVtVerts blueMiterVecs
    rw [List.length_zipWith, List.length_map, List.length_map]
    have h1 : frame10BlueVtQ4096.length = 28 := by decide
    have h2 : blueMiterInt5.length = 28 := by decide
    rw [h1, h2]
    rfl

  have hC3 : ∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂ =
        fle_lerpPoly
          ((L₁_z ++ fle_splicedBlkZ81920 0 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3)
          ((L₁_z ++ fle_splicedBlkZ81920 1 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3)
          (u / (5 / 16384 : ℝ)) := by
    intro u _
    set lam : ℝ := u / (5 / 16384 : ℝ)
    simp only [List.map_append, hMapBlk0, hMapBlk1]
    change L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂ =
      fle_lerpPoly (L₁ ++ splicedMiterBlockAt 0 gx gy ε_s ++ L₂)
        (L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂) lam
    unfold splicedMiterBlock
    have hBuLerp : fle_lerpPoly (miterOffsetVerts 0) (miterOffsetVerts (5 / 16384 : ℝ)) lam =
        miterOffsetVerts u := hLerpMiter u frame10BlueVtVerts blueMiterVecs
    have hHeadLerp : ∀ (A B : List R3), A.length = B.length →
        (fle_lerpPoly A B lam).headD 0 = (1 - lam) • A.headD 0 + lam • B.headD 0 := by
      intro A B hAB
      cases A with
      | nil =>
          cases B with
          | nil => simp [fle_lerpPoly]
          | cons _ _ => simp at hAB
      | cons a as =>
          cases B with
          | nil => simp at hAB
          | cons b bs => rfl
    have hMB_u : (miterOffsetVerts u).headD 0 =
        (1 - lam) • (miterOffsetVerts 0).headD 0 + lam • (miterOffsetVerts (5 / 16384 : ℝ)).headD 0 := by
      rw [← hBuLerp, hHeadLerp _ _ (by rw [hLenMiter, hLenMiter])]
    have hMid_u : ((miterOffsetVerts u).drop 2).take 25 =
        fle_lerpPoly (((miterOffsetVerts 0).drop 2).take 25)
          (((miterOffsetVerts (5 / 16384 : ℝ)).drop 2).take 25) lam := by
      rw [← hBuLerp]
      unfold fle_lerpPoly
      rw [List.drop_zipWith, List.take_zipWith]
    have hNT_u : (miterOffsetVerts u).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) =
        (1 - lam) • ((miterOffsetVerts 0).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)) +
          lam • ((miterOffsetVerts (5 / 16384 : ℝ)).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)) := by
      rw [hMB_u]; module
    have hNB_u : (miterOffsetVerts u).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) =
        (1 - lam) • ((miterOffsetVerts 0).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)) +
          lam • ((miterOffsetVerts (5 / 16384 : ℝ)).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)) := by
      rw [hMB_u]; module
    have hConstLerp : ∀ c : R3, c = (1 - lam) • c + lam • c := fun c => by module
    have hLen25 : ∀ w : ℝ, (((miterOffsetVerts w).drop 2).take 25).length = 25 := by
      intro w
      rw [List.length_take, List.length_drop, hLenMiter w]
      rfl
    have hBlkLerp : splicedMiterBlockAt u gx gy ε_s =
        fle_lerpPoly (splicedMiterBlockAt 0 gx gy ε_s) (splicedMiterBlockAt (5 / 16384 : ℝ) gx gy ε_s) lam := by
      unfold splicedMiterBlockAt
      dsimp only
      let pos_w := fun w : ℝ =>
        [BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
         BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
         (miterOffsetVerts w).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)] ++
        ((miterOffsetVerts w).drop 2).take 25 ++
        [(miterOffsetVerts w).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320),
         BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
         BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)]
      have hPosLen : ∀ w : ℝ, (pos_w w).length = 31 := by
        intro w
        dsimp [pos_w]
        simp [hLen25 w]
      have hPosLerp : pos_w u = fle_lerpPoly (pos_w 0) (pos_w (5 / 16384 : ℝ)) lam := by
        dsimp [pos_w]
        simp only [fle_lerpPoly, List.zipWith_cons_cons]
        refine congrArg₂ List.cons (hConstLerp _) (congrArg₂ List.cons (hConstLerp _)
          (congrArg₂ List.cons hNT_u ?_))
        change ((miterOffsetVerts u).drop 2).take 25 ++ _ =
          fle_lerpPoly (((miterOffsetVerts 0).drop 2).take 25 ++ _)
            (((miterOffsetVerts (5 / 16384 : ℝ)).drop 2).take 25 ++ _) lam
        rw [hLerpAppend lam (by rw [hLen25, hLen25])]
        refine congrArg₂ List.append hMid_u ?_
        simp only [fle_lerpPoly, List.zipWith_cons_cons, List.zipWith_nil_right]
        exact congrArg₂ List.cons hNB_u (congrArg₂ List.cons (hConstLerp _)
          (congrArg₂ List.cons (hConstLerp _) rfl))
      change (if 0 ≤ ε_s then pos_w u else (pos_w u).reverse) =
        fle_lerpPoly (if 0 ≤ ε_s then pos_w 0 else (pos_w 0).reverse)
          (if 0 ≤ ε_s then pos_w (5 / 16384 : ℝ) else (pos_w (5 / 16384 : ℝ)).reverse) lam
      split_ifs
      · exact hPosLerp
      · rw [hLerpReverse lam (by rw [hPosLen, hPosLen]), ← hPosLerp]
    have hBlkLen : ∀ w : ℝ, (splicedMiterBlockAt w gx gy ε_s).length = 31 := by
      intro w
      unfold splicedMiterBlockAt
      dsimp only
      split_ifs <;> simp [hLen25 w]
    rw [hLerpAppend lam (by simp [hBlkLen]), hLerpAppend lam rfl, hLerpSelf, hLerpSelf, ← hBlkLerp]

  have hC4 : (1 / 4 : ℝ) ≤ inner ℝ (q4096ToR3 (-2470, -896, 0) - BraidClosure.mkR3 gx gy 0)
      (-BraidClosure.mkR3 (4 / 5) (3 / 5) 0) := by
    rw [hInnerR3]
    unfold q4096ToR3
    simp only [PiLp.sub_apply, PiLp.neg_apply, hMk0, hMk1, hMk2]
    dsimp [gx, gy]
    have hAlR : (5120 : ℝ) ≤ ((2470 : ℝ) + 4 * (gxi : ℝ)) * 4 + ((896 : ℝ) + 4 * (gyi : ℝ)) * 3 := by
      exact_mod_cast hAlign
    linarith

  
  
  
  have hRadR : (gxi : ℝ) * (gxi : ℝ) + (gyi : ℝ) * (gyi : ℝ) ≤ 660 * 660 := by
    exact_mod_cast hRad

  have hC5 : Disjoint (eqRibbonThickBox gx gy) rbgTorus3 := by
    rw [Set.disjoint_left]
    intro x hxRib hxTor
    rcases hxRib with ⟨_, p, hpSeg, hpDist⟩
    rcases hpSeg with ⟨a, b, ha0, hb0, hab, rfl⟩
    let M_G0 : R3 := BraidClosure.mkR3 gx gy 0
    let M_B0 : R3 := q4096ToR3 (-2470, -896, 0)
    have hp0 : (a • M_G0 + b • M_B0) 0 = a * gx + b * (-2470 / 4096 : ℝ) := by
      simp [M_G0, M_B0, q4096ToR3, hMk0]
    have hp1 : (a • M_G0 + b • M_B0) 1 = a * gy + b * (-896 / 4096 : ℝ) := by
      simp [M_G0, M_B0, q4096ToR3, hMk1]
    have hG_sq : gx ^ 2 + gy ^ 2 ≤ (660 / 1024 : ℝ) ^ 2 := by
      dsimp [gx, gy]
      nlinarith
    have hB_sq : (-2470 / 4096 : ℝ) ^ 2 + (-896 / 4096 : ℝ) ^ 2 ≤ (660 / 1024 : ℝ) ^ 2 := by
      norm_num
    set p0 : ℝ := (a • M_G0 + b • M_B0) 0
    set p1 : ℝ := (a • M_G0 + b • M_B0) 1
    have hp_sq : p0 ^ 2 + p1 ^ 2 ≤ (660 / 1024 : ℝ) ^ 2 := by
      rw [hp0, hp1]
      have hid : (a * gx + b * (-2470 / 4096 : ℝ)) ^ 2 + (a * gy + b * (-896 / 4096 : ℝ)) ^ 2 =
          a * (a + b) * (gx ^ 2 + gy ^ 2) +
          b * (a + b) * ((-2470 / 4096 : ℝ) ^ 2 + (-896 / 4096 : ℝ) ^ 2) -
          a * b * ((gx - (-2470 / 4096 : ℝ)) ^ 2 + (gy - (-896 / 4096 : ℝ)) ^ 2) := by ring
      rw [hid, hab]
      nlinarith [sq_nonneg (gx - (-2470 / 4096 : ℝ)), sq_nonneg (gy - (-896 / 4096 : ℝ)),
        mul_nonneg ha0 hb0]
    set d0 : ℝ := x 0 - p0
    set d1 : ℝ := x 1 - p1
    have hd_sq : d0 ^ 2 + d1 ^ 2 ≤ (8 / 1024 : ℝ) ^ 2 := hpDist
    have hx_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxTor.1
    have hx_split : (x 0) ^ 2 + (x 1) ^ 2 ≤ (3 / 2 : ℝ) * (p0 ^ 2 + p1 ^ 2) + 3 * (d0 ^ 2 + d1 ^ 2) := by
      have hx0 : x 0 = p0 + d0 := by dsimp [d0]; ring
      have hx1 : x 1 = p1 + d1 := by dsimp [d1]; ring
      rw [hx0, hx1]
      nlinarith [sq_nonneg (p0 - 2 * d0), sq_nonneg (p1 - 2 * d1)]
    linarith

  have hNatBle : ∀ x y : ℕ, Nat.ble x y = decide (x ≤ y) := by
    intro x
    induction x with
    | zero => intro y; simp [Nat.ble]
    | succ x ih => intro y; cases y <;> simp [Nat.ble, ih]
  have hLtZ : ∀ a b : ℤ, fle_ltZ a b = true ↔ a < b := by
    intro a b
    cases a <;> cases b <;>
      simp [fle_ltZ, hNatBle, Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  have hEqZ_iff : ∀ a b : ℤ, fle_eqZ a b = true ↔ a = b := by
    intro a b
    cases a <;> cases b <;> simp [fle_eqZ]
  have hMinZ : ∀ a b : ℤ, fle_minZ a b = min a b := by
    intro a b
    unfold fle_minZ
    by_cases h : a < b
    · rw [if_pos ((hLtZ a b).mpr h), min_eq_left (le_of_lt h)]
    · have hfalse : fle_ltZ a b = false := Bool.eq_false_iff.mpr (fun ht => h ((hLtZ a b).mp ht))
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (min_eq_right (by omega)).symm
  have hMaxZ : ∀ a b : ℤ, fle_maxZ a b = max a b := by
    intro a b
    unfold fle_maxZ
    by_cases h : b < a
    · rw [if_pos ((hLtZ b a).mpr h), max_eq_left (le_of_lt h)]
    · have hfalse : fle_ltZ b a = false := Bool.eq_false_iff.mpr (fun ht => h ((hLtZ b a).mp ht))
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (max_eq_right (by omega)).symm

  have hBBoxLoopZ : ∀ (ps : List (ℤ × ℤ × ℤ)) (xlo xhi ylo yhi zlo zhi : ℤ),
      (fle_bboxLoop ps xlo xhi ylo yhi zlo zhi).zlo ≤ zlo ∧
      zhi ≤ (fle_bboxLoop ps xlo xhi ylo yhi zlo zhi).zhi ∧
      ∀ q ∈ ps,
        (fle_bboxLoop ps xlo xhi ylo yhi zlo zhi).zlo ≤ q.2.2 ∧
        q.2.2 ≤ (fle_bboxLoop ps xlo xhi ylo yhi zlo zhi).zhi := by
    intro ps
    induction ps with
    | nil =>
        intro xlo xhi ylo yhi zlo zhi
        simp [fle_bboxLoop]
    | cons p rest ih =>
        intro xlo xhi ylo yhi zlo zhi
        simp only [fle_bboxLoop, hMinZ, hMaxZ]
        obtain ⟨h1, h2, h3⟩ := ih (min p.1 xlo) (max p.1 xhi)
          (min p.2.1 ylo) (max p.2.1 yhi) (min p.2.2 zlo) (max p.2.2 zhi)
        refine ⟨le_trans h1 (min_le_right _ _), le_trans (le_max_right _ _) h2, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact ⟨le_trans h1 (min_le_left _ _), le_trans (le_max_left _ _) h2⟩
        · exact h3 q hq_rest

  have hBBoxOfZ : ∀ (S_pts : List (ℤ × ℤ × ℤ)) (q : ℤ × ℤ × ℤ),
      q ∈ S_pts → (fle_bboxOf S_pts).zlo ≤ q.2.2 ∧ q.2.2 ≤ (fle_bboxOf S_pts).zhi := by
    intro S_pts q hq
    cases S_pts with
    | nil => simp at hq
    | cons p₀ ps =>
        simp only [fle_bboxOf]
        obtain ⟨h1, h2, h3⟩ := hBBoxLoopZ ps p₀.1 p₀.1 p₀.2.1 p₀.2.1 p₀.2.2 p₀.2.2
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · exact ⟨h1, h2⟩
        · exact h3 q hq_ps

  let qBigToR3 : ℤ × ℤ × ℤ → R3 := fun q =>
    BraidClosure.mkR3 ((q.1 : ℝ) / 10737418240) ((q.2.1 : ℝ) / 10737418240) ((q.2.2 : ℝ) / 10737418240)

  have hExistsMinProj : ∀ (w₁ w₂ : ℤ) (S_pts : List (ℤ × ℤ × ℤ)),
      S_pts ≠ [] →
      ∃ q_min ∈ S_pts, ∀ q ∈ S_pts, w₁ * q_min.1 + w₂ * q_min.2.1 ≤ w₁ * q.1 + w₂ * q.2.1 := by
    intro w₁ w₂ S_pts hne
    cases S_pts with
    | nil => exact absurd rfl hne
    | cons p₀ ps =>
        induction ps generalizing p₀ with
        | nil =>
            exact ⟨p₀, List.mem_singleton.mpr rfl, fun q hq => by rw [List.mem_singleton.mp hq]⟩
        | cons p₁ rest ih =>
            obtain ⟨qm, hqm_mem, hqm_le⟩ := ih p₁ (List.cons_ne_nil _ _)
            by_cases hcmp : w₁ * p₀.1 + w₂ * p₀.2.1 ≤ w₁ * qm.1 + w₂ * qm.2.1
            · refine ⟨p₀, List.mem_cons_self, ?_⟩
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq_tail
              · exact le_refl _
              · exact le_trans hcmp (hqm_le q hq_tail)
            · refine ⟨qm, List.mem_cons_of_mem p₀ hqm_mem, ?_⟩
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq_tail
              · omega
              · exact hqm_le q hq_tail

  have hRibSep_sound : ∀ (S_pts : List (ℤ × ℤ × ℤ)),
      S_pts ≠ [] →
      fle_ribbonSepBig S_pts gxi gyi = true →
      Disjoint (convexHull ℝ {y : R3 | y ∈ S_pts.map qBigToR3}) (eqRibbonThickBox gx gy) := by
    intro S_pts hne hSep
    unfold fle_ribbonSepBig at hSep
    dsimp only at hSep
    simp only [Bool.or_eq_true] at hSep
    rcases hSep with (hz_hi | hz_lo) | hw_any
    · have hz_lt : (167772160 : ℤ) < (fle_bboxOf S_pts).zlo := (hLtZ _ _).mp hz_hi
      let H_up : Set R3 := {y : R3 | (16 / 1024 : ℝ) < y 2}
      have hConv : Convex ℝ H_up := by
        intro u hu v hv a b ha hb hab
        change (16 / 1024 : ℝ) < (a • u + b • v) 2
        have hu' : (16 / 1024 : ℝ) < u 2 := hu
        have hv' : (16 / 1024 : ℝ) < v 2 := hv
        have hc : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
        rw [hc]; exact hLinGt ha hb hab hu' hv'
      have hSub : convexHull ℝ {y : R3 | y ∈ S_pts.map qBigToR3} ⊆ H_up := by
        apply convexHull_min _ hConv
        intro y hy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        have hqz : (167772160 : ℤ) < q.2.2 := lt_of_lt_of_le hz_lt (hBBoxOfZ S_pts q hq).1
        have hqzR : (167772160 : ℝ) < (q.2.2 : ℝ) := by exact_mod_cast hqz
        change (16 / 1024 : ℝ) < (qBigToR3 q) 2
        dsimp [qBigToR3]
        rw [hMk2]
        linarith
      rw [Set.disjoint_left]
      intro y hyHull hyRib
      have hyUp : (16 / 1024 : ℝ) < y 2 := hSub hyHull
      have hyAbs : y 2 ≤ 16 / 1024 := (abs_le.mp hyRib.1).2
      linarith
    · have hz_gt : (fle_bboxOf S_pts).zhi < -167772160 := (hLtZ _ _).mp hz_lo
      let H_dn : Set R3 := {y : R3 | y 2 < -(16 / 1024 : ℝ)}
      have hConv : Convex ℝ H_dn := by
        intro u hu v hv a b ha hb hab
        change (a • u + b • v) 2 < -(16 / 1024 : ℝ)
        have hu' : u 2 < -(16 / 1024 : ℝ) := hu
        have hv' : v 2 < -(16 / 1024 : ℝ) := hv
        have hc : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
        rw [hc]; exact hLinLt ha hb hab hu' hv'
      have hSub : convexHull ℝ {y : R3 | y ∈ S_pts.map qBigToR3} ⊆ H_dn := by
        apply convexHull_min _ hConv
        intro y hy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        have hqz : q.2.2 < -167772160 := lt_of_le_of_lt (hBBoxOfZ S_pts q hq).2 hz_gt
        have hqzR : (q.2.2 : ℝ) < (-167772160 : ℝ) := by exact_mod_cast hqz
        change (qBigToR3 q) 2 < -(16 / 1024 : ℝ)
        dsimp [qBigToR3]
        rw [hMk2]
        linarith
      rw [Set.disjoint_left]
      intro y hyHull hyRib
      have hyDn : y 2 < -(16 / 1024 : ℝ) := hSub hyHull
      have hyAbs : -(16 / 1024 : ℝ) ≤ y 2 := (abs_le.mp hyRib.1).1
      linarith
    · rw [List.any_eq_true] at hw_any
      rcases hw_any with ⟨w, _, hw_ok⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        hEqZ_iff, List.all_eq_true, hMaxZ, hLtZ] at hw_ok
      rcases hw_ok with ⟨hw_nz, hw_all⟩
      have hw_pos : (0 : ℝ) < (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 := by
        rcases hw_nz with hw1 | hw2
        · have hw1R : (w.1 : ℝ) ≠ 0 := by exact_mod_cast hw1
          nlinarith [sq_pos_of_ne_zero hw1R, sq_nonneg (w.2 : ℝ)]
        · have hw2R : (w.2 : ℝ) ≠ 0 := by exact_mod_cast hw2
          nlinarith [sq_nonneg (w.1 : ℝ), sq_pos_of_ne_zero hw2R]
      obtain ⟨q_min, hq_min_mem, hq_min_le⟩ := hExistsMinProj w.1 w.2 S_pts hne
      let d_max : ℤ := max (w.1 * (10485760 * gxi) + w.2 * (10485760 * gyi))
        (w.1 * (-6474956800) + w.2 * (-2348810240))
      let s_min : ℤ := w.1 * q_min.1 + w.2 * q_min.2.1
      obtain ⟨hd_lt, hr_lt⟩ := hw_all q_min hq_min_mem
      change d_max < s_min at hd_lt
      change 83886080 * 83886080 * (w.1 * w.1 + w.2 * w.2) < (s_min - d_max) * (s_min - d_max) at hr_lt
      let H_w : Set R3 := {y : R3 | (s_min : ℝ) / 10737418240 ≤ (w.1 : ℝ) * y 0 + (w.2 : ℝ) * y 1}
      have hConv : Convex ℝ H_w := by
        intro u hu v hv a b ha hb hab
        change (s_min : ℝ) / 10737418240 ≤ (w.1 : ℝ) * (a • u + b • v) 0 + (w.2 : ℝ) * (a • u + b • v) 1
        have hu' : (s_min : ℝ) / 10737418240 ≤ (w.1 : ℝ) * u 0 + (w.2 : ℝ) * u 1 := hu
        have hv' : (s_min : ℝ) / 10737418240 ≤ (w.1 : ℝ) * v 0 + (w.2 : ℝ) * v 1 := hv
        have hc0 : (a • u + b • v) 0 = a * u 0 + b * v 0 := by simp
        have hc1 : (a • u + b • v) 1 = a * u 1 + b * v 1 := by simp
        rw [hc0, hc1]
        have hrw : (w.1 : ℝ) * (a * u 0 + b * v 0) + (w.2 : ℝ) * (a * u 1 + b * v 1) =
            a * ((w.1 : ℝ) * u 0 + (w.2 : ℝ) * u 1) + b * ((w.1 : ℝ) * v 0 + (w.2 : ℝ) * v 1) := by ring
        rw [hrw]
        exact hLinGe ha hb hab hu' hv'
      have hSub : convexHull ℝ {y : R3 | y ∈ S_pts.map qBigToR3} ⊆ H_w := by
        apply convexHull_min _ hConv
        intro y hy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        have hleZ : s_min ≤ w.1 * q.1 + w.2 * q.2.1 := hq_min_le q hq
        have hleR : (s_min : ℝ) ≤ (w.1 : ℝ) * (q.1 : ℝ) + (w.2 : ℝ) * (q.2.1 : ℝ) := by
          exact_mod_cast hleZ
        change (s_min : ℝ) / 10737418240 ≤ (w.1 : ℝ) * (qBigToR3 q) 0 + (w.2 : ℝ) * (qBigToR3 q) 1
        dsimp [qBigToR3]
        rw [hMk0, hMk1]
        linarith
      rw [Set.disjoint_left]
      intro y hyHull hyRib
      have hyW : (s_min : ℝ) / 10737418240 ≤ (w.1 : ℝ) * y 0 + (w.2 : ℝ) * y 1 := hSub hyHull
      rcases hyRib.2 with ⟨p, hpSeg, hpDist⟩
      rcases hpSeg with ⟨a, b, ha0, hb0, hab, rfl⟩
      let M_G0 : R3 := BraidClosure.mkR3 gx gy 0
      let M_B0 : R3 := q4096ToR3 (-2470, -896, 0)
      have hp0 : (a • M_G0 + b • M_B0) 0 = a * gx + b * (-2470 / 4096 : ℝ) := by
        simp [M_G0, M_B0, q4096ToR3, hMk0]
      have hp1 : (a • M_G0 + b • M_B0) 1 = a * gy + b * (-896 / 4096 : ℝ) := by
        simp [M_G0, M_B0, q4096ToR3, hMk1]
      have hd_G : (w.1 : ℝ) * gx + (w.2 : ℝ) * gy ≤ (d_max : ℝ) / 10737418240 := by
        have h1 : w.1 * (10485760 * gxi) + w.2 * (10485760 * gyi) ≤ d_max := le_max_left _ _
        have h1R : (w.1 : ℝ) * (10485760 * (gxi : ℝ)) + (w.2 : ℝ) * (10485760 * (gyi : ℝ)) ≤ (d_max : ℝ) := by
          exact_mod_cast h1
        dsimp [gx, gy]
        linarith
      have hd_B : (w.1 : ℝ) * (-2470 / 4096 : ℝ) + (w.2 : ℝ) * (-896 / 4096 : ℝ) ≤ (d_max : ℝ) / 10737418240 := by
        have h2 : w.1 * (-6474956800) + w.2 * (-2348810240) ≤ d_max := le_max_right _ _
        have h2R : (w.1 : ℝ) * (-6474956800 : ℝ) + (w.2 : ℝ) * (-2348810240 : ℝ) ≤ (d_max : ℝ) := by
          exact_mod_cast h2
        linarith
      set p0 : ℝ := (a • M_G0 + b • M_B0) 0
      set p1 : ℝ := (a • M_G0 + b • M_B0) 1
      have hp_proj : (w.1 : ℝ) * p0 + (w.2 : ℝ) * p1 ≤ (d_max : ℝ) / 10737418240 := by
        rw [hp0, hp1]
        have hrw : (w.1 : ℝ) * (a * gx + b * (-2470 / 4096 : ℝ)) + (w.2 : ℝ) * (a * gy + b * (-896 / 4096 : ℝ)) =
            a * ((w.1 : ℝ) * gx + (w.2 : ℝ) * gy) +
            b * ((w.1 : ℝ) * (-2470 / 4096 : ℝ) + (w.2 : ℝ) * (-896 / 4096 : ℝ)) := by ring
        rw [hrw]
        exact hLinLe ha0 hb0 hab hd_G hd_B
      set δ0 : ℝ := y 0 - p0
      set δ1 : ℝ := y 1 - p1
      have hδ_dist : δ0 ^ 2 + δ1 ^ 2 ≤ (8 / 1024 : ℝ) ^ 2 := hpDist
      have hd_ltR : (d_max : ℝ) < (s_min : ℝ) := by exact_mod_cast hd_lt
      have hr_ltR : (83886080 : ℝ) * 83886080 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) <
          ((s_min : ℝ) - (d_max : ℝ)) ^ 2 := by
        have hcast : ((83886080 * 83886080 * (w.1 * w.1 + w.2 * w.2) : ℤ) : ℝ) <
            (((s_min - d_max) * (s_min - d_max) : ℤ) : ℝ) := by exact_mod_cast hr_lt
        push_cast at hcast
        nlinarith
      have hδ_lo : ((s_min : ℝ) - (d_max : ℝ)) / 10737418240 ≤ (w.1 : ℝ) * δ0 + (w.2 : ℝ) * δ1 := by
        dsimp [δ0, δ1]
        linarith
      have hpos_gap : 0 < ((s_min : ℝ) - (d_max : ℝ)) / 10737418240 := by linarith
      have hsq_lo : (((s_min : ℝ) - (d_max : ℝ)) / 10737418240) ^ 2 ≤
          ((w.1 : ℝ) * δ0 + (w.2 : ℝ) * δ1) ^ 2 := by
        nlinarith
      have hsq_strict : (8 / 1024 : ℝ) ^ 2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) <
          (((s_min : ℝ) - (d_max : ℝ)) / 10737418240) ^ 2 := by
        linarith
      have hCS : ((w.1 : ℝ) * δ0 + (w.2 : ℝ) * δ1) ^ 2 ≤
          (8 / 1024 : ℝ) ^ 2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) := by
        have hid : ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) * (δ0 ^ 2 + δ1 ^ 2) -
            ((w.1 : ℝ) * δ0 + (w.2 : ℝ) * δ1) ^ 2 = ((w.1 : ℝ) * δ1 - (w.2 : ℝ) * δ0) ^ 2 := by ring
        nlinarith [sq_nonneg ((w.1 : ℝ) * δ1 - (w.2 : ℝ) * δ0)]
      linarith

  have hPlCurve_corners : ∀ (W : List R3), 3 ≤ W.length → ∀ (k : Fin W.length),
      plCurve W ((k.val : ℝ) + (1 / 65536 : ℝ)) =
        (1 - (1 / 65536 : ℝ)) • (W[k.val]'k.isLt) +
          (1 / 65536 : ℝ) • (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∧
      plCurve W ((k.val : ℝ) - (1 / 65536 : ℝ)) =
        (1 - (1 / 65536 : ℝ)) • (W[k.val]'k.isLt) +
          (1 / 65536 : ℝ) • (W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro W hLen k
    let ε₀ : ℝ := 1 / 65536
    have hW0 : W.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast (show 0 < W.length by omega)
    have hk_lt_R : (k.val : ℝ) + 1 ≤ (W.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt k.isLt)
    have hk_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hε0 : (0 : ℝ) < ε₀ := by dsimp [ε₀]; norm_num
    have hε1 : ε₀ < 1 := by dsimp [ε₀]; norm_num
    change plCurve W ((k.val : ℝ) + ε₀) = (1 - ε₀) • W[k.val]'_ + ε₀ • W[(k.val + 1) % W.length]'_ ∧
      plCurve W ((k.val : ℝ) - ε₀) = (1 - ε₀) • W[k.val]'_ + ε₀ • W[(k.val + W.length - 1) % W.length]'_
    constructor
    · unfold plCurve
      rw [dif_neg hW0]
      dsimp only
      have hfl1 : Int.floor (((k.val : ℝ) + ε₀) / (W.length : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        simp only [Int.cast_zero, zero_add]
        exact ⟨by positivity, (div_lt_one hn_pos).mpr (by linarith)⟩
      set s_val : ℝ := ((k.val : ℝ) + ε₀) - (W.length : ℝ) * (Int.floor (((k.val : ℝ) + ε₀) / (W.length : ℝ)) : ℝ)
      have hs : s_val = (k.val : ℝ) + ε₀ := by
        dsimp [s_val]; rw [hfl1]; simp
      have hfl2 : Int.floor s_val = (k.val : ℤ) := by
        rw [hs, Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hk_nat : (Int.floor s_val).toNat = k.val := by
        rw [hfl2, Int.toNat_natCast]
      have hα : s_val - ((Int.floor s_val).toNat : ℝ) = ε₀ := by
        rw [hk_nat, hs]; ring
      have hv1 : W[(Int.floor s_val).toNat % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) =
          W[k.val]'k.isLt := by
        apply hGetEq
        rw [hk_nat, Nat.mod_eq_of_lt k.isLt]
      have hv2 : W[((Int.floor s_val).toNat + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) =
          W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
        apply hGetEq
        rw [hk_nat]
      rw [hα, hv1, hv2]
    · unfold plCurve
      rw [dif_neg hW0]
      dsimp only
      set s_val : ℝ := ((k.val : ℝ) - ε₀) - (W.length : ℝ) * (Int.floor (((k.val : ℝ) - ε₀) / (W.length : ℝ)) : ℝ)
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · have hfl1 : Int.floor (((k.val : ℝ) - ε₀) / (W.length : ℝ)) = -1 := by
          rw [hk0, Nat.cast_zero, zero_sub, Int.floor_eq_iff]
          push_cast
          have hn3 : (3 : ℝ) ≤ (W.length : ℝ) := by exact_mod_cast hLen
          exact ⟨(le_div_iff₀ hn_pos).mpr (by linarith), (div_lt_iff₀ hn_pos).mpr (by linarith)⟩
        have hs : s_val = (W.length : ℝ) - ε₀ := by
          dsimp [s_val]; rw [hfl1, hk0]; push_cast; ring
        have hn1_cast : ((W.length - 1 : ℕ) : ℝ) = (W.length : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hfl2 : Int.floor s_val = ((W.length - 1 : ℕ) : ℤ) := by
          rw [hs, Int.floor_eq_iff, Int.cast_natCast, hn1_cast]
          exact ⟨by linarith, by linarith⟩
        have hk_nat : (Int.floor s_val).toNat = W.length - 1 := by
          rw [hfl2, Int.toNat_natCast]
        have hα : s_val - ((Int.floor s_val).toNat : ℝ) = 1 - ε₀ := by
          rw [hk_nat, hs, hn1_cast]; ring
        have hv1 : W[(Int.floor s_val).toNat % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) =
            W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
          apply hGetEq
          rw [hk_nat, hk0, zero_add]
        have hv2 : W[((Int.floor s_val).toNat + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) =
            W[k.val]'k.isLt := by
          apply hGetEq
          rw [hk_nat, Nat.sub_add_cancel (by omega), Nat.mod_self, hk0]
        rw [hα, hv1, hv2]
        module
      · have hk1_ge : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk_pos
        have hfl1 : Int.floor (((k.val : ℝ) - ε₀) / (W.length : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]
          simp only [Int.cast_zero, zero_add]
          exact ⟨div_nonneg (by linarith) (le_of_lt hn_pos), (div_lt_one hn_pos).mpr (by linarith)⟩
        have hs : s_val = (k.val : ℝ) - ε₀ := by
          dsimp [s_val]; rw [hfl1]; simp
        have hk1_cast : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
        have hfl2 : Int.floor s_val = ((k.val - 1 : ℕ) : ℤ) := by
          rw [hs, Int.floor_eq_iff, Int.cast_natCast, hk1_cast]
          exact ⟨by linarith, by linarith⟩
        have hk_nat : (Int.floor s_val).toNat = k.val - 1 := by
          rw [hfl2, Int.toNat_natCast]
        have hα : s_val - ((Int.floor s_val).toNat : ℝ) = 1 - ε₀ := by
          rw [hk_nat, hs, hk1_cast]; ring
        have hv1 : W[(Int.floor s_val).toNat % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) =
            W[(k.val + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
          apply hGetEq
          have hadd : k.val + W.length - 1 = (k.val - 1) + W.length := by omega
          rw [hk_nat, hadd, Nat.add_mod_right]
        have hv2 : W[((Int.floor s_val).toNat + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) =
            W[k.val]'k.isLt := by
          apply hGetEq
          rw [hk_nat, Nat.sub_add_cancel hk_pos, Nat.mod_eq_of_lt k.isLt]
        rw [hα, hv1, hv2]
        module

  let V_z := L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z
  let Vt2 := V_z.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))
  have hLenV_eq : V.length = V_z.length := by
    rw [← hC1, List.length_map]
  have hLenVt2_eq : Vt2.length = V_z.length := List.length_map _
  have hLenV3 : 3 ≤ V.length := by
    rw [hLenV_eq]; exact hLenV

  have hVt2_getD : ∀ (m : ℕ) (hm : m < V_z.length),
      Vt2.getD m (0, 0, 0) = (2 * (V_z[m]'hm).1, 2 * (V_z[m]'hm).2.1, 2 * (V_z[m]'hm).2.2) := by
    intro m hm
    have hm_t2 : m < Vt2.length := by rw [hLenVt2_eq]; exact hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_t2]
    simp [Vt2]

  have hRibAll_unpacked : ∀ k < V_z.length,
      fle_ribbonSepBig (fle_mkCorner3Big Vt2 k) gxi gyi = true ∧
      (k = L₁_z.length ∨ fle_ribbonSepBig (fle_mkESeg2Big Vt2 k) gxi gyi = true) := by
    intro k hk
    have hall := List.all_eq_true.mp hRib k (List.mem_range.mpr (by rw [hLenVt2_eq]; exact hk))
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hall
    exact hall

  have hC6 : ∀ k : Fin V.length, Disjoint (cornerTri V (1 / 65536 : ℝ) k) (eqRibbonThickBox gx gy) := by
    intro k
    have hk_z : k.val < V_z.length := by rw [← hLenV_eq]; exact k.isLt
    have hSep := (hRibAll_unpacked k.val hk_z).1
    have hDisj := hRibSep_sound (fle_mkCorner3Big Vt2 k.val) (by simp [fle_mkCorner3Big]) hSep
    have hHullEq : convexHull ℝ {y : R3 | y ∈ (fle_mkCorner3Big Vt2 k.val).map qBigToR3} =
        cornerTri V (1 / 65536 : ℝ) k := by
      unfold cornerTri fle_mkCorner3Big
      dsimp only
      obtain ⟨hPlus, hMinus⟩ := hPlCurve_corners V hLenV3 k
      have hn_pos_z : 0 < V_z.length := by omega
      have hmp : (k.val + Vt2.length - 1) % Vt2.length < V_z.length := by
        rw [hLenVt2_eq]; exact Nat.mod_lt _ hn_pos_z
      have hmc : k.val % Vt2.length < V_z.length := by
        rw [hLenVt2_eq]; exact Nat.mod_lt _ hn_pos_z
      have hmn : (k.val + 1) % Vt2.length < V_z.length := by
        rw [hLenVt2_eq]; exact Nat.mod_lt _ hn_pos_z
      rw [hVt2_getD _ hmp, hVt2_getD _ hmc, hVt2_getD _ hmn]
      have hV_idx : ∀ (m : ℕ) (hmV : m < V.length) (hmZ : m < V_z.length),
          V[m]'hmV = fle_q81920ToR3 (V_z[m]'hmZ) := by
        intro m hmV hmZ
        have h1 : (V_z.map fle_q81920ToR3)[m]'(by rw [List.length_map]; exact hmZ) = V[m]'hmV := by
          congr 1
        rw [← h1, List.getElem_map]
      have hModPrev : ∀ (m a b : ℕ), a = b → (m + a - 1) % a = (m + b - 1) % b := by
        rintro m a _ rfl; rfl
      have hModNext : ∀ (m a b : ℕ), a = b → (m + 1) % a = (m + 1) % b := by
        rintro m a _ rfl; rfl
      have hp_eq : qBigToR3
          (65535 * (2 * (V_z[k.val % Vt2.length]'hmc).1) + 2 * (V_z[(k.val + Vt2.length - 1) % Vt2.length]'hmp).1,
           65535 * (2 * (V_z[k.val % Vt2.length]'hmc).2.1) + 2 * (V_z[(k.val + Vt2.length - 1) % Vt2.length]'hmp).2.1,
           65535 * (2 * (V_z[k.val % Vt2.length]'hmc).2.2) + 2 * (V_z[(k.val + Vt2.length - 1) % Vt2.length]'hmp).2.2) =
          plCurve V ((k.val : ℝ) - 1 / 65536) := by
        rw [hMinus]
        have hcV : V[k.val]'k.isLt = fle_q81920ToR3 (V_z[k.val % Vt2.length]'hmc) := by
          rw [hV_idx k.val k.isLt hk_z]
          congr 1
          apply hGetEq
          exact (Nat.mod_eq_of_lt (by rw [hLenVt2_eq]; exact hk_z)).symm
        have hpV : V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            fle_q81920ToR3 (V_z[(k.val + Vt2.length - 1) % Vt2.length]'hmp) := by
          rw [hV_idx _ _ (by rw [← hLenV_eq]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
          congr 1
          apply hGetEq
          exact hModPrev k.val _ _ (hLenV_eq.trans hLenVt2_eq.symm)
        rw [hcV, hpV]
        dsimp [qBigToR3, fle_q81920ToR3]
        rw [hMkR3_lin]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hc_eq : qBigToR3
          (65536 * (2 * (V_z[k.val % Vt2.length]'hmc).1),
           65536 * (2 * (V_z[k.val % Vt2.length]'hmc).2.1),
           65536 * (2 * (V_z[k.val % Vt2.length]'hmc).2.2)) = V[k.val]'k.isLt := by
        have hcV : V[k.val]'k.isLt = fle_q81920ToR3 (V_z[k.val % Vt2.length]'hmc) := by
          rw [hV_idx k.val k.isLt hk_z]
          congr 1
          apply hGetEq
          exact (Nat.mod_eq_of_lt (by rw [hLenVt2_eq]; exact hk_z)).symm
        rw [hcV]
        dsimp [qBigToR3, fle_q81920ToR3]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hn_eq : qBigToR3
          (65535 * (2 * (V_z[k.val % Vt2.length]'hmc).1) + 2 * (V_z[(k.val + 1) % Vt2.length]'hmn).1,
           65535 * (2 * (V_z[k.val % Vt2.length]'hmc).2.1) + 2 * (V_z[(k.val + 1) % Vt2.length]'hmn).2.1,
           65535 * (2 * (V_z[k.val % Vt2.length]'hmc).2.2) + 2 * (V_z[(k.val + 1) % Vt2.length]'hmn).2.2) =
          plCurve V ((k.val : ℝ) + 1 / 65536) := by
        rw [hPlus]
        have hcV : V[k.val]'k.isLt = fle_q81920ToR3 (V_z[k.val % Vt2.length]'hmc) := by
          rw [hV_idx k.val k.isLt hk_z]
          congr 1
          apply hGetEq
          exact (Nat.mod_eq_of_lt (by rw [hLenVt2_eq]; exact hk_z)).symm
        have hnV : V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            fle_q81920ToR3 (V_z[(k.val + 1) % Vt2.length]'hmn) := by
          rw [hV_idx _ _ (by rw [← hLenV_eq]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
          congr 1
          apply hGetEq
          exact hModNext k.val _ _ (hLenV_eq.trans hLenVt2_eq.symm)
        rw [hcV, hnV]
        dsimp [qBigToR3, fle_q81920ToR3]
        rw [hMkR3_lin]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      simp only [List.map_cons, List.map_nil, hp_eq, hc_eq, hn_eq]
      congr 1
      ext y
      simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← hHullEq]
    exact hDisj

  have hC7 : ∀ i : Fin V.length,
      i.val ≠ L₁.length →
      Disjoint
        (segment ℝ (V[i.val]'i.isLt)
          (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
        (eqRibbonThickBox gx gy) := by
    intro i hi_ne
    have hi_z : i.val < V_z.length := by rw [← hLenV_eq]; exact i.isLt
    have hi_ne_z : i.val ≠ L₁_z.length := by
      have hL1_len : L₁.length = L₁_z.length := List.length_map _
      omega
    have hSep : fle_ribbonSepBig (fle_mkESeg2Big Vt2 i.val) gxi gyi = true := by
      rcases (hRibAll_unpacked i.val hi_z).2 with hEq | hOk
      · exact absurd hEq hi_ne_z
      · exact hOk
    have hDisj := hRibSep_sound (fle_mkESeg2Big Vt2 i.val) (by simp [fle_mkESeg2Big]) hSep
    have hSegEq : convexHull ℝ {y : R3 | y ∈ (fle_mkESeg2Big Vt2 i.val).map qBigToR3} =
        segment ℝ (V[i.val]'i.isLt)
          (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      unfold fle_mkESeg2Big
      dsimp only
      have hn_pos_z : 0 < V_z.length := by omega
      have hma : i.val % Vt2.length < V_z.length := by
        rw [hLenVt2_eq]; exact Nat.mod_lt _ hn_pos_z
      have hmb : (i.val + 1) % Vt2.length < V_z.length := by
        rw [hLenVt2_eq]; exact Nat.mod_lt _ hn_pos_z
      rw [hVt2_getD _ hma, hVt2_getD _ hmb]
      have hV_idx : ∀ (m : ℕ) (hmV : m < V.length) (hmZ : m < V_z.length),
          V[m]'hmV = fle_q81920ToR3 (V_z[m]'hmZ) := by
        intro m hmV hmZ
        have h1 : (V_z.map fle_q81920ToR3)[m]'(by rw [List.length_map]; exact hmZ) = V[m]'hmV := by
          congr 1
        rw [← h1, List.getElem_map]
      have ha_eq : qBigToR3
          (65536 * (2 * (V_z[i.val % Vt2.length]'hma).1),
           65536 * (2 * (V_z[i.val % Vt2.length]'hma).2.1),
           65536 * (2 * (V_z[i.val % Vt2.length]'hma).2.2)) = V[i.val]'i.isLt := by
        have haV : V[i.val]'i.isLt = fle_q81920ToR3 (V_z[i.val % Vt2.length]'hma) := by
          rw [hV_idx i.val i.isLt hi_z]
          congr 1
          apply hGetEq
          exact (Nat.mod_eq_of_lt (by rw [hLenVt2_eq]; exact hi_z)).symm
        rw [haV]
        dsimp [qBigToR3, fle_q81920ToR3]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hModNext : ∀ (m a b : ℕ), a = b → (m + 1) % a = (m + 1) % b := by
        rintro m a _ rfl; rfl
      have hb_eq : qBigToR3
          (65536 * (2 * (V_z[(i.val + 1) % Vt2.length]'hmb).1),
           65536 * (2 * (V_z[(i.val + 1) % Vt2.length]'hmb).2.1),
           65536 * (2 * (V_z[(i.val + 1) % Vt2.length]'hmb).2.2)) =
          V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
        have hbV : V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            fle_q81920ToR3 (V_z[(i.val + 1) % Vt2.length]'hmb) := by
          rw [hV_idx _ _ (by rw [← hLenV_eq]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
          congr 1
          apply hGetEq
          exact hModNext i.val _ _ (hLenV_eq.trans hLenVt2_eq.symm)
        rw [hbV]
        dsimp [qBigToR3, fle_q81920ToR3]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      simp only [List.map_cons, List.map_nil, ha_eq, hb_eq]
      have hSetPair : {y : R3 | y ∈ ([V[i.val]'i.isLt,
          V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))] : List R3)} =
          ({V[i.val]'i.isLt,
            V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Set R3) := by
        ext y
        simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hSetPair, convexHull_pair]
    rw [← hSegEq]
    exact hDisj

  
  
  
  let ε : ℝ := 1 / 65536
  have hSmoothAbsCore :
      (∀ w : ℝ, smoothAbs ε (-w) = smoothAbs ε w) ∧
      (∀ w : ℝ, ε ≤ |w| → smoothAbs ε w = |w|) ∧
      (∀ w : ℝ, |w| ≤ ε → |w| ≤ smoothAbs ε w ∧ smoothAbs ε w ≤ ε) ∧
      (∀ (C : Set R3), Convex ℝ C → ∀ {a₀ a₁ a₂ : R3}, a₀ ∈ C → a₁ ∈ C → a₂ ∈ C →
        ∀ {w₀ w₁ w₂ : ℝ}, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
          w₀ • a₀ + w₁ • a₁ + w₂ • a₂ ∈ C) := by
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hψ_eq : ∀ σ : ℝ, ψ σ = Real.smoothTransition ((1 + σ) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
      intro σ
      dsimp [ψ, symmStep]
      have h1 : (σ + 1) / 2 = (1 + σ) / 2 := by ring
      have h2 : 1 - (1 + σ) / 2 = (1 - σ) / 2 := by ring
      rw [h1, h2]
      ring
    have hψ_cont : Continuous ψ := by
      have hEq : ψ = fun σ => Real.smoothTransition ((1 + σ) / 2) - Real.smoothTransition ((1 - σ) / 2) :=
        funext hψ_eq
      rw [hEq]
      exact (Real.smoothTransition.continuous.comp ((continuous_const.add continuous_id).div_const 2)).sub
        (Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const 2))
    have hψ_int : ∀ a b : ℝ, IntervalIntegrable ψ MeasureTheory.volume a b :=
      fun a b => hψ_cont.intervalIntegrable a b
    have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
      intro σ
      rw [hψ_eq (-σ), hψ_eq σ]
      have h1 : (1 + -σ) / 2 = (1 - σ) / 2 := by ring
      have h2 : (1 - -σ) / 2 = (1 + σ) / 2 := by ring
      rw [h1, h2]
      ring
    have hψ_ge_neg1 : ∀ σ : ℝ, -1 ≤ ψ σ := by
      intro σ
      rw [hψ_eq σ]
      linarith [Real.smoothTransition.nonneg ((1 + σ) / 2), Real.smoothTransition.le_one ((1 - σ) / 2)]
    have hψ_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ψ σ := by
      intro σ hσ
      rw [hψ_eq σ]
      have hm : Real.smoothTransition ((1 - σ) / 2) ≤ Real.smoothTransition ((1 + σ) / 2) :=
        Real.smoothTransition.monotone (by linarith)
      linarith
    have hψ_one : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
      intro σ hσ
      rw [hψ_eq σ, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hInt_zero : ∫ σ in (-1 : ℝ)..1, ψ σ = 0 := by
      have h1 : (∫ σ in (-1 : ℝ)..1, ψ (-σ)) = (∫ σ in (-1 : ℝ)..1, ψ σ) := by
        have h := intervalIntegral.integral_comp_neg ψ (a := (-1 : ℝ)) (b := 1)
        have hneg1 : -(-1 : ℝ) = 1 := by norm_num
        rw [hneg1] at h
        exact h
      have h2 : (∫ σ in (-1 : ℝ)..1, ψ (-σ)) = -(∫ σ in (-1 : ℝ)..1, ψ σ) := by
        calc (∫ σ in (-1 : ℝ)..1, ψ (-σ))
            = (∫ σ in (-1 : ℝ)..1, -ψ σ) := by congr 1; ext σ; exact hψ_odd σ
          _ = -(∫ σ in (-1 : ℝ)..1, ψ σ) := intervalIntegral.integral_neg
      linarith
    have hUnit_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
      intro w
      change 1 + (∫ σ in (-1 : ℝ)..(-w), ψ σ) = 1 + (∫ σ in (-1 : ℝ)..w, ψ σ)
      have h1 : (∫ σ in (w : ℝ)..1, ψ (-σ)) = (∫ σ in (-1 : ℝ)..(-w), ψ σ) :=
        intervalIntegral.integral_comp_neg ψ (a := w) (b := 1)
      have h2 : (∫ σ in (w : ℝ)..1, ψ (-σ)) = -(∫ σ in (w : ℝ)..1, ψ σ) := by
        calc (∫ σ in (w : ℝ)..1, ψ (-σ))
            = (∫ σ in (w : ℝ)..1, -ψ σ) := by congr 1; ext σ; exact hψ_odd σ
          _ = -(∫ σ in (w : ℝ)..1, ψ σ) := intervalIntegral.integral_neg
      have h3 : (∫ σ in (-1 : ℝ)..w, ψ σ) + (∫ σ in (w : ℝ)..1, ψ σ) = (∫ σ in (-1 : ℝ)..1, ψ σ) :=
        intervalIntegral.integral_add_adjacent_intervals (hψ_int (-1) w) (hψ_int w 1)
      linarith
    have hUnit_ge1 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      change 1 + (∫ σ in (-1 : ℝ)..w, ψ σ) = w
      have hsplit : (∫ σ in (-1 : ℝ)..1, ψ σ) + (∫ σ in (1 : ℝ)..w, ψ σ) = (∫ σ in (-1 : ℝ)..w, ψ σ) :=
        intervalIntegral.integral_add_adjacent_intervals (hψ_int (-1) 1) (hψ_int 1 w)
      have htail : (∫ σ in (1 : ℝ)..w, ψ σ) = (∫ _ in (1 : ℝ)..w, (1 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hψ_one σ hσ.1
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at htail
      linarith
    have hUnit_le1 : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → v ≤ smoothAbsUnit v ∧ smoothAbsUnit v ≤ 1 := by
      intro v hv0 hv1
      constructor
      · rw [← hUnit_even v]
        change v ≤ 1 + (∫ σ in (-1 : ℝ)..(-v), ψ σ)
        have hlo : (∫ _ in (-1 : ℝ)..(-v), (-1 : ℝ)) ≤ (∫ σ in (-1 : ℝ)..(-v), ψ σ) :=
          intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable (-1) (-v))
            (hψ_int (-1) (-v)) (fun σ _ => hψ_ge_neg1 σ)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
        linarith
      · change 1 + (∫ σ in (-1 : ℝ)..v, ψ σ) ≤ 1
        have hsplit : (∫ σ in (-1 : ℝ)..v, ψ σ) + (∫ σ in v..1, ψ σ) = (∫ σ in (-1 : ℝ)..1, ψ σ) :=
          intervalIntegral.integral_add_adjacent_intervals (hψ_int (-1) v) (hψ_int v 1)
        have hpos_int : (∫ _ in v..1, (0 : ℝ)) ≤ (∫ σ in v..1, ψ σ) :=
          intervalIntegral.integral_mono_on hv1 (continuous_const.intervalIntegrable v 1) (hψ_int v 1)
            (fun σ hσ => hψ_nonneg σ (le_trans hv0 hσ.1))
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hpos_int
        linarith
    have hε_pos : ¬ (ε ≤ 0) := by dsimp [ε]; norm_num
    have hEven : ∀ w : ℝ, smoothAbs ε (-w) = smoothAbs ε w := by
      intro w
      simp only [smoothAbs, hε_pos, ↓reduceIte, neg_div, hUnit_even]
    have hUnit_abs : ∀ w : ℝ, smoothAbsUnit (w / ε) = smoothAbsUnit (|w| / ε) := by
      intro w
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0]
      · rw [abs_of_neg hw0, neg_div, hUnit_even]
    refine ⟨hEven, ?_, ?_, ?_⟩
    · intro w hw
      simp only [smoothAbs, hε_pos, ↓reduceIte]
      rw [hUnit_abs w]
      have hv1 : 1 ≤ |w| / ε := (one_le_div (by dsimp [ε]; norm_num)).mpr hw
      rw [hUnit_ge1 _ hv1]
      dsimp [ε]; ring
    · intro w hw
      simp only [smoothAbs, hε_pos, ↓reduceIte]
      rw [hUnit_abs w]
      have hv0 : 0 ≤ |w| / ε := by dsimp [ε]; positivity
      have hv1 : |w| / ε ≤ 1 := (div_le_one (by dsimp [ε]; norm_num)).mpr hw
      obtain ⟨h1, h2⟩ := hUnit_le1 (|w| / ε) hv0 hv1
      constructor
      · dsimp [ε] at *; linarith
      · dsimp [ε] at *; linarith
    · intro C hConv a₀ a₁ a₂ ha₀ ha₁ ha₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with h12_zero | h12_pos
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact ha₀
      · let s12 := w₁ + w₂
        have hs_ne : s12 ≠ 0 := ne_of_gt h12_pos
        have hq : (w₁ / s12) • a₁ + (w₂ / s12) • a₂ ∈ C :=
          hConv ha₁ ha₂ (div_nonneg hw₁ (le_of_lt h12_pos)) (div_nonneg hw₂ (le_of_lt h12_pos))
            (by dsimp [s12]; rw [← add_div, div_self hs_ne])
        have hp : w₀ • a₀ + s12 • ((w₁ / s12) • a₁ + (w₂ / s12) • a₂) ∈ C :=
          hConv ha₀ hq hw₀ (le_of_lt h12_pos) (by dsimp [s12]; linarith)
        have heq : w₀ • a₀ + s12 • ((w₁ / s12) • a₁ + (w₂ / s12) • a₂) =
            w₀ • a₀ + w₁ • a₁ + w₂ • a₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, add_assoc]
        rw [← heq]
        exact hp
  obtain ⟨hSA_even, hSA_ge_eps, hSA_le_eps, hConv3⟩ := hSmoothAbsCore
  have hSA_half : smoothAbs ε (1 / 2) = 1 / 2 := by
    rw [hSA_ge_eps (1 / 2) (by dsimp [ε]; norm_num)]; norm_num
  have hSA_nhalf : smoothAbs ε (-1 / 2) = 1 / 2 := by
    rw [hSA_ge_eps (-1 / 2) (by dsimp [ε]; norm_num)]; norm_num
  have hSA_bds : ∀ w : ℝ, |w| ≤ 1 / 2 → |w| ≤ smoothAbs ε w ∧ smoothAbs ε w ≤ 1 / 2 := by
    intro w hw
    rcases le_or_gt |w| ε with hle | hgt
    · obtain ⟨h1, h2⟩ := hSA_le_eps w hle
      exact ⟨h1, by dsimp [ε] at h2; linarith⟩
    · rw [hSA_ge_eps w (le_of_lt hgt)]
      exact ⟨le_refl _, hw⟩

  let M_B0 : R3 := q4096ToR3 (-2470, -896, 0)
  let C_B  : R3 := q4096ToR3 (-2464, -904, 640)
  let A_B  : R3 := q4096ToR3 (-2476, -888, -640)
  let n_B0 : R3 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
  let N_C  : R3 := BraidClosure.mkR3 36864 50048 280
  let N_A  : R3 := BraidClosure.mkR3 (-36864) (-46208) (-232)

  have hBlueQ_len : frame10BlueVtQ4096.length = 28 := by decide
  have hBlueV_len : frame10BlueVtVerts.length = 28 := by
    unfold frame10BlueVtVerts
    rw [List.length_map, hBlueQ_len]

  let q28ToR3 : ℤ × ℤ × ℤ → R3 := fun p =>
    BraidClosure.mkR3 ((p.1 : ℝ) / 268435456) ((p.2.1 : ℝ) / 268435456) ((p.2.2 : ℝ) / 268435456)
  let edge28 : ℕ → List (ℤ × ℤ × ℤ) := fun k =>
    let a := frame10BlueVtQ4096.getD k (0, 0, 0)
    let b := frame10BlueVtQ4096.getD ((k + 1) % 28) (0, 0, 0)
    [(65536 * a.1, 65536 * a.2.1, 65536 * a.2.2),
     (65536 * b.1, 65536 * b.2.1, 65536 * b.2.2)]
  let tri28 : ℕ → List (ℤ × ℤ × ℤ) := fun k =>
    let vp := frame10BlueVtQ4096.getD ((k + 27) % 28) (0, 0, 0)
    let vc := frame10BlueVtQ4096.getD k (0, 0, 0)
    let vn := frame10BlueVtQ4096.getD ((k + 1) % 28) (0, 0, 0)
    [(65535 * vc.1 + vp.1, 65535 * vc.2.1 + vp.2.1, 65535 * vc.2.2 + vp.2.2),
     (65536 * vc.1, 65536 * vc.2.1, 65536 * vc.2.2),
     (65535 * vc.1 + vn.1, 65535 * vc.2.1 + vn.2.1, 65535 * vc.2.2 + vn.2.2)]
  let chkBlue28 : List (ℤ × ℤ × ℤ) → Bool := fun pts =>
    pts.all (fun p => decide (54525952 < p.2.2)) ||
    pts.all (fun p => decide (p.2.2 < -54525952)) ||
    pts.all (fun p => decide (p.1 < -196608000)) ||
    pts.all (fun p => decide
      (-41943040 ≤ p.2.2 ∧ p.2.2 ≤ 41943040 ∧
       4 * (p.1 + 161873920) + 3 * (p.2.1 + 58720256) = 0 ∧
       36864 * (p.1 + 161480704) + 50048 * (p.2.1 + 59244544) + 280 * (p.2.2 - 41943040) = 0 ∧
       (-36864) * (p.1 + 162267136) + (-46208) * (p.2.1 + 58195968) + (-232) * (p.2.2 + 41943040) = 0)) ||
    pts.all (fun p => decide
      (41877504 ≤ p.2.2 ∧
       36864 * (p.1 + 161480704) + 50048 * (p.2.1 + 59244544) + 280 * (p.2.2 - 41943040) = 0)) ||
    pts.all (fun p => decide
      (p.2.2 ≤ -41877504 ∧
       (-36864) * (p.1 + 162267136) + (-46208) * (p.2.1 + 58195968) + (-232) * (p.2.2 + 41943040) = 0))

  have hCert28 : (List.range 28).all (fun b => chkBlue28 (edge28 b) && chkBlue28 (tri28 b)) = true := by
    decide

  have hChk28_sound : ∀ (pts : List (ℤ × ℤ × ℤ)) (y : R3),
      chkBlue28 pts = true →
      y ∈ convexHull ℝ {z : R3 | z ∈ pts.map q28ToR3} →
      |y 2| ≤ 832 / 4096 →
      -3000 / 4096 ≤ y 0 →
      (|y 2| ≤ 640 / 4096 ∧ inner ℝ (y - M_B0) n_B0 = 0 ∧
        inner ℝ (y - C_B) N_C = 0 ∧ inner ℝ (y - A_B) N_A = 0) ∨
      (639 / 4096 ≤ y 2 ∧ inner ℝ (y - C_B) N_C = 0) ∨
      (y 2 ≤ -639 / 4096 ∧ inner ℝ (y - A_B) N_A = 0) := by
    intro pts y hChk hyHull hyZ hyX
    dsimp [chkBlue28] at hChk
    simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hChk
    have hAffConvEq : ∀ (P₀ N_v : R3), Convex ℝ {z : R3 | inner ℝ (z - P₀) N_v = 0} := by
      intro P₀ N_v u hu v hv a b _ _ hab
      change inner ℝ ((a • u + b • v) - P₀) N_v = 0
      have hu' : inner ℝ (u - P₀) N_v = 0 := hu
      have hv' : inner ℝ (v - P₀) N_v = 0 := hv
      have hsub : (a • u + b • v) - P₀ = a • (u - P₀) + b • (v - P₀) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, hu', hv']
      simp
    rcases hChk with ((((h1 | h2) | h3) | h4) | h5) | h6
    · have hSub : convexHull ℝ {z : R3 | z ∈ pts.map q28ToR3} ⊆ {z : R3 | (832 / 4096 : ℝ) < z 2} := by
        apply convexHull_min
        · intro z hz
          rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
          have hpR : (54525952 : ℝ) < (p.2.2 : ℝ) := by exact_mod_cast h1 p hp
          change (832 / 4096 : ℝ) < (q28ToR3 p) 2
          dsimp [q28ToR3]; rw [hMk2]; linarith
        · intro u hu v hv a b ha hb hab
          change (832 / 4096 : ℝ) < (a • u + b • v) 2
          have hu' : (832 / 4096 : ℝ) < u 2 := hu
          have hv' : (832 / 4096 : ℝ) < v 2 := hv
          have hc : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
          rw [hc]; exact hLinGt ha hb hab hu' hv'
      have hy_gt : (832 / 4096 : ℝ) < y 2 := hSub hyHull
      linarith [(abs_le.mp hyZ).2]
    · have hSub : convexHull ℝ {z : R3 | z ∈ pts.map q28ToR3} ⊆ {z : R3 | z 2 < -(832 / 4096 : ℝ)} := by
        apply convexHull_min
        · intro z hz
          rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
          have hpR : (p.2.2 : ℝ) < (-54525952 : ℝ) := by exact_mod_cast h2 p hp
          change (q28ToR3 p) 2 < -(832 / 4096 : ℝ)
          dsimp [q28ToR3]; rw [hMk2]; linarith
        · intro u hu v hv a b ha hb hab
          change (a • u + b • v) 2 < -(832 / 4096 : ℝ)
          have hu' : u 2 < -(832 / 4096 : ℝ) := hu
          have hv' : v 2 < -(832 / 4096 : ℝ) := hv
          have hc : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
          rw [hc]; exact hLinLt ha hb hab hu' hv'
      have hy_lt : y 2 < -(832 / 4096 : ℝ) := hSub hyHull
      linarith [(abs_le.mp hyZ).1]
    · have hSub : convexHull ℝ {z : R3 | z ∈ pts.map q28ToR3} ⊆ {z : R3 | z 0 < (-3000 / 4096 : ℝ)} := by
        apply convexHull_min
        · intro z hz
          rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
          have hpR : (p.1 : ℝ) < (-196608000 : ℝ) := by exact_mod_cast h3 p hp
          change (q28ToR3 p) 0 < (-3000 / 4096 : ℝ)
          dsimp [q28ToR3]; rw [hMk0]; linarith
        · intro u hu v hv a b ha hb hab
          change (a • u + b • v) 0 < (-3000 / 4096 : ℝ)
          have hu' : u 0 < (-3000 / 4096 : ℝ) := hu
          have hv' : v 0 < (-3000 / 4096 : ℝ) := hv
          have hc : (a • u + b • v) 0 = a * u 0 + b * v 0 := by simp
          rw [hc]; exact hLinLt ha hb hab hu' hv'
      have hy_lt : y 0 < (-3000 / 4096 : ℝ) := hSub hyHull
      linarith
    · left
      let S_mid : Set R3 :=
        {z : R3 | |z 2| ≤ 640 / 4096} ∩
        ({z : R3 | inner ℝ (z - M_B0) n_B0 = 0} ∩
         ({z : R3 | inner ℝ (z - C_B) N_C = 0} ∩
          {z : R3 | inner ℝ (z - A_B) N_A = 0}))
      have hConvZ : Convex ℝ {z : R3 | |z 2| ≤ 640 / 4096} := by
        intro u hu v hv a b ha hb hab
        change |(a • u + b • v) 2| ≤ 640 / 4096
        have hu_abs_z : |u 2| ≤ 640 / 4096 := hu
        have hv_abs_z : |v 2| ≤ 640 / 4096 := hv
        obtain ⟨hu1, hu2⟩ := abs_le.mp hu_abs_z
        obtain ⟨hv1, hv2⟩ := abs_le.mp hv_abs_z
        have hc : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
        rw [hc, abs_le]
        exact ⟨hLinGe ha hb hab hu1 hv1, hLinLe ha hb hab hu2 hv2⟩
      have hConvMid : Convex ℝ S_mid :=
        hConvZ.inter ((hAffConvEq M_B0 n_B0).inter ((hAffConvEq C_B N_C).inter (hAffConvEq A_B N_A)))
      have hSub : convexHull ℝ {z : R3 | z ∈ pts.map q28ToR3} ⊆ S_mid := by
        apply convexHull_min _ hConvMid
        intro z hz
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        obtain ⟨hz1, hz2, heqB, heqC, heqA⟩ := h4 p hp
        have hz1R : (-41943040 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hz1
        have hz2R : (p.2.2 : ℝ) ≤ (41943040 : ℝ) := by exact_mod_cast hz2
        have heqBR : 4 * ((p.1 : ℝ) + 161873920) + 3 * ((p.2.1 : ℝ) + 58720256) = 0 := by exact_mod_cast heqB
        have heqCR : 36864 * ((p.1 : ℝ) + 161480704) + 50048 * ((p.2.1 : ℝ) + 59244544) +
            280 * ((p.2.2 : ℝ) - 41943040) = 0 := by exact_mod_cast heqC
        have heqAR : (-36864 : ℝ) * ((p.1 : ℝ) + 162267136) + (-46208) * ((p.2.1 : ℝ) + 58195968) +
            (-232) * ((p.2.2 : ℝ) + 41943040) = 0 := by exact_mod_cast heqA
        refine ⟨?_, ?_, ?_, ?_⟩
        · change |(q28ToR3 p) 2| ≤ 640 / 4096
          dsimp [q28ToR3]; rw [hMk2, abs_le]; exact ⟨by linarith, by linarith⟩
        · change inner ℝ (q28ToR3 p - M_B0) n_B0 = 0
          rw [hInnerR3]; dsimp [q28ToR3, M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; linarith
        · change inner ℝ (q28ToR3 p - C_B) N_C = 0
          rw [hInnerR3]; dsimp [q28ToR3, C_B, q4096ToR3, N_C]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; linarith
        · change inner ℝ (q28ToR3 p - A_B) N_A = 0
          rw [hInnerR3]; dsimp [q28ToR3, A_B, q4096ToR3, N_A]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; linarith
      obtain ⟨hm1, hm2, hm3, hm4⟩ := hSub hyHull
      exact ⟨hm1, hm2, hm3, hm4⟩
    · right; left
      let S_top : Set R3 := {z : R3 | 639 / 4096 ≤ z 2} ∩ {z : R3 | inner ℝ (z - C_B) N_C = 0}
      have hConvTop : Convex ℝ S_top := by
        refine Convex.inter ?_ (hAffConvEq C_B N_C)
        intro u hu v hv a b ha hb hab
        change 639 / 4096 ≤ (a • u + b • v) 2
        have hu' : 639 / 4096 ≤ u 2 := hu
        have hv' : 639 / 4096 ≤ v 2 := hv
        have hc : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
        rw [hc]; exact hLinGe ha hb hab hu' hv'
      have hSub : convexHull ℝ {z : R3 | z ∈ pts.map q28ToR3} ⊆ S_top := by
        apply convexHull_min _ hConvTop
        intro z hz
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        obtain ⟨hz1, heqC⟩ := h5 p hp
        have hz1R : (41877504 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hz1
        have heqCR : 36864 * ((p.1 : ℝ) + 161480704) + 50048 * ((p.2.1 : ℝ) + 59244544) +
            280 * ((p.2.2 : ℝ) - 41943040) = 0 := by exact_mod_cast heqC
        refine ⟨?_, ?_⟩
        · change 639 / 4096 ≤ (q28ToR3 p) 2
          dsimp [q28ToR3]; rw [hMk2]; linarith
        · change inner ℝ (q28ToR3 p - C_B) N_C = 0
          rw [hInnerR3]; dsimp [q28ToR3, C_B, q4096ToR3, N_C]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; linarith
      exact hSub hyHull
    · right; right
      let S_bot : Set R3 := {z : R3 | z 2 ≤ -639 / 4096} ∩ {z : R3 | inner ℝ (z - A_B) N_A = 0}
      have hConvBot : Convex ℝ S_bot := by
        refine Convex.inter ?_ (hAffConvEq A_B N_A)
        intro u hu v hv a b ha hb hab
        change (a • u + b • v) 2 ≤ -639 / 4096
        have hu' : u 2 ≤ -639 / 4096 := hu
        have hv' : v 2 ≤ -639 / 4096 := hv
        have hc : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
        rw [hc]; exact hLinLe ha hb hab hu' hv'
      have hSub : convexHull ℝ {z : R3 | z ∈ pts.map q28ToR3} ⊆ S_bot := by
        apply convexHull_min _ hConvBot
        intro z hz
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        obtain ⟨hz1, heqA⟩ := h6 p hp
        have hz1R : (p.2.2 : ℝ) ≤ (-41877504 : ℝ) := by exact_mod_cast hz1
        have heqAR : (-36864 : ℝ) * ((p.1 : ℝ) + 162267136) + (-46208) * ((p.2.1 : ℝ) + 58195968) +
            (-232) * ((p.2.2 : ℝ) + 41943040) = 0 := by exact_mod_cast heqA
        refine ⟨?_, ?_⟩
        · change (q28ToR3 p) 2 ≤ -639 / 4096
          dsimp [q28ToR3]; rw [hMk2]; linarith
        · change inner ℝ (q28ToR3 p - A_B) N_A = 0
          rw [hInnerR3]; dsimp [q28ToR3, A_B, q4096ToR3, N_A]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; linarith
      exact hSub hyHull

  have hSlabB : ∀ y ∈ B_set,
      |y 2| ≤ 832 / 4096 →
      -3000 / 4096 ≤ y 0 →
      (|y 2| ≤ 640 / 4096 ∧ inner ℝ (y - M_B0) n_B0 = 0 ∧
        inner ℝ (y - C_B) N_C = 0 ∧ inner ℝ (y - A_B) N_A = 0) ∨
      (639 / 4096 ≤ y 2 ∧ inner ℝ (y - C_B) N_C = 0) ∨
      (y 2 ≤ -639 / 4096 ∧ inner ℝ (y - A_B) N_A = 0) := by
    rintro y ⟨t, rfl⟩ hyZ hyX
    have hBlueGetD : ∀ (m : ℕ) (hm : m < 28),
        frame10BlueVtQ4096.getD m (0, 0, 0) = frame10BlueVtQ4096[m]'(by rw [hBlueQ_len]; exact hm) := by
      intro m hm
      have hmQ : m < frame10BlueVtQ4096.length := by rw [hBlueQ_len]; exact hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmQ]
      rfl
    have hBlueVertEq : ∀ (m : ℕ) (hmV : m < frame10BlueVtVerts.length) (hmQ : m < frame10BlueVtQ4096.length),
        frame10BlueVtVerts[m]'hmV = q4096ToR3 (frame10BlueVtQ4096[m]'hmQ) := by
      intro m _ _
      simp [frame10BlueVtVerts]
    have hEdgeHullEq : ∀ (m : ℕ) (hm : m < 28),
        convexHull ℝ {z : R3 | z ∈ (edge28 m).map q28ToR3} =
          segment ℝ (frame10BlueVtVerts[m]'(by rw [hBlueV_len]; exact hm))
            (frame10BlueVtVerts[(m + 1) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega))) := by
      intro m hm
      dsimp [edge28]
      rw [hBlueGetD m hm, hBlueGetD ((m + 1) % 28) (Nat.mod_lt _ (by omega))]
      have ha_eq : q28ToR3 (65536 * (frame10BlueVtQ4096[m]'(by rw [hBlueQ_len]; exact hm)).1,
          65536 * (frame10BlueVtQ4096[m]'(by rw [hBlueQ_len]; exact hm)).2.1,
          65536 * (frame10BlueVtQ4096[m]'(by rw [hBlueQ_len]; exact hm)).2.2) =
          frame10BlueVtVerts[m]'(by rw [hBlueV_len]; exact hm) := by
        rw [hBlueVertEq m _ (by rw [hBlueQ_len]; exact hm)]
        dsimp [q28ToR3, q4096ToR3]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hb_eq : q28ToR3 (65536 * (frame10BlueVtQ4096[(m + 1) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).1,
          65536 * (frame10BlueVtQ4096[(m + 1) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).2.1,
          65536 * (frame10BlueVtQ4096[(m + 1) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).2.2) =
          frame10BlueVtVerts[(m + 1) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega)) := by
        rw [hBlueVertEq ((m + 1) % 28) _ (by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))]
        dsimp [q28ToR3, q4096ToR3]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      simp only [List.map_cons, List.map_nil, ha_eq, hb_eq]
      have hSetPair : {z : R3 | z ∈ ([frame10BlueVtVerts[m]'(by rw [hBlueV_len]; exact hm),
          frame10BlueVtVerts[(m + 1) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega))] : List R3)} =
          ({frame10BlueVtVerts[m]'(by rw [hBlueV_len]; exact hm),
            frame10BlueVtVerts[(m + 1) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega))} : Set R3) := by
        ext z; simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hSetPair, convexHull_pair]
    have hW0 : frame10BlueVtVerts.length ≠ 0 := by rw [hBlueV_len]; omega
    let s_b : ℝ := (frame10BlueVtVerts.length : ℝ) * t / (2 * Real.pi)
    let k_b : ℤ := Int.floor (s_b + 1 / 2)
    let u_b : ℝ := s_b - (k_b : ℝ)
    let b : ℕ := (k_b % (frame10BlueVtVerts.length : ℤ)).toNat
    have hu_b_lo : -(1 / 2 : ℝ) ≤ u_b := by dsimp [u_b, k_b]; linarith [Int.floor_le (s_b + 1 / 2)]
    have hu_b_hi : u_b < 1 / 2 := by dsimp [u_b, k_b]; linarith [Int.lt_floor_add_one (s_b + 1 / 2)]
    have hb_lt28 : b < 28 := by
      dsimp [b]
      have hmod0 : 0 ≤ k_b % (frame10BlueVtVerts.length : ℤ) := Int.emod_nonneg k_b (by rw [hBlueV_len]; omega)
      have hmod28 : k_b % (frame10BlueVtVerts.length : ℤ) < 28 := by
        have hpos : (0 : ℤ) < (frame10BlueVtVerts.length : ℤ) := by rw [hBlueV_len]; omega
        have hlt := Int.emod_lt_of_pos k_b hpos
        rw [hBlueV_len] at hlt
        exact hlt
      omega
    let vp : R3 := frame10BlueVtVerts[(b + 27) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega))
    let vc : R3 := frame10BlueVtVerts[b]'(by rw [hBlueV_len]; exact hb_lt28)
    let vn : R3 := frame10BlueVtVerts[(b + 1) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega))
    have hSCR_B : smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) t =
        vc + (u_b / 2) • ((vc - vp) + (vn - vc)) + (smoothAbs ε u_b / 2) • ((vn - vc) - (vc - vp)) := by
      change smoothCornerRound frame10BlueVtVerts ε t = _
      unfold smoothCornerRound
      rw [dif_neg hW0]
      dsimp only
      have hPrev : frame10BlueVtVerts[(b + frame10BlueVtVerts.length - 1) % frame10BlueVtVerts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) = vp := by
        apply hGetEq; rw [hBlueV_len]; omega
      have hCurr : frame10BlueVtVerts[b % frame10BlueVtVerts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) = vc := by
        apply hGetEq; rw [hBlueV_len, Nat.mod_eq_of_lt hb_lt28]
      have hNext : frame10BlueVtVerts[(b + 1) % frame10BlueVtVerts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW0)) = vn := by
        apply hGetEq; rw [hBlueV_len]
      rw [hPrev, hCurr, hNext]
    rcases le_or_gt |u_b| ε with hub_le | hub_gt
    · 
      obtain ⟨hσ_lo, hσ_hi⟩ := hSA_le_eps u_b hub_le
      have hub_σ : -smoothAbs ε u_b ≤ u_b ∧ u_b ≤ smoothAbs ε u_b := abs_le.mp hσ_lo
      let gp : R3 := (1 - ε) • vc + ε • vp
      let gn : R3 := (1 - ε) • vc + ε • vn
      have hTriMap : (tri28 b).map q28ToR3 = [gp, vc, gn] := by
        dsimp [tri28]
        rw [hBlueGetD ((b + 27) % 28) (Nat.mod_lt _ (by omega)),
            hBlueGetD b hb_lt28,
            hBlueGetD ((b + 1) % 28) (Nat.mod_lt _ (by omega))]
        have hp_eq : q28ToR3
            (65535 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).1 +
              (frame10BlueVtQ4096[(b + 27) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).1,
             65535 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).2.1 +
              (frame10BlueVtQ4096[(b + 27) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).2.1,
             65535 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).2.2 +
              (frame10BlueVtQ4096[(b + 27) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).2.2) = gp := by
          dsimp [gp, vc, vp, ε]
          rw [hBlueVertEq b _ (by rw [hBlueQ_len]; exact hb_lt28),
              hBlueVertEq ((b + 27) % 28) _ (by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))]
          dsimp [q28ToR3, q4096ToR3]; rw [hMkR3_lin]
          exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
        have hc_eq : q28ToR3
            (65536 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).1,
             65536 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).2.1,
             65536 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).2.2) = vc := by
          dsimp [vc]
          rw [hBlueVertEq b _ (by rw [hBlueQ_len]; exact hb_lt28)]
          dsimp [q28ToR3, q4096ToR3]
          exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
        have hn_eq : q28ToR3
            (65535 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).1 +
              (frame10BlueVtQ4096[(b + 1) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).1,
             65535 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).2.1 +
              (frame10BlueVtQ4096[(b + 1) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).2.1,
             65535 * (frame10BlueVtQ4096[b]'(by rw [hBlueQ_len]; exact hb_lt28)).2.2 +
              (frame10BlueVtQ4096[(b + 1) % 28]'(by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))).2.2) = gn := by
          dsimp [gn, vc, vn, ε]
          rw [hBlueVertEq b _ (by rw [hBlueQ_len]; exact hb_lt28),
              hBlueVertEq ((b + 1) % 28) _ (by rw [hBlueQ_len]; exact Nat.mod_lt _ (by omega))]
          dsimp [q28ToR3, q4096ToR3]; rw [hMkR3_lin]
          exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
        simp only [List.map_cons, List.map_nil, hp_eq, hc_eq, hn_eq]
      let S_tri : Set R3 := {z : R3 | z ∈ (tri28 b).map q28ToR3}
      have hgp_mem : gp ∈ convexHull ℝ S_tri :=
        subset_convexHull ℝ S_tri (by dsimp [S_tri]; rw [hTriMap]; simp)
      have hvc_mem : vc ∈ convexHull ℝ S_tri :=
        subset_convexHull ℝ S_tri (by dsimp [S_tri]; rw [hTriMap]; simp)
      have hgn_mem : gn ∈ convexHull ℝ S_tri :=
        subset_convexHull ℝ S_tri (by dsimp [S_tri]; rw [hTriMap]; simp)
      let σ_b : ℝ := smoothAbs ε u_b
      let w₀ : ℝ := (σ_b - u_b) / (2 * ε)
      let w₁ : ℝ := 1 - σ_b / ε
      let w₂ : ℝ := (σ_b + u_b) / (2 * ε)
      have hw₀ : 0 ≤ w₀ := by dsimp [w₀, σ_b, ε] at *; exact div_nonneg (by linarith) (by norm_num)
      have hw₁ : 0 ≤ w₁ := by dsimp [w₁, σ_b, ε] at *; linarith
      have hw₂ : 0 ≤ w₂ := by dsimp [w₂, σ_b, ε] at *; exact div_nonneg (by linarith) (by norm_num)
      have hw_sum : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁, w₂, ε]; ring
      have hy_eq_comb : smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) t =
          w₀ • gp + w₁ • vc + w₂ • gn := by
        rw [hSCR_B]
        change vc + (u_b / 2) • ((vc - vp) + (vn - vc)) + (σ_b / 2) • ((vn - vc) - (vc - vp)) = _
        dsimp [w₀, w₁, w₂, gp, gn, ε]
        module
      have hyHull : smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) t ∈ convexHull ℝ S_tri := by
        rw [hy_eq_comb]
        exact hConv3 (convexHull ℝ S_tri) (convex_convexHull ℝ S_tri) hgp_mem hvc_mem hgn_mem hw₀ hw₁ hw₂ hw_sum
      have hCertB : chkBlue28 (tri28 b) = true := by
        have h := List.all_eq_true.mp hCert28 b (List.mem_range.mpr hb_lt28)
        exact (Bool.and_eq_true _ _).mp h |>.2
      exact hChk28_sound (tri28 b) _ hCertB hyHull hyZ hyX
    · 
      have hSA_val : smoothAbs ε u_b = |u_b| := hSA_ge_eps u_b (le_of_lt hub_gt)
      rcases le_or_gt 0 u_b with hub0 | hub_neg
      · have hy_seg : smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) t ∈ segment ℝ vc vn := by
          rw [hSCR_B, hSA_val, abs_of_nonneg hub0]
          exact ⟨1 - u_b, u_b, by linarith, hub0, by ring, by module⟩
        rw [← hEdgeHullEq b hb_lt28] at hy_seg
        have hCertB : chkBlue28 (edge28 b) = true := by
          have h := List.all_eq_true.mp hCert28 b (List.mem_range.mpr hb_lt28)
          exact (Bool.and_eq_true _ _).mp h |>.1
        exact hChk28_sound (edge28 b) _ hCertB hy_seg hyZ hyX
      · let bp : ℕ := (b + 27) % 28
        have hbp_lt : bp < 28 := Nat.mod_lt _ (by omega)
        have hbp1 : (bp + 1) % 28 = b := by
          dsimp [bp]; omega
        have hy_seg : smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) t ∈
            segment ℝ vp (frame10BlueVtVerts[(bp + 1) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega))) := by
          have hvc_bp : frame10BlueVtVerts[(bp + 1) % 28]'(by rw [hBlueV_len]; exact Nat.mod_lt _ (by omega)) = vc := by
            apply hGetEq; exact hbp1
          rw [hvc_bp, hSCR_B, hSA_val, abs_of_neg hub_neg]
          exact ⟨-u_b, 1 + u_b, by linarith, by linarith, by ring, by module⟩
        rw [← hEdgeHullEq bp hbp_lt] at hy_seg
        have hCertBp : chkBlue28 (edge28 bp) = true := by
          have h := List.all_eq_true.mp hCert28 bp (List.mem_range.mpr hbp_lt)
          exact (Bool.and_eq_true _ _).mp h |>.1
        exact hChk28_sound (edge28 bp) _ hCertBp hy_seg hyZ hyX

  
  
  

  have hC8 : ∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
      Disjoint
        (Set.range (smoothCornerRound (L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂) (1 / 65536 : ℝ)))
        B_set := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    rw [Set.disjoint_left]
    rintro x ⟨t, rfl⟩ hxB
    
    let posBlkOf : ℝ → List R3 := fun w =>
      [BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
       BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
       (miterOffsetVerts w).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)] ++
      ((miterOffsetVerts w).drop 2).take 25 ++
      [(miterOffsetVerts w).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320),
       BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
       BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)]
    have hLen25 : ∀ w : ℝ, (((miterOffsetVerts w).drop 2).take 25).length = 25 := by
      intro w
      rw [List.length_take, List.length_drop, hLenMiter w]
      rfl
    have hPosBlkLen : ∀ w : ℝ, (posBlkOf w).length = 31 := by
      intro w
      dsimp [posBlkOf]
      simp [hLen25 w]
    have hBlkEqIf : ∀ w : ℝ, splicedMiterBlockAt w gx gy ε_s =
        if 0 ≤ ε_s then posBlkOf w else (posBlkOf w).reverse := fun _ => rfl
    have hBlkLen : ∀ w : ℝ, (splicedMiterBlockAt w gx gy ε_s).length = 31 := by
      intro w
      rw [hBlkEqIf w]
      split_ifs <;> simp [hPosBlkLen w]
    let V_u : List R3 := L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂
    let V_af : List R3 := L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂
    have hAfDisj : Disjoint (Set.range (smoothCornerRound V_af ε)) B_set := by
      dsimp [V_af, ε, B_set]
      rw [← hC2]
      exact hAfterDisjB
    have hMiterDisj : Disjoint (Set.range (smoothCornerRound (miterOffsetVerts u) ε)) B_set := by
      have hd := (hMiter.2.2.2.1 u hu).2.2.mono_right Set.subset_union_right
      rw [hBvt] at hd
      exact hd
    let pos : ℕ := L₁.length
    let n : ℕ := V_u.length
    have hn_eq : n = pos + 31 + L₂.length := by
      dsimp [n, V_u, pos]
      simp [hBlkLen u]
      omega
    have hVaf_len : V_af.length = n := by
      dsimp [V_af]
      rw [hn_eq]
      dsimp [pos, splicedMiterBlock]
      simp [hBlkLen (5 / 16384 : ℝ)]
      omega
    have hn_ne0 : V_u.length ≠ 0 := by change n ≠ 0; omega
    have hVaf_ne0 : V_af.length ≠ 0 := by rw [hVaf_len]; exact hn_ne0
    let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let u_par : ℝ := s - (k : ℝ)
    let idx : ℕ := (k % (n : ℤ)).toNat
    have hu_lo : -(1 / 2 : ℝ) ≤ u_par := by
      dsimp [u_par, k]
      linarith [Int.floor_le (s + 1 / 2)]
    have hu_hi : u_par < 1 / 2 := by
      dsimp [u_par, k]
      linarith [Int.lt_floor_add_one (s + 1 / 2)]
    have hu_abs : |u_par| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, le_of_lt hu_hi⟩
    have hn_posZ : (0 : ℤ) < (n : ℤ) := by omega
    have hmod_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_posZ
    have hidx_lt : idx < n := by
      dsimp [idx]
      omega
    have hSCR_Vu : smoothCornerRound V_u ε t =
        let vp := V_u[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega))
        let vc := V_u[idx % n]'(Nat.mod_lt _ (by omega))
        let vn := V_u[(idx + 1) % n]'(Nat.mod_lt _ (by omega))
        vc + (u_par / 2) • ((vc - vp) + (vn - vc)) + (smoothAbs ε u_par / 2) • ((vn - vc) - (vc - vp)) := by
      change smoothCornerRound V_u ε t = _
      unfold smoothCornerRound
      rw [dif_neg hn_ne0]
    
    have hPosBlkMid : ∀ (w : ℝ) (r : ℕ) (hr3 : 3 ≤ r) (hr27 : r ≤ 27),
        (posBlkOf w)[r]'(by rw [hPosBlkLen w]; omega) =
          (miterOffsetVerts w)[r - 1]'(by rw [hLenMiter w]; omega) := by
      intro w r hr3 hr27
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 3 := ⟨r - 3, by omega⟩
      change (((miterOffsetVerts w).drop 2).take 25 ++
        [(miterOffsetVerts w).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320),
         BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
         BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)])[j]'_ = _
      rw [List.getElem_append_left (by rw [hLen25 w]; omega), List.getElem_take, List.getElem_drop]
      apply hGetEq
      omega
    
    have hPosBlkOuter : ∀ (w₁ w₂ : ℝ) (r : ℕ) (hr : r < 31),
        (r = 0 ∨ r = 1 ∨ r = 29 ∨ r = 30) →
        (posBlkOf w₁)[r]'(by rw [hPosBlkLen w₁]; exact hr) =
          (posBlkOf w₂)[r]'(by rw [hPosBlkLen w₂]; exact hr) := by
      intro w₁ w₂ r hr hcase
      have h28 : ∀ w : ℝ, ([BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
          BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
          (miterOffsetVerts w).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)] ++
          ((miterOffsetVerts w).drop 2).take 25).length = 28 := fun w => by simp [hLen25 w]
      rcases hcase with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · dsimp only [posBlkOf]
        rw [List.getElem_append_right (by rw [h28 w₁]; omega),
            List.getElem_append_right (by rw [h28 w₂]; omega)]
        simp only [h28]
        rfl
      · dsimp only [posBlkOf]
        rw [List.getElem_append_right (by rw [h28 w₁]; omega),
            List.getElem_append_right (by rw [h28 w₂]; omega)]
        simp only [h28]
        rfl
    have hVu_eq_Vaf_outside : ∀ (r : ℕ) (hr : r < n),
        ¬ (pos + 2 ≤ r ∧ r ≤ pos + 28) →
        V_u[r]'hr = V_af[r]'(by rw [hVaf_len]; exact hr) := by
      intro r hr hout
      by_cases hlt : r < pos
      · change (L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂)[r]'_ =
          (L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂)[r]'_
        rw [List.getElem_append_left (by simp [pos, hBlkLen u]; omega),
            List.getElem_append_left hlt,
            List.getElem_append_left (by simp [pos, splicedMiterBlock, hBlkLen]; omega),
            List.getElem_append_left hlt]
      · by_cases hge : pos + 31 ≤ r
        · change (L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂)[r]'_ =
            (L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂)[r]'_
          have hL1u : (L₁ ++ splicedMiterBlockAt u gx gy ε_s).length = pos + 31 := by
            simp [pos, hBlkLen u]
          have hL1a : (L₁ ++ splicedMiterBlock gx gy ε_s).length = pos + 31 := by
            simp [pos, splicedMiterBlock, hBlkLen]
          rw [List.getElem_append_right (by rw [hL1u]; exact hge),
              List.getElem_append_right (by rw [hL1a]; exact hge)]
          apply hGetEq
          rw [hL1u, hL1a]
        · let m : ℕ := r - pos
          have hm31 : m < 31 := by omega
          have hm_cases : m = 0 ∨ m = 1 ∨ m = 29 ∨ m = 30 := by omega
          have h1 : V_u[r]'hr = (splicedMiterBlockAt u gx gy ε_s)[m]'(by rw [hBlkLen u]; exact hm31) := by
            change (L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂)[r]'_ = _
            rw [List.getElem_append_left (by simp [pos, hBlkLen u]; omega),
                List.getElem_append_right (by omega)]
          have h2 : V_af[r]'(by rw [hVaf_len]; exact hr) =
              (splicedMiterBlockAt (5 / 16384 : ℝ) gx gy ε_s)[m]'(by rw [hBlkLen]; exact hm31) := by
            change (L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂)[r]'_ = _
            rw [List.getElem_append_left (by simp [pos, splicedMiterBlock, hBlkLen]; omega),
                List.getElem_append_right (by omega)]
            rfl
          rw [h1, h2]
          simp only [hBlkEqIf]
          split_ifs
          · exact hPosBlkOuter u (5 / 16384 : ℝ) m hm31 hm_cases
          · rw [List.getElem_reverse, List.getElem_reverse]
            simp only [hPosBlkLen]
            exact hPosBlkOuter u (5 / 16384 : ℝ) (31 - 1 - m) (by omega) (by omega)
    
    have hRegimes : (idx ≤ pos ∨ pos + 30 ≤ idx) ∨
        (pos + 4 ≤ idx ∧ idx ≤ pos + 26) ∨
        (idx = pos + 1 ∨ idx = pos + 2 ∨ idx = pos + 3 ∨
         idx = pos + 27 ∨ idx = pos + 28 ∨ idx = pos + 29) := by omega
    rcases hRegimes with hRegA | hRegB | hRegC
    · 
      have hp_out : ¬ (pos + 2 ≤ (idx + n - 1) % n ∧ (idx + n - 1) % n ≤ pos + 28) := by
        rcases Nat.eq_zero_or_pos idx with h0 | hpos_i
        · have hm : (idx + n - 1) % n = n - 1 := by
            rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; omega
        · have hm : (idx + n - 1) % n = idx - 1 := by
            have hadd : idx + n - 1 = (idx - 1) + n := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; omega
      have hc_out : ¬ (pos + 2 ≤ idx % n ∧ idx % n ≤ pos + 28) := by
        rw [Nat.mod_eq_of_lt hidx_lt]; omega
      have hn_out : ¬ (pos + 2 ≤ (idx + 1) % n ∧ (idx + 1) % n ≤ pos + 28) := by
        by_cases hlast : idx + 1 = n
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hEqAf : smoothCornerRound V_u ε t = smoothCornerRound V_af ε t := by
        unfold smoothCornerRound
        rw [dif_neg hn_ne0, dif_neg hVaf_ne0]
        dsimp only
        have hPrev : V_u[(idx + n - 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne0)) =
            V_af[(((Int.floor (((V_af.length : ℝ) * t / (2 * Real.pi)) + 1 / 2)) % (V_af.length : ℤ)).toNat + V_af.length - 1) % V_af.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVaf_ne0)) := by
          rw [hVu_eq_Vaf_outside _ _ hp_out]
          apply hGetEq
          simp only [hVaf_len]
          rfl
        have hCurr : V_u[idx % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne0)) =
            V_af[((Int.floor (((V_af.length : ℝ) * t / (2 * Real.pi)) + 1 / 2)) % (V_af.length : ℤ)).toNat % V_af.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVaf_ne0)) := by
          rw [hVu_eq_Vaf_outside _ _ hc_out]
          apply hGetEq
          simp only [hVaf_len]
          rfl
        have hNext : V_u[(idx + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne0)) =
            V_af[(((Int.floor (((V_af.length : ℝ) * t / (2 * Real.pi)) + 1 / 2)) % (V_af.length : ℤ)).toNat + 1) % V_af.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hVaf_ne0)) := by
          rw [hVu_eq_Vaf_outside _ _ hn_out]
          apply hGetEq
          simp only [hVaf_len]
          rfl
        change V_u[idx % n]'_ + _ + _ = _
        rw [hPrev, hCurr, hNext]
        simp only [hVaf_len]
        rfl
      change smoothCornerRound V_u ε t ∈ B_set at hxB
      rw [hEqAf] at hxB
      exact Set.disjoint_left.mp hAfDisj ⟨t, rfl⟩ hxB
    · 
      let m : ℕ := idx - pos
      have hm4 : 4 ≤ m := by omega
      have hm26 : m ≤ 26 := by omega
      have hVuBlk : ∀ (r : ℕ) (hr : r < 31),
          V_u[pos + r]'(by omega) = (splicedMiterBlockAt u gx gy ε_s)[r]'(by rw [hBlkLen u]; exact hr) := by
        intro r hr
        change (L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂)[pos + r]'_ = _
        rw [List.getElem_append_left (by simp [pos, hBlkLen u]; omega),
            List.getElem_append_right (by omega)]
        apply hGetEq
        omega
      have hip_eq : V_u[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega)) =
          (splicedMiterBlockAt u gx gy ε_s)[m - 1]'(by rw [hBlkLen u]; omega) := by
        rw [← hVuBlk (m - 1) (by omega)]
        apply hGetEq
        have hadd : idx + n - 1 = (pos + (m - 1)) + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hic_eq : V_u[idx % n]'(Nat.mod_lt _ (by omega)) =
          (splicedMiterBlockAt u gx gy ε_s)[m]'(by rw [hBlkLen u]; omega) := by
        rw [← hVuBlk m (by omega)]
        apply hGetEq
        rw [Nat.mod_eq_of_lt hidx_lt]; omega
      have hin_eq : V_u[(idx + 1) % n]'(Nat.mod_lt _ (by omega)) =
          (splicedMiterBlockAt u gx gy ε_s)[m + 1]'(by rw [hBlkLen u]; omega) := by
        rw [← hVuBlk (m + 1) (by omega)]
        apply hGetEq
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      let B_u := miterOffsetVerts u
      have hBu_ne0 : B_u.length ≠ 0 := by rw [hLenMiter u]; omega
      have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt Real.two_pi_pos
      rcases hSgn with rfl | rfl
      · 
        have hε_pos_s : (0 : ℝ) ≤ ε_s := by dsimp [ε_s]; norm_num
        let j : ℕ := m - 1
        have hj3 : 3 ≤ j := by omega
        have hj25 : j ≤ 25 := by omega
        have hvpB : V_u[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega)) =
            B_u[j - 1]'(by rw [hLenMiter u]; omega) := by
          rw [hip_eq]
          simp only [hBlkEqIf, hε_pos_s, ↓reduceIte]
          exact hPosBlkMid u (m - 1) (by omega) (by omega)
        have hvcB : V_u[idx % n]'(Nat.mod_lt _ (by omega)) =
            B_u[j]'(by rw [hLenMiter u]; omega) := by
          rw [hic_eq]
          simp only [hBlkEqIf, hε_pos_s, ↓reduceIte]
          exact hPosBlkMid u m (by omega) (by omega)
        have hvnB : V_u[(idx + 1) % n]'(Nat.mod_lt _ (by omega)) =
            B_u[j + 1]'(by rw [hLenMiter u]; omega) := by
          rw [hin_eq]
          simp only [hBlkEqIf, hε_pos_s, ↓reduceIte]
          rw [hPosBlkMid u (m + 1) (by omega) (by omega)]
          apply hGetEq; omega
        let t_B : ℝ := 2 * Real.pi * ((j : ℝ) + u_par) / 28
        have hEqBu : smoothCornerRound B_u ε t_B = smoothCornerRound V_u ε t := by
          rw [hSCR_Vu]
          dsimp only
          rw [hvpB, hvcB, hvnB]
          unfold smoothCornerRound
          rw [dif_neg hBu_ne0]
          dsimp only
          set s_B : ℝ := (B_u.length : ℝ) * t_B / (2 * Real.pi)
          have hs_B : s_B = (j : ℝ) + u_par := by
            dsimp [s_B, t_B]
            rw [hLenMiter u]; push_cast
            field_simp [h2pi_ne]
          have hk_B : Int.floor (s_B + 1 / 2) = (j : ℤ) := by
            rw [hs_B, Int.floor_eq_iff]; push_cast
            exact ⟨by linarith, by linarith⟩
          have hu_B : s_B - (Int.floor (s_B + 1 / 2) : ℝ) = u_par := by
            rw [hk_B, hs_B]; push_cast; ring
          have hidx_B : ((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat = j := by
            rw [hk_B, hLenMiter u]; omega
          have hPrevB : B_u[(((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat + B_u.length - 1) % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
              B_u[j - 1]'(by rw [hLenMiter u]; omega) := by
            apply hGetEq
            rw [hidx_B, hLenMiter u]
            omega
          have hCurrB : B_u[((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
              B_u[j]'(by rw [hLenMiter u]; omega) := by
            apply hGetEq
            rw [hidx_B, hLenMiter u]
            omega
          have hNextB : B_u[(((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat + 1) % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
              B_u[j + 1]'(by rw [hLenMiter u]; omega) := by
            apply hGetEq
            rw [hidx_B, hLenMiter u]
            omega
          rw [hu_B, hPrevB, hCurrB, hNextB]
        change smoothCornerRound V_u ε t ∈ B_set at hxB
        rw [← hEqBu] at hxB
        exact Set.disjoint_left.mp hMiterDisj ⟨t_B, rfl⟩ hxB
      · 
        have hε_neg_s : ¬ ((0 : ℝ) ≤ ε_s) := by dsimp [ε_s]; norm_num
        let j : ℕ := 29 - m
        have hj3 : 3 ≤ j := by omega
        have hj25 : j ≤ 25 := by omega
        have hvpB : V_u[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega)) =
            B_u[j + 1]'(by rw [hLenMiter u]; omega) := by
          rw [hip_eq]
          simp only [hBlkEqIf, hε_neg_s, ↓reduceIte, List.getElem_reverse, hPosBlkLen u]
          rw [hPosBlkMid u (31 - 1 - (m - 1)) (by omega) (by omega)]
          apply hGetEq; omega
        have hvcB : V_u[idx % n]'(Nat.mod_lt _ (by omega)) =
            B_u[j]'(by rw [hLenMiter u]; omega) := by
          rw [hic_eq]
          simp only [hBlkEqIf, hε_neg_s, ↓reduceIte, List.getElem_reverse, hPosBlkLen u]
          rw [hPosBlkMid u (31 - 1 - m) (by omega) (by omega)]
          apply hGetEq; omega
        have hvnB : V_u[(idx + 1) % n]'(Nat.mod_lt _ (by omega)) =
            B_u[j - 1]'(by rw [hLenMiter u]; omega) := by
          rw [hin_eq]
          simp only [hBlkEqIf, hε_neg_s, ↓reduceIte, List.getElem_reverse, hPosBlkLen u]
          rw [hPosBlkMid u (31 - 1 - (m + 1)) (by omega) (by omega)]
          apply hGetEq; omega
        let t_B : ℝ := 2 * Real.pi * ((j : ℝ) - u_par) / 28
        have hEqBu : smoothCornerRound B_u ε t_B = smoothCornerRound V_u ε t := by
          rw [hSCR_Vu]
          dsimp only
          rw [hvpB, hvcB, hvnB]
          unfold smoothCornerRound
          rw [dif_neg hBu_ne0]
          dsimp only
          set s_B : ℝ := (B_u.length : ℝ) * t_B / (2 * Real.pi)
          have hs_B : s_B = (j : ℝ) - u_par := by
            dsimp [s_B, t_B]
            rw [hLenMiter u]; push_cast
            field_simp [h2pi_ne]
          rcases eq_or_lt_of_le hu_lo with hu_eq | hu_gt
          · 
            have hu_val : u_par = -1 / 2 := by linarith
            have hk_B : Int.floor (s_B + 1 / 2) = ((j + 1 : ℕ) : ℤ) := by
              rw [hs_B, hu_val, Int.floor_eq_iff]; push_cast
              exact ⟨by linarith, by linarith⟩
            have hu_B : s_B - (Int.floor (s_B + 1 / 2) : ℝ) = -1 / 2 := by
              rw [hk_B, hs_B, hu_val]; push_cast; ring
            have hidx_B : ((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat = j + 1 := by
              rw [hk_B, hLenMiter u]; omega
            have hPrevB : B_u[(((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat + B_u.length - 1) % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
                B_u[j]'(by rw [hLenMiter u]; omega) := by
              apply hGetEq
              rw [hidx_B, hLenMiter u]; omega
            have hCurrB : B_u[((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
                B_u[j + 1]'(by rw [hLenMiter u]; omega) := by
              apply hGetEq
              rw [hidx_B, hLenMiter u]; omega
            have hNextB : B_u[(((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat + 1) % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
                B_u[j + 2]'(by rw [hLenMiter u]; omega) := by
              apply hGetEq
              rw [hidx_B, hLenMiter u]; omega
            rw [hu_B, hu_val, hPrevB, hCurrB, hNextB, hSA_nhalf]
            module
          · 
            have hk_B : Int.floor (s_B + 1 / 2) = (j : ℤ) := by
              rw [hs_B, Int.floor_eq_iff]; push_cast
              exact ⟨by linarith, by linarith⟩
            have hu_B : s_B - (Int.floor (s_B + 1 / 2) : ℝ) = -u_par := by
              rw [hk_B, hs_B]; push_cast; ring
            have hidx_B : ((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat = j := by
              rw [hk_B, hLenMiter u]; omega
            have hPrevB : B_u[(((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat + B_u.length - 1) % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
                B_u[j - 1]'(by rw [hLenMiter u]; omega) := by
              apply hGetEq
              rw [hidx_B, hLenMiter u]; omega
            have hCurrB : B_u[((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
                B_u[j]'(by rw [hLenMiter u]; omega) := by
              apply hGetEq
              rw [hidx_B, hLenMiter u]; omega
            have hNextB : B_u[(((Int.floor (s_B + 1 / 2)) % (B_u.length : ℤ)).toNat + 1) % B_u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hBu_ne0)) =
                B_u[j + 1]'(by rw [hLenMiter u]; omega) := by
              apply hGetEq
              rw [hidx_B, hLenMiter u]; omega
            rw [hu_B, hPrevB, hCurrB, hNextB, hSA_even]
            module
        change smoothCornerRound V_u ε t ∈ B_set at hxB
        rw [← hEqBu] at hxB
        exact Set.disjoint_left.mp hMiterDisj ⟨t_B, rfl⟩ hxB
    · 
      let m : ℕ := idx - pos
      have hm_set : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 27 ∨ m = 28 ∨ m = 29 := by omega
      have hVuBlk : ∀ (r : ℕ) (hr : r < 31),
          V_u[pos + r]'(by omega) = (splicedMiterBlockAt u gx gy ε_s)[r]'(by rw [hBlkLen u]; exact hr) := by
        intro r hr
        change (L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂)[pos + r]'_ = _
        rw [List.getElem_append_left (by simp [pos, hBlkLen u]; omega),
            List.getElem_append_right (by omega)]
        apply hGetEq
        omega
      have hip_eq : V_u[(idx + n - 1) % n]'(Nat.mod_lt _ (by omega)) =
          (splicedMiterBlockAt u gx gy ε_s)[m - 1]'(by rw [hBlkLen u]; omega) := by
        rw [← hVuBlk (m - 1) (by omega)]
        apply hGetEq
        have hadd : idx + n - 1 = (pos + (m - 1)) + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hic_eq : V_u[idx % n]'(Nat.mod_lt _ (by omega)) =
          (splicedMiterBlockAt u gx gy ε_s)[m]'(by rw [hBlkLen u]; omega) := by
        rw [← hVuBlk m (by omega)]
        apply hGetEq
        rw [Nat.mod_eq_of_lt hidx_lt]; omega
      have hin_eq : V_u[(idx + 1) % n]'(Nat.mod_lt _ (by omega)) =
          (splicedMiterBlockAt u gx gy ε_s)[m + 1]'(by rw [hBlkLen u]; omega) := by
        rw [← hVuBlk (m + 1) (by omega)]
        apply hGetEq
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      let P := posBlkOf u
      have hPlen : P.length = 31 := hPosBlkLen u
      let σ : ℝ := smoothAbs ε u_par
      obtain ⟨hσ_lo, hσ_hi⟩ := hSA_bds u_par hu_abs
      have hu_le_σ : -σ ≤ u_par ∧ u_par ≤ σ := abs_le.mp hσ_lo
      
      have hBary : ∃ (m' : ℕ) (hm1 : 1 ≤ m') (hm29 : m' ≤ 29),
          (m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 27 ∨ m' = 28 ∨ m' = 29) ∧
          ∃ α β γ : ℝ,
            0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + γ ≤ 1 / 2 ∧ α + β + γ = 1 ∧
            smoothCornerRound V_u ε t =
              α • (P[m' - 1]'(by rw [hPlen]; omega)) +
              β • (P[m']'(by rw [hPlen]; omega)) +
              γ • (P[m' + 1]'(by rw [hPlen]; omega)) := by
        rcases hSgn with rfl | rfl
        · have hε_pos_s : (0 : ℝ) ≤ ε_s := by dsimp [ε_s]; norm_num
          refine ⟨m, by omega, by omega, hm_set,
            (σ - u_par) / 2, 1 - σ, (σ + u_par) / 2,
            by linarith, by linarith, by linarith, by linarith, by ring, ?_⟩
          rw [hSCR_Vu]
          dsimp only
          rw [hip_eq, hic_eq, hin_eq]
          simp only [hBlkEqIf, hε_pos_s, ↓reduceIte]
          change P[m]'_ + (u_par / 2) • ((P[m]'_ - P[m - 1]'_) + (P[m + 1]'_ - P[m]'_)) +
              (σ / 2) • ((P[m + 1]'_ - P[m]'_) - (P[m]'_ - P[m - 1]'_)) = _
          module
        · have hε_neg_s : ¬ ((0 : ℝ) ≤ ε_s) := by dsimp [ε_s]; norm_num
          let m' : ℕ := 30 - m
          refine ⟨m', by omega, by omega, by omega,
            (σ + u_par) / 2, 1 - σ, (σ - u_par) / 2,
            by linarith, by linarith, by linarith, by linarith, by ring, ?_⟩
          rw [hSCR_Vu]
          dsimp only
          rw [hip_eq, hic_eq, hin_eq]
          simp only [hBlkEqIf, hε_neg_s, ↓reduceIte, List.getElem_reverse, hPosBlkLen u]
          have hpP : P[31 - 1 - (m - 1)]'(by rw [hPlen]; omega) = P[m' + 1]'(by rw [hPlen]; omega) := by
            apply hGetEq; omega
          have hcP : P[31 - 1 - m]'(by rw [hPlen]; omega) = P[m']'(by rw [hPlen]; omega) := by
            apply hGetEq; omega
          have hnP : P[31 - 1 - (m + 1)]'(by rw [hPlen]; omega) = P[m' - 1]'(by rw [hPlen]; omega) := by
            apply hGetEq; omega
          change P[31 - 1 - m]'_ + (u_par / 2) • ((P[31 - 1 - m]'_ - P[31 - 1 - (m - 1)]'_) +
              (P[31 - 1 - (m + 1)]'_ - P[31 - 1 - m]'_)) +
              (σ / 2) • ((P[31 - 1 - (m + 1)]'_ - P[31 - 1 - m]'_) -
              (P[31 - 1 - m]'_ - P[31 - 1 - (m - 1)]'_)) = _
          rw [hpP, hcP, hnP]
          module
      rcases hBary with ⟨m', _, _, hm'_cases, α, β, γ, hα0, hβ0, hγ0, hαγ_half, hαβγ, hx_eq⟩
      set x_pt : R3 := smoothCornerRound V_u ε t
      change x_pt ∈ B_set at hxB
      have hCombGe : ∀ {c x₀ x₁ x₂ : ℝ},
          c ≤ x₀ → c ≤ x₁ → c ≤ x₂ → c ≤ α * x₀ + β * x₁ + γ * x₂ := by
        intro c x₀ x₁ x₂ h₀ h₁ h₂
        have m₀ := mul_le_mul_of_nonneg_left h₀ hα0
        have m₁ := mul_le_mul_of_nonneg_left h₁ hβ0
        have m₂ := mul_le_mul_of_nonneg_left h₂ hγ0
        have hc : (α + β + γ) * c = c := by rw [hαβγ, one_mul]
        linarith
      have hCombPos : ∀ {x₀ x₁ x₂ : ℝ},
          0 < x₀ → 0 < x₁ → 0 < x₂ → 0 < α * x₀ + β * x₁ + γ * x₂ := by
        intro x₀ x₁ x₂ h₀ h₁ h₂
        let c_min := min x₀ (min x₁ x₂)
        have hc_pos : 0 < c_min := lt_min h₀ (lt_min h₁ h₂)
        have hle : c_min ≤ α * x₀ + β * x₁ + γ * x₂ :=
          hCombGe (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      have hCombNeg : ∀ {x₀ x₁ x₂ : ℝ},
          x₀ < 0 → x₁ < 0 → x₂ < 0 → α * x₀ + β * x₁ + γ * x₂ < 0 := by
        intro x₀ x₁ x₂ h₀ h₁ h₂
        have hp := hCombPos (neg_pos.mpr h₀) (neg_pos.mpr h₁) (neg_pos.mpr h₂)
        linarith
      
      have hMiterInt_len : blueMiterInt5.length = 28 := by decide
      have hBu_elem : ∀ (j : ℕ) (hj : j < 28),
          (miterOffsetVerts u)[j]'(by rw [hLenMiter u]; exact hj) =
            q4096ToR3 (frame10BlueVtQ4096[j]'(by rw [hBlueQ_len]; exact hj)) +
              u • ((1 / 5 : ℝ) • z3ToR3 (blueMiterInt5[j]'(by rw [hMiterInt_len]; exact hj))) := by
        intro j _
        unfold miterOffsetVerts frame10BlueVtVerts blueMiterVecs
        simp only [List.getElem_zipWith, List.getElem_map]
      have hHeadD_R3 : ∀ (L : List R3) (h : 0 < L.length), L.headD 0 = L[0]'h := by
        intro L h
        cases L with
        | nil => simp at h
        | cons _ _ => rfl
      have hBu_headD : (miterOffsetVerts u).headD 0 =
          (miterOffsetVerts u)[0]'(by rw [hLenMiter u]; omega) :=
        hHeadD_R3 (miterOffsetVerts u) (by rw [hLenMiter u]; omega)
      have hQ0 : frame10BlueVtQ4096[0]'(by decide) = (-2470, -896, 0) := rfl
      have hQ2 : frame10BlueVtQ4096[2]'(by decide) = (-2464, -904, 640) := rfl
      have hQ3 : frame10BlueVtQ4096[3]'(by decide) = (-2304, -1024, 1024) := rfl
      have hQ25 : frame10BlueVtQ4096[25]'(by decide) = (-2624, -768, -1024) := rfl
      have hQ26 : frame10BlueVtQ4096[26]'(by decide) = (-2476, -888, -640) := rfl
      have hM0 : blueMiterInt5[0]'(by decide) = (4, 3, 0) := rfl
      have hM2 : blueMiterInt5[2]'(by decide) = (4, 3, 0) := rfl
      have hM3 : blueMiterInt5[3]'(by decide) = (9, -1, 0) := rfl
      have hM25 : blueMiterInt5[25]'(by decide) = (2, 5, 0) := rfl
      have hM26 : blueMiterInt5[26]'(by decide) = (4, 3, 0) := rfl
      have hDR_mk : (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) =
          BraidClosure.mkR3 (3 / 40960) (-4 / 40960) (32 / 4096) := by
        have hq : q1024ToR3 (3, -4, 320) = BraidClosure.mkR3 (3 / 1024) (-4 / 1024) (320 / 1024) := by
          apply PiLp.ext; intro i; fin_cases i <;> simp [q1024ToR3, BraidClosure.mkR3] <;> ring
        rw [hq, hMkR3_smul]
        exact hMkR3_eq (by ring) (by ring) (by ring)
      have hP0_eq : P[0]'(by rw [hPlen]; omega) = BraidClosure.mkR3 gx gy (640 / 4096) := by
        change BraidClosure.mkR3 gx gy (160 / 1024 : ℝ) = _
        exact hMkR3_eq rfl rfl (by norm_num)
      have hP1_eq : P[1]'(by rw [hPlen]; omega) = BraidClosure.mkR3 gx gy (32 / 4096) := by
        change BraidClosure.mkR3 gx gy (8 / 1024 : ℝ) = _
        exact hMkR3_eq rfl rfl (by norm_num)
      have hP2_eq : P[2]'(by rw [hPlen]; omega) =
          BraidClosure.mkR3 (-2470 / 4096 + 3 / 40960 + (4 / 5) * u)
            (-896 / 4096 - 4 / 40960 + (3 / 5) * u) (32 / 4096) := by
        change (miterOffsetVerts u).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) = _
        rw [hBu_headD, hBu_elem 0 (by omega), hQ0, hM0, hDR_mk]
        unfold q4096ToR3
        rw [hZ3_eq, hMkR3_smul, hMkR3_smul, hMkR3_add, hMkR3_add]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hP3_eq : P[3]'(by rw [hPlen]; omega) =
          BraidClosure.mkR3 (-2464 / 4096 + (4 / 5) * u) (-904 / 4096 + (3 / 5) * u) (640 / 4096) := by
        dsimp [P]
        rw [hPosBlkMid u 3 (by omega) (by omega), hBu_elem 2 (by omega), hQ2, hM2]
        unfold q4096ToR3
        rw [hZ3_eq, hMkR3_smul, hMkR3_smul, hMkR3_add]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hP4_eq : P[4]'(by rw [hPlen]; omega) =
          BraidClosure.mkR3 (-2304 / 4096 + (9 / 5) * u) (-1024 / 4096 - (1 / 5) * u) (1024 / 4096) := by
        dsimp [P]
        rw [hPosBlkMid u 4 (by omega) (by omega), hBu_elem 3 (by omega), hQ3, hM3]
        unfold q4096ToR3
        rw [hZ3_eq, hMkR3_smul, hMkR3_smul, hMkR3_add]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hP26_eq : P[26]'(by rw [hPlen]; omega) =
          BraidClosure.mkR3 (-2624 / 4096 + (2 / 5) * u) (-768 / 4096 + u) (-1024 / 4096) := by
        dsimp [P]
        rw [hPosBlkMid u 26 (by omega) (by omega), hBu_elem 25 (by omega), hQ25, hM25]
        unfold q4096ToR3
        rw [hZ3_eq, hMkR3_smul, hMkR3_smul, hMkR3_add]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hP27_eq : P[27]'(by rw [hPlen]; omega) =
          BraidClosure.mkR3 (-2476 / 4096 + (4 / 5) * u) (-888 / 4096 + (3 / 5) * u) (-640 / 4096) := by
        dsimp [P]
        rw [hPosBlkMid u 27 (by omega) (by omega), hBu_elem 26 (by omega), hQ26, hM26]
        unfold q4096ToR3
        rw [hZ3_eq, hMkR3_smul, hMkR3_smul, hMkR3_add]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have h28_u : ([BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
          BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
          (miterOffsetVerts u).headD 0 + (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320)] ++
          ((miterOffsetVerts u).drop 2).take 25).length = 28 := by simp [hLen25 u]
      have hP28_eq : P[28]'(by rw [hPlen]; omega) =
          BraidClosure.mkR3 (-2470 / 4096 - 3 / 40960 + (4 / 5) * u)
            (-896 / 4096 + 4 / 40960 + (3 / 5) * u) (-32 / 4096) := by
        dsimp only [P, posBlkOf]
        rw [List.getElem_append_right (by rw [h28_u])]
        simp only [h28_u]
        change (miterOffsetVerts u).headD 0 - (1 / 40 : ℝ) • q1024ToR3 (3, -4, 320) = _
        rw [hBu_headD, hBu_elem 0 (by omega), hQ0, hM0, hDR_mk]
        unfold q4096ToR3
        rw [hZ3_eq, hMkR3_smul, hMkR3_smul, hMkR3_add, hMkR3_sub]
        exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      have hP29_eq : P[29]'(by rw [hPlen]; omega) = BraidClosure.mkR3 gx gy (-32 / 4096) := by
        dsimp only [P, posBlkOf]
        rw [List.getElem_append_right (by rw [h28_u]; omega)]
        simp only [h28_u]
        change BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ) = _
        exact hMkR3_eq rfl rfl (by norm_num)
      have hP30_eq : P[30]'(by rw [hPlen]; omega) = BraidClosure.mkR3 gx gy (-640 / 4096) := by
        dsimp only [P, posBlkOf]
        rw [List.getElem_append_right (by rw [h28_u]; omega)]
        simp only [h28_u]
        change BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ) = _
        exact hMkR3_eq rfl rfl (by norm_num)
      
      have hgx_lo : (-2640 / 4096 : ℝ) ≤ gx := by
        have hgxi_lo : (-660 : ℝ) ≤ (gxi : ℝ) := by
          nlinarith [sq_nonneg (gyi : ℝ), sq_nonneg ((gxi : ℝ) + 660)]
        dsimp [gx]
        linarith
      
      have hInG_B0 : ∀ z : ℝ, (1 / 4 : ℝ) ≤ inner ℝ (BraidClosure.mkR3 gx gy z - M_B0) n_B0 := by
        intro z
        have hEq : inner ℝ (BraidClosure.mkR3 gx gy z - M_B0) n_B0 =
            inner ℝ (M_B0 - BraidClosure.mkR3 gx gy 0) (-n_B0) := by
          rw [hInnerR3, hInnerR3]
          dsimp [M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, PiLp.neg_apply, hMk0, hMk1, hMk2]
          ring
        rw [hEq]
        exact hC4
      have hLinInner : ∀ (v₀ v₁ v₂ P₀ N_v : R3),
          inner ℝ ((α • v₀ + β • v₁ + γ • v₂) - P₀) N_v =
            α * inner ℝ (v₀ - P₀) N_v + β * inner ℝ (v₁ - P₀) N_v + γ * inner ℝ (v₂ - P₀) N_v := by
        intro v₀ v₁ v₂ P₀ N_v
        have hsub : (α • v₀ + β • v₁ + γ • v₂) - P₀ =
            α • (v₀ - P₀) + β • (v₁ - P₀) + γ • (v₂ - P₀) := by
          have h1 : P₀ = (α + β + γ) • P₀ := by rw [hαβγ, one_smul]
          conv_lhs => rw [h1]
          module
        rw [hsub, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
        simp
      have hCoordComb : ∀ (v₀ v₁ v₂ : R3) (c : Fin 3),
          (α • v₀ + β • v₁ + γ • v₂) c = α * v₀ c + β * v₁ c + γ * v₂ c := by
        intro v₀ v₁ v₂ c
        simp
      
      rcases hm'_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · 
        have hx0 : -3000 / 4096 ≤ x_pt 0 := by
          rw [hx_eq, hCoordComb, hP0_eq, hP1_eq, hP2_eq, hMk0, hMk0, hMk0]
          exact hCombGe (by linarith) (by linarith) (by linarith)
        have hxz_bds : 32 / 4096 ≤ x_pt 2 ∧ x_pt 2 ≤ 336 / 4096 := by
          rw [hx_eq, hCoordComb, hP0_eq, hP1_eq, hP2_eq, hMk2, hMk2, hMk2]
          exact ⟨by linarith, by linarith⟩
        have hxz_abs : |x_pt 2| ≤ 832 / 4096 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hInP2 : inner ℝ (P[2]'(by rw [hPlen]; omega) - M_B0) n_B0 = u := by
          rw [hP2_eq, hInnerR3]; dsimp [M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInPos : 0 < inner ℝ (x_pt - M_B0) n_B0 := by
          rw [hx_eq, hLinInner, hInP2]
          have h0 : (1 / 4 : ℝ) ≤ inner ℝ (P[0]'(by rw [hPlen]; omega) - M_B0) n_B0 := by
            rw [hP0_eq]; exact hInG_B0 _
          have h1 : (1 / 4 : ℝ) ≤ inner ℝ (P[1]'(by rw [hPlen]; omega) - M_B0) n_B0 := by
            rw [hP1_eq]; exact hInG_B0 _
          exact hCombPos (by linarith) (by linarith) hu_pos
        rcases hSlabB x_pt hxB hxz_abs hx0 with ⟨_, h0, _, _⟩ | ⟨htop, _⟩ | ⟨hbot, _⟩ <;> linarith
      · 
        have hx0 : -3000 / 4096 ≤ x_pt 0 := by
          rw [hx_eq, hCoordComb, hP1_eq, hP2_eq, hP3_eq, hMk0, hMk0, hMk0]
          exact hCombGe (by linarith) (by linarith) (by linarith)
        have hxz_bds : 32 / 4096 ≤ x_pt 2 ∧ x_pt 2 ≤ 336 / 4096 := by
          rw [hx_eq, hCoordComb, hP1_eq, hP2_eq, hP3_eq, hMk2, hMk2, hMk2]
          exact ⟨by linarith, by linarith⟩
        have hxz_abs : |x_pt 2| ≤ 832 / 4096 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hInP2 : inner ℝ (P[2]'(by rw [hPlen]; omega) - M_B0) n_B0 = u := by
          rw [hP2_eq, hInnerR3]; dsimp [M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInP3 : inner ℝ (P[3]'(by rw [hPlen]; omega) - M_B0) n_B0 = u := by
          rw [hP3_eq, hInnerR3]; dsimp [M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInPos : 0 < inner ℝ (x_pt - M_B0) n_B0 := by
          rw [hx_eq, hLinInner, hInP2, hInP3]
          have h1 : (1 / 4 : ℝ) ≤ inner ℝ (P[1]'(by rw [hPlen]; omega) - M_B0) n_B0 := by
            rw [hP1_eq]; exact hInG_B0 _
          exact hCombPos (by linarith) hu_pos hu_pos
        rcases hSlabB x_pt hxB hxz_abs hx0 with ⟨_, h0, _, _⟩ | ⟨htop, _⟩ | ⟨hbot, _⟩ <;> linarith
      · 
        have hx0 : -3000 / 4096 ≤ x_pt 0 := by
          rw [hx_eq, hCoordComb, hP2_eq, hP3_eq, hP4_eq, hMk0, hMk0, hMk0]
          exact hCombGe (by linarith) (by linarith) (by linarith)
        have hxz_bds : 336 / 4096 ≤ x_pt 2 ∧ x_pt 2 ≤ 832 / 4096 := by
          rw [hx_eq, hCoordComb, hP2_eq, hP3_eq, hP4_eq, hMk2, hMk2, hMk2]
          exact ⟨by linarith, by linarith⟩
        have hxz_abs : |x_pt 2| ≤ 832 / 4096 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hCP2 : inner ℝ (P[2]'(by rw [hPlen]; omega) - C_B) N_C = 59520 * u := by
          rw [hP2_eq, hInnerR3]; dsimp [C_B, q4096ToR3, N_C]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hCP3 : inner ℝ (P[3]'(by rw [hPlen]; omega) - C_B) N_C = 59520 * u := by
          rw [hP3_eq, hInnerR3]; dsimp [C_B, q4096ToR3, N_C]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hCP4 : inner ℝ (P[4]'(by rw [hPlen]; omega) - C_B) N_C = (281728 / 5 : ℝ) * u := by
          rw [hP4_eq, hInnerR3]; dsimp [C_B, q4096ToR3, N_C]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInCPos : 0 < inner ℝ (x_pt - C_B) N_C := by
          rw [hx_eq, hLinInner, hCP2, hCP3, hCP4]
          exact hCombPos (by linarith) (by linarith) (by linarith)
        rcases hSlabB x_pt hxB hxz_abs hx0 with ⟨_, _, hC0, _⟩ | ⟨_, hC0⟩ | ⟨hbot, _⟩ <;> linarith
      · 
        have hx0 : -3000 / 4096 ≤ x_pt 0 := by
          rw [hx_eq, hCoordComb, hP26_eq, hP27_eq, hP28_eq, hMk0, hMk0, hMk0]
          exact hCombGe (by linarith) (by linarith) (by linarith)
        have hxz_bds : -832 / 4096 ≤ x_pt 2 ∧ x_pt 2 ≤ -336 / 4096 := by
          rw [hx_eq, hCoordComb, hP26_eq, hP27_eq, hP28_eq, hMk2, hMk2, hMk2]
          exact ⟨by linarith, by linarith⟩
        have hxz_abs : |x_pt 2| ≤ 832 / 4096 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hAP26 : inner ℝ (P[26]'(by rw [hPlen]; omega) - A_B) N_A = -(304768 / 5 : ℝ) * u := by
          rw [hP26_eq, hInnerR3]; dsimp [A_B, q4096ToR3, N_A]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hAP27 : inner ℝ (P[27]'(by rw [hPlen]; omega) - A_B) N_A = -57216 * u := by
          rw [hP27_eq, hInnerR3]; dsimp [A_B, q4096ToR3, N_A]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hAP28 : inner ℝ (P[28]'(by rw [hPlen]; omega) - A_B) N_A = -57216 * u := by
          rw [hP28_eq, hInnerR3]; dsimp [A_B, q4096ToR3, N_A]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInANeg : inner ℝ (x_pt - A_B) N_A < 0 := by
          rw [hx_eq, hLinInner, hAP26, hAP27, hAP28]
          exact hCombNeg (by linarith) (by linarith) (by linarith)
        rcases hSlabB x_pt hxB hxz_abs hx0 with ⟨_, _, _, hA0⟩ | ⟨htop, _⟩ | ⟨_, hA0⟩ <;> linarith
      · 
        have hx0 : -3000 / 4096 ≤ x_pt 0 := by
          rw [hx_eq, hCoordComb, hP27_eq, hP28_eq, hP29_eq, hMk0, hMk0, hMk0]
          exact hCombGe (by linarith) (by linarith) (by linarith)
        have hxz_bds : -336 / 4096 ≤ x_pt 2 ∧ x_pt 2 ≤ -32 / 4096 := by
          rw [hx_eq, hCoordComb, hP27_eq, hP28_eq, hP29_eq, hMk2, hMk2, hMk2]
          exact ⟨by linarith, by linarith⟩
        have hxz_abs : |x_pt 2| ≤ 832 / 4096 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hInP27 : inner ℝ (P[27]'(by rw [hPlen]; omega) - M_B0) n_B0 = u := by
          rw [hP27_eq, hInnerR3]; dsimp [M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInP28 : inner ℝ (P[28]'(by rw [hPlen]; omega) - M_B0) n_B0 = u := by
          rw [hP28_eq, hInnerR3]; dsimp [M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInPos : 0 < inner ℝ (x_pt - M_B0) n_B0 := by
          rw [hx_eq, hLinInner, hInP27, hInP28]
          have h29 : (1 / 4 : ℝ) ≤ inner ℝ (P[29]'(by rw [hPlen]; omega) - M_B0) n_B0 := by
            rw [hP29_eq]; exact hInG_B0 _
          exact hCombPos hu_pos hu_pos (by linarith)
        rcases hSlabB x_pt hxB hxz_abs hx0 with ⟨_, h0, _, _⟩ | ⟨htop, _⟩ | ⟨hbot, _⟩ <;> linarith
      · 
        have hx0 : -3000 / 4096 ≤ x_pt 0 := by
          rw [hx_eq, hCoordComb, hP28_eq, hP29_eq, hP30_eq, hMk0, hMk0, hMk0]
          exact hCombGe (by linarith) (by linarith) (by linarith)
        have hxz_bds : -336 / 4096 ≤ x_pt 2 ∧ x_pt 2 ≤ -32 / 4096 := by
          rw [hx_eq, hCoordComb, hP28_eq, hP29_eq, hP30_eq, hMk2, hMk2, hMk2]
          exact ⟨by linarith, by linarith⟩
        have hxz_abs : |x_pt 2| ≤ 832 / 4096 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hInP28 : inner ℝ (P[28]'(by rw [hPlen]; omega) - M_B0) n_B0 = u := by
          rw [hP28_eq, hInnerR3]; dsimp [M_B0, q4096ToR3, n_B0]
          simp only [PiLp.sub_apply, hMk0, hMk1, hMk2]; ring
        have hInPos : 0 < inner ℝ (x_pt - M_B0) n_B0 := by
          rw [hx_eq, hLinInner, hInP28]
          have h29 : (1 / 4 : ℝ) ≤ inner ℝ (P[29]'(by rw [hPlen]; omega) - M_B0) n_B0 := by
            rw [hP29_eq]; exact hInG_B0 _
          have h30 : (1 / 4 : ℝ) ≤ inner ℝ (P[30]'(by rw [hPlen]; omega) - M_B0) n_B0 := by
            rw [hP30_eq]; exact hInG_B0 _
          exact hCombPos hu_pos (by linarith) (by linarith)
        rcases hSlabB x_pt hxB hxz_abs hx0 with ⟨_, h0, _, _⟩ | ⟨htop, _⟩ | ⟨hbot, _⟩ <;> linarith

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩


theorem five_linear_expansions_to_g12_clean (hAvoidIso : AvoidPLChainIsoProp)
    (hSlide : SingleMiterSlideProp)
    (B_vt G₀ : Knot)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hMiter : BlueMiterTubeSpec B_vt)
    (hG0 : G₀.curve = smoothCornerRound frame10GreenW0Verts (1 / 65536 : ℝ))
    (hLk0 : gaussLinking G₀.curve B_vt.curve = 0) :
    ∃ (G₁₂ : Knot) (P_g12 : PLKnot),
      P_g12.vertices = g12CleanVerts ∧
      P_g12.IsSimple ∧
      ValidRoundingRadius g12CleanVerts (1 / 65536 : ℝ) ∧
      G₁₂.curve = smoothCornerRound g12CleanVerts (1 / 65536 : ℝ) ∧
      RBGAnnulusChain B_vt 0 G₀ 0 B_vt 0 G₁₂ 0 :=
by
  let _ := hAvoidIso
  have hChain_trans : ∀ {B₁ G₁ B₂ G₂ B₃ G₃ : Knot} {b₁ g₁ b₂ g₂ b₃ g₃ : ℤ},
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
      RBGAnnulusChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃ →
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃ := by
    intro B₁ G₁ B₂ G₂ B₃ G₃ b₁ g₁ b₂ g₂ b₃ g₃ h₁ h₂
    induction h₁ with
    | refl => exact h₂
    | step _ _ _ _ _ _ _ _ _ _ _ _ hStep _ ih =>
        exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (ih h₂)
  have hClosedTorus : IsClosed rbgTorus3 := by
    have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
    have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
    have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
    have hxy : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) := (hc0.pow 2).add (hc1.pow 2)
    have hz : Continuous (fun x : R3 => |x 2|) := hc2.abs
    change IsClosed ({x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
      ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩ {x : R3 | |x 2| ≤ 1 / 16}))
    exact (isClosed_le continuous_const hxy).inter
      ((isClosed_le hxy continuous_const).inter (isClosed_le hz continuous_const))
  have hClosedB : IsClosed (Set.range B_vt.curve) := by
    have hPer : Function.Periodic B_vt.curve (2 * Real.pi) := B_vt.periodic
    rw [← hPer.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image B_vt.smooth.continuous).isClosed
  have hClosedAvoid : IsClosed (rbgTorus3 ∪ Set.range B_vt.curve) :=
    hClosedTorus.union hClosedB
  have hSlice0Smooth : ∀ (f : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun (_ : ℝ) (θ : ℝ) => f θ)) →
      ContDiff ℝ (⊤ : ℕ∞) f := by
    intro f hF
    have hPair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ((0 : ℝ), θ)) :=
      contDiff_const.prodMk contDiff_id
    exact hF.comp hPair
  have hMkConstKnot : ∀ (V : List R3),
      IsSimplePoly V → ValidRoundingRadius V (1 / 65536 : ℝ) →
      ∃ K : Knot, K.curve = smoothCornerRound V (1 / 65536 : ℝ) := by
    intro V hSimp hVal
    have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound V (1 / 65536 : ℝ) θ) :=
      parametric_corner_round_knot_family V.length (fun _ => V) (fun _ => (1 / 65536 : ℝ))
        (fun _ => rfl) (fun _ => contDiff_const) contDiff_const
        (fun _ => ⟨by norm_num, by norm_num⟩)
        (fun _ _ => hSimp) (fun _ _ => hVal)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    exact ⟨⟨smoothCornerRound V (1 / 65536 : ℝ),
      hSlice0Smooth (smoothCornerRound V (1 / 65536 : ℝ)) hFam.1,
      hFam.2.1 0 h0_mem, hFam.2.2.1 0 h0_mem, hFam.2.2.2 0 h0_mem⟩, rfl⟩
  have hMkR3_eq : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ},
      x₁ = x₂ → y₁ = y₂ → z₁ = z₂ →
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  have hMkR3_lin : ∀ (a b x₁ y₁ z₁ x₂ y₂ z₂ : ℝ),
      a • BraidClosure.mkR3 x₁ y₁ z₁ + b • BraidClosure.mkR3 x₂ y₂ z₂ =
        BraidClosure.mkR3 (a * x₁ + b * x₂) (a * y₁ + b * y₂) (a * z₁ + b * z₂) := by
    intro a b x₁ y₁ z₁ x₂ y₂ z₂
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hLerp0 : ∀ (U₀ U₁ : List R3), U₀.length = U₁.length → fle_lerpPoly U₀ U₁ 0 = U₀ := by
    intro U₀
    induction U₀ with
    | nil => intro U₁ _; simp [fle_lerpPoly]
    | cons a as ih =>
        intro U₁ hL
        cases U₁ with
        | nil => simp at hL
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
            have hhead : ((1 : ℝ) - 0) • a + (0 : ℝ) • b = a := by simp
            simpa only [fle_lerpPoly, List.zipWith_cons_cons, hhead] using congrArg (a :: ·) (ih bs hL)
  have hLerp1 : ∀ (U₀ U₁ : List R3), U₀.length = U₁.length → fle_lerpPoly U₀ U₁ 1 = U₁ := by
    intro U₀
    induction U₀ with
    | nil => intro U₁ hL; cases U₁ <;> simp [fle_lerpPoly] at hL ⊢
    | cons a as ih =>
        intro U₁ hL
        cases U₁ with
        | nil => simp at hL
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
            have hhead : ((1 : ℝ) - 1) • a + (1 : ℝ) • b = b := by simp
            simpa only [fle_lerpPoly, List.zipWith_cons_cons, hhead] using congrArg (b :: ·) (ih bs hL)
  have hSmoothSymm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    have hST : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    exact ((hST.add contDiff_const).sub (hST.comp (contDiff_const.sub contDiff_id))).div_const 2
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
  have hSymmMem : ∀ t : ℝ, symmStep t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    unfold symmStep
    have h0a := Real.smoothTransition.nonneg t
    have h1a := Real.smoothTransition.le_one t
    have h0b := Real.smoothTransition.nonneg (1 - t)
    have h1b := Real.smoothTransition.le_one (1 - t)
    exact ⟨by linarith, by linarith⟩
  have hLinearLift : ∀ (G_a G_b : Knot) (V₀ V₁ : List R3),
      G_a.curve = smoothCornerRound V₀ (1 / 65536 : ℝ) →
      G_b.curve = smoothCornerRound V₁ (1 / 65536 : ℝ) →
      gaussLinking G_a.curve B_vt.curve = 0 →
      fle_ValidLinearPolyHomotopy B_vt V₀ V₁ →
      RBGAnnulusStep B_vt 0 G_a 0 B_vt 0 G_b 0 ∧ gaussLinking G_b.curve B_vt.curve = 0 := by
    intro G_a G_b V₀ V₁ hGa hGb hLk_a hHom
    rcases hHom with ⟨hLen01, hHomIcc⟩
    let n := V₀.length
    let V_fn : ℝ → List R3 := fun t => fle_lerpPoly V₀ V₁ (symmStep t)
    have hV_len : ∀ t : ℝ, (V_fn t).length = n := by
      intro t
      dsimp [V_fn, fle_lerpPoly, n]
      rw [List.length_zipWith, ← hLen01, min_self]
    have hV_smooth : ∀ i : Fin n,
        ContDiff ℝ (⊤ : ℕ∞) (fun t => (V_fn t)[i.val]'(by rw [hV_len t]; exact i.isLt)) := by
      intro i
      have hi1 : i.val < V₁.length := by rw [← hLen01]; exact i.isLt
      have hEq : (fun t => (V_fn t)[i.val]'(by rw [hV_len t]; exact i.isLt)) =
          (fun t => (1 - symmStep t) • (V₀[i.val]'i.isLt) + symmStep t • (V₁[i.val]'hi1)) := by
        funext t
        simp only [V_fn, fle_lerpPoly, List.getElem_zipWith]
      rw [hEq]
      exact ((contDiff_const.sub hSmoothSymm).smul contDiff_const).add
        (hSmoothSymm.smul contDiff_const)
    let Γ : ℝ → ℝ → R3 := fun t θ => smoothCornerRound (V_fn t) (1 / 65536 : ℝ) θ
    have hFam : IsSmoothKnotFamily Γ :=
      parametric_corner_round_knot_family n V_fn (fun _ => (1 / 65536 : ℝ))
        hV_len hV_smooth contDiff_const (fun _ => ⟨by norm_num, by norm_num⟩)
        (fun t _ => (hHomIcc (symmStep t) (hSymmMem t)).1)
        (fun t _ => (hHomIcc (symmStep t) (hSymmMem t)).2.1)
    have hDisjFam : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (Γ t)) (rbgTorus3 ∪ Set.range B_vt.curve) :=
      fun t _ => (hHomIcc (symmStep t) (hSymmMem t)).2.2
    have hΓ0 : Γ 0 = G_a.curve := by
      change smoothCornerRound (fle_lerpPoly V₀ V₁ (symmStep 0)) (1 / 65536 : ℝ) = G_a.curve
      rw [hSymm0, hLerp0 V₀ V₁ hLen01, hGa]
    have hΓ1 : Γ 1 = G_b.curve := by
      change smoothCornerRound (fle_lerpPoly V₀ V₁ (symmStep 1)) (1 / 65536 : ℝ) = G_b.curve
      rw [hSymm1, hLerp1 V₀ V₁ hLen01, hGb]
    obtain ⟨Ψ, hFix, hImgG⟩ :=
      smooth_family_isotopy_and_zero_linking.1 (rbgTorus3 ∪ Set.range B_vt.curve)
        hClosedAvoid Γ hFam hDisjFam
    rw [hΓ0, hΓ1] at hImgG
    have hImgB : Ψ.H 1 '' Set.range B_vt.curve = Set.range B_vt.curve := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hFix 1 ⟨zero_le_one, le_refl 1⟩ x (Or.inr hx)]
        exact hx
      · intro hy
        exact ⟨y, hy, hFix 1 ⟨zero_le_one, le_refl 1⟩ y (Or.inr hy)⟩
    have hStep : RBGAnnulusStep B_vt 0 G_a 0 B_vt 0 G_b 0 :=
      RBGAnnulusStep.isotopy B_vt 0 G_a 0 B_vt G_b Ψ
        (fun t ht x hx => hFix t ht x (Or.inl hx)) hImgB hImgG
    have hDisjGaB : Disjoint (Set.range G_a.curve) (Set.range B_vt.curve) := by
      have h0 := hDisjFam 0 ⟨le_refl 0, zero_le_one⟩
      rw [hΓ0] at h0
      exact h0.mono_right Set.subset_union_right
    have hLk_b : gaussLinking G_b.curve B_vt.curve = 0 :=
      smooth_family_isotopy_and_zero_linking.2 rbg_annulus_gauss_shrink_birth_extract.1 G_a G_b B_vt Ψ
        hDisjGaB (fun t ht x hx => hFix t ht x (Or.inr hx)) hImgG hLk_a
    exact ⟨hStep, hLk_b⟩
  have hMapT2 : ∀ (L : List (ℤ × ℤ × ℤ)),
      (L.map (fun p => (2 * p.1, 2 * p.2.1, 2 * p.2.2))).map fle_q163840ToR3 =
        L.map fle_q81920ToR3 := by
    intro L
    rw [List.map_map]
    congr 1
    funext p
    unfold Function.comp fle_q163840ToR3 fle_q81920ToR3
    exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have hMap80 : ∀ (L : List (ℤ × ℤ × ℤ)),
      (L.map (fun q => (80 * q.1, 80 * q.2.1, 80 * q.2.2))).map fle_q81920ToR3 =
        L.map q1024ToR3 := by
    intro L
    rw [List.map_map]
    congr 1
    funext q
    unfold Function.comp fle_q81920ToR3 q1024ToR3
    exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have hCloneZ : ∀ z : ℤ, fle_cloneZ z = some z := by
    intro z; cases z <;> rfl
  have hCloneList : ∀ L : List (ℤ × ℤ × ℤ), fle_cloneZ3List L = some L := by
    intro L
    induction L with
    | nil => rfl
    | cons p rest ih =>
        simp only [fle_cloneZ3List, hCloneZ p.1, hCloneZ p.2.1, hCloneZ p.2.2, ih]
  have hEqZ : ∀ a b : ℤ, fle_eqZ a b = true → a = b := by
    intro a b h
    cases a <;> cases b <;> simp [fle_eqZ] at h <;> subst h <;> rfl
  have hNatBle : ∀ x y : ℕ, Nat.ble x y = decide (x ≤ y) := by
    intro x
    induction x with
    | zero => intro y; simp [Nat.ble]
    | succ x ih => intro y; cases y <;> simp [Nat.ble, ih]
  have hLtZ : ∀ a b : ℤ, fle_ltZ a b = true ↔ a < b := by
    intro a b
    cases a <;> cases b <;>
      simp [fle_ltZ, hNatBle, Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  have hLeZ : ∀ a b : ℤ, fle_leZ a b = true ↔ a ≤ b := by
    intro a b
    unfold fle_leZ
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hLtZ]
    omega
  have hMapMid : ∀ (U₀ U₁ : List (ℤ × ℤ × ℤ)),
      (List.zipWith (fun p q => (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)) U₀ U₁).map fle_q163840ToR3 =
        fle_lerpPoly (U₀.map fle_q81920ToR3) (U₁.map fle_q81920ToR3) (1 / 2 : ℝ) := by
    intro U₀
    induction U₀ with
    | nil => intro U₁; simp [fle_lerpPoly]
    | cons p ps ih =>
        intro U₁
        cases U₁ with
        | nil => simp [fle_lerpPoly]
        | cons q qs =>
            simp only [List.map_cons, fle_lerpPoly, List.zipWith_cons_cons]
            congr 1
            · unfold fle_q163840ToR3 fle_q81920ToR3
              rw [hMkR3_lin]
              exact hMkR3_eq (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
            · exact ih qs
  have hLerpLeft : ∀ (U₀ U₁ : List R3) (lam : ℝ),
      U₀.length = U₁.length →
      fle_lerpPoly U₀ (fle_lerpPoly U₀ U₁ (1 / 2 : ℝ)) (2 * lam) = fle_lerpPoly U₀ U₁ lam := by
    intro U₀
    induction U₀ with
    | nil => intro U₁ _ _; simp [fle_lerpPoly]
    | cons a as ih =>
        intro U₁ lam hL
        cases U₁ with
        | nil => simp at hL
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
            simp only [fle_lerpPoly, List.zipWith_cons_cons]
            congr 1
            · module
            · exact ih bs lam hL
  have hLerpRight : ∀ (U₀ U₁ : List R3) (lam : ℝ),
      U₀.length = U₁.length →
      fle_lerpPoly (fle_lerpPoly U₀ U₁ (1 / 2 : ℝ)) U₁ (2 * lam - 1) = fle_lerpPoly U₀ U₁ lam := by
    intro U₀
    induction U₀ with
    | nil => intro U₁ _ _; simp [fle_lerpPoly]
    | cons a as ih =>
        intro U₁ lam hL
        cases U₁ with
        | nil => simp at hL
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
            simp only [fle_lerpPoly, List.zipWith_cons_cons]
            congr 1
            · module
            · exact ih bs lam hL
  have hStepHom : ∀ {G_cur : Knot} {N_sub : ℕ} {V₀_z V₁_z : List (ℤ × ℤ × ℤ)},
      (N_sub = 1 ∨ N_sub = 2) →
      G_cur.curve = smoothCornerRound (V₀_z.map fle_q81920ToR3) (1 / 65536 : ℝ) →
      gaussLinking G_cur.curve B_vt.curve = 0 →
      fle_checkHomotopyZ81920 N_sub V₀_z V₁_z = true →
      ∃ G_nxt : Knot,
        G_nxt.curve = smoothCornerRound (V₁_z.map fle_q81920ToR3) (1 / 65536 : ℝ) ∧
        IsSimplePoly (V₁_z.map fle_q81920ToR3) ∧
        ValidRoundingRadius (V₁_z.map fle_q81920ToR3) (1 / 65536 : ℝ) ∧
        RBGAnnulusChain B_vt 0 G_cur 0 B_vt 0 G_nxt 0 ∧
        gaussLinking G_nxt.curve B_vt.curve = 0 := by
    intro G_cur N_sub V₀_z V₁_z hN hGcur hLk hChk
    have hHom : fle_ValidLinearPolyHomotopy B_vt (V₀_z.map fle_q81920ToR3) (V₁_z.map fle_q81920ToR3) := by
      rcases hN with rfl | rfl
      · unfold fle_checkHomotopyZ81920 at hChk
        simp only [show Nat.beq 1 1 = true from rfl, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hChk
        rcases hChk with ⟨⟨hLenZ, _⟩, hSub⟩
        have hLenR : (V₀_z.map fle_q81920ToR3).length = (V₁_z.map fle_q81920ToR3).length := by
          simp only [List.length_map, hLenZ]
        refine ⟨hLenR, ?_⟩
        intro lam hlam
        have hS := fle_bvh_interval_sat_soundness _ _ true hSub
        dsimp only at hS
        rw [hMapT2 V₀_z, hMapT2 V₁_z] at hS
        have hLam := hS.2 lam hlam
        have hDisjB := (hLam.2.2.2.2.2 rfl).2.2
        rw [← hBvt] at hDisjB
        exact ⟨hLam.1, hLam.2.1, Set.disjoint_union_right.mpr ⟨hLam.2.2.2.2.1, hDisjB⟩⟩
      · unfold fle_checkHomotopyZ81920 at hChk
        simp only [show Nat.beq 2 1 = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show Nat.beq 2 2 = true from rfl, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hChk
        rcases hChk with ⟨⟨hLenZ, _⟩, hSub1, hSub2⟩
        have hLenR : (V₀_z.map fle_q81920ToR3).length = (V₁_z.map fle_q81920ToR3).length := by
          simp only [List.length_map, hLenZ]
        refine ⟨hLenR, ?_⟩
        intro lam hlam
        by_cases hle : lam ≤ 1 / 2
        · have hα : 2 * lam ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hlam.1], by linarith⟩
          have hS := fle_bvh_interval_sat_soundness _ _ true hSub1
          dsimp only at hS
          rw [hMapT2 V₀_z, hMapMid V₀_z V₁_z] at hS
          have hLam := hS.2 (2 * lam) hα
          rw [hLerpLeft _ _ lam hLenR] at hLam
          have hDisjB := (hLam.2.2.2.2.2 rfl).2.2
          rw [← hBvt] at hDisjB
          exact ⟨hLam.1, hLam.2.1, Set.disjoint_union_right.mpr ⟨hLam.2.2.2.2.1, hDisjB⟩⟩
        · have hα : 2 * lam - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hlam.2]⟩
          have hS := fle_bvh_interval_sat_soundness _ _ true hSub2
          dsimp only at hS
          rw [hMapMid V₀_z V₁_z, hMapT2 V₁_z] at hS
          have hLam := hS.2 (2 * lam - 1) hα
          rw [hLerpRight _ _ lam hLenR] at hLam
          have hDisjB := (hLam.2.2.2.2.2 rfl).2.2
          rw [← hBvt] at hDisjB
          exact ⟨hLam.1, hLam.2.1, Set.disjoint_union_right.mpr ⟨hLam.2.2.2.2.1, hDisjB⟩⟩
    have hLenR := hHom.1
    have h1 := hHom.2 1 ⟨zero_le_one, le_refl 1⟩
    dsimp only at h1
    rw [hLerp1 _ _ hLenR] at h1
    obtain ⟨G_nxt, hGnxt⟩ := hMkConstKnot (V₁_z.map fle_q81920ToR3) h1.1 h1.2.1
    obtain ⟨hStep, hLk_nxt⟩ := hLinearLift G_cur G_nxt _ _ hGcur hGnxt hLk hHom
    exact ⟨G_nxt, hGnxt, h1.1, h1.2.1,
      RBGAnnulusChain.step B_vt 0 G_cur 0 B_vt 0 G_nxt 0 B_vt 0 G_nxt 0 hStep
        (RBGAnnulusChain.refl B_vt 0 G_nxt 0),
      hLk_nxt⟩
  have hStepSlide : ∀ {G_cur : Knot} {V_z L₁_z L₂_z : List (ℤ × ℤ × ℤ)} {gxi gyi sgn : ℤ},
      G_cur.curve = smoothCornerRound (V_z.map fle_q81920ToR3) (1 / 65536 : ℝ) →
      gaussLinking G_cur.curve B_vt.curve = 0 →
      V_z = L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z →
      fle_checkSlideSlotZ81920 L₁_z L₂_z gxi gyi sgn = true →
      ∃ G_raw : Knot,
        G_raw.curve =
          smoothCornerRound ((L₁_z ++ fle_splicedBlkZ81920 1 gxi gyi sgn ++ L₂_z).map fle_q81920ToR3)
            (1 / 65536 : ℝ) ∧
        RBGAnnulusChain B_vt 0 G_cur 0 B_vt 0 G_raw 0 ∧
        gaussLinking G_raw.curve B_vt.curve = 0 := by
    intro G_cur V_z L₁_z L₂_z gxi gyi sgn hGcur hLk hVz_eq hSlotChk
    dsimp only [fle_checkSlideSlotZ81920] at hSlotChk
    rw [hCloneList] at hSlotChk
    dsimp only at hSlotChk
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hSlotChk
    rcases hSlotChk with ⟨⟨⟨hSgnB, hAlignB⟩, hRadB⟩, ⟨⟨hIntV, hIntAf⟩, hIntU⟩, hRibAll⟩
    have hSgn : sgn = 1 ∨ sgn = -1 := by
      rcases hSgnB with h1 | hm1
      · exact Or.inl (hEqZ sgn 1 h1)
      · exact Or.inr (hEqZ sgn (-1) hm1)
    have hAlign : 5120 ≤ (2470 + 4 * gxi) * 4 + (896 + 4 * gyi) * 3 := (hLeZ _ _).mp hAlignB
    have hRad : gxi * gxi + gyi * gyi ≤ 660 * 660 := (hLeZ _ _).mp hRadB
    have hSV := fle_bvh_interval_sat_soundness _ _ true hIntV
    dsimp only at hSV
    rw [hMapT2] at hSV
    have hSV0 := hSV.2 0 ⟨le_refl 0, zero_le_one⟩
    rw [hLerp0 _ _ rfl] at hSV0
    have hLenVz : 3 ≤ (L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z).length := by
      have h3 : 3 ≤ ((L₁_z ++ [(80 * gxi, 80 * gyi, 12800 * sgn), (80 * gxi, 80 * gyi, -12800 * sgn)] ++ L₂_z).map fle_q81920ToR3).length := hSV0.1.1
      rw [List.length_map] at h3
      exact h3
    have hSAf := fle_bvh_interval_sat_soundness _ _ true hIntAf
    dsimp only at hSAf
    rw [hMapT2] at hSAf
    have hSAf0 := hSAf.2 0 ⟨le_refl 0, zero_le_one⟩
    rw [hLerp0 _ _ rfl] at hSAf0
    have hAfB := hSAf0.2.2.2.2.2 rfl
    have hRibS := fle_ribbon_and_splice_u_soundness B_vt hBvt hMiter L₁_z L₂_z gxi gyi sgn
      hSgn hAlign hRad hLenVz hRibAll hAfB.2.2
    rcases hRibS with ⟨hMapV, hMapAf, hMapU, hAlR, hDisjRibTor, hTriRib, hSegRib, hU_B⟩
    have hSU := fle_bvh_interval_sat_soundness _ _ false hIntU
    dsimp only at hSU
    rw [hMapT2, hMapT2] at hSU
    rw [hMapV] at hSV0
    rw [hMapAf] at hSAf0 hAfB
    have hSgnR : (sgn : ℝ) = 1 ∨ (sgn : ℝ) = -1 := by
      rcases hSgn with rfl | rfl <;> simp
    have hValidSlot : ValidEquatorialSlideSlot
        (L₁_z.map fle_q81920ToR3) (L₂_z.map fle_q81920ToR3)
        ((gxi : ℝ) / 1024) ((gyi : ℝ) / 1024) (sgn : ℝ) := by
      refine ⟨hSV0.1, hSV0.2.1,
        Set.disjoint_union_right.mpr ⟨hSV0.2.2.1, (hSV0.2.2.2.2.2 rfl).1⟩,
        fun k => Set.disjoint_union_right.mpr ⟨hSV0.2.2.2.1 k, (hSV0.2.2.2.2.2 rfl).2.1 k⟩,
        hAlR, hDisjRibTor, hTriRib, hSegRib, ?_,
        hSAf0.1, hSAf0.2.1,
        Set.disjoint_union_right.mpr ⟨hSAf0.2.2.1, hAfB.1⟩,
        fun k => Set.disjoint_union_right.mpr ⟨hSAf0.2.2.2.1 k, hAfB.2.1 k⟩⟩
      intro u hu
      have hα : u / (5 / 16384 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · have hu0 : 0 < u := hu.1
          positivity
        · rw [div_le_one (by norm_num)]
          exact hu.2
      have hULam := hSU.2 (u / (5 / 16384 : ℝ)) hα
      rw [← hMapU u hu] at hULam
      exact ⟨hULam.1, hULam.2.1, Set.disjoint_union_right.mpr ⟨hULam.2.2.2.2.1, hU_B u hu⟩⟩
    rw [hVz_eq, hMapV] at hGcur
    obtain ⟨G_raw, hGraw_eq, hChain_sl, hLk_raw⟩ :=
      hSlide B_vt G_cur (L₁_z.map fle_q81920ToR3) (L₂_z.map fle_q81920ToR3)
        ((gxi : ℝ) / 1024) ((gyi : ℝ) / 1024) (sgn : ℝ) hBvt hMiter hSgnR hValidSlot hGcur hLk
    rw [← hMapAf] at hGraw_eq
    exact ⟨G_raw, hGraw_eq, hChain_sl, hLk_raw⟩
  
  have hw0_z : fle_w0Z81920 = (frame10GreenWkQ1024 0).map (fun q => (80 * q.1, 80 * q.2.1, 80 * q.2.2)) := by
    set_option maxRecDepth 500000 in decide
  have hc_H0 : fle_checkHomotopyZ81920 1 fle_w0Z81920 fle_w0PreZ81920 = true := by
    set_option maxRecDepth 500000 in decide
  have hc_S1 : fle_checkSlideSlotZ81920 (fle_w0PreZ81920.take 56) (fle_w0PreZ81920.drop 58) (-170) 611 1 = true := by
    set_option maxRecDepth 500000 in decide
  have hd_S1 : fle_w0PreZ81920 = fle_w0PreZ81920.take 56 ++ [(-13600, 48880, 12800), (-13600, 48880, -12800)] ++ fle_w0PreZ81920.drop 58 := by
    set_option maxRecDepth 500000 in decide
  have hc_H1a : fle_checkHomotopyZ81920 1 (fle_w0PreZ81920.take 56 ++ fle_splicedBlkZ81920 1 (-170) 611 1 ++ fle_w0PreZ81920.drop 58) fle_wOnly4PreZ81920 = true := by
    set_option maxRecDepth 500000 in decide
  have hc_H1b : fle_checkHomotopyZ81920 1 fle_wOnly4PreZ81920 fle_wOnly4Z81920 = true := by
    set_option maxRecDepth 500000 in decide
  have hc_S2 : fle_checkSlideSlotZ81920 (fle_wOnly4Z81920.take 9) (fle_wOnly4Z81920.drop 11) (-198) 563 (-1) = true := by
    set_option maxRecDepth 500000 in decide
  have hd_S2 : fle_wOnly4Z81920 = fle_wOnly4Z81920.take 9 ++ [(-15840, 45040, -12800), (-15840, 45040, 12800)] ++ fle_wOnly4Z81920.drop 11 := by
    set_option maxRecDepth 500000 in decide
  have hc_H2a : fle_checkHomotopyZ81920 1 (fle_wOnly4Z81920.take 9 ++ fle_splicedBlkZ81920 1 (-198) 563 (-1) ++ fle_wOnly4Z81920.drop 11) (fle_wOnly4Z81920.take 9 ++ fle_rk5P0Z81920 ++ fle_wOnly4Z81920.drop 11) = true := by
    set_option maxRecDepth 500000 in decide
  have hc_H2b : fle_checkHomotopyZ81920 1 (fle_wOnly4Z81920.take 9 ++ fle_rk5P0Z81920 ++ fle_wOnly4Z81920.drop 11) (fle_wOnly4Z81920.take 9 ++ fle_rk5P1Z81920 ++ fle_wOnly4Z81920.drop 11) = true := by
    set_option maxRecDepth 500000 in decide
  have hc_H2c : fle_checkHomotopyZ81920 1 (fle_wOnly4Z81920.take 9 ++ fle_rk5P1Z81920 ++ fle_wOnly4Z81920.drop 11) (fle_wOnly4Z81920.take 9 ++ fle_rk5P2Z81920 ++ fle_wOnly4Z81920.drop 11) = true := by
    set_option maxRecDepth 500000 in decide
  have hc_H2d : fle_checkHomotopyZ81920 1 (fle_wOnly4Z81920.take 9 ++ fle_rk5P2Z81920 ++ fle_wOnly4Z81920.drop 11) (fle_wOnly4Z81920.take 9 ++ fle_rk5P3Z81920 ++ fle_wOnly4Z81920.drop 11) = true := by
    set_option maxRecDepth 500000 in decide
  have hc_H2e : fle_checkHomotopyZ81920 2 (fle_wOnly4Z81920.take 9 ++ fle_rk5P3Z81920 ++ fle_wOnly4Z81920.drop 11) fle_w2Z81920 = true := by
    set_option maxRecDepth 500000 in decide
  have hc_S3 : fle_checkSlideSlotZ81920 (fle_w2Z81920.take 124) (fle_w2Z81920.drop 126) 643 (-51) (-1) = true := by
    set_option maxRecDepth 500000 in decide
  have hd_S3 : fle_w2Z81920 = fle_w2Z81920.take 124 ++ [(51440, -4080, -12800), (51440, -4080, 12800)] ++ fle_w2Z81920.drop 126 := by
    set_option maxRecDepth 500000 in decide
  have hc_H3 : fle_checkHomotopyZ81920 2 (fle_w2Z81920.take 124 ++ fle_splicedBlkZ81920 1 643 (-51) (-1) ++ fle_w2Z81920.drop 126) fle_w3Z81920 = true := by
    set_option maxRecDepth 500000 in decide
  have hc_S4 : fle_checkSlideSlotZ81920 (fle_w3Z81920.take 46) (fle_w3Z81920.drop 48) 253 (-566) (-1) = true := by
    set_option maxRecDepth 500000 in decide
  have hd_S4 : fle_w3Z81920 = fle_w3Z81920.take 46 ++ [(20240, -45280, -12800), (20240, -45280, 12800)] ++ fle_w3Z81920.drop 48 := by
    set_option maxRecDepth 500000 in decide
  have hc_H4 : fle_checkHomotopyZ81920 1 (fle_w3Z81920.take 46 ++ fle_splicedBlkZ81920 1 253 (-566) (-1) ++ fle_w3Z81920.drop 48) fle_w4Z81920 = true := by
    set_option maxRecDepth 500000 in decide
  have hc_S5 : fle_checkSlideSlotZ81920 (fle_w4Z81920.take 107) (fle_w4Z81920.drop 109) 112 (-573) 1 = true := by
    set_option maxRecDepth 500000 in decide
  have hd_S5 : fle_w4Z81920 = fle_w4Z81920.take 107 ++ [(8960, -45840, 12800), (8960, -45840, -12800)] ++ fle_w4Z81920.drop 109 := by
    set_option maxRecDepth 500000 in decide
  have hc_H5 : fle_checkHomotopyZ81920 1 (fle_w4Z81920.take 107 ++ fle_splicedBlkZ81920 1 112 (-573) 1 ++ fle_w4Z81920.drop 109) fle_w5Z81920 = true := by
    set_option maxRecDepth 500000 in decide
  have hw5_z : fle_w5Z81920 = g12CleanQ1024.map (fun q => (80 * q.1, 80 * q.2.1, 80 * q.2.2)) := by
    set_option maxRecDepth 500000 in decide
  have hw0_eq : fle_w0Z81920.map fle_q81920ToR3 = frame10GreenW0Verts := by
    rw [hw0_z, hMap80]
    rfl
  have hw5_eq : fle_w5Z81920.map fle_q81920ToR3 = g12CleanVerts := by
    rw [hw5_z, hMap80]
    rfl
  have hG0_z : G₀.curve = smoothCornerRound (fle_w0Z81920.map fle_q81920ToR3) (1 / 65536 : ℝ) := by
    rw [hw0_eq, hG0]
  
  obtain ⟨G_0pre, hG_0pre, _, _, ch1, hLk_0pre⟩ := hStepHom (Or.inl rfl) hG0_z hLk0 hc_H0
  obtain ⟨G_sl1, hG_sl1, ch2, hLk_sl1⟩ := hStepSlide hG_0pre hLk_0pre hd_S1 hc_S1
  obtain ⟨G_4pre, hG_4pre, _, _, ch3, hLk_4pre⟩ := hStepHom (Or.inl rfl) hG_sl1 hLk_sl1 hc_H1a
  obtain ⟨G_4only, hG_4only, _, _, ch4, hLk_4only⟩ := hStepHom (Or.inl rfl) hG_4pre hLk_4pre hc_H1b
  obtain ⟨G_sl2, hG_sl2, ch5, hLk_sl2⟩ := hStepSlide hG_4only hLk_4only hd_S2 hc_S2
  obtain ⟨G_P0, hG_P0, _, _, ch6, hLk_P0⟩ := hStepHom (Or.inl rfl) hG_sl2 hLk_sl2 hc_H2a
  obtain ⟨G_P1, hG_P1, _, _, ch7, hLk_P1⟩ := hStepHom (Or.inl rfl) hG_P0 hLk_P0 hc_H2b
  obtain ⟨G_P2, hG_P2, _, _, ch8, hLk_P2⟩ := hStepHom (Or.inl rfl) hG_P1 hLk_P1 hc_H2c
  obtain ⟨G_P3, hG_P3, _, _, ch9, hLk_P3⟩ := hStepHom (Or.inl rfl) hG_P2 hLk_P2 hc_H2d
  obtain ⟨G_w2, hG_w2, _, _, ch10, hLk_w2⟩ := hStepHom (Or.inr rfl) hG_P3 hLk_P3 hc_H2e
  obtain ⟨G_sl3, hG_sl3, ch11, hLk_sl3⟩ := hStepSlide hG_w2 hLk_w2 hd_S3 hc_S3
  obtain ⟨G_w3, hG_w3, _, _, ch12, hLk_w3⟩ := hStepHom (Or.inr rfl) hG_sl3 hLk_sl3 hc_H3
  obtain ⟨G_sl4, hG_sl4, ch13, hLk_sl4⟩ := hStepSlide hG_w3 hLk_w3 hd_S4 hc_S4
  obtain ⟨G_w4, hG_w4, _, _, ch14, hLk_w4⟩ := hStepHom (Or.inl rfl) hG_sl4 hLk_sl4 hc_H4
  obtain ⟨G_sl5, hG_sl5, ch15, hLk_sl5⟩ := hStepSlide hG_w4 hLk_w4 hd_S5 hc_S5
  obtain ⟨G₁₂, hG12_eq, hSimp_w5, hValid_w5, ch16, _⟩ := hStepHom (Or.inl rfl) hG_sl5 hLk_sl5 hc_H5
  rw [hw5_eq] at hG12_eq hSimp_w5 hValid_w5
  let P_g12 : PLKnot := ⟨g12CleanVerts, hSimp_w5.1⟩
  have hPg12_simp : P_g12.IsSimple := by
    intro s t hs ht hEq
    exact hSimp_w5.2 s hs t ht hEq
  have hChain_total : RBGAnnulusChain B_vt 0 G₀ 0 B_vt 0 G₁₂ 0 :=
    hChain_trans ch1 (hChain_trans ch2 (hChain_trans ch3 (hChain_trans ch4
      (hChain_trans ch5 (hChain_trans ch6 (hChain_trans ch7 (hChain_trans ch8
        (hChain_trans ch9 (hChain_trans ch10 (hChain_trans ch11 (hChain_trans ch12
          (hChain_trans ch13 (hChain_trans ch14 (hChain_trans ch15 ch16))))))))))))))
  exact ⟨G₁₂, P_g12, rfl, hPg12_simp, hValid_w5, hG12_eq, hChain_total⟩

