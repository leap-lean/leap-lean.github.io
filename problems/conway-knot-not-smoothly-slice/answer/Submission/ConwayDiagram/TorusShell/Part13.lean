import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08
import Submission.ConwayDiagram.TorusShell.Part08
import Submission.ConwayDiagram.TorusShell.Part12

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem oriented_surface_rank_nullity_and_annulus_param (V_out O_in N_in O_sub : Set R3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3)
    (c : ℝ)
    (K : List AnnTri3)
    (hComp_V : IsCompact V_out)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hSub_Nin : N_in ⊆ O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K) :
    0 ≤ annNegTwoChi K ∧
      ((annNegTwoChi K = 0 ∧
          ∃ (domTris : List AnnTri3) (f_ann : R3 → R3),
            IsPAOnTriSurf domTris annModelMid f_ann ∧
            Set.InjOn f_ann annModelMid ∧
            f_ann '' annModelMid = annSurfCarrier K ∧
            (∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
              f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2))) ∧
            (∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
              f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2)))) ∨
       (4 ≤ annNegTwoChi K ∧
          ∃ γ₀ : ℝ → R3,
            ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
            γ₀ 0 = γ₀ 1 ∧
            Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (annSurfCoreInt Φ_col K) ∧
            ¬ IsNullhomotopicLoopIn (annSurfCoreInt Φ_col K) γ₀ ∧
            IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_col ∘ γ₀))) :=
by
  have hSurf_copy := hSurf
  obtain ⟨hc, hK_ne, hK_surf2, hK_conn, hK_sub, hK_bdry,
    ⟨δ_col, hδ_pos, hδ_le, hCol_out_K, hCol_in_K⟩, _⟩ := hSurf_copy
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  have hClosedCube3 : IsClosed (closedCube3 3) := by
    have hEq : closedCube3 3 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 3} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube3 : IsCompact (closedCube3 3) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 6) hClosedCube3 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (3 : ℝ) ^ 2 := by
      intro i
      have hi : |x i| ≤ 3 := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    nlinarith [norm_nonneg x]

  have hConvLo : ∀ {α β a d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ d₁ → a ≤ d₂ →
      a ≤ α * d₁ + β * d₂ := by
    intro α β a d₁ d₂ hα hβ hαβ hd₁ hd₂
    calc a = (α + β) * a := by rw [hαβ, one_mul]
      _ = α * a + β * a := by ring
      _ ≤ α * d₁ + β * d₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)

  have hConvHi : ∀ {α β b d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → d₁ ≤ b → d₂ ≤ b →
      α * d₁ + β * d₂ ≤ b := by
    intro α β b d₁ d₂ hα hβ hαβ hd₁ hd₂
    calc α * d₁ + β * d₂
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]

  have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
      hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
      hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩

  let S_slice : ℝ → Set R3 := fun r =>
    {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c}

  have hSliceProps : ∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
      (S_slice r).Nonempty ∧ IsCompact (S_slice r) ∧ IsPreconnected (S_slice r) := by
    intro r hr_lo hr_hi
    have hr_pos : 0 < r := by linarith
    let B_E : Set R3 := {u : R3 | 2 + r ≤ u 0 ∧ u 0 ≤ 2 + r ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -r ≤ u 2 ∧ u 2 ≤ r}
    let B_N : Set R3 := {u : R3 | 2 - r ≤ u 0 ∧ u 0 ≤ 2 + r ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ r ≤ u 2 ∧ u 2 ≤ r}
    let B_W : Set R3 := {u : R3 | 2 - r ≤ u 0 ∧ u 0 ≤ 2 - r ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -r ≤ u 2 ∧ u 2 ≤ r}
    let B_S : Set R3 := {u : R3 | 2 - r ≤ u 0 ∧ u 0 ≤ 2 + r ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -r ≤ u 2 ∧ u 2 ≤ -r}
    have hEqBoxes : S_slice r = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext u
      simp only [S_slice, plTorusBdry, plTorusDist, B_E, B_N, B_W, B_S,
        Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hu_bdry, hu0_nonneg, hu1_eq⟩
        have h1 : |max (|u 0|) (|u 1|) - 2| ≤ r := by
          linarith [le_max_left (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
        have h2 : |u 2| ≤ r := by
          linarith [le_max_right (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
        have hm_lo : 2 - r ≤ max (|u 0|) (|u 1|) := by
          linarith [(abs_le.mp h1).1]
        have hu1_lt : |u 1| < 1 / 64 := by
          rw [hu1_eq]
          exact hc_abs
        have hmax_u0 : max (|u 0|) (|u 1|) = u 0 := by
          rcases max_choice (|u 0|) (|u 1|) with h | h
          · rw [h, abs_of_nonneg hu0_nonneg]
          · exfalso; linarith
        rw [hmax_u0] at hu_bdry h1
        rcases abs_le.mp h1 with ⟨hu0_lo_sub, hu0_hi_sub⟩
        rcases abs_le.mp h2 with ⟨hu2_lo, hu2_hi⟩
        have hu0_lo : 2 - r ≤ u 0 := by linarith
        have hu0_hi : u 0 ≤ 2 + r := by linarith
        rcases max_choice (|u 0 - 2|) (|u 2|) with hch | hch
        · have heq0 : |u 0 - 2| = r := hch.symm.trans hu_bdry
          rcases eq_or_eq_neg_of_abs_eq heq0 with hpos | hneg
          · left; left; left
            exact ⟨by linarith, by linarith, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, hu2_hi⟩
          · left; right
            exact ⟨by linarith, by linarith, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, hu2_lo, hu2_hi⟩
        · have heq2 : |u 2| = r := hch.symm.trans hu_bdry
          rcases eq_or_eq_neg_of_abs_eq heq2 with hpos | hneg
          · left; left; right
            exact ⟨hu0_lo, hu0_hi, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, by linarith, by linarith⟩
          · right
            exact ⟨hu0_lo, hu0_hi, le_of_eq hu1_eq.symm, le_of_eq hu1_eq, by linarith, by linarith⟩
      · intro hu
        have hB : 2 - r ≤ u 0 ∧ u 0 ≤ 2 + r ∧ u 1 = c ∧ -r ≤ u 2 ∧ u 2 ≤ r ∧
            (u 0 = 2 + r ∨ u 2 = r ∨ u 0 = 2 - r ∨ u 2 = -r) := by
          rcases hu with ((hE | hN) | hW) | hS
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨by linarith, h0b, le_antisymm h1b h1a, h2a, h2b, Or.inl (le_antisymm h0b h0a)⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_antisymm h1b h1a, by linarith, h2b, Or.inr (Or.inl (le_antisymm h2b h2a))⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, by linarith, le_antisymm h1b h1a, h2a, h2b, Or.inr (Or.inr (Or.inl (le_antisymm h0b h0a)))⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_antisymm h1b h1a, h2a, by linarith, Or.inr (Or.inr (Or.inr (le_antisymm h2b h2a)))⟩
        rcases hB with ⟨hu0_lo, hu0_hi, hu1_eq, hu2_lo, hu2_hi, hSide⟩
        have hu0_nonneg : 0 ≤ u 0 := by linarith
        have hu1_lt : |u 1| < 1 / 64 := by rw [hu1_eq]; exact hc_abs
        have hmax_u0 : max (|u 0|) (|u 1|) = u 0 := by
          rw [abs_of_nonneg hu0_nonneg]
          exact max_eq_left (by linarith)
        have hle_max : max (|u 0 - 2|) (|u 2|) ≤ r :=
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨hu2_lo, hu2_hi⟩)
        have hge_max : r ≤ max (|u 0 - 2|) (|u 2|) := by
          rcases hSide with h0p | h2p | h0m | h2m
          · have h_abs : |u 0 - 2| = r := by
              rw [show u 0 - 2 = r by linarith, abs_of_pos hr_pos]
            linarith [le_max_left (|u 0 - 2|) (|u 2|)]
          · have h_abs : |u 2| = r := by
              rw [h2p, abs_of_pos hr_pos]
            linarith [le_max_right (|u 0 - 2|) (|u 2|)]
          · have h_abs : |u 0 - 2| = r := by
              rw [show u 0 - 2 = -r by linarith, abs_neg, abs_of_pos hr_pos]
            linarith [le_max_left (|u 0 - 2|) (|u 2|)]
          · have h_abs : |u 2| = r := by
              rw [h2m, abs_neg, abs_of_pos hr_pos]
            linarith [le_max_right (|u 0 - 2|) (|u 2|)]
        refine ⟨?_, hu0_nonneg, hu1_eq⟩
        rw [hmax_u0]
        exact le_antisymm hle_max hge_max

    have hp_NE_E : BraidClosure.mkR3 (2 + r) c r ∈ B_E := by
      dsimp [B_E, BraidClosure.mkR3]
      refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
    have hp_NE_N : BraidClosure.mkR3 (2 + r) c r ∈ B_N := by
      dsimp [B_N, BraidClosure.mkR3]
      refine ⟨by linarith, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hp_NW_N : BraidClosure.mkR3 (2 - r) c r ∈ B_N := by
      dsimp [B_N, BraidClosure.mkR3]
      refine ⟨le_rfl, by linarith, le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hp_NW_W : BraidClosure.mkR3 (2 - r) c r ∈ B_W := by
      dsimp [B_W, BraidClosure.mkR3]
      refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, by linarith, le_rfl⟩
    have hp_SW_W : BraidClosure.mkR3 (2 - r) c (-r) ∈ B_W := by
      dsimp [B_W, BraidClosure.mkR3]
      refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by linarith⟩
    have hp_SW_S : BraidClosure.mkR3 (2 - r) c (-r) ∈ B_S := by
      dsimp [B_S, BraidClosure.mkR3]
      refine ⟨le_rfl, by linarith, le_rfl, le_rfl, le_rfl, le_rfl⟩

    have hNe : (S_slice r).Nonempty := by
      rw [hEqBoxes]
      exact ⟨BraidClosure.mkR3 (2 + r) c r, Or.inl (Or.inl (Or.inl hp_NE_E))⟩

    have hPre : IsPreconnected (S_slice r) := by
      have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _ _ _).isPreconnected
      have hEN : IsPreconnected (B_E ∪ B_N) :=
        hPE.union (BraidClosure.mkR3 (2 + r) c r) hp_NE_E hp_NE_N hPN
      have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) :=
        hEN.union (BraidClosure.mkR3 (2 - r) c r) (Or.inr hp_NW_N) hp_NW_W hPW
      have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) :=
        hENW.union (BraidClosure.mkR3 (2 - r) c (-r)) (Or.inr hp_SW_W) hp_SW_S hPS
      rwa [hEqBoxes]

    have hClosed_S : IsClosed (S_slice r) :=
      (isClosed_eq hCont_dist continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 0)).inter
          (isClosed_eq (hCont_coord 1) continuous_const))

    have hComp : IsCompact (S_slice r) := by
      refine IsCompact.of_isClosed_subset hCompactCube3 hClosed_S ?_
      intro u hu i
      rw [hEqBoxes] at hu
      have hB : 2 - r ≤ u 0 ∧ u 0 ≤ 2 + r ∧ u 1 = c ∧ -r ≤ u 2 ∧ u 2 ≤ r := by
        rcases hu with ((hE | hN) | hW) | hS
        · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨by linarith, h0b, le_antisymm h1b h1a, h2a, h2b⟩
        · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, h0b, le_antisymm h1b h1a, by linarith, h2b⟩
        · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, by linarith, le_antisymm h1b h1a, h2a, h2b⟩
        · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact ⟨h0a, h0b, le_antisymm h1b h1a, h2a, by linarith⟩
      rcases hB with ⟨hu0_lo, hu0_hi, hu1_eq, hu2_lo, hu2_hi⟩
      fin_cases i
      · change |u 0| ≤ 3
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |u 1| ≤ 3
        rw [hu1_eq]
        linarith [le_of_lt hc_abs]
      · change |u 2| ≤ 3
        exact abs_le.mpr ⟨by linarith, by linarith⟩

    exact ⟨hNe, hComp, hPre⟩

  obtain ⟨hNe_S29, hComp_S29, hPre_S29⟩ := hSliceProps (29 / 64) (by norm_num) (by norm_num)
  obtain ⟨hNe_S19, hComp_S19, hPre_S19⟩ := hSliceProps (19 / 64) (by norm_num) (by norm_num)

  have hSub_S29 : S_slice (29 / 64) ⊆ plTorusShell (7 / 16) (1 / 2) := by
    intro u hu
    have hd : plTorusDist u = 29 / 64 := hu.1
    exact ⟨by linarith, by linarith⟩

  have hSub_S19 : S_slice (19 / 64) ⊆ plTorusShell (1 / 4) (5 / 16) := by
    intro v hv
    have hd : plTorusDist v = 19 / 64 := hv.1
    exact ⟨by linarith, by linarith⟩

  let A₁ : Set R3 := β_out '' S_slice (29 / 64)
  let A₂ : Set R3 := β_in '' S_slice (19 / 64)

  have hClosed₁ : IsClosed A₁ :=
    (hComp_S29.image_of_continuousOn (hOri_βout.1.mono hSub_S29)).isClosed
  have hClosed₂ : IsClosed A₂ :=
    (hComp_S19.image_of_continuousOn (hOri_βin.1.mono hSub_S19)).isClosed
  have hNe₁ : A₁.Nonempty := hNe_S29.image β_out
  have hNe₂ : A₂.Nonempty := hNe_S19.image β_in
  have hConn₁ : IsPreconnected A₁ :=
    hPre_S29.image β_out (hOri_βout.1.mono hSub_S29)
  have hConn₂ : IsPreconnected A₂ :=
    hPre_S19.image β_in (hOri_βin.1.mono hSub_S19)
  have hDisj_A : Disjoint A₁ A₂ :=
    hDisj_β.mono (Set.image_mono hSub_S29) (Set.image_mono hSub_S19)

  obtain ⟨g, hg⟩ :=
    oriented_tri_surf_bdry_cycles_and_genus_parity K A₁ A₂
      hK_ne hK_surf2 hK_conn hClosed₁ hClosed₂ hNe₁ hNe₂ hConn₁ hConn₂ hDisj_A hK_bdry

  have hNonneg_K : 0 ≤ annNegTwoChi K := by omega

  obtain ⟨K_trim, K_core, domTris_in, domTris_out, ρ_trim,
      hNe_trim, hSurf2_trim, hBdryNe_trim, hConn_trim, hSub_trim, hChi_trim,
      hCont_ρ, hMaps_ρ, hId_ρ,
      hNe_core, hSurf2_core, hConn_core, hChi_core, hCarrier_core, hBdry_core,
      hPA_in, hPA_out⟩ :=
    collar_aligned_surf_radial_slice_and_trim V_out O_sub σ_ori β_out β_in Φ_col c K
      hComp_V hOpen_Osub hσ_ori
      hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hSurf

  refine ⟨hNonneg_K, ?_⟩
  by_cases hg0 : g = 0
  · left
    have hChi0 : annNegTwoChi K = 0 := by omega
    have hChi_core0 : annNegTwoChi K_core = 0 := hChi_core.trans hChi0
    have hCore_sub_K : annSurfCarrier K_core ⊆ annSurfCarrier K := by
      intro y hy
      rw [hCarrier_core] at hy
      exact hy.1
    have hCore_sub_W : annSurfCarrier K_core ⊆ V_out \ O_sub :=
      fun y hy => (hK_sub (hCore_sub_K hy)).1
    have hCore_r : ∀ y ∈ annSurfCarrier K_core,
        39 / 128 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 57 / 128 := by
      intro y hy
      rw [hCarrier_core] at hy
      exact hy.2
    obtain ⟨domTris, f_ann, hPA_f, hInj_f, hImg_f, hOut_f, hIn_f⟩ :=
      genus_zero_core_annulus_pl_parameterization β_out β_in Φ_col c
        K_core domTris_in domTris_out hc hNe_core hSurf2_core hConn_core hChi_core0
        hOri_βout.1 hInj_βout hOri_βin.1 hInj_βin hDisj_β
        (hPA_Φcol.1.mono hCore_sub_W) (hMaps_Φcol.mono_left hCore_sub_W)
        hInv_βout hInv_βin hCore_r hBdry_core hPA_in hPA_out
    have hUnion_eq :
        (β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128) ∧ 0 ≤ v 0 ∧ v 1 = c}) ∪
        annSurfCarrier K_core ∪
        (β_out '' {u : R3 | u ∈ plTorusShell (57 / 128) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) =
        annSurfCarrier K := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ((hy_in | hy_core) | hy_out)
        · have hy_mem :
              y ∈ β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} := by
            rcases hy_in with ⟨v, ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩, rfl⟩
            exact ⟨v, ⟨⟨hv_lo, by linarith⟩, hv0, hv1⟩, rfl⟩
          rw [← hCol_in_K] at hy_mem
          exact hy_mem.1
        · exact hCore_sub_K hy_core
        · have hy_mem :
              y ∈ β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} := by
            rcases hy_out with ⟨u, ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩, rfl⟩
            exact ⟨u, ⟨⟨by linarith, hu_hi⟩, hu0, hu1⟩, rfl⟩
          rw [← hCol_out_K] at hy_mem
          exact hy_mem.1
      · intro y hyK
        have hy_sub : y ∈ annSubShell V_out O_sub Φ_col := hK_sub hyK
        rcases le_total (plTorusDist (Φ_col y)) (39 / 128) with hr_le | hr_ge
        · left; left
          have hy_in_col : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} :=
            ⟨hyK, by linarith⟩
          rw [hCol_in_K] at hy_in_col
          rcases hy_in_col with ⟨v, ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩, rfl⟩
          have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
          rw [hInv_βin v hv_sh] at hr_le
          exact ⟨v, ⟨⟨hv_lo, hr_le⟩, hv0, hv1⟩, rfl⟩
        · rcases le_total (57 / 128) (plTorusDist (Φ_col y)) with hr_out | hr_mid
          · right
            have hy_out_col : y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} :=
              ⟨hyK, by linarith⟩
            rw [hCol_out_K] at hy_out_col
            rcases hy_out_col with ⟨u, ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩, rfl⟩
            have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
            rw [hInv_βout u hu_sh] at hr_out
            exact ⟨u, ⟨⟨hr_out, hu_hi⟩, hu0, hu1⟩, rfl⟩
          · left; right
            rw [hCarrier_core]
            exact ⟨hyK, hr_ge, hr_mid⟩
    rw [hUnion_eq] at hImg_f
    exact ⟨hChi0, domTris, f_ann, hPA_f, hInj_f, hImg_f, hOut_f, hIn_f⟩
  · right
    have hGe4_K : 4 ≤ annNegTwoChi K := by omega
    have hGe4_trim : 4 ≤ annNegTwoChi K_trim := by linarith [hChi_trim]
    have hTrim_sub_W : annSurfCarrier K_trim ⊆ V_out \ O_sub :=
      fun y hy => (hK_sub (hSub_trim hy).1).1
    obtain ⟨γ₀, hCont_γ₀, hLoop_γ₀, hMaps_γ₀_trim, hEss_trim, hNull_shell⟩ :=
      high_genus_torus_winding_kernel_loop K_trim Φ_col
        hNe_trim hSurf2_trim hBdryNe_trim hConn_trim hGe4_trim
        (hPA_Φcol.1.mono hTrim_sub_W) (hMaps_Φcol.mono_left hTrim_sub_W)
    refine ⟨hGe4_K, γ₀, hCont_γ₀, hLoop_γ₀, hMaps_γ₀_trim.mono_right hSub_trim, ?_, hNull_shell⟩
    rintro ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
    refine hEss_trim ⟨fun p => ρ_trim (H p), ?_, ?_, ?_, ?_⟩
    · exact hCont_ρ.comp hCont_H (fun p hp => hMaps_H p.1 hp.1 p.2 hp.2)
    · intro s hs t ht
      exact hMaps_ρ (hMaps_H s hs t ht)
    · intro t ht
      dsimp only
      have h0 : H (0, t) = γ₀ t := (hEnd_H t ht).1
      have h1 : H (1, t) = γ₀ 0 := (hEnd_H t ht).2
      have ht_trim : γ₀ t ∈ annSurfCarrier K_trim := hMaps_γ₀_trim ht
      have h0_trim : γ₀ 0 ∈ annSurfCarrier K_trim := hMaps_γ₀_trim ⟨le_rfl, zero_le_one⟩
      exact ⟨by rw [h0, hId_ρ _ ht_trim], by rw [h1, hId_ρ _ h0_trim]⟩
    · intro s hs
      dsimp only
      rw [hPer_H s hs]


theorem cube_bdry_simple_loop_homogenized_cone_chart (hTK : PAOrientedToolkitProp)
    (V_γ : List R3)
    (hSimp_γ : SegmentSimple V_γ)
    (hBdry_γ : plEdgeUnion V_γ ⊆ plCubeBdry 1) :
    ∃ α_hat α_hat_inv : R3 → R3,
      IsPLHomeoOn (closedCube3 1) (closedCube3 1) α_hat α_hat_inv ∧
      α_hat 0 = 0 ∧
      α_hat '' openCube3 1 = openCube3 1 ∧
      α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} =
        {z : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, z = s • q} :=
by
  classical
  let _ := hTK

  
  have hNorm_nonneg : ∀ x : R3, 0 ≤ cubeNorm3 x :=
    fun x => le_trans (abs_nonneg (x 2)) (le_max_right _ _)
  have hNorm_coord_le : ∀ (x : R3) (i : Fin 3), |x i| ≤ cubeNorm3 x := by
    intro x i
    dsimp only [cubeNorm3]
    fin_cases i
    · exact le_trans (le_max_left (|x 0|) (|x 1|)) (le_max_left _ _)
    · exact le_trans (le_max_right (|x 0|) (|x 1|)) (le_max_left _ _)
    · exact le_max_right _ _
  have hNorm_eq_zero : ∀ x : R3, cubeNorm3 x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h0
      ext i
      have hi : |x i| ≤ 0 := h0 ▸ hNorm_coord_le x i
      have habs : |x i| = 0 := le_antisymm hi (abs_nonneg _)
      simpa using abs_eq_zero.mp habs
    · rintro rfl
      simp [cubeNorm3]
  have hNorm_closed : ∀ (R : ℝ) (x : R3), x ∈ closedCube3 R ↔ cubeNorm3 x ≤ R := by
    intro R x
    constructor
    · intro hx
      exact max_le (max_le (hx 0) (hx 1)) (hx 2)
    · intro hle i
      exact le_trans (hNorm_coord_le x i) hle
  have hNorm_open : ∀ (R : ℝ) (x : R3), x ∈ openCube3 R ↔ cubeNorm3 x < R := by
    intro R x
    constructor
    · intro hx
      exact max_lt (max_lt (hx 0) (hx 1)) (hx 2)
    · intro hlt i
      exact lt_of_le_of_lt (hNorm_coord_le x i) hlt
  have hNorm_bdry : ∀ x : R3, x ∈ plCubeBdry 1 ↔ cubeNorm3 x = 1 := by
    intro x
    change (x ∈ closedCube3 1 ∧ x ∉ openCube3 1) ↔ cubeNorm3 x = 1
    rw [hNorm_closed, hNorm_open]
    constructor
    · rintro ⟨hle, hnlt⟩
      exact le_antisymm hle (not_lt.mp hnlt)
    · intro heq
      exact ⟨le_of_eq heq, by linarith⟩
  have hNorm_smul : ∀ {s : ℝ} (_hs : 0 ≤ s) (x : R3), cubeNorm3 (s • x) = s * cubeNorm3 x := by
    intro s hs x
    have hc : ∀ i : Fin 3, |(s • x) i| = s * |x i| := by
      intro i
      change |s * x i| = s * |x i|
      rw [abs_mul, abs_of_nonneg hs]
    dsimp only [cubeNorm3]
    rw [hc 0, hc 1, hc 2, ← mul_max_of_nonneg _ _ hs, ← mul_max_of_nonneg _ _ hs]

  
  have hClosed_γ : IsClosed (plEdgeUnion V_γ) := by
    dsimp only [plEdgeUnion]
    refine isClosed_iUnion_of_finite fun i => ?_
    let a := V_γ[i.val]'i.isLt
    let b := V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hComp : IsCompact (segment ℝ a b) := by
      rw [segment_eq_image ℝ a b]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    exact hComp.isClosed

  
  have hAvoid01 : ∀ S : Finset ℝ, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c ∉ S := by
    intro S
    let S_pos : Finset ℝ := S.filter (fun t : ℝ => 0 < t ∧ t < 1)
    by_cases hNe : S_pos.Nonempty
    · let m : ℝ := S_pos.min' hNe
      have hm_mem : m ∈ S_pos := S_pos.min'_mem hNe
      obtain ⟨_, hm_pos, hm_lt⟩ := Finset.mem_filter.mp hm_mem
      refine ⟨m / 2, by linarith, by linarith, ?_⟩
      intro hc_in
      have hc_pos : m / 2 ∈ S_pos := Finset.mem_filter.mpr ⟨hc_in, by linarith, by linarith⟩
      have hle : m ≤ m / 2 := S_pos.min'_le (m / 2) hc_pos
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro hc_in
      have hc_pos : (1 / 2 : ℝ) ∈ S_pos :=
        Finset.mem_filter.mpr ⟨hc_in, by norm_num, by norm_num⟩
      exact hNe ⟨1 / 2, hc_pos⟩

  let S₀ : Finset ℝ :=
    (Finset.univ : Finset (Fin V_γ.length)).image (fun i => (V_γ[i.val]'i.isLt) 0)
  obtain ⟨c₀, hc₀_pos, hc₀_lt, hc₀_not⟩ := hAvoid01 S₀
  have hc₀_ne : ∀ i : Fin V_γ.length, (V_γ[i.val]'i.isLt) 0 ≠ c₀ := by
    intro i hEq
    exact hc₀_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq⟩)

  let yCross : Fin V_γ.length → ℝ := fun i =>
    let a := V_γ[i.val]'i.isLt
    let b := V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let t := (c₀ - a 0) / (b 0 - a 0)
    (1 - t) * a 1 + t * b 1
  let S₁ : Finset ℝ := (Finset.univ : Finset (Fin V_γ.length)).image yCross
  obtain ⟨c₁, hc₁_pos, hc₁_lt, hc₁_not⟩ := hAvoid01 S₁
  have hc₁_ne : ∀ i : Fin V_γ.length, yCross i ≠ c₁ := by
    intro i hEq
    exact hc₁_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq⟩)

  let p_star : R3 := BraidClosure.mkR3 c₀ c₁ 1
  have hp_star_bdry : p_star ∈ plCubeBdry 1 := by
    rw [hNorm_bdry]
    have hp0 : p_star 0 = c₀ := by simp [p_star, BraidClosure.mkR3]
    have hp1 : p_star 1 = c₁ := by simp [p_star, BraidClosure.mkR3]
    have hp2 : p_star 2 = 1 := by simp [p_star, BraidClosure.mkR3]
    dsimp only [cubeNorm3]
    rw [hp0, hp1, hp2, abs_of_pos hc₀_pos, abs_of_pos hc₁_pos, abs_one]
    exact le_antisymm (max_le (max_le (le_of_lt hc₀_lt) (le_of_lt hc₁_lt)) le_rfl)
      (le_max_right _ _)
  have hp_star_not_γ : p_star ∉ plEdgeUnion V_γ := by
    intro hp_mem
    rcases Set.mem_iUnion.mp hp_mem with ⟨i, hp_seg⟩
    let a := V_γ[i.val]'i.isLt
    let b := V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    rcases hp_seg with ⟨u, v, _, _, huv, hcomb⟩
    have h0 : u * a 0 + v * b 0 = c₀ := by
      have h := congrArg (fun z : R3 => z 0) hcomb
      simpa [p_star, BraidClosure.mkR3] using h
    have h1 : u * a 1 + v * b 1 = c₁ := by
      have h := congrArg (fun z : R3 => z 1) hcomb
      simpa [p_star, BraidClosure.mkR3] using h
    have hu_eq : u = 1 - v := by linarith
    have hv_mul : v * (b 0 - a 0) = c₀ - a 0 := by
      rw [hu_eq] at h0
      linarith
    have hba_ne : b 0 - a 0 ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hv_mul
      exact hc₀_ne i (by linarith)
    have hv_eq : v = (c₀ - a 0) / (b 0 - a 0) := eq_div_of_mul_eq hba_ne hv_mul
    have hy_eq : yCross i = c₁ := by
      dsimp only [yCross, a, b]
      rw [← hv_eq, ← hu_eq]
      exact h1
    exact hc₁_ne i hy_eq

  
  let swap12Lin : R3 →ₗ[ℝ] R3 := {
    toFun := fun x => BraidClosure.mkR3 (x 0) (x 2) (x 1)
    map_add' := fun x y => by
      ext k
      fin_cases k <;> simp [BraidClosure.mkR3]
    map_smul' := fun r x => by
      ext k
      fin_cases k <;> simp [BraidClosure.mkR3]
  }
  let swap12 : R3 → R3 := fun x => swap12Lin x
  have hSwap_c0 : ∀ x : R3, (swap12 x) 0 = x 0 := fun x => by simp [swap12, swap12Lin, BraidClosure.mkR3]
  have hSwap_c1 : ∀ x : R3, (swap12 x) 1 = x 2 := fun x => by simp [swap12, swap12Lin, BraidClosure.mkR3]
  have hSwap_c2 : ∀ x : R3, (swap12 x) 2 = x 1 := fun x => by simp [swap12, swap12Lin, BraidClosure.mkR3]
  have hSwap_inv : ∀ x : R3, swap12 (swap12 x) = x := by
    intro x
    ext k
    fin_cases k
    · change (swap12 (swap12 x)) 0 = x 0; rw [hSwap_c0, hSwap_c0]
    · change (swap12 (swap12 x)) 1 = x 1; rw [hSwap_c1, hSwap_c2]
    · change (swap12 (swap12 x)) 2 = x 2; rw [hSwap_c2, hSwap_c1]
  have hSwap_norm : ∀ x : R3, cubeNorm3 (swap12 x) = cubeNorm3 x := by
    intro x
    dsimp only [cubeNorm3]
    rw [hSwap_c0, hSwap_c1, hSwap_c2]
    exact le_antisymm
      (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)))
      (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hSwap_bdry : swap12 '' plCubeBdry 1 = plCubeBdry 1 := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hNorm_bdry, hSwap_norm]
      exact (hNorm_bdry w).mp hw
    · intro hx
      refine ⟨swap12 x, ?_, hSwap_inv x⟩
      rw [hNorm_bdry, hSwap_norm]
      exact (hNorm_bdry x).mp hx
  have hSwap_equator : swap12 '' plCubeEquator = {x : R3 | x ∈ plCubeBdry 1 ∧ x 1 = 0} := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw_max, hw2⟩, rfl⟩
      refine ⟨?_, by rw [hSwap_c1, hw2]⟩
      rw [hNorm_bdry, hSwap_norm]
      dsimp only [cubeNorm3]
      rw [hw_max, hw2, abs_zero]
      exact max_eq_left zero_le_one
    · rintro ⟨hx_bdry, hx1⟩
      refine ⟨swap12 x, ⟨?_, ?_⟩, hSwap_inv x⟩
      · rw [hSwap_c0, hSwap_c1]
        have hnorm : cubeNorm3 x = 1 := (hNorm_bdry x).mp hx_bdry
        dsimp only [cubeNorm3] at hnorm
        rw [hx1, abs_zero, max_eq_left (abs_nonneg (x 0))] at hnorm
        exact hnorm
      · rw [hSwap_c2, hx1]

  
  obtain ⟨hCompPL, hSplitCube, _⟩ := global_pl_comp_arrangement_and_hull_push
  have hLinGlobalPL : ∀ (L : R3 →ₗ[ℝ] R3), (∀ x : R3, L (L x) = x) →
      IsGlobalPLHomeoR3 (fun x => L x) (fun x => L x) := by
    intro L hInv
    refine ⟨L.continuous_of_finiteDimensional, L.continuous_of_finiteDimensional, hInv, hInv, ?_⟩
    intro R hR
    obtain ⟨cells_R, hPart_R, _⟩ := hSplitCube R hR []
    have hPA : IsPiecewiseAffineMapOn (closedCube3 R) (fun x => L x) :=
      ⟨L.continuous_of_finiteDimensional.continuousOn, cells_R, hPart_R,
        fun H _ => ⟨L.toAffineMap, fun _ _ => rfl⟩⟩
    exact ⟨hPA, hPA⟩

  have hPL_id : IsGlobalPLHomeoR3 (fun x => x) (fun x => x) :=
    hLinGlobalPL LinearMap.id (fun _ => rfl)
  have hPL_swap : IsGlobalPLHomeoR3 swap12 swap12 :=
    hLinGlobalPL swap12Lin hSwap_inv

  have hUnion_γ : plEdgeUnion V_γ ∪ plCubeBdry 1 = plCubeBdry 1 :=
    Set.union_eq_right.mpr hBdry_γ
  have hInter_γ : plEdgeUnion V_γ ∩ plCubeBdry 1 = (fun x => x) '' plEdgeUnion V_γ := by
    rw [Set.inter_eq_left.mpr hBdry_γ, Set.image_id']
  have hNe_cap : (plCubeBdry 1 \ ((fun x => x) '' plEdgeUnion V_γ)).Nonempty := by
    rw [Set.image_id']
    exact ⟨p_star, hp_star_bdry, hp_star_not_γ⟩

  obtain ⟨Ψ_norm, Ψ_norm_inv, Q, hPL_norm, _, hNorm_bdry_img, _, hSimp_Q, hInSq_Q, hLift⟩ :=
    punctured_cube_unfold_and_cone_lift hCompPL hSplitCube V_γ (fun x => x) (fun x => x)
      (plEdgeUnion V_γ) (plCubeBdry 1) hSimp_γ hPL_id hClosed_γ hUnion_γ hInter_γ hNe_cap
  obtain ⟨Φ₂, Φ₂_inv, hPA_Φ₂, hImg_Φ₂⟩ :=
    ambient_pl_schoenflies_square4 Q hSimp_Q hInSq_Q
  obtain ⟨Ψ_align, Ψ_align_inv, hPL_align, _, hAlign_bdry_img, _, hAlign_eq⟩ :=
    hLift Φ₂ Φ₂_inv hPA_Φ₂ hImg_Φ₂
  rw [Set.image_id'] at hAlign_eq

  let Ψ_eq : R3 → R3 := Ψ_align ∘ Ψ_norm
  let Ψ_eq_inv : R3 → R3 := Ψ_norm_inv ∘ Ψ_align_inv
  have hPL_eq : IsGlobalPLHomeoR3 Ψ_eq Ψ_eq_inv :=
    hCompPL Ψ_norm Ψ_norm_inv Ψ_align Ψ_align_inv hPL_norm hPL_align
  let Θ : R3 → R3 := swap12 ∘ Ψ_eq
  let Θ_inv : R3 → R3 := Ψ_eq_inv ∘ swap12
  have hPL_Θ : IsGlobalPLHomeoR3 Θ Θ_inv :=
    hCompPL Ψ_eq Ψ_eq_inv swap12 swap12 hPL_eq hPL_swap

  have hLeft_Θ : ∀ x : R3, Θ_inv (Θ x) = x := hPL_Θ.2.2.1
  have hRight_Θ : ∀ y : R3, Θ (Θ_inv y) = y := hPL_Θ.2.2.2.1
  have hPA_Θ : IsPiecewiseAffineMapOn (closedCube3 1) Θ := (hPL_Θ.2.2.2.2 1 zero_lt_one).1
  have hPA_Θinv : IsPiecewiseAffineMapOn (closedCube3 1) Θ_inv := (hPL_Θ.2.2.2.2 1 zero_lt_one).2

  have hΘ_bdry_img : Θ '' plCubeBdry 1 = plCubeBdry 1 := by
    dsimp only [Θ, Ψ_eq]
    rw [Set.image_comp, Set.image_comp, hNorm_bdry_img, hAlign_bdry_img, hSwap_bdry]
  have hMaps_Θ_bdry : Set.MapsTo Θ (plCubeBdry 1) (plCubeBdry 1) := by
    intro x hx
    rw [← hΘ_bdry_img]
    exact Set.mem_image_of_mem Θ hx
  have hMaps_Θinv_bdry : Set.MapsTo Θ_inv (plCubeBdry 1) (plCubeBdry 1) := by
    intro u hu
    rw [← hΘ_bdry_img] at hu
    rcases hu with ⟨x, hx, rfl⟩
    rwa [hLeft_Θ x]
  have hΘ_γ_img : Θ '' plEdgeUnion V_γ = {u : R3 | u ∈ plCubeBdry 1 ∧ u 1 = 0} := by
    dsimp only [Θ, Ψ_eq]
    rw [Set.image_comp, Set.image_comp, hAlign_eq, hSwap_equator]
  have hΘinv_slice_img : Θ_inv '' {u : R3 | u ∈ plCubeBdry 1 ∧ u 1 = 0} = plEdgeUnion V_γ := by
    rw [← hΘ_γ_img, Set.image_image]
    simp only [hLeft_Θ, Set.image_id']

  
  let homogCone : (R3 → R3) → R3 → R3 := fun F x =>
    if cubeNorm3 x = 0 then 0 else cubeNorm3 x • F ((cubeNorm3 x)⁻¹ • x)

  have hHomog_norm : ∀ (F : R3 → R3), Set.MapsTo F (plCubeBdry 1) (plCubeBdry 1) →
      ∀ x : R3, cubeNorm3 (homogCone F x) = cubeNorm3 x := by
    intro F hMapsF x
    by_cases hz : cubeNorm3 x = 0
    · dsimp only [homogCone]
      rw [if_pos hz, (hNorm_eq_zero 0).mpr rfl, hz]
    · dsimp only [homogCone]
      rw [if_neg hz]
      have hr_pos : 0 < cubeNorm3 x := lt_of_le_of_ne (hNorm_nonneg x) (Ne.symm hz)
      have hinv_nn : 0 ≤ (cubeNorm3 x)⁻¹ := inv_nonneg.mpr (le_of_lt hr_pos)
      have hu_bdry : (cubeNorm3 x)⁻¹ • x ∈ plCubeBdry 1 := by
        rw [hNorm_bdry, hNorm_smul hinv_nn, inv_mul_cancel₀ hz]
      have hFu_norm : cubeNorm3 (F ((cubeNorm3 x)⁻¹ • x)) = 1 :=
        (hNorm_bdry _).mp (hMapsF hu_bdry)
      rw [hNorm_smul (le_of_lt hr_pos), hFu_norm, mul_one]

  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  let e : Fin 3 → R3 := fun i =>
    if i.val = 0 then BraidClosure.mkR3 1 0 0
    else if i.val = 1 then BraidClosure.mkR3 0 1 0
    else BraidClosure.mkR3 0 0 1
  have hInner_e : ∀ (i : Fin 3) (x : R3), inner ℝ (e i) x = x i := by
    intro i x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [e, BraidClosure.mkR3]
  have hNorm_e0 : ‖e 0‖ = 1 := by
    have hsq : ‖e 0‖ ^ 2 = ∑ i : Fin 3, ‖(e 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (e 0)
    rw [Fin.sum_univ_three] at hsq
    have hsq1 : ‖e 0‖ ^ 2 = 1 := by
      simpa [e, BraidClosure.mkR3] using hsq
    nlinarith [norm_nonneg (e 0)]

  have hHomogPA : ∀ (F : R3 → R3), IsPiecewiseAffineMapOn (closedCube3 1) F →
      IsPiecewiseAffineMapOn (closedCube3 1) (homogCone F) := by
    intro F ⟨_, cells_F, hPart_F, hAff_F⟩
    let octPlanes : List (R3 × ℝ) :=
      [(e 0, 0), (e 1, 0), (e 2, 0),
       (e 0 - e 1, 0), (e 0 + e 1, 0),
       (e 0 - e 2, 0), (e 0 + e 2, 0),
       (e 1 - e 2, 0), (e 1 + e 2, 0)]
    let homogPair : R3 × ℝ → List (R3 × ℝ) := fun q =>
      [(q.1 - q.2 • e 0, 0), (q.1 + q.2 • e 0, 0),
       (q.1 - q.2 • e 1, 0), (q.1 + q.2 • e 1, 0),
       (q.1 - q.2 • e 2, 0), (q.1 + q.2 • e 2, 0)]
    let allConstraints : List (R3 × ℝ) := cells_F.flatMap id
    let planes_cone : List (R3 × ℝ) :=
      octPlanes ++ allConstraints.flatMap homogPair
    obtain ⟨cells, hPart_cone, hSigns⟩ := hSplitCube 1 zero_lt_one planes_cone

    have hCellAff : ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (homogCone F) A (polyCellSet H) := by
      intro H hH
      have hSignOct : ∀ p ∈ octPlanes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x) :=
        fun p hp => hSigns H hH p (List.mem_append_left _ hp)

      have hCoordSign : ∀ i : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ polyCellSet H, |x i| = σ * x i := by
        intro i
        have hp_mem : (e i, (0 : ℝ)) ∈ octPlanes := by
          fin_cases i <;> simp [octPlanes]
        rcases hSignOct (e i, 0) hp_mem with hle | hge
        · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
          have hxi : x i ≤ 0 := by simpa [hInner_e] using hle x hx
          rw [abs_of_nonpos hxi]
          ring
        · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
          have hxi : 0 ≤ x i := by simpa [hInner_e] using hge x hx
          rw [abs_of_nonneg hxi]
          ring

      obtain ⟨σ₀, hσ₀, hAbs₀⟩ := hCoordSign 0
      obtain ⟨σ₁, hσ₁, hAbs₁⟩ := hCoordSign 1
      obtain ⟨σ₂, hσ₂, hAbs₂⟩ := hCoordSign 2

      have hPairCmp : ∀ (i j : Fin 3) (σ_i σ_j : ℝ),
          (σ_i = 1 ∨ σ_i = -1) → (σ_j = 1 ∨ σ_j = -1) →
          (∀ x ∈ polyCellSet H, |x i| = σ_i * x i) →
          (∀ x ∈ polyCellSet H, |x j| = σ_j * x j) →
          ((e i - e j, (0 : ℝ)) ∈ octPlanes) →
          ((e i + e j, (0 : ℝ)) ∈ octPlanes) →
          (∀ x ∈ polyCellSet H, |x i| ≤ |x j|) ∨ (∀ x ∈ polyCellSet H, |x j| ≤ |x i|) := by
        intro i j σ_i σ_j hsi hsj hai haj hmem_sub hmem_add
        rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl
        · rcases hSignOct (e i - e j, 0) hmem_sub with hle | hge
          · left
            intro x hx
            have h := hle x hx
            rw [inner_sub_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]
          · right
            intro x hx
            have h := hge x hx
            rw [inner_sub_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]
        · rcases hSignOct (e i + e j, 0) hmem_add with hle | hge
          · left
            intro x hx
            have h := hle x hx
            rw [inner_add_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]
          · right
            intro x hx
            have h := hge x hx
            rw [inner_add_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]
        · rcases hSignOct (e i + e j, 0) hmem_add with hle | hge
          · right
            intro x hx
            have h := hle x hx
            rw [inner_add_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]
          · left
            intro x hx
            have h := hge x hx
            rw [inner_add_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]
        · rcases hSignOct (e i - e j, 0) hmem_sub with hle | hge
          · right
            intro x hx
            have h := hle x hx
            rw [inner_sub_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]
          · left
            intro x hx
            have h := hge x hx
            rw [inner_sub_left, hInner_e, hInner_e] at h
            linarith [hai x hx, haj x hx]

      have hCmp01 := hPairCmp 0 1 σ₀ σ₁ hσ₀ hσ₁ hAbs₀ hAbs₁
        (by simp [octPlanes]) (by simp [octPlanes])
      have hCmp02 := hPairCmp 0 2 σ₀ σ₂ hσ₀ hσ₂ hAbs₀ hAbs₂
        (by simp [octPlanes]) (by simp [octPlanes])
      have hCmp12 := hPairCmp 1 2 σ₁ σ₂ hσ₁ hσ₂ hAbs₁ hAbs₂
        (by simp [octPlanes]) (by simp [octPlanes])

      have hExistsDom : ∃ (k : Fin 3) (σ : ℝ),
          (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ polyCellSet H, cubeNorm3 x = σ * x k := by
        rcases hCmp01 with h01 | h10
        · rcases hCmp12 with h12 | h21
          · refine ⟨2, σ₂, hσ₂, fun x hx => ?_⟩
            dsimp only [cubeNorm3]
            rw [max_eq_right (h01 x hx), max_eq_right (h12 x hx), hAbs₂ x hx]
          · refine ⟨1, σ₁, hσ₁, fun x hx => ?_⟩
            dsimp only [cubeNorm3]
            rw [max_eq_right (h01 x hx), max_eq_left (h21 x hx), hAbs₁ x hx]
        · rcases hCmp02 with h02 | h20
          · refine ⟨2, σ₂, hσ₂, fun x hx => ?_⟩
            dsimp only [cubeNorm3]
            rw [max_eq_left (h10 x hx), max_eq_right (h02 x hx), hAbs₂ x hx]
          · refine ⟨0, σ₀, hσ₀, fun x hx => ?_⟩
            dsimp only [cubeNorm3]
            rw [max_eq_left (h10 x hx), max_eq_left (h20 x hx), hAbs₀ x hx]

      obtain ⟨k, σ, hσ, hDom⟩ := hExistsDom
      let S_H : Set R3 := {u : R3 | ∃ x ∈ polyCellSet H, 0 < σ * x k ∧ u = (σ * x k)⁻¹ • x}

      have hSH_sub_cube : S_H ⊆ closedCube3 1 := by
        rintro u ⟨x, hx, hpos, rfl⟩
        rw [hNorm_closed, hNorm_smul (inv_nonneg.mpr (le_of_lt hpos)), hDom x hx,
          inv_mul_cancel₀ (ne_of_gt hpos)]

      have hSH_nonempty : S_H.Nonempty := by
        obtain ⟨y, hy_int⟩ := hPart_cone.1 H hH
        obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
        let x₀ : R3 := if y = 0 then (ε / 2) • e 0 else y
        have hx₀_mem : x₀ ∈ polyCellSet H := by
          by_cases hy0 : y = 0
          · dsimp only [x₀]
            rw [if_pos hy0]
            apply interior_subset
            apply hBall
            rw [hy0, Metric.mem_ball, dist_zero_right, norm_smul, hNorm_e0, mul_one,
              Real.norm_eq_abs, abs_of_pos (by linarith)]
            linarith
          · dsimp only [x₀]
            rw [if_neg hy0]
            exact interior_subset hy_int
        have hx₀_ne : x₀ ≠ 0 := by
          by_cases hy0 : y = 0
          · dsimp only [x₀]
            rw [if_pos hy0]
            intro hEq
            have h0 : ((ε / 2) • e 0) 0 = (0 : R3) 0 := congrArg (fun z : R3 => z 0) hEq
            have he00 : (e 0) 0 = 1 := by simp [e, BraidClosure.mkR3]
            have hval : ε / 2 = 0 := by simpa [he00] using h0
            linarith
          · dsimp only [x₀]
            rw [if_neg hy0]
            exact hy0
        have hr₀_ne : cubeNorm3 x₀ ≠ 0 := fun h0 => hx₀_ne ((hNorm_eq_zero x₀).mp h0)
        have hr₀_pos : 0 < σ * x₀ k := by
          rw [← hDom x₀ hx₀_mem]
          exact lt_of_le_of_ne (hNorm_nonneg x₀) (Ne.symm hr₀_ne)
        exact ⟨(σ * x₀ k)⁻¹ • x₀, x₀, hx₀_mem, hr₀_pos, rfl⟩

      have hSH_mid : ∀ {u₁ u₂ : R3}, u₁ ∈ S_H → u₂ ∈ S_H →
          (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ ∈ S_H := by
        rintro u₁ u₂ ⟨x₁, hx₁, hr₁, rfl⟩ ⟨x₂, hx₂, hr₂, rfl⟩
        let r₁ : ℝ := σ * x₁ k
        let r₂ : ℝ := σ * x₂ k
        have hr_sum_pos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
        have hr_sum_ne : r₁ + r₂ ≠ 0 := ne_of_gt hr_sum_pos
        have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁
        have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂
        let θ₁ : ℝ := r₂ / (r₁ + r₂)
        let θ₂ : ℝ := r₁ / (r₁ + r₂)
        have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (le_of_lt hr₂) (le_of_lt hr_sum_pos)
        have hθ₂_nn : 0 ≤ θ₂ := div_nonneg (le_of_lt hr₁) (le_of_lt hr_sum_pos)
        have hθ_sum : θ₁ + θ₂ = 1 := by
          dsimp only [θ₁, θ₂]
          rw [← add_div, add_comm r₂ r₁, div_self hr_sum_ne]
        let x_mid : R3 := θ₁ • x₁ + θ₂ • x₂
        have hx_mid_mem : x_mid ∈ polyCellSet H := by
          intro p hp
          dsimp only [x_mid]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          calc θ₁ * inner ℝ p.1 x₁ + θ₂ * inner ℝ p.1 x₂
              ≤ θ₁ * p.2 + θ₂ * p.2 :=
                add_le_add (mul_le_mul_of_nonneg_left (hx₁ p hp) hθ₁_nn)
                  (mul_le_mul_of_nonneg_left (hx₂ p hp) hθ₂_nn)
            _ = (θ₁ + θ₂) * p.2 := by ring
            _ = p.2 := by rw [hθ_sum, one_mul]
        have hx_mid_r : σ * x_mid k = (2 * r₁ * r₂) / (r₁ + r₂) := by
          have hk_coord : x_mid k = θ₁ * x₁ k + θ₂ * x₂ k := by simp [x_mid]
          rw [hk_coord]
          calc σ * (θ₁ * x₁ k + θ₂ * x₂ k)
              = θ₁ * (σ * x₁ k) + θ₂ * (σ * x₂ k) := by ring
            _ = (r₂ / (r₁ + r₂)) * r₁ + (r₁ / (r₁ + r₂)) * r₂ := rfl
            _ = (2 * r₁ * r₂) / (r₁ + r₂) := by field_simp [hr_sum_ne]; ring
        have hx_mid_pos : 0 < σ * x_mid k := by
          rw [hx_mid_r]
          exact div_pos (mul_pos (mul_pos zero_lt_two hr₁) hr₂) hr_sum_pos
        refine ⟨x_mid, hx_mid_mem, hx_mid_pos, ?_⟩
        dsimp only [x_mid]
        rw [hx_mid_r, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hc₁ : (1 / 2 : ℝ) * r₁⁻¹ = ((2 * r₁ * r₂) / (r₁ + r₂))⁻¹ * θ₁ := by
          dsimp only [θ₁]
          field_simp [hr₁_ne, hr₂_ne, hr_sum_ne]
        have hc₂ : (1 / 2 : ℝ) * r₂⁻¹ = ((2 * r₁ * r₂) / (r₁ + r₂))⁻¹ * θ₂ := by
          dsimp only [θ₂]
          field_simp [hr₁_ne, hr₂_ne, hr_sum_ne]
        rw [hc₁, hc₂]

      have hSign_SH : ∀ q ∈ allConstraints,
          (∀ u ∈ S_H, inner ℝ q.1 u ≤ q.2) ∨ (∀ u ∈ S_H, q.2 ≤ inner ℝ q.1 u) := by
        intro q hq
        let p_q : R3 × ℝ := (q.1 - (q.2 * σ) • e k, 0)
        have hp_pair : p_q ∈ homogPair q := by
          dsimp only [p_q, homogPair]
          rcases hσ with rfl | rfl
          · rw [mul_one]
            fin_cases k <;> simp
          · rw [mul_neg_one, neg_smul, sub_neg_eq_add]
            fin_cases k <;> simp
        have hp_cone : p_q ∈ planes_cone :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, hp_pair⟩)
        have hId_pq : ∀ x : R3, ∀ r : ℝ, r = σ * x k → r ≠ 0 →
            inner ℝ p_q.1 x = r * (inner ℝ q.1 (r⁻¹ • x) - q.2) := by
          intro x r hr_eq hr_ne
          have hx_eq : x = r • (r⁻¹ • x) := by
            rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
          calc inner ℝ (q.1 - (q.2 * σ) • e k) x
              = inner ℝ q.1 x - inner ℝ ((q.2 * σ) • e k) x := inner_sub_left _ _ _
            _ = inner ℝ q.1 (r • (r⁻¹ • x)) - (q.2 * σ) * inner ℝ (e k) x := by
                rw [← hx_eq, real_inner_smul_left]
            _ = r * inner ℝ q.1 (r⁻¹ • x) - (q.2 * σ) * x k := by
                rw [real_inner_smul_right, hInner_e]
            _ = r * (inner ℝ q.1 (r⁻¹ • x) - q.2) := by
                rw [hr_eq]
                ring
        rcases hSigns H hH p_q hp_cone with hle | hge
        · left
          rintro u ⟨x, hx, hpos, rfl⟩
          have h := hle x hx
          dsimp only [p_q] at h
          rw [hId_pq x (σ * x k) rfl (ne_of_gt hpos)] at h
          nlinarith
        · right
          rintro u ⟨x, hx, hpos, rfl⟩
          have h := hge x hx
          dsimp only [p_q] at h
          rw [hId_pq x (σ * x k) rfl (ne_of_gt hpos)] at h
          nlinarith

      obtain ⟨u₀, hu₀_SH⟩ := hSH_nonempty
      have hStrictWitness : ∀ L : List (R3 × ℝ),
          (∀ q ∈ L, (∀ u ∈ S_H, inner ℝ q.1 u ≤ q.2) ∨ (∀ u ∈ S_H, q.2 ≤ inner ℝ q.1 u)) →
          ∃ u_star ∈ S_H, ∀ q ∈ L,
            (∃ w ∈ S_H, q.2 < inner ℝ q.1 w) → q.2 < inner ℝ q.1 u_star := by
        intro L
        induction L with
        | nil =>
          intro _
          exact ⟨u₀, hu₀_SH, fun _ hmem => False.elim (List.not_mem_nil hmem)⟩
        | cons q₀ qs ih =>
          intro hL
          obtain ⟨u_qs, hu_qs_SH, hqs_prop⟩ :=
            ih (fun q hq => hL q (List.mem_cons_of_mem q₀ hq))
          by_cases hex : ∃ w ∈ S_H, q₀.2 < inner ℝ q₀.1 w
          · obtain ⟨w, hw_SH, hw_gt⟩ := hex
            have hq₀_ge : ∀ u ∈ S_H, q₀.2 ≤ inner ℝ q₀.1 u := by
              rcases hL q₀ List.mem_cons_self with hle | hge
              · exfalso; linarith [hle w hw_SH]
              · exact hge
            let u_mid : R3 := (1 / 2 : ℝ) • u_qs + (1 / 2 : ℝ) • w
            refine ⟨u_mid, hSH_mid hu_qs_SH hw_SH, ?_⟩
            intro q hq hq_ex
            rcases List.mem_cons.mp hq with rfl | hq_tl
            · have h_uqs : q.2 ≤ inner ℝ q.1 u_qs := hq₀_ge u_qs hu_qs_SH
              dsimp only [u_mid]
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
              linarith
            · have h_uqs : q.2 < inner ℝ q.1 u_qs := hqs_prop q hq_tl hq_ex
              obtain ⟨w', hw'_SH, hw'_gt⟩ := hq_ex
              have hq_ge : ∀ u ∈ S_H, q.2 ≤ inner ℝ q.1 u := by
                rcases hL q (List.mem_cons_of_mem q₀ hq_tl) with hle | hge
                · exfalso; linarith [hle w' hw'_SH]
                · exact hge
              have h_w : q.2 ≤ inner ℝ q.1 w := hq_ge w hw_SH
              dsimp only [u_mid]
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
              linarith
          · refine ⟨u_qs, hu_qs_SH, ?_⟩
            intro q hq hq_ex
            rcases List.mem_cons.mp hq with rfl | hq_tl
            · exact absurd hq_ex hex
            · exact hqs_prop q hq_tl hq_ex

      obtain ⟨u_star, hu_star_SH, hu_star_strict⟩ := hStrictWitness allConstraints hSign_SH
      have hu_star_cube : u_star ∈ closedCube3 1 := hSH_sub_cube hu_star_SH
      rw [hPart_F.2.2] at hu_star_cube
      obtain ⟨H_F, hHF_mem, hu_star_HF⟩ := hu_star_cube

      have hSH_sub_HF : S_H ⊆ polyCellSet H_F := by
        intro u hu q hq
        by_contra hnot
        have hgt : q.2 < inner ℝ q.1 u := not_le.mp hnot
        have hq_all : q ∈ allConstraints :=
          List.mem_flatMap.mpr ⟨H_F, hHF_mem, hq⟩
        have hgt_star : q.2 < inner ℝ q.1 u_star :=
          hu_star_strict q hq_all ⟨u, hu, hgt⟩
        linarith [hu_star_HF q hq]

      obtain ⟨M, hEq_M⟩ := hAff_F H_F hHF_mem
      have hM_decomp : ∀ u : R3, M u = M.linear u + M 0 := by
        intro u
        have h := M.map_vadd 0 u
        simpa [vadd_eq_add, add_comm] using h

      let L_H : R3 →ₗ[ℝ] R3 := {
        toFun := fun x => M.linear x + (σ * x k) • M 0
        map_add' := fun x y => by
          have hk_add : (x + y) k = x k + y k := by simp
          rw [M.linear.map_add, hk_add, mul_add, add_smul, add_add_add_comm]
        map_smul' := fun r x => by
          have hk_smul : (r • x) k = r * x k := by simp
          dsimp only [RingHom.id_apply]
          rw [M.linear.map_smul, hk_smul, mul_left_comm σ r (x k), mul_smul, smul_add]
      }
      refine ⟨L_H.toAffineMap, ?_⟩
      intro x hx
      change homogCone F x = M.linear x + (σ * x k) • M 0
      by_cases hz : cubeNorm3 x = 0
      · have hx0 : x = 0 := (hNorm_eq_zero x).mp hz
        subst hx0
        dsimp only [homogCone]
        rw [if_pos hz]
        have h0k : (0 : R3) k = 0 := by simp
        rw [M.linear.map_zero, h0k, mul_zero, zero_smul, add_zero]
      · dsimp only [homogCone]
        rw [if_neg hz]
        have hr_pos : 0 < cubeNorm3 x := lt_of_le_of_ne (hNorm_nonneg x) (Ne.symm hz)
        have hpos_k : 0 < σ * x k := hDom x hx ▸ hr_pos
        have hu_SH : (cubeNorm3 x)⁻¹ • x ∈ S_H :=
          ⟨x, hx, hpos_k, by rw [hDom x hx]⟩
        have hu_HF : (cubeNorm3 x)⁻¹ • x ∈ polyCellSet H_F := hSH_sub_HF hu_SH
        rw [hEq_M hu_HF, hM_decomp, M.linear.map_smul, smul_add, smul_smul,
          mul_inv_cancel₀ hz, one_smul, hDom x hx]

    have hUnionClosedCont : ∀ L : List PolyCell3,
        (∀ H ∈ L, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (homogCone F) A (polyCellSet H)) →
        IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
        ContinuousOn (homogCone F) {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
          ext x
          simp
        rw [hEq]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      | cons H Hs ih =>
        intro hL
        obtain ⟨hCl_Hs, hCont_Hs⟩ := ih (fun H' hH' => hL H' (List.mem_cons_of_mem H hH'))
        obtain ⟨A, hEq_A⟩ := hL H List.mem_cons_self
        have hEqSet : {x : R3 | ∃ H' ∈ H :: Hs, x ∈ polyCellSet H'} =
            polyCellSet H ∪ {x : R3 | ∃ H' ∈ Hs, x ∈ polyCellSet H'} := by
          ext x
          simp only [Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]
        rw [hEqSet]
        have hCont_H : ContinuousOn (homogCone F) (polyCellSet H) :=
          A.continuous_of_finiteDimensional.continuousOn.congr hEq_A
        exact ⟨(hClosed_cell H).union hCl_Hs,
          hCont_H.union_of_isClosed hCont_Hs (hClosed_cell H) hCl_Hs⟩

    have hCont_cube : ContinuousOn (homogCone F) (closedCube3 1) := by
      rw [hPart_cone.2.2]
      exact (hUnionClosedCont cells hCellAff).2

    exact ⟨hCont_cube, cells, hPart_cone, hCellAff⟩

  
  let α_hat : R3 → R3 := homogCone Θ_inv
  let α_hat_inv : R3 → R3 := homogCone Θ

  have hNorm_α : ∀ x : R3, cubeNorm3 (α_hat x) = cubeNorm3 x :=
    hHomog_norm Θ_inv hMaps_Θinv_bdry
  have hNorm_αinv : ∀ z : R3, cubeNorm3 (α_hat_inv z) = cubeNorm3 z :=
    hHomog_norm Θ hMaps_Θ_bdry

  have hLeft_α : ∀ x : R3, α_hat_inv (α_hat x) = x := by
    intro x
    by_cases hz : cubeNorm3 x = 0
    · have hx0 : x = 0 := (hNorm_eq_zero x).mp hz
      subst hx0
      dsimp only [α_hat, α_hat_inv, homogCone]
      rw [if_pos hz, if_pos hz]
    · have hnz_α : cubeNorm3 (α_hat x) ≠ 0 := by rwa [hNorm_α]
      have hr_pos : 0 < cubeNorm3 x := lt_of_le_of_ne (hNorm_nonneg x) (Ne.symm hz)
      have hu_bdry : (cubeNorm3 x)⁻¹ • x ∈ plCubeBdry 1 := by
        rw [hNorm_bdry, hNorm_smul (inv_nonneg.mpr (le_of_lt hr_pos)), inv_mul_cancel₀ hz]
      have hα_eq : α_hat x = cubeNorm3 x • Θ_inv ((cubeNorm3 x)⁻¹ • x) := by
        dsimp only [α_hat, homogCone]
        rw [if_neg hz]
      dsimp only [α_hat_inv, homogCone]
      rw [if_neg hnz_α, hNorm_α x, hα_eq, smul_smul, inv_mul_cancel₀ hz, one_smul,
        hRight_Θ, smul_smul, mul_inv_cancel₀ hz, one_smul]

  have hRight_α : ∀ z : R3, α_hat (α_hat_inv z) = z := by
    intro z
    by_cases hz : cubeNorm3 z = 0
    · have hz0 : z = 0 := (hNorm_eq_zero z).mp hz
      subst hz0
      dsimp only [α_hat, α_hat_inv, homogCone]
      rw [if_pos hz, if_pos hz]
    · have hnz_αinv : cubeNorm3 (α_hat_inv z) ≠ 0 := by rwa [hNorm_αinv]
      have hr_pos : 0 < cubeNorm3 z := lt_of_le_of_ne (hNorm_nonneg z) (Ne.symm hz)
      have hw_bdry : (cubeNorm3 z)⁻¹ • z ∈ plCubeBdry 1 := by
        rw [hNorm_bdry, hNorm_smul (inv_nonneg.mpr (le_of_lt hr_pos)), inv_mul_cancel₀ hz]
      have hαinv_eq : α_hat_inv z = cubeNorm3 z • Θ ((cubeNorm3 z)⁻¹ • z) := by
        dsimp only [α_hat_inv, homogCone]
        rw [if_neg hz]
      dsimp only [α_hat, homogCone]
      rw [if_neg hnz_αinv, hNorm_αinv z, hαinv_eq, smul_smul, inv_mul_cancel₀ hz, one_smul,
        hLeft_Θ, smul_smul, mul_inv_cancel₀ hz, one_smul]

  have hHomeo_α : IsPLHomeoOn (closedCube3 1) (closedCube3 1) α_hat α_hat_inv := by
    refine ⟨hHomogPA Θ_inv hPA_Θinv, hHomogPA Θ hPA_Θ, ?_, ?_,
      fun x _ => hLeft_α x, fun z _ => hRight_α z⟩
    · intro x hx
      rw [hNorm_closed, hNorm_α]
      exact (hNorm_closed 1 x).mp hx
    · intro z hz
      rw [hNorm_closed, hNorm_αinv]
      exact (hNorm_closed 1 z).mp hz

  have hα_zero : α_hat 0 = 0 := by
    dsimp only [α_hat, homogCone]
    rw [if_pos ((hNorm_eq_zero 0).mpr rfl)]

  refine ⟨α_hat, α_hat_inv, hHomeo_α, hα_zero, ?_, ?_⟩
  · 
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hNorm_open, hNorm_α]
      exact (hNorm_open 1 x).mp hx
    · intro hz
      refine ⟨α_hat_inv z, ?_, hRight_α z⟩
      rw [hNorm_open, hNorm_αinv]
      exact (hNorm_open 1 z).mp hz
  · 
    ext z
    constructor
    · rintro ⟨x, ⟨hx_cl, hx1⟩, rfl⟩
      by_cases hz : cubeNorm3 x = 0
      · have hx0 : x = 0 := (hNorm_eq_zero x).mp hz
        subst hx0
        rw [hα_zero]
        have hn_pos : 0 < V_γ.length := by have := hSimp_γ.1; omega
        let i₀ : Fin V_γ.length := ⟨0, hn_pos⟩
        let q₀ : R3 := V_γ[0]'hn_pos
        have hq₀_mem : q₀ ∈ plEdgeUnion V_γ :=
          Set.mem_iUnion.mpr ⟨i₀, left_mem_segment ℝ _ _⟩
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, q₀, hq₀_mem, (zero_smul ℝ q₀).symm⟩
      · let s : ℝ := cubeNorm3 x
        have hs_pos : 0 < s := lt_of_le_of_ne (hNorm_nonneg x) (Ne.symm hz)
        have hs_le : s ≤ 1 := (hNorm_closed 1 x).mp hx_cl
        let u : R3 := s⁻¹ • x
        have hu_bdry : u ∈ plCubeBdry 1 := by
          rw [hNorm_bdry, hNorm_smul (inv_nonneg.mpr (le_of_lt hs_pos)), inv_mul_cancel₀ hz]
        have hu1 : u 1 = 0 := by
          change s⁻¹ * x 1 = 0
          rw [hx1, mul_zero]
        have hq_mem : Θ_inv u ∈ plEdgeUnion V_γ := by
          rw [← hΘinv_slice_img]
          exact Set.mem_image_of_mem Θ_inv ⟨hu_bdry, hu1⟩
        refine ⟨s, ⟨le_of_lt hs_pos, hs_le⟩, Θ_inv u, hq_mem, ?_⟩
        dsimp only [α_hat, homogCone, s, u]
        rw [if_neg hz]
    · rintro ⟨s, ⟨hs0, hs1⟩, q, hq, rfl⟩
      by_cases hs_zero : s = 0
      · subst hs_zero
        rw [zero_smul]
        refine ⟨0, ⟨?_, by simp⟩, hα_zero⟩
        rw [hNorm_closed, (hNorm_eq_zero 0).mpr rfl]
        exact zero_le_one
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        rw [← hΘinv_slice_img] at hq
        rcases hq with ⟨u, ⟨hu_bdry, hu1⟩, rfl⟩
        let x : R3 := s • u
        have hx_norm : cubeNorm3 x = s := by
          rw [hNorm_smul hs0, (hNorm_bdry u).mp hu_bdry, mul_one]
        have hx_cl : x ∈ closedCube3 1 := by
          rw [hNorm_closed, hx_norm]
          exact hs1
        have hx1 : x 1 = 0 := by
          change s * u 1 = 0
          rw [hu1, mul_zero]
        refine ⟨x, ⟨hx_cl, hx1⟩, ?_⟩
        have hnz_x : cubeNorm3 x ≠ 0 := by rwa [hx_norm]
        dsimp only [α_hat, homogCone]
        rw [if_neg hnz_x, hx_norm]
        dsimp only [x]
        rw [smul_smul, inv_mul_cancel₀ hs_zero, one_smul]


theorem csus_ct_core_shell_regular_closure_and_retract : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      Continuous (fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∧
      ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
          0 ≤ u 0 → u 1 = c →
          0 ≤ (sliceClamp r_tgt c u) 0 ∧
          (sliceClamp r_tgt c u) 1 = c ∧
          sliceClamp r_tgt c u ∈ planarFrameBdry c r_tgt ∧
          plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
          (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u)) →
    ∀ (V_out O_in N_in O_sub X : Set R3) (σ_ori : ℝ)
      (β_out β_in Φ_col : R3 → R3) (c δ_col r₁ r₁' r₂' r₂ : ℝ),
      IsCompact V_out →
      IsOpen O_sub →
      interior (V_out \ O_sub) = O_in \ N_in →
      annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      ContinuousOn Φ_col (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      (∀ y ∈ V_out \ O_sub,
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
        Φ_col y ∈ plTorusShell (5 / 16) (7 / 16)) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      IsClosed X →
      IsPreconnected X →
      X ⊆ annSubShell V_out O_sub Φ_col →
      {y : R3 | y ∈ X ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ X ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let F_core := {y : R3 | y ∈ X ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
       F_core.Nonempty ∧
       IsPreconnected F_core ∧
       ∃ (R_box : ℝ) (cells_βin cells_βout : List PolyCell3),
         0 < R_box ∧
         W_core ⊆ openCube3 R_box ∧
         IsCompact W_core ∧
         closure (interior W_core) = W_core ∧
         interior W_core =
           {y : R3 | y ∈ V_out \ O_sub ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} ∧
         IsPolyCellPartition (plTorusShell (1 / 4) (5 / 16)) cells_βin ∧
         (∀ H ∈ cells_βin, ∃ B : R3 →ᵃ[ℝ] R3,
           0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β_in B (polyCellSet H)) ∧
         IsPolyCellPartition (plTorusShell (7 / 16) (1 / 2)) cells_βout ∧
         (∀ H ∈ cells_βout, ∃ B : R3 →ᵃ[ℝ] R3,
           0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β_out B (polyCellSet H)) ∧
         (∀ y ∈ W_core,
           (plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col → β_in (Φ_col y) = y) ∧
           (csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) → β_out (Φ_col y) = y))) :=
by
  classical
  intro hSliceClamp
    V_out O_in N_in O_sub X σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
    hComp_V hOpen_Osub hInt_W hSub_mid
    hOri_βout hMaps_βout hOri_βin hMaps_βin
    hCont_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
    hc hδ_pos hδ_le hClosed_X hConn_X hX_sub_mid hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
  dsimp only
  let W : Set R3 := V_out \ O_sub
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ X ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}

  obtain ⟨hCont_sc_joint, hSC_props⟩ := hSliceClamp c hc
  have hCont_sc : ∀ r_tgt : ℝ, Continuous (sliceClamp r_tgt c) :=
    fun r_tgt => hCont_sc_joint.comp (continuous_const.prodMk continuous_id)

  obtain ⟨hCont_βout, cells_βout, hPart_βout, hDet_βout⟩ := hOri_βout
  obtain ⟨hCont_βin, cells_βin, hPart_βin, hDet_βin⟩ := hOri_βin

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hCont_rΦ : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) W :=
    hCont_dist.comp_continuousOn hCont_Φcol

  have hr₁_gt_14 : (1 / 4 : ℝ) < r₁ := by linarith
  have hr₁_lt_516 : r₁ < 5 / 16 := by linarith
  have hr₁'_lt_516 : r₁' < 5 / 16 := by linarith
  have hrB_lt_516 : csus_rB r₁' δ_col < 5 / 16 := by
    dsimp [csus_rB]
    linarith
  have h716_lt_rC : (7 / 16 : ℝ) < csus_rC r₂' δ_col := by
    dsimp [csus_rC]
    linarith
  have h716_lt_r₂' : (7 / 16 : ℝ) < r₂' := by linarith
  have h716_lt_r₂ : (7 / 16 : ℝ) < r₂ := by linarith
  have hr₂_lt_12 : r₂ < 1 / 2 := by linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by linarith
  have hr₁_Icc : r₁ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hr₂_Icc : r₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩

  have hStrict_out : ∀ y ∈ W, 7 / 16 < plTorusDist (Φ_col y) →
      Φ_col y ∈ plTorusShell (7 / 16) (1 / 2) ∧ β_out (Φ_col y) = y := by
    intro y hy hgt
    have hy_not_in :
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      rintro ⟨v, ⟨hv_sh, _⟩, rfl⟩
      rw [hInv_βin v hv_sh] at hgt
      linarith [hv_sh.2]
    have hy_in_out :
        y ∈ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hnot hy_not_in).2
      linarith
    rcases hy_in_out with ⟨u, ⟨hu_sh, _⟩, rfl⟩
    rw [hInv_βout u hu_sh]
    exact ⟨hu_sh, rfl⟩

  have hStrict_in : ∀ y ∈ W, plTorusDist (Φ_col y) < 5 / 16 →
      Φ_col y ∈ plTorusShell (1 / 4) (5 / 16) ∧ β_in (Φ_col y) = y := by
    intro y hy hlt
    have hy_not_out :
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      rintro ⟨u, ⟨hu_sh, _⟩, rfl⟩
      rw [hInv_βout u hu_sh] at hlt
      linarith [hu_sh.1]
    have hy_in_in :
        y ∈ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hy_not_out hnot).1
      linarith
    rcases hy_in_in with ⟨v, ⟨hv_sh, _⟩, rfl⟩
    rw [hInv_βin v hv_sh]
    exact ⟨hv_sh, rfl⟩

  have hRightInv_Wcore : ∀ y ∈ W_core,
      (plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col → β_in (Φ_col y) = y) ∧
      (csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) → β_out (Φ_col y) = y) := by
    intro y hy
    exact ⟨fun hle => (hStrict_in y hy.1 (lt_of_le_of_lt hle hrB_lt_516)).2,
      fun hge => (hStrict_out y hy.1 (lt_of_lt_of_le h716_lt_rC hge)).2⟩

  have hX_sub_W : X ⊆ W := fun _ hy => (hX_sub_mid hy).1

  let u_r2 : R3 := BraidClosure.mkR3 (2 + r₂) c 0
  have hu_r2_0 : u_r2 0 = 2 + r₂ := by simp [u_r2, BraidClosure.mkR3]
  have hu_r2_1 : u_r2 1 = c := by simp [u_r2, BraidClosure.mkR3]
  have hu_r2_2 : u_r2 2 = 0 := by simp [u_r2, BraidClosure.mkR3]
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
  have hu_r2_abs0 : |u_r2 0| = 2 + r₂ := by
    rw [hu_r2_0]
    exact abs_of_pos (by linarith)
  have hu_r2_max : max (|u_r2 0|) (|u_r2 1|) = 2 + r₂ := by
    rw [hu_r2_abs0, hu_r2_1]
    exact max_eq_left (by linarith)
  have hu_r2_dist : plTorusDist u_r2 = r₂ := by
    dsimp only [plTorusDist]
    rw [hu_r2_max, hu_r2_2, abs_zero, show 2 + r₂ - 2 = r₂ by ring, abs_of_pos (by linarith)]
    exact max_eq_left (by linarith)
  have hu_r2_col_mem :
      u_r2 ∈ {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} :=
    ⟨⟨by rw [hu_r2_dist]; linarith, by rw [hu_r2_dist]; linarith⟩,
      by rw [hu_r2_0]; linarith, hu_r2_1⟩
  have hu_r2_sh716 : u_r2 ∈ plTorusShell (7 / 16) (1 / 2) :=
    ⟨by rw [hu_r2_dist]; linarith, by rw [hu_r2_dist]; linarith⟩
  have hy_r2_col :
      β_out u_r2 ∈ {y : R3 | y ∈ X ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} := by
    rw [hCol_out]
    exact Set.mem_image_of_mem _ hu_r2_col_mem
  have hy_r2_F : β_out u_r2 ∈ F_core := by
    refine ⟨hy_r2_col.1, ?_, ?_⟩
    · rw [hInv_βout u_r2 hu_r2_sh716, hu_r2_dist]
      exact le_of_lt hr₁_lt_r₂
    · rw [hInv_βout u_r2 hu_r2_sh716, hu_r2_dist]
  have hF_ne : F_core.Nonempty := ⟨β_out u_r2, hy_r2_F⟩
  have hF_sub_Wcore : F_core ⊆ W_core :=
    fun _ hy => ⟨hX_sub_W hy.1, hy.2.1, hy.2.2⟩
  have hWcore_ne : W_core.Nonempty := ⟨β_out u_r2, hF_sub_Wcore hy_r2_F⟩

  let X_out : Set R3 := {y : R3 | y ∈ X ∧ r₂ ≤ plTorusDist (Φ_col y)}
  let X_in : Set R3 := {y : R3 | y ∈ X ∧ plTorusDist (Φ_col y) ≤ r₁}

  have hCont_rΦ_X : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) X :=
    hCont_rΦ.mono hX_sub_W
  have hClosed_F : IsClosed F_core := by
    have hEq : F_core = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r₁ r₂ := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Icc
  have hClosed_Xout : IsClosed X_out := by
    have hEq : X_out = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ici r₂ := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Ici
  have hClosed_Xin : IsClosed X_in := by
    have hEq : X_in = X ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Iic r₁ := rfl
    rw [hEq]
    exact hCont_rΦ_X.preimage_isClosed_of_isClosed hClosed_X isClosed_Iic

  have hX_union : X = (F_core ∪ X_out) ∪ X_in := by
    ext y
    constructor
    · intro hy
      rcases le_total r₂ (plTorusDist (Φ_col y)) with hr2 | hr2
      · exact Or.inl (Or.inr ⟨hy, hr2⟩)
      · rcases le_total (plTorusDist (Φ_col y)) r₁ with hr1 | hr1
        · exact Or.inr ⟨hy, hr1⟩
        · exact Or.inl (Or.inl ⟨hy, hr1, hr2⟩)
    · rintro ((hf | hout) | hin)
      · exact hf.1
      · exact hout.1
      · exact hin.1

  have hXout_col : ∀ y ∈ X_out,
      Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) ∧
      0 ≤ (Φ_col y) 0 ∧
      (Φ_col y) 1 = c ∧
      β_out (Φ_col y) = y := by
    rintro y ⟨hyX, hr2⟩
    have hy_mem : y ∈ {z : R3 | z ∈ X ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} :=
      ⟨hyX, by linarith⟩
    rw [hCol_out] at hy_mem
    rcases hy_mem with ⟨u, ⟨hu_sh, hu0, hu1⟩, rfl⟩
    have hu_sh716 : u ∈ plTorusShell (7 / 16) (1 / 2) :=
      ⟨by linarith [hu_sh.1], by linarith [hu_sh.2]⟩
    have hu_sh14 : u ∈ plTorusShell (1 / 4) (1 / 2) :=
      ⟨by linarith [hu_sh.1], by linarith [hu_sh.2]⟩
    rw [hInv_βout u hu_sh716]
    exact ⟨hu_sh14, hu0, hu1, rfl⟩

  have hXin_col : ∀ y ∈ X_in,
      Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) ∧
      0 ≤ (Φ_col y) 0 ∧
      (Φ_col y) 1 = c ∧
      β_in (Φ_col y) = y := by
    rintro y ⟨hyX, hr1⟩
    have hy_mem : y ∈ {z : R3 | z ∈ X ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} :=
      ⟨hyX, by linarith⟩
    rw [hCol_in] at hy_mem
    rcases hy_mem with ⟨v, ⟨hv_sh, hv0, hv1⟩, rfl⟩
    have hv_sh516 : v ∈ plTorusShell (1 / 4) (5 / 16) :=
      ⟨by linarith [hv_sh.1], by linarith [hv_sh.2]⟩
    have hv_sh14 : v ∈ plTorusShell (1 / 4) (1 / 2) :=
      ⟨by linarith [hv_sh.1], by linarith [hv_sh.2]⟩
    rw [hInv_βin v hv_sh516]
    exact ⟨hv_sh14, hv0, hv1, rfl⟩

  let ρ_F : R3 → R3 := fun y =>
    if r₂ < plTorusDist (Φ_col y) then β_out (sliceClamp r₂ c (Φ_col y))
    else if plTorusDist (Φ_col y) < r₁ then β_in (sliceClamp r₁ c (Φ_col y))
    else y

  have hEqOn_ρ_mid : Set.EqOn ρ_F (fun y => y) F_core := by
    rintro y ⟨_, hr1, hr2⟩
    have hn1 : ¬ (r₂ < plTorusDist (Φ_col y)) := not_lt.mpr hr2
    have hn2 : ¬ (plTorusDist (Φ_col y) < r₁) := not_lt.mpr hr1
    dsimp only [ρ_F]
    simp only [hn1, hn2, ↓reduceIte]

  have hEqOn_ρ_out : Set.EqOn ρ_F (fun y => β_out (sliceClamp r₂ c (Φ_col y))) X_out := by
    intro y hy
    obtain ⟨hu_sh, hu0, hu1, hβ_id⟩ := hXout_col y hy
    rcases lt_or_eq_of_le hy.2 with hgt | heq
    · dsimp only [ρ_F]
      simp only [hgt, ↓reduceIte]
    · have hn1 : ¬ (r₂ < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r₁) := by linarith
      dsimp only [ρ_F]
      simp only [hn1, hn2, ↓reduceIte]
      have hsc_id := (hSC_props r₂ hr₂_Icc (Φ_col y) hu_sh hu0 hu1).2.2.2.2 heq.symm
      rw [hsc_id, hβ_id]

  have hEqOn_ρ_in : Set.EqOn ρ_F (fun y => β_in (sliceClamp r₁ c (Φ_col y))) X_in := by
    intro y hy
    obtain ⟨hv_sh, hv0, hv1, hβ_id⟩ := hXin_col y hy
    rcases lt_or_eq_of_le hy.2 with hlt | heq
    · have hn1 : ¬ (r₂ < plTorusDist (Φ_col y)) := by linarith
      dsimp only [ρ_F]
      simp only [hn1, hlt, ↓reduceIte]
    · have hn1 : ¬ (r₂ < plTorusDist (Φ_col y)) := by linarith
      have hn2 : ¬ (plTorusDist (Φ_col y) < r₁) := by linarith
      dsimp only [ρ_F]
      simp only [hn1, hn2, ↓reduceIte]
      have hsc_id := (hSC_props r₁ hr₁_Icc (Φ_col y) hv_sh hv0 hv1).2.2.2.2 heq
      rw [hsc_id, hβ_id]

  have hMaps_sc_out : Set.MapsTo (fun y => sliceClamp r₂ c (Φ_col y))
      X_out (plTorusShell (7 / 16) (1 / 2)) := by
    intro y hy
    obtain ⟨hu_sh, hu0, hu1, _⟩ := hXout_col y hy
    have hd := (hSC_props r₂ hr₂_Icc (Φ_col y) hu_sh hu0 hu1).2.2.2.1
    exact ⟨by rw [hd]; linarith, by rw [hd]; linarith⟩

  have hMaps_sc_in : Set.MapsTo (fun y => sliceClamp r₁ c (Φ_col y))
      X_in (plTorusShell (1 / 4) (5 / 16)) := by
    intro y hy
    obtain ⟨hv_sh, hv0, hv1, _⟩ := hXin_col y hy
    have hd := (hSC_props r₁ hr₁_Icc (Φ_col y) hv_sh hv0 hv1).2.2.2.1
    exact ⟨by rw [hd]; linarith, by rw [hd]; linarith⟩

  have hCont_ρF : ContinuousOn ρ_F X := by
    have hCont_mid : ContinuousOn ρ_F F_core :=
      continuousOn_id.congr hEqOn_ρ_mid
    have hCont_out : ContinuousOn ρ_F X_out := by
      refine (hCont_βout.comp
        ((hCont_sc r₂).comp_continuousOn (hCont_Φcol.mono (fun _ hy => hX_sub_W hy.1)))
        hMaps_sc_out).congr hEqOn_ρ_out
    have hCont_in : ContinuousOn ρ_F X_in := by
      refine (hCont_βin.comp
        ((hCont_sc r₁).comp_continuousOn (hCont_Φcol.mono (fun _ hy => hX_sub_W hy.1)))
        hMaps_sc_in).congr hEqOn_ρ_in
    rw [hX_union]
    exact (hCont_mid.union_of_isClosed hCont_out hClosed_F hClosed_Xout).union_of_isClosed
      hCont_in (hClosed_F.union hClosed_Xout) hClosed_Xin

  have hMaps_ρF : Set.MapsTo ρ_F X F_core := by
    intro y hyX
    rw [hX_union] at hyX
    rcases hyX with (hf | hout) | hin
    · rw [hEqOn_ρ_mid hf]
      exact hf
    · rw [hEqOn_ρ_out hout]
      obtain ⟨hu_sh, hu0, hu1, _⟩ := hXout_col y hout
      obtain ⟨hw0, hw1, _, hwd, _⟩ := hSC_props r₂ hr₂_Icc (Φ_col y) hu_sh hu0 hu1
      have hw_col : sliceClamp r₂ c (Φ_col y) ∈
          {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} :=
        ⟨⟨by rw [hwd]; linarith, by rw [hwd]; linarith⟩, hw0, hw1⟩
      have hβw_col : β_out (sliceClamp r₂ c (Φ_col y)) ∈
          {z : R3 | z ∈ X ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col z)} := by
        rw [hCol_out]
        exact Set.mem_image_of_mem _ hw_col
      have hw_sh716 : sliceClamp r₂ c (Φ_col y) ∈ plTorusShell (7 / 16) (1 / 2) :=
        hMaps_sc_out hout
      refine ⟨hβw_col.1, ?_, ?_⟩
      · rw [hInv_βout _ hw_sh716, hwd]
        exact le_of_lt hr₁_lt_r₂
      · rw [hInv_βout _ hw_sh716, hwd]
    · rw [hEqOn_ρ_in hin]
      obtain ⟨hv_sh, hv0, hv1, _⟩ := hXin_col y hin
      obtain ⟨hw0, hw1, _, hwd, _⟩ := hSC_props r₁ hr₁_Icc (Φ_col y) hv_sh hv0 hv1
      have hw_col : sliceClamp r₁ c (Φ_col y) ∈
          {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} :=
        ⟨⟨by rw [hwd]; linarith, by rw [hwd]; linarith⟩, hw0, hw1⟩
      have hβw_col : β_in (sliceClamp r₁ c (Φ_col y)) ∈
          {z : R3 | z ∈ X ∧ plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col} := by
        rw [hCol_in]
        exact Set.mem_image_of_mem _ hw_col
      have hw_sh516 : sliceClamp r₁ c (Φ_col y) ∈ plTorusShell (1 / 4) (5 / 16) :=
        hMaps_sc_in hin
      refine ⟨hβw_col.1, ?_, ?_⟩
      · rw [hInv_βin _ hw_sh516, hwd]
      · rw [hInv_βin _ hw_sh516, hwd]
        exact le_of_lt hr₁_lt_r₂

  have hImg_ρF : ρ_F '' X = F_core :=
    Set.Subset.antisymm hMaps_ρF.image_subset (fun y hy => ⟨y, hy.1, hEqOn_ρ_mid hy⟩)

  have hF_conn : IsPreconnected F_core := by
    rw [← hImg_ρF]
    exact hConn_X.image ρ_F hCont_ρF

  have hComp_W : IsCompact W := hComp_V.diff hOpen_Osub
  have hClosed_W : IsClosed W := hComp_W.isClosed
  have hClosed_Wcore : IsClosed W_core := by
    have hEq : W_core = W ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r₁ r₂ := rfl
    rw [hEq]
    exact hCont_rΦ.preimage_isClosed_of_isClosed hClosed_W isClosed_Icc
  have hComp_Wcore : IsCompact W_core :=
    hComp_W.of_isClosed_subset hClosed_Wcore (fun _ hy => hy.1)

  obtain ⟨y_max, _, hy_max⟩ :=
    hComp_Wcore.exists_isMaxOn hWcore_ne continuous_norm.continuousOn
  have hy_max' : ∀ y ∈ W_core, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
  let R_box : ℝ := ‖y_max‖ + 1
  have hR_pos : 0 < R_box := by
    dsimp only [R_box]
    linarith [norm_nonneg y_max]
  have hW_sub_box : W_core ⊆ openCube3 R_box := by
    intro y hy i
    have hnorm_le : ‖y‖ ≤ ‖y_max‖ := hy_max' y hy
    have hcoord : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    dsimp only [R_box]
    linarith

  let radialClamp : ℝ → R3 → R3 := fun r_tgt u =>
    let r_safe : ℝ := max (plTorusDist u) (1 / 4)
    let M_safe : ℝ := max (max (|u 0|) (|u 1|)) (3 / 2)
    let lam : ℝ := r_tgt / r_safe
    let c_sc : ℝ := (2 + lam * (M_safe - 2)) / M_safe
    BraidClosure.mkR3 (c_sc * u 0) (c_sc * u 1) (lam * u 2)

  have hCont_clamp_s : ∀ u : R3, Continuous (fun s : ℝ => radialClamp s u) := by
    intro u
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [radialClamp, BraidClosure.mkR3]
    · exact (((continuous_const.add ((continuous_id.div_const _).mul continuous_const)).div_const
        _).mul continuous_const)
    · exact (((continuous_const.add ((continuous_id.div_const _).mul continuous_const)).div_const
        _).mul continuous_const)
    · exact (continuous_id.div_const _).mul continuous_const

  have hClamp_props : ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
        plTorusDist (radialClamp r_tgt u) = r_tgt ∧
        (plTorusDist u = r_tgt → radialClamp r_tgt u = u) := by
    intro r_tgt ⟨hr_lo, hr_hi⟩ u ⟨hu_lo, hu_hi⟩
    let M : ℝ := max (|u 0|) (|u 1|)
    have hM_sub : |M - 2| ≤ plTorusDist u := le_max_left _ _
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_sub).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hr_pos : 0 < plTorusDist u := by linarith
    have hr_ne : plTorusDist u ≠ 0 := ne_of_gt hr_pos
    have hr_safe : max (plTorusDist u) (1 / 4) = plTorusDist u := max_eq_left hu_lo
    have hM_safe : max M (3 / 2) = M := max_eq_left hM_lo
    let lam : ℝ := r_tgt / plTorusDist u
    have hlam_pos : 0 < lam := div_pos (by linarith) hr_pos
    have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
    have hprod_lo : -r_tgt ≤ lam * (M - 2) := by
      have h1 : -(plTorusDist u) ≤ M - 2 := (abs_le.mp hM_sub).1
      have h2 : lam * -(plTorusDist u) ≤ lam * (M - 2) :=
        mul_le_mul_of_nonneg_left h1 hlam_nonneg
      have h3 : lam * -(plTorusDist u) = -r_tgt := by
        dsimp only [lam]
        field_simp [hr_ne]
      linarith
    have hnum_pos : 0 < 2 + lam * (M - 2) := by linarith
    let c_sc : ℝ := (2 + lam * (M - 2)) / M
    have hc_pos : 0 < c_sc := div_pos hnum_pos hM_pos
    have hc_nonneg : 0 ≤ c_sc := le_of_lt hc_pos
    have hrc0 : (radialClamp r_tgt u) 0 = c_sc * u 0 := by
      dsimp only [radialClamp, c_sc, lam, M]
      rw [hr_safe, hM_safe]
      dsimp [BraidClosure.mkR3, M]
    have hrc1 : (radialClamp r_tgt u) 1 = c_sc * u 1 := by
      dsimp only [radialClamp, c_sc, lam, M]
      rw [hr_safe, hM_safe]
      dsimp [BraidClosure.mkR3, M]
    have hrc2 : (radialClamp r_tgt u) 2 = lam * u 2 := by
      dsimp only [radialClamp, lam]
      rw [hr_safe]
      simp [BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · have hmax_c : max (|c_sc * u 0|) (|c_sc * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c_sc, M]
        exact div_mul_cancel₀ _ hM_ne
      dsimp only [plTorusDist]
      rw [hrc0, hrc1, hrc2, hmax_c,
        show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg]
      change lam * plTorusDist u = r_tgt
      dsimp only [lam]
      exact div_mul_cancel₀ _ hr_ne
    · intro hEq_r
      have hlam_one : lam = 1 := by
        dsimp only [lam]
        rw [← hEq_r, div_self hr_ne]
      have hc_one : c_sc = 1 := by
        dsimp only [c_sc]
        rw [hlam_one, show 2 + 1 * (M - 2) = M by ring, div_self hM_ne]
      ext i
      fin_cases i
      · change (radialClamp r_tgt u) 0 = u 0
        rw [hrc0, hc_one, one_mul]
      · change (radialClamp r_tgt u) 1 = u 1
        rw [hrc1, hc_one, one_mul]
      · change (radialClamp r_tgt u) 2 = u 2
        rw [hrc2, hlam_one, one_mul]

  let U_int : Set R3 :=
    {y : R3 | y ∈ W ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂}

  have hOinNin_sub_W : O_in \ N_in ⊆ W := by
    rw [← hInt_W]
    exact interior_subset
  have hOpen_OinNin : IsOpen (O_in \ N_in) := by
    rw [← hInt_W]
    exact isOpen_interior

  have hOpen_Uint : IsOpen U_int := by
    have hEq : U_int = (O_in \ N_in) ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ioo r₁ r₂ := by
      ext y
      constructor
      · rintro ⟨hyW, hr1, hr2⟩
        have hy_mid : y ∈ annSubShell V_out O_sub Φ_col :=
          ⟨hyW, by linarith, by linarith⟩
        exact ⟨hSub_mid hy_mid, hr1, hr2⟩
      · rintro ⟨hyO, hr1, hr2⟩
        exact ⟨hOinNin_sub_W hyO, hr1, hr2⟩
    rw [hEq]
    exact (hCont_rΦ.mono hOinNin_sub_W).isOpen_inter_preimage hOpen_OinNin isOpen_Ioo

  have hUint_sub_Wcore : U_int ⊆ W_core :=
    fun _ hy => ⟨hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2⟩
  have hUint_sub_int : U_int ⊆ interior W_core :=
    interior_maximal hUint_sub_Wcore hOpen_Uint

  let g_in : R3 → ℝ → R3 := fun y s => β_in (radialClamp s (Φ_col y))
  let g_out : R3 → ℝ → R3 := fun y s => β_out (radialClamp s (Φ_col y))

  have hGin_props : ∀ y ∈ W,
      ContinuousAt (g_in y) r₁ ∧
      (∀ s ∈ Set.Icc (1 / 4 : ℝ) (5 / 16),
        g_in y s ∈ W ∧ plTorusDist (Φ_col (g_in y s)) = s) ∧
      (plTorusDist (Φ_col y) = r₁ → g_in y r₁ = y) := by
    intro y hyW
    have hu_sh : Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol hyW
    have hMaps_s : Set.MapsTo (fun s : ℝ => radialClamp s (Φ_col y))
        (Set.Icc (1 / 4 : ℝ) (5 / 16)) (plTorusShell (1 / 4) (5 / 16)) := by
      intro s hs
      have hd := (hClamp_props s ⟨hs.1, by linarith [hs.2]⟩ (Φ_col y) hu_sh).1
      exact ⟨by rw [hd]; exact hs.1, by rw [hd]; exact hs.2⟩
    have hContOn_gin : ContinuousOn (g_in y) (Set.Icc (1 / 4 : ℝ) (5 / 16)) :=
      hCont_βin.comp (hCont_clamp_s (Φ_col y)).continuousOn hMaps_s
    refine ⟨hContOn_gin.continuousAt (Icc_mem_nhds hr₁_gt_14 hr₁_lt_516), ?_, ?_⟩
    · intro s hs
      have hw_sh := hMaps_s hs
      have hd := (hClamp_props s ⟨hs.1, by linarith [hs.2]⟩ (Φ_col y) hu_sh).1
      exact ⟨hMaps_βin hw_sh, by dsimp only [g_in]; rw [hInv_βin _ hw_sh, hd]⟩
    · intro hr_eq
      have hclamp_id := (hClamp_props r₁ hr₁_Icc (Φ_col y) hu_sh).2 hr_eq
      have hβ_id := (hStrict_in y hyW (by linarith)).2
      dsimp only [g_in]
      rw [hclamp_id, hβ_id]

  have hGout_props : ∀ y ∈ W,
      ContinuousAt (g_out y) r₂ ∧
      (∀ s ∈ Set.Icc (7 / 16 : ℝ) (1 / 2),
        g_out y s ∈ W ∧ plTorusDist (Φ_col (g_out y s)) = s) ∧
      (plTorusDist (Φ_col y) = r₂ → g_out y r₂ = y) := by
    intro y hyW
    have hu_sh : Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol hyW
    have hMaps_s : Set.MapsTo (fun s : ℝ => radialClamp s (Φ_col y))
        (Set.Icc (7 / 16 : ℝ) (1 / 2)) (plTorusShell (7 / 16) (1 / 2)) := by
      intro s hs
      have hd := (hClamp_props s ⟨by linarith [hs.1], hs.2⟩ (Φ_col y) hu_sh).1
      exact ⟨by rw [hd]; exact hs.1, by rw [hd]; exact hs.2⟩
    have hContOn_gout : ContinuousOn (g_out y) (Set.Icc (7 / 16 : ℝ) (1 / 2)) :=
      hCont_βout.comp (hCont_clamp_s (Φ_col y)).continuousOn hMaps_s
    refine ⟨hContOn_gout.continuousAt (Icc_mem_nhds h716_lt_r₂ hr₂_lt_12), ?_, ?_⟩
    · intro s hs
      have hw_sh := hMaps_s hs
      have hd := (hClamp_props s ⟨by linarith [hs.1], hs.2⟩ (Φ_col y) hu_sh).1
      exact ⟨hMaps_βout hw_sh, by dsimp only [g_out]; rw [hInv_βout _ hw_sh, hd]⟩
    · intro hr_eq
      have hclamp_id := (hClamp_props r₂ hr₂_Icc (Φ_col y) hu_sh).2 hr_eq
      have hβ_id := (hStrict_out y hyW (by linarith)).2
      dsimp only [g_out]
      rw [hclamp_id, hβ_id]

  have hInt_Wcore : interior W_core = U_int := by
    refine Set.Subset.antisymm ?_ hUint_sub_int
    intro y hy_int
    obtain ⟨hyW, hr1_le, hr2_le⟩ := interior_subset hy_int
    refine ⟨hyW, ?_, ?_⟩
    · rcases lt_or_eq_of_le hr1_le with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨hContAt_in, hStep_in, hId_in⟩ := hGin_props y hyW
        have hy_gin : g_in y r₁ ∈ interior W_core := by
          rw [hId_in heq.symm]
          exact hy_int
        obtain ⟨ε_s, hε_pos, hBall⟩ :=
          Metric.mem_nhds_iff.mp (hContAt_in.preimage_mem_nhds (isOpen_interior.mem_nhds hy_gin))
        let s₀ : ℝ := max (1 / 4 : ℝ) (r₁ - ε_s / 2)
        have hs₀_ge : (1 / 4 : ℝ) ≤ s₀ := le_max_left _ _
        have hs₀_ge_sub : r₁ - ε_s / 2 ≤ s₀ := le_max_right _ _
        have hs₀_lt_r₁ : s₀ < r₁ := max_lt hr₁_gt_14 (by linarith)
        have hs₀_Icc : s₀ ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := ⟨hs₀_ge, by linarith⟩
        have hs₀_ball : s₀ ∈ Metric.ball r₁ ε_s := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith
        have hg_core : g_in y s₀ ∈ W_core := interior_subset (hBall hs₀_ball)
        have hd_s₀ := (hStep_in s₀ hs₀_Icc).2
        linarith [hg_core.2.1]
    · rcases lt_or_eq_of_le hr2_le with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨hContAt_out, hStep_out, hId_out⟩ := hGout_props y hyW
        have hy_gout : g_out y r₂ ∈ interior W_core := by
          rw [hId_out heq]
          exact hy_int
        obtain ⟨ε_s, hε_pos, hBall⟩ :=
          Metric.mem_nhds_iff.mp (hContAt_out.preimage_mem_nhds (isOpen_interior.mem_nhds hy_gout))
        let s₀ : ℝ := min (1 / 2 : ℝ) (r₂ + ε_s / 2)
        have hs₀_le : s₀ ≤ 1 / 2 := min_le_left _ _
        have hs₀_le_add : s₀ ≤ r₂ + ε_s / 2 := min_le_right _ _
        have hr₂_lt_s₀ : r₂ < s₀ := lt_min hr₂_lt_12 (by linarith)
        have hs₀_Icc : s₀ ∈ Set.Icc (7 / 16 : ℝ) (1 / 2) := ⟨by linarith, hs₀_le⟩
        have hs₀_ball : s₀ ∈ Metric.ball r₂ ε_s := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          linarith
        have hg_core : g_out y s₀ ∈ W_core := interior_subset (hBall hs₀_ball)
        have hd_s₀ := (hStep_out s₀ hs₀_Icc).2
        linarith [hg_core.2.2]

  have hReg_Wcore : closure (interior W_core) = W_core := by
    refine Set.Subset.antisymm (closure_minimal interior_subset hClosed_Wcore) ?_
    rintro y ⟨hyW, hr1_le, hr2_le⟩
    rcases lt_or_eq_of_le hr1_le with hr1_lt | hr1_eq
    · rcases lt_or_eq_of_le hr2_le with hr2_lt | hr2_eq
      · exact subset_closure (hUint_sub_int ⟨hyW, hr1_lt, hr2_lt⟩)
      · rw [mem_closure_iff]
        intro O hOpen_O hyO
        obtain ⟨hContAt_out, hStep_out, hId_out⟩ := hGout_props y hyW
        have hy_gout : g_out y r₂ ∈ O := by
          rw [hId_out hr2_eq]
          exact hyO
        obtain ⟨δ, hδ_open, hBall⟩ :=
          Metric.mem_nhds_iff.mp (hContAt_out.preimage_mem_nhds (hOpen_O.mem_nhds hy_gout))
        let s₂ : ℝ := max r₂' (r₂ - δ / 2)
        have hs₂_ge : r₂' ≤ s₂ := le_max_left _ _
        have hs₂_ge_sub : r₂ - δ / 2 ≤ s₂ := le_max_right _ _
        have hs₂_lt_r₂ : s₂ < r₂ := max_lt hr₂'_r₂ (by linarith)
        have hs₂_Icc : s₂ ∈ Set.Icc (7 / 16 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
        have hs₂_ball : s₂ ∈ Metric.ball r₂ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith
        obtain ⟨hg_W, hg_d⟩ := hStep_out s₂ hs₂_Icc
        have hg_U : g_out y s₂ ∈ U_int :=
          ⟨hg_W, by rw [hg_d]; linarith, by rw [hg_d]; exact hs₂_lt_r₂⟩
        exact ⟨g_out y s₂, hBall hs₂_ball, hUint_sub_int hg_U⟩
    · rw [mem_closure_iff]
      intro O hOpen_O hyO
      obtain ⟨hContAt_in, hStep_in, hId_in⟩ := hGin_props y hyW
      have hy_gin : g_in y r₁ ∈ O := by
        rw [hId_in hr1_eq.symm]
        exact hyO
      obtain ⟨δ, hδ_open, hBall⟩ :=
        Metric.mem_nhds_iff.mp (hContAt_in.preimage_mem_nhds (hOpen_O.mem_nhds hy_gin))
      let s₁ : ℝ := min r₁' (r₁ + δ / 2)
      have hs₁_le : s₁ ≤ r₁' := min_le_left _ _
      have hs₁_le_add : s₁ ≤ r₁ + δ / 2 := min_le_right _ _
      have hr₁_lt_s₁ : r₁ < s₁ := lt_min hr₁_r₁' (by linarith)
      have hs₁_Icc : s₁ ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := ⟨by linarith, by linarith⟩
      have hs₁_ball : s₁ ∈ Metric.ball r₁ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith
      obtain ⟨hg_W, hg_d⟩ := hStep_in s₁ hs₁_Icc
      have hg_U : g_in y s₁ ∈ U_int :=
        ⟨hg_W, by rw [hg_d]; exact hr₁_lt_s₁, by rw [hg_d]; linarith⟩
      exact ⟨g_in y s₁, hBall hs₁_ball, hUint_sub_int hg_U⟩

  exact ⟨hF_ne, hF_conn, R_box, cells_βin, cells_βout,
    hR_pos, hW_sub_box, hComp_Wcore, hReg_Wcore, hInt_Wcore,
    hPart_βin, hDet_βin, hPart_βout, hDet_βout, hRightInv_Wcore⟩


theorem csus_ct_collar_plane_slice_and_subbands : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      (∀ r₁ r₂ : ℝ, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r₁ r₂ ∧
        ∀ u ∈ planarFrame c r₁ r₂, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
      (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrameBdry c r)) →
    (∀ (p₀ p₁ p₂ : R3) (c r_c : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      (let U := convexHull ℝ ({p₀, p₁, p₂} : Set R3)
       (∀ u ∈ U, u 1 = c) →
       ((∀ u ∈ U, u 0 ≤ 2) ∨ (∀ u ∈ U, 2 ≤ u 0)) →
       ((∀ u ∈ U, u 2 ≤ 0) ∨ (∀ u ∈ U, 0 ≤ u 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ u 2) ∨ (∀ u ∈ U, u 2 ≤ u 0 - 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ -(u 2)) ∨ (∀ u ∈ U, -(u 2) ≤ u 0 - 2)) →
       ¬ (∀ u ∈ U, max (|u 0 - 2|) (|u 2|) = r_c))) →
    (∀ c r : ℝ, 0 < r →
      ∀ u_v ∈ planarFrameBdry c r,
        ∃ d₁ d₂ : R3, ∀ w : R3, w ≠ u_v →
          segment ℝ u_v w ⊆ planarFrameBdry c r →
          ∃ s : ℝ, 0 < s ∧ (w - u_v = s • d₁ ∨ w - u_v = s • d₂)) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    (∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
      IsOrientedTriSurf2 S →
      (∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂)) →
      (let S_lo := S.filter (fun t => P t)
       let S_hi := S.filter (fun t => !P t)
       IsOrientedTriSurf2 S_lo ∧
       IsOrientedTriSurf2 S_hi ∧
       annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
       (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
         ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
         (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
         (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo)))) →
    (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      Continuous (fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∧
      ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
          0 ≤ u 0 → u 1 = c →
          0 ≤ (sliceClamp r_tgt c u) 0 ∧
          (sliceClamp r_tgt c u) 1 = c ∧
          sliceClamp r_tgt c u ∈ planarFrameBdry c r_tgt ∧
          plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
          (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u)) →
    ∀ (V_out O_sub : Set R3) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ : ℝ) (K : List AnnTri3),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      K ≠ [] →
      IsOrientedTriSurf2 K →
      annSurfCarrier K ⊆ annSubShell V_out O_sub Φ_col →
      annBdryCarrier K =
        (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
        (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}) →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      (let r_b := csus_rB r₁' δ_col
       let r_c := csus_rC r₂' δ_col
       ∃ K_raw K_in K_out : List AnnTri3,
         K_raw ≠ [] ∧
         K_in ≠ [] ∧
         K_out ≠ [] ∧
         IsOrientedTriSurf2 K_raw ∧
         IsOrientedTriSurf2 K_in ∧
         IsOrientedTriSurf2 K_out ∧
         annSurfCarrier K_raw =
           {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ∧
         annBdryCarrier K_raw =
           (β_in '' planarFrameBdry c r₁) ∪ (β_out '' planarFrameBdry c r₂) ∧
         annNegTwoChi K_raw = annNegTwoChi K ∧
         annSurfCarrier K_in = β_in '' planarFrame c r₁ r_b ∧
         annSurfCarrier K_out = β_out '' planarFrame c r_c r₂ ∧
         (∀ t : AnnTri3, t ∈ K_in ↔ (t ∈ K_raw ∧ ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_b)) ∧
         (∀ t : AnnTri3, t ∈ K_out ↔ (t ∈ K_raw ∧ ∀ y ∈ annTriSet t, r_c ≤ plTorusDist (Φ_col y))) ∧
         (∀ t ∈ K_raw,
           (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) ∧
           (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet t)) ∧
           r₁ < plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) ∧
           plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) < r₂ ∧
           ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_b) ∨
            (∀ y ∈ annTriSet t, r_b ≤ plTorusDist (Φ_col y))) ∧
           ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_c) ∨
            (∀ y ∈ annTriSet t, r_c ≤ plTorusDist (Φ_col y))) ∧
           ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
            (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
           ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
            (∀ y ∈ annTriSet t, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2))) ∧
         (∀ e ∈ annBdryEdges K_raw,
           (Φ_col e.1 ∈ planarFrameBdry c r₁ ∧ Φ_col e.2 ∈ planarFrameBdry c r₁ ∧
             e ∈ annBdryEdges K_in) ∨
           (Φ_col e.1 ∈ planarFrameBdry c r₂ ∧ Φ_col e.2 ∈ planarFrameBdry c r₂ ∧
             e ∈ annBdryEdges K_out)) ∧
         (∀ e ∈ annBdryEdges K_in,
           (e ∈ annBdryEdges K_raw ∧ Φ_col e.1 ∈ planarFrameBdry c r₁ ∧
             Φ_col e.2 ∈ planarFrameBdry c r₁) ∨
           (Φ_col e.1 ∈ planarFrameBdry c r_b ∧ Φ_col e.2 ∈ planarFrameBdry c r_b)) ∧
         (∀ e ∈ annBdryEdges K_out,
           (e ∈ annBdryEdges K_raw ∧ Φ_col e.1 ∈ planarFrameBdry c r₂ ∧
             Φ_col e.2 ∈ planarFrameBdry c r₂) ∨
           (Φ_col e.1 ∈ planarFrameBdry c r_c ∧ Φ_col e.2 ∈ planarFrameBdry c r_c))) :=
by
  classical
  intro hPF_eq hPF_nonconst hPF_germs hCut hPFrame hInjAff hPartSurf hSliceClamp
    V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
    hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hK_ne hK_surf2 hK_sub hK_bdry hCol_out hCol_in
    hCont_βout hCont_βin hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
  dsimp only

  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  let r_buf_in : ℝ := (r_b + (39 / 128 + δ_col)) / 2
  let r_buf_out : ℝ := ((57 / 128 - δ_col) + r_c) / 2
  let W : Set R3 := V_out \ O_sub

  
  have hr₁_lt_rb : r₁ < r_b := by dsimp [r_b, csus_rB]; linarith
  have hrb_lt_bufin : r_b < r_buf_in := by dsimp [r_b, r_buf_in, csus_rB]; linarith
  have hbufin_lt_col : r_buf_in < 39 / 128 + δ_col := by dsimp [r_b, r_buf_in, csus_rB]; linarith
  have hcol_in_lt_516 : 39 / 128 + δ_col < 5 / 16 := by linarith
  have h716_lt_col_out : 7 / 16 < 57 / 128 - δ_col := by linarith
  have hcol_lt_bufout : 57 / 128 - δ_col < r_buf_out := by dsimp [r_c, r_buf_out, csus_rC]; linarith
  have hbufout_lt_rc : r_buf_out < r_c := by dsimp [r_c, r_buf_out, csus_rC]; linarith
  have hrc_lt_r₂ : r_c < r₂ := by dsimp [r_c, csus_rC]; linarith

  
  have hThreeDistinctEq : ∀ (p₀ p₁ p₂ x v x' : R3),
      x ≠ v → x' ≠ v → x ≠ x' →
      x ∈ ({p₀, p₁, p₂} : Set R3) →
      v ∈ ({p₀, p₁, p₂} : Set R3) →
      x' ∈ ({p₀, p₁, p₂} : Set R3) →
      ({p₀, p₁, p₂} : Set R3) = insert x {v, x'} := by
    have hNo3In2 : ∀ (a b x v x' : R3),
        x ≠ v → x' ≠ v → x ≠ x' →
        x ∈ ({a, b} : Set R3) → v ∈ ({a, b} : Set R3) → x' ∈ ({a, b} : Set R3) → False := by
      intro a b x v x' hxv hx'v hxx' hx hv hx'
      rcases hx with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hx' with rfl | rfl
      · exact hxv rfl
      · exact hxv rfl
      · exact hxx' rfl
      · exact hx'v rfl
      · exact hx'v rfl
      · exact hxx' rfl
      · exact hxv rfl
      · exact hxv rfl
    intro p₀ p₁ p₂ x v x' hxv hx'v hxx' hx hv hx'
    ext z
    constructor
    · intro hz
      by_contra hz_not
      have hx_ne : x ≠ z := fun h => hz_not (h ▸ Set.mem_insert x {v, x'})
      have hv_ne : v ≠ z := fun h => hz_not (h ▸ Set.mem_insert_of_mem x (Or.inl rfl))
      have hx'_ne : x' ≠ z := fun h => hz_not (h ▸ Set.mem_insert_of_mem x (Or.inr rfl))
      rcases hz with rfl | rfl | rfl
      · refine hNo3In2 p₁ p₂ x v x' hxv hx'v hxx' ?_ ?_ ?_
        · rcases hx with rfl | h; exact absurd rfl hx_ne; exact h
        · rcases hv with rfl | h; exact absurd rfl hv_ne; exact h
        · rcases hx' with rfl | h; exact absurd rfl hx'_ne; exact h
      · refine hNo3In2 p₀ p₂ x v x' hxv hx'v hxx' ?_ ?_ ?_
        · rcases hx with h | rfl | h; exact Or.inl h; exact absurd rfl hx_ne; exact Or.inr h
        · rcases hv with h | rfl | h; exact Or.inl h; exact absurd rfl hv_ne; exact Or.inr h
        · rcases hx' with h | rfl | h; exact Or.inl h; exact absurd rfl hx'_ne; exact Or.inr h
      · refine hNo3In2 p₀ p₁ x v x' hxv hx'v hxx' ?_ ?_ ?_
        · rcases hx with h | h | rfl; exact Or.inl h; exact Or.inr h; exact absurd rfl hx_ne
        · rcases hv with h | h | rfl; exact Or.inl h; exact Or.inr h; exact absurd rfl hv_ne
        · rcases hx' with h | h | rfl; exact Or.inl h; exact Or.inr h; exact absurd rfl hx'_ne
    · rintro (rfl | rfl | rfl)
      · exact hx
      · exact hv
      · exact hx'

  have hAffDecompVec : ∀ (M : R3 →ᵃ[ℝ] R3) (x : R3), M x = M.linear x + M 0 := by
    intro M x
    calc M x = M (x +ᵥ (0 : R3)) := by rw [vadd_eq_add, add_zero]
      _ = M.linear x +ᵥ M 0 := M.map_vadd 0 x
      _ = M.linear x + M 0 := vadd_eq_add _ _

  have hAffDecompReal : ∀ (g : R3 →ᵃ[ℝ] ℝ) (x : R3), g x = g.linear x + g 0 := by
    intro g x
    calc g x = g (x +ᵥ (0 : R3)) := by rw [vadd_eq_add, add_zero]
      _ = g.linear x +ᵥ g 0 := g.map_vadd 0 x
      _ = g.linear x + g 0 := vadd_eq_add _ _

  have hAffCombVec : ∀ (M : R3 →ᵃ[ℝ] R3) (x z : R3) (α γ : ℝ), α + γ = 1 →
      M (α • x + γ • z) = α • M x + γ • M z := by
    intro M x z α γ hαγ
    rw [hAffDecompVec M (α • x + γ • z), map_add, map_smul, map_smul,
      hAffDecompVec M x, hAffDecompVec M z, smul_add, smul_add]
    calc α • M.linear x + γ • M.linear z + M 0
        = α • M.linear x + γ • M.linear z + (1 : ℝ) • M 0 := by rw [one_smul]
      _ = α • M.linear x + γ • M.linear z + (α + γ) • M 0 := by rw [hαγ]
      _ = (α • M.linear x + α • M 0) + (γ • M.linear z + γ • M 0) := by
          rw [add_smul]; abel

  have hAffNonColl : ∀ (p₀ p₁ p₂ : R3) (A : R3 →ᵃ[ℝ] R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      Set.InjOn A (convexHull ℝ ({p₀, p₁, p₂} : Set R3)) →
      ¬ Collinear ℝ ({A p₀, A p₁, A p₂} : Set R3) := by
    have hStep : ∀ (a b c_pt u₀ v : R3) (ra rb rc : ℝ) (A : R3 →ᵃ[ℝ] R3),
        A a = ra • v +ᵥ u₀ → A b = rb • v +ᵥ u₀ → A c_pt = rc • v +ᵥ u₀ →
        ra ≤ rb → rb ≤ rc →
        Set.InjOn A (convexHull ℝ ({a, b, c_pt} : Set R3)) →
        Collinear ℝ ({a, b, c_pt} : Set R3) := by
      intro a b c_pt u₀ v ra rb rc A ha hb hc h_ab h_bc hInj
      have ha_mem : a ∈ convexHull ℝ ({a, b, c_pt} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ convexHull ℝ ({a, b, c_pt} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hc_mem : c_pt ∈ convexHull ℝ ({a, b, c_pt} : Set R3) := subset_convexHull ℝ _ (by simp)
      rcases lt_or_eq_of_le (le_trans h_ab h_bc) with hlt | heq
      · let θ : ℝ := (rb - ra) / (rc - ra)
        have hpos : 0 < rc - ra := sub_pos.mpr hlt
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h_ab) (le_of_lt hpos)
        have h1θ0 : 0 ≤ 1 - θ := by
          have hle1 : θ ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right h_bc ra)
          linarith
        let m : R3 := (1 - θ) • a + θ • c_pt
        have hm_mem : m ∈ convexHull ℝ ({a, b, c_pt} : Set R3) :=
          convex_convexHull ℝ _ ha_mem hc_mem h1θ0 hθ0 (by ring)
        have hAm : A m = A b := by
          rw [hAffCombVec A a c_pt (1 - θ) θ (by ring), ha, hc, hb,
            vadd_eq_add, vadd_eq_add, vadd_eq_add]
          have hcomb : (1 - θ) * ra + θ * rc = rb := by
            dsimp [θ]
            have hne : rc - ra ≠ 0 := ne_of_gt hpos
            field_simp [hne]
            ring
          calc (1 - θ) • (ra • v + u₀) + θ • (rc • v + u₀)
              = ((1 - θ) * ra + θ * rc) • v + ((1 - θ) + θ) • u₀ := by
                rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]
                abel
            _ = rb • v + u₀ := by rw [hcomb, show (1 - θ) + θ = 1 by ring, one_smul]
        have hmb : m = b := hInj hm_mem hb_mem hAm
        have hb_seg : b ∈ convexHull ℝ ({a, c_pt} : Set R3) := by
          rw [← hmb]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) h1θ0 hθ0 (by ring)
        have hb_span : b ∈ affineSpan ℝ ({a, c_pt} : Set R3) :=
          convexHull_subset_affineSpan _ hb_seg
        have hSetEq : ({a, b, c_pt} : Set R3) = insert b {a, c_pt} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hSetEq]
        exact (collinear_insert_iff_of_mem_affineSpan hb_span).mpr (collinear_pair ℝ a c_pt)
      · have hr_ab : ra = rb := le_antisymm h_ab (by linarith)
        have hAab : A a = A b := by rw [ha, hb, hr_ab]
        have hab : a = b := hInj ha_mem hb_mem hAab
        have hSetEq : ({a, b, c_pt} : Set R3) = {a, c_pt} := by
          rw [hab]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hSetEq]
        exact collinear_pair ℝ a c_pt
    intro p₀ p₁ p₂ A hNonColl hInj hCollA
    apply hNonColl
    obtain ⟨u₀, v, hLine⟩ :=
      (collinear_iff_exists_forall_eq_smul_vadd ({A p₀, A p₁, A p₂} : Set R3)).mp hCollA
    obtain ⟨q₀, hq₀⟩ := hLine (A p₀) (by simp)
    obtain ⟨q₁, hq₁⟩ := hLine (A p₁) (by simp)
    obtain ⟨q₂, hq₂⟩ := hLine (A p₂) (by simp)
    have hPerm : ∀ (a b c_pt : R3),
        ({a, b, c_pt} : Set R3) = {p₀, p₁, p₂} →
        (Collinear ℝ ({a, b, c_pt} : Set R3) → Collinear ℝ ({p₀, p₁, p₂} : Set R3)) ∧
        Set.InjOn A (convexHull ℝ ({a, b, c_pt} : Set R3)) := by
      intro a b c_pt hEq
      rw [hEq]
      exact ⟨id, hInj⟩
    rcases le_total q₀ q₁ with h01 | h10
    · rcases le_total q₁ q₂ with h12 | h21
      · exact hStep p₀ p₁ p₂ u₀ v q₀ q₁ q₂ A hq₀ hq₁ hq₂ h01 h12 hInj
      · rcases le_total q₀ q₂ with h02 | h20
        · have hP := hPerm p₀ p₂ p₁ (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          exact hP.1 (hStep p₀ p₂ p₁ u₀ v q₀ q₂ q₁ A hq₀ hq₂ hq₁ h02 h21 hP.2)
        · have hP := hPerm p₂ p₀ p₁ (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          exact hP.1 (hStep p₂ p₀ p₁ u₀ v q₂ q₀ q₁ A hq₂ hq₀ hq₁ h20 h01 hP.2)
    · rcases le_total q₀ q₂ with h02 | h20
      · have hP := hPerm p₁ p₀ p₂ (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
        exact hP.1 (hStep p₁ p₀ p₂ u₀ v q₁ q₀ q₂ A hq₁ hq₀ hq₂ h10 h02 hP.2)
      · rcases le_total q₁ q₂ with h12 | h21
        · have hP := hPerm p₁ p₂ p₀ (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          exact hP.1 (hStep p₁ p₂ p₀ u₀ v q₁ q₂ q₀ A hq₁ hq₂ hq₀ h12 h20 hP.2)
        · have hP := hPerm p₂ p₁ p₀ (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          exact hP.1 (hStep p₂ p₁ p₀ u₀ v q₂ q₁ q₀ A hq₂ hq₁ hq₀ h21 h10 hP.2)

  have hAffCombReal : ∀ (g : R3 →ᵃ[ℝ] ℝ) (x z : R3) (α γ : ℝ), α + γ = 1 →
      g (α • x + γ • z) = α * g x + γ * g z := by
    intro g x z α γ hαγ
    rw [hAffDecompReal g (α • x + γ • z), map_add, map_smul, map_smul,
      hAffDecompReal g x, hAffDecompReal g z, smul_eq_mul, smul_eq_mul]
    calc α * g.linear x + γ * g.linear z + g 0
        = α * g.linear x + γ * g.linear z + (α + γ) * g 0 := by rw [hαγ, one_mul]
      _ = α * (g.linear x + g 0) + γ * (g.linear z + g 0) := by ring

  have hAffCentReal : ∀ (g : R3 →ᵃ[ℝ] ℝ) (t : AnnTri3),
      g ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)) = (1 / 3 : ℝ) * (g t.1 + g t.2.1 + g t.2.2) := by
    intro g t
    rw [hAffDecompReal g ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)), map_smul, map_add, map_add,
      smul_eq_mul, hAffDecompReal g t.1, hAffDecompReal g t.2.1, hAffDecompReal g t.2.2]
    ring

  have hTriCentMem : ∀ t : AnnTri3, (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2) ∈ annTriSet t := by
    intro t
    have hConv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hp0 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hp1 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hp2 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm : (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 ∈ annTriSet t :=
      hConv hp0 hp1 (by norm_num) (by norm_num) (by norm_num)
    have hEq : (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2) =
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 := by
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul]
      norm_num [add_assoc]
    rw [hEq]
    exact hConv hm hp2 (by norm_num) (by norm_num) (by norm_num)

  have hMemVerts : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro L v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  have hDirEdgeTri : ∀ (L : List AnnTri3) {e : R3 × R3},
      e ∈ annDirEdges L →
      ∃ t ∈ L, e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ∧
        e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro L e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_mem⟩
    have h12 : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
      rcases he_mem with rfl | rfl | rfl <;> simp
    have hseg : segment ℝ e.1 e.2 ⊆ annTriSet t := by
      rintro z ⟨α, γ, hα, hγ, hαγ, rfl⟩
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ h12.1) (subset_convexHull ℝ _ h12.2) hα hγ hαγ
    exact ⟨t, ht, he_mem, h12.1, h12.2, hseg⟩

  have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEq : annSurfCarrier [] = (∅ : Set R3) := by ext y; simp [annSurfCarrier]
      rw [hEq]; exact isClosed_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hEq]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed.union ih

  
  
  
  have hFrameNonempty : ∀ a₁ b₁ : ℝ, 1 / 4 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 / 2 →
      (planarFrame c a₁ b₁).Nonempty := by
    intro a₁ b₁ ha₁ hab hb₁
    let u_w : R3 := BraidClosure.mkR3 (2 + a₁) c a₁
    refine ⟨u_w, ?_⟩
    rw [← ((hPF_eq c hc_Ioo).1 a₁ b₁ ha₁ hab hb₁).1]
    have hu0 : u_w 0 = 2 + a₁ := by simp [u_w, BraidClosure.mkR3]
    have hu1 : u_w 1 = c := by simp [u_w, BraidClosure.mkR3]
    have hu2 : u_w 2 = a₁ := by simp [u_w, BraidClosure.mkR3]
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc_Ioo.1, hc_Ioo.2⟩
    have ha₁_nonneg : 0 ≤ a₁ := by linarith
    have h2a₁_nonneg : 0 ≤ 2 + a₁ := by linarith
    have hmax01 : max (|u_w 0|) (|u_w 1|) = 2 + a₁ := by
      rw [hu0, hu1, abs_of_nonneg h2a₁_nonneg]
      exact max_eq_left (by linarith)
    have hdist : plTorusDist u_w = a₁ := by
      dsimp [plTorusDist]
      rw [hmax01, hu2, show 2 + a₁ - 2 = a₁ by ring, abs_of_nonneg ha₁_nonneg, max_self]
    exact ⟨⟨by rw [hdist], by rw [hdist]; exact hab⟩, by rw [hu0]; linarith, hu1⟩

  have hBdryDist : ∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
      ∀ u ∈ planarFrameBdry c r, plTorusDist u = r ∧ 0 ≤ u 0 ∧ u 1 = c := by
    intro r hr1 hr2 u hu
    rw [← (hPF_eq c hc_Ioo).2 r hr1 hr2] at hu
    exact hu

  have hBdryRad : ∀ (β : R3 → R3) (r_sh1 r_sh2 r : ℝ),
      1 / 4 ≤ r_sh1 → r_sh1 ≤ r → r ≤ r_sh2 → r_sh2 ≤ 1 / 2 →
      (∀ u ∈ plTorusShell r_sh1 r_sh2, Φ_col (β u) = u) →
      ∀ y ∈ β '' planarFrameBdry c r, plTorusDist (Φ_col y) = r := by
    intro β r_sh1 r_sh2 r hsh1 hr1 hr2 hsh2 hInv y hy
    rcases hy with ⟨u, hu, rfl⟩
    obtain ⟨hd, _, _⟩ := hBdryDist r (le_trans hsh1 hr1) (le_trans hr2 hsh2) u hu
    have hu_sh : u ∈ plTorusShell r_sh1 r_sh2 := ⟨by linarith, by linarith⟩
    rw [hInv u hu_sh, hd]

  have hSubBand : ∀ (β : R3 → R3) (X : Set R3) (r_sh1 r_sh2 a₀ b₀ a₁ b₁ : ℝ),
      1 / 4 ≤ r_sh1 → r_sh1 ≤ a₀ → a₀ ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ b₀ → b₀ ≤ r_sh2 → r_sh2 ≤ 1 / 2 →
      (∀ u ∈ plTorusShell r_sh1 r_sh2, Φ_col (β u) = u) →
      {y : R3 | y ∈ X ∧ a₀ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ b₀} =
        β '' {u : R3 | u ∈ plTorusShell a₀ b₀ ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ X ∧ a₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ b₁} =
        β '' planarFrame c a₁ b₁ := by
    intro β X r_sh1 r_sh2 a₀ b₀ a₁ b₁ hsh1 ha₀ ha₀₁ ha₁b₁ hb₁₀ hb₀ hsh2 hInv hBase
    have hPF1 : {u : R3 | u ∈ plTorusShell a₁ b₁ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c a₁ b₁ :=
      ((hPF_eq c hc_Ioo).1 a₁ b₁ (by linarith) ha₁b₁ (by linarith)).1
    rw [← hPF1]
    ext y
    constructor
    · rintro ⟨hyX, hlo, hhi⟩
      have hy0 : y ∈ {z : R3 | z ∈ X ∧ a₀ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ b₀} :=
        ⟨hyX, le_trans ha₀₁ hlo, le_trans hhi hb₁₀⟩
      rw [hBase] at hy0
      rcases hy0 with ⟨u, ⟨hu_sh0, hu0, hu1⟩, rfl⟩
      have hu_sh : u ∈ plTorusShell r_sh1 r_sh2 :=
        ⟨le_trans ha₀ hu_sh0.1, le_trans hu_sh0.2 hb₀⟩
      rw [hInv u hu_sh] at hlo hhi
      exact ⟨u, ⟨⟨hlo, hhi⟩, hu0, hu1⟩, rfl⟩
    · rintro ⟨u, ⟨hu_sh1, hu0, hu1⟩, rfl⟩
      have hu_sh0 : u ∈ plTorusShell a₀ b₀ := ⟨le_trans ha₀₁ hu_sh1.1, le_trans hu_sh1.2 hb₁₀⟩
      have hu_sh : u ∈ plTorusShell r_sh1 r_sh2 :=
        ⟨le_trans ha₀ hu_sh0.1, le_trans hu_sh0.2 hb₀⟩
      have hβu : β u ∈ {z : R3 | z ∈ X ∧ a₀ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ b₀} := by
        rw [hBase]
        exact ⟨u, ⟨hu_sh0, hu0, hu1⟩, rfl⟩
      simp only [Set.mem_setOf_eq]
      rw [hInv u hu_sh]
      exact ⟨hβu.1, hu_sh1.1, hu_sh1.2⟩

  have hCapChi : ∀ (β : R3 → R3) (r_sh1 r_sh2 a₁ b₁ : ℝ) (S_cap : List AnnTri3),
      1 / 4 ≤ r_sh1 → r_sh1 ≤ a₁ → a₁ < b₁ → b₁ ≤ r_sh2 → r_sh2 ≤ 1 / 2 →
      (∀ u ∈ plTorusShell r_sh1 r_sh2, Φ_col (β u) = u) →
      IsOrientedTriSurf2 S_cap →
      (∀ t ∈ S_cap, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) →
      annSurfCarrier S_cap = β '' planarFrame c a₁ b₁ →
      annBdryCarrier S_cap = (β '' planarFrameBdry c a₁) ∪ (β '' planarFrameBdry c b₁) →
      annNegTwoChi S_cap = 0 := by
    intro β r_sh1 r_sh2 a₁ b₁ S_cap hsh1 ha₁ hab hb₁ hsh2 hInv hOri hAff hCarr hBdry
    have hRoundImg : ∀ A : Set R3, A ⊆ plTorusShell r_sh1 r_sh2 → Φ_col '' (β '' A) = A := by
      intro A hA
      ext u
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        rw [hInv w (hA hw)]
        exact hw
      · intro hu
        exact ⟨β u, Set.mem_image_of_mem _ hu, hInv u (hA hu)⟩
    have hPF_sub : planarFrame c a₁ b₁ ⊆ plTorusShell r_sh1 r_sh2 := by
      rw [← ((hPF_eq c hc_Ioo).1 a₁ b₁ (by linarith) (le_of_lt hab) (by linarith)).1]
      rintro u ⟨hu_sh, _, _⟩
      exact ⟨le_trans ha₁ hu_sh.1, le_trans hu_sh.2 hb₁⟩
    have hB1_sub : planarFrameBdry c a₁ ⊆ plTorusShell r_sh1 r_sh2 := by
      intro u hu
      obtain ⟨hd, _, _⟩ := hBdryDist a₁ (by linarith) (by linarith) u hu
      exact ⟨by linarith, by linarith⟩
    have hB2_sub : planarFrameBdry c b₁ ⊆ plTorusShell r_sh1 r_sh2 := by
      intro u hu
      obtain ⟨hd, _, _⟩ := hBdryDist b₁ (by linarith) (by linarith) u hu
      exact ⟨by linarith, by linarith⟩
    have hInj : Set.InjOn Φ_col (annSurfCarrier S_cap) := by
      rw [hCarr]
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
      have h12 : u₁ = u₂ := by
        calc u₁ = Φ_col (β u₁) := (hInv u₁ (hPF_sub hu₁)).symm
          _ = Φ_col (β u₂) := hEq
          _ = u₂ := hInv u₂ (hPF_sub hu₂)
      rw [h12]
    obtain ⟨hOri_T, hCarr_T, hBdry_T, hChi_T⟩ := hInjAff S_cap Φ_col hOri hInj hAff
    rw [hCarr, hRoundImg _ hPF_sub] at hCarr_T
    rw [hBdry, Set.image_union, hRoundImg _ hB1_sub, hRoundImg _ hB2_sub] at hBdry_T
    have hZero := hPFrame c a₁ b₁ (S_cap.map (fun t => (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2)))
      (by linarith) hab hOri_T hCarr_T hBdry_T
    exact hChi_T.symm.trans hZero

  
  
  
  obtain ⟨_hCont_Φ, cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φcol
  let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
    if h : H ∈ cells_Φ then Classical.choose (hAff_Φ H h) else AffineMap.id ℝ R3
  have hA_of_eq : ∀ H ∈ cells_Φ, Set.EqOn Φ_col (A_of H) (polyCellSet H) := by
    intro H hH
    dsimp only [A_of]
    rw [dif_pos hH]
    exact Classical.choose_spec (hAff_Φ H hH)

  have hPullbackIff : ∀ (M : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (y : R3),
      inner ℝ (pullbackPlane3 M q).1 y - (pullbackPlane3 M q).2 = inner ℝ q.1 (M y) - q.2 := by
    intro M q y
    dsimp [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left, hAffDecompVec M y, inner_add_right]
    ring

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInnerE0 : ∀ u : R3, inner ℝ e₀ u = u 0 := by
    intro u; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, BraidClosure.mkR3]
  have hInnerE1 : ∀ u : R3, inner ℝ e₁ u = u 1 := by
    intro u; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
  have hInnerE2 : ∀ u : R3, inner ℝ e₂ u = u 2 := by
    intro u; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₂, BraidClosure.mkR3]

  let cmpPlanes : List (R3 × ℝ) → List (R3 × ℝ) → List (R3 × ℝ) :=
    fun L₁ L₂ => L₁.flatMap (fun b₁ => L₂.map (fun b₂ => (b₁.1 - b₂.1, b₂.2 - b₁.2)))

  have hMaxResolve : ∀ (U : Set R3) (f₁ f₂ : R3 → ℝ) (L₁ L₂ : List (R3 × ℝ)),
      (∃ b₁ ∈ L₁, ∀ u ∈ U, f₁ u = inner ℝ b₁.1 u + b₁.2) →
      (∃ b₂ ∈ L₂, ∀ u ∈ U, f₂ u = inner ℝ b₂.1 u + b₂.2) →
      (∀ p ∈ cmpPlanes L₁ L₂,
        (∀ u ∈ U, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ U, p.2 ≤ inner ℝ p.1 u)) →
      ∃ b ∈ L₁ ++ L₂, ∀ u ∈ U, max (f₁ u) (f₂ u) = inner ℝ b.1 u + b.2 := by
    intro U f₁ f₂ L₁ L₂ ⟨b₁, hb₁, hf₁⟩ ⟨b₂, hb₂, hf₂⟩ hCmp
    have hp_mem : (b₁.1 - b₂.1, b₂.2 - b₁.2) ∈ cmpPlanes L₁ L₂ :=
      List.mem_flatMap.mpr ⟨b₁, hb₁, List.mem_map.mpr ⟨b₂, hb₂, rfl⟩⟩
    rcases hCmp _ hp_mem with hle | hge
    · refine ⟨b₂, List.mem_append_right _ hb₂, ?_⟩
      intro u hu
      have h12 : f₁ u ≤ f₂ u := by
        have hsub := hle u hu
        dsimp only at hsub
        rw [inner_sub_left] at hsub
        rw [hf₁ u hu, hf₂ u hu]
        linarith
      rw [max_eq_right h12, hf₂ u hu]
    · refine ⟨b₁, List.mem_append_left _ hb₁, ?_⟩
      intro u hu
      have h21 : f₂ u ≤ f₁ u := by
        have hsub := hge u hu
        dsimp only at hsub
        rw [inner_sub_left] at hsub
        rw [hf₁ u hu, hf₂ u hu]
        linarith
      rw [max_eq_left h21, hf₁ u hu]

  let L_0p : List (R3 × ℝ) := [(e₀, 0)]
  let L_0m : List (R3 × ℝ) := [(-e₀, 0)]
  let L_abs0 : List (R3 × ℝ) := L_0p ++ L_0m
  let L_1p : List (R3 × ℝ) := [(e₁, 0)]
  let L_1m : List (R3 × ℝ) := [(-e₁, 0)]
  let L_abs1 : List (R3 × ℝ) := L_1p ++ L_1m
  let L_M : List (R3 × ℝ) := L_abs0 ++ L_abs1
  let L_M_sub2 : List (R3 × ℝ) := L_M.map (fun b => (b.1, b.2 - 2))
  let L_2_sub_M : List (R3 × ℝ) := L_M.map (fun b => (-b.1, 2 - b.2))
  let L_absM2 : List (R3 × ℝ) := L_M_sub2 ++ L_2_sub_M
  let L_2p : List (R3 × ℝ) := [(e₂, 0)]
  let L_2m : List (R3 × ℝ) := [(-e₂, 0)]
  let L_abs2 : List (R3 × ℝ) := L_2p ++ L_2m
  let L_dist : List (R3 × ℝ) := L_absM2 ++ L_abs2

  let octPlanes : List (R3 × ℝ) := [(e₀, 2), (e₂, 0), (e₀ - e₂, 2), (e₀ + e₂, 2)]
  let branchPlanes : List (R3 × ℝ) :=
    cmpPlanes L_0p L_0m ++
    cmpPlanes L_1p L_1m ++
    cmpPlanes L_abs0 L_abs1 ++
    cmpPlanes L_M_sub2 L_2_sub_M ++
    cmpPlanes L_2p L_2m ++
    cmpPlanes L_absM2 L_abs2
  let cutoffList : List ℝ := [r₁, r_b, r_buf_in, r_buf_out, r_c, r₂]
  let levelPlanes : List (R3 × ℝ) :=
    cutoffList.flatMap (fun r_cut => L_dist.map (fun b => (b.1, r_cut - b.2)))
  let uPlanes : List (R3 × ℝ) := octPlanes ++ branchPlanes ++ levelPlanes
  let planes_all : List (R3 × ℝ) :=
    cells_Φ.flatMap (fun H => H ++ uPlanes.map (pullbackPlane3 (A_of H)))

  let K_cut : List AnnTri3 := cutSurfByPlanes planes_all K
  obtain ⟨hKcut_ne_imp, hOri_Kcut, hCarr_Kcut, hBdry_Kcut, hChi_Kcut, _hSub_Kcut, hPlanes_Kcut⟩ :=
    hCut planes_all K hK_surf2

  have hHalfspaceCent : ∀ (t : AnnTri3) (p : R3 × ℝ),
      ((∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨ (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
      inner ℝ p.1 ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)) ≤ p.2 →
      ∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2 := by
    intro t p hOr hCent
    rcases hOr with hle | hge
    · exact hle
    · have hp0 : p.2 ≤ inner ℝ p.1 t.1 := hge t.1 (subset_convexHull ℝ _ (by simp))
      have hp1 : p.2 ≤ inner ℝ p.1 t.2.1 := hge t.2.1 (subset_convexHull ℝ _ (by simp))
      have hp2 : p.2 ≤ inner ℝ p.1 t.2.2 := hge t.2.2 (subset_convexHull ℝ _ (by simp))
      have hCentExpand : inner ℝ p.1 ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)) =
          (1 / 3 : ℝ) * (inner ℝ p.1 t.1 + inner ℝ p.1 t.2.1 + inner ℝ p.1 t.2.2) := by
        rw [inner_smul_right, inner_add_right, inner_add_right]
      have hVertsLe : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | inner ℝ p.1 y ≤ p.2} := by
        intro y hy
        change inner ℝ p.1 y ≤ p.2
        rcases hy with rfl | rfl | rfl <;> linarith
      have hConvLe : Convex ℝ {y : R3 | inner ℝ p.1 y ≤ p.2} := by
        intro x hx z hz α γ hα hγ hαγ
        change inner ℝ p.1 (α • x + γ • z) ≤ p.2
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hx' : inner ℝ p.1 x ≤ p.2 := hx
        have hz' : inner ℝ p.1 z ≤ p.2 := hz
        calc α * inner ℝ p.1 x + γ * inner ℝ p.1 z
            ≤ α * p.2 + γ * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hz' hγ)
          _ = (α + γ) * p.2 := by ring
          _ = p.2 := by rw [hαγ, one_mul]
      exact convexHull_min hVertsLe hConvLe

  have hTri_cut : ∀ t ∈ K_cut,
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) ∧
      (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet t)) ∧
      ((∀ y ∈ annTriSet t, (Φ_col y) 0 ≤ 2) ∨ (∀ y ∈ annTriSet t, 2 ≤ (Φ_col y) 0)) ∧
      ((∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ 0) ∨ (∀ y ∈ annTriSet t, 0 ≤ (Φ_col y) 2)) ∧
      ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
      ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
        (∀ y ∈ annTriSet t, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
      (∀ r_cut ∈ cutoffList,
        (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut) ∨
        (∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y))) := by
    intro t ht
    let y_c : R3 := (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)
    have hyc_carr : y_c ∈ annSurfCarrier K := by
      rw [← hCarr_Kcut]
      exact ⟨t, ht, hTriCentMem t⟩
    have hyc_W : y_c ∈ W := (hK_sub hyc_carr).1
    have hyc_part : y_c ∈ {x : R3 | ∃ H ∈ cells_Φ, x ∈ polyCellSet H} := by
      rwa [← hPart_Φ.2.2]
    rcases hyc_part with ⟨H₀, hH₀_mem, hyc_H₀⟩
    have hSub_H₀ : annTriSet t ⊆ polyCellSet H₀ := by
      intro y hy p hp
      have hp_all : p ∈ planes_all :=
        List.mem_flatMap.mpr ⟨H₀, hH₀_mem, List.mem_append_left _ hp⟩
      exact hHalfspaceCent t p (hPlanes_Kcut t ht p hp_all) (hyc_H₀ p hp) y hy
    have hEq_A : Set.EqOn Φ_col (A_of H₀) (annTriSet t) := (hA_of_eq H₀ hH₀_mem).mono hSub_H₀
    let U : Set R3 := Φ_col '' annTriSet t
    have hU_sign : ∀ q ∈ uPlanes,
        (∀ u ∈ U, inner ℝ q.1 u ≤ q.2) ∨ (∀ u ∈ U, q.2 ≤ inner ℝ q.1 u) := by
      intro q hq
      have hpb_mem : pullbackPlane3 (A_of H₀) q ∈ planes_all :=
        List.mem_flatMap.mpr ⟨H₀, hH₀_mem,
          List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
      rcases hPlanes_Kcut t ht _ hpb_mem with hle | hge
      · left
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hle y hy
        have h2 := hPullbackIff (A_of H₀) q y
        rw [← hEq_A hy] at h2
        linarith
      · right
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hge y hy
        have h2 := hPullbackIff (A_of H₀) q y
        rw [← hEq_A hy] at h2
        linarith
    have hOct0 : (∀ y ∈ annTriSet t, (Φ_col y) 0 ≤ 2) ∨ (∀ y ∈ annTriSet t, 2 ≤ (Φ_col y) 0) := by
      rcases hU_sign (e₀, 2) (by simp [uPlanes, octPlanes]) with hle | hge
      · left; intro y hy
        have h := hle (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rwa [hInnerE0] at h
      · right; intro y hy
        have h := hge (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rwa [hInnerE0] at h
    have hOct2 : (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ 0) ∨ (∀ y ∈ annTriSet t, 0 ≤ (Φ_col y) 2) := by
      rcases hU_sign (e₂, 0) (by simp [uPlanes, octPlanes]) with hle | hge
      · left; intro y hy
        have h := hle (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rwa [hInnerE2] at h
      · right; intro y hy
        have h := hge (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rwa [hInnerE2] at h
    have hOctD1 : (∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2) := by
      rcases hU_sign (e₀ - e₂, 2) (by simp [uPlanes, octPlanes]) with hle | hge
      · left; intro y hy
        have h := hle (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rw [inner_sub_left, hInnerE0, hInnerE2] at h; linarith
      · right; intro y hy
        have h := hge (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rw [inner_sub_left, hInnerE0, hInnerE2] at h; linarith
    have hOctD2 : (∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
        (∀ y ∈ annTriSet t, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2) := by
      rcases hU_sign (e₀ + e₂, 2) (by simp [uPlanes, octPlanes]) with hle | hge
      · left; intro y hy
        have h := hle (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rw [inner_add_left, hInnerE0, hInnerE2] at h; linarith
      · right; intro y hy
        have h := hge (Φ_col y) (Set.mem_image_of_mem _ hy)
        dsimp only at h; rw [inner_add_left, hInnerE0, hInnerE2] at h; linarith
    have hBranchSign : ∀ p ∈ branchPlanes,
        (∀ u ∈ U, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ U, p.2 ≤ inner ℝ p.1 u) :=
      fun p hp => hU_sign p (List.mem_append_left _ (List.mem_append_right _ hp))
    have hB_abs0 : ∃ b ∈ L_abs0, ∀ u ∈ U, |u 0| = inner ℝ b.1 u + b.2 := by
      obtain ⟨b, hb, hEq⟩ := hMaxResolve U (fun u => u 0) (fun u => -(u 0)) L_0p L_0m
        ⟨(e₀, 0), by simp [L_0p], fun u _ => by simp [hInnerE0]⟩
        ⟨(-e₀, 0), by simp [L_0m], fun u _ => by simp [inner_neg_left, hInnerE0]⟩
        (fun p hp => hBranchSign p (by dsimp [branchPlanes]; simp [hp]))
      exact ⟨b, hb, fun u hu => by rw [abs_eq_max_neg, hEq u hu]⟩
    have hB_abs1 : ∃ b ∈ L_abs1, ∀ u ∈ U, |u 1| = inner ℝ b.1 u + b.2 := by
      obtain ⟨b, hb, hEq⟩ := hMaxResolve U (fun u => u 1) (fun u => -(u 1)) L_1p L_1m
        ⟨(e₁, 0), by simp [L_1p], fun u _ => by simp [hInnerE1]⟩
        ⟨(-e₁, 0), by simp [L_1m], fun u _ => by simp [inner_neg_left, hInnerE1]⟩
        (fun p hp => hBranchSign p (by dsimp [branchPlanes]; simp [hp]))
      exact ⟨b, hb, fun u hu => by rw [abs_eq_max_neg, hEq u hu]⟩
    have hB_M : ∃ b ∈ L_M, ∀ u ∈ U, max (|u 0|) (|u 1|) = inner ℝ b.1 u + b.2 :=
      hMaxResolve U (fun u => |u 0|) (fun u => |u 1|) L_abs0 L_abs1 hB_abs0 hB_abs1
        (fun p hp => hBranchSign p (by dsimp [branchPlanes]; simp [hp]))
    have hB_Msub2 : ∃ b ∈ L_M_sub2, ∀ u ∈ U, max (|u 0|) (|u 1|) - 2 = inner ℝ b.1 u + b.2 := by
      rcases hB_M with ⟨b, hb, hEq⟩
      refine ⟨(b.1, b.2 - 2), List.mem_map.mpr ⟨b, hb, rfl⟩, fun u hu => ?_⟩
      rw [hEq u hu]; dsimp only; ring
    have hB_2subM : ∃ b ∈ L_2_sub_M, ∀ u ∈ U, -(max (|u 0|) (|u 1|) - 2) = inner ℝ b.1 u + b.2 := by
      rcases hB_M with ⟨b, hb, hEq⟩
      refine ⟨(-b.1, 2 - b.2), List.mem_map.mpr ⟨b, hb, rfl⟩, fun u hu => ?_⟩
      rw [hEq u hu]; dsimp only; rw [inner_neg_left]; ring
    have hB_absM2 : ∃ b ∈ L_absM2, ∀ u ∈ U, |max (|u 0|) (|u 1|) - 2| = inner ℝ b.1 u + b.2 := by
      obtain ⟨b, hb, hEq⟩ := hMaxResolve U
        (fun u => max (|u 0|) (|u 1|) - 2) (fun u => -(max (|u 0|) (|u 1|) - 2))
        L_M_sub2 L_2_sub_M hB_Msub2 hB_2subM
        (fun p hp => hBranchSign p (by dsimp [branchPlanes]; simp [hp]))
      exact ⟨b, hb, fun u hu => by rw [abs_eq_max_neg, hEq u hu]⟩
    have hB_abs2 : ∃ b ∈ L_abs2, ∀ u ∈ U, |u 2| = inner ℝ b.1 u + b.2 := by
      obtain ⟨b, hb, hEq⟩ := hMaxResolve U (fun u => u 2) (fun u => -(u 2)) L_2p L_2m
        ⟨(e₂, 0), by simp [L_2p], fun u _ => by simp [hInnerE2]⟩
        ⟨(-e₂, 0), by simp [L_2m], fun u _ => by simp [inner_neg_left, hInnerE2]⟩
        (fun p hp => hBranchSign p (by dsimp [branchPlanes]; simp [hp]))
      exact ⟨b, hb, fun u hu => by rw [abs_eq_max_neg, hEq u hu]⟩
    obtain ⟨bd, hbd_mem, hbd_eq⟩ := hMaxResolve U
      (fun u => |max (|u 0|) (|u 1|) - 2|) (fun u => |u 2|)
      L_absM2 L_abs2 hB_absM2 hB_abs2
      (fun p hp => hBranchSign p (by dsimp [branchPlanes]; simp [hp]))
    let g_r : R3 →ᵃ[ℝ] ℝ :=
      ((innerSL ℝ bd.1).toLinearMap.toAffineMap).comp (A_of H₀) + AffineMap.const ℝ R3 bd.2
    have hEq_gr : Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet t) := by
      intro y hy
      change plTorusDist (Φ_col y) = inner ℝ bd.1 (A_of H₀ y) + bd.2
      rw [← hEq_A hy]
      exact hbd_eq (Φ_col y) (Set.mem_image_of_mem _ hy)
    refine ⟨⟨A_of H₀, hEq_A⟩, ⟨g_r, hEq_gr⟩, hOct0, hOct2, hOctD1, hOctD2, ?_⟩
    intro r_cut hr_cut
    have hlev_mem : (bd.1, r_cut - bd.2) ∈ uPlanes := by
      refine List.mem_append_right _ ?_
      exact List.mem_flatMap.mpr ⟨r_cut, hr_cut, List.mem_map.mpr ⟨bd, hbd_mem, rfl⟩⟩
    rcases hU_sign (bd.1, r_cut - bd.2) hlev_mem with hle | hge
    · left; intro y hy
      have h := hle (Φ_col y) (Set.mem_image_of_mem _ hy)
      dsimp only at h
      have hd : plTorusDist (Φ_col y) = inner ℝ bd.1 (Φ_col y) + bd.2 :=
        hbd_eq (Φ_col y) (Set.mem_image_of_mem _ hy)
      linarith
    · right; intro y hy
      have h := hge (Φ_col y) (Set.mem_image_of_mem _ hy)
      dsimp only at h
      have hd : plTorusDist (Φ_col y) = inner ℝ bd.1 (Φ_col y) + bd.2 :=
        hbd_eq (Φ_col y) (Set.mem_image_of_mem _ hy)
      linarith

  
  
  
  have hSingleCut : ∀ (β : R3 → R3) (r_sh1 r_sh2 a r_cut b : ℝ) (S : List AnnTri3),
      1 / 4 ≤ r_sh1 → r_sh1 ≤ a → a < r_cut → r_cut < b → b ≤ r_sh2 → r_sh2 ≤ 1 / 2 →
      IsOrientedTriSurf2 S →
      ContinuousOn β (plTorusShell r_sh1 r_sh2) →
      (∀ u ∈ plTorusShell r_sh1 r_sh2, Φ_col (β u) = u) →
      {y : R3 | y ∈ annSurfCarrier S ∧ a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ b} =
        β '' planarFrame c a b →
      (∀ t ∈ S, (∃ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_cut) →
        ∀ y ∈ annTriSet t, a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ b) →
      (∀ y ∈ annBdryCarrier S, plTorusDist (Φ_col y) ≠ r_cut) →
      (∀ t ∈ S,
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) ∧
        (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet t)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 ≤ 2) ∨ (∀ y ∈ annTriSet t, 2 ≤ (Φ_col y) 0)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ 0) ∨ (∀ y ∈ annTriSet t, 0 ≤ (Φ_col y) 2)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
          (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
          (∀ y ∈ annTriSet t, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
        ((∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut) ∨
          (∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y)))) →
      ∃ S_lo S_hi : List AnnTri3,
        IsOrientedTriSurf2 S_lo ∧
        IsOrientedTriSurf2 S_hi ∧
        annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
        (∀ t : AnnTri3, t ∈ S_lo ↔ (t ∈ S ∧ ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut)) ∧
        (∀ t : AnnTri3, t ∈ S_hi ↔ (t ∈ S ∧ ∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y))) ∧
        (∀ t ∈ S_lo, plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) < r_cut) ∧
        (∀ t ∈ S_hi, r_cut < plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)))) ∧
        annSurfCarrier S_lo = {y : R3 | y ∈ annSurfCarrier S ∧ plTorusDist (Φ_col y) ≤ r_cut} ∧
        annSurfCarrier S_hi = {y : R3 | y ∈ annSurfCarrier S ∧ r_cut ≤ plTorusDist (Φ_col y)} ∧
        annBdryCarrier S_lo =
          {y : R3 | y ∈ annBdryCarrier S ∧ plTorusDist (Φ_col y) < r_cut} ∪
          (β '' planarFrameBdry c r_cut) ∧
        annBdryCarrier S_hi =
          {y : R3 | y ∈ annBdryCarrier S ∧ r_cut < plTorusDist (Φ_col y)} ∪
          (β '' planarFrameBdry c r_cut) ∧
        (∀ e ∈ annBdryEdges S_lo,
          (e ∈ annBdryEdges S ∧ plTorusDist (Φ_col e.1) < r_cut ∧ plTorusDist (Φ_col e.2) < r_cut) ∨
          (Φ_col e.1 ∈ planarFrameBdry c r_cut ∧ Φ_col e.2 ∈ planarFrameBdry c r_cut)) ∧
        (∀ e ∈ annBdryEdges S_hi,
          (e ∈ annBdryEdges S ∧ r_cut < plTorusDist (Φ_col e.1) ∧ r_cut < plTorusDist (Φ_col e.2)) ∨
          (Φ_col e.1 ∈ planarFrameBdry c r_cut ∧ Φ_col e.2 ∈ planarFrameBdry c r_cut)) ∧
        (∀ e ∈ annBdryEdges S,
          (plTorusDist (Φ_col e.1) < r_cut → e ∈ annBdryEdges S_lo) ∧
          (r_cut < plTorusDist (Φ_col e.1) → e ∈ annBdryEdges S_hi)) := by
    intro β r_sh1 r_sh2 a r_cut b S hsh1 ha har hrb hb hsh2 hOriS hCont_β hInv_β
      hStrip hBuf hBdryNe hTriS
    have ha_ge : 1 / 4 ≤ a := le_trans hsh1 ha
    have hb_le : b ≤ 1 / 2 := le_trans hb hsh2
    have hab : a ≤ b := le_of_lt (lt_trans har hrb)
    obtain ⟨hPF_ab_eq, hPF_ab_dist⟩ := (hPF_eq c hc_Ioo).1 a b ha_ge hab hb_le
    have hPF_rcut_eq := (hPF_eq c hc_Ioo).2 r_cut (by linarith) (by linarith)

    have hPF_ab_props : ∀ u ∈ planarFrame c a b,
        u ∈ plTorusShell r_sh1 r_sh2 ∧ 0 ≤ u 0 ∧ u 1 = c ∧
        plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      intro u hu
      have hu' : u ∈ {w : R3 | w ∈ plTorusShell a b ∧ 0 ≤ w 0 ∧ w 1 = c} := by
        rwa [hPF_ab_eq]
      exact ⟨⟨le_trans ha hu'.1.1, le_trans hu'.1.2 hb⟩, hu'.2.1, hu'.2.2, hPF_ab_dist u hu⟩

    have hCollarPt : ∀ y ∈ annSurfCarrier S,
        a ≤ plTorusDist (Φ_col y) → plTorusDist (Φ_col y) ≤ b →
        Φ_col y ∈ planarFrame c a b ∧
        β (Φ_col y) = y ∧
        (Φ_col y) 1 = c ∧
        plTorusDist (Φ_col y) = max (|(Φ_col y) 0 - 2|) (|(Φ_col y) 2|) ∧
        (plTorusDist (Φ_col y) = r_cut → Φ_col y ∈ planarFrameBdry c r_cut) := by
      intro y hyS hlo hhi
      have hy_mem : y ∈ {z : R3 | z ∈ annSurfCarrier S ∧ a ≤ plTorusDist (Φ_col z) ∧
          plTorusDist (Φ_col z) ≤ b} := ⟨hyS, hlo, hhi⟩
      rw [hStrip] at hy_mem
      rcases hy_mem with ⟨u, hu_pf, rfl⟩
      obtain ⟨hu_sh, hu0, hu1, hu_dist⟩ := hPF_ab_props u hu_pf
      have hΦu : Φ_col (β u) = u := hInv_β u hu_sh
      rw [hΦu]
      refine ⟨hu_pf, rfl, hu1, hu_dist, ?_⟩
      intro hd_eq
      rw [← hPF_rcut_eq]
      exact ⟨hd_eq, hu0, hu1⟩

    have hVertInTri : ∀ v ∈ annSurfVerts S, ∀ t ∈ S, v ∈ annTriSet t →
        v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro v hv t ht hv_tri
      obtain ⟨t₀, ht₀, hv_t₀⟩ := (hMemVerts S v).mp hv
      have hInter : v ∈ convexHull ℝ
          (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)) := by
        rw [← hOriS.2.2.2.1 t₀ ht₀ t ht]
        exact ⟨subset_convexHull ℝ _ hv_t₀, hv_tri⟩
      by_contra hv_not
      have hNonColl : ¬ Collinear ℝ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := hOriS.2.2.1 t₀ ht₀
      have hCase : ∀ x₁ x₂ : R3,
          ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = insert v {x₁, x₂} → False := by
        intro x₁ x₂ hEq
        have hSub2 : ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3) ⊆
            {x₁, x₂} := by
          rw [hEq]
          rintro z ⟨hz0, hzt⟩
          rcases Set.mem_insert_iff.mp hz0 with rfl | hrest
          · exact False.elim (hv_not hzt)
          · exact hrest
        have hSpan : v ∈ affineSpan ℝ ({x₁, x₂} : Set R3) :=
          convexHull_subset_affineSpan _ (convexHull_mono hSub2 hInter)
        rw [hEq] at hNonColl
        exact hNonColl ((collinear_insert_iff_of_mem_affineSpan hSpan).mpr
          (collinear_pair ℝ x₁ x₂))
      rcases hv_t₀ with hv_eq | hv_eq | hv_eq
      · exact hCase t₀.2.1 t₀.2.2 (by rw [hv_eq])
      · exact hCase t₀.1 t₀.2.2 (by
          rw [hv_eq]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      · exact hCase t₀.1 t₀.2.1 (by
          rw [hv_eq]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

    
    have hCentNe : ∀ t ∈ S,
        plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) ≠ r_cut := by
      intro t ht hEq_c
      let y_c : R3 := (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)
      have hyc_mem : y_c ∈ annTriSet t := hTriCentMem t
      obtain ⟨⟨A_t, hA_t⟩, ⟨g_r, hg_r⟩, hOct0, hOct2, hOctD1, hOctD2, hSign_cut⟩ := hTriS t ht
      have hp0_mem : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hp1_mem : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hp2_mem : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hgc : g_r y_c = r_cut := (hg_r hyc_mem).symm.trans hEq_c
      have hgc_avg : g_r y_c = (1 / 3 : ℝ) * (g_r t.1 + g_r t.2.1 + g_r t.2.2) :=
        hAffCentReal g_r t
      have hVertsEq : g_r t.1 = r_cut ∧ g_r t.2.1 = r_cut ∧ g_r t.2.2 = r_cut := by
        rcases hSign_cut with hle | hge
        · have h0 : g_r t.1 ≤ r_cut := (hg_r hp0_mem) ▸ hle t.1 hp0_mem
          have h1 : g_r t.2.1 ≤ r_cut := (hg_r hp1_mem) ▸ hle t.2.1 hp1_mem
          have h2 : g_r t.2.2 ≤ r_cut := (hg_r hp2_mem) ▸ hle t.2.2 hp2_mem
          exact ⟨by linarith, by linarith, by linarith⟩
        · have h0 : r_cut ≤ g_r t.1 := (hg_r hp0_mem) ▸ hge t.1 hp0_mem
          have h1 : r_cut ≤ g_r t.2.1 := (hg_r hp1_mem) ▸ hge t.2.1 hp1_mem
          have h2 : r_cut ≤ g_r t.2.2 := (hg_r hp2_mem) ▸ hge t.2.2 hp2_mem
          exact ⟨by linarith, by linarith, by linarith⟩
      have hConvEq : Convex ℝ {y : R3 | g_r y = r_cut} := by
        intro x hx z hz α γ _ _ hαγ
        change g_r (α • x + γ • z) = r_cut
        rw [hAffCombReal g_r x z α γ hαγ, show g_r x = r_cut from hx,
          show g_r z = r_cut from hz]
        calc α * r_cut + γ * r_cut = (α + γ) * r_cut := by ring
          _ = r_cut := by rw [hαγ, one_mul]
      have hAllEq : ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_cut := by
        intro y hy
        rw [show plTorusDist (Φ_col y) = g_r y from hg_r hy]
        exact convexHull_min (by
          intro z hz
          change g_r z = r_cut
          rcases hz with rfl | rfl | rfl
          · exact hVertsEq.1
          · exact hVertsEq.2.1
          · exact hVertsEq.2.2) hConvEq hy
      have hInBuf : ∀ y ∈ annTriSet t, a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ b :=
        hBuf t ht ⟨y_c, hyc_mem, hEq_c⟩
      have hInj_At : Set.InjOn A_t (annTriSet t) := by
        intro y₁ hy₁ y₂ hy₂ hEqA
        have hΦeq : Φ_col y₁ = Φ_col y₂ := by rw [hA_t hy₁, hEqA, ← hA_t hy₂]
        have hβ1 := (hCollarPt y₁ ⟨t, ht, hy₁⟩ (hInBuf y₁ hy₁).1 (hInBuf y₁ hy₁).2).2.1
        have hβ2 := (hCollarPt y₂ ⟨t, ht, hy₂⟩ (hInBuf y₂ hy₂).1 (hInBuf y₂ hy₂).2).2.1
        rw [← hβ1, hΦeq, hβ2]
      have hNonColl_At : ¬ Collinear ℝ ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3) :=
        hAffNonColl t.1 t.2.1 t.2.2 A_t (hOriS.2.2.1 t ht) hInj_At
      have hHullEq : convexHull ℝ ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3) =
          Φ_col '' annTriSet t := by
        calc convexHull ℝ ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3)
            = convexHull ℝ (A_t '' ({t.1, t.2.1, t.2.2} : Set R3)) := by
              rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
          _ = A_t '' annTriSet t := (AffineMap.image_convexHull A_t _).symm
          _ = Φ_col '' annTriSet t := hA_t.symm.image_eq
      refine hPF_nonconst (A_t t.1) (A_t t.2.1) (A_t t.2.2) c r_cut hNonColl_At ?_ ?_ ?_ ?_ ?_ ?_
      · intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩
        exact (hCollarPt y ⟨t, ht, hy⟩ (hInBuf y hy).1 (hInBuf y hy).2).2.2.1
      · rcases hOct0 with h1 | h2
        · left; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h1 y hy
        · right; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h2 y hy
      · rcases hOct2 with h1 | h2
        · left; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h1 y hy
        · right; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h2 y hy
      · rcases hOctD1 with h1 | h2
        · left; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h1 y hy
        · right; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h2 y hy
      · rcases hOctD2 with h1 | h2
        · left; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h1 y hy
        · right; intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩; exact h2 y hy
      · intro u hu; rw [hHullEq] at hu; rcases hu with ⟨y, hy, rfl⟩
        rw [← (hCollarPt y ⟨t, ht, hy⟩ (hInBuf y hy).1 (hInBuf y hy).2).2.2.2.1]
        exact hAllEq y hy

    let P : AnnTri3 → Bool := fun t =>
      @decide (plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) < r_cut)
        (Classical.propDecidable _)
    let S_lo : List AnnTri3 := S.filter (fun t => P t)
    let S_hi : List AnnTri3 := S.filter (fun t => !P t)

    have hP_true_iff : ∀ t ∈ S, P t = true ↔
        ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut := by
      intro t ht
      dsimp only [P]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      constructor
      · intro hlt
        rcases (hTriS t ht).2.2.2.2.2.2 with hle | hge
        · exact hle
        · exfalso; linarith [hge _ (hTriCentMem t)]
      · intro hle
        exact lt_of_le_of_ne (hle _ (hTriCentMem t)) (hCentNe t ht)

    have hP_false_iff : ∀ t ∈ S, P t = false ↔
        ∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y) := by
      intro t ht
      dsimp only [P]
      rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), not_lt]
      constructor
      · intro hge_c
        have hgt : r_cut < plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) :=
          lt_of_le_of_ne hge_c (hCentNe t ht).symm
        rcases (hTriS t ht).2.2.2.2.2.2 with hle | hge
        · exfalso; linarith [hle _ (hTriCentMem t)]
        · exact hge
      · intro hge
        exact hge _ (hTriCentMem t)

    have hMem_lo : ∀ t : AnnTri3,
        t ∈ S_lo ↔ (t ∈ S ∧ ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_cut) := by
      intro t
      dsimp only [S_lo]
      rw [List.mem_filter]
      exact ⟨fun ⟨ht, hp⟩ => ⟨ht, (hP_true_iff t ht).mp hp⟩,
        fun ⟨ht, hle⟩ => ⟨ht, (hP_true_iff t ht).mpr hle⟩⟩

    have hMem_hi : ∀ t : AnnTri3,
        t ∈ S_hi ↔ (t ∈ S ∧ ∀ y ∈ annTriSet t, r_cut ≤ plTorusDist (Φ_col y)) := by
      intro t
      dsimp only [S_hi]
      rw [List.mem_filter, Bool.not_eq_true']
      exact ⟨fun ⟨ht, hp⟩ => ⟨ht, (hP_false_iff t ht).mp hp⟩,
        fun ⟨ht, hge⟩ => ⟨ht, (hP_false_iff t ht).mpr hge⟩⟩

    have hCent_lo : ∀ t ∈ S_lo,
        plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) < r_cut := by
      intro t ht
      obtain ⟨htS, hle⟩ := (hMem_lo t).mp ht
      exact lt_of_le_of_ne (hle _ (hTriCentMem t)) (hCentNe t htS)

    have hCent_hi : ∀ t ∈ S_hi,
        r_cut < plTorusDist (Φ_col ((1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2))) := by
      intro t ht
      obtain ⟨htS, hge⟩ := (hMem_hi t).mp ht
      exact lt_of_le_of_ne (hge _ (hTriCentMem t)) (hCentNe t htS).symm

    
    have hMixedHyp : ∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂) := by
      intro v _hv ⟨t₁, ht₁, hv_t₁, hp₁⟩ ⟨t₂, ht₂, hv_t₂, hp₂⟩
      have hv_lo : plTorusDist (Φ_col v) ≤ r_cut :=
        (hP_true_iff t₁ ht₁).mp hp₁ v (subset_convexHull ℝ _ hv_t₁)
      have hv_hi : r_cut ≤ plTorusDist (Φ_col v) :=
        (hP_false_iff t₂ ht₂).mp hp₂ v (subset_convexHull ℝ _ hv_t₂)
      have hv_rcut : plTorusDist (Φ_col v) = r_cut := le_antisymm hv_lo hv_hi
      refine ⟨?_, ?_⟩
      · intro w hvw
        exact hBdryNe v ⟨(v, w), hvw, left_mem_segment ℝ v w⟩ hv_rcut
      · have hv_buf := hBuf t₁ ht₁ ⟨v, subset_convexHull ℝ _ hv_t₁, hv_rcut⟩
          v (subset_convexHull ℝ _ hv_t₁)
        obtain ⟨_, hβ_uv, _, _, huv_bdry_imp⟩ :=
          hCollarPt v ⟨t₁, ht₁, subset_convexHull ℝ _ hv_t₁⟩ hv_buf.1 hv_buf.2
        let u_v : R3 := Φ_col v
        have huv_bdry : u_v ∈ planarFrameBdry c r_cut := huv_bdry_imp hv_rcut
        obtain ⟨d₁, d₂, hGerms⟩ := hPF_germs c r_cut (by linarith) u_v huv_bdry
        let IsMixedNbr : R3 → Prop := fun x =>
          x ≠ v ∧
          (∃ τ₁ ∈ S, v ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∧
            x ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∧ P τ₁ = true) ∧
          (∃ τ₂ ∈ S, v ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∧
            x ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∧ P τ₂ = false)
        have hNbrProps : ∀ x : R3, IsMixedNbr x →
            x ∈ annSurfVerts S ∧
            plTorusDist (Φ_col x) = r_cut ∧
            β (Φ_col x) = x ∧
            ∃ s : ℝ, 0 < s ∧ (Φ_col x - u_v = s • d₁ ∨ Φ_col x - u_v = s • d₂) := by
          rintro x ⟨hxv, ⟨τ₁, hτ₁, hv_τ₁, hx_τ₁, hp_τ₁⟩, ⟨τ₂, hτ₂, _, hx_τ₂, hp_τ₂⟩⟩
          have hx_vert : x ∈ annSurfVerts S := (hMemVerts S x).mpr ⟨τ₁, hτ₁, hx_τ₁⟩
          have hx_lo : plTorusDist (Φ_col x) ≤ r_cut :=
            (hP_true_iff τ₁ hτ₁).mp hp_τ₁ x (subset_convexHull ℝ _ hx_τ₁)
          have hx_hi : r_cut ≤ plTorusDist (Φ_col x) :=
            (hP_false_iff τ₂ hτ₂).mp hp_τ₂ x (subset_convexHull ℝ _ hx_τ₂)
          have hx_rcut : plTorusDist (Φ_col x) = r_cut := le_antisymm hx_lo hx_hi
          have hτ₁_buf : ∀ y ∈ annTriSet τ₁,
              a ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ b :=
            hBuf τ₁ hτ₁ ⟨v, subset_convexHull ℝ _ hv_τ₁, hv_rcut⟩
          have hβ_x : β (Φ_col x) = x :=
            (hCollarPt x ⟨τ₁, hτ₁, subset_convexHull ℝ _ hx_τ₁⟩
              (hτ₁_buf x (subset_convexHull ℝ _ hx_τ₁)).1
              (hτ₁_buf x (subset_convexHull ℝ _ hx_τ₁)).2).2.1
          have hΦx_ne : Φ_col x ≠ u_v := by
            intro hEq
            have hxv_eq : x = v := by rw [← hβ_x, hEq, hβ_uv]
            exact hxv hxv_eq
          obtain ⟨⟨A₁, hA₁⟩, ⟨g₁, hg₁⟩, _⟩ := hTriS τ₁ hτ₁
          have hv_tri1 : v ∈ annTriSet τ₁ := subset_convexHull ℝ _ hv_τ₁
          have hx_tri1 : x ∈ annTriSet τ₁ := subset_convexHull ℝ _ hx_τ₁
          have hSegBdry : segment ℝ u_v (Φ_col x) ⊆ planarFrameBdry c r_cut := by
            rintro w ⟨α, γ, hα, hγ, hαγ, rfl⟩
            let y : R3 := α • v + γ • x
            have hy_tri1 : y ∈ annTriSet τ₁ :=
              convex_convexHull ℝ _ hv_tri1 hx_tri1 hα hγ hαγ
            have hΦy : Φ_col y = α • u_v + γ • Φ_col x := by
              rw [hA₁ hy_tri1, hAffCombVec A₁ v x α γ hαγ, ← hA₁ hv_tri1, ← hA₁ hx_tri1]
            have hgy : plTorusDist (Φ_col y) = r_cut := by
              rw [show plTorusDist (Φ_col y) = g₁ y from hg₁ hy_tri1,
                hAffCombReal g₁ v x α γ hαγ,
                ← show plTorusDist (Φ_col v) = g₁ v from hg₁ hv_tri1,
                ← show plTorusDist (Φ_col x) = g₁ x from hg₁ hx_tri1,
                hv_rcut, hx_rcut]
              calc α * r_cut + γ * r_cut = (α + γ) * r_cut := by ring
                _ = r_cut := by rw [hαγ, one_mul]
            rw [← hΦy]
            exact (hCollarPt y ⟨τ₁, hτ₁, hy_tri1⟩
              (hτ₁_buf y hy_tri1).1 (hτ₁_buf y hy_tri1).2).2.2.2.2 hgy
          exact ⟨hx_vert, hx_rcut, hβ_x, hGerms (Φ_col x) hΦx_ne hSegBdry⟩

        have hRayLe : ∀ (d x x' : R3) (s s' : ℝ),
            IsMixedNbr x → IsMixedNbr x' → 0 < s → s ≤ s' →
            Φ_col x - u_v = s • d → Φ_col x' - u_v = s' • d → x = x' := by
          intro d x x' s s' hx_nbr hx'_nbr hs hss' hray_x hray_x'
          obtain ⟨hx_vert, _, hβ_x, _⟩ := hNbrProps x hx_nbr
          rcases hx'_nbr.2.1 with ⟨τ', hτ', hv_τ', hx'_τ', _⟩
          have hs'_pos : 0 < s' := lt_of_lt_of_le hs hss'
          have hs'_ne : s' ≠ 0 := ne_of_gt hs'_pos
          let α : ℝ := s / s'
          have hα0 : 0 ≤ α := div_nonneg (le_of_lt hs) (le_of_lt hs'_pos)
          have h1α0 : 0 ≤ 1 - α := by
            have hle1 : α ≤ 1 := (div_le_one hs'_pos).mpr hss'
            linarith
          let y₀ : R3 := (1 - α) • v + α • x'
          have hv_tri' : v ∈ annTriSet τ' := subset_convexHull ℝ _ hv_τ'
          have hx'_tri' : x' ∈ annTriSet τ' := subset_convexHull ℝ _ hx'_τ'
          have hy₀_tri' : y₀ ∈ annTriSet τ' :=
            convex_convexHull ℝ _ hv_tri' hx'_tri' h1α0 hα0 (by ring)
          obtain ⟨⟨A', hA'⟩, _⟩ := hTriS τ' hτ'
          have hΦ_x : Φ_col x = u_v + s • d := eq_add_of_sub_eq' hray_x
          have hΦ_x' : Φ_col x' = u_v + s' • d := eq_add_of_sub_eq' hray_x'
          have hαs' : α * s' = s := div_mul_cancel₀ s hs'_ne
          have hΦ_y₀ : Φ_col y₀ = Φ_col x := by
            rw [hA' hy₀_tri', hAffCombVec A' v x' (1 - α) α (by ring),
              ← hA' hv_tri', ← hA' hx'_tri']
            change (1 - α) • u_v + α • Φ_col x' = Φ_col x
            rw [hΦ_x', hΦ_x, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul,
              smul_smul, hαs']
          have hτ'_buf := hBuf τ' hτ' ⟨v, hv_tri', hv_rcut⟩ y₀ hy₀_tri'
          have hβ_y₀ : β (Φ_col y₀) = y₀ :=
            (hCollarPt y₀ ⟨τ', hτ', hy₀_tri'⟩ hτ'_buf.1 hτ'_buf.2).2.1
          have hy₀_eq_x : y₀ = x := by rw [← hβ_y₀, hΦ_y₀, hβ_x]
          have hx_in_V : x ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) :=
            hVertInTri x hx_vert τ' hτ' (hy₀_eq_x ▸ hy₀_tri')
          by_contra hne_xx'
          have hSetPerm : ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) = insert x {v, x'} :=
            hThreeDistinctEq τ'.1 τ'.2.1 τ'.2.2 x v x' hx_nbr.1 hx'_nbr.1 hne_xx'
              hx_in_V hv_τ' hx'_τ'
          have hx_seg : x ∈ convexHull ℝ ({v, x'} : Set R3) := by
            rw [← hy₀_eq_x]
            exact convex_convexHull ℝ _
              (subset_convexHull ℝ _ (by simp))
              (subset_convexHull ℝ _ (by simp)) h1α0 hα0 (by ring)
          have hx_span : x ∈ affineSpan ℝ ({v, x'} : Set R3) :=
            convexHull_subset_affineSpan _ hx_seg
          have hNonColl' : ¬ Collinear ℝ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) := hOriS.2.2.1 τ' hτ'
          rw [hSetPerm] at hNonColl'
          exact hNonColl' ((collinear_insert_iff_of_mem_affineSpan hx_span).mpr
            (collinear_pair ℝ v x'))

        let OnRay : R3 → R3 → Prop := fun d x =>
          IsMixedNbr x ∧ ∃ s : ℝ, 0 < s ∧ Φ_col x - u_v = s • d
        have hRayUnique : ∀ (d x x' : R3), OnRay d x → OnRay d x' → x = x' := by
          rintro d x x' ⟨hx, s, hs, hr⟩ ⟨hx', s', hs', hr'⟩
          rcases le_total s s' with hle | hge
          · exact hRayLe d x x' s s' hx hx' hs hle hr hr'
          · exact (hRayLe d x' x s' s hx' hx hs' hge hr' hr).symm
        let u₁ : R3 := if h : ∃ x, OnRay d₁ x then Classical.choose h else v
        let u₂ : R3 := if h : ∃ x, OnRay d₂ x then Classical.choose h else v
        refine ⟨u₁, u₂, ?_⟩
        intro x hxv h1 h2
        have hNbr : IsMixedNbr x := ⟨hxv, h1, h2⟩
        obtain ⟨_, _, _, s, hs, hray⟩ := hNbrProps x hNbr
        rcases hray with hr1 | hr2
        · left
          have hOn1 : OnRay d₁ x := ⟨hNbr, s, hs, hr1⟩
          have hex1 : ∃ z, OnRay d₁ z := ⟨x, hOn1⟩
          dsimp only [u₁]
          rw [dif_pos hex1]
          exact hRayUnique d₁ x (Classical.choose hex1) hOn1 (Classical.choose_spec hex1)
        · right
          have hOn2 : OnRay d₂ x := ⟨hNbr, s, hs, hr2⟩
          have hex2 : ∃ z, OnRay d₂ z := ⟨x, hOn2⟩
          dsimp only [u₂]
          rw [dif_pos hex2]
          exact hRayUnique d₂ x (Classical.choose hex2) hOn2 (Classical.choose_spec hex2)

    obtain ⟨hOri_lo, hOri_hi, hChi_add, hSeamOut, hBdryLo, hBdryHi⟩ :=
      hPartSurf S P hOriS hMixedHyp

    
    have hStrictMemCarriers : ∀ y ∈ annSurfCarrier S,
        (plTorusDist (Φ_col y) < r_cut → y ∈ annSurfCarrier S_lo) ∧
        (r_cut < plTorusDist (Φ_col y) → y ∈ annSurfCarrier S_hi) := by
      rintro y ⟨t, ht, hy⟩
      refine ⟨?_, ?_⟩
      · intro hlt
        refine ⟨t, (hMem_lo t).mpr ⟨ht, ?_⟩, hy⟩
        rcases (hTriS t ht).2.2.2.2.2.2 with hle | hge
        · exact hle
        · exfalso; linarith [hge y hy]
      · intro hgt
        refine ⟨t, (hMem_hi t).mpr ⟨ht, ?_⟩, hy⟩
        rcases (hTriS t ht).2.2.2.2.2.2 with hle | hge
        · exfalso; linarith [hle y hy]
        · exact hge

    
    have hSeamInCarriers : ∀ u ∈ planarFrameBdry c r_cut,
        β u ∈ annSurfCarrier S_lo ∧ β u ∈ annSurfCarrier S_hi := by
      intro u hu_bdry
      obtain ⟨hu_dist, hu0, hu1⟩ := hBdryDist r_cut (by linarith) (by linarith) u hu_bdry
      have hu_sh12 : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨by linarith, by linarith⟩
      obtain ⟨hCont_sc, hProps_sc⟩ := hSliceClamp c hc_Ioo
      let sc : ℝ → R3 := fun r => sliceClamp r c u
      have hCont_sc_r : Continuous sc := by
        change Continuous ((fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∘ fun r : ℝ => (r, u))
        exact hCont_sc.comp (continuous_id.prodMk continuous_const)
      have hsc_props : ∀ r ∈ Set.Icc a b,
          sc r ∈ plTorusShell r_sh1 r_sh2 ∧
          sc r ∈ planarFrame c a b ∧
          plTorusDist (sc r) = r ∧
          (r = r_cut → sc r = u) := by
        intro r ⟨hra, hrb'⟩
        have hr_Icc : r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
        obtain ⟨hsc0, hsc1, _, hsc_d, hsc_id⟩ := hProps_sc r hr_Icc u hu_sh12 hu0 hu1
        have hsc_sh : sc r ∈ plTorusShell r_sh1 r_sh2 :=
          ⟨by rw [hsc_d]; linarith, by rw [hsc_d]; linarith⟩
        have hsc_pf : sc r ∈ planarFrame c a b := by
          rw [← hPF_ab_eq]
          exact ⟨⟨by rw [hsc_d]; exact hra, by rw [hsc_d]; exact hrb'⟩, hsc0, hsc1⟩
        exact ⟨hsc_sh, hsc_pf, hsc_d, fun hEq => hsc_id (hu_dist.trans hEq.symm)⟩
      let γ : ℝ → R3 := fun r => β (sc r)
      have hCont_γ : ContinuousOn γ (Set.Icc a b) :=
        hCont_β.comp hCont_sc_r.continuousOn (fun r hr => (hsc_props r hr).1)
      have hrcut_Icc : r_cut ∈ Set.Icc a b := ⟨le_of_lt har, le_of_lt hrb⟩
      have hγ_rcut : γ r_cut = β u := by
        dsimp only [γ]
        rw [(hsc_props r_cut hrcut_Icc).2.2.2 rfl]
      have hγ_mem : ∀ r ∈ Set.Icc a b,
          γ r ∈ annSurfCarrier S ∧ plTorusDist (Φ_col (γ r)) = r := by
        intro r hr
        obtain ⟨hsc_sh, hsc_pf, hsc_d, _⟩ := hsc_props r hr
        have hInStrip : γ r ∈ β '' planarFrame c a b := Set.mem_image_of_mem _ hsc_pf
        rw [← hStrip] at hInStrip
        refine ⟨hInStrip.1, ?_⟩
        dsimp only [γ]
        rw [hInv_β (sc r) hsc_sh, hsc_d]
      refine ⟨?_, ?_⟩
      · by_contra hnot_lo
        obtain ⟨ε, hε, hBall⟩ :=
          Metric.isOpen_iff.mp (hClosedCarrier S_lo).isOpen_compl (β u) hnot_lo
        obtain ⟨δ, hδ, hCont_δ⟩ :=
          Metric.continuousOn_iff.mp hCont_γ r_cut hrcut_Icc ε hε
        let r' : ℝ := max a (r_cut - δ / 2)
        have hr'_Icc : r' ∈ Set.Icc a b :=
          ⟨le_max_left _ _, max_le (le_of_lt (lt_trans har hrb)) (by linarith)⟩
        have hr'_lt : r' < r_cut := max_lt har (by linarith)
        have hr'_dist : dist r' r_cut < δ := by
          rw [Real.dist_eq, abs_lt]
          refine ⟨?_, by linarith⟩
          have h1 : r_cut - δ / 2 ≤ r' := le_max_right _ _
          linarith
        have hInBall : γ r' ∈ Metric.ball (β u) ε := by
          rw [← hγ_rcut]
          exact hCont_δ r' hr'_Icc hr'_dist
        obtain ⟨hγS, hγd⟩ := hγ_mem r' hr'_Icc
        exact (hBall hInBall) ((hStrictMemCarriers (γ r') hγS).1 (by linarith))
      · by_contra hnot_hi
        obtain ⟨ε, hε, hBall⟩ :=
          Metric.isOpen_iff.mp (hClosedCarrier S_hi).isOpen_compl (β u) hnot_hi
        obtain ⟨δ, hδ, hCont_δ⟩ :=
          Metric.continuousOn_iff.mp hCont_γ r_cut hrcut_Icc ε hε
        let r' : ℝ := min b (r_cut + δ / 2)
        have hr'_Icc : r' ∈ Set.Icc a b :=
          ⟨le_min (le_of_lt (lt_trans har hrb)) (by linarith), min_le_left _ _⟩
        have hr'_gt : r_cut < r' := lt_min hrb (by linarith)
        have hr'_dist : dist r' r_cut < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : r' ≤ r_cut + δ / 2 := min_le_right _ _
          exact ⟨by linarith, by linarith⟩
        have hInBall : γ r' ∈ Metric.ball (β u) ε := by
          rw [← hγ_rcut]
          exact hCont_δ r' hr'_Icc hr'_dist
        obtain ⟨hγS, hγd⟩ := hγ_mem r' hr'_Icc
        exact (hBall hInBall) ((hStrictMemCarriers (γ r') hγS).2 (by linarith))

    have hCarr_lo : annSurfCarrier S_lo =
        {y : R3 | y ∈ annSurfCarrier S ∧ plTorusDist (Φ_col y) ≤ r_cut} := by
      ext y
      constructor
      · rintro ⟨t, ht, hy⟩
        obtain ⟨htS, hle⟩ := (hMem_lo t).mp ht
        exact ⟨⟨t, htS, hy⟩, hle y hy⟩
      · rintro ⟨hyS, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact (hStrictMemCarriers y hyS).1 hlt
        · rcases hyS with ⟨t, ht, hy⟩
          have hbuf_y := hBuf t ht ⟨y, hy, heq⟩ y hy
          obtain ⟨_, hβy, _, _, hbdry_imp⟩ := hCollarPt y ⟨t, ht, hy⟩ hbuf_y.1 hbuf_y.2
          rw [← hβy]
          exact (hSeamInCarriers (Φ_col y) (hbdry_imp heq)).1

    have hCarr_hi : annSurfCarrier S_hi =
        {y : R3 | y ∈ annSurfCarrier S ∧ r_cut ≤ plTorusDist (Φ_col y)} := by
      ext y
      constructor
      · rintro ⟨t, ht, hy⟩
        obtain ⟨htS, hge⟩ := (hMem_hi t).mp ht
        exact ⟨⟨t, htS, hy⟩, hge y hy⟩
      · rintro ⟨hyS, hge⟩
        rcases lt_or_eq_of_le hge with hgt | heq
        · exact (hStrictMemCarriers y hyS).2 hgt
        · rcases hyS with ⟨t, ht, hy⟩
          have hbuf_y := hBuf t ht ⟨y, hy, heq.symm⟩ y hy
          obtain ⟨_, hβy, _, _, hbdry_imp⟩ := hCollarPt y ⟨t, ht, hy⟩ hbuf_y.1 hbuf_y.2
          rw [← hβy]
          exact (hSeamInCarriers (Φ_col y) (hbdry_imp heq.symm)).2

    
    have hDirDisj : ∀ e : R3 × R3, e ∈ annDirEdges S_lo → e ∉ annDirEdges S_hi := by
      intro e he_lo he_hi
      obtain ⟨t₁, ht₁_lo, he_t₁, _⟩ := hDirEdgeTri S_lo he_lo
      obtain ⟨t₂, ht₂_hi, he_t₂, _⟩ := hDirEdgeTri S_hi he_hi
      have ht₁_S : t₁ ∈ S := (List.mem_filter.mp ht₁_lo).1
      have hp₁ : P t₁ = true := (List.mem_filter.mp ht₁_lo).2
      have ht₂_S : t₂ ∈ S := (List.mem_filter.mp ht₂_hi).1
      have hp₂ : P t₂ = false := by simpa using (List.mem_filter.mp ht₂_hi).2
      have ht_ne : t₂ ≠ t₁ := by
        intro hEq; rw [hEq, hp₁] at hp₂; exact Bool.noConfusion hp₂
      obtain ⟨L₁, L₂, hSplit⟩ := List.append_of_mem ht₁_S
      have hS_nodup : (L₁ ++ t₁ :: L₂).Nodup := hSplit ▸ hOriS.1
      have hEdge_nodup : (annDirEdges (L₁ ++ t₁ :: L₂)).Nodup := hSplit ▸ hOriS.2.1
      have hEdge_eq : annDirEdges (L₁ ++ t₁ :: L₂) =
          annDirEdges L₁ ++ ([(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] ++
            annDirEdges L₂) := by
        simp [annDirEdges, List.flatMap_append, List.flatMap_cons]
      rw [hEdge_eq] at hEdge_nodup
      rw [hSplit, List.mem_append, List.mem_cons] at ht₂_S
      rcases ht₂_S with ht₂_L1 | rfl | ht₂_L2
      · have he_L1 : e ∈ annDirEdges L₁ := List.mem_flatMap.mpr ⟨t₂, ht₂_L1, he_t₂⟩
        exact (List.nodup_append.mp hEdge_nodup).2.2 e he_L1 e (List.mem_append_left _ he_t₁) rfl
      · exact ht_ne rfl
      · have he_L2 : e ∈ annDirEdges L₂ := List.mem_flatMap.mpr ⟨t₂, ht₂_L2, he_t₂⟩
        have hNodupR := (List.nodup_append.mp hEdge_nodup).2.1
        exact (List.nodup_append.mp hNodupR).2.2 e he_t₁ e he_L2 rfl

    
    have hSeamInBdry : ∀ u ∈ planarFrameBdry c r_cut,
        β u ∈ annBdryCarrier S_lo ∧ β u ∈ annBdryCarrier S_hi := by
      intro u hu_bdry
      let y : R3 := β u
      obtain ⟨hy_lo, hy_hi⟩ := hSeamInCarriers u hu_bdry
      rcases hy_lo with ⟨t₁, ht₁_lo, hy_t₁⟩
      rcases hy_hi with ⟨t₂, ht₂_hi, hy_t₂⟩
      have ht₁_S : t₁ ∈ S := ((hMem_lo t₁).mp ht₁_lo).1
      have ht₂_S : t₂ ∈ S := ((hMem_hi t₂).mp ht₂_hi).1
      let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
      let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
      have hy_inter : y ∈ convexHull ℝ (V₁ ∩ V₂) := by
        rw [← hOriS.2.2.2.1 t₁ ht₁_S t₂ ht₂_S]
        exact ⟨hy_t₁, hy_t₂⟩
      have hSingleCase : ∀ v : R3, v ∈ V₁ → v ∈ V₂ → V₁ ∩ V₂ = {v} →
          y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
        intro v hv1 hv2 hI
        rw [hI, convexHull_singleton] at hy_inter
        have hyv : y = v := hy_inter
        have hv_lo_v : v ∈ annSurfVerts S_lo := (hMemVerts S_lo v).mpr ⟨t₁, ht₁_lo, hv1⟩
        have hv_hi_v : v ∈ annSurfVerts S_hi := (hMemVerts S_hi v).mpr ⟨t₂, ht₂_hi, hv2⟩
        obtain ⟨x, hvx_lo, hxv_hi⟩ := hSeamOut v hv_lo_v hv_hi_v
        have hvx_bdry : (v, x) ∈ annBdryEdges S_lo := (hBdryLo (v, x)).mpr (Or.inr ⟨hvx_lo, hxv_hi⟩)
        have hxv_bdry : (x, v) ∈ annBdryEdges S_hi := (hBdryHi (x, v)).mpr (Or.inr ⟨hxv_hi, hvx_lo⟩)
        rw [hyv]
        exact ⟨⟨(v, x), hvx_bdry, left_mem_segment ℝ v x⟩,
          ⟨(x, v), hxv_bdry, right_mem_segment ℝ x v⟩⟩
      have hEdgeCase : ∀ p q : R3,
          (p, q) ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
          p ∈ V₂ → q ∈ V₂ → V₁ ∩ V₂ = {p, q} →
          y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
        intro p q hpq_t₁ hp_V2 hq_V2 hI
        rw [hI, convexHull_pair] at hy_inter
        have hpq_lo : (p, q) ∈ annDirEdges S_lo := List.mem_flatMap.mpr ⟨t₁, ht₁_lo, hpq_t₁⟩
        have hp_ne_q : p ≠ q := by
          intro hEq
          have hNonColl1 : ¬ Collinear ℝ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := hOriS.2.2.1 t₁ ht₁_S
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq_t₁
          rcases hpq_t₁ with h1 | h2 | h3
          · injection h1 with ha hb
            have h12 : t₁.1 = t₁.2.1 := ha.symm.trans (hEq.trans hb)
            have hPair : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₁.1, t₁.2.2} := by
              rw [h12]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hPair] at hNonColl1; exact hNonColl1 (collinear_pair ℝ t₁.1 t₁.2.2)
          · injection h2 with ha hb
            have h23 : t₁.2.1 = t₁.2.2 := ha.symm.trans (hEq.trans hb)
            have hPair : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₁.1, t₁.2.1} := by
              rw [h23]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hPair] at hNonColl1; exact hNonColl1 (collinear_pair ℝ t₁.1 t₁.2.1)
          · injection h3 with ha hb
            have h31 : t₁.2.2 = t₁.1 := ha.symm.trans (hEq.trans hb)
            have hPair : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₁.1, t₁.2.1} := by
              rw [h31]; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hPair] at hNonColl1; exact hNonColl1 (collinear_pair ℝ t₁.1 t₁.2.1)
        have hqp_t₂ : (q, p) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
          have hOrDir : (p, q) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] ∨
              (q, p) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
            rcases hp_V2 with hp0 | hp1 | hp2 <;> rcases hq_V2 with hq0 | hq1 | hq2
            · exact False.elim (hp_ne_q (hp0.trans hq0.symm))
            · left; rw [hp0, hq1]; simp
            · right; rw [hp0, hq2]; simp
            · right; rw [hp1, hq0]; simp
            · exact False.elim (hp_ne_q (hp1.trans hq1.symm))
            · left; rw [hp1, hq2]; simp
            · left; rw [hp2, hq0]; simp
            · right; rw [hp2, hq1]; simp
            · exact False.elim (hp_ne_q (hp2.trans hq2.symm))
          rcases hOrDir with hpq_2 | hqp_2
          · exfalso
            exact hDirDisj (p, q) hpq_lo (List.mem_flatMap.mpr ⟨t₂, ht₂_hi, hpq_2⟩)
          · exact hqp_2
        have hqp_hi : (q, p) ∈ annDirEdges S_hi := List.mem_flatMap.mpr ⟨t₂, ht₂_hi, hqp_t₂⟩
        have hpq_bdry : (p, q) ∈ annBdryEdges S_lo := (hBdryLo (p, q)).mpr (Or.inr ⟨hpq_lo, hqp_hi⟩)
        have hqp_bdry : (q, p) ∈ annBdryEdges S_hi := (hBdryHi (q, p)).mpr (Or.inr ⟨hqp_hi, hpq_lo⟩)
        exact ⟨⟨(p, q), hpq_bdry, hy_inter⟩,
          ⟨(q, p), hqp_bdry, by rwa [segment_symm ℝ q p]⟩⟩
      by_cases h1 : t₁.1 ∈ V₂ <;> by_cases h2 : t₁.2.1 ∈ V₂ <;> by_cases h3 : t₁.2.2 ∈ V₂
      · exfalso
        have hSub : V₁ ⊆ V₂ := by
          intro z hz; rcases hz with rfl | rfl | rfl <;> assumption
        have hyc_t₂ : (1 / 3 : ℝ) • (t₁.1 + t₁.2.1 + t₁.2.2) ∈ annTriSet t₂ :=
          convexHull_mono hSub (hTriCentMem t₁)
        have hlt := hCent_lo t₁ ht₁_lo
        have hge := ((hMem_hi t₂).mp ht₂_hi).2 _ hyc_t₂
        linarith
      · exact hEdgeCase t₁.1 t₁.2.1 (by simp) h1 h2 (by
          ext z; simp only [V₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (h3 hz2)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h1⟩
            · exact ⟨Or.inr (Or.inl rfl), h2⟩)
      · exact hEdgeCase t₁.2.2 t₁.1 (by simp) h3 h1 (by
          ext z; simp only [V₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact Or.inr rfl
            · exact False.elim (h2 hz2)
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), h3⟩
            · exact ⟨Or.inl rfl, h1⟩)
      · exact hSingleCase t₁.1 (by simp [V₁]) h1 (by
          ext z; simp only [V₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · rfl
            · exact False.elim (h2 hz2)
            · exact False.elim (h3 hz2)
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩)
      · exact hEdgeCase t₁.2.1 t₁.2.2 (by simp) h2 h3 (by
          ext z; simp only [V₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact False.elim (h1 hz2)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), h2⟩
            · exact ⟨Or.inr (Or.inr rfl), h3⟩)
      · exact hSingleCase t₁.2.1 (by simp [V₁]) h2 (by
          ext z; simp only [V₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact False.elim (h1 hz2)
            · rfl
            · exact False.elim (h3 hz2)
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h2⟩)
      · exact hSingleCase t₁.2.2 (by simp [V₁]) h3 (by
          ext z; simp only [V₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact False.elim (h1 hz2)
            · exact False.elim (h2 hz2)
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h3⟩)
      · exfalso
        have hEmpty : V₁ ∩ V₂ = ∅ := by
          ext z; simp only [V₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl | rfl | rfl, hz2⟩
          · exact h1 hz2
          · exact h2 hz2
          · exact h3 hz2
        rw [hEmpty, convexHull_empty] at hy_inter
        exact hy_inter

    
    have hBdryEdges_lo : ∀ e ∈ annBdryEdges S_lo,
        (e ∈ annBdryEdges S ∧ plTorusDist (Φ_col e.1) < r_cut ∧ plTorusDist (Φ_col e.2) < r_cut) ∨
        (Φ_col e.1 ∈ planarFrameBdry c r_cut ∧ Φ_col e.2 ∈ planarFrameBdry c r_cut) := by
      intro e he
      rcases (hBdryLo e).mp he with ⟨heS, he_dir_lo⟩ | ⟨he_dir_lo, hrev_hi⟩
      · left
        obtain ⟨t, ht_lo, _, he1, he2, _⟩ := hDirEdgeTri S_lo he_dir_lo
        have hle := ((hMem_lo t).mp ht_lo).2
        have hne1 : plTorusDist (Φ_col e.1) ≠ r_cut :=
          hBdryNe e.1 ⟨e, heS, left_mem_segment ℝ e.1 e.2⟩
        have hne2 : plTorusDist (Φ_col e.2) ≠ r_cut :=
          hBdryNe e.2 ⟨e, heS, right_mem_segment ℝ e.1 e.2⟩
        exact ⟨heS,
          lt_of_le_of_ne (hle e.1 (subset_convexHull ℝ _ he1)) hne1,
          lt_of_le_of_ne (hle e.2 (subset_convexHull ℝ _ he2)) hne2⟩
      · right
        obtain ⟨t₁, ht₁_lo, _, he1_1, he2_1, _⟩ := hDirEdgeTri S_lo he_dir_lo
        obtain ⟨t₂, ht₂_hi, _, he2_2, he1_2, _⟩ := hDirEdgeTri S_hi hrev_hi
        have hle := ((hMem_lo t₁).mp ht₁_lo).2
        have hge := ((hMem_hi t₂).mp ht₂_hi).2
        have hd1 : plTorusDist (Φ_col e.1) = r_cut :=
          le_antisymm (hle e.1 (subset_convexHull ℝ _ he1_1))
            (hge e.1 (subset_convexHull ℝ _ he1_2))
        have hd2 : plTorusDist (Φ_col e.2) = r_cut :=
          le_antisymm (hle e.2 (subset_convexHull ℝ _ he2_1))
            (hge e.2 (subset_convexHull ℝ _ he2_2))
        have ht₁_S : t₁ ∈ S := ((hMem_lo t₁).mp ht₁_lo).1
        have hb1 := hBuf t₁ ht₁_S ⟨e.1, subset_convexHull ℝ _ he1_1, hd1⟩
          e.1 (subset_convexHull ℝ _ he1_1)
        have hb2 := hBuf t₁ ht₁_S ⟨e.2, subset_convexHull ℝ _ he2_1, hd2⟩
          e.2 (subset_convexHull ℝ _ he2_1)
        exact ⟨(hCollarPt e.1 ⟨t₁, ht₁_S, subset_convexHull ℝ _ he1_1⟩ hb1.1 hb1.2).2.2.2.2 hd1,
          (hCollarPt e.2 ⟨t₁, ht₁_S, subset_convexHull ℝ _ he2_1⟩ hb2.1 hb2.2).2.2.2.2 hd2⟩

    have hBdryEdges_hi : ∀ e ∈ annBdryEdges S_hi,
        (e ∈ annBdryEdges S ∧ r_cut < plTorusDist (Φ_col e.1) ∧ r_cut < plTorusDist (Φ_col e.2)) ∨
        (Φ_col e.1 ∈ planarFrameBdry c r_cut ∧ Φ_col e.2 ∈ planarFrameBdry c r_cut) := by
      intro e he
      rcases (hBdryHi e).mp he with ⟨heS, he_dir_hi⟩ | ⟨he_dir_hi, hrev_lo⟩
      · left
        obtain ⟨t, ht_hi, _, he1, he2, _⟩ := hDirEdgeTri S_hi he_dir_hi
        have hge := ((hMem_hi t).mp ht_hi).2
        have hne1 : plTorusDist (Φ_col e.1) ≠ r_cut :=
          hBdryNe e.1 ⟨e, heS, left_mem_segment ℝ e.1 e.2⟩
        have hne2 : plTorusDist (Φ_col e.2) ≠ r_cut :=
          hBdryNe e.2 ⟨e, heS, right_mem_segment ℝ e.1 e.2⟩
        exact ⟨heS,
          lt_of_le_of_ne (hge e.1 (subset_convexHull ℝ _ he1)) hne1.symm,
          lt_of_le_of_ne (hge e.2 (subset_convexHull ℝ _ he2)) hne2.symm⟩
      · right
        obtain ⟨t₁, ht₁_hi, _, he1_1, he2_1, _⟩ := hDirEdgeTri S_hi he_dir_hi
        obtain ⟨t₂, ht₂_lo, _, he2_2, he1_2, _⟩ := hDirEdgeTri S_lo hrev_lo
        have hge := ((hMem_hi t₁).mp ht₁_hi).2
        have hle := ((hMem_lo t₂).mp ht₂_lo).2
        have hd1 : plTorusDist (Φ_col e.1) = r_cut :=
          le_antisymm (hle e.1 (subset_convexHull ℝ _ he1_2))
            (hge e.1 (subset_convexHull ℝ _ he1_1))
        have hd2 : plTorusDist (Φ_col e.2) = r_cut :=
          le_antisymm (hle e.2 (subset_convexHull ℝ _ he2_2))
            (hge e.2 (subset_convexHull ℝ _ he2_1))
        have ht₁_S : t₁ ∈ S := ((hMem_hi t₁).mp ht₁_hi).1
        have hb1 := hBuf t₁ ht₁_S ⟨e.1, subset_convexHull ℝ _ he1_1, hd1⟩
          e.1 (subset_convexHull ℝ _ he1_1)
        have hb2 := hBuf t₁ ht₁_S ⟨e.2, subset_convexHull ℝ _ he2_1, hd2⟩
          e.2 (subset_convexHull ℝ _ he2_1)
        exact ⟨(hCollarPt e.1 ⟨t₁, ht₁_S, subset_convexHull ℝ _ he1_1⟩ hb1.1 hb1.2).2.2.2.2 hd1,
          (hCollarPt e.2 ⟨t₁, ht₁_S, subset_convexHull ℝ _ he2_1⟩ hb2.1 hb2.2).2.2.2.2 hd2⟩

    have hBdryEdges_conv : ∀ e ∈ annBdryEdges S,
        (plTorusDist (Φ_col e.1) < r_cut → e ∈ annBdryEdges S_lo) ∧
        (r_cut < plTorusDist (Φ_col e.1) → e ∈ annBdryEdges S_hi) := by
      intro e heS
      obtain ⟨t, htS, he_t, he1, _, _⟩ := hDirEdgeTri S (List.mem_filter.mp heS).1
      have he1_tri : e.1 ∈ annTriSet t := subset_convexHull ℝ _ he1
      refine ⟨?_, ?_⟩
      · intro hlt
        have ht_lo : t ∈ S_lo := by
          refine (hMem_lo t).mpr ⟨htS, ?_⟩
          rcases (hTriS t htS).2.2.2.2.2.2 with hle | hge
          · exact hle
          · exfalso; linarith [hge e.1 he1_tri]
        exact (hBdryLo e).mpr (Or.inl ⟨heS, List.mem_flatMap.mpr ⟨t, ht_lo, he_t⟩⟩)
      · intro hgt
        have ht_hi : t ∈ S_hi := by
          refine (hMem_hi t).mpr ⟨htS, ?_⟩
          rcases (hTriS t htS).2.2.2.2.2.2 with hle | hge
          · exfalso; linarith [hle e.1 he1_tri]
          · exact hge
        exact (hBdryHi e).mpr (Or.inl ⟨heS, List.mem_flatMap.mpr ⟨t, ht_hi, he_t⟩⟩)

    have hBdryCarr_lo : annBdryCarrier S_lo =
        {y : R3 | y ∈ annBdryCarrier S ∧ plTorusDist (Φ_col y) < r_cut} ∪
        (β '' planarFrameBdry c r_cut) := by
      ext y
      constructor
      · rintro ⟨e, he_lo, hy_seg⟩
        rcases (hBdryLo e).mp he_lo with ⟨heS, he_dir_lo⟩ | ⟨he_dir_lo, hrev_hi⟩
        · left
          obtain ⟨t, ht_lo, _, _, _, hseg_t⟩ := hDirEdgeTri S_lo he_dir_lo
          have hy_le : plTorusDist (Φ_col y) ≤ r_cut := ((hMem_lo t).mp ht_lo).2 y (hseg_t hy_seg)
          have hy_bdry : y ∈ annBdryCarrier S := ⟨e, heS, hy_seg⟩
          exact ⟨hy_bdry, lt_of_le_of_ne hy_le (hBdryNe y hy_bdry)⟩
        · right
          obtain ⟨t₁, ht₁_lo, _, _, _, hseg_1⟩ := hDirEdgeTri S_lo he_dir_lo
          obtain ⟨t₂, ht₂_hi, _, _, _, hseg_2⟩ := hDirEdgeTri S_hi hrev_hi
          have hy_t₁ : y ∈ annTriSet t₁ := hseg_1 hy_seg
          have hy_t₂ : y ∈ annTriSet t₂ := hseg_2 (by rwa [segment_symm ℝ e.2 e.1])
          have hy_eq : plTorusDist (Φ_col y) = r_cut :=
            le_antisymm (((hMem_lo t₁).mp ht₁_lo).2 y hy_t₁) (((hMem_hi t₂).mp ht₂_hi).2 y hy_t₂)
          obtain ⟨_, hβy, _, _, hbdry_imp⟩ :=
            hCollarPt y ⟨t₁, ((hMem_lo t₁).mp ht₁_lo).1, hy_t₁⟩ (by linarith) (by linarith)
          exact ⟨Φ_col y, hbdry_imp hy_eq, hβy⟩
      · rintro (⟨⟨e, heS, hy_seg⟩, hy_lt⟩ | ⟨u, hu_bdry, rfl⟩)
        · obtain ⟨t, htS, he_t, _, _, hseg_t⟩ := hDirEdgeTri S (List.mem_filter.mp heS).1
          have ht_lo : t ∈ S_lo := by
            refine (hMem_lo t).mpr ⟨htS, ?_⟩
            rcases (hTriS t htS).2.2.2.2.2.2 with hle | hge
            · exact hle
            · exfalso; linarith [hge y (hseg_t hy_seg)]
          exact ⟨e, (hBdryLo e).mpr (Or.inl ⟨heS, List.mem_flatMap.mpr ⟨t, ht_lo, he_t⟩⟩), hy_seg⟩
        · exact (hSeamInBdry u hu_bdry).1

    have hBdryCarr_hi : annBdryCarrier S_hi =
        {y : R3 | y ∈ annBdryCarrier S ∧ r_cut < plTorusDist (Φ_col y)} ∪
        (β '' planarFrameBdry c r_cut) := by
      ext y
      constructor
      · rintro ⟨e, he_hi, hy_seg⟩
        rcases (hBdryHi e).mp he_hi with ⟨heS, he_dir_hi⟩ | ⟨he_dir_hi, hrev_lo⟩
        · left
          obtain ⟨t, ht_hi, _, _, _, hseg_t⟩ := hDirEdgeTri S_hi he_dir_hi
          have hy_ge : r_cut ≤ plTorusDist (Φ_col y) := ((hMem_hi t).mp ht_hi).2 y (hseg_t hy_seg)
          have hy_bdry : y ∈ annBdryCarrier S := ⟨e, heS, hy_seg⟩
          exact ⟨hy_bdry, lt_of_le_of_ne hy_ge (hBdryNe y hy_bdry).symm⟩
        · right
          obtain ⟨t₁, ht₁_hi, _, _, _, hseg_1⟩ := hDirEdgeTri S_hi he_dir_hi
          obtain ⟨t₂, ht₂_lo, _, _, _, hseg_2⟩ := hDirEdgeTri S_lo hrev_lo
          have hy_t₁ : y ∈ annTriSet t₁ := hseg_1 hy_seg
          have hy_t₂ : y ∈ annTriSet t₂ := hseg_2 (by rwa [segment_symm ℝ e.2 e.1])
          have hy_eq : plTorusDist (Φ_col y) = r_cut :=
            le_antisymm (((hMem_lo t₂).mp ht₂_lo).2 y hy_t₂) (((hMem_hi t₁).mp ht₁_hi).2 y hy_t₁)
          obtain ⟨_, hβy, _, _, hbdry_imp⟩ :=
            hCollarPt y ⟨t₁, ((hMem_hi t₁).mp ht₁_hi).1, hy_t₁⟩ (by linarith) (by linarith)
          exact ⟨Φ_col y, hbdry_imp hy_eq, hβy⟩
      · rintro (⟨⟨e, heS, hy_seg⟩, hy_gt⟩ | ⟨u, hu_bdry, rfl⟩)
        · obtain ⟨t, htS, he_t, _, _, hseg_t⟩ := hDirEdgeTri S (List.mem_filter.mp heS).1
          have ht_hi : t ∈ S_hi := by
            refine (hMem_hi t).mpr ⟨htS, ?_⟩
            rcases (hTriS t htS).2.2.2.2.2.2 with hle | hge
            · exfalso; linarith [hle y (hseg_t hy_seg)]
            · exact hge
          exact ⟨e, (hBdryHi e).mpr (Or.inl ⟨heS, List.mem_flatMap.mpr ⟨t, ht_hi, he_t⟩⟩), hy_seg⟩
        · exact (hSeamInBdry u hu_bdry).2

    exact ⟨S_lo, S_hi, hOri_lo, hOri_hi, hChi_add, hMem_lo, hMem_hi, hCent_lo, hCent_hi,
      hCarr_lo, hCarr_hi, hBdryCarr_lo, hBdryCarr_hi, hBdryEdges_lo, hBdryEdges_hi, hBdryEdges_conv⟩

  
  
  
  have hK_bounds : ∀ y ∈ annSurfCarrier K,
      19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64 :=
    fun y hy => ⟨(hK_sub hy).2.1, (hK_sub hy).2.2⟩

  have hCol_out_full : {y : R3 | y ∈ annSurfCarrier K ∧
      57 / 128 - δ_col ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64} =
      β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    rw [← hCol_out]
    ext y
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hK_bounds y h.1).2⟩⟩

  have hCol_in_full : {y : R3 | y ∈ annSurfCarrier K ∧
      19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
      β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} := by
    rw [← hCol_in]
    ext y
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hK_bounds y h.1).1, h.2⟩⟩

  have hBdry_Kcut_pf : annBdryCarrier K_cut =
      (β_out '' planarFrameBdry c (29 / 64)) ∪ (β_in '' planarFrameBdry c (19 / 64)) := by
    rw [hBdry_Kcut, hK_bdry,
      (hPF_eq c hc_Ioo).2 (29 / 64) (by norm_num) (by norm_num),
      (hPF_eq c hc_Ioo).2 (19 / 64) (by norm_num) (by norm_num)]

  have hRad_out29 : ∀ y ∈ β_out '' planarFrameBdry c (29 / 64),
      plTorusDist (Φ_col y) = 29 / 64 :=
    hBdryRad β_out (7 / 16) (1 / 2) (29 / 64) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hInv_βout
  have hRad_out_r₂ : ∀ y ∈ β_out '' planarFrameBdry c r₂, plTorusDist (Φ_col y) = r₂ :=
    hBdryRad β_out (7 / 16) (1 / 2) r₂ (by norm_num) (by linarith) (by linarith)
      (by norm_num) hInv_βout
  have hRad_in19 : ∀ y ∈ β_in '' planarFrameBdry c (19 / 64),
      plTorusDist (Φ_col y) = 19 / 64 :=
    hBdryRad β_in (1 / 4) (5 / 16) (19 / 64) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hInv_βin
  have hRad_in_r₁ : ∀ y ∈ β_in '' planarFrameBdry c r₁, plTorusDist (Φ_col y) = r₁ :=
    hBdryRad β_in (1 / 4) (5 / 16) r₁ (by norm_num) (by linarith) (by linarith)
      (by norm_num) hInv_βin

  
  obtain ⟨K_le_r2, K_cap_out, hOri_ler2, hOri_capout, hChi_cut1, hMem_ler2, hMem_capout,
      hCent_ler2, _hCent_capout, hCarr_ler2, hCarr_capout, hBdry_ler2, hBdry_capout,
      hBE_ler2, _hBE_capout, _hBE_conv1⟩ :=
    hSingleCut β_out (7 / 16) (1 / 2) (57 / 128 - δ_col) r₂ (29 / 64) K_cut
      (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      hOri_Kcut hCont_βout hInv_βout
      (by rw [hCarr_Kcut]
          exact hSubBand β_out (annSurfCarrier K) (7 / 16) (1 / 2)
            (57 / 128 - δ_col) (29 / 64) (57 / 128 - δ_col) (29 / 64)
            (by norm_num) (by linarith) le_rfl (by linarith) le_rfl (by norm_num) (by norm_num)
            hInv_βout hCol_out_full)
      (by intro t ht ⟨y₀, hy₀, hy₀_eq⟩ y hy
          have hy_K : y ∈ annSurfCarrier K := by rw [← hCarr_Kcut]; exact ⟨t, ht, hy⟩
          refine ⟨?_, (hK_bounds y hy_K).2⟩
          rcases (hTri_cut t ht).2.2.2.2.2.2 r_c (by simp [cutoffList]) with hle | hge
          · exfalso; linarith [hle y₀ hy₀]
          · linarith [hge y hy])
      (by intro y hy
          rw [hBdry_Kcut_pf] at hy
          rcases hy with h29 | h19
          · rw [hRad_out29 y h29]; linarith
          · rw [hRad_in19 y h19]; linarith)
      (by intro t ht
          obtain ⟨hA, hg, h0, h2, hd1, hd2, hcut⟩ := hTri_cut t ht
          exact ⟨hA, hg, h0, h2, hd1, hd2, hcut r₂ (by simp [cutoffList])⟩)

  have hCarr_capout_pf : annSurfCarrier K_cap_out = β_out '' planarFrame c r₂ (29 / 64) := by
    rw [hCarr_capout, hCarr_Kcut]
    have hEqSet : {y : R3 | y ∈ annSurfCarrier K ∧ r₂ ≤ plTorusDist (Φ_col y)} =
        {y : R3 | y ∈ annSurfCarrier K ∧ r₂ ≤ plTorusDist (Φ_col y) ∧
          plTorusDist (Φ_col y) ≤ 29 / 64} := by
      ext y; exact ⟨fun h => ⟨h.1, h.2, (hK_bounds y h.1).2⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [hEqSet]
    exact hSubBand β_out (annSurfCarrier K) (7 / 16) (1 / 2)
      (57 / 128 - δ_col) (29 / 64) r₂ (29 / 64)
      (by norm_num) (by linarith) (by linarith) (by linarith) le_rfl (by norm_num) (by norm_num)
      hInv_βout hCol_out_full

  have hBdry_capout_pf : annBdryCarrier K_cap_out =
      (β_out '' planarFrameBdry c r₂) ∪ (β_out '' planarFrameBdry c (29 / 64)) := by
    have hFilt : {y : R3 | y ∈ annBdryCarrier K_cut ∧ r₂ < plTorusDist (Φ_col y)} =
        β_out '' planarFrameBdry c (29 / 64) := by
      rw [hBdry_Kcut_pf]
      ext y; constructor
      · rintro ⟨h29 | h19, hgt⟩
        · exact h29
        · exfalso; rw [hRad_in19 y h19] at hgt; linarith
      · intro h29
        exact ⟨Or.inl h29, by rw [hRad_out29 y h29]; linarith⟩
    rw [hBdry_capout, hFilt, Set.union_comm]

  have hChi_capout : annNegTwoChi K_cap_out = 0 :=
    hCapChi β_out (7 / 16) (1 / 2) r₂ (29 / 64) K_cap_out
      (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) hInv_βout hOri_capout
      (fun t ht => (hTri_cut t ((hMem_capout t).mp ht).1).1) hCarr_capout_pf hBdry_capout_pf

  have hBdry_ler2_pf : annBdryCarrier K_le_r2 =
      (β_in '' planarFrameBdry c (19 / 64)) ∪ (β_out '' planarFrameBdry c r₂) := by
    have hFilt : {y : R3 | y ∈ annBdryCarrier K_cut ∧ plTorusDist (Φ_col y) < r₂} =
        β_in '' planarFrameBdry c (19 / 64) := by
      rw [hBdry_Kcut_pf]
      ext y; constructor
      · rintro ⟨h29 | h19, hlt⟩
        · exfalso; rw [hRad_out29 y h29] at hlt; linarith
        · exact h19
      · intro h19
        exact ⟨Or.inr h19, by rw [hRad_in19 y h19]; linarith⟩
    rw [hBdry_ler2, hFilt]

  
  obtain ⟨K_cap_in, K_raw, hOri_capin, hOri_raw, hChi_cut2, hMem_capin, hMem_raw,
      _hCent_capin, hCent_raw_lo, hCarr_capin, hCarr_raw, hBdry_capin, hBdry_raw,
      _hBE_capin, hBE_raw_step, _hBE_conv2⟩ :=
    hSingleCut β_in (1 / 4) (5 / 16) (19 / 64) r₁ (39 / 128 + δ_col) K_le_r2
      le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
      hOri_ler2 hCont_βin hInv_βin
      (by rw [hCarr_ler2, hCarr_Kcut]
          have hEqSet : {y : R3 | y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ plTorusDist (Φ_col z) ≤ r₂} ∧
              19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
              {y : R3 | y ∈ annSurfCarrier K ∧
                19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} := by
            ext y
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.2]⟩, h.2⟩⟩
          rw [hEqSet]
          exact hSubBand β_in (annSurfCarrier K) (1 / 4) (5 / 16)
            (19 / 64) (39 / 128 + δ_col) (19 / 64) (39 / 128 + δ_col)
            le_rfl (by norm_num) le_rfl (by linarith) le_rfl (by linarith) (by norm_num)
            hInv_βin hCol_in_full)
      (by intro t ht ⟨y₀, hy₀, hy₀_eq⟩ y hy
          have ht_cut : t ∈ K_cut := ((hMem_ler2 t).mp ht).1
          have hy_K : y ∈ annSurfCarrier K := by rw [← hCarr_Kcut]; exact ⟨t, ht_cut, hy⟩
          refine ⟨(hK_bounds y hy_K).1, ?_⟩
          rcases (hTri_cut t ht_cut).2.2.2.2.2.2 r_b (by simp [cutoffList]) with hle | hge
          · linarith [hle y hy]
          · exfalso; linarith [hge y₀ hy₀])
      (by intro y hy
          rw [hBdry_ler2_pf] at hy
          rcases hy with h19 | hr2
          · rw [hRad_in19 y h19]; linarith
          · rw [hRad_out_r₂ y hr2]; linarith)
      (by intro t ht
          have ht_cut : t ∈ K_cut := ((hMem_ler2 t).mp ht).1
          obtain ⟨hA, hg, h0, h2, hd1, hd2, hcut⟩ := hTri_cut t ht_cut
          exact ⟨hA, hg, h0, h2, hd1, hd2, hcut r₁ (by simp [cutoffList])⟩)

  have hCarr_capin_pf : annSurfCarrier K_cap_in = β_in '' planarFrame c (19 / 64) r₁ := by
    rw [hCarr_capin, hCarr_ler2, hCarr_Kcut]
    have hEqSet : {y : R3 | y ∈ {z : R3 | z ∈ annSurfCarrier K ∧ plTorusDist (Φ_col z) ≤ r₂} ∧
        plTorusDist (Φ_col y) ≤ r₁} =
        {y : R3 | y ∈ annSurfCarrier K ∧
          19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₁} := by
      ext y
      exact ⟨fun h => ⟨h.1.1, (hK_bounds y h.1.1).1, h.2⟩,
        fun h => ⟨⟨h.1, by linarith [h.2.2]⟩, h.2.2⟩⟩
    rw [hEqSet]
    exact hSubBand β_in (annSurfCarrier K) (1 / 4) (5 / 16)
      (19 / 64) (39 / 128 + δ_col) (19 / 64) r₁
      le_rfl (by norm_num) le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)
      hInv_βin hCol_in_full

  have hBdry_capin_pf : annBdryCarrier K_cap_in =
      (β_in '' planarFrameBdry c (19 / 64)) ∪ (β_in '' planarFrameBdry c r₁) := by
    have hFilt : {y : R3 | y ∈ annBdryCarrier K_le_r2 ∧ plTorusDist (Φ_col y) < r₁} =
        β_in '' planarFrameBdry c (19 / 64) := by
      rw [hBdry_ler2_pf]
      ext y; constructor
      · rintro ⟨h19 | hr2, hlt⟩
        · exact h19
        · exfalso; rw [hRad_out_r₂ y hr2] at hlt; linarith
      · intro h19
        exact ⟨Or.inl h19, by rw [hRad_in19 y h19]; linarith⟩
    rw [hBdry_capin, hFilt]

  have hChi_capin : annNegTwoChi K_cap_in = 0 :=
    hCapChi β_in (1 / 4) (5 / 16) (19 / 64) r₁ K_cap_in
      le_rfl (by norm_num) (by linarith) (by linarith) (by norm_num) hInv_βin hOri_capin
      (fun t ht => (hTri_cut t (((hMem_ler2 t).mp ((hMem_capin t).mp ht).1).1)).1)
      hCarr_capin_pf hBdry_capin_pf

  have hChi_raw_eq : annNegTwoChi K_raw = annNegTwoChi K := by
    linarith [hChi_Kcut, hChi_cut1, hChi_capout, hChi_cut2, hChi_capin]

  have hCarr_raw_eq : annSurfCarrier K_raw =
      {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} := by
    rw [hCarr_raw, hCarr_ler2, hCarr_Kcut]
    ext y; simp only [Set.mem_setOf_eq]; tauto

  have hBdry_raw_eq : annBdryCarrier K_raw =
      (β_in '' planarFrameBdry c r₁) ∪ (β_out '' planarFrameBdry c r₂) := by
    have hFilt : {y : R3 | y ∈ annBdryCarrier K_le_r2 ∧ r₁ < plTorusDist (Φ_col y)} =
        β_out '' planarFrameBdry c r₂ := by
      rw [hBdry_ler2_pf]
      ext y; constructor
      · rintro ⟨h19 | hr2, hgt⟩
        · exfalso; rw [hRad_in19 y h19] at hgt; linarith
        · exact hr2
      · intro hr2
        exact ⟨Or.inr hr2, by rw [hRad_out_r₂ y hr2]; linarith⟩
    rw [hBdry_raw, hFilt, Set.union_comm]

  
  obtain ⟨K_in, _K_gt_rb, hOri_in, _hOri_gtrb, _hChi_cut3, hMem_in, _hMem_gtrb,
      _hCent_in, _hCent_gtrb, hCarr_in, _hCarr_gtrb, _hBdry_in, _hBdry_gtrb,
      hBE_in_step, _hBE_gtrb, hBE_conv3⟩ :=
    hSingleCut β_in (1 / 4) (5 / 16) r₁ r_b (39 / 128 + δ_col) K_raw
      le_rfl (by linarith) hr₁_lt_rb (by linarith) (by linarith) (by norm_num)
      hOri_raw hCont_βin hInv_βin
      (by rw [hCarr_raw_eq]
          have hEqSet : {y : R3 | y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
              r₁ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ r₂} ∧
              r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
              {y : R3 | y ∈ annSurfCarrier K ∧
                r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} := by
            ext y
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, by linarith [h.2.2]⟩, h.2⟩⟩
          rw [hEqSet]
          exact hSubBand β_in (annSurfCarrier K) (1 / 4) (5 / 16)
            (19 / 64) (39 / 128 + δ_col) r₁ (39 / 128 + δ_col)
            le_rfl (by norm_num) (by linarith) (by linarith) le_rfl (by linarith) (by norm_num)
            hInv_βin hCol_in_full)
      (by intro t ht ⟨y₀, hy₀, hy₀_eq⟩ y hy
          have ht_ler2 : t ∈ K_le_r2 := ((hMem_raw t).mp ht).1
          have ht_cut : t ∈ K_cut := ((hMem_ler2 t).mp ht_ler2).1
          refine ⟨((hMem_raw t).mp ht).2 y hy, ?_⟩
          rcases (hTri_cut t ht_cut).2.2.2.2.2.2 r_buf_in (by simp [cutoffList]) with hle | hge
          · linarith [hle y hy]
          · exfalso; linarith [hge y₀ hy₀])
      (by intro y hy
          rw [hBdry_raw_eq] at hy
          rcases hy with hr1 | hr2
          · rw [hRad_in_r₁ y hr1]; linarith
          · rw [hRad_out_r₂ y hr2]; linarith)
      (by intro t ht
          have ht_cut : t ∈ K_cut := ((hMem_ler2 t).mp ((hMem_raw t).mp ht).1).1
          obtain ⟨hA, hg, h0, h2, hd1, hd2, hcut⟩ := hTri_cut t ht_cut
          exact ⟨hA, hg, h0, h2, hd1, hd2, hcut r_b (by simp [cutoffList])⟩)

  have hCarr_in_eq : annSurfCarrier K_in = β_in '' planarFrame c r₁ r_b := by
    rw [hCarr_in, hCarr_raw_eq]
    have hEqSet : {y : R3 | y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
        r₁ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ r₂} ∧
        plTorusDist (Φ_col y) ≤ r_b} =
        {y : R3 | y ∈ annSurfCarrier K ∧
          r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_b} := by
      ext y
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, by linarith [h.2.2]⟩, h.2.2⟩⟩
    rw [hEqSet]
    exact hSubBand β_in (annSurfCarrier K) (1 / 4) (5 / 16)
      (19 / 64) (39 / 128 + δ_col) r₁ r_b
      le_rfl (by norm_num) (by linarith) (le_of_lt hr₁_lt_rb) (by linarith) (by linarith)
      (by norm_num) hInv_βin hCol_in_full

  
  obtain ⟨_K_lt_rc, K_out, _hOri_ltrc, hOri_out, _hChi_cut4, _hMem_ltrc, hMem_out,
      _hCent_ltrc, _hCent_out, _hCarr_ltrc, hCarr_out, _hBdry_ltrc, _hBdry_out,
      _hBE_ltrc, hBE_out_step, hBE_conv4⟩ :=
    hSingleCut β_out (7 / 16) (1 / 2) (57 / 128 - δ_col) r_c r₂ K_raw
      (by norm_num) (by linarith) (by linarith) hrc_lt_r₂ (by linarith) (by norm_num)
      hOri_raw hCont_βout hInv_βout
      (by rw [hCarr_raw_eq]
          have hEqSet : {y : R3 | y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
              r₁ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ r₂} ∧
              57 / 128 - δ_col ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} =
              {y : R3 | y ∈ annSurfCarrier K ∧
                57 / 128 - δ_col ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} := by
            ext y
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.1], h.2.2⟩, h.2⟩⟩
          rw [hEqSet]
          exact hSubBand β_out (annSurfCarrier K) (7 / 16) (1 / 2)
            (57 / 128 - δ_col) (29 / 64) (57 / 128 - δ_col) r₂
            (by norm_num) (by linarith) le_rfl (by linarith) (by linarith) (by norm_num)
            (by norm_num) hInv_βout hCol_out_full)
      (by intro t ht ⟨y₀, hy₀, hy₀_eq⟩ y hy
          have ht_ler2 : t ∈ K_le_r2 := ((hMem_raw t).mp ht).1
          have ht_cut : t ∈ K_cut := ((hMem_ler2 t).mp ht_ler2).1
          refine ⟨?_, ((hMem_ler2 t).mp ht_ler2).2 y hy⟩
          rcases (hTri_cut t ht_cut).2.2.2.2.2.2 r_buf_out (by simp [cutoffList]) with hle | hge
          · exfalso; linarith [hle y₀ hy₀]
          · linarith [hge y hy])
      (by intro y hy
          rw [hBdry_raw_eq] at hy
          rcases hy with hr1 | hr2
          · rw [hRad_in_r₁ y hr1]; linarith
          · rw [hRad_out_r₂ y hr2]; linarith)
      (by intro t ht
          have ht_cut : t ∈ K_cut := ((hMem_ler2 t).mp ((hMem_raw t).mp ht).1).1
          obtain ⟨hA, hg, h0, h2, hd1, hd2, hcut⟩ := hTri_cut t ht_cut
          exact ⟨hA, hg, h0, h2, hd1, hd2, hcut r_c (by simp [cutoffList])⟩)

  have hCarr_out_eq : annSurfCarrier K_out = β_out '' planarFrame c r_c r₂ := by
    rw [hCarr_out, hCarr_raw_eq]
    have hEqSet : {y : R3 | y ∈ {z : R3 | z ∈ annSurfCarrier K ∧
        r₁ ≤ plTorusDist (Φ_col z) ∧ plTorusDist (Φ_col z) ≤ r₂} ∧
        r_c ≤ plTorusDist (Φ_col y)} =
        {y : R3 | y ∈ annSurfCarrier K ∧
          r_c ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} := by
      ext y
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.1], h.2.2⟩, h.2.1⟩⟩
    rw [hEqSet]
    exact hSubBand β_out (annSurfCarrier K) (7 / 16) (1 / 2)
      (57 / 128 - δ_col) (29 / 64) r_c r₂
      (by norm_num) (by linarith) (by linarith) (le_of_lt hrc_lt_r₂) (by linarith) (by norm_num)
      (by norm_num) hInv_βout hCol_out_full

  
  have hKin_ne : K_in ≠ [] := by
    intro hNil
    obtain ⟨u, hu⟩ := hFrameNonempty r₁ r_b (by linarith) (le_of_lt hr₁_lt_rb) (by linarith)
    have hmem : β_in u ∈ annSurfCarrier K_in := by rw [hCarr_in_eq]; exact ⟨u, hu, rfl⟩
    rw [hNil] at hmem
    rcases hmem with ⟨_, h, _⟩
    exact List.not_mem_nil h

  have hKout_ne : K_out ≠ [] := by
    intro hNil
    obtain ⟨u, hu⟩ := hFrameNonempty r_c r₂ (by linarith) (le_of_lt hrc_lt_r₂) (by linarith)
    have hmem : β_out u ∈ annSurfCarrier K_out := by rw [hCarr_out_eq]; exact ⟨u, hu, rfl⟩
    rw [hNil] at hmem
    rcases hmem with ⟨_, h, _⟩
    exact List.not_mem_nil h

  have hKraw_ne : K_raw ≠ [] := by
    intro hNil
    cases h : K_in with
    | nil => exact hKin_ne h
    | cons t ts =>
      have ht_raw : t ∈ K_raw := ((hMem_in t).mp (by rw [h]; simp)).1
      rw [hNil] at ht_raw
      exact List.not_mem_nil ht_raw

  
  have hBE_raw_final : ∀ e ∈ annBdryEdges K_raw,
      (Φ_col e.1 ∈ planarFrameBdry c r₁ ∧ Φ_col e.2 ∈ planarFrameBdry c r₁ ∧
        e ∈ annBdryEdges K_in) ∨
      (Φ_col e.1 ∈ planarFrameBdry c r₂ ∧ Φ_col e.2 ∈ planarFrameBdry c r₂ ∧
        e ∈ annBdryEdges K_out) := by
    intro e he
    rcases hBE_raw_step e he with ⟨he_ler2, h1_gt_r1, _⟩ | ⟨hb1_r1, hb2_r1⟩
    · rcases hBE_ler2 e he_ler2 with ⟨he_Kcut, h1_lt_r2, _⟩ | ⟨hb1_r2, hb2_r2⟩
      · exfalso
        have he1_bdry : e.1 ∈ annBdryCarrier K_cut := ⟨e, he_Kcut, left_mem_segment ℝ e.1 e.2⟩
        rw [hBdry_Kcut_pf] at he1_bdry
        rcases he1_bdry with h29 | h19
        · rw [hRad_out29 e.1 h29] at h1_lt_r2; linarith
        · rw [hRad_in19 e.1 h19] at h1_gt_r1; linarith
      · right
        have hd1 : plTorusDist (Φ_col e.1) = r₂ :=
          (hBdryDist r₂ (by linarith) (by linarith) (Φ_col e.1) hb1_r2).1
        exact ⟨hb1_r2, hb2_r2, (hBE_conv4 e he).2 (by linarith)⟩
    · left
      have hd1 : plTorusDist (Φ_col e.1) = r₁ :=
        (hBdryDist r₁ (by linarith) (by linarith) (Φ_col e.1) hb1_r1).1
      exact ⟨hb1_r1, hb2_r1, (hBE_conv3 e he).1 (by linarith)⟩

  have hBE_in_final : ∀ e ∈ annBdryEdges K_in,
      (e ∈ annBdryEdges K_raw ∧ Φ_col e.1 ∈ planarFrameBdry c r₁ ∧
        Φ_col e.2 ∈ planarFrameBdry c r₁) ∨
      (Φ_col e.1 ∈ planarFrameBdry c r_b ∧ Φ_col e.2 ∈ planarFrameBdry c r_b) := by
    intro e he
    rcases hBE_in_step e he with ⟨he_raw, hlt_rb, _⟩ | hb_rb
    · left
      rcases hBE_raw_final e he_raw with ⟨hb1, hb2, _⟩ | ⟨hb1_r2, _, _⟩
      · exact ⟨he_raw, hb1, hb2⟩
      · exfalso
        have hd1 := (hBdryDist r₂ (by linarith) (by linarith) (Φ_col e.1) hb1_r2).1
        linarith
    · exact Or.inr hb_rb

  have hBE_out_final : ∀ e ∈ annBdryEdges K_out,
      (e ∈ annBdryEdges K_raw ∧ Φ_col e.1 ∈ planarFrameBdry c r₂ ∧
        Φ_col e.2 ∈ planarFrameBdry c r₂) ∨
      (Φ_col e.1 ∈ planarFrameBdry c r_c ∧ Φ_col e.2 ∈ planarFrameBdry c r_c) := by
    intro e he
    rcases hBE_out_step e he with ⟨he_raw, hgt_rc, _⟩ | hb_rc
    · left
      rcases hBE_raw_final e he_raw with ⟨hb1_r1, _, _⟩ | ⟨hb1, hb2, _⟩
      · exfalso
        have hd1 := (hBdryDist r₁ (by linarith) (by linarith) (Φ_col e.1) hb1_r1).1
        linarith
      · exact ⟨he_raw, hb1, hb2⟩
    · exact Or.inr hb_rc

  
  refine ⟨K_raw, K_in, K_out,
    hKraw_ne, hKin_ne, hKout_ne,
    hOri_raw, hOri_in, hOri_out,
    hCarr_raw_eq, hBdry_raw_eq, hChi_raw_eq,
    hCarr_in_eq, hCarr_out_eq,
    hMem_in, hMem_out,
    ?_, hBE_raw_final, hBE_in_final, hBE_out_final⟩
  intro t ht
  have ht_ler2 : t ∈ K_le_r2 := ((hMem_raw t).mp ht).1
  have ht_cut : t ∈ K_cut := ((hMem_ler2 t).mp ht_ler2).1
  obtain ⟨hAff_t, hGr_t, _, _, hOctD1, hOctD2, hCut_t⟩ := hTri_cut t ht_cut
  exact ⟨hAff_t, hGr_t,
    hCent_raw_lo t ht,
    hCent_ler2 t ht_ler2,
    hCut_t r_b (by simp [cutoffList]),
    hCut_t r_c (by simp [cutoffList]),
    hOctD1, hOctD2⟩


theorem csus_ct_swap23_and_planar_det02_dichotomy : (∀ S : List AnnTri3, IsOrientedTriSurf2 S →
      (let S' := S.map (fun t => (t.1, t.2.2, t.2.1))
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) ∧
    (∀ c a b : ℝ, 0 ≤ a → a ≤ b → IsPreconnected (planarFrame c a b)) ∧
    (∀ (c : ℝ) (T : List AnnTri3),
      IsOrientedTriSurf2 T →
      IsPreconnected (annSurfCarrier T) →
      (∀ u ∈ annSurfCarrier T, u 1 = c) →
      (∀ d ∈ T, 0 < annTriDet02 d) ∨ (∀ d ∈ T, annTriDet02 d < 0)) :=
by
  have hTriDist : ∀ t : AnnTri3, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t hnc
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      apply hnc
      refine (collinear_pair ℝ t.2.1 t.2.2).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl h12
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro h23
      apply hnc
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h23
      · exact Or.inr rfl
    · intro h31
      apply hnc
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl h31

  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro K v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hDecTrue : ∀ {P : Prop} (h : P),
      @decide P (Classical.propDecidable P) = true :=
    fun {P} h => @decide_eq_true P (Classical.propDecidable P) h

  have hDecFalse : ∀ {P : Prop} (h : ¬ P),
      ¬ (@decide P (Classical.propDecidable P) = true) := by
    intro P h hdec
    exact h (@of_decide_eq_true P (Classical.propDecidable P) hdec)

  have hIfDecPos : ∀ {P : Prop} {inst : Decidable (@decide P (Classical.propDecidable P) = true)}
      (h : P) (x y : Option (R3 × R3)),
      @ite _ (@decide P (Classical.propDecidable P) = true) inst x y = x := by
    intro P inst h x y
    cases inst with
    | isTrue _ => rfl
    | isFalse hnot => exact absurd (hDecTrue h) hnot

  have hIfDecNeg : ∀ {P : Prop} {inst : Decidable (@decide P (Classical.propDecidable P) = true)}
      (h : ¬ P) (x y : Option (R3 × R3)),
      @ite _ (@decide P (Classical.propDecidable P) = true) inst x y = y := by
    intro P inst h x y
    cases inst with
    | isTrue hyes => exact absurd hyes (hDecFalse h)
    | isFalse _ => rfl

  have hPart1 : ∀ S : List AnnTri3, IsOrientedTriSurf2 S →
      (let S' := S.map (fun t => (t.1, t.2.2, t.2.1))
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S) := by
    intro S hS
    dsimp only
    let swap23 : AnnTri3 → AnnTri3 := fun t => (t.1, t.2.2, t.2.1)
    change (S ≠ [] → S.map swap23 ≠ []) ∧
      IsOrientedTriSurf2 (S.map swap23) ∧
      annSurfCarrier (S.map swap23) = annSurfCarrier S ∧
      annBdryCarrier (S.map swap23) = annBdryCarrier S ∧
      annNegTwoChi (S.map swap23) = annNegTwoChi S
    obtain ⟨hS_nd, hDir_nd, hNonColl, hConform, hFans⟩ := hS
    have hInj_swap : Function.Injective swap23 :=
      Function.Involutive.injective (fun ⟨_, _, _⟩ => rfl)
    have hNe_imp : S ≠ [] → S.map swap23 ≠ [] :=
      fun hne hnil => hne (List.map_eq_nil_iff.mp hnil)
    have hS'_nd : (S.map swap23).Nodup := hS_nd.map hInj_swap
    have hVset : ∀ t : AnnTri3,
        ({(swap23 t).1, (swap23 t).2.1, (swap23 t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
      intro t
      ext x
      simp only [swap23, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hTriSet : ∀ t : AnnTri3, annTriSet (swap23 t) = annTriSet t :=
      fun t => congrArg (convexHull ℝ) (hVset t)
    have hNonColl' : ∀ t' ∈ S.map swap23, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro t' ht'
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      rw [hVset t]
      exact hNonColl t ht
    have hConform' : ∀ t₁' ∈ S.map swap23, ∀ t₂' ∈ S.map swap23,
        annTriSet t₁' ∩ annTriSet t₂' =
          convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
            ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
      intro t₁' ht₁' t₂' ht₂'
      rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
      rw [hTriSet t₁, hTriSet t₂, hVset t₁, hVset t₂]
      exact hConform t₁ ht₁ t₂ ht₂
    have hCarr_eq : annSurfCarrier (S.map swap23) = annSurfCarrier S := by
      ext y
      simp only [annSurfCarrier, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        rw [hTriSet t] at hy
        exact ⟨t, ht, hy⟩
      · rintro ⟨t, ht, hy⟩
        refine ⟨swap23 t, ⟨t, ht, rfl⟩, ?_⟩
        rw [hTriSet t]
        exact hy
    have hPermVerts : (annSurfVerts (S.map swap23)).Perm (annSurfVerts S) := by
      have hnd1 : (annSurfVerts (S.map swap23)).Nodup := by
        unfold annSurfVerts
        exact @List.nodup_dedup R3 (Classical.decEq R3) _
      have hnd2 : (annSurfVerts S).Nodup := by
        unfold annSurfVerts
        exact @List.nodup_dedup R3 (Classical.decEq R3) _
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro v
      rw [hMemVerts, hMemVerts]
      simp only [List.mem_map, swap23]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩
        exact ⟨t, ht, by tauto⟩
      · rintro ⟨t, ht, hv⟩
        exact ⟨(t.1, t.2.2, t.2.1), ⟨t, ht, rfl⟩, by tauto⟩
    have hPermDir : ∀ L : List AnnTri3,
        (annDirEdges (L.map swap23)).Perm ((annDirEdges L).map Prod.swap) := by
      intro L
      induction L with
      | nil => exact List.Perm.nil
      | cons t ts ih =>
        simp only [annDirEdges, swap23, List.map_cons, List.flatMap_cons, List.map_append]
        have hHead :
            [(t.1, t.2.2), (t.2.2, t.2.1), (t.2.1, t.1)].Perm
            ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].map Prod.swap) := by
          dsimp only [List.map, Prod.swap]
          exact (List.Perm.swap (t.2.2, t.2.1) (t.1, t.2.2) [(t.2.1, t.1)]).trans
            ((List.Perm.cons (t.2.2, t.2.1) (List.Perm.swap (t.2.1, t.1) (t.1, t.2.2) [])).trans
              (List.Perm.swap (t.2.1, t.1) (t.2.2, t.2.1) [(t.1, t.2.2)]))
        exact List.Perm.append hHead ih
    have hDir'_nd : (annDirEdges (S.map swap23)).Nodup :=
      (hPermDir S).nodup_iff.mpr (hDir_nd.map Prod.swap_injective)
    have hMemDir' : ∀ e : R3 × R3,
        e ∈ annDirEdges (S.map swap23) ↔ (e.2, e.1) ∈ annDirEdges S := by
      intro e
      rw [(hPermDir S).mem_iff, List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hswap
        exact ⟨(e.2, e.1), hswap, by ext <;> rfl⟩
    have hPermBdry : (annBdryEdges (S.map swap23)).Perm ((annBdryEdges S).map Prod.swap) := by
      have hnd1 : (annBdryEdges (S.map swap23)).Nodup := by
        unfold annBdryEdges
        exact hDir'_nd.filter _
      have hnd2 : ((annBdryEdges S).map Prod.swap).Nodup := by
        unfold annBdryEdges
        exact (hDir_nd.filter _).map Prod.swap_injective
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro e
      rw [List.mem_map]
      unfold annBdryEdges
      simp only [List.mem_filter, decide_eq_true_eq]
      rw [hMemDir' e, hMemDir' (e.2, e.1)]
      dsimp only
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(e.2, e.1), ⟨h1, h2⟩, by ext <;> rfl⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
        exact ⟨h1, h2⟩
    have hBdry_eq : annBdryCarrier (S.map swap23) = annBdryCarrier S := by
      ext y
      simp only [annBdryCarrier, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e', he', hy⟩
        rw [hPermBdry.mem_iff, List.mem_map] at he'
        rcases he' with ⟨e, he, rfl⟩
        dsimp only [Prod.swap] at hy
        rw [segment_symm ℝ e.2 e.1] at hy
        exact ⟨e, he, hy⟩
      · rintro ⟨e, he, hy⟩
        refine ⟨(e.2, e.1), ?_, ?_⟩
        · rw [hPermBdry.mem_iff, List.mem_map]
          exact ⟨e, he, rfl⟩
        · rw [segment_symm ℝ e.2 e.1]
          exact hy
    have hChi_eq : annNegTwoChi (S.map swap23) = annNegTwoChi S := by
      unfold annNegTwoChi
      have hL1 : (S.map swap23).length = S.length := List.length_map swap23
      have hL2 : (annBdryEdges (S.map swap23)).length = (annBdryEdges S).length := by
        rw [hPermBdry.length_eq, List.length_map]
      have hL3 : (annSurfVerts (S.map swap23)).length = (annSurfVerts S).length :=
        hPermVerts.length_eq
      rw [hL1, hL2, hL3]
    let linkKern : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    have hKernSwap : ∀ (v : R3) (t : AnnTri3), t ∈ S →
        linkKern v (swap23 t) = (linkKern v t).map Prod.swap := by
      intro v t ht
      obtain ⟨_, h23, _⟩ := hTriDist t (hNonColl t ht)
      dsimp only [linkKern, swap23]
      by_cases hv1 : v = t.1
      · rw [hIfDecPos hv1, hIfDecPos hv1]
        rfl
      · rw [hIfDecNeg hv1, hIfDecNeg hv1]
        by_cases hv2 : v = t.2.1
        · have hv3 : v ≠ t.2.2 := fun h => h23 (hv2.symm.trans h)
          rw [hIfDecNeg hv3, hIfDecPos hv2, hIfDecPos hv2]
          rfl
        · by_cases hv3 : v = t.2.2
          · rw [hIfDecPos hv3, hIfDecNeg hv2, hIfDecPos hv3]
            rfl
          · rw [hIfDecNeg hv3, hIfDecNeg hv2, hIfDecNeg hv2, hIfDecNeg hv3]
            rfl
    have hLinkSwap : ∀ (v : R3) (L : List AnnTri3), (∀ t ∈ L, t ∈ S) →
        annLinkArrows (L.map swap23) v = (annLinkArrows L v).map Prod.swap := by
      intro v L hSub
      induction L with
      | nil => rfl
      | cons t ts ih =>
        have ht : t ∈ S := hSub t List.mem_cons_self
        have hts : ∀ u ∈ ts, u ∈ S := fun u hu => hSub u (List.mem_cons_of_mem t hu)
        change List.filterMap (linkKern v) (swap23 t :: ts.map swap23) =
          (List.filterMap (linkKern v) (t :: ts)).map Prod.swap
        rw [List.filterMap_cons, List.filterMap_cons, hKernSwap v t ht]
        cases h : linkKern v t with
        | none =>
          dsimp only [Option.map]
          exact ih hts
        | some p =>
          dsimp only [Option.map, List.map_cons]
          exact congrArg (Prod.swap p :: ·) (ih hts)
    have hFanRev : ∀ (arrows : List (R3 × R3)) (v : R3),
        IsValidVertexFan arrows v → IsValidVertexFan (arrows.map Prod.swap) v := by
      rintro arrows v ⟨us, hus_nd, hv_not, hBranch⟩
      let L : ℕ := us.length
      refine ⟨us.reverse, List.nodup_reverse.mpr hus_nd, ?_, ?_⟩
      · rwa [List.mem_reverse]
      · rcases hBranch with ⟨hL3, hPerm⟩ | ⟨hL2, hPerm⟩
        · left
          have hLpos : 0 < L := by dsimp [L] at hL3 ⊢; omega
          have hLen' : us.reverse.length = L := List.length_reverse
          refine ⟨by rw [hLen']; exact hL3, ?_⟩
          let f_cyc : Fin L → Fin L := fun i =>
            ⟨L - 1 - (i.val + 1) % L, by
              have hm := Nat.mod_lt (i.val + 1) hLpos
              omega⟩
          have hf_mod : ∀ i : Fin L, ((f_cyc i).val + 1) % L = L - 1 - i.val := by
            intro i
            have hi : i.val < L := i.isLt
            by_cases hlt : i.val + 1 < L
            · have hm1 : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
              have hv : (f_cyc i).val + 1 = L - 1 - i.val := by
                dsimp [f_cyc]; rw [hm1]; omega
              rw [hv, Nat.mod_eq_of_lt (by omega)]
            · have heq : i.val + 1 = L := by omega
              have hm1 : (i.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
              have hv : (f_cyc i).val + 1 = L := by
                dsimp [f_cyc]; rw [hm1]; omega
              rw [hv, Nat.mod_self]
              omega
          have hf_inv : Function.Involutive f_cyc := by
            intro i
            ext
            have hi : i.val < L := i.isLt
            change L - 1 - ((f_cyc i).val + 1) % L = i.val
            rw [hf_mod i]
            omega
          have hPermIdx : ((List.finRange L).map f_cyc).Perm (List.finRange L) := by
            rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange L).map hf_inv.injective)
              (List.nodup_finRange L)]
            intro j
            simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
            exact ⟨f_cyc j, hf_inv j⟩
          let g : Fin L → R3 × R3 := fun j =>
            (us[(j.val + 1) % L]'(Nat.mod_lt _ hLpos), us[j.val]'j.isLt)
          have hPermG : (((List.finRange L).map f_cyc).map g).Perm ((List.finRange L).map g) :=
            hPermIdx.map g
          have hRhs : (List.finRange L).map g =
              ((List.finRange L).map (fun j =>
                (us[j.val]'j.isLt, us[(j.val + 1) % L]'(Nat.mod_lt _ hLpos)))).map Prod.swap := by
            rw [List.map_map]
            rfl
          have hLhs : ((List.finRange L).map f_cyc).map g =
              (List.finRange us.reverse.length).map (fun i =>
                (us.reverse[i.val]'i.isLt,
                 us.reverse[(i.val + 1) % us.reverse.length]'(Nat.mod_lt _
                   (Nat.zero_lt_of_lt i.isLt)))) := by
            rw [List.map_map]
            apply List.ext_getElem
            · simp [hLen']
            · intro n hn1 hn2
              simp only [List.length_map, List.length_finRange] at hn1 hn2
              simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
              let iL : Fin L := ⟨n, hn1⟩
              have hn_rev : n < us.reverse.length := hn2
              have hmod_rev : (n + 1) % us.reverse.length < us.reverse.length :=
                Nat.mod_lt _ (by omega)
              have h1 : us.reverse[n]'hn_rev = us[L - 1 - n]'(by dsimp [L]; omega) :=
                List.getElem_reverse hn_rev
              have h2 : us.reverse[(n + 1) % us.reverse.length]'hmod_rev =
                  us[L - 1 - (n + 1) % L]'(by
                    have := Nat.mod_lt (n + 1) hLpos; dsimp [L]; omega) := by
                have htmp := List.getElem_reverse hmod_rev
                simpa only [hLen'] using htmp
              refine Prod.ext ?_ ?_
              · change us[((f_cyc iL).val + 1) % L]'_ = us.reverse[n]'hn_rev
                rw [h1]
                congr 1
                exact hf_mod iL
              · change us[(f_cyc iL).val]'_ = us.reverse[(n + 1) % us.reverse.length]'hmod_rev
                rw [h2]
          rw [← hLhs]
          exact (hPerm.map Prod.swap).trans (by rw [← hRhs]; exact hPermG.symm)
        · right
          have hLen' : us.reverse.length = L := List.length_reverse
          refine ⟨by rw [hLen']; exact hL2, ?_⟩
          let f_lin : Fin (L - 1) → Fin (L - 1) := fun i =>
            ⟨L - 2 - i.val, by omega⟩
          have hf_inv : Function.Involutive f_lin := by
            intro i
            ext
            have hi : i.val < L - 1 := i.isLt
            dsimp [f_lin]
            omega
          have hPermIdx : ((List.finRange (L - 1)).map f_lin).Perm (List.finRange (L - 1)) := by
            rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange (L - 1)).map hf_inv.injective)
              (List.nodup_finRange (L - 1))]
            intro j
            simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
            exact ⟨f_lin j, hf_inv j⟩
          let g : Fin (L - 1) → R3 × R3 := fun j =>
            (us[j.val + 1]'(by dsimp [L]; omega), us[j.val]'(by dsimp [L]; omega))
          have hPermG :
              (((List.finRange (L - 1)).map f_lin).map g).Perm ((List.finRange (L - 1)).map g) :=
            hPermIdx.map g
          have hRhs : (List.finRange (L - 1)).map g =
              ((List.finRange (L - 1)).map (fun j =>
                (us[j.val]'(by dsimp [L]; omega),
                 us[j.val + 1]'(by dsimp [L]; omega)))).map Prod.swap := by
            rw [List.map_map]
            rfl
          have hLhs : ((List.finRange (L - 1)).map f_lin).map g =
              (List.finRange (us.reverse.length - 1)).map (fun i =>
                (us.reverse[i.val]'(by omega), us.reverse[i.val + 1]'(by omega))) := by
            rw [List.map_map]
            apply List.ext_getElem
            · simp [hLen']
            · intro n hn1 hn2
              simp only [List.length_map, List.length_finRange] at hn1 hn2
              simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
              have hn_rev : n < us.reverse.length := by omega
              have hn1_rev : n + 1 < us.reverse.length := by omega
              have h1 : us.reverse[n]'hn_rev = us[L - 1 - n]'(by dsimp [L]; omega) :=
                List.getElem_reverse hn_rev
              have h2 : us.reverse[n + 1]'hn1_rev = us[L - 1 - (n + 1)]'(by dsimp [L]; omega) :=
                List.getElem_reverse hn1_rev
              refine Prod.ext ?_ ?_
              · change us[(f_lin ⟨n, hn1⟩).val + 1]'_ = us.reverse[n]'hn_rev
                rw [h1]
                congr 1
                dsimp [f_lin]
                omega
              · change us[(f_lin ⟨n, hn1⟩).val]'_ = us.reverse[n + 1]'hn1_rev
                rw [h2]
                congr 1
                dsimp [f_lin]
                omega
          rw [← hLhs]
          exact (hPerm.map Prod.swap).trans (by rw [← hRhs]; exact hPermG.symm)
    have hFans' : ∀ v ∈ annSurfVerts (S.map swap23),
        IsValidVertexFan (annLinkArrows (S.map swap23) v) v := by
      intro v hv'
      have hv : v ∈ annSurfVerts S := hPermVerts.mem_iff.mp hv'
      rw [hLinkSwap v S (fun _ h => h)]
      exact hFanRev (annLinkArrows S v) v (hFans v hv)
    exact ⟨hNe_imp, ⟨hS'_nd, hDir'_nd, hNonColl', hConform', hFans'⟩, hCarr_eq, hBdry_eq, hChi_eq⟩

  have hPart2 : ∀ c a b : ℝ, 0 ≤ a → a ≤ b → IsPreconnected (planarFrame c a b) := by
    intro c a b ha hab
    have hb0 : 0 ≤ b := le_trans ha hab
    let planarBox : ℝ → ℝ → ℝ → ℝ → Set R3 := fun x₁ x₂ z₁ z₂ =>
      {u : R3 | x₁ ≤ u 0 ∧ u 0 ≤ x₂ ∧ u 1 = c ∧ z₁ ≤ u 2 ∧ u 2 ≤ z₂}
    have hConvLo : ∀ {α β lo x y : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → lo ≤ x → lo ≤ y →
        lo ≤ α * x + β * y := by
      intro α β lo x y hα hβ hαβ hx hy
      calc lo = (α + β) * lo := by rw [hαβ, one_mul]
        _ = α * lo + β * lo := by ring
        _ ≤ α * x + β * y :=
          add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
    have hConvHi : ∀ {α β hi x y : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → x ≤ hi → y ≤ hi →
        α * x + β * y ≤ hi := by
      intro α β hi x y hα hβ hαβ hx hy
      calc α * x + β * y
          ≤ α * hi + β * hi :=
            add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
        _ = (α + β) * hi := by ring
        _ = hi := by rw [hαβ, one_mul]
    have hBoxConv : ∀ x₁ x₂ z₁ z₂ : ℝ, Convex ℝ (planarBox x₁ x₂ z₁ z₂) := by
      intro x₁ x₂ z₁ z₂ u hu v hv α β hα hβ hαβ
      rcases hu with ⟨hu0a, hu0b, hu1, hu2a, hu2b⟩
      rcases hv with ⟨hv0a, hv0b, hv1, hv2a, hv2b⟩
      exact ⟨hConvLo hα hβ hαβ hu0a hv0a, hConvHi hα hβ hαβ hu0b hv0b,
        calc α * u 1 + β * v 1 = α * c + β * c := by rw [hu1, hv1]
          _ = (α + β) * c := by ring
          _ = c := by rw [hαβ, one_mul],
        hConvLo hα hβ hαβ hu2a hv2a, hConvHi hα hβ hαβ hu2b hv2b⟩
    let B_E : Set R3 := planarBox (2 + a) (2 + b) (-b) b
    let B_N : Set R3 := planarBox (2 - b) (2 + b) a b
    let B_W : Set R3 := planarBox (2 - b) (2 - a) (-b) b
    let B_S : Set R3 := planarBox (2 - b) (2 + b) (-b) (-a)
    have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _).isPreconnected
    have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _).isPreconnected
    have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _).isPreconnected
    have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _).isPreconnected
    have hEN : IsPreconnected (B_E ∪ B_N) := by
      refine hPE.union (BraidClosure.mkR3 (2 + b) c b) ?_ ?_ hPN
      · dsimp [B_E, planarBox, BraidClosure.mkR3]; refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> linarith
      · dsimp [B_N, planarBox, BraidClosure.mkR3]; refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> linarith
    have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
      refine hEN.union (BraidClosure.mkR3 (2 - b) c b) ?_ ?_ hPW
      · right; dsimp [B_N, planarBox, BraidClosure.mkR3]; refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> linarith
      · dsimp [B_W, planarBox, BraidClosure.mkR3]; refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> linarith
    have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      refine hENW.union (BraidClosure.mkR3 (2 - b) c (-b)) ?_ ?_ hPS
      · right; dsimp [B_W, planarBox, BraidClosure.mkR3]; refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> linarith
      · dsimp [B_S, planarBox, BraidClosure.mkR3]; refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> linarith
    have hEqFrame : planarFrame c a b = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext u
      simp only [planarFrame, B_E, B_N, B_W, B_S, planarBox, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hlo, hhi, hu1⟩
        have h1 : |u 0 - 2| ≤ b := le_trans (le_max_left _ _) hhi
        have h2 : |u 2| ≤ b := le_trans (le_max_right _ _) hhi
        rcases abs_le.mp h1 with ⟨hx_lo, hx_hi⟩
        rcases abs_le.mp h2 with ⟨hz_lo, hz_hi⟩
        rcases le_max_iff.mp hlo with hx_big | hz_big
        · rcases le_abs.mp hx_big with hx_pos | hx_neg
          · left; left; left; exact ⟨by linarith, by linarith, hu1, hz_lo, hz_hi⟩
          · left; right; exact ⟨by linarith, by linarith, hu1, hz_lo, hz_hi⟩
        · rcases le_abs.mp hz_big with hz_pos | hz_neg
          · left; left; right; exact ⟨by linarith, by linarith, hu1, hz_pos, hz_hi⟩
          · right; exact ⟨by linarith, by linarith, hu1, hz_lo, by linarith⟩
      · intro hu
        rcases hu with ((hE | hN) | hW) | hS
        · rcases hE with ⟨h0a, h0b, hu1, h2a, h2b⟩
          exact ⟨le_trans (by linarith [le_abs_self (u 0 - 2)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩), hu1⟩
        · rcases hN with ⟨h0a, h0b, hu1, h2a, h2b⟩
          exact ⟨le_trans (by linarith [le_abs_self (u 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h2b⟩), hu1⟩
        · rcases hW with ⟨h0a, h0b, hu1, h2a, h2b⟩
          exact ⟨le_trans (by linarith [neg_le_abs (u 0 - 2)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩), hu1⟩
        · rcases hS with ⟨h0a, h0b, hu1, h2a, h2b⟩
          exact ⟨le_trans (by linarith [neg_le_abs (u 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, by linarith⟩), hu1⟩
    rw [hEqFrame]
    exact hENWS

  have hPart3 : ∀ (c : ℝ) (T : List AnnTri3),
      IsOrientedTriSurf2 T →
      IsPreconnected (annSurfCarrier T) →
      (∀ u ∈ annSurfCarrier T, u 1 = c) →
      (∀ d ∈ T, 0 < annTriDet02 d) ∨ (∀ d ∈ T, annTriDet02 d < 0) := by
    intro c T hT hConn hPlanar
    obtain ⟨hT_nd, hDir_nd, hNonColl, hConform, hFans⟩ := hT
    have hVertPlanar : ∀ d ∈ T, ∀ x ∈ ({d.1, d.2.1, d.2.2} : Set R3), x 1 = c := by
      intro d hd x hx
      exact hPlanar x ⟨d, hd, subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) hx⟩
    have hDetNeZero : ∀ d ∈ T, annTriDet02 d ≠ 0 := by
      intro d hd hZero
      rcases d with ⟨p₀, p₁, p₂⟩
      obtain ⟨h01, _, _⟩ := hTriDist (p₀, p₁, p₂) (hNonColl (p₀, p₁, p₂) hd)
      have hp0_1 : p₀ 1 = c := hVertPlanar (p₀, p₁, p₂) hd p₀ (by simp)
      have hp1_1 : p₁ 1 = c := hVertPlanar (p₀, p₁, p₂) hd p₁ (by simp)
      have hp2_1 : p₂ 1 = c := hVertPlanar (p₀, p₁, p₂) hd p₂ (by simp)
      dsimp only [annTriDet02] at hZero
      have hLine : ∃ r : ℝ, p₂ = r • (p₁ - p₀) + p₀ := by
        by_cases hdx : p₁ 0 - p₀ 0 = 0
        · have hdz : p₁ 2 - p₀ 2 ≠ 0 := by
            intro hdz0
            apply h01
            ext i
            fin_cases i
            · change p₀ 0 = p₁ 0; linarith
            · change p₀ 1 = p₁ 1; rw [hp0_1, hp1_1]
            · change p₀ 2 = p₁ 2; linarith
          have hp20 : p₂ 0 - p₀ 0 = 0 := by
            have hmul : (p₁ 2 - p₀ 2) * (p₂ 0 - p₀ 0) = 0 := by
              have htmp := hZero
              rw [hdx, zero_mul, zero_sub, neg_eq_zero] at htmp
              exact htmp
            exact (mul_eq_zero.mp hmul).resolve_left hdz
          refine ⟨(p₂ 2 - p₀ 2) / (p₁ 2 - p₀ 2), ?_⟩
          ext i
          fin_cases i
          · change p₂ 0 = ((p₂ 2 - p₀ 2) / (p₁ 2 - p₀ 2)) * (p₁ 0 - p₀ 0) + p₀ 0
            rw [hdx]
            linarith
          · change p₂ 1 = ((p₂ 2 - p₀ 2) / (p₁ 2 - p₀ 2)) * (p₁ 1 - p₀ 1) + p₀ 1
            rw [hp0_1, hp1_1, hp2_1]
            ring
          · change p₂ 2 = ((p₂ 2 - p₀ 2) / (p₁ 2 - p₀ 2)) * (p₁ 2 - p₀ 2) + p₀ 2
            field_simp [hdz]
            ring
        · refine ⟨(p₂ 0 - p₀ 0) / (p₁ 0 - p₀ 0), ?_⟩
          ext i
          fin_cases i
          · change p₂ 0 = ((p₂ 0 - p₀ 0) / (p₁ 0 - p₀ 0)) * (p₁ 0 - p₀ 0) + p₀ 0
            field_simp [hdx]
            ring
          · change p₂ 1 = ((p₂ 0 - p₀ 0) / (p₁ 0 - p₀ 0)) * (p₁ 1 - p₀ 1) + p₀ 1
            rw [hp0_1, hp1_1, hp2_1]
            ring
          · change p₂ 2 = ((p₂ 0 - p₀ 0) / (p₁ 0 - p₀ 0)) * (p₁ 2 - p₀ 2) + p₀ 2
            field_simp [hdx]
            linarith
      rcases hLine with ⟨r, hr⟩
      apply hNonColl (p₀, p₁, p₂) hd
      rw [collinear_iff_of_mem (by simp : p₀ ∈ ({p₀, p₁, p₂} : Set R3))]
      refine ⟨p₁ - p₀, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨1, ?_⟩
        rw [one_smul, vadd_eq_add, sub_add_cancel]
      · refine ⟨r, ?_⟩
        rw [vadd_eq_add]
        exact hr
    have hDetCyc1 : ∀ p₀ p₁ p₂ : R3, annTriDet02 (p₁, p₂, p₀) = annTriDet02 (p₀, p₁, p₂) := by
      intro p₀ p₁ p₂; dsimp [annTriDet02]; ring
    have hDetCyc2 : ∀ p₀ p₁ p₂ : R3, annTriDet02 (p₂, p₀, p₁) = annTriDet02 (p₀, p₁, p₂) := by
      intro p₀ p₁ p₂; dsimp [annTriDet02]; ring
    have hTriToArrow : ∀ (t : AnnTri3) (v : R3), t ∈ T →
        v ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        ∃ e ∈ annLinkArrows T v, annTriDet02 (v, e.1, e.2) = annTriDet02 t := by
      intro t v ht hv
      obtain ⟨h12, h23, h31⟩ := hTriDist t (hNonColl t ht)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · refine ⟨(t.2.1, t.2.2), ?_, rfl⟩
        unfold annLinkArrows
        rw [List.mem_filterMap]
        exact ⟨t, ht, by rw [hIfDecPos rfl]⟩
      · refine ⟨(t.2.2, t.1), ?_, hDetCyc1 t.1 t.2.1 t.2.2⟩
        unfold annLinkArrows
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        rw [hIfDecNeg h12.symm, hIfDecPos rfl]
      · refine ⟨(t.1, t.2.1), ?_, hDetCyc2 t.1 t.2.1 t.2.2⟩
        unfold annLinkArrows
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        rw [hIfDecNeg h31, hIfDecNeg h23.symm, hIfDecPos rfl]
    have hArrowToTri : ∀ (v a b : R3), (a, b) ∈ annLinkArrows T v →
        ∃ t ∈ T, ({t.1, t.2.1, t.2.2} : Set R3) = {v, a, b} ∧
          v 1 = c ∧ a 1 = c ∧ b 1 = c ∧
          annTriDet02 (v, a, b) = annTriDet02 t ∧ annTriDet02 (v, a, b) ≠ 0 := by
      intro v a b hab
      unfold annLinkArrows at hab
      rcases List.mem_filterMap.mp hab with ⟨t, ht, hkern⟩
      have hCore : ({t.1, t.2.1, t.2.2} : Set R3) = {v, a, b} ∧
          annTriDet02 (v, a, b) = annTriDet02 t := by
        by_cases hv1 : v = t.1
        · rw [hIfDecPos hv1] at hkern
          injection hkern with hp
          injection hp with ha hb
          subst hv1 ha hb
          exact ⟨rfl, rfl⟩
        · rw [hIfDecNeg hv1] at hkern
          by_cases hv2 : v = t.2.1
          · rw [hIfDecPos hv2] at hkern
            injection hkern with hp
            injection hp with ha hb
            subst hv2 ha hb
            refine ⟨?_, hDetCyc1 _ _ _⟩
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          · rw [hIfDecNeg hv2] at hkern
            by_cases hv3 : v = t.2.2
            · rw [hIfDecPos hv3] at hkern
              injection hkern with hp
              injection hp with ha hb
              subst hv3 ha hb
              refine ⟨?_, hDetCyc2 _ _ _⟩
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            · rw [hIfDecNeg hv3] at hkern
              nomatch hkern
      refine ⟨t, ht, hCore.1, ?_, ?_, ?_, hCore.2, ?_⟩
      · exact hVertPlanar t ht v (by rw [hCore.1]; simp)
      · exact hVertPlanar t ht a (by rw [hCore.1]; simp)
      · exact hVertPlanar t ht b (by rw [hCore.1]; simp)
      · rw [hCore.2]; exact hDetNeZero t ht
    have hCombo3 : ∀ (x₀ x₁ x₂ : R3) (w₀ w₁ w₂ : ℝ),
        0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • x₀ + w₁ • x₁ + w₂ • x₂ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) := by
      intro x₀ x₁ x₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
      let s : ℝ := w₁ + w₂
      have hs : 0 < s := by dsimp [s]; linarith
      have hx₀ : x₀ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hx₁ : x₁ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hx₂ : x₂ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      let q₁₂ : R3 := (w₁ / s) • x₁ + (w₂ / s) • x₂
      have hq₁₂ : q₁₂ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) := by
        refine (convex_convexHull ℝ _) hx₁ hx₂ (div_nonneg (le_of_lt hw₁) (le_of_lt hs))
          (div_nonneg (le_of_lt hw₂) (le_of_lt hs)) ?_
        dsimp [s]
        field_simp [ne_of_gt hs]
      have hcomb : w₀ • x₀ + s • q₁₂ ∈ convexHull ℝ ({x₀, x₁, x₂} : Set R3) :=
        (convex_convexHull ℝ _) hx₀ hq₁₂ (le_of_lt hw₀) (le_of_lt hs) (by dsimp [s]; linarith)
      have hEq : w₀ • x₀ + s • q₁₂ = w₀ • x₀ + w₁ • x₁ + w₂ • x₂ := by
        dsimp [q₁₂]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hs),
          mul_div_cancel₀ _ (ne_of_gt hs), ← add_assoc]
      rwa [hEq] at hcomb
    have hNoFold : ∀ (v a b q : R3) (t₁ t₂ : AnnTri3),
        v 1 = c → a 1 = c → b 1 = c → q 1 = c →
        a ≠ v → a ≠ b → a ≠ q →
        t₁ ∈ T → t₂ ∈ T →
        ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {v, a, b} →
        ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = {v, b, q} →
        annTriDet02 (v, a, b) * annTriDet02 (v, b, q) < 0 → False := by
      intro v a b q t₁ t₂ hv1 ha1 hb1 hq1 hav hab haq ht₁ ht₂ hV₁ hV₂ hOpp
      let D : R3 → R3 → ℝ := fun x w =>
        (x 0 - v 0) * (w 2 - v 2) - (x 2 - v 2) * (w 0 - v 0)
      have hDet1 : annTriDet02 (v, a, b) = -D b a := by dsimp [annTriDet02, D]; ring
      have hDet2 : annTriDet02 (v, b, q) = D b q := rfl
      rw [hDet1, hDet2] at hOpp
      have hProdPos : 0 < D b a * D b q := by linarith
      have hDba_ne : D b a ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hProdPos; exact lt_irrefl 0 hProdPos
      let β : ℝ := D b q / D b a
      have hβ_pos : 0 < β := by
        dsimp [β]
        rcases lt_trichotomy (D b a) 0 with hneg | hzero | hpos
        · exact div_pos_of_neg_of_neg (by nlinarith) hneg
        · exact absurd hzero hDba_ne
        · exact div_pos (by nlinarith) hpos
      let α : ℝ := D q a / D b a
      have hα_mul : α * D b a = D q a := div_mul_cancel₀ (D q a) hDba_ne
      have hβ_mul : β * D b a = D b q := div_mul_cancel₀ (D b q) hDba_ne
      have hCramer : q = (1 - α - β) • v + α • b + β • a := by
        ext i
        fin_cases i
        · change q 0 = (1 - α - β) * v 0 + α * b 0 + β * a 0
          refine mul_right_cancel₀ hDba_ne ?_
          calc q 0 * D b a
              = v 0 * D b a + D q a * (b 0 - v 0) + D b q * (a 0 - v 0) := by
                  dsimp [D]; ring
            _ = v 0 * D b a + (α * D b a) * (b 0 - v 0) + (β * D b a) * (a 0 - v 0) := by
                  rw [hα_mul, hβ_mul]
            _ = ((1 - α - β) * v 0 + α * b 0 + β * a 0) * D b a := by ring
        · change q 1 = (1 - α - β) * v 1 + α * b 1 + β * a 1
          rw [hv1, ha1, hb1, hq1]
          ring
        · change q 2 = (1 - α - β) * v 2 + α * b 2 + β * a 2
          refine mul_right_cancel₀ hDba_ne ?_
          calc q 2 * D b a
              = v 2 * D b a + D q a * (b 2 - v 2) + D b q * (a 2 - v 2) := by
                  dsimp [D]; ring
            _ = v 2 * D b a + (α * D b a) * (b 2 - v 2) + (β * D b a) * (a 2 - v 2) := by
                  rw [hα_mul, hβ_mul]
            _ = ((1 - α - β) * v 2 + α * b 2 + β * a 2) * D b a := by ring
      let M : ℝ := |α| + β + 1
      have hM_gt1 : 1 < M := by dsimp [M]; linarith [abs_nonneg α]
      have hM_pos : 0 < M := by linarith
      let μ_q : ℝ := 1 / (4 * M)
      have hμ_pos : 0 < μ_q := div_pos one_pos (by linarith)
      have hμ_mul : 4 * μ_q * M = 1 := by
        dsimp [μ_q]
        field_simp [ne_of_gt hM_pos]
      have hμ_abs : μ_q * |α| < 1 / 4 := by
        have h1 : μ_q * (|α| + β + 1) = 1 / 4 := by dsimp [M] at hμ_mul; linarith
        have h2 : 0 < μ_q * (β + 1) := mul_pos hμ_pos (by linarith)
        linarith
      have hμ_ab : μ_q * (α + β) < 1 / 4 := by
        have h1 : μ_q * (|α| + β + 1) = 1 / 4 := by dsimp [M] at hμ_mul; linarith
        have h2 : α ≤ |α| := le_abs_self α
        have h3 : μ_q * (α + β) < μ_q * (|α| + β + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hμ_pos
        linarith
      have hμ_lt_quarter : μ_q < 1 / 4 := by
        have h1 : μ_q * (|α| + β + 1) = 1 / 4 := by dsimp [M] at hμ_mul; linarith
        have h2 : μ_q * 1 < μ_q * (|α| + β + 1) :=
          mul_lt_mul_of_pos_left (by linarith [abs_nonneg α]) hμ_pos
        linarith
      let z : R3 := (1 / 2 - μ_q) • v + (1 / 2 : ℝ) • b + μ_q • q
      have hz_t2 : z ∈ annTriSet t₂ := by
        unfold annTriSet
        rw [hV₂]
        exact hCombo3 v b q (1 / 2 - μ_q) (1 / 2) μ_q
          (by linarith) (by norm_num) hμ_pos (by ring)
      let t_w : ℝ := μ_q * β
      let s_w : ℝ := 1 / 2 + μ_q * α
      let r_w : ℝ := 1 - t_w - s_w
      have htw_pos : 0 < t_w := mul_pos hμ_pos hβ_pos
      have hsw_pos : 0 < s_w := by
        have hlo : -|α| ≤ α := neg_abs_le α
        have hmul : μ_q * (-|α|) ≤ μ_q * α := mul_le_mul_of_nonneg_left hlo (le_of_lt hμ_pos)
        dsimp [s_w]
        linarith
      have hrw_pos : 0 < r_w := by
        dsimp [r_w, t_w, s_w]
        linarith
      have hz_eq : z = r_w • v + t_w • a + s_w • b := by
        ext i
        simp only [z, hCramer, r_w, t_w, s_w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hz_t1 : z ∈ annTriSet t₁ := by
        unfold annTriSet
        rw [hV₁, hz_eq]
        exact hCombo3 v a b r_w t_w s_w hrw_pos htw_pos hsw_pos (by dsimp [r_w]; ring)
      have hz_inter : z ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩
          ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
        rw [← hConform t₁ ht₁ t₂ ht₂]
        exact ⟨hz_t1, hz_t2⟩
      have hSubSeg : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ⊆
          segment ℝ v b := by
        rw [hV₁, hV₂]
        intro x hx
        rcases hx with ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
        rcases hx1 with hxv | hxa | hxb
        · rw [hxv]; exact left_mem_segment ℝ v b
        · exfalso
          rw [hxa] at hx2
          rcases hx2 with ha_eq | ha_eq | ha_eq
          · exact hav ha_eq
          · exact hab ha_eq
          · exact haq ha_eq
        · rw [hxb]; exact right_mem_segment ℝ v b
      have hz_seg : z ∈ segment ℝ v b :=
        convexHull_min hSubSeg (convex_segment v b) hz_inter
      rcases hz_seg with ⟨θ₁, θ₂, _, _, hθ_sum, hz_vb⟩
      have hDbz_zero : D b z = 0 := by
        have h0 : z 0 = θ₁ * v 0 + θ₂ * b 0 := by
          rw [← hz_vb]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h2 : z 2 = θ₁ * v 2 + θ₂ * b 2 := by
          rw [← hz_vb]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hθ1 : θ₁ = 1 - θ₂ := by linarith
        dsimp [D]
        rw [h0, h2, hθ1]
        ring
      have hDbz_eq : D b z = t_w * D b a := by
        have h0 : z 0 = r_w * v 0 + t_w * a 0 + s_w * b 0 := by
          rw [hz_eq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h2 : z 2 = r_w * v 2 + t_w * a 2 + s_w * b 2 := by
          rw [hz_eq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [D, r_w] at h0 h2 ⊢
        rw [h0, h2]
        ring
      exact mul_ne_zero (ne_of_gt htw_pos) hDba_ne (hDbz_eq.symm.trans hDbz_zero)
    have hStepAux : ∀ (P : ℕ → Bool) (n : ℕ), P 0 ≠ P n → ∃ j < n, P j ≠ P (j + 1) := by
      intro P n
      induction n with
      | zero => intro h; exact absurd rfl h
      | succ k ih =>
        intro hne
        by_cases hk : P k = P (k + 1)
        · rw [← hk] at hne
          obtain ⟨j, hj, hPj⟩ := ih hne
          exact ⟨j, Nat.lt_succ_of_lt hj, hPj⟩
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
    have hBoolStep : ∀ (m : ℕ) (P : ℕ → Bool),
        ∀ i₁ < m, ∀ i₂ < m, P i₁ = true → P i₂ = false →
        ∃ j, j + 1 < m ∧ P j ≠ P (j + 1) := by
      intro m P i₁ hi₁ i₂ hi₂ h1 h2
      cases h0 : P 0 with
      | false =>
        have hne : P 0 ≠ P i₁ := by rw [h0, h1]; decide
        obtain ⟨j, hj, hPj⟩ := hStepAux P i₁ hne
        exact ⟨j, by omega, hPj⟩
      | true =>
        have hne : P 0 ≠ P i₂ := by rw [h0, h2]; decide
        obtain ⟨j, hj, hPj⟩ := hStepAux P i₂ hne
        exact ⟨j, by omega, hPj⟩
    have hSharedCoherent : ∀ (d₁ d₂ : AnnTri3) (v : R3),
        d₁ ∈ T → d₂ ∈ T →
        v ∈ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) →
        v ∈ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) →
        0 < annTriDet02 d₁ → annTriDet02 d₂ < 0 → False := by
      intro d₁ d₂ v hd₁ hd₂ hv₁ hv₂ hpos₁ hneg₂
      have hv_verts : v ∈ annSurfVerts T := by
        rw [hMemVerts]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv₁
        exact ⟨d₁, hd₁, hv₁⟩
      obtain ⟨e₁, he₁, hdet_e₁⟩ := hTriToArrow d₁ v hd₁ hv₁
      obtain ⟨e₂, he₂, hdet_e₂⟩ := hTriToArrow d₂ v hd₂ hv₂
      rcases e₁ with ⟨e₁a, e₁b⟩
      rcases e₂ with ⟨e₂a, e₂b⟩
      have he₁_pos : 0 < annTriDet02 (v, e₁a, e₁b) := by linarith
      have he₂_neg : annTriDet02 (v, e₂a, e₂b) < 0 := by linarith
      obtain ⟨us, hus_nd, hv_not, hBranch⟩ := hFans v hv_verts
      rcases hBranch with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
      · have hk_pos : 0 < us.length := by omega
        have he₁_mem := hPerm.mem_iff.mp he₁
        have he₂_mem := hPerm.mem_iff.mp he₂
        rw [List.mem_map] at he₁_mem he₂_mem
        rcases he₁_mem with ⟨i₁, _, hi₁_eq⟩
        rcases he₂_mem with ⟨i₂, _, hi₂_eq⟩
        injection hi₁_eq with hi₁_1 hi₁_2
        injection hi₂_eq with hi₂_1 hi₂_2
        let P : ℕ → Bool := fun n =>
          if hn : n < us.length then
            @decide (0 < annTriDet02 (v, us[n]'hn, us[(n + 1) % us.length]'(Nat.mod_lt _ hk_pos)))
              (Classical.propDecidable _)
          else false
        have hPi₁ : P i₁.val = true := by
          simp only [P, i₁.isLt, ↓reduceDIte, decide_eq_true_eq]
          rw [hi₁_1, hi₁_2]
          exact he₁_pos
        have hPi₂ : P i₂.val = false := by
          simp only [P, i₂.isLt, ↓reduceDIte, decide_eq_false_iff_not]
          rw [hi₂_1, hi₂_2]
          linarith
        obtain ⟨j, hj1, hPj⟩ := hBoolStep us.length P i₁.val i₁.isLt i₂.val i₂.isLt hPi₁ hPi₂
        have hj0 : j < us.length := by omega
        have hj_mod1 : (j + 1) % us.length = j + 1 := Nat.mod_eq_of_lt hj1
        have hj_mod2_lt : (j + 2) % us.length < us.length := Nat.mod_lt _ hk_pos
        let a : R3 := us[j]'hj0
        let b : R3 := us[j + 1]'hj1
        let q : R3 := us[(j + 2) % us.length]'hj_mod2_lt
        have hab_mem : (a, b) ∈ annLinkArrows T v := by
          rw [hPerm.mem_iff, List.mem_map]
          refine ⟨⟨j, hj0⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          dsimp [b]
          simp only [hj_mod1]
        have hbq_mem : (b, q) ∈ annLinkArrows T v := by
          rw [hPerm.mem_iff, List.mem_map]
          exact ⟨⟨j + 1, hj1⟩, List.mem_finRange _, rfl⟩
        obtain ⟨t₁, ht₁, hV₁, hv1, ha1, hb1, _, hne_ab⟩ := hArrowToTri v a b hab_mem
        obtain ⟨t₂, ht₂, hV₂, _, _, hq1, _, hne_bq⟩ := hArrowToTri v b q hbq_mem
        have hPj_val : P j = @decide (0 < annTriDet02 (v, a, b)) (Classical.propDecidable _) := by
          simp only [P, hj0, ↓reduceDIte, a, b]
          congr 3
          simp only [hj_mod1]
        have hPj1_val : P (j + 1) = @decide (0 < annTriDet02 (v, b, q))
            (Classical.propDecidable _) := by
          simp only [P, hj1, ↓reduceDIte, b, q]
        rw [hPj_val, hPj1_val] at hPj
        have hOpp : annTriDet02 (v, a, b) * annTriDet02 (v, b, q) < 0 := by
          by_cases hA : 0 < annTriDet02 (v, a, b)
          · have hB_not : ¬ (0 < annTriDet02 (v, b, q)) := by
              intro hB
              rw [hDecTrue hA, hDecTrue hB] at hPj
              exact hPj rfl
            have hB_neg : annTriDet02 (v, b, q) < 0 :=
              lt_of_le_of_ne (not_lt.mp hB_not) hne_bq
            exact mul_neg_of_pos_of_neg hA hB_neg
          · have hB : 0 < annTriDet02 (v, b, q) := by
              by_contra hB_not
              have hdA : @decide (0 < annTriDet02 (v, a, b)) (Classical.propDecidable _) = false :=
                Bool.eq_false_iff.mpr (hDecFalse hA)
              have hdB : @decide (0 < annTriDet02 (v, b, q)) (Classical.propDecidable _) = false :=
                Bool.eq_false_iff.mpr (hDecFalse hB_not)
              rw [hdA, hdB] at hPj
              exact hPj rfl
            have hA_neg : annTriDet02 (v, a, b) < 0 :=
              lt_of_le_of_ne (not_lt.mp hA) hne_ab
            exact mul_neg_of_neg_of_pos hA_neg hB
        have hav : a ≠ v := by
          intro h; exact hv_not (h ▸ List.getElem_mem hj0)
        have hab_ne : a ≠ b := by
          dsimp [a, b]
          rw [hus_nd.getElem_inj_iff]
          omega
        have haq_ne : a ≠ q := by
          dsimp [a, q]
          rw [hus_nd.getElem_inj_iff]
          by_cases hj2 : j + 2 < us.length
          · rw [Nat.mod_eq_of_lt hj2]; omega
          · have hj2_eq : j + 2 = us.length := by omega
            rw [hj2_eq, Nat.mod_self]
            omega
        exact hNoFold v a b q t₁ t₂ hv1 ha1 hb1 hq1 hav hab_ne haq_ne ht₁ ht₂ hV₁ hV₂ hOpp
      · have he₁_mem := hPerm.mem_iff.mp he₁
        have he₂_mem := hPerm.mem_iff.mp he₂
        rw [List.mem_map] at he₁_mem he₂_mem
        rcases he₁_mem with ⟨i₁, _, hi₁_eq⟩
        rcases he₂_mem with ⟨i₂, _, hi₂_eq⟩
        injection hi₁_eq with hi₁_1 hi₁_2
        injection hi₂_eq with hi₂_1 hi₂_2
        let P : ℕ → Bool := fun n =>
          if hn : n + 1 < us.length then
            @decide (0 < annTriDet02 (v, us[n]'(by omega), us[n + 1]'hn))
              (Classical.propDecidable _)
          else false
        have hPi₁ : P i₁.val = true := by
          have hi₁_lt : i₁.val + 1 < us.length := by have := i₁.isLt; omega
          simp only [P, hi₁_lt, ↓reduceDIte, decide_eq_true_eq]
          rw [hi₁_1, hi₁_2]
          exact he₁_pos
        have hPi₂ : P i₂.val = false := by
          have hi₂_lt : i₂.val + 1 < us.length := by have := i₂.isLt; omega
          simp only [P, hi₂_lt, ↓reduceDIte, decide_eq_false_iff_not]
          rw [hi₂_1, hi₂_2]
          linarith
        obtain ⟨j, hj_step, hPj⟩ :=
          hBoolStep (us.length - 1) P i₁.val i₁.isLt i₂.val i₂.isLt hPi₁ hPi₂
        have hj2 : j + 2 < us.length := by omega
        have hj1 : j + 1 < us.length := by omega
        have hj0 : j < us.length := by omega
        let a : R3 := us[j]'hj0
        let b : R3 := us[j + 1]'hj1
        let q : R3 := us[j + 2]'hj2
        have hab_mem : (a, b) ∈ annLinkArrows T v := by
          rw [hPerm.mem_iff, List.mem_map]
          exact ⟨⟨j, by omega⟩, List.mem_finRange _, rfl⟩
        have hbq_mem : (b, q) ∈ annLinkArrows T v := by
          rw [hPerm.mem_iff, List.mem_map]
          exact ⟨⟨j + 1, hj_step⟩, List.mem_finRange _, rfl⟩
        obtain ⟨t₁, ht₁, hV₁, hv1, ha1, hb1, _, hne_ab⟩ := hArrowToTri v a b hab_mem
        obtain ⟨t₂, ht₂, hV₂, _, _, hq1, _, hne_bq⟩ := hArrowToTri v b q hbq_mem
        have hPj_val : P j = @decide (0 < annTriDet02 (v, a, b)) (Classical.propDecidable _) := by
          simp only [P, hj1, ↓reduceDIte, a, b]
        have hPj1_val : P (j + 1) = @decide (0 < annTriDet02 (v, b, q))
            (Classical.propDecidable _) := by
          simp only [P, hj2, ↓reduceDIte, b, q]
        rw [hPj_val, hPj1_val] at hPj
        have hOpp : annTriDet02 (v, a, b) * annTriDet02 (v, b, q) < 0 := by
          by_cases hA : 0 < annTriDet02 (v, a, b)
          · have hB_not : ¬ (0 < annTriDet02 (v, b, q)) := by
              intro hB
              rw [hDecTrue hA, hDecTrue hB] at hPj
              exact hPj rfl
            have hB_neg : annTriDet02 (v, b, q) < 0 :=
              lt_of_le_of_ne (not_lt.mp hB_not) hne_bq
            exact mul_neg_of_pos_of_neg hA hB_neg
          · have hB : 0 < annTriDet02 (v, b, q) := by
              by_contra hB_not
              have hdA : @decide (0 < annTriDet02 (v, a, b)) (Classical.propDecidable _) = false :=
                Bool.eq_false_iff.mpr (hDecFalse hA)
              have hdB : @decide (0 < annTriDet02 (v, b, q)) (Classical.propDecidable _) = false :=
                Bool.eq_false_iff.mpr (hDecFalse hB_not)
              rw [hdA, hdB] at hPj
              exact hPj rfl
            have hA_neg : annTriDet02 (v, a, b) < 0 :=
              lt_of_le_of_ne (not_lt.mp hA) hne_ab
            exact mul_neg_of_neg_of_pos hA_neg hB
        have hav : a ≠ v := by
          intro h; exact hv_not (h ▸ List.getElem_mem hj0)
        have hab_ne : a ≠ b := by
          dsimp [a, b]; rw [hus_nd.getElem_inj_iff]; omega
        have haq_ne : a ≠ q := by
          dsimp [a, q]; rw [hus_nd.getElem_inj_iff]; omega
        exact hNoFold v a b q t₁ t₂ hv1 ha1 hb1 hq1 hav hab_ne haq_ne ht₁ ht₂ hV₁ hV₂ hOpp
    have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
        have hEq : annSurfCarrier [] = (∅ : Set R3) := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        exact isClosed_empty
      | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
          ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
        exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed.union ih
    let T_pos : List AnnTri3 := T.filter fun d =>
      @decide (0 < annTriDet02 d) (Classical.propDecidable _)
    let T_neg : List AnnTri3 := T.filter fun d =>
      !@decide (0 < annTriDet02 d) (Classical.propDecidable _)
    let A_pos : Set R3 := annSurfCarrier T_pos
    let A_neg : Set R3 := annSurfCarrier T_neg
    have hSubUnion : annSurfCarrier T ⊆ A_pos ∪ A_neg := by
      rintro y ⟨d, hd, hy⟩
      by_cases hpos : 0 < annTriDet02 d
      · left
        refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, hy⟩
        simp only [hpos, decide_true]
      · right
        refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, hy⟩
        simp only [hpos, decide_false, Bool.not_false]
    have hInterEmpty : A_pos ∩ A_neg = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨d₁, hd₁_pos, hy₁⟩ ⟨d₂, hd₂_neg, hy₂⟩
      rw [List.mem_filter] at hd₁_pos hd₂_neg
      rcases hd₁_pos with ⟨hd₁, hpos₁⟩
      rcases hd₂_neg with ⟨hd₂, hneg₂_bool⟩
      simp only [decide_eq_true_eq] at hpos₁
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hneg₂_bool
      have hneg₂ : annTriDet02 d₂ < 0 :=
        lt_of_le_of_ne (not_lt.mp hneg₂_bool) (hDetNeZero d₂ hd₂)
      have hy_hull : y ∈ convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩
          ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)) := by
        rw [← hConform d₁ hd₁ d₂ hd₂]
        exact ⟨hy₁, hy₂⟩
      have hV_nonempty : (({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩
          ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)).Nonempty := by
        by_contra hEmp
        rw [Set.not_nonempty_iff_eq_empty] at hEmp
        rw [hEmp, convexHull_empty] at hy_hull
        exact hy_hull
      rcases hV_nonempty with ⟨v, hv₁, hv₂⟩
      exact hSharedCoherent d₁ d₂ v hd₁ hd₂ hv₁ hv₂ hpos₁ hneg₂
    have hDisj : annSurfCarrier T ∩ (A_pos ∩ A_neg) = ∅ := by
      rw [hInterEmpty, Set.inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hConn A_pos A_neg
        (hClosedCarrier T_pos) (hClosedCarrier T_neg) hSubUnion hDisj with hSubPos | hSubNeg
    · left
      intro d hd
      by_contra hnot_pos
      have hd_neg : d ∈ T_neg := by
        refine List.mem_filter.mpr ⟨hd, ?_⟩
        simp only [hnot_pos, decide_false, Bool.not_false]
      have hd1_mem : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd1_pos : d.1 ∈ A_pos := hSubPos ⟨d, hd, hd1_mem⟩
      have hd1_neg : d.1 ∈ A_neg := ⟨d, hd_neg, hd1_mem⟩
      have hd1_both : d.1 ∈ A_pos ∩ A_neg := ⟨hd1_pos, hd1_neg⟩
      rw [hInterEmpty] at hd1_both
      exact hd1_both
    · right
      intro d hd
      have hnot_pos : ¬ (0 < annTriDet02 d) := by
        intro hpos
        have hd_pos : d ∈ T_pos := by
          refine List.mem_filter.mpr ⟨hd, ?_⟩
          simp only [hpos, decide_true]
        have hd1_mem : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        have hd1_pos : d.1 ∈ A_pos := ⟨d, hd_pos, hd1_mem⟩
        have hd1_neg : d.1 ∈ A_neg := hSubNeg ⟨d, hd, hd1_mem⟩
        have hd1_both : d.1 ∈ A_pos ∩ A_neg := ⟨hd1_pos, hd1_neg⟩
        rw [hInterEmpty] at hd1_both
        exact hd1_both
      exact lt_of_le_of_ne (not_lt.mp hnot_pos) (hDetNeZero d hd)

  exact ⟨hPart1, hPart2, hPart3⟩


theorem csus_ct_meridional_winding_area_balance : ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare) →
    ∀ (Φ_col : R3 → R3) (c r₁ r_b r_c r₂ : ℝ) (K_raw K_in K_out : List AnnTri3),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      1 / 4 ≤ r₁ →
      r₁ < r_b →
      r_b < r_c →
      r_c < r₂ →
      r₂ ≤ 1 / 2 →
      IsOrientedTriSurf2 K_raw →
      IsOrientedTriSurf2 K_in →
      IsOrientedTriSurf2 K_out →
      (∀ t ∈ K_in, t ∈ K_raw) →
      (∀ t ∈ K_out, t ∈ K_raw) →
      ContinuousOn Φ_col (annSurfCarrier K_raw) →
      Set.MapsTo Φ_col (annSurfCarrier K_raw) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ t ∈ K_raw,
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (annTriSet t)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
         (∀ y ∈ annTriSet t, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
        ((∀ y ∈ annTriSet t, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
         (∀ y ∈ annTriSet t, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2))) →
      (∀ e ∈ annBdryEdges K_raw,
        (Φ_col e.1 ∈ planarFrameBdry c r₁ ∧ Φ_col e.2 ∈ planarFrameBdry c r₁ ∧
          e ∈ annBdryEdges K_in) ∨
        (Φ_col e.1 ∈ planarFrameBdry c r₂ ∧ Φ_col e.2 ∈ planarFrameBdry c r₂ ∧
          e ∈ annBdryEdges K_out)) →
      (∀ e ∈ annBdryEdges K_in,
        (e ∈ annBdryEdges K_raw ∧ Φ_col e.1 ∈ planarFrameBdry c r₁ ∧
          Φ_col e.2 ∈ planarFrameBdry c r₁) ∨
        (Φ_col e.1 ∈ planarFrameBdry c r_b ∧ Φ_col e.2 ∈ planarFrameBdry c r_b)) →
      (∀ e ∈ annBdryEdges K_out,
        (e ∈ annBdryEdges K_raw ∧ Φ_col e.1 ∈ planarFrameBdry c r₂ ∧
          Φ_col e.2 ∈ planarFrameBdry c r₂) ∨
        (Φ_col e.1 ∈ planarFrameBdry c r_c ∧ Φ_col e.2 ∈ planarFrameBdry c r_c)) →
      ((K_out.map (fun t => annTriDet02 (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2))).sum) /
        (8 * (r₂ ^ 2 - r_c ^ 2)) =
      ((K_in.map (fun t => annTriDet02 (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2))).sum) /
        (8 * (r_b ^ 2 - r₁ ^ 2)) :=
by
  intro hMP1 Φ_col c r₁ r_b r_c r₂ K_raw K_in K_out
    hc_Ioo hr₁_lo hr₁_rb hrb_rc hrc_r₂ hr₂_hi
    hOri_raw hOri_in hOri_out hSub_in hSub_out
    hCont_Φ hMaps_Φ hTri_raw hBdryE_raw hBdryE_in hBdryE_out

  
  have hAddCircleCocycle :
      ∀ (ψ : R3 → AddCircle (1 : ℝ)),
        ContinuousOn ψ (annSurfCarrier K_raw) →
        ∃ δθ : R3 × R3 → ℝ,
          (∀ u w : R3, δθ (w, u) = -δθ (u, w)) ∧
          (∀ t ∈ K_raw, δθ (t.1, t.2.1) + δθ (t.2.1, t.2.2) + δθ (t.2.2, t.1) = 0) ∧
          (∀ e ∈ annDirEdges K_raw, ∀ g : R3 → ℝ,
            ContinuousOn g (segment ℝ e.1 e.2) →
            (∀ y ∈ segment ℝ e.1 e.2, (QuotientAddGroup.mk (g y) : AddCircle (1 : ℝ)) = ψ y) →
            δθ e = g e.2 - g e.1) := by
    classical
    intro ψ hCont_ψ
    letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let p_cov : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    have hCov : IsCoveringMap p_cov := AddCircle.isCoveringMap_coe (1 : ℝ)
    let sec₁ : AddCircle (1 : ℝ) → ℝ := Function.surjInv QuotientAddGroup.mk_surjective
    have hSec₁ : ∀ z : AddCircle (1 : ℝ), p_cov (sec₁ z) = z :=
      fun z => Function.surjInv_eq QuotientAddGroup.mk_surjective z
    have hConstDiff : ∀ (g₁ g₂ : unitInterval → ℝ),
        Continuous g₁ → Continuous g₂ →
        (∀ s : unitInterval, p_cov (g₁ s) = p_cov (g₂ s)) →
        g₁ 1 - g₁ 0 = g₂ 1 - g₂ 0 := by
      intro g₁ g₂ hg₁ hg₂ hEq
      let d : unitInterval → ℝ := fun s => g₁ s - g₂ s
      have hd_cont : Continuous d := hg₁.sub hg₂
      have hd_zero : ∀ s : unitInterval, p_cov (d s) = 0 := by
        intro s
        dsimp only [p_cov, d]
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]
        exact hEq s
      have h10 : d 1 = d 0 :=
        hCov.const_of_comp hd_cont (fun s s' => by rw [hd_zero s, hd_zero s'])
          (1 : unitInterval) (0 : unitInterval)
      dsimp only [d] at h10
      linarith
    let IsUndirEdge : R3 × R3 → Prop :=
      fun e => e ∈ annDirEdges K_raw ∨ (e.2, e.1) ∈ annDirEdges K_raw
    have hDirSegSub : ∀ e : R3 × R3, e ∈ annDirEdges K_raw →
        segment ℝ e.1 e.2 ⊆ annSurfCarrier K_raw := by
      intro e he
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨t, ht, rfl | rfl | rfl⟩
      · intro y hy
        refine ⟨t, ht, (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)).segment_subset ?_ ?_ hy⟩
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
      · intro y hy
        refine ⟨t, ht, (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)).segment_subset ?_ ?_ hy⟩
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
      · intro y hy
        refine ⟨t, ht, (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)).segment_subset ?_ ?_ hy⟩
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
    have hSegSub : ∀ e : R3 × R3, IsUndirEdge e →
        segment ℝ e.1 e.2 ⊆ annSurfCarrier K_raw := by
      intro e he
      rcases he with hdir | hrev
      · exact hDirSegSub e hdir
      · rw [segment_symm ℝ e.1 e.2]
        exact hDirSegSub (e.2, e.1) hrev
    let γ_e : R3 × R3 → unitInterval → R3 :=
      fun e s => (1 - (s : ℝ)) • e.1 + (s : ℝ) • e.2
    have hCont_γ : ∀ e : R3 × R3, Continuous (γ_e e) := by
      intro e
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hMem_γ : ∀ (e : R3 × R3) (s : unitInterval), γ_e e s ∈ segment ℝ e.1 e.2 := by
      intro e s
      rw [segment_eq_image ℝ e.1 e.2]
      exact ⟨(s : ℝ), s.2, rfl⟩
    have hγ0 : ∀ e : R3 × R3, γ_e e 0 = e.1 := by
      intro e
      dsimp only [γ_e]
      simp [Set.Icc.coe_zero]
    have hγ1 : ∀ e : R3 × R3, γ_e e 1 = e.2 := by
      intro e
      dsimp only [γ_e]
      simp [Set.Icc.coe_one]
    let α_e : (e : R3 × R3) → IsUndirEdge e → C(unitInterval, AddCircle (1 : ℝ)) :=
      fun e he => ⟨fun s => ψ (γ_e e s),
        hCont_ψ.comp_continuous (hCont_γ e) (fun s => hSegSub e he (hMem_γ e s))⟩
    let lift_e : (e : R3 × R3) → IsUndirEdge e → C(unitInterval, ℝ) :=
      fun e he => hCov.liftPath (α_e e he) (sec₁ (α_e e he 0)) (hSec₁ (α_e e he 0)).symm
    have hLift_lifts : ∀ (e : R3 × R3) (he : IsUndirEdge e) (s : unitInterval),
        p_cov (lift_e e he s) = ψ (γ_e e s) := by
      intro e he s
      exact congr_fun (hCov.liftPath_lifts (α_e e he) (sec₁ (α_e e he 0))
        (hSec₁ (α_e e he 0)).symm) s
    let δθ : R3 × R3 → ℝ :=
      fun e => if he : IsUndirEdge e then lift_e e he 1 - lift_e e he 0 else 0
    have hSkew : ∀ u w : R3, δθ (w, u) = -δθ (u, w) := by
      intro u w
      by_cases he : IsUndirEdge (u, w)
      · have he' : IsUndirEdge (w, u) := he.symm
        dsimp only [δθ]
        rw [dif_pos he', dif_pos he]
        let g_rev : unitInterval → ℝ := fun s => lift_e (u, w) he (unitInterval.symm s)
        have hg_rev_cont : Continuous g_rev :=
          (lift_e (u, w) he).continuous.comp unitInterval.continuous_symm
        have hEq_rev : ∀ s : unitInterval, p_cov (lift_e (w, u) he' s) = p_cov (g_rev s) := by
          intro s
          rw [hLift_lifts (w, u) he' s, hLift_lifts (u, w) he (unitInterval.symm s)]
          dsimp only [γ_e]
          rw [unitInterval.coe_symm_eq]
          have hsub : 1 - (1 - (s : ℝ)) = (s : ℝ) := by ring
          rw [hsub, add_comm]
        have hDiff := hConstDiff (lift_e (w, u) he') g_rev
          (lift_e (w, u) he').continuous hg_rev_cont hEq_rev
        dsimp only [g_rev] at hDiff
        rw [unitInterval.symm_one, unitInterval.symm_zero] at hDiff
        linarith
      · have he' : ¬ IsUndirEdge (w, u) := fun h => he h.symm
        dsimp only [δθ]
        rw [dif_neg he', dif_neg he, neg_zero]
    have hTri : ∀ t ∈ K_raw, δθ (t.1, t.2.1) + δθ (t.2.1, t.2.2) + δθ (t.2.2, t.1) = 0 := by
      intro t ht
      let a : R3 := t.1
      let b : R3 := t.2.1
      let d : R3 := t.2.2
      have hab_dir : (a, b) ∈ annDirEdges K_raw :=
        List.mem_flatMap.mpr ⟨t, ht, by simp [a, b]⟩
      have hbd_dir : (b, d) ∈ annDirEdges K_raw :=
        List.mem_flatMap.mpr ⟨t, ht, by simp [b, d]⟩
      have hda_dir : (d, a) ∈ annDirEdges K_raw :=
        List.mem_flatMap.mpr ⟨t, ht, by simp [d, a]⟩
      have he_ab : IsUndirEdge (a, b) := Or.inl hab_dir
      have he_db : IsUndirEdge (d, b) := Or.inr hbd_dir
      have he_da : IsUndirEdge (d, a) := Or.inl hda_dir
      let Φ_tri : unitInterval × unitInterval → R3 :=
        fun p => (1 - (p.1 : ℝ)) • d + (p.1 : ℝ) • ((1 - (p.2 : ℝ)) • a + (p.2 : ℝ) • b)
      have hCont_Φtri : Continuous Φ_tri := by
        have hτ : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hσ : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.sub hτ).smul continuous_const).add
          (hτ.smul (((continuous_const.sub hσ).smul continuous_const).add
            (hσ.smul continuous_const)))
      have hMem_Φtri : ∀ p : unitInterval × unitInterval, Φ_tri p ∈ annSurfCarrier K_raw := by
        intro p
        have hConv : Convex ℝ (annTriSet t) :=
          convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
        have ha_m : a ∈ annTriSet t := subset_convexHull ℝ _ (by simp [a])
        have hb_m : b ∈ annTriSet t := subset_convexHull ℝ _ (by simp [b])
        have hd_m : d ∈ annTriSet t := subset_convexHull ℝ _ (by simp [d])
        have hq_m : (1 - (p.2 : ℝ)) • a + (p.2 : ℝ) • b ∈ annTriSet t :=
          hConv ha_m hb_m (by linarith [p.2.2.2]) p.2.2.1 (by ring)
        exact ⟨t, ht, hConv hd_m hq_m (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
      let H_tri : C(unitInterval × unitInterval, AddCircle (1 : ℝ)) :=
        ⟨fun p => ψ (Φ_tri p), hCont_ψ.comp_continuous hCont_Φtri hMem_Φtri⟩
      let f₀ : C(unitInterval, ℝ) := ContinuousMap.const unitInterval (sec₁ (ψ d))
      have hH0 : ∀ σ : unitInterval, H_tri (0, σ) = p_cov (f₀ σ) := by
        intro σ
        change ψ (Φ_tri (0, σ)) = p_cov (sec₁ (ψ d))
        rw [hSec₁]
        congr 1
        dsimp only [Φ_tri]
        simp [Set.Icc.coe_zero]
      let G_til : C(unitInterval × unitInterval, ℝ) := hCov.liftHomotopy H_tri f₀ hH0
      have hG_lifts : ∀ p : unitInterval × unitInterval, p_cov (G_til p) = ψ (Φ_tri p) :=
        fun p => congr_fun (hCov.liftHomotopy_lifts H_tri f₀ hH0) p
      have hG_zero : G_til (0, 1) = G_til (0, 0) := by
        have h01 := hCov.liftHomotopy_zero H_tri f₀ hH0 1
        have h00 := hCov.liftHomotopy_zero H_tri f₀ hH0 0
        change G_til (0, 1) = f₀ 1 at h01
        change G_til (0, 0) = f₀ 0 at h00
        rw [h01, h00]
        rfl
      have h_ab : δθ (a, b) = G_til (1, 1) - G_til (1, 0) := by
        dsimp only [δθ]
        rw [dif_pos he_ab]
        refine hConstDiff (lift_e (a, b) he_ab) (fun s => G_til (1, s))
          (lift_e (a, b) he_ab).continuous
          (G_til.continuous.comp (continuous_const.prodMk continuous_id)) ?_
        intro s
        rw [hLift_lifts (a, b) he_ab s, hG_lifts (1, s)]
        congr 1
        dsimp only [γ_e, Φ_tri]
        simp [Set.Icc.coe_one]
      have h_da : δθ (d, a) = G_til (1, 0) - G_til (0, 0) := by
        dsimp only [δθ]
        rw [dif_pos he_da]
        refine hConstDiff (lift_e (d, a) he_da) (fun s => G_til (s, 0))
          (lift_e (d, a) he_da).continuous
          (G_til.continuous.comp (continuous_id.prodMk continuous_const)) ?_
        intro s
        rw [hLift_lifts (d, a) he_da s, hG_lifts (s, 0)]
        congr 1
        dsimp only [γ_e, Φ_tri]
        simp [Set.Icc.coe_zero]
      have h_db : δθ (d, b) = G_til (1, 1) - G_til (0, 1) := by
        dsimp only [δθ]
        rw [dif_pos he_db]
        refine hConstDiff (lift_e (d, b) he_db) (fun s => G_til (s, 1))
          (lift_e (d, b) he_db).continuous
          (G_til.continuous.comp (continuous_id.prodMk continuous_const)) ?_
        intro s
        rw [hLift_lifts (d, b) he_db s, hG_lifts (s, 1)]
        congr 1
        dsimp only [γ_e, Φ_tri]
        simp [Set.Icc.coe_one]
      have h_bd : δθ (b, d) = G_til (0, 1) - G_til (1, 1) := by
        rw [hSkew d b, h_db]
        ring
      change δθ (a, b) + δθ (b, d) + δθ (d, a) = 0
      linarith
    have hSeg : ∀ e ∈ annDirEdges K_raw, ∀ g : R3 → ℝ,
        ContinuousOn g (segment ℝ e.1 e.2) →
        (∀ y ∈ segment ℝ e.1 e.2, p_cov (g y) = ψ y) →
        δθ e = g e.2 - g e.1 := by
      intro e he_dir g hg_cont hg_lift
      have he : IsUndirEdge e := Or.inl he_dir
      dsimp only [δθ]
      rw [dif_pos he]
      have hDiff := hConstDiff (lift_e e he) (fun s => g (γ_e e s))
        (lift_e e he).continuous
        (hg_cont.comp_continuous (hCont_γ e) (hMem_γ e))
        (fun s => by rw [hLift_lifts e he s, ← hg_lift (γ_e e s) (hMem_γ e s)])
      rw [hDiff, hγ1 e, hγ0 e]
    exact ⟨δθ, hSkew, hTri, hSeg⟩

  
  have hSideLift :
      ∀ (r_star : ℝ) (t : AnnTri3) (p q : R3),
        r_star ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) →
        t ∈ K_raw →
        p ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        Φ_col p ∈ planarFrameBdry c r_star →
        Φ_col q ∈ planarFrameBdry c r_star →
        ∃ g : R3 → ℝ,
          ContinuousOn g (segment ℝ p q) ∧
          (∀ y ∈ segment ℝ p q,
            (QuotientAddGroup.mk (g y) : AddCircle (1 : ℝ)) = (modelTorusProj (Φ_col y)).2) ∧
          g q - g p =
            (((Φ_col p) 0 - 2) * (Φ_col q) 2 - (Φ_col p) 2 * ((Φ_col q) 0 - 2)) /
              (8 * r_star ^ 2) := by
    intro r_star t p q hr_star ht hp hq hp_bdry hq_bdry
    obtain ⟨⟨A, hEqA⟩, hD1, hD2⟩ := hTri_raw t ht
    have hr_pos : 0 < r_star := by linarith [hr_star.1]
    have hr_ne : r_star ≠ 0 := ne_of_gt hr_pos
    have hp_tri : p ∈ annTriSet t := subset_convexHull ℝ _ hp
    have hq_tri : q ∈ annTriSet t := subset_convexHull ℝ _ hq
    have hSeg_tri : segment ℝ p q ⊆ annTriSet t :=
      (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)).segment_subset hp_tri hq_tri
    have hCont_A : Continuous A := A.continuous_of_finiteDimensional
    have hCont_coord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hLinCoord : ∀ (α β : ℝ) (v₁ v₂ : R3) (i : Fin 3),
        (α • v₁ + β • v₂) i = α * v₁ i + β * v₂ i :=
      fun _ _ _ _ _ => by simp
    have hAp : A p = Φ_col p := (hEqA hp_tri).symm
    have hAq : A q = Φ_col q := (hEqA hq_tri).symm
    have hAffSeg : ∀ y ∈ segment ℝ p q,
        ∃ s ∈ Set.Icc (0 : ℝ) 1,
          Φ_col y = A y ∧ A y = (1 - s) • Φ_col p + s • Φ_col q := by
      intro y hy
      have hy_tri : y ∈ annTriSet t := hSeg_tri hy
      rw [segment_eq_image ℝ p q] at hy
      rcases hy with ⟨s, hs, rfl⟩
      refine ⟨s, hs, hEqA hy_tri, ?_⟩
      dsimp only
      rw [← AffineMap.lineMap_apply_module p q s, A.apply_lineMap,
        AffineMap.lineMap_apply_module, hAp, hAq]
    have hProjBdry : ∀ u : R3, u ∈ planarFrameBdry c r_star →
        (modelTorusProj u).2 =
          QuotientAddGroup.mk ((sqPerimCoord ((u 0 - 2) / r_star) (u 2 / r_star)).2 / 8) ∧
        max (|(u 0 - 2) / r_star|) (|u 2 / r_star|) = 1 := by
      rintro u ⟨hu_max, hu_1⟩
      have hu0_sub : |u 0 - 2| ≤ r_star := le_trans (le_max_left _ _) (le_of_eq hu_max)
      have hu0_lo : 3 / 2 ≤ u 0 := by linarith [(abs_le.mp hu0_sub).1, hr_star.2]
      have hu0_nonneg : 0 ≤ u 0 := by linarith
      have hc_abs : |u 1| ≤ 1 / 64 := by
        rw [hu_1]
        exact abs_le.mpr ⟨le_of_lt hc_Ioo.1, le_of_lt hc_Ioo.2⟩
      have hM_eq : max (|u 0|) (|u 1|) = u 0 := by
        rw [abs_of_nonneg hu0_nonneg]
        exact max_eq_left (by linarith)
      have hDist_eq : plTorusDist u = r_star := by
        unfold plTorusDist
        rw [hM_eq]
        exact hu_max
      have hMax1 : max (|(u 0 - 2) / r_star|) (|u 2 / r_star|) = 1 := by
        have hr_inv_nonneg : 0 ≤ r_star⁻¹ := inv_nonneg.mpr (le_of_lt hr_pos)
        rw [abs_div, abs_div, abs_of_pos hr_pos, div_eq_inv_mul, div_eq_inv_mul,
          ← mul_max_of_nonneg _ _ hr_inv_nonneg, hu_max, inv_mul_cancel₀ hr_ne]
      refine ⟨?_, hMax1⟩
      unfold modelTorusProj sqCircleInv
      dsimp only
      rw [hM_eq, hDist_eq]
    have hSqPerim1 : ∀ w₁ w₂ : ℝ, max (|w₁|) (|w₂|) = 1 →
        (sqPerimCoord w₁ w₂).2 =
          if w₁ = 1 ∧ w₂ < 1 then 1 + w₂
          else if w₂ = 1 ∧ -1 < w₁ then 3 - w₁
          else if w₁ = -1 ∧ -1 < w₂ then 5 - w₂
          else 7 + w₁ := by
      intro w₁ w₂ hr
      unfold sqPerimCoord
      dsimp only
      rw [hr]
      simp only [one_ne_zero, ↓reduceIte]
      split_ifs <;> dsimp only <;> ring
    let u₁ : R3 := Φ_col p
    let u₂ : R3 := Φ_col q
    have hu₁_max : max (|u₁ 0 - 2|) (|u₁ 2|) = r_star := hp_bdry.1
    have hu₁_1 : u₁ 1 = c := hp_bdry.2
    have hu₂_max : max (|u₂ 0 - 2|) (|u₂ 2|) = r_star := hq_bdry.1
    have hu₂_1 : u₂ 1 = c := hq_bdry.2
    have hAbsConv : ∀ {α β a b R : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 →
        |a| ≤ R → |b| ≤ R → |α * a + β * b| ≤ R := by
      intro α β a b R hα hβ hαβ ha hb
      rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
      rcases abs_le.mp hb with ⟨hb_lo, hb_hi⟩
      refine abs_le.mpr ⟨?_, ?_⟩
      · calc -R = (α + β) * (-R) := by rw [hαβ, one_mul]
          _ = α * (-R) + β * (-R) := by ring
          _ ≤ α * a + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left ha_lo hα) (mul_le_mul_of_nonneg_left hb_lo hβ)
      · calc α * a + β * b
            ≤ α * R + β * R :=
              add_le_add (mul_le_mul_of_nonneg_left ha_hi hα) (mul_le_mul_of_nonneg_left hb_hi hβ)
          _ = (α + β) * R := by ring
          _ = R := by rw [hαβ, one_mul]
    rcases hD1 with h1_le | h1_ge
    · rcases hD2 with h2_le | h2_ge
      · 
        have hWestPt : ∀ {y : R3}, y ∈ annTriSet t → max (|(Φ_col y) 0 - 2|) (|(Φ_col y) 2|) = r_star →
            (Φ_col y) 0 - 2 = -r_star ∧ |(Φ_col y) 2| ≤ r_star := by
          intro y hy hmax
          have hd1 := h1_le y hy
          have hd2 := h2_le y hy
          have hz_le : |(Φ_col y) 2| ≤ -((Φ_col y) 0 - 2) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hx_nonpos : (Φ_col y) 0 - 2 ≤ 0 := by linarith [abs_nonneg ((Φ_col y) 2)]
          have hx_abs : |(Φ_col y) 0 - 2| = -((Φ_col y) 0 - 2) := abs_of_nonpos hx_nonpos
          rw [hx_abs, max_eq_left hz_le] at hmax
          exact ⟨by linarith, by linarith⟩
        obtain ⟨hu₁_x, hu₁_z⟩ := hWestPt hp_tri hu₁_max
        obtain ⟨hu₂_x, hu₂_z⟩ := hWestPt hq_tri hu₂_max
        refine ⟨fun y => (5 - (A y) 2 / r_star) / 8, ?_, ?_, ?_⟩
        · exact (((continuous_const.sub (((hCont_coord 2).comp hCont_A).div_const r_star)).div_const
            8).continuousOn)
        · intro y hy
          obtain ⟨s, ⟨hs0, hs1⟩, hΦA, hAs⟩ := hAffSeg y hy
          have h1s0 : 0 ≤ 1 - s := by linarith
          let u : R3 := Φ_col y
          have hu_eq : u = (1 - s) • u₁ + s • u₂ := hΦA.trans hAs
          have hu0 : u 0 - 2 = -r_star := by
            have h0 := hLinCoord (1 - s) s u₁ u₂ 0
            have h1x : u₁ 0 = 2 - r_star := by change (Φ_col p) 0 = 2 - r_star; linarith [hu₁_x]
            have h2x : u₂ 0 = 2 - r_star := by change (Φ_col q) 0 = 2 - r_star; linarith [hu₂_x]
            rw [← hu_eq, h1x, h2x] at h0
            linarith [show (1 - s) * (2 - r_star) + s * (2 - r_star) = 2 - r_star by ring]
          have hu1 : u 1 = c := by
            have h1 := hLinCoord (1 - s) s u₁ u₂ 1
            rw [← hu_eq, hu₁_1, hu₂_1] at h1
            linarith
          have hu2_abs : |u 2| ≤ r_star := by
            rw [hu_eq, hLinCoord]
            exact hAbsConv h1s0 hs0 (by ring) hu₁_z hu₂_z
          have hu_bdry : u ∈ planarFrameBdry c r_star := by
            refine ⟨?_, hu1⟩
            have hx_abs : |u 0 - 2| = r_star := by rw [hu0, abs_neg, abs_of_pos hr_pos]
            rw [hx_abs]
            exact max_eq_left hu2_abs
          obtain ⟨hProj_u, hMax_u⟩ := hProjBdry u hu_bdry
          have hx_div : (u 0 - 2) / r_star = -1 := by
            rw [hu0]
            field_simp [hr_ne]
          let z_hat : ℝ := u 2 / r_star
          have hz_abs : |z_hat| ≤ 1 := by
            have hle := le_max_right (|(u 0 - 2) / r_star|) (|z_hat|)
            dsimp only [z_hat] at hle ⊢
            linarith [hMax_u]
          have hz_lo : -1 ≤ z_hat := (abs_le.mp hz_abs).1
          have hSq_val : (sqPerimCoord (-1) z_hat).2 = 5 - z_hat := by
            rw [hx_div] at hMax_u
            rw [hSqPerim1 (-1) z_hat hMax_u]
            have hB1 : ¬ ((-1 : ℝ) = 1 ∧ z_hat < 1) := by norm_num
            have hB2 : ¬ (z_hat = 1 ∧ (-1 : ℝ) < -1) := by norm_num
            rw [if_neg hB1, if_neg hB2]
            rcases lt_or_eq_of_le hz_lo with hgt | heq
            · rw [if_pos ⟨rfl, hgt⟩]
            · rw [← heq]
              have hB3 : ¬ ((-1 : ℝ) = -1 ∧ (-1 : ℝ) < -1) := by norm_num
              rw [if_neg hB3]
              norm_num
          change QuotientAddGroup.mk ((5 - (A y) 2 / r_star) / 8) = (modelTorusProj u).2
          rw [← hΦA, hProj_u, hx_div, show u 2 / r_star = z_hat from rfl, hSq_val]
        · dsimp only
          rw [hAp, hAq]
          change (5 - u₂ 2 / r_star) / 8 - (5 - u₁ 2 / r_star) / 8 =
            ((u₁ 0 - 2) * u₂ 2 - u₁ 2 * (u₂ 0 - 2)) / (8 * r_star ^ 2)
          rw [hu₁_x, hu₂_x]
          field_simp [hr_ne]
          ring
      · 
        have hNorthPt : ∀ {y : R3}, y ∈ annTriSet t → max (|(Φ_col y) 0 - 2|) (|(Φ_col y) 2|) = r_star →
            (Φ_col y) 2 = r_star ∧ |(Φ_col y) 0 - 2| ≤ r_star := by
          intro y hy hmax
          have hd1 := h1_le y hy
          have hd2 := h2_ge y hy
          have hx_le : |(Φ_col y) 0 - 2| ≤ (Φ_col y) 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hz_nonneg : 0 ≤ (Φ_col y) 2 := by linarith [abs_nonneg ((Φ_col y) 0 - 2)]
          have hz_abs : |(Φ_col y) 2| = (Φ_col y) 2 := abs_of_nonneg hz_nonneg
          rw [hz_abs, max_eq_right hx_le] at hmax
          exact ⟨hmax, by linarith⟩
        obtain ⟨hu₁_z, hu₁_x⟩ := hNorthPt hp_tri hu₁_max
        obtain ⟨hu₂_z, hu₂_x⟩ := hNorthPt hq_tri hu₂_max
        refine ⟨fun y => (3 - ((A y) 0 - 2) / r_star) / 8, ?_, ?_, ?_⟩
        · exact (((continuous_const.sub
            ((((hCont_coord 0).comp hCont_A).sub continuous_const).div_const r_star)).div_const
            8).continuousOn)
        · intro y hy
          obtain ⟨s, ⟨hs0, hs1⟩, hΦA, hAs⟩ := hAffSeg y hy
          have h1s0 : 0 ≤ 1 - s := by linarith
          let u : R3 := Φ_col y
          have hu_eq : u = (1 - s) • u₁ + s • u₂ := hΦA.trans hAs
          have hu2 : u 2 = r_star := by
            have h2 := hLinCoord (1 - s) s u₁ u₂ 2
            rw [← hu_eq, hu₁_z, hu₂_z] at h2
            linarith
          have hu1 : u 1 = c := by
            have h1 := hLinCoord (1 - s) s u₁ u₂ 1
            rw [← hu_eq, hu₁_1, hu₂_1] at h1
            linarith
          have hu0_sub_eq : u 0 - 2 = (1 - s) * (u₁ 0 - 2) + s * (u₂ 0 - 2) := by
            have h0 := hLinCoord (1 - s) s u₁ u₂ 0
            rw [← hu_eq] at h0
            linarith
          have hu0_abs : |u 0 - 2| ≤ r_star := by
            rw [hu0_sub_eq]
            exact hAbsConv h1s0 hs0 (by ring) hu₁_x hu₂_x
          have hu_bdry : u ∈ planarFrameBdry c r_star := by
            refine ⟨?_, hu1⟩
            have hz_abs : |u 2| = r_star := by rw [hu2, abs_of_pos hr_pos]
            rw [hz_abs]
            exact max_eq_right hu0_abs
          obtain ⟨hProj_u, hMax_u⟩ := hProjBdry u hu_bdry
          have hz_div : u 2 / r_star = 1 := by
            rw [hu2, div_self hr_ne]
          let x_hat : ℝ := (u 0 - 2) / r_star
          have hx_abs : |x_hat| ≤ 1 := by
            have hle := le_max_left (|x_hat|) (|u 2 / r_star|)
            dsimp only [x_hat] at hle ⊢
            linarith [hMax_u]
          have hx_lo : -1 ≤ x_hat := (abs_le.mp hx_abs).1
          have hSq_val : (sqPerimCoord x_hat 1).2 = 3 - x_hat := by
            rw [hz_div] at hMax_u
            rw [hSqPerim1 x_hat 1 hMax_u]
            have hB1 : ¬ (x_hat = 1 ∧ (1 : ℝ) < 1) := by norm_num
            rw [if_neg hB1]
            rcases lt_or_eq_of_le hx_lo with hgt | heq
            · rw [if_pos ⟨rfl, hgt⟩]
            · rw [← heq]
              have hB2 : ¬ ((1 : ℝ) = 1 ∧ (-1 : ℝ) < -1) := by norm_num
              have hB3 : (-1 : ℝ) = -1 ∧ (-1 : ℝ) < 1 := by norm_num
              rw [if_neg hB2, if_pos hB3]
              norm_num
          change QuotientAddGroup.mk ((3 - ((A y) 0 - 2) / r_star) / 8) = (modelTorusProj u).2
          rw [← hΦA, hProj_u, hz_div, show (u 0 - 2) / r_star = x_hat from rfl, hSq_val]
        · dsimp only
          rw [hAp, hAq]
          change (3 - (u₂ 0 - 2) / r_star) / 8 - (3 - (u₁ 0 - 2) / r_star) / 8 =
            ((u₁ 0 - 2) * u₂ 2 - u₁ 2 * (u₂ 0 - 2)) / (8 * r_star ^ 2)
          rw [hu₁_z, hu₂_z]
          field_simp [hr_ne]
          ring
    · rcases hD2 with h2_le | h2_ge
      · 
        have hSouthPt : ∀ {y : R3}, y ∈ annTriSet t → max (|(Φ_col y) 0 - 2|) (|(Φ_col y) 2|) = r_star →
            (Φ_col y) 2 = -r_star ∧ |(Φ_col y) 0 - 2| ≤ r_star := by
          intro y hy hmax
          have hd1 := h1_ge y hy
          have hd2 := h2_le y hy
          have hx_le : |(Φ_col y) 0 - 2| ≤ -((Φ_col y) 2) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hz_nonpos : (Φ_col y) 2 ≤ 0 := by linarith [abs_nonneg ((Φ_col y) 0 - 2)]
          have hz_abs : |(Φ_col y) 2| = -((Φ_col y) 2) := abs_of_nonpos hz_nonpos
          rw [hz_abs, max_eq_right hx_le] at hmax
          exact ⟨by linarith, by linarith⟩
        obtain ⟨hu₁_z, hu₁_x⟩ := hSouthPt hp_tri hu₁_max
        obtain ⟨hu₂_z, hu₂_x⟩ := hSouthPt hq_tri hu₂_max
        refine ⟨fun y => (7 + ((A y) 0 - 2) / r_star) / 8, ?_, ?_, ?_⟩
        · exact (((continuous_const.add
            ((((hCont_coord 0).comp hCont_A).sub continuous_const).div_const r_star)).div_const
            8).continuousOn)
        · intro y hy
          obtain ⟨s, ⟨hs0, hs1⟩, hΦA, hAs⟩ := hAffSeg y hy
          have h1s0 : 0 ≤ 1 - s := by linarith
          let u : R3 := Φ_col y
          have hu_eq : u = (1 - s) • u₁ + s • u₂ := hΦA.trans hAs
          have hu2 : u 2 = -r_star := by
            have h2 := hLinCoord (1 - s) s u₁ u₂ 2
            rw [← hu_eq, hu₁_z, hu₂_z] at h2
            linarith
          have hu1 : u 1 = c := by
            have h1 := hLinCoord (1 - s) s u₁ u₂ 1
            rw [← hu_eq, hu₁_1, hu₂_1] at h1
            linarith
          have hu0_sub_eq : u 0 - 2 = (1 - s) * (u₁ 0 - 2) + s * (u₂ 0 - 2) := by
            have h0 := hLinCoord (1 - s) s u₁ u₂ 0
            rw [← hu_eq] at h0
            linarith
          have hu0_abs : |u 0 - 2| ≤ r_star := by
            rw [hu0_sub_eq]
            exact hAbsConv h1s0 hs0 (by ring) hu₁_x hu₂_x
          have hu_bdry : u ∈ planarFrameBdry c r_star := by
            refine ⟨?_, hu1⟩
            have hz_abs : |u 2| = r_star := by rw [hu2, abs_neg, abs_of_pos hr_pos]
            rw [hz_abs]
            exact max_eq_right hu0_abs
          obtain ⟨hProj_u, hMax_u⟩ := hProjBdry u hu_bdry
          have hz_div : u 2 / r_star = -1 := by
            rw [hu2]
            field_simp [hr_ne]
          let x_hat : ℝ := (u 0 - 2) / r_star
          have hx_abs : |x_hat| ≤ 1 := by
            have hle := le_max_left (|x_hat|) (|u 2 / r_star|)
            dsimp only [x_hat] at hle ⊢
            linarith [hMax_u]
          have hx_hi : x_hat ≤ 1 := (abs_le.mp hx_abs).2
          change (QuotientAddGroup.mk ((7 + ((A y) 0 - 2) / r_star) / 8) : AddCircle (1 : ℝ)) =
            (modelTorusProj u).2
          rw [← hΦA, hProj_u, hz_div, show (u 0 - 2) / r_star = x_hat from rfl]
          rw [hz_div] at hMax_u
          rw [hSqPerim1 x_hat (-1) hMax_u]
          rcases lt_or_eq_of_le hx_hi with hlt | heq
          · have hB1 : ¬ (x_hat = 1 ∧ (-1 : ℝ) < 1) := fun h => ne_of_lt hlt h.1
            have hB2 : ¬ ((-1 : ℝ) = 1 ∧ -1 < x_hat) := by norm_num
            have hB3 : ¬ (x_hat = -1 ∧ (-1 : ℝ) < -1) := by norm_num
            rw [if_neg hB1, if_neg hB2, if_neg hB3]
          · rw [heq]
            have hB1 : (1 : ℝ) = 1 ∧ (-1 : ℝ) < 1 := by norm_num
            rw [if_pos hB1,
              show ((7 + (1 : ℝ)) / 8 : ℝ) = 1 by norm_num,
              show ((1 + (-1 : ℝ)) / 8 : ℝ) = 0 by norm_num,
              QuotientAddGroup.mk_zero]
            exact (QuotientAddGroup.eq_zero_iff (1 : ℝ)).mpr (AddSubgroup.mem_zmultiples (1 : ℝ))
        · dsimp only
          rw [hAp, hAq]
          change (7 + (u₂ 0 - 2) / r_star) / 8 - (7 + (u₁ 0 - 2) / r_star) / 8 =
            ((u₁ 0 - 2) * u₂ 2 - u₁ 2 * (u₂ 0 - 2)) / (8 * r_star ^ 2)
          rw [hu₁_z, hu₂_z]
          field_simp [hr_ne]
          ring
      · 
        have hEastPt : ∀ {y : R3}, y ∈ annTriSet t → max (|(Φ_col y) 0 - 2|) (|(Φ_col y) 2|) = r_star →
            (Φ_col y) 0 - 2 = r_star ∧ |(Φ_col y) 2| ≤ r_star := by
          intro y hy hmax
          have hd1 := h1_ge y hy
          have hd2 := h2_ge y hy
          have hz_le : |(Φ_col y) 2| ≤ (Φ_col y) 0 - 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hx_nonneg : 0 ≤ (Φ_col y) 0 - 2 := by linarith [abs_nonneg ((Φ_col y) 2)]
          have hx_abs : |(Φ_col y) 0 - 2| = (Φ_col y) 0 - 2 := abs_of_nonneg hx_nonneg
          rw [hx_abs, max_eq_left hz_le] at hmax
          exact ⟨hmax, by linarith⟩
        obtain ⟨hu₁_x, hu₁_z⟩ := hEastPt hp_tri hu₁_max
        obtain ⟨hu₂_x, hu₂_z⟩ := hEastPt hq_tri hu₂_max
        refine ⟨fun y => (1 + (A y) 2 / r_star) / 8, ?_, ?_, ?_⟩
        · exact (((continuous_const.add (((hCont_coord 2).comp hCont_A).div_const r_star)).div_const
            8).continuousOn)
        · intro y hy
          obtain ⟨s, ⟨hs0, hs1⟩, hΦA, hAs⟩ := hAffSeg y hy
          have h1s0 : 0 ≤ 1 - s := by linarith
          let u : R3 := Φ_col y
          have hu_eq : u = (1 - s) • u₁ + s • u₂ := hΦA.trans hAs
          have hu0 : u 0 - 2 = r_star := by
            have h0 := hLinCoord (1 - s) s u₁ u₂ 0
            have h1x : u₁ 0 = 2 + r_star := by change (Φ_col p) 0 = 2 + r_star; linarith [hu₁_x]
            have h2x : u₂ 0 = 2 + r_star := by change (Φ_col q) 0 = 2 + r_star; linarith [hu₂_x]
            rw [← hu_eq, h1x, h2x] at h0
            linarith [show (1 - s) * (2 + r_star) + s * (2 + r_star) = 2 + r_star by ring]
          have hu1 : u 1 = c := by
            have h1 := hLinCoord (1 - s) s u₁ u₂ 1
            rw [← hu_eq, hu₁_1, hu₂_1] at h1
            linarith
          have hu2_abs : |u 2| ≤ r_star := by
            rw [hu_eq, hLinCoord]
            exact hAbsConv h1s0 hs0 (by ring) hu₁_z hu₂_z
          have hu_bdry : u ∈ planarFrameBdry c r_star := by
            refine ⟨?_, hu1⟩
            have hx_abs : |u 0 - 2| = r_star := by rw [hu0, abs_of_pos hr_pos]
            rw [hx_abs]
            exact max_eq_left hu2_abs
          obtain ⟨hProj_u, hMax_u⟩ := hProjBdry u hu_bdry
          have hx_div : (u 0 - 2) / r_star = 1 := by
            rw [hu0, div_self hr_ne]
          let z_hat : ℝ := u 2 / r_star
          have hz_abs : |z_hat| ≤ 1 := by
            have hle := le_max_right (|(u 0 - 2) / r_star|) (|z_hat|)
            dsimp only [z_hat] at hle ⊢
            linarith [hMax_u]
          have hz_hi : z_hat ≤ 1 := (abs_le.mp hz_abs).2
          have hSq_val : (sqPerimCoord 1 z_hat).2 = 1 + z_hat := by
            rw [hx_div] at hMax_u
            rw [hSqPerim1 1 z_hat hMax_u]
            rcases lt_or_eq_of_le hz_hi with hlt | heq
            · rw [if_pos ⟨rfl, hlt⟩]
            · rw [heq]
              have hB1 : ¬ ((1 : ℝ) = 1 ∧ (1 : ℝ) < 1) := by norm_num
              have hB2 : (1 : ℝ) = 1 ∧ (-1 : ℝ) < 1 := by norm_num
              rw [if_neg hB1, if_pos hB2]
              norm_num
          change QuotientAddGroup.mk ((1 + (A y) 2 / r_star) / 8) = (modelTorusProj u).2
          rw [← hΦA, hProj_u, hx_div, show u 2 / r_star = z_hat from rfl, hSq_val]
        · dsimp only
          rw [hAp, hAq]
          change (1 + u₂ 2 / r_star) / 8 - (1 + u₁ 2 / r_star) / 8 =
            ((u₁ 0 - 2) * u₂ 2 - u₁ 2 * (u₂ 0 - 2)) / (8 * r_star ^ 2)
          rw [hu₁_x, hu₂_x]
          field_simp [hr_ne]
          ring

  
  have hSkewSum : ∀ (S : List AnnTri3) (f : R3 × R3 → ℝ),
      (annDirEdges S).Nodup →
      (∀ u w : R3, f (w, u) = -f (u, w)) →
      (S.map (fun t => f (t.1, t.2.1) + f (t.2.1, t.2.2) + f (t.2.2, t.1))).sum =
        ((annBdryEdges S).map f).sum := by
    haveI : DecidableEq (R3 × R3) := Classical.decEq (R3 × R3)
    intro S f hNodup hSkew
    have hFlat : ∀ L : List AnnTri3,
        (L.map (fun t => f (t.1, t.2.1) + f (t.2.1, t.2.2) + f (t.2.2, t.1))).sum =
          ((annDirEdges L).map f).sum := by
      intro L
      induction L with
      | nil => simp [annDirEdges]
      | cons t ts ih =>
        have hEdges : annDirEdges (t :: ts) =
            [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ++ annDirEdges ts := rfl
        rw [List.map_cons, List.sum_cons, hEdges, List.map_append, List.sum_append, ← ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        ring
    rw [hFlat S]
    let E_all : Finset (R3 × R3) := (annDirEdges S).toFinset
    have hNodupB : (annBdryEdges S).Nodup := hNodup.filter _
    rw [← List.sum_toFinset f hNodup, ← List.sum_toFinset f hNodupB]
    have hSplit := (Finset.sum_filter_add_sum_filter_not E_all
      (fun e : R3 × R3 => (e.2, e.1) ∈ E_all) f).symm
    change E_all.sum f = (annBdryEdges S).toFinset.sum f
    rw [hSplit]
    have hBdrySet : E_all.filter (fun e : R3 × R3 => ¬ ((e.2, e.1) ∈ E_all)) =
        (annBdryEdges S).toFinset := by
      ext e
      simp only [E_all, Finset.mem_filter, List.mem_toFinset, annBdryEdges, List.mem_filter,
        decide_eq_true_eq]
    have hIntZero : (E_all.filter (fun e : R3 × R3 => (e.2, e.1) ∈ E_all)).sum f = 0 := by
      refine Finset.sum_involution (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
      · intro e _
        rw [hSkew e.1 e.2]
        ring
      · intro e _ hne hEq
        have he12 : e.2 = e.1 := (Prod.ext_iff.mp hEq).1
        have hself : f e = -f e := by
          rcases e with ⟨u, w⟩
          dsimp only at he12
          rw [he12]
          exact hSkew u u
        exact hne (by linarith)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
        exact Finset.mem_filter.mpr ⟨he2, he1⟩
      · intro e _
        exact Prod.mk.eta
    rw [hIntZero, hBdrySet, zero_add]

  let ω_Φ : R3 × R3 → ℝ :=
    fun e => ((Φ_col e.1) 0 - 2) * (Φ_col e.2) 2 - (Φ_col e.1) 2 * ((Φ_col e.2) 0 - 2)
  let D_Φ : AnnTri3 → ℝ :=
    fun t => annTriDet02 (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2)

  have hGreenDet02 : ∀ S : List AnnTri3,
      (annDirEdges S).Nodup →
      (S.map D_Φ).sum = ((annBdryEdges S).map ω_Φ).sum := by
    intro S hNodup
    have hSkew_ω : ∀ u w : R3, ω_Φ (w, u) = -ω_Φ (u, w) := by
      intro u w
      dsimp only [ω_Φ]
      ring
    have hTri_ω : ∀ t : AnnTri3,
        D_Φ t = ω_Φ (t.1, t.2.1) + ω_Φ (t.2.1, t.2.2) + ω_Φ (t.2.2, t.1) := by
      intro t
      dsimp only [D_Φ, ω_Φ, annTriDet02]
      ring
    rw [show S.map D_Φ = S.map (fun t => ω_Φ (t.1, t.2.1) + ω_Φ (t.2.1, t.2.2) + ω_Φ (t.2.2, t.1))
      from List.map_congr_left (fun t _ => hTri_ω t)]
    exact hSkewSum S ω_Φ hNodup hSkew_ω

  have hFilterSplit : ∀ (L : List (R3 × R3)) (p : R3 × R3 → Bool) (f : R3 × R3 → ℝ),
      (L.map f).sum = ((L.filter p).map f).sum + ((L.filter (fun e => !p e)).map f).sum := by
    intro L p f
    induction L with
    | nil => simp
    | cons e es ih =>
      cases hpe : p e <;> simp [hpe, ih] <;> ring

  
  have hMaps_diff : Set.MapsTo Φ_col (annSurfCarrier K_raw)
      (plSolidTorus (1 / 2) \ plCoreSquare) := by
    intro y hy
    obtain ⟨hd_lo, hd_hi⟩ := hMaps_Φ hy
    refine ⟨hd_hi, ?_⟩
    rintro ⟨hM2, hz0⟩
    have hd0 : plTorusDist (Φ_col y) = 0 := by
      unfold plTorusDist
      rw [hM2, hz0]
      norm_num
    linarith

  let ψ₂ : R3 → AddCircle (1 : ℝ) := fun y => (modelTorusProj (Φ_col y)).2
  have hCont_ψ₂ : ContinuousOn ψ₂ (annSurfCarrier K_raw) :=
    continuous_snd.comp_continuousOn (hMP1.comp hCont_Φ hMaps_diff)

  obtain ⟨δθ, hSkew_θ, hTri_θ, hSeg_θ⟩ := hAddCircleCocycle ψ₂ hCont_ψ₂

  have hEvalEdge : ∀ (e : R3 × R3) (r_star : ℝ),
      e ∈ annDirEdges K_raw →
      r_star ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) →
      Φ_col e.1 ∈ planarFrameBdry c r_star →
      Φ_col e.2 ∈ planarFrameBdry c r_star →
      δθ e = ω_Φ e / (8 * r_star ^ 2) := by
    intro e r_star he hr_star he1 he2
    have hMem_t : ∃ t ∈ K_raw,
        e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨t, ht, rfl | rfl | rfl⟩
      · exact ⟨t, ht, by simp, by simp⟩
      · exact ⟨t, ht, by simp, by simp⟩
      · exact ⟨t, ht, by simp, by simp⟩
    obtain ⟨t, ht, he1_t, he2_t⟩ := hMem_t
    obtain ⟨g, hg_cont, hg_lift, hg_diff⟩ :=
      hSideLift r_star t e.1 e.2 hr_star ht he1_t he2_t he1 he2
    rw [hSeg_θ e he g hg_cont hg_lift, hg_diff]

  have hSubDir : ∀ {S : List AnnTri3}, (∀ t ∈ S, t ∈ K_raw) →
      ∀ e ∈ annBdryEdges S, e ∈ annDirEdges K_raw := by
    intro S hSub e he
    have he_dir : e ∈ annDirEdges S := (List.mem_filter.mp he).1
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht, he_t⟩
    exact List.mem_flatMap.mpr ⟨t, hSub t ht, he_t⟩

  have hZeroBdry_θ : ∀ {S : List AnnTri3},
      (annDirEdges S).Nodup → (∀ t ∈ S, t ∈ K_raw) →
      ((annBdryEdges S).map δθ).sum = 0 := by
    intro S hNodup hSub
    rw [← hSkewSum S δθ hNodup hSkew_θ]
    have hMap0 : S.map (fun t => δθ (t.1, t.2.1) + δθ (t.2.1, t.2.2) + δθ (t.2.2, t.1)) =
        S.map (fun _ => (0 : ℝ)) :=
      List.map_congr_left (fun t ht => hTri_θ t (hSub t ht))
    rw [hMap0]
    induction S with
    | nil => simp
    | cons _ _ _ => simp

  have hZ_raw : ((annBdryEdges K_raw).map δθ).sum = 0 :=
    hZeroBdry_θ hOri_raw.2.1 (fun _ ht => ht)
  have hZ_in : ((annBdryEdges K_in).map δθ).sum = 0 :=
    hZeroBdry_θ hOri_in.2.1 hSub_in
  have hZ_out : ((annBdryEdges K_out).map δθ).sum = 0 :=
    hZeroBdry_θ hOri_out.2.1 hSub_out

  have hBdryR_eq : ∀ {u : R3} {r_a r_a' : ℝ},
      u ∈ planarFrameBdry c r_a → u ∈ planarFrameBdry c r_a' → r_a = r_a' := by
    intro u r_a r_a' ha ha'
    exact ha.1.symm.trans ha'.1

  let p₁ : R3 × R3 → Bool :=
    fun e => @decide (Φ_col e.1 ∈ planarFrameBdry c r₁) (Classical.propDecidable _)
  let p₂ : R3 × R3 → Bool :=
    fun e => @decide (Φ_col e.1 ∈ planarFrameBdry c r₂) (Classical.propDecidable _)

  have hNodupSumEq : ∀ (L₁ L₂ : List (R3 × R3)) (f : R3 × R3 → ℝ),
      L₁.Nodup → L₂.Nodup → (∀ e, e ∈ L₁ ↔ e ∈ L₂) →
      (L₁.map f).sum = (L₂.map f).sum := by
    letI : DecidableEq (R3 × R3) := Classical.decEq (R3 × R3)
    intro L₁ L₂ f hnd₁ hnd₂ hmem
    rw [← List.sum_toFinset f hnd₁, ← List.sum_toFinset f hnd₂]
    have hEq : L₁.toFinset = L₂.toFinset := by
      ext e
      simp only [List.mem_toFinset]
      exact hmem e
    rw [hEq]

  let L_raw_1 := (annBdryEdges K_raw).filter p₁
  let L_raw_2 := (annBdryEdges K_raw).filter (fun e => !p₁ e)
  let L_in_1 := (annBdryEdges K_in).filter p₁
  let L_in_b := (annBdryEdges K_in).filter (fun e => !p₁ e)
  let L_out_2 := (annBdryEdges K_out).filter p₂
  let L_out_c := (annBdryEdges K_out).filter (fun e => !p₂ e)

  have hMem_in_1 : ∀ e, e ∈ L_in_1 ↔ e ∈ L_raw_1 := by
    intro e
    simp only [L_in_1, L_raw_1, p₁, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨he_in, he_r1⟩
      rcases hBdryE_in e he_in with ⟨he_raw, _, _⟩ | ⟨he_rb, _⟩
      · exact ⟨he_raw, he_r1⟩
      · exfalso
        have := hBdryR_eq he_r1 he_rb
        linarith
    · rintro ⟨he_raw, he_r1⟩
      rcases hBdryE_raw e he_raw with ⟨_, _, he_in⟩ | ⟨he_r2, _, _⟩
      · exact ⟨he_in, he_r1⟩
      · exfalso
        have := hBdryR_eq he_r1 he_r2
        linarith

  have hMem_out_2 : ∀ e, e ∈ L_out_2 ↔ e ∈ L_raw_2 := by
    intro e
    simp only [L_out_2, L_raw_2, p₁, p₂, List.mem_filter, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨he_out, he_r2⟩
      rcases hBdryE_out e he_out with ⟨he_raw, _, _⟩ | ⟨he_rc, _⟩
      · refine ⟨he_raw, fun he_r1 => ?_⟩
        have := hBdryR_eq he_r1 he_r2
        linarith
      · exfalso
        have := hBdryR_eq he_r2 he_rc
        linarith
    · rintro ⟨he_raw, hnot_r1⟩
      rcases hBdryE_raw e he_raw with ⟨he_r1, _, _⟩ | ⟨he_r2, _, he_out⟩
      · exact False.elim (hnot_r1 he_r1)
      · exact ⟨he_out, he_r2⟩

  have hSumDiv : ∀ (L : List (R3 × R3)) (D : ℝ),
      (∀ e ∈ L, δθ e = ω_Φ e / D) →
      (L.map δθ).sum = (L.map ω_Φ).sum / D := by
    intro L D hEq
    induction L with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hEq e (by simp), ih (fun x hx => hEq x (by simp [hx])), ← add_div]

  have hr₁_Icc : r₁ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨hr₁_lo, by linarith⟩
  have hrb_Icc : r_b ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hrc_Icc : r_c ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hr₂_Icc : r₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, hr₂_hi⟩

  have hEval_raw_1 : (L_raw_1.map δθ).sum = (L_raw_1.map ω_Φ).sum / (8 * r₁ ^ 2) := by
    refine hSumDiv L_raw_1 (8 * r₁ ^ 2) ?_
    intro e he
    simp only [L_raw_1, p₁, List.mem_filter, decide_eq_true_eq] at he
    rcases hBdryE_raw e he.1 with ⟨he1, he2, _⟩ | ⟨he_r2, _, _⟩
    · exact hEvalEdge e r₁ (hSubDir (fun _ ht => ht) e he.1) hr₁_Icc he1 he2
    · exfalso
      have := hBdryR_eq he.2 he_r2
      linarith

  have hEval_raw_2 : (L_raw_2.map δθ).sum = (L_raw_2.map ω_Φ).sum / (8 * r₂ ^ 2) := by
    refine hSumDiv L_raw_2 (8 * r₂ ^ 2) ?_
    intro e he
    simp only [L_raw_2, p₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    rcases hBdryE_raw e he.1 with ⟨he_r1, _, _⟩ | ⟨he1, he2, _⟩
    · exact False.elim (he.2 he_r1)
    · exact hEvalEdge e r₂ (hSubDir (fun _ ht => ht) e he.1) hr₂_Icc he1 he2

  have hEval_in_b : (L_in_b.map δθ).sum = (L_in_b.map ω_Φ).sum / (8 * r_b ^ 2) := by
    refine hSumDiv L_in_b (8 * r_b ^ 2) ?_
    intro e he
    simp only [L_in_b, p₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    rcases hBdryE_in e he.1 with ⟨_, he_r1, _⟩ | ⟨he1, he2⟩
    · exact False.elim (he.2 he_r1)
    · exact hEvalEdge e r_b (hSubDir hSub_in e he.1) hrb_Icc he1 he2

  have hEval_out_c : (L_out_c.map δθ).sum = (L_out_c.map ω_Φ).sum / (8 * r_c ^ 2) := by
    refine hSumDiv L_out_c (8 * r_c ^ 2) ?_
    intro e he
    simp only [L_out_c, p₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    rcases hBdryE_out e he.1 with ⟨_, he_r2, _⟩ | ⟨he1, he2⟩
    · exact False.elim (he.2 he_r2)
    · exact hEvalEdge e r_c (hSubDir hSub_out e he.1) hrc_Icc he1 he2

  have hnd_raw_1 : L_raw_1.Nodup := (hOri_raw.2.1.filter _).filter _
  have hnd_raw_2 : L_raw_2.Nodup := (hOri_raw.2.1.filter _).filter _
  have hnd_in_1 : L_in_1.Nodup := (hOri_in.2.1.filter _).filter _
  have hnd_out_2 : L_out_2.Nodup := (hOri_out.2.1.filter _).filter _

  let S₁ : ℝ := (L_raw_1.map ω_Φ).sum
  let S₂ : ℝ := (L_raw_2.map ω_Φ).sum
  let S_b : ℝ := (L_in_b.map ω_Φ).sum
  let S_c : ℝ := (L_out_c.map ω_Φ).sum

  have hEq1 : S₁ / (8 * r₁ ^ 2) + S₂ / (8 * r₂ ^ 2) = 0 := by
    have hsp := hFilterSplit (annBdryEdges K_raw) p₁ δθ
    rw [hZ_raw, hEval_raw_1, hEval_raw_2] at hsp
    exact hsp.symm

  have hEq2 : S₁ / (8 * r₁ ^ 2) + S_b / (8 * r_b ^ 2) = 0 := by
    have hsp := hFilterSplit (annBdryEdges K_in) p₁ δθ
    have hperm_θ : (L_in_1.map δθ).sum = (L_raw_1.map δθ).sum :=
      hNodupSumEq L_in_1 L_raw_1 δθ hnd_in_1 hnd_raw_1 hMem_in_1
    rw [hZ_in, hperm_θ, hEval_raw_1, hEval_in_b] at hsp
    exact hsp.symm

  have hEq3 : S₂ / (8 * r₂ ^ 2) + S_c / (8 * r_c ^ 2) = 0 := by
    have hsp := hFilterSplit (annBdryEdges K_out) p₂ δθ
    have hperm_θ : (L_out_2.map δθ).sum = (L_raw_2.map δθ).sum :=
      hNodupSumEq L_out_2 L_raw_2 δθ hnd_out_2 hnd_raw_2 hMem_out_2
    rw [hZ_out, hperm_θ, hEval_raw_2, hEval_out_c] at hsp
    exact hsp.symm

  have hArea_in : (K_in.map D_Φ).sum = S₁ + S_b := by
    rw [hGreenDet02 K_in hOri_in.2.1, hFilterSplit (annBdryEdges K_in) p₁ ω_Φ,
      hNodupSumEq L_in_1 L_raw_1 ω_Φ hnd_in_1 hnd_raw_1 hMem_in_1]

  have hArea_out : (K_out.map D_Φ).sum = S₂ + S_c := by
    rw [hGreenDet02 K_out hOri_out.2.1, hFilterSplit (annBdryEdges K_out) p₂ ω_Φ,
      hNodupSumEq L_out_2 L_raw_2 ω_Φ hnd_out_2 hnd_raw_2 hMem_out_2]

  let w₁ : ℝ := S₁ / (8 * r₁ ^ 2)
  let w₂ : ℝ := S₂ / (8 * r₂ ^ 2)
  have h8r1_ne : (8 * r₁ ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h8rb_ne : (8 * r_b ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h8rc_ne : (8 * r_c ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h8r2_ne : (8 * r₂ ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hDen_in_ne : (8 * (r_b ^ 2 - r₁ ^ 2) : ℝ) ≠ 0 := by nlinarith
  have hDen_out_ne : (8 * (r₂ ^ 2 - r_c ^ 2) : ℝ) ≠ 0 := by nlinarith

  have hS1_eq : S₁ = 8 * r₁ ^ 2 * w₁ :=
    ((div_eq_iff h8r1_ne).mp (rfl : S₁ / (8 * r₁ ^ 2) = w₁)).trans (mul_comm _ _)
  have hS2_eq : S₂ = 8 * r₂ ^ 2 * w₂ :=
    ((div_eq_iff h8r2_ne).mp (rfl : S₂ / (8 * r₂ ^ 2) = w₂)).trans (mul_comm _ _)
  have hSb_div : S_b / (8 * r_b ^ 2) = -w₁ := by
    dsimp only [w₁] at *
    linarith [hEq2]
  have hSb_eq : S_b = -(8 * r_b ^ 2 * w₁) := by
    have := (div_eq_iff h8rb_ne).mp hSb_div
    linarith
  have hSc_div : S_c / (8 * r_c ^ 2) = -w₂ := by
    dsimp only [w₂] at *
    linarith [hEq3]
  have hSc_eq : S_c = -(8 * r_c ^ 2 * w₂) := by
    have := (div_eq_iff h8rc_ne).mp hSc_div
    linarith
  have hw2_eq : w₂ = -w₁ := by
    dsimp only [w₁, w₂] at *
    linarith [hEq1]

  change (K_out.map D_Φ).sum / (8 * (r₂ ^ 2 - r_c ^ 2)) =
    (K_in.map D_Φ).sum / (8 * (r_b ^ 2 - r₁ ^ 2))
  rw [hArea_out, hArea_in, hS2_eq, hSc_eq, hS1_eq, hSb_eq,
    show 8 * r₂ ^ 2 * w₂ + -(8 * r_c ^ 2 * w₂) = (8 * (r₂ ^ 2 - r_c ^ 2)) * w₂ by ring,
    show 8 * r₁ ^ 2 * w₁ + -(8 * r_b ^ 2 * w₁) = (8 * (r_b ^ 2 - r₁ ^ 2)) * (-w₁) by ring,
    mul_div_cancel_left₀ w₂ hDen_out_ne,
    mul_div_cancel_left₀ (-w₁) hDen_in_ne,
    hw2_eq]


theorem csus_arr_core_trim_and_collar_winding : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      (∀ r₁ r₂ : ℝ, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r₁ r₂ ∧
        ∀ u ∈ planarFrame c r₁ r₂, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
      (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrameBdry c r)) →
    (∀ (p₀ p₁ p₂ : R3) (c r_c : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      (let U := convexHull ℝ ({p₀, p₁, p₂} : Set R3)
       (∀ u ∈ U, u 1 = c) →
       ((∀ u ∈ U, u 0 ≤ 2) ∨ (∀ u ∈ U, 2 ≤ u 0)) →
       ((∀ u ∈ U, u 2 ≤ 0) ∨ (∀ u ∈ U, 0 ≤ u 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ u 2) ∨ (∀ u ∈ U, u 2 ≤ u 0 - 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ -(u 2)) ∨ (∀ u ∈ U, -(u 2) ≤ u 0 - 2)) →
       ¬ (∀ u ∈ U, max (|u 0 - 2|) (|u 2|) = r_c))) →
    (∀ c r : ℝ, 0 < r →
      ∀ u_v ∈ planarFrameBdry c r,
        ∃ d₁ d₂ : R3, ∀ w : R3, w ≠ u_v →
          segment ℝ u_v w ⊆ planarFrameBdry c r →
          ∃ s : ℝ, 0 < s ∧ (w - u_v = s • d₁ ∨ w - u_v = s • d₂)) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    (∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
      IsOrientedTriSurf2 S →
      (∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂)) →
      (let S_lo := S.filter (fun t => P t)
       let S_hi := S.filter (fun t => !P t)
       IsOrientedTriSurf2 S_lo ∧
       IsOrientedTriSurf2 S_hi ∧
       annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
       (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
         ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
         (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
         (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo)))) →
    (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      Continuous (fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∧
      ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
          0 ≤ u 0 → u 1 = c →
          0 ≤ (sliceClamp r_tgt c u) 0 ∧
          (sliceClamp r_tgt c u) 1 = c ∧
          sliceClamp r_tgt c u ∈ planarFrameBdry c r_tgt ∧
          plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
          (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u)) →
    (ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z) ∧
      (∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
        0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u)) →
    ∀ (V_out O_in N_in O_sub : Set R3) (σ_ori : ℝ)
      (β_out β_in Φ_col : R3 → R3) (c δ_col r₁ r₁' r₂' r₂ : ℝ) (K : List AnnTri3),
      IsCompact V_out →
      IsOpen O_in →
      O_in ⊆ V_out →
      IsOpen O_sub →
      O_sub ⊆ N_in →
      N_in ⊆ O_in →
      interior (V_out \ O_sub) = O_in \ N_in →
      annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in →
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      (∀ y ∈ V_out \ O_sub,
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
        Φ_col y ∈ plTorusShell (5 / 16) (7 / 16)) →
      IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      ∃ (R_box : ℝ) (cells_βin cells_βout : List PolyCell3) (K_fcore : List AnnTri3),
        csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
          R_box cells_βin cells_βout K K_fcore :=
by
  intro hPF_eq hPF_nonconst hPF_germs hCut hPFrame hInjAff hPartSurf hSliceClamp hMP
    V_out O_in N_in O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
    hComp_V _hOpen_Oin _hSub_Oin hOpen_Osub _hSub_Osub _hSub_Nin hInt_W hSub_mid
    _hσ_ori hOri_βout _hInj_βout hMaps_βout hOri_βin _hInj_βin hMaps_βin _hDisj_β
    hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
    hSurf hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi

  obtain ⟨hc_Ioo, hK_ne, hK_surf2, hK_conn, hK_sub, hK_bdry, _, _⟩ := hSurf

  have hClosed_carrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEq : annSurfCarrier [] = (∅ : Set R3) := by
        ext y; simp [annSurfCarrier]
      rw [hEq]
      exact isClosed_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hEq]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      have hComp : IsCompact (annTriSet t) :=
        Set.Finite.isCompact_convexHull ℝ hFin
      exact hComp.isClosed.union ih

  obtain ⟨hF_ne, hF_conn, R_box, cells_βin, cells_βout,
      hR_pos, hW_sub_box, hComp_Wcore, hReg_Wcore, hInt_Wcore,
      hPart_βin, hDet_βin, hPart_βout, hDet_βout, hRightInv_Wcore⟩ :=
    csus_ct_core_shell_regular_closure_and_retract hSliceClamp
      V_out O_in N_in O_sub (annSurfCarrier K) σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
      hComp_V hOpen_Osub hInt_W hSub_mid
      hOri_βout hMaps_βout hOri_βin hMaps_βin
      hPA_Φcol.1 hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
      hc_Ioo hδ_pos hδ_le (hClosed_carrier K) hK_conn hK_sub hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi

  obtain ⟨K_raw, K_in, K_out,
      hKraw_ne, hKin_ne, hKout_ne,
      hOri_Kraw, hOri_Kin, hOri_Kout,
      hCarr_Kraw, hBdry_Kraw, hChi_Kraw,
      hCarr_Kin, hCarr_Kout,
      hMem_Kin, hMem_Kout,
      hTri_Kraw, hBdryE_raw, hBdryE_in, hBdryE_out⟩ :=
    csus_ct_collar_plane_slice_and_subbands
      hPF_eq hPF_nonconst hPF_germs hCut hPFrame hInjAff hPartSurf hSliceClamp
      V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
      hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hK_ne hK_surf2 hK_sub hK_bdry hCol_out hCol_in
      hOri_βout.1 hOri_βin.1 hPA_Φcol hMaps_Φcol hInv_βout hInv_βin

  obtain ⟨hSwap23, hPF_conn, hPlanarDich⟩ := csus_ct_swap23_and_planar_det02_dichotomy

  let r_b : ℝ := csus_rB r₁' δ_col
  let r_c : ℝ := csus_rC r₂' δ_col
  have hr₁_ge_14 : (1 / 4 : ℝ) ≤ r₁ := by linarith
  have hr₁_lt_rb : r₁ < r_b := by
    dsimp [r_b, csus_rB]
    linarith
  have hrb_lt_516 : r_b < 5 / 16 := by
    dsimp [r_b, csus_rB]
    linarith
  have h716_lt_rc : (7 / 16 : ℝ) < r_c := by
    dsimp [r_c, csus_rC]
    linarith
  have hrc_lt_r₂ : r_c < r₂ := by
    dsimp [r_c, csus_rC]
    linarith
  have hr₂_le_12 : r₂ ≤ 1 / 2 := by linarith
  have hrb_lt_rc : r_b < r_c := by linarith

  have hPF_in_eq :
      {v : R3 | v ∈ plTorusShell r₁ r_b ∧ 0 ≤ v 0 ∧ v 1 = c} = planarFrame c r₁ r_b :=
    ((hPF_eq c hc_Ioo).1 r₁ r_b hr₁_ge_14 (le_of_lt hr₁_lt_rb) (by linarith)).1
  have hPF_out_eq :
      {u : R3 | u ∈ plTorusShell r_c r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r_c r₂ :=
    ((hPF_eq c hc_Ioo).1 r_c r₂ (by linarith) (le_of_lt hrc_lt_r₂) hr₂_le_12).1

  have hPF_in_shell : ∀ v ∈ planarFrame c r₁ r_b,
      v ∈ plTorusShell (1 / 4) (5 / 16) ∧ v 1 = c := by
    intro v hv
    rw [← hPF_in_eq] at hv
    exact ⟨⟨le_trans hr₁_ge_14 hv.1.1, le_trans hv.1.2 (le_of_lt hrb_lt_516)⟩, hv.2.2⟩

  have hPF_out_shell : ∀ u ∈ planarFrame c r_c r₂,
      u ∈ plTorusShell (7 / 16) (1 / 2) ∧ u 1 = c := by
    intro u hu
    rw [← hPF_out_eq] at hu
    exact ⟨⟨le_trans (le_of_lt h716_lt_rc) hu.1.1, le_trans hu.1.2 hr₂_le_12⟩, hu.2.2⟩

  have hInj_Kin : Set.InjOn Φ_col (annSurfCarrier K_in) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [hCarr_Kin] at hy₁ hy₂
    rcases hy₁ with ⟨v₁, hv₁, rfl⟩
    rcases hy₂ with ⟨v₂, hv₂, rfl⟩
    have hv₁_eq : Φ_col (β_in v₁) = v₁ := hInv_βin v₁ (hPF_in_shell v₁ hv₁).1
    have hv₂_eq : Φ_col (β_in v₂) = v₂ := hInv_βin v₂ (hPF_in_shell v₂ hv₂).1
    have hv12 : v₁ = v₂ := by rw [← hv₁_eq, hEq, hv₂_eq]
    rw [hv12]

  have hImg_Kin : Φ_col '' annSurfCarrier K_in = planarFrame c r₁ r_b := by
    rw [hCarr_Kin]
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hInv_βin w (hPF_in_shell w hw).1]
      exact hw
    · intro hv
      exact ⟨β_in v, Set.mem_image_of_mem _ hv, hInv_βin v (hPF_in_shell v hv).1⟩

  have hInj_Kout : Set.InjOn Φ_col (annSurfCarrier K_out) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [hCarr_Kout] at hy₁ hy₂
    rcases hy₁ with ⟨u₁, hu₁, rfl⟩
    rcases hy₂ with ⟨u₂, hu₂, rfl⟩
    have hu₁_eq : Φ_col (β_out u₁) = u₁ := hInv_βout u₁ (hPF_out_shell u₁ hu₁).1
    have hu₂_eq : Φ_col (β_out u₂) = u₂ := hInv_βout u₂ (hPF_out_shell u₂ hu₂).1
    have hu12 : u₁ = u₂ := by rw [← hu₁_eq, hEq, hu₂_eq]
    rw [hu12]

  have hImg_Kout : Φ_col '' annSurfCarrier K_out = planarFrame c r_c r₂ := by
    rw [hCarr_Kout]
    ext u
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hInv_βout w (hPF_out_shell w hw).1]
      exact hw
    · intro hu
      exact ⟨β_out u, Set.mem_image_of_mem _ hu, hInv_βout u (hPF_out_shell u hu).1⟩

  have hKin_sub_raw : ∀ t ∈ K_in, t ∈ K_raw := fun t ht => ((hMem_Kin t).mp ht).1
  have hKout_sub_raw : ∀ t ∈ K_out, t ∈ K_raw := fun t ht => ((hMem_Kout t).mp ht).1

  obtain ⟨hOri_Tin, hCarr_Tin, _, _⟩ :=
    hInjAff K_in Φ_col hOri_Kin hInj_Kin
      (fun t ht => (hTri_Kraw t (hKin_sub_raw t ht)).1)
  obtain ⟨hOri_Tout, hCarr_Tout, _, _⟩ :=
    hInjAff K_out Φ_col hOri_Kout hInj_Kout
      (fun t ht => (hTri_Kraw t (hKout_sub_raw t ht)).1)

  let D_Φ : AnnTri3 → ℝ := fun t => annTriDet02 (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2)

  have hDich_Tin := hPlanarDich c (K_in.map (fun t => (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2)))
    hOri_Tin
    (by rw [hCarr_Tin, hImg_Kin]; exact hPF_conn c r₁ r_b (by linarith) (le_of_lt hr₁_lt_rb))
    (by intro u hu; rw [hCarr_Tin, hImg_Kin] at hu; exact (hPF_in_shell u hu).2)

  have hDich_Tout := hPlanarDich c (K_out.map (fun t => (Φ_col t.1, Φ_col t.2.1, Φ_col t.2.2)))
    hOri_Tout
    (by rw [hCarr_Tout, hImg_Kout]; exact hPF_conn c r_c r₂ (by linarith) (le_of_lt hrc_lt_r₂))
    (by intro u hu; rw [hCarr_Tout, hImg_Kout] at hu; exact (hPF_out_shell u hu).2)

  have hDich_Kin : (∀ t ∈ K_in, 0 < D_Φ t) ∨ (∀ t ∈ K_in, D_Φ t < 0) := by
    rcases hDich_Tin with hpos | hneg
    · exact Or.inl (fun t ht => hpos _ (List.mem_map_of_mem ht))
    · exact Or.inr (fun t ht => hneg _ (List.mem_map_of_mem ht))

  have hDich_Kout : (∀ t ∈ K_out, 0 < D_Φ t) ∨ (∀ t ∈ K_out, D_Φ t < 0) := by
    rcases hDich_Tout with hpos | hneg
    · exact Or.inl (fun t ht => hpos _ (List.mem_map_of_mem ht))
    · exact Or.inr (fun t ht => hneg _ (List.mem_map_of_mem ht))

  have hKraw_sub_W : annSurfCarrier K_raw ⊆ V_out \ O_sub := by
    intro y hy
    rw [hCarr_Kraw] at hy
    exact (hK_sub hy.1).1

  have hBal :
      ((K_out.map D_Φ).sum) / (8 * (r₂ ^ 2 - r_c ^ 2)) =
      ((K_in.map D_Φ).sum) / (8 * (r_b ^ 2 - r₁ ^ 2)) :=
    csus_ct_meridional_winding_area_balance hMP.1
      Φ_col c r₁ r_b r_c r₂ K_raw K_in K_out
      hc_Ioo hr₁_ge_14 hr₁_lt_rb hrb_lt_rc hrc_lt_r₂ hr₂_le_12
      hOri_Kraw hOri_Kin hOri_Kout hKin_sub_raw hKout_sub_raw
      (hPA_Φcol.1.mono hKraw_sub_W)
      (hMaps_Φcol.mono_left hKraw_sub_W)
      (fun t ht => ⟨(hTri_Kraw t ht).1,
        (hTri_Kraw t ht).2.2.2.2.2.2.1,
        (hTri_Kraw t ht).2.2.2.2.2.2.2⟩)
      hBdryE_raw hBdryE_in hBdryE_out

  have hMapSumPos : ∀ S : List AnnTri3, S ≠ [] → (∀ t ∈ S, 0 < D_Φ t) → 0 < (S.map D_Φ).sum := by
    intro S hne hpos
    cases S with
    | nil => contradiction
    | cons a as =>
      simp only [List.map_cons, List.sum_cons]
      have ha : 0 < D_Φ a := hpos a (by simp)
      have has : 0 ≤ (as.map D_Φ).sum := by
        refine List.sum_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        exact le_of_lt (hpos t (by simp [ht]))
      linarith

  have hSumNonpos : ∀ L : List ℝ, (∀ x ∈ L, x ≤ 0) → L.sum ≤ 0 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hle
      rw [List.sum_cons]
      have hx : x ≤ 0 := hle x (by simp)
      have hxs : xs.sum ≤ 0 := ih (fun y hy => hle y (by simp [hy]))
      linarith

  have hMapSumNeg : ∀ S : List AnnTri3, S ≠ [] → (∀ t ∈ S, D_Φ t < 0) → (S.map D_Φ).sum < 0 := by
    intro S hne hneg
    cases S with
    | nil => contradiction
    | cons a as =>
      simp only [List.map_cons, List.sum_cons]
      have ha : D_Φ a < 0 := hneg a (by simp)
      have has : (as.map D_Φ).sum ≤ 0 := by
        refine hSumNonpos _ ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        exact le_of_lt (hneg t (by simp [ht]))
      linarith

  have hDen_in_pos : 0 < 8 * (r_b ^ 2 - r₁ ^ 2) := by nlinarith
  have hDen_out_pos : 0 < 8 * (r₂ ^ 2 - r_c ^ 2) := by nlinarith

  have hSameSign :
      ((∀ t ∈ K_in, 0 < D_Φ t) ∧ (∀ t ∈ K_out, 0 < D_Φ t)) ∨
      ((∀ t ∈ K_in, D_Φ t < 0) ∧ (∀ t ∈ K_out, D_Φ t < 0)) := by
    rcases hDich_Kin with hInPos | hInNeg
    · rcases hDich_Kout with hOutPos | hOutNeg
      · exact Or.inl ⟨hInPos, hOutPos⟩
      · exfalso
        have hSumIn : 0 < (K_in.map D_Φ).sum := hMapSumPos K_in hKin_ne hInPos
        have hSumOut : (K_out.map D_Φ).sum < 0 := hMapSumNeg K_out hKout_ne hOutNeg
        have hRhs : 0 < ((K_in.map D_Φ).sum) / (8 * (r_b ^ 2 - r₁ ^ 2)) :=
          div_pos hSumIn hDen_in_pos
        have hLhs : ((K_out.map D_Φ).sum) / (8 * (r₂ ^ 2 - r_c ^ 2)) < 0 :=
          div_neg_of_neg_of_pos hSumOut hDen_out_pos
        linarith
    · rcases hDich_Kout with hOutPos | hOutNeg
      · exfalso
        have hSumIn : (K_in.map D_Φ).sum < 0 := hMapSumNeg K_in hKin_ne hInNeg
        have hSumOut : 0 < (K_out.map D_Φ).sum := hMapSumPos K_out hKout_ne hOutPos
        have hRhs : ((K_in.map D_Φ).sum) / (8 * (r_b ^ 2 - r₁ ^ 2)) < 0 :=
          div_neg_of_neg_of_pos hSumIn hDen_in_pos
        have hLhs : 0 < ((K_out.map D_Φ).sum) / (8 * (r₂ ^ 2 - r_c ^ 2)) :=
          div_pos hSumOut hDen_out_pos
        linarith
      · exact Or.inr ⟨hInNeg, hOutNeg⟩

  rcases hSameSign with ⟨hInPos, hOutPos⟩ | ⟨hInNeg, hOutNeg⟩
  · refine ⟨R_box, cells_βin, cells_βout, K_raw,
      hR_pos, hW_sub_box, hComp_Wcore, hReg_Wcore, hInt_Wcore,
      hPart_βin, hDet_βin, hPart_βout, hDet_βout, hRightInv_Wcore,
      hF_ne, hF_conn, hKraw_ne, hOri_Kraw, hCarr_Kraw, hBdry_Kraw, hChi_Kraw, ?_⟩
    intro t ht
    obtain ⟨hAff_t, hGr_t, hCent_lo, hCent_hi, hRb_t, hRc_t, _, _⟩ := hTri_Kraw t ht
    refine ⟨hAff_t, hGr_t, hCent_lo, hCent_hi, hRb_t, hRc_t, ?_⟩
    rintro (hle | hge)
    · exact hInPos t ((hMem_Kin t).mpr ⟨ht, hle⟩)
    · exact hOutPos t ((hMem_Kout t).mpr ⟨ht, hge⟩)
  · let K_rev : List AnnTri3 := K_raw.map (fun t => (t.1, t.2.2, t.2.1))
    obtain ⟨hKrev_ne_imp, hOri_Krev, hCarr_Krev, hBdry_Krev, hChi_Krev⟩ :=
      hSwap23 K_raw hOri_Kraw
    refine ⟨R_box, cells_βin, cells_βout, K_rev,
      hR_pos, hW_sub_box, hComp_Wcore, hReg_Wcore, hInt_Wcore,
      hPart_βin, hDet_βin, hPart_βout, hDet_βout, hRightInv_Wcore,
      hF_ne, hF_conn, hKrev_ne_imp hKraw_ne, hOri_Krev,
      hCarr_Krev.trans hCarr_Kraw, hBdry_Krev.trans hBdry_Kraw, hChi_Krev.trans hChi_Kraw, ?_⟩
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    have hSetEq : annTriSet (t.1, t.2.2, t.2.1) = annTriSet t := by
      dsimp [annTriSet]
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hCentEq : (t.1 + t.2.2 + t.2.1 : R3) = t.1 + t.2.1 + t.2.2 :=
      add_right_comm t.1 t.2.2 t.2.1
    obtain ⟨hAff_t, hGr_t, hCent_lo, hCent_hi, hRb_t, hRc_t, _, _⟩ := hTri_Kraw t ht
    rw [hSetEq, hCentEq]
    refine ⟨hAff_t, hGr_t, hCent_lo, hCent_hi, hRb_t, hRc_t, ?_⟩
    rintro (hle | hge)
    · have hNeg : D_Φ t < 0 := hInNeg t ((hMem_Kin t).mpr ⟨ht, hle⟩)
      dsimp [D_Φ, annTriDet02] at hNeg
      linarith
    · have hNeg : D_Φ t < 0 := hOutNeg t ((hMem_Kout t).mpr ⟨ht, hge⟩)
      dsimp [D_Φ, annTriDet02] at hNeg
      linarith

